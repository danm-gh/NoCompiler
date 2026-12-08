import NoCompiler.ISA.AArch64.Machine
import Std.Data.HashMap
import A64Exec.Print

/-
The AArch64 execution tester's machine: a line protocol on stdin and
stdout around the step relation the proofs are about, `NoCompiler.A64.Step c P`, run with
upstream's compiled evaluator. Not a proof and not part of any trusted base: a test of the
checker (crates/nocompiler-typed/tests/a64_exec.rs drives it).

Each step does exactly what `A64.Step c P` requires, in its order: the status is `Running`,
`A64.instrAt c pc` decodes an instruction of the image, `A64.InstrOk P i s` holds (decided on
the definition, byte by byte), `A64.exec i s` is computed and its status is `Running`.
A run stops at a `stop` address (the return address, or an external function's entry, where
the driving test models the callee) or reports why no step exists.

Representation (speed only): upstream's register file and memory are functions, and each
write wraps the previous one, so reads slow down along a run. After each step the driver
reads the 31 registers back into a fresh table, and the bytes the step's `A64.access` says
it writes back into a hash map behind a fresh `Memory`. The second relies on a store writing
only the bytes of its access (what the frame lemmas of NoCompiler/A64/Sound prove, e.g.
`memMono_writeSized`); a step of the profile without a write access leaves the memory as it
was. Without the compaction a run of 10^5 stores would be quadratic.

Commands (numbers are hexadecimal without prefix):
  code BASE W...        the image: words from BASE
  new                   a fresh state (registers 0, memory unmapped, status Running), no
                        permission, no stop addresses, no code region (the image stays)
  reg R V               x0..x30 (R < 31) or sp (R = 31)
  pc V | nzcv B         the pc; the flags N Z C V as bits 3..0
  vreg I V              v I (128 bits)
  mem A P HEX           bytes from A with hardware permission P (r, rw or none)
  allow rd|wr A N       add a region to the permission
  clearperm             no permission
  stop A                add a stop address
  dom A N               add a range to the code region D: a step from a pc outside D (and not
                        a stop address) is a fault, as `A64.Exec` stops at the first exit
  run N                 at most N steps; answers
                          stop PC STEPS | fault STEPS MESSAGE | limit STEPS
  regs                  answers: regs x0..x30 sp pc nzcv v8lo..v15lo
  read A N              answers: bytes HEX
  decode W              answers: instr REPR (upstream's `decode`, on one line) or none
  print W               answers: text ASM (A64Exec/Print.lean; extension instructions too),
                        noprint REPR, or none
  extdecode W           answers: up (upstream decodes it), ext ASM (the extension layer), or none
  extexec W             apply the extension's execution of W to the state (no profile); answers ok
  extmut K W            as extexec, with mutant K of the dot product semantics (1 signedness
                        flipped, 2 the wrong bytes of Vm, 3 the upper half kept): the mutation check
  crcmut K W            apply a mutant of upstream's CRC32/CRC32C semantics to the state (1 the
                        other polynomial, 2 the next wider data size); answers ok: the mutation
                        check of the crc32 differential test (tests/a64_crc32.rs)
  vregs                 answers: vregs v0..v31 (128 bits each)
  quit
-/
open NoCompiler

namespace A64Exec

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHex? (s : String) : Option Nat :=
  if s.isEmpty then none else
  s.foldl (fun acc c => acc.bind fun a => (hexDigit? c).map fun d => 16 * a + d) (some 0)

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def hexByte (b : Nat) : String :=
  let s := hex b
  if s.length < 2 then "0" ++ s else s

/-- `Perm.canRead` and `Perm.canWrite` decided on their definitions (bytes, regions). -/
instance (P : NoCompiler.Perm) (a : BitVec 64) (n : Nat) : Decidable (P.canRead a n) := by
  unfold NoCompiler.Shared.Perm.canRead NoCompiler.Shared.Perm.readable NoCompiler.Shared.Region.mem; infer_instance

instance (P : NoCompiler.Perm) (a : BitVec 64) (n : Nat) : Decidable (P.canWrite a n) := by
  unfold NoCompiler.Shared.Perm.canWrite NoCompiler.Shared.Perm.writable NoCompiler.Shared.Region.mem; infer_instance

structure M where
  code : Code := ⟨0, #[]⟩
  /-- Decoded image, by word index (speed only: the same `decode` of the same words). -/
  decoded : Array (Option Arm64.Instr) := #[]
  s : Arm64.State := { status := .Running }
  cells : Std.HashMap (BitVec 64) (Option Arm64.Perm × BitVec 8) := {}
  perm : NoCompiler.Perm := ⟨[], []⟩
  stops : List (BitVec 64) := []
  /-- The code region `D` of the result (`A64.InD`); empty: not checked. -/
  dom : List Region := []

def M.memOf (cells : Std.HashMap (BitVec 64) (Option Arm64.Perm × BitVec 8)) : Arm64.Memory :=
  ⟨fun a => cells.get? a⟩

/-- The instruction at `pc`: `A64.instrAt` (fetch from the image, decode), from the table. -/
def M.instrAt (m : M) (pc : BitVec 64) : Option Arm64.Instr :=
  let off := (pc - m.code.base).toNat
  if off % 4 = 0 then (m.decoded[off / 4]?).join else none

/-- The registers read back into a table with no history. -/
def compactRegs (rf : Arm64.RegFile) : Arm64.RegFile :=
  let a : Array (BitVec 64) := (Array.range 32).map fun i => rf.read (BitVec.ofNat 5 i)
  ⟨fun i => a[i.toNat]!⟩

def perm? (p : String) : Option (Option Arm64.Perm) :=
  match p with
  | "r" => some (some Arm64.Perm.ro)
  | "rw" => some (some Arm64.Perm.rw)
  | "none" => some none
  | _ => none

def flagsBits (p : Arm64.PState) : Nat :=
  (if p.n then 8 else 0) + (if p.z then 4 else 0) + (if p.c then 2 else 0) + (if p.v then 1 else 0)

/-- Messages on one line (`repr` of an instruction breaks lines). -/
def oneLine (s : String) : String :=
  " ".intercalate ((s.splitOn "\n").map (·.trimAscii.toString) |>.filter (· ≠ ""))

inductive Outcome
  | stop (pc : BitVec 64)
  | exit (code : BitVec 64)
  | fault (msg : String)
  | limit

/-- `InstrOk` / `ExtOk` of an access, decided on the definition; `what` names the instruction. -/
def M.checkAccess (m : M) (pc : BitVec 64) (what : Unit → String) : A64.Access → Except String Unit
  | .none => throw s!"instruction outside the profile at pc {hex pc.toNat}: {what ()}"
  | .pure => pure ()
  | .rd a n =>
    if !(decide (m.perm.canRead a n)) then
      throw s!"read of {n} bytes at {hex a.toNat} outside the permission (pc {hex pc.toNat})"
    else pure ()
  | .wr a n =>
    if !(decide (m.perm.canWrite a n)) then
      throw s!"write of {n} bytes at {hex a.toNat} outside the permission (pc {hex pc.toNat})"
    else pure ()

/-- The bytes `[a, a + n)` lie in one region of `rs`. -/
def inRegion (rs : List Region) (a : BitVec 64) (n : Nat) : Bool :=
  n == 0 || rs.any fun r => decide ((a - r.base).toNat + n ≤ r.size)

/-- `svc #0` as the Linux model allows (`A64.linux`, `NoCompiler/A64/Env.lean`): exit and
    exit_group end the run; write of n bytes (its buffer readable) accepts min(n, 0x7ffff000);
    read of n bytes (its buffer writable) leaves the bytes that were there and returns as many. -/
def M.svc (m : M) : Except String M := do
  let s := m.s
  let x8 := (A64.xr s 8).toNat
  let b := A64.xr s 1
  let n := (A64.xr s 2).toNat
  let ret (r : Nat) : M :=
    { m with s := { s with regs := compactRegs (s.regs.write 0#5 (BitVec.ofNat 64 r)),
                           pc := s.pc + 4#64 } }
  if x8 = 93 ∨ x8 = 94 then pure { m with s := s.setStatus (.Exited (A64.xr s 0)) }
  else if x8 = 64 then
    if !inRegion (m.perm.rd ++ m.perm.wr) b n then
      throw s!"write(2) of {n} bytes at {hex b.toNat} outside the permission (pc {hex s.pc.toNat})"
    else pure (ret (min n 0x7ffff000))
  else if x8 = 63 then
    if !inRegion m.perm.wr b n then
      throw s!"read(2) of {n} bytes at {hex b.toNat} outside the permission (pc {hex s.pc.toNat})"
    else pure (ret (min n 0x7ffff000))
  else throw s!"system call {x8} outside the Linux model (pc {hex s.pc.toNat})"

/-- One step of `A64.Step m.code m.perm`, or why there is none: an upstream instruction
    (`Step.exec`) or, where upstream decodes nothing, an extension instruction (`Step.ext`). -/
def M.step (m : M) : Except String M := do
  let s := m.s
  match s.status with
  | .Running => pure ()
  | st => throw s!"status is not Running before the step: {repr st}"
  if !m.dom.isEmpty && !m.dom.any (fun r => decide ((s.pc - r.base).toNat < r.size)) then
    throw s!"pc {hex s.pc.toNat} is outside the code region (not a stop address)"
  if m.instrAt s.pc = some (.system false 0#16) then return ← m.svc
  let (acc, s', what) ← match m.instrAt s.pc with
    | some i => pure (A64.access i s, A64.exec i s, fun (_ : Unit) => oneLine (toString (repr i)))
    | none =>
      match A64.extAt m.code s.pc with
      | some e => pure (A64.extAccess e s, A64.Ext.exec e s, fun (_ : Unit) => oneLine (toString (repr e)))
      | none => throw s!"no instruction of the image at pc {hex s.pc.toNat}"
  m.checkAccess s.pc what acc
  match s'.status with
  | .Running => pure ()
  | st => throw s!"the step at pc {hex s.pc.toNat} ends with status {repr st}: {what ()}"
  -- compaction (see the header)
  let cells := match acc with
    | .wr a n => (List.range n).foldl (fun c k =>
        let x := a + BitVec.ofNat 64 k
        match s'.mem.cells x with
        | some v => c.insert x v
        | none => c.erase x) m.cells
    | _ => m.cells
  let s'' := { s' with regs := compactRegs s'.regs, mem := M.memOf cells }
  pure { m with s := s'', cells := cells }

def M.run (m : M) (n : Nat) : M × Outcome × Nat := Id.run do
  let mut m := m
  for k in [0:n] do
    if m.stops.contains m.s.pc then return (m, .stop m.s.pc, k)
    match m.step with
    | .ok m' =>
      m := m'
      if let .Exited code := m'.s.status then return (m, .exit code, k + 1)
    | .error e => return (m, .fault e, k)
  if m.stops.contains m.s.pc then return (m, .stop m.s.pc, n)
  return (m, .limit, n)

def bytesOf? (h : String) : Option (List Nat) :=
  let cs := h.toList
  if cs.length % 2 ≠ 0 then none else
  let rec go : List Char → Option (List Nat)
    | a :: b :: rest => do
      let x ← hexDigit? a; let y ← hexDigit? b; let r ← go rest; pure ((16 * x + y) :: r)
    | _ => some []
  go cs

def M.setMem (m : M) (a : BitVec 64) (p : Option Arm64.Perm) (bs : List Nat) : M :=
  let (cells, _) := bs.foldl (fun (c, k) b =>
    (c.insert (a + BitVec.ofNat 64 k) (p, BitVec.ofNat 8 b), k + 1)) (m.cells, 0)
  { m with cells := cells, s := { m.s with mem := M.memOf cells } }

def M.regsLine (m : M) : String :=
  let s := m.s
  let xs := (List.range 31).map fun i => hex (s.regs.read (BitVec.ofNat 5 i)).toNat
  let vs := (List.range 8).map fun i =>
    hex ((s.vregs.read (BitVec.ofNat 5 (i + 8))).truncate 64).toNat
  " ".intercalate (["regs"] ++ xs ++ [hex s.sp.toNat, hex s.pc.toNat, hex (flagsBits s.pstate)] ++ vs)

def M.exec (m : M) (ws : List String) : Except String (M × Option String) := do
  let num (t : String) : Except String Nat :=
    match parseHex? t with
    | some n => pure n
    | none => throw s!"not a hexadecimal number: {t}"
  match ws with
  | ["new"] => pure ({ m with s := { status := .Running }, cells := {}, perm := ⟨[], []⟩,
                               stops := [], dom := [] }, none)
  | "code" :: base :: words => do
    let b ← num base
    let mut arr : Array (BitVec 32) := #[]
    for w in words do arr := arr.push (BitVec.ofNat 32 (← num w))
    let c : Code := ⟨BitVec.ofNat 64 b, arr⟩
    pure ({ m with code := c, decoded := arr.map Arm64.decode }, none)
  | ["reg", r, v] => do
    let r ← num r; let v ← num v
    if r < 31 then
      pure ({ m with s := { m.s with regs := m.s.regs.write (BitVec.ofNat 5 r) (BitVec.ofNat 64 v) } }, none)
    else if r = 31 then pure ({ m with s := { m.s with sp := BitVec.ofNat 64 v } }, none)
    else throw s!"no register {r}"
  | ["pc", v] => do
    let v ← num v; pure ({ m with s := { m.s with pc := BitVec.ofNat 64 v } }, none)
  | ["nzcv", v] => do
    let v ← num v
    pure ({ m with s := { m.s with pstate := Arm64.PState.ofBits4 (BitVec.ofNat 4 v) } }, none)
  | ["vreg", i, v] => do
    let i ← num i; let v ← num v
    pure ({ m with s := { m.s with vregs := m.s.vregs.write (BitVec.ofNat 5 i) (BitVec.ofNat 128 v) } }, none)
  | ["mem", a, p, h] => do
    let a ← num a
    let some p := perm? p | throw s!"no permission {p}"
    let some bs := bytesOf? h | throw "bad byte string"
    pure (m.setMem (BitVec.ofNat 64 a) p bs, none)
  | ["allow", k, a, n] => do
    let a ← num a; let n ← num n
    let r : Region := ⟨BitVec.ofNat 64 a, n⟩
    match k with
    | "rd" => pure ({ m with perm := { m.perm with rd := m.perm.rd ++ [r] } }, none)
    | "wr" => pure ({ m with perm := { m.perm with wr := m.perm.wr ++ [r] } }, none)
    | _ => throw s!"allow {k}"
  | ["dom", a, n] => do
    let a ← num a; let n ← num n
    pure ({ m with dom := m.dom ++ [⟨BitVec.ofNat 64 a, n⟩] }, none)
  | ["clearperm"] => pure ({ m with perm := ⟨[], []⟩ }, none)
  | ["stop", a] => do
    let a ← num a; pure ({ m with stops := BitVec.ofNat 64 a :: m.stops }, none)
  | ["run", n] => do
    let n ← num n
    let (m', o, k) := m.run n
    let line := match o with
      | .stop pc => s!"stop {hex pc.toNat} {hex k}"
      | .exit code => s!"exit {hex k} {hex code.toNat}"
      | .fault e => s!"fault {hex k} {oneLine e}"
      | .limit => s!"limit {hex k}"
    pure (m', some line)
  | ["regs"] => pure (m, some m.regsLine)
  | ["read", a, n] => do
    let a ← num a; let n ← num n
    let bs := (List.range n).map fun k => hexByte (m.s.mem.read8 (BitVec.ofNat 64 (a + k))).toNat
    pure (m, some ("bytes " ++ String.join bs))
  | ["decode", w] => do
    let w ← num w
    match Arm64.decode (BitVec.ofNat 32 w) with
    | some i => pure (m, some s!"instr {oneLine (toString (repr i))}")
    | none => pure (m, some "none")
  | ["print", w] => do
    let w ← num w
    match A64.decodeAll (BitVec.ofNat 32 w) with
    | some (.inl i) =>
      match Print.print i with
      | some t => pure (m, some s!"text {t}")
      | none => pure (m, some s!"noprint {oneLine (toString (repr i))}")
    | some (.inr e) => pure (m, some s!"text {Print.printExt e}")
    | none => pure (m, some "none")
  | ["extdecode", w] => do
    let w ← num w
    match A64.decodeAll (BitVec.ofNat 32 w) with
    | some (.inl _) => pure (m, some "up")
    | some (.inr e) => pure (m, some s!"ext {Print.printExt e}")
    | none => pure (m, some "none")
  | ["extexec", w] => do
    -- the extension's execution of the word on the current state, outside any profile (the
    -- differential test of the extension's semantics)
    let w ← num w
    match A64.decodeAll (BitVec.ofNat 32 w) with
    | some (.inr e) => pure ({ m with s := A64.Ext.exec e m.s }, some "ok")
    | _ => throw "not an extension instruction"
  | ["extmut", k, w] => do
    -- deliberately wrong semantics, for the differential test's mutation check only
    let k ← num k; let w ← num w
    match A64.decodeAll (BitVec.ofNat 32 w) with
    | some (.inr (.dot d)) =>
      let s := m.s
      let s' := match k with
        | 1 => A64.Ext.Dot.exec { d with unsigned := !d.unsigned } s
        | 2 =>
          let j : Fin 4 := match d.index with
            | none => 0
            | some x => ⟨(x.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
          A64.Ext.Dot.exec { d with index := some j } s
        | _ =>
          let old := s.readVReg128 d.rd
          let t := A64.Ext.Dot.exec d s
          if d.q then t
          else t.writeVReg128 d.rd ((old.extractLsb' 64 64) ++ (t.readVReg128 d.rd).extractLsb' 0 64)
      pure ({ m with s := s' }, some "ok")
    | _ => throw "not a dot product instruction"
  | ["crcmut", k, w] => do
    -- deliberately wrong semantics, for the crc32 differential test's mutation check only
    let k ← num k; let w ← num w
    match Arm64.decode (BitVec.ofNat 32 w) with
    | some (.crc32 c sz rd rn rm) =>
      let s := m.s
      let (c', sz') := match k with
        | 1 => (!c, sz)
        | _ => (c, match sz with | .B8 => .H16 | .H16 => .W32 | _ => .X64)
      let s' := (s.writeReg32 rd (Arm64.evalCrc32 c' sz' (s.readReg32 rn) (s.readReg64 rm))).advancePC
      pure ({ m with s := { s' with regs := compactRegs s'.regs } }, some "ok")
    | _ => throw "not a crc32 instruction"
  | ["vregs"] =>
    let vs := (List.range 32).map fun i => hex (m.s.vregs.read (BitVec.ofNat 5 i)).toNat
    pure (m, some (" ".intercalate ("vregs" :: vs)))
  | _ => throw s!"unknown command: {" ".intercalate ws}"

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) (m : M) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let ws := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
  if ws == ["quit"] then return
  if ws.isEmpty then loop stdin stdout m else
  match m.exec ws with
  | .ok (m', out) =>
    if let some o := out then
      stdout.putStrLn o; stdout.flush
    loop stdin stdout m'
  | .error e =>
    stdout.putStrLn s!"error {e}"; stdout.flush
    loop stdin stdout m

end A64Exec

def main : IO Unit := do
  A64Exec.loop (← IO.getStdin) (← IO.getStdout) {}
