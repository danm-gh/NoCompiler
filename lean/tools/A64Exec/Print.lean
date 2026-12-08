import Arm64.Trusted.ISA.Syntax
import NoCompiler.ISA.AArch64.Ext.Instr

/-
Upstream's decoded instructions (`Arm64.Instr`) printed in LLVM's assembly syntax, in the base
forms (no aliases: `orr x0, xzr, x1`, not `mov x0, x1`; `ubfm`, not `lsr`), which `llvm-mc`
accepts. A test tool: a word, decoded by upstream and
printed here, is assembled again by `llvm-mc`; the encoding should be the word. A wrong decode
shows as a different word, or as text `llvm-mc` rejects; so does a wrong printer, which is then
the thing to fix. Not a proof and not part of any trusted base.

PC-relative operands print as offsets (`b #-8`), which `llvm-mc` encodes as they are. Only the
general-register profile and its neighbours are printed; for the rest `print` is `none`.
-/
namespace A64Exec.Print
open Arm64

def int64 (v : BitVec 64) : Int := v.toInt

def imm (i : Int) : String := s!"#{i}"

def hexN (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def reg (w : RegWidth) : Reg → String
  | .gpr i => (match w with | .W64 => "x" | .W32 => "w") ++ toString i.toNat
  | .sp => match w with | .W64 => "sp" | .W32 => "wsp"
  | .xzr => match w with | .W64 => "xzr" | .W32 => "wzr"

def x : Reg → String := reg .W64

def cond : CondCode → String
  | .EQ => "eq" | .NE => "ne" | .CS => "hs" | .CC => "lo"
  | .MI => "mi" | .PL => "pl" | .VS => "vs" | .VC => "vc"
  | .HI => "hi" | .LS => "ls" | .GE => "ge" | .LT => "lt"
  | .GT => "gt" | .LE => "le" | .AL => "al" | .NV => "nv"

def shift : ShiftType → String
  | .LSL => "lsl" | .LSR => "lsr" | .ASR => "asr" | .ROR => "ror"

def ext : ExtendType → String
  | .UXTB => "uxtb" | .UXTH => "uxth" | .UXTW => "uxtw" | .UXTX => "uxtx"
  | .SXTB => "sxtb" | .SXTH => "sxth" | .SXTW => "sxtw" | .SXTX => "sxtx"

/-- The index register of a register-offset address or an extended operand: `w` for the 32-bit
    extends, else `x`. -/
def extReg (e : ExtendType) (r : Reg) : String :=
  match e with
  | .UXTX | .SXTX => x r
  | _ => reg .W32 r

def addr : AddrMode → String
  | .Offset b o | .UnscaledOffset b o =>
    if int64 o = 0 then s!"[{x b}]" else s!"[{x b}, {imm (int64 o)}]"
  | .PreIndex b o => s!"[{x b}, {imm (int64 o)}]!"
  | .PostIndex b o => s!"[{x b}], {imm (int64 o)}"
  | .RegOffset b i e a =>
    -- `lsl` for the 64-bit unsigned extend, as LLVM spells it
    let es := match e with | .UXTX => "lsl" | _ => ext e
    if a = 0 then
      (match e with
       | .UXTX => s!"[{x b}, {x i}]"
       | _ => s!"[{x b}, {extReg e i}, {es}]")
    else s!"[{x b}, {extReg e i}, {es} #{a}]"

def unscaled : AddrMode → Bool
  | .UnscaledOffset .. => true
  | _ => false

def addSub : AddSubOp → String
  | .ADD => "add" | .ADDS => "adds" | .SUB => "sub" | .SUBS => "subs"

def logical : LogicalOp → String
  | .AND => "and" | .BIC => "bic" | .ORR => "orr" | .ORN => "orn"
  | .EOR => "eor" | .EON => "eon" | .ANDS => "ands" | .BICS => "bics"

/-- The mnemonic and the register width of a single-register load. -/
def ldrName (w : RegWidth) (sz : MemWidth) (signed : Bool) (u : Bool) : String × RegWidth :=
  let p := if u then "ldur" else "ldr"
  match sz, signed with
  | .B8, false => (p ++ "b", .W32)
  | .H16, false => (p ++ "h", .W32)
  | .W32, false => (p, .W32)
  | .X64, _ => (p, .W64)
  | .B8, true => (p ++ "sb", w)
  | .H16, true => (p ++ "sh", w)
  | .W32, true => (p ++ "sw", .W64)

def strName (sz : MemWidth) (u : Bool) : String × RegWidth :=
  let p := if u then "stur" else "str"
  match sz with
  | .B8 => (p ++ "b", .W32)
  | .H16 => (p ++ "h", .W32)
  | .W32 => (p, .W32)
  | .X64 => (p, .W64)

def print : Instr → Option String
  | .adr page rd off =>
    some s!"{if page then "adrp" else "adr"} {x rd}, {imm (int64 off)}"
  | .addSubImm w op rd rn i sh =>
    some (s!"{addSub op} {reg w rd}, {reg w rn}, #{i.toNat}" ++ (if sh then ", lsl #12" else ""))
  | .logicalImm w op rd rn m =>
    let m := match w with | .W64 => m.toNat | .W32 => m.toNat % 2 ^ 32
    some s!"{logical op} {reg w rd}, {reg w rn}, #{hexN m}"
  | .moveWide w op rd i hw =>
    let n := match op with | .MOVN => "movn" | .MOVZ => "movz" | .MOVK => "movk"
    some s!"{n} {reg w rd}, #{i.toNat}, lsl #{hw}"
  | .bitfield w op rd rn r s =>
    let n := match op with | .SBFM => "sbfm" | .BFM => "bfm" | .UBFM => "ubfm"
    some s!"{n} {reg w rd}, {reg w rn}, #{r}, #{s}"
  | .extr w rd rn rm lsb => some s!"extr {reg w rd}, {reg w rn}, {reg w rm}, #{lsb}"
  | .b off => some s!"b {imm (int64 off)}"
  | .bl off => some s!"bl {imm (int64 off)}"
  | .bCond c off => some s!"b.{cond c} {imm (int64 off)}"
  | .cbz w nz rt off => some s!"{if nz then "cbnz" else "cbz"} {reg w rt}, {imm (int64 off)}"
  | .tbz w nz rt bit off =>
    some s!"{if nz then "tbnz" else "tbz"} {reg w rt}, #{bit}, {imm (int64 off)}"
  | .br rn => some s!"br {x rn}"
  | .blr rn => some s!"blr {x rn}"
  | .ret rn => some s!"ret {x rn}"
  | .nop => some "nop"
  | .system halt i => some s!"{if halt then "brk" else "svc"} #{i.toNat}"
  | .udf i => some s!"udf #{i.toNat}"
  | .logicalShift w op rd rn rm sh a =>
    some s!"{logical op} {reg w rd}, {reg w rn}, {reg w rm}, {shift sh} #{a}"
  | .addSubShift w op rd rn rm sh a =>
    some s!"{addSub op} {reg w rd}, {reg w rn}, {reg w rm}, {shift sh} #{a}"
  | .addSubExt w op rd rn rm e a =>
    let rmS := match w with | .W32 => reg .W32 rm | .W64 => extReg e rm
    some s!"{addSub op} {reg w rd}, {reg w rn}, {rmS}, {ext e} #{a}"
  | .addSubCarry w op rd rn rm =>
    let n := match op with | .ADD => "adc" | .ADDS => "adcs" | .SUB => "sbc" | .SUBS => "sbcs"
    some s!"{n} {reg w rd}, {reg w rn}, {reg w rm}"
  | .condCompareReg w sub rn rm nzcv c =>
    some s!"{if sub then "ccmp" else "ccmn"} {reg w rn}, {reg w rm}, #{nzcv.toNat}, {cond c}"
  | .condCompareImm w sub rn i nzcv c =>
    some s!"{if sub then "ccmp" else "ccmn"} {reg w rn}, #{i.toNat}, #{nzcv.toNat}, {cond c}"
  | .condSelect w op rd rn rm c =>
    let n := match op with | .CSEL => "csel" | .CSINC => "csinc" | .CSINV => "csinv" | .CSNEG => "csneg"
    some s!"{n} {reg w rd}, {reg w rn}, {reg w rm}, {cond c}"
  | .dataProc1 w op rd rn =>
    let n := match op, w with
      | .RBIT, _ => "rbit" | .REV16, _ => "rev16" | .REV32, _ => "rev32"
      | .REV, _ => "rev" | .CLZ, _ => "clz" | .CLS, _ => "cls"
    some s!"{n} {reg w rd}, {reg w rn}"
  | .dataProc2 w op rd rn rm =>
    let n := match op with
      | .UDIV => "udiv" | .SDIV => "sdiv" | .LSLV => "lslv" | .LSRV => "lsrv"
      | .ASRV => "asrv" | .RORV => "rorv"
    some s!"{n} {reg w rd}, {reg w rn}, {reg w rm}"
  | .crc32 c sz rd rn rm =>
    let n := match sz with | .B8 => "b" | .H16 => "h" | .W32 => "w" | .X64 => "x"
    let m := match sz with | .X64 => reg .W64 rm | _ => reg .W32 rm
    some s!"crc32{if c then "c" else ""}{n} {reg .W32 rd}, {reg .W32 rn}, {m}"
  | .dataProc3 w op rd rn rm ra =>
    match op with
    | .MADD => some s!"madd {reg w rd}, {reg w rn}, {reg w rm}, {reg w ra}"
    | .MSUB => some s!"msub {reg w rd}, {reg w rn}, {reg w rm}, {reg w ra}"
    | .SMADDL => some s!"smaddl {x rd}, {reg .W32 rn}, {reg .W32 rm}, {x ra}"
    | .SMSUBL => some s!"smsubl {x rd}, {reg .W32 rn}, {reg .W32 rm}, {x ra}"
    | .UMADDL => some s!"umaddl {x rd}, {reg .W32 rn}, {reg .W32 rm}, {x ra}"
    | .UMSUBL => some s!"umsubl {x rd}, {reg .W32 rn}, {reg .W32 rm}, {x ra}"
    | .SMULH => some s!"smulh {x rd}, {x rn}, {x rm}"
    | .UMULH => some s!"umulh {x rd}, {x rn}, {x rm}"
  | .ldr w sz signed rt a =>
    let (n, rw) := ldrName w sz signed (unscaled a)
    some s!"{n} {reg rw rt}, {addr a}"
  | .ldrLit w signed rt off =>
    some s!"{if signed then "ldrsw" else "ldr"} {reg (if signed then .W64 else w) rt}, {imm (int64 off)}"
  | .str sz rt a =>
    let (n, rw) := strName sz (unscaled a)
    some s!"{n} {reg rw rt}, {addr a}"
  | .ldp w signed r1 r2 a =>
    let rw := if signed then RegWidth.W64 else w
    some s!"{if signed then "ldpsw" else "ldp"} {reg rw r1}, {reg rw r2}, {addr a}"
  | .stp w r1 r2 a => some s!"stp {reg w r1}, {reg w r2}, {addr a}"
  | _ => none

/-- An extension instruction in LLVM's syntax (`sdot v0.4s, v1.16b, v2.4b[3]`). -/
def printExt : NoCompiler.A64.Ext.Instr → String
  | .dot d =>
    let v (r : BitVec 5) (t : String) := s!"v{r.toNat}.{t}"
    let (dt, nt) := if d.q then ("4s", "16b") else ("2s", "8b")
    let mt := match d.index with
      | none => if d.q then "16b" else "8b"
      | some i => s!"4b[{i.val}]"
    s!"{if d.unsigned then "udot" else "sdot"} {v d.rd dt}, {v d.rn nt}, {v d.rm mt}"

end A64Exec.Print
