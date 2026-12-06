import NoCompiler.Rel.Symbolic.Arith
import Std.Data.HashMap

/-
An SMT solver as the inference's refutation oracle (untrusted).

Inference checks many candidate certificates; each check asks the arithmetic many questions.
The checker's own procedure (Presburger over the integers, `refutes`) is what the final check
uses; during inference the same questions go to an SMT solver over bit-vectors (cvc5, QF_BV),
which answers them in milliseconds. A wrong answer can only make inference propose a
certificate the final check rejects.

Literals become QF_BV formulas with the machine's meaning of each operation; what is not
translated (loads, memories, the 32-bit and one-operand operations, …) becomes an uninterpreted
constant per distinct term, which only weakens the query (an `unsat` stays an `unsat` of the
real meaning).

The solver is one `cvc5 --incremental` process (`REL_SMT`, default `~/.local/opt/cvc5/cvc5`),
each query in its own `push`/`pop`; without it, or on any error, the answer is `refutes`'.
-/
namespace NoCompiler.Rel

structure SmtState where
  atoms : List (Tm × String) := []
  decls : List String := []

abbrev SM := StateM SmtState

def hexDigits (n : Nat) (w : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (w - s.length) '0') ++ s

def bvLit (w : Word) : String := "#x" ++ hexDigits w.toNat 16

def smtAtom (t : Tm) (sort : String) : SM String := do
  let st ← get
  match st.atoms.lookup t with
  | some n => pure n
  | none =>
    let n := s!"a{st.atoms.length}"
    set { st with atoms := (t, n) :: st.atoms,
                  decls := s!"(declare-fun {n} () {sort})" :: st.decls }
    pure n

def bv64 : String := "(_ BitVec 64)"

mutual
/-- A word term. -/
partial def smtW : Tm → SM String
  | .var i => smtAtom (.var i) bv64
  | .hv s r => smtAtom (.hv s r) bv64
  | .lit w => pure (bvLit w)
  | .rop op a b => do
    let x ← smtW a
    let y ← smtW b
    let sh := s!"(bvand {y} #x000000000000003f)"
    let one := bvLit 1
    let zero := bvLit 0
    match op with
    | .add => pure s!"(bvadd {x} {y})"
    | .sub => pure s!"(bvsub {x} {y})"
    | .mul => pure s!"(bvmul {x} {y})"
    | .and => pure s!"(bvand {x} {y})"
    | .or => pure s!"(bvor {x} {y})"
    | .xor => pure s!"(bvxor {x} {y})"
    | .sll => pure s!"(bvshl {x} {sh})"
    | .srl => pure s!"(bvlshr {x} {sh})"
    | .sra => pure s!"(bvashr {x} {sh})"
    | .slt => pure s!"(ite (bvslt {x} {y}) {one} {zero})"
    | .sltu => pure s!"(ite (bvult {x} {y}) {one} {zero})"
    | .max => pure s!"(ite (bvslt {x} {y}) {y} {x})"
    | .min => pure s!"(ite (bvslt {x} {y}) {x} {y})"
    | .maxu => pure s!"(ite (bvult {x} {y}) {y} {x})"
    | .minu => pure s!"(ite (bvult {x} {y}) {x} {y})"
    | .andn => pure s!"(bvand {x} (bvnot {y}))"
    | .orn => pure s!"(bvor {x} (bvnot {y}))"
    | .xnor => pure s!"(bvnot (bvxor {x} {y}))"
    | .sh1add => pure s!"(bvadd (bvshl {x} {one}) {y})"
    | .sh2add => pure s!"(bvadd (bvshl {x} {bvLit 2}) {y})"
    | .sh3add => pure s!"(bvadd (bvshl {x} {bvLit 3}) {y})"
    | .divu => pure s!"(ite (= {y} {zero}) {bvLit (-1)} (bvudiv {x} {y}))"
    | .remu => pure s!"(ite (= {y} {zero}) {x} (bvurem {x} {y}))"
    | _ => smtAtom (.rop op a b) bv64
  | .sh op a n => do
    let x ← smtW a
    let k := bvLit (BitVec.ofNat 64 (n % 64))
    match op with
    | .slli => pure s!"(bvshl {x} {k})"
    | .srli => pure s!"(bvlshr {x} {k})"
    | .srai => pure s!"(bvashr {x} {k})"
    | _ => smtAtom (.sh op a n) bv64
  | .b2w c => do
    let b ← smtB c
    pure s!"(ite {b} {bvLit 1} {bvLit 0})"
  | .ite c a b => do
    let k ← smtB c
    let x ← smtW a
    let y ← smtW b
    pure s!"(ite {k} {x} {y})"
  | t => smtAtom t bv64

/-- A condition. -/
partial def smtB : Tm → SM String
  | .blit b => pure (if b then "true" else "false")
  | .br op a b => do
    let x ← smtW a
    let y ← smtW b
    pure <| match op with
      | .beq => s!"(= {x} {y})"
      | .bne => s!"(distinct {x} {y})"
      | .blt => s!"(bvslt {x} {y})"
      | .bge => s!"(bvsge {x} {y})"
      | .bltu => s!"(bvult {x} {y})"
      | .bgeu => s!"(bvuge {x} {y})"
  | .bnot c => do
    let b ← smtB c
    pure s!"(not {b})"
  | .ite c a b => do
    let k ← smtB c
    let x ← smtB a
    let y ← smtB b
    pure s!"(ite {k} {x} {y})"
  | t => smtAtom t "Bool"
end

/-- The query that the literals are contradictory, in its own scope. -/
def smtScript (L : List (Tm × Bool)) : String :=
  let (asserts, st) := (L.mapM fun (t, b) => do
    let f ← smtB t
    pure (cond b s!"(assert {f})" s!"(assert (not {f}))")).run {}
  "(push 1)\n" ++ "\n".intercalate st.decls.reverse ++ "\n" ++ "\n".intercalate asserts ++
    "\n(check-sat)\n(pop 1)\n"

/-! ## The solver process -/

abbrev SmtChild := IO.Process.Child ⟨.piped, .piped, .null⟩

initialize smtSolver : IO.Ref (Option SmtChild) ← IO.mkRef none
initialize smtDisabled : IO.Ref Bool ← IO.mkRef false

def smtPath : IO String := do
  match (← IO.getEnv "REL_SMT") with
  | some p => pure p
  | none => pure "z3"

def smtStart : IO SmtChild := do
  let p ← smtPath
  let args : Array String :=
    if p.endsWith "z3" then #["-in", "-smt2", "-t:3000"]
    else #["--lang", "smt2", "--incremental", "-q", "--tlimit-per=3000"]
  let cfg : IO.Process.SpawnArgs :=
    { cmd := p, args := args, stdin := .piped, stdout := .piped, stderr := .null }
  let c ← IO.Process.spawn cfg
  c.stdin.putStr "(set-logic QF_BV)\n"
  c.stdin.flush
  pure c

/-- `some true`: unsat (refuted); `some false`: sat or unknown; `none`: no solver. -/
def smtRefute (L : List (Tm × Bool)) : IO (Option Bool) := do
  if ← smtDisabled.get then return none
  try
    let c ← match ← smtSolver.get with
      | some c => pure c
      | none => do
        let c ← smtStart
        smtSolver.set (some c)
        pure c
    let q := smtScript L
    if let some f := (← IO.getEnv "REL_SMT_LOG") then
      IO.FS.withFile f .append fun h => h.putStr (q ++ "; ---\n")
    c.stdin.putStr q
    c.stdin.flush
    let line ← c.stdout.getLine
    match (line.replace "\n" "").replace "\r" "" with
    | "unsat" => pure (some true)
    | "sat" | "unknown" => pure (some false)
    | _ => smtDisabled.set true; pure none
  catch _ =>
    smtDisabled.set true
    pure none

/-! ## Memoised refutation -/

partial def hashTm : Tm → UInt64
  | .var i => mixHash 1 (hash i)
  | .hv s r => mixHash 2 (mixHash (hash s) (hash r))
  | .lit w => mixHash 3 (hash w.toNat)
  | .rop op a b => mixHash (mixHash 4 (hash (reprStr op))) (mixHash (hashTm a) (hashTm b))
  | .rwop op a b => mixHash (mixHash 5 (hash (reprStr op))) (mixHash (hashTm a) (hashTm b))
  | .uop op a => mixHash (mixHash 6 (hash (reprStr op))) (hashTm a)
  | .sh op a n => mixHash (mixHash 7 (hash (reprStr op))) (mixHash (hashTm a) (hash n))
  | .shw op a n => mixHash (mixHash 8 (hash (reprStr op))) (mixHash (hashTm a) (hash n))
  | .ld op m a => mixHash (mixHash 9 (hash (reprStr op))) (mixHash (hashTm m) (hashTm a))
  | .b2w c => mixHash 10 (hashTm c)
  | .blit b => mixHash 11 (hash b)
  | .br op a b => mixHash (mixHash 12 (hash (reprStr op))) (mixHash (hashTm a) (hashTm b))
  | .bnot c => mixHash 13 (hashTm c)
  | .ite c a b => mixHash 14 (mixHash (hashTm c) (mixHash (hashTm a) (hashTm b)))
  | .mvar j => mixHash 15 (hash j)
  | .st w m a v => mixHash (mixHash 16 (hash w)) (mixHash (hashTm m) (mixHash (hashTm a) (hashTm v)))
  | .uf k a b c => mixHash (mixHash 17 (hash k)) (mixHash (hashTm a) (mixHash (hashTm b) (hashTm c)))

instance : Hashable Tm := ⟨hashTm⟩

initialize refMemo : IO.Ref (Std.HashMap (List (Tm × Bool)) Bool) ← IO.mkRef {}

/-- The SMT solver when `REL_SMT` names one, else the checker's own procedure; remembered (the
    inference asks the same questions many times: samples, candidate checks, minimisation). -/
def refuteInfer (L : List (Tm × Bool)) : IO Bool := do
  if let some b := (← refMemo.get)[L]? then return b
  let b ← match ← IO.getEnv "REL_SMT" with
    | some _ => do
      match ← smtRefute L with
      | some b => pure b
      | none => pure (refutes L)
    | none => pure (refutes L)
  refMemo.modify (·.insert L b)
  pure b

unsafe def refutesSMTImpl (L : List (Tm × Bool)) : Bool :=
  match unsafeIO (refuteInfer L) with
  | .ok b => b
  | _ => refutes L

/-- Refutation for inference (memoised; the SMT solver when `REL_SMT` is set). -/
@[implemented_by refutesSMTImpl]
def refutesSMT (L : List (Tm × Bool)) : Bool := refutes L

/-- The arithmetic decisions inference makes. -/
def decInfer : Path → Tm → Option Bool := decArithWith refutesSMT

end NoCompiler.Rel
