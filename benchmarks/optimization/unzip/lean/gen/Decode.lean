import Unzip.Code
/-! Print the decoded words of crc32 in both images (`gen/decoded.txt`):
    `lake env lean ../benchmarks/optimization/unzip/lean/gen/Decode.lean > …/gen/decoded.txt`. -/
open NoCompiler NoCompiler.Unzip.Code
def show1 (c : Code) (k : Nat) : String :=
  s!"{k}: {Std.Format.pretty (repr (A64.instrAt c (base + BitVec.ofNat 64 (4*k)))) 100000}"
#eval IO.println (String.intercalate "\n" ((List.range 73).map (show1 codeL)))
#eval IO.println "----"
#eval IO.println (String.intercalate "\n" ((List.range 30).map (show1 codeR)))
