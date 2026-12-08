import RelTests.EntryZone
import NoCompiler.Rel.Replacement.Checker.Adapter

/-!
Positive adapter test (docs/specification/replacement.md): the checked RV64 pair of `RelTests/EntryZone`
(`examples/rel/zone_{l,r}.s`: the same function with its spill slot moved, the right entry memory
free to differ below `sp`) as a `Core.RegionRefines`, from its certificates only.
-/
namespace RelTests.ReplaceAdapter
open NoCompiler NoCompiler.Rel RelTests.EntryZone

theorem zone_region (T : Typed.TokEnv) :
    Core.RegionRefines (Step codeL Perm.top) (Step codeR Perm.top) (inDom DL) (inDom DR)
      (typedZContract fnL fnR cert T) :=
  regionRefines_of_typedZ chkL chkR rfl rfl (by decide) (by decide) rel_ok tab_ok pre_ok uni_ok
    weaker_ok memfree_ok

end RelTests.ReplaceAdapter
