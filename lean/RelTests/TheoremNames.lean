import NoCompiler.Rel.Replacement.Composition.L3
import NoCompiler.Rel.Replacement.Mixed
import NoCompiler.Deployment.LinuxReplacementA64

/-! The descriptive theorem names are the L-level results, with the same statements. -/
open NoCompiler

example : type_of% @Rel.Replace.Safe.contextualReplacement =
    type_of% @Rel.Replace.Safe.replaces_of_relSim := rfl
example : type_of% @Rel.Replace.Safe.contextualReplacement_of_ctx =
    type_of% @Rel.Replace.Safe.replaces_of_ctx := rfl
example : type_of% @Rel.ReplaceMixed.wholeProgramRefinement =
    type_of% @Rel.ReplaceMixed.refineMR := rfl
example : type_of% @Rel.ReplaceMixed.wholeProgramRefinement_noFp =
    type_of% @Rel.ReplaceMixed.refineM := rfl
example : type_of% @Deployment.LinuxA64.ReplacementCertificate.processRefinement =
    type_of% @Deployment.LinuxA64.ReplacementCertificate.sound := rfl
