import NoCompiler.Rel.Replacement.Checker.Adapter
import NoCompiler.Rel.Replacement.Checker.Gen
import NoCompiler.Rel.Replacement.Checker.GenAArch64
import NoCompiler.Rel.Replacement.Composition.Congr
import NoCompiler.Rel.Replacement.Composition.CongrRV64
import NoCompiler.Rel.Replacement.Composition.L3
import NoCompiler.Rel.Replacement.Composition.Safe
import NoCompiler.Rel.Replacement.Composition.SafeRV64
import NoCompiler.Rel.Replacement.Context
import NoCompiler.Rel.Replacement.Context.AArch64
import NoCompiler.Rel.Replacement.Context.RV64
import NoCompiler.Rel.Replacement.Context.Seg
import NoCompiler.Rel.Replacement.Mixed
import NoCompiler.Rel.Replacement.Mixed.AArch64
import NoCompiler.Rel.Replacement.Mixed.AArch64Elf
import NoCompiler.Rel.Replacement.Mixed.AArch64Scan
import NoCompiler.Rel.Replacement.Mixed.OutOfPlace
import NoCompiler.Rel.Replacement.Mixed.Addr
import NoCompiler.Rel.Replacement.Mixed.Cfi
import NoCompiler.Rel.Replacement.Mixed.Dead
import NoCompiler.Rel.Replacement.Mixed.DeadStack
import NoCompiler.Rel.Replacement.Mixed.DeadStackScan
import NoCompiler.Rel.Replacement.Mixed.DeadX
import NoCompiler.Rel.Replacement.Mixed.DeadEntry
import NoCompiler.Rel.Replacement.Mixed.DeadHand
import NoCompiler.Rel.Replacement.Mixed.Instance
import NoCompiler.Rel.Replacement.Mixed.DefBinary
import NoCompiler.Rel.Replacement.Mixed.Elf
import NoCompiler.Rel.Replacement.Mixed.Entry
import NoCompiler.Rel.Replacement.Mixed.Generic
import NoCompiler.Rel.Replacement.Mixed.L4
import NoCompiler.Rel.Replacement.Mixed.Miss
import NoCompiler.Rel.Replacement.Mixed.Multi
import NoCompiler.Rel.Replacement.Mixed.MultiElf
import NoCompiler.Rel.Replacement.Mixed.Safe
import NoCompiler.Rel.Replacement.Mixed.Scan
import NoCompiler.Rel.Replacement.Mixed.Sites
import NoCompiler.Rel.Replacement.Mixed.Sys
import NoCompiler.Rel.Replacement.Mixed.Thumb
import NoCompiler.Rel.Replacement.RV64.InPlace
import NoCompiler.Rel.Replacement.RV64.Untyped
import NoCompiler.Rel.Replacement.Spec

/-!
`NoCompiler.Rel.Replacement`: replacement of code regions (docs/specification/replacement.md): the
meaning (`Rel.Replacement.Spec`), composition (L3), the context checker, the mixed-machine
whole-program results and their checker adapters. Formerly `NoCompiler/Replacement/`; the old
module names are shims. (This module name was a shim for `Replacement.Spec`; it now imports the
whole family, which includes it.)
-/
