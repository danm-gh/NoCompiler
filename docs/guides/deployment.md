# Deployment: from a function theorem to a process

A function theorem (`VerifiedImg`, `Meets`, `PartialEquiv`) assumes the code is in memory
(`Code.Loaded`) and nothing writable overlaps it (`Protected`). The deployment layer proves those
facts from an ELF file and a process-start model, so a replacement theorem can be stated from
launch to exit.

| Topic | Page |
| --- | --- |
| ELF image layer (ISA-free): segments, permissions, bytes | [deployment/elf-image.md](../deployment/elf-image.md) |
| ELF entry, coverage of the startup path | [deployment/elf-entry.md](../deployment/elf-entry.md) |
| Coupled `execve` handoffs: both processes from the same input (RV64, AArch64 static `ET_EXEC`) | [deployment/coupled.md](../deployment/coupled.md) |
| AArch64 typed replacement from Linux startup | [deployment/a64-typed-replacement.md](../deployment/a64-typed-replacement.md) |
| Cortex-M startup from a linked ELF32 | [deployment/thumb-reset.md](../deployment/thumb-reset.md), [deployment/thumb-startup.md](../deployment/thumb-startup.md) |

The command is `nocompiler replace prove ORIG.elf:FUNC CANDIDATE` ([CLI](cli.md),
[specification](../specification/replacement.md)). Its report lists the assumptions left; the
deployment ones (`Linux.Coupled`, the layout choice) are hypotheses about how the two processes
are launched.
