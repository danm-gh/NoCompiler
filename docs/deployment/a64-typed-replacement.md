# AArch64 typed replacement from Linux startup

The Lean certificate in [L4MainA64.lean](../../lean/RelTests/L4MainA64.lean)
binds both static ELF files, checks that the loader images agree outside
the `bump` replacement slot, and applies the typed whole-program replacement
proof to two separately constructed Linux entry states. The program reaches
its modeled exit through SVC.

From the repository root, rebuild the static fixture pair with Clang and
LLD using [examples/deploy/build.sh](../../examples/deploy/build.sh). The
script also rebuilds the other deployment fixtures in that directory.
To check the certificate against the committed ELFs, run:

```sh
cd lean
LEAN_NUM_THREADS=2 nc-lean -t 5400 -- lake build RelTests.L4MainA64
```

The target prints the axioms of `l4` and `candidateHw`. `l4` proves loaded
code on both sides, candidate safety and termination, and refinement of
final outcomes under legal coupled handoffs with equal auxiliary vectors.
`candidateHw` lifts candidate safety and termination to native hardware
steps under an explicit `A64.Adequacy.HandlerOk` contract for SVC.

To use the same certificate assembly with a different pair, supply the two
`codeCheck` results, the `Elf.sameOutside` result, the common entry address,
and a checked L3 replacement theorem for the program domains to
`LinuxA64.composeInPlace`. Its outcome is the L3 theorem's original
predicate on the two actual Linux initial states. For the native execution
statement, `LinuxA64.checkedHardware` accepts verified typed evidence,
its precondition and memory obligations, and the SVC contract. The
`nocompiler equiv prove` on the two ELF files emits the function-scope certificate bound to them.

## Check a certificate against two input files

Pass the raw ELF paths and the name of a built Lean module (the ISA comes from the ELF;
`verify` and `--a64-l4` are old spellings):

```sh
nocompiler equiv prove --scope deployment examples/deploy/a64-main_l.elf examples/deploy/a64-main_r.elf \
  --certificate RelTests.L4MainA64
```

The module exports `MODULE.certificate` using
`LinuxA64.ReplacementCertificate`. The certificate contains the parsed images,
typed program checks for both images, and the checked L3 replacement result.
The command checks that the certificate's indices are the exact ELF bytes
provided on the command line. It writes the Lean theorem and its input snapshots
to the reported artifact directory. A successful result has status
`verified-l4` and lists the coupled launch, auxiliary-vector equality and
legal handoff premises. Its `hardware` entry names the candidate execution
theorem and lists the SVC contract, mapped application permissions and
protection of the loaded code as premises.
