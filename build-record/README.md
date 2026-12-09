# Record of the development-tree verification of 2026-12-09

This is the record of a module-by-module run in the author's development tree (macOS, one Lean process at a time,
Lean 4.30.0). It is **not** the record of a clean rebuild on GitHub Actions; that has not been done yet.

- `ledger.txt`: one line per module the driver compiled (4,383 lines: 4,380 modules of the closure and the 3 `Corrupt`
  controls), source **SHA-1**, seconds, peak resident bytes, time of day. Seven base modules and `CoveringAtInfinity` /
  `CoveringEffective` have no line (built earlier).
- `drive-excerpt.log`: the driver's lines for each statement (`DONE statement`, which prints the axioms of `Cert<X>.stmt`),
  the control incident, the restart at 13:42, `FINAL` and `driver finished`. File paths of the research tree were shortened.
- `axioms.txt`: the 37 `#print axioms` lines printed by the last module (`FINAL`), among them `RiffordN5.searchStatements`
  and `RiffordN5.riffordN_five`: `propext`, `Classical.choice`, `Quot.sound`.
- `FULL.md`: the working note of the run. Its first lines (status "run launched, not yet verified", the check and resume
  commands) are as of the launch and are out of date; the result is in `drive-excerpt.log` and `axioms.txt`.
  It describes the changes since the pilot, the control incident (11:30) and the `Asm.lean` deviation (13:22).
- `negative-controls/`: `certcheck.log` (the independent evaluation of the certificates and of the corrupted variants
  by a separate Rust program; the first line group of each statement), and the build output and time of the three
  control modules `CertL100.Corrupt`, `CertSlab1.Corrupt`, `CertWA.Corrupt` (each compiled, which means the checker
  rejects the corrupted certificates). The log of the first, failed L100 control attempt was overwritten by the repeat
  and is not kept; the driver lines about it are in `drive-excerpt.log`.
