# Lean 4 verification of N_5 = 2 in Rifford's covering problem

Lean 4 sources, build record and clean-rebuild tooling. Author: Vico Bonfioli (GitHub: ElVec1o). Licence: CC-BY-4.0.
Not peer reviewed.

## Status (read this first)

**Kernel-verified in the development tree on 2026-12-09 (module-by-module, one build per module, standard axioms
only, ledger included). A full clean rebuild on GitHub Actions is in preparation and not yet done; this repository
does not yet claim end-to-end reproducibility.**

The workflow in `.github/workflows/n5-clean-rebuild.yml` exists but has not been run. When it has been run, this
section will be updated with the run link.

## What is verified

All of the following is in the closure of `LRSpectrumFull.RiffordN5.Final` (4,387 modules in `RiffordN5/`, plus
`CoveringAtInfinity` and `CoveringEffective`; the import closure was recomputed from the `import` lines, nothing else
outside Mathlib is imported).

- The 21 chain-search statements: `RiffordN5.CertL000 ... CertL122` (8 statements for three runners),
  `CertWA`, `CertWE` (two phase statements) and `CertSlab0 ... CertSlab10` (11 zero-phase slabs). Each is a theorem
  `RiffordN5.Cert<X>.stmt`, proved by kernel evaluation (`decide +kernel`) of a finite certificate tree against a
  verified checker; the checker's soundness is proved in `Check.lean`, `CheckSound.lean`, `ZeroSound.lean`,
  `PhaseSound.lean`, `Cluster.lean`, `Multi.lean`.
- `RiffordN5.searchStatements` (all 21 together) and, in `lean/LRSpectrumFull/RiffordN5/Final.lean`,

      theorem riffordN_five : riffordN 5 = 2

  with `#print axioms`: `propext`, `Classical.choice`, `Quot.sound` (no others). `riffordN` is defined in
  `CoveringAtInfinity.lean`. The reduction from `riffordN 5` to the search statements, the lower bound
  `2 <= riffordN d` (`two_le_riffordN`) and "Lemma M" (`Multi.lean`) are in Lean (`CoveringAtInfinity.lean`,
  `CoveringEffective.lean`, `Main.lean`).
- The axiom lines of the original run are in `build-record/axioms.txt` (37 theorems, all standard).
- No `sorry`, `native_decide`, `ofReduceBool` or added `axiom` in any shipped file (text scan with comments removed,
  `scripts/ci/verify.py scan`, run on the extracted tree: 4,392 files).

## What is NOT verified here

- The certificate streams as they appear in the accompanying paper, and the translation of the covering statement into
  runner form (lonely-runner language). Only the Lean statement `riffordN 5 = 2` is covered.
- N_6 and any larger case.
- The generator of the certificates (a Rust program of the research archive) and the independent search code are not in
  this repository. The soundness theorems do not use them: the certificates are plain data that the verified checker
  evaluates. The generator matters only for how the data was obtained.
- The docstring of `Main.lean` still describes the search statements as a hypothesis; that text is stale. `Final.lean`
  discharges the hypothesis with the 21 theorems.
- No human referee has read the sources. A formal statement was compared with the paper only by AI sessions.

## Deviations from a clean run (reported, not hidden)

1. **Not one clean build.** The check was run in the development tree, `lake`-managed, one module per build, driven by a
   serial script (`build-record/drive-excerpt.log`, `build-record/ledger.txt`). Mathlib was prebuilt. The
   repository's own `lean/` project was not built end to end.
2. **Control incident (2026-12-09, 11:30).** The first negative control for `L100` ("constraint index changed, c+1")
   was accepted by the checker. Cause: the perturbed certificate was itself valid (two identical forms; independently
   evaluated by a separate Rust program). No invalid certificate was accepted. The controls were replaced by
   corruptions that were first checked to be invalid (multiplier + 1000, index replaced, index out of range, empty
   certificate, truncated tree), the run was restarted at 11:32. Details: `build-record/FULL.md`,
   `build-record/negative-controls/certcheck.log`. A "control" here is a module `Cert<X>.Corrupt` that compiles only
   if the checker rejects the corrupted certificates; it is a rejection test, not a statement of the main result.
3. **`Asm.lean` assembly fix (13:22).** `CertSlab9.A1` failed (maximum recursion depth, then heartbeats) with the
   `simp`/`rcases` assembly form. A new module `Asm.lean` (`allSound_nil`, `allSound_cons`) replaces it by a linear
   term; each A module sets `maxRecDepth 100000` and `maxHeartbeats 1000000` (resource limits only). No statement was
   weakened. 58 A modules were rewritten in place after emission; 10 A modules that were already built (`L100`, `Slab1`,
   `WA` groups 0 to 6, `Slab9.A0`) kept the older form. The shipped sources are the bytes of the run; a regenerated tree
   would differ in those modules.
4. **Ledger hashes.** The original ledger (`build-record/ledger.txt`) records the **SHA-1** of each source (40 hex
   digits), seconds and peak memory, 4,383 lines. The manifest `SOURCES.sha256` is **SHA-256**, computed afterwards from
   the same files; the SHA-1 of every non-control source was checked equal to the ledger entry (0 mismatches). The
   seven base modules `Asm, Check, CheckSound, Cluster, Multi, Rules, ZeroSound`, `CoveringAtInfinity` and
   `CoveringEffective` were built by `lake` outside the driver and have no ledger line. The statement-level driver was restarted at
   13:42 and skipped modules already in the ledger.
5. **Oleans are not compared across machines.** A future CI run produces its own ledger (SHA-256 of source and olean);
   that is a new record, not a bit comparison with the Mac run.

Run summary from the ledger: 9.09 h summed module time on one Lean process (Apple silicon), peak resident memory 6.3 GiB
(`CertWE.A7`), the last module `Final` 200 s and 3.8 GiB. Driver wall time 9.6 h (11:28 to 21:02).

## Layout

| path | content |
|---|---|
| `lean/` | Lake project (Lean v4.30.0, Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f`); the base modules, `Final`, `CoveringAtInfinity`, `CoveringEffective` and three `Corrupt` controls as plain files; library name `LRSpectrumFull`, module names `LRSpectrumFull.RiffordN5.*` |
| `src-archives/` | 21 archives `Cert<X>.tar.zst` (4,376 generated modules, 141 MB in all, each below 100 MB) and `ARCHIVES.sha256` |
| `SOURCES.sha256` | SHA-256 of the 4,387 modules of `RiffordN5/` (without the `Corrupt` controls) |
| `SOURCES_EXTRA.sha256` | SHA-256 of `CoveringAtInfinity`, `CoveringEffective` and the three `Corrupt` controls |
| `scripts/ci/` | `extract_sources.py`, `plan.py` (shards), `build.sh`, `setup.sh`, `verify.py`, `neg.sh` |
| `.github/workflows/n5-clean-rebuild.yml` | clean rebuild on GitHub Actions, `workflow_dispatch` only, modes `pilot` and `full` |
| `build-record/` | ledger, excerpt of the driver log, axiom lines, `FULL.md` (working note of the run), negative-control logs |

Unpacked, the sources are 2.5 GB (mostly generated hexadecimal data).

## How to verify the sources

    python3 scripts/ci/extract_sources.py --all     # needs zstd and tar; unpacks into lean/ (2.5 GB), then checks
                                                    # every file against SOURCES.sha256 and SOURCES_EXTRA.sha256
    cd lean && shasum -a 256 -c --quiet ../SOURCES.sha256 ../SOURCES_EXTRA.sha256   # same check, independently

The extraction was tested on a copy: the 4,387 + 5 files are byte-identical to the development tree.

## How to rebuild

**Do not run a bare `lake build`.** One `lean` process on the largest modules reaches about 6 GB, and Lake starts one per
core. The one-module-at-a-time route is the one that was used (and is what `scripts/ci/build.sh` does on CI):

    cd lean
    lake exe cache get                       # prebuilt Mathlib
    # compile the modules in dependency order, one `lean -o` call each (see scripts/ci/build.sh and plan.py)

Locally this takes about 10 hours on one core (9.1 h of module time in the ledger) and about 4.3 GB of olean files.

On GitHub Actions (after the repository exists): Actions, `n5-clean-rebuild`, Run workflow, mode `pilot` (base modules,
`CoveringAtInfinity`/`CoveringEffective`, statement `L100` and its control; small) or `full` (21 statements in about 25
shards, `Final`, controls, axioms; estimated 20 runner-hours and 4 to 6 hours wall time, an estimate, not a measurement).
The workflow compiles every module and checks the SHA-256 of every source against the manifest before the build, then
writes a ledger with SHA-256 of source and olean per module. Each `Corrupt` control must compile, and a mutant of it that
claims acceptance must fail to compile. The workflow has not been run yet.

## Prior art and related work

- Rifford, arXiv:2111.13688: the covering problem and the numbers N_d. The values here are checked in Lean; the
  mathematical question and its setting are his.
- Our earlier release on covering at infinity (Lean 4, DOI 10.5281/zenodo.24953580): the reduction and the lower bound
  `2 <= N_d` used here (`CoveringAtInfinity.lean`, `CoveringEffective.lean`).
- Our release on seven speeds with loneliness at most 1/8 (DOI 10.5281/zenodo.24991827): same Lean and Mathlib versions
  and the same CI scheme.

No priority claim is made for the mathematical statement `N_5 = 2`; the contribution is the formal verification. Whether
the value was already known from other sources was not exhaustively checked.

## AI disclosure

An AI system (Claude, Anthropic) produced the Lean code, the certificate generator, the computations, the written
arguments and the text; the questions and research directions came from the author. The submission and publication
decisions are the author's.
