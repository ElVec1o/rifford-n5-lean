# Records of the clean rebuild on GitHub Actions

Run 48360829743, workflow `n5-clean-rebuild`, mode `full`, commit `cc26902` (main):
<https://github.com/ElVec1o/rifford-n5-lean/actions/runs/48360829743>. Dispatched 2026-12-09 17:22:29Z, completed
19:17:51Z (about 1 h 55 min wall). Conclusion: success, 24 of 24 jobs (base, 4 whole, 3 k, 13 data, 3 asm, final).
The earlier pilot run 48357267538 (mode `pilot`) also passed; its records are not kept here.

Runner time: GitHub reports 0 billable minutes (public repository). From the job start and end times
(`job-times.tsv`) the summed job wall time is 9.84 h; the longest job is `whole (S9)` at 53 min. The sum of the
per-module compile seconds in the ledger is 8.25 h (the rest is setup, cache download and artifact transfer).

| file | content |
|---|---|
| `ledger-all.tsv` | one line per compiled module, 4,392 lines (4,387 `RiffordN5` modules, `CoveringAtInfinity`, `CoveringEffective`, 3 `Corrupt` controls). Columns, no header: module, SHA-256 of source, SHA-256 of olean, wall seconds, peak resident kB, job name, run id, run attempt, architecture (x86_64). Merge of the per-job ledgers. |
| `job-times.tsv` | per job: name, conclusion, start, end (UTC), wall seconds, from the GitHub API |
| `axioms.txt` | `#print axioms` output of the final job for `riffordN_five`, `searchStatements`, and the two `CoveringAtInfinity` theorems: `propext`, `Classical.choice`, `Quot.sound` |
| `logs/` | non-empty Lean output of the run: `Final` (the two axiom lines), the three `Corrupt` controls and their `mutant` variants (the kernel errors of the rejected mutants), and the other non-empty logs: the 21 `Cert<X>.All` statement modules, `CheckSound`, `PhaseSound`, `ZeroSound`, `CoveringAtInfinity`, `CoveringEffective` (compiler warnings or messages, 33 files in all). Empty logs (clean compiles) are not kept. |

Checks reported by the final jobs (from the run log): `OK: 4392 files match SOURCES.sha256 / SOURCES_EXTRA.sha256`;
`scan: 4392 source files, no sorry / native_decide / added axiom`; `NEG ok` for `CertL100.Corrupt`,
`CertSlab1.Corrupt`, `CertWA.Corrupt` (5 mutated theorems each rejected by the kernel); `axioms ok` for the four
theorems above; `ledger (full): 4392 modules compiled in run 48360829743; 8.25 h summed`.

Not kept: the olean artifacts (about 0.5 GB, they expire), the per-shard ledgers (contained in `ledger-all.tsv`), the
empty per-module logs. Mathlib was taken from the official cache (`lake exe cache get`), not built in this run.
