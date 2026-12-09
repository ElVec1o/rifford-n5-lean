# FULL: kernel check of all 21 search statements and `riffordN 5 = 2` (Sonnet 5.5 seat, 2026-12-09)

Status: RUN LAUNCHED 2026-12-09 11:30 (restarted 11:33 after the control incident below). `riffordN 5 = 2` is NOT yet verified unconditionally; it is when the driver log
shows the `FINAL:` line with the three standard axioms.

Check progress:

    bash n5_pilot/status.sh

Resume after a stop or reboot (skips modules already in the ledger):

    cd <dev tree> && nohup /usr/bin/caffeinate -i /bin/bash n5_pilot/drive.sh >> programme/private/logs/n5full/drive.nohup 2>&1 < /dev/null & disown

Logs: programme/private/logs/n5full/ (drive.log, ledger.txt, mod/).

## Changes since the pilot
- Check/CheckSound: `Params.n` (3 or 4 runners); chaining at level 0 for three runners (second form of the
  three-runner jump); `Pt.bad` quantifies over runners below `n`.
- New PhaseSound.lean: `phase_of_roots`, `phaseSearch_of_roots`, `st3Search_of_roots`.
- ZeroSound: `level_of_key` for any dimension.
- Final.lean: `searchStatements`, `riffordN_five : riffordN 5 = 2`.
- Producer (src/emit.rs): 9 coordinates, phase arcs, streaming output (700 MB ceiling held, slab10 included),
  keys in separate K modules (stored once), assembly levels A (40 data modules each), All per statement.
- Chunk threshold 120 tokens. Slab1 data time: chunk 60: 44 s, 120: 46 s, 200: 80 s, 1000: 432 s, 4000: 709 s.

## Generated (node counts equal the engine's for all 21)
12.1M certificates; 2133 data modules, 68 assembly modules, 4376 files; source 2.5 GB.
Largest: slab10 640,784 nodes, 1009 data modules, 26 assembly levels.

## Controls
- L100 test: statement checked, axioms [propext, Classical.choice, Quot.sound], corrupted multiplier,
  index, empty certificate and truncated tree rejected.
- The driver repeats this for L100 (list), Slab1 (zero phase) and WA (phase) before the rest.

## Memory
Assembly modules measured 2.5-2.7 GB on small statements (mostly Mathlib import). The final module imports
everything; bound if all olean bytes become resident is about 10 GB against a 10.8 GB watchdog. NOT yet
measured. If Final is killed: rerun it alone with a 16 GB ceiling (user's failure policy).

## Control incident 2026-12-09 11:30 (CertL100.Corrupt failed; run stopped, then restarted)
The control "constraint index changed" (`c + 1`: the low 16 bits of a certificate are the INDEX of its first
term, not a multiplier) was accepted by the checker. Cause: the perturbed certificate is a valid one.
L100, chunk 0, pass leaf: 32 stacked forms g_k (each > 0 at the point), certificate (index, multiplier)
(1,90) (4,62) (17,45) (20,45) (24,31) (27,31) (29,1) (31,8). Sum of multiplier times g_k = the zero vector in
all 9 coordinates; all multipliers positive, so a sum of positive numbers would be 0: valid Farkas certificate.
Forms 1 and 2 are identical (both `1 - rho_1`: piece upper end 1/1 and the bound rho_1 <= 1 are pushed
separately), so `c + 1` gives the same sum, again zero: also valid. Evaluated independently of Lean by
`tools/certcheck.rs`; no invalid certificate was accepted.
Replacement: certcheck.rs evaluates the original (stops the driver if invalid) and emits Corrupt.lean with
corruptions it has checked to give a positive coordinate: multiplier + 1000 (L100: [1000,-1000,0..]), index
replaced (L100 1 -> 0: [-90,180,0..]); plus index out of range, empty certificate, truncated tree.
Slab1 and WA first certificates evaluated too: valid (zero combination); there `c + 1` is invalid.

## Measured so far (11:46)
- L100, Slab1: statements verified, standard axioms, controls rejected. WA group 1 (40 data modules) 12 min
  wall (data modules 5-20 s, 0.7-2.0 GB), A0 43 s.
- Assembly RSS: Slab1 A0 5.7 GB, WA A0 6.2 GB (40 data modules imported). Slope about 1 byte RSS per byte of
  imported olean on top of a 5.7 GB Mathlib base.
- RISK (not a failure yet): `Final` imports all data oleans, projected 4-5 GB, so RSS 10-11 GB against the
  10.8 GB watchdog of the 12 GB wrapper. The driver will stop with FAIL on Final if it is killed; all other
  modules are then in the ledger and Final alone needs a larger ceiling (the earlier standing policy was 16 GB
  alone). This needs a user decision; nothing else in the run depends on it. Slab9/WE All modules give the
  slope earlier.
- ETA: the status.sh figure (about 5 h) extrapolates from the first 3% and is rough; data about 6-9 h plus
  assembly about 1-2 h plus Final.

## Deviation 2026-12-09 13:22 (CertSlab9.A1: maximum recursion depth, then heartbeats)
Cause: the assembly theorems proved `∀ s ∈ a_i, Sound X s` by `simp only [a_i, List.mem_cons, ...]` and
`rcases h with rfl | ...`; for a_i with hundreds of entries this exceeded the recursion depth, and with
`maxRecDepth 100000` alone it then timed out in `whnf` (200000 heartbeats). No statement was weakened.
Fix: new module `Asm.lean` (`allSound_nil`, `allSound_cons`, imports only CheckSound); assembly theorems are now
the linear term `ok_sound X (asm := a_i) (allSound_cons (u_j X) (... (allSound_nil X))) c_i`, and each
A module sets `maxRecDepth 100000` and `maxHeartbeats 1000000` (file-level, resource limits only).
`emit.rs` emits this form. The 58 A modules that were not yet OK were rewritten in place (no re-emit); the 10
A modules already OK in the ledger (L100, Slab1, WA group 0-6, Slab9.A0 at the time) were left untouched with
their ledger entries; they use the old simp/rcases form and passed. ZeroSound/PhaseSound unchanged.
Test: CertSlab9.A1 alone through the 12 GB wrapper: exit 0, 81 s, 3.5 GB. The driver was stopped by killing its
process group and the lake process group of the running A1 retry; no orphan lean of ours remained.
