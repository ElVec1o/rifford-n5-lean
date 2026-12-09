import LRSpectrumFull.CoveringEffective
import LRSpectrumFull.RiffordN5.Data

/-!
# `N₅ = 2`, conditional on the finite search statements

`SearchStatements` lists what the chain search of `CHECK_N5_INDEPENDENT.md` computed. It is a
hypothesis here: the 12.8 million node search is not verified in Lean. The bound `2 ≤ N₅` is
unconditional (`CoveringAtInfinity.two_le_riffordN`).
-/

open CoveringAtInfinity Set

namespace RiffordN5

/-- The statements computed by the search. -/
structure SearchStatements : Prop where
  /-- the eight statements `St(3; l)` -/
  lists : ∀ k ∈ kl, St3Search k
  /-- `St(4; W_A)` on the searched pieces -/
  phaseA : PhaseSearch WA piecesA
  /-- `St(4; W_E)` on the searched pieces -/
  phaseE : PhaseSearch WE piecesE
  /-- the eleven zero-phase slabs on their searched pieces -/
  slabs : ∀ sl ∈ slabs, ZeroSearch sl

/-! ## Kernel checks of the certificates -/

lemma certA_ok : covers 7 (allowedP WA) false piecesA 0 1 certA = true := by decide
lemma certE_ok : covers 7 (allowedP WE) false piecesE 0 1 certE = true := by decide

set_option maxRecDepth 100000 in
lemma slabs_ok : slabs.all slabOK = true := by decide

lemma dil_ok : dilCovers WA WE 293 13 43 dilCert = true := by decide

/-! ## Assembly -/

lemma WA_bounds : ∀ e ∈ WA, 1 ≤ e.1 ∧ e.1 ≤ 5 ∧ e.2 ≤ 1 := by decide

/-- The slabs tile `[1, 23]`. -/
lemma slab_tile (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ 23) :
    ∃ sl ∈ slabs, (sl.an:ℝ) / sl.ad ≤ x ∧ x ≤ (sl.bn:ℝ) / sl.bd := by
  have pick : ∀ sl ∈ slabs, (sl.an:ℝ) / sl.ad ≤ x → x ≤ (sl.bn:ℝ) / sl.bd →
      ∃ sl ∈ slabs, (sl.an:ℝ) / sl.ad ≤ x ∧ x ≤ (sl.bn:ℝ) / sl.bd :=
    fun sl h a b => ⟨sl, h, a, b⟩
  rcases le_total x (3/2) with a1 | a1
  · exact pick slab0 (by simp [slabs]) (by norm_num [slab0]; linarith) (by norm_num [slab0]; linarith)
  rcases le_total x 2 with a2 | a2
  · exact pick slab1 (by simp [slabs]) (by norm_num [slab1]; linarith) (by norm_num [slab1]; linarith)
  rcases le_total x (9/4) with a3 | a3
  · exact pick slab2 (by simp [slabs]) (by norm_num [slab2]; linarith) (by norm_num [slab2]; linarith)
  rcases le_total x (5/2) with a4 | a4
  · exact pick slab3 (by simp [slabs]) (by norm_num [slab3]; linarith) (by norm_num [slab3]; linarith)
  rcases le_total x 3 with a5 | a5
  · exact pick slab4 (by simp [slabs]) (by norm_num [slab4]; linarith) (by norm_num [slab4]; linarith)
  rcases le_total x (10/3) with a6 | a6
  · exact pick slab5 (by simp [slabs]) (by norm_num [slab5]; linarith) (by norm_num [slab5]; linarith)
  rcases le_total x (7/2) with a7 | a7
  · exact pick slab6 (by simp [slabs]) (by norm_num [slab6]; linarith) (by norm_num [slab6]; linarith)
  rcases le_total x (9/2) with a8 | a8
  · exact pick slab7 (by simp [slabs]) (by norm_num [slab7]; linarith) (by norm_num [slab7]; linarith)
  rcases le_total x 8 with a9 | a9
  · exact pick slab8 (by simp [slabs]) (by norm_num [slab8]; linarith) (by norm_num [slab8]; linarith)
  rcases le_total x 15 with a10 | a10
  · exact pick slab9 (by simp [slabs]) (by norm_num [slab9]; linarith) (by norm_num [slab9]; linarith)
  exact pick slab10 (by simp [slabs]) (by norm_num [slab10]; linarith) (by norm_num [slab10]; linarith)

lemma covered_sorted (H : SearchStatements) (z : Fin 5 → ℝ) (hz : Monotone z) (h0 : 1 ≤ z 0) :
    Covered 2 (1/7) z := by
  have h3 : ∀ k ∈ kl, St3 k := fun k hk => st3_of_search (H.lists k hk)
  have h0' : 0 < z 0 := lt_of_lt_of_le one_pos h0
  by_cases hsmall : z 0 ≤ 23
  · obtain ⟨sl, hsl, a, b⟩ := slab_tile (z 0) h0 hsmall
    exact slab_covers sl (List.all_eq_true.1 slabs_ok sl hsl) h3 (H.slabs sl hsl) z hz h0 a b
  have hbig : 23 < z 0 := not_le.1 hsmall
  have fullA := phase_full WA piecesA certA certA_ok h3 H.phaseA
    (ratios z) (ratios_mono hz h0') (one_le_ratios hz h0')
  have fullE := phase_full WE piecesE certE certE_ok h3 H.phaseE
    (ratios z) (ratios_mono hz h0') (one_le_ratios hz h0')
  by_cases hmid : z 0 ≤ 43
  · obtain ⟨d, _, had, hbd, hv, a, b⟩ := dilCovers_spec WA WE 43 dilCert 293 13 (by norm_num)
      dil_ok (z 0) (by norm_num; linarith) (by exact_mod_cast hmid)
    have hs := serveOK_spec d had hbd (z 0) a b _ _ hv
    cases hE : d.E with
    | false =>
      rw [hE] at hs
      exact dilation_covers WA d.p z h0' hz hs (fullA _)
    | true =>
      rw [hE] at hs
      exact dilation_covers WE d.p z h0' hz hs (fullE _)
  · -- tail: `W_A`, round 0, `z₀ ∈ [(35p+13)/6, 7p+1]`
    have h43 : 43 < z 0 := not_le.1 hmid
    set p := ⌈(z 0 - 1) / 7⌉₊ with hp
    have p1 : (z 0 - 1) / 7 ≤ p := Nat.le_ceil _
    have p2 : (p:ℝ) < (z 0 - 1) / 7 + 1 := Nat.ceil_lt_add_one (by linarith)
    refine dilation_covers WA p z h0' hz (fun j k hjk => ?_) (fullA _)
    obtain ⟨j1, j5, k1⟩ := WA_bounds (j, k) hjk
    have j1' : (1:ℝ) ≤ j := by exact_mod_cast j1
    have j5' : (j:ℝ) ≤ 5 := by exact_mod_cast j5
    have k1' : (k:ℝ) ≤ 1 := by exact_mod_cast k1
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    have p0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
    have m1 : (p:ℝ) ≤ (j:ℝ) * p := le_mul_of_one_le_left p0 j1'
    have m5 : (j:ℝ) * p ≤ 5 * p := mul_le_mul_of_nonneg_right j5' p0
    refine ⟨0, by norm_num, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith

lemma covered_perm {d N : ℕ} {δ : ℝ} {z : Fin d → ℝ} (σ : Equiv.Perm (Fin d))
    (h : Covered N δ (z ∘ σ)) : Covered N δ z := by
  obtain ⟨t, ht, hg⟩ := h
  exact ⟨t, ht, fun i => by simpa using hg (σ.symm i)⟩

lemma delta_five : delta 5 = 1/7 := by unfold delta; norm_num

/-- Every `z ∈ [1,∞)^5` is covered in two rounds, given the search statements. -/
theorem covered_two_of_search (H : SearchStatements) (z : Fin 5 → ℝ) (hz : ∀ i, 1 ≤ z i) :
    Covered 2 (delta 5) z := by
  rw [delta_five]
  refine covered_perm (Tuple.sort z) ?_
  exact covered_sorted H _ (Tuple.monotone_sort z) (hz _)

/-- `N₅ = 2`, given the search statements. -/
theorem riffordN_five_of_search (H : SearchStatements) : riffordN 5 = 2 := by
  refine le_antisymm ?_ (two_le_riffordN 5 (by norm_num) (by norm_num))
  unfold riffordN
  refine sInf_le ⟨2, ⟨by norm_num, fun z hz => covered_two_of_search H z hz⟩, rfl⟩

end RiffordN5
