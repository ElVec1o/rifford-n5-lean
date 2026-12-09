import LRSpectrumFull.RiffordN5.ZeroSound

/-!
# From accepted root trees to the phase statements `PhaseSearch` and `St3Search`

Coordinates `(1, ρ₁..ρ₄, y₁..y₄)` with `y = X ρ`. For three runners the fourth is a dummy copy
which is never required to be good or bad (`P.n = 3`).
-/

open CoveringAtInfinity Set Filter

namespace RiffordN5.Ck

/-- The root of a phase search: the zero-phase root and `y_i ≤ ρ_i`. -/
def rootStackPh (P : Params) (p : Piece) : Stack :=
  let s := rootStack P p
  let s := push P s (unit 1 1) (unit 5 1)
  let s := push P s (unit 2 1) (unit 6 1)
  let s := push P s (unit 3 1) (unit 7 1)
  push P s (unit 4 1) (unit 8 1)

def paramsPhOK (P : Params) (n : ℕ) (W : List (ℕ × ℕ)) (pieces : List Piece) : Bool :=
  decide (P.D = 9) && decide (P.n = n) && decide (n ≤ 4) && decide (P.blk = 864) &&
    decide (P.mod = 2 ^ 864) &&
    decide (P.H = 2 ^ 95 + 2 ^ 191 + 2 ^ 287 + 2 ^ 383 + 2 ^ 479 + 2 ^ 575 + 2 ^ 671 + 2 ^ 767 +
      2 ^ 863) &&
    decide (1 ≤ P.qs) && decide (P.qs < 1048576) &&
    decide (P.wins = W.map (fun v => (v.1, P.qs * (7 * v.2 + 1), P.qs * (7 * v.2 + 6)))) &&
    P.wins.all (fun w => decide (1 ≤ w.2.1) && decide (w.2.1 < 1048576) &&
      decide (w.2.2 < 1048576) && decide (w.1 < 1024)) &&
    pieces.all pieceOK

set_option maxRecDepth 100000 in
theorem phase_of_roots (P : Params) (n : ℕ) (W : List (ℕ × ℕ)) (pieces : List Piece)
    (hP : paramsPhOK P n W pieces = true)
    (H : ∀ p ∈ pieces, ∀ X : Pt P 9, LevelSound X (rootStackPh P p))
    (w : Fin 4 → ℝ) (hw : Monotone w) (h1 : ∀ i, 1 ≤ w i) (hpc : InPieces pieces (1 / w 0))
    (Xp : Fin 4 → ℝ) (hX : ∀ i, Xp i ∈ Icc (0:ℝ) 1) :
    ∃ v ∈ W, ∃ s ∈ rd v.2, ∀ i : Fin 4, i.val < n → 1/7 ≤ nd ((v.1:ℝ) * Xp i + s * w i) := by
  simp only [paramsPhOK, Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD, hn⟩, hn4⟩, hblk⟩, hmod⟩, hH⟩, hq1⟩, hq2⟩, hwins⟩, hwr⟩, hpieces⟩ := hP
  have G : Good P 9 := by
    refine ⟨hD, hblk, by rw [hmod, hblk], ?_⟩
    rw [hH]
    rfl
  by_contra hbad
  obtain ⟨p, hp, hlo, hhi⟩ := hpc
  have hpk := List.all_eq_true.1 hpieces p hp
  simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq] at hpk
  obtain ⟨⟨⟨⟨⟨⟨⟨had, hbd⟩, hanad⟩, hbn⟩, hlt⟩, had'⟩, hbd'⟩, hbn'⟩ := hpk
  set a : ℝ := (p.an:ℝ) / p.ad with ha
  set b : ℝ := (p.bn:ℝ) / p.bd with hb
  have adR : (0:ℝ) < p.ad := by exact_mod_cast had
  have bdR : (0:ℝ) < p.bd := by exact_mod_cast hbd
  have a0 : 0 ≤ a := by positivity
  have a1 : a < 1 := by
    rw [ha, div_lt_one adR]; exact_mod_cast hanad
  have ab : a < b := by
    rw [ha, hb, div_lt_div_iff₀ adR bdR]; exact_mod_cast hlt
  -- the bad set and the root
  set U : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ)) := {c | (∀ i, 0 < c.1 i) ∧ ∀ v ∈ W,
    ∀ s ∈ rd v.2, ∃ i : Fin 4, i.val < n ∧ nd ((s + v.1 * c.2 i) / c.1 i) < 1/7} with hU
  have cf : ∀ i : Fin 4, Continuous fun c : (Fin 4 → ℝ) × (Fin 4 → ℝ) => c.1 i :=
    fun i => (continuous_apply i).comp continuous_fst
  have cs : ∀ i : Fin 4, Continuous fun c : (Fin 4 → ℝ) × (Fin 4 → ℝ) => c.2 i :=
    fun i => (continuous_apply i).comp continuous_snd
  have Uopen : IsOpen U := by
    have h := isOpen_badConfig (n := n) (1/7)
      (W.map fun v => ((v.1:ℝ), (v.2:ℝ) + 1/7, (v.2:ℝ) + 6/7))
    have hc : Continuous fun c : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        ((fun i : Fin n => c.1 (Fin.castLE hn4 i)), (fun i : Fin n => c.2 (Fin.castLE hn4 i))) :=
      (continuous_pi fun i => cf _).prodMk (continuous_pi fun i => cs _)
    have hpos : IsOpen {c : (Fin 4 → ℝ) × (Fin 4 → ℝ) | ∀ i, 0 < c.1 i} := by
      have e : {c : (Fin 4 → ℝ) × (Fin 4 → ℝ) | ∀ i, 0 < c.1 i} = ⋂ i, {c | 0 < c.1 i} := by
        ext c; simp
      rw [e]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (cf i)
    have e : U = {c : (Fin 4 → ℝ) × (Fin 4 → ℝ) | ∀ i, 0 < c.1 i} ∩
        (fun c : (Fin 4 → ℝ) × (Fin 4 → ℝ) => ((fun i : Fin n => c.1 (Fin.castLE hn4 i)),
          (fun i : Fin n => c.2 (Fin.castLE hn4 i)))) ⁻¹'
        {c | (∀ i, 0 < c.1 i) ∧ ∀ w ∈ (W.map fun v => ((v.1:ℝ), (v.2:ℝ) + 1/7, (v.2:ℝ) + 6/7)),
          ∀ s ∈ Icc w.2.1 w.2.2, ∃ i, nd ((s + w.1 * c.2 i) / c.1 i) < 1/7} := by
      ext c
      simp only [hU, mem_setOf_eq, mem_preimage, mem_inter_iff, List.forall_mem_map]
      constructor
      · rintro ⟨k1, k2⟩
        refine ⟨k1, fun i => k1 _, fun v hv s hs => ?_⟩
        obtain ⟨i, hi, h'⟩ := k2 v hv s hs
        exact ⟨⟨i.val, hi⟩, h'⟩
      · rintro ⟨k1, _, k2⟩
        refine ⟨k1, fun v hv s hs => ?_⟩
        obtain ⟨i, h'⟩ := k2 v hv s hs
        exact ⟨Fin.castLE hn4 i, i.isLt, h'⟩
    rw [e]
    exact hpos.inter (h.preimage hc)
  have wpos : ∀ i, 0 < w i := fun i => lt_of_lt_of_le one_pos (h1 i)
  set c0 : (Fin 4 → ℝ) × (Fin 4 → ℝ) := (fun i => 1 / w i, fun i => Xp i / w i) with hc0
  have c0U : c0 ∈ U := by
    refine ⟨fun i => by have := wpos i; simp only [hc0]; positivity, fun v hv s hs => ?_⟩
    by_contra hcon
    refine hbad ⟨v, hv, s, hs, fun i hi => ?_⟩
    have : ¬ nd ((s + v.1 * c0.2 i) / c0.1 i) < 1/7 := fun h => hcon ⟨i, hi, h⟩
    have e : (s + v.1 * c0.2 i) / c0.1 i = (v.1:ℝ) * Xp i + s * w i := by
      have := (wpos i).ne'
      simp only [hc0]
      field_simp
      ring
    rw [e] at this
    exact not_lt.1 this
  set R : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ)) := {c | a ≤ c.1 0 ∧ c.1 0 ≤ b ∧ c.1 0 ≤ 1 ∧
    c.1 1 ≤ c.1 0 ∧ c.1 2 ≤ c.1 1 ∧ c.1 3 ≤ c.1 2 ∧ 0 ≤ c.1 3 ∧
    (∀ i, 0 ≤ c.2 i) ∧ (∀ i, c.2 i ≤ c.1 i)} with hR
  set R' : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ)) := {c | a < c.1 0 ∧ c.1 0 < b ∧ c.1 0 < 1 ∧
    c.1 1 < c.1 0 ∧ c.1 2 < c.1 1 ∧ c.1 3 < c.1 2 ∧ 0 < c.1 3 ∧
    (∀ i, 0 < c.2 i) ∧ (∀ i, c.2 i < c.1 i)} with hR'
  have R'open : IsOpen R' := by
    have A : IsOpen {c : (Fin 4 → ℝ) × (Fin 4 → ℝ) | ∀ i, 0 < c.2 i} := by
      have e : {c : (Fin 4 → ℝ) × (Fin 4 → ℝ) | ∀ i, 0 < c.2 i} = ⋂ i, {c | 0 < c.2 i} := by
        ext c; simp
      rw [e]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (cs i)
    have B : IsOpen {c : (Fin 4 → ℝ) × (Fin 4 → ℝ) | ∀ i, c.2 i < c.1 i} := by
      have e : {c : (Fin 4 → ℝ) × (Fin 4 → ℝ) | ∀ i, c.2 i < c.1 i} = ⋂ i, {c | c.2 i < c.1 i} := by
        ext c; simp
      rw [e]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (cs i) (cf i)
    exact (isOpen_lt continuous_const (cf 0)).inter <| (isOpen_lt (cf 0) continuous_const).inter <|
      (isOpen_lt (cf 0) continuous_const).inter <| (isOpen_lt (cf 1) (cf 0)).inter <|
      (isOpen_lt (cf 2) (cf 1)).inter <| (isOpen_lt (cf 3) (cf 2)).inter <|
      (isOpen_lt continuous_const (cf 3)).inter <| A.inter B
  have R'sub : R' ⊆ interior R := by
    refine interior_maximal (fun c h => ?_) R'open
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := h
    exact ⟨k1.le, k2.le, k3.le, k4.le, k5.le, k6.le, k7.le, fun i => (k8 i).le, fun i => (k9 i).le⟩
  have c0R : c0 ∈ R := by
    have m01 : w 0 ≤ w 1 := hw (by decide)
    have m12 : w 1 ≤ w 2 := hw (by decide)
    have m23 : w 2 ≤ w 3 := hw (by decide)
    refine ⟨hlo, hhi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hc0]; rw [div_le_one (wpos 0)]; exact h1 0
    · exact one_div_le_one_div_of_le (wpos 0) m01
    · exact one_div_le_one_div_of_le (wpos 1) m12
    · exact one_div_le_one_div_of_le (wpos 2) m23
    · simp only [hc0]; have := wpos 3; positivity
    · intro i; simp only [hc0]; have := (hX i).1; have := wpos i; positivity
    · intro i; simp only [hc0]; exact div_le_div_of_nonneg_right (hX i).2 (wpos i).le
  set m : ℝ := (a + min b 1) / 2 with hm
  have am : a < min b 1 := lt_min ab a1
  have m1 : a < m := by rw [hm]; linarith
  have m2 : m < min b 1 := by rw [hm]; linarith
  have mpos : 0 < m := lt_of_le_of_lt a0 m1
  set z1 : Fin 4 → ℝ := ![m, m/2, m/4, m/8] with hz1
  set z : (Fin 4 → ℝ) × (Fin 4 → ℝ) := (z1, fun i => z1 i / 2) with hz
  have z1pos : ∀ i, 0 < z1 i := by
    intro i
    fin_cases i <;> simp [hz1] <;> linarith
  have zR : z ∈ R' := by
    have e0 : z.1 0 = m := rfl
    have e1 : z.1 1 = m/2 := rfl
    have e2 : z.1 2 = m/4 := rfl
    have e3 : z.1 3 = m/8 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e0]; exact m1
    · rw [e0]; exact lt_of_lt_of_le m2 (min_le_left _ _)
    · rw [e0]; exact lt_of_lt_of_le m2 (min_le_right _ _)
    · rw [e0, e1]; linarith
    · rw [e1, e2]; linarith
    · rw [e2, e3]; linarith
    · rw [e3]; linarith
    · intro i; exact half_pos (z1pos i)
    · intro i; exact half_lt_self (z1pos i)
  have c0cl : c0 ∈ closure (interior R) := by
    refine closure_mono R'sub ?_
    have ht : Tendsto (fun t : ℝ => (1 - t) • c0 + t • z) (nhdsWithin 0 (Ioi 0)) (nhds c0) := by
      have hc : Continuous fun t : ℝ => (1 - t) • c0 + t • z := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa using this
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht'
    obtain ⟨t0, t1⟩ := ht'
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := c0R
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := zR
    have s0 : 0 ≤ 1 - t := by linarith
    have comb : ∀ x x' y y' : ℝ, x ≤ y → x' < y' → (1 - t) * x + t * x' < (1 - t) * y + t * y' :=
      fun x x' y y' h h' => add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h s0)
        (mul_lt_mul_of_pos_left h' t0)
    have cc : ∀ c : ℝ, (1 - t) * c + t * c = c := fun c => by ring
    simp only [hR', mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := comb a a (c0.1 0) (z.1 0) k1 l1; rwa [cc] at this
    · have := comb (c0.1 0) (z.1 0) b b k2 l2; rwa [cc] at this
    · have := comb (c0.1 0) (z.1 0) 1 1 k3 l3; rwa [cc] at this
    · exact comb _ _ _ _ k4 l4
    · exact comb _ _ _ _ k5 l5
    · exact comb _ _ _ _ k6 l6
    · have := comb 0 0 (c0.1 3) (z.1 3) k7 l7; rwa [cc] at this
    · intro i; have := comb 0 0 (c0.2 i) (z.2 i) (k8 i) (l8 i); rwa [cc] at this
    · intro i; exact comb _ _ _ _ (k9 i) (l9 i)
  -- a generic bad point
  set ι := {c : Fin 9 → ℤ // ∃ i : Fin 4, c i.castSucc.succ.castSucc.castSucc.castSucc ≠ 0 ∨
    c ⟨i.val + 5, by omega⟩ ≠ 0}
  set f : ι → ((Fin 4 → ℝ) × (Fin 4 → ℝ)) →L[ℝ] ℝ := fun c =>
    (∑ i : Fin 4, (c.1 ⟨i.val + 1, by omega⟩ : ℝ) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ _ _)) +
    (∑ i : Fin 4, (c.1 ⟨i.val + 5, by omega⟩ : ℝ) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
        (ContinuousLinearMap.snd ℝ _ _)) with hf
  have fapp : ∀ (c : ι) (y : (Fin 4 → ℝ) × (Fin 4 → ℝ)), f c y
      = (∑ i : Fin 4, (c.1 ⟨i.val + 1, by omega⟩ : ℝ) * y.1 i)
        + ∑ i : Fin 4, (c.1 ⟨i.val + 5, by omega⟩ : ℝ) * y.2 i := by
    intro c y
    simp [hf]
  have fne : ∀ c, f c ≠ 0 := by
    intro c h0
    obtain ⟨k, hk⟩ := c.2
    have e : c.1 k.castSucc.succ.castSucc.castSucc.castSucc = c.1 ⟨k.val + 1, by omega⟩ :=
      congrArg c.1 (Fin.ext rfl)
    rw [e] at hk
    rcases hk with hk | hk
    · have : f c (Pi.single k 1, 0) = 0 := by rw [h0]; rfl
      rw [fapp] at this
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at this
      rw [Finset.sum_eq_single k] at this
      · simp only [Pi.single_eq_same, mul_one] at this
        exact hk (by exact_mod_cast this)
      · intro i _ hi; simp [hi]
      · simp
    · have : f c (0, Pi.single k 1) = 0 := by rw [h0]; rfl
      rw [fapp] at this
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at this
      rw [Finset.sum_eq_single k] at this
      · simp only [Pi.single_eq_same, mul_one] at this
        exact hk (by exact_mod_cast this)
      · intro i _ hi; simp [hi]
      · simp
  obtain ⟨y, yU, yR, ygen⟩ := exists_generic_bad f (fun c => -(c.1 0 : ℝ)) fne U R Uopen c0 c0U c0cl
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := interior_subset yR
  have ypos := yU.1
  set x : Fin 9 → ℝ := ![1, y.1 0, y.1 1, y.1 2, y.1 3, y.2 0, y.2 1, y.2 2, y.2 3] with hx
  have xsum : ∀ c : Fin 9 → ℤ, ∑ i, (c i : ℝ) * x i = (c 0 : ℝ)
      + ((∑ i : Fin 4, (c ⟨i.val + 1, by omega⟩ : ℝ) * y.1 i)
        + ∑ i : Fin 4, (c ⟨i.val + 5, by omega⟩ : ℝ) * y.2 i) := by
    intro c
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hx, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, mul_one]
    simp only [add_assoc]
    rfl
  have xgen : Generic x := by
    intro c hc h0
    rw [xsum] at h0
    by_cases hlin : ∃ i : Fin 4, c i.castSucc.succ.castSucc.castSucc.castSucc ≠ 0 ∨
        c ⟨i.val + 5, by omega⟩ ≠ 0
    · have := ygen ⟨c, hlin⟩
      rw [fapp] at this
      exact this (by dsimp only; linarith)
    · have hz1' : ∀ i : Fin 4, c ⟨i.val + 1, by omega⟩ = 0 := by
        intro i
        by_contra h
        have e : c i.castSucc.succ.castSucc.castSucc.castSucc = c ⟨i.val + 1, by omega⟩ :=
          congrArg c (Fin.ext rfl)
        exact hlin ⟨i, Or.inl (e ▸ h)⟩
      have hz5 : ∀ i : Fin 4, c ⟨i.val + 5, by omega⟩ = 0 := by
        intro i
        by_contra h
        exact hlin ⟨i, Or.inr h⟩
      simp only [hz1', hz5, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at h0
      have c00 : c 0 = 0 := by exact_mod_cast h0
      refine hc (funext fun i => ?_)
      obtain ⟨i, hi⟩ := i
      show c ⟨i, hi⟩ = 0
      rcases Nat.lt_or_ge i 1 with h | h
      · obtain rfl : i = 0 := by omega
        exact c00
      rcases Nat.lt_or_ge i 5 with h' | h'
      · have := hz1' ⟨i - 1, by omega⟩
        have e : (⟨i - 1 + 1, by omega⟩ : Fin 9) = ⟨i, hi⟩ := Fin.ext (by simp; omega)
        rwa [e] at this
      · have := hz5 ⟨i - 5, by omega⟩
        have e : (⟨i - 5 + 5, by omega⟩ : Fin 9) = ⟨i, hi⟩ := Fin.ext (by simp; omega)
        rwa [e] at this
  have xnn : ∀ i, 0 ≤ x i := by
    intro i
    fin_cases i
    · exact zero_le_one
    · exact (ypos 0).le
    · exact (ypos 1).le
    · exact (ypos 2).le
    · exact (ypos 3).le
    · exact k8 0
    · exact k8 1
    · exact k8 2
    · exact k8 3
  have X : { X : Pt P 9 // X.x = x } := by
    refine ⟨{ G := G, x := x, hx := xnn, hg := xgen, h0 := fun _ => rfl, hD5 := by norm_num,
              hD9 := le_rfl, hn := by omega, ρ := y.1, Y := y.2, hρ := ypos, hY := k8,
              hρx := fun i h => ?_, hqs := hq1, hqs' := by omega,
              hwin := fun win hwin => ?_, bad := fun win hwin s hs1 hs2 => ?_ }, rfl⟩
    · fin_cases i <;> rfl
    · have hr := List.all_eq_true.1 hwr win hwin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      refine ⟨hr.1.1.1, lt_of_lt_of_le hr.1.1.2 (by norm_num),
        lt_of_lt_of_le hr.1.2 (by norm_num), lt_of_lt_of_le hr.2 (by norm_num),
        fun _ => ⟨rfl, fun i h => ?_⟩⟩
      fin_cases i <;> rfl
    · rw [hwins, List.mem_map] at hwin
      obtain ⟨v, hv, rfl⟩ := hwin
      dsimp only at hs1 hs2 ⊢
      have qR : (0:ℝ) < 7 * P.qs := by
        have : (1:ℝ) ≤ P.qs := by exact_mod_cast hq1
        linarith
      have mem : s / (7 * P.qs) ∈ rd v.2 := by
        push_cast at hs1 hs2
        constructor
        · rw [le_div_iff₀ qR]; linarith
        · rw [div_le_iff₀ qR]; linarith
      obtain ⟨i, hi, h'⟩ := yU.2 v hv _ mem
      exact ⟨i, by omega, h'⟩
  obtain ⟨X, eX⟩ := X
  refine H p hp X ?_
  rw [eX]
  -- the root constraints
  have vu : ∀ (i : ℕ) (h : i < 9) (c : ℕ), Val x (unit i c) 0 (c * x ⟨i, h⟩) c :=
    fun i h c => Val.const i h c
  have vc : ∀ c : ℕ, Val x c 0 (c:ℝ) c := by
    intro c
    have := vu 0 (by norm_num) c
    have e : unit 0 c = c := by rw [unit_eq]; simp
    have e0 : x ⟨0, by norm_num⟩ = 1 := rfl
    rwa [e, e0, mul_one] at this
  have big : ∀ c : ℕ, c < 4194304 → c ≤ Bnd := fun c h =>
    le_of_lt (lt_of_lt_of_le h (by unfold Bnd; norm_num))
  have inv0 : Inv P x ⟨0, 0, 0⟩ :=
    ⟨fun _ => 0, fun _ => 0, by simp, by simp, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  have two : ∀ (i j : ℕ) (hi : i < 9) (hj : j < 9) (s : Stack), Inv P x s →
      x ⟨j, hj⟩ ≤ x ⟨i, hi⟩ → Inv P x (push P s (unit i 1) (unit j 1)) := by
    intro i j hi hj s hs hle
    have v := (vu i hi 1).sub (vu j hj 1)
    simp only [Nat.add_zero, Nat.zero_add, Nat.cast_one, one_mul] at v
    exact inv_push G xgen hs v (big _ (by norm_num)) (by linarith)
  have e1 : x ⟨1, by norm_num⟩ = y.1 0 := rfl
  have s1 : Inv P x (push P ⟨0, 0, 0⟩ (unit 1 p.ad) p.an) := by
    have v := (vu 1 (by norm_num) p.ad).sub (vc p.an)
    simp only [Nat.add_zero, Nat.zero_add] at v
    refine inv_push G xgen inv0 v (big _ (by omega)) ?_
    rw [e1]
    have := (div_le_iff₀ adR).1 (ha ▸ k1)
    linarith
  have s2 : Inv P x (push P (push P ⟨0, 0, 0⟩ (unit 1 p.ad) p.an) p.bn (unit 1 p.bd)) := by
    have v := (vc p.bn).sub (vu 1 (by norm_num) p.bd)
    simp only [Nat.add_zero, Nat.zero_add] at v
    refine inv_push G xgen s1 v (big _ (by omega)) ?_
    rw [e1]
    have := (le_div_iff₀ bdR).1 (hb ▸ k2)
    linarith
  have s3 : Inv P x (push P (push P (push P ⟨0, 0, 0⟩ (unit 1 p.ad) p.an) p.bn (unit 1 p.bd))
      1 (unit 1 1)) := by
    have v := (vc 1).sub (vu 1 (by norm_num) 1)
    simp only [Nat.add_zero, Nat.zero_add, Nat.cast_one, one_mul] at v
    refine inv_push G xgen s2 v (big _ (by norm_num)) ?_
    rw [e1]
    linarith
  have o : ∀ (i j : ℕ) (hi : i < 9) (hj : j < 9) (a b : ℝ), x ⟨i, hi⟩ = a → x ⟨j, hj⟩ = b →
      b ≤ a → x ⟨j, hj⟩ ≤ x ⟨i, hi⟩ := fun i j hi hj a b ea eb h => by rw [ea, eb]; exact h
  have s4 := two 1 2 (by norm_num) (by norm_num) _ s3
    (o 1 2 (by norm_num) (by norm_num) (y.1 0) (y.1 1) rfl rfl k4)
  have s5 := two 2 3 (by norm_num) (by norm_num) _ s4
    (o 2 3 (by norm_num) (by norm_num) (y.1 1) (y.1 2) rfl rfl k5)
  have s6 : Inv P x (rootStack P p) := two 3 4 (by norm_num) (by norm_num) _ s5
    (o 3 4 (by norm_num) (by norm_num) (y.1 2) (y.1 3) rfl rfl k6)
  have s7 := two 1 5 (by norm_num) (by norm_num) _ s6
    (o 1 5 (by norm_num) (by norm_num) (y.1 0) (y.2 0) rfl rfl (k9 0))
  have s8 := two 2 6 (by norm_num) (by norm_num) _ s7
    (o 2 6 (by norm_num) (by norm_num) (y.1 1) (y.2 1) rfl rfl (k9 1))
  have s9 := two 3 7 (by norm_num) (by norm_num) _ s8
    (o 3 7 (by norm_num) (by norm_num) (y.1 2) (y.2 2) rfl rfl (k9 2))
  exact two 4 8 (by norm_num) (by norm_num) _ s9
    (o 4 8 (by norm_num) (by norm_num) (y.1 3) (y.2 3) rfl rfl (k9 3))

/-- The phase statement of four runners from accepted root trees. -/
theorem phaseSearch_of_roots (P : Params) (W : List (ℕ × ℕ)) (pieces : List Piece)
    (hP : paramsPhOK P 4 W pieces = true)
    (H : ∀ p ∈ pieces, ∀ X : Pt P 9, LevelSound X (rootStackPh P p)) : PhaseSearch W pieces := by
  intro w hw h1 hpc X hX
  obtain ⟨v, hv, s, hs, hg⟩ := phase_of_roots P 4 W pieces hP H w hw h1 hpc X hX
  exact ⟨v.1, s, ⟨v.2, hv, hs⟩, fun i => hg i i.isLt⟩

/-- A list statement of three runners from accepted root trees. -/
theorem st3Search_of_roots (P : Params) (k : ℕ × ℕ × ℕ)
    (hP : paramsPhOK P 3 [(1, k.1), (2, k.2.1), (3, k.2.2)] [⟨0, 1, 1, 1⟩] = true)
    (H : ∀ p ∈ [(⟨0, 1, 1, 1⟩ : Piece)], ∀ X : Pt P 9, LevelSound X (rootStackPh P p)) :
    St3Search k := by
  intro w hw h1 X hX
  set e : Fin 4 → Fin 3 := ![0, 1, 2, 2] with he
  have emono : Monotone e := by rw [he]; decide
  have hpc : InPieces [⟨0, 1, 1, 1⟩] (1 / (w ∘ e) 0) := by
    have h0 : 0 < (w ∘ e) 0 := lt_of_lt_of_le one_pos (h1 _)
    refine ⟨⟨0, 1, 1, 1⟩, List.mem_singleton.2 rfl, ?_, ?_⟩
    · simp only [Nat.cast_zero, Nat.cast_one, zero_div]; positivity
    · simp only [Nat.cast_one, div_one]; rw [div_le_one h0]; exact h1 _
  obtain ⟨v, hv, s, hs, hg⟩ := phase_of_roots P 3 _ _ hP H (w ∘ e) (hw.comp emono)
    (fun i => h1 _) hpc (X ∘ e) (fun i => hX _)
  refine ⟨v.1, s, ?_, fun i => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, hs⟩
    · exact Or.inr (Or.inl ⟨rfl, hs⟩)
    · exact Or.inr (Or.inr ⟨rfl, hs⟩)
  · have ei : e i.castSucc = i := by rw [he]; fin_cases i <;> rfl
    have := hg i.castSucc (by simp)
    simpa only [Function.comp_apply, ei] using this

end RiffordN5.Ck
