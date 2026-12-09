import LRSpectrumFull.RiffordN5.CheckSound
import LRSpectrumFull.RiffordN5.Cluster

/-!
# From accepted root trees to the slab statement `ZeroSearch`
-/

open CoveringAtInfinity Set Filter

namespace RiffordN5.Ck

/-- The initial stack of one searched piece `[an/ad, bn/bd]` of `ρ₁`. -/
def rootStack (P : Params) (p : Piece) : Stack :=
  let s := push P ⟨0, 0, 0⟩ (unit 1 p.ad) p.an
  let s := push P s p.bn (unit 1 p.bd)
  let s := push P s 1 (unit 1 1)
  let s := push P s (unit 1 1) (unit 2 1)
  let s := push P s (unit 2 1) (unit 3 1)
  push P s (unit 3 1) (unit 4 1)

def pieceOK (p : Piece) : Bool :=
  decide (0 < p.ad) && decide (0 < p.bd) && decide (p.an < p.ad) && decide (0 < p.bn) &&
    decide (p.an * p.bd < p.bn * p.ad) && decide (p.ad < 1048576) && decide (p.bd < 1048576) &&
    decide (p.bn < 1048576)

def paramsOK (P : Params) (sl : Slab) : Bool :=
  decide (P.D = 5) && decide (P.n = 4) && decide (P.blk = 480) && decide (P.mod = 2 ^ 480) &&
    decide (P.H = 2 ^ 95 + 2 ^ 191 + 2 ^ 287 + 2 ^ 383 + 2 ^ 479) &&
    decide (sl.S = 7 * P.qs) && decide (1 ≤ P.qs) && decide (P.qs < 1048576) &&
    decide (P.wins = sl.wins.map (fun w => (0, w.1, w.2))) &&
    P.wins.all (fun w => decide (1 ≤ w.2.1) && decide (w.2.1 < 1048576) &&
      decide (w.2.2 < 1048576)) &&
    sl.pieces.all pieceOK

lemma level_of_key {P : Params} {D : ℕ} (X : Pt P D) {s : Stack} {k : Key} (h : Sound X k)
    (e1 : eqS s k.1 = true) (e2 : k.2 = none) : LevelSound X s := by
  rw [eqS_eq e1]
  unfold Sound at h
  rw [e2] at h
  exact h

theorem zero_of_roots (P : Params) (sl : Slab) (hP : paramsOK P sl = true)
    (H : ∀ p ∈ sl.pieces, ∀ X : Pt P 5, LevelSound X (rootStack P p)) : ZeroSearch sl := by
  simp only [paramsOK, Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD, hn4⟩, hblk⟩, hmod⟩, hH⟩, hS⟩, hq1⟩, hq2⟩, hwins⟩, hwr⟩, hpieces⟩ := hP
  have G : Good P 5 := by
    refine ⟨hD, hblk, by rw [hmod, hblk], ?_⟩
    rw [hH]
    rfl
  intro w hw h1 hpc
  by_contra hbad
  obtain ⟨p, hp, hlo, hhi⟩ := hpc
  have hpk := List.all_eq_true.1 hpieces p hp
  simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq] at hpk
  obtain ⟨⟨⟨⟨⟨⟨⟨had, hbd⟩, hanad⟩, hbn⟩, hlt⟩, had'⟩, hbd'⟩, hbn'⟩ := hpk
  have hS0 : (0:ℝ) < sl.S := by
    have : 0 < sl.S := by omega
    exact_mod_cast this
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
  set U : Set (Fin 4 → ℝ) := {ρ | (∀ i, 0 < ρ i) ∧ ∀ win ∈ sl.wins,
    ∀ s ∈ Icc ((win.1:ℝ) / sl.S) ((win.2:ℝ) / sl.S), ∃ i, nd (s / ρ i) < 1/7} with hU
  have Uopen : IsOpen U := by
    have h := isOpen_badConfig (n := 4) (1/7)
      (sl.wins.map fun win => ((0:ℝ), (win.1:ℝ) / sl.S, (win.2:ℝ) / sl.S))
    have hc : Continuous fun ρ : Fin 4 → ℝ => (ρ, (0 : Fin 4 → ℝ)) :=
      continuous_id.prodMk continuous_const
    have e : U = (fun ρ : Fin 4 → ℝ => (ρ, (0 : Fin 4 → ℝ))) ⁻¹'
        {c | (∀ i, 0 < c.1 i) ∧ ∀ w ∈ (sl.wins.map fun win =>
          ((0:ℝ), (win.1:ℝ) / sl.S, (win.2:ℝ) / sl.S)), ∀ s ∈ Icc w.2.1 w.2.2,
          ∃ i, nd ((s + w.1 * c.2 i) / c.1 i) < 1/7} := by
      ext ρ
      simp only [hU, mem_setOf_eq, mem_preimage, List.forall_mem_map, zero_mul, add_zero]
    rw [e]
    exact h.preimage hc
  set ρ0 : Fin 4 → ℝ := fun i => 1 / w i with hρ0
  have wpos : ∀ i, 0 < w i := fun i => lt_of_lt_of_le one_pos (h1 i)
  have ρ0U : ρ0 ∈ U := by
    refine ⟨fun i => by have := wpos i; positivity, fun win hwin s hs => ?_⟩
    by_contra hcon
    refine hbad ⟨0, s, ⟨win, hwin, hs.1, hs.2⟩, fun i => ?_⟩
    have : ¬ nd (s / ρ0 i) < 1/7 := fun h => hcon ⟨i, h⟩
    have e : s / ρ0 i = (0:ℕ) * (0:ℝ) + s * w i := by
      simp [hρ0, div_div_eq_mul_div]
    rw [e] at this
    exact not_lt.1 this
  set R : Set (Fin 4 → ℝ) := {ρ | a ≤ ρ 0 ∧ ρ 0 ≤ b ∧ ρ 0 ≤ 1 ∧ ρ 1 ≤ ρ 0 ∧ ρ 2 ≤ ρ 1 ∧
    ρ 3 ≤ ρ 2 ∧ 0 ≤ ρ 3} with hR
  set R' : Set (Fin 4 → ℝ) := {ρ | a < ρ 0 ∧ ρ 0 < b ∧ ρ 0 < 1 ∧ ρ 1 < ρ 0 ∧ ρ 2 < ρ 1 ∧
    ρ 3 < ρ 2 ∧ 0 < ρ 3} with hR'
  have R'open : IsOpen R' := by
    have c : ∀ i : Fin 4, Continuous fun ρ : Fin 4 → ℝ => ρ i := fun i => continuous_apply i
    exact (isOpen_lt continuous_const (c 0)).inter <| (isOpen_lt (c 0) continuous_const).inter <|
      (isOpen_lt (c 0) continuous_const).inter <| (isOpen_lt (c 1) (c 0)).inter <|
      (isOpen_lt (c 2) (c 1)).inter <| (isOpen_lt (c 3) (c 2)).inter <|
      isOpen_lt continuous_const (c 3)
  have R'sub : R' ⊆ interior R := by
    refine interior_maximal (fun ρ h => ?_) R'open
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := h
    exact ⟨k1.le, k2.le, k3.le, k4.le, k5.le, k6.le, k7.le⟩
  have ρ0R : ρ0 ∈ R := by
    have m01 : w 0 ≤ w 1 := hw (by decide)
    have m12 : w 1 ≤ w 2 := hw (by decide)
    have m23 : w 2 ≤ w 3 := hw (by decide)
    refine ⟨hlo, hhi, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hρ0]; rw [div_le_one (wpos 0)]; exact h1 0
    · exact one_div_le_one_div_of_le (wpos 0) m01
    · exact one_div_le_one_div_of_le (wpos 1) m12
    · exact one_div_le_one_div_of_le (wpos 2) m23
    · simp only [hρ0]; have := wpos 3; positivity
  set m : ℝ := (a + min b 1) / 2 with hm
  have am : a < min b 1 := lt_min ab a1
  have m1 : a < m := by rw [hm]; linarith
  have m2 : m < min b 1 := by rw [hm]; linarith
  set z : Fin 4 → ℝ := ![m, m/2, m/4, m/8] with hz
  have zR : z ∈ R' := by
    have mpos : 0 < m := lt_of_le_of_lt a0 m1
    have z0 : z 0 = m := rfl
    have z1 : z 1 = m/2 := rfl
    have z2 : z 2 = m/4 := rfl
    have z3 : z 3 = m/8 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [z0, z1, z2, z3]
    · exact m1
    · exact lt_of_lt_of_le m2 (min_le_left _ _)
    · exact lt_of_lt_of_le m2 (min_le_right _ _)
    all_goals linarith
  have ρ0cl : ρ0 ∈ closure (interior R) := by
    refine closure_mono R'sub ?_
    have ht : Tendsto (fun t : ℝ => (1 - t) • ρ0 + t • z) (nhdsWithin 0 (Ioi 0)) (nhds ρ0) := by
      have hc : Continuous fun t : ℝ => (1 - t) • ρ0 + t • z := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa using this
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht'
    obtain ⟨t0, t1⟩ := ht'
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := ρ0R
    obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := zR
    have s0 : 0 ≤ 1 - t := by linarith
    have comb : ∀ x x' y y' : ℝ, x ≤ y → x' < y' → (1 - t) * x + t * x' < (1 - t) * y + t * y' :=
      fun x x' y y' h h' => add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h s0)
        (mul_lt_mul_of_pos_left h' t0)
    have cc : ∀ c : ℝ, (1 - t) * c + t * c = c := fun c => by ring
    simp only [hR', mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := comb a a (ρ0 0) (z 0) k1 l1; rwa [cc] at this
    · have := comb (ρ0 0) (z 0) b b k2 l2; rwa [cc] at this
    · have := comb (ρ0 0) (z 0) 1 1 k3 l3; rwa [cc] at this
    · exact comb _ _ _ _ k4 l4
    · exact comb _ _ _ _ k5 l5
    · exact comb _ _ _ _ k6 l6
    · have := comb 0 0 (ρ0 3) (z 3) k7 l7; rwa [cc] at this
  -- a generic bad point
  set ι := {c : Fin 5 → ℤ // (fun i : Fin 4 => c i.succ) ≠ 0}
  set f : ι → (Fin 4 → ℝ) →L[ℝ] ℝ := fun c =>
    ∑ i : Fin 4, (c.1 i.succ : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i
    with hf
  have fapp : ∀ (c : ι) (y : Fin 4 → ℝ), f c y = ∑ i : Fin 4, (c.1 i.succ : ℝ) * y i := by
    intro c y
    simp [hf]
  have fne : ∀ c, f c ≠ 0 := by
    intro c h0
    obtain ⟨k, hk⟩ := Function.ne_iff.1 c.2
    have : f c (Pi.single k 1) = 0 := by rw [h0]; rfl
    rw [fapp, Finset.sum_eq_single k] at this
    · simp only [Pi.single_eq_same, mul_one] at this
      exact hk (by exact_mod_cast this)
    · intro i _ hi; simp [hi]
    · simp
  obtain ⟨y, yU, yR, ygen⟩ := exists_generic_bad f (fun c => -(c.1 0 : ℝ)) fne U R Uopen ρ0 ρ0U ρ0cl
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := interior_subset yR
  have ypos := yU.1
  set x : Fin 5 → ℝ := Fin.cons 1 y with hx
  have xgen : Generic x := by
    intro c hc h0
    have e : ∑ i, (c i : ℝ) * x i = (c 0 : ℝ) + ∑ i : Fin 4, (c i.succ : ℝ) * y i := by
      rw [Fin.sum_univ_succ]
      simp [hx]
    rw [e] at h0
    by_cases hlin : (fun i : Fin 4 => c i.succ) = 0
    · have hz' : ∀ i : Fin 4, c i.succ = 0 := fun i => congrFun hlin i
      simp only [hz', Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at h0
      have c0 : c 0 = 0 := by exact_mod_cast h0
      exact hc (funext fun i => Fin.cases c0 hz' i)
    · have := ygen ⟨c, hlin⟩
      rw [fapp] at this
      exact this (by linarith)
  have x1 : x 1 = y 0 := rfl
  have x2 : x 2 = y 1 := rfl
  have x3 : x 3 = y 2 := rfl
  have x4 : x 4 = y 3 := rfl
  have xnn : ∀ i, 0 ≤ x i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact zero_le_one
    · exact (ypos j).le
  have X : { X : Pt P 5 // X.x = x } := by
    refine ⟨{ G := G, x := x, hx := xnn, hg := xgen, h0 := fun _ => rfl, hD5 := le_rfl,
              hD9 := by norm_num, hn := by omega, ρ := y, Y := 0, hρ := ypos, hY := fun _ => le_rfl,
              hρx := fun i _ => ?_, hqs := hq1, hqs' := by omega,
              hwin := fun win hwin => ?_, bad := fun win hwin s hs1 hs2 => ?_ }, rfl⟩
    · have : (⟨i.val + 1, by omega⟩ : Fin 5) = i.succ := rfl
      rw [this, hx, Fin.cons_succ]
    · have hr := List.all_eq_true.1 hwr win hwin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      have hj : win.1 = 0 := by
        rw [hwins, List.mem_map] at hwin
        obtain ⟨v, _, rfl⟩ := hwin
        rfl
      exact ⟨hr.1.1, lt_of_lt_of_le hr.1.2 (by norm_num), lt_of_lt_of_le hr.2 (by norm_num),
        by rw [hj]; norm_num, fun h => absurd hj h⟩
    · rw [hwins, List.mem_map] at hwin
      obtain ⟨v, hv, rfl⟩ := hwin
      have eS : (sl.S:ℝ) = 7 * P.qs := by rw [hS]; push_cast; ring
      have mem : s / (7 * P.qs) ∈ Icc ((v.1:ℝ) / sl.S) ((v.2:ℝ) / sl.S) := by
        rw [← eS]
        exact ⟨div_le_div_of_nonneg_right hs1 hS0.le, div_le_div_of_nonneg_right hs2 hS0.le⟩
      obtain ⟨i, hi⟩ := yU.2 v hv _ mem
      exact ⟨i, by rw [hn4]; exact i.isLt, by simpa using hi⟩
  obtain ⟨X, eX⟩ := X
  refine H p hp X ?_
  rw [eX]
  -- the root constraints
  have vu : ∀ (i : ℕ) (h : i < 5) (c : ℕ), Val x (unit i c) 0 (c * x ⟨i, h⟩) c :=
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
  have two : ∀ (i j : ℕ) (hi : i < 5) (hj : j < 5) (s : Stack), Inv P x s →
      x ⟨j, hj⟩ ≤ x ⟨i, hi⟩ → Inv P x (push P s (unit i 1) (unit j 1)) := by
    intro i j hi hj s hs hle
    have v := (vu i hi 1).sub (vu j hj 1)
    simp only [Nat.add_zero, Nat.zero_add, Nat.cast_one, one_mul] at v
    exact inv_push G xgen hs v (big _ (by norm_num)) (by linarith)
  have s1 : Inv P x (push P ⟨0, 0, 0⟩ (unit 1 p.ad) p.an) := by
    have v := (vu 1 (by norm_num) p.ad).sub (vc p.an)
    simp only [Nat.add_zero, Nat.zero_add] at v
    refine inv_push G xgen inv0 v (big _ (by omega)) ?_
    have e : x ⟨1, by norm_num⟩ = y 0 := rfl
    rw [e]
    have := (div_le_iff₀ adR).1 (ha ▸ k1)
    linarith
  have s2 : Inv P x (push P (push P ⟨0, 0, 0⟩ (unit 1 p.ad) p.an) p.bn (unit 1 p.bd)) := by
    have v := (vc p.bn).sub (vu 1 (by norm_num) p.bd)
    simp only [Nat.add_zero, Nat.zero_add] at v
    refine inv_push G xgen s1 v (big _ (by omega)) ?_
    have e : x ⟨1, by norm_num⟩ = y 0 := rfl
    rw [e]
    have := (le_div_iff₀ bdR).1 (hb ▸ k2)
    linarith
  have s3 : Inv P x (push P (push P (push P ⟨0, 0, 0⟩ (unit 1 p.ad) p.an) p.bn (unit 1 p.bd))
      1 (unit 1 1)) := by
    have v := (vc 1).sub (vu 1 (by norm_num) 1)
    simp only [Nat.add_zero, Nat.zero_add, Nat.cast_one, one_mul] at v
    refine inv_push G xgen s2 v (big _ (by norm_num)) ?_
    have e : x ⟨1, by norm_num⟩ = y 0 := rfl
    rw [e]
    linarith
  exact two 3 4 (by norm_num) (by norm_num) _
    (two 2 3 (by norm_num) (by norm_num) _ (two 1 2 (by norm_num) (by norm_num) _ s3 k4) k5) k6

end RiffordN5.Ck
