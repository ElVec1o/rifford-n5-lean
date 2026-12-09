import LRSpectrumFull.RiffordN5.Multi
import LRSpectrumFull.RiffordN5.Check

/-!
# Soundness of the certificate checker
-/

open CoveringAtInfinity Set

namespace RiffordN5.Ck

/-! ## Digits -/

lemma digsum_lt {T : ℕ} : ∀ (m : ℕ) (d : ℕ → ℕ), (∀ i < m, d i < T) →
    ∑ i ∈ Finset.range m, d i * T ^ i < T ^ m
  | 0, _, _ => by simp
  | m+1, d, h => by
    have ih := digsum_lt m d (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h1 : d m + 1 ≤ T := h m (Nat.lt_succ_self m)
    rw [Finset.sum_range_succ, pow_succ']
    calc _ < T ^ m + d m * T ^ m := Nat.add_lt_add_right ih _
      _ = (d m + 1) * T ^ m := by ring
      _ ≤ T * T ^ m := Nat.mul_le_mul_right _ h1

lemma digit {T m : ℕ} {d : ℕ → ℕ} (hd : ∀ i < m, d i < T) {k : ℕ} (hk : k < m) :
    (∑ i ∈ Finset.range m, d i * T ^ i) / T ^ k % T = d k := by
  have hT : 0 < T := lt_of_le_of_lt (Nat.zero_le _) (hd k hk)
  have split : ∑ i ∈ Finset.range m, d i * T ^ i
      = (∑ i ∈ Finset.range k, d i * T ^ i) + T ^ k * (d k +
          T * ∑ i ∈ Finset.range (m - k - 1), d (k + 1 + i) * T ^ i) := by
    have e : m = k + (1 + (m - k - 1)) := by omega
    conv_lhs => rw [e]
    rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
    simp only [add_zero]
    congr 1
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show k + (1 + i) = k + 1 + i by ring, show k + 1 + i = k + i + 1 by ring, pow_succ,
        pow_add]
      ring
  have low := digsum_lt k d (fun i hi => hd i (lt_trans hi hk))
  rw [split, Nat.add_mul_div_left _ _ (pow_pos hT k), Nat.div_eq_of_lt low, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd k hk)]

/-! ## Linear forms -/

variable {D : ℕ}

/-- The packed vector `v`. -/
def pk (v : Fin D → ℕ) : ℕ := ∑ i, v i * 2 ^ (96 * i.val)

def ev (x : Fin D → ℝ) (v : Fin D → ℕ) : ℝ := ∑ i, (v i : ℝ) * x i

/-- `(p, q)` packs a form with coefficients at most `B` and value `r` at `x`. -/
def Val (x : Fin D → ℝ) (p q : ℕ) (r : ℝ) (B : ℕ) : Prop :=
  ∃ u v : Fin D → ℕ, p = pk u ∧ q = pk v ∧ (∀ i, u i ≤ B) ∧ (∀ i, v i ≤ B) ∧ r = ev x u - ev x v

lemma pk_add (u v : Fin D → ℕ) : pk (u + v) = pk u + pk v := by
  simp only [pk, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma ev_add (x : Fin D → ℝ) (u v : Fin D → ℕ) : ev x (u + v) = ev x u + ev x v := by
  simp only [ev, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

lemma Val.zero (x : Fin D → ℝ) : Val x 0 0 0 0 :=
  ⟨0, 0, by simp [pk], by simp [pk], by simp, by simp, by simp [ev]⟩

lemma Val.add {x : Fin D → ℝ} {p q p' q' B B' : ℕ} {r r' : ℝ} (h : Val x p q r B)
    (h' : Val x p' q' r' B') : Val x (p + p') (q + q') (r + r') (B + B') := by
  obtain ⟨u, v, a, b, c, d, e⟩ := h
  obtain ⟨u', v', a', b', c', d', e'⟩ := h'
  refine ⟨u + u', v + v', by rw [pk_add, a, a'], by rw [pk_add, b, b'],
    fun i => Nat.add_le_add (c i) (c' i), fun i => Nat.add_le_add (d i) (d' i), ?_⟩
  rw [ev_add, ev_add, e, e']; ring

lemma Val.neg {x : Fin D → ℝ} {p q B : ℕ} {r : ℝ} (h : Val x p q r B) : Val x q p (-r) B := by
  obtain ⟨u, v, a, b, c, d, e⟩ := h
  exact ⟨v, u, b, a, d, c, by rw [e]; ring⟩

lemma Val.sub {x : Fin D → ℝ} {p q p' q' B B' : ℕ} {r r' : ℝ} (h : Val x p q r B)
    (h' : Val x p' q' r' B') : Val x (p + q') (q + p') (r - r') (B + B') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma Val.mono {x : Fin D → ℝ} {p q B B' : ℕ} {r : ℝ} (h : Val x p q r B) (hB : B ≤ B') :
    Val x p q r B' := by
  obtain ⟨u, v, a, b, c, d, e⟩ := h
  exact ⟨u, v, a, b, fun i => le_trans (c i) hB, fun i => le_trans (d i) hB, e⟩

lemma Val.smul {x : Fin D → ℝ} {p q B : ℕ} {r : ℝ} (k : ℕ) (h : Val x p q r B) :
    Val x (k * p) (k * q) (k * r) (k * B) := by
  induction k with
  | zero => simpa using Val.zero x
  | succ k ih =>
    have := ih.add h
    rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    exact this

lemma unit_eq (i c : ℕ) : unit i c = c * 2 ^ (96 * i) := by
  unfold unit; exact Nat.shiftLeft_eq _ _

lemma Val.const {x : Fin D → ℝ} (i : ℕ) (h : i < D) (c : ℕ) :
    Val x (unit i c) 0 (c * x ⟨i, h⟩) c := by
  refine ⟨Pi.single ⟨i, h⟩ c, 0, ?_, by simp [pk], ?_, by simp, ?_⟩
  · rw [unit_eq, pk, Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro j
    by_cases hj : j = ⟨i, h⟩
    · subst hj; simp
    · simp [hj]
  · have : ev x (0 : Fin D → ℕ) = 0 := by simp [ev]
    rw [this, sub_zero, ev, Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro b _ hb; simp [hb]
    · simp

/-- Extension of a vector by zero. -/
def ext (v : Fin D → ℕ) (i : ℕ) : ℕ := if h : i < D then v ⟨i, h⟩ else 0

lemma pk_range (v : Fin D → ℕ) : pk v = ∑ i ∈ Finset.range D, ext v i * (2 ^ 96) ^ i := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ext
  rw [dif_pos i.isLt, Fin.eta, pow_mul]

lemma pk_lt {v : Fin D → ℕ} (h : ∀ i, v i < 2 ^ 96) : pk v < 2 ^ (96 * D) := by
  rw [pk_range, pow_mul]
  refine digsum_lt D _ fun i hi => ?_
  unfold ext
  rw [dif_pos hi]
  exact h _

lemma testBit_pk {v : Fin D → ℕ} (h : ∀ i, v i < 2 ^ 96) (k : Fin D) :
    (pk v).testBit (96 * k.val + 95) = (v k).testBit 95 := by
  have e : pk v / 2 ^ (96 * k.val) % 2 ^ 96 = v k := by
    rw [pk_range, pow_mul]
    rw [digit (fun i hi => by unfold ext; rw [dif_pos hi]; exact h _) k.isLt]
    unfold ext
    rw [dif_pos k.isLt, Fin.eta]
  have : (v k).testBit 95 = (pk v / 2 ^ (96 * k.val) % 2 ^ 96).testBit 95 := by rw [e]
  rw [this, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]
  simp

lemma testBit_95 {a : ℕ} (h : a < 2 ^ 96) (ht : a.testBit 95 = true) : 2 ^ 95 ≤ a :=
  Nat.ge_two_pow_of_testBit ht

/-- The top-bit test: all positive coefficients are at most the negative ones. -/
lemma le_of_land {x : Fin D → ℝ} (hx : ∀ i, 0 ≤ x i) {H a b B : ℕ} {r : ℝ}
    (hH : H = pk (fun _ : Fin D => 2 ^ 95)) (hB : B < 2 ^ 95) (h : Val x a b r B)
    (ht : Nat.land (b + H - a) H = H) : r ≤ 0 := by
  obtain ⟨u, v, ea, eb, hu, hv, er⟩ := h
  set w : Fin D → ℕ := fun i => v i + 2 ^ 95 - u i with hw
  have hui : ∀ i, u i < 2 ^ 95 := fun i => lt_of_le_of_lt (hu i) hB
  have hvi : ∀ i, v i < 2 ^ 95 := fun i => lt_of_le_of_lt (hv i) hB
  have e96 : (2:ℕ) ^ 96 = 2 ^ 95 + 2 ^ 95 := by rw [pow_succ]; ring
  have hwlt : ∀ i, w i < 2 ^ 96 := fun i => by
    have := hvi i; simp only [hw]; omega
  have hsum : pk w + a = b + H := by
    rw [ea, eb, hH, ← pk_add, ← pk_add]
    refine congrArg pk (funext fun i => ?_)
    simp only [Pi.add_apply, hw]
    have := hui i; omega
  have hsub : b + H - a = pk w := by omega
  rw [hsub] at ht
  have key : ∀ k, u k ≤ v k := by
    intro k
    have hHk : H.testBit (96 * k.val + 95) = true := by
      rw [hH, testBit_pk (fun _ => by rw [e96]; have := Nat.two_pow_pos 95; omega) k,
        Nat.testBit_two_pow_self]
    have h1 : (Nat.land (pk w) H).testBit (96 * k.val + 95) = true := by rw [ht]; exact hHk
    have h2 : (pk w &&& H).testBit (96 * k.val + 95) = true := h1
    rw [Nat.testBit_and, Bool.and_eq_true] at h2
    have h3 := h2.1
    rw [testBit_pk hwlt k] at h3
    have := testBit_95 (hwlt k) h3
    simp only [hw] at this
    have := hui k; omega
  rw [er, sub_nonpos]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast key i) (hx i)

/-! ## The stack -/

/-- The parameters are consistent and in range. -/
structure Good (P : Params) (D : ℕ) : Prop where
  hD : P.D = D
  hblk : P.blk = 96 * D
  hmod : P.mod = 2 ^ P.blk
  hH : P.H = pk (fun _ : Fin D => 2 ^ 95)

def Bnd : ℕ := 2 ^ 48

/-- Every stacked form is strictly positive at `x`. -/
def Inv (P : Params) (x : Fin D → ℝ) (s : Stack) : Prop :=
  ∃ f g : ℕ → ℕ, s.p = ∑ k ∈ Finset.range s.n, f k * P.mod ^ k ∧
    s.q = ∑ k ∈ Finset.range s.n, g k * P.mod ^ k ∧
    ∀ k < s.n, f k < P.mod ∧ g k < P.mod ∧ ∃ r : ℝ, 0 < r ∧ Val x (f k) (g k) r Bnd

lemma Val.lt_mod {P : Params} (G : Good P D) {x : Fin D → ℝ} {p q B : ℕ} {r : ℝ}
    (h : Val x p q r B) (hB : B < 2 ^ 96) : p < P.mod ∧ q < P.mod := by
  obtain ⟨u, v, a, b, c, d, _⟩ := h
  rw [G.hmod, G.hblk, a, b]
  exact ⟨pk_lt fun i => lt_of_le_of_lt (c i) hB, pk_lt fun i => lt_of_le_of_lt (d i) hB⟩

/-- Integer independence of `x`. -/
def Generic (x : Fin D → ℝ) : Prop := ∀ c : Fin D → ℤ, c ≠ 0 → ∑ i, (c i : ℝ) * x i ≠ 0

lemma Val.ne_zero {x : Fin D → ℝ} (hg : Generic x) {p q B : ℕ} {r : ℝ} (h : Val x p q r B)
    (hne : p ≠ q) : r ≠ 0 := by
  obtain ⟨u, v, a, b, _, _, e⟩ := h
  have huv : (fun i => (u i : ℤ) - v i) ≠ 0 := by
    intro h0
    refine hne ?_
    rw [a, b]
    refine congrArg pk (funext fun i => ?_)
    have := congrFun h0 i
    simp only [Pi.zero_apply] at this
    omega
  have := hg _ huv
  have e' : r = ∑ i, (((u i : ℤ) - v i : ℤ) : ℝ) * x i := by
    rw [e, ev, ev, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rwa [e']

lemma Val.eq_zero {x : Fin D → ℝ} {p q B : ℕ} {r : ℝ} (h : Val x p q r B) (hB : B < 2 ^ 96)
    (e : p = q) : r = 0 := by
  obtain ⟨u, v, a, b, c, d, er⟩ := h
  have hu : ∀ i, u i < 2 ^ 96 := fun i => lt_of_le_of_lt (c i) hB
  have hv : ∀ i, v i < 2 ^ 96 := fun i => lt_of_le_of_lt (d i) hB
  have huv : u = v := by
    funext k
    have dig : ∀ w : Fin D → ℕ, (∀ i, w i < 2 ^ 96) → pk w / 2 ^ (96 * k.val) % 2 ^ 96 = w k := by
      intro w hw
      rw [pk_range, pow_mul, digit (fun i hi => by unfold ext; rw [dif_pos hi]; exact hw _) k.isLt]
      unfold ext
      rw [dif_pos k.isLt, Fin.eta]
    rw [← dig u hu, ← dig v hv, ← a, ← b, e]
  rw [er, huv, sub_self]

lemma force_eq {α : Sort*} (x : ℕ) (k : ℕ → α) : force x k = k x := by
  cases x <;> rfl

lemma bindS_eq {α : Sort*} (s : Stack) (k : Stack → α) : bindS s k = k s := by
  unfold bindS
  simp only [force_eq]

lemma inv_push {P : Params} (G : Good P D) {x : Fin D → ℝ} (hg : Generic x) {s : Stack}
    (hs : Inv P x s) {p q B : ℕ} {r : ℝ} (h : Val x p q r B) (hB : B ≤ Bnd) (hr : 0 ≤ r) :
    Inv P x (push P s p q) := by
  unfold push
  by_cases hpq : p = q
  · rw [show Nat.beq p q = true from by rw [hpq]; exact Nat.beq_refl q]
    exact hs
  have hb : Nat.beq p q = false := by
    cases h' : Nat.beq p q
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h') hpq
  rw [hb]
  simp only [cond_false, force_eq]
  have hrpos : 0 < r := lt_of_le_of_ne hr (h.ne_zero hg hpq).symm
  have hBlt : B < 2 ^ 96 := lt_of_le_of_lt hB (by unfold Bnd; norm_num)
  obtain ⟨hpm, hqm⟩ := h.lt_mod G hBlt
  obtain ⟨f, f', e1, e2, e3⟩ := hs
  have shift : ∀ a : ℕ, Nat.shiftLeft a (Nat.mul s.n P.blk) = a * P.mod ^ s.n := by
    intro a
    show a <<< (s.n * P.blk) = _
    rw [Nat.shiftLeft_eq, G.hmod, ← pow_mul, Nat.mul_comm P.blk]
  refine ⟨Function.update f s.n p, Function.update f' s.n q, ?_, ?_, ?_⟩
  · show s.p + Nat.shiftLeft p (Nat.mul s.n P.blk) = _
    rw [shift, Finset.sum_range_succ, Function.update_self, e1]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_range.1 hk).ne]
  · show s.q + Nat.shiftLeft q (Nat.mul s.n P.blk) = _
    rw [shift, Finset.sum_range_succ, Function.update_self, e2]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_range.1 hk).ne]
  · intro k hk
    by_cases hkn : k = s.n
    · subst hkn
      simp only [Function.update_self]
      exact ⟨hpm, hqm, r, hrpos, h.mono hB⟩
    · simp only [Function.update_of_ne hkn]
      exact e3 k (lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn)

/-! ## Certificates -/

lemma certLoop_sound {P : Params} (G : Good P D) {x : Fin D → ℝ} (hx : ∀ i, 0 ≤ x i) {s : Stack}
    (hs : Inv P x s) : ∀ (fuel c a b k : ℕ) (r : ℝ), k + fuel ≤ 12 → 0 ≤ r →
    Val x a b r (k * (2 ^ 40 * Bnd)) → certLoop P s fuel c a b = true → False := by
  obtain ⟨f, g, e1, e2, e3⟩ := hs
  intro fuel
  induction fuel with
  | zero => intro c a b k r _ _ _ h; simp [certLoop] at h
  | succ fuel ih =>
    intro c a b k r hk hr hv h
    simp only [certLoop, force_eq] at h
    set t := Nat.mod c 72057594037927936 with ht
    set idx := Nat.mod t 65536 with hidx
    set lam := Nat.shiftRight t 16 with hlam
    cases hc : (Nat.ble (Nat.succ idx) s.n && Nat.ble 1 lam)
    · rw [hc] at h; exact Bool.false_ne_true h
    rw [hc] at h
    simp only [cond_true] at h
    rw [Bool.and_eq_true] at hc
    have hi : idx < s.n := Nat.le_of_ble_eq_true hc.1
    have hl : 1 ≤ lam := Nat.le_of_ble_eq_true hc.2
    have hlt : lam < 2 ^ 40 := by
      have h1 : t < 72057594037927936 := Nat.mod_lt _ (by norm_num)
      show t >>> 16 < _
      rw [Nat.shiftRight_eq_div_pow]
      omega
    obtain ⟨_, _, r', hr', hv'⟩ := e3 idx hi
    have get : ∀ (sp : ℕ) (d : ℕ → ℕ), sp = ∑ k ∈ Finset.range s.n, d k * P.mod ^ k →
        (∀ k < s.n, d k < P.mod) →
        Nat.mod (Nat.shiftRight sp (Nat.mul idx P.blk)) P.mod = d idx := by
      intro sp d e hd
      show (sp >>> (idx * P.blk)) % P.mod = _
      rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm, pow_mul, ← G.hmod, e, digit hd hi]
    rw [get s.p f e1 (fun k hk => (e3 k hk).1), get s.q g e2 (fun k hk => (e3 k hk).2.1)] at h
    have hv'' : Val x (a + lam * f idx) (b + lam * g idx) (r + lam * r')
        ((k+1) * (2 ^ 40 * Bnd)) := by
      refine (hv.add (hv'.smul lam)).mono ?_
      have : lam * Bnd ≤ 2 ^ 40 * Bnd := Nat.mul_le_mul_right _ hlt.le
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left this _
    have hpos : 0 < r + lam * r' := by
      have : (0:ℝ) < lam := by exact_mod_cast hl
      have := mul_pos this hr'
      linarith
    change cond (Nat.beq (Nat.shiftRight c 56) 0)
      (Nat.beq (Nat.land (b + lam * g idx + P.H - (a + lam * f idx)) P.H) P.H)
      (certLoop P s fuel (Nat.shiftRight c 56) (a + lam * f idx) (b + lam * g idx)) = true at h
    cases hz : Nat.beq (Nat.shiftRight c 56) 0
    · rw [hz, cond_false] at h
      exact ih _ _ _ (k+1) _ (by omega) hpos.le hv'' h
    · rw [hz, cond_true] at h
      have hB : (k+1) * (2 ^ 40 * Bnd) < 2 ^ 95 := by
        have : (k+1) * (2 ^ 40 * Bnd) ≤ 12 * (2 ^ 40 * Bnd) := Nat.mul_le_mul_right _ (by omega)
        exact lt_of_le_of_lt this (by unfold Bnd; norm_num)
      have := le_of_land hx G.hH hB hv'' (Nat.eq_of_beq_eq_true h)
      linarith

lemma certOK_sound {P : Params} (G : Good P D) {x : Fin D → ℝ} (hx : ∀ i, 0 ≤ x i) {s : Stack}
    (hs : Inv P x s) {c : ℕ} (h : certOK P s c = true) : False :=
by
  unfold certOK at h
  rw [bindS_eq] at h
  exact certLoop_sound G hx hs 12 c 0 0 0 0 le_rfl le_rfl ((Val.zero x).mono (Nat.zero_le _)) h

/-- Certificate after pushing one form that is nonnegative at `x`. -/
lemma cert_push {P : Params} (G : Good P D) {x : Fin D → ℝ} (hx : ∀ i, 0 ≤ x i) (hg : Generic x)
    {s : Stack} (hs : Inv P x s) {p q B : ℕ} {r : ℝ} (h : Val x p q r B) (hB : B ≤ Bnd)
    {c : ℕ} (hc : certOK P (push P s p q) c = true) (hr : 0 ≤ r) : False :=
  certOK_sound G hx (inv_push G hg hs h hB hr) hc

lemma refute_sound {P : Params} (G : Good P D) {x : Fin D → ℝ} (hx : ∀ i, 0 ≤ x i) (hg : Generic x)
    {s : Stack} (hs : Inv P x s) {p q B : ℕ} {r : ℝ} (h : Val x p q r B) (hB : B ≤ Bnd)
    {c : ℕ} (hc : refute P s p q c = true) (hr : 0 < r) : False := by
  unfold refute at hc
  rw [Bool.or_eq_true] at hc
  rcases hc with e | hc
  · have := h.eq_zero (lt_of_le_of_lt hB (by unfold Bnd; norm_num)) (Nat.eq_of_beq_eq_true e)
    linarith
  · exact cert_push G hx hg hs h hB hc hr.le

lemma canon_val (x : Fin D → ℝ) (h : ℕ) : ∀ n, n ≤ D →
    ∃ r, Val x (canon h n) 0 r (n * 2 ^ 40)
  | 0, _ => ⟨0, (Val.zero x).mono (Nat.zero_le _)⟩
  | n+1, hn => by
    obtain ⟨r, hr⟩ := canon_val x h n (by omega)
    have hlt : Nat.mod (Nat.shiftRight h (Nat.mul 96 n)) 1099511627776 ≤ 2 ^ 40 :=
      le_of_lt (Nat.mod_lt _ (by norm_num))
    have := hr.add ((Val.const (x := x) n (by omega)
      (Nat.mod (Nat.shiftRight h (Nat.mul 96 n)) 1099511627776)).mono hlt)
    refine ⟨_, (by simpa [canon, Nat.succ_mul] using this)⟩

/-! ## The runners -/

/-- The point studied by one tree. -/
structure Pt (P : Params) (D : ℕ) where
  G : Good P D
  x : Fin D → ℝ
  hx : ∀ i, 0 ≤ x i
  hg : Generic x
  h0 : ∀ h : 0 < D, x ⟨0, h⟩ = 1
  hD5 : 5 ≤ D
  hD9 : D ≤ 9
  ρ : Fin 4 → ℝ
  Y : Fin 4 → ℝ
  hρ : ∀ i, 0 < ρ i
  hY : ∀ i, 0 ≤ Y i
  hρx : ∀ (i : Fin 4) (h : i.val + 1 < D), x ⟨i.val + 1, h⟩ = ρ i
  hqs : 1 ≤ P.qs
  hqs' : P.qs < 2 ^ 20
  hn : P.n ≤ 4
  /-- a window with nonzero dilation needs the offset coordinates -/
  hwin : ∀ w ∈ P.wins, 1 ≤ w.2.1 ∧ w.2.1 < 2 ^ 20 ∧ w.2.2 < 2 ^ 20 ∧ w.1 < 2 ^ 10 ∧
    (w.1 ≠ 0 → D = 9 ∧ ∀ (i : Fin 4) (h : i.val + 5 < D), x ⟨i.val + 5, h⟩ = Y i)
  /-- the configuration is bad on every window (time scaled by `7 qs`) -/
  bad : ∀ w ∈ P.wins, ∀ s : ℝ, (w.2.1:ℝ) ≤ s → s ≤ w.2.2 →
    ∃ i : Fin 4, i.val < P.n ∧ nd ((s / (7 * P.qs) + w.1 * Y i) / ρ i) < 1/7

variable {P : Params}

def Pt.arcA (X : Pt P D) (j : ℕ) (i : Fin 4) (m : ℤ) : ℝ :=
  (7 * (m:ℝ) - 1) * P.qs * X.ρ i - 7 * P.qs * j * X.Y i

def Pt.arcB (X : Pt P D) (j : ℕ) (i : Fin 4) (m : ℤ) : ℝ :=
  (7 * (m:ℝ) + 1) * P.qs * X.ρ i - 7 * P.qs * j * X.Y i

/-- Coefficient on `ρ` of runner `r ∈ 1..4`. -/
lemma Pt.vρ (X : Pt P D) (i : Fin 4) (c : ℕ) :
    Val X.x (unit (i.val + 1) c) 0 (c * X.ρ i) c := by
  have h : i.val + 1 < D := by have := i.isLt; have := X.hD5; omega
  have := Val.const (x := X.x) (i.val + 1) h c
  rwa [X.hρx i h] at this

/-- Coefficient `c` on the offset of runner `i`; only used when the dilation is nonzero. -/
lemma Pt.vY (X : Pt P D) {j : ℕ} (hj : ∃ w ∈ P.wins, w.1 = j) (i : Fin 4) :
    Val X.x (unit (4 + (i.val + 1)) (7 * P.qs * j)) 0 (7 * P.qs * j * X.Y i) (7 * P.qs * j) := by
  obtain ⟨w, hw, rfl⟩ := hj
  by_cases h0 : w.1 = 0
  · have e : unit (4 + (i.val + 1)) (7 * P.qs * w.1) = 0 := by
      rw [unit_eq, h0]; simp
    rw [e, h0]
    simpa using Val.zero X.x
  · obtain ⟨_, _, _, _, h⟩ := X.hwin w hw
    obtain ⟨h9, hY⟩ := h h0
    have hlt : i.val + 5 < D := by have := i.isLt; omega
    have := Val.const (x := X.x) (i.val + 5) hlt (7 * P.qs * w.1)
    rw [hY i hlt] at this
    rw [show 4 + (i.val + 1) = i.val + 5 by omega]
    push_cast at this ⊢
    exact this

lemma Pt.jbound (X : Pt P D) {j : ℕ} (hj : ∃ w ∈ P.wins, w.1 = j) : j < 2 ^ 10 := by
  obtain ⟨w, hw, rfl⟩ := hj
  exact (X.hwin w hw).2.2.2.1

def B45 : ℕ := 2 ^ 45

attribute [local irreducible] B45 Bnd unit

lemma Pt.vA (X : Pt P D) {j : ℕ} (hj : ∃ w ∈ P.wins, w.1 = j) (i : Fin 4) (m : ℕ) (hm : m < 2 ^ 20) :
    Val X.x (Ap P.qs (i.val + 1) m) (An P.qs (i.val + 1) j) (X.arcA j i m) B45 := by
  have hq := X.hqs'
  have hjj := X.jbound hj
  have h1 := X.vρ i (7 * m * P.qs)
  have h2 := X.vρ i P.qs
  have h3 := X.vY hj i
  have h4 := h1.sub (h2.add h3)
  have b1 : 7 * m * P.qs ≤ 7 * 2 ^ 20 * 2 ^ 20 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hm.le) hq.le
  have b2 : 7 * P.qs * j ≤ 7 * 2 ^ 20 * 2 ^ 10 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hq.le) hjj.le
  simp only [Nat.add_zero, Nat.zero_add] at h4
  have h5 := h4.mono (B' := B45) (by unfold B45; omega)
  have e : X.arcA j i (m:ℤ) = ((7 * m * P.qs : ℕ):ℝ) * X.ρ i
      - ((P.qs:ℝ) * X.ρ i + 7 * P.qs * j * X.Y i) := by
    unfold Pt.arcA; push_cast; ring
  rw [e]
  exact h5

lemma Pt.vB (X : Pt P D) {j : ℕ} (hj : ∃ w ∈ P.wins, w.1 = j) (i : Fin 4) (m : ℕ) (hm : m < 2 ^ 20) :
    Val X.x (Bp P.qs (i.val + 1) m) (Bn P.qs (i.val + 1) j) (X.arcB j i m) B45 := by
  have hq := X.hqs'
  have hjj := X.jbound hj
  have h1 := X.vρ i (7 * m * P.qs + P.qs)
  have h3 := X.vY hj i
  have h4 := h1.sub h3
  have b1 : 7 * m * P.qs ≤ 7 * 2 ^ 20 * 2 ^ 20 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hm.le) hq.le
  have b2 : 7 * P.qs * j ≤ 7 * 2 ^ 20 * 2 ^ 10 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hq.le) hjj.le
  simp only [Nat.add_zero, Nat.zero_add] at h4
  have h5 := h4.mono (B' := B45) (by unfold B45; omega)
  have e : X.arcB j i (m:ℤ) = ((7 * m * P.qs + P.qs : ℕ):ℝ) * X.ρ i - 7 * P.qs * j * X.Y i := by
    unfold Pt.arcB; push_cast; ring
  rw [e]
  exact h5

/-- Meaning of a chain state at the point. -/
structure ChainOK (X : Pt P D) (c : ChainSt) (jv e : ℝ) (prev : Option ℝ) : Prop where
  ha : c.a ≤ 4
  hj : ∃ w ∈ P.wins, w.1 = c.j
  hhi : c.hi < 2 ^ 20
  hJ : Val X.x c.J 0 jv B45
  he : Val X.x c.ep c.en e (2 * B45)
  he0 : 1 ≤ e
  hp : match prev with
    | none => c.prev = none
    | some p => ∃ pp pn, c.prev = some (pp, pn) ∧ Val X.x pp pn p (4 * B45)

def LevelSound (X : Pt P D) (s : Stack) : Prop := Inv P X.x s → False

/-- The chain of the tracked runners from `e`. -/
def TChain (X : Pt P D) (c : ChainSt) (a : ℕ) (ha : a ≤ 4) (jv e : ℝ) (prev : Option ℝ) : Prop :=
  Chain (fun k : Fin a × ℤ => X.arcA c.j (Fin.castLE ha k.1) k.2)
    (fun k => X.arcB c.j (Fin.castLE ha k.1) k.2) jv c.hi e prev

def ChainSound (X : Pt P D) (s : Stack) (c : ChainSt) : Prop :=
  ∀ (ha : c.a ≤ 4) (jv e : ℝ) (prev : Option ℝ), ChainOK X c jv e prev →
    TChain X c c.a ha jv e prev → Inv P X.x s → False

def RecSound (X : Pt P D) (rec : Rec) : Prop :=
  ∀ s m t t', rec s m t = some t' →
    match m with
    | none => LevelSound X s
    | some c => ChainSound X s c

lemma bindC_eq {α : Sort*} (c : ChainSt) (k : ChainSt → α) : bindC c k = k c := by
  obtain ⟨a, j, hi, J, ep, en, prev⟩ := c
  cases prev with
  | none => simp only [bindC, force_eq]
  | some p => obtain ⟨pp, pn⟩ := p; simp only [bindC, force_eq]

lemma kids_sound {rec : Rec} {s : Stack} {c : ChainSt} {i : ℕ} :
    ∀ (k m : ℕ) (t t' : List ℕ), kids P rec s c i k m t = some t' →
      ∀ m', m ≤ m' → m' < m + k → ∃ u u', rec (branch P s c i m') (some (child P c i m')) u = some u'
  | 0, m, _, _, _, m', h1, h2 => by omega
  | k+1, m, t, t', h, m', h1, h2 => by
    unfold kids at h
    simp only [bindS_eq, bindC_eq] at h
    cases hr : rec (branch P s c i m) (some (child P c i m)) t with
    | none => rw [hr] at h; cases h
    | some u =>
      rw [hr] at h
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact ⟨_, _, hr⟩
      · exact kids_sound k (m+1) u t' h m' hlt (by omega)

/-- What an accepted runner block provides. -/
def RunnerOK (rec : Rec) (s : Stack) (c : ChainSt) (i : ℕ) : Prop :=
  ∃ lo k : ℕ, lo + k < 2 ^ 20 ∧
    (∀ l, lo = l + 1 → ∃ h, refute P s (Nat.add (Bp P.qs i l) c.en)
      (Nat.add (Bn P.qs i c.j) c.ep) h = true) ∧
    (∀ m, lo ≤ m → m < lo + k → ∃ u u', rec (branch P s c i m) (some (child P c i m)) u = some u') ∧
    ∃ h, refute P s (Nat.add (Nat.add c.ep c.J) (An P.qs i c.j))
      (Nat.add c.en (Ap P.qs i (lo + k))) h = true

lemma after_sound {rec : Rec} {s : Stack} {c : ChainSt} {i lo : ℕ} {t t' : List ℕ}
    (h : (match t with
      | [] => none
      | k :: t =>
        cond (Nat.ble (Nat.add lo k) 1048575)
          (match kids P rec s c i k lo t with
           | none => none
           | some [] => none
           | some (h :: t') =>
             cond (refute P s (Nat.add (Nat.add c.ep c.J) (An P.qs i c.j))
                (Nat.add c.en (Ap P.qs i (Nat.add lo k))) h) (some t') none)
          none) = some t') :
    ∃ k : ℕ, lo + k < 2 ^ 20 ∧
    (∀ m, lo ≤ m → m < lo + k → ∃ u u', rec (branch P s c i m) (some (child P c i m)) u = some u') ∧
    ∃ h, refute P s (Nat.add (Nat.add c.ep c.J) (An P.qs i c.j))
      (Nat.add c.en (Ap P.qs i (lo + k))) h = true := by
  cases t with
  | nil => cases h
  | cons k t =>
    dsimp only at h
    cases hb : Nat.ble (Nat.add lo k) 1048575
    · rw [hb] at h; cases h
    rw [hb, cond_true] at h
    have hk : lo + k ≤ 1048575 := Nat.le_of_ble_eq_true hb
    cases hr : kids P rec s c i k lo t with
    | none => rw [hr] at h; cases h
    | some u =>
      rw [hr] at h
      cases u with
      | nil => cases h
      | cons hc u =>
        dsimp only at h
        refine ⟨k, by omega, kids_sound k lo t _ hr, hc, ?_⟩
        cases hcert : refute P s (Nat.add (Nat.add c.ep c.J) (An P.qs i c.j))
          (Nat.add c.en (Ap P.qs i (Nat.add lo k))) hc
        · rw [hcert] at h; cases h
        · rfl

lemma runner_sound {rec : Rec} {s : Stack} {c : ChainSt} {i : ℕ} {t t' : List ℕ}
    (h : runner P rec s c i t = some t') : RunnerOK (P := P) rec s c i := by
  unfold runner at h
  cases t with
  | nil => cases h
  | cons lo t =>
    dsimp only at h
    cases lo with
    | zero =>
      obtain ⟨k, h1, h2, h3⟩ := after_sound h
      exact ⟨0, k, h1, fun l hl => by omega, h2, h3⟩
    | succ l =>
      dsimp only at h
      cases t with
      | nil => cases h
      | cons hc t =>
        dsimp only at h
        cases hcert : refute P s (Nat.add (Bp P.qs i l) c.en)
            (Nat.add (Bn P.qs i c.j) c.ep) hc
        · rw [hcert] at h; cases h
        rw [hcert, cond_true] at h
        obtain ⟨k, h1, h2, h3⟩ := after_sound h
        refine ⟨l+1, k, h1, fun l' hl => ?_, h2, h3⟩
        obtain rfl : l' = l := by omega
        exact ⟨hc, hcert⟩

lemma runners_sound {rec : Rec} {s : Stack} {c : ChainSt} :
    ∀ (n i : ℕ) (t t' : List ℕ), runners P rec s c n i t = some t' →
      ∀ i', i ≤ i' → i' < i + n → RunnerOK (P := P) rec s c i'
  | 0, i, _, _, _, i', h1, h2 => by omega
  | n+1, i, t, t', h, i', h1, h2 => by
    unfold runners at h
    cases hr : runner P rec s c i t with
    | none => rw [hr] at h; cases h
    | some u =>
      rw [hr] at h
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact runner_sound hr
      · exact runners_sound n (i+1) u t' h i' hlt (by omega)

/-! ## Chain nodes -/

lemma stepChain_sound (X : Pt P D) {rec : Rec} (hrec : RecSound X rec) {s : Stack} {c : ChainSt}
    {t t' : List ℕ} (h : stepChain P rec s c t = some t') : ChainSound X s c := by
  intro ha jv e prev hc hchain hs
  have G := X.G
  have vhi : Val X.x c.hi 0 (c.hi:ℝ) B45 := by
    have hD : 0 < D := lt_of_lt_of_le (by norm_num) X.hD5
    have := Val.const (x := X.x) 0 hD c.hi
    rw [X.h0 hD, mul_one] at this
    have e0 : unit 0 c.hi = c.hi := by rw [unit_eq]; simp
    rw [e0] at this
    exact this.mono (le_of_lt (lt_of_lt_of_le hc.hhi (by unfold B45; norm_num)))
  -- `g = e + J - E1`
  have vg : Val X.x (Nat.add c.ep c.J) (Nat.add c.en c.hi) (e + jv - c.hi) (4 * B45) := by
    have := (hc.he.add hc.hJ).sub vhi
    simp only [Nat.add_zero] at this
    exact this.mono (by omega)
  have hB : 4 * B45 ≤ Bnd := by unfold B45 Bnd; norm_num
  have hB' : 6 * B45 ≤ Bnd := by unfold B45 Bnd; norm_num
  match t, h with
  | 0 :: hcert :: u, h =>
    simp only [stepChain] at h
    cases hk : certOK P s hcert
    · rw [hk] at h; cases h
    · exact certOK_sound G X.hx hs hk
  | 3 :: u, h =>
    simp only [stepChain, bindS_eq] at h
    cases hr : rec (push P s (Nat.add c.ep c.J) (Nat.add c.en c.hi)) none u with
    | none => rw [hr] at h; cases h
    | some u1 =>
      rw [hr] at h
      dsimp only at h
      cases hchain with
      | done hlt =>
        exact hrec _ _ _ _ hr (inv_push G X.hg hs vg hB (by linarith))
      | step k hle h1 h2 hprev hrest =>
        have hs' := inv_push G X.hg hs vg.neg hB (by linarith : (0:ℝ) ≤ -(e + jv - c.hi))
        set s' := push P s (Nat.add c.en c.hi) (Nat.add c.ep c.J) with hsdef
        set i : Fin 4 := Fin.castLE ha k.1 with hi
        have hik : i.val + 1 < 1 + c.a := by
          have := k.1.isLt; simp only [hi, Fin.val_castLE]; omega
        obtain ⟨lo, n, hlon, hlo, hkids, hhicert⟩ :=
          runners_sound c.a 1 u1 t' h (i.val + 1) (by omega) hik
        have hρ := X.hρ i
        have hq : (1:ℝ) ≤ P.qs := by exact_mod_cast X.hqs
        have hqρ : 0 < (P.qs:ℝ) * X.ρ i := mul_pos (by linarith) hρ
        -- the arc index is nonnegative
        have hm0 : 0 ≤ k.2 := by
          by_contra hneg
          have hm1 : (k.2:ℝ) ≤ -1 := by exact_mod_cast (show k.2 ≤ -1 by omega)
          have h3 : (7 * (k.2:ℝ) + 1) * P.qs * X.ρ i ≤ 0 := by
            have : (7 * (k.2:ℝ) + 1) * ((P.qs:ℝ) * X.ρ i) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) hqρ.le
            linarith
          have h4 : 0 ≤ 7 * (P.qs:ℝ) * c.j * X.Y i := by
            have := X.hY i
            positivity
          have : e < X.arcB c.j i k.2 := h2
          unfold Pt.arcB at this
          have := hc.he0
          linarith
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hm0
        have hA : X.arcA c.j i m < e + jv := by rw [← hm]; exact h1
        have hBm : e < X.arcB c.j i m := by rw [← hm]; exact h2
        have monoA : ∀ m1 m2 : ℕ, m1 ≤ m2 → X.arcA c.j i m1 ≤ X.arcA c.j i m2 := by
          intro m1 m2 h12
          have : ((m1:ℤ):ℝ) ≤ ((m2:ℤ):ℝ) := by exact_mod_cast h12
          have := mul_le_mul_of_nonneg_right this hqρ.le
          unfold Pt.arcA
          nlinarith
        have monoB : ∀ m1 m2 : ℕ, m1 ≤ m2 → X.arcB c.j i m1 ≤ X.arcB c.j i m2 := by
          intro m1 m2 h12
          have : ((m1:ℤ):ℝ) ≤ ((m2:ℤ):ℝ) := by exact_mod_cast h12
          have := mul_le_mul_of_nonneg_right this hqρ.le
          unfold Pt.arcB
          nlinarith
        have vc1 : ∀ m : ℕ, m < 2 ^ 20 → Val X.x (Nat.add (Nat.add c.ep c.J) (An P.qs (i.val+1) c.j))
            (Nat.add c.en (Ap P.qs (i.val+1) m)) (e + jv - X.arcA c.j i m) (4 * B45) := by
          intro m hm
          have := (hc.he.add hc.hJ).sub (X.vA hc.hj i m hm)
          simp only [Nat.add_zero] at this
          exact this.mono (by omega)
        have vc2 : ∀ m : ℕ, m < 2 ^ 20 → Val X.x (Nat.add (Bp P.qs (i.val+1) m) c.en)
            (Nat.add (Bn P.qs (i.val+1) c.j) c.ep) (X.arcB c.j i m - e) (3 * B45) := by
          intro m hm
          have := (X.vB hc.hj i m hm).sub hc.he
          exact this.mono (by omega)
        have h3B : 3 * B45 ≤ Bnd := le_trans (by omega) hB
        rcases lt_or_ge m lo with hmlo | hmlo
        · obtain ⟨l, rfl⟩ : ∃ l, lo = l + 1 := ⟨lo - 1, by omega⟩
          obtain ⟨hcert, hk⟩ := hlo l rfl
          have := monoB m l (by omega)
          exact refute_sound G X.hx X.hg hs' (vc2 l (by omega)) h3B hk (by linarith)
        rcases lt_or_ge m (lo + n) with hmhi | hmhi
        swap
        · obtain ⟨hcert, hk⟩ := hhicert
          have := monoA (lo+n) m hmhi
          exact refute_sound G X.hx X.hg hs' (vc1 (lo+n) hlon) hB hk (by linarith)
        obtain ⟨u2, u3, hkid⟩ := hkids m hmlo hmhi
        have hm20 : m < 2 ^ 20 := by omega
        -- push the branch constraints
        have s1 := inv_push G X.hg hs' (vc1 m hm20) hB (by linarith : 0 ≤ e + jv - X.arcA c.j i m)
        have s2 := inv_push G X.hg s1 (vc2 m hm20) h3B (by linarith : 0 ≤ X.arcB c.j i m - e)
        have s3 : Inv P X.x (branch P s' c (i.val+1) m) := by
          unfold branch
          simp only [bindS_eq]
          cases prev with
          | none =>
            have : c.prev = none := hc.hp
            rw [this]
            exact s2
          | some p =>
            obtain ⟨pp, pn, hpe, vp⟩ := hc.hp
            rw [hpe]
            have hpA : p ≤ X.arcA c.j i m := by rw [← hm]; exact hprev p rfl
            have v3 := (X.vA hc.hj i m hm20).sub vp
            exact inv_push G X.hg s2 v3 (le_trans (by omega) hB') (by linarith)
        have hsound := hrec _ _ _ _ hkid
        have hrest' : TChain X (child P c (i.val+1) m) c.a ha jv (X.arcB c.j i m)
            (some (e + jv)) := by
          have e1 : X.arcB c.j i m = X.arcB c.j (Fin.castLE ha k.1) k.2 := by rw [← hm]
          unfold TChain
          rw [e1]
          exact hrest
        refine hsound ha jv (X.arcB c.j i m) (some (e + jv)) ?_ hrest' s3
        refine ⟨hc.ha, hc.hj, hc.hhi, hc.hJ, ?_, ?_, ?_⟩
        · show Val X.x (Bp P.qs (i.val + 1) m) (Bn P.qs (i.val + 1) c.j) (X.arcB c.j i m) (2 * B45)
          exact (X.vB hc.hj i m hm20).mono (Nat.le_mul_of_pos_left B45 Nat.two_pos)
        · exact le_trans hc.he0 hBm.le
        · refine ⟨Nat.add c.ep c.J, c.en, rfl, ?_⟩
          have := hc.he.add hc.hJ
          simp only [Nat.add_zero] at this
          exact this.mono (by omega)
  | 4 :: u, h =>
    simp only [stepChain, bindS_eq] at h
    cases hr : rec (push P s (Nat.add c.ep c.J) (Nat.add c.en c.hi)) none u with
    | none => rw [hr] at h; cases h
    | some u1 =>
      rw [hr] at h
      cases u1 with
      | nil => cases h
      | cons hcert u1 =>
        dsimp only at h
        cases hk : certOK P (push P s (Nat.add c.en c.hi) (Nat.add c.ep c.J)) hcert
        · rw [hk] at h; cases h
        cases hchain with
        | done hlt =>
          exact hrec _ _ _ _ hr (inv_push G X.hg hs vg hB (by linarith))
        | step k hle h1 h2 hprev hrest =>
          exact cert_push G X.hx X.hg hs vg.neg hB hk (by linarith)

/-! ## Jumps -/

/-- Every interval of scaled length `≥ jv` has a time good for the runners `R`. -/
def Jumps (X : Pt P D) (j : ℕ) (jv : ℝ) (R : ℕ → Prop) : Prop :=
  ∀ u v : ℝ, u ≤ v → jv / (7 * P.qs) ≤ v - u →
    ∃ t ∈ Icc u v, ∀ i : Fin 4, R (i.val + 1) → 1/7 ≤ nd ((t + j * X.Y i) / X.ρ i)

def GroupsOK (gs : List (List (ℕ × ℕ))) : Prop :=
  gs.length ≤ 4 ∧ ∀ g ∈ gs, g.length ≤ 4 ∧ ∀ e ∈ g, 1 ≤ e.1 ∧ e.1 ≤ 4 ∧ 1 ≤ e.2 ∧ e.2 ≤ 8

def inG (gs : List (List (ℕ × ℕ))) (r : ℕ) : Prop := ∃ g ∈ gs, ∃ e ∈ g, e.1 = r

/-- Bound for a jump of `n` groups. -/
def Jb (P : Params) : ℕ → ℕ
  | 0 => 0
  | n+1 => 64 * P.qs + 33 * Jb P n

lemma val_sumU (X : Pt P D) : ∀ g : List (ℕ × ℕ), (∀ e ∈ g, 1 ≤ e.1 ∧ e.1 ≤ 4 ∧ 1 ≤ e.2 ∧ e.2 ≤ 8) →
    ∃ r : ℝ, Val X.x (sumU P.qs g) 0 r (g.length * (16 * P.qs)) ∧
      r = ∑ k : Fin g.length, (g[k].2 : ℝ) * (2 * P.qs *
        X.ρ (if h : g[k].1 - 1 < 4 then ⟨g[k].1 - 1, h⟩ else 0))
  | [], _ => ⟨0, (Val.zero X.x).mono (Nat.zero_le _), by simp⟩
  | (r, m) :: g, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h (r, m) List.mem_cons_self
    simp only at h1 h2 h3 h4
    obtain ⟨s, vs, es⟩ := val_sumU X g (fun e he => h e (List.mem_cons_of_mem _ he))
    have hr : r - 1 < 4 := by omega
    have v1 := X.vρ ⟨r - 1, hr⟩ (2 * P.qs * m)
    rw [show (⟨r - 1, hr⟩ : Fin 4).val + 1 = r by simp; omega] at v1
    have := v1.add vs
    simp only [Nat.add_zero] at this
    refine ⟨_, this.mono ?_, ?_⟩
    · have : 2 * P.qs * m ≤ 16 * P.qs := le_trans (Nat.mul_le_mul_left _ h4) (by omega)
      refine (Nat.add_le_add_right this _).trans (le_of_eq ?_)
      rw [List.length_cons]; ring
    · rw [es]
      show _ = ∑ k : Fin (g.length + 1), _
      rw [Fin.sum_univ_succ]
      congr 1
      simp [hr]
      ring

lemma sumM_eq : ∀ g : List (ℕ × ℕ), sumM g = ∑ k : Fin g.length, g[k].2
  | [] => by simp [sumM]
  | (r, m) :: g => by
    show m + sumM g = ∑ k : Fin (g.length + 1), _
    rw [Fin.sum_univ_succ, sumM_eq g]
    rfl

lemma sumM_le (g : List (ℕ × ℕ)) (h : ∀ e ∈ g, e.2 ≤ 8) : sumM g ≤ g.length * 8 := by
  induction g with
  | nil => simp [sumM]
  | cons e g ih =>
    have h1 := h e List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    show e.2 + sumM g ≤ (g.length + 1) * 8
    omega

/-- Lemma M applied to one group, after the jump `jv` for the later groups. -/
lemma jumps_group (X : Pt P D) {j : ℕ} (g : List (ℕ × ℕ))
    (hg : ∀ e ∈ g, 1 ≤ e.1 ∧ e.1 ≤ 4 ∧ 1 ≤ e.2 ∧ e.2 ≤ 8) (R : ℕ → Prop) (jv sv J : ℝ)
    (hjv : 0 ≤ jv) (hJs : Jumps X j jv R)
    (hsv : sv = ∑ k : Fin g.length, (g[k].2 : ℝ) * (2 * P.qs *
      X.ρ (if h : g[k].1 - 1 < 4 then ⟨g[k].1 - 1, h⟩ else 0)))
    (hJ : J = sv + (1 + (sumM g : ℝ)) * jv)
    (hvalid : ∀ e ∈ g, ∀ i : Fin 4, i.val + 1 = e.1 → J ≤ 7 * P.qs * e.2 * X.ρ i) :
    Jumps X j J (fun r => (∃ e ∈ g, e.1 = r) ∨ R r) := by
  intro u v huv hlen
  have hS : (0:ℝ) < 7 * P.qs := by
    have : (1:ℝ) ≤ P.qs := by exact_mod_cast X.hqs
    linarith
  set idx : Fin g.length → Fin 4 := fun k => if h : g[k].1 - 1 < 4 then ⟨g[k].1 - 1, h⟩ else 0
    with hidx
  have hmem : ∀ k : Fin g.length, g[k] ∈ g := fun k => List.getElem_mem _
  have hval : ∀ k, (idx k).val + 1 = g[k].1 := by
    intro k
    obtain ⟨h1, h2, _, _⟩ := hg _ (hmem k)
    have : g[k].1 - 1 < 4 := by omega
    simp only [hidx, dif_pos this]
    omega
  have eJ : J / (7 * P.qs) = ∑ k : Fin g.length, (g[k].2 : ℝ) * (2 * (1/7) * X.ρ (idx k))
      + (1 + ∑ k : Fin g.length, (g[k].2 : ℝ)) * (jv / (7 * P.qs)) := by
    have hm : (sumM g : ℝ) = ∑ k : Fin g.length, (g[k].2 : ℝ) := by
      rw [sumM_eq]; push_cast; rfl
    have hs : sv / (7 * P.qs) = ∑ k : Fin g.length, (g[k].2 : ℝ) * (2 * (1/7) * X.ρ (idx k)) := by
      rw [hsv, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : (P.qs:ℝ) ≠ 0 := by
        have : (0:ℝ) < P.qs := by linarith
        exact this.ne'
      simp only [hidx]
      field_simp
    rw [hJ, add_div, hs, hm, mul_div_assoc]
  obtain ⟨c, h1, h2, h3⟩ := multi_jump (ι := Fin g.length) (δ := 1/7) (C := jv / (7 * P.qs))
    (a := u) (b := v) (by norm_num) (fun k => X.ρ (idx k)) (fun k => j * X.Y (idx k) / X.ρ (idx k))
    (fun k => g[k].2) (fun k => X.hρ _) (fun k => (hg _ (hmem k)).2.2.1)
    (div_nonneg hjv hS.le) (J / (7 * P.qs)) eJ hlen (fun k => by
      have := hvalid _ (hmem k) (idx k) (hval k)
      rw [div_le_iff₀ hS]
      linarith)
  obtain ⟨t, ht, hall⟩ := hJs c (c + jv / (7 * P.qs))
    (by have := div_nonneg hjv hS.le; linarith) (by linarith)
  refine ⟨t, ⟨le_trans h1 ht.1, le_trans ht.2 h2⟩, fun i hi => ?_⟩
  rcases hi with ⟨e, he, hei⟩ | hi
  · obtain ⟨n, hn, hne⟩ := List.mem_iff_getElem.1 he
    have hk : idx ⟨n, hn⟩ = i := by
      apply Fin.ext
      have := hval ⟨n, hn⟩
      have e' : g[(⟨n, hn⟩ : Fin g.length)] = e := hne
      rw [e', hei] at this
      omega
    have := h3 t ht ⟨n, hn⟩
    rw [hk] at this
    rwa [add_div]
  · exact hall i hi

/-- The cascade rule for a single runner. -/
lemma jumps_single (X : Pt P D) {j : ℕ} (i : Fin 4) (R : ℕ → Prop) (jv : ℝ) (hjv : 0 ≤ jv)
    (hJs : Jumps X j jv R) (hvalid : jv ≤ 5 * P.qs * X.ρ i) :
    Jumps X j (2 * P.qs * X.ρ i + 2 * jv) (fun r => i.val + 1 = r ∨ R r) := by
  intro u v huv hlen
  have hS : (0:ℝ) < 7 * P.qs := by
    have : (1:ℝ) ≤ P.qs := by exact_mod_cast X.hqs
    linarith
  have hq : (P.qs:ℝ) ≠ 0 := by
    have : (0:ℝ) < P.qs := by linarith
    exact this.ne'
  have e : (2 * P.qs * X.ρ i + 2 * jv) / (7 * P.qs)
      = 2 * (1/7) * X.ρ i + 2 * (jv / (7 * P.qs)) := by field_simp
  rw [e] at hlen
  obtain ⟨c, h1, h2, h3⟩ := good_subinterval (δ := 1/7) (ρ := X.ρ i)
    (φ := j * X.Y i / X.ρ i) (C := jv / (7 * P.qs)) (a := u) (b := v) (by norm_num) (X.hρ i)
    (by rw [div_le_iff₀ hS]; linarith) hlen (div_nonneg hjv hS.le)
  obtain ⟨t, ht, hall⟩ := hJs c (c + jv / (7 * P.qs))
    (by have := div_nonneg hjv hS.le; linarith) (by linarith)
  refine ⟨t, ⟨le_trans h1 ht.1, le_trans ht.2 h2⟩, fun k hk => ?_⟩
  rcases hk with hk | hk
  · have : k = i := Fin.ext (by omega)
    rw [this, add_div]
    exact h3 t ht
  · exact hall k hk

lemma jumpLen_single (qs r : ℕ) (gs : List (List (ℕ × ℕ))) :
    jumpLen qs ([(r, 1)] :: gs) = unit r (2 * qs) + 2 * jumpLen qs gs := rfl

lemma jumpLen_multi (qs : ℕ) (g : List (ℕ × ℕ)) (gs : List (List (ℕ × ℕ)))
    (h : ∀ r, g ≠ [(r, 1)]) :
    jumpLen qs (g :: gs) = sumU qs g + Nat.succ (sumM g) * jumpLen qs gs := by
  rw [jumpLen]
  · rfl
  · exact h

lemma jumpValid_multi (qs : ℕ) (g : List (ℕ × ℕ)) (gs : List (List (ℕ × ℕ)))
    (h : ∀ r, g ≠ [(r, 1)]) :
    jumpValid qs (g :: gs) =
      (g.map fun e => (unit e.1 (Nat.mul (Nat.mul 7 qs) e.2), jumpLen qs (g :: gs)))
        ++ jumpValid qs gs := by
  rw [jumpValid]
  exact h

/-- Soundness of the jump forms, given that the validity forms are nonnegative at the point. -/
lemma jumps_sound (X : Pt P D) (j : ℕ) : ∀ gs : List (List (ℕ × ℕ)), GroupsOK gs →
    (∀ h ∈ jumpValid P.qs gs, ∀ r : ℝ, ∀ B, Val X.x h.1 h.2 r B → B ≤ Bnd → 0 ≤ r) →
    ∃ jv : ℝ, 0 ≤ jv ∧ Val X.x (jumpLen P.qs gs) 0 jv (Jb P gs.length) ∧
      Jumps X j jv (inG gs)
  | [], _, _ => by
    refine ⟨0, le_rfl, (Val.zero X.x), fun u v huv _ => ⟨u, ⟨le_rfl, huv⟩, fun i hi => ?_⟩⟩
    obtain ⟨g, hg, _⟩ := hi
    simp at hg
  | g :: gs, hok, hvalid => by
    have hgs : GroupsOK gs :=
      ⟨le_trans (Nat.le_succ _) hok.1, fun x hx => hok.2 x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨hgl, hge⟩ := hok.2 g List.mem_cons_self
    have hsub : ∀ h ∈ jumpValid P.qs gs, h ∈ jumpValid P.qs (g :: gs) := by
      intro h hh
      by_cases hs : ∃ r, g = [(r, 1)]
      · obtain ⟨r, rfl⟩ := hs
        exact List.mem_cons_of_mem _ hh
      · rw [jumpValid_multi _ _ _ (fun r hr => hs ⟨r, hr⟩)]
        exact List.mem_append_right _ hh
    obtain ⟨jv, hjv, vj, hJs⟩ := jumps_sound X j gs hgs (fun h hh => hvalid h (hsub h hh))
    have hn : gs.length ≤ 3 := by
      have := hok.1; rw [List.length_cons] at this; omega
    have hq := X.hqs'
    have hq1 : (1:ℝ) ≤ P.qs := by exact_mod_cast X.hqs
    have hJb : Jb P (gs.length + 1) = 64 * P.qs + 33 * Jb P gs.length := rfl
    have hJbs : Jb P gs.length ≤ 2 ^ 37 := by
      have : gs.length = 0 ∨ gs.length = 1 ∨ gs.length = 2 ∨ gs.length = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> simp only [Jb] <;> omega
    have h37 : (2:ℕ) ^ 37 ≤ Bnd := by unfold Bnd; norm_num
    by_cases hs : ∃ r, g = [(r, 1)]
    · obtain ⟨r, rfl⟩ := hs
      obtain ⟨h1, h2, _, _⟩ := hge (r, 1) List.mem_cons_self
      simp only at h1 h2
      have hr : r - 1 < 4 := by omega
      set i : Fin 4 := ⟨r - 1, hr⟩ with hi
      have hir : i.val + 1 = r := by simp [hi]; omega
      have v1 := X.vρ i (2 * P.qs)
      have v5 := X.vρ i (5 * P.qs)
      rw [hir] at v1 v5
      have hv : jv ≤ 5 * P.qs * X.ρ i := by
        have v := v5.sub vj
        simp only [Nat.add_zero, Nat.zero_add] at v
        have := hvalid (unit r (Nat.mul 5 P.qs), jumpLen P.qs gs) (by exact List.mem_cons_self) _ _ v
          (by unfold Bnd; omega)
        push_cast at this
        linarith
      have vJ := v1.add (vj.smul 2)
      simp only [Nat.mul_zero, Nat.add_zero] at vJ
      push_cast at vJ
      refine ⟨2 * P.qs * X.ρ i + 2 * jv, ?_, ?_, ?_⟩
      · have := X.hρ i
        have : 0 ≤ 2 * (P.qs:ℝ) * X.ρ i := by positivity
        linarith
      · rw [jumpLen_single, List.length_cons, hJb]
        exact vJ.mono (by omega)
      · have := jumps_single X (j := j) i (inG gs) jv hjv hJs hv
        intro u v huv hlen
        obtain ⟨t, ht, hall⟩ := this u v huv hlen
        refine ⟨t, ht, fun k hk => hall k ?_⟩
        obtain ⟨g', hg', e, he, hek⟩ := hk
        rcases List.mem_cons.1 hg' with rfl | hg'
        · simp only [List.mem_singleton] at he
          subst he
          exact Or.inl (by rw [hir]; exact hek)
        · exact Or.inr ⟨g', hg', e, he, hek⟩
    · have hne : ∀ r, g ≠ [(r, 1)] := fun r hr => hs ⟨r, hr⟩
      obtain ⟨sv, vs, es⟩ := val_sumU X g hge
      have hM : sumM g ≤ 32 := le_trans (sumM_le g (fun e he => (hge e he).2.2.2)) (by omega)
      have vJ := vs.add (vj.smul (Nat.succ (sumM g)))
      simp only [Nat.mul_zero, Nat.add_zero] at vJ
      have hBJ : g.length * (16 * P.qs) + Nat.succ (sumM g) * Jb P gs.length
          ≤ Jb P (gs.length + 1) := by
        rw [hJb]
        refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (by omega))
        have : g.length * (16 * P.qs) ≤ 4 * (16 * P.qs) := Nat.mul_le_mul_right _ hgl
        omega
      have vJ' := vJ.mono hBJ
      rw [← jumpLen_multi P.qs g gs hne] at vJ'
      set J : ℝ := sv + (Nat.succ (sumM g) : ℕ) * jv with hJdef
      have hJbs' : Jb P (gs.length + 1) ≤ 2 ^ 43 := by rw [hJb]; omega
      have hJ0 : 0 ≤ J := by
        have : 0 ≤ sv := by
          rw [es]
          refine Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) ?_
          have := X.hρ (if h : g[k].1 - 1 < 4 then ⟨g[k].1 - 1, h⟩ else 0)
          positivity
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.succ (sumM g))) hjv
        linarith
      refine ⟨J, hJ0, by rw [List.length_cons]; exact vJ', ?_⟩
      have hv : ∀ e ∈ g, ∀ i : Fin 4, i.val + 1 = e.1 → J ≤ 7 * P.qs * e.2 * X.ρ i := by
        intro e he i hie
        have v7 := X.vρ i (7 * P.qs * e.2)
        rw [hie] at v7
        have v := v7.sub vJ'
        simp only [Nat.add_zero, Nat.zero_add] at v
        have he8 := (hge e he).2.2.2
        have b7 : 7 * P.qs * e.2 ≤ 7 * P.qs * 8 := Nat.mul_le_mul_left _ he8
        have := hvalid (unit e.1 (Nat.mul (Nat.mul 7 P.qs) e.2), jumpLen P.qs (g :: gs))
          (by rw [jumpValid_multi _ _ _ hne]
              exact List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩)) _ _ v
          (by unfold Bnd; omega)
        push_cast at this
        linarith
      have := jumps_group X (j := j) g hge (inG gs) jv sv J hjv hJs es
        (by rw [hJdef]; push_cast; ring) hv
      intro u v huv hlen
      obtain ⟨t, ht, hall⟩ := this u v huv hlen
      refine ⟨t, ht, fun k hk => hall k ?_⟩
      obtain ⟨g', hg', e, he, hek⟩ := hk
      rcases List.mem_cons.1 hg' with rfl | hg'
      · exact Or.inl ⟨e, he, hek⟩
      · exact Or.inr ⟨g', hg', e, he, hek⟩

lemma covers_spec' {n a : ℕ} (hn : n ≤ 4) {gs : List (List (ℕ × ℕ))} (h : jumpCovers n a gs = true) :
    GroupsOK gs ∧ ∀ r, 1 ≤ r → r ≤ n → a < r → inG gs r := by
  simp only [jumpCovers, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨Nat.le_of_ble_eq_true h1, fun g hg => ?_⟩, fun r r1 r4 har => ?_⟩
  · have := List.all_eq_true.1 h2 g hg
    rw [Bool.and_eq_true] at this
    refine ⟨Nat.le_of_ble_eq_true this.1, fun e he => ?_⟩
    have := List.all_eq_true.1 this.2 e he
    simp only [Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1.1.1, Nat.le_of_ble_eq_true this.1.1.2,
      Nat.le_of_ble_eq_true this.1.2, Nat.le_of_ble_eq_true this.2⟩
  · have hr : r ∈ [1, 2, 3, 4] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have := List.all_eq_true.1 h3 r hr
    rw [Bool.or_eq_true, Bool.or_eq_true] at this
    rcases this with (h | h) | h
    · exact absurd (Nat.le_of_ble_eq_true h) (by omega)
    · exact absurd (Nat.le_of_ble_eq_true h) (by omega)
    · obtain ⟨g, hg, h'⟩ := List.any_eq_true.1 h
      obtain ⟨e, he, h''⟩ := List.any_eq_true.1 h'
      exact ⟨g, hg, e, he, Nat.eq_of_beq_eq_true h''⟩

lemma three_sound (X : Pt P D) (j : ℕ) (i1 i2 i3 : Fin 4) :
    ∃ jv : ℝ, 0 ≤ jv ∧ Val X.x (Nat.add (unit (i1.val+1) (14 * P.qs))
        (Nat.add (unit (i2.val+1) (14 * P.qs)) (unit (i3.val+1) (14 * P.qs)))) 0 jv B45 ∧
      Jumps X j jv (fun r => i1.val + 1 = r ∨ i2.val + 1 = r ∨ i3.val + 1 = r) := by
  have hq := X.hqs'
  have v := (X.vρ i1 (14 * P.qs)).add ((X.vρ i2 (14 * P.qs)).add (X.vρ i3 (14 * P.qs)))
  simp only [Nat.add_zero] at v
  refine ⟨((14 * P.qs : ℕ):ℝ) * X.ρ i1 + (((14 * P.qs : ℕ):ℝ) * X.ρ i2
    + ((14 * P.qs : ℕ):ℝ) * X.ρ i3), ?_, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (X.hρ _).le)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (X.hρ _).le)
        (mul_nonneg (Nat.cast_nonneg _) (X.hρ _).le))
  · exact v.mono (by unfold B45; omega)
  · intro u w huw hlen
    have e : (((14 * P.qs : ℕ):ℝ) * X.ρ i1 + (((14 * P.qs : ℕ):ℝ) * X.ρ i2
        + ((14 * P.qs : ℕ):ℝ) * X.ρ i3)) / (7 * P.qs) = 2 * (X.ρ i1 + X.ρ i2 + X.ρ i3) := by
      have : (P.qs:ℝ) ≠ 0 := by
        have : (1:ℝ) ≤ P.qs := by exact_mod_cast X.hqs
        have : (0:ℝ) < P.qs := by linarith
        exact this.ne'
      push_cast; field_simp; ring
    rw [e] at hlen
    obtain ⟨t, ht, g1, g2, g3⟩ := three_jump (φ₁ := j * X.Y i1 / X.ρ i1)
      (φ₂ := j * X.Y i2 / X.ρ i2) (φ₃ := j * X.Y i3 / X.ρ i3) (a := u) (b := w)
      (X.hρ i1) (X.hρ i2) (X.hρ i3) hlen
    refine ⟨t, ht, fun i hi => ?_⟩
    rw [add_div]
    rcases hi with h | h | h
    · obtain rfl : i1 = i := Fin.ext (by omega)
      exact g1
    · obtain rfl : i2 = i := Fin.ext (by omega)
      exact g2
    · obtain rfl : i3 = i := Fin.ext (by omega)
      exact g3

lemma jumpData_sound (X : Pt P D) (j a : ℕ) (jd : Jump) (J : ℕ) (vs : List (ℕ × ℕ))
    (h : jumpData P.qs P.n a jd = some (J, vs))
    (hvalid : ∀ h ∈ vs, ∀ r : ℝ, ∀ B, Val X.x h.1 h.2 r B → B ≤ Bnd → 0 ≤ r) :
    ∃ jv : ℝ, 0 ≤ jv ∧ Val X.x J 0 jv B45 ∧ Jumps X j jv (fun r => a < r ∧ r ≤ P.n) := by
  have hq := X.hqs'
  have hn4 := X.hn
  cases jd with
  | three =>
    simp only [jumpData] at h
    cases hb : Nat.beq a 1
    · rw [hb, cond_false] at h
      cases hb0 : (Nat.beq a 0 && Nat.beq P.n 3)
      · rw [hb0] at h; cases h
      rw [hb0, cond_true] at h
      rw [Bool.and_eq_true] at hb0
      have hn3 : P.n = 3 := Nat.eq_of_beq_eq_true hb0.2
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hJ, _⟩ := h
      obtain ⟨jv, hjv, v, hJs⟩ := three_sound X j 0 1 2
      refine ⟨jv, hjv, hJ ▸ v, fun u w huw hlen => ?_⟩
      obtain ⟨t, ht, hall⟩ := hJs u w huw hlen
      refine ⟨t, ht, fun i hi => hall i ?_⟩
      have h2 := hi.2
      rw [hn3] at h2
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      have e0 : ((0 : Fin 4)).val = 0 := rfl
      have e1 : ((1 : Fin 4)).val = 1 := rfl
      have e2 : ((2 : Fin 4)).val = 2 := rfl
      omega
    rw [hb, cond_true] at h
    have ha1 : a = 1 := Nat.eq_of_beq_eq_true hb
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hJ, _⟩ := h
    obtain ⟨jv, hjv, v, hJs⟩ := three_sound X j 1 2 3
    refine ⟨jv, hjv, hJ ▸ v, fun u w huw hlen => ?_⟩
    obtain ⟨t, ht, hall⟩ := hJs u w huw hlen
    refine ⟨t, ht, fun i hi => hall i ?_⟩
    have h1 := hi.1
    have h4 := i.isLt
    have : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    have e1 : ((1 : Fin 4)).val = 1 := rfl
    have e2 : ((2 : Fin 4)).val = 2 := rfl
    have e3 : ((3 : Fin 4)).val = 3 := rfl
    omega
  | groups gs =>
    simp only [jumpData] at h
    cases hb : jumpCovers P.n a gs
    · rw [hb] at h; cases h
    rw [hb, cond_true] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hJ, hvs⟩ := h
    obtain ⟨hok, hcov⟩ := covers_spec' X.hn hb
    obtain ⟨jv, hjv, vj, hJs⟩ := jumps_sound X j gs hok (by rw [hvs]; exact hvalid)
    refine ⟨jv, hjv, ?_, ?_⟩
    · rw [← hJ]
      refine vj.mono ?_
      have : gs.length = 0 ∨ gs.length = 1 ∨ gs.length = 2 ∨ gs.length = 3 ∨ gs.length = 4 := by
        have := hok.1; omega
      unfold B45
      rcases this with h | h | h | h | h <;> rw [h] <;> simp only [Jb] <;> omega
    · intro u w huw hlen
      obtain ⟨t, ht, hall⟩ := hJs u w huw hlen
      exact ⟨t, ht, fun i hi => hall i (hcov _ (by omega) hi.2 hi.1)⟩

/-! ## Level nodes -/

lemma validLoop_sound (X : Pt P D) {s : Stack} (hs : Inv P X.x s) :
    ∀ (vs : List (ℕ × ℕ)) (t t' : List ℕ), validLoop P s vs t = some t' →
      ∀ h ∈ vs, ∀ r : ℝ, ∀ B, Val X.x h.1 h.2 r B → B ≤ Bnd → 0 ≤ r
  | [], _, _, _, h, hh => by simp at hh
  | v :: vs, [], t', H, _, _ => by simp [validLoop] at H
  | v :: vs, c :: t, t', H, h, hh => by
    simp only [validLoop] at H
    cases hc : certOK P (push P s v.2 v.1) c
    · rw [hc] at H; cases H
    rw [hc, cond_true] at H
    rcases List.mem_cons.1 hh with rfl | hh
    · intro r B hv hB
      by_contra hr
      exact cert_push X.G X.hx X.hg hs hv.neg hB hc (by linarith [not_le.1 hr])
    · exact validLoop_sound X hs vs t t' H h hh

lemma getW_mem : ∀ (l : List (ℕ × ℕ × ℕ)) (n : ℕ) (w), getW l n = some w → w ∈ l
  | [], _, _, h => by cases h
  | a :: l, 0, w, h => by
    simp only [getW, Option.some.injEq] at h
    rw [h]; exact List.mem_cons_self
  | a :: l, n+1, w, h => List.mem_cons_of_mem _ (getW_mem l n w h)

lemma getK_mem : ∀ (l : List Key) (n : ℕ) (w), getK l n = some w → w ∈ l
  | [], _, _, h => by cases h
  | a :: l, 0, w, h => by
    simp only [getK, Option.some.injEq] at h
    rw [h]; exact List.mem_cons_self
  | a :: l, n+1, w, h => List.mem_cons_of_mem _ (getK_mem l n w h)

lemma stepLevel_sound (X : Pt P D) {rec : Rec} (hrec : RecSound X rec) {s : Stack} {t t' : List ℕ}
    (h : stepLevel P rec s t = some t') : LevelSound X s := by
  intro hs
  have G := X.G
  match t, h with
  | 0 :: hcert :: u, h =>
    simp only [stepLevel] at h
    cases hk : certOK P s hcert
    · rw [hk] at h; cases h
    · exact certOK_sound G X.hx hs hk
  | 1 :: hp :: hq :: u, h =>
    simp only [stepLevel, bindS_eq] at h
    cases hb : (Nat.beq (canon hp P.D) hp && Nat.beq (canon hq P.D) hq)
    · rw [hb] at h; cases h
    rw [hb, cond_true] at h
    rw [Bool.and_eq_true] at hb
    have ep := Nat.eq_of_beq_eq_true hb.1
    have eq' := Nat.eq_of_beq_eq_true hb.2
    rw [G.hD] at ep eq'
    obtain ⟨rp, vp⟩ := canon_val X.x hp D le_rfl
    obtain ⟨rq, vq⟩ := canon_val X.x hq D le_rfl
    rw [ep] at vp
    rw [eq'] at vq
    have v := vp.sub vq
    simp only [Nat.add_zero, Nat.zero_add] at v
    have hB : D * 2 ^ 40 + D * 2 ^ 40 ≤ Bnd := by
      have := X.hD9
      unfold Bnd; omega
    cases hr : rec (push P s hp hq) none u with
    | none => rw [hr] at h; cases h
    | some u1 =>
      rw [hr] at h
      dsimp only at h
      rcases le_total 0 (rp - rq) with hsign | hsign
      · exact hrec _ _ _ _ hr (inv_push G X.hg hs v hB hsign)
      · exact hrec _ _ _ _ h (inv_push G X.hg hs v.neg hB (by linarith))
  | 2 :: a :: w :: ji :: u, h =>
    simp only [stepLevel] at h
    cases hw : getW P.wins w with
    | none => rw [hw] at h; cases h
    | some win =>
      obtain ⟨j, lo, hi⟩ := win
      cases hj : getJ P.jumps ji with
      | none => rw [hw, hj] at h; cases h
      | some jd =>
        rw [hw, hj] at h
        dsimp only at h
        cases hb : Nat.ble a 4
        · rw [hb] at h; cases h
        rw [hb, cond_true] at h
        have ha4 : a ≤ 4 := Nat.le_of_ble_eq_true hb
        cases hd : jumpData P.qs P.n a jd with
        | none => rw [hd] at h; cases h
        | some data =>
          obtain ⟨J, vs⟩ := data
          rw [hd] at h
          dsimp only at h
          cases hvl : validLoop P s vs u with
          | none => rw [hvl] at h; cases h
          | some u1 =>
            rw [hvl] at h
            dsimp only at h
            have hwm : (j, lo, hi) ∈ P.wins := getW_mem _ _ _ hw
            obtain ⟨hlo1, hlo2, hhi, _, _⟩ := X.hwin _ hwm
            dsimp only at hlo1 hlo2 hhi
            obtain ⟨jv, hjv, vJ, hJs⟩ := jumpData_sound X j a jd J vs hd
              (validLoop_sound X hs vs u u1 hvl)
            have hS : (0:ℝ) < 7 * P.qs := by
              have : (1:ℝ) ≤ P.qs := by exact_mod_cast X.hqs
              linarith
            have hD : 0 < D := lt_of_lt_of_le (by norm_num) X.hD5
            have ve : Val X.x lo 0 (lo:ℝ) (2 * B45) := by
              have := Val.const (x := X.x) 0 hD lo
              rw [X.h0 hD, mul_one] at this
              have e0 : unit 0 lo = lo := by rw [unit_eq]; simp
              rw [e0] at this
              exact this.mono (le_of_lt (lt_of_lt_of_le hlo2 (by unfold B45; norm_num)))
            set c : ChainSt := ⟨a, j, hi, J, lo, 0, none⟩ with hc
            have hchain : TChain X c a ha4 jv lo none := by
              unfold TChain
              refine chain_exists (fun k : Fin a × ℤ => X.arcA j (Fin.castLE ha4 k.1) k.2)
                (fun k => X.arcB j (Fin.castLE ha4 k.1) k.2) jv lo hi
                (fun t => ∀ i : Fin 4, a < i.val + 1 → i.val + 1 ≤ P.n → 1/7 ≤ nd ((t / (7 * P.qs) + j * X.Y i) / X.ρ i))
                ?_ ?_ ?_
              · intro e _ _
                obtain ⟨t, ht, hall⟩ := hJs (e / (7 * P.qs)) ((e + jv) / (7 * P.qs))
                  (div_le_div_of_nonneg_right (by linarith) hS.le)
                  (by rw [add_div]; linarith)
                refine ⟨t * (7 * P.qs), ⟨?_, ?_⟩, fun i hi' hin => ?_⟩
                · exact (div_le_iff₀ hS).1 ht.1
                · exact (le_div_iff₀ hS).1 ht.2
                · rw [mul_div_cancel_right₀ _ hS.ne']
                  exact hall i ⟨hi', hin⟩
              · intro t ht hgood
                obtain ⟨i, hin, hi'⟩ := X.bad _ hwm t ht.1 ht.2
                dsimp only at hi'
                have hia : i.val < a := by
                  by_contra hcon
                  exact absurd hi' (not_lt.2 (hgood i (by omega) (by omega)))
                have hρ := X.hρ i
                rw [add_div] at hi'
                obtain ⟨m, m1, m2⟩ := (bad_iff_arc hρ).1 hi'
                refine ⟨(⟨i.val, hia⟩, m), ?_⟩
                have ei : Fin.castLE ha4 (⟨i.val, hia⟩ : Fin a) = i := Fin.ext rfl
                have et : t / (7 * P.qs) * (7 * P.qs) = t := div_mul_cancel₀ _ hS.ne'
                have ey : j * X.Y i / X.ρ i * X.ρ i = j * X.Y i := div_mul_cancel₀ _ hρ.ne'
                rw [ey] at m1 m2
                have a1 := mul_lt_mul_of_pos_right m1 hS
                have a2 := mul_lt_mul_of_pos_right m2 hS
                rw [et] at a1 a2
                simp only [ei, Pt.arcA, Pt.arcB]
                constructor
                · linarith
                · linarith
              · have := arcs_finite (ι := Fin a)
                  (fun k => 7 * P.qs * X.ρ (Fin.castLE ha4 k))
                  (fun k => j * X.Y (Fin.castLE ha4 k) / X.ρ (Fin.castLE ha4 k))
                  (fun k => mul_pos hS (X.hρ _)) (1/7) lo hi
                refine this.subset fun k hk => ?_
                have hρ := X.hρ (Fin.castLE ha4 k.1)
                have ey : ∀ m : ℝ, j * X.Y (Fin.castLE ha4 k.1) / X.ρ (Fin.castLE ha4 k.1)
                    * (7 * P.qs * X.ρ (Fin.castLE ha4 k.1)) = 7 * P.qs * j * X.Y (Fin.castLE ha4 k.1) := by
                  intro _; field_simp
                have eA : ((k.2:ℝ) - 1/7) * (7 * P.qs * X.ρ (Fin.castLE ha4 k.1))
                    - j * X.Y (Fin.castLE ha4 k.1) / X.ρ (Fin.castLE ha4 k.1)
                      * (7 * P.qs * X.ρ (Fin.castLE ha4 k.1))
                    = X.arcA j (Fin.castLE ha4 k.1) k.2 := by
                  rw [ey 0]; unfold Pt.arcA; ring
                have eB : ((k.2:ℝ) + 1/7) * (7 * P.qs * X.ρ (Fin.castLE ha4 k.1))
                    - j * X.Y (Fin.castLE ha4 k.1) / X.ρ (Fin.castLE ha4 k.1)
                      * (7 * P.qs * X.ρ (Fin.castLE ha4 k.1))
                    = X.arcB j (Fin.castLE ha4 k.1) k.2 := by
                  rw [ey 0]; unfold Pt.arcB; ring
                exact ⟨by rw [eA]; exact hk.1, by rw [eB]; exact hk.2⟩
            refine hrec _ _ _ _ h ha4 jv lo none ?_ hchain hs
            exact ⟨ha4, ⟨_, hwm, rfl⟩, hhi, vJ, ve, by exact_mod_cast hlo1, rfl⟩
/-- Soundness of a state. -/
def Sound (X : Pt P D) (k : Key) : Prop :=
  match k.2 with
  | none => LevelSound X k.1
  | some c => ChainSound X k.1 c

lemma eqS_eq {s t : Stack} (h : eqS s t = true) : s = t := by
  obtain ⟨n1, p1, q1⟩ := s
  obtain ⟨n2, p2, q2⟩ := t
  simp only [eqS, Bool.and_eq_true] at h
  have e1 := Nat.eq_of_beq_eq_true h.1.1
  have e2 := Nat.eq_of_beq_eq_true h.1.2
  have e3 := Nat.eq_of_beq_eq_true h.2
  subst e1 e2 e3
  rfl

lemma eqP_eq : ∀ {a b : Option (ℕ × ℕ)}, eqP a b = true → a = b
  | none, none, _ => rfl
  | some (a, b), some (c, d), h => by
    simp only [eqP, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]
  | none, some _, h => by simp [eqP] at h
  | some _, none, h => by simp [eqP] at h

lemma eqC_eq : ∀ {a b : Option ChainSt}, eqC a b = true → a = b
  | none, none, _ => rfl
  | some ⟨a1, a2, a3, a4, a5, a6, a7⟩, some ⟨b1, b2, b3, b4, b5, b6, b7⟩, h => by
    simp only [eqC, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, Nat.eq_of_beq_eq_true h6, eqP_eq h7]
  | none, some _, h => by simp [eqC] at h
  | some _, none, h => by simp [eqC] at h

/-! ## The checker -/

lemma chk_sound (X : Pt P D) {asm : List Key} (hasm : ∀ k ∈ asm, Sound X k) :
    ∀ fuel, RecSound X (chk P asm fuel)
  | 0 => by
    intro s m t t' h
    exact absurd h (by simp [chk])
  | fuel+1 => by
    intro s m t t' h
    have ih := chk_sound X hasm fuel
    change stepAll P asm (chk P asm fuel) s m t = some t' at h
    unfold stepAll at h
    split at h
    · rename_i k u
      cases hg : getK asm k with
      | none => rw [hg] at h; cases h
      | some key =>
        obtain ⟨s', m'⟩ := key
        rw [hg] at h
        dsimp only at h
        cases hb : (eqS s s' && eqC m m')
        · rw [hb] at h; cases h
        rw [Bool.and_eq_true] at hb
        have es := eqS_eq hb.1
        have em := eqC_eq hb.2
        have := hasm _ (getK_mem _ _ _ hg)
        rw [← es, ← em] at this
        cases m <;> exact this
    · cases m with
      | none => exact stepLevel_sound X ih h
      | some c => exact stepChain_sound X ih h

/-- An accepted tree: its state is impossible. -/
theorem ok_sound (X : Pt P D) {asm : List Key} (hasm : ∀ k ∈ asm, Sound X k) {k : Key}
    {t : List ℕ} (h : ok P asm k t = true) : Sound X k := by
  unfold ok at h
  cases hr : chk P asm 100000 k.1 k.2 t with
  | none => rw [hr] at h; cases h
  | some u =>
    have := chk_sound X hasm 100000 k.1 k.2 t u hr
    unfold Sound
    cases hm : k.2 <;> rw [hm] at this <;> exact this

end RiffordN5.Ck
