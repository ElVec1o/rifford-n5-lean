import LRSpectrumFull.RiffordN5.Rules

/-!
# Cluster rules (P4, P5), slab rule (P6), dilation rule (P7) and the certificate checkers
-/

open CoveringAtInfinity Set

namespace RiffordN5

/-- Some time `s` allowed for the dilation `j` is good for all runners. -/
def Good {m : ℕ} (Out : ℕ → ℝ → Prop) (X w : Fin m → ℝ) : Prop :=
  ∃ (j : ℕ) (s : ℝ), Out j s ∧ ∀ i, 1 / 7 ≤ nd ((j:ℝ) * X i + s * w i)

/-- The window of round `k` at level `1/7`. -/
def rd (k : ℕ) : Set ℝ := Icc ((k:ℝ) + 1 / 7) ((k:ℝ) + 6 / 7)

/-- The eight lists `(1,k₁),(2,k₂),(3,k₃)`. -/
def kl : List (ℕ × ℕ × ℕ) :=
  [(0,0,0), (1,0,0), (1,1,0), (1,1,1), (1,1,2), (1,2,2), (0,1,0), (0,0,1)]

def Out3 (k : ℕ × ℕ × ℕ) (j : ℕ) (s : ℝ) : Prop :=
  (j = 1 ∧ s ∈ rd k.1) ∨ (j = 2 ∧ s ∈ rd k.2.1) ∨ (j = 3 ∧ s ∈ rd k.2.2)

/-- `St(3; l)`: three runners besides the base, all speeds `≥ 1`, all phases. -/
def St3 (k : ℕ × ℕ × ℕ) : Prop :=
  ∀ w : Fin 3 → ℝ, (∀ i, 1 ≤ w i) → ∀ X : Fin 3 → ℝ, Good (Out3 k) X w

/-- `St(3; l)` in the form computed by the search: sorted speeds, phases in `[0,1]`. -/
def St3Search (k : ℕ × ℕ × ℕ) : Prop :=
  ∀ w : Fin 3 → ℝ, Monotone w → (∀ i, 1 ≤ w i) → ∀ X : Fin 3 → ℝ, (∀ i, X i ∈ Icc (0:ℝ) 1) →
    Good (Out3 k) X w

/-! ## Symmetry reductions -/

lemma good_of_fract {m : ℕ} {Out : ℕ → ℝ → Prop} {X w : Fin m → ℝ}
    (h : Good Out (fun i => Int.fract (X i)) w) : Good Out X w := by
  obtain ⟨j, s, ho, hg⟩ := h
  refine ⟨j, s, ho, fun i => ?_⟩
  have e : (j:ℝ) * X i + s * w i
      = ((j:ℝ) * Int.fract (X i) + s * w i) + (((j:ℤ) * ⌊X i⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [e, nd_add_int]
  exact hg i

lemma fract_mem (x : ℝ) : Int.fract x ∈ Icc (0:ℝ) 1 :=
  ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

lemma good_of_perm {m : ℕ} {Out : ℕ → ℝ → Prop} {X w : Fin m → ℝ} (σ : Equiv.Perm (Fin m))
    (h : Good Out (X ∘ σ) (w ∘ σ)) : Good Out X w := by
  obtain ⟨j, s, ho, hg⟩ := h
  refine ⟨j, s, ho, fun i => ?_⟩
  simpa using hg (σ.symm i)

theorem st3_of_search {k : ℕ × ℕ × ℕ} (h : St3Search k) : St3 k := by
  intro w hw X
  refine good_of_perm (Tuple.sort w) (good_of_fract ?_)
  exact h _ (Tuple.monotone_sort w) (fun i => hw _) _ (fun i => fract_mem _)

/-! ## P4, P5: the cluster rule -/

/-- Core of P4 and P5. The four runners `w` form a cluster with slowest speed `w 0`. If at
`u = (n - X 0)/w 0` the three translated windows are allowed, the configuration is covered. -/
theorem cluster_at (Out : ℕ → ℝ → Prop) (k : ℕ × ℕ × ℕ) (h3 : St3 k) (X w : Fin 4 → ℝ)
    (hw0 : 0 < w 0) (hle : ∀ i, w 0 ≤ w i) (n : ℤ) (u : ℝ) (hu : u = (n - X 0) / w 0)
    (hwin : ∀ j κ : ℕ, (j = 1 ∧ κ = k.1) ∨ (j = 2 ∧ κ = k.2.1) ∨ (j = 3 ∧ κ = k.2.2) →
      ∀ σ ∈ Icc (1/7 : ℝ) (6/7), Out j ((j:ℝ) * u + ((κ:ℝ) + σ) / w 0)) :
    Good Out X w := by
  obtain ⟨j, s', ho, hg⟩ := h3 (fun i => w i.succ / w 0)
    (fun i => (one_le_div hw0).2 (hle _))
    (fun i => X i.succ + (n - X 0) * (w i.succ / w 0))
  obtain ⟨κ, hjk, hs⟩ : ∃ κ : ℕ, ((j = 1 ∧ κ = k.1) ∨ (j = 2 ∧ κ = k.2.1) ∨
      (j = 3 ∧ κ = k.2.2)) ∧ s' ∈ rd κ := by
    rcases ho with ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩
    · exact ⟨_, Or.inl ⟨h, rfl⟩, hs⟩
    · exact ⟨_, Or.inr (Or.inl ⟨h, rfl⟩), hs⟩
    · exact ⟨_, Or.inr (Or.inr ⟨h, rfl⟩), hs⟩
  have hout := hwin j κ hjk (s' - κ) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [add_sub_cancel] at hout
  refine ⟨j, _, hout, fun i => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · have e : (j:ℝ) * X 0 + ((j:ℝ) * u + s' / w 0) * w 0
        = s' + (((j:ℤ) * n : ℤ) : ℝ) := by
      rw [hu]; push_cast; field_simp; ring
    rw [e, nd_add_int]
    exact le_nd_of_Icc (κ:ℤ) (by push_cast; exact hs.1)
      (by push_cast; linarith [hs.2]) (by norm_num)
  · have e : (j:ℝ) * X i.succ + ((j:ℝ) * u + s' / w 0) * w i.succ
        = (j:ℝ) * (X i.succ + (n - X 0) * (w i.succ / w 0)) + s' * (w i.succ / w 0) := by
      rw [hu]; field_simp; ring
    rw [e]
    exact hg i

/-- P4 (u-form): an interval of `u` of length `ρ = 1/w 0`. -/
theorem cluster_u (Out : ℕ → ℝ → Prop) (k : ℕ × ℕ × ℕ) (h3 : St3 k) (X w : Fin 4 → ℝ)
    (hw0 : 0 < w 0) (hle : ∀ i, w 0 ≤ w i) (u0 : ℝ)
    (hwin : ∀ u ∈ Icc u0 (u0 + 1 / w 0), ∀ j κ : ℕ,
      (j = 1 ∧ κ = k.1) ∨ (j = 2 ∧ κ = k.2.1) ∨ (j = 3 ∧ κ = k.2.2) →
      ∀ σ ∈ Icc (1/7 : ℝ) (6/7), Out j ((j:ℝ) * u + ((κ:ℝ) + σ) / w 0)) :
    Good Out X w := by
  set n : ℤ := ⌈u0 * w 0 + X 0⌉ with hn
  refine cluster_at Out k h3 X w hw0 hle n _ rfl (hwin _ ⟨?_, ?_⟩)
  · rw [le_div_iff₀ hw0]
    have := Int.le_ceil (u0 * w 0 + X 0)
    rw [← hn] at this; linarith
  · have e : u0 + 1 / w 0 = (u0 * w 0 + 1) / w 0 := by field_simp
    rw [e]
    gcongr
    have := Int.ceil_lt_add_one (u0 * w 0 + X 0)
    rw [← hn] at this; linarith

/-! ## Certificates for the cluster rule -/

structure Piece where
  an : ℕ
  ad : ℕ
  bn : ℕ
  bd : ℕ
deriving DecidableEq

def InPieces (P : List Piece) (ρ : ℝ) : Prop :=
  ∃ p ∈ P, (p.an:ℝ) / p.ad ≤ ρ ∧ ρ ≤ (p.bn:ℝ) / p.bd

/-- `p`: searched piece. `u`: P4 with list `l` and three windows. `i`: P5 with integer `n`. -/
inductive Wit
  | p
  | u (l : ℕ) (w1 w2 w3 : ℕ × ℕ)
  | i (l n : ℕ) (w1 w2 w3 : ℕ × ℕ)

structure Entry where
  an : ℕ
  ad : ℕ
  bn : ℕ
  bd : ℕ
  wit : Wit

/-- `L_e(ρ) + ρ ≤ U_g(ρ)` at `ρ = p/q`, in integers. Elements are `(j, κ, (S·lo, S·hi))`. -/
def uIneq (S : ℕ) (e g : ℕ × ℕ × (ℕ × ℕ)) (p q : ℕ) : Bool :=
  decide ((g.1:ℤ) * (7 * e.2.2.1 * q - (7 * e.2.1 + 1) * p * S) + 7 * S * e.1 * g.1 * p
    ≤ (e.1:ℤ) * (7 * g.2.2.2 * q - (7 * g.2.1 + 6) * p * S))

def iIneq (S n : ℕ) (e : ℕ × ℕ × (ℕ × ℕ)) (p q : ℕ) : Bool :=
  decide (7 * e.2.2.1 * q ≤ (7 * (e.1 * n + e.2.1) + 1) * p * S) &&
  decide ((7 * (e.1 * n + e.2.1) + 6) * p * S ≤ 7 * e.2.2.2 * q)

def valid (S : ℕ) (allowed : ℕ → ℕ × ℕ → Bool) (zero : Bool) (P : List Piece) (e : Entry) : Bool :=
  match e.wit with
  | .p => decide (⟨e.an, e.ad, e.bn, e.bd⟩ ∈ P)
  | .u l w1 w2 w3 =>
    match kl[l]? with
    | none => false
    | some k =>
      let es : List (ℕ × ℕ × (ℕ × ℕ)) := [(1, k.1, w1), (2, k.2.1, w2), (3, k.2.2, w3)]
      allowed 1 w1 && allowed 2 w2 && allowed 3 w3 &&
        es.all (fun x => es.all (fun y => uIneq S x y e.an e.ad && uIneq S x y e.bn e.bd))
  | .i l n w1 w2 w3 =>
    match kl[l]? with
    | none => false
    | some k =>
      let es : List (ℕ × ℕ × (ℕ × ℕ)) := [(1, k.1, w1), (2, k.2.1, w2), (3, k.2.2, w3)]
      zero && allowed 1 w1 && allowed 2 w2 && allowed 3 w3 &&
        es.all (fun x => iIneq S n x e.an e.ad && iIneq S n x e.bn e.bd)

/-- The entries cover `[p/q, 1]`. -/
def covers (S : ℕ) (allowed : ℕ → ℕ × ℕ → Bool) (zero : Bool) (P : List Piece) :
    ℕ → ℕ → List Entry → Bool
  | p, q, [] => decide (q ≤ p)
  | p, q, e :: es =>
    decide (0 < e.ad) && decide (0 < e.bd) && decide (e.an * q ≤ p * e.ad) &&
      valid S allowed zero P e && covers S allowed zero P e.bn e.bd es

lemma covers_spec (S : ℕ) (allowed : ℕ → ℕ × ℕ → Bool) (zero : Bool) (P : List Piece)
    (es : List Entry) :
    ∀ (p q : ℕ), 0 < q → covers S allowed zero P p q es = true →
      ∀ ρ : ℝ, (p:ℝ) / q ≤ ρ → ρ ≤ 1 →
        (∃ e ∈ es, valid S allowed zero P e = true ∧ 0 < e.ad ∧ 0 < e.bd ∧
          (e.an:ℝ) / e.ad ≤ ρ ∧ ρ ≤ (e.bn:ℝ) / e.bd) ∨ (ρ = 1 ∧ (p:ℝ)/q = 1) := by
  induction es with
  | nil =>
    intro p q hq h ρ h1 h2
    have : q ≤ p := of_decide_eq_true h
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have : (1:ℝ) ≤ (p:ℝ) / q := by
      rw [one_le_div hq']; exact_mod_cast this
    exact Or.inr ⟨le_antisymm h2 (le_trans this h1), le_antisymm (le_trans h1 h2) this⟩
  | cons e es ih =>
    intro p q hq h ρ h1 h2
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨had, hbd⟩, hlo⟩, hv⟩, hrest⟩ := h
    have hlo' : (e.an:ℝ) / e.ad ≤ (p:ℝ) / q := by
      rw [div_le_div_iff₀ (by exact_mod_cast had) (by exact_mod_cast hq)]
      exact_mod_cast hlo
    by_cases hc : ρ ≤ (e.bn:ℝ) / e.bd
    · exact Or.inl ⟨e, List.mem_cons_self, hv, had, hbd, le_trans hlo' h1, hc⟩
    · rcases ih e.bn e.bd hbd hrest ρ (le_of_not_ge hc) h2 with ⟨f, hf, hh⟩ | ⟨hr, hb⟩
      · exact Or.inl ⟨f, List.mem_cons_of_mem _ hf, hh⟩
      · exact absurd (le_of_eq (hr.trans hb.symm)) hc

/-- An affine inequality that holds at both ends holds in between. -/
lemma affine_between {c0 c1 a b x : ℝ} (ha : 0 ≤ c0 + c1 * a) (hb : 0 ≤ c0 + c1 * b)
    (h1 : a ≤ x) (h2 : x ≤ b) : 0 ≤ c0 + c1 * x := by
  rcases le_total 0 c1 with h | h
  · have := mul_le_mul_of_nonneg_left h1 h; linarith
  · have := mul_le_mul_of_nonpos_left h2 h; linarith

def Win (S : ℕ) (w : ℕ × ℕ) (s : ℝ) : Prop := (w.1:ℝ) / S ≤ s ∧ s ≤ (w.2:ℝ) / S

noncomputable def lowU (S : ℕ) (e : ℕ × ℕ × (ℕ × ℕ)) (ρ : ℝ) : ℝ :=
  ((e.2.2.1:ℝ) / S - ((e.2.1:ℝ) + 1/7) * ρ) / e.1

noncomputable def highU (S : ℕ) (e : ℕ × ℕ × (ℕ × ℕ)) (ρ : ℝ) : ℝ :=
  ((e.2.2.2:ℝ) / S - ((e.2.1:ℝ) + 6/7) * ρ) / e.1

lemma uIneq_real {S p q : ℕ} {e g : ℕ × ℕ × (ℕ × ℕ)} (hS : 0 < S) (hq : 0 < q)
    (he : 0 < e.1) (hg : 0 < g.1) (h : uIneq S e g p q = true) :
    lowU S e ((p:ℝ)/q) + (p:ℝ)/q ≤ highU S g ((p:ℝ)/q) := by
  have h' := of_decide_eq_true h
  have hr : ((g.1:ℝ) * (7 * e.2.2.1 * q - (7 * e.2.1 + 1) * p * S) + 7 * S * e.1 * g.1 * p
      ≤ (e.1:ℝ) * (7 * g.2.2.2 * q - (7 * g.2.1 + 6) * p * S)) := by exact_mod_cast h'
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have he' : (0:ℝ) < e.1 := by exact_mod_cast he
  have hg' : (0:ℝ) < g.1 := by exact_mod_cast hg
  have key : highU S g ((p:ℝ)/q) - (lowU S e ((p:ℝ)/q) + (p:ℝ)/q)
      = ((e.1:ℝ) * (7 * g.2.2.2 * q - (7 * g.2.1 + 6) * p * S)
        - ((g.1:ℝ) * (7 * e.2.2.1 * q - (7 * e.2.1 + 1) * p * S) + 7 * S * e.1 * g.1 * p))
        / (7 * S * q * e.1 * g.1) := by
    unfold highU lowU; field_simp
  have : 0 ≤ highU S g ((p:ℝ)/q) - (lowU S e ((p:ℝ)/q) + (p:ℝ)/q) := by
    rw [key]; exact div_nonneg (by linarith) (by positivity)
  linarith

lemma uIneq_between {S : ℕ} {e g : ℕ × ℕ × (ℕ × ℕ)} {a b ρ : ℝ}
    (ha : lowU S e a + a ≤ highU S g a) (hb : lowU S e b + b ≤ highU S g b)
    (h1 : a ≤ ρ) (h2 : ρ ≤ b) : lowU S e ρ + ρ ≤ highU S g ρ := by
  have aff : ∀ x : ℝ, highU S g x - (lowU S e x + x)
      = (((g.2.2.2:ℝ) / S) / g.1 - ((e.2.2.1:ℝ) / S) / e.1)
        + (((e.2.1:ℝ) + 1/7) / e.1 - ((g.2.1:ℝ) + 6/7) / g.1 - 1) * x := by
    intro x; unfold highU lowU; ring
  have := affine_between (c0 := (((g.2.2.2:ℝ) / S) / g.1 - ((e.2.2.1:ℝ) / S) / e.1))
    (c1 := (((e.2.1:ℝ) + 1/7) / e.1 - ((g.2.1:ℝ) + 6/7) / g.1 - 1))
    (a := a) (b := b) (x := ρ) (by rw [← aff]; linarith) (by rw [← aff]; linarith) h1 h2
  rw [← aff] at this
  linarith

lemma uWin {S : ℕ} {e : ℕ × ℕ × (ℕ × ℕ)} {ρ u σ : ℝ} (he : 0 < e.1) (hρ : 0 ≤ ρ)
    (h1 : lowU S e ρ ≤ u) (h2 : u ≤ highU S e ρ) (hσ : σ ∈ Icc (1/7 : ℝ) (6/7)) :
    Win S e.2.2 ((e.1:ℝ) * u + ((e.2.1:ℝ) + σ) * ρ) := by
  have he' : (0:ℝ) < e.1 := by exact_mod_cast he
  unfold lowU at h1; unfold highU at h2
  rw [div_le_iff₀ he'] at h1
  rw [le_div_iff₀ he'] at h2
  have a := mul_le_mul_of_nonneg_right hσ.1 hρ
  have b := mul_le_mul_of_nonneg_right hσ.2 hρ
  constructor <;> nlinarith

lemma iIneq_real {S n p q : ℕ} {e : ℕ × ℕ × (ℕ × ℕ)} (hS : 0 < S) (hq : 0 < q)
    (h : iIneq S n e p q = true) :
    (e.2.2.1:ℝ) / S ≤ ((e.1:ℝ) * n + e.2.1 + 1/7) * ((p:ℝ)/q) ∧
    ((e.1:ℝ) * n + e.2.1 + 6/7) * ((p:ℝ)/q) ≤ (e.2.2.2:ℝ) / S := by
  simp only [iIneq, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (7 * e.2.2.1 * q : ℝ) ≤ (7 * (e.1 * n + e.2.1) + 1) * p * S := by exact_mod_cast h.1
  have h2 : ((7 * (e.1 * n + e.2.1) + 6) * p * S : ℝ) ≤ 7 * e.2.2.2 * q := by exact_mod_cast h.2
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  constructor
  · have e1 : ((e.1:ℝ) * n + e.2.1 + 1/7) * ((p:ℝ)/q)
        = ((7 * (e.1 * n + e.2.1) + 1) * p) / (7 * q) := by field_simp
    rw [e1, div_le_div_iff₀ hS' (by positivity)]
    linarith
  · have e1 : ((e.1:ℝ) * n + e.2.1 + 6/7) * ((p:ℝ)/q)
        = ((7 * (e.1 * n + e.2.1) + 6) * p) / (7 * q) := by field_simp
    rw [e1, div_le_div_iff₀ (by positivity) hS']
    linarith

/-- From a verified certificate: what the search did not treat is covered by the cluster rule. -/
theorem full_of_search (S : ℕ) (hS : 0 < S) (Out : ℕ → ℝ → Prop) (allowed : ℕ → ℕ × ℕ → Bool)
    (hall : ∀ j w, allowed j w = true → ∀ s, Win S w s → Out j s)
    (zero : Bool) (P : List Piece) (cert : List Entry)
    (hc : covers S allowed zero P 0 1 cert = true) (h3 : ∀ k ∈ kl, St3 k)
    (X w : Fin 4 → ℝ) (hw : Monotone w) (h1 : ∀ i, 1 ≤ w i) (hX : zero = true → X 0 = 0)
    (hsearch : InPieces P (1 / w 0) → Good Out X w) : Good Out X w := by
  have hw0 : 0 < w 0 := lt_of_lt_of_le one_pos (h1 0)
  have hle : ∀ i, w 0 ≤ w i := fun i => hw (Fin.zero_le i)
  set ρ := 1 / w 0 with hρ
  have hρ0 : 0 < ρ := one_div_pos.2 hw0
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one hw0]; exact h1 0
  rcases covers_spec S allowed zero P cert 0 1 one_pos hc ρ (by simp [hρ0.le]) hρ1 with
    ⟨e, _, hv, had, hbd, hlo, hhi⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨an, ad, bn, bd, wit⟩ := e
  simp only at had hbd hlo hhi
  cases wit with
  | p =>
    exact hsearch ⟨⟨an, ad, bn, bd⟩, of_decide_eq_true hv, hlo, hhi⟩
  | u l w1 w2 w3 =>
    simp only [valid] at hv
    split at hv
    · simp at hv
    rename_i k hk
    have hkm : k ∈ kl := List.mem_of_getElem? hk
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hv
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, ⟨⟨h11a, h11b⟩, ⟨h12a, h12b⟩, h13a, h13b⟩,
      ⟨⟨h21a, h21b⟩, ⟨h22a, h22b⟩, h23a, h23b⟩, ⟨h31a, h31b⟩, ⟨h32a, h32b⟩, h33a, h33b⟩ := hv
    set e1 : ℕ × ℕ × (ℕ × ℕ) := (1, k.1, w1) with he1
    set e2 : ℕ × ℕ × (ℕ × ℕ) := (2, k.2.1, w2) with he2
    set e3 : ℕ × ℕ × (ℕ × ℕ) := (3, k.2.2, w3) with he3
    have p1 : 0 < e1.1 := by simp [he1]
    have p2 : 0 < e2.1 := by simp [he2]
    have p3 : 0 < e3.1 := by simp [he3]
    have P' : ∀ x y : ℕ × ℕ × (ℕ × ℕ), 0 < x.1 → 0 < y.1 → uIneq S x y an ad = true →
        uIneq S x y bn bd = true → lowU S x ρ + ρ ≤ highU S y ρ := by
      intro x y hx hy ha hb
      exact uIneq_between (uIneq_real hS had hx hy ha) (uIneq_real hS hbd hx hy hb) hlo hhi
    have q11 := P' e1 e1 p1 p1 h11a h11b
    have q12 := P' e1 e2 p1 p2 h12a h12b
    have q13 := P' e1 e3 p1 p3 h13a h13b
    have q21 := P' e2 e1 p2 p1 h21a h21b
    have q22 := P' e2 e2 p2 p2 h22a h22b
    have q23 := P' e2 e3 p2 p3 h23a h23b
    have q31 := P' e3 e1 p3 p1 h31a h31b
    have q32 := P' e3 e2 p3 p2 h32a h32b
    have q33 := P' e3 e3 p3 p3 h33a h33b
    set u0 := max (lowU S e1 ρ) (max (lowU S e2 ρ) (lowU S e3 ρ)) with hu0
    have top : ∀ y : ℕ × ℕ × (ℕ × ℕ), lowU S e1 ρ + ρ ≤ highU S y ρ →
        lowU S e2 ρ + ρ ≤ highU S y ρ → lowU S e3 ρ + ρ ≤ highU S y ρ →
        u0 + ρ ≤ highU S y ρ := by
      intro y a b c
      have : u0 ≤ highU S y ρ - ρ :=
        max_le (by linarith) (max_le (by linarith) (by linarith))
      linarith
    refine cluster_u Out k (h3 k hkm) X w hw0 hle u0 (fun u hu j κ hjk σ hσ => ?_)
    rw [← hρ] at hu
    have hm : ((κ:ℝ) + σ) / w 0 = ((κ:ℝ) + σ) * ρ := by rw [hρ, mul_one_div]
    rw [hm]
    have fin : ∀ (x : ℕ × ℕ × (ℕ × ℕ)), 0 < x.1 → allowed x.1 x.2.2 = true →
        lowU S x ρ ≤ u0 → u0 + ρ ≤ highU S x ρ →
        Out x.1 ((x.1:ℝ) * u + ((x.2.1:ℝ) + σ) * ρ) := by
      intro x hx ha hl hh
      exact hall _ _ ha _ (uWin hx hρ0.le (le_trans hl hu.1) (le_trans hu.2 hh) hσ)
    rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fin e1 p1 a1 (le_max_left _ _) (top e1 q11 q21 q31)
    · exact fin e2 p2 a2 (le_trans (le_max_left _ _) (le_max_right _ _)) (top e2 q12 q22 q32)
    · exact fin e3 p3 a3 (le_trans (le_max_right _ _) (le_max_right _ _)) (top e3 q13 q23 q33)
  | i l n w1 w2 w3 =>
    simp only [valid] at hv
    split at hv
    · simp at hv
    rename_i k hk
    have hkm : k ∈ kl := List.mem_of_getElem? hk
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hv
    obtain ⟨⟨⟨⟨hz, a1⟩, a2⟩, a3⟩, ⟨i1a, i1b⟩, ⟨i2a, i2b⟩, i3a, i3b⟩ := hv
    refine cluster_at Out k (h3 k hkm) X w hw0 hle n (n * ρ) ?_ (fun j κ hjk σ hσ => ?_)
    · rw [hX hz, hρ]; push_cast; ring
    have hm : ((κ:ℝ) + σ) / w 0 = ((κ:ℝ) + σ) * ρ := by rw [hρ, mul_one_div]
    rw [hm]
    have fin : ∀ (x : ℕ × ℕ × (ℕ × ℕ)), allowed x.1 x.2.2 = true →
        iIneq S n x an ad = true → iIneq S n x bn bd = true →
        Out x.1 ((x.1:ℝ) * (n * ρ) + ((x.2.1:ℝ) + σ) * ρ) := by
      intro x ha hia hib
      refine hall _ _ ha _ ?_
      have A := iIneq_real hS had hia
      have B := iIneq_real hS hbd hib
      set c := (x.1:ℝ) * n + x.2.1 with hc'
      have hc0 : 0 ≤ c := by rw [hc']; positivity
      have l1 : (x.2.2.1:ℝ) / S ≤ (c + 1/7) * ρ :=
        le_trans A.1 (mul_le_mul_of_nonneg_left hlo (by linarith))
      have l2 : (c + 6/7) * ρ ≤ (x.2.2.2:ℝ) / S :=
        le_trans (mul_le_mul_of_nonneg_left hhi (by linarith)) B.2
      have e' : (x.1:ℝ) * (n * ρ) + ((x.2.1:ℝ) + σ) * ρ = (c + σ) * ρ := by rw [hc']; ring
      rw [e']
      have s1 := mul_le_mul_of_nonneg_right hσ.1 hρ0.le
      have s2 := mul_le_mul_of_nonneg_right hσ.2 hρ0.le
      constructor <;> nlinarith
    rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fin (1, k.1, w1) a1 i1a i1b
    · exact fin (2, k.2.1, w2) a2 i2a i2b
    · exact fin (3, k.2.2, w3) a3 i3a i3b

/-! ## The phase statements -/

def OutP (W : List (ℕ × ℕ)) (j : ℕ) (s : ℝ) : Prop := ∃ κ, (j, κ) ∈ W ∧ s ∈ rd κ

def allowedP (W : List (ℕ × ℕ)) (j : ℕ) (w : ℕ × ℕ) : Bool :=
  decide (w.1 = 7 * (w.1 / 7) + 1) && decide (w.2 = w.1 + 5) && decide ((j, w.1 / 7) ∈ W)

lemma allowedP_spec (W : List (ℕ × ℕ)) (j : ℕ) (w : ℕ × ℕ) (h : allowedP W j w = true)
    (s : ℝ) (hs : Win 7 w s) : OutP W j s := by
  simp only [allowedP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨w.1 / 7, h3, ?_⟩
  set k := w.1 / 7
  have e2 : w.2 = 7 * k + 6 := by omega
  unfold Win at hs
  rw [h1, e2] at hs
  push_cast at hs
  constructor
  · linarith [hs.1]
  · linarith [hs.2]

/-- The search statement for four runners with phases, restricted to the searched pieces. -/
def PhaseSearch (W : List (ℕ × ℕ)) (P : List Piece) : Prop :=
  ∀ w : Fin 4 → ℝ, Monotone w → (∀ i, 1 ≤ w i) → InPieces P (1 / w 0) →
    ∀ X : Fin 4 → ℝ, (∀ i, X i ∈ Icc (0:ℝ) 1) → Good (OutP W) X w

theorem phase_full (W : List (ℕ × ℕ)) (P : List Piece) (cert : List Entry)
    (hc : covers 7 (allowedP W) false P 0 1 cert = true) (h3 : ∀ k ∈ kl, St3 k)
    (hs : PhaseSearch W P) (w : Fin 4 → ℝ) (hw : Monotone w) (h1 : ∀ i, 1 ≤ w i)
    (X : Fin 4 → ℝ) : Good (OutP W) X w := by
  refine good_of_fract ?_
  exact full_of_search 7 (by norm_num) (OutP W) (allowedP W) (allowedP_spec W) false P cert hc
    h3 _ w hw h1 (by simp) (fun h => hs w hw h1 h _ (fun i => fract_mem _))

/-! ## P6: the slab rule -/

structure Slab where
  S : ℕ
  an : ℕ
  ad : ℕ
  bn : ℕ
  bd : ℕ
  wins : List (ℕ × ℕ)
  pieces : List Piece
  cert : List Entry

def OutZ (S : ℕ) (wins : List (ℕ × ℕ)) (_ : ℕ) (s : ℝ) : Prop := ∃ w ∈ wins, Win S w s

/-- The zero-phase search statement of a slab, restricted to the searched pieces. -/
def ZeroSearch (sl : Slab) : Prop :=
  ∀ w : Fin 4 → ℝ, Monotone w → (∀ i, 1 ≤ w i) → InPieces sl.pieces (1 / w 0) →
    Good (OutZ sl.S sl.wins) (fun _ => 0) w

/-- The window lies in a round, and `s/z₁` lies in round 0 or 1 for all `z₁` of the slab. -/
def winOK (sl : Slab) (w : ℕ × ℕ) : Bool :=
  let r := w.1 / sl.S
  let lo0 := decide (sl.bn * sl.S ≤ 7 * w.1 * sl.bd)
  let lo1 := decide (8 * sl.bn * sl.S ≤ 7 * w.1 * sl.bd)
  let hi0 := decide (7 * w.2 * sl.ad ≤ 6 * sl.an * sl.S)
  let hi1 := decide (7 * w.2 * sl.ad ≤ 13 * sl.an * sl.S)
  let ov := decide (8 * sl.bn * sl.ad ≤ 6 * sl.an * sl.bd)
  decide (7 * r * sl.S + sl.S ≤ 7 * w.1) && decide (7 * w.2 ≤ 7 * r * sl.S + 6 * sl.S) &&
    ((lo0 && hi0) || (lo1 && hi1) || (lo0 && hi1 && ov))

def slabOK (sl : Slab) : Bool :=
  decide (0 < sl.S) && decide (0 < sl.ad) && decide (0 < sl.bd) && sl.wins.all (winOK sl) &&
    covers sl.S (fun _ w => decide (w ∈ sl.wins)) true sl.pieces 0 1 sl.cert

lemma winOK_spec (sl : Slab) (hS : 0 < sl.S) (had : 0 < sl.ad) (hbd : 0 < sl.bd) (w : ℕ × ℕ)
    (h : winOK sl w = true) (z s : ℝ) (hz1 : (sl.an:ℝ) / sl.ad ≤ z)
    (hz2 : z ≤ (sl.bn:ℝ) / sl.bd) (hs : Win sl.S w s) :
    (∃ r : ℕ, (r:ℝ) + 1/7 ≤ s ∧ s ≤ (r:ℝ) + 6/7) ∧
    (∃ κ : ℕ, κ < 2 ∧ ((κ:ℝ) + 1/7) * z ≤ s ∧ s ≤ ((κ:ℝ) + 6/7) * z) := by
  simp only [winOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨r1, r2⟩, hk⟩ := h
  have hS' : (0:ℝ) < sl.S := by exact_mod_cast hS
  have had' : (0:ℝ) < sl.ad := by exact_mod_cast had
  have hbd' : (0:ℝ) < sl.bd := by exact_mod_cast hbd
  obtain ⟨s1, s2⟩ := hs
  constructor
  · refine ⟨w.1 / sl.S, ?_, ?_⟩
    · have c : (7 * ((w.1 / sl.S : ℕ):ℝ) * sl.S + sl.S ≤ 7 * w.1) := by exact_mod_cast r1
      refine le_trans ?_ s1
      rw [le_div_iff₀ hS']; linarith
    · have c : (7 * (w.2:ℝ) ≤ 7 * ((w.1 / sl.S : ℕ):ℝ) * sl.S + 6 * sl.S) := by
        exact_mod_cast r2
      refine le_trans s2 ?_
      rw [div_le_iff₀ hS']; linarith
  · -- the four inequalities in real form
    have L : ∀ m : ℕ, m * sl.bn * sl.S ≤ 7 * w.1 * sl.bd → (m:ℝ) / 7 * z ≤ s := by
      intro m hm
      have c : ((m:ℝ) * sl.bn * sl.S ≤ 7 * w.1 * sl.bd) := by exact_mod_cast hm
      have : (m:ℝ) / 7 * ((sl.bn:ℝ) / sl.bd) ≤ (w.1:ℝ) / sl.S := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hS']; linarith
      exact le_trans (le_trans (mul_le_mul_of_nonneg_left hz2 (by positivity)) this) s1
    have H : ∀ m : ℕ, 7 * w.2 * sl.ad ≤ m * sl.an * sl.S → s ≤ (m:ℝ) / 7 * z := by
      intro m hm
      have c : (7 * (w.2:ℝ) * sl.ad ≤ m * sl.an * sl.S) := by exact_mod_cast hm
      have : (w.2:ℝ) / sl.S ≤ (m:ℝ) / 7 * ((sl.an:ℝ) / sl.ad) := by
        rw [div_mul_div_comm, div_le_div_iff₀ hS' (by positivity)]; linarith
      exact le_trans s2 (le_trans this (mul_le_mul_of_nonneg_left hz1 (by positivity)))
    have k0 : ((0:ℕ):ℝ) + 1/7 = ((1:ℕ):ℝ)/7 ∧ ((0:ℕ):ℝ) + 6/7 = ((6:ℕ):ℝ)/7 := by
      constructor <;> norm_num
    have k1 : ((1:ℕ):ℝ) + 1/7 = ((8:ℕ):ℝ)/7 ∧ ((1:ℕ):ℝ) + 6/7 = ((13:ℕ):ℝ)/7 := by
      constructor <;> norm_num
    rcases hk with (⟨a, b⟩ | ⟨a, b⟩) | ⟨⟨a, b⟩, ov⟩
    · refine ⟨0, by norm_num, ?_, ?_⟩
      · rw [k0.1]; exact L 1 (by simpa using a)
      · rw [k0.2]; exact H 6 b
    · refine ⟨1, by norm_num, ?_, ?_⟩
      · rw [k1.1]; exact L 8 a
      · rw [k1.2]; exact H 13 b
    · by_cases hc : s ≤ ((6:ℕ):ℝ)/7 * z
      · refine ⟨0, by norm_num, ?_, ?_⟩
        · rw [k0.1]; exact L 1 (by simpa using a)
        · rw [k0.2]; exact hc
      · refine ⟨1, by norm_num, ?_, ?_⟩
        · rw [k1.1]
          have c : (8 * (sl.bn:ℝ) * sl.ad ≤ 6 * sl.an * sl.bd) := by exact_mod_cast ov
          have d : (8:ℝ) * ((sl.bn:ℝ) / sl.bd) ≤ 6 * ((sl.an:ℝ) / sl.ad) := by
            rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hbd' had']; linarith
          have := not_le.1 hc
          push_cast at this ⊢
          linarith
        · rw [k1.2]; exact H 13 b

/-- The four ratios `z_{i+1}/z_0`. -/
noncomputable def ratios (z : Fin 5 → ℝ) : Fin 4 → ℝ := fun i => z i.succ / z 0

lemma ratios_mono {z : Fin 5 → ℝ} (hz : Monotone z) (h0 : 0 < z 0) : Monotone (ratios z) :=
  fun _ _ h => div_le_div_of_nonneg_right (hz (Fin.succ_le_succ_iff.2 h)) h0.le

lemma one_le_ratios {z : Fin 5 → ℝ} (hz : Monotone z) (h0 : 0 < z 0) (i : Fin 4) :
    1 ≤ ratios z i := (one_le_div h0).2 (hz (Fin.zero_le _))

/-- Common end of P6 and P7: a time `s` for the ratios with `s/z₀` in rounds 0 or 1. -/
lemma covered_of_ratio_time (z : Fin 5 → ℝ) (h0 : 0 < z 0) (hz : Monotone z) (s : ℝ)
    (hs : 0 ≤ s) (hround : ∃ κ : ℕ, κ < 2 ∧ (κ:ℝ) + 1/7 ≤ s / z 0 ∧ s / z 0 ≤ (κ:ℝ) + 1 - 1/7)
    (hbase : 1/7 ≤ nd s) (hg : ∀ i, 1/7 ≤ nd (s * ratios z i)) :
    Covered 2 (1/7) z := by
  refine ⟨s / z 0, hround, fun i => ?_⟩
  have hzi : 0 < z i := lt_of_lt_of_le h0 (hz (Fin.zero_le _))
  refine mem_K_of_le_nd (mul_nonneg (div_nonneg hs h0.le) hzi.le) ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [div_mul_cancel₀ _ h0.ne']; exact hbase
  · have e : s / z 0 * z i.succ = s * ratios z i := by unfold ratios; ring
    rw [e]; exact hg i

/-- P6 with the certificate: a verified slab covers all `z` whose smallest speed lies in it. -/
theorem slab_covers (sl : Slab) (hok : slabOK sl = true) (h3 : ∀ k ∈ kl, St3 k)
    (hs : ZeroSearch sl) (z : Fin 5 → ℝ) (hz : Monotone z) (h0 : 1 ≤ z 0)
    (hlo : (sl.an:ℝ) / sl.ad ≤ z 0) (hhi : z 0 ≤ (sl.bn:ℝ) / sl.bd) : Covered 2 (1/7) z := by
  simp only [slabOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hS, had⟩, hbd⟩, hw⟩, hc⟩ := hok
  have h0' : 0 < z 0 := lt_of_lt_of_le one_pos h0
  have hall : ∀ (j : ℕ) (w : ℕ × ℕ), (fun _ w => decide (w ∈ sl.wins)) j w = true →
      ∀ t, Win sl.S w t → OutZ sl.S sl.wins j t :=
    fun _ w h t ht => ⟨w, of_decide_eq_true h, ht⟩
  obtain ⟨j, s, ⟨w, hwm, hwin⟩, hg⟩ := full_of_search sl.S hS (OutZ sl.S sl.wins) _ hall true
    sl.pieces sl.cert hc h3 (fun _ => 0) (ratios z) (ratios_mono hz h0') (one_le_ratios hz h0')
    (fun _ => rfl) (fun h => hs _ (ratios_mono hz h0') (one_le_ratios hz h0') h)
  obtain ⟨⟨r, r1, r2⟩, κ, hκ, k1, k2⟩ :=
    winOK_spec sl hS had hbd w (List.all_eq_true.1 hw w hwm) (z 0) s hlo hhi hwin
  have hs0 : 0 ≤ s := by
    have : (0:ℝ) ≤ r := Nat.cast_nonneg _
    linarith
  refine covered_of_ratio_time z h0' hz s hs0 ⟨κ, hκ, ?_, ?_⟩ ?_ (fun i => by simpa using hg i)
  · rwa [le_div_iff₀ h0']
  · rw [div_le_iff₀ h0']; linarith
  · exact le_nd_of_Icc (r:ℤ) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)

/-! ## P7: the dilation rule -/

/-- P7. -/
theorem dilation_covers (W : List (ℕ × ℕ)) (p : ℕ) (z : Fin 5 → ℝ) (h0 : 0 < z 0)
    (hz : Monotone z)
    (hserve : ∀ j k : ℕ, (j, k) ∈ W → ∃ κ : ℕ, κ < 2 ∧
      ((κ:ℝ) + 1/7) * z 0 ≤ (j:ℝ) * p + k + 1/7 ∧ (j:ℝ) * p + k + 6/7 ≤ ((κ:ℝ) + 6/7) * z 0)
    (hg : Good (OutP W) (fun i => (p:ℝ) * ratios z i) (ratios z)) : Covered 2 (1/7) z := by
  obtain ⟨j, s, ⟨k, hjk, hs⟩, hg⟩ := hg
  obtain ⟨κ, hκ, k1, k2⟩ := hserve j k hjk
  set t := (j:ℝ) * p + s with ht
  have t1 : (j:ℝ) * p + k + 1/7 ≤ t := by rw [ht]; linarith [hs.1]
  have t2 : t ≤ (j:ℝ) * p + k + 6/7 := by rw [ht]; linarith [hs.2]
  have ht0 : 0 ≤ t := by
    have : (0:ℝ) ≤ (j:ℝ) * p + k := by positivity
    linarith
  refine covered_of_ratio_time z h0 hz t ht0 ⟨κ, hκ, ?_, ?_⟩ ?_ (fun i => ?_)
  · rw [le_div_iff₀ h0]; linarith
  · rw [div_le_iff₀ h0]; linarith
  · refine le_nd_of_Icc (((j * p + k : ℕ)) : ℤ) ?_ ?_ (by norm_num)
    · push_cast; linarith
    · push_cast; linarith
  · have e : t * ratios z i = (j:ℝ) * ((p:ℝ) * ratios z i) + s * ratios z i := by rw [ht]; ring
    rw [e]; exact hg i

/-- Certificate entry for the dilation rule: `z₀ ∈ [an/ad, bn/bd]`, family `E` or `A`, `p`,
and one round per element of the family. -/
structure Dil where
  an : ℕ
  ad : ℕ
  bn : ℕ
  bd : ℕ
  E : Bool
  p : ℕ
  rounds : List ℕ

def serveOK (d : Dil) : List (ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | (j, k) :: W, κ :: r =>
    decide (κ < 2) && decide ((7 * κ + 1) * d.bn ≤ (7 * (j * d.p + k) + 1) * d.bd) &&
      decide ((7 * (j * d.p + k) + 6) * d.ad ≤ (7 * κ + 6) * d.an) && serveOK d W r

lemma serveOK_spec (d : Dil) (had : 0 < d.ad) (hbd : 0 < d.bd) (z : ℝ)
    (h1 : (d.an:ℝ) / d.ad ≤ z) (h2 : z ≤ (d.bn:ℝ) / d.bd) :
    ∀ (W : List (ℕ × ℕ)) (r : List ℕ), serveOK d W r = true → ∀ j k : ℕ, (j, k) ∈ W →
      ∃ κ : ℕ, κ < 2 ∧ ((κ:ℝ) + 1/7) * z ≤ (j:ℝ) * d.p + k + 1/7 ∧
        (j:ℝ) * d.p + k + 6/7 ≤ ((κ:ℝ) + 6/7) * z := by
  intro W
  induction W with
  | nil => intro r _ j k h; simp at h
  | cons e W ih =>
    obtain ⟨j0, k0⟩ := e
    intro r h j k hm
    cases r with
    | nil => simp [serveOK] at h
    | cons κ r =>
      simp only [serveOK, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hκ, c1⟩, c2⟩, hrest⟩ := h
      rcases List.mem_cons.1 hm with he | hm'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        have had' : (0:ℝ) < d.ad := by exact_mod_cast had
        have hbd' : (0:ℝ) < d.bd := by exact_mod_cast hbd
        have r1 : ((7 * (κ:ℝ) + 1) * d.bn ≤ (7 * ((j:ℝ) * d.p + k) + 1) * d.bd) := by
          exact_mod_cast c1
        have r2 : ((7 * ((j:ℝ) * d.p + k) + 6) * d.ad ≤ (7 * (κ:ℝ) + 6) * d.an) := by
          exact_mod_cast c2
        have u : (7 * (κ:ℝ) + 1) * ((d.bn:ℝ) / d.bd) ≤ 7 * ((j:ℝ) * d.p + k) + 1 := by
          rw [← mul_div_assoc, div_le_iff₀ hbd']; exact r1
        have l : 7 * ((j:ℝ) * d.p + k) + 6 ≤ (7 * (κ:ℝ) + 6) * ((d.an:ℝ) / d.ad) := by
          rw [← mul_div_assoc, le_div_iff₀ had']; exact r2
        have u' := le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) u
        have l' := le_trans l (mul_le_mul_of_nonneg_left h1 (by positivity))
        exact ⟨κ, hκ, by linarith, by linarith⟩
      · exact ih r hrest j k hm'

def dilCovers (WA WE : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → List Dil → Bool
  | p, q, top, [] => decide (top * q ≤ p)
  | p, q, top, d :: ds =>
    decide (0 < d.ad) && decide (0 < d.bd) && decide (d.an * q ≤ p * d.ad) &&
      serveOK d (if d.E then WE else WA) d.rounds && dilCovers WA WE d.bn d.bd top ds

lemma dilCovers_spec (WA WE : List (ℕ × ℕ)) (top : ℕ) (ds : List Dil) :
    ∀ (p q : ℕ), 0 < q → dilCovers WA WE p q top ds = true →
      ∀ z : ℝ, (p:ℝ) / q < z → z ≤ top →
        ∃ d ∈ ds, 0 < d.ad ∧ 0 < d.bd ∧ serveOK d (if d.E then WE else WA) d.rounds = true ∧
          (d.an:ℝ) / d.ad ≤ z ∧ z ≤ (d.bn:ℝ) / d.bd := by
  induction ds with
  | nil =>
    intro p q hq h z h1 h2
    have : top * q ≤ p := of_decide_eq_true h
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have : (top:ℝ) ≤ (p:ℝ) / q := by
      rw [le_div_iff₀ hq']; exact_mod_cast this
    linarith
  | cons d ds ih =>
    intro p q hq h z h1 h2
    simp only [dilCovers, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨had, hbd⟩, hlo⟩, hv⟩, hrest⟩ := h
    have hlo' : (d.an:ℝ) / d.ad ≤ (p:ℝ) / q := by
      rw [div_le_div_iff₀ (by exact_mod_cast had) (by exact_mod_cast hq)]
      exact_mod_cast hlo
    by_cases hc : z ≤ (d.bn:ℝ) / d.bd
    · exact ⟨d, List.mem_cons_self, had, hbd, hv, le_trans hlo' h1.le, hc⟩
    · obtain ⟨e, he, hh⟩ := ih d.bn d.bd hbd hrest z (not_le.1 hc) h2
      exact ⟨e, List.mem_cons_of_mem _ he, hh⟩

end RiffordN5
