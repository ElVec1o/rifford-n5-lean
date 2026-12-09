/-!
# Certificate checker for one chain-search tree (kernel evaluation)

No imports. A linear form in the `D` homogeneous coordinates `(1, ρ₁..ρ₄[, y₁..y₄])` is a pair of
naturals `(p, n)` (positive and negative part), 96 bits per coordinate. The constraint stack packs
the forms, `96·D` bits each; every stacked form is strictly positive at the point considered.
The tree is a flat list of naturals read in preorder. Soundness: `CheckSound.lean`.
-/

namespace RiffordN5.Ck

/-- Force evaluation of a natural before passing it on (kernel sharing). -/
def force {α : Sort _} (x : Nat) (k : Nat → α) : α :=
  Nat.casesOn (motive := fun _ => α) x (k 0) (fun m => k (Nat.succ m))

/-- Coefficient `c` on coordinate `i`. -/
def unit (i c : Nat) : Nat := Nat.shiftLeft c (Nat.mul 96 i)

inductive Jump
  | three
  | groups (g : List (List (Nat × Nat)))

structure Params where
  D : Nat
  /-- `96 * D` -/
  blk : Nat
  /-- `2 ^ blk` -/
  mod : Nat
  /-- the top bit of every field -/
  H : Nat
  /-- time scale is `7 * qs` -/
  qs : Nat
  /-- `(dilation, scaled start, scaled end)` -/
  wins : List (Nat × Nat × Nat)
  jumps : List Jump
  /-- number of runners that may be bad (3 or 4) -/
  n : Nat

structure Stack where
  n : Nat
  p : Nat
  q : Nat

/-- Evaluate a stack completely before passing it on. -/
def bindS {α : Sort _} (s : Stack) (k : Stack → α) : α :=
  force s.n fun n => force s.p fun p => force s.q fun q => k ⟨n, p, q⟩

/-- Append a form; the zero form is skipped. -/
def push (P : Params) (s : Stack) (p q : Nat) : Stack :=
  cond (Nat.beq p q) s
    (force (Nat.mul s.n P.blk) fun off =>
     force (Nat.add s.p (Nat.shiftLeft p off)) fun sp =>
     force (Nat.add s.q (Nat.shiftLeft q off)) fun sq =>
     ⟨Nat.succ s.n, sp, sq⟩)

/-- Accumulate the terms `idx + 2^16 λ` (56 bits each) of a certificate. -/
def certLoop (P : Params) (s : Stack) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, c, a, b =>
    force (Nat.mod c 72057594037927936) fun t =>
    force (Nat.mod t 65536) fun idx =>
    force (Nat.shiftRight t 16) fun lam =>
    cond (Nat.ble (Nat.succ idx) s.n && Nat.ble 1 lam)
      (force (Nat.mul idx P.blk) fun off =>
       force (Nat.add a (Nat.mul lam (Nat.mod (Nat.shiftRight s.p off) P.mod))) fun a' =>
       force (Nat.add b (Nat.mul lam (Nat.mod (Nat.shiftRight s.q off) P.mod))) fun b' =>
       force (Nat.shiftRight c 56) fun c' =>
       cond (Nat.beq c' 0)
         (Nat.beq (Nat.land (Nat.sub (Nat.add b' P.H) a') P.H) P.H)
         (certLoop P s fuel c' a' b'))
      false

/-- The certificate shows that the stacked strict inequalities have no solution. -/
def certOK (P : Params) (s : Stack) (c : Nat) : Bool := bindS s fun s => certLoop P s 12 c 0 0

/-- The form rebuilt from its low 40 bits per field. -/
def canon (h : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => Nat.add (canon h i) (unit i (Nat.mod (Nat.shiftRight h (Nat.mul 96 i)) 1099511627776))

structure ChainSt where
  a : Nat
  j : Nat
  hi : Nat
  J : Nat
  ep : Nat
  en : Nat
  prev : Option (Nat × Nat)

def sumU (qs : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (r, m) :: g => Nat.add (unit r (Nat.mul (Nat.mul 2 qs) m)) (sumU qs g)

def sumM : List (Nat × Nat) → Nat
  | [] => 0
  | (_, m) :: g => Nat.add m (sumM g)

/-- Scaled jump length of a list of groups (Lemma M; a single runner with multiplicity 1 uses the
cascade rule). -/
def jumpLen (qs : Nat) : List (List (Nat × Nat)) → Nat
  | [] => 0
  | [(r, 1)] :: gs => Nat.add (unit r (Nat.mul 2 qs)) (Nat.mul 2 (jumpLen qs gs))
  | g :: gs => Nat.add (sumU qs g) (Nat.mul (Nat.succ (sumM g)) (jumpLen qs gs))

/-- Forms `(p, q)` that must be `≥ 0`. -/
def jumpValid (qs : Nat) : List (List (Nat × Nat)) → List (Nat × Nat)
  | [] => []
  | [(r, 1)] :: gs => (unit r (Nat.mul 5 qs), jumpLen qs gs) :: jumpValid qs gs
  | g :: gs =>
    (g.map fun e => (unit e.1 (Nat.mul (Nat.mul 7 qs) e.2), jumpLen qs (g :: gs))) ++ jumpValid qs gs

/-- Every untracked runner `a+1..4` occurs, runners are in `1..4`, multiplicities in `1..8`. -/
def jumpCovers (n a : Nat) (gs : List (List (Nat × Nat))) : Bool :=
  gs.length.ble 4 && gs.all (fun g => g.length.ble 4 &&
      g.all (fun e => Nat.ble 1 e.1 && Nat.ble e.1 4 && Nat.ble 1 e.2 && Nat.ble e.2 8)) &&
    [1, 2, 3, 4].all (fun r => Nat.ble r a || Nat.ble (Nat.succ n) r || gs.any (fun g => g.any (fun e => Nat.beq e.1 r)))

/-- Jump length and validity forms, `none` if the description does not fit `a`. -/
def jumpData (qs n a : Nat) : Jump → Option (Nat × List (Nat × Nat))
  | .three =>
    cond (Nat.beq a 1)
      (some (Nat.add (unit 2 (Nat.mul 14 qs)) (Nat.add (unit 3 (Nat.mul 14 qs)) (unit 4 (Nat.mul 14 qs))), []))
      (cond (Nat.beq a 0 && Nat.beq n 3)
        (some (Nat.add (unit 1 (Nat.mul 14 qs)) (Nat.add (unit 2 (Nat.mul 14 qs)) (unit 3 (Nat.mul 14 qs))), []))
        none)
  | .groups gs => cond (jumpCovers n a gs) (some (jumpLen qs gs, jumpValid qs gs)) none

/-- One certificate for each validity form, assuming it negative. -/
def validLoop (P : Params) (s : Stack) : List (Nat × Nat) → List Nat → Option (List Nat)
  | [], t => some t
  | _ :: _, [] => none
  | h :: hs, c :: t => cond (certOK P (push P s h.2 h.1) c) (validLoop P s hs t) none

/-- A form assumed strictly positive is impossible: it is the zero form, or a certificate applies. -/
def refute (P : Params) (s : Stack) (p q c : Nat) : Bool :=
  Nat.beq p q || certOK P (push P s p q) c

abbrev Rec := Stack → Option ChainSt → List Nat → Option (List Nat)

def Ap (qs i m : Nat) : Nat := unit i (Nat.mul (Nat.mul 7 m) qs)
def An (qs i j : Nat) : Nat := Nat.add (unit i qs) (unit (Nat.add 4 i) (Nat.mul (Nat.mul 7 qs) j))
def Bp (qs i m : Nat) : Nat := unit i (Nat.add (Nat.mul (Nat.mul 7 m) qs) qs)
def Bn (qs i j : Nat) : Nat := unit (Nat.add 4 i) (Nat.mul (Nat.mul 7 qs) j)

/-- Constraints of the branch through arc `(i, m)`: `A < e+J`, `B > e`, `A ≥ prev`. -/
def branch (P : Params) (s : Stack) (c : ChainSt) (i m : Nat) : Stack :=
  bindS (push P s (Nat.add (Nat.add c.ep c.J) (An P.qs i c.j)) (Nat.add c.en (Ap P.qs i m))) fun s1 =>
  bindS (push P s1 (Nat.add (Bp P.qs i m) c.en) (Nat.add (Bn P.qs i c.j) c.ep)) fun s2 =>
  match c.prev with
  | none => s2
  | some (pp, pn) => push P s2 (Nat.add (Ap P.qs i m) pn) (Nat.add (An P.qs i c.j) pp)

def child (P : Params) (c : ChainSt) (i m : Nat) : ChainSt :=
  { c with ep := Bp P.qs i m, en := Bn P.qs i c.j, prev := some (Nat.add c.ep c.J, c.en) }

/-- Evaluate the numbers of a chain state before passing it on. -/
def bindC {α : Sort _} (c : ChainSt) (k : ChainSt → α) : α :=
  match c with
  | ⟨a, j, hi, J, ep, en, prev⟩ =>
    force J fun J => force ep fun ep => force en fun en =>
    match prev with
    | none => k ⟨a, j, hi, J, ep, en, none⟩
    | some (pp, pn) => force pp fun pp => force pn fun pn => k ⟨a, j, hi, J, ep, en, some (pp, pn)⟩

def kids (P : Params) (rec : Rec) (s : Stack) (c : ChainSt) (i : Nat) : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, t => some t
  | k+1, m, t =>
    match (bindS (branch P s c i m) fun s' => bindC (child P c i m) fun c' => rec s' (some c') t) with
    | none => none
    | some t' => kids P rec s c i k (Nat.succ m) t'

/-- The block of runner `i`: `lo [cert] k child... cert`. -/
def runner (P : Params) (rec : Rec) (s : Stack) (c : ChainSt) (i : Nat) : List Nat → Option (List Nat)
  | [] => none
  | lo :: t =>
    let after (t : List Nat) : Option (List Nat) :=
      match t with
      | [] => none
      | k :: t =>
        cond (Nat.ble (Nat.add lo k) 1048575)
          (match kids P rec s c i k lo t with
           | none => none
           | some [] => none
           | some (h :: t') =>
             cond (refute P s (Nat.add (Nat.add c.ep c.J) (An P.qs i c.j))
                (Nat.add c.en (Ap P.qs i (Nat.add lo k))) h) (some t') none)
          none
    match lo with
    | 0 => after t
    | l+1 =>
      match t with
      | [] => none
      | h :: t =>
        cond (refute P s (Nat.add (Bp P.qs i l) c.en) (Nat.add (Bn P.qs i c.j) c.ep) h)
          (after t) none

def runners (P : Params) (rec : Rec) (s : Stack) (c : ChainSt) : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, t => some t
  | n+1, i, t =>
    match runner P rec s c i t with
    | none => none
    | some t' => runners P rec s c n (Nat.succ i) t'

def getW : List (Nat × Nat × Nat) → Nat → Option (Nat × Nat × Nat)
  | [], _ => none
  | w :: _, 0 => some w
  | _ :: l, n+1 => getW l n

def getJ : List Jump → Nat → Option Jump
  | [], _ => none
  | w :: _, 0 => some w
  | _ :: l, n+1 => getJ l n

/-- A state of the search: constraint stack, and the chain data inside a window. -/
abbrev Key := Stack × Option ChainSt

def getK : List Key → Nat → Option Key
  | [], _ => none
  | w :: _, 0 => some w
  | _ :: l, n+1 => getK l n

def eqS (s t : Stack) : Bool := Nat.beq s.n t.n && Nat.beq s.p t.p && Nat.beq s.q t.q

def eqP : Option (Nat × Nat) → Option (Nat × Nat) → Bool
  | none, none => true
  | some (a, b), some (c, d) => Nat.beq a c && Nat.beq b d
  | _, _ => false

def eqC : Option ChainSt → Option ChainSt → Bool
  | none, none => true
  | some c, some d => Nat.beq c.a d.a && Nat.beq c.j d.j && Nat.beq c.hi d.hi && Nat.beq c.J d.J &&
      Nat.beq c.ep d.ep && Nat.beq c.en d.en && eqP c.prev d.prev
  | _, _ => false

/-- Level node: `0 cert` | `1 hp hq T T` | `2 a w jump vcerts chain`. In both modes `5 k` refers to
the assumed state `k`. -/
def stepLevel (P : Params) (rec : Rec) (s : Stack) : List Nat → Option (List Nat)
  | 0 :: h :: t => cond (certOK P s h) (some t) none
  | 1 :: hp :: hq :: t =>
    cond (Nat.beq (canon hp P.D) hp && Nat.beq (canon hq P.D) hq)
      (match (bindS (push P s hp hq) fun s' => rec s' none t) with
       | none => none
       | some t' => bindS (push P s hq hp) fun s' => rec s' none t')
      none
  | 2 :: a :: w :: ji :: t =>
    match getW P.wins w, getJ P.jumps ji with
    | some (j, lo, hi), some jd =>
      cond (Nat.ble a 4)
        (match jumpData P.qs P.n a jd with
         | none => none
         | some (J, vs) =>
           match validLoop P s vs t with
           | none => none
           | some t' => rec s (some ⟨a, j, hi, J, lo, 0, none⟩) t')
        none
    | _, _ => none
  | _ => none

/-- Chain node: `0 cert` | `3 pass runners` | `4 pass cert`. -/
def stepChain (P : Params) (rec : Rec) (s : Stack) (c : ChainSt) : List Nat → Option (List Nat)
  | 0 :: h :: t => cond (certOK P s h) (some t) none
  | 3 :: t =>
    match (bindS (push P s (Nat.add c.ep c.J) (Nat.add c.en c.hi)) fun s' => rec s' none t) with
    | none => none
    | some t' =>
      bindS (push P s (Nat.add c.en c.hi) (Nat.add c.ep c.J)) fun s' => runners P rec s' c c.a 1 t'
  | 4 :: t =>
    match (bindS (push P s (Nat.add c.ep c.J) (Nat.add c.en c.hi)) fun s' => rec s' none t) with
    | none => none
    | some [] => none
    | some (h :: t') =>
      cond (certOK P (push P s (Nat.add c.en c.hi) (Nat.add c.ep c.J)) h) (some t') none
  | _ => none

/-- One node, in either mode. -/
def stepAll (P : Params) (asm : List Key) (rec : Rec) (s : Stack) (m : Option ChainSt)
    (t : List Nat) : Option (List Nat) :=
  match t with
  | 5 :: k :: t' =>
    match getK asm k with
    | some (s', m') => cond (eqS s s' && eqC m m') (some t') none
    | none => none
  | _ =>
    match m with
    | none => stepLevel P rec s t
    | some c => stepChain P rec s c t

/-- The checker; `fuel` bounds the depth of the tree. -/
noncomputable def chk (P : Params) (asm : List Key) (fuel : Nat) : Rec :=
  Nat.rec (motive := fun _ => Rec) (fun _ _ _ => none)
    (fun _ rec s m t => stepAll P asm rec s m t) fuel

/-- A tree is accepted: all tokens are consumed. -/
noncomputable def ok (P : Params) (asm : List Key) (k : Key) (t : List Nat) : Bool :=
  match chk P asm 100000 k.1 k.2 t with
  | some [] => true
  | _ => false

end RiffordN5.Ck
