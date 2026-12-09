import LRSpectrumFull.RiffordN5.CheckSound

/-! Linear membership proofs for the assembly modules (no `simp`/`rcases` on long lists). -/

namespace RiffordN5.Ck

variable {P : Params} {D : ℕ}

theorem allSound_nil (X : Pt P D) : ∀ k ∈ ([] : List Key), Sound X k :=
  fun _ h => absurd h List.not_mem_nil

theorem allSound_cons {X : Pt P D} {k : Key} {l : List Key} (h : Sound X k)
    (t : ∀ x ∈ l, Sound X x) : ∀ x ∈ k :: l, Sound X x := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h
  · exact t x hx

end RiffordN5.Ck
