import Mathlib.RingTheory.Valuation.ValuationSubring

theorem PEqualNP.Outside.L_gct_168 : ∀ (K : Type) [Field K] (O : ValuationSubring K) (a b c : K), a * b * c = 1 → (a ∈ O.nonunits ∨ b ∈ O.nonunits ∨ c ∈ O.nonunits) → (a ∉ O ∨ b ∉ O ∨ c ∉ O) := by
  intro K _ O a b c hp hn
  classical
  apply Classical.byContradiction
  intro h
  simp only [not_or, not_not] at h
  rcases h with ⟨ha, hb, hc⟩
  have factor : ∀ u v : K, u * v = 1 → v ∈ O → u ∉ O.nonunits := by
    intro u v huv hv hu
    rcases O.mem_nonunits_iff_or.mp hu with hz | hi
    · subst u
      simpa using huv
    · apply hi
      have he : u⁻¹ = v := inv_eq_of_mul_eq_one_right huv
      rw [he]
      exact hv
  rcases hn with hn | hn | hn
  · exact factor a (b * c) (by simpa only [mul_assoc] using hp) (O.mul_mem b c hb hc) hn
  · exact factor b (a * c) (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hp) (O.mul_mem a c ha hc) hn
  · exact factor c (a * b) (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hp) (O.mul_mem a b ha hb) hn
