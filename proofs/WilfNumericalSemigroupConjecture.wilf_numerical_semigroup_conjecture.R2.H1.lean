import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2

/-!
Recovery of https://github.com/lefttosolve2/open-math-agents/pull/75273 by @dogaozden.
The unchanged prior head failed before compilation. The arithmetic proof below is
retained with attribution; its imported reduction is now on main. No new
mathematical result is claimed by this repair.
-/

open AddSubmonoid WilfNumericalSemigroupConjecture in
theorem OMA.solution : OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2.H1 := by
  intro S hS hme
  classical
  set m := sInf {x : ℕ | 0 < x ∧ x ∈ S} with hm
  -- a positive element exists since the complement is finite
  have hne : {x : ℕ | 0 < x ∧ x ∈ S}.Nonempty := by
    obtain ⟨B, hB⟩ := hS.bddAbove
    refine ⟨B + 1, by omega, ?_⟩
    by_contra hc
    have := hB (show B + 1 ∈ (S : Set ℕ)ᶜ from hc)
    omega
  have hmS : 0 < m ∧ m ∈ S := Nat.sInf_mem hne
  set c := S.conductor
  set q := (c + m - 1) / m
  -- the multiples k*m for k < q lie in S below c
  have hsub : (Finset.range q).image (fun k => k * m) ⊆
      (Finset.range c).filter (fun x => x ∈ S) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have : k * m + m ≤ c + m - 1 := by
        have h1 : (k + 1) * m ≤ q * m := Nat.mul_le_mul_right m hk
        have h2 : q * m ≤ c + m - 1 := Nat.div_mul_le_self _ _
        nlinarith
      omega
    · simpa using S.nsmul_mem hmS.2 k
  have hinj : Set.InjOn (fun k => k * m) ((Finset.range q : Finset ℕ) : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hmS.1 hab
  have hcard : q ≤ sporadicCount S := by
    unfold sporadicCount
    calc q = ((Finset.range q).image (fun k => k * m)).card := by
            rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      _ ≤ _ := Finset.card_le_card hsub
  have hcq : c ≤ m * q := by
    have := Nat.lt_div_mul_add (a := c + m - 1) hmS.1
    have h3 : c + m - 1 < q * m + m := this
    have : c ≤ q * m := by omega
    linarith
  calc c ≤ m * q := hcq
    _ ≤ S.embeddingDim * sporadicCount S := Nat.mul_le_mul hme hcard
