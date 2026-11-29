import FormalConjectures.Wikipedia.RamanujanTau

-- Only the factor indexed by one contributes to the product's linear coefficient.
open PowerSeries PowerSeries.WithPiTopology

lemma OMA.linear_coeff_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ)
    (hf : ∀ i, constantCoeff (f i) = 1) :
    coeff 1 (∏ i ∈ s, f i) = ∑ i ∈ s, coeff 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, coeff_one_mul, map_prod]
    simp [hf, ih]

theorem OMA.solution : type_of% @RamanujanTau.τ_two := by
  have factor (n : ℕ+) : coeff 1 ((1 - X ^ (n : ℕ)) ^ 24 : PowerSeries ℤ) =
      if n = 1 then -24 else 0 := by
    rw [coeff_one_pow]
    by_cases hn : n = 1
    · subst n
      simp
    · have hn' : 1 ≠ (n : ℕ) := fun e => hn (PNat.coe_eq_one_iff.mp e.symm)
      simp [hn, hn', n.ne_zero]
  obtain ⟨s, hs⟩ := by
    simpa using ((continuous_coeff ℤ 1).tendsto _).comp RamanujanTau.multipliable.hasProd
  unfold RamanujanTau.τ RamanujanTau.Δ
  rw [show (2 : ℕ) = 1 + 1 from rfl, coeff_succ_X_mul, ← hs (insert 1 s) (Finset.subset_insert _ _)]
  rw [OMA.linear_coeff_prod _ _ (fun n => by simp [n.ne_zero])]
  simp [factor]
