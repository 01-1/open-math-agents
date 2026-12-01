import OMAStatements.S_mo_286473

namespace OMA.X_mo_286473

open MvPolynomial OMA.S_mo_286473

private theorem derivative {n : ℕ} (i : Fin n) (k : ℕ) :
    pderiv i (psum (Fin n) ℝ k) = (k : ℝ) • ((X i : MvPolynomial (Fin n) ℝ) ^ (k - 1)) := by
  classical
  simp only [psum, map_sum, pderiv_pow]
  rw [Finset.sum_eq_single i]
  · simp [C_mul'.symm]
  · intro j _ hji
    simp [pderiv_X_of_ne hji]
  · simp

theorem result (n k : ℕ) (hk : 2 ≤ k) : IsException n k (psum (Fin n) ℝ k) := by
  classical
  refine ⟨?_, psum_isSymmetric _ _ _, ?_⟩
  · unfold psum
    exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i k
  let f := psum (Fin n) ℝ k
  let d := fun i : Fin n => pderiv i f
  let S := Submodule.span ℝ (Set.range d)
  have hterm (i : Fin n) : X i * pderiv i (d i) = ((k - 1 : ℕ) : ℝ) • d i := by
    change X i * pderiv i (pderiv i (psum (Fin n) ℝ k)) =
      ((k - 1 : ℕ) : ℝ) • pderiv i (psum (Fin n) ℝ k)
    rw [derivative, ← C_mul', pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one]
    rw [← C_mul', map_natCast, map_natCast]
    have h₁ : k - 1 - 1 = k - 2 := by omega
    have h₂ : k - 1 = k - 2 + 1 := by omega
    rw [h₁]
    conv_rhs => rw [show (X i : MvPolynomial (Fin n) ℝ) ^ (k - 1) =
      X i ^ (k - 2) * X i by rw [h₂, pow_succ]]
    ring
  have hE : E f ∈ S := by
    unfold E
    apply Submodule.sum_mem
    intro i _
    change X i * pderiv i (d i) ∈ S
    rw [hterm]
    exact S.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have hSpan : Submodule.span ℝ (A f) = S := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro g (hg | hg)
      · exact Submodule.subset_span hg
      · exact (Set.mem_singleton_iff.mp hg).symm ▸ hE
    · apply Submodule.span_mono
      exact Set.subset_union_left
  have hInd : LinearIndependent ℝ d := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have heq := congrArg (coeff (Finsupp.single i (k - 1))) hc
    have hsingle (j : Fin n) (hji : j ≠ i) :
        Finsupp.single j (k - 1) ≠ Finsupp.single i (k - 1) := by
      intro h
      have hj := congrArg (fun e : Fin n →₀ ℕ => e i) h
      simp [Finsupp.single_eq_of_ne hji.symm] at hj
      omega
    change coeff (Finsupp.single i (k - 1)) (∑ j, c j • d j) = _ at heq
    simp only [coeff_sum, coeff_smul, coeff_zero] at heq
    have hc' (j : Fin n) :
        coeff (Finsupp.single i (k - 1)) (d j) =
          (k : ℝ) * (if Finsupp.single j (k - 1) = Finsupp.single i (k - 1) then 1 else 0) := by
      change coeff _ (pderiv j (psum (Fin n) ℝ k)) = _
      rw [derivative, coeff_smul, coeff_X_pow, smul_eq_mul]
    simp_rw [hc', smul_eq_mul] at heq
    rw [Finset.sum_eq_single i] at heq
    · have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have heq' : c i * (k : ℝ) = 0 := by simpa using heq
      exact (mul_eq_zero.mp heq').resolve_right hk₀
    · intro j _ hji
      simp only [if_neg (hsingle j hji), mul_zero]
    · simp
  change Module.finrank ℝ (Submodule.span ℝ (A f)) = n
  rw [hSpan]
  exact (finrank_span_eq_card hInd).trans (Fintype.card_fin n)

end OMA.X_mo_286473

theorem OMA.solution : type_of% @OMA.S_mo_286473.main := by
  intro n _ k hk
  exact OMA.X_mo_286473.result n k hk
