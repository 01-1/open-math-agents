import OMAStatements.S_mo_435791

namespace OMA.X_mo_435791

open OMA.S_mo_435791 Matrix
open scoped ComplexConjugate

private theorem entry_conj {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    entryConj n z i j = conj (z i j) := rfl

private theorem entry_conj_involutive {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ) :
    entryConj n (entryConj n z) = z := by
  ext i j
  simp [entry_conj]

private theorem candidate_identity {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ)
    (hz : z * entryConj n z = 1) (s : Finset (Fin n)) :
    entryConj n (rowCandidate z s) = rowCandidate z s * z := by
  let A := 1 + entryConj n z
  let B := 1 - entryConj n z
  have hz' : entryConj n z * z = 1 := by
    simpa only [map_mul, map_one, entry_conj_involutive] using congrArg (entryConj n) hz
  have hA : entryConj n A = A * z := by
    simp [A, entry_conj_involutive, add_mul, hz', add_comm]
  have hB : entryConj n B = -(B * z) := by
    simp [B, entry_conj_involutive, sub_mul, hz', neg_sub]
  have hrow (i j : Fin n) : rowCandidate z s i j = if i ∈ s then A i j else Complex.I * B i j :=
    rfl
  ext i j
  rw [entry_conj, hrow, Matrix.mul_apply]
  simp_rw [hrow]
  by_cases hi : i ∈ s
  · simpa [entry_conj, Matrix.mul_apply, hi] using congrFun (congrFun hA i) j
  · have he : conj (B i j) = -(B * z) i j := by
      simpa [entry_conj] using congrFun (congrFun hB i) j
    simp only [if_neg hi, map_mul, Complex.conj_I, he, neg_mul_neg,
      Matrix.mul_apply, Finset.mul_sum, mul_assoc]

private theorem candidate_exists {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ) :
    ∃ s : Finset (Fin n), (rowCandidate z s).det ≠ 0 := by
  let A := 1 + entryConj n z
  let B := 1 - entryConj n z
  let D := (Matrix.detRowAlternating : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ).toMultilinearMap
  have hsum : A + B = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    change (1 + entryConj n z) + (1 - entryConj n z) = _
    rw [two_smul]
    abel
  have hdoub : (A + B).det ≠ 0 := by
    rw [hsum, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (by norm_num)
  have hexpand : (A + B).det = ∑ s : Finset (Fin n), (Matrix.of (s.piecewise A B)).det :=
    D.map_add_univ A B
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin n), (Matrix.of (s.piecewise A B)).det ≠ 0 := by
    by_contra h
    push Not at h
    apply hdoub
    simp [hexpand, h]
  let c (i : Fin n) : ℂ := if i ∈ s then 1 else Complex.I
  have hrow : rowCandidate z s = Matrix.of (fun i => c i • s.piecewise A B i) := by
    ext i j
    by_cases hi : i ∈ s <;>
      simp [rowCandidate, A, B, c, Finset.piecewise, hi, Pi.smul_apply, smul_eq_mul]
  refine ⟨s, ?_⟩
  rw [hrow]
  change D (fun i => c i • s.piecewise A B i) ≠ 0
  rw [D.map_smul_univ, smul_eq_mul]
  apply mul_ne_zero _ hs
  apply Finset.prod_ne_zero_iff.2
  intro i _
  by_cases hi : i ∈ s <;> simp [c, hi, Complex.I_ne_zero]

end OMA.X_mo_435791

open OMA.S_mo_435791 OMA.X_mo_435791 in
theorem OMA.solution : type_of% @OMA.S_mo_435791.main := by
  constructor
  · intro n z hz
    obtain ⟨s, hs⟩ := candidate_exists z
    exact ⟨s, hs, candidate_identity z hz s⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rowCandidate, entry_conj, Matrix.one_apply]
