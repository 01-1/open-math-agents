import OMAStatements.S_mo_81741

open OMA.S_mo_81741
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_81741.main := by
  intro n Q B σ
  let A := Q * B * Q.transpose
  have hperm (τ : Equiv.Perm (Fin n)) (i j : Fin n) :
      (τ.permMatrix ℂ * B * (τ.permMatrix ℂ).transpose) i j = B (τ i) (τ j) := by
    simp [Matrix.transpose_permMatrix, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Equiv.Perm.inv_def]
  have hnorm (a b : ℂ) : Complex.normSq (a - b) =
      Complex.normSq a + Complex.normSq b - 2 * (a * star b).re := by
    simp [Complex.normSq_apply, Complex.mul_re]
    ring
  have hsum (τ : Equiv.Perm (Fin n)) :
      (∑ i, ∑ j, Complex.normSq (B (τ i) (τ j))) = ∑ i, ∑ j, Complex.normSq (B i j) := by
    calc
      (∑ i, ∑ j, Complex.normSq (B (τ i) (τ j))) =
          ∑ i, ∑ j, Complex.normSq (B (τ i) j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Equiv.sum_comp τ (fun j => Complex.normSq (B (τ i) j))
      _ = _ := Equiv.sum_comp τ (fun i => ∑ j, Complex.normSq (B i j))
  have hexpand (τ : Equiv.Perm (Fin n)) : error A B τ =
      (∑ i, ∑ j, Complex.normSq (A i j)) + (∑ i, ∑ j, Complex.normSq (B i j)) -
        2 * score A B τ := by
    unfold error score
    simp_rw [hperm, hnorm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  change (∀ τ, error A B σ ≤ error A B τ) ↔ (∀ τ, score A B τ ≤ score A B σ)
  constructor <;> intro h τ
  · have hh := h τ
    rw [hexpand, hexpand] at hh
    linarith
  · rw [hexpand, hexpand]
    linarith [h τ]
