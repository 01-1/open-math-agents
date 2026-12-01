import Mathlib

open scoped InnerProductSpace ENNReal
open Finset

namespace OMA.S_mo_402314

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nonnegative spectral decomposition, including zero eigenvalues when needed. -/
structure PositiveEigenbasis (T : E →L[ℝ] E) (I : Type) where
  basis : HilbertBasis I ℝ E
  eigenvalue : I → ℝ
  nonnegative : ∀ i, 0 ≤ eigenvalue i
  diagonal : ∀ i, T (basis i) = eigenvalue i • basis i

/-- A finite collection of largest eigenvalues, with multiplicity. -/
def IsTop {I : Type} (a : I → ℝ) (s : Finset I) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ (∀ i ∈ s, t ≤ a i) ∧ (∀ i ∉ s, a i ≤ t)

noncomputable def compressionTrace (T : E →L[ℝ] E) {F : Type*} [Fintype F] (v : F → E) : ℝ :=
  ∑ j, ⟪T (v j), v j⟫_ℝ

noncomputable def fullTrace {I : Type} {T : E →L[ℝ] E}
    (b : PositiveEigenbasis T I) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (b.eigenvalue i)

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    (∀ (T : E →L[ℝ] E) (I : Type) (b : PositiveEigenbasis T I)
      (s : Finset I), IsTop b.eigenvalue s →
      IsGreatest {x : ℝ | ∃ v : Fin s.card → E, Orthonormal ℝ v ∧
        x = compressionTrace T v} (∑ i ∈ s, b.eigenvalue i)) ∧
    (∀ (A B : E →L[ℝ] E) (I J K : Type)
      (a : PositiveEigenbasis A I) (b : PositiveEigenbasis B J)
      (c : PositiveEigenbasis (A+B) K),
      (∀ (s : Finset I) (t : Finset J) (u : Finset K), s.card = u.card → t.card = u.card →
        IsTop a.eigenvalue s → IsTop b.eigenvalue t → IsTop c.eigenvalue u →
        ∑ i ∈ u, c.eigenvalue i ≤ ∑ i ∈ s, a.eigenvalue i + ∑ i ∈ t, b.eigenvalue i) ∧
      fullTrace c = fullTrace a + fullTrace b) ∧
    (∀ [CompleteSpace E] (T : E →L[ℝ] E), IsCompactOperator T → T.IsSymmetric →
      (∀ x, 0 ≤ ⟪T x, x⟫_ℝ) → ∃ I : Type, Nonempty (PositiveEigenbasis T I)) := by
  sorry

end OMA.S_mo_402314

