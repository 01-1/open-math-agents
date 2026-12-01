import Mathlib

/-! # What does Hilbert's 90 theorem tell us about Galois fixed points in projective space?
https://mathoverflow.net/questions/418349

Use a nonzero homogeneous lift X. The proportionality scalars of a fixed
point form a cocycle. A scalar b trivializes this cocycle exactly when X/b
descends. In this representation, any nonzero coordinate already supplies
the Hilbert-90 trivialization, explaining why the chart proof works.
-/
namespace OMA.S_mo_418349

theorem main : ∀ {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (n : ℕ) (X : Fin (n+1) → L), X ≠ 0 →
    (∀ σ : L ≃ₐ[K] L, ∃ u : Lˣ, ∀ i, σ (X i) = (u : L) * X i) →
    ∃ c : (L ≃ₐ[K] L) → Lˣ,
      (∀ σ i, σ (X i) = (c σ : L) * X i) ∧
      (∀ σ τ, (c (σ.trans τ) : L) = τ (c σ : L) * (c τ : L)) ∧
      (∀ b : Lˣ, (∀ σ, (c σ : L) = σ (b : L) / b) ↔
        ∃ Y : Fin (n+1) → K, Y ≠ 0 ∧ ∀ i, X i = (b : L) * algebraMap K L (Y i)) ∧
      (∀ i, X i ≠ 0 → ∀ σ, (c σ : L) = σ (X i) / X i) ∧
      (∃ (b : Lˣ) (Y : Fin (n+1) → K), Y ≠ 0 ∧ ∀ i, X i = (b : L) * algebraMap K L (Y i)) := by sorry

end OMA.S_mo_418349
