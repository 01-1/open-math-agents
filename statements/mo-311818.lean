import Mathlib

/-! # Projecting G×G onto the subspace with tied irreducible representations
Source: https://mathoverflow.net/questions/311818

We take the product Fourier basis as given, as in the question. The proof works for any matrix representations whose normalized products of matrix coefficients give the stated basis; no further use of irreducibility is necessary.
-/
namespace OMA.S_mo_311818

abbrev Ket {I : Type*} (n : I → ℕ) := Σ μ, Fin (n μ) × Fin (n μ)

noncomputable def coeff {G I : Type*} [Group G] [Fintype G] {n : I → ℕ}
    (Γ : ∀ μ, G →* Matrix (Fin (n μ)) (Fin (n μ)) ℂ) (u : Ket n) (g : G) : ℂ :=
  (Real.sqrt ((n u.1 : ℝ) / Fintype.card G) : ℂ) * Γ u.1 g u.2.1 u.2.2

theorem main : ∀ (G I : Type*) [Group G] [Fintype G] [Fintype I] (n : I → ℕ),
    (∀ μ, 0 < n μ) → ∀ (Γ : ∀ μ, G →* Matrix (Fin (n μ)) (Fin (n μ)) ℂ)
    (b : Module.Basis (Ket n × Ket n) ℂ (G × G → ℂ)),
    (∀ u v g h, b (u,v) (g,h) = coeff Γ u g * coeff Γ v h) →
    ∃ P : (G × G → ℂ) →ₗ[ℂ] (G × G → ℂ), P.comp P = P ∧
      (∀ u v, u.1 = v.1 → P (b (u,v)) = b (u,v)) ∧
      (∀ u v, u.1 ≠ v.1 → P (b (u,v)) = 0) := by sorry

end OMA.S_mo_311818
