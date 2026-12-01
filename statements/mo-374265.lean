import Mathlib

/-! # Does the maximum principle hold in this pluriharmonic setting?
https://mathoverflow.net/questions/374265

Here `S` is the relatively open part cut out on the equality locus by the strict inequalities.
-/
namespace OMA.S_mo_374265

def region {m k l : ℕ} (U : Set (Fin m → ℂ)) (f : Fin k → (Fin m → ℂ) → ℂ)
    (g : Fin l → (Fin m → ℂ) → ℂ) : Set (Fin m → ℂ) :=
  {z | z ∈ U ∧ (∀ i, (f i z).re = 0) ∧ ∀ j, 0 < (g j z).re}

theorem main : ∀ (m : ℕ), 0 < m → ∀ (U : Set (Fin m → ℂ)), IsOpen U →
    ∀ (F : (Fin m → ℂ) → ℂ), DifferentiableOn ℂ F U →
    ∀ (k l : ℕ) (f : Fin k → (Fin m → ℂ) → ℂ) (g : Fin l → (Fin m → ℂ) → ℂ),
    (∀ i, DifferentiableOn ℂ (f i) U) → (∀ j, DifferentiableOn ℂ (g j) U) →
    let S := region U f g
    closure S ⊆ U → IsCompact (closure S) → ∀ a ∈ S,
    (∀ z ∈ closure S, (F z).re ≤ (F a).re) → ∀ z ∈ closure S, (F z).re = (F a).re := by sorry

end OMA.S_mo_374265
