import Mathlib
/-! # Isomorphism of probability spaces
https://mathoverflow.net/questions/257710
-/
namespace OMA.S_mo_257710
open MeasureTheory
theorem main : ∀ {X Y : Type*} [m : MeasurableSpace Y] (f : X → Y), Function.Surjective f →
    letI : MeasurableSpace X := m.comap f
    ∃ e : Measure X ≃ Measure Y, (∀ μ, e μ = μ.map f) ∧
      (∀ ν B, MeasurableSet B → e.symm ν B = ν (f '' B)) := by sorry
end OMA.S_mo_257710
