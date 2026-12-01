import Mathlib

/-!
# What about replacing `{0,1}` in Stone duality with another finite set?
Source: https://mathoverflow.net/questions/84793

The chain of colours has size `n+2`, ranging over all sizes at least two.
Use pointwise joins and meets and name the constant colourings.
-/
namespace OMA.S_mo_84793
universe u v

theorem main : ∀ {n : ℕ} {X : Type u} {Y : Type v}
    (F : (X → Fin (n+2)) → (Y → Fin (n+2))),
    (∃! g : Y → X, ∀ f, F f = f ∘ g) ↔
    (∀ c, F (fun _ => c) = fun _ => c) ∧
    (∀ f h, F (f ⊓ h) = F f ⊓ F h) ∧
    (∀ (I : Type u) (a : I → X → Fin (n+2)), F (⨆ i, a i) = ⨆ i, F (a i)) := by sorry

end OMA.S_mo_84793
