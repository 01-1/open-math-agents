import Mathlib
/-! # A contractible space which is not a H-space
Source: https://mathoverflow.net/questions/277239 -/
namespace OMA.S_mo_277239
theorem main : ∃ (X : Type) (t : TopologicalSpace X), ContractibleSpace X ∧ ¬ ∃ (e : X) (m : X × X → X), Continuous m ∧ ∀ x, m (e,x) = x ∧ m (x,e) = x := by sorry
end OMA.S_mo_277239
