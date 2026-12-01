import Mathlib
/-! # An ultrafilter on ω₁ with a nice Fubini product with an ultrafilter on ω
https://mathoverflow.net/questions/432960 -/
namespace OMA.S_mo_432960
abbrev I := (Ordinal.omega.{0} 1).ToType
theorem main : ∀ (U : Ultrafilter ℕ) (f : I → ℕ → ℝ),
  (∀ a b, a < b → {n | f a n < f b n} ∈ U) → ∃ F : Ultrafilter I,
  {a | {n | {b | f a n < f b n} ∈ F} ∈ U} ∈ F := by sorry
end OMA.S_mo_432960
