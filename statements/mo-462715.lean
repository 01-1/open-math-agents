import Mathlib

/-! # Splitting of an elementary abelian extension in cohomological terms
Source: https://mathoverflow.net/questions/462715

For any normalized section `s`, the factor set `γ` is an inhomogeneous coboundary (trivial coefficient action).
-/
namespace OMA.S_mo_462715

theorem main : ∀ (p n : ℕ) [Fact p.Prime], Odd p →
    ∀ (E : Type*) [AddCommGroup E], (∀ e : E, p • e = 0) →
    ∀ (i : ZMod p →+ E) (q : E →+ (Fin n → ZMod p)),
    Function.Injective i → i.range = q.ker →
    ∀ (s : (Fin n → ZMod p) → E), (∀ x, q (s x) = x) → s 0 = 0 →
    ∀ (γ : (Fin n → ZMod p) → (Fin n → ZMod p) → ZMod p),
    (∀ x y, i (γ x y) = s x + s y - s (x + y)) →
    ∃ b : (Fin n → ZMod p) → ZMod p, b 0 = 0 ∧ ∀ x y, γ x y = b x + b y - b (x + y) := by sorry

end OMA.S_mo_462715
