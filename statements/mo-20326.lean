import Mathlib
/-! # Lacunar series with an interesting (in-formula) symmetry.
https://mathoverflow.net/questions/20326

The two explicitly indexed expansions, interpreted as ordinary iterated series. -/
namespace OMA.S_mo_20326

def col (q : ℂ) (b m : ℕ) : ℂ := (-1)^(b+2+m) * q^((b+2)^m)
def row (q : ℂ) (m n : ℕ) : ℂ := (-1)^(m+1+(n+1)) * q^((n+1)^(m+1))

theorem main : ∀ q : ℂ, ‖q‖ < 1 → ∃ X : ℂ,
    (∀ b, Summable (col q b)) ∧ (∀ m, Summable (row q m)) ∧
    HasSum (fun b => ∑' m, col q b m) X ∧ HasSum (fun m => ∑' n, row q m n) X := by sorry
end OMA.S_mo_20326
