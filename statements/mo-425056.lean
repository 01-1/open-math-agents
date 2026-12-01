import Mathlib
/-! # Question on globally convergent formulas for the Riemann zeta function
https://mathoverflow.net/questions/425056

Finite truncation identity moving the complex power outside the inner sum in (2).
The coefficient sum can start at zero because `n.choose k` vanishes when `n < k`.
-/
namespace OMA.S_mo_425056
open Finset

theorem main : ∀ (K : ℕ) (s : ℂ), s ≠ 1 →
    1 / (s - 1) * (∑ n ∈ range (K + 2), (1 / (n + 1 : ℂ)) *
      ∑ k ∈ range (n + 1), (n.choose k : ℂ) * ((-1 : ℂ)^k / (k + 1 : ℂ)^(s - 1))) =
    1 / (s - 1) * (∑ k ∈ range (K + 2), ((-1 : ℂ)^k / (k + 1 : ℂ)^(s - 1)) *
      ∑ n ∈ range (K + 2), (n.choose k : ℂ) / (n + 1 : ℂ)) := by sorry
end OMA.S_mo_425056
