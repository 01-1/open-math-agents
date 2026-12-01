import Mathlib
/-! # First fundamental form in ray-centred coordinates
https://mathoverflow.net/questions/288391
-/
namespace OMA.S_mo_288391
/-- `X,Z` are the Cartesian coordinates of an arclength ray, `P,Q` its tangent. The two acceleration equations are the isotropic ray equation `V T' = (∇V · T) T - ∇V`. The test path in ray coordinates has rates `ds,dn`. -/
theorem main : ∀ (X Z P Q : ℝ → ℝ) (V : ℝ × ℝ → ℝ) (D : (ℝ × ℝ) →L[ℝ] ℝ) (s n a b : ℝ),
  HasDerivAt X (P s) s → HasDerivAt Z (Q s) s → P s ^ 2 + Q s ^ 2 = 1 →
  HasDerivAt P a s → HasDerivAt Q b s → HasFDerivAt V D (X s,Z s) →
  let v := V (X s,Z s); let gx := D (1,0); let gz := D (0,1); let vn := D (-Q s,P s);
  0 < v → v*a = (gx*P s+gz*Q s)*P s-gx → v*b = (gx*P s+gz*Q s)*Q s-gz →
  ∀ (S N : ℝ → ℝ) (t ds dn : ℝ), S t = s → N t = n → HasDerivAt S ds t → HasDerivAt N dn t →
  (deriv (fun u => X (S u) - N u * Q (S u)) t)^2 + (deriv (fun u => Z (S u) + N u * P (S u)) t)^2 = (1+n/v*vn)^2 * ds^2 + dn^2 := by sorry
end OMA.S_mo_288391
