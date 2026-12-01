import Mathlib

/-!
# Discs on diameters of a planar point set: f(6), f(7), f(8)

Source: https://mathoverflow.net/questions/195070
Credit: @t1c1

For n distinct points let N be the largest number of them on or inside a disc whose diameter
joins two of the points, and f(n) the least N over all n-point sets. The question asks for f(n)
or better bounds than ceil(n/3)+1 <= f(n) <= ceil(2n/3), and says f(6), f(7) are unknown.
`main` states f(6) <= 3, f(7) <= 4, f(8) <= 4, which meet that lower bound, so they are exact.
Points are pairs in `ℝ × ℝ`; n distinct points are an injective map `Fin n → ℝ × ℝ`.
-/

namespace OMA.S_mo_195070

/-- `x` lies on or inside the disc with diameter `pq`: its Euclidean distance to the midpoint of
`p` and `q` is at most half the distance from `p` to `q` (points of the plane are pairs in
`ℝ × ℝ`, distances written out by the Euclidean formula, compared after squaring). -/
def InDiamDisc (p q x : ℝ × ℝ) : Prop :=
  (x.1 - (p.1 + q.1) / 2) ^ 2 + (x.2 - (p.2 + q.2) / 2) ^ 2 ≤
    ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) / 4

open Classical in
/-- `Achieves n k`: some `n` distinct points `P 0, ..., P (n-1)` of the plane have, for every
pair of them, at most `k` of the points on or inside the disc with that pair as diameter.
So `Achieves n k` says `f(n) ≤ k`. -/
def Achieves (n k : ℕ) : Prop :=
  ∃ P : Fin n → ℝ × ℝ, Function.Injective P ∧
    ∀ i j, i ≠ j → (Finset.univ.filter (fun l => InDiamDisc (P i) (P j) (P l))).card ≤ k

theorem main : Achieves 6 3 ∧ Achieves 7 4 ∧ Achieves 8 4 := by
  sorry

end OMA.S_mo_195070

