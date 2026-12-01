import OMAStatements.S_mo_288391
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_288391.main := by
  intro X Z P Q V D s n a b hX hZ hU hP hQ hV
  dsimp only
  intro hv ha hb S N t ds dn hs hn hS hN
  subst s
  subst n
  change deriv (X ∘ S - N * (Q ∘ S)) t ^ 2 + deriv (Z ∘ S + N * (P ∘ S)) t ^ 2 = _
  rw [((hX.comp t hS).sub (hN.mul (hQ.comp t hS))).deriv, ((hZ.comp t hS).add (hN.mul (hP.comp t hS))).deriv]
  simp only [Function.comp_apply]
  generalize hp : P (S t) = p at *
  generalize hq : Q (S t) = q at *
  generalize hv' : V (X (S t), Z (S t)) = v at *
  let w := D (-q,p)
  have e : (-q,p) = (-q) • ((1,0) : ℝ × ℝ) + p • ((0,1) : ℝ × ℝ) := by ext <;> simp
  have he : w = -q * D (1,0) + p * D (0,1) := by
    unfold w
    rw [e, map_add, map_smul, map_smul]
    rfl
  have ea : a = q*w/v := by
    apply (eq_div_iff hv.ne').2
    rw [he]
    linear_combination ha + D (1,0) * hU
  have eb : b = -p*w/v := by
    apply (eq_div_iff hv.ne').2
    rw [he]
    linear_combination hb + D (0,1) * hU
  rw [ea,eb]
  change _ = (1+N t/v*w)^2*ds^2+dn^2
  linear_combination ((1+N t/v*w)^2*ds^2+dn^2)*hU
