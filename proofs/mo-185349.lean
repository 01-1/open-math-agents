import OMAStatements.S_mo_185349
import Mathlib
open OMA.S_mo_185349 MvPolynomial
noncomputable section
private def f : P := (X 0 ^ 2 - C 2 * X 1 ^ 2)^2 + C 5 * X 2 * X 0 ^ 3 + C 2 * X 2 ^ 4
private lemma hom : f.IsHomogeneous 4 := by
  have x := isHomogeneous_X ℚ (0 : Fin 3)
  have y := isHomogeneous_X ℚ (1 : Fin 3)
  have z := isHomogeneous_X ℚ (2 : Fin 3)
  exact ((((x.pow 2).sub ((isHomogeneous_C _ 2).mul (y.pow 2))).pow 2).add (((isHomogeneous_C _ 5).mul z).mul (x.pow 3))).add ((isHomogeneous_C _ 2).mul (z.pow 4))
private lemma sm : smooth f := by
  intro v h
  have a := h 0
  have b := h 1
  have c := h 2
  norm_num [f, pderiv_X, Pi.single_apply, Fin.reduceFinMk] at a b c
  clear h
  funext i
  change v i = 0
  by_contra hn
  have hi := mul_inv_cancel₀ hn
  fin_cases i <;> grind
private lemma intzero (x y z : ℤ) (h : (x^2-2*y^2)^2+5*z*x^3+2*z^4=0) : x=0 ∧ y=0 ∧ z=0 := by
  generalize hk : x.natAbs+y.natAbs+z.natAbs = k
  induction k using Nat.strong_induction_on generalizing x y z with
  | h k ih =>
    have mod5 : ∀ a b c : ZMod 5, (a^2-2*b^2)^2+5*c*a^3+2*c^4=0 → a=0 ∧ b=0 ∧ c=0 := by decide
    have hh := congrArg (fun k : ℤ => (k : ZMod 5)) h
    push_cast at hh
    obtain ⟨h1,h2,h3⟩ := mod5 _ _ _ hh
    obtain ⟨u, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp h1
    obtain ⟨v, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 5).mp h2
    obtain ⟨w, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 5).mp h3
    norm_num at h ⊢
    by_contra hall
    have he : (u^2-2*v^2)^2+5*w*u^3+2*w^4=0 := by linarith only [h]
    apply hall (ih _ _ u v w he rfl)
    norm_num [Int.natAbs_mul] at hk
    have hp : u.natAbs + v.natAbs + w.natAbs ≠ 0 := by simpa using hall
    omega
private lemma ratzero (a b c : ℚ) (h : (a^2-2*b^2)^2+5*c*a^3+2*c^4=0) : a=0 ∧ b=0 ∧ c=0 := by
  let D : ℚ := a.den*b.den*c.den
  have hd : D ≠ 0 := by dsimp [D]; positivity
  let x : ℤ := a.num*b.den*c.den
  let y : ℤ := b.num*a.den*c.den
  let z : ℤ := c.num*a.den*b.den
  have hx : (x : ℚ) = a*D := by simp [x,D, ← Rat.mul_den_eq_num]; ring
  have hy : (y : ℚ) = b*D := by simp [y,D, ← Rat.mul_den_eq_num]; ring
  have hz : (z : ℚ) = c*D := by simp [z,D, ← Rat.mul_den_eq_num]; ring
  have he : ((x:ℚ)^2-2*(y:ℚ)^2)^2+5*(z:ℚ)*(x:ℚ)^3+2*(z:ℚ)^4=0 := by rw [hx,hy,hz]; linear_combination D^4*h
  have hi : (x^2-2*y^2)^2+5*z*x^3+2*z^4=0 := by exact_mod_cast he
  obtain ⟨h1,h2,h3⟩ := intzero _ _ _ hi
  simp [h1,h2,h3,hd,eq_comm (a := (0:ℚ))] at hx hy hz
  exact ⟨hx,hy,hz⟩
private lemma pell (n : ℕ) : ∃ x y : ℕ, n ≤ x ∧ (x:ℤ)^2-2*(y:ℤ)^2=1 := by
  induction n with
  | zero => exact ⟨1,0,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨x,y,hx,h⟩ := ih
    refine ⟨3*x+4*y,2*x+3*y,?_,?_⟩
    · have : x ≠ 0 := by rintro rfl; norm_num at h; nlinarith [sq_nonneg (y:ℤ)]
      omega
    · push_cast; linarith only [h]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185349.main) := by
  intro h
  have noRat : ∀ v : Fin 3 → ℚ, eval v f = 0 → v = 0 := by
    intro v hv
    simp [f] at hv
    obtain ⟨h1,h2,h3⟩ := ratzero _ _ _ hv
    funext i; fin_cases i <;> assumption
  obtain ⟨b,hb,hbound⟩ := h 4 f (by decide) hom sm noRat
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hb 2)
  obtain ⟨x,y,hx,he⟩ := pell n
  let v : Fin 3 → ℤ := ![(x:ℤ),(y:ℤ),0]
  have hh : n ≤ height v := hx.trans (by simp [v,height])
  have hq : (x:ℚ)^2-2*(y:ℚ)^2=1 := by exact_mod_cast he
  have hl := (hn _ hh).trans (hbound v)
  have hz : ![(x:ℤ),(y:ℤ),0] (2 : Fin 3) = 0 := rfl
  norm_num [v,f,hq,hz] at hl
