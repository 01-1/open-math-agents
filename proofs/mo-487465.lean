import OMAStatements.S_mo_487465
import Mathlib

/-!
# Real zeros of the binomially weighted product

The coefficient extraction identifies the source polynomial with an elementary
symmetric function. Its half-plane property agrees with the theory of stable
polynomials (Borcea, Brändén, and Liggett, JAMS 22 (2009), 521–567).
We derive the boundary specialization directly from Gauss–Lucas: a derivative
root outside the old root set is a strictly positive barycenter of its roots;
differentiation preserves the centroid. This handles parameters of opposite
sign and vanishing parameters in the same argument.
-/
open Polynomial
open scoped BigOperators

namespace RootLocation


private theorem linear_power_expansion {R : Type*} [CommSemiring R] (u : R) (a : ℕ) :
    (1 + C u * X)^a = ∑ i ∈ Finset.range (a+1),
      C ((a.choose i : R) * u^(a-i)) * X^(a-i) := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp only [one_pow, one_mul, mul_pow, ← C_pow, map_mul, C_eq_natCast]
  ac_rfl

private theorem coeff_linear_power {R : Type*} [CommSemiring R] (x : R) (a i : ℕ) :
    ((1 + C x * X)^a).coeff i = (a.choose i : R) * x^i := by
  have h := comp_C_mul_X_coeff (p := (1+X : R[X])^a) (r := x) (n := i)
  simpa [pow_comp, add_comp, coeff_one_add_X_pow] using h

theorem value_eq_coeff {R : Type*} [CommSemiring R] (a b : ℕ) (x u v : R) :
    OMA.S_mo_487465.value a b x u v =
      (((1 + C x * X)^(a+b) * (1+C u*X)^a * (1+C v*X)^b).coeff (a+b)) := by
  classical
  rw [linear_power_expansion u a, linear_power_expansion v b]
  simp only [Finset.mul_sum, Finset.sum_mul, finsetSum_coeff]
  conv_rhs => rw [Finset.sum_comm]
  rw [OMA.S_mo_487465.value]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hi' : i ≤ a := Finset.mem_range_succ_iff.mp hi
  have hj' : j ≤ b := Finset.mem_range_succ_iff.mp hj
  have aux (P : R[X]) (c d : R) (k l : ℕ) :
      P * (C c * X^k) * (C d * X^l) = C (c*d) * (P*X^(k+l)) := by
    rw [map_mul, pow_add]
    ac_rfl
  have shift (P : R[X]) : (P*X^((a-i)+(b-j))).coeff (a+b) = P.coeff (i+j) := by
    rw [show a+b = (i+j)+((a-i)+(b-j)) by omega, coeff_mul_X_pow]
  rw [aux, coeff_C_mul, shift, coeff_linear_power]
  ac_rfl



private theorem im_roots_sum_nonneg (s : Multiset ℂ) (h : ∀ w ∈ s, 0 ≤ w.im) :
    0 ≤ s.sum.im := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Complex.add_im]
    exact add_nonneg (h _ (by simp)) (ih fun w hw => h w (by simp [hw]))

private theorem im_roots_sum_pos (s : Multiset ℂ) (h : ∀ w ∈ s, 0 ≤ w.im)
    (ex : ∃ w ∈ s, 0 < w.im) : 0 < s.sum.im := by
  obtain ⟨w, hw, hpos⟩ := ex
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hw
  rw [Multiset.sum_cons, Complex.add_im]
  exact add_pos_of_pos_of_nonneg hpos (im_roots_sum_nonneg r fun z hz => h z (by simp [hz]))

private theorem exists_im_pos_of_sum (s : Multiset ℂ) (h : 0 < s.sum.im) :
    ∃ w ∈ s, 0 < w.im := by
  by_contra! hn
  have aux (r : Multiset ℂ) (hr : ∀ z ∈ r, z.im ≤ 0) : r.sum.im ≤ 0 := by
    induction r using Multiset.induction_on with
    | empty => simp
    | cons a r ih =>
      rw [Multiset.sum_cons, Complex.add_im]
      exact add_nonpos (hr _ (by simp)) (ih fun z hz => hr z (by simp [hz]))
  exact (not_lt_of_ge (aux s hn)) h

private theorem deriv_root_im {p : ℂ[X]} (hdeg : 0 < p.natDegree)
    (hupper : ∀ w ∈ p.roots, 0 ≤ w.im) (hex : ∃ w ∈ p.roots, 0 < w.im)
    {z : ℂ} (hz : p.derivative.eval z = 0) (hno : p.eval z ≠ 0) : 0 < z.im := by
  classical
  have hd := natDegree_pos_iff_degree_pos.mp hdeg
  have form := eq_centerMass_of_eval_derivative_eq_zero hd hz
  have him := congrArg Complex.im form
  simp only [Finset.centerMass, Complex.real_smul, Complex.im_ofReal_mul, Complex.im_sum, id_eq] at him
  rw [him]
  apply mul_pos (inv_pos.mpr (sum_derivRootWeight_pos hd z))
  apply Finset.sum_pos'
  · intro w hw
    exact mul_nonneg (derivRootWeight_nonneg _ _ _) (hupper w (Multiset.mem_toFinset.mp hw))
  · obtain ⟨w, hw, hwp⟩ := hex
    refine ⟨w, Multiset.mem_toFinset.mpr hw, mul_pos ?_ hwp⟩
    have hwz : w ≠ z := by
      rintro rfl
      exact hno (isRoot_of_mem_roots hw)
    simp only [derivRootWeight, if_neg hno]
    apply div_pos
    · exact_mod_cast (rootMultiplicity_pos'.mpr ⟨ne_zero_of_mem_roots hw, isRoot_of_mem_roots hw⟩)
    · exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwz.symm))

private theorem derivative_centroid {p : ℂ[X]} (hd : 2 ≤ p.natDegree) :
    p.derivative.roots.sum * (p.natDegree : ℂ) =
      p.roots.sum * ((p.natDegree - 1 : ℕ) : ℂ) := by
  have hpd : 0 < p.natDegree := by omega
  have hd' : 0 < p.derivative.natDegree := by rw [natDegree_derivative]; omega
  have hp : p ≠ 0 := by intro he; simp [he] at hpd
  have hcoeff : p.derivative.nextCoeff = p.nextCoeff * (↑(p.natDegree - 1) : ℂ) := by
    rw [nextCoeff_of_natDegree_pos hd', nextCoeff_of_natDegree_pos hpd, coeff_derivative,
      natDegree_derivative]
    rw [show p.natDegree - 1 - 1 + 1 = p.natDegree - 1 by omega]
    congr 1
    exact_mod_cast (show p.natDegree - 1 - 1 + 1 = p.natDegree - 1 by omega)
  rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff,
    (IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff,
    leadingCoeff_derivative] at hcoeff
  apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hp)
  linear_combination -hcoeff

private theorem coeff_ne_zero {p : ℂ[X]} (k : ℕ) (hd : k ≤ p.natDegree)
    (hupper : ∀ w ∈ p.roots, 0 ≤ w.im) (hex : ∃ w ∈ p.roots, 0 < w.im)
    (hn : p.eval 0 ≠ 0) : p.coeff k ≠ 0 := by
  induction k generalizing p with
  | zero => simpa [coeff_zero_eq_eval_zero] using hn
  | succ k ih =>
    have hp : 0 < p.natDegree := by omega
    have hup (w : ℂ) (hw : w ∈ p.derivative.roots) : 0 ≤ w.im := by
      by_cases hw' : p.eval w = 0
      · exact hupper w ((mem_roots (by intro he; simp [he] at hp)).mpr hw')
      · exact (deriv_root_im hp hupper hex (isRoot_of_mem_roots hw) hw').le
    have hn' : p.derivative.eval 0 ≠ 0 := by
      intro hh
      simpa using deriv_root_im hp hupper hex hh hn
    have hd' : k ≤ p.derivative.natDegree := by rw [natDegree_derivative]; omega
    have hh : p.derivative.coeff k ≠ 0 := by
      by_cases hk : k = 0
      · subst k; simpa [coeff_zero_eq_eval_zero] using hn'
      · apply ih hd' hup _ hn'
        apply exists_im_pos_of_sum
        have hc := congrArg Complex.im (derivative_centroid (p := p) (by omega))
        simp only [← Complex.ofReal_natCast, Complex.im_mul_ofReal] at hc
        have hp' := im_roots_sum_pos p.roots hupper hex
        have hnpos : (0 : ℝ) < ↑(p.natDegree - 1) := by exact_mod_cast (show 0 < p.natDegree - 1 by omega)
        by_contra! hneg
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg (Nat.cast_nonneg (α := ℝ) p.natDegree),
          mul_pos hp' hnpos]
    rw [coeff_derivative] at hh
    exact fun hh' => hh (by simp [hh'])

private noncomputable def lin (v : ℂ) : ℂ[X] := 1 + C v * X
private noncomputable def auxPoly (a b : ℕ) (x u v : ℂ) : ℂ[X] :=
    lin x ^ (a+b) * lin u ^ a * lin v ^ b

private lemma lin_eval (v w : ℂ) : (lin v).eval w = 1 + v*w := by simp [lin]
private lemma lin_ne (v : ℂ) : lin v ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  simp [lin_eval] at this
private lemma lin_degree {v : ℂ} (h : v ≠ 0) : (lin v).natDegree = 1 := by
  rw [lin, add_comm, ← C_1, natDegree_linear h]
private lemma root_lin {v w : ℂ} (h : (lin v).eval w = 0) : w = -v⁻¹ := by
  rw [lin_eval] at h
  have hn : v ≠ 0 := by rintro rfl; simp at h
  apply mul_left_cancel₀ hn
  rw [mul_neg, mul_inv_cancel₀ hn]
  linear_combination h
private lemma lin_upper {v w : ℂ} (hv : 0 ≤ v.im) (h : (lin v).eval w = 0) : 0 ≤ w.im := by
  rw [root_lin h, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_nonneg hv (Complex.normSq_nonneg _)
private lemma aux_coeff_nonzero {a b : ℕ} {x : ℂ} (u v : ℝ) (hx : 0 < x.im) :
    (auxPoly a b x u v).coeff (a+b) ≠ 0 := by
  by_cases hd : a+b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb, auxPoly]
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hp : auxPoly a b x u v ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (lin_ne _)) (pow_ne_zero _ (lin_ne _)))
      (pow_ne_zero _ (lin_ne _))
  apply coeff_ne_zero
  · simp only [auxPoly, natDegree_mul (mul_ne_zero (pow_ne_zero _ (lin_ne _))
        (pow_ne_zero _ (lin_ne _))) (pow_ne_zero _ (lin_ne _)),
        natDegree_mul (pow_ne_zero _ (lin_ne _)) (pow_ne_zero _ (lin_ne _)),
        natDegree_pow, lin_degree hx0, mul_one]
    omega
  · intro w hw
    have he := isRoot_of_mem_roots hw
    simp only [IsRoot, auxPoly, eval_mul, eval_pow, mul_eq_zero] at he
    rcases he with (h|h)|h
    · exact lin_upper hx.le (eq_zero_of_pow_eq_zero h)
    · exact lin_upper (by simp) (eq_zero_of_pow_eq_zero h)
    · exact lin_upper (by simp) (eq_zero_of_pow_eq_zero h)
  · refine ⟨-x⁻¹, (mem_roots hp).mpr ?_, ?_⟩
    · simp [IsRoot, auxPoly, lin_eval, mul_inv_cancel₀ hx0, zero_pow hd]
    · rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_pos hx (Complex.normSq_pos.mpr hx0)
  · simp [auxPoly, lin_eval]
open OMA.S_mo_487465
open scoped ComplexConjugate

private theorem value_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (a b : ℕ) (x u v : R) : f (value a b x u v) = value a b (f x) (f u) (f v) := by
  simp [value, map_sum, map_mul, map_pow]

private theorem value_pos (a b : ℕ) {x u v : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < value a b x u v := by
  unfold value
  apply Finset.sum_pos'
  · intro i hi
    apply Finset.sum_nonneg
    intro j hj
    positivity
  · refine ⟨a, by simp, Finset.sum_pos' (fun j hj => by positivity) ?_⟩
    exact ⟨b, by simp, by simpa using pow_pos hx (a + b)⟩

end RootLocation

open OMA.S_mo_487465 RootLocation
open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_487465.main := by
  intro a b u v z hz
  have nonvanish (w : ℂ) (hw : 0 < w.im) : value a b w (u : ℂ) (v : ℂ) ≠ 0 := by
    rw [value_eq_coeff]
    exact aux_coeff_nonzero u v hw
  have hreal : z.im = 0 := by
    apply le_antisymm
    · exact le_of_not_gt (fun h => nonvanish z h hz)
    · by_contra! h
      have hp := nonvanish (conj z) (by simpa using h)
      apply hp
      have hc := value_map (starRingEnd ℂ) a b z (u : ℂ) (v : ℂ)
      simpa [hz] using hc.symm
  refine ⟨hreal, ?_⟩
  intro hu hv
  by_contra! hpos
  have hc := value_map Complex.ofRealHom a b z.re u v
  have he : (z.re : ℂ) = z := Complex.ext rfl (by simpa using hreal.symm)
  simp only [Complex.ofRealHom_eq_coe, he, hz] at hc
  exact (ne_of_gt (value_pos a b hpos hu hv)) (Complex.ofReal_eq_zero.mp hc)
