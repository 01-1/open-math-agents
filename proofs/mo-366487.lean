import OMAStatements.S_mo_366487
import Mathlib

/-!
Disproof of `OMA.S_mo_366487.main` (inequality (1) with the absolute multiplicative Weil height).

Idea (a Mignotte-type polynomial with two very close roots):
1. Let `P = X^3 - 20000 X^2 + 400 X - 2 = X^3 - 2 (100 X - 1)^2`, a monic integer cubic.
   `P` has no rational root (a rational root of a monic integer polynomial is an integer
   dividing 2, and `±1, ±2` are not roots), so `P` is irreducible over `ℚ` (degree 3).
2. `P(1/100) = 10^(-6) > 0` while `P(0.00999) < 0` and `P(0.01001) < 0`, so by the
   intermediate value theorem `P` has real roots `r₁ ∈ (0.00999, 0.01)` and
   `r₂ ∈ (0.01, 0.01001)`. They are distinct conjugate algebraic integers of degree 3
   (minimal polynomial `P`), and `|r₁ - r₂| < 2 * 10^(-5)`.
3. Every complex root `z` of `P` has `|z| ≥ m := 0.00999`: otherwise
   `|z|^3 = 2 |100 z - 1|^2 > 2 * (0.001)^2`, contradicting `|z|^3 < m^3`.
4. Height bound in `K = ℚ(r₁)` for the generator `x`: `x` is an algebraic integer, so every
   finite place gives `max (|x|_v, 1) = 1`. Every infinite place is `|φ x|` for an embedding
   `φ`, and `φ x` is a root of `P`, so `|x|_v ≥ m` and `max (|x|_v, 1) ≤ |x|_v / m`. Hence
   `mulHeight₁ x ≤ ∏_v (|x|_v / m)^(mult v) = |N(x)| / m^3 = 2 / m^3 < 127^3`
   (product formula for the norm, `∑ mult = [K : ℚ] = 3`, and `N(x) = 2` from the constant
   coefficient of `P`). So the absolute height is `H = (mulHeight₁ x)^(1/3) ≤ 127`.
5. Then `H^(-(3-1)) ≥ 127^(-2) = 1/16129 > 2 * 10^(-5) > |r₁ - r₂|`, contradicting (1)
   for the pair `(r₁, r₂)`.
-/

open Polynomial

namespace OMA.P366487


noncomputable def P : ℤ[X] := X ^ 3 - C 20000 * X ^ 2 + C 400 * X - C 2

lemma P_monic : P.Monic := by
  unfold P; monicity!

lemma P_natDegree : P.natDegree = 3 := by
  unfold P; compute_degree!

lemma aeval_P {A : Type*} [CommRing A] (z : A) :
    aeval z P = z ^ 3 - 20000 * z ^ 2 + 400 * z - 2 := by
  simp [P, map_ofNat]

lemma ivt1 : ∃ r : ℝ, (0.00999 : ℝ) < r ∧ r < 0.01 ∧ r ^ 3 - 20000 * r ^ 2 + 400 * r - 2 = 0 := by
  have hc : ContinuousOn (fun r : ℝ => r ^ 3 - 20000 * r ^ 2 + 400 * r - 2) (Set.Icc 0.00999 0.01) :=
    by fun_prop
  have := intermediate_value_Ioo (by norm_num) hc
  have h0 : (0:ℝ) ∈ Set.Ioo ((fun r : ℝ => r ^ 3 - 20000 * r ^ 2 + 400 * r - 2) 0.00999)
      ((fun r : ℝ => r ^ 3 - 20000 * r ^ 2 + 400 * r - 2) 0.01) := by
    simp only [Set.mem_Ioo]; norm_num
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ := this h0
  exact ⟨r, h1, h2, h3⟩

lemma ivt2 : ∃ r : ℝ, (0.01 : ℝ) < r ∧ r < 0.01001 ∧ r ^ 3 - 20000 * r ^ 2 + 400 * r - 2 = 0 := by
  have hc : ContinuousOn (fun r : ℝ => r ^ 3 - 20000 * r ^ 2 + 400 * r - 2) (Set.Icc 0.01 0.01001) :=
    by fun_prop
  have := intermediate_value_Ioo' (by norm_num) hc
  have h0 : (0:ℝ) ∈ Set.Ioo ((fun r : ℝ => r ^ 3 - 20000 * r ^ 2 + 400 * r - 2) 0.01001)
      ((fun r : ℝ => r ^ 3 - 20000 * r ^ 2 + 400 * r - 2) 0.01) := by
    simp only [Set.mem_Ioo]; norm_num
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ := this h0
  exact ⟨r, h1, h2, h3⟩

lemma root_lower (z : ℂ) (hz : z ^ 3 - 20000 * z ^ 2 + 400 * z - 2 = 0) :
    (0.00999 : ℝ) ≤ ‖z‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have e : z ^ 3 = 2 * (100 * z - 1) ^ 2 := by linear_combination hz
  have e2 : ‖z‖ ^ 3 = 2 * ‖100 * z - 1‖ ^ 2 := by
    rw [← norm_pow, e, norm_mul, norm_pow]; norm_num
  have h3 : 1 - 100 * ‖z‖ ≤ ‖100 * z - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) (100 * z)
    rw [norm_one, norm_mul] at this
    have h100 : ‖(100:ℂ)‖ = 100 := by norm_num
    rw [h100, norm_sub_rev] at this
    linarith
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  have ha : (0.001:ℝ) < ‖100 * z - 1‖ := by linarith
  have hb : (0.001:ℝ) ^ 2 < ‖100 * z - 1‖ ^ 2 := by
    exact pow_lt_pow_left₀ ha (by norm_num) (by norm_num)
  have hc : ‖z‖ ^ 3 < (0.00999:ℝ) ^ 3 := pow_lt_pow_left₀ hlt hn (by norm_num)
  nlinarith

lemma P_irr : Irreducible (P.map (Int.castRingHom ℚ)) := by
  have hm : (P.map (Int.castRingHom ℚ)).natDegree = 3 := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), P_natDegree]
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun q hq => ?_
  rw [mem_roots (P_monic.map _).ne_zero, IsRoot, eval_map] at hq
  have hq' : aeval q P = 0 := by rw [aeval_def, algebraMap_int_eq]; exact hq
  obtain ⟨n, hn⟩ := isInteger_of_is_root_of_monic P_monic hq'
  rw [← hn, aeval_algebraMap_apply, aeval_P] at hq'
  have hz : n ^ 3 - 20000 * n ^ 2 + 400 * n - 2 = 0 := by
    have : ((n ^ 3 - 20000 * n ^ 2 + 400 * n - 2 : ℤ) : ℚ) = 0 := by
      push_cast; simpa using hq'
    exact_mod_cast this
  have hd : n ∣ 2 := ⟨n ^ 2 - 20000 * n + 400, by linear_combination -hz⟩
  have h2 : n.natAbs ≤ 2 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  have : -2 ≤ n ∧ n ≤ 2 := by omega
  obtain ⟨h3, h4⟩ := this
  interval_cases n <;> norm_num at hz


open NumberField in
lemma mulHeight_le {K : Type*} [Field K] [NumberField K] (x : K) (hx : IsIntegral ℤ x) (m : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1) (h : ∀ φ : K →+* ℂ, m ≤ ‖φ x‖) :
    Height.mulHeight₁ x ≤ |Algebra.norm ℚ x| / m ^ Module.finrank ℚ K := by
  rw [NumberField.mulHeight₁_eq]
  have hfin : ∏ᶠ v : FinitePlace K, max (v x) 1 = 1 := by
    have : ∀ v : FinitePlace K, max (v x) 1 = 1 := by
      intro v
      apply max_eq_right
      have := FinitePlace.norm_le_one K v.maximalIdeal (⟨x, hx⟩ : 𝓞 K)
      rw [FinitePlace.norm_embedding_eq] at this
      exact this
    simp [this]
  rw [hfin, mul_one, ← InfinitePlace.prod_eq_abs_norm, ← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
  apply Finset.prod_le_prod
  · intro v _; positivity
  · intro v _
    rw [← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hv : m ≤ v x := by
      rw [← InfinitePlace.norm_embedding_eq]; exact h _
    rcases le_total (v x) 1 with h1 | h1
    · rw [max_eq_right h1, le_div_iff₀ hm]; linarith
    · rw [max_eq_left h1, le_div_iff₀ hm]
      nlinarith


lemma aeval_map_P {A : Type*} [Field A] [Algebra ℚ A] (z : A) :
    aeval z (P.map (Int.castRingHom ℚ)) = aeval z P := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

lemma minpoly_eq (r : ℝ) (hr : r ^ 3 - 20000 * r ^ 2 + 400 * r - 2 = 0) :
    minpoly ℚ (r : ℂ) = P.map (Int.castRingHom ℚ) := by
  refine (minpoly.eq_of_irreducible_of_monic P_irr ?_ (P_monic.map _)).symm
  rw [aeval_map_P, aeval_P]; exact_mod_cast hr

open NumberField IntermediateField in
lemma height_le (r : ℝ) (hr : r ^ 3 - 20000 * r ^ 2 + 400 * r - 2 = 0) :
    absMulHeight₁ (r : ℂ) ≤ 127 := by
  have hmin := minpoly_eq r hr
  have hQ : IsIntegral ℚ (r : ℂ) := by
    refine ⟨P.map (Int.castRingHom ℚ), P_monic.map _, ?_⟩
    rw [← aeval_def, aeval_map_P, aeval_P]; exact_mod_cast hr
  have hdeg : (minpoly ℚ (r : ℂ)).natDegree = 3 := by
    rw [hmin, natDegree_map_eq_of_injective (RingHom.injective_int _), P_natDegree]
  unfold absMulHeight₁
  rw [dif_pos hQ]
  have : FiniteDimensional ℚ ℚ⟮(r : ℂ)⟯ := adjoin.finiteDimensional hQ
  have : NumberField ℚ⟮(r : ℂ)⟯ := {}
  set x := AdjoinSimple.gen ℚ (r : ℂ) with hxdef
  have hfr : Module.finrank ℚ ℚ⟮(r : ℂ)⟯ = 3 := by rw [adjoin.finrank hQ, hdeg]
  have hxroot : x ^ 3 - 20000 * x ^ 2 + 400 * x - 2 = 0 := by
    have := aeval_gen_minpoly ℚ (r : ℂ)
    rw [hmin, aeval_map_P, aeval_P] at this
    exact this
  have hxint : IsIntegral ℤ x := ⟨P, P_monic, by rw [← aeval_def, aeval_P]; exact hxroot⟩
  have hnorm : Algebra.norm ℚ x = 2 := by
    have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hQ)
    rw [adjoin.powerBasis_gen, adjoin.powerBasis_dim, ← hxdef, minpoly_gen, hdeg, hmin,
      coeff_map] at this
    have hc : (-1 : ℚ) ^ 3 * (Int.castRingHom ℚ) (P.coeff 0) = 2 := by simp [P]; norm_num
    exact (this.trans hc)
  have hemb : ∀ φ : ℚ⟮(r : ℂ)⟯ →+* ℂ, (0.00999 : ℝ) ≤ ‖φ x‖ := by
    intro φ
    apply root_lower
    have := congrArg φ hxroot
    have h20 : φ 20000 = 20000 := map_ofNat φ 20000
    have h400 : φ 400 = 400 := map_ofNat φ 400
    have h2 : φ 2 = 2 := map_ofNat φ 2
    simpa [h20, h400, h2] using this
  have hM := mulHeight_le x hxint 0.00999 (by norm_num) (by norm_num) hemb
  rw [hnorm, hfr] at hM
  have hM2 : Height.mulHeight₁ x ≤ (127 : ℝ) ^ 3 := by
    refine hM.trans ?_
    norm_num
  rw [hfr]
  calc Height.mulHeight₁ x ^ ((3 : ℕ) : ℝ)⁻¹ ≤ ((127 : ℝ) ^ 3) ^ ((3 : ℕ) : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Height.mulHeight₁_nonneg x) hM2 (by positivity)
    _ = 127 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)


open IntermediateField in
theorem disproof_aux : ¬ (∀ α₁ α₂ : ℂ, IsIntegral ℤ α₁ → aeval α₂ (minpoly ℚ α₁) = 0 → α₁ ≠ α₂ →
    NumberField.absMulHeight₁ α₁ ^ (-(((minpoly ℚ α₁).natDegree : ℝ) - 1)) ≤ ‖α₁ - α₂‖) := by
  intro h
  obtain ⟨r₁, h11, h12, h13⟩ := ivt1
  obtain ⟨r₂, h21, h22, h23⟩ := ivt2
  have hint : IsIntegral ℤ (r₁ : ℂ) :=
    ⟨P, P_monic, by rw [← aeval_def, aeval_P]; exact_mod_cast h13⟩
  have hmin := minpoly_eq r₁ h13
  have hroot : aeval (r₂ : ℂ) (minpoly ℚ (r₁ : ℂ)) = 0 := by
    rw [hmin, aeval_map_P, aeval_P]; exact_mod_cast h23
  have hne : (r₁ : ℂ) ≠ (r₂ : ℂ) := by
    intro e; have := Complex.ofReal_injective e; linarith
  have hdeg : ((minpoly ℚ (r₁ : ℂ)).natDegree : ℝ) = 3 := by
    rw [hmin, natDegree_map_eq_of_injective (RingHom.injective_int _), P_natDegree]; norm_num
  have key := h _ _ hint hroot hne
  rw [hdeg] at key
  have hH := height_le r₁ h13
  have hH1 : 1 ≤ NumberField.absMulHeight₁ (r₁ : ℂ) := by
    unfold NumberField.absMulHeight₁
    split_ifs with hQ
    · have : FiniteDimensional ℚ ℚ⟮(r₁ : ℂ)⟯ := IntermediateField.adjoin.finiteDimensional hQ
      have : NumberField ℚ⟮(r₁ : ℂ)⟯ := {}
      exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
    · exact le_rfl
  have hlow : (127 : ℝ) ^ (-((3 : ℝ) - 1)) ≤ NumberField.absMulHeight₁ (r₁ : ℂ) ^ (-((3 : ℝ) - 1)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hH (by norm_num)
  have hdist : ‖(r₁ : ℂ) - (r₂ : ℂ)‖ < 0.00002 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have h127 : (127 : ℝ) ^ (-((3 : ℝ) - 1)) = 1 / 16129 := by
    rw [show (-((3 : ℝ) - 1)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  rw [h127] at hlow
  have := hlow.trans (key.trans hdist.le)
  norm_num at this


end OMA.P366487

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366487.main) := by
  intro h
  exact OMA.P366487.disproof_aux h
