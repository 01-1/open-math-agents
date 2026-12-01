import OMAStatements.S_mo_443520

open scoped BigOperators InnerProductSpace
open Complex OMA.S_mo_443520

namespace OMA.P_mo_443520

private noncomputable def rad : ℝ := 1 / 1000

private lemma rad_pos : 0 < rad := by norm_num [rad]

private noncomputable def phase (j : Fin 4) : ℂ := Complex.I ^ (j : ℕ)

private def sgn (j : Fin 4) : ℝ := (-1 : ℝ) ^ (j : ℕ)

private lemma norm_phase (j : Fin 4) : ‖phase j‖ = 1 := by
  simp [phase]

private lemma phase_sq (j : Fin 4) : phase j ^ 2 = (sgn j : ℂ) := by
  fin_cases j <;> simp [phase, sgn] <;> norm_num

private lemma conj_phase_sq (j : Fin 4) : starRingEnd ℂ (phase j) ^ 2 = (sgn j : ℂ) := by
  fin_cases j <;> simp [phase, sgn] <;> norm_num

private lemma sgn_sq (j : Fin 4) : sgn j * sgn j = 1 := by
  fin_cases j <;> norm_num [sgn]

private lemma abs_sgn (j : Fin 4) : |sgn j| = 1 := by
  fin_cases j <;> norm_num [sgn]

private lemma sum_sgn_zero : ∑ j : Fin 4, sgn j = 0 := by
  simp [Fin.sum_univ_four, sgn]
  norm_num

private lemma poly_filter (A B : ℂ) :
    ∑ j : Fin 4, ∑ k : Fin 4,
      ((sgn j * sgn k : ℝ) : ℂ) *
        (1 + (starRingEnd ℂ (phase j) * A + starRingEnd ℂ (phase k) * B) +
          (starRingEnd ℂ (phase j) * A + starRingEnd ℂ (phase k) * B) ^ 2 +
          (starRingEnd ℂ (phase j) * A + starRingEnd ℂ (phase k) * B) ^ 3 +
          (starRingEnd ℂ (phase j) * A + starRingEnd ℂ (phase k) * B) ^ 4) =
    96 * A ^ 2 * B ^ 2 := by
  simp only [Fin.sum_univ_four, sgn, phase, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, pow_zero, pow_one, pow_two,
    show Complex.I ^ 3 = -Complex.I by rw [pow_succ, pow_two]; simp,
    map_one, map_neg, Complex.conj_I, neg_neg]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma geom_expansion {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    (1 - ζ)⁻¹ = 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 * (1 - ζ)⁻¹ := by
  have hne : (1 : ℂ) - ζ ≠ 0 := by
    intro h
    have h1 : ζ = 1 := sub_eq_zero.mp h |>.symm
    rw [h1, norm_one] at hζ
    exact lt_irrefl 1 hζ
  field_simp [hne]
  ring

private lemma geom_remainder_bound {ζ : ℂ} {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M < 1)
    (hζ : ‖ζ‖ ≤ M) :
    ‖ζ ^ 5 * (1 - ζ)⁻¹‖ ≤ M ^ 5 / (1 - M) := by
  have h1 : 1 - M ≤ ‖(1 : ℂ) - ζ‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖ζ‖ ≤ ‖(1 : ℂ) - ζ‖ := norm_sub_norm_le 1 ζ
    rw [norm_one] at htri
    linarith
  have hpos1 : 0 < 1 - M := by linarith
  have hpos2 : 0 < ‖(1 : ℂ) - ζ‖ := lt_of_lt_of_le hpos1 h1
  rw [norm_mul, norm_pow, norm_inv]
  calc ‖ζ‖ ^ 5 * ‖(1 : ℂ) - ζ‖⁻¹
      = ‖ζ‖ ^ 5 / ‖(1 : ℂ) - ζ‖ := div_eq_mul_inv _ _ |>.symm
    _ ≤ M ^ 5 / (1 - M) := by
        apply div_le_div₀ (pow_nonneg hM0 5) (pow_le_pow_left₀ (norm_nonneg _) hζ 5) hpos1 h1

private noncomputable def sampleVec {d : ℕ} (hd : 2 ≤ d) (j k : Fin 4) : Space d :=
  (WithLp.equiv 2 (Fin d → ℂ)).symm fun i =>
    if i = ⟨0, by omega⟩ then (rad : ℂ) * phase j
    else if i = ⟨1, by omega⟩ then (rad : ℂ) * phase k
    else 0

private lemma sampleVec_apply_zero {d : ℕ} (hd : 2 ≤ d) (j k : Fin 4) :
    sampleVec hd j k ⟨0, by omega⟩ = (rad : ℂ) * phase j := by
  simp [sampleVec]

private lemma sampleVec_apply_one {d : ℕ} (hd : 2 ≤ d) (j k : Fin 4) :
    sampleVec hd j k ⟨1, by omega⟩ = (rad : ℂ) * phase k := by
  have hne : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  simp [sampleVec, hne]

private lemma sampleVec_apply_other {d : ℕ} (hd : 2 ≤ d) (j k : Fin 4) (i : Fin d)
    (h0 : i ≠ ⟨0, by omega⟩) (h1 : i ≠ ⟨1, by omega⟩) :
    sampleVec hd j k i = 0 := by
  simp [sampleVec, h0, h1]

private lemma norm_sampleVec_lt_one {d : ℕ} (hd : 2 ≤ d) (j k : Fin 4) :
    ‖sampleVec hd j k‖ < 1 := by
  have hsq : ‖sampleVec hd j k‖ ^ 2 < 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have i0_ne_i1 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hsum : ∑ i : Fin d, ‖sampleVec hd j k i‖ ^ 2 =
        ‖sampleVec hd j k ⟨0, by omega⟩‖ ^ 2 + ‖sampleVec hd j k ⟨1, by omega⟩‖ ^ 2 := by
      rw [← Finset.sum_subset (s₁ := {⟨0, by omega⟩, ⟨1, by omega⟩}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair i0_ne_i1]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [sampleVec_apply_other hd j k i hi.1 hi.2]
        simp
    rw [hsum, sampleVec_apply_zero, sampleVec_apply_one]
    simp [norm_phase, rad]
    norm_num
  nlinarith [norm_nonneg (sampleVec hd j k)]

private noncomputable def sampleBall {d : ℕ} (hd : 2 ≤ d) (j k : Fin 4) : Ball d :=
  ⟨sampleVec hd j k, norm_sampleVec_lt_one hd j k⟩

private noncomputable def zeroBall (d : ℕ) : Ball d :=
  ⟨0, by simp⟩

private lemma inner_sampleVec {d : ℕ} (hd : 2 ≤ d) (j k : Fin 4) (z : Space d) :
    inner ℂ (sampleVec hd j k) z =
      starRingEnd ℂ (phase j) * ((rad : ℂ) * z ⟨0, by omega⟩) +
      starRingEnd ℂ (phase k) * ((rad : ℂ) * z ⟨1, by omega⟩) := by
  rw [PiLp.inner_apply]
  have i0_ne_i1 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  rw [← Finset.sum_subset (s₁ := {⟨0, by omega⟩, ⟨1, by omega⟩}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair i0_ne_i1, sampleVec_apply_zero, sampleVec_apply_one]
    simp [map_mul, Complex.conj_ofReal]
    ring
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [sampleVec_apply_other hd j k i hi.1 hi.2]
    simp

private lemma harmonicKernel_zero {d : ℕ} (z : Ball d) :
    harmonicKernel z (zeroBall d) = 1 := by
  simp [harmonicKernel, zeroBall]
  norm_num

private lemma signed_kernel_approx {d : ℕ} (hd : 2 ≤ d) (z : Ball d) {M : ℝ}
    (hM0 : 0 ≤ M) (hM1 : M < 1)
    (hbound : ∀ j k : Fin 4, ‖inner ℂ (sampleVec hd j k) z.1‖ ≤ M) :
    |(∑ j : Fin 4, ∑ k : Fin 4, (sgn j * sgn k) * harmonicKernel z (sampleBall hd j k)) -
      192 * rad ^ 4 * (z.1 ⟨0, by omega⟩ ^ 2 * z.1 ⟨1, by omega⟩ ^ 2).re| ≤
      32 * (M ^ 5 / (1 - M)) := by
  set A : ℂ := (rad : ℂ) * z.1 ⟨0, by omega⟩
  set B : ℂ := (rad : ℂ) * z.1 ⟨1, by omega⟩
  have hpoly_re :
      ∑ j : Fin 4, ∑ k : Fin 4, (sgn j * sgn k) *
        (2 * (1 + inner ℂ (sampleVec hd j k) z.1 +
          inner ℂ (sampleVec hd j k) z.1 ^ 2 +
          inner ℂ (sampleVec hd j k) z.1 ^ 3 +
          inner ℂ (sampleVec hd j k) z.1 ^ 4).re - 1) =
      192 * rad ^ 4 * (z.1 ⟨0, by omega⟩ ^ 2 * z.1 ⟨1, by omega⟩ ^ 2).re := by
    have hconst : ∑ j : Fin 4, ∑ k : Fin 4, (sgn j * sgn k) * (1 : ℝ) = 0 := by
      simp_rw [mul_one, ← Finset.mul_sum, sum_sgn_zero, mul_zero, Finset.sum_const_zero]
    have hmain_c :
        ∑ j : Fin 4, ∑ k : Fin 4, ((sgn j * sgn k : ℝ) : ℂ) *
          (1 + inner ℂ (sampleVec hd j k) z.1 +
            inner ℂ (sampleVec hd j k) z.1 ^ 2 +
            inner ℂ (sampleVec hd j k) z.1 ^ 3 +
            inner ℂ (sampleVec hd j k) z.1 ^ 4) =
        96 * A ^ 2 * B ^ 2 := by
      simp_rw [inner_sampleVec]
      exact poly_filter A B
    have hmain_re :
        ∑ j : Fin 4, ∑ k : Fin 4, (sgn j * sgn k) *
          (1 + inner ℂ (sampleVec hd j k) z.1 +
            inner ℂ (sampleVec hd j k) z.1 ^ 2 +
            inner ℂ (sampleVec hd j k) z.1 ^ 3 +
            inner ℂ (sampleVec hd j k) z.1 ^ 4).re =
        (96 * A ^ 2 * B ^ 2).re := by
      have hre := congrArg Complex.re hmain_c
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hre
      exact hre
    have hAB : (96 * A ^ 2 * B ^ 2).re =
        96 * rad ^ 4 * (z.1 ⟨0, by omega⟩ ^ 2 * z.1 ⟨1, by omega⟩ ^ 2).re := by
      have h1 : 96 * A ^ 2 * B ^ 2 =
          ((96 * rad ^ 4 : ℝ) : ℂ) * (z.1 ⟨0, by omega⟩ ^ 2 * z.1 ⟨1, by omega⟩ ^ 2) := by
        simp only [A, B]; push_cast; ring
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hsplit :
        ∑ j : Fin 4, ∑ k : Fin 4, (sgn j * sgn k) *
          (2 * (1 + inner ℂ (sampleVec hd j k) z.1 +
            inner ℂ (sampleVec hd j k) z.1 ^ 2 +
            inner ℂ (sampleVec hd j k) z.1 ^ 3 +
            inner ℂ (sampleVec hd j k) z.1 ^ 4).re - 1) =
        2 * (∑ j : Fin 4, ∑ k : Fin 4, (sgn j * sgn k) *
          (1 + inner ℂ (sampleVec hd j k) z.1 +
            inner ℂ (sampleVec hd j k) z.1 ^ 2 +
            inner ℂ (sampleVec hd j k) z.1 ^ 3 +
            inner ℂ (sampleVec hd j k) z.1 ^ 4).re) -
        ∑ j : Fin 4, ∑ k : Fin 4, (sgn j * sgn k) * (1 : ℝ) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _
      ring
    rw [hsplit, hmain_re, hAB, hconst]
    ring
  rw [← hpoly_re, ← Finset.sum_sub_distrib]
  have hdiff : ∀ j : Fin 4,
      (∑ k : Fin 4, (sgn j * sgn k) * harmonicKernel z (sampleBall hd j k)) -
      (∑ k : Fin 4, (sgn j * sgn k) *
        (2 * (1 + inner ℂ (sampleVec hd j k) z.1 +
          inner ℂ (sampleVec hd j k) z.1 ^ 2 +
          inner ℂ (sampleVec hd j k) z.1 ^ 3 +
          inner ℂ (sampleVec hd j k) z.1 ^ 4).re - 1)) =
      ∑ k : Fin 4, (sgn j * sgn k) *
        (2 * (inner ℂ (sampleVec hd j k) z.1 ^ 5 *
          (1 - inner ℂ (sampleVec hd j k) z.1)⁻¹).re) := by
    intro j
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    have hlt : ‖inner ℂ (sampleVec hd j k) z.1‖ < 1 := lt_of_le_of_lt (hbound j k) hM1
    unfold harmonicKernel sampleBall
    dsimp only
    conv_lhs => rw [geom_expansion hlt, Complex.add_re]
    ring
  simp_rw [hdiff]
  calc |∑ j : Fin 4, ∑ k : Fin 4, (sgn j * sgn k) *
          (2 * (inner ℂ (sampleVec hd j k) z.1 ^ 5 *
            (1 - inner ℂ (sampleVec hd j k) z.1)⁻¹).re)|
      ≤ ∑ j : Fin 4, |∑ k : Fin 4, (sgn j * sgn k) *
          (2 * (inner ℂ (sampleVec hd j k) z.1 ^ 5 *
            (1 - inner ℂ (sampleVec hd j k) z.1)⁻¹).re)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 4, ∑ k : Fin 4, |(sgn j * sgn k) *
          (2 * (inner ℂ (sampleVec hd j k) z.1 ^ 5 *
            (1 - inner ℂ (sampleVec hd j k) z.1)⁻¹).re)| :=
        Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 4, ∑ _k : Fin 4, (2 * (M ^ 5 / (1 - M))) := by
        apply Finset.sum_le_sum; intro j _
        apply Finset.sum_le_sum; intro k _
        rw [abs_mul, abs_mul, abs_sgn, abs_sgn, one_mul, one_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hre_le : |(inner ℂ (sampleVec hd j k) z.1 ^ 5 *
            (1 - inner ℂ (sampleVec hd j k) z.1)⁻¹).re| ≤
            ‖inner ℂ (sampleVec hd j k) z.1 ^ 5 *
              (1 - inner ℂ (sampleVec hd j k) z.1)⁻¹‖ := Complex.abs_re_le_norm _
        have hrem := geom_remainder_bound hM0 hM1 (hbound j k)
        linarith
    _ = 32 * (M ^ 5 / (1 - M)) := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

end OMA.P_mo_443520

open OMA.P_mo_443520 in
theorem OMA.solution : type_of% @OMA.S_mo_443520.main := by
  intro d hd H _ _ _ _ hK
  let k0 : H := RKHS.kerFun H (zeroBall d) 1
  let u0 : H := ∑ j : Fin 4, ∑ k : Fin 4, (sgn j * sgn k) • RKHS.kerFun H (sampleBall hd j k) 1
  let c : ℝ := 1 / (50 * rad ^ 4)
  let u : H := c • u0
  have hc_pos : 0 < c := by norm_num [c, rad]
  have hk0_eval : ∀ z : Ball d, k0 z = 1 := by
    intro z
    show RKHS.kerFun H (zeroBall d) 1 z = 1
    rw [RKHS.kerFun_apply, hK, harmonicKernel_zero]
  have hu0_eval : ∀ z : Ball d,
      u0 z = ∑ j : Fin 4, ∑ k : Fin 4, (sgn j * sgn k) * harmonicKernel z (sampleBall hd j k) := by
    intro z
    have hcoe : (u0 : Ball d → ℝ) = RKHS.coeCLM ℝ u0 := rfl
    rw [hcoe]
    simp only [u0, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      RKHS.coeCLM_apply, RKHS.kerFun_apply, hK]
  have hu0_bound : ∀ z : Ball d, |u0 z| < 50 * rad ^ 4 := by
    intro z
    have hinner_bd : ∀ j k : Fin 4, ‖inner ℂ (sampleVec hd j k) z.1‖ ≤ 2 * rad := by
      intro j k
      rw [inner_sampleVec]
      have h0 : ‖z.1 ⟨0, by omega⟩‖ < 1 := lt_of_le_of_lt (PiLp.norm_apply_le z.1 _) z.2
      have h1 : ‖z.1 ⟨1, by omega⟩‖ < 1 := lt_of_le_of_lt (PiLp.norm_apply_le z.1 _) z.2
      calc ‖starRingEnd ℂ (phase j) * ((rad : ℂ) * z.1 ⟨0, by omega⟩) +
              starRingEnd ℂ (phase k) * ((rad : ℂ) * z.1 ⟨1, by omega⟩)‖
          ≤ ‖starRingEnd ℂ (phase j) * ((rad : ℂ) * z.1 ⟨0, by omega⟩)‖ +
              ‖starRingEnd ℂ (phase k) * ((rad : ℂ) * z.1 ⟨1, by omega⟩)‖ := norm_add_le _ _
        _ = rad * ‖z.1 ⟨0, by omega⟩‖ + rad * ‖z.1 ⟨1, by omega⟩‖ := by
              simp [norm_phase, abs_of_pos rad_pos]
        _ ≤ 2 * rad := by nlinarith [rad_pos]
    have happrox := signed_kernel_approx hd z (by norm_num [rad]) (by norm_num [rad]) hinner_bd
    rw [← hu0_eval z] at happrox
    have hcoord_sq : ‖z.1 ⟨0, by omega⟩‖ ^ 2 + ‖z.1 ⟨1, by omega⟩‖ ^ 2 < 1 := by
      have i0_ne_i1 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have hle : ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin d)), ‖z.1 i‖ ^ 2 ≤
          ∑ i : Fin d, ‖z.1 i‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
      rw [Finset.sum_pair i0_ne_i1] at hle
      have hnorm_sq : ∑ i : Fin d, ‖z.1 i‖ ^ 2 = ‖z.1‖ ^ 2 := (EuclideanSpace.norm_sq_eq z.1).symm
      have hz2 : ‖z.1‖ ^ 2 < 1 := by nlinarith [z.2, norm_nonneg z.1]
      linarith
    have hprod : |(z.1 ⟨0, by omega⟩ ^ 2 * z.1 ⟨1, by omega⟩ ^ 2).re| < 1 / 4 := by
      have h1 : |(z.1 ⟨0, by omega⟩ ^ 2 * z.1 ⟨1, by omega⟩ ^ 2).re| ≤
          ‖z.1 ⟨0, by omega⟩‖ ^ 2 * ‖z.1 ⟨1, by omega⟩‖ ^ 2 := by
        calc |(z.1 ⟨0, by omega⟩ ^ 2 * z.1 ⟨1, by omega⟩ ^ 2).re|
            ≤ ‖z.1 ⟨0, by omega⟩ ^ 2 * z.1 ⟨1, by omega⟩ ^ 2‖ := Complex.abs_re_le_norm _
          _ = ‖z.1 ⟨0, by omega⟩‖ ^ 2 * ‖z.1 ⟨1, by omega⟩‖ ^ 2 := by simp [norm_pow]
      have hamgm : 4 * (‖z.1 ⟨0, by omega⟩‖ ^ 2 * ‖z.1 ⟨1, by omega⟩‖ ^ 2) ≤
          (‖z.1 ⟨0, by omega⟩‖ ^ 2 + ‖z.1 ⟨1, by omega⟩‖ ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (‖z.1 ⟨0, by omega⟩‖ ^ 2 - ‖z.1 ⟨1, by omega⟩‖ ^ 2)]
      nlinarith [sq_nonneg ‖z.1 ⟨0, by omega⟩‖, sq_nonneg ‖z.1 ⟨1, by omega⟩‖]
    have hrem_num : 32 * ((2 * rad) ^ 5 / (1 - 2 * rad)) < 2 * rad ^ 4 := by norm_num [rad]
    have hlead : |192 * rad ^ 4 * (z.1 ⟨0, by omega⟩ ^ 2 * z.1 ⟨1, by omega⟩ ^ 2).re| < 48 * rad ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 192 * rad ^ 4)]
      nlinarith [pow_pos rad_pos 4]
    have htri := abs_sub_abs_le_abs_sub (u0 z)
      (192 * rad ^ 4 * (z.1 ⟨0, by omega⟩ ^ 2 * z.1 ⟨1, by omega⟩ ^ 2).re)
    linarith
  have hu0_norm_sq : 3071 * rad ^ 8 < inner ℝ u0 u0 := by
    have hgram : inner ℝ u0 u0 =
        ∑ j : Fin 4, ∑ k : Fin 4, (sgn j * sgn k) * u0 (sampleBall hd j k) := by
      simp only [u0, sum_inner, real_inner_smul_left, RKHS.kerFun_inner, RCLike.inner_apply,
        conj_trivial, mul_one]
    rw [hgram]
    have hterm : ∀ j k : Fin 4,
        192 * rad ^ 8 - 32 * ((2 * rad ^ 2) ^ 5 / (1 - 2 * rad ^ 2)) ≤
          (sgn j * sgn k) * u0 (sampleBall hd j k) := by
      intro j k
      have hbd : ∀ j' k' : Fin 4,
          ‖inner ℂ (sampleVec hd j' k') (sampleBall hd j k).1‖ ≤ 2 * rad ^ 2 := by
        intro j' k'
        show ‖inner ℂ (sampleVec hd j' k') (sampleVec hd j k)‖ ≤ 2 * rad ^ 2
        rw [inner_sampleVec, sampleVec_apply_zero, sampleVec_apply_one]
        calc ‖starRingEnd ℂ (phase j') * ((rad : ℂ) * ((rad : ℂ) * phase j)) +
                starRingEnd ℂ (phase k') * ((rad : ℂ) * ((rad : ℂ) * phase k))‖
            ≤ ‖starRingEnd ℂ (phase j') * ((rad : ℂ) * ((rad : ℂ) * phase j))‖ +
                ‖starRingEnd ℂ (phase k') * ((rad : ℂ) * ((rad : ℂ) * phase k))‖ := norm_add_le _ _
          _ = 2 * rad ^ 2 := by simp [norm_phase, abs_of_pos rad_pos]; ring
      have happrox := signed_kernel_approx hd (sampleBall hd j k)
        (by norm_num [rad]) (by norm_num [rad]) hbd
      rw [← hu0_eval (sampleBall hd j k)] at happrox
      have hlead_val :
          ((sampleBall hd j k).1 ⟨0, by omega⟩ ^ 2 * (sampleBall hd j k).1 ⟨1, by omega⟩ ^ 2).re =
            rad ^ 4 * (sgn j * sgn k) := by
        show (sampleVec hd j k ⟨0, by omega⟩ ^ 2 * sampleVec hd j k ⟨1, by omega⟩ ^ 2).re = _
        rw [sampleVec_apply_zero, sampleVec_apply_one]
        have h1 : ((rad : ℂ) * phase j) ^ 2 * ((rad : ℂ) * phase k) ^ 2 =
            ((rad ^ 4 * (sgn j * sgn k) : ℝ) : ℂ) := by
          rw [mul_pow, mul_pow, phase_sq, phase_sq]; push_cast; ring
        rw [h1, Complex.ofReal_re]
      rw [hlead_val] at happrox
      have hmul : |(sgn j * sgn k) * u0 (sampleBall hd j k) - 192 * rad ^ 8| ≤
          32 * ((2 * rad ^ 2) ^ 5 / (1 - 2 * rad ^ 2)) := by
        have hfac : (sgn j * sgn k) * u0 (sampleBall hd j k) - 192 * rad ^ 8 =
            (sgn j * sgn k) * (u0 (sampleBall hd j k) - 192 * rad ^ 4 * (rad ^ 4 * (sgn j * sgn k))) := by
          have hjk : (sgn j * sgn k) * (sgn j * sgn k) = 1 := by
            calc (sgn j * sgn k) * (sgn j * sgn k)
                = (sgn j * sgn j) * (sgn k * sgn k) := by ring
              _ = 1 * 1 := by rw [sgn_sq, sgn_sq]
              _ = 1 := one_mul 1
          linear_combination 192 * rad ^ 8 * hjk
        rw [hfac, abs_mul, abs_mul, abs_sgn, abs_sgn, one_mul, one_mul]
        exact happrox
      linarith [(abs_le.mp hmul).1]
    have hsum_ge :
        ∑ _j : Fin 4, ∑ _k : Fin 4, (192 * rad ^ 8 - 32 * ((2 * rad ^ 2) ^ 5 / (1 - 2 * rad ^ 2))) ≤
          ∑ j : Fin 4, ∑ k : Fin 4, (sgn j * sgn k) * u0 (sampleBall hd j k) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm j k
    have hnum : 3071 * rad ^ 8 <
        ∑ _j : Fin 4, ∑ _k : Fin 4, (192 * rad ^ 8 - 32 * ((2 * rad ^ 2) ^ 5 / (1 - 2 * rad ^ 2))) := by
      simp [Finset.sum_const, Finset.card_univ, rad]
      norm_num
    linarith
  have hk0_inner : inner ℝ k0 k0 = 1 := by
    simp only [k0, RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
    exact hk0_eval (zeroBall d)
  have hk0_orth : inner ℝ k0 u0 = 0 := by
    simp only [u0, inner_sum, real_inner_smul_right, RKHS.inner_kerFun, RCLike.inner_apply,
      conj_trivial, mul_one, hk0_eval]
    simp_rw [← Finset.mul_sum, sum_sgn_zero, mul_zero, Finset.sum_const_zero]
  refine ⟨k0 + u, k0 - u, ?_, ?_, ?_⟩
  · intro z
    rw [RKHS.coe_add, Pi.add_apply, hk0_eval, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hlt : |c * u0 z| < 1 := by
      rw [abs_mul, abs_of_pos hc_pos]
      have := mul_lt_mul_of_pos_left (hu0_bound z) hc_pos
      have hcval : c * (50 * rad ^ 4) = 1 := by norm_num [c, rad]
      linarith
    linarith [(abs_lt.mp hlt).1]
  · intro z
    rw [RKHS.coe_sub, Pi.sub_apply, hk0_eval, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hlt : |c * u0 z| < 1 := by
      rw [abs_mul, abs_of_pos hc_pos]
      have := mul_lt_mul_of_pos_left (hu0_bound z) hc_pos
      have hcval : c * (50 * rad ^ 4) = 1 := by norm_num [c, rad]
      linarith
    linarith [(abs_lt.mp hlt).2]
  · have hu_orth_r : inner ℝ k0 u = 0 := by
      simp [u, real_inner_smul_right, hk0_orth]
    have hu_orth_l : inner ℝ u k0 = 0 := by
      rw [real_inner_comm, hu_orth_r]
    have hfg : inner ℝ (k0 + u) (k0 - u) = inner ℝ k0 k0 - inner ℝ u u := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, hu_orth_r, hu_orth_l]
      ring
    rw [hfg, hk0_inner]
    have hu_sq : inner ℝ u u = c ^ 2 * inner ℝ u0 u0 := by
      show inner ℝ (c • u0) (c • u0) = _
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hu_sq]
    have hc2 : c ^ 2 * (3071 * rad ^ 8) = 3071 / 2500 := by norm_num [c, rad]
    have hgt : c ^ 2 * (3071 * rad ^ 8) < c ^ 2 * inner ℝ u0 u0 :=
      mul_lt_mul_of_pos_left hu0_norm_sq (pow_pos hc_pos 2)
    linarith
