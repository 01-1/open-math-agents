import OMAStatements.S_mo_207449
import Mathlib

/-!
# MathOverflow 207449: extremal diameters for the truncated Hausdorff moment problem

* Every diameter is at most `1`, since profiles take values in `[0, 1]` and the reference measure
  is a probability measure.
* The infimum `0` is attained at the zero profile: a profile with zeroth moment `0` vanishes a.e.
* The supremum `1` is attained: the Prouhet–Thue–Morse sign function `h_n` on `(0, 1]`
  (`h_0 = 1` on `(0, 1/2]`, `-1` after; `h_{m+1}(x) = h_m(2x)` on `(0, 1/2]`,
  `-h_m(2x - 1)` after) is orthogonal to `1, x, …, x^n` (by induction, using the substitutions
  `y = 2x`, `y = 2x - 1` and the binomial theorem). Then `(1 + h_n)/2` and `(1 - h_n)/2` are
  profiles with the same moments through degree `n` whose difference has absolute value `1`.
-/

namespace OMA.MO207449

open MeasureTheory Set intervalIntegral OMA.S_mo_207449
open scoped ENNReal

/-- The Prouhet–Thue–Morse sign functions. -/
noncomputable def h : ℕ → ℝ → ℝ
  | 0 => fun x => if x ≤ 1 / 2 then 1 else -1
  | m + 1 => fun x => if x ≤ 1 / 2 then h m (2 * x) else -h m (2 * x - 1)

lemma h_zero (x : ℝ) : h 0 x = if x ≤ 1 / 2 then 1 else -1 := rfl

lemma h_succ (m : ℕ) (x : ℝ) :
    h (m + 1) x = if x ≤ 1 / 2 then h m (2 * x) else -h m (2 * x - 1) := rfl

lemma h_meas : ∀ m, Measurable (h m)
  | 0 => Measurable.ite measurableSet_Iic measurable_const measurable_const
  | m + 1 => Measurable.ite measurableSet_Iic ((h_meas m).comp (measurable_const_mul 2))
      ((h_meas m).comp ((measurable_const_mul 2).sub_const 1)).neg

lemma h_abs : ∀ m x, |h m x| = 1
  | 0, x => by rw [h_zero]; split_ifs <;> simp
  | m + 1, x => by rw [h_succ]; split_ifs <;> simp [h_abs m]

lemma bdd_ii (g : ℝ → ℝ) (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (i : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x => x ^ i * g x) volume a b := by
  have hgi : IntervalIntegrable g volume a b := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hg.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb x
  exact hgi.continuousOn_mul (continuous_pow i).continuousOn

lemma h_ii (m i : ℕ) (a b : ℝ) : IntervalIntegrable (fun x => x ^ i * h m x) volume a b :=
  bdd_ii _ (h_meas m) (fun x => (h_abs m x).le) i a b

lemma split_half (f A B : ℝ → ℝ) (hf : ∀ x, f x = if x ≤ 1 / 2 then A x else B x)
    (hf1 : IntervalIntegrable f volume 0 (1 / 2)) (hf2 : IntervalIntegrable f volume (1 / 2) 1) :
    ∫ x in (0 : ℝ)..1, f x = (∫ x in (0 : ℝ)..1 / 2, A x) + ∫ x in (1 / 2 : ℝ)..1, B x := by
  rw [← integral_add_adjacent_intervals hf1 hf2]
  congr 1
  · apply intervalIntegral.integral_congr_ae
    refine ae_of_all _ fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    rw [hf, if_pos hx.2]
  · apply intervalIntegral.integral_congr_ae
    refine ae_of_all _ fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    rw [hf, if_neg (not_le.mpr hx.1)]

lemma orth : ∀ m i : ℕ, i ≤ m → ∫ x in (0 : ℝ)..1, x ^ i * h m x = 0 := by
  intro m
  induction m with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [split_half _ (fun _ => 1) (fun _ => -1) (fun x => by simp [h_zero])
      (h_ii 0 0 _ _) (h_ii 0 0 _ _)]
    simp
    norm_num
  | succ m ih =>
    intro i hi
    rw [split_half _ (fun x => x ^ i * h m (2 * x)) (fun x => x ^ i * -h m (2 * x - 1))
      (fun x => by rw [h_succ]; split_ifs <;> rfl) (h_ii _ _ _ _) (h_ii _ _ _ _)]
    have e1 : (∫ x in (0 : ℝ)..1 / 2, x ^ i * h m (2 * x)) =
        2⁻¹ * ((2 ^ i)⁻¹ * ∫ y in (0 : ℝ)..1, y ^ i * h m y) := by
      have : (fun x : ℝ => x ^ i * h m (2 * x)) =
          fun x => (fun y : ℝ => (2 ^ i)⁻¹ * (y ^ i * h m y)) (2 * x) := by
        funext x; simp only; rw [mul_pow]; field_simp
      have key := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1 / 2)
        (fun y : ℝ => (2 ^ i)⁻¹ * (y ^ i * h m y)) (two_ne_zero)
      rw [this]
      refine key.trans ?_
      rw [show (2 : ℝ) * 0 = 0 by norm_num, show (2 : ℝ) * (1 / 2) = 1 by norm_num, smul_eq_mul,
        intervalIntegral.integral_const_mul]
    have e2 : (∫ x in (1 / 2 : ℝ)..1, x ^ i * -h m (2 * x - 1)) =
        -(2⁻¹ * ((2 ^ i)⁻¹ * ∫ y in (0 : ℝ)..1, (y + 1) ^ i * h m y)) := by
      have : (fun x : ℝ => x ^ i * -h m (2 * x - 1)) =
          fun x => (fun y : ℝ => -((2 ^ i)⁻¹ * ((y + 1) ^ i * h m y))) (2 * x - 1) := by
        funext x; simp only; rw [show 2 * x - 1 + 1 = 2 * x by ring, mul_pow]; field_simp
      have key := intervalIntegral.integral_comp_mul_sub (a := 1 / 2) (b := 1)
        (f := fun y : ℝ => -((2 ^ i)⁻¹ * ((y + 1) ^ i * h m y))) (two_ne_zero) 1
      rw [this]
      refine key.trans ?_
      rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
        smul_eq_mul, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
      ring
    have hD : ∫ y in (0 : ℝ)..1, ((y + 1) ^ i - y ^ i) * h m y = 0 := by
      have hfun : (fun y : ℝ => ((y + 1) ^ i - y ^ i) * h m y) =
          fun y => ∑ j ∈ Finset.range i, (i.choose j : ℝ) * (y ^ j * h m y) := by
        funext y
        rw [add_pow, Finset.sum_range_succ]
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
        rw [add_sub_cancel_right, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfun, intervalIntegral.integral_finsetSum (fun j _ => (h_ii m j 0 1).const_mul _)]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [intervalIntegral.integral_const_mul, ih j (by have := Finset.mem_range.mp hj; omega), mul_zero]
    rw [e1, e2]
    have hsub : (∫ y in (0 : ℝ)..1, (y + 1) ^ i * h m y) - ∫ y in (0 : ℝ)..1, y ^ i * h m y = 0 := by
      have hint0 : IntervalIntegrable (h m) volume 0 1 := by simpa using h_ii m 0 0 1
      have hint1 : IntervalIntegrable (fun y : ℝ => (y + 1) ^ i * h m y) volume 0 1 :=
        hint0.continuousOn_mul ((continuous_id.add continuous_const).pow i).continuousOn
      rw [← intervalIntegral.integral_sub hint1 (h_ii m i 0 1)]
      rw [← hD]
      congr 1; funext y; ring
    linear_combination (-(2⁻¹ * (2 ^ i)⁻¹ : ℝ)) * hsub

lemma profile_bound (f : Profile) (x : ℝ) : |f.val x| ≤ 1 := by
  have := f.2.2 x
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma prob : (volume.restrict (Ioc (0 : ℝ) 1)) Set.univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp

end OMA.MO207449

open MeasureTheory Set OMA.MO207449 OMA.S_mo_207449
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_207449.main := by
  intro n p hp
  have hp0 : p ≠ 0 := by rcases hp with rfl | rfl | rfl <;> simp
  set μ := volume.restrict (Ioc (0 : ℝ) 1) with hμ
  have hμ1 : μ Set.univ = 1 := prob
  have hμ0 : μ ≠ 0 := by intro h; rw [h] at hμ1; simp at hμ1
  -- every diameter is at most 1
  have hle : ∀ s, diameter n p s ≤ 1 := by
    intro s
    refine iSup₂_le fun f g => ?_
    have := eLpNorm_le_of_ae_bound (μ := μ) (p := p)
      (f := fun x => f.val.val x - g.val.val x) (C := 1) (ae_of_all _ fun x => by
        have h1 := f.val.2.2 x
        have h2 := g.val.2.2 x
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    rw [hμ1] at this
    simpa using this
  constructor
  · apply le_antisymm (iSup_le fun f => hle _)
    -- the Thue–Morse pair
    have hmeasF : Measurable fun x => (1 + h n x) / 2 := (measurable_const.add (h_meas n)).div_const 2
    have hmeasG : Measurable fun x => (1 - h n x) / 2 := (measurable_const.sub (h_meas n)).div_const 2
    have hbd : ∀ x, -1 ≤ h n x ∧ h n x ≤ 1 := fun x => abs_le.mp (h_abs n x).le
    let F : Profile := ⟨fun x => (1 + h n x) / 2, hmeasF, fun x =>
      ⟨by linarith [(hbd x).1], by linarith [(hbd x).2]⟩⟩
    let G : Profile := ⟨fun x => (1 - h n x) / 2, hmeasG, fun x =>
      ⟨by linarith [(hbd x).2], by linarith [(hbd x).1]⟩⟩
    have hmom : ∀ i : Fin (n + 1), moment G i = moment F i := by
      intro i
      unfold moment
      have hF := bdd_ii _ hmeasF (fun x => profile_bound F x) i 0 1
      have hG := bdd_ii _ hmeasG (fun x => profile_bound G x) i 0 1
      have h0 := orth n i (Nat.lt_succ_iff.mp i.2)
      have : (∫ x in (0 : ℝ)..1, x ^ (i : ℕ) * F.val x) - ∫ x in (0 : ℝ)..1, x ^ (i : ℕ) * G.val x
          = ∫ x in (0 : ℝ)..1, x ^ (i : ℕ) * h n x := by
        rw [← intervalIntegral.integral_sub hF hG]
        congr 1; funext x
        show x ^ (i : ℕ) * ((1 + h n x) / 2) - x ^ (i : ℕ) * ((1 - h n x) / 2) = x ^ (i : ℕ) * h n x
        ring
      linarith
    refine le_iSup_of_le F ?_
    refine le_trans ?_ (le_iSup₂_of_le (f := fun (f : {f : Profile // ∀ i : Fin (n + 1),
        moment f i = moment F i}) (g : {g : Profile // ∀ i : Fin (n + 1), moment g i = moment F i}) =>
        eLpNorm (fun x => f.val.val x - g.val.val x) p (volume.restrict (Ioc (0 : ℝ) 1)))
      ⟨F, fun _ => rfl⟩ ⟨G, hmom⟩ le_rfl)
    have hcongr : eLpNorm (fun x => F.val x - G.val x) p μ = eLpNorm (fun _ : ℝ => (1 : ℝ)) p μ := by
      apply eLpNorm_congr_norm_ae
      refine ae_of_all _ fun x => ?_
      simp only [F, G, Real.norm_eq_abs]
      rw [show (1 + h n x) / 2 - (1 - h n x) / 2 = h n x by ring, h_abs]
      simp
    show 1 ≤ eLpNorm (fun x => F.val x - G.val x) p μ
    rw [hcongr, eLpNorm_const _ hp0 hμ0, hμ1]
    simp
  · apply le_antisymm _ bot_le
    let Z : Profile := ⟨fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩
    refine iInf_le_of_le Z (le_of_eq ?_)
    apply le_antisymm _ bot_le
    refine iSup₂_le fun f g => le_of_eq ?_
    have hz : ∀ k : {k : Profile // ∀ i : Fin (n + 1), moment k i = moment Z i},
        k.val.val =ᵐ[μ] 0 := by
      intro k
      have h0 := k.2 0
      simp only [Fin.val_zero, moment, pow_zero, one_mul, Z, mul_zero,
        intervalIntegral.integral_zero] at h0
      have hint : IntervalIntegrable k.val.val volume 0 1 := by
        have := bdd_ii _ k.val.2.1 (fun x => profile_bound k.val x) 0 0 1
        simpa using this
      have := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun x => (k.val.2.2 x).1) hint).mp h0
      simpa [hμ] using this
    have hfg : (fun x => f.val.val x - g.val.val x) =ᵐ[μ] (0 : ℝ → ℝ) := by
      filter_upwards [hz ⟨f.1, f.2⟩, hz ⟨g.1, g.2⟩] with x h1 h2
      simp only [Pi.zero_apply] at h1 h2 ⊢
      rw [h1, h2, sub_zero]
    rw [eLpNorm_congr_ae hfg]
    simp
