import OMAStatements.S_mo_116167

namespace OMA.P_mo_116167

open MeasureTheory Set

noncomputable def f (t : ℝ) : ℝ := t ^ 2 + 2 * t
noncomputable def g (s : ℝ) : ℝ := Real.sqrt (s + 1) - 1
noncomputable def ρ (_ : ℝ) : ℝ := (1 / 2 : ℝ)
noncomputable def u (x z : ℝ) : ℝ := if x < 0 ∧ 0 ≤ z then 2 else 0

lemma f_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  dsimp [f]
  nlinarith

lemma f_mono : MonotoneOn f (Ici 0) := by
  intro a ha b hb hab
  dsimp [f]
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  nlinarith

lemma f_convex : ConvexOn ℝ (Ici 0) f := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
  dsimp [f, smul_eq_mul]
  have hsq : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  nlinarith [hab]

lemma g_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g t := by
  dsimp [g]
  have h1 : (1 : ℝ) ≤ Real.sqrt (t + 1) := by
    simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ t + 1)
  linarith

lemma g_mono : MonotoneOn g (Ici 0) := by
  intro a ha b hb hab
  dsimp [g]
  linarith [Real.sqrt_le_sqrt (by linarith : a + 1 ≤ b + 1)]

lemma g_concave : ConcaveOn ℝ (Ici 0) g := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  dsimp [g, smul_eq_mul]
  set sx := Real.sqrt (x + 1)
  set sy := Real.sqrt (y + 1)
  set sxy := Real.sqrt (a * x + b * y + 1)
  have hsx_sq : sx ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hsy_sq : sy ^ 2 = y + 1 := Real.sq_sqrt (by linarith)
  have hsxy_nn : 0 ≤ a * x + b * y + 1 := by nlinarith
  have hsxy_sq : sxy ^ 2 = a * x + b * y + 1 := Real.sq_sqrt hsxy_nn
  have hsx_nn : 0 ≤ sx := Real.sqrt_nonneg _
  have hsy_nn : 0 ≤ sy := Real.sqrt_nonneg _
  have hsxy_nn' : 0 ≤ sxy := Real.sqrt_nonneg _
  have hdiff : (a * sx + b * sy) ^ 2 ≤ sxy ^ 2 := by
    have h1 : 0 ≤ a * b * (sx - sy) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have ha_id : a * (a + b) = a := by rw [hab, mul_one]
    have hb_id : b * (a + b) = b := by rw [hab, mul_one]
    nlinarith [hab, ha_id, hb_id, hsx_sq, hsy_sq, hsxy_sq]
  have hle : a * sx + b * sy ≤ sxy := by
    have hsum : 0 ≤ a * sx + b * sy := add_nonneg (mul_nonneg ha hsx_nn) (mul_nonneg hb hsy_nn)
    nlinarith [hdiff, hsum, hsxy_nn']
  linarith [hab]

lemma gf_id {t : ℝ} (ht : 0 ≤ t) : g (f t) = t := by
  dsimp [f, g]
  have h : t ^ 2 + 2 * t + 1 = (t + 1) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by linarith)]
  ring

lemma fg_id {t : ℝ} (ht : 0 ≤ t) : f (g t) = t := by
  dsimp [f, g]
  have hsq : Real.sqrt (t + 1) ^ 2 = t + 1 := Real.sq_sqrt (by linarith)
  nlinarith

lemma int_rho : ∫ z in Metric.ball (0 : ℝ) 1, ρ z = 1 := by
  dsimp only [ρ]
  rw [Real.ball_eq_Ioo, zero_sub, zero_add, setIntegral_const, smul_eq_mul]
  have hvol : (volume.real (Ioo (-1 : ℝ) 1)) = 2 := by
    rw [Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [hvol]
  norm_num

lemma u_meas : Measurable (Function.uncurry u) := by
  have hset : MeasurableSet {p : ℝ × ℝ | p.1 < 0 ∧ 0 ≤ p.2} :=
    (measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_le measurable_const measurable_snd)
  exact Measurable.ite hset measurable_const measurable_const

lemma u_bound : ∃ C, ∀ x z, |u x z| ≤ C := by
  refine ⟨2, fun x z => ?_⟩
  dsimp [u]
  split_ifs <;> norm_num

lemma inner_x_neg {x : ℝ} (hx : x < 0) :
    ∫ z in Metric.ball (0 : ℝ) 1, |u x z| * ρ z = 1 := by
  rw [Real.ball_eq_Ioo, zero_sub, zero_add]
  have heq : (fun z : ℝ => |u x z| * ρ z) = Set.indicator (Ici 0) (fun _ => (1 : ℝ)) := by
    ext z
    dsimp [u, ρ]
    by_cases hz : 0 ≤ z
    · simp [hx, hz]
    · simp [hx, hz]
  rw [heq, setIntegral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul]
  have hinter : Ioo (-1 : ℝ) 1 ∩ Ici 0 = Ico 0 1 := by
    ext z
    simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
    exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨by linarith, h2⟩, h1⟩⟩
  rw [hinter, Measure.real_def, Real.volume_Ico,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

lemma inner_x_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ∫ z in Metric.ball (0 : ℝ) 1, |u x z| * ρ z = 0 := by
  have heq : (fun z : ℝ => |u x z| * ρ z) = 0 := by
    ext z
    have hnot : ¬ (x < 0 ∧ 0 ≤ z) := fun h => by linarith [h.1]
    simp [u, hnot]
  simp [heq]

lemma lhs_val :
    g (∫ x in Metric.ball (0 : ℝ) 2, f (∫ z in Metric.ball (0 : ℝ) 1, |u x z| * ρ z)) =
      Real.sqrt 7 - 1 := by
  have heq : (fun x : ℝ => f (∫ z in Metric.ball (0 : ℝ) 1, |u x z| * ρ z)) =
      Set.indicator (Iio 0) (fun _ => (3 : ℝ)) := by
    ext x
    by_cases hx : x < 0
    · rw [inner_x_neg hx, Set.indicator_of_mem (show x ∈ Iio 0 from hx)]
      norm_num [f]
    · have hx' : 0 ≤ x := le_of_not_gt hx
      rw [inner_x_nonneg hx', Set.indicator_of_notMem (show x ∉ Iio 0 from hx)]
      norm_num [f]
  rw [heq, Real.ball_eq_Ioo, zero_sub, zero_add, setIntegral_indicator measurableSet_Iio,
    setIntegral_const, smul_eq_mul]
  have hinter : Ioo (-2 : ℝ) 2 ∩ Iio 0 = Ioo (-2) 0 := by
    ext x
    simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, by linarith⟩, h2⟩⟩
  rw [hinter, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num [g]

lemma outer_z_nonneg {z : ℝ} (hz : 0 ≤ z) :
    ∫ x in Metric.ball (0 : ℝ) 2, f |u x z| = 16 := by
  have heq : (fun x : ℝ => f |u x z|) = Set.indicator (Iio 0) (fun _ => (8 : ℝ)) := by
    ext x
    by_cases hx : x < 0
    · rw [Set.indicator_of_mem (show x ∈ Iio 0 from hx)]
      simp [u, hx, hz, f]
      norm_num
    · rw [Set.indicator_of_notMem (show x ∉ Iio 0 from hx)]
      simp [u, hx, f]
  rw [heq, Real.ball_eq_Ioo, zero_sub, zero_add, setIntegral_indicator measurableSet_Iio,
    setIntegral_const, smul_eq_mul]
  have hinter : Ioo (-2 : ℝ) 2 ∩ Iio 0 = Ioo (-2) 0 := by
    ext x
    simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, by linarith⟩, h2⟩⟩
  rw [hinter, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

lemma outer_z_neg {z : ℝ} (hz : z < 0) :
    ∫ x in Metric.ball (0 : ℝ) 2, f |u x z| = 0 := by
  have heq : (fun x : ℝ => f |u x z|) = 0 := by
    ext x
    have hnot : ¬ (x < 0 ∧ 0 ≤ z) := fun h => by linarith [h.2]
    simp [u, hnot, f]
  simp [heq]

lemma rhs_val :
    ∫ z in Metric.ball (0 : ℝ) 1, g (∫ x in Metric.ball (0 : ℝ) 2, f |u x z|) * ρ z =
      (Real.sqrt 17 - 1) / 2 := by
  have heq : (fun z : ℝ => g (∫ x in Metric.ball (0 : ℝ) 2, f |u x z|) * ρ z) =
      Set.indicator (Ici 0) (fun _ => (Real.sqrt 17 - 1) / 2) := by
    ext z
    by_cases hz : 0 ≤ z
    · rw [outer_z_nonneg hz, Set.indicator_of_mem (show z ∈ Ici 0 from hz)]
      simp [g, ρ]
      ring
    · have hz' : z < 0 := lt_of_not_ge hz
      rw [outer_z_neg hz', Set.indicator_of_notMem (show z ∉ Ici 0 from hz)]
      simp [g]
  rw [heq, Real.ball_eq_Ioo, zero_sub, zero_add, setIntegral_indicator measurableSet_Ici,
    setIntegral_const, smul_eq_mul]
  have hinter : Ioo (-1 : ℝ) 1 ∩ Ici 0 = Ico 0 1 := by
    ext z
    simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
    exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨by linarith, h2⟩, h1⟩⟩
  rw [hinter, Measure.real_def, Real.volume_Ico,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

end OMA.P_mo_116167

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116167.main) := by
  intro hmain
  have hle := hmain OMA.P_mo_116167.f OMA.P_mo_116167.g OMA.P_mo_116167.ρ OMA.P_mo_116167.u
    2 1 (by norm_num) (by norm_num)
    (fun _ ht => OMA.P_mo_116167.f_nonneg ht) OMA.P_mo_116167.f_mono OMA.P_mo_116167.f_convex
    (fun _ ht => OMA.P_mo_116167.g_nonneg ht) OMA.P_mo_116167.g_mono OMA.P_mo_116167.g_concave
    (fun _ ht => OMA.P_mo_116167.gf_id ht) (fun _ ht => OMA.P_mo_116167.fg_id ht)
    continuous_const (fun _ => by norm_num [OMA.P_mo_116167.ρ]) OMA.P_mo_116167.int_rho
    OMA.P_mo_116167.u_meas OMA.P_mo_116167.u_bound
  rw [OMA.P_mo_116167.lhs_val, OMA.P_mo_116167.rhs_val] at hle
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h7_ge1 : (1 : ℝ) ≤ Real.sqrt 7 := by
    simp
  have hle' : 2 * Real.sqrt 7 - 1 ≤ Real.sqrt 17 := by linarith
  have hpos : 0 ≤ 2 * Real.sqrt 7 - 1 := by linarith
  have hsq : (2 * Real.sqrt 7 - 1) ^ 2 ≤ Real.sqrt 17 ^ 2 := by
    simpa [sq] using mul_self_le_mul_self hpos hle'
  have h7_lt : Real.sqrt 7 < 3 := by
    nlinarith [Real.sqrt_nonneg 7]
  nlinarith
