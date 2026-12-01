import OMAStatements.S_mo_371057

/-!
# Disproof of mo-371057

We construct a counterexample in `X = ℝ × ℝ` with compact convex sets
`A = {(x, y) | (x - 1)^2 + y^2 ≤ 1} ⊆ B = [-1, 2] × [-1, 1]`.

Using the classic convex, lower semicontinuous, bounded, yet non-continuous function on the disk `A`,
`h(x, y) = if x ≤ 0 then 0 else y^2 / (2x)`, together with the continuous factor
`c(u, v) = 1 - (max 0 (-u))^2 / 2` (which equals `1` on `A` and `1/2` at `b₀ = (-1, 0) ∈ B`),
we define
`f((x, y), (u, v)) = ENNReal.ofReal (c(u, v) * h(x, y) + (x - u)^2 + (y - v)^2)`.

Then `f` satisfies all four hypotheses (1)-(4), while for `b₀ = (-1, 0) ∈ B`,
`g_{b₀}(x, y) = f((x, y), b₀) - f((x, y), (x, y)) = ENNReal.ofReal ((x + 1)^2 + y^2 - h(x, y) / 2)`
strictly exceeds `1/2` at every point of `A` yet approaches `1/2` along the upper boundary arc
`(x, √(2x - x^2))` as `x → 0⁺`, so `g_{b₀}` attains no minimum on `A`.
-/

open scoped ENNReal

namespace Mo371057Disproof

private def setA : Set (ℝ × ℝ) :=
  {p | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1}

private def setB : Set (ℝ × ℝ) :=
  Set.Icc (-1 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1

private noncomputable def h (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ 0 then 0 else p.2 ^ 2 / (2 * p.1)

private noncomputable def c (q : ℝ × ℝ) : ℝ :=
  1 - (max 0 (-q.1)) ^ 2 / 2

private noncomputable def F (p q : ℝ × ℝ) : ℝ :=
  c q * h p + (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

private noncomputable def f (p q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (F p q)

private lemma setA_x_nonneg {p : ℝ × ℝ} (hp : p ∈ setA) : 0 ≤ p.1 := by
  have h1 : (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1 := hp
  nlinarith [sq_nonneg p.2]

private lemma setA_y_zero_of_x_zero {p : ℝ × ℝ} (hp : p ∈ setA) (hx : p.1 = 0) : p.2 = 0 := by
  have h1 : (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1 := hp
  rw [hx] at h1
  nlinarith

private lemma setA_subset_setB : setA ⊆ setB := by
  intro p hp
  have h1 : (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1 := hp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg p.2, sq_nonneg (p.1 - 1)]

private lemma convex_setA : Convex ℝ setA := by
  intro p hp q hq a b ha hb hab
  change ((a * p.1 + b * q.1) - 1) ^ 2 + (a * p.2 + b * q.2) ^ 2 ≤ 1
  have hp' : (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1 := hp
  have hq' : (q.1 - 1) ^ 2 + q.2 ^ 2 ≤ 1 := hq
  have hb_eq : b = 1 - a := by linarith
  have hdiff1 :
      a * (p.1 - 1) ^ 2 + b * (q.1 - 1) ^ 2 - (a * (p.1 - 1) + b * (q.1 - 1)) ^ 2 =
        a * b * ((p.1 - 1) - (q.1 - 1)) ^ 2 := by
    rw [hb_eq]; ring
  have hdiff2 :
      a * p.2 ^ 2 + b * q.2 ^ 2 - (a * p.2 + b * q.2) ^ 2 =
        a * b * (p.2 - q.2) ^ 2 := by
    rw [hb_eq]; ring
  have hrew : a * p.1 + b * q.1 - 1 = a * (p.1 - 1) + b * (q.1 - 1) := by
    rw [hb_eq]; ring
  rw [hrew]
  nlinarith [mul_nonneg ha hb, sq_nonneg ((p.1 - 1) - (q.1 - 1)), sq_nonneg (p.2 - q.2)]

private lemma convex_setB : Convex ℝ setB :=
  (convex_Icc (-1 : ℝ) 2).prod (convex_Icc (-1 : ℝ) 1)

private lemma isCompact_setB : IsCompact setB :=
  isCompact_Icc.prod isCompact_Icc

private lemma isCompact_setA : IsCompact setA := by
  have hclosed : IsClosed setA := by
    refine isClosed_le ?_ continuous_const
    exact ((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.pow 2)
  exact isCompact_setB.of_isClosed_subset hclosed setA_subset_setB

private lemma nonempty_setA : setA.Nonempty := by
  refine ⟨(0, 0), ?_⟩
  show ((0 : ℝ) - 1) ^ 2 + (0 : ℝ) ^ 2 ≤ 1
  norm_num

private lemma h_nonneg (p : ℝ × ℝ) : 0 ≤ h p := by
  unfold h
  split_ifs with hx
  · exact le_rfl
  · push Not at hx
    positivity

private lemma h_le_one {p : ℝ × ℝ} (hp : p ∈ setA) : h p ≤ 1 := by
  unfold h
  split_ifs with hx
  · norm_num
  · push Not at hx
    have h1 : (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1 := hp
    rw [div_le_one (by linarith)]
    nlinarith [sq_nonneg p.1]

private lemma c_eq_one_of_x_nonneg {q : ℝ × ℝ} (hq : 0 ≤ q.1) : c q = 1 := by
  unfold c
  have hmax : max (0 : ℝ) (-q.1) = 0 := max_eq_left (by linarith)
  rw [hmax]
  norm_num

private lemma c_nonneg_of_mem_setB {q : ℝ × ℝ} (hq : q ∈ setB) : 0 ≤ c q := by
  unfold c
  have hq1 : -1 ≤ q.1 := hq.1.1
  have hmax_le : max (0 : ℝ) (-q.1) ≤ 1 := max_le (by norm_num) (by linarith)
  have hmax_nonneg : 0 ≤ max (0 : ℝ) (-q.1) := le_max_left _ _
  nlinarith

private lemma F_nonneg {p q : ℝ × ℝ} (hq : q ∈ setB) : 0 ≤ F p q := by
  unfold F
  have hc : 0 ≤ c q := c_nonneg_of_mem_setB hq
  have hh : 0 ≤ h p := h_nonneg p
  nlinarith [mul_nonneg hc hh, sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]

private lemma h_convex_ineq {p₁ p₂ : ℝ × ℝ} (hp₁ : p₁ ∈ setA) (hp₂ : p₂ ∈ setA)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    h (t • p₁ + (1 - t) • p₂) ≤ t * h p₁ + (1 - t) * h p₂ := by
  set p : ℝ × ℝ := t • p₁ + (1 - t) • p₂
  have hp1_eq : p.1 = t * p₁.1 + (1 - t) * p₂.1 := rfl
  have hp2_eq : p.2 = t * p₁.2 + (1 - t) * p₂.2 := rfl
  by_cases hpx : p.1 ≤ 0
  · have hhp : h p = 0 := by unfold h; simp [hpx]
    rw [hhp]
    exact add_nonneg (mul_nonneg ht0 (h_nonneg p₁)) (mul_nonneg (by linarith) (h_nonneg p₂))
  · push Not at hpx
    by_cases ht0' : t = 0
    · subst ht0'
      have : p = p₂ := by ext <;> simp [p]
      rw [this]
      ring_nf
      exact le_rfl
    by_cases ht1' : t = 1
    · subst ht1'
      have : p = p₁ := by ext <;> simp [p]
      rw [this]
      ring_nf
      exact le_rfl
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
    have h1t_pos : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 ht1']
    have hx₁_nn : 0 ≤ p₁.1 := setA_x_nonneg hp₁
    have hx₂_nn : 0 ≤ p₂.1 := setA_x_nonneg hp₂
    by_cases hx₁ : p₁.1 = 0
    · have hy₁ : p₁.2 = 0 := setA_y_zero_of_x_zero hp₁ hx₁
      have hx₂_pos : 0 < p₂.1 := by
        by_contra hle
        push Not at hle
        have hx₂0 : p₂.1 = 0 := le_antisymm hle hx₂_nn
        rw [hx₁, hx₂0] at hp1_eq
        simp at hp1_eq
        linarith
      have hhp : h p = p.2 ^ 2 / (2 * p.1) := by unfold h; simp [not_le.mpr hpx]
      have hhp₁ : h p₁ = 0 := by unfold h; simp [hx₁]
      have hhp₂ : h p₂ = p₂.2 ^ 2 / (2 * p₂.1) := by
        unfold h; simp [not_le.mpr hx₂_pos]
      rw [hhp, hhp₁, hhp₂, hp1_eq, hp2_eq, hx₁, hy₁]
      field_simp [h1t_pos.ne', hx₂_pos.ne']
      ring_nf
      exact le_rfl
    · by_cases hx₂ : p₂.1 = 0
      · have hy₂ : p₂.2 = 0 := setA_y_zero_of_x_zero hp₂ hx₂
        have hx₁_pos : 0 < p₁.1 := lt_of_le_of_ne hx₁_nn (Ne.symm hx₁)
        have hhp : h p = p.2 ^ 2 / (2 * p.1) := by unfold h; simp [not_le.mpr hpx]
        have hhp₁ : h p₁ = p₁.2 ^ 2 / (2 * p₁.1) := by
          unfold h; simp [not_le.mpr hx₁_pos]
        have hhp₂ : h p₂ = 0 := by unfold h; simp [hx₂]
        rw [hhp, hhp₁, hhp₂, hp1_eq, hp2_eq, hx₂, hy₂]
        field_simp [ht_pos.ne', hx₁_pos.ne']
        ring_nf
        exact le_rfl
      · have hx₁_pos : 0 < p₁.1 := lt_of_le_of_ne hx₁_nn (Ne.symm hx₁)
        have hx₂_pos : 0 < p₂.1 := lt_of_le_of_ne hx₂_nn (Ne.symm hx₂)
        have hhp : h p = p.2 ^ 2 / (2 * p.1) := by unfold h; simp [not_le.mpr hpx]
        have hhp₁ : h p₁ = p₁.2 ^ 2 / (2 * p₁.1) := by
          unfold h; simp [not_le.mpr hx₁_pos]
        have hhp₂ : h p₂ = p₂.2 ^ 2 / (2 * p₂.1) := by
          unfold h; simp [not_le.mpr hx₂_pos]
        rw [hhp, hhp₁, hhp₂, hp1_eq, hp2_eq]
        rw [div_le_iff₀ (by linarith : 0 < 2 * (t * p₁.1 + (1 - t) * p₂.1))]
        have hden : 0 < 2 * p₁.1 * p₂.1 := by positivity
        suffices hnum :
            (t * p₁.2 + (1 - t) * p₂.2) ^ 2 * (2 * p₁.1 * p₂.1) ≤
              (t * (p₁.2 ^ 2 / (2 * p₁.1)) + (1 - t) * (p₂.2 ^ 2 / (2 * p₂.1))) *
                (2 * (t * p₁.1 + (1 - t) * p₂.1)) * (2 * p₁.1 * p₂.1) by
          nlinarith
        have hsimp :
            (t * (p₁.2 ^ 2 / (2 * p₁.1)) + (1 - t) * (p₂.2 ^ 2 / (2 * p₂.1))) *
                (2 * (t * p₁.1 + (1 - t) * p₂.1)) * (2 * p₁.1 * p₂.1) =
              (t * p₁.2 ^ 2 * p₂.1 + (1 - t) * p₂.2 ^ 2 * p₁.1) *
                (2 * (t * p₁.1 + (1 - t) * p₂.1)) := by
          field_simp [hx₁_pos.ne', hx₂_pos.ne']
        rw [hsimp]
        have hident :
            (t * p₁.2 ^ 2 * p₂.1 + (1 - t) * p₂.2 ^ 2 * p₁.1) *
                (2 * (t * p₁.1 + (1 - t) * p₂.1)) -
              (t * p₁.2 + (1 - t) * p₂.2) ^ 2 * (2 * p₁.1 * p₂.1) =
              2 * t * (1 - t) * (p₁.2 * p₂.1 - p₂.2 * p₁.1) ^ 2 := by
          ring
        nlinarith [sq_nonneg (p₁.2 * p₂.1 - p₂.2 * p₁.1), mul_pos ht_pos h1t_pos]

private lemma convexOnENN_f {b : ℝ × ℝ} (hb : b ∈ setB) :
    OMA.S_mo_371057.ConvexOnENN setA (fun a => f a b) := by
  refine ⟨convex_setA, fun p₁ hp₁ p₂ hp₂ t ht0 ht1 => ?_⟩
  have h1t : 0 ≤ 1 - t := by linarith
  have hF1 : 0 ≤ F p₁ b := F_nonneg hb
  have hF2 : 0 ≤ F p₂ b := F_nonneg hb
  unfold f
  rw [← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_mul h1t,
      ← ENNReal.ofReal_add (mul_nonneg ht0 hF1) (mul_nonneg h1t hF2)]
  apply ENNReal.ofReal_le_ofReal
  have hh := h_convex_ineq hp₁ hp₂ ht0 ht1
  have hc : 0 ≤ c b := c_nonneg_of_mem_setB hb
  have hsq1 :
      (t * p₁.1 + (1 - t) * p₂.1 - b.1) ^ 2 ≤
        t * (p₁.1 - b.1) ^ 2 + (1 - t) * (p₂.1 - b.1) ^ 2 := by
    have :
        t * (p₁.1 - b.1) ^ 2 + (1 - t) * (p₂.1 - b.1) ^ 2 -
          (t * p₁.1 + (1 - t) * p₂.1 - b.1) ^ 2 =
          t * (1 - t) * (p₁.1 - p₂.1) ^ 2 := by ring
    nlinarith [mul_nonneg ht0 h1t, sq_nonneg (p₁.1 - p₂.1)]
  have hsq2 :
      (t * p₁.2 + (1 - t) * p₂.2 - b.2) ^ 2 ≤
        t * (p₁.2 - b.2) ^ 2 + (1 - t) * (p₂.2 - b.2) ^ 2 := by
    have :
        t * (p₁.2 - b.2) ^ 2 + (1 - t) * (p₂.2 - b.2) ^ 2 -
          (t * p₁.2 + (1 - t) * p₂.2 - b.2) ^ 2 =
          t * (1 - t) * (p₁.2 - p₂.2) ^ 2 := by ring
    nlinarith [mul_nonneg ht0 h1t, sq_nonneg (p₁.2 - p₂.2)]
  have hch : c b * h (t • p₁ + (1 - t) • p₂) ≤ c b * (t * h p₁ + (1 - t) * h p₂) :=
    mul_le_mul_of_nonneg_left hh hc
  unfold F
  change c b * h (t • p₁ + (1 - t) • p₂) +
      (t * p₁.1 + (1 - t) * p₂.1 - b.1) ^ 2 +
      (t * p₁.2 + (1 - t) * p₂.2 - b.2) ^ 2 ≤
    t * (c b * h p₁ + (p₁.1 - b.1) ^ 2 + (p₁.2 - b.2) ^ 2) +
    (1 - t) * (c b * h p₂ + (p₂.1 - b.1) ^ 2 + (p₂.2 - b.2) ^ 2)
  linarith

private lemma lsc_f {b : ℝ × ℝ} (hb : b ∈ setB) :
    LowerSemicontinuousOn (fun a => f a b) setA := by
  intro a ha
  by_cases hax : 0 < a.1
  · have hcont_aux :
        ContinuousAt (fun p : ℝ × ℝ =>
          ENNReal.ofReal (c b * (p.2 ^ 2 / (2 * p.1)) + (p.1 - b.1) ^ 2 + (p.2 - b.2) ^ 2)) a := by
      refine ENNReal.continuous_ofReal.continuousAt.comp ?_
      have hdiv : ContinuousAt (fun p : ℝ × ℝ => p.2 ^ 2 / (2 * p.1)) a :=
        (continuous_snd.pow 2).continuousAt.div
          (continuous_const.mul continuous_fst).continuousAt (by linarith)
      exact ((continuousAt_const.mul hdiv).add
        ((continuous_fst.sub continuous_const).pow 2).continuousAt).add
        ((continuous_snd.sub continuous_const).pow 2).continuousAt
    have hev :
        (fun p : ℝ × ℝ =>
          ENNReal.ofReal (c b * (p.2 ^ 2 / (2 * p.1)) + (p.1 - b.1) ^ 2 + (p.2 - b.2) ^ 2)) =ᶠ[nhds a]
          (fun p => f p b) := by
      have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
      filter_upwards [hopen.mem_nhds hax] with p hp
      unfold f F h
      simp [not_le.mpr hp]
    exact (hcont_aux.congr hev).continuousWithinAt.lowerSemicontinuousWithinAt
  · have ha1 : a.1 = 0 := le_antisymm (not_lt.mp hax) (setA_x_nonneg ha)
    have ha2 : a.2 = 0 := setA_y_zero_of_x_zero ha ha1
    intro y hy
    let g : ℝ × ℝ → ℝ≥0∞ :=
      fun p => ENNReal.ofReal ((p.1 - b.1) ^ 2 + (p.2 - b.2) ^ 2)
    have hg_cont : Continuous g :=
      ENNReal.continuous_ofReal.comp
        (((continuous_fst.sub continuous_const).pow 2).add
          ((continuous_snd.sub continuous_const).pow 2))
    have hfa : f a b = g a := by
      unfold f F h g
      simp [ha1]
    dsimp only at hy
    rw [hfa] at hy
    have hnhds : ∀ᶠ p in nhds a, y < g p :=
      hg_cont.continuousAt.eventually (isOpen_lt' y |>.mem_nhds hy)
    filter_upwards [nhdsWithin_le_nhds hnhds] with p hp
    refine lt_of_lt_of_le hp ?_
    unfold f F g
    apply ENNReal.ofReal_le_ofReal
    have hc : 0 ≤ c b := c_nonneg_of_mem_setB hb
    have hh : 0 ≤ h p := h_nonneg p
    linarith [mul_nonneg hc hh]

private lemma continuousOn_f (a : ℝ × ℝ) :
    ContinuousOn (fun b => f a b) setB := by
  refine Continuous.continuousOn ?_
  unfold f F c
  refine ENNReal.continuous_ofReal.comp ?_
  have hc_cont : Continuous (fun q : ℝ × ℝ => 1 - (max (0 : ℝ) (-q.1)) ^ 2 / 2) :=
    continuous_const.sub (((continuous_const.max continuous_fst.neg).pow 2).div_const 2)
  exact ((hc_cont.mul continuous_const).add
    ((continuous_const.sub continuous_fst).pow 2)).add
    ((continuous_const.sub continuous_snd).pow 2)

private lemma strict_min_f {a b : ℝ × ℝ} (ha : a ∈ setA) (_hb : b ∈ setB) (hne : b ≠ a) :
    f a a < f a b := by
  have ha1 : 0 ≤ a.1 := setA_x_nonneg ha
  have hca : c a = 1 := c_eq_one_of_x_nonneg ha1
  have hF_lt : F a a < F a b := by
    unfold F
    rw [hca]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_mul]
    by_cases hbu : 0 ≤ b.1
    · rw [c_eq_one_of_x_nonneg hbu, one_mul]
      have hdist : 0 < (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 := by
        by_contra hle
        push Not at hle
        have h1 : a.1 - b.1 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
        have h2 : a.2 - b.2 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
        exact hne (Prod.ext (by linarith) (by linarith))
      linarith
    · push Not at hbu
      have hcb : c b = 1 - b.1 ^ 2 / 2 := by
        unfold c
        have hmax : max (0 : ℝ) (-b.1) = -b.1 := max_eq_right (by linarith)
        rw [hmax]
        ring
      rw [hcb]
      have hh0 : 0 ≤ h a := h_nonneg a
      have hh1 : h a ≤ 1 := h_le_one ha
      have hbu2 : 0 < b.1 ^ 2 := sq_pos_of_neg hbu
      have hab : b.1 ^ 2 ≤ (a.1 - b.1) ^ 2 := by
        nlinarith [sq_nonneg a.1, mul_nonpos_of_nonneg_of_nonpos ha1 hbu.le]
      nlinarith [sq_nonneg (a.2 - b.2)]
  have hFb_pos : 0 < F a b := lt_of_le_of_lt (F_nonneg (setA_subset_setB ha)) hF_lt
  unfold f
  exact (ENNReal.ofReal_lt_ofReal_iff hFb_pos).mpr hF_lt

private def b0 : ℝ × ℝ := (-1, 0)

private lemma b0_mem_setB : b0 ∈ setB := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num [b0]

private lemma g_b0_eq {a : ℝ × ℝ} (ha : a ∈ setA) :
    f a b0 - f a a = ENNReal.ofReal ((a.1 + 1) ^ 2 + a.2 ^ 2 - h a / 2) := by
  have ha1 : 0 ≤ a.1 := setA_x_nonneg ha
  have hca : c a = 1 := c_eq_one_of_x_nonneg ha1
  have hcb0 : c b0 = 1 / 2 := by
    unfold c b0
    norm_num
  have hfaa : f a a = ENNReal.ofReal (h a) := by
    unfold f F
    rw [hca]
    simp
  have hfab0 : f a b0 = ENNReal.ofReal (h a / 2 + (a.1 + 1) ^ 2 + a.2 ^ 2) := by
    unfold f F
    rw [hcb0]
    congr 1
    simp [b0]
    ring
  rw [hfab0, hfaa, ← ENNReal.ofReal_sub _ (h_nonneg a)]
  congr 1
  ring

private lemma g_b0_no_min :
    ¬ ∃ a ∈ setA, ∀ a' ∈ setA, f a b0 - f a a ≤ f a' b0 - f a' a' := by
  rintro ⟨a, ha, hmin⟩
  set r : ℝ := (a.1 + 1) ^ 2 + a.2 ^ 2 - h a / 2
  have hr_gt : (1 : ℝ) / 2 < r := by
    by_cases hax : a.1 = 0
    · have hay : a.2 = 0 := setA_y_zero_of_x_zero ha hax
      have hha : h a = 0 := by unfold h; simp [hax]
      simp [r, hax, hay, hha]
      norm_num
    · have hax_pos : 0 < a.1 := lt_of_le_of_ne (setA_x_nonneg ha) (Ne.symm hax)
      have hha_le : h a ≤ 1 := h_le_one ha
      have : r = (a.1 + 1) ^ 2 + a.2 ^ 2 - h a / 2 := rfl
      nlinarith [sq_nonneg a.1, sq_nonneg a.2]
  set eps : ℝ := r - 1 / 2 with heps_def
  have heps : 0 < eps := sub_pos.mpr hr_gt
  set x' : ℝ := min 1 (eps / 5)
  have hx'_pos : 0 < x' := lt_min (by norm_num) (by linarith)
  have hx'_le1 : x' ≤ 1 := min_le_left _ _
  have hx'_le_eps : x' ≤ eps / 5 := min_le_right _ _
  have hrad_nn : 0 ≤ 2 * x' - x' ^ 2 := by nlinarith
  set y' : ℝ := Real.sqrt (2 * x' - x' ^ 2)
  set a' : ℝ × ℝ := (x', y')
  have hy'_sq : y' ^ 2 = 2 * x' - x' ^ 2 := Real.sq_sqrt hrad_nn
  have ha' : a' ∈ setA := by
    show (x' - 1) ^ 2 + y' ^ 2 ≤ 1
    rw [hy'_sq]
    nlinarith
  have hha' : h a' = 1 - x' / 2 := by
    unfold h
    simp only [a', not_le.mpr hx'_pos, ↓reduceIte, hy'_sq]
    field_simp [hx'_pos.ne']
  have hr'_eq : (a'.1 + 1) ^ 2 + a'.2 ^ 2 - h a' / 2 = 1 / 2 + 17 / 4 * x' := by
    simp only [a']
    rw [hy'_sq, hha']
    ring
  have hr'_lt : (a'.1 + 1) ^ 2 + a'.2 ^ 2 - h a' / 2 < r := by
    rw [hr'_eq]
    linarith [heps_def]
  have hr_pos : 0 < r := by linarith
  have hlt : f a' b0 - f a' a' < f a b0 - f a a := by
    rw [g_b0_eq ha', g_b0_eq ha]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hr'_lt
  exact not_lt_of_ge (hmin a' ha') hlt

end Mo371057Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371057.main) := by
  intro hmain
  have hres := hmain (ℝ × ℝ) Mo371057Disproof.setA Mo371057Disproof.setB Mo371057Disproof.f
    Mo371057Disproof.convex_setA Mo371057Disproof.isCompact_setA Mo371057Disproof.nonempty_setA
    Mo371057Disproof.convex_setB Mo371057Disproof.isCompact_setB Mo371057Disproof.setA_subset_setB
    (fun _ hb => Mo371057Disproof.lsc_f hb)
    (fun _ hb => Mo371057Disproof.convexOnENN_f hb)
    (fun a _ => Mo371057Disproof.continuousOn_f a)
    (fun _ ha _ hb hne => Mo371057Disproof.strict_min_f ha hb hne)
    Mo371057Disproof.b0 Mo371057Disproof.b0_mem_setB
  exact Mo371057Disproof.g_b0_no_min hres
