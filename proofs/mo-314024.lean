import OMAStatements.S_mo_314024

namespace OMA.P_mo_314024

section FM

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

lemma ereal_cases (x : EReal) : x = ⊥ ∨ (∃ r : ℝ, x = (r : EReal)) ∨ x = ⊤ := by
  induction x using EReal.rec with
  | bot => exact Or.inl rfl
  | coe r => exact Or.inr (Or.inl ⟨r, rfl⟩)
  | top => exact Or.inr (Or.inr rfl)

lemma ereal_cases' {x : EReal} (hx : x ≠ ⊥) : x = ⊤ ∨ ∃ r : ℝ, x = (r : EReal) := by
  rcases ereal_cases x with h | h | h
  · exact absurd h hx
  · exact Or.inr h
  · exact Or.inl h

/-- `f - b` is an affine minorant of `L`. -/
def Mino (L : E → EReal) (f : E →L[ℝ] ℝ) (b : ℝ) : Prop :=
  ∀ q, ((f q - b : ℝ) : EReal) ≤ L q

/-- the conjugate, as a supremum in `EReal` -/
noncomputable def conj (L : E → EReal) (f : E →L[ℝ] ℝ) : EReal :=
  ⨆ q : E, ((f q : ℝ) : EReal) - L q

/-- epigraph -/
def epi (L : E → EReal) : Set (E × ℝ) := {x | L x.1 ≤ (x.2 : EReal)}

lemma conj_le_of_mino {L : E → EReal} (hbot : ∀ q, L q ≠ ⊥) {f : E →L[ℝ] ℝ} {b : ℝ}
    (h : Mino L f b) : conj L f ≤ (b : EReal) := by
  refine iSup_le fun q => ?_
  have hq := h q
  rcases ereal_cases' (hbot q) with hL | ⟨r, hL⟩
  · rw [hL]; simp
  · rw [hL] at hq ⊢
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have := EReal.coe_le_coe_iff.1 hq
    linarith

lemma fy {L : E → EReal} (hbot : ∀ q, L q ≠ ⊥) (f : E →L[ℝ] ℝ) (p : E) :
    ((f p : ℝ) : EReal) - conj L f ≤ L p := by
  rcases ereal_cases' (hbot p) with hp | ⟨r, hp⟩
  · rw [hp]; exact le_top
  · have h1 : ((f p - r : ℝ) : EReal) ≤ conj L f := by
      have : ((f p : ℝ) : EReal) - L p ≤ conj L f :=
        le_iSup (fun q => ((f q : ℝ) : EReal) - L q) p
      rw [hp, ← EReal.coe_sub] at this
      exact this
    rcases ereal_cases (conj L f) with hc | ⟨s, hc⟩ | hc
    · rw [hc] at h1; exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)
    · rw [hc] at h1 ⊢; rw [hp]
      have := EReal.coe_le_coe_iff.1 h1
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    · rw [hc]; simp

lemma lower_of_mino {L : E → EReal} (hbot : ∀ q, L q ≠ ⊥) {f : E →L[ℝ] ℝ} {b : ℝ}
    (h : Mino L f b) (p : E) :
    ((f p - b : ℝ) : EReal) ≤ ((f p : ℝ) : EReal) - conj L f := by
  have h1 := conj_le_of_mino hbot h
  calc ((f p - b : ℝ) : EReal) = ((f p : ℝ) : EReal) - (b : EReal) := EReal.coe_sub _ _
    _ ≤ _ := EReal.sub_le_sub le_rfl h1

lemma epi_convex {L : E → EReal} (hbot : ∀ q, L q ≠ ⊥)
    (hconv : ∀ (p q : E) (t : ℝ), 0 < t → t < 1 →
      L (t • p + (1 - t) • q) ≤ (t : EReal) * L p + ((1 - t : ℝ) : EReal) * L q) :
    Convex ℝ (epi L) := by
  rintro ⟨p, r⟩ hp ⟨q, s⟩ hq a b ha hb hab
  simp only [epi, Set.mem_setOf_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hp hq ⊢
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hq
  · rcases hb.eq_or_lt with rfl | hb'
    · have ha1 : a = 1 := by linarith
      subst ha1
      simpa using hp
    · have hb2 : b = 1 - a := by linarith
      subst hb2
      refine (hconv p q a ha' (by linarith)).trans ?_
      have hp1 : L p ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hp
      have hq1 : L q ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hq
      rw [← EReal.coe_toReal hp1 (hbot p)] at hp ⊢
      rw [← EReal.coe_toReal hq1 (hbot q)] at hq ⊢
      have h1 := EReal.coe_le_coe_iff.1 hp
      have h2 := EReal.coe_le_coe_iff.1 hq
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith

lemma epi_closed {L : E → EReal}
    (hlsc : ∀ (p : E) (c : ℝ), (c : EReal) < L p →
      ∃ δ : ℝ, 0 < δ ∧ ∀ q : E, ‖q - p‖ < δ → (c : EReal) < L q) :
    IsClosed (epi L) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨p, a⟩ hx
  have hx' : (a : EReal) < L p := by
    simpa [epi, not_le] using hx
  obtain ⟨c, hac, hcL⟩ := EReal.lt_iff_exists_real_btwn.1 hx'
  obtain ⟨δ, hδ, hq⟩ := hlsc p c hcL
  refine ⟨Metric.ball p δ ×ˢ Set.Iio c, ?_, Metric.isOpen_ball.prod isOpen_Iio, ?_⟩
  · rintro ⟨q, r⟩ ⟨hq1, hr⟩
    simp only [Set.mem_compl_iff, epi, Set.mem_setOf_eq, not_le]
    have h1 := hq q (by simpa [dist_eq_norm] using hq1)
    have h2 : (r : EReal) < c := EReal.coe_lt_coe_iff.2 (Set.mem_Iio.1 hr)
    exact h2.trans h1
  · exact ⟨Metric.mem_ball_self hδ, Set.mem_Iio.2 (EReal.coe_lt_coe_iff.1 hac)⟩

lemma sep {L : E → EReal} (hconv' : Convex ℝ (epi L)) (hcl : IsClosed (epi L)) (p : E) (a : ℝ)
    (ha : (a : EReal) < L p) :
    ∃ (g : E →L[ℝ] ℝ) (l u : ℝ), (∀ q (r : ℝ), L q ≤ (r : EReal) → g q + l * r < u) ∧
      u < g p + l * a := by
  have hnot : ((p, a) : E × ℝ) ∉ epi L := by
    simpa [epi, not_le] using ha
  obtain ⟨φ, u, h1, h2⟩ := geometric_hahn_banach_closed_point hconv' hcl hnot
  have e : ∀ (q : E) (r : ℝ), φ (q, r) = φ (q, 0) + φ (0, 1) * r := by
    intro q r
    have : ((q, r) : E × ℝ) = (q, 0) + r • ((0 : E), (1 : ℝ)) := by ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul, mul_comm]
  refine ⟨φ.comp (ContinuousLinearMap.inl ℝ E ℝ), φ (0, 1), u, ?_, ?_⟩
  · intro q r hr
    have := h1 (q, r) hr
    rw [e] at this
    simpa using this
  · rw [e] at h2
    simpa using h2

lemma mino_of_neg {L : E → EReal} (hbot : ∀ q, L q ≠ ⊥) {g : E →L[ℝ] ℝ} {l u : ℝ} (hl : l < 0)
    (hS : ∀ q (r : ℝ), L q ≤ (r : EReal) → g q + l * r < u) :
    Mino L ((-l)⁻¹ • g) ((-l)⁻¹ * u) := by
  intro q
  rcases ereal_cases' (hbot q) with hq | ⟨r, hq⟩
  · rw [hq]; exact le_top
  · rw [hq]
    have h1 := hS q r (by rw [hq])
    rw [EReal.coe_le_coe_iff]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hl' : 0 < -l := by linarith
    rw [← mul_sub, inv_mul_le_iff₀ hl']
    linarith

lemma neg_case {L : E → EReal} (hbot : ∀ q, L q ≠ ⊥) {g : E →L[ℝ] ℝ} {l u : ℝ} {p : E} {a : ℝ}
    (hl : l < 0) (hS : ∀ q (r : ℝ), L q ≤ (r : EReal) → g q + l * r < u)
    (hu : u < g p + l * a) :
    ∃ (f : E →L[ℝ] ℝ) (b : ℝ), Mino L f b ∧ a < f p - b := by
  refine ⟨(-l)⁻¹ • g, (-l)⁻¹ * u, mino_of_neg hbot hl hS, ?_⟩
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [← mul_sub, lt_inv_mul_iff₀ (by linarith)]
  linarith

lemma mino_perturb {L : E → EReal} (hbot : ∀ q, L q ≠ ⊥) {f₀ g : E →L[ℝ] ℝ} {b₀ u t : ℝ}
    (ht : 0 ≤ t) (h₀ : Mino L f₀ b₀) (hS : ∀ q (r : ℝ), L q ≤ (r : EReal) → g q < u) :
    Mino L (f₀ + t • g) (b₀ + t * u) := by
  intro q
  rcases ereal_cases' (hbot q) with hq | ⟨r, hq⟩
  · rw [hq]; exact le_top
  · have h1 := h₀ q
    rw [hq] at h1 ⊢
    have h2 := hS q r (by rw [hq])
    rw [EReal.coe_le_coe_iff] at h1 ⊢
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg ht (sub_nonneg.2 h2.le)]

lemma exists_mino {L : E → EReal} (hbot : ∀ q, L q ≠ ⊥)
    (hconv' : Convex ℝ (epi L)) (hcl : IsClosed (epi L)) (p : E) (a : ℝ)
    (ha : (a : EReal) < L p) :
    ∃ (f : E →L[ℝ] ℝ) (b : ℝ), Mino L f b ∧ a < f p - b := by
  by_cases hdom : ∃ q₀, L q₀ ≠ ⊤
  · obtain ⟨q₀, hq₀⟩ := hdom
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, L q₀ = r₀ := (ereal_cases' (hbot q₀)).resolve_left hq₀
    obtain ⟨g₀, l₀, u₀, hS₀, hu₀⟩ := sep hconv' hcl q₀ (r₀ - 1)
      (by rw [hr₀]; exact EReal.coe_lt_coe_iff.2 (by linarith))
    have hl₀ : l₀ < 0 := by
      have := hS₀ q₀ r₀ (by rw [hr₀])
      nlinarith
    have hm₀ := mino_of_neg hbot hl₀ hS₀
    obtain ⟨g, l, u, hS, hu⟩ := sep hconv' hcl p a ha
    have hl : l ≤ 0 := by
      by_contra hpos
      replace hpos : 0 < l := not_le.1 hpos
      have hl0 : l ≠ 0 := hpos.ne'
      set K := (u - g q₀) / l + 1 with hK
      have h3 : l * K = u - g q₀ + l := by rw [hK]; field_simp
      have h1 := hS q₀ (max r₀ K)
        (by rw [hr₀]; exact EReal.coe_le_coe_iff.2 (le_max_left _ _))
      have h2 := mul_le_mul_of_nonneg_left (le_max_right r₀ K) hpos.le
      linarith
    rcases lt_or_eq_of_le hl with hl | hl
    · exact neg_case hbot hl hS hu
    · subst hl
      have hgS : ∀ q (r : ℝ), L q ≤ (r : EReal) → g q < u := by
        intro q r hr
        have := hS q r hr
        simpa using this
      have hgp : u < g p := by simpa using hu
      have hd : 0 < g p - u := by linarith
      set f₀ : E →L[ℝ] ℝ := (-l₀)⁻¹ • g₀ with hf₀
      set b₀ : ℝ := (-l₀)⁻¹ * u₀ with hb₀
      have ht : 0 ≤ |a - (f₀ p - b₀)| / (g p - u) + 1 := by positivity
      refine ⟨f₀ + (|a - (f₀ p - b₀)| / (g p - u) + 1) • g,
        b₀ + (|a - (f₀ p - b₀)| / (g p - u) + 1) * u, mino_perturb hbot ht hm₀ hgS, ?_⟩
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      have e : (|a - (f₀ p - b₀)| / (g p - u) + 1) * (g p - u) = |a - (f₀ p - b₀)| + (g p - u) := by
        field_simp
      nlinarith [le_abs_self (a - (f₀ p - b₀)), e]
  · simp only [not_exists, not_not] at hdom
    refine ⟨0, -a - 1, fun q => by rw [hdom q]; exact le_top, ?_⟩
    rw [ContinuousLinearMap.zero_apply]
    linarith

lemma fm_ge {L : E → EReal} (hbot : ∀ q, L q ≠ ⊥)
    (hconv : ∀ (p q : E) (t : ℝ), 0 < t → t < 1 →
      L (t • p + (1 - t) • q) ≤ (t : EReal) * L p + ((1 - t : ℝ) : EReal) * L q)
    (hlsc : ∀ (p : E) (c : ℝ), (c : EReal) < L p →
      ∃ δ : ℝ, 0 < δ ∧ ∀ q : E, ‖q - p‖ < δ → (c : EReal) < L q) (p : E) :
    L p ≤ ⨆ f : E →L[ℝ] ℝ, ((f p : ℝ) : EReal) - conj L f := by
  by_contra h
  replace h := not_le.1 h
  obtain ⟨a, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  obtain ⟨f, b, hm, hab⟩ := exists_mino hbot (epi_convex hbot hconv) (epi_closed hlsc) p a h2
  have h3 := lower_of_mino hbot hm p
  have h4 : ((f p : ℝ) : EReal) - conj L f ≤ ⨆ f : E →L[ℝ] ℝ, ((f p : ℝ) : EReal) - conj L f :=
    le_iSup (fun f : E →L[ℝ] ℝ => ((f p : ℝ) : EReal) - conj L f) f
  have h5 : (a : EReal) < ((f p - b : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 hab
  exact absurd (lt_of_lt_of_le h5 (h3.trans h4)) (not_lt.2 h1.le)

end FM
section TV

open MeasureTheory OMA.S_mo_314024

variable {α : Type*} [MeasurableSpace α]

lemma tvNorm_eq (p : SignedMeasure α) : tvNorm p = (p.variation Set.univ).toReal := by
  unfold tvNorm
  rw [SignedMeasure.totalVariation_eq_variation]

lemma tvNorm_zero : tvNorm (0 : SignedMeasure α) = 0 := by
  simp [tvNorm, SignedMeasure.totalVariation_zero]

lemma tvNorm_neg (p : SignedMeasure α) : tvNorm (-p) = tvNorm p := by
  simp [tvNorm, SignedMeasure.totalVariation_neg]

lemma variation_univ_ne_top (p : SignedMeasure α) : p.variation Set.univ ≠ ⊤ := by
  rw [← SignedMeasure.totalVariation_eq_variation]
  exact measure_ne_top _ _

lemma tvNorm_add_le (p q : SignedMeasure α) : tvNorm (p + q) ≤ tvNorm p + tvNorm q := by
  have h : (p + q).variation Set.univ ≤ p.variation Set.univ + q.variation Set.univ := by
    have := VectorMeasure.variation_add_le (μ := p) (ν := q) Set.univ
    simpa using this
  have hp := variation_univ_ne_top p
  have hq := variation_univ_ne_top q
  rw [tvNorm_eq, tvNorm_eq, tvNorm_eq, ← ENNReal.toReal_add hp hq]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hp, hq⟩) h

lemma tvNorm_smul (c : ℝ) (p : SignedMeasure α) : tvNorm (c • p) = |c| * tvNorm p := by
  rw [tvNorm_eq, tvNorm_eq, VectorMeasure.variation_smul]
  simp

/-- the total variation norm as an additive group seminorm -/
noncomputable def tvAddGroupSeminorm : AddGroupSeminorm (SignedMeasure α) where
  toFun := tvNorm
  map_zero' := tvNorm_zero
  add_le' := tvNorm_add_le
  neg' := tvNorm_neg

noncomputable instance instSeminormedTV : SeminormedAddCommGroup (SignedMeasure α) :=
  tvAddGroupSeminorm.toSeminormedAddCommGroup

lemma norm_eq_tvNorm (p : SignedMeasure α) : ‖p‖ = tvNorm p := rfl

noncomputable instance instNormedSpaceTV : NormedSpace ℝ (SignedMeasure α) where
  norm_smul_le c p := by
    rw [norm_eq_tvNorm, norm_eq_tvNorm, tvNorm_smul, Real.norm_eq_abs]

theorem fm_signed (L : SignedMeasure α → EReal) (hbot : ∀ p, L p ≠ ⊥)
    (hconv : IsConvexFunctional L) (hlsc : IsLowerSemicontinuousTV L) (p : SignedMeasure α) :
    L p = ⨆ f : {f : SignedMeasure α →ₗ[ℝ] ℝ // IsBoundedLinear f},
      (((f : SignedMeasure α →ₗ[ℝ] ℝ) p : ℝ) : EReal) - legendre L f := by
  apply le_antisymm
  · refine (fm_ge (E := SignedMeasure α) hbot hconv hlsc p).trans (iSup_le fun f => ?_)
    have hb : IsBoundedLinear f.toLinearMap := ⟨‖f‖, fun q => by
      have := f.le_opNorm q
      simpa [Real.norm_eq_abs, norm_eq_tvNorm] using this⟩
    exact le_iSup (fun g : {g : SignedMeasure α →ₗ[ℝ] ℝ // IsBoundedLinear g} =>
      (((g : SignedMeasure α →ₗ[ℝ] ℝ) p : ℝ) : EReal) - legendre L g) ⟨f.toLinearMap, hb⟩
  · refine iSup_le fun g => ?_
    obtain ⟨C, hC⟩ := g.2
    let f : SignedMeasure α →L[ℝ] ℝ := LinearMap.mkContinuous g.1 C (fun q => by
      simpa [Real.norm_eq_abs, norm_eq_tvNorm] using hC q)
    exact fy hbot f p

end TV

end OMA.P_mo_314024

theorem OMA.solution : type_of% @OMA.S_mo_314024.main := by
  intro n X _ L hbot hconv hlsc p
  exact OMA.P_mo_314024.fm_signed L hbot hconv hlsc p
