import OMAStatements.S_oeis_a284849

namespace OMA.S_oeis_a284849

open Complex Real Polynomial MeasureTheory Metric Filter Topology
open scoped Real BigOperators

section Rouche

private lemma circleIntegral_logDeriv_eq_of_norm_sub_lt {c : ℂ} {R : ℝ} (hR : 0 < R)
    {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hdom : ∀ z ∈ sphere c R, ‖F z - G z‖ < ‖G z‖) :
    (∮ z in C(c, R), deriv F z / F z) = ∮ z in C(c, R), deriv G z / G z := by
  have hG_ne : ∀ z ∈ sphere c R, G z ≠ 0 := by
    intro z hz h0
    have hlt := hdom z hz
    rw [h0, norm_zero] at hlt
    exact not_lt_of_ge (norm_nonneg _) hlt
  have hF_ne : ∀ z ∈ sphere c R, F z ≠ 0 := by
    intro z hz h0
    have hlt := hdom z hz
    rw [h0, zero_sub, norm_neg] at hlt
    exact lt_irrefl _ hlt
  have hslit : ∀ z ∈ sphere c R, F z / G z ∈ Complex.slitPlane := by
    intro z hz
    have hGz := hG_ne z hz
    have hlt : ‖F z / G z - 1‖ < 1 := by
      have h1 : F z / G z - 1 = (F z - G z) / G z := by field_simp
      rw [h1, norm_div, div_lt_one (norm_pos_iff.mpr hGz)]
      exact hdom z hz
    left
    have hre : ((F z / G z - 1).re) ≥ -‖F z / G z - 1‖ := by
      have := Complex.abs_re_le_norm (F z / G z - 1)
      linarith [neg_abs_le (F z / G z - 1).re]
    simp only [sub_re, one_re] at hre
    linarith
  have hmem : ∀ θ : ℝ, circleMap c R θ ∈ sphere c R := fun θ => circleMap_mem_sphere c hR.le θ
  have hF' : Continuous (deriv F) := hF.deriv.continuous
  have hG' : Continuous (deriv G) := hG.deriv.continuous
  have hderiv_log : ∀ θ : ℝ,
      HasDerivAt (fun t : ℝ => Complex.log (F (circleMap c R t) / G (circleMap c R t)))
        (deriv (circleMap c R) θ *
          (deriv F (circleMap c R θ) / F (circleMap c R θ) -
           deriv G (circleMap c R θ) / G (circleMap c R θ))) θ := by
    intro θ
    set z := circleMap c R θ
    have hz : z ∈ sphere c R := hmem θ
    have hFz : F z ≠ 0 := hF_ne z hz
    have hGz : G z ≠ 0 := hG_ne z hz
    have hγ : HasDerivAt (circleMap c R) (deriv (circleMap c R) θ) θ :=
      (hasDerivAt_circleMap c R θ).deriv ▸ hasDerivAt_circleMap c R θ
    have hFγ : HasDerivAt (fun t : ℝ => F (circleMap c R t))
        (deriv (circleMap c R) θ * deriv F z) θ := by
      have h := (hF z).hasDerivAt.scomp θ hγ
      rw [smul_eq_mul] at h
      exact h
    have hGγ : HasDerivAt (fun t : ℝ => G (circleMap c R t))
        (deriv (circleMap c R) θ * deriv G z) θ := by
      have h := (hG z).hasDerivAt.scomp θ hγ
      rw [smul_eq_mul] at h
      exact h
    have hdiv : HasDerivAt (fun t : ℝ => F (circleMap c R t) / G (circleMap c R t))
        (((deriv (circleMap c R) θ * deriv F z) * G z -
          F z * (deriv (circleMap c R) θ * deriv G z)) / G z ^ 2) θ :=
      hFγ.fun_div hGγ hGz
    have hlog := (Complex.hasDerivAt_log (hslit z hz)).scomp θ hdiv
    have heq : (((deriv (circleMap c R) θ * deriv F z) * G z -
          F z * (deriv (circleMap c R) θ * deriv G z)) / G z ^ 2) * (F z / G z)⁻¹ =
        deriv (circleMap c R) θ * (deriv F z / F z - deriv G z / G z) := by
      field_simp
    rw [smul_eq_mul, heq] at hlog
    exact hlog
  have hcont_F : Continuous (fun θ : ℝ =>
      deriv (circleMap c R) θ * (deriv F (circleMap c R θ) / F (circleMap c R θ))) := by
    have hγ' : Continuous (deriv (circleMap c R)) := by
      have : deriv (circleMap c R) = fun θ => circleMap 0 R θ * I := by
        ext θ; exact deriv_circleMap c R θ
      rw [this]
      exact (continuous_circleMap 0 R).mul continuous_const
    exact hγ'.mul ((hF'.comp (continuous_circleMap c R)).div
      (hF.continuous.comp (continuous_circleMap c R)) (fun θ => hF_ne _ (hmem θ)))
  have hcont_G : Continuous (fun θ : ℝ =>
      deriv (circleMap c R) θ * (deriv G (circleMap c R θ) / G (circleMap c R θ))) := by
    have hγ' : Continuous (deriv (circleMap c R)) := by
      have : deriv (circleMap c R) = fun θ => circleMap 0 R θ * I := by
        ext θ; exact deriv_circleMap c R θ
      rw [this]
      exact (continuous_circleMap 0 R).mul continuous_const
    exact hγ'.mul ((hG'.comp (continuous_circleMap c R)).div
      (hG.continuous.comp (continuous_circleMap c R)) (fun θ => hG_ne _ (hmem θ)))
  have hsub_int : ∫ θ in (0 : ℝ)..(2 * π),
      deriv (circleMap c R) θ *
        (deriv F (circleMap c R θ) / F (circleMap c R θ) -
         deriv G (circleMap c R θ) / G (circleMap c R θ)) = 0 := by
    have hcont_sub : Continuous (fun θ : ℝ =>
        deriv (circleMap c R) θ *
          (deriv F (circleMap c R θ) / F (circleMap c R θ) -
           deriv G (circleMap c R θ) / G (circleMap c R θ))) := by
      have heq : (fun θ : ℝ =>
          deriv (circleMap c R) θ *
            (deriv F (circleMap c R θ) / F (circleMap c R θ) -
             deriv G (circleMap c R θ) / G (circleMap c R θ))) =
          fun θ =>
            deriv (circleMap c R) θ * (deriv F (circleMap c R θ) / F (circleMap c R θ)) -
            deriv (circleMap c R) θ * (deriv G (circleMap c R θ) / G (circleMap c R θ)) := by
        ext θ; ring
      rw [heq]
      exact hcont_F.sub hcont_G
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv_log θ)
      (hcont_sub.intervalIntegrable _ _)]
    have hper : circleMap c R (2 * π) = circleMap c R 0 := by
      simpa using periodic_circleMap c R 0
    rw [hper, sub_self]
  simp only [circleIntegral, smul_eq_mul]
  have hsplit : (∫ θ in (0 : ℝ)..(2 * π),
      deriv (circleMap c R) θ * (deriv F (circleMap c R θ) / F (circleMap c R θ))) -
      (∫ θ in (0 : ℝ)..(2 * π),
      deriv (circleMap c R) θ * (deriv G (circleMap c R θ) / G (circleMap c R θ))) = 0 := by
    rw [← intervalIntegral.integral_sub (hcont_F.intervalIntegrable _ _) (hcont_G.intervalIntegrable _ _)]
    simpa [mul_sub] using hsub_int
  exact sub_eq_zero.mp hsplit

private lemma circleIntegral_sub_inv_eq_zero_of_out {c r : ℂ} {R : ℝ} (hR : 0 < R)
    (hr : R < ‖r - c‖) :
    (∮ z in C(c, R), (z - r)⁻¹) = 0 := by
  have hne : ∀ z ∈ closedBall c R, z - r ≠ 0 := by
    intro z hz h0
    have hzr : z = r := sub_eq_zero.mp h0
    rw [hzr, mem_closedBall, dist_eq_norm] at hz
    linarith
  have hdiff : DifferentiableOn ℂ (fun z => (z - r)⁻¹) (closedBall c R) := by
    intro z hz
    exact ((differentiableAt_id.sub (differentiableAt_const r)).inv (hne z hz)).differentiableWithinAt
  have hdc : DiffContOnCl ℂ (fun z => (z - r)⁻¹) (ball c R) :=
    ⟨hdiff.mono ball_subset_closedBall, by rw [closure_ball c hR.ne']; exact hdiff.continuousOn⟩
  exact hdc.circleIntegral_eq_zero hR.le

private lemma hasDerivAt_multiset_prod_sub (s : Multiset ℂ) (a z : ℂ) :
    HasDerivAt (fun w => a * (s.map (fun r => w - r)).prod)
      (a * (s.map (fun r => (s.erase r |>.map (fun r' => z - r')).prod)).sum) z := by
  induction s using Multiset.induction_on with
  | empty =>
    simpa using hasDerivAt_const z a
  | cons b s ih =>
    have hfun : (fun w => a * ((b ::ₘ s).map (fun r => w - r)).prod) =
        fun w => (w - b) * (a * (s.map (fun r => w - r)).prod) := by
      ext w; simp [Multiset.map_cons, Multiset.prod_cons]; ring
    rw [hfun]
    have h1 : HasDerivAt (fun w : ℂ => w - b) 1 z := by
      simpa using (hasDerivAt_id z).fun_sub (hasDerivAt_const z b)
    have hmul := h1.fun_mul ih
    have heq : 1 * (a * (s.map (fun r => z - r)).prod) +
        (z - b) * (a * (s.map (fun r => ((s.erase r).map (fun r' => z - r')).prod)).sum) =
        a * (((b ::ₘ s).map (fun r => (((b ::ₘ s).erase r).map (fun r' => z - r')).prod)).sum) := by
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
      have hterm : (s.map (fun r => (((b ::ₘ s).erase r).map (fun r' => z - r')).prod)).sum =
          (z - b) * (s.map (fun r => ((s.erase r).map (fun r' => z - r')).prod)).sum := by
        rw [← Multiset.sum_map_mul_left]
        congr 1
        refine Multiset.map_congr rfl fun r hr => ?_
        by_cases hrb : r = b
        · subst hrb
          rw [Multiset.erase_cons_head, ← Multiset.prod_cons, ← Multiset.map_cons]
          congr 2
          exact (Multiset.cons_erase hr).symm
        · rw [Multiset.erase_cons_tail _ (Ne.symm hrb), Multiset.map_cons, Multiset.prod_cons]
      rw [hterm]
      ring
    rwa [heq] at hmul

private lemma logDeriv_poly_eq_sum_roots (P : ℂ[X]) (hP : P ≠ 0) {z : ℂ} (hz : P.eval z ≠ 0) :
    deriv (fun w => P.eval w) z / P.eval z = (P.roots.map (fun r => (z - r)⁻¹)).sum := by
  have hsplit : P = C P.leadingCoeff * (P.roots.map (fun r => X - C r)).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.splits P).natDegree_eq_card_roots.symm).symm
  have heval_fn : (fun w => P.eval w) =
      fun w => P.leadingCoeff * (P.roots.map (fun r => w - r)).prod := by
    ext w
    conv_lhs => rw [hsplit]
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map]
  have heval_z : P.eval z = P.leadingCoeff * (P.roots.map (fun r => z - r)).prod :=
    congr_fun heval_fn z
  rw [heval_fn, heval_z]
  have hd := (hasDerivAt_multiset_prod_sub P.roots P.leadingCoeff z).deriv
  rw [hd]
  have ha : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hprod_ne : (P.roots.map (fun r => z - r)).prod ≠ 0 := by
    rw [heval_z] at hz
    exact right_ne_zero_of_mul hz
  have hmul : (P.leadingCoeff * (P.roots.map (fun r => ((P.roots.erase r).map (fun r' => z - r')).prod)).sum) /
      (P.leadingCoeff * (P.roots.map (fun r => z - r)).prod) =
      ((P.roots.map (fun r => ((P.roots.erase r).map (fun r' => z - r')).prod)).sum) /
      (P.roots.map (fun r => z - r)).prod := by
    exact mul_div_mul_left _ _ ha
  rw [hmul, div_eq_mul_inv, ← Multiset.sum_map_mul_right]
  congr 1
  refine Multiset.map_congr rfl fun r hr => ?_
  have hsplit_r : (P.roots.map (fun r' => z - r')).prod =
      (z - r) * ((P.roots.erase r).map (fun r' => z - r')).prod := by
    conv_lhs => rw [← Multiset.cons_erase hr, Multiset.map_cons, Multiset.prod_cons]
  have hzr : z - r ≠ 0 := by
    rw [hsplit_r] at hprod_ne
    exact left_ne_zero_of_mul hprod_ne
  have herase_ne : ((P.roots.erase r).map (fun r' => z - r')).prod ≠ 0 := by
    rw [hsplit_r] at hprod_ne
    exact right_ne_zero_of_mul hprod_ne
  rw [hsplit_r]
  field_simp

private lemma circleIntegral_multiset_sum {c : ℂ} {R : ℝ} (s : Multiset ℂ)
    (f : ℂ → ℂ → ℂ) (hf : ∀ r ∈ s, CircleIntegrable (f r) c R) :
    (∮ z in C(c, R), (s.map (fun r => f r z)).sum) =
      (s.map (fun r => ∮ z in C(c, R), f r z)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [circleIntegral]
  | cons z₀ s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have ha : CircleIntegrable (f z₀) c R := hf z₀ (Multiset.mem_cons_self z₀ s)
    have hs : ∀ r ∈ s, CircleIntegrable (f r) c R := fun r hr =>
      hf r (Multiset.mem_cons_of_mem hr)
    have hsum_int : ∀ t : Multiset ℂ, (∀ r ∈ t, CircleIntegrable (f r) c R) →
        CircleIntegrable (fun z => (t.map (fun r => f r z)).sum) c R := by
      intro t ht
      induction t using Multiset.induction_on with
      | empty => simpa using (continuousOn_const (c := (0 : ℂ))).circleIntegrable' (c := c) (R := R)
      | cons b t iht =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        exact (ht b (Multiset.mem_cons_self b t)).add
          (iht (fun r hr => ht r (Multiset.mem_cons_of_mem hr)))
    rw [circleIntegral.integral_add ha (hsum_int s hs), ih hs]

private lemma circleIntegral_logDeriv_poly {c : ℂ} {R : ℝ} (hR : 0 < R)
    (P : ℂ[X]) (hP : P ≠ 0) (hP_ne : ∀ z ∈ sphere c R, P.eval z ≠ 0) :
    (∮ z in C(c, R), deriv (fun w => P.eval w) z / P.eval z) =
      ((P.roots.filter (fun r => ‖r - c‖ < R)).card : ℂ) * (2 * π * I) := by
  have hcongr : (∮ z in C(c, R), deriv (fun w => P.eval w) z / P.eval z) =
      ∮ z in C(c, R), (P.roots.map (fun r => (z - r)⁻¹)).sum := by
    refine circleIntegral.integral_congr hR.le fun z hz => ?_
    exact logDeriv_poly_eq_sum_roots P hP (hP_ne z hz)
  rw [hcongr]
  have hr_ne : ∀ r ∈ P.roots, ‖r - c‖ ≠ R := by
    intro r hr hnorm
    have hmem : r ∈ sphere c R := by rw [mem_sphere, dist_eq_norm]; exact hnorm
    exact hP_ne r hmem ((Polynomial.mem_roots hP).mp hr)
  have hint : ∀ r ∈ P.roots, CircleIntegrable (fun z => (z - r)⁻¹) c R := by
    intro r hr
    have hcont : ContinuousOn (fun z => (z - r)⁻¹) (sphere c R) := by
      refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_
      intro z hz h0
      have hzr : z = r := sub_eq_zero.mp h0
      rw [hzr, mem_sphere, dist_eq_norm] at hz
      exact hr_ne r hr hz
    exact hcont.circleIntegrable hR.le
  rw [circleIntegral_multiset_sum P.roots (fun r z => (z - r)⁻¹) hint]
  have hmap : P.roots.map (fun r => ∮ z in C(c, R), (z - r)⁻¹) =
      P.roots.map (fun r => if ‖r - c‖ < R then (2 * π * I : ℂ) else 0) := by
    refine Multiset.map_congr rfl fun r hr => ?_
    split_ifs with hlt
    · exact circleIntegral.integral_sub_inv_of_mem_ball (by rw [mem_ball, dist_eq_norm]; exact hlt)
    · have hgt : R < ‖r - c‖ := lt_of_le_of_ne (not_lt.mp hlt) (hr_ne r hr).symm
      exact circleIntegral_sub_inv_eq_zero_of_out hR hgt
  rw [hmap]
  clear hcongr hr_ne hint hmap hP hP_ne
  induction P.roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
    split_ifs <;> simp [ih] <;> ring

private lemma peel_simple_zeros {c : ℂ} {R : ℝ} (S : Finset ℂ) :
    ∀ G : ℂ → ℂ, Differentiable ℂ G →
      (∀ r ∈ S, r ∈ closedBall c R) →
      (∀ z ∈ closedBall c R, G z = 0 ↔ z ∈ S) →
      (∀ r ∈ S, deriv G r ≠ 0) →
      ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
        (∀ z, G z = (∏ r ∈ S, (z - r)) * h z) ∧
        (∀ z ∈ closedBall c R, h z ≠ 0) := by
  induction S using Finset.induction_on with
  | empty =>
    intro G hG _ hzero _
    refine ⟨G, hG, fun z => by simp, fun z hz h0 => ?_⟩
    have := (hzero z hz).mp h0
    simp at this
  | insert z₀ s ha ih =>
    intro G hG hS hzero hderiv
    set G₁ : ℂ → ℂ := dslope G z₀
    have ha_mem : z₀ ∈ closedBall c R := hS z₀ (Finset.mem_insert_self z₀ s)
    have hGa : G z₀ = 0 := (hzero z₀ ha_mem).mpr (Finset.mem_insert_self z₀ s)
    have hG₁_diff : Differentiable ℂ G₁ := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hG.differentiableOn
    have hG_eq : ∀ z, G z = (z - z₀) * G₁ z := by
      intro z
      have := sub_smul_dslope G z₀ z
      simp only [hGa, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hG₁_zero : ∀ z ∈ closedBall c R, G₁ z = 0 ↔ z ∈ s := by
      intro z hz
      by_cases hza : z = z₀
      · subst hza
        simp only [G₁, dslope_same, ha, iff_false]
        exact hderiv z (Finset.mem_insert_self z s)
      · have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hza
        constructor
        · intro h0
          have hGz : G z = 0 := by rw [hG_eq z, h0, mul_zero]
          have hmem := (hzero z hz).mp hGz
          exact (Finset.mem_insert.mp hmem).resolve_left hza
        · intro hmem
          have hGz : G z = 0 := (hzero z hz).mpr (Finset.mem_insert_of_mem hmem)
          rw [hG_eq z] at hGz
          exact (mul_eq_zero.mp hGz).resolve_left hsub
    have hG₁_deriv : ∀ r ∈ s, deriv G₁ r ≠ 0 := by
      intro r hr
      have hra : r ≠ z₀ := fun h => ha (h ▸ hr)
      have hG₁r : G₁ r = 0 := (hG₁_zero r (hS r (Finset.mem_insert_of_mem hr))).mpr hr
      have hd : HasDerivAt G ((r - z₀) * deriv G₁ r) r := by
        have hfun : G = fun z => (z - z₀) * G₁ z := funext hG_eq
        rw [hfun]
        have h1 : HasDerivAt (fun z : ℂ => z - z₀) 1 r := by
          simpa using (hasDerivAt_id r).fun_sub (hasDerivAt_const r z₀)
        have h2 := (hG₁_diff r).hasDerivAt
        have hmul := h1.fun_mul h2
        have hval : 1 * G₁ r + (r - z₀) * deriv G₁ r = (r - z₀) * deriv G₁ r := by
          rw [hG₁r, mul_zero, zero_add]
        rwa [hval] at hmul
      have hdG : deriv G r = (r - z₀) * deriv G₁ r := hd.deriv
      intro h0
      rw [h0, mul_zero] at hdG
      exact hderiv r (Finset.mem_insert_of_mem hr) hdG
    obtain ⟨h, hh_diff, hh_eq, hh_ne⟩ :=
      ih G₁ hG₁_diff (fun r hr => hS r (Finset.mem_insert_of_mem hr)) hG₁_zero hG₁_deriv
    refine ⟨h, hh_diff, fun z => ?_, hh_ne⟩
    rw [hG_eq z, hh_eq z, Finset.prod_insert ha, mul_assoc]

private lemma circleIntegral_logDeriv_of_simple_zeros {c : ℂ} {R : ℝ} (hR : 0 < R)
    (S : Finset ℂ) (G : ℂ → ℂ) (hG : Differentiable ℂ G)
    (hS : ∀ r ∈ S, r ∈ ball c R)
    (hzero : ∀ z ∈ closedBall c R, G z = 0 ↔ z ∈ S)
    (hderiv : ∀ r ∈ S, deriv G r ≠ 0) :
    (∮ z in C(c, R), deriv G z / G z) = (S.card : ℂ) * (2 * π * I) := by
  obtain ⟨h, hh_diff, hh_eq, hh_ne⟩ :=
    peel_simple_zeros S G hG (fun r hr => ball_subset_closedBall (hS r hr)) hzero hderiv
  let P : ℂ[X] := ∏ r ∈ S, (X - C r)
  have hP_eval : ∀ z, P.eval z = ∏ r ∈ S, (z - r) := by
    intro z
    simp [P, Polynomial.eval_prod]
  have hP_ne0 : P ≠ 0 := by
    intro h0
    have h1 := congr_arg (Polynomial.eval (c + (R + 1 : ℝ))) h0
    rw [Polynomial.eval_zero, hP_eval] at h1
    obtain ⟨r, hr, hzr⟩ := Finset.prod_eq_zero_iff.mp h1
    have hr_ball := hS r hr
    rw [mem_ball, dist_eq_norm] at hr_ball
    have heq : r - c = (R + 1 : ℝ) := by
      have hsub : c + (R + 1 : ℝ) = r := sub_eq_zero.mp hzr
      rw [← hsub]; ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hr_ball
    linarith
  have hP_roots : P.roots = S.val := by
    have h1 : P = (S.val.map (fun r => X - C r)).prod := rfl
    rw [h1, Polynomial.roots_multiset_prod_X_sub_C]
  have hP_sphere_ne : ∀ z ∈ sphere c R, P.eval z ≠ 0 := by
    intro z hz h0
    have hGz : G z = 0 := by rw [hh_eq z, ← hP_eval z, h0, zero_mul]
    have hmem : z ∈ S := (hzero z (sphere_subset_closedBall hz)).mp hGz
    have hball := hS z hmem
    rw [mem_sphere, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm] at hball
    linarith
  have hG_logDeriv : ∀ z ∈ sphere c R,
      deriv G z / G z = deriv (fun w => P.eval w) z / P.eval z + deriv h z / h z := by
    intro z hz
    have hPz : P.eval z ≠ 0 := hP_sphere_ne z hz
    have hhz : h z ≠ 0 := hh_ne z (sphere_subset_closedBall hz)
    have hPdiff : Differentiable ℂ (fun w => P.eval w) := P.differentiable
    have hG_eq : G = fun w => P.eval w * h w := by ext w; rw [hh_eq w, hP_eval w]
    have hd : HasDerivAt G (deriv (fun w => P.eval w) z * h z + P.eval z * deriv h z) z := by
      rw [hG_eq]
      exact (hPdiff z).hasDerivAt.mul (hh_diff z).hasDerivAt
    rw [hd.deriv, hG_eq]
    dsimp only
    field_simp
  have hcongr : (∮ z in C(c, R), deriv G z / G z) =
      ∮ z in C(c, R), (deriv (fun w => P.eval w) z / P.eval z + deriv h z / h z) :=
    circleIntegral.integral_congr hR.le hG_logDeriv
  rw [hcongr]
  have hP_int : CircleIntegrable (fun z => deriv (fun w => P.eval w) z / P.eval z) c R := by
    have hcont : ContinuousOn (fun z => deriv (fun w => P.eval w) z / P.eval z) (sphere c R) :=
      (P.differentiable.deriv.continuous.continuousOn).div
        P.differentiable.continuous.continuousOn hP_sphere_ne
    exact hcont.circleIntegrable hR.le
  have hh_diff_on : DifferentiableOn ℂ (fun z => deriv h z / h z) (closedBall c R) := by
    intro z hz
    exact ((hh_diff.deriv z).div (hh_diff z) (hh_ne z hz)).differentiableWithinAt
  have hh_int : CircleIntegrable (fun z => deriv h z / h z) c R :=
    (hh_diff_on.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR.le
  rw [circleIntegral.integral_add hP_int hh_int]
  have hh_zero : (∮ z in C(c, R), deriv h z / h z) = 0 := by
    have hdc : DiffContOnCl ℂ (fun z => deriv h z / h z) (ball c R) :=
      ⟨hh_diff_on.mono ball_subset_closedBall, by rw [closure_ball c hR.ne']; exact hh_diff_on.continuousOn⟩
    exact hdc.circleIntegral_eq_zero hR.le
  rw [hh_zero, add_zero, circleIntegral_logDeriv_poly hR P hP_ne0 hP_sphere_ne, hP_roots]
  have hfilt : S.val.filter (fun r => ‖r - c‖ < R) = S.val := by
    rw [Multiset.filter_eq_self]
    intro r hr
    have := hS r hr
    rwa [mem_ball, dist_eq_norm] at this
  rw [hfilt]
  rfl

private lemma poly_roots_card_eq_of_approx {c : ℂ} {R : ℝ} (hR : 0 < R)
    (P : ℂ[X]) (hP : P ≠ 0) (K : ℂ) (hK : K ≠ 0)
    (G : ℂ → ℂ) (hG : Differentiable ℂ G)
    (S : Finset ℂ) (hS : ∀ r ∈ S, r ∈ ball c R)
    (hzero : ∀ z ∈ closedBall c R, G z = 0 ↔ z ∈ S)
    (hderiv : ∀ r ∈ S, deriv G r ≠ 0)
    (hdom : ∀ z ∈ sphere c R, ‖K * P.eval z - G z‖ < ‖G z‖) :
    (P.roots.filter (fun r => ‖r - c‖ < R)).card = S.card := by
  let F : ℂ → ℂ := fun z => K * P.eval z
  have hF_diff : Differentiable ℂ F := (differentiable_const K).mul P.differentiable
  have heq_int := circleIntegral_logDeriv_eq_of_norm_sub_lt hR hF_diff hG hdom
  have hF_ne : ∀ z ∈ sphere c R, F z ≠ 0 := by
    intro z hz h0
    have hlt := hdom z hz
    change ‖F z - G z‖ < ‖G z‖ at hlt
    rw [h0, zero_sub, norm_neg] at hlt
    exact lt_irrefl _ hlt
  have hP_ne : ∀ z ∈ sphere c R, P.eval z ≠ 0 := by
    intro z hz h0
    exact hF_ne z hz (by simp [F, h0])
  have hF_log : ∀ z ∈ sphere c R,
      deriv F z / F z = deriv (fun w => P.eval w) z / P.eval z := by
    intro z hz
    have hd : HasDerivAt F (K * deriv (fun w => P.eval w) z) z :=
      (P.differentiable z).hasDerivAt.const_mul K
    rw [hd.deriv]
    dsimp only [F]
    exact mul_div_mul_left _ _ hK
  rw [circleIntegral.integral_congr hR.le hF_log,
    circleIntegral_logDeriv_poly hR P hP hP_ne,
    circleIntegral_logDeriv_of_simple_zeros hR S G hG hS hzero hderiv] at heq_int
  have h2piI : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcast : ((P.roots.filter (fun r => ‖r - c‖ < R)).card : ℂ) = (S.card : ℂ) :=
    mul_right_cancel₀ h2piI heq_int
  exact Nat.cast_injective hcast

end Rouche

section TrigBounds

private lemma norm_cos_sq (z : ℂ) :
    ‖Complex.cos z‖ ^ 2 = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have hcos : Complex.cos z =
      ((Real.cos z.re * Real.cosh z.im : ℝ) : ℂ) - ((Real.sin z.re * Real.sinh z.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_cosh, Complex.ofReal_sinh]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, hcos]
  simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    sub_zero, sub_im, mul_im, add_zero, zero_sub]
  have h1 := Real.cosh_sq z.im
  have h2 := Real.sin_sq_add_cos_sq z.re
  nlinarith

private lemma norm_sin_sq (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have hsin : Complex.sin z =
      ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) + ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_cosh, Complex.ofReal_sinh]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, hsin]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  have h1 := Real.cosh_sq z.im
  have h2 := Real.sin_sq_add_cos_sq z.re
  nlinarith

private lemma le_sinh_of_nonneg {y : ℝ} (hy : 0 ≤ y) : y ≤ Real.sinh y := by
  have hmono : MonotoneOn (fun t : ℝ => Real.sinh t - t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · exact ((Real.differentiable_sinh.sub differentiable_id).differentiableOn)
    · intro x _
      have hd : HasDerivAt (fun t : ℝ => Real.sinh t - t) (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).fun_sub (hasDerivAt_id x)
      rw [hd.deriv]
      linarith [Real.one_le_cosh x]
  have h := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hy hy
  simp only [Real.sinh_zero, sub_self] at h
  linarith

private lemma abs_le_abs_sinh (y : ℝ) : |y| ≤ |Real.sinh y| := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (le_trans hy (le_sinh_of_nonneg hy))]
    exact le_sinh_of_nonneg hy
  · have hny : 0 ≤ -y := neg_nonneg.mpr hy
    have h := le_sinh_of_nonneg hny
    rw [Real.sinh_neg] at h
    rw [abs_of_nonpos hy, abs_of_nonpos (by linarith)]
    linarith

private lemma abs_cos_re_le_norm_cos (z : ℂ) : |Real.cos z.re| ≤ ‖Complex.cos z‖ := by
  have h := norm_cos_sq z
  have hsq : Real.cos z.re ^ 2 ≤ ‖Complex.cos z‖ ^ 2 := by nlinarith [sq_nonneg (Real.sinh z.im)]
  have := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _)] at this

private lemma abs_im_le_norm_cos (z : ℂ) : |z.im| ≤ ‖Complex.cos z‖ := by
  have h := norm_cos_sq z
  have hsq : Real.sinh z.im ^ 2 ≤ ‖Complex.cos z‖ ^ 2 := by nlinarith [sq_nonneg (Real.cos z.re)]
  have h1 := sq_le_sq.mp hsq
  rw [abs_of_nonneg (norm_nonneg _)] at h1
  exact (abs_le_abs_sinh z.im).trans h1

private lemma abs_sin_re_le_norm_sin (z : ℂ) : |Real.sin z.re| ≤ ‖Complex.sin z‖ := by
  have h := norm_sin_sq z
  have hsq : Real.sin z.re ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by nlinarith [sq_nonneg (Real.sinh z.im)]
  have := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _)] at this

private lemma abs_im_le_norm_sin (z : ℂ) : |z.im| ≤ ‖Complex.sin z‖ := by
  have h := norm_sin_sq z
  have hsq : Real.sinh z.im ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by nlinarith [sq_nonneg (Real.sin z.re)]
  have h1 := sq_le_sq.mp hsq
  rw [abs_of_nonneg (norm_nonneg _)] at h1
  exact (abs_le_abs_sinh z.im).trans h1

private lemma two_pi_z_re (z : ℂ) : (2 * (π : ℂ) * z).re = 2 * π * z.re := by
  have h : (2 * (π : ℂ) * z) = ((2 * π : ℝ) : ℂ) * z := by push_cast; ring
  rw [h, Complex.re_ofReal_mul]

private lemma two_pi_z_im (z : ℂ) : (2 * (π : ℂ) * z).im = 2 * π * z.im := by
  have h : (2 * (π : ℂ) * z) = ((2 * π : ℝ) : ℂ) * z := by push_cast; ring
  rw [h, Complex.im_ofReal_mul]

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma norm_cos_two_pi_ge_on_sphere_one {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    (1 / 10 : ℝ) ≤ ‖Complex.cos (2 * π * z)‖ := by
  rw [mem_sphere_zero_iff_norm] at hz
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  by_cases hy : (1 / 10 : ℝ) ≤ |2 * π * z.im|
  · exact hy.trans (by rw [← two_pi_z_im z]; exact abs_im_le_norm_cos _)
  · push_neg at hy
    have hy_lt : |z.im| < 1 / 60 := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * π)] at hy
      nlinarith [abs_nonneg z.im]
    have hy2 : z.im ^ 2 < (1 / 60 : ℝ) ^ 2 := by
      have := abs_lt.mp hy_lt
      nlinarith
    have hnorm2 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := norm_sq_eq_re_sq_add_im_sq z; rw [hz] at this; linarith
    have hx_gt : (19 / 20 : ℝ) < |z.re| := by
      have hsq : (19 / 20 : ℝ) ^ 2 < |z.re| ^ 2 := by rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg z.re]
    have hx_le : |z.re| ≤ 1 := by
      have hsq : |z.re| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg z.im]
      nlinarith [abs_nonneg z.re]
    have hcos_eq : |Real.cos (2 * π * z.re)| = |Real.cos (2 * π - 2 * π * |z.re|)| := by
      rw [Real.cos_two_pi_sub]
      cases abs_cases z.re with
      | inl h => rw [h.1]
      | inr h => rw [h.1, mul_neg, Real.cos_neg]
    have harg_nonneg : 0 ≤ 2 * π - 2 * π * |z.re| := by nlinarith
    have harg_le : 2 * π - 2 * π * |z.re| ≤ π / 3 := by nlinarith
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (2 * π - 2 * π * |z.re|) := by
      have h1 : Real.cos (π / 3) ≤ Real.cos (2 * π - 2 * π * |z.re|) :=
        Real.strictAntiOn_cos.antitoneOn ⟨harg_nonneg, by linarith⟩ ⟨by linarith, by linarith⟩ harg_le
      rw [Real.cos_pi_div_three] at h1
      exact h1
    have h2 : (1 / 10 : ℝ) ≤ |Real.cos (2 * π * z.re)| := by
      rw [hcos_eq, abs_of_nonneg (by linarith)]
      linarith
    exact h2.trans (by rw [← two_pi_z_re z]; exact abs_cos_re_le_norm_cos _)

private lemma norm_sin_two_pi_ge_on_sphere_09 {z : ℂ} (hz : z ∈ sphere (0 : ℂ) (9 / 10)) :
    (1 / 10 : ℝ) ≤ ‖Complex.sin (2 * π * z)‖ := by
  rw [mem_sphere_zero_iff_norm] at hz
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  by_cases hy : (1 / 10 : ℝ) ≤ |2 * π * z.im|
  · exact hy.trans (by rw [← two_pi_z_im z]; exact abs_im_le_norm_sin _)
  · push_neg at hy
    have hy_lt : |z.im| < 1 / 60 := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * π)] at hy
      nlinarith [abs_nonneg z.im]
    have hy2 : z.im ^ 2 < (1 / 60 : ℝ) ^ 2 := by
      exact sq_lt_sq.mpr (by rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 60)]; exact hy_lt)
    have hnorm2 : z.re ^ 2 + z.im ^ 2 = (9 / 10 : ℝ) ^ 2 := by
      have := norm_sq_eq_re_sq_add_im_sq z; rw [hz] at this; linarith
    have hx_gt : (17 / 20 : ℝ) < |z.re| := by
      have hsq : (17 / 20 : ℝ) ^ 2 < |z.re| ^ 2 := by rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg z.re]
    have hx_le : |z.re| ≤ 9 / 10 := by
      have hsq : |z.re| ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg z.im]
      nlinarith [abs_nonneg z.re]
    have hsin_eq : |Real.sin (2 * π * z.re)| = |Real.sin (2 * π - 2 * π * |z.re|)| := by
      rw [Real.sin_two_pi_sub, abs_neg]
      cases abs_cases z.re with
      | inl h => rw [h.1]
      | inr h => rw [h.1, mul_neg, Real.sin_neg, abs_neg]
    have harg_ge : π / 5 ≤ 2 * π - 2 * π * |z.re| := by nlinarith
    have harg_le : 2 * π - 2 * π * |z.re| ≤ π / 2 := by nlinarith
    have hsin_ge : (2 / π) * (2 * π - 2 * π * |z.re|) ≤ Real.sin (2 * π - 2 * π * |z.re|) :=
      Real.mul_le_sin (by linarith) harg_le
    have h2 : (1 / 10 : ℝ) ≤ Real.sin (2 * π - 2 * π * |z.re|) := by
      have h3 : (2 / π) * (π / 5) ≤ (2 / π) * (2 * π - 2 * π * |z.re|) :=
        mul_le_mul_of_nonneg_left harg_ge (by positivity)
      have h4 : (2 / π) * (π / 5) = 2 / 5 := by field_simp
      linarith
    have h5 : (1 / 10 : ℝ) ≤ |Real.sin (2 * π * z.re)| := by
      rw [hsin_eq, abs_of_nonneg (by linarith)]
      exact h2
    exact h5.trans (by rw [← two_pi_z_re z]; exact abs_sin_re_le_norm_sin _)

private lemma norm_sin_two_pi_ge_on_sphere_105 {z : ℂ} (hz : z ∈ sphere (0 : ℂ) (21 / 20)) :
    (1 / 10 : ℝ) ≤ ‖Complex.sin (2 * π * z)‖ := by
  rw [mem_sphere_zero_iff_norm] at hz
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  by_cases hy : (1 / 10 : ℝ) ≤ |2 * π * z.im|
  · exact hy.trans (by rw [← two_pi_z_im z]; exact abs_im_le_norm_sin _)
  · push_neg at hy
    have hy_lt : |z.im| < 1 / 60 := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * π)] at hy
      nlinarith [abs_nonneg z.im]
    have hy2 : z.im ^ 2 < (1 / 60 : ℝ) ^ 2 := by
      exact sq_lt_sq.mpr (by rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 60)]; exact hy_lt)
    have hnorm2 : z.re ^ 2 + z.im ^ 2 = (21 / 20 : ℝ) ^ 2 := by
      have := norm_sq_eq_re_sq_add_im_sq z; rw [hz] at this; linarith
    have hx_gt : (26 / 25 : ℝ) < |z.re| := by
      have hsq : (26 / 25 : ℝ) ^ 2 < |z.re| ^ 2 := by rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg z.re]
    have hx_le : |z.re| ≤ 21 / 20 := by
      have hsq : |z.re| ^ 2 ≤ (21 / 20 : ℝ) ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg z.im]
      nlinarith [abs_nonneg z.re]
    have hsin_eq : |Real.sin (2 * π * z.re)| = |Real.sin (2 * π * |z.re| - 2 * π)| := by
      rw [Real.sin_sub_two_pi]
      cases abs_cases z.re with
      | inl h => rw [h.1]
      | inr h => rw [h.1, mul_neg, Real.sin_neg, abs_neg]
    have harg_ge : (2 / 25 : ℝ) * π ≤ 2 * π * |z.re| - 2 * π := by nlinarith
    have harg_le : 2 * π * |z.re| - 2 * π ≤ π / 2 := by nlinarith
    have hsin_ge : (2 / π) * (2 * π * |z.re| - 2 * π) ≤ Real.sin (2 * π * |z.re| - 2 * π) :=
      Real.mul_le_sin (by linarith) harg_le
    have h2 : (1 / 10 : ℝ) ≤ Real.sin (2 * π * |z.re| - 2 * π) := by
      have h3 : (2 / π) * ((2 / 25 : ℝ) * π) ≤ (2 / π) * (2 * π * |z.re| - 2 * π) :=
        mul_le_mul_of_nonneg_left harg_ge (by positivity)
      have h4 : (2 / π) * ((2 / 25 : ℝ) * π) = 4 / 25 := by field_simp; ring
      linarith
    have h5 : (1 / 10 : ℝ) ≤ |Real.sin (2 * π * z.re)| := by
      rw [hsin_eq, abs_of_nonneg (by linarith)]
      exact h2
    exact h5.trans (by rw [← two_pi_z_re z]; exact abs_sin_re_le_norm_sin _)

private lemma norm_sin_two_pi_ge_on_sphere_005 {w : ℂ} (hw : w ∈ sphere (0 : ℂ) (1 / 20)) :
    (1 / 10 : ℝ) ≤ ‖Complex.sin (2 * π * w)‖ := by
  rw [mem_sphere_zero_iff_norm] at hw
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  by_cases hy : (1 / 10 : ℝ) ≤ |2 * π * w.im|
  · exact hy.trans (by rw [← two_pi_z_im w]; exact abs_im_le_norm_sin _)
  · push_neg at hy
    have hy_lt : |w.im| < 1 / 60 := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * π)] at hy
      nlinarith [abs_nonneg w.im]
    have hy2 : w.im ^ 2 < (1 / 60 : ℝ) ^ 2 := by
      exact sq_lt_sq.mpr (by rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 60)]; exact hy_lt)
    have hnorm2 : w.re ^ 2 + w.im ^ 2 = (1 / 20 : ℝ) ^ 2 := by
      have := norm_sq_eq_re_sq_add_im_sq w; rw [hw] at this; linarith
    have hx_gt : (1 / 25 : ℝ) < |w.re| := by
      have hsq : (1 / 25 : ℝ) ^ 2 < |w.re| ^ 2 := by rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg w.re]
    have hx_le : |w.re| ≤ 1 / 20 := by
      have hsq : |w.re| ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg w.im]
      nlinarith [abs_nonneg w.re]
    have hsin_eq : |Real.sin (2 * π * w.re)| = |Real.sin (2 * π * |w.re|)| := by
      cases abs_cases w.re with
      | inl h => rw [h.1]
      | inr h => rw [h.1, mul_neg, Real.sin_neg, abs_neg]
    have harg_ge : (2 / 25 : ℝ) * π ≤ 2 * π * |w.re| := by nlinarith
    have harg_le : 2 * π * |w.re| ≤ π / 2 := by nlinarith
    have hsin_ge : (2 / π) * (2 * π * |w.re|) ≤ Real.sin (2 * π * |w.re|) :=
      Real.mul_le_sin (by linarith) harg_le
    have h2 : (1 / 10 : ℝ) ≤ Real.sin (2 * π * |w.re|) := by
      have h3 : (2 / π) * ((2 / 25 : ℝ) * π) ≤ (2 / π) * (2 * π * |w.re|) :=
        mul_le_mul_of_nonneg_left harg_ge (by positivity)
      have h4 : (2 / π) * ((2 / 25 : ℝ) * π) = 4 / 25 := by field_simp; ring
      linarith
    have h5 : (1 / 10 : ℝ) ≤ |Real.sin (2 * π * w.re)| := by
      rw [hsin_eq, abs_of_nonneg (by linarith)]
      exact h2
    exact h5.trans (by rw [← two_pi_z_re w]; exact abs_sin_re_le_norm_sin _)

private lemma norm_sin_two_pi_ge_on_sphere_one {z : ℂ} (hz : z ∈ sphere (1 : ℂ) (1 / 20)) :
    (1 / 10 : ℝ) ≤ ‖Complex.sin (2 * π * z)‖ := by
  have hw : z - 1 ∈ sphere (0 : ℂ) (1 / 20) := by
    rw [mem_sphere_zero_iff_norm]
    rwa [mem_sphere, dist_eq_norm] at hz
  have heq : Complex.sin (2 * π * z) = Complex.sin (2 * π * (z - 1)) := by
    have h1 : 2 * (π : ℂ) * z = 2 * (π : ℂ) * (z - 1) + 2 * π := by ring
    rw [h1, Complex.sin_add_two_pi]
  rw [heq]
  exact norm_sin_two_pi_ge_on_sphere_005 hw

private lemma norm_sin_two_pi_ge_on_sphere_neg_one {z : ℂ} (hz : z ∈ sphere (-1 : ℂ) (1 / 20)) :
    (1 / 10 : ℝ) ≤ ‖Complex.sin (2 * π * z)‖ := by
  have hw : z + 1 ∈ sphere (0 : ℂ) (1 / 20) := by
    rw [mem_sphere_zero_iff_norm]
    rw [mem_sphere, dist_eq_norm, sub_neg_eq_add] at hz
    exact hz
  have heq : Complex.sin (2 * π * z) = Complex.sin (2 * π * (z + 1)) := by
    have h1 : 2 * (π : ℂ) * (z + 1) = 2 * (π : ℂ) * z + 2 * π := by ring
    rw [h1, Complex.sin_add_two_pi]
  rw [heq]
  exact norm_sin_two_pi_ge_on_sphere_005 hw

private lemma cos_two_pi_eq_zero_iff {z : ℂ} :
    Complex.cos (2 * π * z) = 0 ↔ ∃ k : ℤ, z = (2 * (k : ℂ) + 1) / 4 := by
  rw [Complex.cos_eq_zero_iff]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : 4 * (2 * (π : ℂ) * z) = 4 * ((2 * (k : ℂ) + 1) * π / 2) := by rw [hk]
    have h2 : (8 * (π : ℂ)) * z = (2 * (π : ℂ)) * (2 * (k : ℂ) + 1) := by ring_nf at h1 ⊢; exact h1
    apply mul_left_cancel₀ (show (8 * (π : ℂ)) ≠ 0 by simp [hpi])
    rw [h2]; ring
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    ring

private lemma sin_two_pi_eq_zero_iff {z : ℂ} :
    Complex.sin (2 * π * z) = 0 ↔ ∃ k : ℤ, z = (k : ℂ) / 2 := by
  rw [Complex.sin_eq_zero_iff]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply mul_left_cancel₀ (show (2 * (π : ℂ)) ≠ 0 by simp [hpi])
    rw [hk]; ring
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    ring

private lemma deriv_cos_two_pi_ne_zero {z : ℂ} (hz : Complex.cos (2 * π * z) = 0) :
    deriv (fun w : ℂ => Complex.cos (2 * π * w)) z ≠ 0 := by
  have hd : HasDerivAt (fun w : ℂ => Complex.cos (2 * π * w))
      (-(Complex.sin (2 * π * z)) * (2 * π)) z := by
    have h1 : HasDerivAt (fun w : ℂ => 2 * (π : ℂ) * w) (2 * π) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * (π : ℂ))
    exact (Complex.hasDerivAt_cos (2 * π * z)).comp z h1
  rw [hd.deriv]
  have hsin_ne : Complex.sin (2 * π * z) ≠ 0 := by
    intro hs
    have h1 := Complex.sin_sq_add_cos_sq (2 * π * z)
    rw [hs, hz] at h1
    norm_num at h1
  have h2pi : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  simp [hsin_ne, h2pi]

private lemma deriv_sin_two_pi_ne_zero {z : ℂ} (hz : Complex.sin (2 * π * z) = 0) :
    deriv (fun w : ℂ => Complex.sin (2 * π * w)) z ≠ 0 := by
  have hd : HasDerivAt (fun w : ℂ => Complex.sin (2 * π * w))
      (Complex.cos (2 * π * z) * (2 * π)) z := by
    have h1 : HasDerivAt (fun w : ℂ => 2 * (π : ℂ) * w) (2 * π) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * (π : ℂ))
    exact (Complex.hasDerivAt_sin (2 * π * z)).comp z h1
  rw [hd.deriv]
  have hcos_ne : Complex.cos (2 * π * z) ≠ 0 := by
    intro hc
    have h1 := Complex.sin_sq_add_cos_sq (2 * π * z)
    rw [hz, hc] at h1
    norm_num at h1
  have h2pi : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  simp [hcos_ne, h2pi]

end TrigBounds

section SeriesApprox

private noncomputable def bernPolyC (n : ℕ) : ℂ[X] :=
  (Polynomial.bernoulli n).map (algebraMap ℚ ℂ)

private lemma bernPolyC_ne_zero (n : ℕ) : bernPolyC n ≠ 0 := by
  intro h0
  have hc := congr_arg (fun p : ℂ[X] => p.coeff n) h0
  simp only [bernPolyC, Polynomial.coeff_map, Polynomial.coeff_bernoulli, le_refl, ↓reduceIte,
    Nat.sub_self, _root_.bernoulli_zero, Nat.choose_self, Nat.cast_one, mul_one, map_one,
    Polynomial.coeff_zero] at hc
  exact one_ne_zero hc

private noncomputable def zetaEven (r : ℕ) : ℝ :=
  ∑' m : ℕ, 1 / (m : ℝ) ^ (2 * r)

private lemma zetaEven_eq {r : ℕ} (hr : r ≠ 0) :
    zetaEven r =
      (-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 1) * π ^ (2 * r) *
        (_root_.bernoulli (2 * r) : ℝ) / ((2 * r).factorial : ℝ) :=
  (hasSum_zeta_nat hr).tsum_eq

private lemma zetaEven_sub_one_bounds {r : ℕ} (hr : 1 ≤ r) :
    0 ≤ zetaEven r - 1 ∧ zetaEven r - 1 ≤ 4 / (2 : ℝ) ^ (2 * r) := by
  have hr0 : r ≠ 0 := by omega
  have hsum : Summable (fun m : ℕ => 1 / (m : ℝ) ^ (2 * r)) := (hasSum_zeta_nat hr0).summable
  have hsplit : zetaEven r =
      (∑ m ∈ Finset.range 2, 1 / (m : ℝ) ^ (2 * r)) +
      ∑' m : ℕ, 1 / ((m + 2 : ℕ) : ℝ) ^ (2 * r) := by
    unfold zetaEven
    exact (hsum.sum_add_tsum_nat_add 2).symm
  have hrange2 : (∑ m ∈ Finset.range 2, 1 / (m : ℝ) ^ (2 * r)) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h2r : 2 * r ≠ 0 := by omega
    simp [zero_pow h2r]
  have htail_eq : zetaEven r - 1 = ∑' m : ℕ, 1 / ((m + 2 : ℕ) : ℝ) ^ (2 * r) := by
    linarith [hsplit, hrange2]
  rw [htail_eq]
  constructor
  · exact tsum_nonneg fun m => by positivity
  · have hsum2 : Summable (fun m : ℕ => 1 / ((m + 2 : ℕ) : ℝ) ^ 2) :=
      ((hasSum_zeta_two).summable).comp_injective (add_left_injective 2)
    have hsum_r : Summable (fun m : ℕ => 1 / ((m + 2 : ℕ) : ℝ) ^ (2 * r)) :=
      hsum.comp_injective (add_left_injective 2)
    have hterm_le : ∀ m : ℕ,
        1 / ((m + 2 : ℕ) : ℝ) ^ (2 * r) ≤ (4 / (2 : ℝ) ^ (2 * r)) * (1 / ((m + 2 : ℕ) : ℝ) ^ 2) := by
      intro m
      have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
      have hm_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by linarith
      have hexp : (2 : ℝ) ^ (2 * r - 2) ≤ ((m + 2 : ℕ) : ℝ) ^ (2 * r - 2) :=
        pow_le_pow_left₀ (by positivity) hm2 (2 * r - 2)
      have hpow_m : ((m + 2 : ℕ) : ℝ) ^ (2 * r) =
          ((m + 2 : ℕ) : ℝ) ^ 2 * ((m + 2 : ℕ) : ℝ) ^ (2 * r - 2) := by
        rw [← pow_add, show 2 + (2 * r - 2) = 2 * r by omega]
      have hpow_2 : (2 : ℝ) ^ (2 * r) = 4 * (2 : ℝ) ^ (2 * r - 2) := by
        have : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [this, ← pow_add, show 2 + (2 * r - 2) = 2 * r by omega]
      rw [hpow_m, hpow_2]
      have h4 : (4 / (4 * (2 : ℝ) ^ (2 * r - 2))) * (1 / ((m + 2 : ℕ) : ℝ) ^ 2) =
          1 / (((m + 2 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * r - 2)) := by
        field_simp
      rw [h4]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hexp (by positivity))
    have hle1 : (∑' m : ℕ, 1 / ((m + 2 : ℕ) : ℝ) ^ (2 * r)) ≤
        (4 / (2 : ℝ) ^ (2 * r)) * (∑' m : ℕ, 1 / ((m + 2 : ℕ) : ℝ) ^ 2) := by
      rw [← tsum_mul_left]
      exact hsum_r.tsum_le_tsum hterm_le (hsum2.mul_left _)
    have htail2 : (∑' m : ℕ, 1 / ((m + 2 : ℕ) : ℝ) ^ 2) ≤ 1 := by
      have hs2 := (hasSum_zeta_two.summable.sum_add_tsum_nat_add 2)
      rw [hasSum_zeta_two.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hs2
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
        Nat.cast_one, one_pow, div_one, zero_add] at hs2
      have hpi : π < 3.15 := Real.pi_lt_d2
      have hpi_pos : 0 < π := Real.pi_pos
      nlinarith
    calc (∑' m : ℕ, 1 / ((m + 2 : ℕ) : ℝ) ^ (2 * r))
        ≤ (4 / (2 : ℝ) ^ (2 * r)) * (∑' m : ℕ, 1 / ((m + 2 : ℕ) : ℝ) ^ 2) := hle1
      _ ≤ (4 / (2 : ℝ) ^ (2 * r)) * 1 := mul_le_mul_of_nonneg_left htail2 (by positivity)
      _ = 4 / (2 : ℝ) ^ (2 * r) := mul_one _

private lemma seven_pow_div_factorial_le_half_step {k : ℕ} (hk : 14 ≤ k) :
    (7 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ (1 / 2 : ℝ) * ((7 : ℝ) ^ k / (k.factorial : ℝ)) := by
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk1 : (14 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show 14 ≤ k + 1 by omega)
  have hfact : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have h1 : (7 : ℝ) ^ k * 7 / (((k : ℝ) + 1) * (k.factorial : ℝ)) =
      (7 / ((k : ℝ) + 1)) * ((7 : ℝ) ^ k / (k.factorial : ℝ)) := by field_simp
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma seven_pow_div_factorial_bound {n : ℕ} (hn : 14 ≤ n) :
    (7 : ℝ) ^ n / (n.factorial : ℝ) ≤
      ((7 : ℝ) ^ 14 / ((14 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ (n - 14) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsub : k + 1 - 14 = (k - 14) + 1 := by omega
    calc (7 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)
        ≤ (1 / 2 : ℝ) * ((7 : ℝ) ^ k / (k.factorial : ℝ)) :=
          seven_pow_div_factorial_le_half_step hk
      _ ≤ (1 / 2 : ℝ) * (((7 : ℝ) ^ 14 / ((14 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ (k - 14)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = ((7 : ℝ) ^ 14 / ((14 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ (k + 1 - 14) := by
          rw [hsub, pow_succ']; ring

private lemma seven_pow_div_factorial_lt {n : ℕ} (hn : 63 ≤ n) :
    (7 : ℝ) ^ n / (n.factorial : ℝ) ≤ 1 / 1000 := by
  have h1 := seven_pow_div_factorial_bound (show 14 ≤ n by omega)
  have hpow : (1 / 2 : ℝ) ^ (n - 14) ≤ (1 / 2 : ℝ) ^ 49 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hfact14 : ((14 : ℕ).factorial : ℝ) = 87178291200 := by
    have : (14 : ℕ).factorial = 87178291200 := by decide
    exact_mod_cast this
  have h2 : ((7 : ℝ) ^ 14 / ((14 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ 49 ≤ 1 / 1000 := by
    rw [hfact14]; norm_num
  calc (7 : ℝ) ^ n / (n.factorial : ℝ)
      ≤ ((7 : ℝ) ^ 14 / ((14 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ (n - 14) := h1
    _ ≤ ((7 : ℝ) ^ 14 / ((14 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ 49 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ 1 / 1000 := h2

private lemma sum_pow_div_factorial_le_exp (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    (∑ k ∈ Finset.range N, x ^ k / (k.factorial : ℝ)) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx N

private lemma scaled_bern_eval_eq (n : ℕ) (z : ℂ) :
    -(2 * π : ℂ) ^ n / (2 * (n.factorial : ℂ)) * (bernPolyC n).eval z =
      ∑ j ∈ Finset.range (n + 1),
        (- ((_root_.bernoulli j : ℚ) : ℂ) * (2 * π : ℂ) ^ j / (2 * (j.factorial : ℂ))) *
        ((2 * π * z) ^ (n - j) / ((n - j).factorial : ℂ)) := by
  simp only [bernPolyC, Polynomial.bernoulli, Polynomial.map_sum, Polynomial.eval_finsetSum,
    Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose : (Nat.choose n j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnjf : ((n - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hpow : (2 * π : ℂ) ^ n = (2 * π : ℂ) ^ j * (2 * π : ℂ) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjn]
  have hrat : (algebraMap ℚ ℂ) (_root_.bernoulli j) = ((_root_.bernoulli j : ℚ) : ℂ) := rfl
  rw [hrat, hpow, mul_pow (2 * π : ℂ) z]
  field_simp
  rw [← hchoose]
  ring

private lemma bern_even_coeff_eq_zeta {r : ℕ} (hr : 1 ≤ r) :
    - ((_root_.bernoulli (2 * r) : ℚ) : ℂ) * (2 * π : ℂ) ^ (2 * r) / (2 * ((2 * r).factorial : ℂ)) =
      (-1 : ℂ) ^ r * (zetaEven r : ℂ) := by
  have hr0 : r ≠ 0 := by omega
  have hz := zetaEven_eq hr0
  have hreal : - (_root_.bernoulli (2 * r) : ℝ) * (2 * π) ^ (2 * r) / (2 * ((2 * r).factorial : ℝ)) =
      (-1 : ℝ) ^ r * zetaEven r := by
    rw [hz]
    have h2 : (2 : ℝ) ^ (2 * r) = 2 * (2 : ℝ) ^ (2 * r - 1) := by
      conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega]
      rw [pow_succ']
    have hfact : ((2 * r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hneg : (-1 : ℝ) ^ r * (-1 : ℝ) ^ (r + 1) = -1 := by
      rw [← pow_add, show r + (r + 1) = 2 * r + 1 by omega, pow_succ, pow_mul]
      norm_num
    rw [mul_pow, h2]
    calc -(_root_.bernoulli (2 * r) : ℝ) * (2 * (2 : ℝ) ^ (2 * r - 1) * π ^ (2 * r)) /
            (2 * ((2 * r).factorial : ℝ))
        = (-1 : ℝ) * ((2 : ℝ) ^ (2 * r - 1) * π ^ (2 * r) * (_root_.bernoulli (2 * r) : ℝ) /
            ((2 * r).factorial : ℝ)) := by field_simp
      _ = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ (r + 1)) *
            ((2 : ℝ) ^ (2 * r - 1) * π ^ (2 * r) * (_root_.bernoulli (2 * r) : ℝ) /
            ((2 * r).factorial : ℝ)) := by rw [hneg]
      _ = (-1 : ℝ) ^ r * ((-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 1) * π ^ (2 * r) *
            (_root_.bernoulli (2 * r) : ℝ) / ((2 * r).factorial : ℝ)) := by ring
  have hcast := congr_arg (fun x : ℝ => (x : ℂ)) hreal
  push_cast at hcast
  exact hcast

private lemma scaled_bern_split {n m : ℕ} (hnm : n = 2 * m ∨ n = 2 * m + 1) (hn : 2 ≤ n) (z : ℂ) :
    -(2 * π : ℂ) ^ n / (2 * (n.factorial : ℂ)) * (bernPolyC n).eval z =
      -(1 / 2 : ℂ) * ((2 * π * z) ^ n / (n.factorial : ℂ)) +
      (π / 2 : ℂ) * ((2 * π * z) ^ (n - 1) / ((n - 1).factorial : ℂ)) +
      ∑ r ∈ Finset.Icc 1 m,
        (-1 : ℂ) ^ r * (zetaEven r : ℂ) *
        ((2 * π * z) ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ)) := by
  rw [scaled_bern_eval_eq n z]
  set f : ℕ → ℂ := fun j =>
    (- ((_root_.bernoulli j : ℚ) : ℂ) * (2 * π : ℂ) ^ j / (2 * (j.factorial : ℂ))) *
    ((2 * π * z) ^ (n - j) / ((n - j).factorial : ℂ))
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun j => Even j)]
  have hodd : (∑ j ∈ (Finset.range (n + 1)).filter (fun j => ¬Even j), f j) =
      (π / 2 : ℂ) * ((2 * π * z) ^ (n - 1) / ((n - 1).factorial : ℂ)) := by
    have h1mem : (1 : ℕ) ∈ (Finset.range (n + 1)).filter (fun j => ¬Even j) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by decide⟩
    rw [Finset.sum_eq_single 1]
    · simp only [f, _root_.bernoulli_one, Rat.cast_div, Rat.cast_neg, Rat.cast_one,
        Rat.cast_ofNat, pow_one, Nat.factorial_one, Nat.cast_one]
      ring
    · intro j hj hne
      simp only [Finset.mem_filter, Finset.mem_range, Nat.not_even_iff_odd] at hj
      have hgt1 : 1 < j := by
        rcases hj.2 with ⟨k, rfl⟩
        omega
      simp only [f, bernoulli_eq_zero_of_odd hj.2 hgt1, Rat.cast_zero, neg_zero, zero_mul,
        zero_div]
    · intro hnot; exact (hnot h1mem).elim
  have heven : (∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j), f j) =
      ∑ r ∈ Finset.range (m + 1), f (2 * r) := by
    symm
    refine Finset.sum_nbij (fun r => 2 * r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_range, Finset.mem_filter] at hr ⊢
      exact ⟨by omega, ⟨r, by omega⟩⟩
    · intro r₁ _ r₂ _ h; dsimp only at h; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      rcases hj.2 with ⟨r, hr⟩
      refine ⟨r, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
    · intro r _; rfl
  rw [hodd, heven]
  have hsplit_r : (∑ r ∈ Finset.range (m + 1), f (2 * r)) =
      f 0 + ∑ r ∈ Finset.Icc 1 m, f (2 * r) := by
    have hrange_eq : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange_eq, Finset.sum_insert (by simp)]
  rw [hsplit_r]
  have hf0 : f 0 = -(1 / 2 : ℂ) * ((2 * π * z) ^ n / (n.factorial : ℂ)) := by
    simp only [f, _root_.bernoulli_zero, Rat.cast_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      Nat.sub_zero]
    ring
  have hsum_eq : (∑ r ∈ Finset.Icc 1 m, f (2 * r)) =
      ∑ r ∈ Finset.Icc 1 m,
        (-1 : ℂ) ^ r * (zetaEven r : ℂ) *
        ((2 * π * z) ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ)) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    dsimp only [f]
    rw [bern_even_coeff_eq_zeta hr1]
  rw [hf0, hsum_eq]
  ring

private lemma neg_one_pow_reflect {m r : ℕ} (hr : r ≤ m) :
    (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - r) = (-1 : ℂ) ^ r := by
  have h : m + (m - r) = r + 2 * (m - r) := by omega
  rw [← pow_add, h, pow_add, pow_mul]
  norm_num

private lemma bound_zeta_sum {n m : ℕ} (hnm : n = 2 * m ∨ n = 2 * m + 1) (hn : 64 ≤ n)
    {w : ℂ} (hw : ‖w‖ ≤ 7) :
    ‖∑ r ∈ Finset.Icc 1 m,
      (-1 : ℂ) ^ r * ((zetaEven r - 1 : ℝ) : ℂ) *
      (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ))‖ ≤ 1 / 1000 := by
  calc ‖∑ r ∈ Finset.Icc 1 m,
        (-1 : ℂ) ^ r * ((zetaEven r - 1 : ℝ) : ℂ) *
        (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ))‖
      ≤ ∑ r ∈ Finset.Icc 1 m,
        ‖(-1 : ℂ) ^ r * ((zetaEven r - 1 : ℝ) : ℂ) *
        (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 m,
        (4 / (2 : ℝ) ^ n) * ((14 : ℝ) ^ (n - 2 * r) / ((n - 2 * r).factorial : ℝ)) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrm : r ≤ m := (Finset.mem_Icc.mp hr).2
      have h2rn : 2 * r ≤ n := by omega
      obtain ⟨hge, hle⟩ := zetaEven_sub_one_bounds hr1
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hge, norm_div, Complex.norm_natCast]
      have hpow_w : ‖w‖ ^ (n - 2 * r) ≤ (7 : ℝ) ^ (n - 2 * r) :=
        pow_le_pow_left₀ (norm_nonneg w) hw _
      have h1 : (zetaEven r - 1) * (‖w‖ ^ (n - 2 * r) / ((n - 2 * r).factorial : ℝ)) ≤
          (4 / (2 : ℝ) ^ (2 * r)) * ((7 : ℝ) ^ (n - 2 * r) / ((n - 2 * r).factorial : ℝ)) :=
        mul_le_mul hle (div_le_div_of_nonneg_right hpow_w (by positivity))
          (by positivity) (by positivity)
      have h2 : (4 / (2 : ℝ) ^ (2 * r)) * ((7 : ℝ) ^ (n - 2 * r) / ((n - 2 * r).factorial : ℝ)) =
          (4 / (2 : ℝ) ^ n) * ((14 : ℝ) ^ (n - 2 * r) / ((n - 2 * r).factorial : ℝ)) := by
        have h14 : (14 : ℝ) ^ (n - 2 * r) = (2 : ℝ) ^ (n - 2 * r) * (7 : ℝ) ^ (n - 2 * r) := by
          rw [← mul_pow]; norm_num
        have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ (n - 2 * r) := by
          rw [← pow_add, Nat.add_sub_of_le h2rn]
        rw [h14, h2n]
        field_simp
      linarith
    _ = (4 / (2 : ℝ) ^ n) * ∑ r ∈ Finset.Icc 1 m,
        ((14 : ℝ) ^ (n - 2 * r) / ((n - 2 * r).factorial : ℝ)) := by
      rw [← Finset.mul_sum]
    _ ≤ (4 / (2 : ℝ) ^ n) * ∑ k ∈ Finset.range (n + 1), ((14 : ℝ) ^ k / (k.factorial : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hinj : Set.InjOn (fun r => n - 2 * r) (Finset.Icc 1 m : Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
        dsimp only at heq
        omega
      have hsub : (Finset.Icc 1 m).image (fun r => n - 2 * r) ⊆ Finset.range (n + 1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
        rw [Finset.mem_range]; omega
      calc ∑ r ∈ Finset.Icc 1 m, ((14 : ℝ) ^ (n - 2 * r) / ((n - 2 * r).factorial : ℝ))
          = ∑ k ∈ (Finset.Icc 1 m).image (fun r => n - 2 * r), ((14 : ℝ) ^ k / (k.factorial : ℝ)) := by
            rw [Finset.sum_image (fun r₁ hr₁ r₂ hr₂ h => hinj hr₁ hr₂ h)]
        _ ≤ ∑ k ∈ Finset.range (n + 1), ((14 : ℝ) ^ k / (k.factorial : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
    _ ≤ (4 / (2 : ℝ) ^ n) * Real.exp 14 := by
      exact mul_le_mul_of_nonneg_left (sum_pow_div_factorial_le_exp 14 (by norm_num) (n + 1)) (by positivity)
    _ ≤ (4 / (2 : ℝ) ^ 64) * (3 : ℝ) ^ 14 := by
      have hexp14 : Real.exp 14 ≤ (3 : ℝ) ^ 14 := by
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h14 : Real.exp 14 = (Real.exp 1) ^ 14 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h14]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le he3 14
      have h2n : (2 : ℝ) ^ 64 ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) hn
      have hdiv : 4 / (2 : ℝ) ^ n ≤ 4 / (2 : ℝ) ^ 64 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h2n
      exact mul_le_mul hdiv hexp14 (Real.exp_pos 14).le (by positivity)
    _ ≤ 1 / 1000 := by norm_num

private lemma tail_step_two_le {d : ℕ} (hd : 64 ≤ d) :
    (7 : ℝ) ^ (d + 2) / ((d + 2).factorial : ℝ) ≤ (1 / 2 : ℝ) * ((7 : ℝ) ^ d / (d.factorial : ℝ)) := by
  have h1 := seven_pow_div_factorial_le_half_step (show 14 ≤ d by omega)
  have h2 := seven_pow_div_factorial_le_half_step (show 14 ≤ d + 1 by omega)
  have hpos : (0 : ℝ) ≤ (7 : ℝ) ^ d / (d.factorial : ℝ) := by positivity
  change (7 : ℝ) ^ (d + 1 + 1) / ((d + 1 + 1).factorial : ℝ) ≤ _
  linarith

private lemma tail_even_step_bound {d : ℕ} (hd : 64 ≤ d) (k : ℕ) :
    (7 : ℝ) ^ (d + 2 * k) / ((d + 2 * k).factorial : ℝ) ≤
      ((7 : ℝ) ^ d / (d.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : d + 2 * (k + 1) = (d + 2 * k) + 2 := by omega
    rw [heq, pow_succ]
    calc (7 : ℝ) ^ ((d + 2 * k) + 2) / (((d + 2 * k) + 2).factorial : ℝ)
        ≤ (1 / 2 : ℝ) * ((7 : ℝ) ^ (d + 2 * k) / ((d + 2 * k).factorial : ℝ)) :=
          tail_step_two_le (by omega)
      _ ≤ (1 / 2 : ℝ) * (((7 : ℝ) ^ d / (d.factorial : ℝ)) * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = ((7 : ℝ) ^ d / (d.factorial : ℝ)) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) := by ring

private lemma tail_tsum_bound {d : ℕ} (hd : 64 ≤ d) {w : ℂ} (hw : ‖w‖ ≤ 7) :
    ‖∑' k : ℕ, (-1 : ℂ) ^ k * w ^ (d + 2 * k) / ((d + 2 * k).factorial : ℂ)‖ ≤ 2 / 1000 := by
  have hdom_sum : Summable (fun k : ℕ => ((7 : ℝ) ^ d / (d.factorial : ℝ)) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_two).mul_left _
  have hnorm_le : ∀ k : ℕ,
      ‖(-1 : ℂ) ^ k * w ^ (d + 2 * k) / ((d + 2 * k).factorial : ℂ)‖ ≤
        ((7 : ℝ) ^ d / (d.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
    intro k
    simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    calc ‖w‖ ^ (d + 2 * k) / ((d + 2 * k).factorial : ℝ)
        ≤ (7 : ℝ) ^ (d + 2 * k) / ((d + 2 * k).factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw _) (by positivity)
      _ ≤ ((7 : ℝ) ^ d / (d.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := tail_even_step_bound hd k
  have hnorm_sum : Summable (fun k : ℕ => ‖(-1 : ℂ) ^ k * w ^ (d + 2 * k) / ((d + 2 * k).factorial : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hnorm_le hdom_sum
  calc ‖∑' k : ℕ, (-1 : ℂ) ^ k * w ^ (d + 2 * k) / ((d + 2 * k).factorial : ℂ)‖
      ≤ ∑' k : ℕ, ‖(-1 : ℂ) ^ k * w ^ (d + 2 * k) / ((d + 2 * k).factorial : ℂ)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, ((7 : ℝ) ^ d / (d.factorial : ℝ)) * (1 / 2 : ℝ) ^ k :=
        hnorm_sum.tsum_le_tsum hnorm_le hdom_sum
    _ = ((7 : ℝ) ^ d / (d.factorial : ℝ)) * 2 := by
        rw [tsum_mul_left, tsum_geometric_two]
    _ ≤ (1 / 1000 : ℝ) * 2 :=
        mul_le_mul_of_nonneg_right (seven_pow_div_factorial_lt (by omega)) (by norm_num)
    _ = 2 / 1000 := by norm_num

private lemma two_pi_norm_le_seven {z : ℂ} (hz : ‖z‖ ≤ 21 / 20) :
    ‖2 * (π : ℂ) * z‖ ≤ 7 := by
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < π := Real.pi_pos
  have h1 : ‖2 * (π : ℂ) * z‖ = 2 * π * ‖z‖ := by
    simp [Complex.norm_real, Real.norm_of_nonneg hpi_pos.le]
  rw [h1]
  nlinarith [norm_nonneg z]

private lemma bern_scaled_approx_even {m : ℕ} (hm : 32 ≤ m) {z : ℂ} (hz : ‖z‖ ≤ 21 / 20) :
    ‖-(2 * π : ℂ) ^ (2 * m) / (2 * ((2 * m).factorial : ℂ)) * (bernPolyC (2 * m)).eval z -
      (-1 : ℂ) ^ m * Complex.cos (2 * π * z)‖ < 1 / 10 := by
  set n := 2 * m
  set w : ℂ := 2 * π * z
  have hw : ‖w‖ ≤ 7 := two_pi_norm_le_seven hz
  have hcos : Complex.cos w =
      (∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k * w ^ (2 * k) / ((2 * k).factorial : ℂ)) +
      ∑' k : ℕ, (-1 : ℂ) ^ (k + (m + 1)) * w ^ (2 * (k + (m + 1))) / ((2 * (k + (m + 1))).factorial : ℂ) := by
    have hs := Complex.hasSum_cos w
    rw [← hs.tsum_eq]
    exact (hs.summable.sum_add_tsum_nat_add (m + 1)).symm
  have hcos_fin : (-1 : ℂ) ^ m *
      (∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k * w ^ (2 * k) / ((2 * k).factorial : ℂ)) =
      w ^ n / (n.factorial : ℂ) +
      ∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ)) := by
    rw [← Finset.sum_range_reflect (fun k => (-1 : ℂ) ^ k * w ^ (2 * k) / ((2 * k).factorial : ℂ)) (m + 1)]
    rw [Finset.mul_sum]
    have hrange_eq : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange_eq, Finset.sum_insert (by simp)]
    have h0 : (-1 : ℂ) ^ m * ((-1 : ℂ) ^ (m + 1 - 1 - 0) * w ^ (2 * (m + 1 - 1 - 0)) /
        ((2 * (m + 1 - 1 - 0)).factorial : ℂ)) = w ^ n / (n.factorial : ℂ) := by
      have h1 : m + 1 - 1 - 0 = m := by omega
      rw [h1, ← mul_div_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num [n]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r ≤ m := (Finset.mem_Icc.mp hr).2
    have h1 : m + 1 - 1 - r = m - r := by omega
    have h2 : 2 * (m - r) = n - 2 * r := by omega
    rw [h1, h2, ← mul_div_assoc, ← mul_assoc, neg_one_pow_reflect hrm, mul_div_assoc]
  have htail_eq : (-1 : ℂ) ^ m *
      (∑' k : ℕ, (-1 : ℂ) ^ (k + (m + 1)) * w ^ (2 * (k + (m + 1))) / ((2 * (k + (m + 1))).factorial : ℂ)) =
      (-1 : ℂ) * ∑' k : ℕ, (-1 : ℂ) ^ k * w ^ ((n + 2) + 2 * k) / (((n + 2) + 2 * k).factorial : ℂ) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext k
    have hpow : 2 * (k + (m + 1)) = (n + 2) + 2 * k := by omega
    rw [hpow]
    have hneg : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (k + (m + 1)) = (-1 : ℂ) * (-1 : ℂ) ^ k := by
      rw [← pow_add, show m + (k + (m + 1)) = 2 * m + (k + 1) by omega, pow_add, pow_mul]
      norm_num [pow_succ']
    rw [← mul_div_assoc, ← mul_assoc, hneg, mul_assoc, mul_div_assoc]
  have hbern := scaled_bern_split (Or.inl rfl : n = 2 * m ∨ n = 2 * m + 1) (by omega) z
  have hdiff : -(2 * π : ℂ) ^ n / (2 * (n.factorial : ℂ)) * (bernPolyC n).eval z -
      (-1 : ℂ) ^ m * Complex.cos w =
      -(3 / 2 : ℂ) * (w ^ n / (n.factorial : ℂ)) +
      (π / 2 : ℂ) * (w ^ (n - 1) / ((n - 1).factorial : ℂ)) +
      (∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * ((zetaEven r - 1 : ℝ) : ℂ) *
        (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ))) +
      ∑' k : ℕ, (-1 : ℂ) ^ k * w ^ ((n + 2) + 2 * k) / (((n + 2) + 2 * k).factorial : ℂ) := by
    rw [hbern, hcos, mul_add, hcos_fin, htail_eq]
    have hsum_sub : (∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * (zetaEven r : ℂ) *
          (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ))) -
        (∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ))) =
        ∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * ((zetaEven r - 1 : ℝ) : ℂ) *
          (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast; ring
    linear_combination hsum_sub
  rw [hdiff]
  have hb1 : ‖-(3 / 2 : ℂ) * (w ^ n / (n.factorial : ℂ))‖ ≤ (3 / 2 : ℝ) * (1 / 1000) := by
    rw [norm_mul, norm_neg]
    have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
    rw [h32, norm_div, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw n) (by positivity)).trans
      (seven_pow_div_factorial_lt (by omega))
  have hb2 : ‖(π / 2 : ℂ) * (w ^ (n - 1) / ((n - 1).factorial : ℂ))‖ ≤ 2 * (1 / 1000) := by
    rw [norm_mul]
    have hpi2 : ‖(π / 2 : ℂ)‖ ≤ 2 := by
      have : (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Real.pi_lt_d2]
    have hwn : ‖w ^ (n - 1) / ((n - 1).factorial : ℂ)‖ ≤ 1 / 1000 := by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw _) (by positivity)).trans
        (seven_pow_div_factorial_lt (by omega))
    exact mul_le_mul hpi2 hwn (norm_nonneg _) (by norm_num)
  have hb3 := bound_zeta_sum (Or.inl rfl : n = 2 * m ∨ n = 2 * m + 1) (by omega) hw
  have hb4 := tail_tsum_bound (show 64 ≤ n + 2 by omega) hw
  calc ‖-(3 / 2 : ℂ) * (w ^ n / (n.factorial : ℂ)) +
          (π / 2 : ℂ) * (w ^ (n - 1) / ((n - 1).factorial : ℂ)) +
          (∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * ((zetaEven r - 1 : ℝ) : ℂ) *
            (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ))) +
          ∑' k : ℕ, (-1 : ℂ) ^ k * w ^ ((n + 2) + 2 * k) / (((n + 2) + 2 * k).factorial : ℂ)‖
      ≤ ‖-(3 / 2 : ℂ) * (w ^ n / (n.factorial : ℂ)) +
          (π / 2 : ℂ) * (w ^ (n - 1) / ((n - 1).factorial : ℂ)) +
          (∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * ((zetaEven r - 1 : ℝ) : ℂ) *
            (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ)))‖ +
        ‖∑' k : ℕ, (-1 : ℂ) ^ k * w ^ ((n + 2) + 2 * k) / (((n + 2) + 2 * k).factorial : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ (‖-(3 / 2 : ℂ) * (w ^ n / (n.factorial : ℂ)) +
          (π / 2 : ℂ) * (w ^ (n - 1) / ((n - 1).factorial : ℂ))‖ +
        ‖∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * ((zetaEven r - 1 : ℝ) : ℂ) *
          (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ))‖) +
        ‖∑' k : ℕ, (-1 : ℂ) ^ k * w ^ ((n + 2) + 2 * k) / (((n + 2) + 2 * k).factorial : ℂ)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((‖-(3 / 2 : ℂ) * (w ^ n / (n.factorial : ℂ))‖ +
          ‖(π / 2 : ℂ) * (w ^ (n - 1) / ((n - 1).factorial : ℂ))‖) +
        ‖∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * ((zetaEven r - 1 : ℝ) : ℂ) *
          (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ))‖) +
        ‖∑' k : ℕ, (-1 : ℂ) ^ k * w ^ ((n + 2) + 2 * k) / (((n + 2) + 2 * k).factorial : ℂ)‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ < 1 / 10 := by linarith

private lemma bern_scaled_approx_odd {m : ℕ} (hm : 32 ≤ m) {z : ℂ} (hz : ‖z‖ ≤ 21 / 20) :
    ‖-(2 * π : ℂ) ^ (2 * m + 1) / (2 * ((2 * m + 1).factorial : ℂ)) * (bernPolyC (2 * m + 1)).eval z -
      (-1 : ℂ) ^ m * Complex.sin (2 * π * z)‖ < 1 / 10 := by
  set n := 2 * m + 1
  set w : ℂ := 2 * π * z
  have hw : ‖w‖ ≤ 7 := two_pi_norm_le_seven hz
  have hsin : Complex.sin w =
      (∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k * w ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) +
      ∑' k : ℕ, (-1 : ℂ) ^ (k + (m + 1)) * w ^ (2 * (k + (m + 1)) + 1) /
        ((2 * (k + (m + 1)) + 1).factorial : ℂ) := by
    have hs := Complex.hasSum_sin w
    rw [← hs.tsum_eq]
    exact (hs.summable.sum_add_tsum_nat_add (m + 1)).symm
  have hsin_fin : (-1 : ℂ) ^ m *
      (∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k * w ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) =
      w ^ n / (n.factorial : ℂ) +
      ∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ)) := by
    rw [← Finset.sum_range_reflect (fun k => (-1 : ℂ) ^ k * w ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) (m + 1)]
    rw [Finset.mul_sum]
    have hrange_eq : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange_eq, Finset.sum_insert (by simp)]
    have h0 : (-1 : ℂ) ^ m * ((-1 : ℂ) ^ (m + 1 - 1 - 0) * w ^ (2 * (m + 1 - 1 - 0) + 1) /
        ((2 * (m + 1 - 1 - 0) + 1).factorial : ℂ)) = w ^ n / (n.factorial : ℂ) := by
      have h1 : m + 1 - 1 - 0 = m := by omega
      rw [h1, ← mul_div_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num [n]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r ≤ m := (Finset.mem_Icc.mp hr).2
    have h1 : m + 1 - 1 - r = m - r := by omega
    have h2 : 2 * (m - r) + 1 = n - 2 * r := by omega
    rw [h1, h2, ← mul_div_assoc, ← mul_assoc, neg_one_pow_reflect hrm, mul_div_assoc]
  have htail_eq : (-1 : ℂ) ^ m *
      (∑' k : ℕ, (-1 : ℂ) ^ (k + (m + 1)) * w ^ (2 * (k + (m + 1)) + 1) /
        ((2 * (k + (m + 1)) + 1).factorial : ℂ)) =
      (-1 : ℂ) * ∑' k : ℕ, (-1 : ℂ) ^ k * w ^ ((n + 2) + 2 * k) / (((n + 2) + 2 * k).factorial : ℂ) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext k
    have hpow : 2 * (k + (m + 1)) + 1 = (n + 2) + 2 * k := by omega
    rw [hpow]
    have hneg : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (k + (m + 1)) = (-1 : ℂ) * (-1 : ℂ) ^ k := by
      rw [← pow_add, show m + (k + (m + 1)) = 2 * m + (k + 1) by omega, pow_add, pow_mul]
      norm_num [pow_succ']
    rw [← mul_div_assoc, ← mul_assoc, hneg, mul_assoc, mul_div_assoc]
  have hbern := scaled_bern_split (Or.inr rfl : n = 2 * m ∨ n = 2 * m + 1) (by omega) z
  have hdiff : -(2 * π : ℂ) ^ n / (2 * (n.factorial : ℂ)) * (bernPolyC n).eval z -
      (-1 : ℂ) ^ m * Complex.sin w =
      -(3 / 2 : ℂ) * (w ^ n / (n.factorial : ℂ)) +
      (π / 2 : ℂ) * (w ^ (n - 1) / ((n - 1).factorial : ℂ)) +
      (∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * ((zetaEven r - 1 : ℝ) : ℂ) *
        (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ))) +
      ∑' k : ℕ, (-1 : ℂ) ^ k * w ^ ((n + 2) + 2 * k) / (((n + 2) + 2 * k).factorial : ℂ) := by
    rw [hbern, hsin, mul_add, hsin_fin, htail_eq]
    have hsum_sub : (∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * (zetaEven r : ℂ) *
          (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ))) -
        (∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ))) =
        ∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * ((zetaEven r - 1 : ℝ) : ℂ) *
          (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast; ring
    linear_combination hsum_sub
  rw [hdiff]
  have hb1 : ‖-(3 / 2 : ℂ) * (w ^ n / (n.factorial : ℂ))‖ ≤ (3 / 2 : ℝ) * (1 / 1000) := by
    rw [norm_mul, norm_neg]
    have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
    rw [h32, norm_div, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw n) (by positivity)).trans
      (seven_pow_div_factorial_lt (by omega))
  have hb2 : ‖(π / 2 : ℂ) * (w ^ (n - 1) / ((n - 1).factorial : ℂ))‖ ≤ 2 * (1 / 1000) := by
    rw [norm_mul]
    have hpi2 : ‖(π / 2 : ℂ)‖ ≤ 2 := by
      have : (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Real.pi_lt_d2]
    have hwn : ‖w ^ (n - 1) / ((n - 1).factorial : ℂ)‖ ≤ 1 / 1000 := by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw _) (by positivity)).trans
        (seven_pow_div_factorial_lt (by omega))
    exact mul_le_mul hpi2 hwn (norm_nonneg _) (by norm_num)
  have hb3 := bound_zeta_sum (Or.inr rfl : n = 2 * m ∨ n = 2 * m + 1) (by omega) hw
  have hb4 := tail_tsum_bound (show 64 ≤ n + 2 by omega) hw
  calc ‖-(3 / 2 : ℂ) * (w ^ n / (n.factorial : ℂ)) +
          (π / 2 : ℂ) * (w ^ (n - 1) / ((n - 1).factorial : ℂ)) +
          (∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * ((zetaEven r - 1 : ℝ) : ℂ) *
            (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ))) +
          ∑' k : ℕ, (-1 : ℂ) ^ k * w ^ ((n + 2) + 2 * k) / (((n + 2) + 2 * k).factorial : ℂ)‖
      ≤ ‖-(3 / 2 : ℂ) * (w ^ n / (n.factorial : ℂ)) +
          (π / 2 : ℂ) * (w ^ (n - 1) / ((n - 1).factorial : ℂ)) +
          (∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * ((zetaEven r - 1 : ℝ) : ℂ) *
            (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ)))‖ +
        ‖∑' k : ℕ, (-1 : ℂ) ^ k * w ^ ((n + 2) + 2 * k) / (((n + 2) + 2 * k).factorial : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ (‖-(3 / 2 : ℂ) * (w ^ n / (n.factorial : ℂ)) +
          (π / 2 : ℂ) * (w ^ (n - 1) / ((n - 1).factorial : ℂ))‖ +
        ‖∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * ((zetaEven r - 1 : ℝ) : ℂ) *
          (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ))‖) +
        ‖∑' k : ℕ, (-1 : ℂ) ^ k * w ^ ((n + 2) + 2 * k) / (((n + 2) + 2 * k).factorial : ℂ)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((‖-(3 / 2 : ℂ) * (w ^ n / (n.factorial : ℂ))‖ +
          ‖(π / 2 : ℂ) * (w ^ (n - 1) / ((n - 1).factorial : ℂ))‖) +
        ‖∑ r ∈ Finset.Icc 1 m, (-1 : ℂ) ^ r * ((zetaEven r - 1 : ℝ) : ℂ) *
          (w ^ (n - 2 * r) / ((n - 2 * r).factorial : ℂ))‖) +
        ‖∑' k : ℕ, (-1 : ℂ) ^ k * w ^ ((n + 2) + 2 * k) / (((n + 2) + 2 * k).factorial : ℂ)‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ < 1 / 10 := by linarith

end SeriesApprox

section MainProof

private lemma scale_ne_zero (n : ℕ) :
    -(2 * π : ℂ) ^ n / (2 * (n.factorial : ℂ)) ≠ 0 := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnum : (2 * π : ℂ) ^ n ≠ 0 := pow_ne_zero n (by simp [hpi])
  exact div_ne_zero (neg_ne_zero.mpr hnum) (by simp [hnf])

private lemma a_eq_four_of_even {m : ℕ} (hm : 32 ≤ m) : a (2 * m) = 4 := by
  set n := 2 * m
  let S : Finset ℂ := {(-3 / 4 : ℂ), (-1 / 4 : ℂ), (1 / 4 : ℂ), (3 / 4 : ℂ)}
  have hS_card : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      norm_num
  let G : ℂ → ℂ := fun z => (-1 : ℂ) ^ m * Complex.cos (2 * π * z)
  have hG_diff : Differentiable ℂ G :=
    (differentiable_const _).mul (Complex.differentiable_cos.comp ((differentiable_const _).mul differentiable_id))
  have hS_ball : ∀ r ∈ S, r ∈ ball (0 : ℂ) 1 := by
    intro r hr
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
    rw [mem_ball_zero_iff]
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  have hzero : ∀ z ∈ closedBall (0 : ℂ) 1, G z = 0 ↔ z ∈ S := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have hsign : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    simp only [G, mul_eq_zero, hsign, false_or, cos_two_pi_eq_zero_iff]
    constructor
    · rintro ⟨k, rfl⟩
      have hnorm : ‖(2 * (k : ℂ) + 1) / 4‖ = |(2 * (k : ℝ) + 1) / 4| := by
        have : (2 * (k : ℂ) + 1) / 4 = (((2 * (k : ℝ) + 1) / 4 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm] at hz
      have habs : |(2 * (k : ℝ) + 1)| ≤ 4 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_one (by norm_num)] at hz
        exact hz
      have hk_lo : -2 ≤ k := by
        have : -(4 : ℝ) ≤ 2 * (k : ℝ) + 1 := (abs_le.mp habs).1
        have : (-2 : ℤ) ≤ k := by
          by_contra hlt; push_neg at hlt
          have : (k : ℝ) ≤ -3 := by exact_mod_cast (show k ≤ -3 by omega)
          linarith
        exact this
      have hk_hi : k ≤ 1 := by
        have : 2 * (k : ℝ) + 1 ≤ 4 := (abs_le.mp habs).2
        have : k ≤ 1 := by
          by_contra hgt; push_neg at hgt
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
          linarith
        exact this
      have hcases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by omega
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rcases hcases with rfl | rfl | rfl | rfl <;> norm_num
    · intro hmem
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ⟨-2, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
  have hderiv : ∀ r ∈ S, deriv G r ≠ 0 := by
    intro r hr
    have hGr : Complex.cos (2 * π * r) = 0 := by
      have h0 := (hzero r (ball_subset_closedBall (hS_ball r hr))).mpr hr
      have hsign : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      exact (mul_eq_zero.mp h0).resolve_left hsign
    have hd : deriv G r = (-1 : ℂ) ^ m * deriv (fun w : ℂ => Complex.cos (2 * π * w)) r :=
      (((Complex.differentiable_cos.comp ((differentiable_const _).mul differentiable_id)) r).hasDerivAt.const_mul _).deriv
    rw [hd]
    exact mul_ne_zero (pow_ne_zero m (by norm_num)) (deriv_cos_two_pi_ne_zero hGr)
  have hdom : ∀ z ∈ sphere (0 : ℂ) 1,
      ‖(-(2 * π : ℂ) ^ n / (2 * (n.factorial : ℂ))) * (bernPolyC n).eval z - G z‖ < ‖G z‖ := by
    intro z hz
    have hzn : ‖z‖ ≤ 21 / 20 := by
      rw [mem_sphere_zero_iff_norm] at hz; linarith
    have happrox := bern_scaled_approx_even hm hzn
    have hG_ge : (1 / 10 : ℝ) ≤ ‖G z‖ := by
      simp only [G, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact norm_cos_two_pi_ge_on_sphere_one hz
    exact lt_of_lt_of_le happrox hG_ge
  have hcard := poly_roots_card_eq_of_approx (by norm_num : (0 : ℝ) < 1)
    (bernPolyC n) (bernPolyC_ne_zero n)
    (-(2 * π : ℂ) ^ n / (2 * (n.factorial : ℂ))) (scale_ne_zero n)
    G hG_diff S hS_ball hzero hderiv hdom
  rw [hS_card] at hcard
  simpa [a, bernPolyC, sub_zero] using hcard

private lemma odd_roots_count_balls {m : ℕ} (hm : 32 ≤ m) :
    ((bernPolyC (2 * m + 1)).roots.filter (fun r => ‖r‖ < 9 / 10)).card = 3 ∧
    ((bernPolyC (2 * m + 1)).roots.filter (fun r => ‖r‖ < 21 / 20)).card = 5 ∧
    ((bernPolyC (2 * m + 1)).roots.filter (fun r => ‖r - 1‖ < 1 / 20)).card = 1 ∧
    ((bernPolyC (2 * m + 1)).roots.filter (fun r => ‖r - (-1)‖ < 1 / 20)).card = 1 := by
  set n := 2 * m + 1
  let G : ℂ → ℂ := fun z => (-1 : ℂ) ^ m * Complex.sin (2 * π * z)
  have hG_diff : Differentiable ℂ G :=
    (differentiable_const _).mul (Complex.differentiable_sin.comp ((differentiable_const _).mul differentiable_id))
  have hsign : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hG_deriv : ∀ r : ℂ, G r = 0 → deriv G r ≠ 0 := by
    intro r hr
    have hsr : Complex.sin (2 * π * r) = 0 := (mul_eq_zero.mp hr).resolve_left hsign
    have hd : deriv G r = (-1 : ℂ) ^ m * deriv (fun w : ℂ => Complex.sin (2 * π * w)) r :=
      (((Complex.differentiable_sin.comp ((differentiable_const _).mul differentiable_id)) r).hasDerivAt.const_mul _).deriv
    rw [hd]
    exact mul_ne_zero hsign (deriv_sin_two_pi_ne_zero hsr)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- ball 0 (9/10): 3 roots {-1/2, 0, 1/2}
    let S : Finset ℂ := {(-1 / 2 : ℂ), 0, (1 / 2 : ℂ)}
    have hS_card : S.card = 3 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; norm_num
    have hS_ball : ∀ r ∈ S, r ∈ ball (0 : ℂ) (9 / 10) := by
      intro r hr; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
      rw [mem_ball_zero_iff]; rcases hr with rfl | rfl | rfl <;> norm_num
    have hzero : ∀ z ∈ closedBall (0 : ℂ) (9 / 10), G z = 0 ↔ z ∈ S := by
      intro z hz; rw [mem_closedBall_zero_iff] at hz
      simp only [G, mul_eq_zero, hsign, false_or, sin_two_pi_eq_zero_iff]
      constructor
      · rintro ⟨k, rfl⟩
        have hnorm : ‖(k : ℂ) / 2‖ = |(k : ℝ)| / 2 := by
          have : (k : ℂ) / 2 = (((k : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [hnorm] at hz
        have hk_abs : |(k : ℝ)| ≤ 9 / 5 := by linarith
        have hk_lo : -1 ≤ k := by
          by_contra hlt; push_neg at hlt
          have : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
          linarith [(abs_le.mp hk_abs).1]
        have hk_hi : k ≤ 1 := by
          by_contra hgt; push_neg at hgt
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
          linarith [(abs_le.mp hk_abs).2]
        have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        rcases hcases with rfl | rfl | rfl <;> norm_num
      · intro hmem; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact ⟨-1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
        · exact ⟨1, by norm_num⟩
    have hdom : ∀ z ∈ sphere (0 : ℂ) (9 / 10),
        ‖(-(2 * π : ℂ) ^ n / (2 * (n.factorial : ℂ))) * (bernPolyC n).eval z - G z‖ < ‖G z‖ := by
      intro z hz
      have hzn : ‖z‖ ≤ 21 / 20 := by rw [mem_sphere_zero_iff_norm] at hz; linarith
      have hG_ge : (1 / 10 : ℝ) ≤ ‖G z‖ := by
        simp only [G, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact norm_sin_two_pi_ge_on_sphere_09 hz
      exact lt_of_lt_of_le (bern_scaled_approx_odd hm hzn) hG_ge
    have hcard := poly_roots_card_eq_of_approx (by norm_num : (0 : ℝ) < 9 / 10)
      (bernPolyC n) (bernPolyC_ne_zero n)
      (-(2 * π : ℂ) ^ n / (2 * (n.factorial : ℂ))) (scale_ne_zero n)
      G hG_diff S hS_ball hzero (fun r hr => hG_deriv r ((hzero r (ball_subset_closedBall (hS_ball r hr))).mpr hr)) hdom
    simpa [hS_card, sub_zero] using hcard
  · -- ball 0 (21/20): 5 roots {-1, -1/2, 0, 1/2, 1}
    let S : Finset ℂ := {(-1 : ℂ), (-1 / 2 : ℂ), 0, (1 / 2 : ℂ), 1}
    have hS_card : S.card = 5 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; norm_num
    have hS_ball : ∀ r ∈ S, r ∈ ball (0 : ℂ) (21 / 20) := by
      intro r hr; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
      rw [mem_ball_zero_iff]; rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hzero : ∀ z ∈ closedBall (0 : ℂ) (21 / 20), G z = 0 ↔ z ∈ S := by
      intro z hz; rw [mem_closedBall_zero_iff] at hz
      simp only [G, mul_eq_zero, hsign, false_or, sin_two_pi_eq_zero_iff]
      constructor
      · rintro ⟨k, rfl⟩
        have hnorm : ‖(k : ℂ) / 2‖ = |(k : ℝ)| / 2 := by
          have : (k : ℂ) / 2 = (((k : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [hnorm] at hz
        have hk_abs : |(k : ℝ)| ≤ 21 / 10 := by linarith
        have hk_lo : -2 ≤ k := by
          by_contra hlt; push_neg at hlt
          have : (k : ℝ) ≤ -3 := by exact_mod_cast (show k ≤ -3 by omega)
          linarith [(abs_le.mp hk_abs).1]
        have hk_hi : k ≤ 2 := by
          by_contra hgt; push_neg at hgt
          have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
          linarith [(abs_le.mp hk_abs).2]
        have hcases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        rcases hcases with rfl | rfl | rfl | rfl | rfl <;> norm_num
      · intro hmem; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        · exact ⟨-2, by norm_num⟩
        · exact ⟨-1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
        · exact ⟨1, by norm_num⟩
        · exact ⟨2, by norm_num⟩
    have hdom : ∀ z ∈ sphere (0 : ℂ) (21 / 20),
        ‖(-(2 * π : ℂ) ^ n / (2 * (n.factorial : ℂ))) * (bernPolyC n).eval z - G z‖ < ‖G z‖ := by
      intro z hz
      have hzn : ‖z‖ ≤ 21 / 20 := by rw [mem_sphere_zero_iff_norm] at hz; linarith
      have hG_ge : (1 / 10 : ℝ) ≤ ‖G z‖ := by
        simp only [G, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact norm_sin_two_pi_ge_on_sphere_105 hz
      exact lt_of_lt_of_le (bern_scaled_approx_odd hm hzn) hG_ge
    have hcard := poly_roots_card_eq_of_approx (by norm_num : (0 : ℝ) < 21 / 20)
      (bernPolyC n) (bernPolyC_ne_zero n)
      (-(2 * π : ℂ) ^ n / (2 * (n.factorial : ℂ))) (scale_ne_zero n)
      G hG_diff S hS_ball hzero (fun r hr => hG_deriv r ((hzero r (ball_subset_closedBall (hS_ball r hr))).mpr hr)) hdom
    simpa [hS_card, sub_zero] using hcard
  · -- ball 1 (1/20): 1 root {1}
    let S : Finset ℂ := {1}
    have hS_ball : ∀ r ∈ S, r ∈ ball (1 : ℂ) (1 / 20) := by
      intro r hr; simp only [S, Finset.mem_singleton] at hr; subst hr
      rw [mem_ball, dist_self]; norm_num
    have hzero : ∀ z ∈ closedBall (1 : ℂ) (1 / 20), G z = 0 ↔ z ∈ S := by
      intro z hz; rw [mem_closedBall, dist_eq_norm] at hz
      simp only [G, mul_eq_zero, hsign, false_or, sin_two_pi_eq_zero_iff, S, Finset.mem_singleton]
      constructor
      · rintro ⟨k, rfl⟩
        have hnorm : ‖(k : ℂ) / 2 - 1‖ = |(k : ℝ) - 2| / 2 := by
          have : (k : ℂ) / 2 - 1 = ((((k : ℝ) - 2) / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [hnorm] at hz
        have hk_abs : |(k : ℝ) - 2| ≤ 1 / 10 := by linarith
        have hk2 : k = 2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
            linarith [(abs_le.mp hk_abs).1]
          · have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
            linarith [(abs_le.mp hk_abs).2]
        subst hk2; norm_num
      · rintro rfl; exact ⟨2, by norm_num⟩
    have hdom : ∀ z ∈ sphere (1 : ℂ) (1 / 20),
        ‖(-(2 * π : ℂ) ^ n / (2 * (n.factorial : ℂ))) * (bernPolyC n).eval z - G z‖ < ‖G z‖ := by
      intro z hz
      have hzn : ‖z‖ ≤ 21 / 20 := by
        rw [mem_sphere, dist_eq_norm] at hz
        have h1 : ‖z‖ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := by
          simpa using norm_add_le (z - 1) 1
        rw [hz, norm_one] at h1; linarith
      have hG_ge : (1 / 10 : ℝ) ≤ ‖G z‖ := by
        simp only [G, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact norm_sin_two_pi_ge_on_sphere_one hz
      exact lt_of_lt_of_le (bern_scaled_approx_odd hm hzn) hG_ge
    have hcard := poly_roots_card_eq_of_approx (by norm_num : (0 : ℝ) < 1 / 20)
      (bernPolyC n) (bernPolyC_ne_zero n)
      (-(2 * π : ℂ) ^ n / (2 * (n.factorial : ℂ))) (scale_ne_zero n)
      G hG_diff S hS_ball hzero (fun r hr => hG_deriv r ((hzero r (ball_subset_closedBall (hS_ball r hr))).mpr hr)) hdom
    simpa [S] using hcard
  · -- ball (-1) (1/20): 1 root {-1}
    let S : Finset ℂ := {-1}
    have hS_ball : ∀ r ∈ S, r ∈ ball (-1 : ℂ) (1 / 20) := by
      intro r hr; simp only [S, Finset.mem_singleton] at hr; subst hr
      rw [mem_ball, dist_self]; norm_num
    have hzero : ∀ z ∈ closedBall (-1 : ℂ) (1 / 20), G z = 0 ↔ z ∈ S := by
      intro z hz; rw [mem_closedBall, dist_eq_norm] at hz
      simp only [G, mul_eq_zero, hsign, false_or, sin_two_pi_eq_zero_iff, S, Finset.mem_singleton]
      constructor
      · rintro ⟨k, rfl⟩
        have hnorm : ‖(k : ℂ) / 2 - (-1)‖ = |(k : ℝ) + 2| / 2 := by
          have : (k : ℂ) / 2 - (-1) = ((((k : ℝ) + 2) / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [hnorm] at hz
        have hk_abs : |(k : ℝ) + 2| ≤ 1 / 10 := by linarith
        have hk2 : k = -2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (k : ℝ) ≤ -3 := by exact_mod_cast (show k ≤ -3 by omega)
            linarith [(abs_le.mp hk_abs).1]
          · have : (-1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show -1 ≤ k by omega)
            linarith [(abs_le.mp hk_abs).2]
        subst hk2; norm_num
      · rintro rfl; exact ⟨-2, by norm_num⟩
    have hdom : ∀ z ∈ sphere (-1 : ℂ) (1 / 20),
        ‖(-(2 * π : ℂ) ^ n / (2 * (n.factorial : ℂ))) * (bernPolyC n).eval z - G z‖ < ‖G z‖ := by
      intro z hz
      have hzn : ‖z‖ ≤ 21 / 20 := by
        rw [mem_sphere, dist_eq_norm] at hz
        have h1 : ‖z‖ ≤ ‖z - (-1)‖ + ‖(-1 : ℂ)‖ := by
          simpa using norm_add_le (z - (-1)) (-1)
        rw [hz, norm_neg, norm_one] at h1; linarith
      have hG_ge : (1 / 10 : ℝ) ≤ ‖G z‖ := by
        simp only [G, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact norm_sin_two_pi_ge_on_sphere_neg_one hz
      exact lt_of_lt_of_le (bern_scaled_approx_odd hm hzn) hG_ge
    have hcard := poly_roots_card_eq_of_approx (by norm_num : (0 : ℝ) < 1 / 20)
      (bernPolyC n) (bernPolyC_ne_zero n)
      (-(2 * π : ℂ) ^ n / (2 * (n.factorial : ℂ))) (scale_ne_zero n)
      G hG_diff S hS_ball hzero (fun r hr => hG_deriv r ((hzero r (ball_subset_closedBall (hS_ball r hr))).mpr hr)) hdom
    simpa [S] using hcard

private lemma bernPolyC_eval_ofReal (n : ℕ) (x : ℝ) :
    (bernPolyC n).eval (x : ℂ) = ((((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).eval x : ℝ) : ℂ) := by
  have hmap : bernPolyC n = ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ) := by
    simp only [bernPolyC, Polynomial.map_map]
    congr 1
  rw [hmap]
  exact Polynomial.eval_map_apply (algebraMap ℝ ℂ) x

private lemma bern_real_eval_one_odd {m : ℕ} (hm : 1 ≤ m) :
    (bernPolyC (2 * m + 1)).eval 1 = 0 := by
  have hq : (Polynomial.bernoulli (2 * m + 1)).eval (1 : ℚ) = 0 := by
    rw [Polynomial.bernoulli_eval_one, ← bernoulli_eq_bernoulli'_of_ne_one (by omega)]
    exact bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega)
  have h1 : (bernPolyC (2 * m + 1)).eval (1 : ℂ) =
      algebraMap ℚ ℂ ((Polynomial.bernoulli (2 * m + 1)).eval (1 : ℚ)) := by
    simpa [bernPolyC] using (Polynomial.eval_map_apply (p := Polynomial.bernoulli (2 * m + 1)) (algebraMap ℚ ℂ) (1 : ℚ))
  rw [h1, hq, map_zero]

private lemma bern_real_eval_neg_one_odd {m : ℕ} (hm : 1 ≤ m) :
    ((Polynomial.bernoulli (2 * m + 1)).map (algebraMap ℚ ℝ)).eval (-1 : ℝ) = -((2 * m + 1 : ℕ) : ℝ) := by
  have hq : (Polynomial.bernoulli (2 * m + 1)).eval (-1 : ℚ) = -((2 * m + 1 : ℕ) : ℚ) := by
    have h := Polynomial.bernoulli_eval_neg (2 * m + 1) (1 : ℚ)
    rw [Polynomial.bernoulli_eval_one, ← bernoulli_eq_bernoulli'_of_ne_one (by omega),
      bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega)] at h
    rw [h]
    simp [pow_succ, pow_mul]
  have h1 : ((Polynomial.bernoulli (2 * m + 1)).map (algebraMap ℚ ℝ)).eval (-1 : ℝ) =
      algebraMap ℚ ℝ ((Polynomial.bernoulli (2 * m + 1)).eval (-1 : ℚ)) := by
    simpa using (Polynomial.eval_map_apply (p := Polynomial.bernoulli (2 * m + 1)) (algebraMap ℚ ℝ) (-1 : ℚ))
  rw [h1, hq, map_neg, map_natCast]

private lemma sin_pi_div_ten_ge : (1 / 5 : ℝ) ≤ Real.sin (π / 10) := by
  have h1 := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ π / 10) (by linarith [Real.pi_pos])
  have h2 : (2 / π) * (π / 10) = 1 / 5 := by field_simp; ring
  linarith

private lemma exists_real_root_near_neg_one {m : ℕ} (hm : 32 ≤ m) :
    (Even m → ∃ x : ℝ, -21 / 20 < x ∧ x < -1 ∧ (bernPolyC (2 * m + 1)).eval (x : ℂ) = 0) ∧
    (Odd m → ∃ x : ℝ, -1 < x ∧ x < -19 / 20 ∧ (bernPolyC (2 * m + 1)).eval (x : ℂ) = 0) := by
  set n := 2 * m + 1
  let B : ℝ → ℝ := fun x => ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).eval x
  let F : ℝ → ℝ := fun x => -(2 * π) ^ n / (2 * (n.factorial : ℝ)) * B x
  have hF_cont : Continuous F :=
    continuous_const.mul ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).continuous
  have hF_neg1 : 0 < F (-1) := by
    dsimp only [F, B]
    rw [bern_real_eval_neg_one_odd (by omega)]
    have hpi : 0 < π := Real.pi_pos
    have hnf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnum : (0 : ℝ) < (2 * π) ^ n := by positivity
    have heq : -(2 * π) ^ n / (2 * (n.factorial : ℝ)) * -((n : ℝ)) =
        (2 * π) ^ n * (n : ℝ) / (2 * (n.factorial : ℝ)) := by ring
    rw [heq]
    positivity
  have hF_approx : ∀ x : ℝ, |x| ≤ 21 / 20 →
      |F x - (-1 : ℝ) ^ m * Real.sin (2 * π * x)| < 1 / 10 := by
    intro x hx
    have hzn : ‖(x : ℂ)‖ ≤ 21 / 20 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have h := bern_scaled_approx_odd hm hzn
    rw [bernPolyC_eval_ofReal] at h
    have hcast : -(2 * (π : ℂ)) ^ n / (2 * (n.factorial : ℂ)) * (B x : ℂ) -
        (-1 : ℂ) ^ m * Complex.sin (2 * (π : ℂ) * (x : ℂ)) =
        ((F x - (-1 : ℝ) ^ m * Real.sin (2 * π * x) : ℝ) : ℂ) := by
      dsimp only [F, B]
      have hsin : Complex.sin (2 * (π : ℂ) * (x : ℂ)) = ((Real.sin (2 * π * x) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sin]; congr 1; push_cast; ring
      rw [hsin]; push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hroot_of_F : ∀ x : ℝ, F x = 0 → (bernPolyC n).eval (x : ℂ) = 0 := by
    intro x hFx
    have hscale : -(2 * π) ^ n / (2 * (n.factorial : ℝ)) ≠ 0 := by
      have hpi : π ≠ 0 := Real.pi_ne_zero
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero n (by positivity))) (by positivity)
    have hBx : B x = 0 := (mul_eq_zero.mp hFx).resolve_left hscale
    rw [bernPolyC_eval_ofReal]
    change (B x : ℂ) = 0
    rw [hBx, Complex.ofReal_zero]
  constructor
  · intro heven
    have hsin_val : (-1 : ℝ) ^ m * Real.sin (2 * π * (-21 / 20)) = -Real.sin (π / 10) := by
      rw [heven.neg_one_pow, one_mul]
      have h1 : 2 * π * (-21 / 20 : ℝ) = -(π / 10) - 2 * π := by ring
      rw [h1, Real.sin_sub_two_pi, Real.sin_neg]
    have hF_lo : F (-21 / 20) < 0 := by
      have ha := hF_approx (-21 / 20) (by norm_num)
      rw [hsin_val] at ha
      have hle := (abs_lt.mp ha).2
      linarith [sin_pi_div_ten_ge]
    have hmem : (0 : ℝ) ∈ Set.Icc (F (-21 / 20)) (F (-1)) := ⟨hF_lo.le, hF_neg1.le⟩
    obtain ⟨x, hx_Icc, hFx⟩ := intermediate_value_Icc (by norm_num : (-21 / 20 : ℝ) ≤ -1)
      hF_cont.continuousOn hmem
    have hx_ne1 : x ≠ -21 / 20 := by intro h; subst h; linarith
    have hx_ne2 : x ≠ -1 := by intro h; subst h; linarith
    exact ⟨x, lt_of_le_of_ne hx_Icc.1 hx_ne1.symm, lt_of_le_of_ne hx_Icc.2 hx_ne2, hroot_of_F x hFx⟩
  · intro hodd
    have hsin_val : (-1 : ℝ) ^ m * Real.sin (2 * π * (-19 / 20)) = -Real.sin (π / 10) := by
      rw [hodd.neg_one_pow]
      have h1 : 2 * π * (-19 / 20 : ℝ) = π / 10 - 2 * π := by ring
      rw [h1, Real.sin_sub_two_pi]
      ring
    have hF_hi : F (-19 / 20) < 0 := by
      have ha := hF_approx (-19 / 20) (by norm_num)
      rw [hsin_val] at ha
      have hle := (abs_lt.mp ha).2
      linarith [sin_pi_div_ten_ge]
    have hmem : (0 : ℝ) ∈ Set.Icc (F (-19 / 20)) (F (-1)) := ⟨hF_hi.le, hF_neg1.le⟩
    obtain ⟨x, hx_Icc, hFx⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ -19 / 20)
      hF_cont.continuousOn hmem
    have hx_ne1 : x ≠ -1 := by intro h; subst h; linarith
    have hx_ne2 : x ≠ -19 / 20 := by intro h; subst h; linarith
    exact ⟨x, lt_of_le_of_ne hx_Icc.1 hx_ne1.symm, lt_of_le_of_ne hx_Icc.2 hx_ne2, hroot_of_F x hFx⟩

private lemma multiset_card_partition_three {α : Type*} [DecidableEq α] (M : Multiset α)
    (p₁ p₂ p₃ : α → Prop) [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃]
    (h12 : ∀ x, p₁ x → ¬p₂ x) (h13 : ∀ x, p₁ x → ¬p₃ x) (h23 : ∀ x, p₂ x → ¬p₃ x)
    (hsum : (M.filter p₁).card + (M.filter p₂).card + (M.filter p₃).card = M.card) :
    M = M.filter p₁ + M.filter p₂ + M.filter p₃ := by
  set U : Multiset α := M.filter p₁ + M.filter p₂ + M.filter p₃
  have hle : U ≤ M := by
    rw [Multiset.le_iff_count]
    intro x
    simp only [U, Multiset.count_add, Multiset.count_filter]
    by_cases h1 : p₁ x
    · simp [h1, h12 x h1, h13 x h1]
    · by_cases h2 : p₂ x
      · simp [h1, h2, h23 x h2]
      · by_cases h3 : p₃ x
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
  have hcard : U.card = M.card := by
    simp only [U, Multiset.card_add]
    exact hsum
  exact (Multiset.eq_of_le_of_card_le hle hcard.ge).symm

private lemma a_eq_odd {m : ℕ} (hm : 32 ≤ m) :
    a (2 * m + 1) = if (2 * m + 1) % 4 = 1 then 3 else 4 := by
  set n := 2 * m + 1
  set P := bernPolyC n
  obtain ⟨h3, h5, h1p, h1m⟩ := odd_roots_count_balls hm
  set M : Multiset ℂ := P.roots.filter (fun z => ‖z‖ < 21 / 20)
  have hM_card : M.card = 5 := h5
  have hM_f1 : M.filter (fun z => ‖z‖ < 9 / 10) = P.roots.filter (fun z => ‖z‖ < 9 / 10) := by
    rw [Multiset.filter_filter]
    refine Multiset.filter_congr fun z _ => ?_
    exact ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩
  have hM_f2 : M.filter (fun z => ‖z - 1‖ < 1 / 20) = P.roots.filter (fun z => ‖z - 1‖ < 1 / 20) := by
    rw [Multiset.filter_filter]
    refine Multiset.filter_congr fun z _ => ?_
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have htri : ‖z‖ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (z - 1) 1
    rw [norm_one] at htri; linarith
  have hM_f3 : M.filter (fun z => ‖z - (-1)‖ < 1 / 20) = P.roots.filter (fun z => ‖z - (-1)‖ < 1 / 20) := by
    rw [Multiset.filter_filter]
    refine Multiset.filter_congr fun z _ => ?_
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have htri : ‖z‖ ≤ ‖z - (-1)‖ + ‖(-1 : ℂ)‖ := by simpa using norm_add_le (z - (-1)) (-1)
    rw [norm_neg, norm_one] at htri; linarith
  have hpart : M = M.filter (fun z => ‖z‖ < 9 / 10) +
      M.filter (fun z => ‖z - 1‖ < 1 / 20) +
      M.filter (fun z => ‖z - (-1)‖ < 1 / 20) := by
    refine multiset_card_partition_three M _ _ _ ?_ ?_ ?_ ?_
    · intro z h1 h2
      have htri : ‖(1 : ℂ)‖ ≤ ‖z‖ + ‖z - 1‖ := by
        have := norm_sub_le z (z - 1); simpa using this
      rw [norm_one] at htri; linarith
    · intro z h1 h3
      have htri : ‖(-1 : ℂ)‖ ≤ ‖z‖ + ‖z - (-1)‖ := by
        have := norm_sub_le z (z - (-1)); simpa using this
      rw [norm_neg, norm_one] at htri; linarith
    · intro z h2 h3
      have htri : ‖(2 : ℂ)‖ ≤ ‖z - (-1)‖ + ‖z - 1‖ := by
        have := norm_sub_le (z - (-1)) (z - 1)
        have heq : (z - (-1)) - (z - 1) = (2 : ℂ) := by ring
        rw [heq] at this; exact this
      have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2n] at htri; linarith
    · rw [hM_f1, hM_f2, hM_f3, h3, h1p, h1m, hM_card]
  have h1_mem : (1 : ℂ) ∈ M.filter (fun z => ‖z - 1‖ < 1 / 20) := by
    rw [hM_f2, Multiset.mem_filter, Polynomial.mem_roots (bernPolyC_ne_zero n)]
    exact ⟨bern_real_eval_one_odd (by omega), by norm_num⟩
  have hM2_eq : M.filter (fun z => ‖z - 1‖ < 1 / 20) = {(1 : ℂ)} := by
    obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp (hM_f2.symm ▸ h1p)
    rw [hw] at h1_mem ⊢
    rw [Multiset.mem_singleton.mp h1_mem]
  have ha_eq : a n = (M.filter (fun z => ‖z‖ < 1)).card := by
    change (P.roots.filter (fun z => ‖z‖ < 1)).card = (M.filter (fun z => ‖z‖ < 1)).card
    congr 1
    rw [Multiset.filter_filter]
    symm
    refine Multiset.filter_congr fun z _ => ?_
    exact ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩
  have hfilt_split : M.filter (fun z => ‖z‖ < 1) =
      M.filter (fun z => ‖z‖ < 9 / 10) +
      (M.filter (fun z => ‖z - (-1)‖ < 1 / 20)).filter (fun z => ‖z‖ < 1) := by
    conv_lhs => rw [hpart]
    rw [Multiset.filter_add, Multiset.filter_add, hM2_eq]
    have hf1 : (M.filter (fun z => ‖z‖ < 9 / 10)).filter (fun z => ‖z‖ < 1) =
        M.filter (fun z => ‖z‖ < 9 / 10) := by
      rw [Multiset.filter_eq_self]
      intro z hz
      exact lt_trans (Multiset.mem_filter.mp hz).2 (by norm_num)
    have hf2 : ({(1 : ℂ)} : Multiset ℂ).filter (fun z => ‖z‖ < 1) = 0 := by
      simp
    rw [hf1, hf2, add_zero]
  rw [ha_eq, hfilt_split, Multiset.card_add, hM_f1, h3]
  obtain ⟨heven_ex, hodd_ex⟩ := exists_real_root_near_neg_one hm
  rcases Nat.even_or_odd m with hev | hod
  · have hmod : (2 * m + 1) % 4 = 1 := by rcases hev with ⟨k, rfl⟩; omega
    rw [if_pos hmod]
    obtain ⟨x, hx1, hx2, hxroot⟩ := heven_ex hev
    have hx_mem : (x : ℂ) ∈ M.filter (fun z => ‖z - (-1)‖ < 1 / 20) := by
      rw [hM_f3, Multiset.mem_filter, Polynomial.mem_roots (bernPolyC_ne_zero n)]
      refine ⟨hxroot, ?_⟩
      have : (x : ℂ) - (-1) = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have hM3_eq : M.filter (fun z => ‖z - (-1)‖ < 1 / 20) = {(x : ℂ)} := by
      obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp (hM_f3.symm ▸ h1m)
      rw [hw] at hx_mem ⊢
      rw [Multiset.mem_singleton.mp hx_mem]
    rw [hM3_eq]
    have hnot : ¬‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, not_lt]
      have : 1 < -x := by linarith
      linarith [neg_le_abs x]
    rw [Multiset.filter_singleton, if_neg hnot]
    simp
  · have hmod : (2 * m + 1) % 4 ≠ 1 := by rcases hod with ⟨k, rfl⟩; omega
    rw [if_neg hmod]
    obtain ⟨x, hx1, hx2, hxroot⟩ := hodd_ex hod
    have hx_mem : (x : ℂ) ∈ M.filter (fun z => ‖z - (-1)‖ < 1 / 20) := by
      rw [hM_f3, Multiset.mem_filter, Polynomial.mem_roots (bernPolyC_ne_zero n)]
      refine ⟨hxroot, ?_⟩
      have : (x : ℂ) - (-1) = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have hM3_eq : M.filter (fun z => ‖z - (-1)‖ < 1 / 20) = {(x : ℂ)} := by
      obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp (hM_f3.symm ▸ h1m)
      rw [hw] at hx_mem ⊢
      rw [Multiset.mem_singleton.mp hx_mem]
    rw [hM3_eq]
    have hlt : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    rw [Multiset.filter_singleton, if_pos hlt]
    simp

end MainProof

end OMA.S_oeis_a284849

theorem OMA.solution : type_of% @OMA.S_oeis_a284849.main := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmod : (m + m) % 4 ≠ 1 := by omega
    rw [if_neg hmod, ← two_mul]
    exact OMA.S_oeis_a284849.a_eq_four_of_even (by omega)
  · exact OMA.S_oeis_a284849.a_eq_odd (by omega)

