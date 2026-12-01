import OMAStatements.S_mo_136063

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

open OMA.S_mo_136063

private theorem clamp_eq {T : ℝ≥0} (x : Icc (0:ℝ) (T:ℝ)) : clip T x = x := by
  apply Subtype.ext
  change max 0 (min (T:ℝ) (x:ℝ)) = x
  rw [min_eq_right x.2.2, max_eq_right x.2.1]

private theorem extend_in {T : ℝ≥0} (F : State T) {x : ℝ} (hx : x ∈ Icc (0:ℝ) (T:ℝ)) :
    extend F x = F ⟨x,hx⟩ := by
  change F (clip T x) = _
  rw [clamp_eq (⟨x,hx⟩ : Icc (0:ℝ) (T:ℝ))]

private theorem tilt_extend {T : ℝ≥0} (r : ℝ) (F : State T) {x : ℝ} (hx : x ∈ Icc (0:ℝ) (T:ℝ)) :
    extend (tilt r F) x = Real.exp (-(r*x)) * extend F x := by
  rw [extend_in (tilt r F) hx, extend_in F hx]
  rfl

private theorem weight_nonneg (d : ℕ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ weight d u := by
  unfold weight
  exact mul_nonneg (sub_nonneg.mpr hu.2) (pow_nonneg hu.1 _)

private theorem weight_integral (d : ℕ) : (∫ u in (0:ℝ)..1, weight d u) = (critical d)⁻¹ := by
  have h : ∀ u : ℝ, weight d u = u^d-u^(d+1) := by intro u; rw [weight,pow_succ]; ring
  have hi : IntervalIntegrable (fun u : ℝ => u^d) volume 0 1 :=
    (continuous_id.pow d).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun u : ℝ => u^(d+1)) volume 0 1 :=
    (continuous_id.pow (d+1)).intervalIntegrable _ _
  rw [show weight d = _ from funext h, intervalIntegral.integral_sub hi hj, integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one, critical]
  have h₁ : (d:ℝ)+1 ≠ 0 := by positivity
  have h₂ : (d:ℝ)+1+1 ≠ 0 := by positivity
  have h₃ : (d:ℝ)+2 ≠ 0 := by positivity
  field_simp [h₁,h₂,h₃]
  ring

private theorem critical_pos (d : ℕ) : 0 < critical d := by unfold critical; positivity

private theorem kernel_bound {T : ℝ≥0} (d : ℕ) (H F : State T) :
    ‖applyKernel d H F‖ ≤ (‖H‖ / critical d)*‖F‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (div_nonneg (norm_nonneg _) (critical_pos d).le)
    (norm_nonneg _))).2
  intro x
  let f (u : ℝ) := weight d u * extend H ((x:ℝ)*(1-u)) * extend F ((x:ℝ)*u)
  let C := ‖H‖ * ‖F‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc : Continuous (fun u : ℝ => C*weight d u) := by unfold weight; fun_prop
  have he (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) : ‖f u‖ ≤ C*weight d u := by
    have hw := weight_nonneg d (Ioc_subset_Icc_self hu)
    have hh := ContinuousMap.norm_coe_le_norm H (clip T ((x:ℝ)*(1-u)))
    have hf := ContinuousMap.norm_coe_le_norm F (clip T ((x:ℝ)*u))
    change ‖extend H ((x:ℝ)*(1-u))‖ ≤ ‖H‖ at hh
    change ‖extend F ((x:ℝ)*u)‖ ≤ ‖F‖ at hf
    rw [show f u = weight d u * extend H ((x:ℝ)*(1-u)) * extend F ((x:ℝ)*u) by rfl,
      norm_mul,norm_mul,Real.norm_of_nonneg hw]
    calc
      _ ≤ (weight d u*‖H‖)*‖F‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hh hw) hf (norm_nonneg _) (mul_nonneg hw (norm_nonneg _))
      _ = _ := by dsimp [C]; ring
  have H' := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (a:=0) (b:=1)
    (f:=f) (by norm_num) (Eventually.of_forall he) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, weight_integral] at H'
  change ‖∫ u in (0:ℝ)..1, f u‖ ≤ _
  exact H'.trans_eq (by dsimp [C]; rw [div_eq_mul_inv]; ring)

private noncomputable def kernelLinear {T : ℝ≥0} (d : ℕ) (H : State T) : State T →ₗ[ℝ] State T where
  toFun := applyKernel d H
  map_add' F G := by
    ext x
    change (∫ u in (0:ℝ)..1, weight d u * extend H ((x:ℝ)*(1-u)) * (extend F ((x:ℝ)*u) + extend G ((x:ℝ)*u))) =
      (∫ u in (0:ℝ)..1, weight d u * extend H ((x:ℝ)*(1-u)) * extend F ((x:ℝ)*u)) +
      (∫ u in (0:ℝ)..1, weight d u * extend H ((x:ℝ)*(1-u)) * extend G ((x:ℝ)*u))
    simp only [mul_add]
    apply intervalIntegral.integral_add <;> apply Continuous.intervalIntegrable <;> unfold weight <;> fun_prop
  map_smul' r F := by
    ext x
    change (∫ u in (0:ℝ)..1, weight d u * extend H ((x:ℝ)*(1-u)) * (r*extend F ((x:ℝ)*u))) =
      r*(∫ u in (0:ℝ)..1, weight d u * extend H ((x:ℝ)*(1-u)) * extend F ((x:ℝ)*u))
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    ring

private noncomputable def kernelCLM {T : ℝ≥0} (d : ℕ) (H : State T) : State T →L[ℝ] State T :=
  (kernelLinear d H).mkContinuous (‖H‖ / critical d) (kernel_bound d H)


private theorem term_bound {T : ℝ≥0} (d : ℕ) (H G : State T) (n : ℕ) :
    ‖neumannTerm d H G n‖ ≤ (‖H‖ / critical d)^n * ‖G‖ := by
  let r := ‖H‖ / critical d
  have hr : 0 ≤ r := div_nonneg (norm_nonneg _) (critical_pos d).le
  induction n with
  | zero => simp [neumannTerm]
  | succ n ih =>
    change ‖applyKernel d H (neumannTerm d H G n)‖ ≤ r^(n+1)*‖G‖
    calc
      _ ≤ r*‖neumannTerm d H G n‖ := kernel_bound d H _
      _ ≤ r*(r^n*‖G‖) := mul_le_mul_of_nonneg_left ih hr
      _ = _ := by rw [pow_succ]; ring

private theorem kernel_contraction {T : ℝ≥0} (d : ℕ) (H G : State T) (hH : ‖H‖ < critical d) :
    let r := ‖H‖ / critical d
    ∃ F : State T, F = G + applyKernel d H F ∧ HasSum (neumannTerm d H G) F ∧
      (∀ j : ℕ, ‖F - ∑ n ∈ Finset.range j, neumannTerm d H G n‖ ≤ (r^j*‖G‖)/(1-r)) ∧
      (∀ F' : State T, F' = G + applyKernel d H F' → F' = F) := by
  let r := ‖H‖ / critical d
  let K := kernelCLM d H
  let u := neumannTerm d H G
  have hr₀ : 0 ≤ r := div_nonneg (norm_nonneg _) (critical_pos d).le
  have hr₁ : r < 1 := (div_lt_one (critical_pos d)).2 hH
  have hg := summable_geometric_of_lt_one hr₀ hr₁
  have huN : Summable (fun n => ‖u n‖) :=
    (hg.mul_right ‖G‖).of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound d H G)
  have hu : Summable u := huN.of_norm
  let F : State T := ∑' n, u n
  have hK (P : State T) : K P = applyKernel d H P := rfl
  have Hu : ∀ n : ℕ, K (u n) = u (n+1) := fun _ => rfl
  have hF : F = G + applyKernel d H F := by
    change (∑' n, u n) = G + K (∑' n, u n)
    rw [K.map_tsum hu]
    simp_rw [Hu]
    exact hu.tsum_eq_zero_add
  refine ⟨F, hF, hu.hasSum, ?_, ?_⟩
  · intro j
    have hs := hu.sum_add_tsum_nat_add j
    have hF' : F - (∑ n ∈ Finset.range j, u n) = ∑' n, u (n+j) := by
      change (∑' n, u n) - _ = _
      rw [← hs, add_sub_cancel_left]
    have hb (n : ℕ) : ‖u (n+j)‖ ≤ r^n*(r^j*‖G‖) := by
      simpa only [pow_add,mul_assoc] using term_bound d H G (n+j)
    have hp : Summable (fun n => r^n*(r^j*‖G‖)) := hg.mul_right _
    have huj : Summable (fun n => ‖u (n+j)‖) := hp.of_nonneg_of_le (fun _ => norm_nonneg _) hb
    rw [hF']
    calc
      ‖∑' n, u (n+j)‖ ≤ ∑' n, ‖u (n+j)‖ := norm_tsum_le_tsum_norm huj
      _ ≤ ∑' n, r^n*(r^j*‖G‖) := huj.tsum_le_tsum hb hp
      _ = _ := by rw [tsum_mul_right, tsum_geometric_of_lt_one hr₀ hr₁, div_eq_mul_inv, mul_comm]
  · intro P hP
    have hD : P-F = K (P-F) := by
      rw [map_sub, hK, hK]
      nth_rw 1 [hP,hF]
      abel
    have hs : ‖P-F‖ ≤ r*‖P-F‖ := by
      calc
        _ = ‖K (P-F)‖ := congrArg norm hD
        _ ≤ _ := kernel_bound d H _
    have hn : ‖P-F‖ = 0 := by
      by_contra h
      have hp : 0 < ‖P-F‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
      have H := mul_lt_mul_of_pos_right hr₁ hp
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)

private theorem mul_mem {T : ℝ≥0} (x : Icc (0:ℝ) (T:ℝ)) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (x:ℝ)*u ∈ Icc (0:ℝ) (T:ℝ) :=
  ⟨mul_nonneg x.2.1 hu.1, (mul_le_of_le_one_right x.2.1 hu.2).trans x.2.2⟩

private theorem one_sub_mem {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 1-u ∈ Icc (0:ℝ) 1 := by
  exact ⟨by linarith [hu.2], by linarith [hu.1]⟩

private theorem tilt_apply {T : ℝ≥0} (r : ℝ) (F : State T) (x : Icc (0:ℝ) (T:ℝ)) :
    tilt r F x = Real.exp (-(r*(x:ℝ))) * F x := rfl

private theorem tilt_kernel {T : ℝ≥0} (d : ℕ) (r : ℝ) (H F : State T) :
    applyKernel d (tilt r H) (tilt r F) = tilt r (applyKernel d H F) := by
  ext x
  change (∫ u in (0:ℝ)..1, weight d u * extend (tilt r H) ((x:ℝ)*(1-u)) * extend (tilt r F) ((x:ℝ)*u)) =
    Real.exp (-(r*(x:ℝ))) * (∫ u in (0:ℝ)..1, weight d u * extend H ((x:ℝ)*(1-u)) * extend F ((x:ℝ)*u))
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
  intro u hu
  have hu' : u ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hu
  dsimp only
  rw [tilt_extend r H (mul_mem x (one_sub_mem hu')), tilt_extend r F (mul_mem x hu')]
  have h : Real.exp (-(r*((x:ℝ)*(1-u)))) * Real.exp (-(r*((x:ℝ)*u))) = Real.exp (-(r*(x:ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← h]
  ring

private theorem tilt_add {T : ℝ≥0} (r : ℝ) (F G : State T) : tilt r (F+G) = tilt r F + tilt r G := by
  ext x
  simp [tilt_apply, mul_add]

private theorem tilt_cancel {T : ℝ≥0} (r : ℝ) (F : State T) : tilt (-r) (tilt r F) = F := by
  ext x
  simp only [tilt_apply, ← mul_assoc, ← Real.exp_add]
  have h : -(-r*(x:ℝ)) + -(r*(x:ℝ)) = 0 := by ring
  rw [h, Real.exp_zero, one_mul]

private theorem tilt_injective {T : ℝ≥0} (r : ℝ) : Function.Injective (tilt (T:=T) r) := by
  intro F G h
  have h' := congrArg (tilt (-r)) h
  simpa only [tilt_cancel] using h'

private theorem clippedConvolution {T : ℝ≥0} (d : ℕ) (H F : State T) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) (T:ℝ)) :
    (1/t^2) * (∫ s in (0:ℝ)..t, (t-s) * extend H (t-s) * (s^d * extend F s)) =
      t^d * applyKernel d H F ⟨t,Ioc_subset_Icc_self ht⟩ := by
  let f (s : ℝ) := (t-s)*extend H (t-s)*(s^d*extend F s)
  let g (u : ℝ) := weight d u * extend H (t*(1-u)) * extend F (t*u)
  have hh := intervalIntegral.integral_comp_mul_left (f:=f) (a:=0) (b:=1) (c:=t) (ne_of_gt ht.1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hh
  have he (u : ℝ) : f (t*u) = t^(d+1) * g u := by
    dsimp [f,g,weight]
    rw [show t-t*u = t*(1-u) from by ring, mul_pow, pow_succ]
    ring
  simp only [he, intervalIntegral.integral_const_mul] at hh
  change (1/t^2) * (∫ s in (0:ℝ)..t, f s) = t^d * (∫ u in (0:ℝ)..1, g u)
  have hh' : (∫ s in (0:ℝ)..t, f s) = t*(t^(d+1)*(∫ u in (0:ℝ)..1, g u)) := by
    rw [hh, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht.1), one_mul]
  rw [hh', pow_succ]
  field_simp [ne_of_gt ht.1]
  ring

private theorem solves_iff {T : ℝ≥0} (hT : 0 < T) (d : ℕ) (H G F : State T) :
    Solves d H G F ↔ F = G + applyKernel d H F := by
  constructor
  · intro h
    let K := applyKernel d H F
    have hclosed : IsClosed {t : ℝ | extend F t = extend G t + extend K t} :=
      isClosed_eq (extend F).continuous ((extend G).continuous.add (extend K).continuous)
    have hall : Ioc (0:ℝ) (T:ℝ) ⊆ {t : ℝ | extend F t = extend G t + extend K t} := by
      intro t ht
      specialize h t ht
      rw [clippedConvolution d H F ht, ← extend_in K (Ioc_subset_Icc_self ht), ← mul_add] at h
      exact mul_left_cancel₀ (pow_ne_zero _ (ne_of_gt ht.1)) h
    have hor : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT
    have hh := closure_minimal hall hclosed
    rw [closure_Ioc (ne_of_lt hor)] at hh
    ext x
    have H : extend F x = extend G x + extend K x := hh x.2
    rw [extend_in F x.2, extend_in G x.2, extend_in K x.2] at H
    exact H
  · intro h t ht
    rw [clippedConvolution d H F ht, ← extend_in (applyKernel d H F) (Ioc_subset_Icc_self ht), ← mul_add]
    congr 1
    exact congrArg (fun P : State T => extend P t) h

private theorem tilt_small {T : ℝ≥0} (d : ℕ) (H : State T) (hH : |extend H 0| < critical d) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ‖tilt ρ H‖ < critical d := by
  let C := (|extend H 0| + critical d)/2
  have hc : 0 < C := by dsimp [C]; linarith [critical_pos d, abs_nonneg (extend H 0)]
  have hs : |extend H 0| < C := by dsimp [C]; linarith
  have hCT : C < critical d := by dsimp [C]; linarith
  have Hnear : {s : ℝ | |extend H s| < C} ∈ 𝓝 (0:ℝ) :=
    (extend H).continuous.abs.continuousAt.eventually_lt continuousAt_const hs
  obtain ⟨ε,hε,hclose⟩ := Metric.mem_nhds_iff.mp Hnear
  let ρ := ‖H‖/(C*ε)
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  refine ⟨ρ,hρ,?_⟩
  apply lt_of_le_of_lt ((ContinuousMap.norm_le _ hc.le).2 ?_) hCT
  intro x
  rw [tilt_apply,norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _),Real.norm_eq_abs]
  by_cases hx : (x:ℝ) < ε
  · have hb : (x:ℝ) ∈ Metric.ball (0:ℝ) ε := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg x.2.1] using hx
    have Hx : |extend H x| < C := hclose hb
    rw [extend_in H x.2] at Hx
    have h₁ : Real.exp (-(ρ*(x:ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hρ x.2.1))
    exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans Hx.le
  · have hεx : ε ≤ (x:ℝ) := le_of_not_gt hx
    have hb : ‖H‖ ≤ C*Real.exp (ρ*(x:ℝ)) := by
      have hh : ‖H‖ ≤ C*(ρ*(x:ℝ)) := by
        have he : C*(ρ*ε) = ‖H‖ := by dsimp [ρ]; field_simp [hc.ne',hε.ne']
        rw [← he]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεx hρ) hc.le
      have hd : ρ*(x:ℝ) ≤ Real.exp (ρ*(x:ℝ)) := by linarith [Real.add_one_le_exp (ρ*(x:ℝ))]
      exact hh.trans (mul_le_mul_of_nonneg_left hd hc.le)
    rw [Real.exp_neg]
    have hn : |H x| ≤ ‖H‖ := by
      simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm H x
    have he := (div_le_iff₀ (Real.exp_pos (ρ*(x:ℝ)))).2 (hn.trans hb)
    simpa only [div_eq_mul_inv,mul_comm] using he

private theorem weighted_resolvent {T : ℝ≥0} (hT : 0 < T) (d : ℕ) (H G : State T)
    (hH : |extend H 0| < critical d) :
    ∃ (ρ : ℝ), 0 ≤ ρ ∧ ‖tilt ρ H‖ < critical d ∧
      ∃ (F : State T), Solves d H G F ∧
        HasSum (neumannTerm d (tilt ρ H) (tilt ρ G)) (tilt ρ F) ∧
        (∀ j : ℕ, ‖tilt ρ F - ∑ n ∈ Finset.range j, neumannTerm d (tilt ρ H) (tilt ρ G) n‖ ≤
          ((‖tilt ρ H‖/critical d)^j * ‖tilt ρ G‖)/(1-‖tilt ρ H‖/critical d)) ∧
        (∀ F' : State T, Solves d H G F' → F' = F) := by
  obtain ⟨ρ,hρ,hρH⟩ := tilt_small d H hH
  obtain ⟨Z,hZ,hSum,hB,hUnique⟩ := kernel_contraction d (tilt ρ H) (tilt ρ G) hρH
  let F := tilt (-ρ) Z
  have hF : tilt ρ F = Z := by simpa only [F,neg_neg] using tilt_cancel (-ρ) Z
  refine ⟨ρ,hρ,hρH,F,?_,?_,?_,?_⟩
  · apply (solves_iff hT d H G F).2
    apply tilt_injective ρ
    rw [tilt_add, ← tilt_kernel, hF]
    exact hZ
  · simpa only [hF] using hSum
  · simpa only [hF] using hB
  · intro P hP
    have h0 := congrArg (tilt ρ) ((solves_iff hT d H G P).1 hP)
    rw [tilt_add, ← tilt_kernel] at h0
    exact (tilt_injective ρ) ((hUnique _ h0).trans hF.symm)

private theorem kernel_at_zero {T : ℝ≥0} (d : ℕ) (H F : State T) :
    extend (applyKernel d H F) 0 = (extend H 0 * extend F 0)/critical d := by
  have hz : (0:ℝ) ∈ Icc (0:ℝ) (T:ℝ) := ⟨le_rfl,T.2⟩
  rw [extend_in _ hz]
  change (∫ u in (0:ℝ)..1, weight d u * extend H ((0:ℝ)*(1-u)) * extend F ((0:ℝ)*u)) = _
  simp only [zero_mul]
  have h : (fun u : ℝ => weight d u * extend H 0 * extend F 0) =
      (fun u : ℝ => (extend H 0*extend F 0) * weight d u) := by funext u; ring
  rw [h, intervalIntegral.integral_const_mul, weight_integral, div_eq_mul_inv]

private theorem kernel_constants {T : ℝ≥0} (d : ℕ) (h f : ℝ) :
    applyKernel d (ContinuousMap.const _ h : State T) (ContinuousMap.const _ f) =
      ContinuousMap.const _ ((h*f)/critical d) := by
  ext x
  change (∫ u in (0:ℝ)..1, weight d u*h*f) = (h*f)/critical d
  have E : (fun u : ℝ => weight d u*h*f) = (fun u : ℝ => (h*f)*weight d u) := by funext u; ring
  simp only [E, intervalIntegral.integral_const_mul,weight_integral,div_eq_mul_inv]

private theorem resonant_family {T : ℝ≥0} (hT : 0 < T) (d : ℕ) (C : ℝ) :
    Solves d (ContinuousMap.const _ (critical d) : State T) (ContinuousMap.const _ 0)
      (ContinuousMap.const _ C) := by
  apply (solves_iff hT _ _ _ _).2
  rw [kernel_constants, mul_div_cancel_left₀ _ (critical_pos d).ne']
  ext x
  simp

private theorem resonant_no_solution {T : ℝ≥0} (hT : 0 < T) (d : ℕ) :
    ¬ ∃ F : State T, Solves d (ContinuousMap.const _ (critical d) : State T)
      (ContinuousMap.const _ 1) F := by
  rintro ⟨F,hF⟩
  have H := congrArg (fun P : State T => extend P 0) ((solves_iff hT _ _ _ _).1 hF)
  have hK := kernel_at_zero d (ContinuousMap.const _ (critical d) : State T) F
  change extend F 0 = 1 + extend (applyKernel d (ContinuousMap.const _ (critical d)) F) 0 at H
  change extend (applyKernel d (ContinuousMap.const _ (critical d)) F) 0 = (critical d*extend F 0)/critical d at hK
  rw [hK, mul_div_cancel_left₀ _ (critical_pos d).ne'] at H
  linarith


theorem OMA.solution : type_of% @OMA.S_mo_136063.main := by
  intro T hT d
  exact ⟨weighted_resolvent hT d, resonant_family hT d, resonant_no_solution hT d⟩
