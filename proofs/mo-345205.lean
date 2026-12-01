import OMAStatements.S_mo_345205

namespace OMA_mo_345205_Proof

private abbrev C2 := Fin 2 → ℂ

private def pair (z b : ℂ) : C2 := ![z, b]

private def Xdom : Set C2 := {x | x 1 ≠ 0 ∨ ‖x 0‖ ≠ 1}

private def Lker (x y : C2) : ℂ :=
  (1 - x 0 * star (y 0)) ^ 2 + x 1 * star (y 1)

private lemma continuous_pair : Continuous (fun p : ℂ × ℂ => pair p.1 p.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [pair] <;> fun_prop

private lemma differentiable_pair_left (b : ℂ) : Differentiable ℂ (fun z => pair z b) := by
  refine differentiable_pi.2 fun i => ?_
  fin_cases i <;> simp [pair]

private lemma differentiable_pair_right (z : ℂ) : Differentiable ℂ (fun b => pair z b) := by
  refine differentiable_pi.2 fun i => ?_
  fin_cases i <;> simp [pair]

private lemma isOpen_Xdom : IsOpen Xdom := by
  change IsOpen ({x : C2 | x 1 ≠ 0} ∪ {x : C2 | ‖x 0‖ ≠ 1})
  exact (isOpen_ne.preimage (continuous_apply 1)).union
    (isOpen_ne.preimage (continuous_norm.comp (continuous_apply 0)))

private lemma joinedIn_seg {x y : C2}
    (hseg : ∀ t : unitInterval,
      pair (((1 - (t : ℝ)) : ℂ) * x 0 + (t : ℝ) * y 0)
        (((1 - (t : ℝ)) : ℂ) * x 1 + (t : ℝ) * y 1) ∈ Xdom) :
    JoinedIn Xdom x y := by
  let γ : unitInterval → C2 := fun t =>
    pair (((1 - (t : ℝ)) : ℂ) * x 0 + (t : ℝ) * y 0)
      (((1 - (t : ℝ)) : ℂ) * x 1 + (t : ℝ) * y 1)
  have hcont : Continuous γ := by
    refine continuous_pair.comp (Continuous.prodMk ?_ ?_) <;> fun_prop
  refine ⟨⟨⟨γ, hcont⟩, ?_, ?_⟩, hseg⟩
  · ext i; fin_cases i <;> simp [γ, pair]
  · ext i; fin_cases i <;> simp [γ, pair]

private lemma isConnected_Xdom : IsConnected Xdom := by
  have hp0 : pair 0 1 ∈ Xdom := Or.inl (by simp [pair])
  have hpc : IsPathConnected Xdom := by
    refine ⟨pair 0 1, hp0, fun x hx => ?_⟩
    rcases hx with hx1 | hx0
    · have h1 : JoinedIn Xdom (pair 0 1) (pair 0 (x 1)) := joinedIn_seg fun t => by
        right
        simp [pair]
      have h2 : JoinedIn Xdom (pair 0 (x 1)) x := joinedIn_seg fun t => by
        left
        have hEq : (((1 - (t : ℝ)) : ℂ) * x 1 + (t : ℝ) * x 1) = x 1 := by ring
        simpa [pair, hEq] using hx1
      exact h1.trans h2
    · have h1 : JoinedIn Xdom (pair 0 1) (pair (x 0) 1) := joinedIn_seg fun t => by
        left
        simp [pair]
      have h2 : JoinedIn Xdom (pair (x 0) 1) x := joinedIn_seg fun t => by
        right
        have hEq : (((1 - (t : ℝ)) : ℂ) * x 0 + (t : ℝ) * x 0) = x 0 := by ring
        simpa [pair, hEq] using hx0
      exact h1.trans h2
  exact hpc.isConnected

private lemma Lker_re_pos : ∀ x ∈ Xdom, 0 < (Lker x x).re := by
  intro x hx
  have hmul : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    change z * starRingEnd ℂ z = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hL : Lker x x = (((1 - ‖x 0‖ ^ 2) ^ 2 + ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Lker, hmul]
    push_cast
    ring
  rw [hL, Complex.ofReal_re]
  rcases hx with hx1 | hx0
  · have hpos : 0 < ‖x 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx1)
    nlinarith [sq_nonneg (1 - ‖x 0‖ ^ 2)]
  · have hne : 1 - ‖x 0‖ ^ 2 ≠ 0 := by
      intro h0
      have hsq : ‖x 0‖ ^ 2 = 1 := by linarith
      have hnn : 0 ≤ ‖x 0‖ := norm_nonneg _
      exact hx0 (by nlinarith)
    have hpos : 0 < (1 - ‖x 0‖ ^ 2) ^ 2 := sq_pos_of_ne_zero hne
    nlinarith [sq_nonneg ‖x 1‖]

private lemma Lker_symm : ∀ x ∈ Xdom, ∀ y ∈ Xdom, Lker y x = star (Lker x y) := by
  intro x _ y _
  simp [Lker, mul_comm]

private lemma Lker_diff : ∀ y ∈ Xdom, DifferentiableOn ℂ (fun x => Lker x y) Xdom := by
  intro y _
  have h : Differentiable ℂ (fun x : C2 => Lker x y) := by
    unfold Lker
    have h0 : Differentiable ℂ (fun x : C2 => x 0) := differentiable_apply 0
    have h1 : Differentiable ℂ (fun x : C2 => x 1) := differentiable_apply 1
    exact ((differentiable_const 1).sub (h0.mul_const _)).pow 2 |>.add (h1.mul_const _)
  exact h.differentiableOn

private lemma counterexample_contradiction
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {f : C2 → H} (hf_diff : DifferentiableOn ℂ f Xdom)
    (hf_ne : ∀ x ∈ Xdom, f x ≠ 0)
    (hf_orth : ∀ x ∈ Xdom, ∀ y ∈ Xdom, (inner ℂ (f x) (f y) = 0 ↔ Lker x y = 0)) :
    False := by
  let c2piI : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc2piI_ne : c2piI ≠ 0 := by
    simp [c2piI, Real.pi_ne_zero, Complex.I_ne_zero]
  let g : ℂ → H := fun z =>
    c2piI⁻¹ • circleIntegral (fun ζ => (ζ - 0)⁻¹ • f (pair z ζ)) 0 1
  have hg_eq : ∀ z : ℂ, ‖z‖ ≠ 1 → g z = f (pair z 0) := by
    intro z hz
    have hdiff_ζ : Differentiable ℂ (fun ζ => f (pair z ζ)) := by
      intro ζ
      have hmem : pair z ζ ∈ Xdom := Or.inr (by simpa [pair] using hz)
      exact (hf_diff.differentiableAt (isOpen_Xdom.mem_nhds hmem)).comp ζ
        (differentiable_pair_right z ζ)
    have hdc_ζ : DiffContOnCl ℂ (fun ζ => f (pair z ζ)) (Metric.ball 0 1) :=
      ⟨hdiff_ζ.differentiableOn, hdiff_ζ.continuous.continuousOn⟩
    have hci := hdc_ζ.circleIntegral_sub_inv_smul (w := 0) (by simp)
    dsimp only [g]
    rw [hci, inv_smul_smul₀ hc2piI_ne]
  have hg_cont : Continuous g := by
    have hrewrite : g = fun z =>
        c2piI⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.I • f (pair z (circleMap 0 1 θ)) := by
      ext z
      dsimp only [g, circleIntegral]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only
      rw [deriv_circleMap, sub_zero, smul_smul]
      have hcm_ne : circleMap 0 1 θ ≠ 0 := by
        intro h0
        have h1 : ‖circleMap 0 1 θ‖ = 1 := by simp
        rw [h0, norm_zero] at h1
        norm_num at h1
      have hmul : circleMap 0 1 θ * Complex.I * (circleMap 0 1 θ)⁻¹ = Complex.I := by
        rw [mul_comm (circleMap 0 1 θ) Complex.I, mul_assoc, mul_inv_cancel₀ hcm_ne, mul_one]
      rw [hmul]
    rw [hrewrite]
    have hjoint : Continuous (fun p : ℂ × ℝ => Complex.I • f (pair p.1 (circleMap 0 1 p.2))) := by
      have hmap : Continuous (fun p : ℂ × ℝ => pair p.1 (circleMap 0 1 p.2)) :=
        continuous_pair.comp (continuous_fst.prodMk ((continuous_circleMap 0 1).comp continuous_snd))
      have hmem : ∀ p : ℂ × ℝ, pair p.1 (circleMap 0 1 p.2) ∈ Xdom := fun p => by
        left
        simp only [pair, Matrix.cons_val_one, Matrix.cons_val_zero]
        intro h0
        have h1 : ‖circleMap 0 1 p.2‖ = 1 := by simp
        rw [h0, norm_zero] at h1
        norm_num at h1
      have hf_comp : Continuous (fun p : ℂ × ℝ => f (pair p.1 (circleMap 0 1 p.2))) :=
        hf_diff.continuousOn.comp_continuous hmap hmem
      exact continuous_const.smul hf_comp
    exact continuous_const.smul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 (2 * Real.pi))
  have hg_sphere_zero : ∀ z₀ : ℂ, ‖z₀‖ = 1 → g z₀ = 0 := by
    intro z₀ hz₀
    let r : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have hr_pos : ∀ k, 0 < r k := fun k => by
      have h1 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1
      dsimp only [r]; linarith
    have hr_lt : ∀ k, r k < 1 := fun k => by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      dsimp only [r]; linarith
    let u : ℕ → ℂ := fun k => (r k : ℂ) * z₀
    let v : ℕ → ℂ := fun k => ((r k)⁻¹ : ℂ) * z₀
    have hinner_zero : ∀ k, inner ℂ (g (u k)) (g (v k)) = 0 := by
      intro k
      have hu_norm : ‖u k‖ ≠ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos k).le, hz₀, mul_one]
        exact (hr_lt k).ne
      have hv_norm : ‖v k‖ ≠ 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hr_pos k).le, hz₀, mul_one]
        have hgt : 1 < (r k)⁻¹ := one_lt_inv₀ (hr_pos k) |>.2 (hr_lt k)
        exact hgt.ne'
      rw [hg_eq (u k) hu_norm, hg_eq (v k) hv_norm]
      have hu_mem : pair (u k) 0 ∈ Xdom := Or.inr (by simpa [pair] using hu_norm)
      have hv_mem : pair (v k) 0 ∈ Xdom := Or.inr (by simpa [pair] using hv_norm)
      rw [hf_orth _ hu_mem _ hv_mem]
      have hz0_mul : z₀ * starRingEnd ℂ z₀ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz₀]
        norm_num
      have hr_ne : (r k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr_pos k).ne'
      simp only [Lker, pair, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, add_zero, u, v, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have hprod : (r k : ℂ) * z₀ * ((r k : ℂ)⁻¹ * starRingEnd ℂ z₀) = 1 := by
        calc (r k : ℂ) * z₀ * ((r k : ℂ)⁻¹ * starRingEnd ℂ z₀)
            = ((r k : ℂ) * (r k : ℂ)⁻¹) * (z₀ * starRingEnd ℂ z₀) := by ring
          _ = 1 * 1 := by rw [mul_inv_cancel₀ hr_ne, hz0_mul]
          _ = 1 := one_mul 1
      rw [hprod, sub_self, zero_pow (by decide : 2 ≠ 0)]
    have hr_tend : Filter.Tendsto r Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        refine (h0.comp (Filter.tendsto_add_atTop_nat 1)).congr fun k => ?_
        dsimp only [Function.comp_apply]
        push_cast
        ring_nf
      simpa [r] using tendsto_const_nhds.sub h1
    have hu_tend : Filter.Tendsto u Filter.atTop (nhds z₀) := by
      have h1 : Filter.Tendsto (fun k => (r k : ℂ)) Filter.atTop (nhds 1) :=
        (Complex.continuous_ofReal.tendsto 1).comp hr_tend
      simpa [u] using h1.mul_const z₀
    have hv_tend : Filter.Tendsto v Filter.atTop (nhds z₀) := by
      have h1 : Filter.Tendsto (fun k => (r k : ℂ)) Filter.atTop (nhds 1) :=
        (Complex.continuous_ofReal.tendsto 1).comp hr_tend
      have h2 : Filter.Tendsto (fun k => (r k : ℂ)⁻¹) Filter.atTop (nhds 1) := by
        simpa using h1.inv₀ one_ne_zero
      simpa [v] using h2.mul_const z₀
    have hlim : Filter.Tendsto (fun k => inner ℂ (g (u k)) (g (v k))) Filter.atTop
        (nhds (inner ℂ (g z₀) (g z₀))) :=
      (hg_cont.tendsto z₀ |>.comp hu_tend).inner (hg_cont.tendsto z₀ |>.comp hv_tend)
    have hlim0 : Filter.Tendsto (fun k => inner ℂ (g (u k)) (g (v k))) Filter.atTop (nhds 0) := by
      simp [hinner_zero]
    have hself : inner ℂ (g z₀) (g z₀) = 0 := tendsto_nhds_unique hlim hlim0
    exact inner_self_eq_zero.1 hself
  have hg_diff_ball : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    have hEq : Set.EqOn g (fun z => f (pair z 0)) (Metric.ball 0 1) := fun z hz => by
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact hg_eq z hz.ne
    have hf0 : DifferentiableOn ℂ (fun z => f (pair z 0)) (Metric.ball 0 1) := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hmem : pair z 0 ∈ Xdom := Or.inr (by simpa [pair] using hz.ne)
      exact ((hf_diff.differentiableAt (isOpen_Xdom.mem_nhds hmem)).comp z
        (differentiable_pair_left 0 z)).differentiableWithinAt
    exact hf0.congr hEq
  have hdc : DiffContOnCl ℂ g (Metric.ball 0 1) :=
    ⟨hg_diff_ball, hg_cont.continuousOn⟩
  have hci0 := hdc.circleIntegral_sub_inv_smul (w := 0) (by simp)
  have hint_zero : circleIntegral (fun z => (z - 0)⁻¹ • g z) 0 1 = 0 := by
    unfold circleIntegral
    have hzero : ∀ θ : ℝ, deriv (circleMap 0 1) θ • ((circleMap 0 1 θ - 0)⁻¹ • g (circleMap 0 1 θ)) = 0 := by
      intro θ
      have hnorm : ‖circleMap 0 1 θ‖ = 1 := by
        simp
      rw [hg_sphere_zero (circleMap 0 1 θ) hnorm, smul_zero, smul_zero]
    simp_rw [hzero]
    simp
  rw [hint_zero] at hci0
  have hg0 : g 0 = 0 := (smul_eq_zero.1 hci0.symm).resolve_left hc2piI_ne
  have hf00 : f (pair 0 0) = 0 := by
    rw [← hg_eq 0 (by simp)]
    exact hg0
  exact hf_ne (pair 0 0) (Or.inr (by simp [pair])) hf00

end OMA_mo_345205_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345205.main) := by
  intro h
  obtain ⟨H, instN, instI, hComplete, f, hf_diff, hf_ne, hf_orth⟩ :=
    h 2 OMA_mo_345205_Proof.Xdom OMA_mo_345205_Proof.Lker
      OMA_mo_345205_Proof.isOpen_Xdom OMA_mo_345205_Proof.isConnected_Xdom
      OMA_mo_345205_Proof.Lker_re_pos OMA_mo_345205_Proof.Lker_symm
      OMA_mo_345205_Proof.Lker_diff
  exact OMA_mo_345205_Proof.counterexample_contradiction hf_diff hf_ne hf_orth
