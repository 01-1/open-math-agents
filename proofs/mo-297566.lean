import OMAStatements.S_mo_297566

open scoped Topology

/-!
# Disproof of MathOverflow #297566

We disprove `OMA.S_mo_297566.main` on `Ω = Set.univ : Set (ℝ × ℝ)` with coefficients
`a (x, y) = 2 * (1 + x ^ 2)`, `b (x, y) = 1`, `c (x, y) = 0`.
Then `b ^ 2 - a * c = 1 > 0` everywhere, and the PDE becomes
`(1 + x ^ 2) u_xx + u_xy = 0`.

1. Along the characteristic curves `t ↦ (tan t, y + t - arctan x)`, `u_x` is constant, so
   `u_x (x, y) = ψ (y - arctan x)` for all `x ≥ 0` and `y : ℝ`, where `ψ t = u_x (0, t)`.
2. At `x = 0`, the PDE gives `ψ' t = u_xy (0, t) = -u_xx (0, t) < 0`, so `ψ` is strictly
   decreasing and continuous.
3. For fixed `x > 0`, `y ↦ u_y (x, y) + (1 + x ^ 2) u_x (x, y)` has derivative
   `u_yy + (1 + x ^ 2) u_xy = H (1 + x ^ 2, 1) (1 + x ^ 2, 1) > 0`, so it is strictly increasing.
4. Applying the Mean Value Theorem on `[0, 1]` and `[2, 3]` gives a lower bound
   `(1 + x ^ 2) (ψ (1 - arctan x) - ψ (2 - arctan x)) < (u (x, 3) - u (x, 2)) - (u (x, 1) - u (x, 0))`
   which grows like `Ω(x ^ 2)` as `x → ∞`, while MVT in `x` bounds the RHS by `O(x)` since `ψ`
   is bounded on `[-π / 2, 3]`, a contradiction.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297566.main) := by
  intro hmain
  let Ω : Set (ℝ × ℝ) := Set.univ
  let a : ℝ × ℝ → ℝ := fun p => 2 * (1 + p.1 ^ 2)
  let b : ℝ × ℝ → ℝ := fun _ => 1
  let c : ℝ × ℝ → ℝ := fun _ => 0
  have ha : ∀ n : ℕ, ContDiffOn ℝ n a Ω := fun _ => by
    dsimp [a]
    fun_prop
  have hb : ∀ n : ℕ, ContDiffOn ℝ n b Ω := fun _ => contDiffOn_const
  have hc : ∀ n : ℕ, ContDiffOn ℝ n c Ω := fun _ => contDiffOn_const
  obtain ⟨u, hu_on, hdu_on, hpde_on⟩ :=
    hmain Ω Set.univ_nonempty isOpen_univ convex_univ a b c
      (fun n => ⟨ha n, hb n, hc n⟩) (fun p _ => by simp [a, b, c])
  have hu : ∀ p, DifferentiableAt ℝ u p := fun p =>
    (hu_on p trivial).differentiableAt Filter.univ_mem
  have hdu : ∀ p, DifferentiableAt ℝ (fderiv ℝ u) p := fun p =>
    (hdu_on p trivial).differentiableAt Filter.univ_mem
  have hsym : ∀ p v w, fderiv ℝ (fderiv ℝ u) p v w = fderiv ℝ (fderiv ℝ u) p w v :=
    fun p v w => second_derivative_symmetric (fun y => (hu y).hasFDerivAt)
      (hdu p).hasFDerivAt v w
  let ex : ℝ × ℝ := (1, 0)
  let ey : ℝ × ℝ := (0, 1)
  have hpde : ∀ p : ℝ × ℝ,
      (1 + p.1 ^ 2) * fderiv ℝ (fderiv ℝ u) p ex ex +
        fderiv ℝ (fderiv ℝ u) p ey ex = 0 := by
    intro p
    have h := (hpde_on p trivial).1
    dsimp [a, b, c] at h
    change 2 * (1 + p.1 ^ 2) * fderiv ℝ (fderiv ℝ u) p ex ex +
      2 * 1 * fderiv ℝ (fderiv ℝ u) p ey ex +
      0 * fderiv ℝ (fderiv ℝ u) p ey ey = 0 at h
    linarith
  have hpos : ∀ p (w : ℝ × ℝ), w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ u) p w w :=
    fun p w hw => (hpde_on p trivial).2 w hw
  let ψ : ℝ → ℝ := fun t => fderiv ℝ u (0, t) ex
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (fderiv ℝ (fderiv ℝ u) (0, t) ey ex) t := by
    intro t
    have hγ : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) ey t :=
      (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)
    have h1 := (hdu (0, t)).hasFDerivAt.comp_hasDerivAt t hγ
    simpa [ψ] using h1.clm_apply (hasDerivAt_const t ex)
  have hψ_anti : StrictAnti ψ := by
    intro t₁ t₂ ht
    obtain ⟨c₀, _, hc₀⟩ := exists_hasDerivAt_eq_slope ψ
      (fun t => fderiv ℝ (fderiv ℝ u) (0, t) ey ex) ht
      (fun t _ => (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => hψ_deriv t)
    have hp0 := hpde (0, c₀)
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero, one_mul] at hp0
    have hxx : 0 < fderiv ℝ (fderiv ℝ u) (0, c₀) ex ex :=
      hpos (0, c₀) ex (by simp [ex])
    have hneg : (ψ t₂ - ψ t₁) / (t₂ - t₁) < 0 := by
      rw [← hc₀]
      linarith
    have hdt : 0 < t₂ - t₁ := sub_pos.2 ht
    rcases div_neg_iff.1 hneg with ⟨_, hbad⟩ | ⟨hsub, _⟩
    · linarith
    · linarith
  have hψ_cont : Continuous ψ :=
    continuous_iff_continuousAt.2 fun t => (hψ_deriv t).continuousAt
  have hchar : ∀ (x : ℝ), 0 ≤ x → ∀ y : ℝ,
      fderiv ℝ u (x, y) ex = ψ (y - Real.arctan x) := by
    intro x hx y
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [ψ]
    · let s : ℝ := Real.arctan x
      have hs_pos : 0 < s := by
        simpa [s, Real.arctan_zero] using Real.arctan_strictMono hx_pos
      have hs_lt : s < Real.pi / 2 := Real.arctan_lt_pi_div_two x
      let γ : ℝ → ℝ × ℝ := fun t => (Real.tan t, y + t - s)
      let g : ℝ → ℝ := fun t => fderiv ℝ u (γ t) ex
      have hg_deriv : ∀ t ∈ Set.Icc 0 s, HasDerivAt g 0 t := by
        intro t ht
        have ht_mem : t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨lt_of_lt_of_le (by linarith [Real.pi_pos]) ht.1, lt_of_le_of_lt ht.2 hs_lt⟩
        have htan := Real.hasDerivAt_tan_of_mem_Ioo ht_mem
        have hcos_ne : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo ht_mem).ne'
        have hcos_sq : 1 / Real.cos t ^ 2 = 1 + Real.tan t ^ 2 := by
          rw [one_div, ← Real.inv_one_add_tan_sq hcos_ne, inv_inv]
        have hy_deriv : HasDerivAt (fun r : ℝ => y + r - s) 1 t := by
          simpa using ((hasDerivAt_const t y).add (hasDerivAt_id t)).sub_const s
        have hγd : HasDerivAt γ (1 + Real.tan t ^ 2, 1) t := by
          rw [← hcos_sq]
          exact htan.prodMk hy_deriv
        have h1 := ((hdu (γ t)).hasFDerivAt.comp_hasDerivAt t hγd).clm_apply
          (hasDerivAt_const t ex)
        have hval : fderiv ℝ (fderiv ℝ u) (γ t) (1 + Real.tan t ^ 2, 1) ex = 0 := by
          have hdecomp : (1 + Real.tan t ^ 2, (1 : ℝ)) =
              (1 + Real.tan t ^ 2) • ex + ey := by
            ext <;> simp [ex, ey]
          rw [hdecomp, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
          exact hpde (γ t)
        simpa [g, hval] using h1
      have hconst : g s = g 0 := by
        have hcont_on : ContinuousOn g (Set.Icc 0 s) :=
          fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
        obtain ⟨c₀, _, hc₀⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hs_pos hcont_on
          (fun t ht => hg_deriv t (Set.Ioo_subset_Icc_self ht))
        have hdiv : (g s - g 0) / (s - 0) = 0 := hc₀.symm
        rw [sub_zero, div_eq_zero_iff] at hdiv
        exact sub_eq_zero.1 (hdiv.resolve_right hs_pos.ne')
      have hgs : g s = fderiv ℝ u (x, y) ex := by
        simp [g, γ, s]
      have hg0 : g 0 = ψ (y - Real.arctan x) := by
        simp [g, γ, s, ψ]
      rw [← hgs, hconst, hg0]
  have hcompact : IsCompact (Set.Icc (-(Real.pi / 2)) 3) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hψ_cont.continuousOn
  have hR_bound : ∀ (x : ℝ), 0 < x → ∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 3 →
      |(u (x, y₂) - u (x, y₁)) - (u (0, y₂) - u (0, y₁))| ≤ 2 * M * x := by
    intro x hx y₁ y₂ hy₁ hy₁₂ hy₂
    let φ : ℝ → ℝ := fun s => u (s, y₂) - u (s, y₁)
    let φ' : ℝ → ℝ := fun s => fderiv ℝ u (s, y₂) ex - fderiv ℝ u (s, y₁) ex
    have hφd : ∀ s : ℝ, HasDerivAt φ (φ' s) s := by
      intro s
      have hγ₂ : HasDerivAt (fun r : ℝ => (r, y₂)) ex s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s y₂)
      have hγ₁ : HasDerivAt (fun r : ℝ => (r, y₁)) ex s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s y₁)
      have hd₂ := (hu (s, y₂)).hasFDerivAt.comp_hasDerivAt s hγ₂
      have hd₁ := (hu (s, y₁)).hasFDerivAt.comp_hasDerivAt s hγ₁
      exact hd₂.sub hd₁
    have hcont : ContinuousOn φ (Set.Icc 0 x) :=
      fun s _ => (hφd s).continuousAt.continuousWithinAt
    obtain ⟨s₀, hs₀_mem, hs₀⟩ := exists_hasDerivAt_eq_slope φ φ' hx hcont
      (fun s _ => hφd s)
    have hslope : φ x - φ 0 = x * φ' s₀ := by
      have := hs₀.symm
      rw [sub_zero, div_eq_iff hx.ne'] at this
      linarith
    change |φ x - φ 0| ≤ 2 * M * x
    rw [hslope, abs_mul, abs_of_pos hx]
    have hs₀_nonneg : 0 ≤ s₀ := hs₀_mem.1.le
    have hφ'eq : φ' s₀ = ψ (y₂ - Real.arctan s₀) - ψ (y₁ - Real.arctan s₀) := by
      simp only [φ', hchar s₀ hs₀_nonneg]
    rw [hφ'eq]
    have harc_pos : 0 < Real.arctan s₀ := by
      simpa [Real.arctan_zero] using Real.arctan_strictMono hs₀_mem.1
    have harc_lt : Real.arctan s₀ < Real.pi / 2 := Real.arctan_lt_pi_div_two s₀
    have ht₂ : y₂ - Real.arctan s₀ ∈ Set.Icc (-(Real.pi / 2)) 3 :=
      ⟨by linarith [hy₁, hy₁₂, harc_lt], by linarith [hy₂, harc_pos]⟩
    have ht₁ : y₁ - Real.arctan s₀ ∈ Set.Icc (-(Real.pi / 2)) 3 :=
      ⟨by linarith [hy₁, harc_lt], by linarith [hy₁₂, hy₂, harc_pos]⟩
    have hb₂ : |ψ (y₂ - Real.arctan s₀)| ≤ M := by simpa [Real.norm_eq_abs] using hM _ ht₂
    have hb₁ : |ψ (y₁ - Real.arctan s₀)| ≤ M := by simpa [Real.norm_eq_abs] using hM _ ht₁
    have habs : |ψ (y₂ - Real.arctan s₀) - ψ (y₁ - Real.arctan s₀)| ≤ 2 * M := by
      calc |ψ (y₂ - Real.arctan s₀) - ψ (y₁ - Real.arctan s₀)|
          ≤ |ψ (y₂ - Real.arctan s₀)| + |ψ (y₁ - Real.arctan s₀)| := abs_sub _ _
        _ ≤ M + M := add_le_add hb₂ hb₁
        _ = 2 * M := by ring
    nlinarith [abs_nonneg (ψ (y₂ - Real.arctan s₀) - ψ (y₁ - Real.arctan s₀))]
  have hF_mono : ∀ x : ℝ, 0 < x →
      StrictMono (fun y : ℝ => fderiv ℝ u (x, y) ey + (1 + x ^ 2) * fderiv ℝ u (x, y) ex) := by
    intro x _ y₁ y₂ hy
    let F : ℝ → ℝ := fun y => fderiv ℝ u (x, y) ey + (1 + x ^ 2) * fderiv ℝ u (x, y) ex
    let F' : ℝ → ℝ := fun y =>
      fderiv ℝ (fderiv ℝ u) (x, y) ey ey + (1 + x ^ 2) * fderiv ℝ (fderiv ℝ u) (x, y) ey ex
    have hFd : ∀ y : ℝ, HasDerivAt F (F' y) y := by
      intro y
      have hγ : HasDerivAt (fun s : ℝ => (x, s)) ey y :=
        (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
      have hdy : HasDerivAt (fun s : ℝ => fderiv ℝ u (x, s) ey)
          (fderiv ℝ (fderiv ℝ u) (x, y) ey ey) y := by
        simpa using ((hdu (x, y)).hasFDerivAt.comp_hasDerivAt y hγ).clm_apply
          (hasDerivAt_const y ey)
      have hdx : HasDerivAt (fun s : ℝ => fderiv ℝ u (x, s) ex)
          (fderiv ℝ (fderiv ℝ u) (x, y) ey ex) y := by
        simpa using ((hdu (x, y)).hasFDerivAt.comp_hasDerivAt y hγ).clm_apply
          (hasDerivAt_const y ex)
      exact hdy.add (hdx.const_mul (1 + x ^ 2))
    obtain ⟨c₀, _, hc₀⟩ := exists_hasDerivAt_eq_slope F F' hy
      (fun y _ => (hFd y).continuousAt.continuousWithinAt) (fun y _ => hFd y)
    let w : ℝ × ℝ := (1 + x ^ 2, 1)
    have hw_ne : w ≠ 0 := by
      intro hw
      have := congr_arg Prod.snd hw
      norm_num [w] at this
    have hw_pos := hpos (x, c₀) w hw_ne
    have hw_decomp : w = (1 + x ^ 2) • ex + ey := by ext <;> simp [w, ex, ey]
    let H := fderiv ℝ (fderiv ℝ u) (x, c₀)
    have hH_sym : H ex ey = H ey ex := hsym (x, c₀) ex ey
    have hH_pde := hpde (x, c₀)
    have hHw : H w w = (1 + x ^ 2) * ((1 + x ^ 2) * H ex ex + H ey ex) +
        ((1 + x ^ 2) * H ey ex + H ey ey) := by
      rw [hw_decomp]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hH_sym]
      try ring
    have hF'pos : 0 < F' c₀ := by
      change 0 < H ey ey + (1 + x ^ 2) * H ey ex
      rw [hHw, hH_pde, mul_zero, zero_add] at hw_pos
      linarith
    have hdiv : 0 < (F y₂ - F y₁) / (y₂ - y₁) := by
      rw [← hc₀]
      exact hF'pos
    have hdy : 0 < y₂ - y₁ := sub_pos.2 hy
    change F y₁ < F y₂
    rcases div_pos_iff.1 hdiv with ⟨hsub, _⟩ | ⟨_, hbad⟩
    · linarith
    · linarith
  let δ : ℝ := ψ (1 - Real.pi / 2) - ψ (2 - Real.pi / 2)
  have hδ_pos : 0 < δ := sub_pos.2 (hψ_anti (by linarith))
  have htend_arc : Filter.Tendsto Real.arctan Filter.atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right inf_le_left
  have htend_diff : Filter.Tendsto
      (fun x => ψ (1 - Real.arctan x) - ψ (2 - Real.arctan x))
      Filter.atTop (𝓝 δ) :=
    ((hψ_cont.tendsto _).comp (tendsto_const_nhds.sub htend_arc)).sub
      ((hψ_cont.tendsto _).comp (tendsto_const_nhds.sub htend_arc))
  have hev_delta : ∀ᶠ x in Filter.atTop, δ / 2 < ψ (1 - Real.arctan x) - ψ (2 - Real.arctan x) :=
    htend_diff.eventually (lt_mem_nhds (by linarith))
  let C₀ : ℝ := |u (0, 3) - u (0, 2) - u (0, 1) + u (0, 0)|
  let X₀ : ℝ := max 1 (2 * (C₀ + 4 * |M| + 1) / δ)
  obtain ⟨x, hx_ge, hx_delta⟩ := (Filter.eventually_ge_atTop X₀ |>.and hev_delta).exists
  have hx_one : 1 ≤ x := le_trans (le_max_left _ _) hx_ge
  have hx_pos : 0 < x := by linarith
  have h_dy : ∀ y : ℝ, HasDerivAt (fun s : ℝ => u (x, s)) (fderiv ℝ u (x, y) ey) y := by
    intro y
    have hγ : HasDerivAt (fun s : ℝ => (x, s)) ey y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact (hu (x, y)).hasFDerivAt.comp_hasDerivAt y hγ
  obtain ⟨z₁, hz₁_mem, hz₁⟩ := exists_hasDerivAt_eq_slope (fun s => u (x, s))
    (fun s => fderiv ℝ u (x, s) ey) (by norm_num : (0 : ℝ) < 1)
    (fun s _ => (h_dy s).continuousAt.continuousWithinAt) (fun s _ => h_dy s)
  obtain ⟨z₂, hz₂_mem, hz₂⟩ := exists_hasDerivAt_eq_slope (fun s => u (x, s))
    (fun s => fderiv ℝ u (x, s) ey) (by norm_num : (2 : ℝ) < 3)
    (fun s _ => (h_dy s).continuousAt.continuousWithinAt) (fun s _ => h_dy s)
  have hz₁_eq : fderiv ℝ u (x, z₁) ey = u (x, 1) - u (x, 0) := by
    rw [hz₁]
    norm_num
  have hz₂_eq : fderiv ℝ u (x, z₂) ey = u (x, 3) - u (x, 2) := by
    rw [hz₂]
    norm_num
  have hz₁₂ : z₁ < z₂ := lt_trans hz₁_mem.2 (lt_trans (by norm_num) hz₂_mem.1)
  have hF_lt := hF_mono x hx_pos hz₁₂
  dsimp only at hF_lt
  rw [hz₁_eq, hz₂_eq, hchar x hx_pos.le z₁, hchar x hx_pos.le z₂] at hF_lt
  have hψ₁ : ψ (1 - Real.arctan x) < ψ (z₁ - Real.arctan x) :=
    hψ_anti (by linarith [hz₁_mem.2])
  have hψ₂ : ψ (z₂ - Real.arctan x) < ψ (2 - Real.arctan x) :=
    hψ_anti (by linarith [hz₂_mem.1])
  have hlow : (1 + x ^ 2) * (δ / 2) <
      (u (x, 3) - u (x, 2)) - (u (x, 1) - u (x, 0)) := by
    have hpos_x2 : 0 < 1 + x ^ 2 := by positivity
    nlinarith
  have hR₁ := hR_bound x hx_pos 0 1 (by norm_num) (by norm_num) (by norm_num)
  have hR₂ := hR_bound x hx_pos 2 3 (by norm_num) (by norm_num) (by norm_num)
  have hup : (u (x, 3) - u (x, 2)) - (u (x, 1) - u (x, 0)) ≤ C₀ + 4 * M * x := by
    have hsplit : (u (x, 3) - u (x, 2)) - (u (x, 1) - u (x, 0)) =
        (u (0, 3) - u (0, 2) - u (0, 1) + u (0, 0)) +
        ((u (x, 3) - u (x, 2)) - (u (0, 3) - u (0, 2))) -
        ((u (x, 1) - u (x, 0)) - (u (0, 1) - u (0, 0))) := by ring
    have hC₀ : u (0, 3) - u (0, 2) - u (0, 1) + u (0, 0) ≤ C₀ := le_abs_self _
    linarith [(abs_le.1 hR₁).1, (abs_le.1 hR₂).2]
  have hX₀ : 2 * (C₀ + 4 * |M| + 1) / δ ≤ x := le_trans (le_max_right _ _) hx_ge
  have hbig : C₀ + 4 * M * x < (1 + x ^ 2) * (δ / 2) := by
    have h1 : C₀ + 4 * |M| + 1 ≤ x * (δ / 2) := by
      have hmul := mul_le_mul_of_nonneg_right hX₀ hδ_pos.le
      have : 2 * (C₀ + 4 * |M| + 1) / δ * δ = 2 * (C₀ + 4 * |M| + 1) := by
        field_simp [hδ_pos.ne']
      linarith
    have h2 : x * (C₀ + 4 * |M| + 1) ≤ x ^ 2 * (δ / 2) := by
      calc x * (C₀ + 4 * |M| + 1)
          ≤ x * (x * (δ / 2)) := mul_le_mul_of_nonneg_left h1 hx_pos.le
        _ = x ^ 2 * (δ / 2) := by ring
    have hMx : M * x ≤ |M| * x := mul_le_mul_of_nonneg_right (le_abs_self M) hx_pos.le
    have hC₀x : C₀ ≤ x * C₀ := le_mul_of_one_le_left (abs_nonneg _) hx_one
    nlinarith
  linarith
