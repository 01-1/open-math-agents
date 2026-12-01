import OMAStatements.S_mo_425001

theorem OMA.solution : type_of% @OMA.S_mo_425001.main := by
  intro H
  let V : Set ℂ := Metric.ball 0 2
  let U : Set ℂ := Metric.closedBall 0 1
  have hVopen : IsOpen V := Metric.isOpen_ball
  have hVbnd : Bornology.IsBounded V := Metric.isBounded_ball
  have hVconn : IsConnected V :=
    (convex_ball (0 : ℂ) 2).isConnected (Metric.nonempty_ball.mpr (by norm_num))
  have hUcomp : IsCompact U := isCompact_closedBall 0 1
  have hUV : U ⊆ V := Metric.closedBall_subset_ball (by norm_num)
  let f : ℂ × (Fin 1 → ℂ) → ℂ := fun zp => Complex.sin (zp.1 * zp.2 0)
  have hf : AnalyticOnNhd ℂ f (V ×ˢ Set.univ) := by
    intro zp _
    have h1 : AnalyticAt ℂ (fun q : ℂ × (Fin 1 → ℂ) => q.1) zp :=
      (ContinuousLinearMap.fst ℂ ℂ (Fin 1 → ℂ)).analyticAt zp
    have h2 : AnalyticAt ℂ (fun q : ℂ × (Fin 1 → ℂ) => q.2 0) zp :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
        (ContinuousLinearMap.snd ℂ ℂ (Fin 1 → ℂ))).analyticAt zp
    have hmul : AnalyticAt ℂ (fun q : ℂ × (Fin 1 → ℂ) => q.1 * q.2 0) zp := h1.mul h2
    have hsin : AnalyticAt ℂ Complex.sin (zp.1 * zp.2 0) := Complex.analyticAt_sin
    exact AnalyticAt.fun_comp_of_eq hsin hmul rfl
  obtain ⟨m, c₁, c₂, Q, hc₁, _, hdeg, hbound⟩ :=
    H V U 1 hVopen hVbnd hVconn hUcomp hUV Nat.zero_lt_one f hf
  let p : Fin 1 → ℂ := fun _ => ((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ)
  let z : ℕ → ℂ := fun k => (k : ℂ) / ((m + 1 : ℕ) : ℂ)
  have hz_mem : ∀ k ∈ Finset.range (m + 2), z k ∈ U := by
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [U, Metric.mem_closedBall, dist_zero_right, z, norm_div, Complex.norm_natCast]
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_one hm_pos]
    exact_mod_cast Nat.le_of_lt_succ hk
  have hz_zero : ∀ k ∈ Finset.range (m + 2), f (z k, p) = 0 := by
    intro k _
    have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmul : z k * p 0 = (k : ℂ) * (Real.pi : ℂ) := by
      simp only [z, p]
      field_simp [hm_ne]
    simp only [f, hmul, Complex.sin_nat_mul_pi]
  have hQ_zero : Q p = 0 := by
    by_contra hne
    have hroots : ∀ k ∈ Finset.range (m + 2), z k ∈ (Q p).roots.toFinset := by
      intro k hk
      have hb := (hbound (z k) (hz_mem k hk) p).1
      rw [hz_zero k hk, norm_zero] at hb
      have hnorm : ‖(Q p).eval (z k)‖ ≤ 0 := by nlinarith [norm_nonneg ((Q p).eval (z k))]
      have heval : (Q p).eval (z k) = 0 := norm_le_zero_iff.mp hnorm
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr heval)
    have hinj : Set.InjOn z (Finset.range (m + 2)) := by
      intro a _ b _ hab
      dsimp only [z] at hab
      have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hab' : (a : ℂ) = (b : ℂ) := (div_left_inj' hm_ne).mp hab
      exact Nat.cast_injective hab'
    have hcard : m + 2 ≤ (Q p).roots.toFinset.card := by
      calc m + 2 = (Finset.range (m + 2)).card := (Finset.card_range _).symm
        _ = ((Finset.range (m + 2)).image z).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Q p).roots.toFinset.card := Finset.card_le_card (Finset.image_subset_iff.mpr hroots)
    have hcard_le : (Q p).roots.toFinset.card ≤ (Q p).natDegree :=
      (Multiset.toFinset_card_le (Q p).roots).trans (Polynomial.card_roots' (Q p))
    have := hdeg p
    omega
  let zstar : ℂ := 1 / (2 * ((m + 1 : ℕ) : ℂ))
  have hzstar_mem : zstar ∈ U := by
    simp only [U, Metric.mem_closedBall, dist_zero_right, zstar, norm_div, norm_one, norm_mul,
      Complex.norm_ofNat, Complex.norm_natCast]
    rw [one_div, inv_le_one₀ (by positivity)]
    have : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    linarith
  have hf_star : f (zstar, p) = 1 := by
    have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmul : zstar * p 0 = (Real.pi : ℂ) / 2 := by
      simp only [zstar, p]
      field_simp [hm_ne]
    simp only [f, hmul, Complex.sin_pi_div_two]
  have hb := (hbound zstar hzstar_mem p).2
  rw [hQ_zero, Polynomial.eval_zero, norm_zero, mul_zero, hf_star, norm_one] at hb
  norm_num at hb
