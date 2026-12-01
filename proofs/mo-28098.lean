import OMAStatements.S_mo_28098
import Mathlib

open OMA.S_mo_28098

private lemma norm_exp_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x

private lemma norm_exp_I_mul_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
  let f : ℝ → ℂ := fun u => Complex.exp (Complex.I * (u : ℂ))
  have hf : ∀ u ∈ Set.uIcc 0 x,
      HasDerivWithinAt f (Complex.I * Complex.exp (Complex.I * (u : ℂ))) (Set.uIcc 0 x) u := by
    intro u _
    have h1 : HasDerivAt (fun v : ℝ => Complex.I * (v : ℂ)) Complex.I u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I
    have h2 : HasDerivAt f (Complex.exp (Complex.I * (u : ℂ)) * Complex.I) u :=
      (Complex.hasDerivAt_exp (Complex.I * (u : ℂ))).comp u h1
    rw [mul_comm] at h2
    exact h2.hasDerivWithinAt
  have hbound : ∀ u ∈ Set.uIcc 0 x, ‖Complex.I * Complex.exp (Complex.I * (u : ℂ))‖ ≤ (1 : ℝ) := by
    intro u _
    rw [norm_mul, Complex.norm_I, norm_exp_I_mul_ofReal, one_mul]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hbound (convex_uIcc 0 x)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [f] using h

private lemma norm_exp_I_mul_sub_one_sub_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ)‖ ≤ x ^ 2 := by
  let g : ℝ → ℂ := fun u => Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)
  have hg : ∀ u ∈ Set.uIcc 0 x,
      HasDerivWithinAt g (Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1)) (Set.uIcc 0 x) u := by
    intro u _
    have h1 : HasDerivAt (fun v : ℝ => Complex.I * (v : ℂ)) Complex.I u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I
    have h2 : HasDerivAt (fun v : ℝ => Complex.exp (Complex.I * (v : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (u : ℂ))) u := by
      have := (Complex.hasDerivAt_exp (Complex.I * (u : ℂ))).comp u h1
      rwa [mul_comm] at this
    have h3 : HasDerivAt g (Complex.I * Complex.exp (Complex.I * (u : ℂ)) - 0 - Complex.I) u :=
      (h2.sub (hasDerivAt_const u (1 : ℂ))).sub h1
    have h4 : Complex.I * Complex.exp (Complex.I * (u : ℂ)) - 0 - Complex.I =
        Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1) := by ring
    rw [h4] at h3
    exact h3.hasDerivWithinAt
  have hbound : ∀ u ∈ Set.uIcc 0 x,
      ‖Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1)‖ ≤ |x| := by
    intro u hu
    rw [norm_mul, Complex.norm_I, one_mul]
    have hu_le : |u| ≤ |x| := by
      rcases le_total 0 x with hx | hx
      · rw [Set.uIcc_of_le hx] at hu
        rw [abs_of_nonneg hu.1, abs_of_nonneg hx]
        exact hu.2
      · rw [Set.uIcc_of_ge hx] at hu
        rw [abs_of_nonpos hu.2, abs_of_nonpos hx]
        linarith [hu.1]
    exact (norm_exp_I_mul_sub_one_le u).trans hu_le
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound (convex_uIcc 0 x)
    Set.left_mem_uIcc Set.right_mem_uIcc
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at h
  have hrhs : |x| * ‖x - 0‖ = x ^ 2 := by
    rw [sub_zero, Real.norm_eq_abs, ← sq, sq_abs]
  rwa [hrhs] at h

private lemma norm_pow_sub_pow_le {z w : ℂ} {R : ℝ} (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ∀ m : ℕ, ‖z ^ m - w ^ m‖ ≤ (m : ℝ) * R ^ m * ‖z - w‖
  | 0 => by simp
  | m + 1 => by
    have hR0 : 0 ≤ R := by linarith
    have ih := norm_pow_sub_pow_le hR hz hw m
    have hsplit : z ^ (m + 1) - w ^ (m + 1) = z ^ m * (z - w) + (z ^ m - w ^ m) * w := by ring
    rw [hsplit]
    have h1 : ‖z ^ m * (z - w)‖ ≤ R ^ m * ‖z - w‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz m) (norm_nonneg _)
    have h2 : ‖(z ^ m - w ^ m) * w‖ ≤ (m : ℝ) * R ^ (m + 1) * ‖z - w‖ := by
      rw [norm_mul]
      calc ‖z ^ m - w ^ m‖ * ‖w‖
          ≤ ((m : ℝ) * R ^ m * ‖z - w‖) * R :=
            mul_le_mul ih hw (norm_nonneg w) (by positivity)
        _ = (m : ℝ) * R ^ (m + 1) * ‖z - w‖ := by ring
    have h3 : R ^ m ≤ R ^ (m + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg hR0 m) hR
    calc ‖z ^ m * (z - w) + (z ^ m - w ^ m) * w‖
        ≤ ‖z ^ m * (z - w)‖ + ‖(z ^ m - w ^ m) * w‖ := norm_add_le _ _
      _ ≤ R ^ m * ‖z - w‖ + (m : ℝ) * R ^ (m + 1) * ‖z - w‖ := add_le_add h1 h2
      _ ≤ R ^ (m + 1) * ‖z - w‖ + (m : ℝ) * R ^ (m + 1) * ‖z - w‖ :=
          add_le_add (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)) le_rfl
      _ = ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * ‖z - w‖ := by push_cast; ring

private lemma continuous_simpleExpPoly {N : ℕ} (c : Fin N → ℂ) (μ : Fin N → ℝ) :
    Continuous (simpleExpPoly c μ) := by
  unfold simpleExpPoly
  fun_prop

private lemma continuous_genExpPoly {n : ℕ} (q : Fin n → Polynomial ℂ) (lam : Fin n → ℝ) :
    Continuous (genExpPoly q lam) := by
  unfold genExpPoly
  apply continuous_finsetSum
  intro k _
  apply Continuous.mul
  · exact (q k).continuous.comp Complex.continuous_ofReal
  · fun_prop

private lemma bddAbove_norm_image {f : ℝ → ℂ} (hf : Continuous f) {a b : ℝ} {S : Set ℝ}
    (hS : S ⊆ Set.Icc a b) :
    BddAbove ((fun t => ‖f t‖) '' S) := by
  have hcomp : IsCompact ((fun t => ‖f t‖) '' Set.Icc a b) :=
    isCompact_Icc.image (continuous_norm.comp hf)
  exact hcomp.bddAbove.mono (Set.image_mono hS)

private lemma supNorm_le_add_of_uniform {f g : ℝ → ℂ} {a b ε : ℝ} {S : Set ℝ}
    (hg : Continuous g) (hS : S ⊆ Set.Icc a b) (hSne : S.Nonempty)
    (hdist : ∀ t ∈ Set.Icc a b, ‖f t - g t‖ ≤ ε) :
    supNorm f S ≤ supNorm g S + ε := by
  unfold supNorm
  apply csSup_le (hSne.image _)
  rintro _ ⟨t, ht, rfl⟩
  have h1 : ‖f t‖ ≤ ‖g t‖ + ‖f t - g t‖ := by
    have := norm_add_le (g t) (f t - g t)
    simpa [add_sub_cancel] using this
  have h2 : ‖g t‖ ≤ sSup ((fun s => ‖g s‖) '' S) :=
    le_csSup (bddAbove_norm_image hg hS) ⟨t, ht, rfl⟩
  linarith [hdist t (hS ht)]

private lemma exists_small_h_injective {n : ℕ} (d : Fin n → ℕ) (lam : Fin n → ℝ)
    (hlam : Function.Injective lam) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      Function.Injective (fun x : Σ k : Fin n, Fin (d k + 1) => lam x.1 + (x.2 : ℝ) * h) := by
  let N : ℕ := ∑ k : Fin n, (d k + 1)
  let pairs := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  by_cases hp : pairs.Nonempty
  · let dists := pairs.image (fun p => |lam p.1 - lam p.2|)
    have hd : dists.Nonempty := hp.image _
    let δ := dists.min' hd
    have hδ_pos : 0 < δ := by
      have hmem : δ ∈ dists := Finset.min'_mem dists hd
      rcases Finset.mem_image.mp hmem with ⟨p, hp_mem, hp_eq⟩
      rw [← hp_eq]
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp_mem).2
      exact abs_pos.mpr (sub_ne_zero.mpr (fun heq => hne (hlam heq)))
    refine ⟨δ / (2 * ((N : ℝ) + 1)), by positivity, ?_⟩
    intro h hh_pos hh_le x y hxy
    by_cases hk : x.1 = y.1
    · rcases x with ⟨k1, j1⟩
      rcases y with ⟨k2, j2⟩
      simp only at hk hxy
      subst hk
      have hj : (j1 : ℝ) * h = (j2 : ℝ) * h := by linarith
      have hj' : (j1 : ℝ) = (j2 : ℝ) := mul_right_cancel₀ hh_pos.ne' hj
      have hj'' : (j1 : ℕ) = (j2 : ℕ) := Nat.cast_injective hj'
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hj''))
    · exfalso
      have hmem : |lam x.1 - lam y.1| ∈ dists :=
        Finset.mem_image.mpr ⟨(x.1, y.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      have hδ_le : δ ≤ |lam x.1 - lam y.1| := Finset.min'_le dists _ hmem
      have hdiff : lam x.1 - lam y.1 = ((y.2 : ℝ) - (x.2 : ℝ)) * h := by linarith
      have hx2 : (x.2 : ℕ) ≤ N := by
        calc (x.2 : ℕ) ≤ d x.1 + 1 := x.2.isLt.le
          _ ≤ ∑ k : Fin n, (d k + 1) :=
              Finset.single_le_sum (f := fun k => d k + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x.1)
      have hy2 : (y.2 : ℕ) ≤ N := by
        calc (y.2 : ℕ) ≤ d y.1 + 1 := y.2.isLt.le
          _ ≤ ∑ k : Fin n, (d k + 1) :=
              Finset.single_le_sum (f := fun k => d k + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y.1)
      have habs_j : |(y.2 : ℝ) - (x.2 : ℝ)| ≤ (N : ℝ) := by
        rw [abs_le]
        have hx2' : (x.2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hx2
        have hy2' : (y.2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hy2
        have hx0 : (0 : ℝ) ≤ (x.2 : ℝ) := Nat.cast_nonneg _
        have hy0 : (0 : ℝ) ≤ (y.2 : ℝ) := Nat.cast_nonneg _
        constructor <;> linarith
      have hlt : |lam x.1 - lam y.1| < δ := by
        rw [hdiff, abs_mul, abs_of_pos hh_pos]
        calc |(y.2 : ℝ) - (x.2 : ℝ)| * h
            ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right habs_j hh_pos.le
          _ ≤ (N : ℝ) * (δ / (2 * ((N : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hh_le (Nat.cast_nonneg N)
          _ < δ := by
              have hN1 : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
              rw [mul_div_assoc', div_lt_iff₀ hN1]
              nlinarith [Nat.cast_nonneg (α := ℝ) N]
      linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro h hh_pos _ x y hxy
    have hk : x.1 = y.1 := by
      by_contra hne
      exact hp ⟨(x.1, y.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    rcases x with ⟨k1, j1⟩
    rcases y with ⟨k2, j2⟩
    simp only at hk hxy
    subst hk
    have hj : (j1 : ℝ) * h = (j2 : ℝ) * h := by linarith
    have hj' : (j1 : ℝ) = (j2 : ℝ) := mul_right_cancel₀ hh_pos.ne' hj
    have hj'' : (j1 : ℕ) = (j2 : ℕ) := Nat.cast_injective hj'
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hj''))

private lemma exists_uniform_approx {n : ℕ} (d : Fin n → ℕ)
    (lam : Fin n → ℝ) (hlam : Function.Injective lam)
    (q : Fin n → Polynomial ℂ) (hq : ∀ k, (q k).natDegree ≤ d k)
    (a b ε : ℝ) (hε : 0 < ε) :
    let N := ∑ k : Fin n, (d k + 1)
    ∃ (c : Fin N → ℂ) (μ : Fin N → ℝ),
      Function.Injective μ ∧
      ∀ t ∈ Set.Icc a b, ‖genExpPoly q lam t - simpleExpPoly c μ t‖ ≤ ε := by
  intro N
  let ι := Σ k : Fin n, Fin (d k + 1)
  have hcard : Fintype.card ι = N := by
    simp [ι, N, Fintype.card_sigma]
  let e : ι ≃ Fin N := (Fintype.equivFin ι).trans (finCongr hcard)
  obtain ⟨h₀, hh₀_pos, hh₀_inj⟩ := exists_small_h_injective d lam hlam
  let M : ℝ := max |a| |b|
  have hM0 : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  let R : ℝ := M + 1
  have hR1 : 1 ≤ R := by linarith
  let K : ℝ :=
    ∑ k : Fin n, ∑ m ∈ Finset.range (d k + 1),
      ‖(q k).coeff m‖ * ((m : ℝ) * R ^ m) * M ^ 2
  have hK0 : 0 ≤ K := by
    apply Finset.sum_nonneg
    intro k _
    apply Finset.sum_nonneg
    intro m _
    positivity
  let h : ℝ := min h₀ (min (1 / (M ^ 2 + 1)) (ε / (K + 1)))
  have hh_pos : 0 < h := by
    apply lt_min hh₀_pos
    apply lt_min
    · positivity
    · positivity
  have hh_le_h0 : h ≤ h₀ := min_le_left _ _
  have hh_le_M : h ≤ 1 / (M ^ 2 + 1) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hh_le_K : h ≤ ε / (K + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
  let c_sigma : ι → ℂ := fun x =>
    ∑ m ∈ Finset.range (d x.1 + 1),
      if (x.2 : ℕ) ≤ m then
        (q x.1).coeff m / (Complex.I * (h : ℂ)) ^ m *
          ((m.choose (x.2 : ℕ) : ℂ) * (-1 : ℂ) ^ (m - (x.2 : ℕ)))
      else 0
  let μ_sigma : ι → ℝ := fun x => lam x.1 + (x.2 : ℝ) * h
  refine ⟨c_sigma ∘ e.symm, μ_sigma ∘ e.symm, ?_, ?_⟩
  · exact (hh₀_inj h hh_pos hh_le_h0).comp e.symm.injective
  · intro t ht
    let w : ℂ := (Complex.exp (Complex.I * (h : ℂ) * (t : ℂ)) - 1) / (Complex.I * (h : ℂ))
    have hIh_ne : Complex.I * (h : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hh_pos.ne')
    -- Step 1: Identify simpleExpPoly as ∑ k, (q k).eval w * exp (I * lam k * t)
    have hsimp_eq : simpleExpPoly (c_sigma ∘ e.symm) (μ_sigma ∘ e.symm) t =
        ∑ k : Fin n, (q k).eval w * Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) := by
      unfold simpleExpPoly
      rw [← Equiv.sum_comp e]
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      have hq_eval : (q k).eval w =
          ∑ m ∈ Finset.range (d k + 1), (q k).coeff m * w ^ m :=
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hq k)) w
      rw [hq_eval, Finset.sum_mul]
      have hsum_j :
          ∑ j : Fin (d k + 1), c_sigma ⟨k, j⟩ * Complex.exp (Complex.I * (μ_sigma ⟨k, j⟩ : ℂ) * (t : ℂ)) =
          ∑ m ∈ Finset.range (d k + 1),
            ∑ j : Fin (d k + 1),
              (if (j : ℕ) ≤ m then
                (q k).coeff m / (Complex.I * (h : ℂ)) ^ m *
                  ((m.choose (j : ℕ) : ℂ) * (-1 : ℂ) ^ (m - (j : ℕ)))
              else 0) * Complex.exp (Complex.I * (μ_sigma ⟨k, j⟩ : ℂ) * (t : ℂ)) := by
        simp_rw [c_sigma, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hsum_j]
      apply Finset.sum_congr rfl
      intro m hm
      have hm_lt : m < d k + 1 := Finset.mem_range.mp hm
      have hinner :
          ∑ j : Fin (d k + 1),
            (if (j : ℕ) ≤ m then
              (q k).coeff m / (Complex.I * (h : ℂ)) ^ m *
                ((m.choose (j : ℕ) : ℂ) * (-1 : ℂ) ^ (m - (j : ℕ)))
            else 0) * Complex.exp (Complex.I * (μ_sigma ⟨k, j⟩ : ℂ) * (t : ℂ)) =
          (q k).coeff m / (Complex.I * (h : ℂ)) ^ m * Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) *
            ∑ j ∈ Finset.range (m + 1),
              Complex.exp (Complex.I * (h : ℂ) * (t : ℂ)) ^ j * (-1 : ℂ) ^ (m - j) * (m.choose j : ℂ) := by
        rw [Finset.mul_sum]
        rw [Fin.sum_univ_eq_sum_range (fun j =>
          (if j ≤ m then
            (q k).coeff m / (Complex.I * (h : ℂ)) ^ m *
              ((m.choose j : ℂ) * (-1 : ℂ) ^ (m - j))
          else 0) * Complex.exp (Complex.I * ((lam k + (j : ℝ) * h : ℝ) : ℂ) * (t : ℂ)))]
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range (d k + 1)).filter (fun j => j ≤ m) = Finset.range (m + 1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [hfilt]
        apply Finset.sum_congr rfl
        intro j _
        have hexp :
            Complex.exp (Complex.I * ((lam k + (j : ℝ) * h : ℝ) : ℂ) * (t : ℂ)) =
            Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) *
              Complex.exp (Complex.I * (h : ℂ) * (t : ℂ)) ^ j := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hexp]
        ring
      rw [hinner, ← add_pow]
      have hsub : Complex.exp (Complex.I * (h : ℂ) * (t : ℂ)) + (-1 : ℂ) =
          Complex.exp (Complex.I * (h : ℂ) * (t : ℂ)) - 1 := by ring
      rw [hsub]
      simp only [w, div_pow]
      ring
    -- Step 2: Bound ‖t - w‖
    have ht_abs : |t| ≤ M := by
      have ha : -M ≤ a := by
        have : |a| ≤ M := le_max_left _ _
        linarith [neg_abs_le a]
      have hb : b ≤ M := le_trans (le_abs_self b) (le_max_right _ _)
      exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hw_sub : ‖(t : ℂ) - w‖ ≤ h * M ^ 2 := by
      rw [norm_sub_rev]
      have hdiff : w - (t : ℂ) =
          (Complex.exp (Complex.I * ((h * t : ℝ) : ℂ)) - 1 - Complex.I * ((h * t : ℝ) : ℂ)) /
            (Complex.I * (h : ℂ)) := by
        simp only [w]
        rw [div_sub' hIh_ne]
        congr 1
        push_cast
        ring
      rw [hdiff, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hh_pos]
      calc ‖Complex.exp (Complex.I * ((h * t : ℝ) : ℂ)) - 1 - Complex.I * ((h * t : ℝ) : ℂ)‖ / h
          ≤ (h * t) ^ 2 / h :=
            div_le_div_of_nonneg_right (norm_exp_I_mul_sub_one_sub_le (h * t)) hh_pos.le
        _ = h * t ^ 2 := by field_simp
        _ ≤ h * M ^ 2 := by
            have ht2 : t ^ 2 ≤ M ^ 2 := by
              rw [← sq_abs t]
              exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
            exact mul_le_mul_of_nonneg_left ht2 hh_pos.le
    have hw_sub_le_one : ‖(t : ℂ) - w‖ ≤ 1 := by
      calc ‖(t : ℂ) - w‖ ≤ h * M ^ 2 := hw_sub
        _ ≤ (1 / (M ^ 2 + 1)) * M ^ 2 := mul_le_mul_of_nonneg_right hh_le_M (sq_nonneg M)
        _ ≤ 1 := by
            rw [one_div, inv_mul_le_iff₀ (by positivity)]
            linarith
    have ht_norm : ‖(t : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
    have hw_norm : ‖w‖ ≤ R := by
      have h1 : ‖w‖ ≤ ‖(t : ℂ)‖ + ‖(t : ℂ) - w‖ := by
        have := norm_add_le (t : ℂ) (w - (t : ℂ))
        rw [add_sub_cancel, norm_sub_rev] at this
        exact this
      have ht_norm' : ‖(t : ℂ)‖ ≤ M := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact ht_abs
      linarith
    -- Step 3: Bound ‖genExpPoly q lam t - simpleExpPoly c μ t‖
    rw [hsimp_eq, genExpPoly, ← Finset.sum_sub_distrib]
    calc ‖∑ k : Fin n, ((q k).eval (t : ℂ) * Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) -
            (q k).eval w * Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)))‖
        ≤ ∑ k : Fin n, ‖(q k).eval (t : ℂ) * Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) -
            (q k).eval w * Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : Fin n, ∑ m ∈ Finset.range (d k + 1),
            ‖(q k).coeff m‖ * ((m : ℝ) * R ^ m) * (h * M ^ 2) := by
          apply Finset.sum_le_sum
          intro k _
          rw [← sub_mul, norm_mul]
          have hexp1 : ‖Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ))‖ = 1 := by
            have : Complex.I * (lam k : ℂ) * (t : ℂ) = Complex.I * ((lam k * t : ℝ) : ℂ) := by
              push_cast; ring
            rw [this]
            exact norm_exp_I_mul_ofReal (lam k * t)
          rw [hexp1, mul_one]
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hq k)) (t : ℂ),
            Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hq k)) w,
            ← Finset.sum_sub_distrib]
          calc ‖∑ m ∈ Finset.range (d k + 1), ((q k).coeff m * (t : ℂ) ^ m - (q k).coeff m * w ^ m)‖
              ≤ ∑ m ∈ Finset.range (d k + 1), ‖(q k).coeff m * (t : ℂ) ^ m - (q k).coeff m * w ^ m‖ :=
                norm_sum_le _ _
            _ ≤ ∑ m ∈ Finset.range (d k + 1), ‖(q k).coeff m‖ * ((m : ℝ) * R ^ m) * (h * M ^ 2) := by
                apply Finset.sum_le_sum
                intro m _
                rw [← mul_sub, norm_mul]
                have hp := norm_pow_sub_pow_le hR1 ht_norm hw_norm m
                calc ‖(q k).coeff m‖ * ‖(t : ℂ) ^ m - w ^ m‖
                    ≤ ‖(q k).coeff m‖ * ((m : ℝ) * R ^ m * ‖(t : ℂ) - w‖) :=
                      mul_le_mul_of_nonneg_left hp (norm_nonneg _)
                  _ ≤ ‖(q k).coeff m‖ * ((m : ℝ) * R ^ m * (h * M ^ 2)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hw_sub (by positivity)) (norm_nonneg _)
                  _ = ‖(q k).coeff m‖ * ((m : ℝ) * R ^ m) * (h * M ^ 2) := by ring
      _ = K * h := by
          simp only [K, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro m _
          ring
      _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hh_le_K hK0
      _ ≤ ε := by
          have hK1 : (0 : ℝ) < K + 1 := by linarith
          rw [mul_div_assoc', div_le_iff₀ hK1]
          nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_28098.main := by
  intro a b hab E hEI hEpos A hApos n _hn d lam hlam q hq N hNazarov
  set C : ℝ :=
    (A * (MeasureTheory.volume (Set.Icc a b)).toReal /
      (MeasureTheory.volume E).toReal) ^ (N - 1)
  have hC0 : 0 ≤ C := by
    apply pow_nonneg
    apply div_nonneg
    · exact mul_nonneg hApos.le ENNReal.toReal_nonneg
    · exact ENNReal.toReal_nonneg
  have hIne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab.le
  have hEne : E.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, MeasureTheory.measure_empty] at hEpos
    exact lt_irrefl 0 hEpos
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hε_pos : 0 < δ / (C + 1) := div_pos hδ (by linarith)
  obtain ⟨c, μ, hμ_inj, hdist⟩ := exists_uniform_approx d lam hlam q hq a b (δ / (C + 1)) hε_pos
  have h1 : supNorm (genExpPoly q lam) (Set.Icc a b) ≤
      supNorm (simpleExpPoly c μ) (Set.Icc a b) + δ / (C + 1) :=
    supNorm_le_add_of_uniform (continuous_simpleExpPoly c μ) (subset_refl _) hIne hdist
  have h2 : supNorm (simpleExpPoly c μ) (Set.Icc a b) ≤
      C * supNorm (simpleExpPoly c μ) E :=
    hNazarov c μ hμ_inj
  have hdist_rev : ∀ t ∈ Set.Icc a b, ‖simpleExpPoly c μ t - genExpPoly q lam t‖ ≤ δ / (C + 1) := by
    intro t ht
    rw [norm_sub_rev]
    exact hdist t ht
  have h3 : supNorm (simpleExpPoly c μ) E ≤
      supNorm (genExpPoly q lam) E + δ / (C + 1) :=
    supNorm_le_add_of_uniform (continuous_genExpPoly q lam) hEI hEne hdist_rev
  have h4 : C * supNorm (simpleExpPoly c μ) E ≤
      C * (supNorm (genExpPoly q lam) E + δ / (C + 1)) :=
    mul_le_mul_of_nonneg_left h3 hC0
  have h5 : C * (δ / (C + 1)) + δ / (C + 1) = δ := by
    have hC1 : C + 1 ≠ 0 := by linarith
    field_simp
  linarith
