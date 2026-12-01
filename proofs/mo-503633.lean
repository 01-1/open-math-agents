import OMAStatements.S_mo_503633

namespace MO503633

open OMA.S_mo_503633 TopologicalSpace Filter

private abbrev K := ℝ → Bool
private abbrev Amb := K × ℝ × ℝ
private def kZero : K := fun _ => false

private abbrev Space := {p : Amb // p.1 ≠ kZero ∨ Irrational p.2.1}

private lemma space_t35 : T35Space Space := inferInstance

private lemma nhds_kZero_finset {V : Set K} (hV : V ∈ nhds kZero) :
    ∃ S : Finset ℝ, ∀ z : K, (∀ r ∈ S, z r = false) → z ∈ V := by
  rw [nhds_pi, Filter.mem_pi] at hV
  rcases hV with ⟨I, hIfin, t, ht, hsub⟩
  refine ⟨hIfin.toFinset, fun z hz => hsub fun r hr => ?_⟩
  have hmem : false ∈ t r := mem_of_mem_nhds (ht r)
  have hzr : z r = false := hz r (hIfin.mem_toFinset.mpr hr)
  rwa [hzr]

private lemma exists_rat_and_irrat_seq {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q : ℚ) (s : ℕ → ℝ),
      |(q : ℝ) - Real.sqrt 2| < δ / 2 ∧
      (∀ n, Irrational (s n) ∧ |s n - Real.sqrt 2| < δ) ∧
      Tendsto s atTop (nhds (q : ℝ)) := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show Real.sqrt 2 < Real.sqrt 2 + δ / 2 by linarith)
  have hq_dist : |(q : ℝ) - Real.sqrt 2| < δ / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.sqrt 2 / (δ / 2))
  let m₀ : ℕ := m + 1
  have hm₀_pos : (0 : ℝ) < m₀ := by positivity
  have hm_lt : Real.sqrt 2 / m₀ < δ / 2 := by
    have h1 : Real.sqrt 2 / (δ / 2) < m₀ := lt_of_lt_of_le hm (by exact_mod_cast Nat.le_succ m)
    exact (div_lt_comm₀ (by positivity) hm₀_pos).mp h1
  let c : ℕ → ℚ := fun n => (1 : ℚ) / ((m₀ * (n + 1) : ℕ) : ℚ)
  let s : ℕ → ℝ := fun n => (q : ℝ) + ((c n : ℚ) : ℝ) * Real.sqrt 2
  refine ⟨q, s, hq_dist, fun n => ⟨?_, ?_⟩, ?_⟩
  · have hc_ne : c n ≠ 0 := by
      simp only [c, one_div, ne_eq, inv_eq_zero, Nat.cast_eq_zero]
      exact mul_ne_zero (Nat.succ_ne_zero m) (Nat.succ_ne_zero n)
    simpa [s] using (irrational_sqrt_two.ratCast_mul hc_ne).ratCast_add q
  · have hc_pos : (0 : ℝ) < ((c n : ℚ) : ℝ) := by
      simp only [c, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      positivity
    have hc_le : ((c n : ℚ) : ℝ) ≤ (m₀ : ℝ)⁻¹ := by
      have hceq : ((c n : ℚ) : ℝ) = ((m₀ * (n + 1) : ℕ) : ℝ)⁻¹ := by simp [c]
      rw [hceq]
      refine inv_anti₀ hm₀_pos ?_
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc (m₀ : ℝ) = m₀ * 1 := (mul_one _).symm
        _ ≤ m₀ * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left h1 hm₀_pos.le
        _ = ((m₀ * (n + 1) : ℕ) : ℝ) := by push_cast; ring
    have hs_dist : |s n - (q : ℝ)| < δ / 2 := by
      have hdiff : s n - (q : ℝ) = ((c n : ℚ) : ℝ) * Real.sqrt 2 := by simp [s]
      rw [hdiff, abs_of_pos (mul_pos hc_pos (Real.sqrt_pos.mpr two_pos))]
      calc ((c n : ℚ) : ℝ) * Real.sqrt 2
          ≤ (m₀ : ℝ)⁻¹ * Real.sqrt 2 := mul_le_mul_of_nonneg_right hc_le (Real.sqrt_nonneg 2)
        _ = Real.sqrt 2 / m₀ := by rw [inv_mul_eq_div]
        _ < δ / 2 := hm_lt
    calc |s n - Real.sqrt 2|
        = |(s n - (q : ℝ)) + ((q : ℝ) - Real.sqrt 2)| := by ring_nf
      _ ≤ |s n - (q : ℝ)| + |(q : ℝ) - Real.sqrt 2| := abs_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hs_dist hq_dist
      _ = δ := add_halves δ
  · have hinv : Tendsto (fun n : ℕ => ((c n : ℚ) : ℝ)) atTop (nhds 0) := by
      have hmul : Tendsto (fun n : ℕ => ((m₀ * (n + 1) : ℕ) : ℝ)) atTop atTop := by
        have h1 : Tendsto (fun n : ℕ => (m₀ : ℝ) * ((n : ℝ) + 1)) atTop atTop :=
          Tendsto.const_mul_atTop hm₀_pos
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h1
      have h2 := tendsto_inv_atTop_zero.comp hmul
      exact h2.congr fun n => by simp [c]
    have hmul0 : Tendsto (fun n : ℕ => ((c n : ℚ) : ℝ) * Real.sqrt 2) atTop (nhds 0) := by
      simpa using hinv.mul_const (Real.sqrt 2)
    simpa [s] using hmul0.const_add (q : ℝ)

theorem counterexample_prop :
    ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧
      ∀ ℬ : Set (Set X), IsTopologicalBasis ℬ →
        ∃ U ∈ ℬ, ∃ F : Set X, IsClosed F ∧ closure U ∩ F = ∅ ∧ ¬ CompletelySeparated U F := by
  refine ⟨Space, inferInstance, space_t35, fun ℬ hℬ => ?_⟩
  let p₀ : Space := ⟨(kZero, Real.sqrt 2, 0), Or.inr irrational_sqrt_two⟩
  let W : Set Space := {p | p.1.2.2 < 1}
  have hW_open : IsOpen W :=
    isOpen_lt (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)) continuous_const
  have hp₀W : p₀ ∈ W := by simp [W, p₀]
  obtain ⟨U, hUℬ, hp₀U, hUW⟩ := hℬ.exists_subset_of_mem_open hp₀W hW_open
  have hU_open : IsOpen U := hℬ.isOpen hUℬ
  rw [isOpen_induced_iff] at hU_open
  rcases hU_open with ⟨U₀, hU₀_open, hU₀_eq⟩
  have hp₀U₀ : (kZero, Real.sqrt 2, (0 : ℝ)) ∈ U₀ := by
    change p₀ ∈ Subtype.val ⁻¹' U₀
    rw [hU₀_eq]
    exact hp₀U
  let γ : ℝ → Amb := fun s => (kZero, s, 0)
  have hγ_cont : Continuous γ :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hγ_open : IsOpen (γ ⁻¹' U₀) := hU₀_open.preimage hγ_cont
  have hsqrt_mem : Real.sqrt 2 ∈ γ ⁻¹' U₀ := hp₀U₀
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hγ_open (Real.sqrt 2) hsqrt_mem
  obtain ⟨q, s, _, hs_prop, hs_tendsto⟩ := exists_rat_and_irrat_seq hδ_pos
  have hs_in_U : ∀ n : ℕ, (⟨(kZero, s n, 0), Or.inr (hs_prop n).1⟩ : Space) ∈ U := by
    intro n
    rw [← hU₀_eq, Set.mem_preimage]
    apply hδ_sub
    simpa [Real.dist_eq] using (hs_prop n).2
  let A : ℕ → Set ℝ := fun n =>
    {t ∈ Set.Icc (0 : ℝ) 1 | (⟨(kZero, s n, t), Or.inr (hs_prop n).1⟩ : Space) ∈ closure U}
  let b : ℕ → ℝ := fun n => sSup (A n)
  have hb_mem : ∀ n : ℕ, b n ∈ A n := by
    intro n
    have hA_ne : (A n).Nonempty := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, subset_closure (hs_in_U n)⟩⟩
    have hA_bdd : BddAbove (A n) := ⟨1, fun _ ht => ht.1.2⟩
    have hA_closed : IsClosed (A n) := by
      have hcont : Continuous (fun t : ℝ => (⟨(kZero, s n, t), Or.inr (hs_prop n).1⟩ : Space)) :=
        Continuous.subtype_mk (continuous_const.prodMk (continuous_const.prodMk continuous_id)) _
      exact isClosed_Icc.inter (isClosed_closure.preimage hcont)
    exact hA_closed.csSup_mem hA_ne hA_bdd
  have hb_icc : ∀ n : ℕ, b n ∈ Set.Icc (0 : ℝ) 1 := fun n => (hb_mem n).1
  let p : ℕ → Space := fun n => ⟨(kZero, s n, b n), Or.inr (hs_prop n).1⟩
  let qpt : ℕ → Space := fun n => ⟨(kZero, s n, b n + 1 / ((n : ℝ) + 1)), Or.inr (hs_prop n).1⟩
  have hp_cl : ∀ n : ℕ, p n ∈ closure U := fun n => (hb_mem n).2
  have hcl_le : ∀ x ∈ closure U, x.1.2.2 ≤ 1 := by
    have hW'_closed : IsClosed {x : Space | x.1.2.2 ≤ 1} :=
      isClosed_le (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)) continuous_const
    have hU_le : U ⊆ {x : Space | x.1.2.2 ≤ 1} := fun x hx => show x.1.2.2 ≤ 1 from le_of_lt (hUW hx)
    exact fun x hx => closure_minimal hU_le hW'_closed hx
  have hqpt_ncl : ∀ n : ℕ, qpt n ∉ closure U := by
    intro n hmem
    have hle1 : b n + 1 / ((n : ℝ) + 1) ≤ 1 := hcl_le _ hmem
    have hge0 : 0 ≤ b n + 1 / ((n : ℝ) + 1) := add_nonneg (hb_icc n).1 (by positivity)
    have hmemA : b n + 1 / ((n : ℝ) + 1) ∈ A n := ⟨⟨hge0, hle1⟩, hmem⟩
    have hle_b : b n + 1 / ((n : ℝ) + 1) ≤ b n := le_csSup ⟨1, fun _ ht => ht.1.2⟩ hmemA
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  let F : Set Space := Set.range qpt
  have hF_closed : IsClosed F := by
    rw [← closure_eq_iff_isClosed]
    refine Set.Subset.antisymm (fun x hx => ?_) subset_closure
    have hxk : x.1.1 = kZero := by
      have hcont1 : Continuous (fun y : Space => y.1.1) := continuous_fst.comp continuous_subtype_val
      have hsub1 : (fun y : Space => y.1.1) '' F ⊆ {kZero} := by
        rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
        exact Set.mem_singleton kZero
      have himg := image_closure_subset_closure_image hcont1 (Set.mem_image_of_mem _ hx)
      exact Set.mem_singleton_iff.mp ((closure_minimal hsub1 isClosed_singleton) himg)
    have hxs_ne : x.1.2.1 ≠ (q : ℝ) := by
      intro hxq
      rcases x.2 with h1 | h2
      · exact h1 hxk
      · exact h2 (hxq ▸ ⟨q, rfl⟩)
    let ε : ℝ := |x.1.2.1 - (q : ℝ)| / 2
    have hε : 0 < ε := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs_tendsto ε hε
    let F_head : Set Space := qpt '' {n : ℕ | n < N}
    let F_tail : Set Space := {y | ∃ n ≥ N, y = qpt n}
    have hF_split : F = F_head ∪ F_tail := by
      ext y
      simp only [F, F_head, F_tail, Set.mem_range, Set.mem_image, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n, rfl⟩
        rcases lt_or_ge n N with h | h
        · exact Or.inl ⟨n, h, rfl⟩
        · exact Or.inr ⟨n, h, rfl⟩
      · rintro (⟨n, _, rfl⟩ | ⟨n, _, rfl⟩)
        · exact ⟨n, rfl⟩
        · exact ⟨n, rfl⟩
    rw [hF_split, closure_union] at hx
    rcases hx with hx_head | hx_tail
    · have hhead_closed : IsClosed F_head := ((Set.finite_lt_nat N).image qpt).isClosed
      rw [hhead_closed.closure_eq] at hx_head
      rw [hF_split]
      exact Or.inl hx_head
    · exfalso
      let V : Set Space := {y | |y.1.2.1 - x.1.2.1| < ε}
      have hV_open : IsOpen V :=
        isOpen_lt (continuous_abs.comp ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).sub continuous_const))
          continuous_const
      have hxV : x ∈ V := by simp [V, hε]
      obtain ⟨y, hyV, hy_tail⟩ := mem_closure_iff.mp hx_tail V hV_open hxV
      rcases hy_tail with ⟨n, hnN, rfl⟩
      have h1 : |s n - (q : ℝ)| < ε := by simpa [Real.dist_eq] using hN n hnN
      have h2 : |s n - x.1.2.1| < ε := hyV
      have h3 : |x.1.2.1 - (q : ℝ)| = 2 * ε := by simp [ε]; ring
      have h4 : |x.1.2.1 - (q : ℝ)| ≤ |s n - x.1.2.1| + |s n - (q : ℝ)| := by
        calc |x.1.2.1 - (q : ℝ)|
            = |(x.1.2.1 - s n) + (s n - (q : ℝ))| := by ring_nf
          _ ≤ |x.1.2.1 - s n| + |s n - (q : ℝ)| := abs_add_le _ _
          _ = |s n - x.1.2.1| + |s n - (q : ℝ)| := by rw [abs_sub_comm]
      linarith
  have hdisj : closure U ∩ F = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hx ⟨n, rfl⟩
    exact hqpt_ncl n hx
  refine ⟨U, hUℬ, F, hF_closed, hdisj, ?_⟩
  rintro ⟨f, hf_cont, hfU, hfF⟩
  have hf_cl : ∀ x ∈ closure U, (f x : ℝ) = 0 := by
    intro x hx
    have hsub : U ⊆ f ⁻¹' {0} := fun y hy => hfU (Set.mem_image_of_mem f hy)
    have hcl_sub : closure U ⊆ f ⁻¹' {0} :=
      closure_minimal hsub (isClosed_singleton.preimage hf_cont)
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp (hcl_sub hx))
  have hf_p : ∀ n : ℕ, (f (p n) : ℝ) = 0 := fun n => hf_cl _ (hp_cl n)
  have hf_q : ∀ n : ℕ, (f (qpt n) : ℝ) = 1 := fun n => by
    have : f (qpt n) ∈ ({1} : Set unitInterval) := hfF (Set.mem_image_of_mem f ⟨n, rfl⟩)
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp this)
  obtain ⟨b_lim, hb_lim_mem, φ, hφ_mono, hφ_tendsto⟩ := isCompact_Icc.tendsto_subseq hb_icc
  have hS0 : ∀ k : ℕ, ∃ S : Finset ℝ, ∀ z : K, (hz : z ≠ kZero) →
      (∀ r ∈ S, z r = false) → (f ⟨(z, s (φ k), b (φ k)), Or.inl hz⟩ : ℝ) < 1 / 3 := by
    intro k
    have hf_val_cont : Continuous (fun x : Space => (f x : ℝ)) :=
      continuous_subtype_val.comp hf_cont
    have hopen : IsOpen ((fun x : Space => (f x : ℝ)) ⁻¹' Set.Iio (1 / 3)) :=
      isOpen_Iio.preimage hf_val_cont
    have hp_mem : p (φ k) ∈ (fun x : Space => (f x : ℝ)) ⁻¹' Set.Iio (1 / 3) := by
      simp only [Set.mem_preimage, Set.mem_Iio, hf_p (φ k)]
      norm_num
    rw [isOpen_induced_iff] at hopen
    rcases hopen with ⟨O, hO_open, hO_eq⟩
    have hmemO : (kZero, s (φ k), b (φ k)) ∈ O := by
      change p (φ k) ∈ Subtype.val ⁻¹' O
      rw [hO_eq]
      exact hp_mem
    have hV : {z : K | (z, s (φ k), b (φ k)) ∈ O} ∈ nhds kZero := by
      have hcont_z : Continuous (fun z : K => (z, s (φ k), b (φ k))) :=
        continuous_id.prodMk continuous_const
      exact (hO_open.preimage hcont_z).mem_nhds hmemO
    obtain ⟨S, hS⟩ := nhds_kZero_finset hV
    refine ⟨S, fun z hz hzr => ?_⟩
    have hmem_pre : (⟨(z, s (φ k), b (φ k)), Or.inl hz⟩ : Space) ∈
        (fun x : Space => (f x : ℝ)) ⁻¹' Set.Iio (1 / 3) := by
      rw [← hO_eq, Set.mem_preimage]
      exact hS z hzr
    exact hmem_pre
  have hS1 : ∀ k : ℕ, ∃ S : Finset ℝ, ∀ z : K, (hz : z ≠ kZero) →
      (∀ r ∈ S, z r = false) →
      (2 / 3 : ℝ) < (f ⟨(z, s (φ k), b (φ k) + 1 / ((φ k : ℝ) + 1)), Or.inl hz⟩ : ℝ) := by
    intro k
    have hf_val_cont : Continuous (fun x : Space => (f x : ℝ)) :=
      continuous_subtype_val.comp hf_cont
    have hopen : IsOpen ((fun x : Space => (f x : ℝ)) ⁻¹' Set.Ioi (2 / 3)) :=
      isOpen_Ioi.preimage hf_val_cont
    have hq_mem : qpt (φ k) ∈ (fun x : Space => (f x : ℝ)) ⁻¹' Set.Ioi (2 / 3) := by
      simp only [Set.mem_preimage, Set.mem_Ioi, hf_q (φ k)]
      norm_num
    rw [isOpen_induced_iff] at hopen
    rcases hopen with ⟨O, hO_open, hO_eq⟩
    have hmemO : (kZero, s (φ k), b (φ k) + 1 / ((φ k : ℝ) + 1)) ∈ O := by
      change qpt (φ k) ∈ Subtype.val ⁻¹' O
      rw [hO_eq]
      exact hq_mem
    have hV : {z : K | (z, s (φ k), b (φ k) + 1 / ((φ k : ℝ) + 1)) ∈ O} ∈ nhds kZero := by
      have hcont_z : Continuous (fun z : K => (z, s (φ k), b (φ k) + 1 / ((φ k : ℝ) + 1))) :=
        continuous_id.prodMk continuous_const
      exact (hO_open.preimage hcont_z).mem_nhds hmemO
    obtain ⟨S, hS⟩ := nhds_kZero_finset hV
    refine ⟨S, fun z hz hzr => ?_⟩
    have hmem_pre : (⟨(z, s (φ k), b (φ k) + 1 / ((φ k : ℝ) + 1)), Or.inl hz⟩ : Space) ∈
        (fun x : Space => (f x : ℝ)) ⁻¹' Set.Ioi (2 / 3) := by
      rw [← hO_eq, Set.mem_preimage]
      exact hS z hzr
    exact hmem_pre
  choose S0 hS0_prop using hS0
  choose S1 hS1_prop using hS1
  let S_all : Set ℝ := ⋃ k : ℕ, ((S0 k : Set ℝ) ∪ (S1 k : Set ℝ))
  have hS_all_count : S_all.Countable :=
    Set.countable_iUnion fun k => (S0 k).countable_toSet.union (S1 k).countable_toSet
  have hex_r : ∃ r : ℝ, r ∉ S_all := by
    by_contra hnone
    push Not at hnone
    have huniv : S_all = Set.univ := Set.eq_univ_iff_forall.mpr hnone
    rw [huniv] at hS_all_count
    exact not_countable (Set.countable_univ_iff.mp hS_all_count)
  obtain ⟨rStar, hrStar⟩ := hex_r
  classical
  let zStar : K := fun r => if r = rStar then true else false
  have hzStar_ne : zStar ≠ kZero := by
    intro heq
    have := congrFun heq rStar
    simp [zStar, kZero] at this
  let xLim : Space := ⟨(zStar, (q : ℝ), b_lim), Or.inl hzStar_ne⟩
  let u : ℕ → Space := fun k => ⟨(zStar, s (φ k), b (φ k)), Or.inl hzStar_ne⟩
  let v : ℕ → Space := fun k => ⟨(zStar, s (φ k), b (φ k) + 1 / ((φ k : ℝ) + 1)), Or.inl hzStar_ne⟩
  have hs_sub : Tendsto (fun k => s (φ k)) atTop (nhds (q : ℝ)) :=
    hs_tendsto.comp hφ_mono.tendsto_atTop
  have h1_sub : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (nhds 0) := by
    have hnat : Tendsto (fun k : ℕ => (φ k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnat
  have hv_b : Tendsto (fun k : ℕ => b (φ k) + 1 / ((φ k : ℝ) + 1)) atTop (nhds b_lim) := by
    simpa using hφ_tendsto.add h1_sub
  have hu_tendsto : Tendsto u atTop (nhds xLim) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun k => (zStar, s (φ k), (b ∘ φ) k)) atTop (nhds (zStar, (q : ℝ), b_lim))
    simpa only [← nhds_prod_eq] using
      (tendsto_const_nhds (x := zStar)).prodMk (hs_sub.prodMk hφ_tendsto)
  have hv_tendsto : Tendsto v atTop (nhds xLim) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun k => (zStar, s (φ k), b (φ k) + 1 / ((φ k : ℝ) + 1))) atTop
      (nhds (zStar, (q : ℝ), b_lim))
    simpa only [← nhds_prod_eq] using
      (tendsto_const_nhds (x := zStar)).prodMk (hs_sub.prodMk hv_b)
  have hf_val_cont : Continuous (fun x : Space => (f x : ℝ)) :=
    continuous_subtype_val.comp hf_cont
  have hfu_tendsto : Tendsto (fun k => (f (u k) : ℝ)) atTop (nhds (f xLim : ℝ)) :=
    (hf_val_cont.tendsto xLim).comp hu_tendsto
  have hfv_tendsto : Tendsto (fun k => (f (v k) : ℝ)) atTop (nhds (f xLim : ℝ)) :=
    (hf_val_cont.tendsto xLim).comp hv_tendsto
  have hfu_le : (f xLim : ℝ) ≤ 1 / 3 := by
    refine le_of_tendsto hfu_tendsto (Eventually.of_forall fun k => ?_)
    have hzr : ∀ r ∈ S0 k, zStar r = false := by
      intro r hr
      have hr_ne : r ≠ rStar := fun h => hrStar (Set.mem_iUnion.mpr ⟨k, Or.inl (h ▸ hr)⟩)
      simp [zStar, hr_ne]
    exact le_of_lt (hS0_prop k zStar hzStar_ne hzr)
  have hfv_ge : (2 / 3 : ℝ) ≤ (f xLim : ℝ) := by
    refine ge_of_tendsto hfv_tendsto (Eventually.of_forall fun k => ?_)
    have hzr : ∀ r ∈ S1 k, zStar r = false := by
      intro r hr
      have hr_ne : r ≠ rStar := fun h => hrStar (Set.mem_iUnion.mpr ⟨k, Or.inr (h ▸ hr)⟩)
      simp [zStar, hr_ne]
    exact le_of_lt (hS1_prop k zStar hzStar_ne hzr)
  linarith

end MO503633

theorem OMA.solution : type_of% @OMA.S_mo_503633.main :=
  MO503633.counterexample_prop
