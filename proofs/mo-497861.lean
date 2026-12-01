import OMAStatements.S_mo_497861

open OMA.S_mo_497861 Filter Topology

section Counterexample

noncomputable section

private abbrev E := lp (fun _ : ℕ => ℝ) ⊤

private def eFun (n : ℕ) : E :=
  ⟨fun k => if k = n then 1 else 0,
    ⟨1, fun _ ⟨k, hk⟩ => by rw [← hk]; dsimp only; split_ifs <;> norm_num⟩⟩

private lemma eFun_apply (n k : ℕ) : (eFun n) k = if k = n then 1 else 0 := rfl

private def c0Sub : Submodule ℝ E :=
  (Submodule.span ℝ (Set.range eFun)).topologicalClosure

private lemma c0Sub_norm_le {y : c0Sub} {C : ℝ} (_hC : 0 ≤ C) (h : ∀ k, |y.1 k| ≤ C) : ‖y‖ ≤ C := by
  change ‖y.1‖ ≤ C
  rw [lp.norm_eq_ciSup]
  exact ciSup_le fun k => by simpa [Real.norm_eq_abs] using h k

private lemma norm_apply_le_c0Sub (y : c0Sub) (k : ℕ) : |y.1 k| ≤ ‖y‖ := by
  have h := (lp.isLUB_norm y.1).1 ⟨k, rfl⟩
  simpa [Real.norm_eq_abs] using h

private lemma c0Sub_tendsto_zero (y : c0Sub) : Tendsto (fun k => y.1 k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hy : y.1 ∈ closure (Submodule.span ℝ (Set.range eFun) : Set E) := y.2
  obtain ⟨z, hz_span, hz_dist⟩ := Metric.mem_closure_iff.mp hy ε hε
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hz_span
  obtain ⟨c, rfl⟩ := hz_span
  let K : ℕ := (c.support.sup id) + 1
  refine ⟨K, fun k hk => ?_⟩
  have hzk : (c.sum fun i a => a • eFun i) k = 0 := by
    change (∑ i ∈ c.support, c i • eFun i) k = 0
    rw [lp.coeFn_sum]
    simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, eFun_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hki : k ≠ i := by
      have hle : i ≤ c.support.sup id := Finset.le_sup (f := id) hi
      omega
    simp [hki]
  rw [Real.dist_eq, sub_zero, ← sub_zero (y.1 k), ← hzk]
  have hsub : |y.1 k - (c.sum fun i a => a • eFun i) k| ≤
      ‖y.1 - c.sum fun i a => a • eFun i‖ := by
    have h := (lp.isLUB_norm (y.1 - c.sum fun i a => a • eFun i)).1 ⟨k, rfl⟩
    simpa [Real.norm_eq_abs] using h
  exact hsub.trans_lt (by simpa [dist_eq_norm, norm_sub_rev] using hz_dist)

private def eSub (n : ℕ) : c0Sub :=
  ⟨eFun n, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩

private def xSeq (n : ℕ) : c0Sub :=
  ∑ i ∈ Finset.range (n + 1), eSub i

private lemma xSeq_apply (n k : ℕ) : (xSeq n).1 k = if k ≤ n then 1 else 0 := by
  simp only [xSeq, Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply, eSub, eFun_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
    · simp
    · intro i _ hik
      simp [hik.symm]
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hki : k ≠ i := by
      have hi' := Finset.mem_range.mp hi
      omega
    simp [hki]

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) :
    ∀ {k n : ℕ}, k ≤ n → ∑ i ∈ Finset.Ico k n, (f i - f (i + 1)) = f k - f n
  | k, 0, hk => by
    have : k = 0 := Nat.le_zero.mp hk
    subst this
    simp
  | k, n + 1, hk => by
    by_cases hkn : k = n + 1
    · subst hkn
      simp
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hk hkn)
      rw [Finset.sum_Ico_succ_top hk', sum_Ico_sub_succ f hk']
      ring

private lemma xSeq_isBasicSeq : IsBasicSeq ℝ xSeq := by
  intro y _
  let a : ℕ → ℝ := fun i => y.1 i - y.1 (i + 1)
  refine ⟨a, ?_, ?_⟩
  · dsimp only
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (c0Sub_tendsto_zero y)) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    refine lt_of_le_of_lt (c0Sub_norm_le (by positivity) fun k => ?_) (half_lt_self hε)
    simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, lp.coeFn_sub,
      lp.coeFn_sum, lp.coeFn_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      xSeq_apply]
    by_cases hkn : k < n
    · have hsum : ∑ i ∈ Finset.range n, a i * (if k ≤ i then 1 else 0) = y.1 k - y.1 n := by
        have hfilt : (Finset.range n).filter (fun i => k ≤ i) = Finset.Ico k n := by
          ext i
          simp [Finset.mem_Ico, and_comm]
        have h_eq : ∑ i ∈ Finset.range n, a i * (if k ≤ i then 1 else 0) =
            ∑ i ∈ Finset.Ico k n, a i := by
          rw [← hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        rw [h_eq]
        exact sum_Ico_sub_succ y.1 hkn.le
      rw [hsum, sub_sub_cancel]
      simpa [Real.dist_eq] using (hN n hn).le
    · have hsum : ∑ i ∈ Finset.range n, a i * (if k ≤ i then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        rw [if_neg (by omega), mul_zero]
      rw [hsum, sub_zero]
      simpa [Real.dist_eq] using (hN k (hn.trans (le_of_not_gt hkn))).le
  · intro b hb
    ext k
    have hcoord : ∀ m : ℕ, Tendsto (fun n => (∑ i ∈ Finset.range n, b i • xSeq i).1 m)
        atTop (𝓝 (y.1 m)) := by
      intro m
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb ε hε
      refine ⟨N, fun n hn => ?_⟩
      have hdiff := (lp.isLUB_norm ((∑ i ∈ Finset.range n, b i • xSeq i).1 - y.1)).1 ⟨m, rfl⟩
      simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hdiff
      exact hdiff.trans_lt (by simpa [dist_eq_norm] using hN n hn)
    have hsub := (hcoord k).sub (hcoord (k + 1))
    have hevent : ∀ᶠ n in atTop,
        (∑ i ∈ Finset.range n, b i • xSeq i).1 k -
          (∑ i ∈ Finset.range n, b i • xSeq i).1 (k + 1) = b k := by
      refine eventually_atTop.mpr ⟨k + 2, fun n hn => ?_⟩
      simp only [Submodule.coe_sum, Submodule.coe_smul, lp.coeFn_sum, lp.coeFn_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, xSeq_apply]
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
      · rw [if_pos (le_refl k), if_neg (by omega)]
        ring
      · intro i _ hik
        split_ifs with h1 h2
        · ring
        · omega
        · omega
        · ring
    exact (tendsto_nhds_unique (hsub.congr' hevent) tendsto_const_nhds).symm

private def coordDual (k : ℕ) : StrongDual ℝ c0Sub :=
  LinearMap.mkContinuous
    { toFun := fun y => y.1 k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun y => by
      change ‖y.1 k‖ ≤ 1 * ‖y‖
      rw [one_mul, Real.norm_eq_abs]
      exact norm_apply_le_c0Sub y k)

private lemma eSub_sum_abs_le (g : StrongDual ℝ c0Sub) (N : ℕ) :
    ∑ i ∈ Finset.range N, ‖g (eSub i)‖ ≤ ‖g‖ := by
  let s : ℕ → ℝ := fun i => if 0 ≤ g (eSub i) then 1 else -1
  let u : c0Sub := ∑ i ∈ Finset.range N, s i • eSub i
  have hu_norm : ‖u‖ ≤ 1 := by
    refine c0Sub_norm_le zero_le_one fun k => ?_
    simp only [u, Submodule.coe_sum, Submodule.coe_smul, lp.coeFn_sum, lp.coeFn_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eSub, eFun_apply]
    by_cases hk : k < N
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
      · simp only [↓reduceIte, mul_one, s]
        split_ifs <;> norm_num
      · intro i _ hik
        simp [hik.symm]
    · rw [Finset.sum_eq_zero]
      · norm_num
      · intro i hi
        have hki : k ≠ i := by
          have hi' := Finset.mem_range.mp hi
          omega
        simp [hki]
  have hgu : ∑ i ∈ Finset.range N, ‖g (eSub i)‖ = g u := by
    simp only [u, map_sum, map_smul, smul_eq_mul, Real.norm_eq_abs]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [s]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]
  rw [hgu]
  calc
    g u ≤ |g u| := le_abs_self _
    _ = ‖g u‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖g‖ * ‖u‖ := g.le_opNorm u
    _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg g)
    _ = ‖g‖ := mul_one _

private lemma eSub_summable (g : StrongDual ℝ c0Sub) : Summable (fun i => g (eSub i)) :=
  (summable_of_sum_range_le (fun _ => norm_nonneg _) (eSub_sum_abs_le g)).of_norm

private def FLin : StrongDual ℝ c0Sub →ₗ[ℝ] ℝ where
  toFun g := ∑' i, g (eSub i)
  map_add' g₁ g₂ := by
    change ∑' i, (g₁ (eSub i) + g₂ (eSub i)) = (∑' i, g₁ (eSub i)) + (∑' i, g₂ (eSub i))
    exact (eSub_summable g₁).tsum_add (eSub_summable g₂)
  map_smul' r g := by
    change ∑' i, r * g (eSub i) = r * ∑' i, g (eSub i)
    exact (eSub_summable g).tsum_const_smul r

private def FStrong : StrongDual ℝ (StrongDual ℝ c0Sub) :=
  LinearMap.mkContinuous FLin (1 : ℝ) fun (g : StrongDual ℝ c0Sub) => by
    change ‖∑' i, g (eSub i)‖ ≤ (1 : ℝ) * ‖g‖
    rw [one_mul]
    calc
      ‖∑' i, g (eSub i)‖ ≤ ∑' i, ‖g (eSub i)‖ := norm_tsum_le_tsum_norm (eSub_summable g).norm
      _ ≤ ‖g‖ := Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (eSub_sum_abs_le g)

end

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497861.main) := by
  intro hmain
  have : CompleteSpace c0Sub :=
    (Submodule.span ℝ (Set.range eFun)).isClosed_topologicalClosure.completeSpace_coe
  have hws := hmain ℝ c0Sub xSeq xSeq_isBasicSeq
  let φ : ℕ → WeakDual ℝ (StrongDual ℝ c0Sub) :=
    fun n => StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ c0Sub (xSeq n))
  let F : WeakDual ℝ (StrongDual ℝ c0Sub) := StrongDual.toWeakDual FStrong
  have weakDual_sum_apply : ∀ (s : Finset ℕ) (ψ : ℕ → WeakDual ℝ (StrongDual ℝ c0Sub))
      (g : StrongDual ℝ c0Sub), (∑ i ∈ s, ψ i) g = ∑ i ∈ s, ψ i g := by
    intro s ψ g
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      change (ψ i) g + (∑ j ∈ s, ψ j) g = ψ i g + ∑ j ∈ s, ψ j g
      rw [ih]
  have hF_tendsto : Tendsto φ atTop (𝓝 F) := by
    rw [show (𝓝 F) = comap (fun (x : WeakDual ℝ (StrongDual ℝ c0Sub)) (y : StrongDual ℝ c0Sub) =>
      x y) (𝓝 fun y => F y) from nhds_induced _ _, tendsto_comap_iff, tendsto_pi_nhds]
    intro g
    have hsum : Tendsto (fun N => ∑ i ∈ Finset.range (N + 1), g (eSub i)) atTop (𝓝 (F g)) := by
      have hg := (eSub_summable g).hasSum.tendsto_sum_nat
      have hFg : F g = ∑' i, g (eSub i) := rfl
      rw [hFg]
      exact hg.comp (tendsto_add_atTop_nat 1)
    refine hsum.congr fun N => ?_
    dsimp only [Function.comp_def, φ, xSeq]
    rw [map_sum, map_sum, weakDual_sum_apply]
    rfl
  have hF_mem : F ∈ closure (Submodule.span ℝ (Set.range φ) :
      Set (WeakDual ℝ (StrongDual ℝ c0Sub))) := by
    refine mem_closure_of_tendsto hF_tendsto (Eventually.of_forall fun n => ?_)
    exact Submodule.subset_span ⟨n, rfl⟩
  obtain ⟨a, ha_tendsto, _⟩ := hws F hF_mem
  have hcoord : ∀ k : ℕ,
      Tendsto (fun n => (∑ i ∈ Finset.range n, a i • φ i) (coordDual k)) atTop (𝓝 1) := by
    intro k
    have h1 := ((continuous_apply (coordDual k)).comp WeakDual.coeFn_continuous).continuousAt.tendsto.comp
      ha_tendsto
    have hF_coord : F (coordDual k) = 1 := by
      change (∑' i : ℕ, if k = i then (1 : ℝ) else 0) = 1
      rw [tsum_eq_single k]
      · simp
      · intro i hik
        simp [hik.symm]
    dsimp only [Function.comp_def] at h1
    rw [hF_coord] at h1
    exact h1
  have ha_zero : ∀ k : ℕ, a k = 0 := by
    intro k
    have hsub := (hcoord k).sub (hcoord (k + 1))
    have hevent : ∀ᶠ n in atTop,
        (∑ i ∈ Finset.range n, a i • φ i) (coordDual k) -
          (∑ i ∈ Finset.range n, a i • φ i) (coordDual (k + 1)) = a k := by
      refine eventually_atTop.mpr ⟨k + 2, fun n hn => ?_⟩
      rw [weakDual_sum_apply, weakDual_sum_apply]
      have hterm : ∀ m i, (a i • φ i) (coordDual m) = a i * (if m ≤ i then (1 : ℝ) else 0) := by
        intro m i
        change a i * (coordDual m) (xSeq i) = _
        rw [← xSeq_apply i m]
        rfl
      simp_rw [hterm]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
      · rw [if_pos (le_refl k), if_neg (by omega)]
        ring
      · intro i _ hik
        split_ifs with h1 h2
        · ring
        · omega
        · omega
        · ring
    have hlim := hsub.congr' hevent
    simpa [sub_self] using (tendsto_nhds_unique hlim tendsto_const_nhds).symm
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) :=
    (hcoord 0).congr fun n => by simp [ha_zero]; rfl
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hzero
  exact zero_ne_one h01
