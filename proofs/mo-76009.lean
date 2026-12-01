import OMAStatements.S_mo_76009

open OMA.S_mo_76009

private noncomputable def eB_ℂ : StrongDual ℂ ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun f := f 1
  invFun c := ContinuousLinearMap.toSpanSingleton ℂ c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext
    simp
  right_inv c := by simp
  norm_map' f := by
    change ‖f 1‖ = ‖f‖
    refine le_antisymm ?_ ?_
    · simpa using f.le_opNorm 1
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
      have hz : f z = z * f 1 := by
        simpa [smul_eq_mul] using f.map_smul z 1
      rw [hz, norm_mul, mul_comm]

private noncomputable abbrev l1 := lp (fun _ : ℕ => ℂ) 1
private noncomputable abbrev lInf := lp (fun _ : ℕ => ℂ) ⊤

private lemma l1_summable_norm (x : l1) : Summable (fun n : ℕ => ‖x n‖) := by
  have hx := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)] at hx
  simpa using hx

private lemma l1_norm_eq_tsum (x : l1) : ‖x‖ = ∑' n : ℕ, ‖x n‖ := by
  have h := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal) x
  simpa using h

private lemma pairing_summable_norm (g : lInf) (x : l1) : Summable (fun n : ℕ => ‖x n * g n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((l1_summable_norm x).mul_left ‖g‖)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) g n) (norm_nonneg _)).trans_eq
    (mul_comm _ _)

private lemma pairing_summable (g : lInf) (x : l1) : Summable (fun n : ℕ => x n * g n) :=
  (pairing_summable_norm g x).of_norm

private noncomputable def pairingCLM (g : lInf) : StrongDual ℂ l1 :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' n : ℕ, x n * g n
      map_add' := fun x y => by
        simp only [lp.coeFn_add, Pi.add_apply, add_mul]
        exact (pairing_summable g x).tsum_add (pairing_summable g y)
      map_smul' := fun c x => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact tsum_mul_left }
    ‖g‖
    fun x => by
      calc
        ‖∑' n : ℕ, x n * g n‖ ≤ ∑' n : ℕ, ‖x n * g n‖ :=
          norm_tsum_le_tsum_norm (pairing_summable_norm g x)
        _ ≤ ∑' n : ℕ, ‖g‖ * ‖x n‖ := by
          refine Summable.tsum_le_tsum (fun n => ?_) (pairing_summable_norm g x)
            ((l1_summable_norm x).mul_left ‖g‖)
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) g n)
            (norm_nonneg _)).trans_eq (mul_comm _ _)
        _ = ‖g‖ * ∑' n : ℕ, ‖x n‖ := tsum_mul_left
        _ = ‖g‖ * ‖x‖ := by rw [l1_norm_eq_tsum]

private noncomputable def eA_lInf : StrongDual ℂ l1 ≃ₗᵢ[ℂ] lInf where
  toFun f :=
    ⟨fun n => f (lp.single 1 n 1), by
      refine memℓp_infty ⟨‖f‖, Set.forall_mem_range.2 fun n => ?_⟩
      calc
        ‖f (lp.single 1 n 1)‖ ≤ ‖f‖ * ‖lp.single (E := fun _ : ℕ => ℂ) 1 n 1‖ := f.le_opNorm _
        _ = ‖f‖ := by rw [lp.norm_single (by norm_num), norm_one, mul_one]⟩
  invFun := pairingCLM
  map_add' _ _ := by ext n; rfl
  map_smul' _ _ := by ext n; rfl
  left_inv f := by
    ext x
    change (∑' n : ℕ, x n * f (lp.single 1 n 1)) = f x
    have hs : HasSum (fun n : ℕ => x n • lp.single (E := fun _ : ℕ => ℂ) 1 n 1) x := by
      have h := lp.hasSum_single (E := fun _ : ℕ => ℂ) (p := 1) (by norm_num) x
      refine h.congr_fun fun n => ?_
      ext m
      by_cases hm : m = n
      · subst hm; simp [lp.single_apply]
      · simp [lp.single_apply, hm]
    have hf := hs.map f f.continuous
    simpa [smul_eq_mul] using hf.tsum_eq
  right_inv g := by
    ext n
    change (∑' m : ℕ, (lp.single (E := fun _ : ℕ => ℂ) 1 n 1) m * g m) = g n
    rw [tsum_eq_single n]
    · simp [lp.single_apply]
    · intro m hm
      simp [lp.single_apply, hm]
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · refine lp.norm_le_of_forall_le (norm_nonneg _) fun n => ?_
      change ‖f (lp.single 1 n 1)‖ ≤ ‖f‖
      calc
        ‖f (lp.single 1 n 1)‖ ≤ ‖f‖ * ‖lp.single (E := fun _ : ℕ => ℂ) 1 n 1‖ := f.le_opNorm _
        _ = ‖f‖ := by rw [lp.norm_single (by norm_num), norm_one, mul_one]
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
      let g : lInf := ⟨fun n => f (lp.single 1 n 1), by
        refine memℓp_infty ⟨‖f‖, Set.forall_mem_range.2 fun n => ?_⟩
        calc
          ‖f (lp.single 1 n 1)‖ ≤ ‖f‖ * ‖lp.single (E := fun _ : ℕ => ℂ) 1 n 1‖ :=
            f.le_opNorm _
          _ = ‖f‖ := by rw [lp.norm_single (by norm_num), norm_one, mul_one]⟩
      have hleft : f = pairingCLM g := by
        ext y
        change f y = ∑' n : ℕ, y n * f (lp.single 1 n 1)
        have hs : HasSum (fun n : ℕ => y n • lp.single (E := fun _ : ℕ => ℂ) 1 n 1) y := by
          have h := lp.hasSum_single (E := fun _ : ℕ => ℂ) (p := 1) (by norm_num) y
          refine h.congr_fun fun n => ?_
          ext m
          by_cases hm : m = n
          · subst hm; simp [lp.single_apply]
          · simp [lp.single_apply, hm]
        simpa [smul_eq_mul] using (hs.map f f.continuous).tsum_eq.symm
      have hnorm : ‖pairingCLM g‖ ≤ ‖g‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
      calc
        ‖f x‖ = ‖pairingCLM g x‖ := by rw [hleft]
        _ ≤ ‖pairingCLM g‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
        _ ≤ ‖g‖ * ‖x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

private lemma exists_ulim (g : lInf) :
    ∃ z : ℂ, Filter.Tendsto (fun n => g n) (Filter.hyperfilter ℕ) (nhds z) := by
  let s : Set ℂ := Metric.closedBall 0 ‖g‖
  have hs : IsCompact s := isCompact_closedBall 0 ‖g‖
  have hle : ↑((Filter.hyperfilter ℕ).map (fun n => g n)) ≤ Filter.principal s := by
    rw [Filter.le_principal_iff]
    change ∀ᶠ n in Filter.hyperfilter ℕ, g n ∈ s
    refine Filter.Eventually.of_forall fun n => ?_
    simpa [s, Metric.mem_closedBall, dist_zero_right] using lp.norm_apply_le_norm (by simp) g n
  obtain ⟨z, _, hz⟩ := hs.ultrafilter_le_nhds _ hle
  exact ⟨z, hz⟩

private noncomputable def ulim (g : lInf) : ℂ :=
  (exists_ulim g).choose

private lemma tendsto_ulim (g : lInf) :
    Filter.Tendsto (fun n => g n) (Filter.hyperfilter ℕ) (nhds (ulim g)) :=
  (exists_ulim g).choose_spec

private noncomputable def phi : lInf →⋆ₐ[ℂ] ℂ where
  toFun := ulim
  map_one' := by
    refine tendsto_nhds_unique (tendsto_ulim 1) ?_
    have h1 : (fun n : ℕ => (1 : lInf) n) = fun _ => (1 : ℂ) := by
      ext n; simp
    rw [h1]
    exact tendsto_const_nhds
  map_mul' f g := by
    refine tendsto_nhds_unique (tendsto_ulim (f * g)) ?_
    have hm : (fun n : ℕ => (f * g) n) = fun n => f n * g n := by
      ext n; simp
    rw [hm]
    exact (tendsto_ulim f).mul (tendsto_ulim g)
  map_zero' := by
    refine tendsto_nhds_unique (tendsto_ulim 0) ?_
    have h0 : (fun n : ℕ => (0 : lInf) n) = fun _ => (0 : ℂ) := by
      ext n; simp
    rw [h0]
    exact tendsto_const_nhds
  map_add' f g := by
    refine tendsto_nhds_unique (tendsto_ulim (f + g)) ?_
    have ha : (fun n : ℕ => (f + g) n) = fun n => f n + g n := by
      ext n; simp
    rw [ha]
    exact (tendsto_ulim f).add (tendsto_ulim g)
  commutes' c := by
    refine tendsto_nhds_unique (tendsto_ulim (algebraMap ℂ lInf c)) ?_
    have hc : (fun n : ℕ => (algebraMap ℂ lInf c) n) = fun _ => c := by
      ext n
      rw [Algebra.algebraMap_eq_smul_one]
      simp
    rw [hc]
    exact tendsto_const_nhds
  map_star' f := by
    refine tendsto_nhds_unique (tendsto_ulim (star f)) ?_
    have hs : (fun n : ℕ => (star f) n) = fun n => star (f n) := by
      ext n; simp
    rw [hs]
    exact (tendsto_ulim f).star

theorem OMA.solution : type_of% @OMA.S_mo_76009.main := by
  intro h
  have hw := h lInf ℂ l1 ℂ eA_lInf eB_ℂ phi
  have hcont : Continuous fun x : WeakDual ℂ l1 => phi (eA_lInf (WeakDual.toStrongDual x)) := by
    have hev : Continuous fun w : WeakDual ℂ ℂ => w (1 : ℂ) := WeakDual.eval_continuous (1 : ℂ)
    have hcomp := hev.comp hw
    refine hcomp.congr fun x => ?_
    change (eB_ℂ.symm (phi (eA_lInf (WeakDual.toStrongDual x)))) 1 =
      phi (eA_lInf (WeakDual.toStrongDual x))
    exact eB_ℂ.apply_symm_apply (phi (eA_lInf (WeakDual.toStrongDual x)))
  let tail : ℕ → lInf := fun n =>
    ⟨fun k => if n ≤ k then (1 : ℂ) else 0, by
      refine memℓp_infty ⟨1, Set.forall_mem_range.2 fun k => ?_⟩
      split_ifs <;> simp⟩
  let seq : ℕ → WeakDual ℂ l1 := fun n =>
    StrongDual.toWeakDual (eA_lInf.symm (tail n))
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds (0 : WeakDual ℂ l1)) := by
    have hinj : Function.Injective ⇑(topDualPairing ℂ l1) := fun f g hfg => by
      ext v
      exact LinearMap.congr_fun hfg v
    refine (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℂ l1) hinj).2 fun v => ?_
    change Filter.Tendsto (fun n => seq n v) Filter.atTop (nhds 0)
    have hsum : Summable (fun k : ℕ => ‖v k‖) := l1_summable_norm v
    have htail_zero : Filter.Tendsto (fun n : ℕ => ∑' k : ℕ, (if n ≤ k then ‖v k‖ else 0))
        Filter.atTop (nhds 0) := by
      have ht : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, ‖v k‖)
          Filter.atTop (nhds (∑' k : ℕ, ‖v k‖)) := hsum.hasSum.tendsto_sum_nat
      have hsub := tendsto_const_nhds (x := ∑' k : ℕ, ‖v k‖) |>.sub ht
      rw [sub_self] at hsub
      refine hsub.congr fun n => ?_
      have h1 := hsum.sum_add_tsum_compl (s := Finset.range n)
      have h2 : (∑' k : ↥(Finset.range n : Set ℕ)ᶜ, ‖v k‖) =
          ∑' k : ℕ, (if n ≤ k then ‖v k‖ else 0) := by
        rw [tsum_subtype (Finset.range n : Set ℕ)ᶜ fun k => ‖v k‖]
        congr 1
        ext k
        simp [Set.indicator_apply]
      linarith
    refine squeeze_zero_norm (fun n => ?_) htail_zero
    change ‖(eA_lInf.symm (tail n)) v‖ ≤ ∑' k : ℕ, (if n ≤ k then ‖v k‖ else 0)
    change ‖∑' k : ℕ, v k * (if n ≤ k then (1 : ℂ) else 0)‖ ≤ _
    have hsv : Summable (fun k : ℕ => ‖v k * (if n ≤ k then (1 : ℂ) else 0)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum
      split_ifs <;> simp
    calc
      ‖∑' k : ℕ, v k * (if n ≤ k then (1 : ℂ) else 0)‖
          ≤ ∑' k : ℕ, ‖v k * (if n ≤ k then (1 : ℂ) else 0)‖ := norm_tsum_le_tsum_norm hsv
      _ = ∑' k : ℕ, (if n ≤ k then ‖v k‖ else 0) := by
        congr 1
        ext k
        split_ifs <;> simp
  have hphi_zero : phi (eA_lInf (WeakDual.toStrongDual (0 : WeakDual ℂ l1))) = 0 := by
    simp
  have hphi_tendsto : Filter.Tendsto (fun n => phi (eA_lInf (WeakDual.toStrongDual (seq n))))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, hphi_zero] using (hcont.tendsto 0).comp hseq_tendsto
  have hphi_one : ∀ n : ℕ, phi (eA_lInf (WeakDual.toStrongDual (seq n))) = 1 := by
    intro n
    have hseq_eq : eA_lInf (WeakDual.toStrongDual (seq n)) = tail n := by
      simp [seq]
    rw [hseq_eq]
    refine tendsto_nhds_unique (tendsto_ulim (tail n)) ?_
    refine tendsto_const_nhds.congr' ?_
    have hev : ∀ᶠ k in Filter.hyperfilter ℕ, n ≤ k := by
      exact Filter.hyperfilter_le_cofinite (Nat.cofinite_eq_atTop.symm ▸ Filter.eventually_ge_atTop n)
    filter_upwards [hev] with k hk
    change (1 : ℂ) = if n ≤ k then 1 else 0
    rw [if_pos hk]
  simp_rw [hphi_one] at hphi_tendsto
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hphi_tendsto)
