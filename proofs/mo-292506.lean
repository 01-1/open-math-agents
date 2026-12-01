import OMAStatements.S_mo_292506

open OMA.S_mo_292506
open scoped BigOperators

private lemma val_nat_nonneg {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) (m : ℕ) :
    (0 : WithTop ℤ) ≤ v (m : K) := by
  induction m with
  | zero => simp [v.map_zero]
  | succ m ih =>
    rw [Nat.cast_succ]
    exact v.map_le_add ih (by simp)

private lemma val_prod_eq_sum {K ι : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (s : Finset ι) (f : ι → K) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.map_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, v.map_mul, ih]

private lemma finite_field_vanishing
    {F K V : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {t : ℕ} (f : Fin t → V →ₗ[F] K) (e : Fin t → ℕ)
    (he : ∑ h : Fin t, e h < (Fintype.card F - 1) * Module.finrank F V) :
    let : Fintype V := @Fintype.ofFinite V (Module.finite_of_finite F)
    ∑ v : V, ∏ h : Fin t, f h v ^ e h = 0 := by
  classical
  let : Fintype V := @Fintype.ofFinite V (Module.finite_of_finite F)
  let d := Module.finrank F V
  let b : Module.Basis (Fin d) F V := Module.finBasis F V
  dsimp only
  rw [← Fintype.sum_equiv b.equivFun.symm.toEquiv
    (fun c : Fin d → F => ∏ h : Fin t, f h (b.equivFun.symm c) ^ e h)
    (fun v : V => ∏ h : Fin t, f h v ^ e h)
    (fun _ => rfl)]
  let M := Σ h : Fin t, Fin (e h)
  have hprod : ∀ (v : V), (∏ h : Fin t, f h v ^ e h) = ∏ m : M, f m.1 v := fun v => by
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun h _ => ?_
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hprod]
  have hlin : ∀ (c : Fin d → F) (m : M),
      f m.1 (b.equivFun.symm c) = ∑ j : Fin d, algebraMap F K (c j) * f m.1 (b j) := fun c m => by
    rw [b.equivFun_symm_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Algebra.smul_def]
  simp_rw [hlin, Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun g _ => ?_
  have hterm : ∀ c : Fin d → F,
      (∏ m : M, algebraMap F K (c (g m)) * f m.1 (b (g m))) =
        (∏ m : M, f m.1 (b (g m))) * algebraMap F K (∏ m : M, c (g m)) := fun c => by
    rw [Finset.prod_mul_distrib, mul_comm, map_prod]
  simp_rw [hterm, ← Finset.mul_sum, ← map_sum]
  suffices hzero : ∑ c : Fin d → F, ∏ m : M, c (g m) = 0 by
    rw [hzero, map_zero, mul_zero]
  let a : Fin d → ℕ := fun j => (Finset.univ.filter (fun m : M => g m = j)).card
  have hfiber : ∀ c : Fin d → F, (∏ m : M, c (g m)) = ∏ j : Fin d, c j ^ a j := fun c => by
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := g)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2]
  simp_rw [hfiber]
  rw [← Fintype.prod_sum (fun (j : Fin d) (x : F) => x ^ a j)]
  have hsum_a : ∑ j : Fin d, a j = ∑ h : Fin t, e h := by
    have hc : ∑ j : Fin d, a j = (Finset.univ : Finset M).card := by
      simpa [a] using (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
        (f := g) (fun _ _ => Finset.mem_univ _)).symm
    rw [hc, Finset.card_univ, Fintype.card_sigma]
    simp [Fintype.card_fin]
  have hex : ∃ j₀ : Fin d, a j₀ < Fintype.card F - 1 := by
    by_contra hall
    push Not at hall
    have hge : (Fintype.card F - 1) * d ≤ ∑ j : Fin d, a j := by
      calc (Fintype.card F - 1) * d
          = ∑ _j : Fin d, (Fintype.card F - 1) := by simp [mul_comm]
        _ ≤ ∑ j : Fin d, a j := Finset.sum_le_sum fun j _ => hall j
    dsimp only [d] at hge
    rw [hsum_a] at hge
    omega
  obtain ⟨j₀, hj₀⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ j₀) (FiniteField.sum_pow_lt_card_sub_one F (a j₀) hj₀)

private lemma one_le_of_pos_withTop {z : WithTop ℤ} (hz : (0 : WithTop ℤ) < z) :
    (1 : WithTop ℤ) ≤ z := by
  cases z with
  | top => exact le_top
  | coe a =>
    norm_cast at hz ⊢

private lemma partial_bound
    {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (v : AddValuation K (WithTop ℤ)) (hv_surj : Function.Surjective v) :
    ∀ (n : ℕ) (W : Type*) [AddCommGroup W] [Module F W] [Module.Finite F W]
      {t : ℕ} (L : Fin t → W →ₗ[F] K),
      (∀ (w : W) (h : Fin t), 0 < v (L h w)) →
      ∀ i : Fin t → ℕ,
      let : Fintype W := @Fintype.ofFinite W (Module.finite_of_finite F)
      ((((Fintype.card F - 1) *
        ∑ j ∈ Finset.range n, Module.finrank F (level v L (j + 1)) : ℕ) : ℤ) : WithTop ℤ) ≤
        v (∑ w : W, ∏ h : Fin t, L h w ^ i h) := by
  classical
  intro n
  induction n with
  | zero =>
    intro W _ _ _ t L hpos i
    let : Fintype W := @Fintype.ofFinite W (Module.finite_of_finite F)
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero]
    refine v.map_le_sum fun w _ => ?_
    rw [val_prod_eq_sum]
    refine Finset.sum_nonneg fun h _ => ?_
    rw [v.map_pow]
    exact nsmul_nonneg (hpos w h).le _
  | succ n ih =>
    intro W _ _ _ t L hpos i
    let : Fintype W := @Fintype.ofFinite W (Module.finite_of_finite F)
    let U : Submodule F W := level v L 2
    obtain ⟨C, hCU⟩ := Submodule.exists_isCompl U
    let : Fintype C := @Fintype.ofFinite C (Module.finite_of_finite F)
    let : Fintype U := @Fintype.ofFinite U (Module.finite_of_finite F)
    let eCU := Submodule.prodEquivOfIsCompl C U hCU.symm
    have hsplit : (∑ w : W, ∏ h : Fin t, L h w ^ i h) =
        ∑ p : C × U, ∏ h : Fin t, (L h (p.1 : W) + L h (p.2 : W)) ^ i h := by
      rw [← Fintype.sum_equiv eCU.toEquiv
        (fun p : C × U => ∏ h : Fin t, (L h (p.1 : W) + L h (p.2 : W)) ^ i h)
        (fun w : W => ∏ h : Fin t, L h w ^ i h)]
      intro p
      simp [eCU, Submodule.coe_prodEquivOfIsCompl', map_add]
    dsimp only
    rw [hsplit]
    have hbinom : ∀ p : C × U,
        (∏ h : Fin t, (L h (p.1 : W) + L h (p.2 : W)) ^ i h) =
          ∑ k ∈ Fintype.piFinset (fun h => Finset.range (i h + 1)),
            (∏ h : Fin t, ((i h).choose (k h) : K)) *
              (∏ h : Fin t, L h (p.1 : W) ^ (i h - k h)) *
              (∏ h : Fin t, L h (p.2 : W) ^ k h) := fun p => by
      have hpow : ∀ h : Fin t, (L h (p.1 : W) + L h (p.2 : W)) ^ i h =
          ∑ m ∈ Finset.range (i h + 1),
            ((i h).choose m : K) * (L h (p.1 : W) ^ (i h - m) * L h (p.2 : W) ^ m) := fun h => by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      simp_rw [hpow, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Finset.prod_mul_distrib]
      ring
    simp_rw [hbinom, Finset.sum_comm (s := Finset.univ)
      (t := Fintype.piFinset (fun h => Finset.range (i h + 1)))]
    refine v.map_le_sum fun k _ => ?_
    have hfactor : (∑ p : C × U,
        (∏ h : Fin t, ((i h).choose (k h) : K)) *
          (∏ h : Fin t, L h (p.1 : W) ^ (i h - k h)) *
          (∏ h : Fin t, L h (p.2 : W) ^ k h)) =
        (∏ h : Fin t, ((i h).choose (k h) : K)) *
          (∑ c : C, ∏ h : Fin t, L h (c : W) ^ (i h - k h)) *
          (∑ u : U, ∏ h : Fin t, L h (u : W) ^ k h) := by
      rw [Fintype.sum_prod_type]
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfactor, v.map_mul, v.map_mul]
    let dC := Module.finrank F C
    let dU := Module.finrank F U
    let q1 := Fintype.card F - 1
    have hL1 : level v L 1 = ⊤ := by
      rw [eq_top_iff]
      intro w _ h
      exact one_le_of_pos_withTop (hpos w h)
    have hrank_add : dC + dU = Module.finrank F (level v L 1) := by
      rw [hL1, finrank_top]
      exact Submodule.finrank_add_eq_of_isCompl hCU.symm
    by_cases hC_lt : ∑ h : Fin t, (i h - k h) < q1 * dC
    · have hA0 : (∑ c : C, ∏ h : Fin t, (L h).comp C.subtype c ^ (i h - k h)) = 0 :=
        finite_field_vanishing (fun h => (L h).comp C.subtype) (fun h => i h - k h) hC_lt
      have hA0' : (∑ c : C, ∏ h : Fin t, L h (c : W) ^ (i h - k h)) = 0 := hA0
      simp [hA0', v.map_zero]
    · push Not at hC_lt
      have hA_val : (((q1 * dC : ℕ) : ℤ) : WithTop ℤ) ≤
          v (∑ c : C, ∏ h : Fin t, L h (c : W) ^ (i h - k h)) := by
        refine v.map_le_sum fun c _ => ?_
        rw [val_prod_eq_sum]
        have hsum_le : (((∑ h : Fin t, (i h - k h) : ℕ) : ℤ) : WithTop ℤ) ≤
            ∑ h : Fin t, v (L h (c : W) ^ (i h - k h)) := by
          push_cast
          refine Finset.sum_le_sum fun h _ => ?_
          rw [v.map_pow]
          have h1 : (1 : WithTop ℤ) ≤ v (L h (c : W)) := one_le_of_pos_withTop (hpos c h)
          have hns : (i h - k h) • (1 : WithTop ℤ) ≤ (i h - k h) • v (L h (c : W)) :=
            nsmul_le_nsmul_right h1 (i h - k h)
          refine le_trans ?_ hns
          have hnsmul : ∀ m : ℕ, (((m : ℕ) : ℤ) : WithTop ℤ) ≤ m • (1 : WithTop ℤ) := fun m => by
            induction m with
            | zero => simp
            | succ m hm =>
              rw [succ_nsmul]
              have hsucc : ((((m + 1 : ℕ) : ℤ) : WithTop ℤ)) = (((m : ℕ) : ℤ) : WithTop ℤ) + 1 := by
                push_cast
                rfl
              rw [hsucc]
              exact add_le_add hm le_rfl
          exact hnsmul (i h - k h)
        exact le_trans (by exact_mod_cast hC_lt) hsum_le
      obtain ⟨π, hπ⟩ := hv_surj (1 : ℤ)
      have hπ_ne : π ≠ 0 := by
        intro h0
        rw [h0, v.map_zero] at hπ
        exact WithTop.top_ne_coe hπ
      let L' : Fin t → U →ₗ[F] K := fun h => (π⁻¹ • LinearMap.id) ∘ₗ (L h).comp U.subtype
      have hL'_pos : ∀ (u : U) (h : Fin t), 0 < v (L' h u) := fun u h => by
        change (0 : WithTop ℤ) < v (π⁻¹ * L h (u : W))
        rw [v.map_mul, v.map_inv, hπ]
        have hu2 : (((2 : ℕ) : ℤ) : WithTop ℤ) ≤ v (L h (u : W)) := u.2 h
        cases hv : v (L h (u : W)) with
        | top => simp
        | coe z =>
          rw [hv] at hu2
          norm_cast at hu2 ⊢
          omega
      have hB_eq : (∑ u : U, ∏ h : Fin t, L h (u : W) ^ k h) =
          π ^ (∑ h : Fin t, k h) * (∑ u : U, ∏ h : Fin t, L' h u ^ k h) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hLu : ∀ h : Fin t, L h (u : W) = π * L' h u := fun h => by
          change L h (u : W) = π * (π⁻¹ * L h (u : W))
          rw [← mul_assoc, mul_inv_cancel₀ hπ_ne, one_mul]
        simp_rw [hLu, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      by_cases hU_lt : ∑ h : Fin t, k h < q1 * dU
      · have hB0 : (∑ u : U, ∏ h : Fin t, L' h u ^ k h) = 0 :=
          finite_field_vanishing L' k hU_lt
        rw [hB_eq, hB0, mul_zero, v.map_zero]
        simp
      · push Not at hU_lt
        have hB_ih := ih U L' hL'_pos k
        have hlevel_eq : ∀ j : ℕ,
            Module.finrank F (level v L' (j + 1)) = Module.finrank F (level v L (j + 2)) := by
          intro j
          have hmap : Submodule.map U.subtype (level v L' (j + 1)) = level v L (j + 2) := by
            ext w
            simp only [Submodule.mem_map, Submodule.coe_subtype]
            constructor
            · rintro ⟨⟨u, hu⟩, hmem, rfl⟩ h
              have h1 := hmem h
              change (((j + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ v (π⁻¹ * L h u) at h1
              rw [v.map_mul, v.map_inv, hπ] at h1
              cases hv : v (L h u) with
              | top => exact le_top
              | coe z =>
                rw [hv] at h1
                norm_cast at h1 ⊢
                omega
            · intro hw
              have hw2 : w ∈ U := fun h => by
                have := hw h
                cases hv : v (L h w) with
                | top => exact le_top
                | coe z =>
                  rw [hv] at this
                  norm_cast at this ⊢
                  omega
              refine ⟨⟨w, hw2⟩, fun h => ?_, rfl⟩
              change (((j + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ v (π⁻¹ * L h w)
              rw [v.map_mul, v.map_inv, hπ]
              have hwj := hw h
              cases hv : v (L h w) with
              | top => simp
              | coe z =>
                rw [hv] at hwj
                norm_cast at hwj ⊢
                omega
          rw [← hmap]
          exact (Submodule.equivMapOfInjective U.subtype Subtype.val_injective (level v L' (j + 1))).finrank_eq
        simp_rw [hlevel_eq] at hB_ih
        have hpi_pow : ∀ m : ℕ, v (π ^ m) = ((m : ℤ) : WithTop ℤ) := fun m => by
          induction m with
          | zero => simp [v.map_one]
          | succ m hm =>
            rw [pow_succ, v.map_mul, hm, hπ]
            norm_cast
        have hpi_val : (((q1 * dU : ℕ) : ℤ) : WithTop ℤ) ≤ v (π ^ (∑ h : Fin t, k h)) := by
          rw [hpi_pow]
          exact_mod_cast hU_lt
        have hB_val : ((((q1 * dU + q1 * ∑ j ∈ Finset.range n, Module.finrank F (level v L (j + 2)) : ℕ) : ℤ)) :
            WithTop ℤ) ≤ v (∑ u : U, ∏ h : Fin t, L h (u : W) ^ k h) := by
          rw [hB_eq, v.map_mul, Nat.cast_add, WithTop.coe_add]
          exact add_le_add hpi_val hB_ih
        have hcoeff_val : (0 : WithTop ℤ) ≤ v (∏ h : Fin t, ((i h).choose (k h) : K)) := by
          rw [val_prod_eq_sum]
          exact Finset.sum_nonneg fun h _ => val_nat_nonneg v _
        have hsum_target :
            q1 * ∑ j ∈ Finset.range (n + 1), Module.finrank F (level v L (j + 1)) =
              q1 * dC + (q1 * dU + q1 * ∑ j ∈ Finset.range n, Module.finrank F (level v L (j + 2))) := by
          rw [Finset.sum_range_succ', zero_add, ← hrank_add]
          ring
        rw [hsum_target, Nat.cast_add, Nat.cast_add, WithTop.coe_add, WithTop.coe_add]
        have h0 : (0 : WithTop ℤ) + (((q1 * dC : ℕ) : ℤ) : WithTop ℤ) +
            ((((q1 * dU : ℕ) : ℤ) : WithTop ℤ) +
              (((q1 * ∑ j ∈ Finset.range n, Module.finrank F (level v L (j + 2)) : ℕ) : ℤ) : WithTop ℤ)) =
            (((q1 * dC : ℕ) : ℤ) : WithTop ℤ) +
              ((((q1 * dU : ℕ) : ℤ) : WithTop ℤ) +
                (((q1 * ∑ j ∈ Finset.range n, Module.finrank F (level v L (j + 2)) : ℕ) : ℤ) : WithTop ℤ)) := by
          simp
        rw [← h0]
        exact add_le_add (add_le_add hcoeff_val hA_val) hB_val

theorem OMA.solution : type_of% @OMA.S_mo_292506.main := by
  intro F J K _ _ _ _ _ _ W _ t L v hv_surj hpos i
  let : Fintype W := @Fintype.ofFinite W (Module.finite_of_finite F)
  unfold weightedDimension
  refine ciSup_le fun n => ?_
  exact partial_bound v hv_surj n W (fun h => (L h).comp W.subtype) hpos i
