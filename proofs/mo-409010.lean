import OMAStatements.S_mo_409010

/-!
# Proof of mo-409010

Approximation of a linear functional continuous on a balanced convex compact set `T`
and bounded by `1` on a barrel `B` by continuous linear functionals in `B°`, using
Hahn-Banach separation in `C(T, ℂ)` and in `WeakDual ℂ C(T, ℂ)`.
-/

open Filter Topology
open scoped Pointwise

namespace OMA.P_mo_409010

private lemma norm_le_of_re_unit_mul_le {v : ℂ} {u : ℝ}
    (h : ∀ ζ : ℂ, ‖ζ‖ = 1 → (ζ * v).re ≤ u) : ‖v‖ ≤ u := by
  by_cases hv : v = 0
  · simpa [hv] using h 1 norm_one
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let ζ : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) * starRingEnd ℂ v
    have hζ : ‖ζ‖ = 1 := by
      simp [ζ, inv_mul_cancel₀ hnv.ne']
    have hmul : ζ * v = (‖v‖ : ℂ) := by
      have hsq : starRingEnd ℂ v * v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc
        ζ * v = ((‖v‖⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ v * v) := by simp [ζ, mul_assoc]
        _ = ((‖v‖⁻¹ : ℝ) : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
        _ = ((‖v‖⁻¹ * ‖v‖ ^ 2 : ℝ) : ℂ) := by norm_cast
        _ = (‖v‖ : ℂ) := by
          congr 1
          field_simp [hnv.ne']
    simpa [hmul] using h ζ hζ

theorem main_proof : ∀ (X : Type) [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
      [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X]
      (T B : Set X) (f : X →ₗ[ℂ] ℂ),
      Balanced ℂ T → Convex ℝ T → IsCompact T →
      IsClosed B → Convex ℝ B → Balanced ℂ B → Absorbent ℂ B →
      ContinuousOn f T →
      (∀ x ∈ B, ‖f x‖ ≤ 1) →
      ∀ ε : ℝ, 0 < ε →
        ∃ g : X →L[ℂ] ℂ, (∀ x ∈ B, ‖g x‖ ≤ 1) ∧ ∀ x ∈ T, ‖f x - g x‖ < ε := by
  intro X _ _ _ _ _ _ T B f hTb hTx hTc hBc hBx hBb hBa hfc hfB ε hε
  classical
  by_cases hTne : T.Nonempty
  swap
  · refine ⟨0, fun x _ => by simp, fun x hx => False.elim (hTne ⟨x, hx⟩)⟩
  have h0T : (0 : X) ∈ T := by
    rcases hTne with ⟨x₀, hx₀⟩
    simpa using hTb 0 (by simp) (Set.smul_mem_smul_set hx₀)
  have h0B : (0 : X) ∈ B := hBa.zero_mem
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  have : Nonempty T := hTne.to_subtype
  let res : (X →L[ℂ] ℂ) → C(T, ℂ) := fun φ =>
    ⟨fun x => φ x, φ.continuous.comp continuous_subtype_val⟩
  let fT : C(T, ℂ) := ⟨fun x => f x, hfc.comp_continuous continuous_subtype_val (fun x => x.2)⟩
  let P : Set (X →L[ℂ] ℂ) := {φ | ∀ x ∈ B, ‖φ x‖ ≤ 1}
  let K0 : Set C(T, ℂ) := res '' P
  let K : Set C(T, ℂ) := closure K0
  have h0P : (0 : X →L[ℂ] ℂ) ∈ P := fun x _ => by simp
  have hK0_convex : Convex ℝ K0 := by
    rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ a b ha hb hab
    refine ⟨a • φ + b • ψ, ?_, ?_⟩
    · intro x hx
      calc
        ‖(a • φ + b • ψ) x‖ = ‖(a : ℂ) * φ x + (b : ℂ) * ψ x‖ := rfl
        _ ≤ ‖(a : ℂ) * φ x‖ + ‖(b : ℂ) * ψ x‖ := norm_add_le _ _
        _ = a * ‖φ x‖ + b * ‖ψ x‖ := by
          simp [abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by
          gcongr
          · exact hφ x hx
          · exact hψ x hx
        _ = 1 := by linarith
    · ext x
      rfl
  have hK_convex : Convex ℝ K := hK0_convex.closure
  have hK_closed : IsClosed K := isClosed_closure
  by_cases hfK : fT ∈ K
  · rcases Metric.mem_closure_iff.mp hfK ε hε with ⟨h, ⟨g, hgP, rfl⟩, hdist⟩
    refine ⟨g, hgP, fun x hx => ?_⟩
    have hpt : ‖fT ⟨x, hx⟩ - res g ⟨x, hx⟩‖ ≤ ‖fT - res g‖ :=
      ContinuousMap.norm_coe_le_norm (fT - res g) ⟨x, hx⟩
    have hdist' : ‖fT - res g‖ < ε := by
      simpa [dist_eq_norm] using hdist
    exact lt_of_le_of_lt hpt hdist'
  · rcases RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hK_convex hK_closed hfK with
      ⟨Λ₀, u, hu_lt, huf⟩
    have hu_pos : 0 < u := by
      have h0K : (0 : C(T, ℂ)) ∈ K := subset_closure ⟨0, h0P, by ext; rfl⟩
      simpa using hu_lt 0 h0K
    let Λ : StrongDual ℂ C(T, ℂ) := ((u⁻¹ : ℝ) : ℂ) • Λ₀
    have hΛ_bound : ∀ φ ∈ P, ‖Λ (res φ)‖ ≤ 1 := by
      intro φ hφ
      have hΛ₀_bound : ‖Λ₀ (res φ)‖ ≤ u := by
        apply norm_le_of_re_unit_mul_le
        intro ζ hζ
        have hζP : ζ • φ ∈ P := by
          intro x hx
          calc
            ‖(ζ • φ) x‖ = ‖ζ‖ * ‖φ x‖ := by simp
            _ = ‖φ x‖ := by rw [hζ, one_mul]
            _ ≤ 1 := hφ x hx
        have hres_smul : ζ • res φ = res (ζ • φ) := by ext; rfl
        have hmem : ζ • res φ ∈ K := subset_closure ⟨ζ • φ, hζP, hres_smul.symm⟩
        have hre : (Λ₀ (ζ • res φ)).re < u := hu_lt _ hmem
        rw [map_smul, smul_eq_mul] at hre
        exact hre.le
      calc
        ‖Λ (res φ)‖ = u⁻¹ * ‖Λ₀ (res φ)‖ := by
          simp [Λ, hu_pos.le]
        _ ≤ u⁻¹ * u := mul_le_mul_of_nonneg_left hΛ₀_bound (inv_pos.mpr hu_pos).le
        _ = 1 := inv_mul_cancel₀ hu_pos.ne'
    have hΛ_fT : 1 < (Λ fT).re := by
      have hre : (Λ fT).re = u⁻¹ * (Λ₀ fT).re := by
        change (((u⁻¹ : ℝ) : ℂ) * Λ₀ fT).re = u⁻¹ * (Λ₀ fT).re
        simp
      rw [hre]
      calc
        1 = u⁻¹ * u := (inv_mul_cancel₀ hu_pos.ne').symm
        _ < u⁻¹ * (Λ₀ fT).re := mul_lt_mul_of_pos_left huf (inv_pos.mpr hu_pos)
    let R : ℝ := ‖Λ‖
    have hR_pos : 0 < R := by
      by_contra hle
      have hR0 : ‖Λ‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg Λ)
      have h1 : ‖Λ fT‖ ≤ 0 := by simpa [hR0] using Λ.le_opNorm fT
      have h2 := Complex.re_le_norm (Λ fT)
      linarith
    have : ContinuousConstSMul ℝ (WeakBilin (topDualPairing ℂ C(T, ℂ))) :=
      ⟨fun r => continuous_const_smul (r : ℂ)⟩
    let Λw : WeakBilin (topDualPairing ℂ C(T, ℂ)) := StrongDual.toWeakDual Λ
    let δ (x : T) : WeakBilin (topDualPairing ℂ C(T, ℂ)) := StrongDual.toWeakDual
      (LinearMap.mkContinuous
        { toFun := fun h : C(T, ℂ) => h x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1
        (fun h => by simpa using ContinuousMap.norm_coe_le_norm h x))
    let S : Set (WeakBilin (topDualPairing ℂ C(T, ℂ))) :=
      {μ | ∃ (s : Finset T) (c : T → ℂ), (∑ x ∈ s, ‖c x‖ ≤ R) ∧ μ = ∑ x ∈ s, c x • δ x}
    have h0S : (0 : WeakBilin (topDualPairing ℂ C(T, ℂ))) ∈ S :=
      ⟨∅, 0, by simp [hR_pos.le], by simp⟩
    have hS_convex : Convex ℝ S := by
      rintro _ ⟨s₁, c₁, hc₁, rfl⟩ _ ⟨s₂, c₂, hc₂, rfl⟩ a b ha hb hab
      refine ⟨s₁ ∪ s₂, fun x =>
        (if x ∈ s₁ then (a : ℂ) * c₁ x else 0) + (if x ∈ s₂ then (b : ℂ) * c₂ x else 0),
        ?_, ?_⟩
      · calc
          ∑ x ∈ s₁ ∪ s₂,
              ‖(if x ∈ s₁ then (a : ℂ) * c₁ x else 0) +
                (if x ∈ s₂ then (b : ℂ) * c₂ x else 0)‖
            ≤ ∑ x ∈ s₁ ∪ s₂,
                (‖if x ∈ s₁ then (a : ℂ) * c₁ x else 0‖ +
                  ‖if x ∈ s₂ then (b : ℂ) * c₂ x else 0‖) := by
              refine Finset.sum_le_sum fun x _ => norm_add_le _ _
          _ = (∑ x ∈ s₁ ∪ s₂, if x ∈ s₁ then a * ‖c₁ x‖ else 0) +
              (∑ x ∈ s₁ ∪ s₂, if x ∈ s₂ then b * ‖c₂ x‖ else 0) := by
              rw [Finset.sum_add_distrib]
              congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_
              · split_ifs <;> simp [abs_of_nonneg ha]
              · split_ifs <;> simp [abs_of_nonneg hb]
          _ = a * (∑ x ∈ s₁, ‖c₁ x‖) + b * (∑ x ∈ s₂, ‖c₂ x‖) := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr Finset.subset_union_left, ← Finset.mul_sum]
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr Finset.subset_union_right, ← Finset.mul_sum]
          _ ≤ a * R + b * R := by gcongr
          _ = R := by
              calc
                a * R + b * R = (a + b) * R := by ring
                _ = R := by rw [hab, one_mul]
      · simp_rw [add_smul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.smul_sum]
          have : ∑ x ∈ s₁ ∪ s₂,
              (if x ∈ s₁ then (a : ℂ) * c₁ x else 0) • δ x =
              ∑ x ∈ s₁ ∪ s₂, if x ∈ s₁ then a • (c₁ x • δ x) else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs
            · rw [← Complex.real_smul, smul_assoc]
            · simp
          rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr Finset.subset_union_left]
        · rw [Finset.smul_sum]
          have : ∑ x ∈ s₁ ∪ s₂,
              (if x ∈ s₂ then (b : ℂ) * c₂ x else 0) • δ x =
              ∑ x ∈ s₁ ∪ s₂, if x ∈ s₂ then b • (c₂ x • δ x) else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs
            · rw [← Complex.real_smul, smul_assoc]
            · simp
          rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr Finset.subset_union_right]
    have hΛ_mem : Λw ∈ closure S := by
      by_contra hnot
      rcases RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
          hS_convex.closure isClosed_closure hnot with ⟨Ψ, w, hw_lt, hwΛ⟩
      rcases LinearMap.dualEmbedding_surjective (topDualPairing ℂ C(T, ℂ)) Ψ with ⟨h, hhΨ⟩
      have hw_pos : 0 < w := by
        simpa using hw_lt 0 (subset_closure h0S)
      have hh_bound : ∀ x : T, R * ‖h x‖ ≤ w := by
        intro x
        have hmul_le : ‖(R : ℂ) * h x‖ ≤ w := by
          apply norm_le_of_re_unit_mul_le
          intro ζ hζ
          have hμS : (((R : ℂ) * ζ) • δ x) ∈ S := by
            refine ⟨{x}, fun _ => (R : ℂ) * ζ, ?_, by simp⟩
            simp [abs_of_pos hR_pos, hζ]
          have hre := hw_lt _ (subset_closure hμS)
          rw [← hhΨ, map_smul, smul_eq_mul] at hre
          have hδx : (WeakBilin.eval (topDualPairing ℂ C(T, ℂ))) h (δ x) = h x := rfl
          rw [hδx] at hre
          have hmul_eq : (R : ℂ) * ζ * h x = ζ * ((R : ℂ) * h x) := by ring
          rw [hmul_eq] at hre
          exact hre.le
        simpa [abs_of_pos hR_pos] using hmul_le
      have hh_norm : ‖h‖ ≤ w / R := by
        refine (ContinuousMap.norm_le h (div_nonneg hw_pos.le hR_pos.le)).mpr fun x => ?_
        exact (le_div_iff₀' hR_pos).mpr (hh_bound x)
      have hΛh_le : (Λ h).re ≤ w := by
        calc
          (Λ h).re ≤ ‖Λ h‖ := Complex.re_le_norm _
          _ ≤ ‖Λ‖ * ‖h‖ := Λ.le_opNorm h
          _ ≤ R * (w / R) := mul_le_mul_of_nonneg_left hh_norm hR_pos.le
          _ = w := mul_div_cancel₀ w hR_pos.ne'
      have hΛh_lt : w < (Λ h).re := by
        rw [← hhΨ] at hwΛ
        exact hwΛ
      linarith
    let sOf (μ : S) : Finset T := Classical.choose μ.2
    let cOf (μ : S) : T → ℂ := Classical.choose (Classical.choose_spec μ.2)
    have hcOf_sum (μ : S) : ∑ x ∈ sOf μ, ‖cOf μ x‖ ≤ R :=
      (Classical.choose_spec (Classical.choose_spec μ.2)).1
    have hμ_eq (μ : S) : (μ : WeakBilin (topDualPairing ℂ C(T, ℂ))) = ∑ x ∈ sOf μ, cOf μ x • δ x :=
      (Classical.choose_spec (Classical.choose_spec μ.2)).2
    let pt (μ : S) : X := ∑ x ∈ sOf μ, cOf μ x • (x : X)
    have hpt_mem : ∀ μ : S, pt μ ∈ (R : ℂ) • T := by
      intro μ
      let s' : Finset (Option T) := insert none ((sOf μ).image some)
      let w : Option T → ℝ
        | none => (R - ∑ x ∈ sOf μ, ‖cOf μ x‖) / R
        | some x => ‖cOf μ x‖ / R
      let p : Option T → X
        | none => 0
        | some x => if cOf μ x = 0 then 0 else (cOf μ x / (‖cOf μ x‖ : ℂ)) • (x : X)
      have hw_nonneg : ∀ i ∈ s', 0 ≤ w i := by
        intro i _
        rcases i with _ | x
        · exact div_nonneg (sub_nonneg.mpr (hcOf_sum μ)) hR_pos.le
        · exact div_nonneg (norm_nonneg _) hR_pos.le
      have hw_sum : ∑ i ∈ s', w i = 1 := by
        rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
        simp only [w]
        rw [← Finset.sum_div]
        field_simp [hR_pos.ne']
        ring
      have hp_mem : ∀ i ∈ s', p i ∈ T := by
        intro i _
        rcases i with _ | x
        · exact h0T
        · dsimp only [p]
          split_ifs with hcx
          · exact h0T
          · have hnorm : ‖cOf μ x / (‖cOf μ x‖ : ℂ)‖ ≤ 1 := by
              rw [norm_div, Complex.norm_real, norm_norm,
                div_self (norm_ne_zero_iff.mpr hcx)]
            exact hTb _ hnorm (Set.smul_mem_smul_set x.2)
      have hconv : ∑ i ∈ s', w i • p i ∈ T := hTx.sum_mem hw_nonneg hw_sum hp_mem
      have hsum_eq : ∑ i ∈ s', w i • p i = ((R⁻¹ : ℝ) : ℂ) • pt μ := by
        rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
        simp only [p, smul_zero, zero_add, pt, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [w]
        split_ifs with hcx
        · simp [hcx]
        · have hn : ‖cOf μ x‖ ≠ 0 := norm_ne_zero_iff.mpr hcx
          change ((‖cOf μ x‖ / R : ℝ) : ℂ) • ((cOf μ x / (‖cOf μ x‖ : ℂ)) • (x : X)) =
            ((R⁻¹ : ℝ) : ℂ) • (cOf μ x • (x : X))
          rw [smul_smul, smul_smul]
          congr 1
          push_cast
          field_simp [hR_pos.ne', hn]
      refine ⟨((R⁻¹ : ℝ) : ℂ) • pt μ, ?_, ?_⟩
      · rwa [← hsum_eq]
      · dsimp only
        rw [smul_smul]
        have hmul : (R : ℂ) * ((R⁻¹ : ℝ) : ℂ) = 1 := by
          exact_mod_cast mul_inv_cancel₀ hR_pos.ne'
        rw [hmul, one_smul]
    have eval_pt (μ : S) (L : X →ₗ[ℂ] ℂ) (hLT : ContinuousOn L T) :
        L (pt μ) =
          topDualPairing ℂ C(T, ℂ) (μ : WeakBilin (topDualPairing ℂ C(T, ℂ)))
            ⟨fun x => L x, hLT.comp_continuous continuous_subtype_val (fun x => x.2)⟩ := by
      let L_T : C(T, ℂ) :=
        ⟨fun x => L x, hLT.comp_continuous continuous_subtype_val (fun x => x.2)⟩
      have h1 : L (pt μ) = ∑ x ∈ sOf μ, cOf μ x * L x := by
        simp [pt, map_sum, map_smul, smul_eq_mul]
      have h2 :
          topDualPairing ℂ C(T, ℂ) (μ : WeakBilin (topDualPairing ℂ C(T, ℂ))) L_T =
            ∑ x ∈ sOf μ, cOf μ x * L x := by
        have h_eval :
            topDualPairing ℂ C(T, ℂ) (μ : WeakBilin (topDualPairing ℂ C(T, ℂ))) L_T =
              WeakBilin.eval (topDualPairing ℂ C(T, ℂ)) L_T
                (μ : WeakBilin (topDualPairing ℂ C(T, ℂ))) := rfl
        rw [h_eval, hμ_eq μ, map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_smul, smul_eq_mul]
        rfl
      exact h1.trans h2.symm
    let ℱ : Filter S := (𝓝 Λw ⊓ 𝓟 S).comap Subtype.val
    have hℱ_ne : ℱ.NeBot := by
      have hclus : ClusterPt Λw (𝓟 S) := mem_closure_iff_clusterPt.mp hΛ_mem
      rw [Filter.comap_neBot_iff]
      intro t ht
      have hnon : (t ∩ S).Nonempty :=
        hclus.neBot.nonempty_of_mem (inter_mem ht (mem_inf_of_right (mem_principal_self S)))
      rcases hnon with ⟨a, hat, haS⟩
      exact ⟨⟨a, haS⟩, hat⟩
    have hmap_le : Filter.map pt ℱ ≤ 𝓟 ((R : ℂ) • T) :=
      Filter.tendsto_principal.mpr (Eventually.of_forall hpt_mem)
    rcases (hTc.smul (R : ℂ)).exists_clusterPt hmap_le with ⟨y, hy_mem, hy_clus⟩
    let 𝒢 : Filter S := ℱ ⊓ Filter.comap pt (𝓝 y)
    have h𝒢_ne : 𝒢.NeBot := by
      refine Filter.inf_neBot_iff.mpr fun {s} hs {t} ht => ?_
      rcases mem_comap.mp ht with ⟨u, hu, hut⟩
      have hnon : (u ∩ pt '' s).Nonempty :=
        hy_clus.neBot.nonempty_of_mem
          (inter_mem (mem_inf_of_left hu) (mem_inf_of_right (image_mem_map hs)))
      rcases hnon with ⟨_, hzu, μ, hμs, rfl⟩
      exact ⟨μ, hμs, hut hzu⟩
    have h𝒢_WD :
        Tendsto (fun μ : S => (μ : WeakBilin (topDualPairing ℂ C(T, ℂ)))) 𝒢 (𝓝 Λw) :=
      (tendsto_comap.mono_right inf_le_left).mono_left inf_le_left
    have h𝒢_pt : Tendsto pt 𝒢 (𝓝 y) :=
      tendsto_comap.mono_left inf_le_right
    have hΛ_res : ∀ φ : X →L[ℂ] ℂ, Λ (res φ) = φ y := by
      intro φ
      have h1 :
          Tendsto
            (fun μ : S =>
              topDualPairing ℂ C(T, ℂ) (μ : WeakBilin (topDualPairing ℂ C(T, ℂ))) (res φ))
            𝒢 (𝓝 (Λ (res φ))) :=
        (WeakBilin.eval_continuous (topDualPairing ℂ C(T, ℂ)) (res φ)).continuousAt.tendsto.comp
          h𝒢_WD
      have h2 :
          Tendsto
            (fun μ : S =>
              topDualPairing ℂ C(T, ℂ) (μ : WeakBilin (topDualPairing ℂ C(T, ℂ))) (res φ))
            𝒢 (𝓝 (φ y)) := by
        have hfn :
            (fun μ : S =>
              topDualPairing ℂ C(T, ℂ) (μ : WeakBilin (topDualPairing ℂ C(T, ℂ))) (res φ)) =
              fun μ : S => φ (pt μ) := by
          ext μ
          exact (eval_pt μ φ.toLinearMap φ.continuous.continuousOn).symm
        rw [hfn]
        exact φ.continuous.continuousAt.tendsto.comp h𝒢_pt
      exact tendsto_nhds_unique h1 h2
    have hΛ_fT_eq : Λ fT = f y := by
      have h1 :
          Tendsto
            (fun μ : S =>
              topDualPairing ℂ C(T, ℂ) (μ : WeakBilin (topDualPairing ℂ C(T, ℂ))) fT)
            𝒢 (𝓝 (Λ fT)) :=
        (WeakBilin.eval_continuous (topDualPairing ℂ C(T, ℂ)) fT).continuousAt.tendsto.comp
          h𝒢_WD
      have hf_cont : ContinuousOn f ((R : ℂ) • T) := by
        let invR : X → X := fun x => ((R⁻¹ : ℝ) : ℂ) • x
        have h_inv_maps : Set.MapsTo invR ((R : ℂ) • T) T := by
          rintro _ ⟨t, ht, rfl⟩
          have hmul : ((R⁻¹ : ℝ) : ℂ) * (R : ℂ) = 1 := by
            exact_mod_cast inv_mul_cancel₀ hR_pos.ne'
          dsimp only [invR]
          rw [smul_smul, hmul, one_smul]
          exact ht
        have h_eq : Set.EqOn f (fun x => (R : ℂ) * f (invR x)) ((R : ℂ) • T) := by
          rintro _ ⟨t, _, rfl⟩
          have hmul : ((R⁻¹ : ℝ) : ℂ) * (R : ℂ) = 1 := by
            exact_mod_cast inv_mul_cancel₀ hR_pos.ne'
          dsimp only [invR]
          rw [smul_smul, hmul, one_smul, map_smul, smul_eq_mul]
        have h_cont_mul : ContinuousOn (fun x => (R : ℂ) * f (invR x)) ((R : ℂ) • T) :=
          continuousOn_const.mul (hfc.comp (continuous_const_smul _).continuousOn h_inv_maps)
        exact h_cont_mul.congr h_eq
      have h𝒢_within : Tendsto pt 𝒢 (𝓝[(R : ℂ) • T] y) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within pt h𝒢_pt
          (Eventually.of_forall hpt_mem)
      have h2 :
          Tendsto
            (fun μ : S =>
              topDualPairing ℂ C(T, ℂ) (μ : WeakBilin (topDualPairing ℂ C(T, ℂ))) fT)
            𝒢 (𝓝 (f y)) := by
        have hfn :
            (fun μ : S =>
              topDualPairing ℂ C(T, ℂ) (μ : WeakBilin (topDualPairing ℂ C(T, ℂ))) fT) =
              fun μ : S => f (pt μ) := by
          ext μ
          exact (eval_pt μ f hfc).symm
        rw [hfn]
        exact (hf_cont.continuousWithinAt hy_mem).tendsto.comp h𝒢_within
      exact tendsto_nhds_unique h1 h2
    have hyB : y ∈ B := by
      by_contra hynot
      rcases RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hBx hBc hynot with
        ⟨φ₀, v, hv_lt, hvy⟩
      have hv_pos : 0 < v := by
        simpa using hv_lt 0 h0B
      let φ : X →L[ℂ] ℂ := ((v⁻¹ : ℝ) : ℂ) • φ₀
      have hφP : φ ∈ P := by
        intro b hb
        have hφ₀_le : ‖φ₀ b‖ ≤ v := by
          apply norm_le_of_re_unit_mul_le
          intro ζ hζ
          have hζb : ζ • b ∈ B := hBb ζ (by rw [hζ]) (Set.smul_mem_smul_set hb)
          have hre := hv_lt _ hζb
          rw [map_smul, smul_eq_mul] at hre
          exact hre.le
        calc
          ‖φ b‖ = v⁻¹ * ‖φ₀ b‖ := by
            simp [φ, hv_pos.le]
          _ ≤ v⁻¹ * v := mul_le_mul_of_nonneg_left hφ₀_le (inv_pos.mpr hv_pos).le
          _ = 1 := inv_mul_cancel₀ hv_pos.ne'
      have hφy_le : ‖φ y‖ ≤ 1 := by
        rw [← hΛ_res φ]
        exact hΛ_bound φ hφP
      have hφy_gt : 1 < (φ y).re := by
        have hre : (φ y).re = v⁻¹ * (φ₀ y).re := by
          change (((v⁻¹ : ℝ) : ℂ) * φ₀ y).re = v⁻¹ * (φ₀ y).re
          simp
        rw [hre]
        calc
          1 = v⁻¹ * v := (inv_mul_cancel₀ hv_pos.ne').symm
          _ < v⁻¹ * (φ₀ y).re := mul_lt_mul_of_pos_left hvy (inv_pos.mpr hv_pos)
      have hle := Complex.re_le_norm (φ y)
      linarith
    have hfy_le : ‖f y‖ ≤ 1 := hfB y hyB
    rw [hΛ_fT_eq] at hΛ_fT
    have hle := Complex.re_le_norm (f y)
    linarith

end OMA.P_mo_409010

theorem OMA.solution : type_of% @OMA.S_mo_409010.main :=
  OMA.P_mo_409010.main_proof
