import OMAStatements.S_mo_309897

open Filter Topology Set
open OMA.S_mo_309897

namespace OMA.S_mo_309897.Proof

private abbrev K : Type := Set.Icc (-(Real.pi / 2)) (Real.pi / 2)

private noncomputable def toK (r : ℝ) : K :=
  ⟨Real.arctan r, le_of_lt (Real.neg_pi_div_two_lt_arctan r),
    le_of_lt (Real.arctan_lt_pi_div_two r)⟩

private lemma continuous_toK : Continuous toK :=
  Real.continuous_arctan.subtype_mk _

private lemma mem_closure_of_mapClusterPt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X} {x : X} {ψ : X → Y} {y : Y} (hy : MapClusterPt y (𝓝[U] x) ψ)
    {V : Set Y} (hV : V ∈ 𝓝 y) : x ∈ closure (U ∩ ψ ⁻¹' V) := by
  rw [mem_closure_iff_nhds]
  intro O hO
  have hfreq : ∃ᶠ z in 𝓝[U] x, ψ z ∈ V := hy.frequently hV
  have hOU : U ∩ O ∈ 𝓝[U] x := inter_mem_nhdsWithin U hO
  obtain ⟨z, hzV, hzU, hzO⟩ := (hfreq.and_eventually hOU).exists
  exact ⟨z, hzO, hzU, hzV⟩

private lemma continuousOn_extend_stonean {X : Type*} [TopologicalSpace X]
    [ExtremallyDisconnected X] {U : Set X} (hU_open : IsOpen U) (hU_dense : Dense U)
    {ψ : X → K} (hψ : ContinuousOn ψ U) :
    Continuous (extendFrom U ψ) := by
  refine continuous_extendFrom hU_dense fun x => ?_
  have : NeBot (𝓝[U] x) := mem_closure_iff_nhdsWithin_neBot.mp (hU_dense x)
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (Filter.map ψ (𝓝[U] x))
  refine ⟨y, tendsto_nhds_of_unique_mapClusterPt fun y' hy' => ?_⟩
  by_contra hne
  obtain ⟨V₁, V₂, hV₁, hV₂, hy'V₁, hyV₂, hdisj⟩ := t2_separation hne
  have hU₁ : IsOpen (U ∩ ψ ⁻¹' V₁) := hψ.isOpen_inter_preimage hU_open hV₁
  have hU₂ : IsOpen (U ∩ ψ ⁻¹' V₂) := hψ.isOpen_inter_preimage hU_open hV₂
  have hdisjU : Disjoint (U ∩ ψ ⁻¹' V₁) (U ∩ ψ ⁻¹' V₂) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hz₁⟩, ⟨_, hz₂⟩⟩
    exact Set.disjoint_left.mp hdisj hz₁ hz₂
  have hdisj_cl := ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen hdisjU hU₁ hU₂
  have hx₁ : x ∈ closure (U ∩ ψ ⁻¹' V₁) :=
    mem_closure_of_mapClusterPt hy' (hV₁.mem_nhds hy'V₁)
  have hx₂ : x ∈ closure (U ∩ ψ ⁻¹' V₂) :=
    mem_closure_of_mapClusterPt hy (hV₂.mem_nhds hyV₂)
  exact Set.disjoint_left.mp hdisj_cl hx₁ hx₂

private lemma hasUniqueExtension_of_dense {X : Type*} [TopologicalSpace X]
    [ExtremallyDisconnected X] {W : Set X} (hW_closed : IsClosed W)
    (hW_int : interior W = ∅) {φ : X → ℝ} (hφ : ContinuousOn φ Wᶜ) :
    HasUniqueExtension W φ := by
  have hU_open : IsOpen Wᶜ := hW_closed.isOpen_compl
  have hU_dense : Dense Wᶜ := interior_eq_empty_iff_dense_compl.mp hW_int
  let ψ : X → K := fun x => toK (φ x)
  have hψ : ContinuousOn ψ Wᶜ := continuous_toK.comp_continuousOn hφ
  let Ψ : X → K := extendFrom Wᶜ ψ
  have hΨ_cont : Continuous Ψ := continuousOn_extend_stonean hU_open hU_dense hψ
  have hΨ_ext : ∀ x ∉ W, Ψ x = ψ x := fun x hx => extendFrom_extends hψ x hx
  let Z : Set X := {x : X | (Ψ x : ℝ) = Real.pi / 2 ∨ (Ψ x : ℝ) = -(Real.pi / 2)}
  let h : X → ℝ := fun x => if x ∈ Z then 0 else Real.tan (Ψ x : ℝ)
  have hZ_closed : IsClosed Z := by
    have h1 : IsClosed (Ψ ⁻¹' {x : K | (x : ℝ) = Real.pi / 2 ∨ (x : ℝ) = -(Real.pi / 2)}) := by
      refine IsClosed.preimage hΨ_cont ?_
      exact (isClosed_singleton.preimage continuous_subtype_val).union
        (isClosed_singleton.preimage continuous_subtype_val)
    exact h1
  have hZ_sub : Z ⊆ W := by
    intro x hxZ
    by_contra hxW
    have hEq : Ψ x = ψ x := hΨ_ext x hxW
    have hlt := Real.arctan_lt_pi_div_two (φ x)
    have hgt := Real.neg_pi_div_two_lt_arctan (φ x)
    rcases hxZ with hx1 | hx2
    · rw [hEq] at hx1; exact hlt.ne hx1
    · rw [hEq] at hx2; exact hgt.ne' hx2
  have hZ_int : interior Z = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hne : (interior Z ∩ Wᶜ).Nonempty :=
      hU_dense.inter_open_nonempty (interior Z) isOpen_interior ⟨x, hx⟩
    obtain ⟨q, hq_int, hqW⟩ := hne
    exact hqW (hZ_sub (interior_subset hq_int))
  have hh_cont : ContinuousOn h Zᶜ := by
    have htan : ContinuousOn (fun x => Real.tan (Ψ x : ℝ)) Zᶜ := by
      refine Real.continuousOn_tan_Ioo.comp (continuous_subtype_val.comp hΨ_cont).continuousOn ?_
      intro x hxZ
      have hmem := (Ψ x).2
      have h1 : (Ψ x : ℝ) ≠ Real.pi / 2 := fun h => hxZ (Or.inl h)
      have h2 : (Ψ x : ℝ) ≠ -(Real.pi / 2) := fun h => hxZ (Or.inr h)
      exact ⟨lt_of_le_of_ne hmem.1 h2.symm, lt_of_le_of_ne hmem.2 h1⟩
    refine htan.congr fun x hx => ?_
    simp only [h, if_neg hx]
  have hh_tendsto : ∀ p ∈ Z, Tendsto (fun q => |h q|) (𝓝[Zᶜ] p) atTop := by
    intro p hpZ
    have h_abs_eq : ∀ q ∈ Zᶜ, |h q| = |Real.tan (Ψ q : ℝ)| := fun q hq => by
      simp only [h, if_neg hq]
    rw [tendsto_congr' (eventually_nhdsWithin_of_forall h_abs_eq)]
    have hΨp_tend : Tendsto (fun q => (Ψ q : ℝ)) (𝓝[Zᶜ] p) (𝓝 (Ψ p : ℝ)) :=
      (continuous_subtype_val.comp hΨ_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rcases hpZ with hp1 | hp2
    · rw [hp1] at hΨp_tend
      have h_lt : Tendsto (fun q => (Ψ q : ℝ)) (𝓝[Zᶜ] p) (𝓝[<] (Real.pi / 2)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hΨp_tend, eventually_nhdsWithin_of_forall fun q hq => ?_⟩
        exact lt_of_le_of_ne (Ψ q).2.2 (fun h => hq (Or.inl h))
      exact tendsto_abs_atTop_atTop.comp (Real.tendsto_tan_pi_div_two.comp h_lt)
    · rw [hp2] at hΨp_tend
      have h_gt : Tendsto (fun q => (Ψ q : ℝ)) (𝓝[Zᶜ] p) (𝓝[>] (-(Real.pi / 2))) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hΨp_tend, eventually_nhdsWithin_of_forall fun q hq => ?_⟩
        exact lt_of_le_of_ne (Ψ q).2.1 (fun h => hq (Or.inr h.symm))
      exact tendsto_abs_atBot_atTop.comp (Real.tendsto_tan_neg_pi_div_two.comp h_gt)
  have hh_ext : ∀ x ∉ W, h x = φ x := by
    intro x hxW
    have hxZ : x ∉ Z := fun h => hxW (hZ_sub h)
    simp only [h, if_neg hxZ, hΨ_ext x hxW, ψ, toK, Real.tan_arctan]
  refine ⟨Z, h, ⟨⟨hZ_closed, hZ_int, hh_cont, hh_tendsto⟩, hZ_sub, hh_ext⟩, ?_⟩
  rintro Z' h' ⟨⟨hZ'_closed, hZ'_int, hh'_cont, hh'_tendsto⟩, hZ'_sub, hh'_ext⟩
  have hU'_open : IsOpen Z'ᶜ := hZ'_closed.isOpen_compl
  have hU'_dense : Dense Z'ᶜ := interior_eq_empty_iff_dense_compl.mp hZ'_int
  let ψ' : X → K := fun x => toK (h' x)
  have hψ' : ContinuousOn ψ' Z'ᶜ := continuous_toK.comp_continuousOn hh'_cont
  let Ψ' : X → K := extendFrom Z'ᶜ ψ'
  have hΨ'_cont : Continuous Ψ' := continuousOn_extend_stonean hU'_open hU'_dense hψ'
  have hΨ'_ext : ∀ x ∉ Z', Ψ' x = ψ' x := fun x hx => extendFrom_extends hψ' x hx
  have hΨ_eq : Ψ' = Ψ := by
    refine hΨ'_cont.ext_on hU_dense hΨ_cont ?_
    intro x hxW
    have hxZ' : x ∉ Z' := fun hx => hxW (hZ'_sub hx)
    rw [hΨ'_ext x hxZ', hΨ_ext x hxW]
    simp only [ψ', ψ, hh'_ext x hxW]
  have hZ'_eq : Z' = Z := by
    ext x
    constructor
    · intro hxZ'
      have h1 : Tendsto (fun q => |Real.arctan (h' q)|) (𝓝[Z'ᶜ] x) (𝓝 (Real.pi / 2)) := by
        have h_abs : ∀ q, |Real.arctan (h' q)| = Real.arctan |h' q| := fun q => by
          rcases le_total 0 (h' q) with hq | hq
          · rw [abs_of_nonneg hq, abs_of_nonneg (Real.arctan_nonneg.mpr hq)]
          · rw [abs_of_nonpos hq, Real.arctan_neg, abs_of_nonpos (Real.arctan_le_zero.mpr hq)]
        simp_rw [h_abs]
        exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (hh'_tendsto x hxZ')
      have h2 : Tendsto (fun q => |Real.arctan (h' q)|) (𝓝[Z'ᶜ] x) (𝓝 |(Ψ' x : ℝ)|) := by
        have h_eq : ∀ q ∈ Z'ᶜ, |Real.arctan (h' q)| = |(Ψ' q : ℝ)| := fun q hq => by
          rw [hΨ'_ext q hq]
          rfl
        rw [tendsto_congr' (eventually_nhdsWithin_of_forall h_eq)]
        exact ((continuous_abs.comp continuous_subtype_val).comp hΨ'_cont).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      have : NeBot (𝓝[Z'ᶜ] x) := mem_closure_iff_nhdsWithin_neBot.mp (hU'_dense x)
      have habs := tendsto_nhds_unique h2 h1
      rw [hΨ_eq] at habs
      exact abs_eq (by positivity) |>.mp habs
    · intro hxZ
      by_contra hxZ'
      have hEq : Ψ' x = ψ' x := hΨ'_ext x hxZ'
      rw [hΨ_eq] at hEq
      have hlt := Real.arctan_lt_pi_div_two (h' x)
      have hgt := Real.neg_pi_div_two_lt_arctan (h' x)
      rcases hxZ with hx1 | hx2
      · rw [hEq] at hx1; exact hlt.ne hx1
      · rw [hEq] at hx2; exact hgt.ne' hx2
  refine ⟨hZ'_eq, fun x hxZ => ?_⟩
  have hxZ' : x ∉ Z' := by rwa [hZ'_eq]
  have h1 : Ψ' x = ψ' x := hΨ'_ext x hxZ'
  have h2 : (Ψ x : ℝ) = Real.arctan (h x) := by
    simp only [h, if_neg hxZ, Real.arctan_tan
      (lt_of_le_of_ne (Ψ x).2.1 (fun e => hxZ (Or.inr e.symm)))
      (lt_of_le_of_ne (Ψ x).2.2 (fun e => hxZ (Or.inl e)))]
  have h3 : (Ψ' x : ℝ) = (Ψ x : ℝ) := by rw [hΨ_eq]
  rw [h1] at h3
  rw [h2] at h3
  exact Real.arctan_injective h3

end OMA.S_mo_309897.Proof

theorem OMA.solution : type_of% @OMA.S_mo_309897.main := by
  intro X _ _ _ _ _ Zf Zg f g ⟨hZf_cl, hZf_int, hf_cont, _⟩ ⟨hZg_cl, hZg_int, hg_cont, _⟩
  have hW_cl : IsClosed (Zf ∪ Zg) := hZf_cl.union hZg_cl
  have hW_int : interior (Zf ∪ Zg) = ∅ := by
    rw [interior_eq_empty_iff_dense_compl, Set.compl_union]
    have h1 : Dense Zfᶜ := interior_eq_empty_iff_dense_compl.mp hZf_int
    have h2 : Dense Zgᶜ := interior_eq_empty_iff_dense_compl.mp hZg_int
    exact h1.inter_of_isOpen_right h2 hZg_cl.isOpen_compl
  have hf' : ContinuousOn f (Zf ∪ Zg)ᶜ :=
    hf_cont.mono (Set.compl_subset_compl.mpr Set.subset_union_left)
  have hg' : ContinuousOn g (Zf ∪ Zg)ᶜ :=
    hg_cont.mono (Set.compl_subset_compl.mpr Set.subset_union_right)
  exact ⟨OMA.S_mo_309897.Proof.hasUniqueExtension_of_dense hW_cl hW_int (hf'.add hg'),
    OMA.S_mo_309897.Proof.hasUniqueExtension_of_dense hW_cl hW_int (hf'.mul hg')⟩
