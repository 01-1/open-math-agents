import OMAStatements.S_mo_348574
import Mathlib

open OMA.S_mo_348574

namespace BetaSpaceProof

lemma isCompact_of_isClosed_refinement {X : Type*} (τ τ' : TopologicalSpace X)
    (hComp' : @CompactSpace X τ') (hRef : ∀ U : Set X, τ.IsOpen U → τ'.IsOpen U)
    {s : Set X} (hs : @IsClosed X τ' s) : @IsCompact X τ s := by
  have hCont : @Continuous X X τ' τ id :=
    (@continuous_def X X τ' τ id).mpr fun U hU => hRef U hU
  have hsComp' : @IsCompact X τ' s := by
    let _ : TopologicalSpace X := τ'
    have _ : CompactSpace X := hComp'
    exact hs.isCompact
  simpa using @IsCompact.image X X τ' τ s id hsComp' hCont

lemma isClosed_of_closedOrSingleton {X : Type*} (τ τ' : TopologicalSpace X)
    (hT2' : @T2Space X τ') (hRef : ∀ U : Set X, τ.IsOpen U → τ'.IsOpen U)
    {C : Set X} (hC : IsClosedOrSingleton τ C) : @IsClosed X τ' C := by
  let _ : TopologicalSpace X := τ'
  have _ : T2Space X := hT2'
  rcases hC with hCl | ⟨a, rfl⟩
  · have hOpen : τ.IsOpen Cᶜ := @IsClosed.isOpen_compl X τ C hCl
    have hOpen' : IsOpen Cᶜ := hRef Cᶜ hOpen
    simpa using hOpen'.isClosed_compl
  · exact isClosed_singleton

def cofinTop : TopologicalSpace ℕ where
  IsOpen s := s = ∅ ∨ sᶜ.Finite
  isOpen_univ := Or.inr (by simp)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · exact Or.inl (Set.empty_inter t)
    · rcases ht with rfl | ht
      · exact Or.inl (Set.inter_empty s)
      · exact Or.inr (by rw [Set.compl_inter]; exact hs.union ht)
  isOpen_sUnion S hS := by
    by_cases h : ∀ s ∈ S, s = ∅
    · left
      ext x
      simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s hs hx
      rw [h s hs] at hx
      exact hx
    · push Not at h
      obtain ⟨s, hs, hne⟩ := h
      right
      have hsfin : sᶜ.Finite := (hS s hs).resolve_left hne.ne_empty
      exact hsfin.subset (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hs))

lemma isCompact_cofin (s : Set ℕ) : @IsCompact ℕ cofinTop s := by
  let _ : TopologicalSpace ℕ := cofinTop
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcov
  by_cases hs : s = ∅
  · subst hs
    exact ⟨∅, by simp⟩
  · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hs
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov hx)
    have hfin : (U i₀)ᶜ.Finite := (hU i₀).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x, hi₀⟩)
    have hdiff : (s \ U i₀).Finite := hfin.subset fun _ hy => hy.2
    have hchoose : ∀ y : ↥(s \ U i₀), ∃ i : ι, (y : ℕ) ∈ U i :=
      fun y => Set.mem_iUnion.mp (hcov y.2.1)
    choose f hf using hchoose
    classical
    let _ : Fintype ↥(s \ U i₀) := hdiff.fintype
    refine ⟨insert i₀ (Finset.univ.image f), ?_⟩
    intro y hy
    by_cases hy0 : y ∈ U i₀
    · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hy0⟩
    · have hy' : y ∈ s \ U i₀ := ⟨hy, hy0⟩
      exact Set.mem_iUnion₂.mpr
        ⟨f ⟨y, hy'⟩, Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ _)),
          hf ⟨y, hy'⟩⟩

lemma not_exists_beta_cofin : ¬ ∃ τ' : TopologicalSpace ℕ, IsBetaSpace cofinTop τ' := by
  rintro ⟨τ', hComp', hT2', _hRef, hReg⟩
  let _ : TopologicalSpace ℕ := τ'
  have _ : CompactSpace ℕ := hComp'
  have _ : T2Space ℕ := hT2'
  have hSingOpen : ∀ y : ℕ, IsOpen ({y} : Set ℕ) := by
    intro y
    have hUopen : cofinTop.IsOpen ({y}ᶜ : Set ℕ) := Or.inr (by simp)
    have hy1 : y + 1 ∈ ({y}ᶜ : Set ℕ) := Nat.succ_ne_self y
    obtain ⟨V, hVopen, hy1V, hClV⟩ := hReg (y + 1) ({y}ᶜ) hUopen hy1
    have hVfin : Vᶜ.Finite := hVopen.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨y + 1, hy1V⟩)
    let W : Set ℕ := (closure V)ᶜ
    have hWopen : IsOpen W := isClosed_closure.isOpen_compl
    have hyW : y ∈ W := fun hyCl => hClV hyCl rfl
    have hWfin : W.Finite := hVfin.subset (Set.compl_subset_compl.mpr subset_closure)
    have hWdiffClosed : IsClosed (W \ {y}) := (hWfin.sdiff).isClosed
    have hEq : ({y} : Set ℕ) = W ∩ (W \ {y})ᶜ := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff,
        not_and, not_not]
      constructor
      · rintro rfl
        exact ⟨hyW, fun _ => rfl⟩
      · rintro ⟨hzW, hz⟩
        exact hz hzW
    rw [hEq]
    exact hWopen.inter hWdiffClosed.isOpen_compl
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y : ℕ => ({y} : Set ℕ)) hSingOpen (fun y _ => Set.mem_iUnion.mpr ⟨y, rfl⟩)
  have hmem : t.sup id + 1 ∈ ⋃ y ∈ t, ({y} : Set ℕ) := ht (Set.mem_univ _)
  rcases Set.mem_iUnion₂.mp hmem with ⟨y, hyt, hyEq⟩
  have hle : y ≤ t.sup id := Finset.le_sup (f := id) hyt
  have : t.sup id + 1 = y := hyEq
  omega

end BetaSpaceProof

open BetaSpaceProof

theorem OMA.solution : type_of% @OMA.S_mo_348574.main := by
  constructor
  · intro X τ τ' ⟨hComp', hT2', hRef, hReg⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact @CompactSpace.mk X τ
        (isCompact_of_isClosed_refinement τ τ' hComp' hRef (@isClosed_univ X τ'))
    · refine @LocallyCompactSpace.mk X τ fun x n hn => ?_
      obtain ⟨U, hUn, hUopen, hxU⟩ := (@mem_nhds_iff X τ x n).mp hn
      obtain ⟨V, hVopen, hxV, hClV⟩ := hReg x U hUopen hxU
      refine ⟨@closure X τ' V, ?_, hClV.trans hUn, ?_⟩
      · exact (@mem_nhds_iff X τ x (@closure X τ' V)).mpr ⟨V, @subset_closure X τ' V, hVopen, hxV⟩
      · exact isCompact_of_isClosed_refinement τ τ' hComp' hRef (@isClosed_closure X τ' V)
    · intro C D hC hD hDisj
      have hC' : @IsClosed X τ' C := isClosed_of_closedOrSingleton τ τ' hT2' hRef hC
      have hD' : @IsClosed X τ' D := isClosed_of_closedOrSingleton τ τ' hT2' hRef hD
      let _ : TopologicalSpace X := τ'
      have _ : CompactSpace X := hComp'
      have _ : T2Space X := hT2'
      obtain ⟨U, V, hU, hV, hCU, hDV, hUV⟩ := normal_separation hC' hD' hDisj
      refine ⟨Uᶜ, Vᶜ,
        isCompact_of_isClosed_refinement τ τ' hComp' hRef hU.isClosed_compl,
        isCompact_of_isClosed_refinement τ τ' hComp' hRef hV.isClosed_compl,
        Set.disjoint_compl_right_iff_subset.mpr hCU,
        Set.disjoint_compl_right_iff_subset.mpr hDV, ?_⟩
      rw [← Set.compl_inter, hUV.inter_eq, Set.compl_empty]
    · intro C D hC hD hDisj
      have hC' : @IsClosed X τ' C := isClosed_of_closedOrSingleton τ τ' hT2' hRef hC
      have hD' : @IsClosed X τ' D := isClosed_of_closedOrSingleton τ τ' hT2' hRef hD
      let _ : TopologicalSpace X := τ'
      have _ : CompactSpace X := hComp'
      have _ : T2Space X := hT2'
      obtain ⟨f, hfC, hfD, hfRange⟩ := exists_continuous_zero_one_of_isClosed hC' hD' hDisj
      refine ⟨f, fun x hx => hfC hx, fun x hx => hfD hx, fun x => hfRange x, fun a b _ => ?_⟩
      have hPreClosed : IsClosed (f ⁻¹' Set.Icc a b) := isClosed_Icc.preimage f.continuous
      exact isCompact_of_isClosed_refinement τ τ' hComp' hRef hPreClosed
  · refine ⟨ℕ, cofinTop, @CompactSpace.mk ℕ cofinTop (isCompact_cofin Set.univ),
      @LocallyCompactSpace.mk ℕ cofinTop (fun _ n hn => ⟨n, hn, le_rfl, isCompact_cofin n⟩),
      ?_, ?_, not_exists_beta_cofin⟩
    · intro C D _ _ hDisj
      refine ⟨Cᶜ, Dᶜ, isCompact_cofin Cᶜ, isCompact_cofin Dᶜ,
        disjoint_compl_right, disjoint_compl_right, ?_⟩
      rw [← Set.compl_inter, hDisj.inter_eq, Set.compl_empty]
    · intro C D _ _ hDisj
      classical
      refine ⟨fun n => if n ∈ C then 0 else if n ∈ D then 1 else 0, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp [hx]
      · intro x hx
        have hxC : x ∉ C := fun hxC => Set.disjoint_left.mp hDisj hxC hx
        simp [hxC, hx]
      · intro x
        by_cases hxC : x ∈ C
        · simp [hxC]
        · by_cases hxD : x ∈ D <;> simp [hxC, hxD]
      · intro a b _
        exact isCompact_cofin _
