import OMAStatements.S_mo_288615

open Set Filter Topology

namespace OMA.S_mo_288615

section NeighborhoodAssignments

variable {X : Type*}

private def covered (U : X → Set X) (D : Set X) : Set X :=
  ⋃ x ∈ D, U x

private theorem mem_covered {U : X → Set X} {D : Set X} {x : X} :
    x ∈ covered U D ↔ ∃ y ∈ D, x ∈ U y := by
  simp [covered]

private theorem covered_mono {U : X → Set X} {D E : Set X} (h : D ⊆ E) :
    covered U D ⊆ covered U E := by
  rintro x hx
  obtain ⟨y, hy, hx⟩ := mem_covered.mp hx
  exact mem_covered.mpr ⟨y, h hy, hx⟩

/-- An end extension adds points outside the neighborhoods of the original set. -/
private def EndExtends (U : X → Set X) (D E : Set X) : Prop :=
  D ⊆ E ∧ E ∩ covered U D ⊆ D

private theorem EndExtends.refl (U : X → Set X) (D : Set X) : EndExtends U D D :=
  ⟨Subset.rfl, inter_subset_left⟩

private theorem EndExtends.trans {U : X → Set X} {D E F : Set X}
    (hDE : EndExtends U D E) (hEF : EndExtends U E F) : EndExtends U D F := by
  refine ⟨hDE.1.trans hEF.1, ?_⟩
  rintro x ⟨hx, hUx⟩
  have hxE := hEF.2 ⟨hx, covered_mono hDE.1 hUx⟩
  exact hDE.2 ⟨hxE, hUx⟩

private theorem endExtends_insert {U : X → Set X} {D : Set X} {x : X}
    (hx : x ∉ covered U D) : EndExtends U D (insert x D) := by
  refine ⟨subset_insert _ _, ?_⟩
  rintro y ⟨hy, hUy⟩
  rcases Set.mem_insert_iff.mp hy with rfl | hy
  · exact (hx hUy).elim
  · exact hy

private theorem endExtends_iUnion {ι : Type*} {U : X → Set X} (D : ι → Set X)
    (hD : ∀ i j, EndExtends U (D i) (D j) ∨ EndExtends U (D j) (D i)) (i : ι) :
    EndExtends U (D i) (⋃ j, D j) := by
  refine ⟨subset_iUnion D i, ?_⟩
  rintro x ⟨hx, hUx⟩
  obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
  rcases hD i j with hij | hji
  · exact hij.2 ⟨hxj, hUx⟩
  · exact hji.1 hxj

/-- One new point suffices to cover any class whose points' neighborhoods contain the class. -/
private theorem cover_finite {ι : Type*} (U : X → Set X) (D : Set X)
    (C : ι → Set X) (q : Finset ι) (hC : ∀ i x, x ∈ C i → C i ⊆ U x) :
    ∃ F : Finset X, EndExtends U D (D ∪ (F : Set X)) ∧
      ∀ i ∈ q, C i ⊆ covered U (D ∪ (F : Set X)) := by
  classical
  induction q using Finset.induction_on with
  | empty =>
      exact ⟨∅, by simpa using EndExtends.refl U D, by simp⟩
  | @insert i q _ ih =>
      obtain ⟨F, hF, hq⟩ := ih
      by_cases hi : C i ⊆ covered U (D ∪ (F : Set X))
      · refine ⟨F, hF, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hq j hj
      · obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hi
        have hStep := endExtends_insert hx'
        have hEq : D ∪ (↑(insert x F) : Set X) = insert x (D ∪ (F : Set X)) := by
          rw [Finset.coe_insert, Set.union_insert]
        refine ⟨insert x F, ?_, ?_⟩
        · rw [hEq]
          exact hF.trans hStep
        · rw [hEq]
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact fun y hy => mem_covered.mpr ⟨x, Set.mem_insert _ _, hC j x hx hy⟩
          · exact (hq j hj).trans (covered_mono hStep.1)

private def closeClass (U : X → Set X) (B : Set X) : Set X :=
  {x | x ∈ B ∧ B ⊆ U x}

private def CoversNetwork (U : X → Set X) (net : Finset X → ℕ → Set X) (D : Set X) : Prop :=
  ∀ (s : Finset X), (s : Set X) ⊆ D → ∀ n, closeClass U (net s n) ⊆ covered U D

variable [TopologicalSpace X]

private theorem isOpen_covered {U : X → Set X} (hU : ∀ x, IsOpen (U x)) (D : Set X) :
    IsOpen (covered U D) :=
  isOpen_iUnion fun x => isOpen_iUnion fun _ => hU x

/-- End extensions preserve local discreteness within earlier neighborhoods. -/
private theorem closedDiscrete_iUnion {ι : Type*} {U : X → Set X}
    (hU : ∀ x, IsOpen (U x)) (D : ι → Set X)
    (hD : ∀ i, IsClosed (D i) ∧ IsDiscrete (D i))
    (hEnd : ∀ i, EndExtends U (D i) (⋃ j, D j))
    (hClosure : closure (⋃ i, D i) ⊆ covered U (⋃ i, D i)) :
    IsClosed (⋃ i, D i) ∧ IsDiscrete (⋃ i, D i) := by
  refine isClosed_and_discrete_iff.mpr fun x => Filter.disjoint_principal_right.mpr ?_
  by_cases hx : x ∈ covered U (⋃ i, D i)
  · obtain ⟨y, hy, hxy⟩ := mem_covered.mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    have h₁ : (D i)ᶜ ∈ 𝓝[≠] x :=
      Filter.disjoint_principal_right.mp (isClosed_and_discrete_iff.mp (hD i) x)
    have h₂ : covered U (D i) ∈ 𝓝[≠] x :=
      mem_nhdsWithin_of_mem_nhds
        ((isOpen_covered hU _).mem_nhds (mem_covered.mpr ⟨y, hi, hxy⟩))
    filter_upwards [h₁, h₂] with z hz hzU
    exact fun hzD => hz ((hEnd i).2 ⟨hzD, hzU⟩)
  · have hx' : x ∈ interior (⋃ i, D i)ᶜ := by
      rw [interior_compl]
      exact fun h => hx (hClosure h)
    exact mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx')

private theorem closedDiscrete_union_finset [T1Space X] {D : Set X}
    (hD : IsClosed D ∧ IsDiscrete D) (F : Finset X) :
    IsClosed (D ∪ (F : Set X)) ∧ IsDiscrete (D ∪ (F : Set X)) :=
  ⟨hD.1.union F.finite_toSet.isClosed,
    hD.2.union F.finite_toSet.isDiscrete hD.1 F.finite_toSet.isClosed⟩

private theorem closure_subset_covered {U : X → Set X} {net : Finset X → ℕ → Set X}
    (hNet : ∀ (D : Set X) (x : X), x ∈ closure D →
      ∃ (s : Finset X) (n : ℕ), (s : Set X) ⊆ D ∧ x ∈ net s n ∧ net s n ⊆ U x)
    {D : Set X} (hD : CoversNetwork U net D) : closure D ⊆ covered U D := by
  intro x hx
  obtain ⟨s, n, hs, hx, hU⟩ := hNet D x hx
  exact hD s hs n ⟨hx, hU⟩

/-- At stage `n`, cover the first `n` classes for each finite subset of the points
already added together with the first `n` points of the original set. -/
private theorem saturate [T1Space X] [LindelofSpace X]
    {U : X → Set X} (hU : ∀ x, IsOpen (U x))
    {net : Finset X → ℕ → Set X}
    (hNet : ∀ (D : Set X) (x : X), x ∈ closure D →
      ∃ (s : Finset X) (n : ℕ), (s : Set X) ⊆ D ∧ x ∈ net s n ∧ net s n ⊆ U x)
    {D : Set X} (hD : IsClosed D ∧ IsDiscrete D) (hne : D.Nonempty) :
    ∃ E : Set X, EndExtends U D E ∧ (IsClosed E ∧ IsDiscrete E) ∧ CoversNetwork U net E := by
  classical
  obtain ⟨e, he⟩ := (hD.1.isLindelof.countable_of_isDiscrete hD.2).exists_eq_range hne
  let initial (n : ℕ) : Finset X := (Finset.range n).image e
  have hadd (n : ℕ) (F : Finset X) :
      ∃ G : Finset X, EndExtends U (D ∪ (F : Set X)) (D ∪ (↑(F ∪ G) : Set X)) ∧
        ∀ s ⊆ initial n ∪ F, ∀ k < n,
          closeClass U (net s k) ⊆ covered U (D ∪ ↑(F ∪ G)) := by
    obtain ⟨G, hEnd, hCover⟩ :=
      cover_finite U (D ∪ (F : Set X)) (fun p : Finset X × ℕ => closeClass U (net p.1 p.2))
        ((initial n ∪ F).powerset.product (Finset.range n)) (fun _ _ hx _ hy => hx.2 hy.1)
    refine ⟨G, ?_, ?_⟩
    · simpa only [Finset.coe_union, Set.union_assoc] using hEnd
    · intro s hs k hk
      have h := hCover (s, k) (Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr hs, Finset.mem_range.mpr hk⟩)
      simpa only [Finset.coe_union, Set.union_assoc] using h
  choose g hgEnd hgCover using hadd
  let F (n : ℕ) : Finset X := Nat.rec ∅ (fun n acc => acc ∪ g n acc) n
  let stage : ℕ → Set X := fun n => D ∪ SetLike.coe (F n)
  let support (n : ℕ) : Finset X := initial n ∪ F n
  have hNext (n : ℕ) : EndExtends U (stage n) (stage (n + 1)) := hgEnd n (F n)
  have hIncreasing (i j : ℕ) (hij : i ≤ j) : EndExtends U (stage i) (stage j) := by
    induction j, hij using Nat.le_induction with
    | base => exact EndExtends.refl _ _
    | succ j _ ih => exact ih.trans (hNext j)
  have hEnd : ∀ i, EndExtends U (stage i) (⋃ j, stage j) :=
    endExtends_iUnion stage fun i j =>
      (le_total i j).imp (hIncreasing i j) (hIncreasing j i)
  have hF : Monotone F :=
    monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  have hSupport : Monotone support := by
    intro i j hij
    exact Finset.union_subset_union
      (Finset.image_subset_image (Finset.range_mono hij)) (hF hij)
  have hUnion : (⋃ n, stage n) ⊆ ⋃ n, SetLike.coe (support n) := by
    intro x hx
    obtain ⟨n, hx⟩ := mem_iUnion.mp hx
    rcases hx with hxD | hxF
    · rw [he] at hxD
      obtain ⟨i, rfl⟩ := hxD
      exact mem_iUnion.mpr ⟨i + 1, Finset.mem_union_left _
        (Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self i)))⟩
    · exact mem_iUnion.mpr ⟨n, Finset.mem_union_right _ hxF⟩
  have hSat : CoversNetwork U net (⋃ n, stage n) := by
    intro s hs k
    have hDir : Directed (· ⊆ ·) (fun n => SetLike.coe (support n)) :=
      (show Monotone (fun n => SetLike.coe (support n)) from
        fun _ _ h => Finset.coe_subset.mpr (hSupport h)).directed_le
    obtain ⟨n, hn⟩ := hDir.exists_mem_subset_of_finset_subset_biUnion (hs.trans hUnion)
    let m := max n (k + 1)
    have hsm : s ⊆ support m :=
      (Finset.coe_subset.mp hn).trans (hSupport (le_max_left n (k + 1)))
    have hkm : k < m := (Nat.lt_succ_self k).trans_le (le_max_right n (k + 1))
    have hC : closeClass U (net s k) ⊆ covered U (stage (m + 1)) :=
      hgCover m (F m) s hsm k hkm
    exact hC.trans (covered_mono (hEnd (m + 1)).1)
  have hStart : EndExtends U D (stage 0) := by
    simpa [stage, F] using EndExtends.refl U D
  exact ⟨⋃ n, stage n, hStart.trans (hEnd 0),
    closedDiscrete_iUnion hU stage (fun n => closedDiscrete_union_finset hD (F n))
      hEnd (closure_subset_covered hNet hSat), hSat⟩

/-- Countable networks indexed by finite supports yield a closed discrete kernel
for each open neighborhood assignment on a Lindelöf space. -/
private theorem isDSpace_of_network [T1Space X] [LindelofSpace X] [Nonempty X]
    (net : Finset X → ℕ → Set X)
    (hNet : ∀ (D : Set X) (x : X) (V : Set X), x ∈ closure D → IsOpen V → x ∈ V →
      ∃ (s : Finset X) (n : ℕ), (s : Set X) ⊆ D ∧ x ∈ net s n ∧ net s n ⊆ V) :
    IsDSpace X := by
  classical
  intro U hU
  have hOpen (x : X) : IsOpen (U x) := (hU x).1
  have hNetU (D : Set X) (x : X) (hx : x ∈ closure D) :=
    hNet D x (U x) hx (hOpen x) (hU x).2
  let Candidate := {D : Set X // (IsClosed D ∧ IsDiscrete D) ∧ CoversNetwork U net D}
  let r (D E : Candidate) : Prop := EndExtends U D.val E.val
  let _ : Std.Refl r := ⟨fun D => EndExtends.refl U D.val⟩
  let _ : Nonempty Candidate := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨D, -, hD, hSat⟩ := saturate hOpen hNetU
      ⟨isClosed_singleton, (Set.finite_singleton x).isDiscrete⟩ ⟨x, mem_singleton x⟩
    exact ⟨⟨D, hD, hSat⟩⟩
  have hBound (C : Set Candidate) (hC : IsChain r C) (hne : C.Nonempty) :
      ∃ ub : Candidate, ∀ D ∈ C, r D ub := by
    let _ : Nonempty C := hne.coe_sort
    let d (i : C) : Set X := i.val.val
    let E := ⋃ i, d i
    have hTotal (i j : C) : EndExtends U (d i) (d j) ∨ EndExtends U (d j) (d i) :=
      hC.total i.prop j.prop
    have hEnd : ∀ i, EndExtends U (d i) E := endExtends_iUnion d hTotal
    have hDirected : Directed (· ⊆ ·) d := fun i j =>
      (hTotal i j).elim (fun h => ⟨j, h.1, Subset.rfl⟩) (fun h => ⟨i, Subset.rfl, h.1⟩)
    -- Every finite support in the union lies in one member of the chain.
    have hSat : CoversNetwork U net E := by
      intro s hs n
      obtain ⟨i, hi⟩ := hDirected.exists_mem_subset_of_finset_subset_biUnion hs
      exact (i.val.prop.2 s hi n).trans (covered_mono (hEnd i).1)
    have hCD : IsClosed E ∧ IsDiscrete E :=
      closedDiscrete_iUnion hOpen d (fun i => i.val.prop.1) hEnd
        (closure_subset_covered hNetU hSat)
    exact ⟨⟨E, hCD, hSat⟩, fun D hD => hEnd ⟨D, hD⟩⟩
  obtain ⟨D, hMax⟩ := exists_maximal_of_nonempty_chains_bounded hBound
    (fun h₁ h₂ => EndExtends.trans h₁ h₂)
  refine ⟨D.val, D.prop.1.1, D.prop.1.2.to_subtype, eq_univ_of_forall ?_⟩
  intro x
  change x ∈ covered U D.val
  by_contra hx
  have hInsert : IsClosed (insert x D.val) ∧ IsDiscrete (insert x D.val) := by
    simpa only [Finset.coe_singleton, Set.union_singleton] using
      closedDiscrete_union_finset D.prop.1 ({x} : Finset X)
  obtain ⟨E, hEnd, hCD, hSat⟩ := saturate hOpen hNetU hInsert ⟨x, mem_insert _ _⟩
  let E' : Candidate := ⟨E, hCD, hSat⟩
  have hDE : r D E' := (endExtends_insert hx).trans hEnd
  have hED : EndExtends U E D.val := hMax E' hDE
  have hxD : x ∈ D.val := hED.1 (hEnd.1 (mem_insert _ _))
  exact hx (mem_covered.mpr ⟨x, hxD, (hU x).2⟩)

end NeighborhoodAssignments

/-- Norm balls centered on countable dense subsets of finite spans give a network
at weak closure points. -/
private theorem exists_weak_network (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    ∃ net : Finset (WeakSpace 𝕜 E) → ℕ → Set (WeakSpace 𝕜 E),
      ∀ (D : Set (WeakSpace 𝕜 E)) (x : WeakSpace 𝕜 E) (V : Set (WeakSpace 𝕜 E)),
        x ∈ closure D → IsOpen V → x ∈ V →
        ∃ (s : Finset (WeakSpace 𝕜 E)) (n : ℕ),
          (s : Set (WeakSpace 𝕜 E)) ⊆ D ∧ x ∈ net s n ∧ net s n ⊆ V := by
  let e := toWeakSpace 𝕜 E
  let span (s : Finset (WeakSpace 𝕜 E)) : Submodule 𝕜 E :=
    Submodule.span 𝕜 (e.symm '' (s : Set (WeakSpace 𝕜 E)))
  have hdense (s : Finset (WeakSpace 𝕜 E)) : ∃ c : ℕ → span s, DenseRange c := by
    let _ : FiniteDimensional 𝕜 (span s) :=
      FiniteDimensional.span_of_finite 𝕜 (s.finite_toSet.image e.symm)
    let _ : ProperSpace (span s) := FiniteDimensional.proper_rclike 𝕜 _
    exact ⟨TopologicalSpace.denseSeq _, TopologicalSpace.denseRange_denseSeq _⟩
  choose c hc using hdense
  let radius (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let net (s : Finset (WeakSpace 𝕜 E)) (i : ℕ) : Set (WeakSpace 𝕜 E) :=
    e.symm ⁻¹' Metric.ball (c s (Nat.unpair i).1 : E) (radius (Nat.unpair i).2)
  refine ⟨net, ?_⟩
  intro D x V hx hV hxV
  let L : Submodule 𝕜 E := Submodule.span 𝕜 (e.symm '' D)
  -- Hahn–Banach identifies the weak and norm closures of the linear span.
  have hn : e.symm x ∈ closure (L : Set E) := by
    let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    have hconv : Convex ℝ (L : Set E) := (L.restrictScalars ℝ).convex
    have hsub : D ⊆ e '' (L : Set E) := by
      intro z hz
      exact ⟨e.symm z, Submodule.subset_span (mem_image_of_mem e.symm hz),
        e.apply_symm_apply z⟩
    have he : x ∈ e '' closure (L : Set E) := by
      rw [show e '' closure (L : Set E) = closure (e '' (L : Set E)) from
        hconv.toWeakSpace_closure 𝕜]
      exact closure_mono hsub hx
    obtain ⟨z, hz, rfl⟩ := he
    simpa only [LinearEquiv.symm_apply_apply] using hz
  have hOpen : IsOpen (e ⁻¹' V) := hV.preimage (toWeakSpaceCLM 𝕜 E).continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOpen (e.symm x) (by
    simpa only [Set.mem_preimage, LinearEquiv.apply_symm_apply] using hxV)
  obtain ⟨n, hnε⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
  have hr : 0 < radius n / 2 := by dsimp [radius]; positivity
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hn (radius n / 2) hr
  obtain ⟨s, hs, a, ha⟩ :=
    (Submodule.mem_span_image_iff_exists_fun (R := 𝕜) (v := e.symm)).mp hy
  have hys : y ∈ span s :=
    (Submodule.mem_span_image_finset_iff_exists_fun (R := 𝕜) (v := e.symm)).mpr ⟨a, ha⟩
  obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp (hc s) ⟨y, hys⟩ (radius n / 2) hr
  have hyc : dist y (c s m : E) < radius n / 2 := hm
  have hxc : dist (e.symm x) (c s m : E) < radius n :=
    (dist_triangle _ y _).trans_lt (by linarith)
  refine ⟨s, Nat.pair m n, hs, ?_, ?_⟩
  · simpa only [net, Nat.unpair_pair, Set.mem_preimage, Metric.mem_ball] using hxc
  · intro z hz
    have hzc : dist (e.symm z) (c s m : E) < radius n := by
      simpa only [net, Nat.unpair_pair, Set.mem_preimage, Metric.mem_ball] using hz
    have hzr : dist (e.symm z) (e.symm x) < ε :=
      (dist_triangle_right _ _ (c s m : E)).trans_lt (by
        linarith [show radius n < ε / 2 from hnε])
    have hzV := hball (show e.symm z ∈ Metric.ball (e.symm x) ε from hzr)
    simpa only [Set.mem_preimage, LinearEquiv.apply_symm_apply] using hzV

end OMA.S_mo_288615

theorem OMA.solution : type_of% @OMA.S_mo_288615.main := by
  intro 𝕜 _ E _ _ _ hLindelof
  let _ : LindelofSpace (WeakSpace 𝕜 E) := hLindelof
  obtain ⟨net, hNet⟩ := OMA.S_mo_288615.exists_weak_network 𝕜 E
  exact OMA.S_mo_288615.isDSpace_of_network net hNet
