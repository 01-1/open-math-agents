import OMAStatements.S_mo_395373
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Choose
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Separation

open Filter Set OMA.S_mo_395373
open scoped Topology

universe u v w

section Forward

variable {X : Type u} {Y : Type v} {ι : Type w} [TopologicalSpace X]

/-- Remove the closures of the earlier members of the family in a well-order. -/
private noncomputable def disjointOpen (V : ι → Set X) (i : ι) : Set X :=
  V i \ closure (⋃ j : {j : ι // WellOrderingRel j i}, V j.1)

private theorem disjointOpen_injective_at {V : ι → Set X} {x : X} {i j : ι}
    (hi : x ∈ disjointOpen V i) (hj : x ∈ disjointOpen V j) : i = j := by
  rcases trichotomous_of WellOrderingRel i j with hij | hij | hji
  · exact (hj.2 (subset_closure (mem_iUnion.mpr ⟨⟨i, hij⟩, hi.1⟩))).elim
  · exact hij
  · exact (hi.2 (subset_closure (mem_iUnion.mpr ⟨⟨j, hji⟩, hj.1⟩))).elim

private theorem union_subset_closure_disjointOpen (V : ι → Set X) :
    (⋃ i, V i) ⊆ closure (⋃ i, disjointOpen V i) := by
  intro x hx
  rw [mem_closure_iff]
  intro U hU hxU
  let I := {i | (U ∩ V i).Nonempty}
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  have hI : I.Nonempty := ⟨k, x, hxU, hk⟩
  obtain ⟨i, hi, hmin⟩ := WellOrderingRel.isWellOrder.wf.has_min I hI
  obtain ⟨y, hyU, hyV⟩ := hi
  refine ⟨y, hyU, mem_iUnion.mpr ⟨i, hyV, ?_⟩⟩
  intro hy
  obtain ⟨z, hzU, hzV⟩ := mem_closure_iff.mp hy U hU hyU
  obtain ⟨j, hzj⟩ := mem_iUnion.mp hzV
  exact hmin j.1 ⟨z, hzU, hzj⟩ j.2

open scoped Classical in
private noncomputable def childLabel (T : LabelledTree X ι) (t : List ι) (i : ι) : Set X :=
  if i :: t ∈ T.nodes then T.label (i :: t) else ∅

private theorem childLabel_open (T : LabelledTree X ι) (t : List ι) (i : ι) :
    IsOpen (childLabel T t i) := by
  classical
  by_cases h : i :: t ∈ T.nodes
  · simpa [childLabel, h] using T.label_open _ h
  · simp [childLabel, h]

private theorem mem_childLabel {T : LabelledTree X ι} {t : List ι} {i : ι} {x : X} :
    x ∈ childLabel T t i ↔ i :: t ∈ T.nodes ∧ x ∈ T.label (i :: t) := by
  classical
  by_cases h : i :: t ∈ T.nodes <;> simp [childLabel, h]

/-- Recursively restrict the labels to open sets that are disjoint among siblings. -/
private noncomputable def region (T : LabelledTree X ι) : List ι → Set X
  | [] => T.label []
  | i :: t => region T t ∩ disjointOpen (childLabel T t) i

private theorem region_open (T : LabelledTree X ι) (t : List ι) : IsOpen (region T t) := by
  induction t with
  | nil => exact T.label_open _ T.root_mem
  | cons i t ih => exact ih.inter ((childLabel_open T t i).sdiff isClosed_closure)

private theorem region_node_label {T : LabelledTree X ι} {t : List ι} {x : X}
    (hx : x ∈ region T t) : t ∈ T.nodes ∧ x ∈ T.label t := by
  cases t with
  | nil => exact ⟨T.root_mem, hx⟩
  | cons i t => exact mem_childLabel.mp hx.2.1

private theorem region_subset_closure_children (T : LabelledTree X ι) (t : List ι) :
    region T t ⊆ closure (⋃ i, region T (i :: t)) := by
  intro x hx
  obtain ⟨ht, hl⟩ := region_node_label hx
  have hChild : (⋃ i : {i : ι // i :: t ∈ T.nodes}, T.label (i.1 :: t)) ⊆
      ⋃ i, childLabel T t i := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨i.1, mem_childLabel.mpr ⟨i.2, hi⟩⟩
  have hClosure : x ∈ closure (⋃ i, disjointOpen (childLabel T t) i) :=
    closure_minimal (union_subset_closure_disjointOpen _) isClosed_closure
      (closure_mono hChild (T.children_dense t ht hl))
  have hInter := (region_open T t).inter_closure
    (show x ∈ region T t ∩ closure (⋃ i, disjointOpen (childLabel T t) i) from ⟨hx, hClosure⟩)
  refine closure_mono ?_ hInter
  rintro y ⟨hy, hy'⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy'
  exact mem_iUnion.mpr ⟨i, hy, hi⟩

private def level (T : LabelledTree X ι) (n : ℕ) : Set X :=
  ⋃ t : {t : List ι // t.length = n}, region T t.1

private theorem level_open (T : LabelledTree X ι) (n : ℕ) : IsOpen (level T n) :=
  isOpen_iUnion fun t => region_open T t.1

private theorem level_dense (T : LabelledTree X ι) (n : ℕ) : Dense (level T n) := by
  induction n with
  | zero =>
    exact T.root_dense.mono
      (subset_iUnion (fun t : {t : List ι // t.length = 0} => region T t.1) ⟨[], rfl⟩)
  | succ n ih =>
    intro x
    refine closure_minimal ?_ isClosed_closure (ih x)
    intro y hy
    obtain ⟨t, ht⟩ := mem_iUnion.mp hy
    refine closure_mono ?_ (region_subset_closure_children T t.1 ht)
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨⟨i :: t.1, by simp [t.2]⟩, hi⟩

private theorem region_unique {T : LabelledTree X ι} {x : X} {s t : List ι}
    (hlen : s.length = t.length) (hs : x ∈ region T s) (ht : x ∈ region T t) :
    s = t := by
  induction s generalizing t with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons i s ih =>
    cases t with
    | nil => simp at hlen
    | cons j t =>
      have heq : s = t := ih (by simpa using hlen) hs.1 ht.1
      subst t
      rw [disjointOpen_injective_at hs.2 ht.2]

private theorem meagre_of_branchCondition [FrechetUrysohnSpace X] [TopologicalSpace Y]
    {T : LabelledTree X ι} {f : X → Y} (hT : BranchCondition T f) :
    IsMeagre {x | ¬ ContinuousAt f x} := by
  change {x | ¬ ContinuousAt f x}ᶜ ∈ residual X
  have hResidual : (⋂ n, level T n) ∈ residual X :=
    countable_iInter_mem.mpr fun n => residual_of_dense_open (level_open T n) (level_dense T n)
  refine Filter.mem_of_superset hResidual ?_
  intro x hx
  change ¬ ¬ ContinuousAt f x
  apply not_not_intro
  apply tendsto_nhds_iff_seq_tendsto.mpr
  have hb : ∀ n, ∃ t : {t : List ι // t.length = n}, x ∈ region T t.1 :=
    fun n => mem_iUnion.mp (mem_iInter.mp hx n)
  choose b hb using hb
  let path : ℕ → List ι := fun n => (b n).1
  have hRoot : path 0 = [] := List.length_eq_zero_iff.mp (b 0).2
  have hNext (n : ℕ) : ∃ i, path (n + 1) = i :: path n := by
    have hn : (path (n + 1)).length = n + 1 := (b (n + 1)).2
    have hr : x ∈ region T (path (n + 1)) := hb (n + 1)
    cases h : path (n + 1) with
    | nil => simp [h] at hn
    | cons i t =>
      rw [h] at hn hr
      have hn' : (path n).length = n := (b n).2
      have hlen : t.length = (path n).length := by
        simpa only [List.length_cons, Nat.add_right_cancel_iff, hn'] using hn
      exact ⟨i, congrArg (List.cons i) (region_unique hlen hr.1 (hb n))⟩
  exact hT.1 path hRoot (fun n => (region_node_label (hb n)).1) hNext x
    (fun n => subset_closure (region_node_label (hb n)).2)

end Forward

section Reverse

variable {X : Type u} {Y : Type v} [TopologicalSpace X]

open scoped Classical in
private noncomputable def shrinkingLabel (U : ℕ → Set X) : List (ULift.{w} (Set X)) → Set X
  | [] => univ
  | i :: t =>
    if IsOpen i.down ∧ closure i.down ⊆ shrinkingLabel U t ∩ U t.length then i.down else ∅

private theorem shrinkingLabel_open (U : ℕ → Set X) (t : List (ULift.{w} (Set X))) :
    IsOpen (shrinkingLabel U t) := by
  classical
  cases t with
  | nil => exact isOpen_univ
  | cons i t =>
    rw [shrinkingLabel]
    split
    next h => exact h.1
    next => exact isOpen_empty

private theorem shrinkingLabel_closure (U : ℕ → Set X) (t : List (ULift.{w} (Set X)))
    (i : ULift.{w} (Set X)) :
    closure (shrinkingLabel U (i :: t)) ⊆ shrinkingLabel U t ∩ U t.length := by
  classical
  rw [shrinkingLabel]
  split
  next h => exact h.2
  next => simp

private noncomputable def shrinkingTree [RegularSpace X] (U : ℕ → Set X)
    (hOpen : ∀ n, IsOpen (U n)) (hDense : ∀ n, Dense (U n)) :
    LabelledTree X (ULift.{w} (Set X)) where
  nodes := univ
  root_mem := mem_univ _
  parent_mem := fun _ => mem_univ _
  label := shrinkingLabel U
  label_open := fun t _ => shrinkingLabel_open U t
  root_dense := dense_univ
  child_subset := fun {_ _} _ =>
    subset_closure.trans ((shrinkingLabel_closure U _ _).trans inter_subset_left)
  children_dense := by
    classical
    intro t _ x hx
    refine closure_mono ?_ ((hDense t.length).open_subset_closure_inter
      (shrinkingLabel_open U t) hx)
    rintro y ⟨hy, hyU⟩
    have hN := ((shrinkingLabel_open U t).inter (hOpen t.length)).mem_nhds ⟨hy, hyU⟩
    obtain ⟨V, ⟨hyV, hVo⟩, hV⟩ := (hasBasis_opens_closure y).mem_iff.mp hN
    exact mem_iUnion.mpr ⟨⟨ULift.up V, mem_univ _⟩, by
      simpa [shrinkingLabel, hVo, hV] using hyV⟩

private theorem treeContinuous_of_meagre [RegularSpace X] [TopologicalSpace Y]
    {f : X → Y} (hm : IsMeagre {x | ¬ ContinuousAt f x}) : TreeContinuous.{u, v, w} f := by
  classical
  obtain ⟨S, hOpen, hDense, hCount, hCover⟩ := mem_residual_iff.mp hm
  obtain ⟨U, hU⟩ := (hCount.insert univ).exists_eq_range (by simp)
  have hBoth (n : ℕ) : IsOpen (U n) ∧ Dense (U n) := by
    have hn : U n ∈ insert univ S := hU.symm ▸ mem_range_self n
    rcases mem_insert_iff.mp hn with hn | hn
    · rw [hn]
      exact ⟨isOpen_univ, dense_univ⟩
    · exact ⟨hOpen _ hn, hDense _ hn⟩
  let T : LabelledTree X (ULift.{w} (Set X)) :=
    shrinkingTree U (fun n => (hBoth n).1) (fun n => (hBoth n).2)
  refine ⟨_, T, ?_, ?_⟩
  · intro b hRoot _ hNext x hx
    have hLen (n : ℕ) : (b n).length = n := by
      induction n with
      | zero => simp [hRoot]
      | succ n ih =>
        obtain ⟨i, hi⟩ := hNext n
        simp [hi, ih]
    have hxU (n : ℕ) : x ∈ U n := by
      obtain ⟨i, hi⟩ := hNext n
      have hn := hx (n + 1)
      change x ∈ closure (shrinkingLabel U (b (n + 1))) at hn
      rw [hi] at hn
      simpa only [hLen n] using (shrinkingLabel_closure U (b n) i hn).2
    have hxS : x ∈ ⋂₀ S := by
      apply mem_sInter.mpr
      intro V hV
      have h : V ∈ range U := hU ▸ mem_insert_of_mem univ hV
      obtain ⟨n, rfl⟩ := h
      exact hxU n
    have hCont : ContinuousAt f x := not_not.mp (hCover hxS)
    exact fun _ hs => hCont.tendsto.comp hs
  · intro t _ hLeaf
    exact (hLeaf (ULift.up ∅) (mem_univ _)).elim

end Reverse

theorem OMA.solution : type_of% @OMA.S_mo_395373.main := by
  intro X Y _ _ f
  constructor
  · rintro ⟨ι, T, hT⟩
    exact meagre_of_branchCondition hT
  · exact treeContinuous_of_meagre
