import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1

/-!
# The large-degree cases for the three Erdős 1182 templates

The neighborhood of a vertex in a triangle-free graph is independent. When
it has exactly `k` vertices, use those vertices for all but one template
vertex. If no outside vertex has enough nonneighbors there to complete the
copy, two outside vertices must share a neighbor, so the outside is itself
independent and gives the desired copy together with the original vertex.
-/

open SimpleGraph

namespace Erdos1182LargeDegree

private def template (n mask : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ mask.testBit ((min i j).val * n + (max i j).val) = false
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
  loopless := ⟨by simp⟩

private theorem independentCopy {n m : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin m))
    (s : Finset (Fin m)) (hs : n ≤ s.card) (hind : C.IsIndepSet (s : Set (Fin m))) : G ⊑ Cᶜ := by
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hs
  let e : Fin n ≃ ↥t := Fintype.equivOfCardEq (by simp [ht])
  have hinj : Function.Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
  refine ⟨⟨⟨fun i => (e i).val, ?_⟩, hinj⟩⟩
  intro i j hij
  exact ⟨fun h => hij.ne (hinj h),
    hind (hts (e i).prop) (hts (e j).prop) (fun h => hij.ne (hinj h))⟩

private theorem across {k m : ℕ} (G : SimpleGraph (Fin (k + 1))) [DecidableRel G.Adj]
    (u : Fin (k + 1)) (C : SimpleGraph (Fin m)) (s : Finset (Fin m))
    (hs : s.card = k) (hind : C.IsIndepSet (s : Set (Fin m))) (x : Fin m) (hxs : x ∉ s)
    (good : Finset (Fin m)) (hgood : good ⊆ s) (hcard : good.card = G.degree u)
    (nonedges : ∀ y ∈ good, ¬ C.Adj x y) : G ⊑ Cᶜ := by
  classical
  let a := G.neighborFinset u
  let b := Finset.univ.erase u \ a
  have ha : a.card = good.card := hcard.symm
  have har : ∀ i, i ∈ a ↔ G.Adj u i := fun i => mem_neighborFinset _ _ _
  have hbvar (i : Fin (k + 1)) : i ∈ b ↔ i ≠ u ∧ i ∉ a := by simp [b]
  have hue : u ∉ a := fun h => (har u).mp h |>.ne rfl
  have hsub : a ⊆ Finset.univ.erase u := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨((har i).mp hi).ne.symm, Finset.mem_univ i⟩
  have hrest : b.card = (s \ good).card := by
    change (Finset.univ.erase u \ a).card = (s \ good).card
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_sdiff_of_subset hgood,
      Finset.card_erase_of_mem (Finset.mem_univ u), hs, ha]
    simp
  let e : ↥a ≃ ↥good := Fintype.equivOfCardEq (by simp [ha])
  let f : ↥b ≃ ↥(s \ good) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hrest])
  let assign (i : Fin (k + 1)) : Fin m :=
    if h : i = u then x else if g : i ∈ a then (e ⟨i, g⟩).val else
      (f ⟨i, (hbvar i).mpr ⟨h, g⟩⟩).val
  have atU : assign u = x := by simp [assign]
  have atA (i : Fin (k + 1)) (hi : i ∈ a) : assign i = (e ⟨i, hi⟩).val := by
    have h : i ≠ u := fun z => hue (z ▸ hi)
    simp [assign, h, hi]
  have atB (i : Fin (k + 1)) (hi : i ∈ b) : assign i = (f ⟨i, hi⟩).val := by
    obtain ⟨h, g⟩ := (hbvar i).mp hi
    simp [assign, h, g]
  have lands (i : Fin (k + 1)) (hi : i ≠ u) : assign i ∈ s := by
    by_cases h : i ∈ a
    · rw [atA _ h]
      exact hgood (e ⟨i, h⟩).prop
    · have hib := (hbvar i).mpr ⟨hi, h⟩
      rw [atB _ hib]
      exact (Finset.mem_sdiff.mp (f ⟨i, hib⟩).prop).1
  have injective : Function.Injective assign := by
    intro i j eq
    by_cases hi : i = u
    · subst i
      by_contra hj
      exact hxs (atU ▸ eq.symm ▸ lands j (Ne.symm hj))
    by_cases hj : j = u
    · subst j
      by_contra hu
      exact hxs (atU ▸ eq ▸ lands i hi)
    by_cases ha' : i ∈ a <;> by_cases hb' : j ∈ a
    · rw [atA _ ha', atA _ hb'] at eq
      exact congrArg Subtype.val (e.injective (Subtype.ext eq))
    · have hj' := (hbvar j).mpr ⟨hj, hb'⟩
      rw [atA _ ha', atB _ hj'] at eq
      exact ((Finset.mem_sdiff.mp (f ⟨j, hj'⟩).prop).2
        (eq ▸ (e ⟨i, ha'⟩).prop)).elim
    · have hi' := (hbvar i).mpr ⟨hi, ha'⟩
      rw [atB _ hi', atA _ hb'] at eq
      exact ((Finset.mem_sdiff.mp (f ⟨i, hi'⟩).prop).2
        (eq.symm ▸ (e ⟨j, hb'⟩).prop)).elim
    · have hi' := (hbvar i).mpr ⟨hi, ha'⟩
      have hj' := (hbvar j).mpr ⟨hj, hb'⟩
      rw [atB _ hi', atB _ hj'] at eq
      exact congrArg Subtype.val (f.injective (Subtype.ext eq))
  refine ⟨⟨⟨assign, ?_⟩, injective⟩⟩
  intro i j hij
  have hne : assign i ≠ assign j := fun eq => hij.ne (injective eq)
  refine ⟨hne, ?_⟩
  by_cases hi : i = u
  · subst i
    have hja := (har j).mpr hij
    rw [atU, atA _ hja]
    exact nonedges _ (e ⟨j, hja⟩).prop
  by_cases hj : j = u
  · subst j
    have hia := (har i).mpr hij.symm
    rw [atA _ hia, atU]
    exact fun h => nonedges _ (e ⟨i, hia⟩).prop h.symm
  exact hind (lands i hi) (lands j hj) hne

private theorem highDegree {k : ℕ} (G : SimpleGraph (Fin (k + 1))) [DecidableRel G.Adj]
    (u : Fin (k + 1)) (half : k < 2 * (k + 1 - G.degree u))
    (C : SimpleGraph (Fin (2 * k + 1))) [DecidableRel C.Adj]
    (ht : C.CliqueFree 3) (v : Fin (2 * k + 1)) (hv : k ≤ C.degree v) : G ⊑ Cᶜ := by
  let s := C.neighborFinset v
  have hind : C.IsIndepSet (s : Set (Fin (2 * k + 1))) := by
    simpa [s] using C.isIndepSet_neighborSet_of_triangleFree ht v
  by_cases big : k + 1 ≤ s.card
  · exact independentCopy G C s big hind
  have hsize : s.card = k := by
    change k ≤ s.card at hv
    omega
  have hvnot : v ∉ s := by simp [s]
  let w : Finset (Fin (2 * k + 1)) := Finset.univ \ insert v s
  have hw (x : Fin (2 * k + 1)) : x ∈ w ↔ x ≠ v ∧ x ∉ s := by simp [w, not_or]
  have hvw : v ∉ w := by simp [hw]
  by_cases picked : ∃ x ∈ w, G.degree u ≤ (s.filter fun y => ¬ C.Adj x y).card
  · obtain ⟨x, hx, enough⟩ := picked
    obtain ⟨good, hg, hcard⟩ := Finset.exists_subset_card_eq enough
    exact across G u C s hsize hind x ((hw x).mp hx).2 good (hg.trans (Finset.filter_subset ..)) hcard
      (fun y hy => (Finset.mem_filter.mp (hg hy)).2)
  have plenty (x : Fin (2 * k + 1)) (hx : x ∈ w) :
      k + 1 - G.degree u ≤ (s.filter (C.Adj x)).card := by
    have little : ¬ G.degree u ≤ (s.filter fun y => ¬ C.Adj x y).card := fun h => picked ⟨x, hx, h⟩
    have hc := Finset.card_filter_add_card_filter_not (s := s) (C.Adj x)
    omega
  have cardw : w.card = k := by
    change (Finset.univ \ insert v s).card = k
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_insert_of_notMem hvnot, hsize]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  apply independentCopy G C (insert v w)
  · rw [Finset.card_insert_of_notMem hvw, cardw]
  intro i hi j hj ne edge
  replace hi : i = v ∨ i ∈ w := Finset.mem_insert.mp hi
  replace hj : j = v ∨ j ∈ w := Finset.mem_insert.mp hj
  by_cases iv : i = v
  · have hne : j ≠ v := fun jv => ne (iv.trans jv.symm)
    have hjw := hj.resolve_left hne
    exact ((hw j).mp hjw).2 (C.mem_neighborFinset v j |>.mpr (iv ▸ edge))
  have hiw := hi.resolve_left iv
  by_cases jv : j = v
  · exact ((hw i).mp hiw).2 (C.mem_neighborFinset v i |>.mpr (jv ▸ edge.symm))
  have hjw := hj.resolve_left jv
  let si := s.filter (C.Adj i)
  let sj := s.filter (C.Adj j)
  have hd : Disjoint si sj := Finset.disjoint_left.mpr fun z hzi hzj => by
    exact C.isIndepSet_neighborSet_of_triangleFree ht z
      (Finset.mem_filter.mp hzi).2.symm (Finset.mem_filter.mp hzj).2.symm ne edge
  have hsub : si ∪ sj ⊆ s := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hsize] at hle
  have hsi : k + 1 - G.degree u ≤ si.card := plenty i hiw
  have hsj : k + 1 - G.degree u ≤ sj.card := plenty j hjw
  omega

open OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1

local instance (n mask : ℕ) : DecidableRel (template n mask).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

theorem allTemplates : H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro C inst ht ⟨v, hv⟩
    exact highDegree (k := 8) (template 9 2251801971660822) 2 (by decide) C ht v hv
  · intro C inst ht ⟨v, hv⟩
    exact highDegree (k := 9) (template 10 618970019714747783169716278) 0 (by decide) C ht v hv
  · intro C inst ht ⟨v, hv⟩
    exact highDegree (k := 9) (template 10 72057645653176374) 0 (by decide) C ht v hv

end Erdos1182LargeDegree

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1.H1 :=
  Erdos1182LargeDegree.allTemplates
