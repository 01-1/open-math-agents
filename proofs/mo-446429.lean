import OMAStatements.S_mo_446429

open Geometry

namespace OMA.X_mo_446429

private theorem coneOrEqual {V : Type*} [DecidableEq V]
    (K A : Set (Finset V)) (hK : IsRelLowerSet K Finset.Nonempty)
    (hA : IsRelLowerSet A Finset.Nonempty) (hle : A ⊆ K)
    (hcone : ∀ s ∈ K, s ∉ A → ∀ v : V, ({v} : Finset V) ∈ A → insert v s ∈ K) :
    K = A ∨ ∀ v : V, ({v} : Finset V) ∈ A → ∀ s ∈ K, insert v s ∈ K := by
  classical
  by_cases h : K ⊆ A
  · exact Or.inl (Set.Subset.antisymm h hle)
  obtain ⟨t, htK, htA⟩ := Set.not_subset.mp h
  have htne := (hK htK).1
  have extend (s : Finset V) (hs : s ∈ A) : t ∪ s ∈ K := by
    induction s using Finset.induction_on with
    | empty => simpa using htK
    | insert a s _ ih =>
      have hsv : ({a} : Finset V) ∈ A :=
        (hA hs).2 (by simp) (Finset.singleton_nonempty _)
      have htsA : t ∪ s ∉ A :=
        fun hts => htA ((hA hts).2 Finset.subset_union_left htne)
      have htsK : t ∪ s ∈ K := by
        by_cases hsne : s.Nonempty
        · exact ih ((hA hs).2 (Finset.subset_insert _ _) hsne)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hsne, Finset.union_empty]
          exact htK
      simpa [Finset.union_insert] using hcone (t ∪ s) htsK htsA a hsv
  refine Or.inr fun v hv s hsK => ?_
  by_cases hsA : s ∈ A
  · have htsA : t ∪ s ∉ A :=
      fun hts => htA ((hA hts).2 Finset.subset_union_left htne)
    exact (hK (hcone (t ∪ s) (extend s hsA) htsA v hv)).2
      (Finset.insert_subset_insert _ Finset.subset_union_right) (Finset.insert_nonempty _ _)
  · exact hcone s hsK hsA v hv

end OMA.X_mo_446429

open OMA.X_mo_446429

theorem OMA.solution : type_of% @OMA.S_mo_446429.main := by
  constructor
  · intro V _ K A hle hcone
    rcases coneOrEqual K.faces A.faces K.isRelLowerSet_faces A.isRelLowerSet_faces hle hcone
      with h | h
    · exact Or.inl (PreAbstractSimplicialComplex.ext h)
    · exact Or.inr h
  · intro E _ _ _ _ _ _ K A hle hcone hcontr
    rcases coneOrEqual K.faces A.faces K.isRelLowerSet_faces A.isRelLowerSet_faces hle hcone
      with h | h
    · have heq : K.space = A.space := by
        ext x
        simp only [SimplicialComplex.mem_space_iff, h]
      rw [heq]
      exact hcontr
    · obtain ⟨x⟩ : Nonempty A.space := inferInstance
      obtain ⟨s, hs, _⟩ := SimplicialComplex.mem_space_iff.mp x.property
      obtain ⟨v, hv⟩ := (A.isRelLowerSet_faces hs).1
      have hvA : ({v} : Finset E) ∈ A.faces :=
        A.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _)
      have hvK : v ∈ K.space :=
        K.vertices_subset_space (SimplicialComplex.mem_vertices.mpr (hle hvA))
      refine StarConvex.contractibleSpace (x := v) ?_ ⟨v, hvK⟩
      intro y hy a b ha hb hab
      obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.mp hy
      have hface := h v hvA t ht
      apply K.convexHull_subset_space hface
      apply (convex_convexHull ℝ _)
      · exact subset_convexHull ℝ _ (by simp)
      · exact convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hyt
      · exact ha
      · exact hb
      · exact hab
