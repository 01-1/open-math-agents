import OMAStatements.S_mo_490911

namespace OMA.Mo490911

private inductive X3 : Type
  | p0
  | p1
  | p2
  deriving DecidableEq

private instance : TopologicalSpace X3 where
  IsOpen s := X3.p2 ∈ s → s = Set.univ
  isOpen_univ _ := rfl
  isOpen_inter s t hs ht h2 := by
    rw [hs h2.1, ht h2.2, Set.inter_univ]
  isOpen_sUnion S hS h2 := by
    rcases Set.mem_sUnion.mp h2 with ⟨t, htS, h2t⟩
    exact Set.eq_univ_of_subset (Set.subset_sUnion_of_mem htS) (hS t htS h2t)

private lemma mem_closure_X3 (A : Set X3) (x : X3) :
    x ∈ closure A ↔ x ∈ A ∨ (x = X3.p2 ∧ A.Nonempty) := by
  constructor
  · intro hx
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp at hx
    · have hclosed : IsClosed (A ∪ {X3.p2}) := by
        rw [← isOpen_compl_iff]
        intro h2
        exact absurd (Or.inr rfl) h2
      have hsub : closure A ⊆ A ∪ {X3.p2} := closure_minimal Set.subset_union_left hclosed
      rcases hsub hx with hxA | hx2
      · exact Or.inl hxA
      · exact Or.inr ⟨hx2, hne⟩
  · rintro (hxA | ⟨rfl, ⟨a, haA⟩⟩)
    · exact subset_closure hxA
    · rw [mem_closure_iff]
      intro U hU h2U
      have hUuniv : U = Set.univ := hU h2U
      rw [hUuniv]
      exact ⟨a, trivial, haA⟩

private lemma p3_X3 :
    ∀ U₁ U₂ U₃ : Set X3, IsOpen U₁ → IsOpen U₂ → IsOpen U₃ →
      closure (U₂ ∩ U₃) ∩ closure (U₁ ∩ U₃) ∩ closure (U₁ ∩ U₂) ⊆ closure (U₁ ∩ U₂ ∩ U₃) := by
  intro U₁ U₂ U₃ hU₁ hU₂ hU₃ x ⟨⟨hx23, hx13⟩, hx12⟩
  rw [mem_closure_X3] at hx23 hx13 hx12 ⊢
  by_cases hx2 : x = X3.p2
  · right
    refine ⟨hx2, ?_⟩
    have hne23 : (U₂ ∩ U₃).Nonempty := hx23.elim (fun h => ⟨x, h⟩) (fun h => h.2)
    have hne13 : (U₁ ∩ U₃).Nonempty := hx13.elim (fun h => ⟨x, h⟩) (fun h => h.2)
    have hne12 : (U₁ ∩ U₂).Nonempty := hx12.elim (fun h => ⟨x, h⟩) (fun h => h.2)
    by_cases h1 : X3.p2 ∈ U₁
    · rcases hne23 with ⟨a, ha2, ha3⟩
      exact ⟨a, ⟨by rw [hU₁ h1]; trivial, ha2⟩, ha3⟩
    · by_cases h2 : X3.p2 ∈ U₂
      · rcases hne13 with ⟨a, ha1, ha3⟩
        exact ⟨a, ⟨ha1, by rw [hU₂ h2]; trivial⟩, ha3⟩
      · by_cases h3 : X3.p2 ∈ U₃
        · rcases hne12 with ⟨a, ha1, ha2⟩
          exact ⟨a, ⟨ha1, ha2⟩, by rw [hU₃ h3]; trivial⟩
        · rcases hne23 with ⟨a, ha2, ha3⟩
          rcases hne13 with ⟨b, hb1, hb3⟩
          rcases hne12 with ⟨c, hc1, hc2⟩
          cases a <;> cases b <;> cases c
          · exact ⟨X3.p0, ⟨hb1, ha2⟩, ha3⟩
          · exact ⟨X3.p0, ⟨hb1, ha2⟩, ha3⟩
          · exact absurd hc1 h1
          · exact ⟨X3.p0, ⟨hc1, ha2⟩, ha3⟩
          · exact ⟨X3.p1, ⟨hb1, hc2⟩, hb3⟩
          · exact absurd hc1 h1
          · exact absurd hb1 h1
          · exact absurd hb1 h1
          · exact absurd hb1 h1
          · exact ⟨X3.p0, ⟨hb1, hc2⟩, hb3⟩
          · exact ⟨X3.p1, ⟨hc1, ha2⟩, ha3⟩
          · exact absurd hc1 h1
          · exact ⟨X3.p1, ⟨hb1, ha2⟩, ha3⟩
          · exact ⟨X3.p1, ⟨hb1, ha2⟩, ha3⟩
          · exact absurd hc1 h1
          · exact absurd hb1 h1
          · exact absurd hb1 h1
          · exact absurd hb1 h1
          · exact absurd ha2 h2
          · exact absurd ha2 h2
          · exact absurd ha2 h2
          · exact absurd ha2 h2
          · exact absurd ha2 h2
          · exact absurd ha2 h2
          · exact absurd ha2 h2
          · exact absurd ha2 h2
          · exact absurd ha2 h2
  · left
    have h23 : x ∈ U₂ ∩ U₃ := hx23.resolve_right (fun h => hx2 h.1)
    have h13 : x ∈ U₁ ∩ U₃ := hx13.resolve_right (fun h => hx2 h.1)
    exact ⟨⟨h13.1, h23.1⟩, h23.2⟩

private lemma not_ed_X3 : ¬ ExtremallyDisconnected X3 := by
  intro hed
  have hopen0 : IsOpen ({X3.p0} : Set X3) := by
    intro h2
    exact X3.noConfusion h2
  have hopencl : IsOpen (closure ({X3.p0} : Set X3)) := hed.open_closure _ hopen0
  have h2cl : X3.p2 ∈ closure ({X3.p0} : Set X3) :=
    (mem_closure_X3 _ _).mpr (Or.inr ⟨rfl, ⟨X3.p0, rfl⟩⟩)
  have huniv : closure ({X3.p0} : Set X3) = Set.univ := hopencl h2cl
  have h1cl : X3.p1 ∈ closure ({X3.p0} : Set X3) := by rw [huniv]; trivial
  rcases (mem_closure_X3 _ _).mp h1cl with h10 | ⟨h12, _⟩
  · exact X3.noConfusion h10
  · exact X3.noConfusion h12

end OMA.Mo490911

theorem OMA.solution : type_of% @OMA.S_mo_490911.main :=
  ⟨OMA.Mo490911.X3, inferInstance, OMA.Mo490911.p3_X3, OMA.Mo490911.not_ed_X3⟩
