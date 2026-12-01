import OMAStatements.S_mo_432243
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432243.main := by
  classical
  intro I hI S X hX p sep ref a b hab
  ext x
  have isolate (s : Finset S) : ∃ i, ∀ y ∈ s, p i y = p i x → y = x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.choice hI, by simp⟩
    | @insert z s hz ih =>
      obtain ⟨i, hi⟩ := ih
      by_cases e : z = x
      · exact ⟨i, by grind⟩
      · have hn : ¬ ∀ j, p j z = p j x := fun h => e (sep _ _ h)
        push_neg at hn
        obtain ⟨j,hj⟩ := hn
        obtain ⟨k,hk⟩ := ref i j
        exact ⟨k, by grind⟩
  obtain ⟨i, hi⟩ := isolate (a.support ∪ b.support)
  have coeff (c : S →₀ ℤ) (hc : c.support ⊆ a.support ∪ b.support) :
      (Finsupp.mapDomain (p i) c) (p i x) = c x := by
    change (∑ y ∈ c.support, Finsupp.single (p i y) (c y)) (p i x) = c x
    rw [Finsupp.finset_sum_apply, Finset.sum_eq_single x]
    · simp
    · intro y hy hne
      have h : p i y ≠ p i x := fun E => hne (hi _ (hc hy) E)
      simp [Finsupp.single_apply, h]
    · intro h
      simp_all
  exact (coeff a Finset.subset_union_left).symm.trans ((congrArg (fun f => f i (p i x)) hab).trans (coeff b Finset.subset_union_right))
