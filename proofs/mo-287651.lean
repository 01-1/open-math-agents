import OMAStatements.S_mo_287651

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_287651.main := by
  intro n k f hf hpair
  classical
  have uniq : ∀ (p : ℝ[X]) (r s : Fin n → ℝ), OMA.S_mo_287651.RootList n p r →
      OMA.S_mo_287651.RootList n p s → r = s := by
    rintro p r s ⟨hr, c, hc, rfl⟩ ⟨hs, d, hd, h⟩
    have h2 := congrArg Polynomial.roots h
    have e : ∀ t : Fin n → ℝ, (∏ i, (X - C (t i))).roots = Finset.univ.val.map t := by
      intro t
      rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map t), Multiset.map_map]
      rfl
    rw [roots_C_mul _ hc, roots_C_mul _ hd, e, e, Fin.univ_val_map, Fin.univ_val_map,
      Multiset.coe_eq_coe] at h2
    exact List.ofFn_injective (h2.eq_of_sortedLE hr.sortedLE_ofFn hs.sortedLE_ofFn)
  choose β hβ using hf
  have key : ∀ p q (i j : Fin n), j.val = i.val + 1 → β p i ≤ β q j := by
    intro p q i j hij
    by_cases hpq : p = q
    · subst hpq
      exact (hβ p).1 (Fin.le_iff_val_le_val.mpr (by omega))
    · obtain ⟨g, ⟨α, β1, hα, hβ1, h1, -⟩, ⟨α', β2, hα', hβ2, -, h2'⟩⟩ := hpair p q hpq
      have e1 := uniq _ _ _ hβ1 (hβ p)
      have e2 := uniq _ _ _ hβ2 (hβ q)
      have e3 := uniq _ _ _ hα hα'
      subst e1 e2 e3
      exact (h1 i).trans (h2' i j hij)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    exact ⟨0, fun j => j.elim0⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let a : Fin n → ℝ := fun i => ⨆ j, β j i
  have ha : ∀ j i, β j i ≤ a i := fun j i => le_ciSup (Finite.bddAbove_range (fun j => β j i)) j
  refine ⟨∏ i, (X - C (a i)), fun j => ⟨a, β j, ⟨?_, 1, one_ne_zero, by simp⟩, hβ j,
    fun i => ha j i, ?_⟩⟩
  · intro i i' hii'
    exact ciSup_le fun j => ((hβ j).1 hii').trans (ha j i')
  · intro i i' hii'
    exact ciSup_le fun j' => key j' j i i' hii'
