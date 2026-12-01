import OMAStatements.S_oeis_a347699

open OMA.S_oeis_a347699

namespace OMA.X_oeis_a347699

private def singletons (k : ℕ) : Finset {s : Finset (Fin k) // s.Nonempty} :=
  Finset.univ.map ⟨singletonColumn, by
    intro i j h
    have hv := congrArg Subtype.val h
    simpa [singletonColumn] using hv⟩

private theorem mem_singletons {k : ℕ} (i : Fin k) : singletonColumn i ∈ singletons k := by
  apply Finset.mem_map.mpr
  exact ⟨i, Finset.mem_univ _, rfl⟩

private theorem singletons_le {k l : ℕ} (c : minimalCovers k l) :
    (singletons k).val ≤ c.val := by
  apply Finset.val_le_iff_val_subset.mpr
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (show x ∈ singletons k from hx)
  exact c.property.2 i

private theorem card_singletons (k : ℕ) : (singletons k).val.card = k := by
  change (singletons k).card = k
  simp [singletons]

private def addSingletons (k l : ℕ) : nonzeroMatrices k l ≃ minimalCovers k l where
  toFun m := ⟨m.val + (singletons k).val, by
    refine ⟨?_, fun i => Multiset.mem_add.mpr (Or.inr (mem_singletons i))⟩
    rw [Multiset.card_add, m.property, card_singletons, add_comm]⟩
  invFun c := ⟨c.val - (singletons k).val, by
    rw [Multiset.card_sub (singletons_le c), c.property.1, card_singletons]
    omega⟩
  left_inv m := Subtype.ext Multiset.add_sub_cancel_right
  right_inv c := Subtype.ext (Multiset.sub_add_cancel (singletons_le c))

private theorem relabel_singletons {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (singletons k).val.map (relabel σ) = (singletons k).val := by
  have hr (i : Fin k) : relabel σ (singletonColumn i) = singletonColumn (σ i) := by
    apply Subtype.ext
    simp [relabel, singletonColumn]
  simp only [singletons, Finset.map_val, Multiset.map_map]
  change ((Finset.univ : Finset (Fin k)).val.map (fun i => relabel σ (singletonColumn i))) =
      (Finset.univ : Finset (Fin k)).val.map singletonColumn
  simp_rw [hr]
  have hu : (Finset.univ : Finset (Fin k)).val.map σ = Finset.univ.val := by
    exact congrArg Finset.val (Finset.map_univ_equiv σ)
  calc
    _ = ((Finset.univ : Finset (Fin k)).val.map σ).map singletonColumn :=
      (Multiset.map_map singletonColumn σ _).symm
    _ = _ := by rw [hu]

end OMA.X_oeis_a347699

open OMA.X_oeis_a347699

theorem OMA.solution : type_of% @OMA.S_oeis_a347699.main := by
  intro k l _
  refine ⟨Quot.congr (addSingletons k l) (fun a b => ?_)⟩
  change (∃ σ : Equiv.Perm (Fin k), a.val.map (relabel σ) = b.val) ↔
    (∃ σ : Equiv.Perm (Fin k), (a.val + (singletons k).val).map (relabel σ) =
      b.val + (singletons k).val)
  simp only [Multiset.map_add, relabel_singletons, add_right_cancel_iff]
