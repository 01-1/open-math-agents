import OMAStatements.S_mo_133310

open Finset OMA.S_mo_133310

namespace OMA.X_mo_133310

theorem mem_sums {p : ℕ} {B C : Finset (ZMod p)} {x : ZMod p} :
    x ∈ sums B C ↔ ∃ b ∈ B, ∃ c ∈ C, b + c = x := by
  constructor
  · intro h
    obtain ⟨⟨b, c⟩, hbc, hx⟩ := mem_image.mp h
    exact ⟨b, (mem_product.mp hbc).1, c, (mem_product.mp hbc).2, hx⟩
  · rintro ⟨b, hb, c, hc, rfl⟩
    exact mem_image.mpr ⟨(b, c), mem_product.mpr ⟨hb, hc⟩, rfl⟩

end OMA.X_mo_133310

open OMA.X_mo_133310

theorem OMA.solution : type_of% @OMA.S_mo_133310.main := by
  intro p _ A r
  constructor
  · rintro ⟨B, C, hB, hC, hd⟩
    obtain ⟨d, hdC⟩ : C.Nonempty := card_pos.mp (by omega)
    let B' := B.image (fun b => b + d)
    let C' := C.image (fun c => c - d)
    let E := sums B C \ A
    let U := A ∪ E
    have hS : sums B C ⊆ U := by
      intro x hx
      by_cases ha : x ∈ A
      · exact mem_union_left _ ha
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, ha⟩)
    have hB' : B'.card = B.card := card_image_of_injective _ fun _ _ h => add_right_cancel h
    have hC' : C'.card = C.card := card_image_of_injective _ fun _ _ h => sub_left_inj.mp h
    have hBU : B' ⊆ U := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      exact hS (mem_sums.mpr ⟨b, hb, d, hdC, rfl⟩)
    have hCU : C' ⊆ centers B' U := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
      apply mem_filter.mpr
      refine ⟨mem_univ _, fun b hb => ?_⟩
      obtain ⟨b, hb0, rfl⟩ := mem_image.mp hb
      apply hS
      exact mem_sums.mpr ⟨b, hb0, c, hc, by abel⟩
    have hsub : sums B C ⊆ sums B' (centers B' U) := by
      intro x hx
      obtain ⟨b, hb, c, hc, rfl⟩ := mem_sums.mp hx
      refine mem_sums.mpr ⟨b + d, mem_image_of_mem _ hb, c - d, hCU (mem_image_of_mem _ hc), ?_⟩
      abel
    have hmiss : (A \ sums B' (centers B' U)).card ≤ (A \ sums B C).card :=
      card_le_card (sdiff_subset_sdiff_right A hsub)
    have hE : E ∈ (univ \ A).powerset := by
      apply mem_powerset.mpr
      exact fun x hx => mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
    change E.card + (A \ sums B C).card ≤ r at hd
    have hcenter := card_le_card hCU
    have hc2 : 2 ≤ (centers B' U).card := by omega
    have hbudget : E.card + (A \ sums B' (centers B' U)).card ≤ r := by omega
    exact ⟨E, hE, by omega, B', mem_powerset.mpr hBU, by omega, hc2, hbudget⟩
  · rintro ⟨E, _, _, B, _, hB, hC, hr⟩
    let C := centers B (A ∪ E)
    refine ⟨B, C, hB, hC, ?_⟩
    have hsub : sums B C \ A ⊆ E := by
      intro x hx
      obtain ⟨hxc, hxa⟩ := mem_sdiff.mp hx
      obtain ⟨b, hb, c, hc, rfl⟩ := mem_sums.mp hxc
      exact (mem_union.mp ((mem_filter.mp hc).2 b hb)).resolve_left hxa
    have hcard := card_le_card hsub
    change E.card + (A \ sums B C).card ≤ r at hr
    unfold distance
    omega
