import FormalConjectures.ErdosProblems.«44»
open Finset

theorem OMA.solution : type_of% @Erdos44.greedy_sidon_construction := by
  intro N _
  classical
  let f : ℕ × ℕ × ℕ → ℕ := fun t => if t.1 = t.2.1 then (t.2.1 + t.2.2) / 2 else t.2.1 + t.2.2 - t.1
  obtain ⟨A, hA, hmax⟩ := exists_max_image ((Icc 1 N).powerset.filter fun A : Finset ℕ => IsSidon (A : Set ℕ))
    card ⟨∅, by simp [IsSidon]⟩
  rw [mem_filter, mem_powerset] at hA
  refine ⟨A, hA.1, hA.2, ?_⟩
  have hcov : Icc 1 N ⊆ (A ×ˢ A ×ˢ A).image f := by
    intro x hx
    rw [mem_image]
    by_cases hxA : x ∈ A
    · exact ⟨(x, x, x), by simp [hxA], by simp [f]; omega⟩
    · have hins : ¬ IsSidon ((insert x A : Finset ℕ) : Set ℕ) := fun hs => by
        have := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hA.1), hs⟩)
        rw [card_insert_of_notMem hxA] at this; omega
      unfold IsSidon at hins; push_neg at hins
      obtain ⟨a, ha, b, hb, c, hc, d, hd, he, h1, h2⟩ := hins
      have mk1 : ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, x + u = v + w → ∃ t ∈ A ×ˢ A ×ˢ A, f t = x :=
        fun u hu v hv w hw h => if huv : u = v then absurd ((show x = w by omega) ▸ hw) hxA
          else ⟨(u, v, w), by simp [hu, hv, hw], by simp [f, huv]; omega⟩
      have mk2 : ∀ v ∈ A, ∀ w ∈ A, 2 * x = v + w → ∃ t ∈ A ×ˢ A ×ˢ A, f t = x :=
        fun v hv w hw h => ⟨(v, v, w), by simp [hv, hw], by simp [f]; omega⟩
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb hc hd
      rcases ha with e1 | ma <;> rcases hb with e2 | mb <;> rcases hc with e3 | mc <;>
        rcases hd with e4 | md
      · exact (h1 (by omega) (by omega)).elim
      · exact absurd ((show x = d by omega) ▸ md) hxA
      · exact absurd ((show x = c by omega) ▸ mc) hxA
      · exact (h1 (by omega) (by omega)).elim
      · exact absurd ((show x = b by omega) ▸ mb) hxA
      · exact mk2 b mb d md (by omega)
      · exact (h2 (by omega) (by omega)).elim
      · exact mk1 c mc b mb d md (by omega)
      · exact absurd ((show x = a by omega) ▸ ma) hxA
      · exact (h2 (by omega) (by omega)).elim
      · exact mk2 a ma c mc (by omega)
      · exact mk1 d md a ma c mc (by omega)
      · exact (h1 (by omega) (by omega)).elim
      · exact mk1 a ma b mb d md (by omega)
      · exact mk1 b mb a ma c mc (by omega)
      · rcases hA.2 a ma b mb c mc d md he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h1 h2
  calc N = (Icc 1 N).card := by simp
    _ ≤ ((A ×ˢ A ×ˢ A).image f).card := card_le_card hcov
    _ ≤ (A ×ˢ A ×ˢ A).card := card_image_le
    _ = A.card ^ 3 := by simp [card_product]; ring
