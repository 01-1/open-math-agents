import OMAStatements.S_mo_165782

open Finset OMA.S_mo_165782

theorem OMA.solution : type_of% @OMA.S_mo_165782.main := by
  intro P L _ _ _ _ line h3 H
  have hs (l : L) : (∑ v ∈ line l, if v ∈ H then (0 : ZMod 2) else 1) =
      ((line l \ H).card : ZMod 2) := by
    calc
      _ = ∑ _ ∈ line l \ H, (1 : ZMod 2) := by
        rw [show line l \ H = (line l).filter (· ∉ H) by ext; simp, sum_filter]
        refine sum_congr rfl fun v _ => ?_
        by_cases h : v ∈ H <;> simp [h]
      _ = _ := by simp
  unfold IsHyperplane
  simp_rw [hs, ZMod.natCast_eq_zero_iff_even]
  apply forall_congr'
  intro l
  have hcard := card_sdiff_add_card_inter (line l) H
  rw [h3] at hcard
  rw [← sdiff_eq_empty_iff_subset, ← card_eq_zero]
  constructor
  · rintro (h | h)
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
  · rintro ⟨k, hk⟩
    omega
