import OMAStatements.S_mo_182878
import Mathlib

open OMA.S_mo_182878

theorem OMA.solution : type_of% @OMA.S_mo_182878.main := by
  classical
  intro n A x
  constructor
  · rintro ⟨hx, hm⟩
    have hits : ∀ a ∈ A, ∃ v ∈ a, v ∉ x := by
      intro a ha
      by_contra! h
      exact hx ⟨a, ha, h⟩
    refine ⟨hits, ?_⟩
    intro v hv
    have hu : Upper A (insert v x) := by
      by_contra hn
      exact hv (hm _ hn (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
    obtain ⟨a, ha, has⟩ := hu
    obtain ⟨w, hw, hwx⟩ := hits a ha
    have hwv : w = v := (Finset.mem_insert.mp (has hw)).resolve_right hwx
    subst w
    refine ⟨a, ha, ?_⟩
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hua, hux⟩
      exact (Finset.mem_insert.mp (has hua)).resolve_right hux
    · rintro rfl
      exact ⟨hw, hv⟩
  · rintro ⟨hits, priv⟩
    constructor
    · rintro ⟨a, ha, has⟩
      obtain ⟨v, hv, hvx⟩ := hits a ha
      exact hvx (has hv)
    · intro y hy hxy v hvy
      by_contra hvx
      obtain ⟨a, ha, hd⟩ := priv v hvx
      apply hy
      refine ⟨a, ha, ?_⟩
      intro u hu
      by_cases hux : u ∈ x
      · exact hxy hux
      · have hud : u ∈ a \ x := Finset.mem_sdiff.mpr ⟨hu, hux⟩
        rw [hd, Finset.mem_singleton] at hud
        exact hud ▸ hvy
