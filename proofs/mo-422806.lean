import OMAStatements.S_mo_422806
import Mathlib

open OMA.S_mo_422806

theorem OMA.solution : type_of% @OMA.S_mo_422806.main := by
  intro A W instA neA neW s hs hs'
  classical
  constructor
  · intro B hB p
    let F (q : Set W) := threshold s B (p ∩ q)
    have monoF : Monotone F := by
      intro x y hxy w hw
      obtain ⟨S, hS, hall⟩ := hw
      have hin : p ∩ x ⊆ p ∩ y := fun z hz => ⟨hz.1, hxy hz.2⟩
      exact ⟨S, hS, fun a ha => hB a hin (hall a ha)⟩
    let q := sSup {x : Set W | x ⊆ F x}
    have hq : q ⊆ F q := by
      apply sSup_le
      intro x hx
      exact hx.trans (monoF (le_sSup hx))
    exact ⟨q, le_antisymm hq (le_sSup (show F q ⊆ F (F q) from monoF hq))⟩
  · refine ⟨fun _ r => rᶜ, ?_⟩
    rintro ⟨q, hq⟩
    have hpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    have hlt : s * (Fintype.card A : ℝ) < Fintype.card A := by nlinarith [mul_pos (sub_pos.mpr hs') hpos]
    let w : W := Classical.choice neW
    have he : w ∈ q ↔ w ∉ q := by
      conv_lhs => rw [hq]
      constructor
      · rintro ⟨S, hS, hall⟩
        have hn : S.Nonempty := by
          by_contra! h
          simp [h] at hS
          linarith [mul_pos hs hpos]
        obtain ⟨a, ha⟩ := hn
        simpa using hall a ha
      · intro hn
        exact ⟨Finset.univ, by simpa using hlt, fun _ _ => by simpa using hn⟩
    tauto
