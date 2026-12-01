import OMAStatements.S_mo_508027
import Mathlib
open OMA.S_mo_508027
theorem OMA.solution : type_of% @OMA.S_mo_508027.main := by
  intro X inst
  classical
  have he : gen (∅ : Family X) = discrete := by ext; simp [gen, discrete]
  refine ⟨he, le_bot_iff.mp ?_, le_antisymm ?_ ?_⟩
  · apply le_trans (iInf_le _ (⟨∅, he⟩ : {F : Family X // gen F = discrete}))
    simp [fd]
  · let x := Classical.choice inst
    let a : Plot X := ⟨0, ⊤, fun _ => x⟩
    have ha : (a.U : Set (E a.n)).Nonempty := ⟨0, Set.mem_univ _⟩
    have hg : gen ({a} : Family X) = discrete := by
      ext p
      constructor
      · intro h u
        obtain ⟨V, ho, hu, hs, hc | ⟨q, hq, g, _, hh⟩⟩ := h u
        · exact ⟨V, ho, hu, hs, hc⟩
        · obtain rfl : q = a := hq
          refine ⟨V, ho, hu, hs, x, ?_⟩
          intro w hw
          obtain ⟨v, _, hv⟩ := hh w hw
          exact hv
      · intro h u
        obtain ⟨V, ho, hu, hs, hc⟩ := h u
        exact ⟨V, ho, hu, hs, Or.inl hc⟩
    apply le_trans (iInf_le _ ⟨{a}, hg, a, rfl, ha⟩)
    apply iSup_le
    rintro ⟨p, hp⟩
    obtain rfl : p = a := hp
    simp [pd, ha, a]
  · apply le_iInf
    intro F
    obtain ⟨p, hp, hn⟩ := F.property.2
    apply le_trans _ (le_iSup (fun t : F.val => pd t.val) ⟨p, hp⟩)
    simp [pd, hn]
