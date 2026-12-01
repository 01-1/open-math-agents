import OMAStatements.S_mo_364779
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364779.main := by
  intro S F
  classical
  constructor
  · rintro ⟨T, hT⟩ g hg
    have hn := mt (hT g).mpr hg
    rw [continuous_def] at hn
    push_neg at hn
    obtain ⟨U, hU, hbad⟩ := hn
    exact ⟨U, fun f hf => hU.preimage ((hT f).mp hf), hbad⟩
  · intro h
    let T : TopologicalSpace S := {
      IsOpen := fun U => ∀ f ∈ F, IsOpen (f ⁻¹' U)
      isOpen_univ := fun f _ => by simp
      isOpen_inter := fun U V hU hV f hf => (hU f hf).inter (hV f hf)
      isOpen_sUnion := by
        intro A hA f hf
        rw [Set.preimage_sUnion]
        exact isOpen_biUnion fun U hU => hA U hU f hf }
    refine ⟨T, fun f => ⟨fun hf => ?_, fun hc => ?_⟩⟩
    · exact continuous_def.mpr fun U hU => hU f hf
    · by_contra hn
      obtain ⟨U, hU, hbad⟩ := h f hn
      exact hbad (continuous_def.mp hc U hU)
