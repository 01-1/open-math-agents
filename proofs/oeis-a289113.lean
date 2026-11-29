import OMAStatements.S_oeis_a289113
import Mathlib

namespace OMA.S_oeis_a289113

lemma aval : a 3 = 4 := by
  have hp : W (4 - 1) = 0 := by decide +kernel
  have hc : Nat.count (fun i => W i = 0) (4 - 1) = 3 - 1 := by decide +kernel
  have := Nat.nth_count (p := fun i => W i = 0) (n := 4 - 1) hp
  rw [hc] at this
  unfold a
  rw [this]

end OMA.S_oeis_a289113

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289113.main) := by
  intro h
  obtain ⟨m, ⟨hm1, hm2⟩, _, h⟩ := h
  have h1 := h 3 (by norm_num)
  rw [OMA.S_oeis_a289113.aval] at h1
  have h2 := h1.2
  push_cast at h2
  norm_num at hm1 hm2 h2
  linarith
