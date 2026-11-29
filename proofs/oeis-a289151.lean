import OMAStatements.S_oeis_a289151
import Mathlib

namespace OMA.S_oeis_a289151

lemma aval : a 1 = 3 := by
  have hp : W (3 - 1) = 1 := by decide +kernel
  have hc : Nat.count (fun i => W i = 1) (3 - 1) = 1 - 1 := by decide +kernel
  have := Nat.nth_count (p := fun i => W i = 1) (n := 3 - 1) hp
  rw [hc] at this
  unfold a
  rw [this]

end OMA.S_oeis_a289151

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289151.main) := by
  intro h
  obtain ⟨m, ⟨hm1, hm2⟩, _, h⟩ := h
  have h1 := h 1 (by norm_num)
  rw [OMA.S_oeis_a289151.aval] at h1
  have h2 := h1.1
  push_cast at h2
  norm_num at hm1 hm2 h2
  linarith
