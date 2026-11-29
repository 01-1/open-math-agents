import OMAStatements.S_oeis_a289106
import Mathlib

namespace OMA.S_oeis_a289106

lemma aval : a 4 = 17 := by
  have hp : W (17 - 1) = 1 := by decide +kernel
  have hc : Nat.count (fun i => W i = 1) (17 - 1) = 4 - 1 := by decide +kernel
  have := Nat.nth_count (p := fun i => W i = 1) (n := 17 - 1) hp
  rw [hc] at this
  unfold a
  rw [this]

end OMA.S_oeis_a289106

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289106.main) := by
  intro h
  have h1 := h.2 4 (by norm_num)
  rw [OMA.S_oeis_a289106.aval] at h1
  have h2 := h1.2
  push_cast at h2
  norm_num at h2
