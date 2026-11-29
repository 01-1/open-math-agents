import OMAStatements.S_oeis_a288934
import Mathlib

namespace OMA.S_oeis_a288934

lemma aval : a 1 = 1 := by
  have hp : W (1 - 1) = 1 := by decide +kernel
  have hc : Nat.count (fun i => W i = 1) (1 - 1) = 1 - 1 := by decide +kernel
  have := Nat.nth_count (p := fun i => W i = 1) (n := 1 - 1) hp
  rw [hc] at this
  unfold a
  rw [this]

end OMA.S_oeis_a288934

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288934.main) := by
  intro h
  have h1 := h.2 1 (by norm_num)
  rw [OMA.S_oeis_a288934.aval] at h1
  have h2 := h1.2
  push_cast at h2
  norm_num at h2
