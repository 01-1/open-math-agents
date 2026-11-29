import OMAStatements.S_oeis_a288931
import Mathlib

namespace OMA.S_oeis_a288931

lemma aval : a 2 = 4 := by
  have hp : W (4 - 1) = 1 := by decide +kernel
  have hc : Nat.count (fun i => W i = 1) (4 - 1) = 2 - 1 := by decide +kernel
  have := Nat.nth_count (p := fun i => W i = 1) (n := 4 - 1) hp
  rw [hc] at this
  unfold a
  rw [this]

end OMA.S_oeis_a288931

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288931.main) := by
  intro h
  have h1 := h.2 2 (by norm_num)
  rw [OMA.S_oeis_a288931.aval] at h1
  norm_num at h1
