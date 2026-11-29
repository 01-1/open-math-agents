import OMAStatements.S_oeis_a289130
import Mathlib

namespace OMA.S_oeis_a289130

lemma aval : a 1 = 3 := by
  have hp : W (3 - 1) = 1 := by decide +kernel
  have hc : Nat.count (fun i => W i = 1) (3 - 1) = 1 - 1 := by decide +kernel
  have := Nat.nth_count (p := fun i => W i = 1) (n := 3 - 1) hp
  rw [hc] at this
  unfold a
  rw [this]

end OMA.S_oeis_a289130

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289130.main) := by
  intro h
  have h1 := h.2 1 (by norm_num)
  rw [OMA.S_oeis_a289130.aval] at h1
  norm_num at h1
