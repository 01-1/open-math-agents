import OMAStatements.S_oeis_a289017
import Mathlib

/-!
# OEIS A289017: the conjectured bound fails at n = 1

Here a(1) = 1, so a(1)/1 = 1. For every m with 1.28 <= m < 1.29 the printed strict bound -1 < m - 1
< -1 + m fails at n = 1.
The first letters of the word are read off small iterates by `decide`.
-/

open OMA.S_oeis_a289017 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289017.main) := by
  rintro ⟨m, ⟨hm1, hm2⟩, -, h⟩
  have hp : W 0 = 0 := by decide
  have hc : Nat.count (fun i => W i = 0) 0 = 0 := by decide
  have hn : Nat.nth (fun i => W i = 0) 0 = 0 := by
    have e := Nat.nth_count (p := fun i => W i = 0) hp
    rwa [hc] at e
  have ha : a 1 = 1 := by
    show Nat.nth (fun i => W i = 0) (1 - 1) + 1 = 1
    rw [show (1 : ℕ) - 1 = 0 from rfl, hn]
  obtain ⟨t1, t2⟩ := (h 1 (by norm_num))
  rw [ha] at t1 t2
  push_cast at t1 t2
  linarith
