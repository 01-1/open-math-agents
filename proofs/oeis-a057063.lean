import OMAStatements.S_oeis_a057063
import Mathlib

namespace OMA.S_oeis_a057063

lemma shift_lemma (r : ℕ) : ∀ i : ℕ,
    afterStages 1 r i = if i = 0 then 1 else afterStages 0 r (i - 1) + 1 := by
  induction r with
  | zero => intro i; cases i <;> simp [afterStages]
  | succ r ih =>
    intro i
    simp only [afterStages]
    by_cases hi : i = 0
    · subst hi
      have : sourcePosition (r + 2) (r + 1 + 1) 0 = 0 := by simp [sourcePosition]
      rw [this, ih]; simp
    · rw [if_neg hi]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hs : sourcePosition (r + 2) (r + 1 + 1) (j + 1) ≠ 0 := by
        unfold sourcePosition
        split_ifs with h
        · omega
        · omega
      have hs2 : sourcePosition (r + 2) (r + 1 + 1) (j + 1) =
          sourcePosition (r + 2) (r + 1 + 0) j + 1 := by
        unfold sourcePosition
        by_cases h : j + 1 < r + 1 + 1
        · have h' : j < r + 1 + 0 := by omega
          rw [if_pos h, if_pos h']
        · have h' : ¬ j < r + 1 + 0 := by omega
          rw [if_neg h, if_neg h']
          have e1 : j + 1 - (r + 1 + 1) = j - (r + 1 + 0) := by omega
          rw [e1]
          have : r + 1 + 1 + (r + 2) * ((j - (r + 1 + 0)) / (r + 2)) +
              ((j - (r + 1 + 0)) % (r + 2) + 1) % (r + 2) =
              (r + 1 + 0 + (r + 2) * ((j - (r + 1 + 0)) / (r + 2)) +
              ((j - (r + 1 + 0)) % (r + 2) + 1) % (r + 2)) + 1 := by ring
          exact this
      rw [ih, if_neg hs, hs2]
      simp

end OMA.S_oeis_a057063

open OMA.S_oeis_a057063 in
theorem OMA.solution : type_of% @OMA.S_oeis_a057063.main := by
  intro n hn
  unfold A057063 A057033
  rw [shift_lemma, if_neg (by omega)]
