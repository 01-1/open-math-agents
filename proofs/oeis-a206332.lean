import OMAStatements.S_oeis_a206332
import Mathlib

/-!
# A206332: the stated characterization fails at `m = 2`

`A092754` takes the value `1` at `1`, and for `n ≥ 2` its value is
`2 · A092754 (n / 2) + 1` or `+ 2`, which is at least `3` because every value is positive.
So `2` is never a value: `2 ∈ A206332`. But `word 2` is the binary expansion of `3` without
its leading `1`, namely `[1]`, which does not start with `0`. So `2` is not in the right-hand
set, and the two sets differ.
-/

namespace OMA.P206332

open OMA.S_oeis_a206332

lemma A_succ_succ (n : ℕ) : A092754 (n + 2) =
    if (n + 2) % 2 = 0 then 2 * A092754 ((n + 2) / 2) + 1
    else 2 * A092754 ((n + 2) / 2) + 2 := by
  rw [A092754]

lemma A_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ A092754 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · omega
    · rw [A092754]
    · rw [A_succ_succ]
      have := ih ((n + 2) / 2) (by omega) (by omega)
      split_ifs <;> omega

lemma ne_two (n : ℕ) (hn : 1 ≤ n) : A092754 n ≠ 2 := by
  rcases n with _ | _ | n
  · omega
  · rw [A092754]; omega
  · rw [A_succ_succ]
    have := A_pos ((n + 2) / 2) (by omega)
    split_ifs <;> omega

lemma word_two : word 2 = [1] := by
  simp [word]

theorem not_main :
    A206332 ≠ {m : ℕ | 0 < m ∧ (word m).head? = some 0 ∧ (word m).getLast? = some 1} := by
  intro h
  have h2 : (2 : ℕ) ∈ A206332 := ⟨by norm_num, ne_two⟩
  rw [h] at h2
  obtain ⟨-, h3, -⟩ := h2
  rw [word_two] at h3
  simp at h3

end OMA.P206332

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a206332.main) := OMA.P206332.not_main
