import OMAStatements.S_oeis_a286282
import Mathlib

namespace OMA.Helpers_a286282
open OMA.S_oeis_a286282

lemma c_succ (k : ℕ) : (c (k + 1) : ℤ) = ((k : ℤ) + 1) * c k + 1 := by
  show ((((k + 1) * c k + 1 : ℕ)) : ℤ) = _
  push_cast; ring

lemma a_eq (k : ℕ) : a (k + 1) = 2 * (c k : ℤ) - ((k : ℤ) - 1) := by
  unfold a
  rw [show k + 1 - 1 = k by omega]
  push_cast; ring

theorem rec1 (n : ℕ) (hn : 5 ≤ n) :
    a n + (-(n : ℤ) - 2) * a (n - 1) + 3 * ((n : ℤ) - 1) * a (n - 2)
      + (-3 * (n : ℤ) + 8) * a (n - 3) + ((n : ℤ) - 4) * a (n - 4) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = (m + 3) + 1 by omega, show m + 5 - 2 = (m + 2) + 1 by omega,
    show m + 5 - 3 = (m + 1) + 1 by omega, show m + 5 - 4 = m + 1 by omega,
    show m + 5 = (m + 4) + 1 by omega]
  rw [a_eq, a_eq, a_eq, a_eq, a_eq]
  rw [show m + 4 = (m + 3) + 1 by omega, c_succ (m + 3), show m + 3 = (m + 2) + 1 by omega,
    c_succ (m + 2), show m + 2 = (m + 1) + 1 by omega, c_succ (m + 1), c_succ m]
  push_cast
  ring

theorem rec2 (n : ℕ) (hn : 4 ≤ n) :
    ((n : ℤ) + 1) * a n + (-(n : ℤ) ^ 2 + 3 * (n : ℤ) - 27) * a (n - 1)
      + 3 * (-(n : ℤ) ^ 2 + 10 * (n : ℤ) - 13) * a (n - 2)
      + ((n : ℤ) - 3) * (4 * (n : ℤ) - 17) * a (n - 3) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = (m + 2) + 1 by omega, show m + 4 - 2 = (m + 1) + 1 by omega,
    show m + 4 - 3 = m + 1 by omega, show m + 4 = (m + 3) + 1 by omega]
  rw [a_eq, a_eq, a_eq, a_eq]
  rw [show m + 3 = (m + 2) + 1 by omega, c_succ (m + 2), show m + 2 = (m + 1) + 1 by omega,
    c_succ (m + 1), c_succ m]
  push_cast
  ring

theorem result : type_of% @OMA.S_oeis_a286282.main := ⟨rec1, rec2⟩

end OMA.Helpers_a286282

theorem OMA.solution : type_of% @OMA.S_oeis_a286282.main := OMA.Helpers_a286282.result
