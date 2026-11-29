import OMAStatements.S_oeis_a070864
import Mathlib

namespace OMA.S_oeis_a070864

def F (k d : ℕ) : ℕ := if d ≤ 2 ∨ d % 2 = 0 then 2 * k + 1 else 2 * k + 3

lemma a_succ (m v w : ℕ) (hv : a (m + 2) = v) (h0 : 0 < v) (h1 : v < m + 3)
    (hw : a (m + 3 - v) = w) : a (m + 3) = 2 + w := by
  rw [a]
  have h : 0 < a (m + 2) ∧ a (m + 2) < m + 3 := by rw [hv]; exact ⟨h0, h1⟩
  rw [dif_pos h, hv, hw]

lemma aux : ∀ n, 1 ≤ n → ∀ k d, n = k * k + 2 * k + d → d ≤ 2 * k + 2 → a n = F k d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn1 k d hn hd
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · have hk : k = 0 := by
      by_contra hk
      have h1 : 1 ≤ k := by omega
      have : 1 * 1 ≤ k * k := Nat.mul_le_mul h1 h1
      omega
    subst hk
    have hdn : d = n := by omega
    subst hdn
    interval_cases d <;> simp [a, F]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hk : k ≠ 0 := by
      rintro rfl
      omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have e1 : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by ring
    have hn' : m + 3 = j * j + 4 * j + 3 + d := by omega
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · have h1 := ih (m + 2) (by omega) (by omega) j (2 * j + 2) (by omega) (by omega)
      have f1 : F j (2 * j + 2) = 2 * j + 1 := by
        unfold F; rw [if_pos (Or.inr (by omega))]
      have hv : a (m + 2) = 2 * j + 1 := by rw [h1, f1]
      have h2 := ih (m + 3 - (2 * j + 1)) (by omega) (by omega) j 2 (by omega) (by omega)
      rw [a_succ m _ _ hv (by omega) (by omega) h2]
      unfold F
      split_ifs <;> omega
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      have h1 := ih (m + 2) (by omega) (by omega) (j + 1) e (by omega) (by omega)
      by_cases hc : (e ≤ 2 ∨ e % 2 = 0)
      · have f1 : F (j + 1) e = 2 * j + 3 := by
          unfold F; rw [if_pos hc]; omega
        have hv : a (m + 2) = 2 * j + 3 := by rw [h1, f1]
        by_cases hd2 : e + 1 ≤ 2 * j + 2
        · have h2 := ih (m + 3 - (2 * j + 3)) (by omega) (by omega) j (e + 1) (by omega) (by omega)
          rw [a_succ m _ _ hv (by omega) (by omega) h2]
          unfold F
          split_ifs <;> omega
        · have h2 := ih (m + 3 - (2 * j + 3)) (by omega) (by omega) (j + 1) (e - 2 * j - 2)
            (by omega) (by omega)
          rw [a_succ m _ _ hv (by omega) (by omega) h2]
          unfold F
          split_ifs <;> omega
      · have f1 : F (j + 1) e = 2 * j + 5 := by
          unfold F; rw [if_neg hc]; omega
        have hv : a (m + 2) = 2 * j + 5 := by rw [h1, f1]
        have h2 := ih (m + 3 - (2 * j + 5)) (by omega) (by omega) j (e - 1) (by omega) (by omega)
        rw [a_succ m _ _ hv (by omega) (by omega) h2]
        unfold F
        split_ifs <;> omega

end OMA.S_oeis_a070864

open OMA.S_oeis_a070864 in
theorem OMA.solution : type_of% @OMA.S_oeis_a070864.main := by
  intro n hn
  dsimp only
  have hs : 2 ≤ Nat.sqrt (n + 1) := Nat.le_sqrt.mpr (by omega)
  have h1 := Nat.sqrt_le' (n + 1)
  have h2 := Nat.lt_succ_sqrt' (n + 1)
  obtain ⟨c, hc⟩ : ∃ c, Nat.sqrt (n + 1) = c + 1 := ⟨Nat.sqrt (n + 1) - 1, by omega⟩
  have hk : Nat.sqrt (n + 1) - 1 = c := by omega
  rw [hc] at h1 h2
  have e1 : (c + 1) ^ 2 = c * c + 2 * c + 1 := by ring
  have e2 : (c + 1).succ ^ 2 = c * c + 4 * c + 4 := by simp only [Nat.succ_eq_add_one]; ring
  have e3 : c * (c + 2) = c * c + 2 * c := by ring
  rw [hk]
  have key := aux n (by omega) c (n - c * (c + 2)) (by omega) (by omega)
  rw [key]
  unfold F
  split_ifs <;> omega
