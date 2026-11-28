import OMAReductions.R_oeis_a234451_R1
import Mathlib

namespace OMA.W

def prAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else prAux n f (d + 1)

def pr (n : ℕ) : Bool := decide (2 ≤ n) && prAux n n 2

theorem prAux_sound (n : ℕ) (hn : 2 ≤ n) : ∀ (f d : ℕ), prAux n f d = true →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ n) → n.Prime := by
  intro f
  induction f with
  | zero => intro d h; simp [prAux] at h
  | succ f ih =>
    intro d h hd
    unfold prAux at h
    split_ifs at h with h1 h2
    · by_contra hp
      have h3 := Nat.minFac_sq_le_self (by omega) hp
      have h4 : n.minFac < d := by
        by_contra hc
        have : d * d ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      exact hd _ (Nat.minFac_prime (by omega)).two_le h4 (Nat.minFac_dvd n)
    · exact ih (d + 1) h (fun m hm hlt => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h5 | h5
        · exact hd m hm h5
        · subst h5; exact fun hdv => h2 (Nat.mod_eq_zero_of_dvd hdv))

theorem pr_sound {n : ℕ} (h : pr n = true) : n.Prime := by
  unfold pr at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact prAux_sound n h.1 n 2 h.2 (fun m hm hlt => by omega)

end OMA.W

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a234451_R1.H1 := by
  intro n h1 hn
  interval_cases n
  · exact ⟨3, 7, 2, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 7, 2, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 9, 2, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 9, 2, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 9, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 9, 2, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 13, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 14, 2, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 14, 2, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 14, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 14, 2, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 18, 2, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 18, 2, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 18, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 18, 2, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 21, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨8, 18, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 21, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 18, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 26, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 26, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 28, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 28, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 28, 4, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 28, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 31, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨8, 28, 4, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 31, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 28, 4, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 36, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 36, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 38, 4, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 36, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨8, 35, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 38, 4, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 42, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 42, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 42, 4, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 42, 3, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 39, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨8, 42, 4, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨12, 39, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 42, 4, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨8, 45, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨12, 42, 4, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 45, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨18, 38, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 54, 4, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 54, 4, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨7, 52, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 54, 4, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 56, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 52, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨9, 54, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨8, 56, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 62, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 62, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 63, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 62, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 63, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨8, 62, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 67, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨18, 54, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 67, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨12, 62, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 70, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨13, 63, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 72, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨8, 70, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 76, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨8, 72, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨9, 72, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 72, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 78, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨12, 72, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨7, 78, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨8, 78, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨9, 78, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 78, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 84, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨12, 78, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨7, 84, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨8, 84, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨9, 84, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 84, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 90, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨12, 84, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨7, 90, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨8, 90, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨9, 90, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 90, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨8, 93, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨12, 90, 6, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 93, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨14, 90, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨12, 93, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨34, 72, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨8, 99, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨18, 90, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 99, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨32, 78, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 108, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 108, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨18, 95, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 108, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨17, 98, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨32, 84, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 114, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 114, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨15, 104, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 114, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨13, 108, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨32, 90, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨42, 81, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨20, 104, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨20, 105, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨48, 78, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 122, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨16, 112, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 126, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 126, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨14, 117, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 126, 7, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 129, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 124, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨21, 114, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨12, 124, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 134, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 134, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨13, 126, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 134, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨27, 114, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨28, 114, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨21, 122, 16, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨36, 108, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨15, 130, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨16, 130, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨21, 126, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨26, 122, 16, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨14, 135, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨20, 130, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨4, 147, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨26, 126, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 147, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨24, 130, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨15, 140, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨16, 140, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨9, 148, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨24, 134, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 154, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨16, 144, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨9, 152, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨8, 154, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 158, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 154, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨11, 154, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨12, 154, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨9, 158, 16, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨24, 144, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨7, 162, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨30, 140, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨9, 162, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨16, 156, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨17, 156, 16, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨30, 144, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 172, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨14, 162, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 172, 16, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 172, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 169, 28, by decide, by decide, by decide, by decide +kernel, OMA.W.pr_sound (by decide +kernel)⟩
  · exact ⟨18, 162, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨19, 162, 18, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 172, 16, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨15, 168, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨16, 168, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨17, 168, 16, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨30, 156, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨15, 172, 18, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨20, 168, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨7, 182, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨28, 162, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 186, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨24, 168, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨25, 168, 18, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨8, 186, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨15, 180, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 186, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨7, 190, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨12, 186, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨3, 196, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨20, 180, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 196, 16, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨6, 196, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨5, 198, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨24, 180, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨15, 190, 16, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨8, 198, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨21, 186, 16, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨10, 198, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨11, 198, 15, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨12, 198, 12, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
  · exact ⟨13, 198, 16, by decide, by decide, by decide, by decide +kernel, by norm_num⟩
