import OMAReductions.R_OeisA229969_conjecture_5a_R1
import Mathlib

-- Step OeisA229969.conjecture_5a.R1.H1: hypothesis H1 of reduction OeisA229969.conjecture_5a.R1
-- Credit: @prathameshnium. Finite check for 6 ≤ n ≤ 1005.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 175391.

/-! Step OeisA229969.conjecture_5a.R1.H1. -/

namespace OMA.AOeisA229969_conjecture_5aTab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `420` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 420 2

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdiv
    simp only [noDiv] at h
    by_cases h1 : Nat.blt p (d * d) = true
    · rw [Nat.blt_eq] at h1
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : Nat.beq (p % d) 0 = true
      · rw [if_pos h2] at h; exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with h3 | h3
        · subst h3
          exact h2 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) h m h3 hmm hdiv

theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  have hnd := noDiv_sound p 420 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [x, y, z] => (decide (0 < x) && (decide (0 < y) && (decide (0 < z) && (decide (x + y + z = n) && ((decide (x = 2) || (decide (x = 6) || decide (x = 10))) && (isPrimeB (x * y - 1) && (isPrimeB (x * z - 1) && isPrimeB (y * z - 1))))))))
  | _ => false

theorem core_sound (n : ℕ) (w : List ℕ) (h : core n w = true) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧
      (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime := by
  unfold core at h
  split at h
  next x y z =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := h
    exact ⟨x, y, z, a0, a1, a2, a3, (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact a4), isPrimeB_sound _ a5, isPrimeB_sound _ a6, isPrimeB_sound _ a7⟩
  next => exact absurd h Bool.false_ne_true

def go (n x : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, y => if core n [x, y, n - x - y] then [x, y, n - x - y] else go n x f (y + 1)

def find (n : ℕ) : List ℕ := (([2, 6, 10].map fun x => go n x 283 0).find? (· ≠ [])).getD []

theorem c0 : ∀ n < 68, 6 ≤ n → core n (find n) = true := by decide +kernel
theorem c1 : ∀ n < 131, 68 ≤ n → core n (find n) = true := by decide +kernel
theorem c2 : ∀ n < 193, 131 ≤ n → core n (find n) = true := by decide +kernel
theorem c3 : ∀ n < 256, 193 ≤ n → core n (find n) = true := by decide +kernel
theorem c4 : ∀ n < 318, 256 ≤ n → core n (find n) = true := by decide +kernel
theorem c5 : ∀ n < 381, 318 ≤ n → core n (find n) = true := by decide +kernel
theorem c6 : ∀ n < 443, 381 ≤ n → core n (find n) = true := by decide +kernel
theorem c7 : ∀ n < 506, 443 ≤ n → core n (find n) = true := by decide +kernel
theorem c8 : ∀ n < 568, 506 ≤ n → core n (find n) = true := by decide +kernel
theorem c9 : ∀ n < 631, 568 ≤ n → core n (find n) = true := by decide +kernel
theorem c10 : ∀ n < 693, 631 ≤ n → core n (find n) = true := by decide +kernel
theorem c11 : ∀ n < 756, 693 ≤ n → core n (find n) = true := by decide +kernel
theorem c12 : ∀ n < 818, 756 ≤ n → core n (find n) = true := by decide +kernel
theorem c13 : ∀ n < 881, 818 ≤ n → core n (find n) = true := by decide +kernel
theorem c14 : ∀ n < 943, 881 ≤ n → core n (find n) = true := by decide +kernel
theorem c15 : ∀ n < 1006, 943 ≤ n → core n (find n) = true := by decide +kernel

theorem all (n : ℕ) (h : n < 1006) (h' : 6 ≤ n) : core n (find n) = true := by
  rcases lt_or_ge n 68 with h0 | h0; exact c0 n h0 h'
  rcases lt_or_ge n 131 with h1 | h1; exact c1 n h1 h0
  rcases lt_or_ge n 193 with h2 | h2; exact c2 n h2 h1
  rcases lt_or_ge n 256 with h3 | h3; exact c3 n h3 h2
  rcases lt_or_ge n 318 with h4 | h4; exact c4 n h4 h3
  rcases lt_or_ge n 381 with h5 | h5; exact c5 n h5 h4
  rcases lt_or_ge n 443 with h6 | h6; exact c6 n h6 h5
  rcases lt_or_ge n 506 with h7 | h7; exact c7 n h7 h6
  rcases lt_or_ge n 568 with h8 | h8; exact c8 n h8 h7
  rcases lt_or_ge n 631 with h9 | h9; exact c9 n h9 h8
  rcases lt_or_ge n 693 with h10 | h10; exact c10 n h10 h9
  rcases lt_or_ge n 756 with h11 | h11; exact c11 n h11 h10
  rcases lt_or_ge n 818 with h12 | h12; exact c12 n h12 h11
  rcases lt_or_ge n 881 with h13 | h13; exact c13 n h13 h12
  rcases lt_or_ge n 943 with h14 | h14; exact c14 n h14 h13
  exact c15 n h h14

end OMA.AOeisA229969_conjecture_5aTab

open OMA.AOeisA229969_conjecture_5aTab in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_5a_R1.H1 := by
  intro n hn hB
  exact core_sound n _ (all n (by omega) (by omega))
