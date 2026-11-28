
import Mathlib

/-!
# OEIS A240911

Formalized by @krezojh

Source: https://oeis.org/A240911
Conjecture: Charles R. Greathouse IV, Apr 14 2014.

Starting with a(1) = 1, each subsequent term is the
smallest integer greater than the preceding term
that is divisible by its least positive nondivisor.

Conjecture: a(n) < 2n for every positive integer n.
-/

noncomputable section

namespace OMA.S_oeis_a240911

def leastNonDivisor (x : ℕ) : ℕ :=
  if hx : 0 < x then
    Nat.find (show ∃ k : ℕ, 0 < k ∧ ¬ k ∣ x from by
      refine ⟨x + 1, by omega, ?_⟩
      intro h
      have hle := Nat.le_of_dvd hx h
      omega)
  else 1

def step (x : ℕ) : ℕ :=
  let d := leastNonDivisor x
  (x / d + 1) * d

def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => step (a (n + 1))

theorem main (n : ℕ) (hn : 0 < n) :
    a n < 2 * n := by
  sorry

end OMA.S_oeis_a240911
