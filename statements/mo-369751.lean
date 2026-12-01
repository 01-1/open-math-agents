import Mathlib

/-!
# Boolean ring of unitary divisors / Structure of unitary divisors?
Source: https://mathoverflow.net/questions/369751
-/
namespace OMA.S_mo_369751

def Opens (n : ℕ) := {s : Finset ℕ // ∃ d : ℕ, d ∣ n ∧ s = d.primeFactors}

def Unitary (n : ℕ) := {d : ℕ // d ∣ n ∧ Nat.Coprime d (n / d)}
def radSet (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

theorem main : ∀ n : ℕ, 0 < n → ∃ e : Opens n ≃ Unitary n,
    (∀ s, (e s).val = radSet s.val) ∧
    (∀ s t, radSet ((s.val \ t.val) ∪ (t.val \ s.val)) =
      (e s).val * (e t).val / Nat.gcd (e s).val (e t).val ^ 2) ∧
    (∀ s t, radSet (s.val ∩ t.val) = Nat.gcd (e s).val (e t).val) := by
  sorry
end OMA.S_mo_369751
