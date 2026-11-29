import OMAStatements.S_oeis_a237188
import Mathlib

namespace A237188Proof

/-- A prime `n` divisible by a prime `q` equals `q`; in residue form. -/
theorem res {q n : ℕ} (hq : q.Prime) (hn : n.Prime) : n % q = 0 → n = q := fun h =>
  ((Nat.prime_dvd_prime_iff_eq hq hn).mp (Nat.dvd_of_mod_eq_zero h)).symm

end A237188Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a237188.main := by
  intro p hp h5
  obtain ⟨h1, h2, h3, h4, h5', h6⟩ := hp
  have hge : 2 ≤ p := h1.two_le
  have p2 : p % 2 = 1 := by
    have a := A237188Proof.res Nat.prime_two h1
    have b := A237188Proof.res Nat.prime_two h2
    omega
  have p3 : p % 3 = 2 := by
    have a := A237188Proof.res Nat.prime_three h1
    have b := A237188Proof.res Nat.prime_three h2
    have c := A237188Proof.res Nat.prime_three h5'
    omega
  have p5 : p % 5 = 4 := by
    have a := A237188Proof.res Nat.prime_five h1
    have b := A237188Proof.res Nat.prime_five h2
    have c := A237188Proof.res Nat.prime_five h3
    have d := A237188Proof.res Nat.prime_five h4
    have e := A237188Proof.res Nat.prime_five h5'
    have m : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
    rcases m with m | m | m | m | m <;> omega
  have p7 : p % 7 = 1 ∨ p % 7 = 4 := by
    have q7 : Nat.Prime 7 := by norm_num
    have a := A237188Proof.res q7 h1
    have b := A237188Proof.res q7 h2
    have c := A237188Proof.res q7 h3
    have d := A237188Proof.res q7 h4
    have e := A237188Proof.res q7 h5'
    have f := A237188Proof.res q7 h6
    have m : p % 7 = 0 ∨ p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 3 ∨ p % 7 = 4 ∨ p % 7 = 5 ∨
        p % 7 = 6 := by omega
    rcases m with m | m | m | m | m | m | m <;> omega
  omega
