import OMAReductions.R_Erdos396_erdos_396_R2

/-!
# Step Erdos396.erdos_396.R2.H1

Take `M = (B !) ^ ((k+1)^2)`. Every prime `p ≤ B` divides `B !`, so `p ^ ((k+1)^2)` divides
`M`, hence divides `n + 1 = M (t+1)`, hence divides `centralBinom n` (Catalan integrality:
`n + 1 ∣ centralBinom n`). On the other side, no factor `n - m` with `m ≤ k` is divisible by
`p ^ (k+1)`: otherwise `p ^ (k+1)` would divide `(n + 1) - (n - m) = m + 1 ≤ k + 1 < 2 ^ (k+1)`.
So the `p`-adic valuation of `n.descFactorial (k+1)` is at most `(k+1) * k < (k+1)^2`.
-/

-- Step Erdos396.erdos_396.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2
-- Credit: @SulkBash

namespace Erdos396R2H1

/-- If `p ^ (k+1) ∣ n + 1`, then each factor `n - m` (`m ≤ k`) has valuation at most `k`. -/
lemma val_le_of_pow_dvd_succ {p k n : ℕ} (hp : p.Prime) (hE : p ^ (k+1) ∣ n + 1) :
    ∀ m ≤ k, m ≤ n → (n - m).factorization p ≤ k := by
  intro m hm hmn
  have h2 : k + 1 < 2 ^ (k+1) := Nat.lt_two_pow_self
  have h3 : 2 ^ (k+1) ≤ p ^ (k+1) := Nat.pow_le_pow_left hp.two_le _
  by_contra h
  have h' : k + 1 ≤ (n - m).factorization p := by omega
  have hpos : n - m ≠ 0 := by
    intro h0
    have hnm : n = m := by omega
    subst hnm
    have h1 : p ^ (k+1) ≤ n + 1 := Nat.le_of_dvd (by omega) hE
    omega
  have hd : p ^ (k+1) ∣ n - m := (hp.pow_dvd_iff_le_factorization hpos).mpr h'
  have hsub : p ^ (k+1) ∣ (n + 1) - (n - m) := Nat.dvd_sub hE hd
  have heq : (n + 1) - (n - m) = m + 1 := by omega
  rw [heq] at hsub
  have h1 : p ^ (k+1) ≤ m + 1 := Nat.le_of_dvd (by omega) hsub
  omega

/-- Summing over the factors: the valuation of `n.descFactorial m` is at most `m * k`. -/
lemma descFactorial_val_le {p k n : ℕ} (hp : p.Prime) (hE : p ^ (k+1) ∣ n + 1)
    (hkn : k + 1 ≤ n) : ∀ m ≤ k + 1, (n.descFactorial m).factorization p ≤ m * k := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hne1 : n - m ≠ 0 := by omega
    have hne2 : n.descFactorial m ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    rw [Nat.descFactorial_succ, Nat.factorization_mul hne1 hne2, Finsupp.add_apply]
    have h1 := val_le_of_pow_dvd_succ hp hE m (by omega) (by omega)
    have h2 := ih (by omega)
    nlinarith

end Erdos396R2H1

open Erdos396R2H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2.H1 := by
  intro k B hB hkB
  have hF : 2 ≤ B.factorial := le_trans hB (Nat.self_le_factorial B)
  have hMgt : k + 1 < B.factorial ^ ((k+1)^2) :=
    calc k + 1 < 2 ^ (k+1) := Nat.lt_two_pow_self
      _ ≤ 2 ^ ((k+1)^2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      _ ≤ B.factorial ^ ((k+1)^2) := Nat.pow_le_pow_left hF _
  refine ⟨B.factorial ^ ((k+1)^2), hMgt, ?_, ?_⟩
  · intro p hp hpM
    exact (Nat.Prime.dvd_factorial hp).mp (hp.dvd_of_dvd_pow hpM)
  · intro t p hp hpB
    dsimp only
    set M := B.factorial ^ ((k+1)^2) with hM
    have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    set n := M * (t + 1) - 1 with hn
    have hn1 : n + 1 = M * (t + 1) := by omega
    have hkn : k + 1 ≤ n := by omega
    have hpF : p ∣ B.factorial := (Nat.Prime.dvd_factorial hp).mpr hpB
    have hpE : p ^ ((k+1)^2) ∣ n + 1 := by
      rw [hn1, hM]
      exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hpF _) _
    have hcb : (k+1)^2 ≤ n.centralBinom.factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
        (hpE.trans (Nat.succ_dvd_centralBinom n))
    have hE : p ^ (k+1) ∣ n + 1 := (pow_dvd_pow p (by nlinarith)).trans hpE
    have hd := descFactorial_val_le hp hE hkn (k+1) le_rfl
    nlinarith
