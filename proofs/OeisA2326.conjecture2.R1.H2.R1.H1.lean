import OMAReductions.R_OeisA2326_conjecture2_R1_H2_R1

-- No prime p below 1000000 has p^3 dividing 2^(p-1) - 1.
-- Original proof by kernel computation: for every integer p with 2 <= p < 1000000 (prime or not) the kernel
-- evaluates 2^(p-1) modulo p^3 and finds a value other than 1. The range is cut into blocks of 20000 values.
-- A verified range of an open problem (the two known Wieferich primes 1093 and 3511 lie in it), not progress
-- on the general statement.

namespace OMA.A2326

/-- For `p = b, ..., b + f - 1`: `2^(p-1)` is not `1` modulo `p^3`. -/
def wf : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, b => (2 ^ (b + f - 1) % (b + f) ^ 3 != 1) && wf f b

lemma wf_spec : ∀ (f b : ℕ), wf f b = true → ∀ p, b ≤ p → p < b + f → 2 ^ (p - 1) % p ^ 3 ≠ 1 := by
  intro f
  induction f with
  | zero => intro b _ p h1 h2; omega
  | succ f ih =>
    intro b h p h1 h2
    rw [wf, Bool.and_eq_true, bne_iff_ne] at h
    by_cases hp : p = b + f
    · subst hp; exact h.1
    · exact ih b h.2 p h1 (by omega)

lemma mod_eq_one {p : ℕ} (hp : 2 ≤ p) (h : p ^ 3 ∣ 2 ^ (p - 1) - 1) : 2 ^ (p - 1) % p ^ 3 = 1 := by
  obtain ⟨k, hk⟩ := h
  have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have h2 : 2 ^ (p - 1) = p ^ 3 * k + 1 := by omega
  have h3 : 1 < p ^ 3 := Nat.one_lt_pow (by norm_num) (by omega)
  rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt h3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem table (i : ℕ) (hi : i < 49) : wf 20000 (2 + 20000 * i) = true := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in
theorem c49 : wf 19998 980002 = true := by decide +kernel

lemma all_ne (p : ℕ) (h2 : 2 ≤ p) (hN : p < 1000000) : 2 ^ (p - 1) % p ^ 3 ≠ 1 := by
  by_cases g0 : p < 20002
  · exact wf_spec _ _ (table 0 (by norm_num)) p (by omega) (by omega)
  by_cases g1 : p < 40002
  · exact wf_spec _ _ (table 1 (by norm_num)) p (by omega) (by omega)
  by_cases g2 : p < 60002
  · exact wf_spec _ _ (table 2 (by norm_num)) p (by omega) (by omega)
  by_cases g3 : p < 80002
  · exact wf_spec _ _ (table 3 (by norm_num)) p (by omega) (by omega)
  by_cases g4 : p < 100002
  · exact wf_spec _ _ (table 4 (by norm_num)) p (by omega) (by omega)
  by_cases g5 : p < 120002
  · exact wf_spec _ _ (table 5 (by norm_num)) p (by omega) (by omega)
  by_cases g6 : p < 140002
  · exact wf_spec _ _ (table 6 (by norm_num)) p (by omega) (by omega)
  by_cases g7 : p < 160002
  · exact wf_spec _ _ (table 7 (by norm_num)) p (by omega) (by omega)
  by_cases g8 : p < 180002
  · exact wf_spec _ _ (table 8 (by norm_num)) p (by omega) (by omega)
  by_cases g9 : p < 200002
  · exact wf_spec _ _ (table 9 (by norm_num)) p (by omega) (by omega)
  by_cases g10 : p < 220002
  · exact wf_spec _ _ (table 10 (by norm_num)) p (by omega) (by omega)
  by_cases g11 : p < 240002
  · exact wf_spec _ _ (table 11 (by norm_num)) p (by omega) (by omega)
  by_cases g12 : p < 260002
  · exact wf_spec _ _ (table 12 (by norm_num)) p (by omega) (by omega)
  by_cases g13 : p < 280002
  · exact wf_spec _ _ (table 13 (by norm_num)) p (by omega) (by omega)
  by_cases g14 : p < 300002
  · exact wf_spec _ _ (table 14 (by norm_num)) p (by omega) (by omega)
  by_cases g15 : p < 320002
  · exact wf_spec _ _ (table 15 (by norm_num)) p (by omega) (by omega)
  by_cases g16 : p < 340002
  · exact wf_spec _ _ (table 16 (by norm_num)) p (by omega) (by omega)
  by_cases g17 : p < 360002
  · exact wf_spec _ _ (table 17 (by norm_num)) p (by omega) (by omega)
  by_cases g18 : p < 380002
  · exact wf_spec _ _ (table 18 (by norm_num)) p (by omega) (by omega)
  by_cases g19 : p < 400002
  · exact wf_spec _ _ (table 19 (by norm_num)) p (by omega) (by omega)
  by_cases g20 : p < 420002
  · exact wf_spec _ _ (table 20 (by norm_num)) p (by omega) (by omega)
  by_cases g21 : p < 440002
  · exact wf_spec _ _ (table 21 (by norm_num)) p (by omega) (by omega)
  by_cases g22 : p < 460002
  · exact wf_spec _ _ (table 22 (by norm_num)) p (by omega) (by omega)
  by_cases g23 : p < 480002
  · exact wf_spec _ _ (table 23 (by norm_num)) p (by omega) (by omega)
  by_cases g24 : p < 500002
  · exact wf_spec _ _ (table 24 (by norm_num)) p (by omega) (by omega)
  by_cases g25 : p < 520002
  · exact wf_spec _ _ (table 25 (by norm_num)) p (by omega) (by omega)
  by_cases g26 : p < 540002
  · exact wf_spec _ _ (table 26 (by norm_num)) p (by omega) (by omega)
  by_cases g27 : p < 560002
  · exact wf_spec _ _ (table 27 (by norm_num)) p (by omega) (by omega)
  by_cases g28 : p < 580002
  · exact wf_spec _ _ (table 28 (by norm_num)) p (by omega) (by omega)
  by_cases g29 : p < 600002
  · exact wf_spec _ _ (table 29 (by norm_num)) p (by omega) (by omega)
  by_cases g30 : p < 620002
  · exact wf_spec _ _ (table 30 (by norm_num)) p (by omega) (by omega)
  by_cases g31 : p < 640002
  · exact wf_spec _ _ (table 31 (by norm_num)) p (by omega) (by omega)
  by_cases g32 : p < 660002
  · exact wf_spec _ _ (table 32 (by norm_num)) p (by omega) (by omega)
  by_cases g33 : p < 680002
  · exact wf_spec _ _ (table 33 (by norm_num)) p (by omega) (by omega)
  by_cases g34 : p < 700002
  · exact wf_spec _ _ (table 34 (by norm_num)) p (by omega) (by omega)
  by_cases g35 : p < 720002
  · exact wf_spec _ _ (table 35 (by norm_num)) p (by omega) (by omega)
  by_cases g36 : p < 740002
  · exact wf_spec _ _ (table 36 (by norm_num)) p (by omega) (by omega)
  by_cases g37 : p < 760002
  · exact wf_spec _ _ (table 37 (by norm_num)) p (by omega) (by omega)
  by_cases g38 : p < 780002
  · exact wf_spec _ _ (table 38 (by norm_num)) p (by omega) (by omega)
  by_cases g39 : p < 800002
  · exact wf_spec _ _ (table 39 (by norm_num)) p (by omega) (by omega)
  by_cases g40 : p < 820002
  · exact wf_spec _ _ (table 40 (by norm_num)) p (by omega) (by omega)
  by_cases g41 : p < 840002
  · exact wf_spec _ _ (table 41 (by norm_num)) p (by omega) (by omega)
  by_cases g42 : p < 860002
  · exact wf_spec _ _ (table 42 (by norm_num)) p (by omega) (by omega)
  by_cases g43 : p < 880002
  · exact wf_spec _ _ (table 43 (by norm_num)) p (by omega) (by omega)
  by_cases g44 : p < 900002
  · exact wf_spec _ _ (table 44 (by norm_num)) p (by omega) (by omega)
  by_cases g45 : p < 920002
  · exact wf_spec _ _ (table 45 (by norm_num)) p (by omega) (by omega)
  by_cases g46 : p < 940002
  · exact wf_spec _ _ (table 46 (by norm_num)) p (by omega) (by omega)
  by_cases g47 : p < 960002
  · exact wf_spec _ _ (table 47 (by norm_num)) p (by omega) (by omega)
  by_cases g48 : p < 980002
  · exact wf_spec _ _ (table 48 (by norm_num)) p (by omega) (by omega)
  exact wf_spec _ _ c49 p (by omega) (by omega)

end OMA.A2326

theorem OMA.solution : OMA.R_OeisA2326_conjecture2_R1_H2_R1.H1 := by
  intro p hp hlt _ hcube
  exact OMA.A2326.all_ne p hp.two_le hlt (OMA.A2326.mod_eq_one hp.two_le hcube)
