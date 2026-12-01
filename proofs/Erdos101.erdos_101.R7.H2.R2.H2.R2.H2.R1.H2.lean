import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R7.H2.R2.H2.R2.H2.R1.H2: fibre averaging for a real-valued
-- function on a finite set.
--
-- Writing F_a = {b in S // c b = c a} for the fibre of c through a, the hypothesis says
--   |S| * m <= K * Σ_{a in S} |F_a|,
-- and Σ_{a in S} |F_a| = Σ_{fibres F of c} |F|^2, because every one of the |F| points of a
-- fibre F contributes |F| once.  If no value r had K * |fibre r| >= m, i.e. K * |F| < m for
-- every fibre, then summing over a in S would give
--   K * Σ_{a in S} |F_a| = Σ_{a in S} K * |F_a| <= |S| * (m - 1) < |S| * m,
-- contradicting the hypothesis.  So some attained value has a large fibre.  (Values r that
-- are not attained give the empty fibre and can never satisfy the conclusion when m > 0;
-- m = 0 is vacuous, as any fibre works.)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1.H2 := by
  classical
  intro α S c K m hS hmain
  rcases Nat.eq_zero_or_pos m with hm | hm
  · -- m = 0: the conclusion `0 ≤ K * |fibre|` is automatic.
    subst hm
    obtain ⟨a, _⟩ := hS
    exact ⟨c a, Nat.zero_le _⟩
  · -- m > 0: suppose every fibre F has K * |F| < m, and sum over a in S.
    by_contra hno
    push_neg at hno
    have hterm : ∀ a ∈ S, K * (S.filter (fun b => c b = c a)).card ≤ m - 1 := by
      intro a _
      have h := hno (c a)
      omega
    -- the hypothesis, with K pulled inside the sum
    have hsum : S.card * m ≤ ∑ a ∈ S, K * (S.filter (fun b => c b = c a)).card := by
      rw [← Finset.mul_sum]
      exact hmain
    -- each of the |S| summands is at most m - 1
    have hupper : ∑ a ∈ S, K * (S.filter (fun b => c b = c a)).card ≤ S.card * (m - 1) := by
      calc ∑ a ∈ S, K * (S.filter (fun b => c b = c a)).card
          ≤ ∑ _a ∈ S, (m - 1) := Finset.sum_le_sum hterm
        _ = S.card * (m - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hlt : S.card * (m - 1) < S.card * m :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Finset.card_pos.mpr hS)
    omega
