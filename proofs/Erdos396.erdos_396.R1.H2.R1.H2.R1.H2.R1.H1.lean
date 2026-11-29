import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1

/-!
# Step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H1

Write `C i = (M / (i+1)) * B!`, so `q = C i * (u + 1) - 1`.
* Every prime `p ≤ B` divides `B!`, hence `C i (u+1)`, so `q ≡ -1 (mod p)` and `p ∤ q`.
* Square sieve: if `p² ∣ q` for a prime `p > B`, then `p² ≤ q < M B! T`, so `p ≤ √(M B! T)`, and
  `C i (u+1) ≡ 1 (mod p²)`. As `C i` is coprime to `p` (its prime factors are at most `max 17 B`), each such
  congruence class meets `range T` in at most `T / p² + 1` points. Summing over `i < 18` and the
  candidates `B < p ≤ √(M B! T)` (telescoping `∑ 1/p² ≤ 1/B`) bounds the bad set.
The counting lemmas `congruence_count` and `telescoping_count` are taken verbatim from the square sieve in
reduction Erdos396.erdos_396.R2 (PR #39760, by @ChristFollower873461).
-/

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1
-- Credit: @SulkBash

namespace Erdos396SquareSieve18

open Finset

/-- One congruence can hit at most once in each full block of length q (from PR #39760). -/
theorem congruence_count (M T q i : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M*(t+1) ≡ i [MOD q])).card ≤ T/q + 1 := by
  classical
  rw [← card_range (T/q + 1)]
  apply card_le_card_of_injOn (fun t => t/q)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' 1 he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t/q = u/q at heq
    rw [heq, hmod] at ht'
    omega

/-- Telescoping bound for the square sieve (from PR #39760). -/
theorem telescoping_count (T B L : ℕ) (hB : 0 < B) :
    (∑ j ∈ range L, (T / (B+j+1)^2 + 1)) + T/(B+L) ≤ T/B + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    let d := B+L+1
    have hd : 0 < d := by dsimp [d]; omega
    have hc : T/d^2*d ≤ T/d := (Nat.le_div_iff_mul_le hd).2 (by
      rw [Nat.mul_assoc, ← sq]; exact Nat.div_mul_le_self _ _)
    have hp : 0 < B+L := by omega
    have ht : T/d^2 + T/d ≤ T/(B+L) := (Nat.le_div_iff_mul_le hp).2 (by
      have hdiv := Nat.div_mul_le_self T d
      change T / d * d ≤ T at hdiv
      calc
        _ = T/d^2*(B+L) + T/d*(B+L) := Nat.add_mul _ _ _
        _ ≤ T/d + T/d*(B+L) := Nat.add_le_add_right
          ((Nat.mul_le_mul_left _ (by dsimp [d]; omega : B+L ≤ d)).trans hc) _
        _ = T/d*d := by change _ = T/d*(B+L+1); ring
        _ ≤ T := hdiv)
    change (∑ j ∈ range L, (T / (B+j+1)^2 + 1)) + (T/d^2 + 1) + T/d ≤ T/B + (L+1)
    omega

end Erdos396SquareSieve18

open Finset Erdos396SquareSieve18 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro B T hB
  dsimp only
  set M := 2431 * Nat.factorial 18 with hM
  have hdivM : ∀ i ∈ range 18, (i + 1) ∣ M := by
    intro i hi
    have hi' := mem_range.mp hi
    rw [hM]
    exact Dvd.dvd.mul_left (Nat.dvd_factorial (by omega) (by omega)) 2431
  -- primes above `B` do not divide the coefficient
  have hnd : ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B < p → ¬ p ∣ M / (i + 1) * B.factorial := by
    intro i hi p hp hBp hdiv
    rcases hp.dvd_mul.mp hdiv with h | h
    · have hMd : p ∣ M := h.trans (Nat.div_dvd_of_dvd (hdivM i hi))
      rw [hM] at hMd
      rcases hp.dvd_mul.mp hMd with h' | h'
      · have h11 : (2431 : ℕ) = 11 * (13 * 17) := by norm_num
        rw [h11] at h'
        rcases hp.dvd_mul.mp h' with h1 | h1
        · have := Nat.le_of_dvd (by norm_num) h1; omega
        · rcases hp.dvd_mul.mp h1 with h2 | h2
          · have := Nat.le_of_dvd (by norm_num) h2; omega
          · have := Nat.le_of_dvd (by norm_num) h2; omega
      · have := (Nat.Prime.dvd_factorial hp).mp h'; omega
    · have := (Nat.Prime.dvd_factorial hp).mp h; omega
  let L := Nat.sqrt (M * B.factorial * T) + 1
  let hit (i j : ℕ) : Finset ℕ :=
    if (B + j + 1).Prime then
      (range T).filter (fun u => (M / (i + 1) * B.factorial) * (u + 1) ≡ 1 [MOD (B + j + 1) ^ 2])
    else ∅
  refine ⟨(range 18).biUnion (fun i => (range L).biUnion (hit i)), ?_, ?_⟩
  · have bound : ∀ i ∈ range 18, ∀ j, (hit i j).card ≤ T / (B + j + 1) ^ 2 + 1 := by
      intro i hi j
      dsimp [hit]
      split
      · rename_i hp
        apply congruence_count
        apply Nat.Coprime.pow_left
        exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (hnd i hi (B + j + 1) hp (by omega))
      · simp
    have bnd : ∀ i ∈ range 18, ((range L).biUnion (hit i)).card ≤ T / B + L := by
      intro i hi
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j _ => bound i hi j)).trans
      exact (Nat.le_add_right _ _).trans (telescoping_count T B L (by omega))
    calc ((range 18).biUnion fun i => (range L).biUnion (hit i)).card
        ≤ ∑ i ∈ range 18, ((range L).biUnion (hit i)).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range 18, (T / B + L) := sum_le_sum bnd
      _ = 18 * (T / B + Nat.sqrt (M * B.factorial * T) + 1) := by
          rw [sum_const, card_range, smul_eq_mul]
          show 18 * (T / B + (Nat.sqrt (M * B.factorial * T) + 1)) =
            18 * (T / B + Nat.sqrt (M * B.factorial * T) + 1)
          ring
  · intro u hu hubad i hi p hpq
    obtain ⟨hp, hpdvd, hq0⟩ := Nat.mem_primeFactors.mp hpq
    have hAi : 0 < M / (i + 1) :=
      Nat.div_pos (Nat.le_of_dvd (by positivity) (hdivM i hi)) (by omega)
    have hpos : 0 < M / (i + 1) * (B.factorial * (u + 1)) := by positivity
    have hq1 : M / (i + 1) * (B.factorial * (u + 1)) - 1 + 1 =
        M / (i + 1) * (B.factorial * (u + 1)) := Nat.sub_add_cancel hpos
    have hBp : B < p := by
      by_contra hle
      push_neg at hle
      have hpB : p ∣ B.factorial := (Nat.Prime.dvd_factorial hp).mpr hle
      have h1 : p ∣ M / (i + 1) * (B.factorial * (u + 1)) :=
        Dvd.dvd.mul_left (Dvd.dvd.mul_right hpB _) _
      rw [← hq1] at h1
      have h2 : p ∣ 1 := (Nat.dvd_add_right hpdvd).mp h1
      exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
    refine ⟨hBp, ?_⟩
    have hge : 0 < (M / (i + 1) * (B.factorial * (u + 1)) - 1).factorization p :=
      hp.factorization_pos_of_dvd hq0 hpdvd
    by_contra hne
    have h2 : 2 ≤ (M / (i + 1) * (B.factorial * (u + 1)) - 1).factorization p := by omega
    have hsq : p ^ 2 ∣ M / (i + 1) * (B.factorial * (u + 1)) - 1 :=
      (hp.pow_dvd_iff_le_factorization hq0).mpr h2
    have hqle : M / (i + 1) * (B.factorial * (u + 1)) ≤ M * B.factorial * T := by
      calc M / (i + 1) * (B.factorial * (u + 1)) ≤ M * (B.factorial * T) :=
            Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.mul_le_mul_left _ (by omega))
        _ = M * B.factorial * T := by ring
    have hp2le : p ^ 2 ≤ M / (i + 1) * (B.factorial * (u + 1)) - 1 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hsq
    have hpL : p ≤ Nat.sqrt (M * B.factorial * T) := Nat.le_sqrt'.mpr (by omega)
    apply hubad
    apply mem_biUnion.mpr ⟨i, hi, ?_⟩
    apply mem_biUnion.mpr ⟨p - (B + 1), mem_range.mpr (by omega), ?_⟩
    have hj : B + (p - (B + 1)) + 1 = p := by omega
    dsimp [hit]
    rw [hj, if_pos hp]
    apply mem_filter.mpr ⟨mem_range.mpr hu, ?_⟩
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by rw [mul_assoc]; omega), mul_assoc]
    exact hsq
