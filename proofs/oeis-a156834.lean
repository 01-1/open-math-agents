import OMAStatements.S_oeis_a156834

open OMA.S_oeis_a156834

/-- The binomial factor is at least one for every divisor, and larger for a proper divisor
other than one. The unweighted totient sum equals the index. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a156834.main := by
  intro n hn
  have hpos : 0 < n := by omega
  have binomial_pos (d : ℕ) (hd : d ∈ n.divisors) : 0 < (d + n / d - 2).choose (d - 1) := by
    have hdpos := Nat.pos_of_mem_divisors hd
    have hquot := Nat.div_pos (Nat.le_of_dvd hpos (Nat.dvd_of_mem_divisors hd)) hdpos
    exact Nat.choose_pos (by omega)
  constructor
  · intro h
    by_contra hprime
    let d := n.minFac
    have p : d.Prime := Nat.minFac_prime (by omega)
    have hdlt : d < n := (Nat.not_prime_iff_minFac_lt (by omega)).mp hprime
    have dvd : d ∣ n := Nat.minFac_dvd n
    have hd := Nat.mem_divisors.mpr ⟨dvd, ne_of_gt hpos⟩
    have hq : 1 < n / d := by
      by_contra! hsmall
      have hprod := Nat.div_mul_cancel dvd
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsmall with hzero | hone
      · simp [hzero] at hprod
        omega
      · simp [hone] at hprod
        omega
    have hd2 := p.two_le
    have hbin : 1 < (d + n / d - 2).choose (d - 1) := by
      have hne : (d + n / d - 2).choose (d - 1) ≠ 1 := by
        intro hchoose
        have hcases := Nat.choose_eq_one_iff.mp hchoose
        omega
      have hp := binomial_pos d hd
      omega
    have hstrict : (∑ k ∈ n.divisors, k.totient) < a n := by
      unfold a
      apply Finset.sum_lt_sum
      · intro k hk
        calc
          k.totient = k.totient * 1 := (Nat.mul_one _).symm
          _ ≤ k.totient * (k + n / k - 2).choose (k - 1) := Nat.mul_le_mul_left _ (binomial_pos k hk)
      · refine ⟨d, hd, ?_⟩
        calc
          d.totient = d.totient * 1 := (Nat.mul_one _).symm
          _ < d.totient * (d + n / d - 2).choose (d - 1) :=
            Nat.mul_lt_mul_of_pos_left hbin (Nat.totient_pos.mpr p.pos)
    rw [Nat.sum_totient] at hstrict
    omega
  · intro hp
    unfold a
    calc
      (∑ d ∈ n.divisors, d.totient * (d + n / d - 2).choose (d - 1)) =
          ∑ d ∈ n.divisors, d.totient := by
        apply Finset.sum_congr rfl
        intro d hd
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mem_divisors hd) with hone | heq
        · simp [hone]
        · rw [heq]
          have hn' : n + n / n - 2 = n - 1 := by
            rw [Nat.div_self hpos]
            omega
          simp [hn']
      _ = n := Nat.sum_totient n
