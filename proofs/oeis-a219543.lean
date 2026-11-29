import OMAStatements.S_oeis_a219543

/- Charles R. Greathouse IV gave the congruence argument on OEIS A219543
   on November 22, 2012. https://oeis.org/A219543
   The denominator calculation uses Mathlib's `Bernoulli.vonStaudt_clausen`,
   the integer correction sum from the von Staudt–Clausen theorem. -/

open Finset

private theorem hh : (1 / 2 : ℚ).den = 2 := by
  simpa only [one_div] using Rat.inv_ofNat_den 2

private theorem bm4 (k : ℕ) (hk : 0 < k) :
    (bernoulli (2 * k)).den % 4 = 2 := by
  let ps := (range (2 * k + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ 2 * k
  have ha : 2 ∈ ps := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two, ?_⟩
    simp
  let rs : ℚ := ∑ p ∈ ps.erase 2, (1 : ℚ) / p
  have hb : (∑ p ∈ ps, (1 : ℚ) / p) = 1 / 2 + rs :=
    (add_sum_erase ps (fun p => (1 : ℚ) / p) ha).symm
  have hc : ¬ 2 ∣ rs.den := by
    intro h
    have hx := h.trans (Rat.den_sum_dvd_prod_den (ps.erase 2)
      (fun p => (1 : ℚ) / p))
    obtain ⟨p, hp, hpd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff
      (fun p : ℕ => ((1 : ℚ) / p).den)).mp hx
    have hy : p.Prime := (mem_filter.mp (mem_of_mem_erase hp)).2.1
    have hw : p ≠ 2 := ne_of_mem_erase hp
    rw [show ((1 : ℚ) / p).den = p by simp [hy.ne_zero]] at hpd
    exact hw ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hy).mp hpd).symm
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  change (z : ℚ) = bernoulli (2 * k) + ∑ p ∈ ps, (1 : ℚ) / p at hz
  rw [hb] at hz
  have hq : (bernoulli (2 * k)).den = ((1 / 2 : ℚ) + rs).den := by
    rw [show bernoulli (2 * k) = (z : ℚ) - ((1 / 2 : ℚ) + rs) by linarith,
      Rat.intCast_sub_den]
  have hu : ((1 / 2 : ℚ) + rs).den ∣ 2 * rs.den := by
    simpa only [hh] using Rat.add_den_dvd (1 / 2) rs
  have hv : 2 ∣ ((1 / 2 : ℚ) + rs).den * rs.den := by
    have h := Rat.sub_den_dvd ((1 / 2 : ℚ) + rs) rs
    rwa [add_sub_cancel_right, hh] at h
  have he := (Nat.prime_two.dvd_mul.mp hv).resolve_right hc
  have hn4 : ¬ 4 ∣ ((1 / 2 : ℚ) + rs).den := by
    intro h
    obtain ⟨m, hm⟩ := h.trans hu
    exact hc ⟨m, by omega⟩
  rw [hq]
  rw [Nat.dvd_iff_mod_eq_zero] at he hn4
  omega

private theorem bm9 {n : ℕ}
    (hn : (bernoulli n).den % 9 = 3) : (bernoulli n).den % 4 = 2 := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | hodd
  · have heq : n = 2 * k := by omega
    rw [heq] at hn ⊢
    apply bm4
    by_contra h
    have hz : k = 0 := by omega
    subst k
    change (bernoulli 0).den % 9 = 3 at hn
    rw [bernoulli_zero] at hn
    exact (by decide : (1 : ℚ).den % 9 ≠ 3) hn
  · by_cases h : n = 1
    · subst n
      rw [bernoulli_one, neg_div, Rat.neg_den, hh] <;> decide
    · have hn₁ : 1 < n := by
        obtain ⟨k, hk⟩ := hodd
        omega
      rw [bernoulli_eq_zero_of_odd hodd hn₁] at hn
      exact ((by decide : (0 : ℚ).den % 9 ≠ 3) hn).elim

theorem OMA.solution : type_of% @OMA.S_oeis_a219543.main := by
  intro i j hi hj
  have h4 : (bernoulli i).den ≡ (bernoulli j).den [MOD 4] :=
    (bm9 hi).trans (bm9 hj).symm
  have h9 : (bernoulli i).den ≡ (bernoulli j).den [MOD 9] := hi.trans hj.symm
  exact Nat.modEq_iff_dvd.mp (Nat.mod_lcm h4 h9)
