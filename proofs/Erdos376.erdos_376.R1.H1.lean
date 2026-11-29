import OMAReductions.R_Erdos376_erdos_376_R1

-- Credit: @Oceanswave
/-! Kummer's theorem via Lucas's congruence for odd primes `{3, 5, 7}`
(`Erdos376.erdos_376.R1.H1`). -/

private lemma prime_not_dvd_centralBinom_of_digits {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, (∀ k : ℕ, 2 * ((n / p ^ k) % p) < p) → ¬ (p ∣ n.centralBinom) := by
  have : Fact p.Prime := ⟨hp⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hdig
    rw [Nat.centralBinom_eq_two_mul_choose]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [hp.not_dvd_one]
    · have h0 : 2 * (n % p) < p := by simpa using hdig 0
      let q := n / p
      let r := n % p
      have hq_lt : q < n := Nat.div_lt_self hn_pos hp.one_lt
      have hqr : n = r + p * q := (Nat.mod_add_div n p).symm
      have h2n_mod : (2 * n) % p = 2 * r := by
        rw [hqr, mul_add, ← mul_assoc, mul_comm 2 p, mul_assoc, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt h0
      have h2n_div : (2 * n) / p = 2 * q := by
        rw [hqr, mul_add, ← mul_assoc, mul_comm 2 p, mul_assoc,
          Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt h0, zero_add]
      have hluc : Nat.choose (2 * n) n ≡ Nat.choose (2 * r) r * Nat.choose (2 * q) q [MOD p] := by
        have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * n) (k := n) (p := p)
        rwa [h2n_mod, h2n_div] at h
      have hq_dig : ∀ k : ℕ, 2 * ((q / p ^ k) % p) < p := by
        intro k
        have hdiv : q / p ^ k = n / p ^ (k + 1) := by
          dsimp only [q]
          rw [Nat.div_div_eq_div_mul, ← pow_succ']
        rw [hdiv]
        exact hdig (k + 1)
      have hnot_q : ¬ (p ∣ Nat.choose (2 * q) q) := by
        rw [← Nat.centralBinom_eq_two_mul_choose]
        exact ih q hq_lt hq_dig
      have hnot_r : ¬ (p ∣ Nat.choose (2 * r) r) := by
        intro hdvd
        have hfac_dvd : Nat.choose (2 * r) r ∣ (2 * r).factorial := by
          refine ⟨r.factorial * r.factorial, ?_⟩
          have h := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
          rw [show 2 * r - r = r by omega] at h
          linarith
        have hp_fac : p ∣ (2 * r).factorial := dvd_trans hdvd hfac_dvd
        have hle : p ≤ 2 * r := (hp.dvd_factorial).mp hp_fac
        omega
      intro hdvd
      have hmod0 : Nat.choose (2 * n) n % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hprod0 : (Nat.choose (2 * r) r * Nat.choose (2 * q) q) % p = 0 := by
        rw [← hluc, hmod0]
      have hprod_dvd : p ∣ Nat.choose (2 * r) r * Nat.choose (2 * q) q :=
        Nat.dvd_of_mod_eq_zero hprod0
      rcases hp.dvd_mul.mp hprod_dvd with hr | hq
      · exact hnot_r hr
      · exact hnot_q hq

theorem OMA.solution : OMA.R_Erdos376_erdos_376_R1.H1 := by
  intro h2
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hn, h3, h5, h7⟩ := h2 (N + 1)
  have hc3 : n.centralBinom.Coprime 3 := by
    refine ((Nat.prime_three.coprime_iff_not_dvd).mpr ?_).symm
    exact prime_not_dvd_centralBinom_of_digits Nat.prime_three n (fun k => by have := h3 k; omega)
  have hc5 : n.centralBinom.Coprime 5 := by
    refine (((by decide : Nat.Prime 5).coprime_iff_not_dvd).mpr ?_).symm
    exact prime_not_dvd_centralBinom_of_digits (by decide) n (fun k => by have := h5 k; omega)
  have hc7 : n.centralBinom.Coprime 7 := by
    refine (((by decide : Nat.Prime 7).coprime_iff_not_dvd).mpr ?_).symm
    exact prime_not_dvd_centralBinom_of_digits (by decide) n (fun k => by have := h7 k; omega)
  have hc105 : n.centralBinom.Coprime 105 := by
    rw [show (105 : ℕ) = 3 * (5 * 7) by norm_num]
    exact hc3.mul_right (hc5.mul_right hc7)
  exact ⟨n, hc105, by omega⟩
