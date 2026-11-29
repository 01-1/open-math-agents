import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H1: compare valuations: at q in R both sides have exponent sum over T of v_q(p+1), which is at most v_q(n) because prod over T of (p+1) divides sigma*(n) = 2n (sum_udiv_eq_prod of reduction Erdos1052.erdos_1052.R2); for the count, p -> (p+1)/(2 w p) is injective into [1, M/2], since a simple odd prime r dividing p+1 divides that quotient and cannot divide p'+1 for another simple prime p'.

namespace OMA.P_Erdos1052_gcdsimple

theorem prod_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  exact hsum

theorem fac_prod (R : Finset ℕ) (hR : ∀ q ∈ R, q.Prime) (g : ℕ → ℕ) (q : ℕ) :
    (∏ x ∈ R, x ^ g x).factorization q = if q ∈ R then g q else 0 := by
  rw [Nat.factorization_prod (fun x hx => pow_ne_zero _ (hR x hx).ne_zero), Finsupp.finset_sum_apply]
  have h : ∀ x ∈ R, (x ^ g x).factorization q = if x = q then g x else 0 := by
    intro x hx
    rw [(hR x hx).factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']

theorem simple_excl : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
  n.factorization p = 1 → n.factorization q = 1 →
  ∀ r ∈ n.primeFactors, r ≠ 2 → n.factorization r = 1 → r ∣ 1+p → ¬r ∣ 1+q := by
  intro n hn p hpn q hqn hne hp1 hq1 r hrn hr2 hr1 hrp hrq
  have hn0 : n ≠ 0 := hn.2.ne'
  have hrp' : r.Prime := Nat.prime_of_mem_primeFactors hrn
  have hprod := prod_eq hn
  have hqm : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨fun h => hne h.symm, hqn⟩
  have h1 : (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) ∣ 2 * n := by
    rw [← hprod, ← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hpn]
    exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hqm)
  rw [hp1, hq1, pow_one, pow_one] at h1
  have h2 : r ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (mul_dvd_mul hrp hrq).trans h1
  have hcop : Nat.Coprime (r ^ 2) 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hrp' Nat.prime_two).2 hr2)
  have h3 : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left h2
  have h4 := (Nat.Prime.pow_dvd_iff_le_factorization hrp' hn0).mp h3
  omega

theorem step : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ q ∈ R, q ^ n.factorization q
    let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
    let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
    let w := fun p : ℕ => ∏ q ∈ R, q ^ (p + 1).factorization q
    Nat.gcd c (∏ p ∈ T, ordCompl[2] (p + 1)) = ∏ p ∈ A, w p ∧
    ∀ M : ℕ, (A.filter (fun p => p + 1 ≤ M * w p)).card ≤ M / 2 := by
  intro n hn S R c T A w
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := prod_eq hn
  have hS : ∀ p, p ∈ S ↔ p ∈ n.primeFactors ∧ (p ≠ 2 ∧ n.factorization p = 1) :=
    fun p => Finset.mem_filter
  have hR : ∀ q, q ∈ R ↔ q ∈ n.primeFactors ∧ (q ≠ 2 ∧ n.factorization q ≠ 1) :=
    fun q => Finset.mem_filter
  have hT : ∀ p, p ∈ T ↔ p ∈ S ∧ ∃ r ∈ S, r ∣ p + 1 := fun p => Finset.mem_filter
  have hA : ∀ p, p ∈ A ↔ p ∈ T ∧ ∃ q ∈ R, q ∣ p + 1 := fun p => Finset.mem_filter
  have hw : ∀ p, w p = ∏ q ∈ R, q ^ (p + 1).factorization q := fun p => rfl
  have hc : c = ∏ q ∈ R, q ^ n.factorization q := rfl
  clear_value S R c T A w
  have hRprime : ∀ q ∈ R, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors ((hR q).mp hq).1
  have hTS : ∀ p ∈ T, p ∈ S := fun p hp => ((hT p).mp hp).1
  have hTdvd : ∏ p ∈ T, (p + 1) ∣ 2 * n := by
    rw [← hprod]
    have h1 : ∏ p ∈ T, (p + 1) = ∏ p ∈ T, (1 + p ^ n.factorization p) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [((hS p).mp (hTS p hp)).2.2, pow_one, add_comm]
    rw [h1]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    exact ((hS p).mp (hTS p hp)).1
  have hval : ∀ q ∈ R, ∑ p ∈ T, (p + 1).factorization q ≤ n.factorization q := by
    intro q hq
    have hqp := hRprime q hq
    have hq2 : q ≠ 2 := ((hR q).mp hq).2.1
    have hne : ∏ p ∈ T, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)
    have h1 := (Nat.factorization_le_iff_dvd hne (Nat.mul_ne_zero two_ne_zero hn0)).mpr hTdvd q
    rw [Nat.factorization_prod (fun p _ => Nat.succ_ne_zero p), Finsupp.finset_sum_apply,
      Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd
        (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h)), zero_add] at h1
    exact h1
  have hcne : c ≠ 0 := by
    rw [hc]
    exact Finset.prod_ne_zero_iff.mpr (fun q hq => pow_ne_zero _ (hRprime q hq).ne_zero)
  have hmne : ∀ p : ℕ, ordCompl[2] (p + 1) ≠ 0 :=
    fun p => (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)).ne'
  have hPine : ∏ p ∈ T, ordCompl[2] (p + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => hmne p)
  have hwne : ∀ p, w p ≠ 0 := by
    intro p
    rw [hw]
    exact Finset.prod_ne_zero_iff.mpr (fun q hq => pow_ne_zero _ (hRprime q hq).ne_zero)
  have hwfac : ∀ p q, (w p).factorization q = if q ∈ R then (p + 1).factorization q else 0 := by
    intro p q
    rw [hw]
    exact fac_prod R hRprime _ q
  have part1 : Nat.gcd c (∏ p ∈ T, ordCompl[2] (p + 1)) = ∏ p ∈ A, w p := by
    apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hcne)
      (Finset.prod_ne_zero_iff.mpr (fun p _ => hwne p))
    intro q
    rw [Nat.factorization_gcd hcne hPine, Finsupp.inf_apply, hc, fac_prod R hRprime _ q,
      Nat.factorization_prod (fun p _ => hmne p), Finsupp.finset_sum_apply,
      Nat.factorization_prod (fun p _ => hwne p), Finsupp.finset_sum_apply]
    by_cases hq : q ∈ R
    · have hq2 : q ≠ 2 := ((hR q).mp hq).2.1
      have h1 : ∀ p ∈ T, (ordCompl[2] (p + 1)).factorization q = (p + 1).factorization q := by
        intro p _
        rw [Nat.factorization_ordCompl, Finsupp.erase_ne hq2]
      have h2 : ∀ p ∈ A, (w p).factorization q = (p + 1).factorization q := by
        intro p _
        rw [hwfac, if_pos hq]
      rw [if_pos hq, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
      have h3 : ∑ p ∈ A, (p + 1).factorization q = ∑ p ∈ T, (p + 1).factorization q := by
        apply Finset.sum_subset
        · intro p hp
          exact ((hA p).mp hp).1
        · intro p hpT hpA
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hd
          exact hpA ((hA p).mpr ⟨hpT, q, hq, hd⟩)
      rw [h3]
      exact inf_eq_right.mpr (hval q hq)
    · have h2 : ∀ p ∈ A, (w p).factorization q = 0 := by
        intro p _
        rw [hwfac, if_neg hq]
      rw [if_neg hq, Finset.sum_congr rfl h2, Finset.sum_const_zero]
      exact inf_eq_left.mpr (Nat.zero_le _)
  have part2 : ∀ M : ℕ, (A.filter (fun p => p + 1 ≤ M * w p)).card ≤ M / 2 := by
    intro M
    have hwdvd : ∀ p, w p ∣ p + 1 := by
      intro p
      rw [← Nat.factorization_le_iff_dvd (hwne p) (Nat.succ_ne_zero p)]
      intro q
      rw [hwfac]
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    have hwodd : ∀ p, Nat.Coprime 2 (w p) := by
      intro p
      rw [hw]
      apply Nat.Coprime.prod_right
      intro q hq
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes Nat.prime_two (hRprime q hq)).mpr
        (fun h => ((hR q).mp hq).2.1 h.symm)
    have key : ∀ p ∈ A, ∃ k r, p + 1 = w p * (2 * k) ∧ r ∈ S ∧ r ∣ k := by
      intro p hp
      obtain ⟨hpT, _⟩ := (hA p).mp hp
      obtain ⟨hpS, r, hrS, hrd⟩ := (hT p).mp hpT
      obtain ⟨j, hj⟩ := hwdvd p
      obtain ⟨hpS1, hp2, _⟩ := (hS p).mp hpS
      have hpeven : 2 ∣ p + 1 := by
        have hpp := Nat.prime_of_mem_primeFactors hpS1
        rcases hpp.eq_two_or_odd with h | h
        · exact absurd h hp2
        · omega
      have h2j : 2 ∣ j := by
        rw [hj] at hpeven
        exact (hwodd p).dvd_of_dvd_mul_left hpeven
      obtain ⟨k, rfl⟩ := h2j
      refine ⟨k, r, hj, hrS, ?_⟩
      have hrp := Nat.prime_of_mem_primeFactors ((hS r).mp hrS).1
      have hr2 : r ≠ 2 := ((hS r).mp hrS).2.1
      have hrw : Nat.Coprime r (w p) := by
        rw [hw]
        apply Nat.Coprime.prod_right
        intro q hq
        apply Nat.Coprime.pow_right
        refine (Nat.coprime_primes hrp (hRprime q hq)).mpr ?_
        intro hrq
        rw [← hrq] at hq
        exact ((hR r).mp hq).2.2 ((hS r).mp hrS).2.2
      rw [hj] at hrd
      have h1 : r ∣ 2 * k := hrw.dvd_of_dvd_mul_left hrd
      exact ((Nat.coprime_primes hrp Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left h1
    choose! kf rf hkf using key
    have hcard : (A.filter (fun p => p + 1 ≤ M * w p)).card ≤ (Finset.Icc 1 (M / 2)).card := by
      apply Finset.card_le_card_of_injOn kf
      · intro p hp
        have hp' : p ∈ A.filter (fun p => p + 1 ≤ M * w p) := hp
        show kf p ∈ Finset.Icc 1 (M / 2)
        obtain ⟨hpA, hle⟩ := Finset.mem_filter.mp hp'
        obtain ⟨hk, _, _⟩ := hkf p hpA
        have hwpos : 0 < w p := Nat.pos_of_ne_zero (hwne p)
        rw [hk, mul_comm M] at hle
        have h2 : 2 * kf p ≤ M := Nat.le_of_mul_le_mul_left hle hwpos
        have h3 : 0 < kf p := by
          rcases Nat.eq_zero_or_pos (kf p) with h | h
          · rw [h] at hk
            simp at hk
          · exact h
        exact Finset.mem_Icc.mpr ⟨h3, by omega⟩
      · intro p hp p' hp' heq
        have hp1 : p ∈ A.filter (fun p => p + 1 ≤ M * w p) := hp
        have hp1' : p' ∈ A.filter (fun p => p + 1 ≤ M * w p) := hp'
        obtain ⟨hpA, _⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hpA', _⟩ := Finset.mem_filter.mp hp1'
        obtain ⟨hk, hrS, hrk⟩ := hkf p hpA
        obtain ⟨hk', _, _⟩ := hkf p' hpA'
        by_contra hne
        have hpS := (hS p).mp ((hT p).mp ((hA p).mp hpA).1).1
        have hpS' := (hS p').mp ((hT p').mp ((hA p').mp hpA').1).1
        have hrS' := (hS (rf p)).mp hrS
        have hd1 : rf p ∣ 1 + p := by
          rw [add_comm, hk]
          exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hrk 2) _
        have hd2 : rf p ∣ 1 + p' := by
          rw [add_comm, hk', ← heq]
          exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hrk 2) _
        exact simple_excl n hn p hpS.1 p' hpS'.1 hne hpS.2.2 hpS'.2.2 (rf p) hrS'.1 hrS'.2.1
          hrS'.2.2 hd1 hd2
    rw [Nat.card_Icc] at hcard
    omega
  exact ⟨part1, part2⟩

end OMA.P_Erdos1052_gcdsimple

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Erdos1052_gcdsimple.step
