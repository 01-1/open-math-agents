import OMAReductions.R_oeis_a099940_R1

namespace A099940H1

open OMA.S_oeis_a099940 OMA.R_oeis_a099940_R1

lemma mem_erase2 {T : Finset ℕ} {i m x : ℕ} :
    x ∈ (T.erase i).erase m ↔ x ∈ T ∧ x ≠ i ∧ x ≠ m := by
  simp only [Finset.mem_erase]
  tauto

lemma pair_dvd_prod {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    x * y ∣ ∏ j ∈ S, j := by
  rw [← Finset.mul_prod_erase S (fun j => j) hx]
  have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨fun h => hxy h.symm, hy⟩
  rw [← Finset.mul_prod_erase (S.erase x) (fun j => j) hy']
  exact mul_dvd_mul_left x (dvd_mul_right y _)

/-- Two distinct multiples of `q` cannot both be among `i` and `n - i`. -/
lemma not_both {n q i x y : ℕ} (hqn : ¬ q ∣ n) (hin : i ≤ n) (hx : q ∣ x) (hy : q ∣ y)
    (hxy : x ≠ y) (ox : x = i ∨ x = n - i) (oy : y = i ∨ y = n - i) : False := by
  apply hqn
  have key : q ∣ i ∧ q ∣ n - i := by
    rcases ox with rfl | rfl <;> rcases oy with rfl | rfl
    · exact absurd rfl hxy
    · exact ⟨hx, hy⟩
    · exact ⟨hy, hx⟩
    · exact absurd rfl hxy
  have h := dvd_add key.1 key.2
  rwa [Nat.add_sub_cancel' hin] at h

/-- Two distinct totatives divisible by `q ^ k` cover every term. -/
lemma term_of_two {n q k a b : ℕ} (hqn : ¬ q ∣ n) (ha : a ∈ totatives n) (hb : b ∈ totatives n)
    (hab : a ≠ b) (hqa : q ∣ a) (hqb : q ∣ b) (hka : q ^ k ∣ a) (hkb : q ^ k ∣ b)
    {i : ℕ} (hi : i ∈ totatives n) :
    q ^ k ∣ ∏ j ∈ ((totatives n).erase i).erase (n - i), j := by
  have hin : i ≤ n := (mem_tot.mp hi).2.1
  by_cases oa : a = i ∨ a = n - i
  · have ob : ¬ (b = i ∨ b = n - i) := fun ob => not_both hqn hin hqa hqb hab oa ob
    push_neg at ob
    exact dvd_trans hkb (Finset.dvd_prod_of_mem _ (mem_erase2.mpr ⟨hb, ob.1, ob.2⟩))
  · push_neg at oa
    exact dvd_trans hka (Finset.dvd_prod_of_mem _ (mem_erase2.mpr ⟨ha, oa.1, oa.2⟩))

/-- Three distinct multiples of `q` among the totatives, whose pairwise products are
divisible by `q ^ k`, cover every term. -/
lemma term_of_three {n q k a b c : ℕ} (hqn : ¬ q ∣ n) (ha : a ∈ totatives n)
    (hb : b ∈ totatives n) (hc : c ∈ totatives n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hqa : q ∣ a) (hqb : q ∣ b) (hqc : q ∣ c)
    (h1 : q ^ k ∣ a * b) (h2 : q ^ k ∣ a * c) (h3 : q ^ k ∣ b * c)
    {i : ℕ} (hi : i ∈ totatives n) :
    q ^ k ∣ ∏ j ∈ ((totatives n).erase i).erase (n - i), j := by
  have hin : i ≤ n := (mem_tot.mp hi).2.1
  by_cases oa : a = i ∨ a = n - i
  · have ob : ¬ (b = i ∨ b = n - i) := fun ob => not_both hqn hin hqa hqb hab oa ob
    have oc : ¬ (c = i ∨ c = n - i) := fun oc => not_both hqn hin hqa hqc hac oa oc
    push_neg at ob oc
    exact dvd_trans h3 (pair_dvd_prod (mem_erase2.mpr ⟨hb, ob.1, ob.2⟩)
      (mem_erase2.mpr ⟨hc, oc.1, oc.2⟩) hbc)
  · by_cases ob : b = i ∨ b = n - i
    · have oc : ¬ (c = i ∨ c = n - i) := fun oc => not_both hqn hin hqb hqc hbc ob oc
      push_neg at oa oc
      exact dvd_trans h2 (pair_dvd_prod (mem_erase2.mpr ⟨ha, oa.1, oa.2⟩)
        (mem_erase2.mpr ⟨hc, oc.1, oc.2⟩) hac)
    · push_neg at oa ob
      exact dvd_trans h1 (pair_dvd_prod (mem_erase2.mpr ⟨ha, oa.1, oa.2⟩)
        (mem_erase2.mpr ⟨hb, ob.1, ob.2⟩) hab)

lemma pow_mem_tot {n q e : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hqn : ¬ q ∣ n)
    (he : e ≤ Nat.log q n) : q ^ e ∈ totatives n := by
  refine mem_tot.mpr ⟨Nat.one_le_pow _ _ hq.pos, ?_, ?_⟩
  · exact le_trans (Nat.pow_le_pow_right hq.pos he) (Nat.pow_log_le_self q hn)
  · exact Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqn)

lemma exists_prime_dvd_sub_one {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hqn : ¬ q ∣ n)
    (hqphi : q ∣ n.totient) : ∃ p, p.Prime ∧ p ∣ n ∧ q ∣ p - 1 := by
  rw [Nat.totient_eq_prod_factorization hn] at hqphi
  obtain ⟨p, hp, hdvd⟩ := (Prime.dvd_finsuppProd_iff (Nat.Prime.prime hq)).mp hqphi
  rw [Nat.support_factorization] at hp
  obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨p, hpp, hpn, ?_⟩
  rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
  · exfalso
    have hqp : q ∣ p := hq.dvd_of_dvd_pow h
    have : q = p := (Nat.prime_dvd_prime_iff_eq hq hpp).mp hqp
    subst this
    exact hqn hpn
  · exact h

lemma extra {n q : ℕ} (hn : 17 ≤ n) (hq : q.Prime) (hq2 : q ≠ 2) (hqn : ¬ q ∣ n)
    (hqphi : q ∣ n.totient) :
    ∃ x ∈ totatives n, q ∣ x ∧ x ≠ q ∧ x ≠ q ^ 2 := by
  obtain ⟨p, hp, hpn, hqp⟩ := exists_prime_dvd_sub_one (by omega) hq hqn hqphi
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hqodd : q % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hq with h | h
    · exact absurd h hq2
    · exact h
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : q ∣ 1 := hqp
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  have hpodd : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with h | h
    · exact absurd h hp2
    · exact h
  have hp1 := hp.two_le
  obtain ⟨t, ht⟩ := hqp
  have ht2 : 2 ≤ t := by
    rcases Nat.lt_or_ge t 2 with h | h
    · interval_cases t <;> omega
    · exact h
  have hp2q : 2 * q + 1 ≤ p := by
    have : q * 2 ≤ q * t := Nat.mul_le_mul_left q ht2
    omega
  obtain ⟨s, hs⟩ := hpn
  have hs0 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; omega
    · exact h
  have hqcop : Nat.Coprime q n := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqn
  -- a multiplier m with q * m a totative
  have key : ∃ m, 2 ≤ m ∧ m ≠ q ∧ ¬ p ∣ m ∧ Nat.Coprime m s ∧ q * m ≤ n := by
    have hbound : ∀ m, m ≤ 2 * s → q * m ≤ n := by
      intro m hm
      calc q * m ≤ q * (2 * s) := Nat.mul_le_mul_left q hm
        _ = (2 * q) * s := by ring
        _ ≤ p * s := Nat.mul_le_mul_right s (by omega)
        _ = n := hs.symm
    have hndvd : ∀ m, 1 ≤ m → m < p → ¬ p ∣ m := fun m h1 h2 hd =>
      absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    rcases Nat.lt_or_ge s 3 with hs3 | hs3
    · interval_cases s
      · refine ⟨2, le_refl _, fun h => hq2 h.symm, hndvd 2 (by omega) (by omega),
          Nat.coprime_one_right _, hbound 2 (by omega)⟩
      · by_cases hq3' : q = 3
        · subst hq3'
          refine ⟨5, by omega, by omega, hndvd 5 (by omega) (by omega), by decide, by omega⟩
        · refine ⟨3, by omega, fun h => hq3' h.symm, hndvd 3 (by omega) (by omega), by decide,
            hbound 3 (by omega)⟩
    · have c1 : Nat.Coprime (s + 1) s := by
        have : Nat.Coprime (1 + s) s := Nat.coprime_add_self_left.mpr (Nat.coprime_one_left s)
        rwa [Nat.add_comm] at this
      have c2 : Nat.Coprime (s - 1) s := by
        have h : Nat.Coprime (s - 1) (s - 1 + 1) :=
          Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
        rwa [Nat.sub_add_cancel (by omega)] at h
      have c3 : Nat.Coprime (2 * s - 1) s := by
        have h : Nat.Coprime ((s - 1) + s) s := Nat.coprime_add_self_left.mpr c2
        rwa [show s - 1 + s = 2 * s - 1 by omega] at h
      by_cases g1 : ¬ p ∣ s + 1 ∧ s + 1 ≠ q
      · exact ⟨s + 1, by omega, g1.2, g1.1, c1, hbound _ (by omega)⟩
      by_cases g2 : ¬ p ∣ s - 1 ∧ s - 1 ≠ q
      · exact ⟨s - 1, by omega, g2.2, g2.1, c2, hbound _ (by omega)⟩
      by_cases g3 : ¬ p ∣ 2 * s - 1 ∧ 2 * s - 1 ≠ q
      · exact ⟨2 * s - 1, by omega, g3.2, g3.1, c3, hbound _ (by omega)⟩
      exfalso
      rw [not_and_or, not_not, not_not] at g1 g2 g3
      have hp7 : 7 ≤ p := by omega
      rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2
      · -- p divides s + 1 and s - 1
        have h := Nat.dvd_sub g1 g2
        rw [show s + 1 - (s - 1) = 2 by omega] at h
        have := Nat.le_of_dvd (by omega) h
        omega
      · rcases g3 with g3 | g3
        · have h := Nat.dvd_sub (dvd_mul_of_dvd_right g1 2) g3
          rw [show 2 * (s + 1) - (2 * s - 1) = 3 by omega] at h
          have := Nat.le_of_dvd (by omega) h
          omega
        · omega
      · rcases g3 with g3 | g3
        · have h := Nat.dvd_sub g3 (dvd_mul_of_dvd_right g2 2)
          rw [show 2 * s - 1 - 2 * (s - 1) = 1 by omega] at h
          have := Nat.le_of_dvd (by omega) h
          omega
        · omega
      · omega
  obtain ⟨m, hm2, hmq, hpm, hms, hmn⟩ := key
  have hmn' : Nat.Coprime m n := by
    rw [hs]
    exact Nat.Coprime.mul_right (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm))
      hms
  refine ⟨q * m, mem_tot.mpr ⟨?_, hmn, Nat.Coprime.mul_left hqcop hmn'⟩, dvd_mul_right q m, ?_, ?_⟩
  · have : 1 ≤ q * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hq.ne_zero (by omega))
    exact this
  · intro h
    have : q * m = q * 1 := by rw [h, mul_one]
    have := Nat.eq_of_mul_eq_mul_left hq.pos this
    omega
  · intro h
    have : q * m = q * q := by rw [h, sq]
    exact hmq (Nat.eq_of_mul_eq_mul_left hq.pos this)

theorem main_H1 : OMA.R_oeis_a099940_R1.H1 := by
  intro n q k hn hq hqn hk
  by_cases hsmall : n ≤ 16
  · interval_cases n <;> exact dvd_trans hk (by decide +kernel)
  push_neg at hsmall
  have hn0 : n ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    simp
  apply Finset.dvd_sum
  intro i hi
  set E := Nat.log q n with hE
  have hkE : k ≤ E := by
    have h1 : q ^ k ≤ n.totient := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hk
    have h2 : n.totient ≤ n := Nat.totient_le n
    have h3 : n < q ^ (E + 1) := Nat.lt_pow_succ_log_self hq.one_lt n
    have h4 : q ^ k < q ^ (E + 1) := by omega
    have := (Nat.pow_lt_pow_iff_right hq.one_lt).mp h4
    omega
  have hqphi : q ∣ n.totient := dvd_trans (dvd_pow_self q (by omega)) hk
  have hinj := Nat.pow_right_injective hq.two_le
  rcases Nat.lt_or_ge E 3 with hE3 | hE3
  · -- small logarithm: q is odd
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h3 : n < 2 ^ (E + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have h4 : 2 ^ (E + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨x, hx, hqx, hxq, hxq2⟩ := extra hsmall hq hq2 hqn hqphi
    have hqT : q ∈ totatives n := by
      have := pow_mem_tot hn0 hq hqn (e := 1) (by omega)
      simpa using this
    have hxne : x ≠ q := hxq
    rcases Nat.lt_or_ge E 2 with hE2 | hE2
    · -- E = 1, k = 1
      have hk1 : k = 1 := by omega
      subst hk1
      exact term_of_two (k := 1) (a := q) (b := x) hqn hqT hx (Ne.symm hxne) (dvd_refl q) hqx
        (by rw [pow_one]) (by rw [pow_one]; exact hqx) hi
    · have hq2T : q ^ 2 ∈ totatives n := pow_mem_tot hn0 hq hqn (by omega)
      have hqq2 : q ≠ q ^ 2 := by
        intro h
        have := hinj (show q ^ 1 = q ^ 2 by simpa using h)
        omega
      have hk2 : q ^ k ∣ q ^ 2 := Nat.pow_dvd_pow q (by omega)
      have hsq : q ^ 2 = q * q := sq q
      refine term_of_three (a := q) (b := q ^ 2) (c := x) hqn hqT hq2T hx hqq2 (Ne.symm hxne)
        (Ne.symm hxq2) (dvd_refl q) (dvd_pow_self q (by norm_num)) hqx ?_ ?_ ?_ hi
      · exact dvd_trans hk2 (by rw [hsq]; exact dvd_mul_left _ _)
      · exact dvd_trans hk2 (by rw [hsq]; exact mul_dvd_mul_left q hqx)
      · exact dvd_trans hk2 (dvd_mul_right _ _)
  · -- three powers of q
    have ha := pow_mem_tot hn0 hq hqn (e := E) le_rfl
    have hb := pow_mem_tot hn0 hq hqn (e := E - 1) (by omega)
    have hc := pow_mem_tot hn0 hq hqn (e := E - 2) (by omega)
    have hne : ∀ a b : ℕ, a ≠ b → q ^ a ≠ q ^ b := fun a b h h' => h (hinj h')
    refine term_of_three hqn ha hb hc (hne _ _ (by omega)) (hne _ _ (by omega))
      (hne _ _ (by omega)) (dvd_pow_self q (by omega)) (dvd_pow_self q (by omega))
      (dvd_pow_self q (by omega)) ?_ ?_ ?_ hi
    · rw [← pow_add]; exact Nat.pow_dvd_pow q (by omega)
    · rw [← pow_add]; exact Nat.pow_dvd_pow q (by omega)
    · rw [← pow_add]; exact Nat.pow_dvd_pow q (by omega)

end A099940H1

theorem OMA.solution : OMA.R_oeis_a099940_R1.H1 := A099940H1.main_H1
