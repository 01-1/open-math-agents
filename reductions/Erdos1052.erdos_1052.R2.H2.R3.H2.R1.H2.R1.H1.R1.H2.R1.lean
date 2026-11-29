import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1

/-!
For a Cunningham successor t = 2q−1 dividing 2^a+1, consider q = 6hℓ+1
with ℓ prime and congruent to 5 or 7 modulo 8. Either ℓ divides a/2, or
t divides 2^(12h)−1. In the first case an Aurifeuillean factor gives a
prime w congruent to 2 modulo 3 with order of 4 modulo w equal to 2ℓ.
Distinct ℓ therefore use distinct witnesses. Balance charges each w to c
or to an odd shift divisible by 3.

For h in any fixed finite range this bounds the count independently of a.
In particular, when (q−1)/6 is prime the bound is ω(c)+v₃(c)+1, since the
exceptional seed 2^12−1 has only small prime divisors. The 5-adic budget eliminates all binary seeds for the odd cores 3^(4k+2). Both remaining estimates are open. Earlier local residue analysis appears in PR 45259.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1_H2_R1

open scoped Classical BigOperators


/-- Off the binary seed, bound the remaining successors after fixed-core divisors are removed. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      let P := T.filter (fun q => ∃ s ∈ S,
        1 + s = 2 * q ∧ ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 2 ∧
        s % 3 = 1 ∧ s % 5 = 3 ∧ s % 8 = 5 ∧
        ∀ z ∈ S.erase s, ¬ q ∣ 1 + z)
      let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (P.filter (fun q => ¬ (2*q-1) ∣ U ∧ ¬ (2*q-1) ∣ 2^a+1)).card ≤ K


/-- On the binary seed it suffices to count pairs outside a cutoff depending only on c. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ H K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      let P := T.filter (fun q => ∃ s ∈ S,
        1 + s = 2 * q ∧ ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 2 ∧
        s % 3 = 1 ∧ s % 5 = 3 ∧ s % 8 = 5 ∧
        ∀ z ∈ S.erase s, ¬ q ∣ 1 + z)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      1 + (∏ p ∈ c.primeFactors, (1+p^c.factorization p)).factorization 5 ≤
        c.factorization 5 + (if 5 ∣ c then 0 else 1) →
      (P.filter (fun q => a % 4 = 2 ∧ (2*q-1) ∣ 2^a+1 ∧
        ¬ (∃ h ∈ Finset.Icc 1 H, ∃ l : ℕ, l.Prime ∧ (l%8=5 ∨ l%8=7) ∧ q = 6*h*l+1))).card ≤ K


-- The five Aurifeuillean factor and residue lemmas and the prime divisor lemma below
-- are from @vidinsky, reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R2.lean.
theorem exists_prime_mod_three_two : ∀ N : ℕ, N % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    let q := N.minFac
    have hq : q.Prime := Nat.minFac_prime hN1
    have hqd : q ∣ N := Nat.minFac_dvd N
    by_cases hq3 : q % 3 = 2
    · exact ⟨q, hq, hqd, hq3⟩
    · have hq0 : q % 3 ≠ 0 := by
        intro h0
        have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
        have h3N : 3 ∣ N := h3q.trans hqd
        omega
      have hq1 : q % 3 = 1 := by omega
      obtain ⟨M, hM⟩ := hqd
      have hMlt : M < N := by
        have hq2 := hq.two_le
        have hNpos : 0 < N := by omega
        nlinarith
      have hM3 : M % 3 = 2 := by
        have hmul : (q * M) % 3 = ((q % 3) * (M % 3)) % 3 := Nat.mul_mod q M 3
        rw [← hM, hN, hq1, one_mul] at hmul
        omega
      obtain ⟨r, hr, hrM, hr3⟩ := ih M hMlt hM3
      exact ⟨r, hr, hrM.trans ⟨q, by rw [hM, mul_comm]⟩, hr3⟩

theorem aurifeuillian_factor (k : ℕ) :
    (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 2 ^ (k + 1) + 1) = 4 ^ (2 * k + 1) + 1 := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_succ _)
  zify [hle]
  have h4 : (4 : ℤ) ^ (2 * k + 1) = (2 ^ (2 * k + 1)) ^ 2 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
  have h2 : ((2 : ℤ) ^ (k + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * k + 1) := by
    rw [← pow_mul, show (k + 1) * 2 = (2 * k + 1) + 1 by ring, pow_succ, mul_comm]
  rw [h4]
  linear_combination -h2

theorem pow_two_mod_three_four (m : ℕ) : 2 ^ (4 * m) % 3 = 1 := by
  have h : 2 ^ (4 * m) ≡ 1 [MOD 3] := by
    rw [pow_mul]
    simpa using (show 2 ^ 4 ≡ 1 [MOD 3] by decide).pow m
  exact h

theorem pow_two_mod_five_four (m : ℕ) : 2 ^ (4 * m) % 5 = 1 := by
  have h : 2 ^ (4 * m) ≡ 1 [MOD 5] := by
    rw [pow_mul]
    simpa using (show 2 ^ 4 ≡ 1 [MOD 5] by decide).pow m
  exact h

theorem aurifeuillian_five_mod_eight (m : ℕ) :
    ∃ F : ℕ, F ∣ 4 ^ (8 * m + 5) + 1 ∧ F % 3 = 2 ∧ ¬ 5 ∣ F := by
  let F := 2 ^ (8 * m + 5) + 2 ^ (4 * m + 3) + 1
  refine ⟨F, ?_, ?_, ?_⟩
  · have hf := aurifeuillian_factor (4 * m + 2)
    have heq1 : 2 * (4 * m + 2) + 1 = 8 * m + 5 := by omega
    have heq2 : (4 * m + 2) + 1 = 4 * m + 3 := by omega
    rw [heq1, heq2] at hf
    exact ⟨2 ^ (8 * m + 5) + 1 - 2 ^ (4 * m + 3), hf.symm.trans (mul_comm _ F)⟩
  · have h1 : 2 ^ (8 * m + 5) % 3 = 2 := by
      rw [show 8 * m + 5 = 4 * (2 * m) + 5 by ring, pow_add, Nat.mul_mod, pow_two_mod_three_four]
      decide
    have h2 : 2 ^ (4 * m + 3) % 3 = 2 := by
      rw [pow_add, Nat.mul_mod, pow_two_mod_three_four]
      decide
    dsimp [F]
    omega
  · have h1 : 2 ^ (8 * m + 5) % 5 = 2 := by
      rw [show 8 * m + 5 = 4 * (2 * m) + 5 by ring, pow_add, Nat.mul_mod, pow_two_mod_five_four]
      decide
    have h2 : 2 ^ (4 * m + 3) % 5 = 3 := by
      rw [pow_add, Nat.mul_mod, pow_two_mod_five_four]
      decide
    dsimp [F]
    omega

theorem aurifeuillian_seven_mod_eight (m : ℕ) :
    ∃ F : ℕ, F ∣ 4 ^ (8 * m + 7) + 1 ∧ F % 3 = 2 ∧ ¬ 5 ∣ F := by
  let F := 2 ^ (8 * m + 7) + 1 - 2 ^ (4 * m + 4)
  have hle : 2 ^ (4 * m + 4) ≤ 2 ^ (8 * m + 7) + 1 :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_succ _)
  have hadd : F + 2 ^ (4 * m + 4) = 2 ^ (8 * m + 7) + 1 := Nat.sub_add_cancel hle
  refine ⟨F, ?_, ?_, ?_⟩
  · have hf := aurifeuillian_factor (4 * m + 3)
    have heq1 : 2 * (4 * m + 3) + 1 = 8 * m + 7 := by omega
    have heq2 : (4 * m + 3) + 1 = 4 * m + 4 := by omega
    rw [heq1, heq2] at hf
    exact ⟨2 ^ (8 * m + 7) + 2 ^ (4 * m + 4) + 1, hf.symm⟩
  · have h1 : 2 ^ (8 * m + 7) % 3 = 2 := by
      rw [show 8 * m + 7 = 4 * (2 * m) + 7 by ring, pow_add, Nat.mul_mod, pow_two_mod_three_four]
      decide
    have h2 : 2 ^ (4 * m + 4) % 3 = 1 := by
      rw [show 4 * m + 4 = 4 * (m + 1) by ring]
      exact pow_two_mod_three_four (m + 1)
    omega
  · have h1 : 2 ^ (8 * m + 7) % 5 = 3 := by
      rw [show 8 * m + 7 = 4 * (2 * m) + 7 by ring, pow_add, Nat.mul_mod, pow_two_mod_five_four]
      decide
    have h2 : 2 ^ (4 * m + 4) % 5 = 1 := by
      rw [show 4 * m + 4 = 4 * (m + 1) by ring]
      exact pow_two_mod_five_four (m + 1)
    omega

/-- A prime divisor different from five determines the prime index via the order of four. -/
theorem witness_order {ℓ w : ℕ} (hℓ : ℓ.Prime) (hw : w.Prime) (h5 : w ≠ 5)
    (hd : w ∣ 4 ^ ℓ + 1) : orderOf (4 : ZMod w) = 2 * ℓ := by
  let : Fact w.Prime := ⟨hw⟩
  have hneg : (4 : ZMod w) ^ ℓ = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ w).mpr hd
  have h2 : w ≠ 2 := by
    rintro rfl
    have heven : 2 ∣ 4 ^ ℓ := dvd_pow (by decide : 2 ∣ 4) hℓ.ne_zero
    have := (Nat.dvd_add_right heven).mp hd
    omega
  have hnot : (-1 : ZMod w) ≠ 1 := by
    intro heq
    have he : ((2 : ℕ) : ZMod w) = 0 := by push_cast; linear_combination -heq
    exact h2 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ w).mp he))
  have hsq : (4 : ZMod w) ^ 2 ≠ 1 := by
    intro he
    have hz : ((15 : ℕ) : ZMod w) = 0 := by push_cast; linear_combination he
    have hdiv : w ∣ 3 * 5 := (ZMod.natCast_eq_zero_iff 15 w).mp hz
    rcases hw.dvd_mul.mp hdiv with h3 | he5
    · have hthree : ((3 : ℕ) : ZMod w) = 0 := (ZMod.natCast_eq_zero_iff 3 w).mpr h3
      have hfour : (4 : ZMod w) = 1 := by push_cast at hthree; linear_combination hthree
      rw [hfour, one_pow] at hneg
      exact hnot hneg.symm
    · exact h5 ((Nat.prime_dvd_prime_iff_eq hw (by decide)).mp he5)
  apply orderOf_eq_of_pow_and_pow_div_prime (Nat.mul_pos (by decide) hℓ.pos)
  · rw [Nat.mul_comm, pow_mul, hneg]
    norm_num
  · intro p hp hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      subst p
      simpa [hneg] using hnot
    · have he := (Nat.prime_dvd_prime_iff_eq hp hℓ).mp h
      subst p
      simpa [hℓ.pos] using hsq

/-- Distinct prime indices cannot share a prime divisor different from five. -/
theorem unique_index {ℓ k w : ℕ} (hℓ : ℓ.Prime) (hk : k.Prime)
    (hw : w.Prime) (h5 : w ≠ 5) (hℓw : w ∣ 4 ^ ℓ + 1) (hkw : w ∣ 4 ^ k + 1) : ℓ = k := by
  have heq := (witness_order hℓ hw h5 hℓw).symm.trans (witness_order hk hw h5 hkw)
  omega

theorem prime_index_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hmod : ℓ % 8 = 5 ∨ ℓ % 8 = 7) :
    ∃ w : ℕ, w.Prime ∧ w ≠ 5 ∧ w % 3 = 2 ∧ w ∣ 4 ^ ℓ + 1 ∧
      orderOf (4 : ZMod w) = 2 * ℓ := by
  have hfactor : ∃ F : ℕ, F ∣ 4 ^ ℓ + 1 ∧ F % 3 = 2 ∧ ¬ 5 ∣ F := by
    rcases hmod with h | h
    · have he : 8 * (ℓ / 8) + 5 = ℓ := by omega
      simpa only [he] using aurifeuillian_five_mod_eight (ℓ / 8)
    · have he : 8 * (ℓ / 8) + 7 = ℓ := by omega
      simpa only [he] using aurifeuillian_seven_mod_eight (ℓ / 8)
  obtain ⟨F, hFd, hF3, hF5⟩ := hfactor
  obtain ⟨w, hw, hwF, hw3⟩ := exists_prime_mod_three_two F hF3
  have hw5 : w ≠ 5 := fun he => hF5 (he ▸ hwF)
  have hd := hwF.trans hFd
  exact ⟨w, hw, hw5, hw3, hd, witness_order hℓ hw hw5 hd⟩

/-- Either the odd prime parameter divides the half-exponent, or the seed
prime already divides the fixed Mersenne number determined by `h`. -/
theorem direct_param_order_split {a q t h l : ℕ} (hq : q = 6 * h * l + 1)
    (htq : t = 2 * q - 1) (ht : t.Prime) (hseed : t ∣ 2 ^ a + 1)
    (ha : a % 4 = 2) (hl : l.Prime) (hlo : Odd l) :
    l ∣ a / 2 ∨ t ∣ 2 ^ (12 * h) - 1 := by
  let _ : Fact t.Prime := ⟨ht⟩
  have ht1 : t - 1 = (12 * h) * l := by
    rw [htq, hq]
    simp only [Nat.mul_assoc]
    omega
  have hneg : (2 : ZMod t) ^ a = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ t).mpr hseed
  let d := orderOf (2 : ZMod t)
  have hd2a : d ∣ 2 * a := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm 2 a, pow_mul, hneg]
    simp
  by_cases hlA : l ∣ a / 2
  · exact Or.inl hlA
  right
  have hl2 : ¬ l ∣ 2 := by
    intro div
    have heq := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp div
    subst l
    exact (by decide : ¬ Odd (2 : ℕ)) hlo
  have hlD : ¬ l ∣ d := by
    intro div
    have hla := (hl.dvd_mul.mp (div.trans hd2a)).resolve_left hl2
    rw [show a = 2 * (a / 2) by omega] at hla
    exact hlA ((hl.dvd_mul.mp hla).resolve_left hl2)
  have htc : (2 : ZMod t) ≠ 0 := by
    intro z
    have hd := (ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using z)
    have heq := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp hd
    omega
  have hd12 : d ∣ 12 * h := by
    apply (hl.coprime_iff_not_dvd.mpr hlD).symm.dvd_of_dvd_mul_right
    rw [← ht1]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one htc)
  have hp : (2 : ZMod t) ^ (12 * h) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd12
  have hmod : Nat.ModEq t 1 (2 ^ (12 * h)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hp.symm)
  exact hmod.dvd'

/-- At `h = 1` all prime divisors of the fixed value are too small for the
high jumps under consideration. -/
theorem direct_param_one {a q t l : ℕ} (hq : q = 6 * l + 1)
    (hlarge : 1663 ≤ q) (htq : t = 2 * q - 1) (ht : t.Prime)
    (hseed : t ∣ 2 ^ a + 1) (ha : a % 4 = 2) (hl : l.Prime) (hlo : Odd l) :
    l ∣ a / 2 := by
  obtain h | h := direct_param_order_split (h := 1) (by simpa using hq) htq ht hseed ha hl hlo
  · exact h
  · change t ∣ 4095 at h
    obtain ⟨k, hk⟩ := h
    have hk1 : k = 1 := by
      by_contra hn
      have hk0 : k ≠ 0 := fun z => by simp [z] at hk
      have hbig := Nat.mul_le_mul_left t (show 2 ≤ k by omega)
      omega
    have htval : t = 4095 := by simpa [hk1] using hk.symm
    rw [htval] at ht
    have h3 : 3 ∣ 4095 := ⟨1365, rfl⟩
    have bad := (ht.dvd_iff_eq (by decide : 3 ≠ 1)).mp h3
    omega

/-- A prime divisor of `2 ^ a + 1` that is five modulo eight forces `a` to
be twice an odd integer. -/
theorem seed_five_mod_eight {a t : ℕ} (ht : t.Prime) (h8 : t % 8 = 5)
    (hd : t ∣ 2 ^ a + 1) : a % 4 = 2 := by
  let _ : Fact t.Prime := ⟨ht⟩
  let _ : Fact (2 < t) := ⟨by omega⟩
  have hs : (2 : ZMod t) ^ a = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ t).2 hd
  have haEven : a % 2 = 0 := by
    by_contra h
    have hsquare : IsSquare (-2 : ZMod t) := by
      refine ⟨2 ^ ((a + 1) / 2), ?_⟩
      rw [← pow_add, show (a + 1) / 2 + (a + 1) / 2 = a + 1 by omega, pow_succ, hs]
      simp
    have := (ZMod.exists_sq_eq_neg_two_iff (p := t) (by omega)).mp hsquare
    omega
  by_contra h
  have ha4 : 4 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  obtain ⟨k, hk⟩ := ha4
  have htwo : (2 : ZMod t) ≠ 0 := by
    intro hz
    have hd2 := (ZMod.natCast_eq_zero_iff 2 t).1 (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd2
    omega
  have ho : Odd ((t - 1) / 4) := Nat.odd_iff.mpr (by omega)
  have hswap : a * ((t - 1) / 4) = (t - 1) * k := by
    rw [hk, Nat.mul_right_comm, show 4 * ((t - 1) / 4) = t - 1 by omega]
  have hpow := congrArg (fun z : ZMod t => z ^ ((t - 1) / 4)) hs
  change ((2 : ZMod t) ^ a) ^ ((t - 1) / 4) = (-1) ^ ((t - 1) / 4) at hpow
  rw [← pow_mul, hswap, pow_mul, ZMod.pow_card_sub_one_eq_one htwo, one_pow, ho.neg_one_pow] at hpow
  exact ZMod.neg_one_ne_one hpow.symm

open scoped BigOperators Classical

/-- Bad prime divisors of the half-exponent force distinct odd primes whose
successor is a multiple of three. -/
theorem bad_index_count {a c : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ha : a % 4 = 2)
    (hp : ∀ s ∈ S, s.Prime)
    (balance : (∏ p ∈ (2^a * c).primeFactors, (1 + p ^ (2^a*c).factorization p)) *
      (∏ s ∈ S, (1+s)) = 2 * (2^a*c) * ∏ s ∈ S, s) :
    ((a/2).primeFactors.filter (fun l => l % 8 = 5 ∨ l % 8 = 7)).card ≤
      c.primeFactors.card + c.factorization 3 + 1 := by
  classical
  let L := (a/2).primeFactors.filter (fun l => l % 8 = 5 ∨ l % 8 = 7)
  let D := S.filter (fun p => 3 ∣ ordCompl[2] (1+p))
  have dpos (q : ℕ) (_ : q ∈ S) : ordCompl[2] (1+q) ≠ 0 :=
    (Nat.ordCompl_pos 2 (by omega : 1+q ≠ 0)).ne'
  have demand := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.odd_demands_divide balance
  have budget := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget hc.pos.ne' hp dpos demand Nat.prime_three
  change D.card ≤ _ at budget
  have hD : D.card ≤ c.factorization 3 + 1 := by split_ifs at budget <;> omega
  have hseed : 2^a+1 ∣ 2 * (2^a*c) * ∏ s ∈ S, s := by
    rw [← balance, OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1.split_core (by omega) hc]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have cover : Set.SurjOn (fun w : ℕ => orderOf (4 : ZMod w) / 2)
      ((c.primeFactors ∪ D : Finset ℕ) : Set ℕ) (L : Set ℕ) := by
    intro l hl
    obtain ⟨hdiv, hmod⟩ := Finset.mem_filter.mp hl
    obtain ⟨prime, hla, _⟩ := Nat.mem_primeFactors.mp hdiv
    obtain ⟨w, hw, _, hw3, hw4, horder⟩ := prime_index_witness prime hmod
    have hodd : Odd (a/2) := Nat.odd_iff.mpr (by omega)
    obtain ⟨j,hj⟩ := hla
    have hjodd : Odd j := by
      rw [hj, Nat.odd_mul] at hodd
      exact hodd.2
    have hpow : 4^l + 1 ∣ 2^a+1 := by
      have h := hjodd.nat_add_dvd_pow_add_pow (4^l) 1
      simp only [one_pow, ← pow_mul] at h
      convert h using 2
      rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← hj]
      congr 1; omega
    have hwseed := hw4.trans hpow
    have hw2 : w ≠ 2 := by
      intro eq
      subst w
      have he : 2 ∣ 4^l := dvd_pow (by decide) prime.ne_zero
      omega
    have hwS_or : w ∣ c ∨ w ∈ S := by
      have rhs := hwseed.trans hseed
      rcases hw.dvd_mul.mp rhs with hb | hP
      · rcases hw.dvd_mul.mp hb with h | h
        · exact False.elim (hw2 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).mp h))
        · rcases hw.dvd_mul.mp h with h2 | hcore
          · exact False.elim (hw2 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).mp (hw.dvd_of_dvd_pow h2)))
          · exact Or.inl hcore
      · obtain ⟨p, hpS, hwp⟩ := (hw.prime.dvd_finsetProd_iff _).mp hP
        exact Or.inr (((Nat.prime_dvd_prime_iff_eq hw (hp p hpS)).mp hwp).symm ▸ hpS)
    refine ⟨w, ?_, ?_⟩
    · rcases hwS_or with h | h
      · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hw, h, hc.pos.ne'⟩)
      · apply Finset.mem_union_right _
        exact Finset.mem_filter.mpr ⟨h, Nat.dvd_ordCompl_of_dvd_not_dvd
          (show 3 ∣ 1+w by omega) (by decide : ¬2∣3)⟩
    · change orderOf (4 : ZMod w) / 2 = l
      rw [horder]; omega
  exact (Finset.card_le_card_of_surjOn _ cover).trans
    ((Finset.card_union_le _ _).trans (by omega))

/-- For h=1, every candidate q is uniquely determined by a bad prime index.
The threshold 1663 excludes all prime divisors of 2^12-1. -/
theorem prime_parameter_count {a c : ℕ} {S Q : Finset ℕ}
    (hc : Odd c) (ha : a % 4 = 2) (hp : ∀ s ∈ S, s.Prime)
    (balance : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ s ∈ S, (1+s)) = 2*(2^a*c)*∏ s ∈ S,s)
    (hQ : ∀ q ∈ Q, 1663 ≤ q ∧ 128 ∣ 1+q ∧ q%3=1 ∧ ((q-1)/6).Prime ∧
      (2*q-1).Prime ∧ (2*q-1) ∣ 2^a+1) :
    Q.card ≤ c.primeFactors.card + c.factorization 3 + 1 := by
  classical
  let L := (a/2).primeFactors.filter (fun l => l%8=5 ∨ l%8=7)
  have hmap : Set.MapsTo (fun q : ℕ => (q-1)/6) (Q : Set ℕ) (L : Set ℕ) := by
    intro q hq
    obtain ⟨hbig, h128, hq3, hl, ht, hd⟩ := hQ q hq
    have eq : q = 6*((q-1)/6)+1 := by omega
    have mod8 : (q-1)/6%8 = 5 := by omega
    have primeDiv := direct_param_one eq hbig rfl ht hd ha hl (Nat.odd_iff.mpr (by omega))
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hl, primeDiv, by omega⟩, Or.inl mod8⟩
  have inj : Set.InjOn (fun q : ℕ => (q-1)/6) (Q : Set ℕ) := by
    intro p hp q hq e
    obtain ⟨_, h1, h2, _⟩ := hQ p hp
    obtain ⟨_, h3, h4, _⟩ := hQ q hq
    dsimp at e
    omega
  exact (Finset.card_le_card_of_injOn _ hmap inj).trans (bad_index_count hc ha hp balance)

/-- For a fixed bound H on the cofactor h, the count is uniform in a, even
when the qualifying prime factor l and its multiplicative order vary. -/
theorem bounded_cofactor_count (H : ℕ) {a c : ℕ} {S Q : Finset ℕ}
    (hc : Odd c) (ha : a % 4 = 2) (hp : ∀ s ∈ S, s.Prime)
    (balance : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ s ∈ S, (1+s)) = 2*(2^a*c)*∏ s ∈ S,s)
    (hQ : ∀ q ∈ Q, (2*q-1).Prime ∧ (2*q-1) ∣ 2^a+1 ∧
      ∃ h ∈ Finset.Icc 1 H, ∃ l : ℕ, l.Prime ∧ (l%8=5 ∨ l%8=7) ∧ q=6*h*l+1) :
    Q.card ≤ H * (c.primeFactors.card + c.factorization 3 + 1) +
      ((Finset.Icc 1 H).biUnion (fun h => (2^(12*h)-1).primeFactors)).card := by
  classical
  let I := Finset.Icc 1 H
  let L := (a/2).primeFactors.filter (fun l => l%8=5 ∨ l%8=7)
  let pairs := (I ×ˢ L).image (fun z : ℕ × ℕ => 6*z.1*z.2+1)
  let E := I.biUnion (fun h => (2^(12*h)-1).primeFactors)
  let extra := E.image (fun t => (t+1)/2)
  have sub : Q ⊆ pairs ∪ extra := by
    intro q hq
    obtain ⟨ht,hd,h,hh,l,hl,hm,eq⟩ := hQ q hq
    rcases direct_param_order_split eq rfl ht hd ha hl (Nat.odd_iff.mpr (by omega)) with dl | dt
    · have mem : l ∈ L := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hl,dl, by omega⟩, hm⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(h,l), Finset.mem_product.mpr ⟨hh,mem⟩,eq.symm⟩)
    · have apos : 1 ≤ h := (Finset.mem_Icc.mp hh).1
      have hpos : 1 < (2:ℕ)^(12*h) := Nat.one_lt_pow (by omega) (by decide)
      have mem : 2*q-1 ∈ E := Finset.mem_biUnion.mpr
        ⟨h,hh,Nat.mem_primeFactors.mpr ⟨ht,dt,by omega⟩⟩
      apply Finset.mem_union_right _
      exact Finset.mem_image.mpr ⟨2*q-1,mem,by omega⟩
  have hI : I.card = H := by simp [I]
  have hL := bad_index_count hc ha hp balance
  change L.card ≤ _ at hL
  have hP : pairs.card ≤ H * (c.primeFactors.card + c.factorization 3 + 1) := by
    calc pairs.card ≤ (I ×ˢ L).card := Finset.card_image_le
         _ = H * L.card := by rw [Finset.card_product, hI]
         _ ≤ _ := Nat.mul_le_mul_left H hL
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hP Finset.card_image_le))

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1 (split_core)

/-- The seed spends at least one factor of five when the exponent is two modulo four. -/
theorem binary_five_necessary {a c : ℕ} {S : Finset ℕ} (ha : a % 4 = 2) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * (∏ q ∈ S, q)) :
    1 + (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)).factorization 5 ≤
      c.factorization 5 + (if 5 ∣ c then 0 else 1) := by
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hu : U ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hshift : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hprod : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q h => (hp q h).1.ne_zero
  have hpow : (2 ^ a : ℕ) ≠ 0 := pow_ne_zero a (by decide)
  have hseed : (2 ^ a + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
  have prime5 : Nat.Prime 5 := by decide
  have hr : 2 ^ a ≡ 4 [MOD 5] := by
    rw [show a = 4 * (a / 4) + 2 by omega, pow_add, pow_mul]
    simpa using ((show 2 ^ 4 ≡ 1 [MOD 5] by decide).pow (a / 4)).mul (show 2 ^ 2 ≡ 4 [MOD 5] by decide)
  change 2 ^ a % 5 = 4 at hr
  have hfive := (prime5.dvd_iff_one_le_factorization hseed).mp (show 5 ∣ 2 ^ a + 1 by omega)
  have hv : (∏ q ∈ S, q).factorization 5 = if 5 ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod (fun q hq => (hp q hq).1.ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun q hq => by rw [(hp q hq).1.factorization, Finsupp.single_apply])]
    exact Finset.sum_ite_eq' S 5 _
  rw [split_core (by omega) hc] at hbal
  change ((2 ^ a + 1) * U) * _ = _ at hbal
  have eqn := congrArg (fun n : ℕ => n.factorization 5) hbal
  have hnot : ¬ 5 ∣ 2 ^ a := fun h => (by decide : ¬ 5 ∣ 2) (prime5.dvd_of_dvd_pow h)
  simp only [Nat.factorization_mul (mul_ne_zero hseed hu) hshift, Nat.factorization_mul hseed hu,
    Nat.factorization_mul (mul_ne_zero (by decide : (2:ℕ) ≠ 0) (mul_ne_zero hpow hc.pos.ne')) hprod,
    Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) (mul_ne_zero hpow hc.pos.ne'),
    Nat.factorization_mul hpow hc.pos.ne', Finsupp.add_apply, hv,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2),
    Nat.factorization_eq_zero_of_not_dvd hnot, zero_add] at eqn
  change 1 + U.factorization 5 ≤ _
  by_cases h5 : 5 ∣ c
  · have hn : 5 ∉ S := fun h => (hp 5 h).2 (dvd_mul_of_dvd_right h5 _)
    simp only [if_pos h5, if_neg hn] at *
    omega
  · simp only [if_neg h5]
    split_ifs at eqn <;> omega

/-- No core of the form three to an exponent two modulo four admits this seed balance. -/
theorem three_power_forbids_binary_five (k a : ℕ) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * 3 ^ (4*k+2))
    (hbal : let c := 3 ^ (4*k+2)
      (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * (∏ q ∈ S, q)) :
    a % 4 ≠ 2 := by
  intro ha
  let e := 4*k+2
  have he : e ≠ 0 := by dsimp [e]; omega
  have v := binary_five_necessary ha ((by decide : Odd 3).pow) hp hbal
  have hnot : ¬ 5 ∣ 3 ^ e := fun h => (by decide : ¬ 5 ∣ 3) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
  change 1 + (∏ p ∈ (3 ^ e).primeFactors, (1 + p ^ (3 ^ e).factorization p)).factorization 5 ≤
    (3 ^ e).factorization 5 + (if 5 ∣ 3 ^ e then 0 else 1) at v
  simp only [Nat.primeFactors_prime_pow he Nat.prime_three, Finset.prod_singleton,
    Nat.factorization_pow_self Nat.prime_three, Nat.factorization_eq_zero_of_not_dvd hnot, if_neg hnot] at v
  have hr : 3 ^ e ≡ 4 [MOD 5] := by
    dsimp [e]
    rw [pow_add, pow_mul]
    simpa using ((show 3 ^ 4 ≡ 1 [MOD 5] by decide).pow k).mul (show 3 ^ 2 ≡ 4 [MOD 5] by decide)
  change 3 ^ e % 5 = 4 at hr
  have hdiv : 5 ∣ 1 + 3 ^ e := by omega
  have hv := ((by decide : Nat.Prime 5).dvd_iff_one_le_factorization (show (1 + 3 ^ e : ℕ) ≠ 0 by positivity)).mp hdiv
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro nonseed seed c hc hcPow
  obtain ⟨K0, hK0⟩ := nonseed c hc hcPow
  obtain ⟨H, K1, hK1⟩ := seed c hc hcPow
  let U := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let E := (Finset.Icc 1 H).biUnion (fun h => (2^(12*h)-1).primeFactors)
  let Ksmall := H * (c.primeFactors.card + c.factorization 3 + 1) + E.card
  refine ⟨U.primeFactors.card + K0 + Ksmall + K1, ?_⟩
  intro a S b u T ha hsz hsub hPr hbal
  let P := T.filter (fun q => ∃ s ∈ S,
        1 + s = 2 * q ∧ ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 2 ∧
        s % 3 = 1 ∧ s % 5 = 3 ∧ s % 8 = 5 ∧
        ∀ z ∈ S.erase s, ¬ q ∣ 1 + z)
  let cheap := fun q : ℕ => ∃ h ∈ Finset.Icc 1 H, ∃ l : ℕ, l.Prime ∧ (l%8=5 ∨ l%8=7) ∧ q = 6*h*l+1
  let core := P.filter (fun q => (2*q-1) ∣ U)
  let plain := P.filter (fun q => ¬ (2*q-1) ∣ U ∧ ¬ (2*q-1) ∣ 2^a+1)
  let short := P.filter (fun q => (2*q-1) ∣ 2^a+1 ∧ cheap q)
  let tail := P.filter (fun q => a % 4 = 2 ∧ (2*q-1) ∣ 2^a+1 ∧ ¬cheap q)
  have ht (q : ℕ) (hq : q ∈ P) : (2*q-1).Prime ∧ (2*q-1)%8=5 := by
    obtain ⟨_, s, hs, eq, _, _, _, _, h8, _⟩ := Finset.mem_filter.mp hq
    have eq' : 2*q-1 = s := by omega
    exact eq' ▸ ⟨(hPr _ hs).1, h8⟩
  have Upos : 0 < U := Finset.prod_pos (fun p _ => by omega)
  have hcore : core.card ≤ U.primeFactors.card := by
    apply Finset.card_le_card_of_injOn (fun q => 2*q-1)
    · intro q hq
      obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hq
      exact Nat.mem_primeFactors.mpr ⟨(ht q hp).1, hd, Upos.ne'⟩
    · intro p _ q _ eq
      dsimp at eq
      omega
  have hshort : short.card ≤ Ksmall := by
    by_cases ha4 : a%4=2
    · apply bounded_cofactor_count H hc ha4 (fun s hs => (hPr s hs).1) hbal
      intro q hq
      obtain ⟨hp,hd,he⟩ := Finset.mem_filter.mp hq
      exact ⟨(ht q hp).1, hd, he⟩
    · have empty : short = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        obtain ⟨hp,hd,_⟩ := Finset.mem_filter.mp hq
        exact ha4 (seed_five_mod_eight (ht q hp).1 (ht q hp).2 hd)
      simp [empty]
  have hplain : plain.card ≤ K0 := hK0 a S ha hsz hsub hPr hbal
  have htail : tail.card ≤ K1 := by
    by_cases valid : 1 + U.factorization 5 ≤ c.factorization 5 + (if 5 ∣ c then 0 else 1)
    · exact hK1 a S ha hsz hsub hPr hbal valid
    · have empty : tail = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        obtain ⟨_, ha4, _⟩ := Finset.mem_filter.mp hq
        exact valid (binary_five_necessary ha4 hc hPr hbal)
      simp [empty]
  have sub : P ⊆ ((core ∪ plain) ∪ short) ∪ tail := by
    intro q hq
    by_cases coreq : (2*q-1) ∣ U
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hq,coreq⟩)))
    by_cases hd : (2*q-1) ∣ 2^a+1
    · by_cases h : cheap q
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hd, h⟩))
      · have ha4 := seed_five_mod_eight (ht q hq).1 (ht q hq).2 hd
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq,ha4,hd,h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hq,coreq,hd⟩)))
  have hu := Finset.card_union_le core plain
  have hv := Finset.card_union_le (core ∪ plain) short
  have hw := Finset.card_union_le ((core ∪ plain) ∪ short) tail
  have hcard := Finset.card_le_card sub
  change P.card ≤ U.primeFactors.card + K0 + Ksmall + K1
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1_H2_R1
