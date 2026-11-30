import OMAStatements.S_oeis_a340117

-- Problem: A340117, the least prime p with 2^n exactly dividing p + nextprime(p), exists for every n (under Dickson).
-- Credit: @ReSparkOS
-- a(n) is the infimum of a set of primes, so a(n) is nonzero as soon as that set is nonempty.
-- n = 0: p = 2 (2 + 3 = 5). n = 1: p = 7 (7 + 11 = 18). n = m + 2: the twin forms 2^n k + 2^(n-1) - 1 and
-- 2^n k + 2^(n-1) + 1 are admissible (odd at k = 0; for an odd prime l choose k with the first form equal to
-- 1, or to 2 when l = 3), so Dickson gives twin primes p, p + 2 with p + 1 = 2^(n-1) (2k + 1); then
-- nextprime(p) = p + 2 and p + (p + 2) = 2^n (2k + 1).

namespace OMA.A340117Proof

open OMA.S_oeis_a340117

theorem nextPrime_eq {p q : ℕ} (hpq : p < q) (hq : q.Prime)
    (hb : ∀ r, p < r → r < q → ¬ r.Prime) : nextPrime p = q := by
  unfold nextPrime
  have hmem : q ∈ {q | p < q ∧ q.Prime} := ⟨hpq, hq⟩
  have h1 : sInf {q | p < q ∧ q.Prime} ≤ q := Nat.sInf_le hmem
  have h2 := Nat.sInf_mem ⟨q, hmem⟩
  rcases h1.lt_or_eq with h | h
  · exact absurd h2.2 (hb _ h2.1 h)
  · exact h

theorem ne_zero_of {n p : ℕ} (hp : p.Prime) (hv : padicValNat 2 (p + nextPrime p) = n) :
    OMA.S_oeis_a340117.a n ≠ 0 := by
  unfold OMA.S_oeis_a340117.a
  have hmem : p ∈ {p | p.Prime ∧ padicValNat 2 (p + nextPrime p) = n} := ⟨hp, hv⟩
  exact (Nat.sInf_mem ⟨p, hmem⟩).1.ne_zero

theorem admissible (m : ℕ) (l : ℕ) (hl : l.Prime) :
    ∃ k : ℕ, ¬ ((l : ℤ) ∣ ∏ i : Fin 2, (((fun _ => 2 ^ (m + 2)) i : ℕ) * (k : ℤ) +
      (![(2 : ℤ) ^ (m + 1) - 1, (2 : ℤ) ^ (m + 1) + 1] : Fin 2 → ℤ) i)) := by
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  by_cases h2 : l = 2
  · subst h2
    refine ⟨0, ?_⟩
    have he : Even ((2 : ℤ) ^ (m + 1)) := even_two.pow_of_ne_zero (by omega)
    have ho : Odd ((((2 ^ (m + 2) : ℕ) : ℤ) * ((0 : ℕ) : ℤ) + (2 ^ (m + 1) - 1)) *
        (((2 ^ (m + 2) : ℕ) : ℤ) * ((0 : ℕ) : ℤ) + (2 ^ (m + 1) + 1))) := by
      simp only [Nat.cast_zero, mul_zero, zero_add]
      exact (he.sub_odd odd_one).mul (he.add_one)
    intro hd
    exact (Int.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (by exact_mod_cast hd))
  · have hf : Fact l.Prime := ⟨hl⟩
    have h2ne : (2 : ZMod l) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      exact h2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp this)
    have hu : (2 : ZMod l) ^ (m + 2) ≠ 0 := pow_ne_zero _ h2ne
    obtain ⟨r, hr1, hr2⟩ : ∃ r : ZMod l, r ≠ 0 ∧ r + 2 ≠ 0 := by
      by_cases h3 : l = 3
      · refine ⟨2, h2ne, ?_⟩
        intro h
        have : ((4 : ℕ) : ZMod l) = 0 := by
          have e : ((4 : ℕ) : ZMod l) = 2 + 2 := by push_cast; ring
          rw [e]; exact h
        rw [ZMod.natCast_eq_zero_iff, h3] at this
        omega
      · refine ⟨1, one_ne_zero, ?_⟩
        intro h
        have : ((3 : ℕ) : ZMod l) = 0 := by
          have e : ((3 : ℕ) : ZMod l) = 1 + 2 := by push_cast; ring
          rw [e]; exact h
        rw [ZMod.natCast_eq_zero_iff] at this
        exact h3 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp this)
    let x : ZMod l := (r - ((2 : ZMod l) ^ (m + 1) - 1)) / (2 : ZMod l) ^ (m + 2)
    refine ⟨x.val, fun hd => ?_⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hd
    push_cast at hz
    rw [ZMod.natCast_zmod_val] at hz
    have hx : (2 : ZMod l) ^ (m + 2) * x = r - ((2 : ZMod l) ^ (m + 1) - 1) := by
      simp only [x]; field_simp
    have e1 : (2 : ZMod l) ^ (m + 2) * x + ((2 : ZMod l) ^ (m + 1) - 1) = r := by rw [hx]; ring
    have e2 : (2 : ZMod l) ^ (m + 2) * x + ((2 : ZMod l) ^ (m + 1) + 1) = r + 2 := by rw [hx]; ring
    rw [e1, e2] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact hr1 h
    · exact hr2 h

end OMA.A340117Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a340117.main := by
  intro hD n
  match n with
  | 0 =>
    apply OMA.A340117Proof.ne_zero_of (p := 2) Nat.prime_two
    rw [OMA.A340117Proof.nextPrime_eq (q := 3) (by norm_num) Nat.prime_three (by intro r h1 h2; omega)]
    exact padicValNat.eq_zero_of_not_dvd (by norm_num)
  | 1 =>
    apply OMA.A340117Proof.ne_zero_of (p := 7) (by norm_num)
    rw [OMA.A340117Proof.nextPrime_eq (q := 11) (by norm_num) (by norm_num)
      (by intro r h1 h2; interval_cases r <;> norm_num)]
    rw [show (7 + 11 : ℕ) = 2 * 9 by rfl, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]
  | m + 2 =>
    have hinf := hD 2 (fun _ => 2 ^ (m + 2)) ![(2 : ℤ) ^ (m + 1) - 1, (2 : ℤ) ^ (m + 1) + 1]
      (fun _ => by positivity) (fun l hl => OMA.A340117Proof.admissible m l hl)
    obtain ⟨k, hk⟩ := hinf.nonempty
    have h0 := hk 0
    have h1 := hk 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    obtain ⟨p, hpz⟩ : ∃ p : ℕ, (p : ℤ) = ((2 ^ (m + 2) : ℕ) : ℤ) * (k : ℤ) + ((2 : ℤ) ^ (m + 1) - 1) :=
      ⟨_, Int.natAbs_of_nonneg h0.1.le⟩
    have hp : p.Prime := by
      have := h0.2
      rwa [← hpz, Int.natAbs_natCast] at this
    have e2 : ((2 ^ (m + 2) : ℕ) : ℤ) * (k : ℤ) + ((2 : ℤ) ^ (m + 1) + 1) = ((p + 2 : ℕ) : ℤ) := by
      rw [Nat.cast_add, hpz]; push_cast; ring
    have hq : (p + 2).Prime := by
      have := h1.2
      rwa [e2, Int.natAbs_natCast] at this
    have hp1 : p + 1 = 2 ^ (m + 1) * (2 * k + 1) := by
      have : ((p + 1 : ℕ) : ℤ) = ((2 ^ (m + 1) * (2 * k + 1) : ℕ) : ℤ) := by
        push_cast at hpz ⊢
        rw [hpz]; ring
      exact_mod_cast this
    have hbig : 2 ≤ 2 ^ (m + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hnext : OMA.S_oeis_a340117.nextPrime p = p + 2 :=
      OMA.A340117Proof.nextPrime_eq (by omega) hq (fun r h1 h2 => by
        have hr : r = p + 1 := by omega
        subst hr
        rw [hp1]
        intro hpr
        have h2d : 2 ∣ 2 ^ (m + 1) * (2 * k + 1) := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
        have h22 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2d
        have hp1' : p = 1 := by omega
        exact Nat.not_prime_one (hp1' ▸ hp))
    apply OMA.A340117Proof.ne_zero_of hp
    rw [hnext]
    have e3 : p + (p + 2) = 2 ^ (m + 2) * (2 * k + 1) := by
      have : p + (p + 2) = 2 * (p + 1) := by ring
      rw [this, hp1, pow_succ 2 (m + 1)]; ring
    rw [e3, padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by omega)]
