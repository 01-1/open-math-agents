import OMAStatements.S_oeis_a094787
import Mathlib

namespace OMA.P_oeis_a094787

open OMA.S_oeis_a094787

private lemma dvd_and_not_sq_dvd_of_modEq {r a b d : ℕ}
    (hmod : a ≡ b [MOD r ^ 2])
    (h1 : (r : ℤ) ∣ (b : ℤ) ^ 2 - (d : ℤ))
    (h2 : ¬ (r : ℤ) ^ 2 ∣ (b : ℤ) ^ 2 - (d : ℤ)) :
    (r : ℤ) ∣ (a : ℤ) ^ 2 - (d : ℤ) ∧ ¬ (r : ℤ) ^ 2 ∣ (a : ℤ) ^ 2 - (d : ℤ) := by
  have hsub : ((r : ℤ) ^ 2) ∣ (a : ℤ) - (b : ℤ) := by
    have h := (Int.natCast_modEq_iff.mpr hmod)
    have h' : ((r ^ 2 : ℕ) : ℤ) ∣ (b : ℤ) - (a : ℤ) := Int.modEq_iff_dvd.mp h
    have h'' : ((r ^ 2 : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
      simpa using dvd_neg.mpr h'
    simpa [Nat.cast_pow] using h''
  have hsq : ((r : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - (d : ℤ)) - ((b : ℤ) ^ 2 - (d : ℤ)) := by
    have hfac : ((a : ℤ) ^ 2 - (d : ℤ)) - ((b : ℤ) ^ 2 - (d : ℤ)) =
        ((a : ℤ) - (b : ℤ)) * ((a : ℤ) + (b : ℤ)) := by ring
    rw [hfac]
    exact dvd_mul_of_dvd_left hsub _
  have hr_dvd_diff : (r : ℤ) ∣ ((a : ℤ) ^ 2 - (d : ℤ)) - ((b : ℤ) ^ 2 - (d : ℤ)) :=
    dvd_trans (dvd_pow_self (r : ℤ) (by norm_num : 2 ≠ 0)) hsq
  constructor
  · have := dvd_add h1 hr_dvd_diff
    simpa using this
  · intro ha
    have := dvd_sub ha hsq
    have hb : (r : ℤ) ^ 2 ∣ (b : ℤ) ^ 2 - (d : ℤ) := by simpa using this
    exact h2 hb

private lemma exists_prime_exact_dvd_sq_sub {d B : ℕ} (hd : 1 ≤ d) :
    ∃ (r a : ℕ), r.Prime ∧ B < r ∧
      (r : ℤ) ∣ (a : ℤ) ^ 2 - (d : ℤ) ∧ ¬ (r : ℤ) ^ 2 ∣ (a : ℤ) ^ 2 - (d : ℤ) := by
  set Q : ℕ := (B + 2).factorial
  have hQ_ge2 : 2 ≤ Q := by
    have h2 : 2 ≤ B + 2 := by omega
    have hfact := Nat.factorial_le h2
    simpa using hfact
  have hmul_ge4 : 4 ≤ d * Q ^ 2 := by nlinarith
  set N : ℕ := d * Q ^ 2 - 1
  have hN_ne1 : N ≠ 1 := by omega
  obtain ⟨r, hr_prime, hr_dvd_N⟩ := Nat.exists_prime_and_dvd hN_ne1
  have hr_not_dvd_mul : ¬ r ∣ d * Q ^ 2 := by
    intro h
    have h1 : r ∣ d * Q ^ 2 - N := Nat.dvd_sub h hr_dvd_N
    have h2 : d * Q ^ 2 - N = 1 := by omega
    rw [h2] at h1
    exact hr_prime.not_dvd_one h1
  have hr_gt_B2 : B + 2 < r := by
    by_contra hle
    push Not at hle
    have hr_pos : 0 < r := hr_prime.pos
    have hfac : r ∣ Q := Nat.dvd_factorial hr_pos hle
    have hmul : r ∣ d * Q ^ 2 := dvd_mul_of_dvd_right (dvd_pow hfac (by norm_num : 2 ≠ 0)) d
    exact hr_not_dvd_mul hmul
  have hr_gt_B : B < r := by omega
  have hr_not_dvd_d : ¬ r ∣ d := fun h => hr_not_dvd_mul (dvd_mul_of_dvd_left h _)
  have hr_not_dvd_Q : ¬ r ∣ Q := fun h =>
    hr_not_dvd_mul (dvd_mul_of_dvd_right (dvd_pow h (by norm_num : 2 ≠ 0)) d)
  set t0 : ℕ := Q * d
  have hr_not_dvd_t0 : ¬ r ∣ t0 := by
    intro h
    rcases hr_prime.dvd_mul.mp h with hQ | hd'
    · exact hr_not_dvd_Q hQ
    · exact hr_not_dvd_d hd'
  have hident : (t0 : ℤ) ^ 2 - (d : ℤ) = (d : ℤ) * (N : ℤ) := by
    have hN_cast : (N : ℤ) = (d : ℤ) * (Q : ℤ) ^ 2 - 1 := by
      have : 1 ≤ d * Q ^ 2 := by omega
      simp only [N]
      rw [Nat.cast_sub this]
      push_cast
      ring
    rw [hN_cast]
    simp only [t0]
    push_cast
    ring
  have hr_dvd_t0 : (r : ℤ) ∣ (t0 : ℤ) ^ 2 - (d : ℤ) := by
    rw [hident]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hr_dvd_N) _
  by_cases hsq : (r : ℤ) ^ 2 ∣ (t0 : ℤ) ^ 2 - (d : ℤ)
  · refine ⟨r, t0 + r, hr_prime, hr_gt_B, ?_, ?_⟩
    · have hexp : ((t0 + r : ℕ) : ℤ) ^ 2 - (d : ℤ) =
          ((t0 : ℤ) ^ 2 - (d : ℤ)) + (r : ℤ) * (2 * (t0 : ℤ) + (r : ℤ)) := by
        push_cast; ring
      rw [hexp]
      exact dvd_add hr_dvd_t0 (dvd_mul_right _ _)
    · intro hsq'
      have hexp : ((t0 + r : ℕ) : ℤ) ^ 2 - (d : ℤ) =
          ((t0 : ℤ) ^ 2 - (d : ℤ)) + (2 * (t0 : ℤ)) * (r : ℤ) + (r : ℤ) ^ 2 := by
        push_cast; ring
      rw [hexp] at hsq'
      have h1 : (r : ℤ) ^ 2 ∣ ((t0 : ℤ) ^ 2 - (d : ℤ)) + (2 * (t0 : ℤ)) * (r : ℤ) := by
        have := dvd_sub hsq' (dvd_refl ((r : ℤ) ^ 2))
        simpa using this
      have h2 : (r : ℤ) ^ 2 ∣ (2 * (t0 : ℤ)) * (r : ℤ) := by
        have := dvd_sub h1 hsq
        simpa using this
      have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast hr_prime.ne_zero
      have h3 : (r : ℤ) * (r : ℤ) ∣ (2 * (t0 : ℤ)) * (r : ℤ) := by
        simpa [sq] using h2
      have h4 : (r : ℤ) ∣ 2 * (t0 : ℤ) := (mul_dvd_mul_iff_right hr0).mp h3
      have h4_nat : r ∣ 2 * t0 := by exact_mod_cast h4
      rcases hr_prime.dvd_mul.mp h4_nat with h2' | ht0'
      · have hle : r ≤ 2 := Nat.le_of_dvd (by norm_num) h2'
        omega
      · exact hr_not_dvd_t0 ht0'
  · exact ⟨r, t0, hr_prime, hr_gt_B, hr_dvd_t0, hsq⟩

private lemma exists_simultaneous (p : ℕ) :
    ∀ k ≤ p, ∃ (P M : ℕ), 0 < P ∧
      ∀ q < k, ∃ r : ℕ, r.Prime ∧ r ^ 2 ∣ P ∧
        (r : ℤ) ∣ (M : ℤ) ^ 2 - ((p - q : ℕ) : ℤ) ∧
        ¬ (r : ℤ) ^ 2 ∣ (M : ℤ) ^ 2 - ((p - q : ℕ) : ℤ) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨1, 0, Nat.one_pos, fun q hq => by omega⟩
  | succ k ih =>
    intro hkp
    obtain ⟨P, M, hP_pos, hM⟩ := ih (by omega)
    have hd : 1 ≤ p - k := by omega
    obtain ⟨r, a, hr_prime, hr_gt_P, hr1, hr2⟩ := exists_prime_exact_dvd_sq_sub (B := P) hd
    have hcop_rP : Nat.Coprime r P := by
      refine hr_prime.coprime_iff_not_dvd.mpr ?_
      intro hdvd
      have := Nat.le_of_dvd hP_pos hdvd
      omega
    have hcop : Nat.Coprime P (r ^ 2) := (hcop_rP.pow_left 2).symm
    let crt := Nat.chineseRemainder hcop M a
    refine ⟨P * r ^ 2, crt.val, Nat.mul_pos hP_pos (pow_pos hr_prime.pos 2), ?_⟩
    intro q hq
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq_lt | rfl
    · obtain ⟨rq, hrq_prime, hrq_dvd_P, hrq1, hrq2⟩ := hM q hq_lt
      have hmod : crt.val ≡ M [MOD rq ^ 2] := crt.property.1.of_dvd hrq_dvd_P
      obtain ⟨h1', h2'⟩ := dvd_and_not_sq_dvd_of_modEq hmod hrq1 hrq2
      exact ⟨rq, hrq_prime, dvd_mul_of_dvd_left hrq_dvd_P _, h1', h2'⟩
    · have hmod : crt.val ≡ a [MOD r ^ 2] := crt.property.2
      obtain ⟨h1', h2'⟩ := dvd_and_not_sq_dvd_of_modEq hmod hr1 hr2
      exact ⟨r, hr_prime, dvd_mul_left _ _, h1', h2'⟩

private lemma not_isPerfectPower_of_exact_prime_dvd {x r : ℕ}
    (hr : r.Prime) (h1 : r ∣ x) (h2 : ¬ r ^ 2 ∣ x) : ¬ IsPerfectPower x := by
  rintro ⟨m, k, hk, rfl⟩
  have hrm : r ∣ m := hr.dvd_of_dvd_pow h1
  have hr2m2 : r ^ 2 ∣ m ^ 2 := pow_dvd_pow_of_dvd hrm 2
  have hm2mk : m ^ 2 ∣ m ^ k := pow_dvd_pow m hk
  exact h2 (dvd_trans hr2m2 hm2mk)

end OMA.P_oeis_a094787

open OMA.S_oeis_a094787 OMA.P_oeis_a094787 in
theorem OMA.solution : type_of% @OMA.S_oeis_a094787.main := by
  intro p hp
  obtain ⟨P, M, hP_pos, hM⟩ := exists_simultaneous p p le_rfl
  let Mbig : ℕ := M + (p + 1) * P
  have hMbig_ge : p + 1 ≤ Mbig := by dsimp only [Mbig]; nlinarith
  have hMbig_sq_gt : p < Mbig ^ 2 := by nlinarith
  set n : ℕ := Mbig ^ 2 - p
  have hn_ge1 : 1 ≤ n := by omega
  refine ⟨n, hn_ge1, ?_, ?_⟩
  · refine ⟨hp, Mbig, 2, le_rfl, ?_⟩
    omega
  · intro q hq
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr_prime, hr_dvd_P, hr1, hr2⟩ := hM q hlt
    have hmod : Mbig ≡ M [MOD r ^ 2] := by
      have hmodP : Mbig ≡ M [MOD P] := by
        simp only [Mbig, Nat.ModEq]
        simp [Nat.add_mul_mod_self_right]
      exact hmodP.of_dvd hr_dvd_P
    obtain ⟨h1', h2'⟩ := dvd_and_not_sq_dvd_of_modEq hmod hr1 hr2
    have hqn_cast : ((q + n : ℕ) : ℤ) = (Mbig : ℤ) ^ 2 - ((p - q : ℕ) : ℤ) := by
      have hqn_eq : q + n = Mbig ^ 2 - (p - q) := by omega
      have hle : p - q ≤ Mbig ^ 2 := by omega
      rw [hqn_eq, Nat.cast_sub hle]
      push_cast
      ring
    rw [← hqn_cast] at h1' h2'
    have h1_nat : r ∣ q + n := Int.natCast_dvd_natCast.mp h1'
    have h2_nat : ¬ r ^ 2 ∣ q + n := by
      intro h
      exact h2' (by exact_mod_cast h)
    exact not_isPerfectPower_of_exact_prime_dvd hr_prime h1_nat h2_nat hq.2
