import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2

/- The prime-factor balance excludes the first three possible 2-adic orders of
   the exponent of 17, and 241 excludes multiples of 3 in the dyadic exponent.
   The small supplier split builds on ChristFollower873461's PR #45062.
   The analytic estimate uses DPS0340's parent reduction #40482. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one B_anti)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2 (b3_b7_close zleaves_17)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n → 5 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n → (∃ p ∈ ({11, 23, 41, 47} : Finset ℕ), p ∣ n) → padicValNat 2 n ≤ A

lemma lift_odd {x d k q : ℕ} (hq : q ∣ x ^ d + 1) :
    q ∣ x ^ (d * (2 * k + 1)) + 1 := by
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [pow_mul]
  exact hq.trans (by simpa using ho.nat_add_dvd_pow_add_pow (x ^ d) 1)

lemma sieve {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (he : e % 32 = 0) (ha : a % 8 = 4) : e % 256 = 0 ∧ ¬ 3 ∣ a := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨close, seedTwo, unique, _, _, squareFree, seedOdd, _⟩ := facts hP hK E
  constructor
  · have h32 : e % 64 ≠ 32 := by
      intro hbad
      have hseed := lift_odd (x := 17) (d := 32) (k := e / 64) (q := 1409) (by decide)
      rw [show 32 * (2 * (e / 64) + 1) = e by omega, Nat.add_comm] at hseed
      have h1409 := seedOdd 1409 (by norm_num) (by decide) (by decide) hseed
      have h5 := close 5 (by norm_num) (by decide) (by decide) 1409 h1409 (by decide)
      have := unique 3 (by norm_num) (by decide) (by decide) 1409 h1409 5 h5 (by decide) (by decide)
      omega
    have h64 : e % 128 ≠ 64 := by
      intro hbad
      have hseed := lift_odd (x := 17) (d := 64) (k := e / 128) (q := 769) (by decide)
      rw [show 64 * (2 * (e / 128) + 1) = e by omega, Nat.add_comm] at hseed
      have h769 := seedOdd 769 (by norm_num) (by decide) (by decide) hseed
      have h5 := close 5 (by norm_num) (by decide) (by decide) 769 h769 (by decide)
      have h11 := close 11 (by norm_num) (by decide) (by decide) 769 h769 (by decide)
      have := unique 3 (by norm_num) (by decide) (by decide) 5 h5 11 h11 (by decide) (by decide)
      omega
    have h128 : e % 256 ≠ 128 := by
      intro hbad
      have hseed := lift_odd (x := 17) (d := 128) (k := e / 256) (q := 3329) (by decide)
      rw [show 128 * (2 * (e / 256) + 1) = e by omega, Nat.add_comm] at hseed
      have h3329 := seedOdd 3329 (by norm_num) (by decide) (by decide) hseed
      exact squareFree 3 (by norm_num) (by decide) (by decide) 3329 h3329 (by decide)
    omega
  · intro h3
    have hseed := lift_odd (x := 2) (d := 12) (k := a / 24) (q := 241) (by decide)
    rw [show 12 * (2 * (a / 24) + 1) = a by omega] at hseed
    have h241 := seedTwo 241 (by norm_num) (by decide) (by decide) hseed
    exact squareFree 11 (by norm_num) (by decide) (by decide) 241 h241 (by decide)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2.H4 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 10 (max A B), fun n h hrep he ha => ?_⟩
  by_cases low : padicValNat 2 n ≤ 10
  · exact low.trans (le_max_left _ _)
  have hz : Nat.Prime 17 := by norm_num
  have he2 := (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hrep 17).mpr rfl).2.2
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hrep
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  have in_n (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2.1
  obtain ⟨he256, ha3⟩ := sieve hP E he ha
  by_cases far : ∀ p ∈ P, 3 ∣ p + 1 → 83 ≤ p
  · exfalso
    refine b3_b7_close (b3 := 4 / 3 * (84 / 82)) (a0 := 11) hP hz (by decide) E
      (by omega) (by omega) (by norm_num) (by norm_num) ?_
      (fun L hLp hleaf => zleaves_17 hLp hleaf) (by norm_num)
    intro p hp hd
    have hbound := B_anti (a := 83) (b := p) (by decide) (far p hp hd)
    have hconst : ((((83 : ℕ) : ℚ) + 1) / (((83 : ℕ) : ℚ) - 1)) = 84 / 82 := by norm_num
    rw [hconst] at hbound
    exact mul_le_mul_of_nonneg_left hbound (by norm_num)
  · push_neg at far
    obtain ⟨p, hp, hd, hlt⟩ := far
    by_cases hf : 5 ∣ n
    · exact (hA n h hrep he256 ha ha3 hf).trans ((le_max_left A B).trans (le_max_right _ _))
    · have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ n.factorization 17 → c ∈ ({17} : Finset ℕ) :=
        fun c hc hv => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hv))
      obtain ⟨close, _, _, _, _, squareFree, _, _⟩ := facts hP hK E
      have h5 : ¬ 5 ∣ p + 1 := fun v => hf (in_n 5 (close 5 (by norm_num) (by decide) (by decide) p hp v))
      have h9 := squareFree 3 (by norm_num) (by decide) (by decide) p hp
      have h17 : p ≠ 17 := fun eq => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr eq)
      have hne5 : p ≠ 5 := fun eq => hf (eq ▸ in_n p hp)
      have table : ∀ i : Fin 83, i.val.Prime → i.val ≠ 2 → i.val ≠ 5 → i.val ≠ 17 →
          3 ∣ i.val + 1 → ¬ 9 ∣ i.val + 1 → ¬ 5 ∣ i.val + 1 →
          i.val ∈ ({11, 23, 41, 47} : Finset ℕ) := by decide
      have hmem := table ⟨p, hlt⟩ (hP p hp).1 (hP p hp).2 hne5 h17 hd h9 h5
      exact (hB n h hrep he256 ha ha3 ⟨p, hmem, in_n p hp⟩).trans
        ((le_max_right A B).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2
