import OMAReductions.R_OeisA135508_conjecture_R1_H2_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# A finite test for each prime modulus in McEachen's conjecture

diregoblin's note 113360 gives the fixed-modulus argument. Heroic297 identified
the residue class modulo 3q and the unresolved uniform bound in note 90185.
Dirichlet's theorem supplies a prime in that class, and Hennyrick's prime-index
lemma (PR 1354) introduces the modulus into the sequence. We give the cutoff,
prove its finite-prefix equivalence in the original sequence, and apply it to
480059959, whose first such witness is reached at multiplier 25.
-/

namespace OMA.R_OeisA135508_conjecture_R1_H2_R1_H2_R1

open OeisA135508 (a x)
open OMA.R_OeisA135508_conjecture_R1 (a_eq_div_gcd prime_target_iff)
open OMA.R_OeisA135508_conjecture_R1_H2_R1 (witness_divides_later)

/-- Every prime modulus at least five has a prime witness, without a size assumption. -/
theorem exists_prime_witness {q : ℕ} (hq : q.Prime) (five : 5 ≤ q) :
    ∃ s : ℕ, s.Prime ∧ 5 < s ∧ s % 3 = 2 ∧ q ∣ s + 2 := by
  let b := q^2 - 2
  have square : 2 ≤ q^2 := (by decide : 2 ≤ (5 : ℕ)^2).trans (Nat.pow_le_pow_left five 2)
  have add : b + 2 = q^2 := Nat.sub_add_cancel square
  have noThree : ¬ 3 ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
    omega
  have sqmod : q^2 % 3 = 1 := by
    rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with h | h <;>
      rw [pow_two, Nat.mul_mod, h]
  have bmod : b % 3 = 2 := by omega
  have divides : q ∣ b + 2 := by rw [add, pow_two]; exact dvd_mul_right _ _
  have cbq : b.Coprime q := (hq.coprime_iff_not_dvd.mpr (by
    intro qb
    have two : q ∣ 2 := (Nat.dvd_add_iff_right qb).mpr divides
    have := Nat.le_of_dvd (by decide : 0 < 2) two
    omega)).symm
  have cb3 : b.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  obtain ⟨s, hs, prime, congr⟩ := Nat.forall_exists_prime_gt_and_modEq 5
    (q := 3*q) (a := b) (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨cb3, cbq⟩)
  have mod3 : s % 3 = b % 3 := congr.of_mul_right q
  have modq : s ≡ b [MOD q] := congr.of_mul_left 3
  exact ⟨s, prime, hs, mod3.trans bmod,
    Nat.modEq_zero_iff_dvd.mp ((modq.add_right 2).trans divides.modEq_zero_nat)⟩

/-- At p = s+3 the sequence index p−3 has already reached the witness. -/
theorem value_after_witness {q s p : ℕ} (hq : 1 < q) (hs : s.Prime)
    (large : 5 < s) (residue : s % 3 = 2) (introduces : q ∣ s+2)
    (hp : p.Prime) (divides : q ∣ p-2) (later : s+3 ≤ p) : a (p-1) = p := by
  have index : q ∣ x (p-3) := witness_divides_later hs large residue introduces (by omega)
  have common := Nat.not_coprime_of_dvd_of_dvd hq index divides
  change Nat.gcd (x (p-3)) (p-2) ≠ 1 at common
  have positive := Nat.gcd_pos_of_pos_right (x (p-3)) (show 0 < p-2 by omega)
  apply (prime_target_iff hp (by omega)).2
  rw [a_eq_div_gcd _ (by omega), show p-3+1 = p-2 by omega]
  exact ne_of_lt (Nat.div_lt_self (by omega) (by omega))

theorem eventually_in_progression {q : ℕ} (hq : q.Prime) (five : 5 ≤ q) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p → p ≡ 2 [MOD q] → a (p-1) = p := by
  obtain ⟨s, hs, large, residue, introduces⟩ := exists_prime_witness hq five
  exact ⟨s+3, fun _ hp later row =>
    value_after_witness hq.one_lt hs large residue introduces hp row.symm.dvd' later⟩

/-- For any prime witness, checking the original conjecture in its row is a finite test. -/
theorem finite_test_iff {q s : ℕ} (hq : 1 < q) (hs : s.Prime) (large : 5 < s)
    (residue : s % 3 = 2) (introduces : q ∣ s+2) :
    (∀ p : ℕ, p.Prime → p ≡ 2 [MOD q] → ¬ (p-2).Prime → a (p-1) = p) ↔
    (∀ p : ℕ, p ≤ s+2 → p.Prime → p ≡ 2 [MOD q] → ¬ (p-2).Prime → a (p-1) = p) := by
  constructor
  · exact fun h p _ => h p
  · intro small p hp row composite
    by_cases before : p ≤ s+2
    · exact small p before hp row composite
    · exact value_after_witness hq hs large residue introduces hp row.symm.dvd' (by omega)

private theorem lucas_of_list {n : ℕ} (g : ZMod n) (fs : List ℕ)
    (product : n-1 = fs.prod) (primes : ∀ f ∈ fs, f.Prime)
    (full : g^(n-1) = 1) (parts : ∀ f ∈ fs, g^((n-1)/f) ≠ 1) : n.Prime := by
  apply lucas_primality n g full
  intro q hq hd
  rw [product] at hd
  obtain ⟨f, mem, factor⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (primes f mem)).mp factor
  exact parts _ mem

private theorem modulus_prime : Nat.Prime 480059959 := by
  apply lucas_of_list (3 : ZMod 480059959) [2, 3, 7, 7, 67, 24371] (by decide)
  · intro f mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
  · reduce_mod_char
  · intro f mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem witness_prime : Nat.Prime 12001498973 := by
  apply lucas_of_list (2 : ZMod 12001498973) [2, 2, 397, 1297, 5827] (by decide)
  · intro f mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> norm_num1
  · reduce_mod_char
  · intro f mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem short_cofactors {k : ℕ} (small : k < 25) (prime : (2+480059959*k).Prime) :
    k = 0 ∨ k = 23 := by
  -- The product of 2, 3, 5, 7, 11, 19, 43, 307 and 42433 screens the discarded inputs.
  have table : ∀ i : Fin 25, i.val = 0 ∨ i.val = 23 ∨
      (1 < Nat.gcd (2+480059959*i.val) 24585336068370 ∧
       Nat.gcd (2+480059959*i.val) 24585336068370 < 2+480059959*i.val) := by decide +kernel
  rcases table ⟨k, small⟩ with h | h | ⟨lower, upper⟩
  · exact Or.inl h
  · exact Or.inr h
  · have bad := prime.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left _ 24585336068370)
    change 1 < Nat.gcd (2+480059959*k) 24585336068370 at lower
    change Nat.gcd (2+480059959*k) 24585336068370 < 2+480059959*k at upper
    omega

/-- All noninitial primes in this row have an explicit timely prime witness. -/
theorem fixed_timely_witness {p : ℕ} (hp : p.Prime) (five : 5 ≤ p) (divides : 480059959 ∣ p-2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ p-2 ∧
      ∃ s : ℕ, s.Prime ∧ 5 < s ∧ s < p-2 ∧ s % 3 = 2 ∧ q ∣ s+2 := by
  by_cases later : 12001498973 < p-2
  · exact ⟨480059959, modulus_prime, divides, 12001498973, witness_prime,
      by decide, later, by decide, by decide⟩
  · obtain ⟨k, hk⟩ := divides
    have repr : p = 2+480059959*k := by omega
    rcases short_cofactors (k := k) (by omega) (repr ▸ hp) with h | h
    · omega
    · have eq : p = 11041379059 := by omega
      rw [eq]
      exact ⟨23, by decide, by decide, 113, by decide, by decide, by decide, by decide, by decide⟩

/-- The entire progression, including the prime p = 2. -/
theorem prime_progression (p : ℕ) (hp : p.Prime) (row : p ≡ 2 [MOD 480059959]) :
    a (p-1) = p := by
  by_cases first : p = 2
  · subst p
    exact OeisA135508.a_1
  have divides := row.symm.dvd'
  have five : 5 ≤ p := by
    obtain ⟨k, hk⟩ := divides
    have := hp.two_le
    omega
  obtain ⟨q, hq, factor, s, hs, large, before, residue, introduces⟩ :=
    fixed_timely_witness hp five divides
  exact value_after_witness hq.one_lt hs large residue introduces hp factor (by omega)

/-- Dirichlet supplies a witness for every possible least prime factor. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q → ∃ s : ℕ, s.Prime ∧ 5 < s ∧ s % 3 = 2 ∧ q ∣ s+2

/-- For each remaining least factor, only primes up to its first witness plus two remain. -/
def H2 : Prop :=
  ∀ q s : ℕ, q.Prime → 1000000 < q → q ≠ 480059959 →
    s.Prime → 5 < s → s % 3 = 2 → q ∣ s+2 →
    (∀ t : ℕ, t.Prime → 5 < t → t % 3 = 2 → q ∣ t+2 → s ≤ t) →
    ∀ p : ℕ, p ≤ s+2 → p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p-2).Prime → (p-2).minFac = q →
      ∃ d : ℕ, d.Prime ∧ d ∣ p-2 ∧
        ∃ t : ℕ, t.Prime ∧ 5 < t ∧ t < p-2 ∧ t % 3 = 2 ∧ d ∣ t+2

theorem witnesses_exist : H1 := fun _ hq five => exists_prime_witness hq five

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R1_H2_R1.H2 := by
  intro allRows short p hp five residue composite big
  let q := (p-2).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have divides : q ∣ p-2 := Nat.minFac_dvd _
  by_cases fixed : q = 480059959
  · exact fixed_timely_witness hp five (fixed ▸ divides)
  · classical
    obtain has := allRows q hq (by change 1000000 < q at big; omega)
    let s := Nat.find has
    obtain ⟨prime, large, mod3, shift⟩ := Nat.find_spec has
    by_cases before : s < p-2
    · exact ⟨q, hq, divides, s, prime, large, before, mod3, shift⟩
    · exact short q s hq big fixed prime large mod3 shift
        (fun _ ht ht5 hm hd => Nat.find_min' has ⟨ht, ht5, hm, hd⟩)
        p (by omega) hp five residue composite rfl

theorem remaining_iff_parent : H2 ↔ OMA.R_OeisA135508_conjecture_R1_H2_R1.H2 := by
  refine ⟨main witnesses_exist, ?_⟩
  intro parent q s hq big fixed hs large mod3 shift first p small hp five residue composite least
  exact parent p hp five residue composite (least ▸ big)

end OMA.R_OeisA135508_conjecture_R1_H2_R1_H2_R1
