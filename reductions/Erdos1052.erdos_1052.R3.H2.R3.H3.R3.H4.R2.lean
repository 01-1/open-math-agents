import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd primes of exponent one in a unitary perfect number

Put `a = v₂(n)`. For `a ≥ 11`, either at least five odd primes occur exactly
once, or their set is exactly `{3, 5, 7, 13}`, with `a` even and `a % 12 ≠ 6`.
The two hypotheses below ask for uniform bounds in those remaining families.

The proof bounds the contribution from primes of exponent at least two by a
finite product and a telescoping tail. In the four-prime case with `a % 12 = 6`,
the factor `2^a + 1` already supplies both 5 and 13. If either prime divides
`p² + 1`, the exponent of `p` cannot be two. A finite product using this restriction,
together with the bound for the remaining tail, gives a strict abundancy bound.

The earlier reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R4 also uses
first-power gains and a four-prime table. Here we apply the seed restriction
to the remaining prime powers, allowing arbitrarily many of them.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2

namespace FourSupport

lemma envelope_antitone {x y : ℚ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    (2 * y - 2) / (2 * y - 3) ≤ (2 * x - 2) / (2 * x - 3) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma envelope_step {x : ℚ} (hx : 2 ≤ x) :
    (1 + (x ^ 2)⁻¹) * ((2 * (x + 2) - 2) / (2 * (x + 2) - 3)) ≤
      (2 * x - 2) / (2 * x - 3) := by
  have hxp : 0 < x := by linarith
  have h1 : 0 < 2 * (x + 2) - 3 := by linarith
  have h2 : 0 < 2 * x - 3 := by linarith
  rw [show 1 + (x ^ 2)⁻¹ = (x ^ 2 + 1) / x ^ 2 by field_simp,
    div_mul_div_comm, div_le_div_iff₀ (mul_pos (sq_pos_of_pos hxp) h1) h2]
  nlinarith

/-- Upper bound for the square-exponent product on a finite set of odd integers. -/
theorem tail_aux (k : ℕ) : ∀ (s : Finset ℕ), s.card = k → ∀ (a : ℕ),
    2 ≤ a → (∀ p ∈ s, a ≤ p ∧ Odd p) →
    (∏ p ∈ s, (1 + ((p : ℚ) ^ 2)⁻¹)) ≤ (2 * (a : ℚ) - 2) / (2 * a - 3) := by
  let envelope (x : ℚ) : ℚ := (2 * x - 2) / (2 * x - 3)
  induction k with
  | zero =>
    intro s hk a ha _
    rw [Finset.card_eq_zero.mp hk, Finset.prod_empty]
    have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
    apply (le_div_iff₀ (by linarith)).2
    linarith
  | succ k ih =>
    intro s hk a ha h
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let p := s.min' hne
    have hp : p ∈ s := Finset.min'_mem s hne
    obtain ⟨hap, hpodd⟩ := h p hp
    have htail : ∀ q ∈ s.erase p, p + 2 ≤ q ∧ Odd q := by
      intro q hq
      obtain ⟨hne', hqs⟩ := Finset.mem_erase.mp hq
      obtain ⟨_, hqodd⟩ := h q hqs
      have hle : p ≤ q := Finset.min'_le s q hqs
      refine ⟨?_, hqodd⟩
      obtain ⟨u, hu⟩ := hpodd
      obtain ⟨v, hv⟩ := hqodd
      omega
    have hcard : (s.erase p).card = k := by
      rw [Finset.card_erase_of_mem hp, hk]
      omega
    have hb := ih (s.erase p) hcard (p + 2) (by omega) htail
    rw [← Finset.insert_erase hp, Finset.prod_insert (Finset.notMem_erase _ _)]
    have hap' : (a : ℚ) ≤ p := by exact_mod_cast hap
    have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
    calc
      _ ≤ (1 + ((p : ℚ) ^ 2)⁻¹) * envelope (↑(p + 2 : ℕ)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (1 + ((p : ℚ) ^ 2)⁻¹) * envelope ((p : ℚ) + 2) := by norm_cast
      _ ≤ envelope p := envelope_step (ha'.trans hap')
      _ ≤ envelope a := envelope_antitone ha' hap'

set_option maxRecDepth 8192 in
lemma small_primes_complete :
    ∀ p : Fin 97, (p : ℕ).Prime → (p : ℕ) ≠ 2 → (p : ℕ) ∈
      ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
        43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89} : Finset ℕ) := by
  decide

/-- Bound the product for odd primes by computing the factors below 97 and estimating the tail. -/
lemma baseline_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2) :
    (∏ p ∈ s, (1 + ((p : ℚ) ^ 2)⁻¹)) ≤ 61 / 50 := by
  classical
  let smallPrimes : Finset ℕ :=
    {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
      43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89}
  let sqFactor (p : ℕ) : ℚ := 1 + ((p : ℚ) ^ 2)⁻¹
  let envelope (x : ℚ) : ℚ := (2 * x - 2) / (2 * x - 3)
  let lo := s.filter (fun p => p ∈ smallPrimes)
  let hi := s.filter (fun p => p ∉ smallPrimes)
  have hlo : ∏ p ∈ lo, sqFactor p ≤ ∏ p ∈ smallPrimes, sqFactor p :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ _ => by unfold sqFactor; positivity)
      (fun _ _ _ => by unfold sqFactor; exact le_add_of_nonneg_right (by positivity))
  have hhi : ∏ p ∈ hi, sqFactor p ≤ envelope 97 := by
    apply tail_aux hi.card hi rfl 97 (by decide)
    intro p hp
    obtain ⟨hps, hpm⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, hn⟩ := hs p hps
    refine ⟨?_, hpr.odd_of_ne_two hn⟩
    by_contra! hlt
    exact hpm (small_primes_complete ⟨p, hlt⟩ hpr hn)
  calc
    _ = (∏ p ∈ lo, sqFactor p) * (∏ p ∈ hi, sqFactor p) :=
      (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    _ ≤ (∏ p ∈ smallPrimes, sqFactor p) * envelope 97 :=
      mul_le_mul hlo hhi (Finset.prod_nonneg (fun _ _ => by unfold sqFactor; positivity))
        (Finset.prod_nonneg (fun _ _ => by unfold sqFactor; positivity))
    _ ≤ _ := by norm_num [smallPrimes, sqFactor, envelope, Finset.prod_insert]

lemma one_le_boost (p : ℕ) (h : 1 ≤ p) :
    1 ≤ (p : ℚ) * (p + 1 : ℚ) / ((p : ℚ) ^ 2 + 1) := by
  have hp : (1 : ℚ) ≤ p := by exact_mod_cast h
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma boost_antitone {p q : ℕ} (hp : 3 ≤ p) (hpq : p ≤ q) :
    (q : ℚ) * (q + 1 : ℚ) / ((q : ℚ) ^ 2 + 1) ≤
      (p : ℚ) * (p + 1 : ℚ) / ((p : ℚ) ^ 2 + 1) := by
  have hp' : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hd : 0 ≤ (p : ℚ) * q - p - q - 1 := by
    nlinarith [mul_nonneg (show 0 ≤ (p : ℚ) - 2 by linarith)
                          (show 0 ≤ (q : ℚ) - 2 by linarith)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hq') hd]

lemma factor_bound (p e : ℕ) (hp : 1 ≤ p) (he : 0 < e) :
    1 + ((p : ℚ) ^ e)⁻¹ ≤
      (1 + ((p : ℚ) ^ 2)⁻¹) *
        (if e = 1 then (p : ℚ) * (p + 1 : ℚ) / ((p : ℚ) ^ 2 + 1) else 1) := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  by_cases h : e = 1
  · subst e
    simp only [if_true, pow_one]
    have hp0 : (0 : ℚ) < p := by linarith
    field_simp
    nlinarith
  · simp only [if_neg h, mul_one]
    have hpow : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ e := pow_le_pow_right₀ hp' (by omega)
    exact add_le_add_right (inv_anti₀ (by positivity) hpow) 1

lemma prod_gain_cap (T head : Finset ℕ) (m : ℕ) (hm : 3 ≤ m)
    (hc : T.card ≤ 4) (hhead : ∀ p ∈ head, 3 ≤ p ∧ p ≤ m)
    (hout : ∀ p ∈ T, p ∉ head → m ≤ p) :
    let boost (p : ℕ) : ℚ := (p : ℚ) * (p + 1 : ℚ) / ((p : ℚ) ^ 2 + 1)
    (∏ p ∈ T, boost p) ≤ (∏ p ∈ head, boost p / boost m) * boost m ^ 4 := by
  classical
  intro boost
  let f := fun p => if p ∈ head then boost p / boost m else 1
  have hm1 := one_le_boost m (by omega)
  have hm0 : 0 < boost m := by linarith
  have hf1 (p : ℕ) (hp : p ∈ head) : 1 ≤ boost p / boost m := by
    rw [le_div_iff₀ hm0, one_mul]
    exact boost_antitone (hhead p hp).1 (hhead p hp).2
  have hl : (∏ p ∈ T, f p) ≤ ∏ p ∈ head, boost p / boost m := by
    change (∏ p ∈ T, if p ∈ head then boost p / boost m else 1) ≤ _
    rw [← Finset.prod_filter]
    exact Finset.prod_le_prod_of_subset_of_one_le
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => zero_le_one.trans (hf1 p ((Finset.mem_filter.mp hp).2)))
      (fun p hp _ => hf1 p hp)
  have hpow : boost m ^ T.card ≤ boost m ^ 4 := pow_le_pow_right₀ hm1 hc
  calc
    _ ≤ ∏ p ∈ T, (f p * boost m) := by
      apply Finset.prod_le_prod
      · intro p hp
        unfold boost
        positivity
      · intro p hp
        by_cases h : p ∈ head
        · simp [f, h, hm0.ne']
        · simpa [f, h] using boost_antitone hm (hout p hp h)
    _ = (∏ p ∈ T, f p) * boost m ^ T.card := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ _ := mul_le_mul hl hpow (pow_nonneg hm0.le _)
      (Finset.prod_nonneg fun p hp => zero_le_one.trans (hf1 p hp))

lemma odd_bound (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 0 < e p) :
    let boost (p : ℕ) : ℚ := (p : ℚ) * (p + 1 : ℚ) / ((p : ℚ) ^ 2 + 1)
    ∏ p ∈ s, (1 + ((p : ℚ) ^ e p)⁻¹) ≤
      (61 / 50) * ∏ p ∈ s.filter (fun p => e p = 1), boost p := by
  intro boost
  let sqFactor (p : ℕ) : ℚ := 1 + ((p : ℚ) ^ 2)⁻¹
  have hbase := baseline_bound s fun p hp => ⟨(hs p hp).1, (hs p hp).2.1⟩
  calc
    _ ≤ ∏ p ∈ s, (sqFactor p * (if e p = 1 then boost p else 1)) := by
      apply Finset.prod_le_prod (fun p _ => by positivity)
      intro p hp
      exact factor_bound p (e p) (hs p hp).1.one_le (hs p hp).2.2
    _ = (∏ p ∈ s, sqFactor p) * (∏ p ∈ s.filter (fun p => e p = 1), boost p) := by
      rw [Finset.prod_mul_distrib, Finset.prod_filter]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbase
      (Finset.prod_nonneg (fun p _ => by unfold boost; positivity))

theorem first_power_support (s : Finset ℕ) (e : ℕ → ℕ) (a : ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 0 < e p)
    (hc : (s.filter (fun p => e p = 1)).card ≤ 4) (ha : 11 ≤ a)
    (hbal : (1 + ((2 : ℚ) ^ a)⁻¹) * (∏ p ∈ s, (1 + ((p : ℚ) ^ e p)⁻¹)) = 2) :
    s.filter (fun p => e p = 1) = {3, 5, 7, 11} ∨
    s.filter (fun p => e p = 1) = {3, 5, 7, 13} := by
  classical
  let boost (p : ℕ) : ℚ := (p : ℚ) * (p + 1 : ℚ) / ((p : ℚ) ^ 2 + 1)
  let T := s.filter (fun p => e p = 1)
  have ht (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 := by
    have h := hs p (Finset.mem_filter.mp hp).1
    exact ⟨h.1, h.2.1⟩
  have forbid (head : Finset ℕ) (m : ℕ) (hm : 3 ≤ m)
      (hhead : ∀ p ∈ head, 3 ≤ p ∧ p ≤ m)
      (hnum : (1 + ((2 : ℚ) ^ 11)⁻¹) * ((61 / 50) *
        ((∏ p ∈ head, boost p / boost m) * boost m ^ 4)) < 2)
      (hout : ∀ p ∈ T, p ∉ head → m ≤ p) : False := by
    have hg := prod_gain_cap T head m hm hc hhead hout
    have hob := (odd_bound s e hs).trans (mul_le_mul_of_nonneg_left hg (by norm_num))
    have hpow : (2 : ℚ) ^ 11 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
    have ht2 := add_le_add_right (inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 11) hpow) 1
    have hx := mul_le_mul ht2 hob (Finset.prod_nonneg (fun _ _ => by positivity)) (by norm_num)
    rw [hbal] at hx
    exact (not_le_of_gt hnum) hx
  have hlow (p : ℕ) (hp : p ∈ T) (hlt : p < 17) :
      p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    have hlist : ∀ q : Fin 17, (q : ℕ).Prime → (q : ℕ) ≠ 2 →
        (q : ℕ) = 3 ∨ (q : ℕ) = 5 ∨ (q : ℕ) = 7 ∨ (q : ℕ) = 11 ∨ (q : ℕ) = 13 := by decide
    exact hlist ⟨p,hlt⟩ (ht p hp).1 (ht p hp).2
  have h3 : 3 ∈ T := by
    by_contra h
    apply forbid {5, 7} 11 (by decide) (by decide) (by norm_num [boost, Finset.prod_insert])
    intro p hp hn
    by_contra! hlt
    have hh := hlow p hp (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hh with h'|h'|h'|h'|h' <;> subst p <;> contradiction
  have h5 : 5 ∈ T := by
    by_contra h
    apply forbid {3, 7} 11 (by decide) (by decide) (by norm_num [boost, Finset.prod_insert])
    intro p hp hn
    by_contra! hlt
    have hh := hlow p hp (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hh with h'|h'|h'|h'|h' <;> subst p <;> contradiction
  have h7 : 7 ∈ T := by
    by_contra h
    apply forbid {3, 5} 11 (by decide) (by decide) (by norm_num [boost, Finset.prod_insert])
    intro p hp hn
    by_contra! hlt
    have hh := hlow p hp (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hh with h'|h'|h'|h'|h' <;> subst p <;> contradiction
  have hlast : 11 ∈ T ∨ 13 ∈ T := by
    by_contra! h
    apply forbid {3, 5, 7} 17 (by decide) (by decide) (by norm_num [boost, Finset.prod_insert])
    intro p hp hn
    by_contra! hlt
    have hh := hlow p hp hlt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hh with h'|h'|h'|h'|h' <;> subst p <;> tauto
  rcases hlast with h11|h13
  · left
    symm
    apply Finset.eq_of_subset_of_card_le
    · change ({3, 5, 7, 11} : Finset ℕ) ⊆ T
      simp [Finset.insert_subset_iff, h3, h5, h7, h11]
    · exact hc.trans_eq (by decide)
  · right
    symm
    apply Finset.eq_of_subset_of_card_le
    · change ({3, 5, 7, 13} : Finset ℕ) ⊆ T
      simp [Finset.insert_subset_iff, h3, h5, h7, h13]
    · exact hc.trans_eq (by decide)

end FourSupport

namespace Partial1052

theorem only_five_contributes_three {n : ℕ} (hn : 0 < n)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1)
    {p : ℕ} (hp : p ∈ n.primeFactors) (hne : p ≠ 5) :
    ¬ 3 ∣ 1 + p ^ n.factorization p := by
  intro hd
  have h5mem : 5 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, h5]
    decide
  have hsub : ({p, 5} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hp h5mem
  have hpair := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
  rw [Finset.prod_pair hne, hbalance] at hpair
  have h5factor : 3 ∣ 1 + 5 ^ n.factorization 5 := by
    rw [h5]
    decide
  have hnine : 3 ^ 2 ∣ 2 * n := (Nat.mul_dvd_mul hd h5factor).trans hpair
  have hle := (Nat.prime_three.pow_dvd_iff_le_factorization (n := 2 * n) (by omega)).mp hnine
  have hzero : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [Nat.factorization_mul (show (2 : ℕ) ≠ 0 by decide) hn.ne', Finsupp.add_apply, hzero, h3] at hle
  omega

theorem even_factorization_of_mod_three_eq_two {n p : ℕ} (hn : 0 < n)
    (hbalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1)
    (hp : p % 3 = 2) (hne : p ≠ 5) : Even (n.factorization p) := by
  by_contra he
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
  have hmem : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  apply only_five_contributes_three hn hbalance h3 h5 hmem hne
  have hpow (j : ℕ) : 3 ∣ 1 + 2 ^ (2 * j + 1) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]
      omega
  have hmod (j : ℕ) : (1 + p ^ j) % 3 = (1 + 2 ^ j) % 3 := by
    rw [Nat.add_mod 1 (p ^ j) 3, Nat.add_mod 1 (2 ^ j) 3, Nat.pow_mod p j 3, hp]
  rw [Nat.dvd_iff_mod_eq_zero, hmod, hk]
  exact Nat.dvd_iff_mod_eq_zero.mp (hpow k)

theorem parity_of_two_and_exclusion_of_eleven (n : ℕ) (hn : 0 < n)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1) :
    Even (n.factorization 2) ∧ n.factorization 11 ≠ 1 := by
  constructor
  · exact even_factorization_of_mod_three_eq_two hn hbalance h3 h5 (by decide) (by decide)
  · obtain ⟨k, hk⟩ := even_factorization_of_mod_three_eq_two (p := 11)
      hn hbalance h3 h5 (by decide) (by decide)
    omega

end Partial1052

namespace Partial1052

theorem seed_dvd_when_six_mod_twelve (a : ℕ) (ha : a % 12 = 6) :
    65 ∣ 1 + 2 ^ a := by
  have h (j : ℕ) : 65 ∣ 1 + 2 ^ (12 * j + 6) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 12 * (j + 1) + 6 = (12 * j + 6) + 12 by omega, pow_add]
      omega
  have he : a = 12 * (a / 12) + 6 := by omega
  exact he ▸ h (a / 12)

theorem no_other_component_dvd_by_seed_prime {n p r : ℕ} (hn : 0 < n)
    (hbalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (h2 : 2 ∈ n.primeFactors) (hp : p ∈ n.primeFactors.erase 2) (hr : r.Prime)
    (hr2 : r ≠ 2) (hr1 : n.factorization r = 1) (hseed : r ∣ 1 + 2 ^ n.factorization 2) :
    ¬ r ∣ 1 + p ^ n.factorization p := by
  intro hd
  obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
  have hsub : ({p, 2} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hpmem h2
  have hpair := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
  rw [Finset.prod_pair hp2, hbalance] at hpair
  have hsquare : r ^ 2 ∣ 2 * n := by
    simpa only [pow_two] using (Nat.mul_dvd_mul hd hseed).trans hpair
  have hle := (hr.pow_dvd_iff_le_factorization (n := 2 * n) (by omega)).mp hsquare
  have hz : (2 : ℕ).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  rw [Nat.factorization_mul (show (2 : ℕ) ≠ 0 by decide) hn.ne', Finsupp.add_apply, hz, hr1] at hle
  omega

theorem seed_exponent_lower_bound {n p : ℕ} (hn : 0 < n)
    (hbalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hs : ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)) =
      ({3, 5, 7, 13} : Finset ℕ))
    (ha : n.factorization 2 % 12 = 6) (hp : p ∈ n.primeFactors.erase 2)
    (hpS : p ∉ ({3, 5, 7, 13} : Finset ℕ)) :
    2 ≤ n.factorization p ∧ ((5 ∣ p ^ 2 + 1 ∨ 13 ∣ p ^ 2 + 1) → 3 ≤ n.factorization p) := by
  have hsimple {q : ℕ} (hq : q ∈ ({3, 5, 7, 13} : Finset ℕ)) : n.factorization q = 1 := by
    rw [← hs, Finset.mem_filter] at hq
    exact hq.2
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hp0 : n.factorization p ≠ 0 := by
    have hpmem := (Finset.mem_erase.mp hp).2
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff] at hpmem
  have hp1 : n.factorization p ≠ 1 := by
    intro he
    apply hpS
    rw [← hs]
    exact Finset.mem_filter.mpr ⟨hp, he⟩
  refine ⟨by omega, fun hbad => ?_⟩
  by_contra hlt
  have he : n.factorization p = 2 := by omega
  have hseed := seed_dvd_when_six_mod_twelve _ ha
  rcases hbad with h5 | h13
  · apply no_other_component_dvd_by_seed_prime hn hbalance h2 hp (r := 5)
      (by decide) (by decide) (hsimple (by decide)) (dvd_trans (by decide : 5 ∣ 65) hseed)
    simpa only [he, Nat.add_comm 1] using h5
  · apply no_other_component_dvd_by_seed_prime hn hbalance h2 hp (r := 13)
      (by decide) (by decide) (hsimple (by decide)) (dvd_trans (by decide : 13 ∣ 65) hseed)
    simpa only [he, Nat.add_comm 1] using h13

end Partial1052

namespace UnitaryPerfect1052

theorem normalized_odd_balance {n : ℕ} (hn : 0 < n) (h2 : 1 ≤ n.factorization 2)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  calc
    _ = ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
      Finset.mul_prod_erase _ (fun (p : ℕ) => 1 + ((p : ℚ) ^ n.factorization p)⁻¹) h2mem
    _ = ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) /
        (p : ℚ) ^ n.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpos : 0 < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      field_simp
      ring
    _ = _ := Finset.prod_div_distrib _ _
    _ = 2 := by
      have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
        exact_mod_cast hbalance
      have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
      rw [hnum, hden]
      have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp

end UnitaryPerfect1052

namespace Sieve1052

private theorem round_up (v d : ℕ) (hd : 0 < d) :
    ((v : ℚ) / 1000000000) * (1 + (d : ℚ)⁻¹) ≤
    ((v + v / d + 1 : ℕ) : ℚ) / 1000000000 := by
  have h := Nat.div_add_mod v d
  have hm := Nat.mod_lt v hd
  have hn : v ≤ (v / d + 1) * d := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (v / d) d]
    omega
  have hq : (v : ℚ) ≤ ((v / d : ℕ) + 1 : ℚ) * d := by exact_mod_cast hn
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  push_cast
  field_simp
  linarith

private theorem factor_antitone (p u v : ℕ) (hp : 1 ≤ p) (huv : u ≤ v) :
    1 + ((p : ℚ) ^ v)⁻¹ ≤ 1 + ((p : ℚ) ^ u)⁻¹ := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  exact add_le_add_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp' huv)) 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem upper_remainder (t : Finset ℕ) (e : ℕ → ℕ)
    (ht : ∀ p ∈ t, p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧ 2 ≤ e p ∧
      ((5 ∣ p ^ 2 + 1 ∨ 13 ∣ p ^ 2 + 1) → 3 ≤ e p)) :
    (∏ p ∈ t, (1 + ((p : ℚ) ^ e p)⁻¹)) < 4096 / 4033 := by
  classical
  let floorExp := fun p : ℕ => if 5 ∣ p ^ 2 + 1 ∨ 13 ∣ p ^ 2 + 1 then 3 else 2
  let eligible := fun p : ℕ => 11 ≤ p ∧ p ≠ 13 ∧
    (¬ 2 ∣ p) ∧ (¬ 3 ∣ p) ∧ (¬ 5 ∣ p) ∧ (¬ 7 ∣ p) ∧ (p = 11 ∨ (¬ 11 ∣ p)) ∧ (¬ 13 ∣ p)
  let sievedFactor := fun p : ℕ =>
    if eligible p then 1 + ((p : ℚ) ^ floorExp p)⁻¹ else 1
  let numerator : ℕ → ℕ := Nat.rec 1000000000 (fun p v =>
    if eligible p then v + v / p ^ floorExp p + 1 else v)
  have head_le (k : ℕ) :
      (∏ p ∈ Finset.range k, sievedFactor p) ≤ (Nat.cast (numerator k) : ℚ) / 1000000000 := by
    induction k with
    | zero => norm_num [numerator]
    | succ k ih =>
      rw [Finset.prod_range_succ]
      by_cases hk : eligible k
      · have hk0 : 0 < k := by have _ := hk.1; omega
        have he : numerator (k+1) = numerator k + numerator k / k ^ floorExp k + 1 := by
          change (if eligible k then _ else _) = _
          rw [if_pos hk]
        rw [he, show sievedFactor k = 1 + ((k : ℚ) ^ floorExp k)⁻¹ by simp [sievedFactor,hk]]
        exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans
          (by simpa only [Nat.cast_pow] using round_up (numerator k) (k ^ floorExp k) (pow_pos hk0 _))
      · have he : numerator (k+1) = numerator k := by
          change (if eligible k then _ else _) = _
          rw [if_neg hk]
        simpa [he, sievedFactor, hk] using ih
  have hvalue : numerator 801 = 1014934467 := by
    dsimp only [numerator, eligible, floorExp]
    decide +kernel
  let lo := t.filter (fun p => p < 801)
  let hi := t.filter (fun p => ¬p < 801)
  have h1 (p : ℕ) : 1 ≤ sievedFactor p := by
    unfold sievedFactor
    split_ifs
    · exact le_add_of_nonneg_right (by positivity)
    · rfl
  have hlo : (∏ p ∈ lo, (1 + ((p : ℚ) ^ e p)⁻¹)) ≤ (Nat.cast (numerator 801) : ℚ) / 1000000000 := calc
    _ ≤ ∏ p ∈ lo, sievedFactor p := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro p hp
      obtain ⟨hpr, h11, h13, h2, h3⟩ := ht p (Finset.mem_filter.mp hp).1
      have nd (q : ℕ) (hq : 1 < q) (hne : q ≠ p) : (¬ q ∣ p) := fun hd =>
        hne ((hpr.eq_one_or_self_of_dvd q hd).resolve_left (by omega))
      have hh : eligible p := ⟨h11,h13,nd 2 (by decide) (by omega),
        nd 3 (by decide) (by omega), nd 5 (by decide) (by omega),
        nd 7 (by decide) (by omega), by
          by_cases he : p = 11
          · exact Or.inl he
          · exact Or.inr (nd 11 (by decide) (by omega)),
        nd 13 (by decide) (by omega)⟩
      simp only [sievedFactor, if_pos hh]
      apply factor_antitone p _ _ hpr.one_le
      unfold floorExp
      split_ifs with h
      · exact h3 h
      · exact h2
    _ ≤ ∏ p ∈ Finset.range 801, sievedFactor p :=
      Finset.prod_le_prod_of_subset_of_one_le
        (fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
        (fun p _ => zero_le_one.trans (h1 p)) (fun p _ _ => h1 p)
    _ ≤ _ := head_le 801
  have hhi : (∏ p ∈ hi, (1 + ((p : ℚ) ^ e p)⁻¹)) ≤ ((2 * (801 : ℚ) - 2) / (2 * (801 : ℚ) - 3)) := calc
    _ ≤ ∏ p ∈ hi, (1 + ((p : ℚ) ^ 2)⁻¹) := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro p hp
      obtain ⟨hpr, _, _, h2, _⟩ := ht p (Finset.mem_filter.mp hp).1
      exact factor_antitone p _ _ hpr.one_le h2
    _ ≤ ((2 * (801 : ℚ) - 2) / (2 * (801 : ℚ) - 3)) := by
      apply FourSupport.tail_aux hi.card hi rfl 801 (by decide)
      intro p hp
      obtain ⟨hpt, h801⟩ := Finset.mem_filter.mp hp
      exact ⟨by omega, (ht p hpt).1.odd_of_ne_two (by omega)⟩
  calc
    _ = (∏ p ∈ lo, (1 + ((p : ℚ) ^ e p)⁻¹)) *
        (∏ p ∈ hi, (1 + ((p : ℚ) ^ e p)⁻¹)) := (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    _ ≤ ((Nat.cast (numerator 801) : ℚ) / 1000000000) * ((2 * (801 : ℚ) - 2) / (2 * (801 : ℚ) - 3)) :=
      mul_le_mul hlo hhi (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
    _ < _ := by rw [hvalue]; norm_num

theorem bound_of_sieve (s : Finset ℕ) (e : ℕ → ℕ) (a : ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2)
    (hS : s.filter (fun p => e p = 1) = ({3,5,7,13} : Finset ℕ))
    (hlow : ∀ p ∈ s, p ∉ ({3,5,7,13} : Finset ℕ) →
      2 ≤ e p ∧ ((5 ∣ p ^ 2 + 1 ∨ 13 ∣ p ^ 2 + 1) → 3 ≤ e p))
    (hbal : (1 + ((2 : ℚ) ^ a)⁻¹) * (∏ p ∈ s, (1 + ((p : ℚ) ^ e p)⁻¹)) = 2) :
    a < 18 := by
  classical
  let core : Finset ℕ := {3,5,7,13}
  let t := s.filter (fun p => ¬e p = 1)
  have hs1 {p : ℕ} (hp : p ∈ core) : e p = 1 := by
    change p ∈ ({3,5,7,13} : Finset ℕ) at hp
    rw [← hS] at hp
    exact (Finset.mem_filter.mp hp).2
  have hcore : (∏ p ∈ s.filter (fun q => e q = 1), (1 + ((p : ℚ) ^ e p)⁻¹)) = 128 / 65 := by
    rw [hS]
    change (∏ p ∈ core, (1 + ((p : ℚ) ^ e p)⁻¹)) = _
    calc
      _ = ∏ p ∈ core, (1 + (p : ℚ)⁻¹) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [hs1 hp, pow_one]
      _ = _ := by norm_num [core, Finset.prod_insert]
  have hrem : (∏ p ∈ t, (1 + ((p : ℚ) ^ e p)⁻¹)) < 4096 / 4033 := by
    apply upper_remainder
    intro p hp
    obtain ⟨hps, he⟩ := Finset.mem_filter.mp hp
    have hh : p ∉ core := fun hx => he (hs1 hx)
    have hpr := (hs p hps).1
    obtain ⟨he2,he3⟩ := hlow p hps hh
    have h11 : 11 ≤ p := by
      have hne := (hs p hps).2
      by_contra! hlt
      interval_cases p <;> norm_num [core] at *
    exact ⟨hpr,h11,fun hx => hh (by simp [core,hx]),he2,he3⟩
  have hsplit := Finset.prod_filter_mul_prod_filter_not s (fun p => e p = 1)
    (fun p => 1 + ((p : ℚ) ^ e p)⁻¹)
  rw [hcore] at hsplit
  by_contra! h18
  have hpow : (2 : ℚ) ^ 18 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) h18
  have hle := add_le_add_right (inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 18) hpow) 1
  have hupper := mul_lt_mul_of_pos_left hrem (by norm_num : (0 : ℚ) < 128 / 65)
  change (128 / 65 : ℚ) * (∏ p ∈ s.filter (fun p => ¬e p = 1), _) < _ at hupper
  rw [hsplit] at hupper
  have hn : 0 ≤ ∏ p ∈ s, (1 + ((p : ℚ) ^ e p)⁻¹) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  have hlt := (mul_le_mul_of_nonneg_right hle hn).trans_lt
    (mul_lt_mul_of_pos_left hupper (by norm_num))
  rw [hbal] at hlt
  norm_num at hlt

end Sieve1052

/-- Bound the binary exponent when at least five odd primes divide the number exactly once. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    5 ≤ ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)).card →
    n.factorization 2 ≤ B

/-- The remaining four-prime case has prescribed support and a restricted binary exponent. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)) = {3, 5, 7, 13} →
    Even (n.factorization 2) → n.factorization 2 % 12 ≠ 6 → n.factorization 2 ≤ B

/-- Above exponent ten, at most four first-power odd primes force one support
and exclude the congruence class six modulo twelve. -/
theorem four_prime_restriction {n : ℕ} (hn : 0 < n)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (ha : 11 ≤ n.factorization 2)
    (hcard : ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)).card ≤ 4) :
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)) = {3, 5, 7, 13} ∧
      Even (n.factorization 2) ∧ n.factorization 2 % 12 ≠ 6 := by
  let s := n.primeFactors.erase 2
  let T := s.filter (fun p => n.factorization p = 1)
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ p ≠ 2 ∧ 0 < n.factorization p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hmem
    exact ⟨hprime, hne, hprime.factorization_pos_of_dvd hn.ne' hdvd⟩
  have hrat := UnitaryPerfect1052.normalized_odd_balance hn (by omega) hbalance
  have hsupport := FourSupport.first_power_support s n.factorization (n.factorization 2) hs hcard
    ha hrat
  change T = {3, 5, 7, 11} ∨ T = {3, 5, 7, 13} at hsupport
  have hfirst (p : ℕ) (hp : p ∈ T) : n.factorization p = 1 := (Finset.mem_filter.mp hp).2
  have h3 : n.factorization 3 = 1 := hfirst 3 (by rcases hsupport with h|h <;> rw [h] <;> decide)
  have h5 : n.factorization 5 = 1 := hfirst 5 (by rcases hsupport with h|h <;> rw [h] <;> decide)
  obtain ⟨heven, h11⟩ := Partial1052.parity_of_two_and_exclusion_of_eleven n hn hbalance h3 h5
  rcases hsupport with hexcluded | hcore
  · exact (h11 (hfirst 11 (by rw [hexcluded]; decide))).elim
  have hres : n.factorization 2 % 12 ≠ 6 := by
    intro h6
    have hfloor := fun p hp hps => Partial1052.seed_exponent_lower_bound (p := p)
      hn hbalance hcore h6 hp hps
    have hlt := Sieve1052.bound_of_sieve s n.factorization (n.factorization 2)
      (fun p hp => ⟨(hs p hp).1, (hs p hp).2.1⟩) hcore hfloor hrat
    omega
  exact ⟨hcore, heven, hres⟩

/-- Six is the only exponent congruent to six modulo twelve with at most four
odd primes of exponent one. -/
theorem six_mod_twelve {n : ℕ} (hn : 0 < n)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hcard : ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)).card ≤ 4)
    (h6 : n.factorization 2 % 12 = 6) : n.factorization 2 = 6 := by
  by_contra hne
  have ha : 11 ≤ n.factorization 2 := by omega
  exact (four_prime_restriction hn hbalance ha hcard).2.2 h6

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3.H4 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max 10 (max B C), ?_⟩
  intro n hn hbalance
  dsimp only
  intro _ _ _ _
  by_cases hsmall : n.factorization 2 ≤ 10
  · exact hsmall.trans (le_max_left ..)
  by_cases hmany : 5 ≤ ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)).card
  · exact (hB n hn hbalance hmany).trans ((le_max_left B C).trans (le_max_right ..))
  obtain ⟨hcore, heven, hres⟩ := four_prime_restriction hn hbalance (by omega) (by omega)
  exact (hC n hn hbalance hcore heven hres).trans ((le_max_right B C).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2
