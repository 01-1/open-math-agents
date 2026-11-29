import OMAReductions.R_OeisA135508_conjecture_R1

/-!
# Divisors at composite indices in McEachen's recurrence

harshshah1618's reduction R1 supplies the recurrence multiplier and prime-input
criterion. MattGaiser's R2 uses persistence of divisibility. MacChan1203
observed the square multiplier in note 145944. diregoblin gave the full
prime-square case and a restriction on composite indices for close semiprimes
in note 113360. Here any earlier d supported on the prime factors of p−2
can be used. The two open hypotheses concern predecessors without such an index.
-/

namespace OMA.R_OeisA135508_conjecture_R1_H2_R2

open OeisA135508 (a x)
open OMA.R_OeisA135508_conjecture_R1 (a_eq_div_gcd prime_target_iff x_dvd_succ x_succ_fact)

private theorem x_dvd_later {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : x m ∣ x n := by
  induction n, hmn using Nat.le_induction with
  | base => exact dvd_refl _
  | succ n h ih => exact ih.trans (x_dvd_succ n (by omega))

/-- A prime shared with N persists to every term from index d onward. -/
theorem common_factor_by {N d n : ℕ} (hd : 2 ≤ d) (by_index : d ≤ n)
    (support : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ N)
    (shift : 1 < Nat.gcd (d + 2) N) : ¬ Nat.Coprime (x n) N := by
  have prior : 1 ≤ d - 1 := by omega
  by_cases clear : Nat.Coprime (x (d - 1)) d
  · have step := x_succ_fact (d - 1) prior
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d), clear.gcd_eq_one, Nat.div_one,
      Nat.add_comm 2 d] at step
    have enters : d + 2 ∣ x d := by rw [step]; exact dvd_mul_left _ _
    exact Nat.not_coprime_of_dvd_of_dvd shift
      (((Nat.gcd_dvd_left _ _).trans enters).trans (x_dvd_later (by omega) by_index))
      (Nat.gcd_dvd_right _ _)
  · obtain ⟨q, hq, hx, hqd⟩ := Nat.Prime.not_coprime_iff_dvd.mp clear
    exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt
      (hx.trans (x_dvd_later prior (by omega))) (support q hq hqd)

/-- McEachen's original sequence value from an index strictly before p−2. -/
theorem value_of_index {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (before : d < p - 2)
    (support : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2)
    (shift : 1 < Nat.gcd (d + 2) (p - 2)) : a (p - 1) = p := by
  have common := common_factor_by (n := p - 3) hd (by omega) support shift
  change Nat.gcd (x (p - 3)) (p - 2) ≠ 1 at common
  have positive := Nat.gcd_pos_of_pos_right (x (p - 3)) (show 0 < p - 2 by omega)
  apply (prime_target_iff hp (by omega)).2
  rw [a_eq_div_gcd _ (by omega), show p - 3 + 1 = p - 2 by omega]
  exact ne_of_lt (Nat.div_lt_self (by omega) (by omega))

/-- A proper divisor of p−2 automatically meets the prime-support condition. -/
theorem value_of_divisor {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (before : d < p - 2)
    (divides : d ∣ p - 2) (shift : 1 < Nat.gcd (d + 2) (p - 2)) :
    a (p - 1) = p :=
  value_of_index hp hd before (fun _ _ h => h.trans divides) shift

/-- A concrete composite index is 85, with gcd(85+2,2465)=29. -/
theorem small_value : a 2466 = 2467 :=
  value_of_divisor (p := 2467) (d := 85) (by norm_num1) (by decide)
    (by decide) (by decide) (by decide)

/-- Mathlib's Lucas test with the complete prime factorization of the predecessor. -/
private theorem lucas_of_list {p : ℕ} (g : ZMod p) (factors : List ℕ)
    (product : p - 1 = factors.prod) (primes : ∀ f ∈ factors, f.Prime)
    (full : g ^ (p - 1) = 1) (parts : ∀ f ∈ factors, g ^ ((p - 1) / f) ≠ 1) : p.Prime := by
  apply lucas_primality p g full
  intro q hq divides
  rw [product] at divides
  obtain ⟨f, mem, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp divides
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (primes f mem)).mp hd
  exact parts _ mem

theorem large_prime : Nat.Prime 1715357508890911939 := by
  apply lucas_of_list (7 : ZMod 1715357508890911939)
    [2, 3, 3, 3, 3, 13, 23, 1867, 15307, 1239179] (by decide)
  · intro f mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
  · reduce_mod_char
  · intro f mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

/-- Here d = 1000199 * 1714651 and gcd(d+2,p−2) = 1000213. -/
theorem large_value : a 1715357508890911938 = 1715357508890911939 :=
  value_of_divisor (p := 1715357508890911939) (d := 1000199 * 1714651)
    large_prime (by decide) (by decide) (by decide) (by decide)

/-- Remaining semiprime predecessors when no qualifying index occurs. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p - 2).Prime →
    (∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v) →
    (¬ ∃ d : ℕ, 2 ≤ d ∧ d < p - 2 ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2) ∧
      1 < Nat.gcd (d + 2) (p - 2)) → ¬ Nat.Coprime (x (p - 3)) (p - 2)

/-- Remaining composite predecessors with more than two prime factors counted with multiplicity. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p - 2).Prime →
    (¬ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v) →
    (¬ ∃ d : ℕ, 2 ≤ d ∧ d < p - 2 ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2) ∧
      1 < Nat.gcd (d + 2) (p - 2)) → ¬ Nat.Coprime (x (p - 3)) (p - 2)

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R1.H2 := by
  intro two more p hp five residue composite
  by_cases found : ∃ d : ℕ, 2 ≤ d ∧ d < p - 2 ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2) ∧
      1 < Nat.gcd (d + 2) (p - 2)
  · obtain ⟨d, hd, before, support, shift⟩ := found
    exact common_factor_by hd (by omega) support shift
  · by_cases semi : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v
    · exact two p hp five residue composite semi found
    · exact more p hp five residue composite semi found

end OMA.R_OeisA135508_conjecture_R1_H2_R2
