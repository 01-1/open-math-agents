import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2

/-!
Let a be the exponent of 2 in the unitary perfect number. Among 17, 31, 73,
and 109 at most one divides a. Each divisor would force a distinct repeated
odd prime. Two such primes, together with 65537, violate the admissibility
product. The proof also bounds the total number of repeated odd primes in
each surviving divisibility class. If 31 divides a then 251969 is forced as
well. If 109 divides a, 175418497 and at least one of 627841 and 313921
are forced. All four divisibility classes are incompatible with the six
Fermat successors in the sibling reduction ending in H3.R1.H1.R1.

The two residual questions ask for a uniform bound on a in the zero-divisor
and single-divisor cases. The removal of the auxiliary parameter r follows
the observation of @Value-DD in note 233173.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 hiding H1 H2 main

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 →
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
    padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    (∀ u ∈ S, u ≤ 5953 → ∀ v ∈ S, v ≤ 7447 → u = v) →
    (({17,31,73,109} : Finset ℕ).filter (fun d => d ∣ padicValNat 2 n)).card = 0 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 →
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
    padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    (∀ u ∈ S, u ≤ 5953 → ∀ v ∈ S, v ≤ 7447 → u = v) →
    (({17,31,73,109} : Finset ℕ).filter (fun d => d ∣ padicValNat 2 n)).card = 1 →
    (17 ∣ padicValNat 2 n → 5441 ∈ S ∧ S.card ≤ 6) →
    (31 ∣ padicValNat 2 n → 5953 ∈ S ∧ 251969 ∈ S ∧ S.card ≤ 7) →
    (73 ∣ padicValNat 2 n → 4673 ∈ S ∧ S.card ≤ 5) →
    (109 ∣ padicValNat 2 n → 6977 ∈ S ∧ 175418497 ∈ S ∧ (627841 ∈ S ∨ 313921 ∈ S) ∧ S.card ≤ 9) →
    (¬ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S) →
    padicValNat 2 n ≤ A

theorem gap {S : Finset ℕ} {u v : ℕ}
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (product : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (hu : u ∈ S) (hv : v ∈ S) (hF : 65537 ∈ S)
    (huv : u ≠ v) (uSmall : u ≤ 5953) (vSmall : v ≤ 7447) : False := by
  let f (z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)
  have uF : u ≠ 65537 := by omega
  have vF : v ≠ 65537 := by omega
  have subset : ({u, v, 65537} : Finset ℕ) ⊆ S := by
    simp [Finset.insert_subset_iff, hu, hv, hF]
  have card := Finset.card_le_card subset
  simp [huv, uF, vF] at card
  have cardQ : (3 : ℚ) ≤ S.card := by exact_mod_cast card
  have denom (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast size z hz
    linarith
  have one (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    apply (one_le_div (denom z hz)).mpr
    linarith
  have lower (z b : ℕ) (hz : z ∈ S) (hb : 5 < b) (hzb : z ≤ b) :
      1 + 6 / ((b : ℚ) - 5) ≤ f z := by
    have hzbQ : (z : ℚ) ≤ b := by exact_mod_cast hzb
    have hd := denom z hz
    calc
      1 + 6 / ((b : ℚ) - 5) ≤ 1 + 6 / ((z : ℚ) - 2 - S.card) := by
        have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 6) hd
          (show (z : ℚ) - 2 - S.card ≤ b - 5 by linarith)
        linarith
      _ ≤ 1 + (3 + (S.card : ℚ)) / ((z : ℚ) - 2 - S.card) := by
        gcongr
        linarith
      _ = f z := by dsimp [f]; field_simp; ring
  have subprod : ∏ z ∈ ({u,v,65537} : Finset ℕ), f z ≤ ∏ z ∈ S, f z :=
    Finset.prod_le_prod_of_subset_of_one_le subset
      (fun z hz => (zero_le_one.trans (one z (subset hz))))
      (fun z hz _ => one z hz)
  simp [huv, uF, vF] at subprod
  have h1 := lower u 5953 hu (by decide) uSmall
  have h2 := lower v 7447 hv (by decide) vSmall
  have h3 := lower 65537 65537 hF (by decide) (by rfl)
  have bound : (1 + 6 / (5953 - 5 : ℚ)) *
      ((1 + 6 / (7447 - 5 : ℚ)) * (1 + 6 / (65537 - 5 : ℚ))) ≤
      f u * (f v * f 65537) := by
    gcongr
    · simpa only [Nat.cast_ofNat] using h1
    · simpa only [Nat.cast_ofNat] using h2
    · simpa only [Nat.cast_ofNat] using h3
  have imposs := (bound.trans subprod).trans product
  norm_num at imposs

theorem lift_factor {a d p : ℕ} (ha : a % 32 = 16) (hc : d.Coprime 16)
    (hd : d ∣ a) (hp : p ∣ 2 ^ (16 * d) + 1) : p ∣ 2 ^ a + 1 := by
  let m := a / 32
  have he : a = 16 * (2 * m + 1) := by dsimp [m]; omega
  rw [he] at hd
  obtain ⟨k, hk⟩ := hc.dvd_of_dvd_mul_left hd
  have hodd : Odd (d * k) := hk ▸ (show Odd (2 * m + 1) from ⟨m, by omega⟩)
  have h := Odd.nat_add_dvd_pow_add_pow (2 ^ (16 * d)) 1 (Nat.odd_mul.mp hodd).2
  rw [one_pow, ← pow_mul] at h
  rw [he, hk, ← Nat.mul_assoc]
  exact hp.trans h

set_option maxRecDepth 8000 in
theorem forced {a : ℕ} {S : Finset ℕ} (ha : a % 32 = 16)
    (force : ∀ (p q : ℕ), p.Prime → p ≠ 2 → p ∣ 2 ^ a + 1 → q.Prime → q ≠ 2 →
        q < 1899 → q ∉ ([2,3,5,7,19,31,223,991,1783] : List ℕ) → q ∣ p + 1 → p ∈ S) :
    (17 ∣ a → 5441 ∈ S) ∧ (31 ∣ a → 5953 ∈ S) ∧
    (73 ∣ a → 4673 ∈ S) ∧ (109 ∣ a → 6977 ∈ S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hd
    exact force 5441 907 (by norm_num) (by decide)
      (lift_factor ha (by decide) hd (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    exact force 5953 13 (by norm_num) (by decide)
      (lift_factor ha (by decide) hd (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    exact force 4673 41 (by norm_num) (by decide)
      (lift_factor ha (by decide) hd (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    exact force 6977 1163 (by norm_num) (by decide)
      (lift_factor ha (by decide) hd (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem card_test {S : Finset ℕ} {p k : ℕ}
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (product : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (hp : p ∈ S) (hF : 65537 ∈ S) (hne : p ≠ 65537)
    (test : 2101 / 2097 < (((p : ℚ) + 1) / (p - 2 - (k : ℚ))) *
      (65538 / (65537 - 2 - (k : ℚ)))) : S.card < k := by
  by_contra! hk
  let f (z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)
  have hkQ : (k : ℚ) ≤ S.card := by exact_mod_cast hk
  have denom (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast size z hz
    linarith
  have one (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    apply (one_le_div (denom z hz)).mpr
    linarith
  have low (z : ℕ) (hz : z ∈ S) : ((z : ℚ) + 1) / (z - 2 - (k : ℚ)) ≤ f z :=
    div_le_div_of_nonneg_left (by positivity) (denom z hz) (by linarith)
  have subset : ({p, 65537} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff, hp, hF]
  have mul := Finset.prod_le_prod_of_subset_of_one_le (f := f) subset
    (fun z hz => zero_le_one.trans (one z (subset hz))) (fun z hz _ => one z hz)
  simp [hne] at mul
  have lp := low p hp
  have lf := low 65537 hF
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at lf
  have dk : 0 < (65537 : ℚ) - 2 - k := by
    have h := denom 65537 hF
    norm_num only [Nat.cast_ofNat] at h
    linarith
  have bound := mul_le_mul lp lf
    (by apply div_nonneg <;> linarith) (zero_le_one.trans (one p hp))
  exact test.not_ge (by convert (bound.trans mul).trans product using 1 <;> norm_num)

theorem exclusive {a : ℕ} {S : Finset ℕ}
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (product : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (hF : 65537 ∈ S)
    (h17 : 17 ∣ a → 5441 ∈ S) (h31 : 31 ∣ a → 5953 ∈ S)
    (h73 : 73 ∣ a → 4673 ∈ S) (h109 : 109 ∣ a → 6977 ∈ S) :
    (({17,31,73,109} : Finset ℕ).filter (fun d => d ∣ a)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi hj
  obtain ⟨hi, di⟩ := hi
  obtain ⟨hj, dj⟩ := hj
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;> try rfl
  all_goals exfalso
  all_goals first
    | exact gap size product (h17 di) (h31 dj) hF (by decide) (by decide) (by decide)
    | exact gap size product (h17 dj) (h31 di) hF (by decide) (by decide) (by decide)
    | exact gap size product (h17 di) (h73 dj) hF (by decide) (by decide) (by decide)
    | exact gap size product (h17 dj) (h73 di) hF (by decide) (by decide) (by decide)
    | exact gap size product (h17 di) (h109 dj) hF (by decide) (by decide) (by decide)
    | exact gap size product (h17 dj) (h109 di) hF (by decide) (by decide) (by decide)
    | exact gap size product (h31 di) (h73 dj) hF (by decide) (by decide) (by decide)
    | exact gap size product (h31 dj) (h73 di) hF (by decide) (by decide) (by decide)
    | exact gap size product (h31 di) (h109 dj) hF (by decide) (by decide) (by decide)
    | exact gap size product (h31 dj) (h109 di) hF (by decide) (by decide) (by decide)
    | exact gap size product (h73 di) (h109 dj) hF (by decide) (by decide) (by decide)
    | exact gap size product (h73 dj) (h109 di) hF (by decide) (by decide) (by decide)

set_option maxRecDepth 8000 in
theorem second_of_31 {a : ℕ} {S : Finset ℕ} (ha : a % 32 = 16)
    (force : ∀ (p q : ℕ), p.Prime → p ≠ 2 → p ∣ 2 ^ a + 1 → q.Prime → q ≠ 2 →
        q < 1899 → q ∉ ([2,3,5,7,19,31,223,991,1783] : List ℕ) → q ∣ p + 1 → p ∈ S)
    (hd : 31 ∣ a) : 251969 ∈ S :=
  force 251969 37 (by norm_num) (by decide) (lift_factor ha (by decide) hd (by decide))
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem factors109 {a : ℕ} (ha : a % 32 = 16) (hd : 109 ∣ a) :
    Nat.Prime 175418497 ∧ Nat.Prime 627841 ∧ Nat.Prime 313921 ∧
    175418497 ∣ 2^a+1 ∧ 627841 ∣ 2^a+1 := by
  exact ⟨by norm_num, by norm_num, by norm_num,
    lift_factor ha (by decide) hd (by decide), lift_factor ha (by decide) hd (by decide)⟩

theorem subset_card_test {S T : Finset ℕ} {k : ℕ}
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (product : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (sub : T ⊆ S) (test : 2101 / 2097 < ∏ z ∈ T, (((z : ℚ) + 1) / ((z : ℚ) - 2 - k))) :
    S.card < k := by
  by_contra! hk
  let f (a z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - a)
  have hkQ : (k : ℚ) ≤ S.card := by exact_mod_cast hk
  have den (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast size z hz
    linarith
  have one (z : ℕ) (hz : z ∈ S) : 1 ≤ f S.card z := by
    apply (one_le_div (den z hz)).mpr
    linarith
  have hlow : ∏ z ∈ T, f k z ≤ ∏ z ∈ T, f S.card z := by
    apply Finset.prod_le_prod
    · intro z hz
      have h := den z (sub hz)
      apply div_nonneg (by positivity) (by linarith)
    · intro z hz
      exact div_le_div_of_nonneg_left (by positivity) (den z (sub hz)) (by linarith)
  have hsub := Finset.prod_le_prod_of_subset_of_one_le (f := f S.card) sub
    (fun z hz => zero_le_one.trans (one z (sub hz))) (fun z hz _ => one z hz)
  exact test.not_ge ((hlow.trans hsub).trans product)

theorem fermat_six {a : ℕ} {S : Finset ℕ}
    (c17 : 17 ∣ a → 5441 ∈ S ∧ S.card ≤ 6)
    (c31 : 31 ∣ a → 5953 ∈ S ∧ 251969 ∈ S ∧ S.card ≤ 7)
    (c73 : 73 ∣ a → 4673 ∈ S ∧ S.card ≤ 5)
    (c109 : 109 ∣ a → 6977 ∈ S ∧ 175418497 ∈ S ∧ (627841 ∈ S ∨ 313921 ∈ S))
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (product : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (hd : 17 ∣ a ∨ 31 ∣ a ∨ 73 ∣ a ∨ 109 ∣ a) :
    ¬ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S := by
  intro subset
  let T : Finset ℕ := {65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}
  change T ⊆ S at subset
  have cardT : T.card = 6 := by decide
  have seven {p : ℕ} (hp : p ∈ S) (outside : p ∉ T) : 7 ≤ S.card := by
    have h := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hp,subset⟩)
    rwa [Finset.card_insert_of_notMem outside, cardT] at h
  rcases hd with h | h | h | h
  · obtain ⟨mem, small⟩ := c17 h
    have := seven mem (by decide)
    omega
  · obtain ⟨mem, mem', small⟩ := c31 h
    have sub : insert 5953 (insert 251969 T) ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨mem, Finset.insert_subset_iff.mpr ⟨mem',subset⟩⟩
    have hcard := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (show 5953 ∉ insert 251969 T by decide),
      Finset.card_insert_of_notMem (show 251969 ∉ T by decide), cardT] at hcard
    omega
  · obtain ⟨mem, small⟩ := c73 h
    have := seven mem (by decide)
    omega
  · obtain ⟨m1,m2,either⟩ := c109 h
    have sub3 : ({6977,65537,4365089} : Finset ℕ) ⊆ S := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨m1, subset (by decide), subset (by decide)⟩
    have cap := subset_card_test (k := 9) size product sub3 (by norm_num [Finset.prod_insert])
    obtain ⟨p, mp, fresh⟩ : ∃ p ∈ S, p ∉ insert 6977 (insert 175418497 T) := by
      rcases either with h | h
      · exact ⟨627841,h,by decide⟩
      · exact ⟨313921,h,by decide⟩
    have more : insert p (insert 6977 (insert 175418497 T)) ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨mp,Finset.insert_subset_iff.mpr
        ⟨m1,Finset.insert_subset_iff.mpr ⟨m2,subset⟩⟩⟩
    have nine := Finset.card_le_card more
    rw [Finset.card_insert_of_notMem fresh,
      Finset.card_insert_of_notMem (show 6977 ∉ insert 175418497 T by decide),
      Finset.card_insert_of_notMem (show 175418497 ∉ T by decide), cardT] at nine
    omega

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ r hr
  refine ⟨max A B, ?_⟩
  intro n hn hsq S hS adm prod h4 h3 h5 h7 h19 universal h16 h64 h31 small
    h223 h991 h1783 h48 thick card hrS hrSeed hrResidue h16384 floor ha fermat
  have size (z : ℕ) (hz : z ∈ S) := (adm z hz).2
  have hF : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num, by decide, fermat⟩
  have separation (u : ℕ) (hu : u ∈ S) (ule : u ≤ 5953)
      (v : ℕ) (hv : v ∈ S) (vle : v ≤ 7447) : u = v := by
    by_contra h
    exact gap size prod hu hv hF h ule vle
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1 ≤ 48) h48)
  have admissible : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, adm z hz⟩
  have kernelMin := adm_ge_2100 admissible prod
  obtain ⟨K, K', P, hP, hK, _, _, balance, hmem⟩ := setup7 hn hS h2
  obtain ⟨parent, seed, _, _, _, _, _, _⟩ := facts hP hK balance
  have force (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
      (hpd : p ∣ 2 ^ padicValNat 2 n + 1) (hq : q.Prime) (hq2 : q ≠ 2) (hqsmall : q < 1899)
      (excluded : q ∉ ([2,3,5,7,19,31,223,991,1783] : List ℕ)) (hqp : q ∣ p + 1) : p ∈ S := by
    by_contra outside
    have simple := seed p hp hp2 outside hpd
    have qSimple := parent q hq hq2 (big_notMem kernelMin (lt_trans hqsmall (by decide))) p simple hqp
    have listed := small q hq ((hmem q).mp qSimple).2.2.1 hqsmall
    apply excluded
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using listed
  obtain ⟨h17,h31a,h73,h109⟩ := forced ha force
  let D := ({17,31,73,109} : Finset ℕ).filter (fun d => d ∣ padicValNat 2 n)
  have atMost : D.card ≤ 1 := exclusive size prod hF h17 h31a h73 h109
  by_cases empty : D.card = 0
  · exact (hA n hn hsq S hS adm prod h4 h3 h5 h7 h19 universal h16 h64 h31 small
      h223 h991 h1783 h48 thick card floor ha fermat separation empty).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right A B)
    have countOne : D.card = 1 := Nat.le_antisymm atMost (Nat.pos_of_ne_zero empty)
    have c17 (hd : 17 ∣ padicValNat 2 n) : 5441 ∈ S ∧ S.card ≤ 6 := by
      have h := h17 hd
      have hlt := card_test (k := 7) size prod h hF (by decide) (by norm_num)
      exact ⟨h, Nat.le_of_lt_succ hlt⟩
    have c31 (hd : 31 ∣ padicValNat 2 n) : 5953 ∈ S ∧ 251969 ∈ S ∧ S.card ≤ 7 := by
      have h := h31a hd
      have hlt := card_test (k := 8) size prod h hF (by decide) (by norm_num)
      exact ⟨h, second_of_31 ha force hd, Nat.le_of_lt_succ hlt⟩
    have c73 (hd : 73 ∣ padicValNat 2 n) : 4673 ∈ S ∧ S.card ≤ 5 := by
      have h := h73 hd
      have hlt := card_test (k := 6) size prod h hF (by decide) (by norm_num)
      exact ⟨h, Nat.le_of_lt_succ hlt⟩
    have c109 (hd : 109 ∣ padicValNat 2 n) :
        6977 ∈ S ∧ 175418497 ∈ S ∧ (627841 ∈ S ∨ 313921 ∈ S) ∧ S.card ≤ 9 := by
      have h := h109 hd
      have hlt := card_test (k := 10) size prod h hF (by decide) (by norm_num)
      obtain ⟨p175,p627,p313,seed175,seed627⟩ := factors109 ha hd
      have m175 := force 175418497 1291 p175 (by decide) seed175 (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
      refine ⟨h,m175,?_,Nat.le_of_lt_succ hlt⟩
      by_cases m627 : 627841 ∈ S
      · exact Or.inl m627
      · right
        by_contra m313
        have s627 := seed 627841 p627 (by decide) m627 seed627
        have s313 := parent 313921 p313 (by decide) m313 627841 s627 (by decide)
        have s17 := parent 17 (by norm_num) (by decide) (big_notMem kernelMin (by decide))
          313921 s313 (by decide)
        have bad := small 17 (by norm_num) ((hmem 17).mp s17).2.2.1 (by decide)
        norm_num at bad
    have someDiv : 17 ∣ padicValNat 2 n ∨ 31 ∣ padicValNat 2 n ∨
        73 ∣ padicValNat 2 n ∨ 109 ∣ padicValNat 2 n := by
      obtain ⟨d,hd⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
      dsimp only [D] at hd
      obtain ⟨inside,divides⟩ := Finset.mem_filter.mp hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at inside
      rcases inside with rfl | rfl | rfl | rfl
      · exact Or.inl divides
      · exact Or.inr (Or.inl divides)
      · exact Or.inr (Or.inr (Or.inl divides))
      · exact Or.inr (Or.inr (Or.inr divides))
    have cross := fermat_six c17 c31 c73
      (fun hd => ⟨(c109 hd).1,(c109 hd).2.1,(c109 hd).2.2.1⟩) size prod someDiv
    exact hB n hn hsq S hS adm prod h4 h3 h5 h7 h19 universal h16 h64 h31 small
      h223 h991 h1783 h48 thick card floor ha fermat separation countOne
      c17 c31 c73 c109 cross

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R2
