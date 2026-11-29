import OMAStatements.S_oeis_a382868
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a382868_Proof

open Finset
open OMA.S_oeis_a382868

private lemma exists_allowed (y x : ℕ) (hx : 1 < x) : ∃ p, allowed y x p := by
  classical
  by_cases h : ∃ q, newPrime y x q
  · refine ⟨Nat.find h, ?_, ?_, ?_⟩
    · exact (Nat.find_spec h).1
    · exact (Nat.find_spec h).2.1
    · intro q hq
      exact ⟨Nat.find_spec h, Nat.find_min' h hq⟩
  · refine ⟨x.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd x, ?_⟩
    intro q hq
    exact absurd ⟨q, hq⟩ h

private lemma exists_candidate (s : Finset ℕ) (y x : ℕ) (hx : 1 < x) :
    ∃ m, candidate s y x m := by
  obtain ⟨p, hp⟩ := exists_allowed y x hx
  have hp2 : 2 ≤ p := hp.1.two_le
  refine ⟨(s.sup id + 2) * p, ?_, ?_, p, hp, dvd_mul_left p _⟩
  · nlinarith
  · intro hmem
    have hle : (s.sup id + 2) * p ≤ s.sup id := Finset.le_sup (f := id) hmem
    nlinarith

private lemma pick_spec (s : Finset ℕ) (y x : ℕ) (hx : 1 < x) :
    candidate s y x (pick s y x) := by
  classical
  unfold pick
  rw [dif_pos (exists_candidate s y x hx)]
  exact Nat.find_spec (exists_candidate s y x hx)

private lemma pick_le (s : Finset ℕ) (y x m : ℕ) (hm : candidate s y x m) :
    pick s y x ≤ m := by
  classical
  unfold pick
  have hex : ∃ m', candidate s y x m' := ⟨m, hm⟩
  rw [dif_pos hex]
  exact Nat.find_min' hex hm

private lemma state_inv (n : ℕ) :
    1 < (state n).2.2 ∧
    (state n).2.1 = a n ∧
    (state n).2.2 = a (n + 1) ∧
    ∀ u, u ∈ (state n).1 ↔ ∃ i ≤ n + 1, a i = u := by
  induction n with
  | zero =>
    refine ⟨by decide, rfl, rfl, ?_⟩
    intro u
    simp only [state, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i
      · left; rfl
      · right; rfl
  | succ n ih =>
    obtain ⟨hgt, hy, hx, hmem⟩ := ih
    have hcand : candidate (state n).1 (state n).2.1 (state n).2.2
        (pick (state n).1 (state n).2.1 (state n).2.2) :=
      pick_spec _ _ _ hgt
    refine ⟨hcand.1, hx, rfl, ?_⟩
    intro u
    change u ∈ insert (a (n + 2)) (state n).1 ↔ ∃ i ≤ n + 2, a i = u
    rw [mem_insert, hmem]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n + 2, le_rfl, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · right; exact ⟨i, by omega, rfl⟩
      · left; rfl

private lemma a_gt_one (n : ℕ) : 1 < a (n + 1) := by
  have h := state_inv n
  rw [← h.2.2.1]
  exact h.1

private lemma a_pos (i : ℕ) : 0 < a i := by
  cases i with
  | zero => decide
  | succ n => have := a_gt_one n; omega

private lemma a_add_two_candidate (n : ℕ) :
    candidate (state n).1 (a n) (a (n + 1)) (a (n + 2)) := by
  have h := state_inv n
  rw [← h.2.1, ← h.2.2.1]
  exact pick_spec _ _ _ h.1

private lemma a_add_two_le (n m : ℕ)
    (hm : candidate (state n).1 (a n) (a (n + 1)) m) : a (n + 2) ≤ m := by
  have h := state_inv n
  rw [← h.2.1, ← h.2.2.1] at hm
  exact pick_le _ _ _ _ hm

private lemma a_ne_of_lt {i j : ℕ} (hlt : i < j) : a i ≠ a j := by
  intro hij
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      have hi : i = 0 := by omega
      subst hi
      simp [a, state] at hij
    | succ n =>
      have hmem : a i ∈ (state n).1 := (state_inv n).2.2.2 (a i) |>.2 ⟨i, by omega, rfl⟩
      rw [hij] at hmem
      exact (a_add_two_candidate n).2.1 hmem

private lemma a_injective : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (a_ne_of_lt hlt)
  · rfl
  · exact absurd hij.symm (a_ne_of_lt hgt)

private lemma first_div_spec (q : ℕ) (hq : q.Prime) (hq2 : 2 < q) (h : ∃ i, q ∣ a i) :
    let i := Nat.find h
    2 ≤ i ∧
    (∃ r, allowed (a (i - 2)) (a (i - 1)) r ∧ r ≠ q ∧ a i = r * q) ∧
    a (i + 1) = q ∧
    (3 < q → allowed (a (i + 1)) (a (i + 2)) 2 ∨ allowed (a (i + 1)) (a (i + 2)) 3) := by
  classical
  set i := Nat.find h with hi_def
  have hqi : q ∣ a i := Nat.find_spec h
  have hmin : ∀ k < i, ¬ q ∣ a k := fun k hk => Nat.find_min h hk
  have hi2 : 2 ≤ i := by
    by_contra hlt
    push Not at hlt
    interval_cases i
    · have : q ∣ 1 := hqi
      have := Nat.le_of_dvd (by decide) this
      omega
    · have : q ∣ 2 := hqi
      have := Nat.le_of_dvd (by decide) this
      omega
  set m := i - 2 with hm_def
  have hi_eq : i = m + 2 := by omega
  have hi1_eq : i - 1 = m + 1 := by omega
  have hcand_i : candidate (state m).1 (a m) (a (m + 1)) (a i) := by
    rw [hi_eq]; exact a_add_two_candidate m
  obtain ⟨r, hr_all, hr_dvd⟩ := hcand_i.2.2
  have hr_prime : r.Prime := hr_all.1
  have hr_dvd_prev : r ∣ a (m + 1) := hr_all.2.1
  have hr_ne_q : r ≠ q := by
    intro heq
    subst heq
    exact hmin (m + 1) (by omega) hr_dvd_prev
  have hrq_dvd : r * q ∣ a i :=
    (Nat.coprime_primes hr_prime hq |>.2 hr_ne_q).mul_dvd_of_dvd_of_dvd hr_dvd hqi
  have hrq_le : r * q ≤ a i := Nat.le_of_dvd (a_pos i) hrq_dvd
  have hrq_not_mem : r * q ∉ (state m).1 := by
    intro hmem
    obtain ⟨k, hk, heq⟩ := (state_inv m).2.2.2 (r * q) |>.1 hmem
    exact hmin k (by omega) ⟨r, by rw [heq]; ring⟩
  have hrq_cand : candidate (state m).1 (a m) (a (m + 1)) (r * q) := by
    refine ⟨?_, hrq_not_mem, r, hr_all, dvd_mul_right r q⟩
    have := hr_prime.two_le
    nlinarith
  have hai_le : a i ≤ r * q := by
    rw [hi_eq]; exact a_add_two_le m (r * q) hrq_cand
  have hai_eq : a i = r * q := le_antisymm hai_le hrq_le
  -- Now prove a (i + 1) = q
  have h_all_i1 : ∀ p, allowed (a (m + 1)) (a i) p ↔ p = q := by
    have hnew_q : newPrime (a (m + 1)) (a i) q :=
      ⟨hq, hqi, hmin (m + 1) (by omega)⟩
    intro p
    constructor
    · intro hp
      have hnew_p : newPrime (a (m + 1)) (a i) p := (hp.2.2 q hnew_q).1
      rw [hai_eq] at hnew_p
      rcases hnew_p.1.dvd_mul.1 hnew_p.2.1 with hpr | hpq
      · have hpeq : p = r := (Nat.prime_dvd_prime_iff_eq hnew_p.1 hr_prime).1 hpr
        subst hpeq
        exact absurd hr_dvd_prev hnew_p.2.2
      · exact (Nat.prime_dvd_prime_iff_eq hnew_p.1 hq).1 hpq
    · intro hpq
      rw [hpq]
      refine ⟨hq, hqi, ?_⟩
      intro t ht
      rw [hai_eq] at ht
      rcases ht.1.dvd_mul.1 ht.2.1 with htr | htq
      · have hteq : t = r := (Nat.prime_dvd_prime_iff_eq ht.1 hr_prime).1 htr
        rw [hteq] at ht
        exact absurd hr_dvd_prev ht.2.2
      · have hteq : t = q := (Nat.prime_dvd_prime_iff_eq ht.1 hq).1 htq
        exact ⟨hnew_q, by omega⟩
  have hq_not_mem1 : q ∉ (state (m + 1)).1 := by
    intro hmem
    obtain ⟨k, hk, heq⟩ := (state_inv (m + 1)).2.2.2 q |>.1 hmem
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact hmin k (by omega) (by rw [heq])
    · rw [← hi_eq, hai_eq] at heq
      have := hr_prime.two_le
      nlinarith
  have hq_cand1 : candidate (state (m + 1)).1 (a (m + 1)) (a (m + 2)) q := by
    refine ⟨by omega, hq_not_mem1, q, ?_, dvd_refl q⟩
    rw [← hi_eq]
    exact (h_all_i1 q).2 rfl
  have hai1_le : a (i + 1) ≤ q := by
    rw [show i + 1 = (m + 1) + 2 by omega]
    exact a_add_two_le (m + 1) q hq_cand1
  have hai1_cand : candidate (state (m + 1)).1 (a (m + 1)) (a (m + 2)) (a (i + 1)) := by
    rw [show i + 1 = (m + 1) + 2 by omega]
    exact a_add_two_candidate (m + 1)
  obtain ⟨p1, hp1_all, hp1_dvd⟩ := hai1_cand.2.2
  rw [← hi_eq] at hp1_all
  have hp1_eq : p1 = q := (h_all_i1 p1).1 hp1_all
  rw [hp1_eq] at hp1_dvd
  have hq_le_ai1 : q ≤ a (i + 1) := Nat.le_of_dvd (a_pos (i + 1)) hp1_dvd
  have hai1_eq : a (i + 1) = q := le_antisymm hai1_le hq_le_ai1
  -- Now prove the final conjunct: if 3 < q then allowed (a (i+1)) (a (i+2)) 2 ∨ 3
  refine ⟨hi2, ⟨r, ?_, hr_ne_q, hai_eq⟩, hai1_eq, ?_⟩
  · rw [hi1_eq]; exact hr_all
  · intro hq3
    -- At step i (state i), y = a i = r * q, x = a (i + 1) = q
    have h_all_i2 : ∀ p, allowed (a i) (a (i + 1)) p ↔ p = q := by
      intro p
      rw [hai_eq, hai1_eq]
      constructor
      · intro hp
        exact (Nat.prime_dvd_prime_iff_eq hp.1 hq).1 hp.2.1
      · intro hpq
        rw [hpq]
        refine ⟨hq, dvd_refl q, ?_⟩
        intro t ht
        have hteq : t = q := (Nat.prime_dvd_prime_iff_eq ht.1 hq).1 ht.2.1
        rw [hteq] at ht
        exact absurd (dvd_mul_left q r) ht.2.2
    have htq_not_mem : ∀ t, 2 ≤ t → t ≠ r → t * q ∉ (state i).1 := by
      intro t ht2 htr hmem
      obtain ⟨k, hk, heq⟩ := (state_inv i).2.2.2 (t * q) |>.1 hmem
      rcases lt_trichotomy k i with hlt | rfl | hgt
      · exact hmin k hlt ⟨t, by rw [heq]; ring⟩
      · rw [hai_eq] at heq
        have : t = r := Nat.eq_of_mul_eq_mul_right (by omega) heq.symm
        exact htr this
      · have hk_eq : k = i + 1 := by omega
        subst hk_eq
        rw [hai1_eq] at heq
        nlinarith
    have hai2_cand : candidate (state i).1 (a i) (a (i + 1)) (a (i + 2)) :=
      a_add_two_candidate i
    obtain ⟨p2, hp2_all, hp2_dvd⟩ := hai2_cand.2.2
    have hp2_eq : p2 = q := (h_all_i2 p2).1 hp2_all
    rw [hp2_eq] at hp2_dvd
    obtain ⟨t, ht_eq⟩ := hp2_dvd
    have ht_pos : 0 < t := by
      have := a_pos (i + 2); nlinarith
    have ht_ne1 : t ≠ 1 := by
      intro h1
      subst h1
      have hmem : a (i + 2) ∈ (state i).1 :=
        (state_inv i).2.2.2 (a (i + 2)) |>.2 ⟨i + 1, le_rfl, by rw [hai1_eq, ht_eq, mul_one]⟩
      exact hai2_cand.2.1 hmem
    have ht_ge2 : 2 ≤ t := by omega
    by_cases hr2 : r = 2
    · -- Then t ≠ 2, so t ≥ 3, hence a (i + 2) = 3 * q
      have ht_ne2 : t ≠ 2 := by
        intro h2
        subst h2
        have hmem : a (i + 2) ∈ (state i).1 :=
          (state_inv i).2.2.2 (a (i + 2)) |>.2 ⟨i, by omega, by rw [hai_eq, hr2, ht_eq]; ring⟩
        exact hai2_cand.2.1 hmem
      have ht_ge3 : 3 ≤ t := by omega
      have h3q_cand : candidate (state i).1 (a i) (a (i + 1)) (3 * q) :=
        ⟨by nlinarith, htq_not_mem 3 (by omega) (by omega), q, (h_all_i2 q).2 rfl, dvd_mul_left q 3⟩
      have hai2_le : a (i + 2) ≤ 3 * q := a_add_two_le i (3 * q) h3q_cand
      have hai2_eq : a (i + 2) = 3 * q := by nlinarith
      right
      rw [hai1_eq, hai2_eq]
      have h3_ndvd_q : ¬ 3 ∣ q := by
        intro h3
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 h3
        omega
      refine ⟨Nat.prime_three, dvd_mul_right 3 q, ?_⟩
      intro u hu
      rcases hu.1.dvd_mul.1 hu.2.1 with hu3 | huq
      · have hueq : u = 3 := (Nat.prime_dvd_prime_iff_eq hu.1 Nat.prime_three).1 hu3
        exact ⟨⟨Nat.prime_three, dvd_mul_right 3 q, h3_ndvd_q⟩, by omega⟩
      · have hueq : u = q := (Nat.prime_dvd_prime_iff_eq hu.1 hq).1 huq
        rw [hueq] at hu
        exact absurd (dvd_refl q) hu.2.2
    · -- r ≠ 2, so a (i + 2) = 2 * q
      have h2q_cand : candidate (state i).1 (a i) (a (i + 1)) (2 * q) :=
        ⟨by nlinarith, htq_not_mem 2 le_rfl (Ne.symm hr2), q, (h_all_i2 q).2 rfl, dvd_mul_left q 2⟩
      have hai2_le : a (i + 2) ≤ 2 * q := a_add_two_le i (2 * q) h2q_cand
      have hai2_eq : a (i + 2) = 2 * q := by nlinarith
      left
      rw [hai1_eq, hai2_eq]
      have h2_ndvd_q : ¬ 2 ∣ q := by
        intro h2
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h2
        omega
      refine ⟨Nat.prime_two, dvd_mul_right 2 q, ?_⟩
      intro u hu
      rcases hu.1.dvd_mul.1 hu.2.1 with hu2 | huq
      · have hueq : u = 2 := (Nat.prime_dvd_prime_iff_eq hu.1 Nat.prime_two).1 hu2
        exact ⟨⟨Nat.prime_two, dvd_mul_right 2 q, h2_ndvd_q⟩, by omega⟩
      · have hueq : u = q := (Nat.prime_dvd_prime_iff_eq hu.1 hq).1 huq
        rw [hueq] at hu
        exact absurd (dvd_refl q) hu.2.2

private lemma primes_increasing :
    ∀ i j, i < j → (a i).Prime → (a j).Prime → a i < a j := by
  classical
  intro i j hij hp hq
  set p := a i
  set q := a j
  have hpq_ne : p ≠ q := fun heq => absurd (a_injective heq) (by omega)
  by_contra hnot
  have hqp : q < p := by omega
  have hp2 : 2 < p := lt_of_le_of_lt hq.two_le hqp
  have hdiv_p : ∃ k, p ∣ a k := ⟨i, dvd_refl p⟩
  have hspec_p := first_div_spec p hp hp2 hdiv_p
  set ip := Nat.find hdiv_p
  obtain ⟨hip2, ⟨r, hr_all, -, haip_eq⟩, haip1_eq, -⟩ := hspec_p
  have hi_eq : i = ip + 1 := a_injective (by rw [haip1_eq])
  -- Show r * q ∈ (state (ip - 2)).1
  have hrq_mem : r * q ∈ (state (ip - 2)).1 := by
    by_contra hnot_mem
    have hcand : candidate (state (ip - 2)).1 (a (ip - 2)) (a (ip - 2 + 1)) (r * q) := by
      refine ⟨?_, hnot_mem, r, ?_, dvd_mul_right r q⟩
      · have := hr_all.1.two_le; have := hq.two_le; nlinarith
      · rw [show ip - 2 + 1 = ip - 1 by omega]; exact hr_all
    have hle : a (ip - 2 + 2) ≤ r * q := a_add_two_le (ip - 2) (r * q) hcand
    rw [show ip - 2 + 2 = ip by omega, haip_eq] at hle
    have := hr_all.1.two_le
    nlinarith
  obtain ⟨k, hk_le, hak_eq⟩ := (state_inv (ip - 2)).2.2.2 (r * q) |>.1 hrq_mem
  have hq_dvd_k : q ∣ a k := ⟨r, by rw [hak_eq]; ring⟩
  have hk_lt : k < ip := by omega
  by_cases hq2 : q = 2
  · have hj_eq : j = 1 := a_injective (by rw [show a 1 = 2 from rfl]; exact hq2)
    omega
  · have hq_gt2 : 2 < q := by have := hq.two_le; omega
    have hdiv_q : ∃ t, q ∣ a t := ⟨j, dvd_refl q⟩
    have hspec_q := first_div_spec q hq hq_gt2 hdiv_q
    set iq := Nat.find hdiv_q
    have haiq1_eq : a (iq + 1) = q := hspec_q.2.2.1
    have hj_eq : j = iq + 1 := a_injective (by rw [haiq1_eq])
    have hiq_le : iq ≤ k := Nat.find_min' hdiv_q hq_dvd_k
    omega

private def InfOften (P : ℕ → Prop) : Prop := ∀ N, ∃ n ≥ N, P n

private lemma infOften_or {P Q : ℕ → Prop} (h : InfOften (fun n => P n ∨ Q n)) :
    InfOften P ∨ InfOften Q := by
  by_contra hnot
  unfold InfOften at hnot
  push Not at hnot
  obtain ⟨⟨N1, h1⟩, ⟨N2, h2⟩⟩ := hnot
  obtain ⟨n, hn, hP | hQ⟩ := h (max N1 N2)
  · exact h1 n (le_trans (le_max_left _ _) hn) hP
  · exact h2 n (le_trans (le_max_right _ _) hn) hQ

private lemma infOften_finset {P : ℕ → ℕ → Prop} (s : Finset ℕ)
    (h : ∀ n, ∃ p ∈ s, P p n) : ∃ p ∈ s, InfOften (P p) := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty =>
    obtain ⟨p, hp, -⟩ := h 0
    simp at hp
  | @insert x s hx ih =>
    by_cases hinf : InfOften (P x)
    · exact ⟨x, mem_insert_self x s, hinf⟩
    · unfold InfOften at hinf
      push Not at hinf
      obtain ⟨N, hN⟩ := hinf
      have h' : ∀ n, ∃ p ∈ s, P p (n + N) := by
        intro n
        obtain ⟨p, hp, hP⟩ := h (n + N)
        rcases mem_insert.1 hp with rfl | hps
        · exact absurd hP (hN (n + N) (by omega))
        · exact ⟨p, hps, hP⟩
      obtain ⟨p, hps, hp_inf⟩ := ih (P := fun q n => P q (n + N)) h'
      refine ⟨p, mem_insert_of_mem hps, ?_⟩
      intro M
      obtain ⟨n, hn, hP⟩ := hp_inf M
      exact ⟨n + N, by omega, hP⟩

private lemma mem_of_allowed_inf (p : ℕ)
    (hinf : InfOften (fun n => allowed (a n) (a (n + 1)) p))
    (m : ℕ) (hm1 : 1 < m) (hpm : p ∣ m) : ∃ i, a i = m := by
  classical
  by_contra hnot
  push Not at hnot
  have hle : ∀ n, allowed (a n) (a (n + 1)) p → a (n + 2) ≤ m := by
    intro n hall
    have hm_not_mem : m ∉ (state n).1 := by
      intro hmem
      obtain ⟨i, -, heq⟩ := (state_inv n).2.2.2 m |>.1 hmem
      exact hnot i heq
    exact a_add_two_le n m ⟨hm1, hm_not_mem, p, hall, hpm⟩
  -- Build a strictly increasing sequence f : ℕ → ℕ of indices where p is allowed
  let step : ℕ → ℕ := fun k => (hinf k).choose
  have hstep_ge : ∀ k, k ≤ step k := fun k => (hinf k).choose_spec.1
  have hstep_all : ∀ k, allowed (a (step k)) (a (step k + 1)) p :=
    fun k => (hinf k).choose_spec.2
  let f : ℕ → ℕ := Nat.rec (step 0) (fun _ prev => step (prev + 1))
  have hf_strict : StrictMono f := strictMono_nat_of_lt_succ fun k => by
    change f k < step (f k + 1)
    have := hstep_ge (f k + 1)
    omega
  have hf_all : ∀ k, allowed (a (f k)) (a (f k + 1)) p := by
    intro k
    cases k with
    | zero => exact hstep_all 0
    | succ k => exact hstep_all (f k + 1)
  let g : ℕ → ℕ := fun k => a (f k + 2)
  have hg_inj : Function.Injective g := fun k1 k2 heq =>
    hf_strict.injective (by have := a_injective heq; omega)
  have hg_sub : (Finset.range (m + 2)).image g ⊆ Finset.range (m + 1) := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := mem_image.1 hx
    rw [mem_range]
    change a (f k + 2) < m + 1
    have := hle (f k) (hf_all k)
    omega
  have hcard1 : ((Finset.range (m + 2)).image g).card = m + 2 := by
    rw [card_image_of_injective _ hg_inj, card_range]
  have hcard2 : ((Finset.range (m + 2)).image g).card ≤ (Finset.range (m + 1)).card :=
    card_le_card hg_sub
  rw [hcard1, card_range] at hcard2
  omega

private lemma exists_prime_allowed_inf :
    ∃ p, p.Prime ∧ InfOften (fun n => allowed (a n) (a (n + 1)) p) := by
  classical
  by_cases hbig : ∀ B, ∃ q > B, q.Prime ∧ ∃ i, q ∣ a i
  · have h23 : InfOften (fun n =>
        allowed (a n) (a (n + 1)) 2 ∨ allowed (a n) (a (n + 1)) 3) := by
      intro N
      let B := max 3 ((Finset.range (N + 1)).sup a)
      obtain ⟨q, hqB, hq_prime, hq_div⟩ := hbig B
      have hq3 : 3 < q := lt_of_le_of_lt (le_max_left _ _) hqB
      have hq2 : 2 < q := by omega
      have hspec := first_div_spec q hq_prime hq2 hq_div
      set iq := Nat.find hq_div
      have haiq1 : a (iq + 1) = q := hspec.2.2.1
      have hge : N ≤ iq + 1 := by
        by_contra hlt
        push Not at hlt
        have hmem : iq + 1 ∈ Finset.range (N + 1) := mem_range.2 (by omega)
        have hle : a (iq + 1) ≤ (Finset.range (N + 1)).sup a := Finset.le_sup hmem
        have : q ≤ B := le_trans (by rw [← haiq1]; exact hle) (le_max_right _ _)
        omega
      exact ⟨iq + 1, hge, hspec.2.2.2 hq3⟩
    rcases infOften_or h23 with h2 | h3
    · exact ⟨2, Nat.prime_two, h2⟩
    · exact ⟨3, Nat.prime_three, h3⟩
  · push Not at hbig
    obtain ⟨B, hB⟩ := hbig
    have hcov : ∀ n, ∃ p ∈ Finset.range (B + 1), allowed (a n) (a (n + 1)) p := by
      intro n
      obtain ⟨p, hp⟩ := exists_allowed (a n) (a (n + 1)) (a_gt_one n)
      refine ⟨p, mem_range.2 ?_, hp⟩
      by_contra hgt
      push Not at hgt
      exact hB p (by omega) hp.1 (n + 1) hp.2.1
    obtain ⟨p, -, hp_inf⟩ := infOften_finset (Finset.range (B + 1)) hcov
    obtain ⟨n, -, hn⟩ := hp_inf 0
    exact ⟨p, hn.1, hp_inf⟩

private lemma all_primes_allowed_inf (q : ℕ) (hq : q.Prime) :
    InfOften (fun n => allowed (a n) (a (n + 1)) q) := by
  obtain ⟨p0, hp0_prime, hp0_inf⟩ := exists_prime_allowed_inf
  by_cases hqp0 : q = p0
  · rwa [hqp0]
  · by_contra hnot
    unfold InfOften at hnot
    push Not at hnot
    obtain ⟨N, hN⟩ := hnot
    set B := (Finset.range (N + 2)).sup a
    set k := B + 1 with hk_def
    have hqk_gt : B < p0 * q ^ k := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq.two_le k
      have h3 : 1 ≤ p0 := hp0_prime.one_le
      nlinarith
    have h1_lt : 1 < p0 * q ^ k := by
      have := hp0_prime.two_le
      have : 1 ≤ q ^ k := Nat.one_le_pow k q hq.pos
      nlinarith
    obtain ⟨i, hi_eq⟩ := mem_of_allowed_inf p0 hp0_inf (p0 * q ^ k) h1_lt (dvd_mul_right p0 _)
    have hi_ge : N + 2 ≤ i := by
      by_contra hlt
      push Not at hlt
      have hmem : i ∈ Finset.range (N + 2) := mem_range.2 hlt
      have hle : a i ≤ B := Finset.le_sup hmem
      omega
    set n := i - 2
    have hi_n : i = n + 2 := by omega
    have hn_ge : N ≤ n := by omega
    have hcand : candidate (state n).1 (a n) (a (n + 1)) (a (n + 2)) := a_add_two_candidate n
    obtain ⟨t, ht_all, ht_dvd⟩ := hcand.2.2
    rw [← hi_n, hi_eq] at ht_dvd
    rcases ht_all.1.dvd_mul.1 ht_dvd with htp0 | htqk
    · have ht_eq : t = p0 := (Nat.prime_dvd_prime_iff_eq ht_all.1 hp0_prime).1 htp0
      rw [ht_eq] at ht_all
      have hp0_dvd : p0 ∣ a (n + 1) := ht_all.2.1
      have hq_all : allowed (a (n + 1)) (a (n + 2)) q := by
        rw [← hi_n, hi_eq]
        refine ⟨hq, dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) p0, ?_⟩
        intro r hr
        rcases hr.1.dvd_mul.1 hr.2.1 with hrp0 | hrqk
        · have hreq : r = p0 := (Nat.prime_dvd_prime_iff_eq hr.1 hp0_prime).1 hrp0
          rw [hreq] at hr
          exact absurd hp0_dvd hr.2.2
        · have hrq : r ∣ q := hr.1.dvd_of_dvd_pow hrqk
          have hreq : r = q := (Nat.prime_dvd_prime_iff_eq hr.1 hq).1 hrq
          rw [hreq] at hr ⊢
          exact ⟨hr, le_rfl⟩
      exact hN (n + 1) (by omega) hq_all
    · have htq : t ∣ q := ht_all.1.dvd_of_dvd_pow htqk
      have ht_eq : t = q := (Nat.prime_dvd_prime_iff_eq ht_all.1 hq).1 htq
      rw [ht_eq] at ht_all
      exact hN n hn_ge ht_all

private lemma a_surj (m : ℕ) (hm : 0 < m) : ∃ i, a i = m := by
  by_cases hm1 : m = 1
  · exact ⟨0, hm1.symm⟩
  · have hm_gt1 : 1 < m := by omega
    let q := m.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ m := Nat.minFac_dvd m
    exact mem_of_allowed_inf q (all_primes_allowed_inf q hq_prime) m hm_gt1 hq_dvd

theorem main_proof : type_of% @OMA.S_oeis_a382868.main := by
  refine ⟨⟨a_injective, ?_⟩, primes_increasing⟩
  intro m
  constructor
  · rintro ⟨i, rfl⟩
    exact a_pos i
  · exact a_surj m

end OMA.S_oeis_a382868_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a382868.main :=
  OMA.S_oeis_a382868_Proof.main_proof
