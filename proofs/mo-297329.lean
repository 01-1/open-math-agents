import OMAStatements.S_mo_297329

open Polynomial Finset
open OMA.S_mo_297329

namespace OMA.S_mo_297329.Proof

private lemma reverse_prod_of_domain {R ι : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (f : ι → R[X]) :
    (∏ i ∈ s, f i).reverse = ∏ i ∈ s, (f i).reverse := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ← C_1, reverse_C, C_1]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, reverse_mul_of_domain, ih]

private lemma cyclotomic_reverse_eq (n : ℕ) (hn : 2 ≤ n) :
    (cyclotomic n ℤ).reverse = cyclotomic n ℤ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn_pos : 0 < n := by omega
    have hprod : cyclotomic n ℤ * ∏ i ∈ n.properDivisors, cyclotomic i ℤ = X ^ n - 1 := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one hn_pos ℤ,
        ← Nat.cons_self_properDivisors hn_pos.ne', Finset.prod_cons]
    have h1_mem : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr hn
    rw [← Finset.insert_erase h1_mem, Finset.prod_insert (Finset.notMem_erase 1 _)] at hprod
    set P : ℤ[X] := ∏ i ∈ n.properDivisors.erase 1, cyclotomic i ℤ
    have hP_rev : P.reverse = P := by
      rw [reverse_prod_of_domain]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi_ne : i ≠ 1 := (Finset.mem_erase.mp hi).1
      have hi_mem := Nat.mem_properDivisors.mp (Finset.mem_erase.mp hi).2
      have hi_pos : 0 < i := Nat.pos_of_dvd_of_pos hi_mem.1 hn_pos
      exact ih i hi_mem.2 (by omega)
    have h1_rev : (cyclotomic 1 ℤ).reverse = -cyclotomic 1 ℤ := by
      rw [cyclotomic_one, sub_eq_add_neg, ← C_1, ← C_neg, reverse_add_C, natDegree_X, pow_one]
      have : (X : ℤ[X]).reverse = 1 := by
        rw [← one_mul (X : ℤ[X]), reverse_mul_X, ← C_1, reverse_C, C_1]
      rw [this, map_neg, map_one]
      ring
    have hXn_rev : (X ^ n - 1 : ℤ[X]).reverse = -(X ^ n - 1) := by
      rw [sub_eq_add_neg, ← C_1, ← C_neg, reverse_add_C, natDegree_X_pow]
      have : (X ^ n : ℤ[X]).reverse = 1 := by
        rw [← one_mul (X ^ n : ℤ[X]), reverse_mul_X_pow, ← C_1, reverse_C, C_1]
      rw [this, map_neg, map_one]
      ring
    have hrev := congrArg Polynomial.reverse hprod
    rw [reverse_mul_of_domain, reverse_mul_of_domain, h1_rev, hP_rev, hXn_rev,
      ← hprod] at hrev
    have hrev' : (cyclotomic n ℤ).reverse * (cyclotomic 1 ℤ * P) =
        cyclotomic n ℤ * (cyclotomic 1 ℤ * P) := by
      have : -(cyclotomic n ℤ * (cyclotomic 1 ℤ * P)) =
          cyclotomic n ℤ * (-(cyclotomic 1 ℤ) * P) := by ring
      have h1 : (cyclotomic n ℤ).reverse * (-cyclotomic 1 ℤ * P) =
          -((cyclotomic n ℤ).reverse * (cyclotomic 1 ℤ * P)) := by ring
      rw [h1] at hrev
      have h2 : -((cyclotomic n ℤ).reverse * (cyclotomic 1 ℤ * P)) =
          -(cyclotomic n ℤ * (cyclotomic 1 ℤ * P)) := hrev
      exact neg_inj.mp h2
    have hne : cyclotomic 1 ℤ * P ≠ 0 := by
      refine mul_ne_zero (cyclotomic_ne_zero 1 ℤ) ?_
      exact Finset.prod_ne_zero_iff.mpr fun i _ => cyclotomic_ne_zero i ℤ
    exact mul_right_cancel₀ hne hrev'

private lemma cyclotomic_coeff_symm {n : ℕ} (hn : 2 ≤ n) {i : ℕ} (hi : i ≤ n.totient) :
    (cyclotomic n ℤ).coeff (n.totient - i) = (cyclotomic n ℤ).coeff i := by
  have hdeg : (cyclotomic n ℤ).natDegree = n.totient := natDegree_cyclotomic n ℤ
  have hrev := congrArg (fun p : ℤ[X] => p.coeff i) (cyclotomic_reverse_eq n hn)
  rw [coeff_reverse, hdeg, revAt_le hi] at hrev
  exact hrev

private lemma cyclotomic_two_pow_support (m : ℕ) :
    (cyclotomic (2 ^ (m + 1)) ℤ).support.card = 2 := by
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have hne : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
  have hsupp : (X ^ (2 ^ m) + 1 : ℤ[X]).support = {2 ^ m, 0} := by
    ext i
    simp only [mem_support_iff, coeff_add, coeff_X_pow, coeff_one, mem_insert, mem_singleton]
    split_ifs <;> omega
  rw [hsupp, Finset.card_pair hne]

private lemma cyclotomic_support_ne_four (n : ℕ) :
    (cyclotomic n ℤ).support.card ≠ 4 := by
  rcases n with _ | _ | n
  · rw [cyclotomic_zero, ← C_1, support_C one_ne_zero]
    decide
  · rw [cyclotomic_one]
    have hsupp : (X - 1 : ℤ[X]).support = {1, 0} := by
      ext i
      simp only [mem_support_iff, coeff_sub, coeff_X, coeff_one, mem_insert, mem_singleton]
      split_ifs <;> omega
    rw [hsupp, Finset.card_pair one_ne_zero]
    decide
  · set N := n + 2
    by_cases hpow2 : ∃ m : ℕ, N = 2 ^ m
    · obtain ⟨m, hm⟩ := hpow2
      rcases m with _ | m
      · exfalso; simp [N] at hm
      · rw [hm, cyclotomic_two_pow_support]
        decide
    · have hN_gt : 2 < N := by
        by_contra hle
        have : N = 2 := by omega
        exact hpow2 ⟨1, by simpa using this⟩
      have heven : Even N.totient := Nat.totient_even hN_gt
      obtain ⟨h, hh⟩ := heven
      have hh2 : N.totient = 2 * h := by omega
      have hodd_eval : Odd ((cyclotomic N ℤ).eval 1) := by
        by_cases hpp : ∃ p k : ℕ, p.Prime ∧ p ^ k = N
        · obtain ⟨p, k, hp, hk⟩ := hpp
          rcases k with _ | k
          · exfalso; simp [N] at hk
          · have hp2 : p ≠ 2 := fun h2 => hpow2 ⟨k + 1, by rw [← hk, h2]⟩
            have : Fact p.Prime := ⟨hp⟩
            rw [← hk, eval_one_cyclotomic_prime_pow]
            exact (hp.odd_of_ne_two hp2).natCast
        · push Not at hpp
          rw [eval_one_cyclotomic_not_prime_pow (fun {p} hp k => hpp p k hp)]
          exact odd_one
      have heval_sum : (cyclotomic N ℤ).eval 1 =
          2 * (∑ i ∈ Finset.range h, (cyclotomic N ℤ).coeff i) + (cyclotomic N ℤ).coeff h := by
        rw [eval_eq_sum_range, natDegree_cyclotomic N ℤ, hh2]
        simp only [one_pow, mul_one]
        rw [show 2 * h + 1 = (h + 1) + h by omega, Finset.sum_range_add, Finset.sum_range_succ]
        have h2 : ∑ i ∈ Finset.range h, (cyclotomic N ℤ).coeff (h + 1 + i) =
            ∑ i ∈ Finset.range h, (cyclotomic N ℤ).coeff i := by
          rw [← Finset.sum_range_reflect (fun i => (cyclotomic N ℤ).coeff i) h]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          have := cyclotomic_coeff_symm (by omega : 2 ≤ N) (by omega : h - 1 - i ≤ N.totient)
          rw [hh2] at this
          rw [← this]
          congr 1
          omega
        rw [h2]
        ring
      have hmid_ne : (cyclotomic N ℤ).coeff h ≠ 0 := by
        intro hz
        rw [hz, add_zero] at heval_sum
        have : Even ((cyclotomic N ℤ).eval 1) := ⟨_, by rw [heval_sum]; ring⟩
        exact Int.not_odd_iff_even.mpr this hodd_eval
      have hmid_mem : h ∈ (cyclotomic N ℤ).support := mem_support_iff.mpr hmid_ne
      set S := (cyclotomic N ℤ).support
      have hsub : ∀ i ∈ S, i ≤ 2 * h := fun i hi => by
        rw [← hh2, ← natDegree_cyclotomic N ℤ]
        exact le_natDegree_of_mem_supp i hi
      let S_low := S.filter (· < h)
      let S_high := S.filter (h < ·)
      have hpart : S = insert h (S_low ∪ S_high) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_union, S_low, S_high, Finset.mem_filter]
        constructor
        · intro hi
          rcases lt_trichotomy i h with hlt | rfl | hgt
          · exact Or.inr (Or.inl ⟨hi, hlt⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hi, hgt⟩)
        · rintro (rfl | ⟨hi, _⟩ | ⟨hi, _⟩)
          · exact hmid_mem
          · exact hi
          · exact hi
      have hnot_mem : h ∉ S_low ∪ S_high := by
        simp [S_low, S_high]
      have hdisj : Disjoint S_low S_high := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [S_low, S_high, Finset.mem_filter] at hi1 hi2
        omega
      have hcard_eq : S_low.card = S_high.card := by
        refine Finset.card_bij (fun i _ => 2 * h - i) ?_ ?_ ?_
        · intro i hi
          simp only [S_low, S_high, Finset.mem_filter] at hi ⊢
          have hi_le := hsub i hi.1
          have hsymm := cyclotomic_coeff_symm (by omega : 2 ≤ N) (by omega : i ≤ N.totient)
          rw [hh2] at hsymm
          refine ⟨mem_support_iff.mpr ?_, by omega⟩
          rw [hsymm]
          exact mem_support_iff.mp hi.1
        · intro i hi j hj hij
          simp only [S_low, Finset.mem_filter] at hi hj
          have hi_le := hsub i hi.1
          have hj_le := hsub j hj.1
          omega
        · intro j hj
          simp only [S_low, S_high, Finset.mem_filter] at hj ⊢
          have hj_le := hsub j hj.1
          have hsymm := cyclotomic_coeff_symm (by omega : 2 ≤ N) (by omega : j ≤ N.totient)
          rw [hh2] at hsymm
          refine ⟨2 * h - j, ⟨mem_support_iff.mpr ?_, by omega⟩, by omega⟩
          rw [hsymm]
          exact mem_support_iff.mp hj.1
      rw [hpart, Finset.card_insert_of_notMem hnot_mem, Finset.card_union_of_disjoint hdisj,
        ← hcard_eq]
      omega

end OMA.S_mo_297329.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297329.main) := by
  intro h
  have hinf := h 4 (by decide)
  obtain ⟨n, hn⟩ := hinf.nonempty
  exact OMA.S_mo_297329.Proof.cyclotomic_support_ne_four n hn
