import OMAStatements.S_mo_34826

namespace OMA.X_mo_34826

open OMA.S_mo_34826

variable {R : Type*} [CommRing R]

private theorem index_bounds {n d : ℕ} (hn : 0 < n) (hd : d ∈ n.divisors.erase 1) :
    0 < n / d ∧ n / d < n := by
  have hdvd := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hd)).1
  have hdpos := Nat.pos_of_dvd_of_pos hdvd hn
  exact ⟨Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos,
    Nat.div_lt_self hn (by have := Finset.ne_of_mem_erase hd; omega)⟩

private theorem iterate_vanishes (P : ℕ → LaurentPolynomial R) (k n : ℕ)
    (hn : 0 < n) (hkn : n ≤ k) : (step^[k] P) n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    unfold step
    apply Finset.sum_eq_zero
    intro d hd
    obtain ⟨hp, hlt⟩ := index_bounds hn hd
    change weight d * dilate d ((step^[k] P) (n / d)) = 0
    rw [ih _ hp (by omega), map_zero, mul_zero]

private theorem step_apply (P : ℕ → LaurentPolynomial R) (n : ℕ) :
    step P n = ∑ d ∈ n.divisors.erase 1, weight d * dilate d (P (n / d)) := rfl

private theorem iterate_splits (P Q : ℕ → LaurentPolynomial R)
    (h : ∀ n : ℕ, 0 < n → Q n = P n + step P n) (k n : ℕ) (hn : 0 < n) :
    (step^[k] Q) n = (step^[k] P) n + (step^[k + 1] P) n := by
  induction k generalizing n with
  | zero => simpa using h n hn
  | succ k ih =>
    simp only [Function.iterate_succ_apply', step_apply] at ih ⊢
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [ih _ (index_bounds hn hd).1, map_add, mul_add]

private theorem telescope {A : Type*} [CommRing A] (f : ℕ → A) (n : ℕ) :
    (∑ k ∈ Finset.range n, (-1 : A) ^ k * (f k + f (k + 1))) =
      f 0 - (-1 : A) ^ n * f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

end OMA.X_mo_34826

open OMA.S_mo_34826 OMA.X_mo_34826 in
theorem OMA.solution : type_of% @OMA.S_mo_34826.main := by
  intro R _ F L h
  let P := fun n => Polynomial.toLaurent (F n)
  let Q := fun n => Polynomial.toLaurent (L n)
  have hs : ∀ n : ℕ, 0 < n → Q n = P n + step P n := by
    intro n hn
    have h₁ : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩
    have hs := Finset.sum_erase_add _ (fun d => weight d * dilate d (P (n / d))) h₁
    rw [h n hn] at hs
    have hre : weight (R := R) 1 * dilate 1 (P (n / 1)) = P n := by
      simp [weight, dilate]
    rw [hre] at hs
    exact hs.symm.trans (add_comm _ _)
  intro n hn
  change P n = ∑ k ∈ Finset.range n, (-1 : LaurentPolynomial R) ^ k * (step^[k] Q) n
  simp_rw [iterate_splits P Q hs _ n hn]
  rw [telescope (fun k => (step^[k] P) n), iterate_vanishes P n n hn le_rfl]
  simp
