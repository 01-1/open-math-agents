import OMAStatements.S_mo_413272
import Mathlib

open Finset
open OMA.S_mo_413272

private theorem hinge_count (m p q : ℕ) :
    (∑ k ∈ range (m+1), if p ≤ k ∧ q ≤ m-k then 1 else 0) = m+1-(p+q) := by
  classical
  rw [← sum_filter]
  simp only [sum_const_zero, sum_const, smul_eq_mul, mul_one]
  by_cases h : p + q ≤ m
  · have he : (range (m+1)).filter (fun k => p ≤ k ∧ q ≤ m-k) = Icc p (m-q) := by
      ext k
      simp only [mem_filter, mem_range, mem_Icc]
      omega
    rw [he, Nat.card_Icc]
    omega
  · have he : (range (m+1)).filter (fun k => p ≤ k ∧ q ≤ m-k) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro k hk hk'
      have := mem_range.mp hk
      omega
    simp [he]
    omega

private theorem prime_sum (N k : ℕ) (hk : k ≤ N) :
    Nat.primeCounting k = ∑ p ∈ Nat.primesLE N, if p ≤ k then 1 else 0 := by
  classical
  rw [← Nat.primesLE_card_eq_primeCounting]
  rw [← sum_filter]
  simp only [sum_const_zero, sum_const, smul_eq_mul, mul_one]
  congr 1
  ext p
  simp only [mem_filter, Nat.mem_primesLE]
  constructor
  · intro h
    exact ⟨⟨h.1.trans hk, h.2⟩, h.1⟩
  · intro h
    exact ⟨h.2, h.1.2⟩

private theorem piStar_hinge (N m : ℕ) (hm : m ≤ N) :
    piStar m = ∑ p ∈ Nat.primesLE N, ∑ q ∈ Nat.primesLE N, (m+1-(p+q)) := by
  classical
  unfold piStar
  calc
    _ = ∑ k ∈ range (m+1), (∑ p ∈ Nat.primesLE N, if p ≤ k then 1 else 0) *
        (∑ q ∈ Nat.primesLE N, if q ≤ m-k then 1 else 0) := by
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      rw [prime_sum N k (by omega), prime_sum N (m-k) (by omega)]
    _ = ∑ p ∈ Nat.primesLE N, ∑ q ∈ Nat.primesLE N,
        ∑ k ∈ range (m+1), if q ≤ k ∧ p ≤ m-k then 1 else 0 := by
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      rw [sum_comm]
      apply sum_congr rfl
      intro q hq
      apply sum_congr rfl
      intro k hk
      split_ifs <;> simp_all
    _ = ∑ p ∈ Nat.primesLE N, ∑ q ∈ Nat.primesLE N, (m+1-(p+q)) := by
      simp_rw [hinge_count]
      rw [Finset.sum_comm]

private theorem hinge_jensen (n μ s : ℕ) (x : Fin n → ℕ)
    (hx : ∑ i, x i = n * μ) :
    n * (μ+1-s) ≤ ∑ i, (x i + 1 - s) := by
  by_cases hs : s ≤ μ+1
  · have hpoint : ∀ i : Fin n, x i + 1 ≤ (x i + 1 - s) + s := by
      intro i
      omega
    have hsum : (∑ i, (x i + 1)) ≤ ∑ i, ((x i + 1 - s) + s) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    simp only [sum_add_distrib, sum_const, Finset.card_fin, nsmul_eq_mul, hx] at hsum
    have hsub := Nat.sub_add_cancel hs
    nlinarith
  · have : μ + 1 - s = 0 := by omega
    simp [this]

theorem OMA.solution : type_of% @OMA.S_mo_413272.main := by
  intro n x μ hn hx
  let N := max μ (Finset.univ.sup x)
  have hμ : μ ≤ N := le_max_left _ _
  have hN : ∀ i, x i ≤ N := by
    intro i
    exact (Finset.le_sup (f := x) (mem_univ i)).trans (le_max_right _ _)
  rw [piStar_hinge N μ hμ]
  simp_rw [piStar_hinge N _ (hN _)]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE N, ∑ q ∈ Nat.primesLE N, ∑ i, (x i + 1 - (p+q)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q hq
      exact hinge_jensen n μ (p+q) x hx
    _ = _ := by
      simp_rw [Finset.sum_comm (s := Nat.primesLE N) (t := (univ : Finset (Fin n)))]