import OMAReductions.R_Erdos686_erdos_686_variants_four_R1
import Mathlib

-- Step Erdos686.erdos_686.variants.four.R1.H1: hypothesis H1 of reduction Erdos686.erdos_686.variants.four.R1
-- Credit: @ehsanmok

/-! Convert the binomial ratio to a ratio of consecutive products. -/

theorem OMA.e686_four_product (n k : ℕ) (hk : k ≤ n) :
    ∏ i ∈ Finset.Icc 1 k, (n - k + i) = k.factorial * n.choose k := by
  have prod (a b : ℕ) : ∏ i ∈ Finset.Icc 1 b, (a + i) = (a + 1).ascFactorial b := by
    induction b with
    | zero => simp
    | succ b ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.ascFactorial_succ]; ring
  rw [prod, Nat.ascFactorial_eq_factorial_mul_choose, Nat.sub_add_cancel hk]

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_four_R1.H1 := by
  rintro ⟨k, hk, a, b, hka, hab, hc⟩
  refine ⟨k, by omega, a - k, b - k, by omega, ?_⟩
  have hn : (b.choose k : ℚ) = 4 * (a.choose k : ℚ) := by exact_mod_cast hc
  have hpos : (0 : ℚ) < a.choose k := by exact_mod_cast Nat.choose_pos hka
  rw [OMA.e686_four_product a k hka, OMA.e686_four_product b k (by omega),
    Nat.cast_mul, Nat.cast_mul, hn]
  field_simp
