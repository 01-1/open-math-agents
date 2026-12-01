import OMAStatements.S_mo_277662
import Mathlib
open OMA.S_mo_277662
private theorem expandInc (N t : ℕ) (p : ℝ) : increment N t p = formula N p (fun r => r^t) := by
 unfold increment formula
 apply Finset.sum_congr rfl
 intro i hi
 unfold mass coeff
 rw [show 1 - (1-p)^t = (-1) * (1-p)^t + 1 by ring, add_pow, Finset.mul_sum, Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro j hj
 simp only [one_pow, mul_one, mul_pow, pow_add, ← pow_mul]
 ring_nf
private theorem nested {a : ℕ} {f : ℕ → ℕ → ℝ} {v : ℕ → ℝ} (h : ∀ i ∈ Finset.range a, HasSum (f i) (v i)) : HasSum (fun t => ∑ i ∈ Finset.range a, f i t) (∑ i ∈ Finset.range a, v i) := by
 induction a with
 | zero => simp
 | succ n ih =>
   simp only [Finset.sum_range_succ]
   exact (ih (fun i hi => h i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)))).add (h n (Finset.mem_range.mpr (by omega)))
theorem OMA.solution : type_of% @OMA.S_mo_277662.main := by
 intro N T p hp hq
 have hr (i j : ℕ) : (1-p)^(i+1+j) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
 constructor
 · simp_rw [expandInc, formula]
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro i hi
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro j hj
   rw [← Finset.mul_sum, geom_sum_eq (ne_of_lt (hr i j))]
   congr 1
   rw [← neg_div_neg_eq, neg_sub, neg_sub]
 · simp_rw [expandInc, formula]
   apply nested (a := N)
   intro i hi
   apply nested (a := N-(i+1)+1)
   intro j hj
   exact (hasSum_geometric_of_lt_one (pow_nonneg (by linarith) _) (hr i j)).mul_left _
