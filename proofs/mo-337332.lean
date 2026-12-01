import OMAStatements.S_mo_337332
import Mathlib
open OMA.S_mo_337332

theorem OMA.solution : type_of% @OMA.S_mo_337332.main := by
  classical
  intro n hn p c t q hp hp' ht hq a ha
  let μ := ∑ x, mass p x * G c a x
  change (∑ x, if G c a x - μ > t then mass p x else 0) ≤ _ / (μ+t)^q
  have hm (x : Fin n → Bool) : 0 ≤ mass p x := by
    unfold mass
    apply Finset.prod_nonneg
    intro i hi
    split <;> linarith
  have hg (x : Fin n → Bool) : 0 < G c a x := Real.exp_pos _
  have hmμ : 0 ≤ μ := Finset.sum_nonneg fun x _ => mul_nonneg (hm x) (hg x).le
  have hpos : 0 < μ+t := by linarith
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hpos q)).2
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x, mass p x * (G c a x)^q := by
      apply Finset.sum_le_sum
      intro x hx
      split
      · rename_i h
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le (by linarith) hq.le) (hm x)
      · rw [zero_mul]; positivity [hm x, hg x]
    _ = ∑ x : Fin n → Bool, ∏ i, ((if x i then p else 1-p) * Real.exp (q*c*(if x i then a i else 0))) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.prod_mul_distrib, Real.rpow_def_of_pos (hg x)]
      unfold G mass
      rw [Real.log_exp, ← Real.exp_sum, ← Finset.mul_sum]
      ring_nf
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun i b => (if b then p else 1-p) * Real.exp (q*c*(if b then a i else 0)))]
      simp only [Fintype.sum_bool, if_true, if_false, Bool.false_eq_true, mul_zero, Real.exp_zero, mul_one]
      apply Finset.prod_congr rfl
      intro i hi
      ring
