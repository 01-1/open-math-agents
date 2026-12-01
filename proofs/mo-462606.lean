import OMAStatements.S_mo_462606
import Mathlib

open OMA.S_mo_462606
open scoped BigOperators
noncomputable section

private def B : Op := (4 : ℝ) • LinearMap.id
private lemma B_apply (f : Bool → ℝ) (x : Bool) : B f x = 4 * f x := rfl

private lemma twoPoint : bound B := by
  intro f hf
  let r := norm₂ f
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = (f false ^2 + f true ^2) / 2 := by
    dsimp [r, norm₂, mean]
    rw [Real.sq_sqrt (by positivity)]
    simp [add_comm]
  have H (x : Bool) : f x ^2 ≤ 2 * r^2 := by cases x <;> nlinarith [sq_nonneg (f false), sq_nonneg (f true)]
  have term (x : Bool) : f x ^2 * Real.log (f x / r)^2 ≤ 4 * r^2 := by
    by_cases hz : f x = 0
    · simp [hz]; positivity
    have hp := lt_of_le_of_ne (hf x) (Ne.symm hz)
    have hrp : 0 < r := by by_contra! hn; have := le_antisymm hn hr; rw [this] at H; nlinarith [H x, sq_pos_of_pos hp]
    let t := f x / r
    have ht : 0 < t := div_pos hp hrp
    have htr : t * r = f x := div_mul_cancel₀ _ hrp.ne'
    have ht2 : t ≤ 2 := by
      apply (div_le_iff₀ hrp).2
      by_contra! hh
      nlinarith [H x, mul_self_lt_mul_self (by positivity : 0 ≤ 2*r) hh, sq_nonneg r]
    have hu : t * Real.log t ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht) ht.le, mul_nonneg (sub_nonneg.mpr ht2) ht.le]
    have hl : -2 ≤ t * Real.log t := by
      have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
      rw [Real.log_inv] at hi
      have hh := mul_le_mul_of_nonneg_left hi ht.le
      rw [mul_sub, mul_inv_cancel₀ ht.ne', mul_one] at hh
      linarith
    have hsq : (t * Real.log t)^2 ≤ 4 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 2-t*Real.log t) (by linarith : 0 ≤ 2+t*Real.log t)]
    change f x ^2 * Real.log t ^2 ≤ _
    calc
      _ = (t * Real.log t)^2 * r^2 := by rw [← htr]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  simp only [mean, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, B_apply]
  change (f true ^2 * Real.log (f true / r)^2 + f false ^2 * Real.log (f false / r)^2) / 2 ≤ _
  nlinarith [term true, term false]

private lemma lift_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    liftSum (fun _ => B) f x = (n : ℝ) * (4 * f x) := by
  simp [liftSum, B_apply]

private lemma gap (s : ℝ) (hp : 0 < s) (hsum : s ≤ 2) :
    512*s < Real.log (1 / Real.sqrt (s / 2^128)) ^2 := by
  let r := Real.sqrt (s / 2^128)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hs : r^2 = s / 2^128 := Real.sq_sqrt (by positivity)
  have hr' : r ≤ (1 / 2^63 : ℝ) := by
    by_contra! hh
    nlinarith [mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1/2^63) hh]
  have hrat : (2:ℝ)^63 ≤ 1 / r := by apply (le_div_iff₀ hr).2; linarith
  have hlog := Real.log_le_log (by positivity) hrat
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hl : 40 ≤ Real.log (1/r) := by linarith [Real.log_two_gt_d9]
  change _ < Real.log (1/r)^2
  nlinarith [sq_nonneg (Real.log (1/r) - 40)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462606.main) := by
  intro h
  let X := Fin 128 → Bool
  let a : X := fun _ => false
  let f : X → ℝ := fun x => if x = a then 1 else (1 / 2^128)
  have hf (x : X) : 0 ≤ f x := by dsimp [f]; split <;> positivity
  have fa : f a = 1 := by simp [f]
  have hc : Fintype.card X = 2^128 := by simp [X]
  have hsum : (∑ x, f x ^2) ≤ 2 := by
    calc
      _ ≤ ∑ x : X, ((if x = a then (1:ℝ) else 0) + (1 / 2^128)) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hh : x = a <;> norm_num [f, hh]
      _ ≤ 2 := by simp [Finset.sum_add_distrib, hc] <;> norm_num
  have hp : 0 < ∑ x, f x ^2 := by
    have hh := Finset.single_le_sum (f := fun x => f x ^2) (fun x _ => sq_nonneg _) (Finset.mem_univ a)
    rw [fa] at hh; linarith
  have hg := gap _ hp hsum
  have hn : norm₂ f = Real.sqrt ((∑ x, f x ^ 2) / 2^128) := by
    unfold norm₂ mean; rw [hc]; norm_num
  rw [← hn] at hg
  have htest := h 128 (by decide) (fun _ => B) (fun _ => twoPoint) f hf
  unfold mean at htest
  change (_ / (Fintype.card X : ℝ)) ≤ (_ / (Fintype.card X : ℝ)) at htest
  rw [hc] at htest
  have ht := (div_le_div_iff_of_pos_right (by positivity)).1 htest
  simp_rw [lift_apply] at ht
  have heq : (∑ x, (128:ℝ) * (4 * f x) * f x) = 512 * ∑ x, f x ^2 := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  norm_num only [Nat.cast_ofNat] at ht
  rw [heq] at ht
  have hh := Finset.single_le_sum (f := fun x => f x ^2 * Real.log (f x / norm₂ f)^2) (fun x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ a)
  rw [fa, one_pow, one_mul] at hh
  exact hg.not_ge (hh.trans ht)

end
