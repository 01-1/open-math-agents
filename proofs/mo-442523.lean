import OMAStatements.S_mo_442523
import Mathlib
open scoped BigOperators
open Polynomial Finset
private noncomputable abbrev k (L : NNReal) (n : ℕ) := ⌊(L : ℝ) * n⌋₊ + 1
private noncomputable abbrev D (m : ℕ) := (range (m+1)).biUnion (fun i => (bernsteinPolynomial ℝ m i).support)
private noncomputable def bound (N : ℝ) (m : ℕ) := 1 + ∑ j ∈ D m, ∑ i ∈ range (m+1), N * |(bernsteinPolynomial ℝ m i).coeff j|
theorem OMA.solution : type_of% @OMA.S_mo_442523.main := by
  classical
  refine ⟨fun N L n => bound N ((k L n)^2), ?_⟩
  intro N L n hn f hf hN
  let K := k L n
  let m := K^2
  have hK : 0 < (K : ℝ) := by dsimp [K,k]; positivity
  have hm : 0 < (m : ℝ) := by dsimp [m]; positivity
  have hKn : (L : ℝ)*n < K := by simpa [K,k] using Nat.lt_floor_add_one ((L : ℝ)*n)
  let s := range (m+1)
  let B := bernsteinPolynomial ℝ m
  let y (i : ℕ) : unitInterval := ⟨min (i:ℝ) m / m, by constructor; positivity; apply (div_le_one hm).mpr; exact min_le_right ..⟩
  let p := ∑ i ∈ s, C (f (y i)) * B i
  refine ⟨p, ?_, ?_⟩
  · intro x
    let w (i : ℕ) := (B i).eval x.val
    have hx := x.property.1
    have hx' := sub_nonneg.mpr x.property.2
    have hw (i : ℕ) : 0 ≤ w i := by simp [w,B,bernsteinPolynomial] <;> positivity
    have hsum : ∑ i ∈ s, w i = 1 := by simpa [s,w,B,eval_finsetSum] using congrArg (eval x.val) (bernsteinPolynomial.sum ℝ m)
    have hv : ∑ i ∈ s, ((m:ℝ)*x.val-i)^2*w i = m*x.val*(1-x.val) := by simpa [s,w,B,nsmul_eq_mul,eval_finsetSum] using congrArg (eval x.val) (bernsteinPolynomial.variance ℝ m)
    have he (i : ℕ) (hi : i ∈ s) : |f x - f (y i)| ≤ L * ((((m:ℝ)*x.val-i)^2 + m) / (2*K*m)) := by
      have h := hf.dist_le_mul x (y i)
      change |f x - f (y i)| ≤ (L:ℝ)*|x.val-min (i:ℝ) m/m| at h
      have hi' : (i:ℝ) ≤ m := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hi))
      apply h.trans
      apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
      rw [min_eq_left hi']
      have hh : (x.val-i/(m:ℝ))*(m:ℝ) = (m:ℝ)*x.val-i := by field_simp <;> ring
      have ha := congrArg abs hh
      rw [abs_mul, abs_of_pos hm] at ha
      rw [le_div_iff₀ (by positivity)]
      have hmK : (m:ℝ) = (K:ℝ)^2 := Nat.cast_pow ..
      calc
        _ = (|(m:ℝ)*x.val-i|)*(2*K) := by rw [← ha]; ring
        _ ≤ _ := by nlinarith only [sq_nonneg (|((m:ℝ)*x.val-i)|-K), sq_abs ((m:ℝ)*x.val-i), hmK]
    have hp : f x - p.eval x.val = ∑ i ∈ s, (f x-f (y i))*w i := by
      simp only [p, w, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, sub_mul,sum_sub_distrib]
      rw [← mul_sum, hsum, mul_one]
    rw [hp]
    calc
      _ ≤ ∑ i ∈ s, |(f x-f (y i))*w i| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ s, ((L:ℝ)/(2*K*m))*((((m:ℝ)*x.val-i)^2)*w i + m*w i) := by apply sum_le_sum; intro i hi; rw [abs_mul,abs_of_nonneg (hw i)]; convert mul_le_mul_of_nonneg_right (he i hi) (hw i) using 1 <;> ring
      _ = ((L:ℝ)/(2*K*m))*(m*x.val*(1-x.val)+m) := by rw [← mul_sum,sum_add_distrib,hv, ← mul_sum,hsum,mul_one]
      _ ≤ (L:ℝ)/K := by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hK]; nlinarith [mul_nonneg (mul_nonneg (mul_nonneg L.coe_nonneg hK.le) hm.le) (sq_nonneg x.val),mul_nonneg (mul_nonneg (mul_nonneg L.coe_nonneg hK.le) hm.le) (sub_nonneg.mpr x.property.2)]
      _ < _ := (div_lt_div_iff₀ hK (by exact_mod_cast hn)).mpr (by linarith)
  · have hc (j : ℕ) : p.coeff j = ∑ i ∈ s, f (y i)*(B i).coeff j := by simp [p]
    have hs : p.support ⊆ D m := by
      intro j hj
      by_contra h
      have hz (i : ℕ) (hi : i ∈ s) : (B i).coeff j = 0 := by
        by_contra hn'
        exact h (mem_biUnion.mpr ⟨i,hi,mem_support_iff.mpr hn'⟩)
      exact (mem_support_iff.mp hj) (by rw [hc]; apply sum_eq_zero; intro i hi; rw [hz i hi,mul_zero])
    apply lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity))
    unfold bound
    apply lt_of_le_of_lt _ (lt_one_add _)
    apply sum_le_sum
    intro j hj
    rw [hc]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro i hi
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (f.norm_coe_le_norm (y i)).trans hN.le
