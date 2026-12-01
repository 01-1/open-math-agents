import OMAStatements.S_mo_336997

namespace SolPB336997

open Finset Matrix
open scoped Matrix ComplexConjugate BigOperators
open OMA.S_mo_336997

lemma row_apply (n : ℕ) (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    (secondDifference n *ᵥ v) i =
      -2 * v i +
        (if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) +
        (if h : i.val < n then v ⟨i.val + 1, by omega⟩ else 0) := by
  simp only [secondDifference, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, one_mul]
  have hdiag : (∑ j, if i = j then -2 * v j else 0) = -2 * v i := by simp
  rw [hdiag]
  congr 1
  · by_cases h : 0 < i.val
    · let j : Fin (n + 1) := ⟨i.val - 1, by omega⟩
      have hj (k : Fin (n + 1)) : (k.val + 1 = i.val) ↔ k = j := by
        rw [Fin.ext_iff]
        change (k.val + 1 = i.val) ↔ k.val = i.val - 1
        omega
      simp [h, hj, j]
    · have hnone (j : Fin (n + 1)) : j.val + 1 ≠ i.val := by omega
      simp [h, hnone]
  · by_cases h : i.val < n
    · let j : Fin (n + 1) := ⟨i.val + 1, by omega⟩
      have hj (k : Fin (n + 1)) : (k.val = i.val + 1) ↔ k = j := by
        change (k.val = j.val) ↔ k = j
        exact Fin.ext_iff.symm
      simp [h, hj, j]
    · have hnone (j : Fin (n + 1)) : j.val ≠ i.val + 1 := by omega
      simp [h, hnone]

lemma symmetric_transpose (n : ℕ) : (secondDifference n)ᵀ = secondDifference n := by
  ext i j
  simp only [secondDifference, Matrix.transpose_apply, Matrix.of_apply]
  have h₁ : (j = i) ↔ i = j := eq_comm
  have h₂ : (i.val + 1 = j.val) ↔ j.val = i.val + 1 := eq_comm
  have h₃ : (i.val = j.val + 1) ↔ j.val + 1 = i.val := eq_comm
  simp only [h₁, h₂, h₃]
  ring

lemma hermitian (n : ℕ) : (secondDifference n).IsHermitian := by
  change (secondDifference n)ᴴ = secondDifference n
  calc
    _ = (secondDifference n)ᵀ := by
      ext i j
      simp only [secondDifference, Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.of_apply]
      split_ifs <;> norm_num
    _ = _ := symmetric_transpose n

lemma laplacian_trial (n : ℕ) :
    secondDifference n *ᵥ (fun i => ((i.val : ℂ) + 1) * ((n : ℂ) + 1 - i.val)) =
      (fun _ => -2) := by
  funext i
  rw [row_apply]
  by_cases hlo : 0 < i.val <;> by_cases hhi : i.val < n
  · simp only [hlo, hhi, dif_pos, Nat.cast_add, Nat.cast_one, Nat.cast_sub (show 1 ≤ i.val by omega)]
    ring
  · simp only [dif_pos hlo, dif_neg hhi]
    have hi : i.val = n := by omega
    simp only [hi, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    ring
  · simp only [dif_neg hlo, dif_pos hhi]
    have hi : i.val = 0 := by omega
    simp only [Nat.cast_add, Nat.cast_one, hi, Nat.cast_zero]
    ring
  · have hi : i.val = 0 := by omega
    have hn : n = 0 := by omega
    simp [hi, hn]

lemma laplacian_weight (n : ℕ) :
    secondDifference n *ᵥ (fun i => (n : ℂ) + 1 - i.val) =
      fun i => if i = 0 then -((n : ℂ) + 2) else 0 := by
  funext i
  rw [row_apply]
  have hzero : (i = 0) ↔ i.val = 0 := by
    rw [Fin.ext_iff]
    rfl
  by_cases hlo : 0 < i.val <;> by_cases hhi : i.val < n
  · simp only [hlo, hhi, dif_pos, Nat.cast_add, Nat.cast_one, Nat.cast_sub (show 1 ≤ i.val by omega),
      hzero, show i.val ≠ 0 by omega, if_false]
    ring
  · simp only [dif_pos hlo, dif_neg hhi]
    have hi : i.val = n := by omega
    simp only [hzero, show i.val ≠ 0 by omega, if_false]
    simp only [hi, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    ring
  · simp only [dif_neg hlo, dif_pos hhi]
    have hi : i.val = 0 := by omega
    simp only [Nat.cast_add, Nat.cast_one, hzero, hi, if_true, Nat.cast_zero]
    ring
  · have hi : i.val = 0 := by omega
    have hn : n = 0 := by omega
    simp [hzero, hi, hn]

lemma top_nonpositive (n : ℕ) (lam : ℝ) (v : Fin (n + 1) → ℂ)
    (hv : secondDifference n *ᵥ v = (lam : ℂ) • v) (hnorm : (∑ i, ‖v i‖ ^ 2) = 1) : lam ≤ 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1)))
    (fun j => ‖v j‖) Finset.univ_nonempty
  have hib (j : Fin (n + 1)) : ‖v j‖ ≤ ‖v i‖ := hi j (Finset.mem_univ _)
  have hpos : 0 < ‖v i‖ := by
    by_contra! h
    have hz (j : Fin (n + 1)) : ‖v j‖ = 0 :=
      le_antisymm ((hib j).trans h) (norm_nonneg _)
    simp [hz] at hnorm
  let a := if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0
  let b := if h : i.val < n then v ⟨i.val + 1, by omega⟩ else 0
  have ha : ‖a‖ ≤ ‖v i‖ := by
    unfold a
    split_ifs <;> simp [hib, norm_nonneg]
  have hb : ‖b‖ ≤ ‖v i‖ := by
    unfold b
    split_ifs <;> simp [hib, norm_nonneg]
  have hrow := congrFun hv i
  rw [row_apply] at hrow
  change -2 * v i + a + b = (lam : ℂ) * v i at hrow
  have hsum : ((lam : ℂ) + 2) * v i = a + b := by linear_combination -hrow
  have hbound : |lam + 2| * ‖v i‖ ≤ 2 * ‖v i‖ := by
    calc
      _ = ‖((lam : ℂ) + 2) * v i‖ := by rw [norm_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖a + b‖ := by rw [hsum]
      _ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have h := (mul_le_mul_iff_left₀ hpos).mp hbound
  linarith [le_abs_self (lam + 2)]

lemma rayleigh_le_top {n : ℕ} (lam : ℝ)
    (hlam : IsGreatest (spectrum ℝ (secondDifference n)) lam)
    (x : EuclideanSpace ℂ (Fin (n + 1))) (hx : x ≠ 0) :
    (inner ℂ ((secondDifference n).toEuclideanLin x) x).re ≤ lam * ‖x‖ ^ 2 := by
  let T := (secondDifference n).toEuclideanLin
  let S := T.toContinuousLinearMap
  let g (y : {y : EuclideanSpace ℂ (Fin (n + 1)) // y ≠ 0}) := S.rayleighQuotient y
  have hsym : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hermitian n)
  have he : Module.End.HasEigenvalue T ((⨆ y, g y : ℝ) : ℂ) :=
    hsym.hasEigenvalue_iSup_of_finiteDimensional
  have hspec : (⨆ y, g y) ∈ spectrum ℝ (secondDifference n) := by
    apply spectrum.of_algebraMap_mem ℂ
    rw [← Matrix.spectrum_toLpLin 2]
    exact he.mem_spectrum
  have hbdd : BddAbove (Set.range g) := by
    use ‖S‖
    rintro - ⟨y, rfl⟩
    exact (le_abs_self _).trans (S.rayleighQuotient_le_norm y)
  have hquot := (le_ciSup hbdd ⟨x, hx⟩).trans (hlam.2 hspec)
  exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mp hquot

lemma sum_increasing (N : ℕ) :
    (∑ i ∈ Finset.range N, ((i : ℝ) + 1)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring

lemma sum_trial (N : ℕ) :
    (∑ i ∈ Finset.range N, ((i : ℝ) + 1) * ((N : ℝ) - i)) =
      (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hsum :
          (∑ i ∈ Finset.range N, ((i : ℝ) + 1) * ((N : ℝ) + 1 - i)) =
            (∑ i ∈ Finset.range N, ((i : ℝ) + 1) * ((N : ℝ) - i)) +
              ∑ i ∈ Finset.range N, ((i : ℝ) + 1) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsum, ih, sum_increasing]
      ring

lemma top_size (n : ℕ) (lam : ℝ)
    (hlam : IsGreatest (spectrum ℝ (secondDifference n)) lam)
    (hneg : lam ≤ 0) : -lam ≤ 12 / ((n : ℝ) + 1) ^ 2 := by
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  let w : Fin (n + 1) → ℝ := fun i => ((i.val : ℝ) + 1) * (N - i.val)
  have hw (i : Fin (n + 1)) : 0 < w i := by
    have hi : (i.val : ℝ) < N := by
      rw [show N = ((n + 1 : ℕ) : ℝ) by simp [N]]
      exact_mod_cast i.isLt
    dsimp [w]
    exact mul_pos (by positivity) (sub_pos.mpr hi)
  let x : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 (fun i => (w i : ℂ))
  have hx : x ≠ 0 := by
    intro h
    have hzero := congrArg (fun y : EuclideanSpace ℂ (Fin (n + 1)) => WithLp.ofLp y 0) h
    change (w 0 : ℂ) = 0 at hzero
    exact (ne_of_gt (hw 0)) (by exact_mod_cast hzero)
  have hxA : (secondDifference n).toEuclideanLin x = WithLp.toLp 2 (fun _ => -2) := by
    change WithLp.toLp 2 (secondDifference n *ᵥ fun i => (w i : ℂ)) = _
    congr 1
    convert laplacian_trial n using 2
    ext i
    dsimp [w, N]
    push_cast
    rfl
  have bx := rayleigh_le_top lam hlam x hx
  rw [hxA, EuclideanSpace.inner_toLp_toLp, EuclideanSpace.norm_sq_eq] at bx
  change (∑ i, (w i : ℂ) * star (-2 : ℂ)).re ≤ lam * (∑ i, ‖(w i : ℂ)‖ ^ 2) at bx
  have hsumRe : (∑ i, (w i : ℂ) * star (-2 : ℂ)).re = -2 * (∑ i, w i) := by
    rw [Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Complex.mul_re]
    ring
  rw [hsumRe] at bx
  simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at bx
  let S := ∑ i, w i
  let Q := ∑ i, w i ^ 2
  have hR : (-lam) * Q ≤ 2 * S := by
    change -2 * S ≤ lam * Q at bx
    linarith
  have hCQ : S ^ 2 ≤ Q * N := by
    simpa [S, Q, N, Nat.cast_add] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n + 1))) w (fun _ => 1)
  have hS : S = N * (N + 1) * (N + 2) / 6 := by
    dsimp [S, w, N]
    rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1) * ((n : ℝ) + 1 - i))]
    simpa [Nat.cast_add] using sum_trial (n + 1)
  have hSp : 0 < S := by rw [hS]; positivity
  have hSbound : N ^ 3 / 6 ≤ S := by
    rw [hS]
    nlinarith [sq_nonneg N]
  have hbound : (-lam) * S ≤ 2 * N := by
    apply (mul_le_mul_iff_left₀ hSp).mp
    calc
      (-lam) * S * S = (-lam) * S ^ 2 := by ring
      _ ≤ (-lam) * (Q * N) := mul_le_mul_of_nonneg_left hCQ (neg_nonneg.mpr hneg)
      _ = ((-lam) * Q) * N := by ring
      _ ≤ 2 * S * N := mul_le_mul_of_nonneg_right hR hN.le
      _ = 2 * N * S := by ring
  have h := (mul_le_mul_of_nonneg_left hSbound (neg_nonneg.mpr hneg)).trans hbound
  have h₂ : (-lam) * N ^ 2 * N ≤ 12 * N := by nlinarith
  exact (le_div_iff₀ (sq_pos_of_pos hN)).mpr ((mul_le_mul_iff_left₀ hN).mp h₂)

lemma coordinate_bound (n : ℕ) (lam : ℝ) (v : Fin (n + 1) → ℂ)
    (hv : secondDifference n *ᵥ v = (lam : ℂ) • v) (hnorm : (∑ i, ‖v i‖ ^ 2) = 1)
    (hneg : lam ≤ 0) : ‖v 0‖ ≤ (-lam) * Real.sqrt ((n : ℝ) + 1) := by
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  let w : Fin (n + 1) → ℂ := fun i => (n : ℂ) + 1 - i.val
  have hw : secondDifference n *ᵥ w = fun i => if i = 0 then -((n : ℂ) + 2) else 0 :=
    laplacian_weight n
  have hdot := Matrix.dotProduct_transpose_mulVec (secondDifference n) w v
  rw [symmetric_transpose n, hv, hw] at hdot
  have hpair : (lam : ℂ) * (∑ i, w i * v i) = -((n : ℂ) + 2) * v 0 := by
    calc
      _ = w ⬝ᵥ ((lam : ℂ) • v) := by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [hdot]
        simp only [dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq']
        simp [mul_comm]
  have hwt (i : Fin (n + 1)) : ‖w i‖ ≤ N := by
    have hi : (i.val : ℝ) ≤ N := by
      rw [show N = ((n + 1 : ℕ) : ℝ) by simp [N]]
      exact_mod_cast (Nat.le_of_lt i.isLt)
    have hw' : w i = Complex.ofReal (N - (i.val : ℝ)) := by dsimp [w, N]; push_cast; rfl
    calc
      ‖w i‖ = ‖Complex.ofReal (N - (i.val : ℝ))‖ := congrArg norm hw'
      _ = N - (i.val : ℝ) := (Complex.norm_real _).trans
        (Real.norm_of_nonneg (sub_nonneg.mpr hi))
      _ ≤ N := sub_le_self _ (by positivity)
  have hsum : (∑ i, ‖v i‖) ≤ Real.sqrt N := by
    simpa [N, Nat.cast_add, hnorm] using
      Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (n + 1))) (fun _ => 1) (fun i => ‖v i‖)
  have hnormsum : ‖∑ i, w i * v i‖ ≤ N * Real.sqrt N := by
    calc
      _ ≤ ∑ i, ‖w i * v i‖ := norm_sum_le _ _
      _ ≤ ∑ i, N * ‖v i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hwt i) (norm_nonneg _)
      _ = N * (∑ i, ‖v i‖) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hN.le
  have hbound : (N + 1) * ‖v 0‖ ≤ (-lam) * (N * Real.sqrt N) := by
    calc
      _ = ‖-((n : ℂ) + 2) * v 0‖ := by
        have hcast : ((n : ℂ) + 2) = ((N + 1 : ℝ) : ℂ) := by
          dsimp [N]
          push_cast
          ring
        rw [norm_mul, norm_neg, hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ = ‖(lam : ℂ) * (∑ i, w i * v i)‖ := congrArg norm hpair.symm
      _ = (-lam) * ‖∑ i, w i * v i‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hneg]
      _ ≤ _ := mul_le_mul_of_nonneg_left hnormsum (neg_nonneg.mpr hneg)
  apply (mul_le_mul_iff_right₀ hN).mp
  calc
    N * ‖v 0‖ ≤ (N + 1) * ‖v 0‖ := by gcongr; linarith
    _ ≤ (-lam) * (N * Real.sqrt N) := hbound
    _ = N * ((-lam) * Real.sqrt N) := by ring

end SolPB336997

theorem OMA.solution : type_of% @OMA.S_mo_336997.main := by
  refine ⟨12, by norm_num, ?_⟩
  intro n lam v hlam hv hnorm
  have hneg := SolPB336997.top_nonpositive n lam v hv hnorm
  have hsize := SolPB336997.top_size n lam hlam hneg
  have hcoordinate := SolPB336997.coordinate_bound n lam v hv hnorm hneg
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  change ‖v 0‖ ≤ 12 / (N * Real.sqrt N)
  calc
    ‖v 0‖ ≤ (-lam) * Real.sqrt N := hcoordinate
    _ ≤ (12 / N ^ 2) * Real.sqrt N := mul_le_mul_of_nonneg_right hsize hsqrt.le
    _ = 12 / (N * Real.sqrt N) := by
      field_simp [hN.ne', hsqrt.ne']
      nlinarith [Real.sq_sqrt hN.le]
