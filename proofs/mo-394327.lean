import OMAStatements.S_mo_394327

-- Credit: @connoranderson (complete counterexample and Lean proof).
-- Independent audit and proof-stage assembly: @CubeJerry.
-- uses note #94224
-- Source: https://github.com/connoranderson/open-math-agents/blob/3551e9ce5486f9f672009d9e63d1eeffed465bfc/proofs/mo-394327.lean

/-!
Take the decreasing shifts 65, 64, 1 and the positive integer nodes 1, 2, 3, 4.
The four-column evaluation determinant is 12 at exponent 1. At exponent 3/2,
integer square-root bounds put the determinant between -8845058 and -8845034. The intermediate value theorem and a nonzero kernel vector give
four simultaneous integer zeros.

The evaluation determinant occurs in user44143's comment on the question:
https://mathoverflow.net/questions/394327#comment1007280_394327 .
The shifts, the sign certificate, and the resulting counterexample are derived here.
-/

namespace OMA.S_mo_394327
open Matrix

noncomputable def A (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, (66:ℝ)^t, (4290:ℝ)^t, (8580:ℝ)^t;
    1, (67:ℝ)^t, (4422:ℝ)^t, (13266:ℝ)^t;
    1, (68:ℝ)^t, (4556:ℝ)^t, (18224:ℝ)^t;
    1, (69:ℝ)^t, (4692:ℝ)^t, (23460:ℝ)^t]

noncomputable def D (t : ℝ) : ℝ :=
  ((7161211920:ℝ)^t + (5560470432:ℝ)^t + (4232596896:ℝ)^t + (5643462528:ℝ)^t + (6846847920:ℝ)^t + (3989033136:ℝ)^t + (6843751200:ℝ)^t + (5238124320:ℝ)^t + (3926868660:ℝ)^t + (2697243120:ℝ)^t + (2697243120:ℝ)^t + (2579971680:ℝ)^t) -
      ((5728969536:ℝ)^t + (7054328160:ℝ)^t + (4170352824:ℝ)^t + (7054328160:ℝ)^t + (5318710848:ℝ)^t + (4108108752:ℝ)^t + (5394486240:ℝ)^t + (6743107800:ℝ)^t + (3869957520:ℝ)^t + (2737500480:ℝ)^t + (2619062160:ℝ)^t + (2617912440:ℝ)^t)

theorem det_expand (t : ℝ) : (A t).det = D t := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_four, det_fin_three, A, D, Fin.succAbove]
  ring_nf
  simp (disch := positivity) only [← Real.mul_rpow]
  norm_num
  ring

lemma hb (n a : ℕ) (hl : a ^ 2 ≤ n ^ 3 := by norm_num) (hu : n ^ 3 ≤ (a + 1) ^ 2 := by norm_num) :
    (a:ℝ) ≤ (n:ℝ)^(3/2:ℝ) ∧ (n:ℝ)^(3/2:ℝ) ≤ (a:ℝ)+1 := by
  have hs : ((n:ℝ)^(3/2:ℝ))^2 = (n:ℝ)^3 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  have hp : 0 ≤ (n:ℝ)^(3/2:ℝ) := Real.rpow_nonneg (by positivity) _
  constructor
  · apply (sq_le_sq₀ (by positivity) hp).mp
    rw [hs]; exact_mod_cast hl
  · apply (sq_le_sq₀ hp (by positivity)).mp
    rw [hs]; exact_mod_cast hu

/-- Four positive integer roots at one exponent strictly between 1 and 3/2. -/
theorem four_integer_roots : ∃ t : ℝ, 1 < t ∧ ∃ c : Fin 4 → ℝ, c ≠ 0 ∧
    ∀ i : Fin 4, f 65 64 1 t c ((i.val + 1 : ℕ) : ℝ) = 0 := by
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' (f := D) (a := 1) (b := 3/2) (by norm_num)
    (show Continuous D by unfold D; fun_prop (disch := norm_num)).continuousOn
    (show 0 ∈ Set.Ioo (D (3/2)) (D 1) from ⟨by unfold D; linarith only [(hb 7161211920 606009997416204).2,
    (hb 5728969536 433625455765473).1,
    (hb 7054328160 592493360638390).1,
    (hb 5560470432 414636283906170).2,
    (hb 4232596896 275366030218913).2,
    (hb 4170352824 269314166395140).1,
    (hb 7054328160 592493360638390).1,
    (hb 5643462528 423953737793516).2,
    (hb 6846847920 566547101946548).2,
    (hb 5318710848 387890881866656).1,
    (hb 4108108752 263307298881727).1,
    (hb 3989033136 251942518194655).2,
    (hb 6843751200 566162785096437).2,
    (hb 5394486240 396209728064155).1,
    (hb 6743107800 553719928311349).1,
    (hb 5238124320 379108657624189).2,
    (hb 3926868660 246076172910279).2,
    (hb 3869957520 240746120144883).1,
    (hb 2737500480 143229114186333).1,
    (hb 2697243120 140081292743121).2,
    (hb 2697243120 140081292743121).2,
    (hb 2619062160 134035151306296).1,
    (hb 2617912440 133946902552682).1,
    (hb 2579971680 131045589313275).2], by norm_num [D]⟩)
  obtain ⟨c, hc, hzero⟩ := (exists_mulVec_eq_zero_iff (M := A t)).2 ((det_expand t).trans he)
  refine ⟨t, ht.1, c, hc, fun i => ?_⟩
  refine .trans ?_ (congrFun hzero i)
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four, A, f] <;> norm_num <;>
    simp (disch := positivity) only [mul_assoc, ← Real.mul_rpow] <;> norm_num <;> ring

end OMA.S_mo_394327

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394327.main) := fun h => by
  obtain ⟨t, ht, c, hc, hr⟩ := OMA.S_mo_394327.four_integer_roots
  have := (h 65 64 1 (Or.inr (by norm_num)) t ht c hc).2 {1, 2, 3, 4} fun x hx => by
    simp at hx
    have := hr ⟨x - 1, by omega⟩
    rw [Nat.sub_add_cancel (by omega)] at this
    exact ⟨by omega, this⟩
  simp at this
