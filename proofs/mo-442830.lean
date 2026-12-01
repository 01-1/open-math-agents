import OMAStatements.S_mo_442830
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442830.main := by
  intro h
  have hd : ∀ r : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (-(Complex.I * ((s ^ 2 / 2 : ℝ) : ℂ))))
      (-(Complex.I * (r : ℂ)) * Complex.exp (-(Complex.I * ((r ^ 2 / 2 : ℝ) : ℂ)))) r := by
    intro r
    have hφ : HasDerivAt (fun s : ℝ => s ^ 2 / 2) r r := by
      have := (hasDerivAt_pow 2 r).div_const 2
      first
        | simpa using this
        | (convert this using 1; norm_num)
    have h1 := hφ.ofReal_comp
    have h2 := ((h1.const_mul Complex.I).neg).cexp
    have h3 : HasDerivAt (fun s : ℝ => Complex.exp (-(Complex.I * ((s ^ 2 / 2 : ℝ) : ℂ))))
        (Complex.exp (-(Complex.I * ((r ^ 2 / 2 : ℝ) : ℂ))) * -(Complex.I * (r : ℂ))) r := h2
    exact h3.congr_deriv (mul_comm _ _)
  have key := h 1 Set.univ (fun r => !![(r : ℂ)])
    (fun t => !![Complex.exp (-(Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ)))])
    (Set.mem_univ _) ?_ ?_ ?_ ?_
  · obtain ⟨-, hlaw⟩ := key
    have h0 := congrFun (congrFun (hlaw 1 (Set.mem_univ _) 1 (Set.mem_univ _) (Set.mem_univ _)) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero] at h0
    rw [← Complex.exp_add] at h0
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h0
    have hI := congrArg Complex.im hn
    simp at hI
    norm_num at hI
    have hpi := Real.pi_gt_three
    have e : (n : ℝ) * (2 * Real.pi) = -1 := by linarith
    rcases (by omega : n ≤ -1 ∨ n = 0 ∨ 1 ≤ n) with h1 | h1 | h1
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast h1
      nlinarith
    · subst h1; simp at e
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h1
      nlinarith
  · intro r
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.conjTranspose]
  · intro t _
    have hu : (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ)))) *
        Complex.exp (-(Complex.I * ((t ^ 2 / 2 : ℝ) : ℂ))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      convert Complex.exp_zero using 2
      push_cast
      simp [map_ofNat]
    constructor
    · ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Matrix.conjTranspose]
      simpa using hu
    · ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Matrix.conjTranspose]
      rw [mul_comm]
      simpa using hu
  · ext i j
    fin_cases i; fin_cases j
    simp
  · intro t _ r _ i j
    fin_cases i; fin_cases j
    have := (hd r).hasDerivWithinAt (s := Set.uIcc 0 t)
    simp [Matrix.mul_apply]
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
