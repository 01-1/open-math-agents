import OMAStatements.S_mo_287471
import Mathlib
open Matrix Polynomial OMA.S_mo_287471
open scoped ComplexOrder

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287471.main) := by
  classical
  intro H
  let d : Fin 2 → Polynomial ℂ := fun _ => X ^ 2 + 1
  have ha (x : ℝ) : (atReal (1 : M 2) x).PosDef := by
    have e : atReal (1 : M 2) x = 1 := by ext i j; by_cases h : i = j <;> simp [atReal, Matrix.one_apply, h]
    rw [e]; exact PosDef.one
  have hd (x : ℝ) : (atReal (diagonal d) x).PosDef := by
    have e : atReal (diagonal d) x = diagonal (fun _ => (x : ℂ)^2+1) := by
      ext i j; by_cases h : i = j <;> simp [atReal, d, diagonal_apply, h]
    rw [e, Matrix.posDef_diagonal_iff]
    intro i
    exact_mod_cast (show 0 < x^2+1 by positivity)
  obtain ⟨U, hU⟩ := H 2 (by decide) 1 d (fun x => (ha x).isHermitian) (fun x => (hd x).isHermitian) (by
    intro x
    have a := (ha x).eigenvalues_pos
    have b := (hd x).eigenvalues_pos
    have na : OMA.S_mo_287471.neg ((ha x).isHermitian) = 0 := by
      simp [OMA.S_mo_287471.neg, fun i => not_lt_of_ge (a i).le]
    have nb : OMA.S_mo_287471.neg ((hd x).isHermitian) = 0 := by
      simp [OMA.S_mo_287471.neg, fun i => not_lt_of_ge (b i).le]
    constructor
    · simp [pos, a, b]
    · rw [na, nb])
  let f := Polynomial.evalRingHom Complex.I
  have z : (diagonal d).map f = 0 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.map_apply, diagonal_apply, h, d, f, Complex.I_sq]
  have e := congrArg (fun T : M 2 => T.map f) hU
  simp only [Matrix.map_mul, z, mul_zero, zero_mul] at e
  have k := congrFun (congrFun e 0) 0
  simpa [Matrix.map_apply, f] using k
