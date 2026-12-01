import OMAStatements.S_mo_286347
import Mathlib

/-!
# Proof of mo-286347

We exhibit an injective ring homomorphism from the integral domain `Polynomial ℤ` into
`Matrix (Fin 2) (Fin 2) (Polynomial ℤ)` whose image contains a non-diagonal matrix.
Specifically, we map a polynomial `p` to the upper-triangular matrix `!![p, p'; 0, p]`
where `p' = Polynomial.derivative p`. The Leibniz rule guarantees multiplicativity,
the `(0, 0)` entry yields injectivity, and the image of `Polynomial.X` has `(0, 1)` entry `1 ≠ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_286347.main := by
  let f : Polynomial ℤ →+* Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
    { toFun := fun p => !![p, Polynomial.derivative p; 0, p]
      map_one' := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      map_mul' := fun p q => by
        ext i j
        fin_cases i <;> fin_cases j <;>
          (simp [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.derivative_mul]; try ring)
      map_zero' := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      map_add' := fun p q => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp }
  refine ⟨Polynomial ℤ, inferInstance, inferInstance, 2, f, ?_, Polynomial.X, ?_⟩
  · intro p q h
    have h00 := congr_fun (congr_fun h 0) 0
    simpa [f] using h00
  · intro hdiag
    have h01 : f Polynomial.X 0 1 = 0 := hdiag (by decide)
    simp [f] at h01
