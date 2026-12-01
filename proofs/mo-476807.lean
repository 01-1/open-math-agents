import OMAStatements.S_mo_476807
import Mathlib

-- Disproof: in SL(3, C) with S = {0}, T = {1}, C fixes the first coordinate line and A the third,
-- so A * C never sends the first line onto the third; the antidiagonal matrix wit does.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_476807
open OMA.S_mo_476807

/-- The witness in `SL(3, ℂ)`: it sends the first coordinate line to the third one. -/
noncomputable def wit : Matrix.SpecialLinearGroup (Fin 3) ℂ :=
  ⟨!![0, 0, 1; 0, 1, 0; -1, 0, 0], by simp [Matrix.det_fin_three]⟩

theorem solution : ¬ (∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (S T : Set ℕ),
    (∀ k : ℕ, k + 1 < n → k ∈ S ∨ k ∈ T) →
    ∀ g : Matrix.SpecialLinearGroup (Fin n) K,
      ∃ A ∈ oppParabolic K n S, ∃ C ∈ stdParabolic K n T, g = A * C) := by
  intro h
  obtain ⟨A, hA, C, hC, hg⟩ := h ℂ 3 {0} {1} (by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp) wit
  have a02 : (A : Matrix (Fin 3) (Fin 3) ℂ) 0 2 = 0 :=
    hA 0 2 (by decide) ⟨1, by decide, by decide, by simp⟩
  have a12 : (A : Matrix (Fin 3) (Fin 3) ℂ) 1 2 = 0 :=
    hA 1 2 (by decide) ⟨1, by decide, by decide, by simp⟩
  have c10 : (C : Matrix (Fin 3) (Fin 3) ℂ) 1 0 = 0 :=
    hC 1 0 (by decide) ⟨0, by decide, by decide, by simp⟩
  have c20 : (C : Matrix (Fin 3) (Fin 3) ℂ) 2 0 = 0 :=
    hC 2 0 (by decide) ⟨0, by decide, by decide, by simp⟩
  have hM : (wit : Matrix (Fin 3) (Fin 3) ℂ) =
      (A : Matrix (Fin 3) (Fin 3) ℂ) * (C : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [hg, Matrix.SpecialLinearGroup.coe_mul]
  have key : ∀ i : Fin 3, (wit : Matrix (Fin 3) (Fin 3) ℂ) i 0 =
      (A : Matrix (Fin 3) (Fin 3) ℂ) i 0 * (C : Matrix (Fin 3) (Fin 3) ℂ) 0 0 := by
    intro i
    rw [hM, Matrix.mul_apply, Fin.sum_univ_three, c10, c20]
    ring
  have k0 : (A : Matrix (Fin 3) (Fin 3) ℂ) 0 0 * (C : Matrix (Fin 3) (Fin 3) ℂ) 0 0 = 0 := by
    rw [← key 0]; simp [wit]
  have k1 : (A : Matrix (Fin 3) (Fin 3) ℂ) 1 0 * (C : Matrix (Fin 3) (Fin 3) ℂ) 0 0 = 0 := by
    rw [← key 1]; simp [wit]
  have k2 : (A : Matrix (Fin 3) (Fin 3) ℂ) 2 0 * (C : Matrix (Fin 3) (Fin 3) ℂ) 0 0 = -1 := by
    rw [← key 2]; simp [wit]
  have hc : (C : Matrix (Fin 3) (Fin 3) ℂ) 0 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at k2
    norm_num at k2
  have a00 : (A : Matrix (Fin 3) (Fin 3) ℂ) 0 0 = 0 :=
    (mul_eq_zero.mp k0).resolve_right hc
  have a10 : (A : Matrix (Fin 3) (Fin 3) ℂ) 1 0 = 0 :=
    (mul_eq_zero.mp k1).resolve_right hc
  have hdet := Matrix.SpecialLinearGroup.det_coe A
  rw [Matrix.det_fin_three, a00, a10, a02, a12] at hdet
  norm_num at hdet

end OMA.P_mo_476807

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476807.main) := OMA.P_mo_476807.solution
