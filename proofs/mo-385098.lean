import OMAStatements.S_mo_385098
import Mathlib

open OMA.S_mo_385098

private theorem obj_one (D : Matrix (Fin 1) (Fin 1) ℂ) : objective D = ‖D 0 0‖ ^ 2 := by
  have h := (Matrix.isHermitian_mul_conjTranspose_self D).trace_eq_sum_eigenvalues
  have hu : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  unfold objective
  simp only [hu, Finset.sup'_singleton]
  apply Complex.ofReal_inj.mp
  rw [Complex.sq_norm, ← Complex.mul_conj]
  simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one] using h.symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385098.main) := by
  intro h
  obtain ⟨X,hX,hmin⟩ := h 1 1 1 1 1 1
  let x := X 0 0
  have hx : ‖x‖ < 1 := hX 0 0
  let y : ℂ := (x - 1) / 2
  let Y : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => y
  have hy : feasible Y := by
    intro i j
    change ‖(x - 1) / (2 : ℂ)‖ < 1
    rw [norm_div]
    have ht := norm_sub_le x (1 : ℂ)
    norm_num at ht ⊢
    linarith
  have hm := hmin Y hy
  simp only [Matrix.one_mul, Matrix.mul_one, obj_one, Matrix.add_apply, Matrix.one_apply_eq] at hm
  change ‖1 + x‖ ^ 2 ≤ ‖1 + y‖ ^ 2 at hm
  have hid : 1 + y = (1 + x) / 2 := by dsimp [y]; ring
  rw [hid, norm_div] at hm
  norm_num at hm
  have hn : 1 + x ≠ 0 := by
    intro he
    have : x = -1 := by linear_combination he
    rw [this] at hx
    norm_num at hx
  have hp := norm_pos_iff.mpr hn
  nlinarith [sq_pos_of_pos hp]
