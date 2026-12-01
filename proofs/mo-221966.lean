import OMAStatements.S_mo_221966
import Mathlib
open OMA.S_mo_221966
private theorem recDet {R : Type*} [CommRing R] (h : ℕ → R) (n : ℕ) (p : Fin (n+3) → ℕ) : (jt h p).det = h (p 1-p 0) * (jt h (fun i : Fin (n+2) => p i.succ)).det - (jt h (merge p)).det := by
  have a : (jt h p).submatrix (0 : Fin (n+2)).succAbove Fin.succ = jt h (fun i : Fin (n+2) => p i.succ) := by ext i j; simp [Matrix.submatrix,jt,Fin.succ_le_succ_iff]
  have b : (jt h p).submatrix (1 : Fin (n+2)).succAbove Fin.succ = jt h (merge p) := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [Matrix.submatrix,jt,merge]
    · rw [Matrix.submatrix_apply, show (1 : Fin (n+2)) = (0 : Fin (n+1)).succ from rfl, Fin.succ_succAbove_succ,Fin.zero_succAbove]
      simp [jt,merge,Fin.succ_le_succ_iff]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, a]
  change _ + (_ * _ * ((jt h p).submatrix (1 : Fin (n+2)).succAbove Fin.succ).det + _) = _
  rw [b]
  simp [jt,Fin.succ_ne_zero,sub_eq_add_neg]

private theorem splitSum {R : Type*} [CommRing R] {α : Type} [Fintype α] (f : Bool × α → R) : (∑ x, f x) = (∑ i, f (true,i)) + ∑ i, f (false,i) := by rw [Fintype.sum_prod_type,Fintype.sum_bool]

theorem OMA.solution : type_of% @OMA.S_mo_221966.main := by
  intro R inst h n p hp
  clear hp
  induction n with
  | zero => change (jt h p).det = ∑ _ : PUnit, h (p 1-p 0); simp [jt]
  | succ n ih =>
    rw [recDet, ih (fun i : Fin (n+2) => p i.succ), ih (merge p)]
    apply Eq.trans _ (splitSum (α := Cuts n) (term h (n+1) p)).symm
    simp [term,Finset.mul_sum,sub_eq_add_neg]
