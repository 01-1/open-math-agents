import OMAStatements.S_mo_283176
import Mathlib
open OMA.S_mo_283176

theorem OMA.solution : type_of% @OMA.S_mo_283176.main := by
  classical
  intro n k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  let q := fun b : Bool => if b = true then (1 : ℚ) else 0
  change _ ≤ Nat.card {A : Matrix (Fin (k+d)) (Fin (k+d)) Bool // (A.map q).rank = k}
  cases k with
  | zero =>
    simp only [Nat.zero_mul, pow_zero]
    let Z : Matrix (Fin (0+d)) (Fin (0+d)) Bool := fun _ _ => false
    have hz : Z.map q = 0 := by ext; rfl
    have : Nonempty {A : Matrix (Fin (0+d)) (Fin (0+d)) Bool // (A.map q).rank = 0} := ⟨Z, by simp [hz]⟩
    exact Nat.card_pos_iff.mpr ⟨this, inferInstance⟩
  | succ k =>
    let r : Fin (k+1+d) → Fin (k+1) := Fin.addCases id (fun _ => 0)
    let B (X : Fin (k+1) → Fin d → Bool) : Matrix (Fin (k+1)) (Fin (k+1+d)) Bool := fun i => Fin.addCases (fun j => decide (i=j)) (X i)
    let A (X : Fin (k+1) → Fin d → Bool) := (B X).submatrix r id
    have hr (X : Fin (k+1) → Fin d → Bool) : ((A X).map q).rank = k+1 := by
      have h1 : ((A X).map q).submatrix (Fin.castAdd d) (Fin.castAdd d) = 1 := by
        ext i j
        change q (B X (r (Fin.castAdd d i)) (Fin.castAdd d j)) = (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℚ) i j
        simp [B, r, q, Fin.addCases_left, Matrix.one_apply]
      apply le_antisymm
      · have h := ((B X).map q).rank_submatrix_le r id
        exact h.trans (by simpa using ((B X).map q).rank_le_card_height)
      · have h := ((A X).map q).rank_submatrix_le (Fin.castAdd d) (Fin.castAdd d)
        simpa [h1, Matrix.rank_one] using h
    let F := fun X => (⟨A X, hr X⟩ : {M : Matrix (Fin (k+1+d)) (Fin (k+1+d)) Bool // (M.map q).rank = k+1})
    have hi : Function.Injective F := by
      intro X Y h
      funext i j
      have e := congrArg (fun m => (Subtype.val m) (Fin.castAdd d i) (Fin.natAdd (k+1) j)) h
      change B X (r (Fin.castAdd d i)) (Fin.natAdd (k+1) j) = B Y (r (Fin.castAdd d i)) (Fin.natAdd (k+1) j) at e
      simpa [B, r] using e
    have h := Fintype.card_le_of_injective F hi
    rw [Nat.card_eq_fintype_card]
    simpa [Fintype.card_fun, ← pow_mul, Nat.mul_comm] using h
