import OMAStatements.S_mo_275186

open OMA.S_mo_275186
open scoped BigOperators Matrix

namespace OMA.X_mo_275186

private instance rowDecidable {w : ℕ} (a h b : Mask w) : Decidable (rowOK a h b) := by
  unfold rowOK
  infer_instance

private def rowSplit (w h : ℕ) (a : Mask w) :
    {f : Rows w (h + 1) // independent (h + 1) a f} ≃
      (Σ b : Mask w, {s : Mask w // rowOK a s b} × {f : Rows w h // independent h b f}) where
  toFun f := ⟨(f.val 0).2, ⟨(f.val 0).1, f.property.1⟩, ⟨Fin.tail f.val, f.property.2⟩⟩
  invFun := fun ⟨b, s, f⟩ =>
    ⟨Fin.cons (s.val, b) f.val, by simpa [independent] using And.intro s.property f.property⟩
  left_inv := by
    intro f
    apply Subtype.ext
    exact Fin.cons_self_tail f.val
  right_inv := by
    rintro ⟨b, s, f⟩
    rfl

private theorem transferCount (w h : ℕ) (a : Mask w) :
    Nat.card {f : Rows w h // independent h a f} = (transfer w ^ h) a ∅ := by
  induction h generalizing a with
  | zero =>
    by_cases ha : a = ∅
    · subst a
      have : Unique {f : Rows w 0 // independent 0 ∅ f} :=
        uniqueOfSubsingleton ⟨Fin.elim0, rfl⟩
      simp
    · have : IsEmpty {f : Rows w 0 // independent 0 a f} := ⟨fun f => ha f.property⟩
      simp [ha]
  | succ h ih =>
    rw [Nat.card_congr (rowSplit w h a), Nat.card_sigma, pow_succ', Matrix.mul_apply]
    simp only [Nat.card_prod, ih, transfer]

private def checkedTransfer (a b : Mask 4) : ℕ :=
  (Finset.univ.filter (fun s => rowOK a s b)).card

private theorem checkedTransfer_eq (a b : Mask 4) :
    checkedTransfer a b = transfer 4 a b := by
  simp [checkedTransfer, transfer, Nat.card_eq_fintype_card, Fintype.card_subtype]

private def maskCode (a : Mask 4) : ℕ := ∑ i ∈ a, 2 ^ i.val

private def entries : List (List ℕ) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [5, 3, 2, 2, 2, 1, 1, 1, 3, 2, 1, 1, 2, 1, 1, 1],
   [71, 32, 27, 17, 27, 11, 13, 8, 32, 15, 11, 7, 17, 7, 8, 5],
   [823, 407, 315, 218, 315, 141, 150, 103, 407, 209, 141, 98, 218, 98, 103, 71],
   [10012, 4840, 3848, 2586, 3848, 1686, 1846, 1230, 4840, 2426, 1686, 1138, 2586, 1138, 1230, 823],
   [120465, 58608, 46228, 31298, 46228, 20386, 22118, 14852, 58608, 29566, 20386, 13860, 31298, 13860, 14852, 10012],
   [1453535, 705949, 558092, 377064, 558092, 245687, 267247, 179073, 705949, 355504, 245687, 166693, 377064, 166693, 179073, 120465]]

private def vector (h : ℕ) (a : Mask 4) : ℕ :=
  (entries.getD h []).getD (maskCode a) 0

private theorem vector_zero : ∀ a : Mask 4, vector 0 a = if a = ∅ then 1 else 0 := by
  decide

private theorem vector_succ : ∀ h : Fin 6, ∀ a : Mask 4,
    vector (h.val + 1) a = ∑ b, checkedTransfer a b * vector h.val b := by
  decide

private theorem vector_eq (h : ℕ) (hh : h ≤ 6) (a : Mask 4) :
    vector h a = (transfer 4 ^ h) a ∅ := by
  induction h generalizing a with
  | zero => simp [vector_zero, Matrix.one_apply]
  | succ h ih =>
    rw [vector_succ ⟨h, by omega⟩, pow_succ', Matrix.mul_apply]
    simp_rw [checkedTransfer_eq, ih (by omega)]

end OMA.X_mo_275186

theorem OMA.solution : type_of% @OMA.S_mo_275186.main := by
  constructor
  · intro w h
    exact OMA.X_mo_275186.transferCount w h ∅
  · rw [OMA.X_mo_275186.transferCount, ← OMA.X_mo_275186.vector_eq 6 (by decide)]
    decide
