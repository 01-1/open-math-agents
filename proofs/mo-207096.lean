import OMAStatements.S_mo_207096
import Mathlib

open OMA.S_mo_207096
open scoped Pointwise

private theorem orthant_add {n : ℕ} :
    (Set.Ici 0 : Set (Fin n → ℚ)) + Set.Ici 0 = Set.Ici 0 := by
  ext v
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact Set.mem_Ici.mpr (add_nonneg (Set.mem_Ici.mp hx) (Set.mem_Ici.mp hy))
  · intro hv
    exact Set.mem_add.mpr ⟨v, hv, 0, Set.mem_Ici.mpr le_rfl, add_zero v⟩

private theorem np_add {n : ℕ} (A B : Set (Fin n → ℚ)) : NP (A+B) = NP A + NP B := by
  unfold NP
  rw [convexHull_add]
  conv_lhs => rhs; rw [← orthant_add]
  ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_207096.main := by
  intros
  simp only [np_add]
