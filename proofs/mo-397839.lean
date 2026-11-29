import OMAStatements.S_mo_397839
import Mathlib

-- A box only constrains the color of the product, not which
-- representative in a color fiber is selected. Left projection
-- on same-colored inputs therefore need not be commutative.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397839.main) := by
  intro h
  let X := Fin 3 × Bool
  let f : X → Fin 3 := Prod.fst
  let third : Fin 3 → Fin 3 → Fin 3 :=
    fun i j =>
      if i = j then i else
      if i = 0 then (if j = 1 then 2 else 1) else
      if i = 1 then (if j = 0 then 2 else 0) else
      (if j = 0 then 1 else 0)
  let op : X → X → X :=
    fun x y => if x.1 = y.1 then x else (third x.1 y.1, false)
  have hb : OMA.S_mo_397839.IsBox f op := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact ⟨(i, false), rfl⟩
    · intro x y hxy
      rcases x with ⟨cx, bx⟩
      rcases y with ⟨cy, yb⟩
      fin_cases cx <;> fin_cases cy <;>
        simp_all [f, op, third]
    · intro x y hxy
      simp [f, op, hxy]
  have hc := h X f op hb ((0 : Fin 3), false) ((0 : Fin 3), true)
  have hne : (((0 : Fin 3), false) : X) ≠ (((0 : Fin 3), true) : X) := by decide
  exact hne (by simpa only [op, if_pos rfl] using hc)
