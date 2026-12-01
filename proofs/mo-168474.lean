import OMAStatements.S_mo_168474

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_168474.main := by
  intro n hn
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  let v (i : Fin n) : ℤ := (if i = a then -1 else 0) + (if i = b then 1 else 0)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro h
    have he := congrFun h a
    simpa [v, hab] using he
  · intro i
    by_cases ha : i = a
    · subst i
      simp [v, hab]
    · by_cases hb : i = b <;> simp [v, ha, hb, Ne.symm hab]
  · intro _
    simp [v, sum_add_distrib]
