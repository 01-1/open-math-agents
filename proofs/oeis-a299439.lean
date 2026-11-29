import OMAStatements.S_oeis_a299439

-- 4, 1452 and 4352 ones have product 5808 and sum 5808, so 1452 already represents and 4354 is not least.
open OMA.S_oeis_a299439 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a299439.main) := fun h => by
  have := h.1.2 (show Represents 1452 4354 from ⟨fun j => if j.1 = 0 then 4 else if j.1 = 1 then 1452 else 1,
    fun j => by dsimp only; split_ifs <;> omega, by rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]; simp⟩)
  omega
