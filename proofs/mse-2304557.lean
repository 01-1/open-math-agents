import OMAStatements.S_mse_2304557

-- Credit: @Genbox

open OMA.S_mse_2304557

private theorem entry_eq (i j : Fin 8) :
    entry i j = if i.val + j.val ∈ ([2, 6, 7, 14] : List ℕ) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem OMA.solution : type_of% @OMA.S_mse_2304557.main := by
  intro x hx
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h : x ^ 2 = x + 1 := by rcases hx with rfl | rfl <;> nlinarith
  refine ⟨![-x, x, 0, 1, x-1, 1, 0, -1-x], ?_, ?_⟩
  · intro hv
    have hv3 := congrFun hv 3
    norm_num at hv3
  · funext i
    fin_cases i <;>
      norm_num [matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, entry_eq, Pi.smul_apply] <;>
      nlinarith
