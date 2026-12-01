import OMAStatements.S_mo_195070
import Mathlib

-- Proof by explicit integer point sets for n = 6, 7, 8 (found by search), every disc
-- membership decided by norm_num over all ordered pairs.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_195070
open OMA.S_mo_195070

/-- Six points: every disc with diameter on two of them holds at most three of them. -/
def p6 : Fin 6 → ℝ × ℝ
  | 0 => (22, 5)
  | 1 => (-16, 4)
  | 2 => (-15, 17)
  | 3 => (-7, -22)
  | 4 => (5, -16)
  | 5 => (11, 12)

/-- Seven points: every disc with diameter on two of them holds at most four of them. -/
def p7 : Fin 7 → ℝ × ℝ
  | 0 => (19, -12)
  | 1 => (-14, -20)
  | 2 => (-16, -8)
  | 3 => (-13, 5)
  | 4 => (8, 17)
  | 5 => (-3, 22)
  | 6 => (19, -4)

/-- Eight points: every disc with diameter on two of them holds at most four of them. -/
def p8 : Fin 8 → ℝ × ℝ
  | 0 => (96, 64)
  | 1 => (-93, 73)
  | 2 => (73, -8)
  | 3 => (-5, -114)
  | 4 => (-37, -88)
  | 5 => (89, 29)
  | 6 => (-69, -40)
  | 7 => (-55, 84)

lemma a6 : Achieves 6 3 := by
  refine ⟨p6, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [p6, Prod.ext_iff] at h ⊢ <;> norm_num at h
  · intro i j hij
    rw [Finset.card_filter, Fin.sum_univ_six]
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [InDiamDisc, p6]

lemma a7 : Achieves 7 4 := by
  refine ⟨p7, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [p7, Prod.ext_iff] at h ⊢ <;> norm_num at h
  · intro i j hij
    rw [Finset.card_filter, Fin.sum_univ_seven]
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [InDiamDisc, p7]

lemma a8 : Achieves 8 4 := by
  refine ⟨p8, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [p8, Prod.ext_iff] at h ⊢ <;> norm_num at h
  · intro i j hij
    rw [Finset.card_filter, Fin.sum_univ_eight]
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [InDiamDisc, p8]

theorem solution : Achieves 6 3 ∧ Achieves 7 4 ∧ Achieves 8 4 := ⟨a6, a7, a8⟩

end OMA.P_mo_195070


theorem OMA.solution : type_of% @OMA.S_mo_195070.main := OMA.P_mo_195070.solution
