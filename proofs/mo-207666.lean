import OMAStatements.S_mo_207666
import Mathlib

open OMA.S_mo_207666

theorem OMA.solution : type_of% @OMA.S_mo_207666.main := by
  intro DivS _ intersectionS pull C₃ C₄ C_E hp h₃ h₄ he
  have h34 := hp (basisDiv 0 - basisDiv 3) (basisDiv 0 - basisDiv 4)
  have h4e := hp (basisDiv 0 - basisDiv 4) (basisDiv 4)
  rw [h₃, h₄] at h34
  rw [h₄, he, map_nsmul] at h4e
  have a : intersectionY (basisDiv 0 - basisDiv 3) (basisDiv 0 - basisDiv 4) = 1 := by decide
  have b : intersectionY (basisDiv 0 - basisDiv 4) (basisDiv 4) = 1 := by decide
  rw [a] at h34
  rw [b] at h4e
  change 5 * intersectionS C₄ C_E = 25 at h4e
  constructor <;> omega
