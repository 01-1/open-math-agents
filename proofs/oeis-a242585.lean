import OMAStatements.S_oeis_a242585
import Mathlib

namespace OMA.P_oeis_a242585

open OMA.S_oeis_a242585

private lemma squareTriangular_zero : squareTriangular 0 = 1 := by
  unfold squareTriangular
  change Nat.nth isSquareTriangular 0 = 1
  rw [Nat.nth_zero]
  apply le_antisymm
  · exact Nat.sInf_le ⟨le_rfl, 1, 1, rfl, rfl⟩
  · refine le_csInf ⟨1, le_rfl, 1, 1, rfl, rfl⟩ ?_
    rintro k ⟨hk, _⟩
    exact hk

private lemma disproof_main : ¬ (type_of% @OMA.S_oeis_a242585.main) := by
  intro h
  have h0 := h 0 (by omega) (by omega)
  unfold a242585 at h0
  rw [squareTriangular_zero] at h0
  have htau : tauFun 1 = 1 := by decide
  rw [htau] at h0
  omega

end OMA.P_oeis_a242585

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a242585.main) :=
  OMA.P_oeis_a242585.disproof_main
