import OMAStatements.S_mo_71128
import Mathlib

open OMA.S_mo_71128

theorem OMA.solution : type_of% @OMA.S_mo_71128.main := by
  intro S M reach C D _ bound
  let H (s : S) : Set ℝ := {x | ∃ A B, Run M s A B ∧ x = C*B+D-A}
  have lower (s : S) : ∀ x ∈ H s, 0 ≤ x := by
    rintro x ⟨A,B,h,rfl⟩
    linarith [bound s A B h]
  have ne (s : S) : (H s).Nonempty := by
    obtain ⟨A,B,h⟩ := reach s
    exact ⟨_, A,B,h,rfl⟩
  refine ⟨fun s => sInf (H s) + 1, ?_, ?_⟩
  · intro s
    linarith [le_csInf (ne s) (lower s)]
  · intro s a b t h
    have key : sInf (H t) - C*b + a ≤ sInf (H s) := by
      apply le_csInf (ne s)
      rintro x ⟨A,B,p,rfl⟩
      have mem : C*(B+b)+D-(A+a) ∈ H t := ⟨_,_,Run.next p h,rfl⟩
      have q := csInf_le (show BddBelow (H t) from ⟨0, lower t⟩) mem
      linarith [mul_add C B b]
    linarith
