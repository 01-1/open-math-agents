import OMAStatements.S_mo_354185
import Mathlib

open OMA.S_mo_354185

theorem OMA.solution : type_of% @OMA.S_mo_354185.main := by
  intro E _ _ _ f a h
  have hz : conjugate f 0 = ((-f a : ℝ) : EReal) := by
    apply le_antisymm
    · apply iSup_le
      intro x
      apply EReal.coe_le_coe
      simpa using neg_le_neg (h x)
    · unfold conjugate
      apply le_iSup_of_le a
      simp
  have lower (x : E) : (f a : EReal) ≤ biconjugate f x := by
    unfold biconjugate
    apply le_iSup_of_le (0 : E →L[ℝ] ℝ)
    rw [hz, ← EReal.coe_sub]
    simp
  have upper : biconjugate f a ≤ (f a : EReal) := by
    apply iSup_le
    intro v
    have hv : ((v a - f a : ℝ) : EReal) ≤ conjugate f v := le_iSup (fun x : E => ((v x - f x : ℝ) : EReal)) a
    calc
      (v a : EReal) - conjugate f v ≤ (v a : EReal) - ((v a - f a : ℝ) : EReal) := EReal.sub_le_sub le_rfl hv
      _ = (f a : EReal) := by rw [← EReal.coe_sub, sub_sub_cancel]
  exact ⟨le_antisymm upper (lower a), fun x => upper.trans (lower x)⟩
