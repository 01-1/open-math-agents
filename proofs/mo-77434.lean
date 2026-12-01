import OMAStatements.S_mo_77434

open OMA.S_mo_77434

theorem OMA.solution : type_of% @OMA.S_mo_77434.main := by
  intro a d b e f g x y z w c s u v hl hr h₁ h₂
  dsimp only
  rw [h₁, h₂]
  have hcross : crossBlock x y z w c s u v = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
    calc
      crossBlock x y z w c s u v =
          (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) * (c ^ 2 + s ^ 2) * (u ^ 2 + v ^ 2) := by
        unfold crossBlock
        ring
      _ = _ := by rw [hl, hr, mul_one, mul_one]
  rw [hcross]
  ring
