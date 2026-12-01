import OMAStatements.S_mo_287928
import Mathlib
open OMA.S_mo_287928
theorem OMA.solution : type_of% @OMA.S_mo_287928.main := by
 intro A E u v x y z _ _ _ _ hxy _ _ h1 h2
 dsimp only
 constructor
 · intro h
   have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
   have hz : z = (x+y)/2 := h.symm
   rw [hz] at h1
   nlinarith
 · intro a b _
   unfold cost
   apply le_min
   · nlinarith [sq_nonneg (x+y-2*a), sq_nonneg (z-b)]
   · apply le_min
     · nlinarith [sq_nonneg (x+z-2*a), sq_nonneg (y-b)]
     · nlinarith [sq_nonneg (y+z-2*a), sq_nonneg (x-b)]
