import OMAStatements.S_mo_95937

-- Copositivity criterion from alex o.'s source comment, formalized by @etaubman
-- (companion to PR #21335) and @cclyles (PR #25586).
-- Coordinate vectors give the diagonal test; Q i j <= a follows from PSD on e_i - e_j.

open Matrix OMA.S_mo_95937

theorem OMA.solution : type_of% @OMA.S_mo_95937.main := fun n Q a hQ _ =>
  ⟨fun h i => by simpa [mulVec, dotProduct, Pi.single_apply] using h (Pi.single i 1) (by simp [Pi.single_apply, ite_nonneg]),
   fun hd x hx => by
    unfold dotProduct mulVec
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (Finset.sum_nonneg fun j _ => mul_nonneg (sub_nonneg.2 (by
      have h := hQ.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
      have := hQ.isHermitian.apply i j
      simp [mulVec_sub, sub_dotProduct, dotProduct_sub] at h this
      linarith [hd i, hd j])) (hx j))⟩
