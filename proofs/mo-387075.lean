import OMAStatements.S_mo_387075

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_387075.main := by
  intro 𝕜 _ K _ _ P Q hP_idem hP_sym hQ_idem hQ_sym
  dsimp only
  have hC_sym : ∀ x y : K, ⟪Q (P (Q x)), y⟫_𝕜 = ⟪x, Q (P (Q y))⟫_𝕜 := by
    intro x y
    rw [hQ_sym (P (Q x)) y, hP_sym (Q x) (Q y), hQ_sym x (P (Q y))]
  refine ⟨hC_sym, ⟨fun hC_idem x hx => ?_, fun hQP x => ?_⟩⟩
  · have hCx : Q (P (Q x)) = Q (P x) := by rw [hx]
    have hnorm1 : ⟪P x, P x⟫_𝕜 = ⟪Q (P x), Q (P x)⟫_𝕜 := by
      calc
        ⟪P x, P x⟫_𝕜 = ⟪P (P x), x⟫_𝕜 := (hP_sym (P x) x).symm
        _ = ⟪P x, x⟫_𝕜 := by rw [hP_idem]
        _ = ⟪P x, Q x⟫_𝕜 := by rw [hx]
        _ = ⟪Q (P x), x⟫_𝕜 := (hQ_sym (P x) x).symm
        _ = ⟪Q (P (Q x)), x⟫_𝕜 := by rw [hx]
        _ = ⟪Q (P (Q (Q (P (Q x))))), x⟫_𝕜 := by rw [hC_idem x]
        _ = ⟪Q (P (Q x)), Q (P (Q x))⟫_𝕜 := hC_sym (Q (P (Q x))) x
        _ = ⟪Q (P x), Q (P x)⟫_𝕜 := by rw [hCx]
    have hcross1 : ⟪P x, Q (P x)⟫_𝕜 = ⟪Q (P x), Q (P x)⟫_𝕜 := by
      rw [hQ_sym (P x) (Q (P x)), hQ_idem (P x)]
    have hcross2 : ⟪Q (P x), P x⟫_𝕜 = ⟪Q (P x), Q (P x)⟫_𝕜 := by
      rw [← hQ_sym (Q (P x)) (P x), hQ_idem (P x)]
    have hdiff : ⟪P x - Q (P x), P x - Q (P x)⟫_𝕜 = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hnorm1, hcross1, hcross2]
      ring
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)).symm
  · have hPQ : Q (P (Q x)) = P (Q x) := hQP (Q x) (hQ_idem x)
    rw [hQ_idem, hPQ, hP_idem, hPQ]
