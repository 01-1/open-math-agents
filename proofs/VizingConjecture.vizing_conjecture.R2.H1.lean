import OMAReductions.R_VizingConjecture_vizing_conjecture_R2

-- Step VizingConjecture.vizing_conjecture.R2.H1: hypothesis H1 of reduction VizingConjecture.vizing_conjecture.R2

/-! If G has no edges, each slice {b | (a,b) in D} of a minimum dominating set D of G box H dominates H, so card(alpha) * gamma(H) <= |D|, and gamma(G) <= card(alpha) (all vertices dominate). The case H edgeless is symmetric. -/

open SimpleGraph in
theorem OMA.vz_left {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (hG : ∀ a a', ¬ G.Adj a a') :
    Fintype.card α * H.dominationNumber ≤ (G □ H).dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  rw [← hcard, Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun x _ => Finset.mem_univ _), ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a _
  refine le_trans (dominationNumber_le_of_isDominating H
    ((D.filter (fun x => x.1 = a)).image Prod.snd) ?_) Finset.card_image_le
  intro b
  rcases hD (a, b) with h | ⟨⟨w, c⟩, hw, hadj⟩
  · left
    simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨(a, b), ⟨Finset.mem_coe.mp h, rfl⟩, rfl⟩
  · rw [boxProd_adj] at hadj
    rcases hadj with ⟨h1, -⟩ | ⟨h2, h3⟩
    · exact absurd h1 (hG _ _)
    · right
      refine ⟨c, ?_, h2⟩
      simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨(w, c), ⟨Finset.mem_coe.mp hw, h3.symm⟩, rfl⟩

open SimpleGraph in
theorem OMA.vz_right {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (hH : ∀ b b', ¬ H.Adj b b') :
    Fintype.card β * G.dominationNumber ≤ (G □ H).dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  rw [← hcard, Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    (fun x _ => Finset.mem_univ _), ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro b _
  refine le_trans (dominationNumber_le_of_isDominating G
    ((D.filter (fun x => x.2 = b)).image Prod.fst) ?_) Finset.card_image_le
  intro a
  rcases hD (a, b) with h | ⟨⟨w, c⟩, hw, hadj⟩
  · left
    simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨(a, b), ⟨Finset.mem_coe.mp h, rfl⟩, rfl⟩
  · rw [boxProd_adj] at hadj
    rcases hadj with ⟨h1, h3⟩ | ⟨h2, -⟩
    · right
      refine ⟨w, ?_, h1⟩
      simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨(w, c), ⟨Finset.mem_coe.mp hw, h3.symm⟩, rfl⟩
    · exact absurd h2 (hH _ _)

open SimpleGraph in
theorem OMA.vz_le_card {α : Type} [Fintype α] (G : SimpleGraph α) :
    G.dominationNumber ≤ Fintype.card α := by
  have := dominationNumber_le_of_isDominating G Finset.univ
    (fun v => Or.inl (Finset.mem_coe.mpr (Finset.mem_univ v)))
  simpa [Finset.card_univ] using this

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R2.H1 := by
  unfold OMA.R_VizingConjecture_vizing_conjecture_R2.H1
  intro α β _ _ _ _ G H h
  rcases h with hG | hH
  · exact le_trans (Nat.mul_le_mul_right _ (OMA.vz_le_card G)) (OMA.vz_left G H hG)
  · rw [Nat.mul_comm]
    exact le_trans (Nat.mul_le_mul_right _ (OMA.vz_le_card H)) (OMA.vz_right G H hH)
