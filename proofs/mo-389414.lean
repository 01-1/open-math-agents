import OMAStatements.S_mo_389414

open OMA.S_mo_389414
open scoped BigOperators

private lemma rootQ_ne_zero : rootQ ≠ 0 := RatFunc.X_ne_zero

private lemma ladder_zero_of_lt (n k : ℕ) (out inp : Index n) (h : inp < out) :
    ladderEntry n k out inp = 0 := by
  obtain ⟨⟨i, j⟩, rfl⟩ : ∃ p, toLex p = inp := ⟨ofLex inp, rfl⟩
  obtain ⟨⟨i', j'⟩, rfl⟩ : ∃ p, toLex p = out := ⟨ofLex out, rfl⟩
  simp only [ladderEntry, ofLex_toLex]
  split_ifs with hc
  · exfalso
    obtain ⟨h1, h2⟩ := hc
    rcases Prod.Lex.lt_iff.mp h with h3 | ⟨h3, h4⟩
    · change i < i' at h3
      rw [Fin.lt_def] at h3
      omega
    · change i = i' at h3
      change j < j' at h4
      subst h3
      have hk : k = 0 := by omega
      subst hk
      rw [Fin.lt_def] at h4
      omega
  · exact if_neg hc

private lemma ladder_diag (n k : ℕ) (x : Index n) :
    ladderEntry n k x x = if k = 0 then 1 else 0 := by
  obtain ⟨⟨i, j⟩, rfl⟩ : ∃ p, toLex p = x := ⟨ofLex x, rfl⟩
  simp only [ladderEntry, ofLex_toLex]
  by_cases hk : k = 0
  · subst hk
    have hc : ((i : ℕ) + 0 = i ∧ (j : ℕ) + 0 = j) := by simp
    rw [if_pos rfl]
    refine (if_pos hc).trans ?_
    simp [qFactorial]
  · have hc : ¬((i : ℕ) + k = i ∧ (j : ℕ) + k = j) := by omega
    rw [if_neg hk]
    exact if_neg hc

private lemma weight_sum (n : ℕ) : ∑ i : Fin (n + 1), weight n i = 0 := by
  simp only [weight]
  rw [Fin.sum_univ_eq_sum_range (fun i => (n : ℤ) - 2 * (i : ℤ)) (n + 1)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h := Finset.sum_range_id_mul_two (n + 1)
  have h' : ((∑ i ∈ Finset.range (n + 1), i : ℕ) : ℤ) * 2 = ((n + 1) * n : ℕ) := by
    exact_mod_cast h
  push_cast at h'
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  linarith

private lemma prod_zpow_eq {ι : Type*} (u : Coeffˣ) (s : Finset ι) (f : ι → ℤ) :
    ∏ x ∈ s, u ^ f x = u ^ (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

theorem OMA.solution : type_of% @OMA.S_mo_389414.main := by
  intro n
  have htri : (rMatrix n).BlockTriangular id := by
    intro out inp h
    simp only [id] at h
    simp only [rMatrix]
    rw [Finset.sum_eq_zero (fun k _ => ladder_zero_of_lt n k out inp h), mul_zero]
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ∀ x : Index n, rMatrix n x x =
      rootQ ^ (weight n (ofLex x).1 * weight n (ofLex x).2) := by
    intro x
    simp only [rMatrix, ladder_diag]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) 0 (fun _ => (1 : Coeff))]
    simp
  simp only [hdiag]
  set u : Coeffˣ := Units.mk0 rootQ rootQ_ne_zero
  have hu : ∀ z : ℤ, rootQ ^ z = ((u ^ z : Coeffˣ) : Coeff) := by
    intro z
    rw [Units.val_zpow_eq_zpow_val]
    rfl
  simp only [hu]
  rw [← Units.coe_prod, prod_zpow_eq]
  have hsum : ∑ x : Index n, weight n (ofLex x).1 * weight n (ofLex x).2 = 0 := by
    rw [← (Equiv.sum_comp toLex _)]
    simp only [ofLex_toLex]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, weight_sum, mul_zero, Finset.sum_const_zero]
  rw [hsum, zpow_zero, Units.val_one]
