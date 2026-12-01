import OMAStatements.S_mo_396525

/-!
# Birkhoff-von Neumann with the Caratheodory bound

Source: https://mathoverflow.net/questions/396525
-/

theorem OMA.solution : type_of% @OMA.S_mo_396525.main := by
  intro n M hpos hrow hcol
  rcases n with _ | m
  · refine ⟨1, fun _ => 1, fun _ => 1, ?_, fun _ => zero_le_one, by simp, Subsingleton.elim _ _⟩
    norm_num
  · have hM_ds : M ∈ doublyStochastic ℝ (Fin (m + 1)) :=
      mem_doublyStochastic_iff_sum.mpr ⟨hpos, hrow, hcol⟩
    have hM_hull : M ∈ convexHull ℝ {σ.permMatrix ℝ | σ : Equiv.Perm (Fin (m + 1))} := by
      rwa [← doublyStochastic_eq_convexHull_permMatrix]
    obtain ⟨ι, hι, z, w, hz_range, hz_indep, hw_pos, hw_sum, hw_eq⟩ :=
      eq_pos_convex_span_of_mem_convexHull hM_hull
    classical
    have hz_row : ∀ a i, ∑ j, z a i j = 1 := by
      intro a i
      obtain ⟨σ, hσ⟩ := hz_range ⟨a, rfl⟩
      rw [← hσ]
      exact sum_row_of_mem_doublyStochastic permMatrix_mem_doublyStochastic i
    have hz_col : ∀ a j, ∑ i, z a i j = 1 := by
      intro a j
      obtain ⟨σ, hσ⟩ := hz_range ⟨a, rfl⟩
      rw [← hσ]
      exact sum_col_of_mem_doublyStochastic permMatrix_mem_doublyStochastic j
    have hcard_le : Fintype.card ι ≤ m ^ 2 + 1 := by
      rcases isEmpty_or_nonempty ι with h_empty | ⟨⟨i₀⟩⟩
      · simp
      · have hli : LinearIndependent ℝ (fun i : {i : ι // i ≠ i₀} => z i.1 - z i₀) := by
          simpa [vsub_eq_sub] using
            (affineIndependent_iff_linearIndependent_vsub ℝ z i₀).mp hz_indep
        let restrict : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ →ₗ[ℝ]
            Matrix (Fin m) (Fin m) ℝ :=
          { toFun := fun A i j => A i.castSucc j.castSucc
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hli_res :
            LinearIndependent ℝ (fun i : {i : ι // i ≠ i₀} => restrict (z i.1 - z i₀)) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := ∑ i, c i • (z i.1 - z i₀)
          have hA_res : restrict A = 0 := by
            simp only [A, map_sum, map_smul]
            exact hc
          have hA_row : ∀ r, ∑ s, A r s = 0 := by
            intro r
            simp only [A, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, hz_row, hz_row, sub_self, mul_zero]
          have hA_col : ∀ s, ∑ r, A r s = 0 := by
            intro s
            simp only [A, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, hz_col, hz_col, sub_self, mul_zero]
          have hA_top : ∀ r s : Fin m, A r.castSucc s.castSucc = 0 := fun r s =>
            congr_fun (congr_fun hA_res r) s
          have hA_last_col : ∀ r : Fin m, A r.castSucc (Fin.last m) = 0 := by
            intro r
            have h := hA_row r.castSucc
            rw [Fin.sum_univ_castSucc] at h
            simpa [hA_top] using h
          have hA_last_row : ∀ s : Fin m, A (Fin.last m) s.castSucc = 0 := by
            intro s
            have h := hA_col s.castSucc
            rw [Fin.sum_univ_castSucc] at h
            simpa [hA_top] using h
          have hA_corner : A (Fin.last m) (Fin.last m) = 0 := by
            have h := hA_row (Fin.last m)
            rw [Fin.sum_univ_castSucc] at h
            simpa [hA_last_row] using h
          have hA_zero : A = 0 := by
            ext r s
            refine Fin.lastCases ?_ (fun r' => ?_) r
            · refine Fin.lastCases hA_corner (fun s' => hA_last_row s') s
            · refine Fin.lastCases (hA_last_col r') (fun s' => hA_top r' s') s
          exact (Fintype.linearIndependent_iff.mp hli) c hA_zero
        have hfin := hli_res.fintype_card_le_finrank
        rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one, ← sq] at hfin
        have hsub : Fintype.card {i : ι // i ≠ i₀} = Fintype.card ι - 1 := by
          simp [Fintype.card_subtype_compl]
        have hpos_card : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
        omega
    let k := Fintype.card ι
    let e : ι ≃ Fin k := Fintype.equivFin ι
    choose σ hσ using fun a => hz_range ⟨a, rfl⟩
    refine ⟨k, fun i => w (e.symm i), fun i => σ (e.symm i), ?_, ?_, ?_, ?_⟩
    · have : (k : ℤ) ≤ (m : ℤ) ^ 2 + 1 := by exact_mod_cast hcard_le
      simpa [Nat.cast_add, Nat.cast_one] using this
    · exact fun i => (hw_pos (e.symm i)).le
    · rw [Equiv.sum_comp e.symm w, hw_sum]
    · simp only [hσ]
      rw [Equiv.sum_comp e.symm (fun a => w a • z a), hw_eq]
