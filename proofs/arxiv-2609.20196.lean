import OMAStatements.S_arxiv_2609_20196

namespace OMA.S_arxiv_2609_20196.Aux

open OMA.S_arxiv_2609_20196

lemma coord_apply (i k : ℕ) : ((coord i).val : ℕ → ℂ) k = if k = i then 1 else 0 := rfl

lemma norm_sum_coord_le (N M : ℕ) :
    ‖(∑ j ∈ Finset.range M, coord (N + j) : c00)‖ ≤ 1 := by
  change ‖((∑ j ∈ Finset.range M, coord (N + j) : c00) : BoundedContinuousFunction ℕ ℂ)‖ ≤ 1
  rw [BoundedContinuousFunction.norm_le zero_le_one]
  intro k
  rw [Submodule.coe_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
  have h1 : ∀ j ∈ Finset.range M,
      ((coord (N + j) : BoundedContinuousFunction ℕ ℂ) : ℕ → ℂ) k =
        if k = N + j then 1 else 0 := fun j _ => coord_apply (N + j) k
  rw [Finset.sum_congr rfl h1, Finset.sum_boole]
  have hc : ((Finset.range M).filter (fun j => k = N + j)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter] at ha hb
    omega
  rw [Complex.norm_natCast]
  exact_mod_cast hc

end OMA.S_arxiv_2609_20196.Aux

open OMA.S_arxiv_2609_20196 OMA.S_arxiv_2609_20196.Aux in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20196.main := by
  intro X f D hbox hperm hhol x hx c ⟨N, hN⟩ i hi
  obtain ⟨r, hr, hball⟩ := hbox x hx
  have hD := (hhol x hx).2
  have hdir : ∀ v : c00, HasDerivAt (fun t : ℂ => f (perturb x (t • v))) (D x v) 0 := by
    intro v
    have hl : HasDerivAt (fun t : ℂ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    have := hD.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
    simpa [Function.comp_def] using this
  have hsmall : ∀ v : c00, ∀ᶠ t in nhds (0 : ℂ), ‖t • v‖ < r := by
    intro v
    have ht : Filter.Tendsto (fun t : ℂ => t • v) (nhds 0) (nhds 0) := by
      have := (Filter.tendsto_id (x := nhds (0 : ℂ))).smul_const v
      rw [zero_smul] at this
      exact this
    filter_upwards [ht (Metric.ball_mem_nhds 0 hr)] with t ht
    exact mem_ball_zero_iff.mp ht
  have hsymm : ∀ j, x j = c → D x (coord j) = D x (coord i) := by
    intro j hj
    have heq : (fun t : ℂ => f (perturb x (t • coord j))) =ᶠ[nhds 0]
        (fun t => f (perturb x (t • coord i))) := by
      filter_upwards [hsmall (coord i)] with t ht
      have hy := hball _ ht
      have hfin : Set.Finite {k | Equiv.swap i j k ≠ k} := by
        refine (Set.toFinite ({i, j} : Set ℕ)).subset ?_
        intro k hk
        simp only [Set.mem_setOf_eq] at hk
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        by_contra hcon
        push Not at hcon
        exact hk (Equiv.swap_apply_of_ne_of_ne hcon.1 hcon.2)
      obtain ⟨-, hf⟩ := hperm _ hy (Equiv.swap i j) hfin
      have hcomp : perturb x (t • coord i) ∘ Equiv.swap i j = perturb x (t • coord j) := by
        funext k
        simp only [Function.comp_apply, perturb, Submodule.coe_smul,
          BoundedContinuousFunction.coe_smul, smul_eq_mul]
        rw [coord_apply, coord_apply]
        rcases eq_or_ne k i with rfl | hki
        · rw [Equiv.swap_apply_left]
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj, Ne.symm hkj, hi, hj]
        · rcases eq_or_ne k j with rfl | hkj
          · rw [Equiv.swap_apply_right]; simp [hki, hi, hj]
          · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]; simp [hki, hkj]
      show f (perturb x (t • coord j)) = f (perturb x (t • coord i))
      rw [← hcomp]
      exact hf
    exact (hdir (coord j)).unique ((hdir (coord i)).congr_of_eventuallyEq heq)
  by_contra ha
  have hapos : 0 < ‖D x (coord i)‖ := norm_pos_iff.mpr ha
  obtain ⟨M, hM⟩ := exists_nat_gt (‖D x‖ / ‖D x (coord i)‖)
  have hval : D x (∑ j ∈ Finset.range M, coord (N + j)) = (M : ℂ) * D x (coord i) := by
    rw [map_sum]
    rw [Finset.sum_congr rfl (fun j _ => hsymm (N + j) (hN (N + j) (Nat.le_add_right N j)))]
    simp
  have hbound := (D x).le_opNorm (∑ j ∈ Finset.range M, coord (N + j))
  rw [hval, norm_mul, Complex.norm_natCast] at hbound
  have h2 : ‖D x‖ * ‖(∑ j ∈ Finset.range M, coord (N + j) : c00)‖ ≤ ‖D x‖ :=
    mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) (norm_sum_coord_le N M)
  have h3 : (M : ℝ) * ‖D x (coord i)‖ ≤ ‖D x‖ := hbound.trans h2
  rw [div_lt_iff₀ hapos] at hM
  linarith
