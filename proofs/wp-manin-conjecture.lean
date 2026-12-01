import OMAStatements.S_wp_manin_conjecture

open MvPolynomial Filter OMA.S_wp_manin_conjecture

namespace OMA

private lemma primitive_iff_of_zero {v : Fin 2 → ℤ} (h : v 0 = 0) :
    Primitive v ↔ (v 1).natAbs = 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [Primitive, huniv, h]

private lemma evalC_scale {G : MvPolynomial (Fin 2) ℚ} {e : ℕ}
    (hG : G.IsHomogeneous e) (a : ℂ) (z : Fin 2 → ℂ) :
    evalC G (fun i => a * z i) = a ^ e * evalC G z := by
  have hmap := hG.map (algebraMap ℚ ℂ)
  simp only [evalC, eval_eq, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← hmap.degree_eq_sum_deg_support hs, mul_left_comm]

private lemma coordinate_density (G : MvPolynomial (Fin 2) ℚ)
    (hG : ∃ e : ℕ, G.IsHomogeneous e)
    (hvanish : ∀ v : Fin 2 → ℤ, Primitive v → evalQ (X 0) v = 0 → evalQ G v = 0)
    (z : Fin 2 → ℂ) (_ : z ≠ 0) (hz : evalC (X 0) z = 0) :
    evalC G z = 0 := by
  rcases hG with ⟨e, he⟩
  let v : Fin 2 → ℤ := ![0, 1]
  have hv : Primitive v := (primitive_iff_of_zero (by simp [v])).mpr (by simp [v])
  have hQ : evalQ G v = 0 := hvanish v hv (by simp [evalQ, v])
  have hbase : evalC G (fun i => (v i : ℂ)) = algebraMap ℚ ℂ (evalQ G v) := by
    simpa [evalC, evalQ, Function.comp_def] using
      (map_eval (algebraMap ℚ ℂ) (fun i => (v i : ℚ)) G).symm
  have hz0 : z 0 = 0 := by simpa [evalC] using hz
  have hz' : z = fun i => z 1 * (v i : ℂ) := by
    funext i
    fin_cases i <;> simp [v, hz0]
  calc
    evalC G z = evalC G (fun i => z 1 * (v i : ℂ)) := congrArg (evalC G) hz'
    _ = (z 1) ^ e * evalC G (fun i => (v i : ℂ)) := evalC_scale he _ _
    _ = 0 := by rw [hbase, hQ, map_zero, mul_zero]

private lemma evalQ_X_zero {v : Fin 2 → ℤ} (h : evalQ (X 0) v = 0) : v 0 = 0 := by
  simpa [evalQ] using h

private lemma coordinate_count_le_one (Gs : Set (MvPolynomial (Fin 2) ℚ))
    (e : ℕ) (B : ℝ) : countFn (X 0) Gs e B ≤ 1 := by
  let V := {v : Fin 2 → ℤ // Primitive v ∧ evalQ (X 0) v = 0 ∧
    (∀ g ∈ Gs, evalQ g v ≠ 0) ∧ ((maxNorm v : ℝ) ^ e ≤ B)}
  let signs : Finset ℤ := {1, -1}
  let toSign (v : V) : signs :=
    ⟨v.val 1, by
      have h := (primitive_iff_of_zero (evalQ_X_zero v.property.2.1)).mp v.property.1
      simpa [signs] using Int.natAbs_eq_iff.mp h⟩
  have hinj : Function.Injective toSign := by
    intro v w h
    apply Subtype.ext
    funext i
    fin_cases i
    · exact (evalQ_X_zero v.property.2.1).trans (evalQ_X_zero w.property.2.1).symm
    · exact congrArg Subtype.val h
  have hcard : Nat.card V ≤ 2 := by
    calc
      Nat.card V ≤ Nat.card signs := Nat.card_le_card_of_injective toSign hinj
      _ = 2 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        decide
  change (Nat.card V : ℝ) / 2 ≤ 1
  have hcardR : (Nat.card V : ℝ) ≤ 2 := by exact_mod_cast hcard
  linarith

end OMA

/-- The smooth hypersurface `X₀ = 0` in the projective line has just one rational point,
so its counting function is bounded. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_manin_conjecture.main) := by
  intro h
  obtain ⟨ρ, Gs, _, _, c, hc, hAsymptotic⟩ :=
    h 1 1 le_rfl le_rfl (X 0) (isHomogeneous_X ℚ 0)
      (fun _ _ _ => ⟨0, by simp [evalC]⟩) coordinate_density
  have hGrowth : Tendsto (fun B : ℝ => c * B * (Real.log B) ^ (ρ - 1)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ ((tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id)
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_ge_atTop (0 : ℝ)] with B hlog hB
    exact le_mul_of_one_le_right (mul_nonneg hc.le hB) (one_le_pow₀ hlog)
  have hCount := hAsymptotic.symm.tendsto_atTop hGrowth
  obtain ⟨B, hB⟩ := (hCount.eventually_ge_atTop 2).exists
  exact (by norm_num : ¬ (2 : ℝ) ≤ 1) (hB.trans (coordinate_count_le_one Gs _ B))
