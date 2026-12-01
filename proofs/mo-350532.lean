import OMAStatements.S_mo_350532

namespace OMA.X_mo_350532

open Polynomial PowerSeries

private theorem exists_series :
    ∃ f : ℚ⟦X⟧, ∀ p q : ℚ[X], q ≠ 0 →
      (p : ℚ⟦X⟧) ≠ (q : ℚ⟦X⟧) * f := by
  classical
  let ofSet (s : Set ℕ) : ℚ⟦X⟧ :=
    PowerSeries.mk fun i => if i ∈ s then 1 else 0
  have hinj : Function.Injective ofSet := by
    intro s t h
    ext i
    have hc := congrArg (PowerSeries.coeff i) h
    change PowerSeries.coeff i (PowerSeries.mk _) = PowerSeries.coeff i (PowerSeries.mk _) at hc
    simp only [PowerSeries.coeff_mk] at hc
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all
  have hu : Uncountable ℚ⟦X⟧ := by
    let : Uncountable (Set ℕ) := ⟨fun hc => by
      obtain ⟨g, hg⟩ := hc.exists_injective_nat'
      exact Function.cantor_injective g hg⟩
    exact hinj.uncountable
  let coeffs (p : ℚ[X]) : ℕ →₀ ℚ := p.toFinsupp.coeff
  have hcfs : Function.Injective coeffs := fun _ _ h => Polynomial.toFinsupp_injective (by ext i; exact congrFun (congrArg DFunLike.coe h) i)
  let : Countable ℚ[X] := hcfs.countable
  by_contra h
  push Not at h
  let g (pq : ℚ[X] × ℚ[X]) : ℚ⟦X⟧ :=
    if h' : ∃ f : ℚ⟦X⟧, pq.2 ≠ 0 ∧ (pq.1 : ℚ⟦X⟧) = (pq.2 : ℚ⟦X⟧) * f
    then Classical.choose h' else 0
  apply not_surjective_countable_uncountable g
  intro f
  obtain ⟨p, q, hq, hp⟩ := h f
  refine ⟨(p, q), ?_⟩
  have hex : ∃ t : ℚ⟦X⟧, q ≠ 0 ∧ (p : ℚ⟦X⟧) = (q : ℚ⟦X⟧) * t :=
    ⟨f, hq, hp⟩
  have hc : (q : ℚ⟦X⟧) ≠ 0 := fun hz => hq ((Polynomial.coe_eq_zero_iff (R := ℚ)).mp hz)
  change (if h' : ∃ t : ℚ⟦X⟧, q ≠ 0 ∧ (p : ℚ⟦X⟧) = (q : ℚ⟦X⟧) * t
    then Classical.choose h' else 0) = f
  rw [dif_pos hex]
  exact mul_left_cancel₀ hc ((Classical.choose_spec hex).2.symm.trans hp)

end OMA.X_mo_350532

open Polynomial PowerSeries Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350532.main) := by
  intro h
  obtain ⟨f, hf⟩ := OMA.X_mo_350532.exists_series
  let A : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧ := !![1, -f; 0, 0]
  have hpoly (v : Fin 2 → ℚ[X]) (hv : A.mulVec (fun i => (v i : ℚ⟦X⟧)) = 0) : v = 0 := by
    have hrow := congrFun hv 0
    have hmul : (v 0 : ℚ⟦X⟧) = (v 1 : ℚ⟦X⟧) * f := by
      have hz : (v 0 : ℚ⟦X⟧) + -f * (v 1 : ℚ⟦X⟧) = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A] using hrow
      rw [neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hz
      rw [hz, mul_comm]
    have h1 : v 1 = 0 := by
      by_contra hn
      exact hf _ _ hn hmul
    have h0 : v 0 = 0 := (Polynomial.coe_eq_zero_iff (R := ℚ)).mp (by simpa [h1] using hmul)
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have hk : A.mulVec ![f, 1] = 0 := by
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A]
  have hz := congrFun (h ℚ 2 A hpoly ![f, 1] hk) 1
  exact one_ne_zero hz
