import OMAStatements.S_mo_436713
import Mathlib

open OMA.S_mo_436713

private theorem goodMul {n : ℕ} {b : Fin n → ℕ} {M N : Mat n}
    (hM : Good b M) (hN : Good b N) : Good b (M * N) := by
  refine ⟨hM.1.mul hN.1, ?_⟩
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_nonneg
  intro k _
  rcases lt_trichotomy (b k) (b i) with hl | he | hg
  · simp [hM.1 hl]
  · exact mul_nonneg (hM.2 i k he.symm) (hN.2 k j (he.trans hij))
  · have h : b j < b k := hij ▸ hg
    simp [hN.1 h]

theorem OMA.solution : type_of% @OMA.S_mo_436713.main := by
  intro n m hn hm A h w
  obtain ⟨P, b, hb⟩ := h
  have hw : Good b ((P : Mat n) * (w.map A).prod * ↑P⁻¹) := by
    induction w with
    | nil =>
      simp only [List.map_nil, List.prod_nil, mul_one, Units.mul_inv]
      constructor
      · intro i j hij
        apply Matrix.one_apply_ne
        intro e
        subst j
        exact lt_irrefl _ hij
      · intro i j _
        simp [Matrix.one_apply]; split <;> norm_num
    | cons s w ih =>
      simpa [mul_assoc] using goodMul (hb s) ih
  have ht : 0 ≤ ((P : Mat n) * (w.map A).prod * ↑P⁻¹).trace :=
    Finset.sum_nonneg (fun i _ => hw.2 i i rfl)
  rwa [Matrix.trace_mul_cycle, Units.inv_mul, one_mul] at ht
