import OMAStatements.S_mo_206710
import Mathlib
open MeasureTheory ProbabilityTheory
open scoped BigOperators
theorem OMA.solution : type_of% @OMA.S_mo_206710.main := by
  intro Ω _ P _ n m hn hm X law ind v ε δ t hv ht hd
  classical
  dsimp only
  let A := fun (i : Fin n) (j : Fin m) => {w | t ≤ |X w i j|}
  have hA : ∀ i j, P (A i j) = (gaussianReal 0 1) {z : ℝ | t ≤ |z|} := by
    intro i j
    rw [← (law i j).map_eq, Measure.map_apply_of_aemeasurable (law i j).aemeasurable (measurableSet_le measurable_const measurable_abs)]
    rfl
  have hu : P (⋃ i, ⋃ j, A i j) ≤ ∑ _i : Fin n, ∑ _j : Fin m, (gaussianReal 0 1) {z : ℝ | t ≤ |z|} := by
    refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simpa only [hA] using measure_iUnion_fintype_le P (A i)
  have cover (S : Set Ω) (h : ∀ w ∈ S, (∀ i j, |X w i j| ≤ t) → False) : P S ≤ P (⋃ i, ⋃ j, A i j) := by
    apply measure_mono
    intro w hw
    by_contra hh
    apply h w hw
    intro i j
    exact le_of_not_ge (fun h' => hh (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, h'⟩⟩))
  have hv' (j : Fin m) : |v j| ≤ ε := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => v k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j))).trans hv
  constructor
  · intro h
    apply le_trans (cover _ ?_) hu
    intro w hw hx
    change δ ≤ Real.sqrt _ at hw
    have row (i : Fin n) : |(X w).mulVec v i| ≤ (m : ℝ) * (t * ε) := by
      change |∑ j, X w i j * v j| ≤ _
      refine (Finset.abs_sum_le_sum_abs (fun j : Fin m => X w i j * v j) Finset.univ).trans ?_
      calc
        _ ≤ ∑ _j : Fin m, t * ε := Finset.sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul (hx i j) (hv' j) (abs_nonneg _) ht
        _ = _ := by simp
    have sumle : (∑ i, ((X w).mulVec v i)^2) ≤ (n : ℝ) * ((m : ℝ) * (t * ε)) ^ 2 := by
      calc
        _ ≤ ∑ _i : Fin n, ((m : ℝ) * (t * ε))^2 := Finset.sum_le_sum fun i _ => by simpa using pow_le_pow_left₀ (abs_nonneg _) (row i) 2
        _ = _ := by simp
    exact (not_lt_of_ge hw) ((Real.sqrt_lt' hd).mpr (sumle.trans_lt h))
  · intro h
    apply le_trans (cover _ ?_) hu
    rintro w ⟨i,j,hw⟩ hx
    have gram : |((X w).transpose * X w) i j| ≤ (n : ℝ) * t^2 := by
      rw [Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs (fun k : Fin n => X w k i * X w k j) Finset.univ).trans ?_
      calc
        _ ≤ ∑ _k : Fin n, t^2 := Finset.sum_le_sum fun k _ => by rw [abs_mul, pow_two]; exact mul_le_mul (hx k i) (hx k j) (abs_nonneg _) ht
        _ = _ := by simp
    have diag : |((n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) i j| ≤ n := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have q := (abs_sub _ _).trans (add_le_add gram diag)
    change δ ≤ |(_ : ℝ) - _| at hw
    linarith
