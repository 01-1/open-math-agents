import OMAStatements.S_mo_25053

namespace OMA.X_mo_25053

open OMA.S_mo_25053 Filter Topology

private theorem converge (a : AddCircle (1 : ℝ)) (ha : a + a + a = 0)
    (f : AddCircle (1 : ℝ) → ℝ) (x : AddCircle (1 : ℝ)) :
    ∃ L : ℝ, Tendsto (fun n => (T a (a + a))^[n] f x) atTop (𝓝 L) := by
  let avg := fun y => (f y + f (y + a) + f (y + (a + a))) / 3
  have h₁ (y : AddCircle (1 : ℝ)) : y + a + (a + a) = y := by
    simpa [add_assoc] using congrArg (y + ·) ha
  have h₂ (y : AddCircle (1 : ℝ)) : y + (a + a) + a = y := by
    rw [add_assoc y (a + a) a, ha, add_zero]
  have h₃ (y : AddCircle (1 : ℝ)) : y + (a + a) + (a + a) = y + a := by
    rw [← add_assoc, h₂]
  have havg₁ (y : AddCircle (1 : ℝ)) : avg (y + a) = avg y := by
    dsimp [avg]
    rw [h₁, add_assoc y a a]
    ring
  have havg₂ (y : AddCircle (1 : ℝ)) : avg (y + (a + a)) = avg y := by
    rw [← add_assoc, havg₁, havg₁]
  have hIter (n : ℕ) (y : AddCircle (1 : ℝ)) :
      (T a (a + a))^[n] f y = avg y + (- (1 / 2 : ℝ)) ^ n * (f y - avg y) := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', T, ih, ih, havg₁, havg₂, pow_succ]
      dsimp [avg]
      ring
  refine ⟨avg x, ?_⟩
  simp_rw [hIter]
  have hz : Tendsto (fun n : ℕ => (- (1 / 2 : ℝ)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  simpa using tendsto_const_nhds.add (hz.mul_const (f x - avg x))

theorem result : ¬ (type_of% @OMA.S_mo_25053.main) := by
  intro h
  let a : AddCircle (1 : ℝ) := ((1 / 3 : ℝ) : AddCircle (1 : ℝ))
  have ha : a + a + a = 0 := by
    dsimp [a]
    rw [← AddCircle.coe_add, ← AddCircle.coe_add]
    convert AddCircle.coe_period (1 : ℝ) using 2 <;> norm_num
  have hrat : ∃ q : ℚ, a - (a + a) = ((q : ℝ) : AddCircle (1 : ℝ)) := by
    refine ⟨-(1 / 3), ?_⟩
    dsimp [a]
    rw [← AddCircle.coe_add, ← AddCircle.coe_sub]
    push_cast
    congr 1
    ring
  obtain ⟨f, _, hf⟩ := h 2 (by decide) a (a + a) hrat
  exact hf (Filter.Eventually.of_forall (converge a ha f))

end OMA.X_mo_25053

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25053.main) := by
  exact OMA.X_mo_25053.result
