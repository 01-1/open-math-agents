import OMAStatements.S_mo_311727
import Mathlib
open Set MeasureTheory Filter Topology OMA.S_mo_311727

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311727.main) := by
  classical
  intro h
  let A : ℝ →ₗ[ℝ] (Fin 1 → ℝ) := LinearMap.pi fun _ => LinearMap.id
  have inj : Function.Injective A := fun x y e => congrFun e 0
  have good (r : ℕ) : ∃ x ∈ grid A r, x ≠ 0 := by
    refine ⟨1, fun i => ⟨10^r, ?_⟩, one_ne_zero⟩
    change (1 : ℝ) = _
    simp
  let v : Finset ℝ := {0,1}
  have hb : convexHull ℝ (v : Set ℝ) = Icc 0 1 := by
    simpa [v, convexHull_pair, segment_eq_Icc (zero_le_one : (0:ℝ) ≤ 1)]
  let B := Icc (0:ℝ) 1
  let E := B ∩ range ((↑) : ℚ → ℝ)
  have hc : E.Countable := (countable_range _).mono inter_subset_right
  have ht := h ℝ 1 A inj good v
  dsimp only at ht
  rw [hb] at ht
  have hi : (interior B).Nonempty := by simp [B, interior_Icc]
  have lim := ht hi E inter_subset_left hc.measurableSet
  rw [hc.measure_zero volume] at lim
  simp only [ENNReal.toReal_zero, zero_div] at lim
  have ratio (r : ℕ) : (((grid A r ∩ E).ncard : ℝ) / (grid A r ∩ B).ncard) = 1 := by
    have eq : grid A r ∩ E = grid A r ∩ B := by
      ext x
      constructor
      · exact fun hx => ⟨hx.1, hx.2.1⟩
      · intro hx
        obtain ⟨a, ha⟩ := hx.1 (0 : Fin 1)
        refine ⟨hx.1, hx.2, (a : ℚ) / 10^r, ?_⟩
        change x = (a : ℝ) / 10^r at ha
        simpa using ha.symm
    have hf : (grid A r ∩ B).Finite := by
      apply ((finite_Icc (0:ℤ) (10^r)).image (fun a : ℤ => (a:ℝ)/10^r)).subset
      intro x hx
      obtain ⟨a, ha⟩ := hx.1 (0 : Fin 1)
      change x = (a : ℝ) / 10^r at ha
      refine ⟨a, ⟨?_, ?_⟩, ha.symm⟩
      · have h0 := hx.2.1
        rw [ha] at h0
        exact_mod_cast ((div_nonneg_iff.mp h0).resolve_right (by simp)).1
      · have h1 := hx.2.2
        rw [ha, div_le_iff₀ (by positivity), one_mul] at h1
        exact_mod_cast h1
    have hz : (0:ℝ) ∈ grid A r ∩ B := ⟨fun i => ⟨0, by simp [A]⟩, by simp [B]⟩
    rw [eq]
    exact div_self (by exact_mod_cast ncard_ne_zero_of_mem hz hf)
  have lim' : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    rw [← funext ratio]
    exact lim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds lim')
