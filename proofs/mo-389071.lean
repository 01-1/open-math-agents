import OMAStatements.S_mo_389071

open Set Filter Metric
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_389071.main := by
  intro m a b v hv
  have hslack : ∀ᶠ x in 𝓝 v, ∀ i, inner ℝ (a i) v < b i → inner ℝ (a i) x ≤ b i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : inner ℝ (a i) v < b i
    · have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => inner ℝ (a i) x) :=
        continuous_const.inner continuous_id
      exact (hc.continuousAt.eventually_lt continuousAt_const hi).mono fun x hx _ => hx.le
    · exact Eventually.of_forall fun _ h => (hi h).elim
  obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.mp hslack
  refine ⟨ε, hε, fun r _ hr => ?_⟩
  ext x
  simp only [mem_inter_iff, mem_setOf_eq, mem_iInter]
  constructor
  · rintro ⟨hx, hs⟩
    exact ⟨hs, fun i hi => by rw [inner_sub_right, hi]; exact sub_nonpos.mpr (hx i)⟩
  · rintro ⟨hs, hx⟩
    have hb : x ∈ ball v ε := by
      rw [mem_ball, mem_sphere.mp hs]
      exact hr
    refine ⟨fun i => ?_, hs⟩
    rcases (hv i).lt_or_eq with hi | hi
    · exact hε' hb i hi
    · have hh := hx i hi
      rwa [inner_sub_right, hi, sub_nonpos] at hh
