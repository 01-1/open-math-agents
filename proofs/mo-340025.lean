import OMAStatements.S_mo_340025

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OMA.X_mo_340025

private abbrev pairedSpace {ι X : Type} (l r : ι → ℝ → X) : MeasurableSpace X where
  MeasurableSet' s := ∃ E : Set ℝ, E.Countable ∧
    ∀ i x, x ∉ E → (l i x ∈ s ↔ r i x ∈ s)
  measurableSet_empty := ⟨∅, countable_empty, by simp⟩
  measurableSet_compl := by
    rintro s ⟨E, hc, h⟩
    exact ⟨E, hc, fun i x hx => not_congr (h i x hx)⟩
  measurableSet_iUnion := by
    intro S hS
    choose E hE h using hS
    refine ⟨⋃ n, E n, countable_iUnion hE, fun i x hx => ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun n => h n i x (fun hxn => hx (mem_iUnion.mpr ⟨n, hxn⟩))

private abbrev mX : MeasurableSpace (ℝ × Bool) :=
  pairedSpace (fun (_ : Unit) x => (x, false)) (fun _ x => (x, true))

private theorem ratCut (q : ℚ) : MeasurableSet (Iio (q : ℝ)) := measurableSet_Iio

private theorem noJointDensity :
    ∃ (A X : Type) (mA : MeasurableSpace A) (mX : MeasurableSpace X),
      letI := mA
      letI := mX
      ∃ ν μ : Kernel A X, IsMarkovKernel ν ∧ IsMarkovKernel μ ∧
        (∀ a, ν a ≪ μ a) ∧ ¬ OMA.S_mo_340025.JointDensity ν μ := by
  classical
  refine ⟨ℝ, ℝ × Bool, ⊤, mX, ?_⟩
  letI : MeasurableSpace ℝ := ⊤
  letI : MeasurableSpace (ℝ × Bool) := mX
  letI : MeasurableSingletonClass (ℝ × Bool) :=
    ⟨fun p => by
      refine ⟨{p.1}, countable_singleton _, fun _ x hx => ?_⟩
      have hxp : x ≠ p.1 := by simpa using hx
      rcases p with ⟨z,b⟩
      simp_all⟩
  let ν : Kernel ℝ (ℝ × Bool) :=
    ⟨fun a => Measure.dirac (a, false), fun _ _ => trivial⟩
  let μ : Kernel ℝ (ℝ × Bool) :=
    ⟨fun a => (2⁻¹ : ℝ≥0∞) • (Measure.dirac (a, false) + Measure.dirac (a, true)),
      fun _ _ => trivial⟩
  refine ⟨ν, μ, ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.dirac _))⟩,
    ⟨fun a => ⟨?_⟩⟩, ?_, ?_⟩
  · change (((2 : ℝ≥0∞)⁻¹) • (Measure.dirac (a, false) + Measure.dirac (a, true))) univ = 1
    simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul, measure_univ, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  · intro a s hs
    change (((2 : ℝ≥0∞)⁻¹) • (Measure.dirac (a, false) + Measure.dirac (a, true))) s = 0 at hs
    have he := (mul_eq_zero.mp (by simpa [Measure.smul_apply, smul_eq_mul] using hs :
      (2 : ℝ≥0∞)⁻¹ * ((Measure.dirac (a, false) + Measure.dirac (a, true)) s) = 0))
    have hs' := he.resolve_left (by simp)
    change Measure.dirac (a, false) s = 0
    rw [Measure.add_apply] at hs'
    exact (add_eq_zero.mp hs').1
  · intro ⟨f, hf, _, hd⟩
    let M := pairedSpace (fun (a : ℝ) x => (a, (x, false))) (fun a x => (a, (x, true)))
    have hle : MeasurableSpace.comap Prod.fst ⊤ ⊔ MeasurableSpace.comap Prod.snd mX ≤ M := by
      apply sup_le
      · rintro s ⟨u, hu, rfl⟩
        exact ⟨∅, countable_empty, fun _ _ _ => Iff.rfl⟩
      · rintro s ⟨u, hu, rfl⟩
        obtain ⟨E, hc, h⟩ := hu
        exact ⟨E, hc, fun _ x hx => h () x hx⟩
    have hfRat (q : ℚ) : ∃ E : Set ℝ, E.Countable ∧
        ∀ a x, x ∉ E → (f (a, (x, false)) < (q : ℝ) ↔ f (a, (x, true)) < (q : ℝ)) :=
      hle (f ⁻¹' Iio (q : ℝ)) (hf (ratCut q))
    choose E hE he using hfRat
    have hall : (⋃ q, E q).Countable := countable_iUnion hE
    have hne : (⋃ q, E q) ≠ univ := fun h => not_countable_univ (h ▸ hall)
    obtain ⟨a, ha⟩ := (ne_univ_iff_exists_notMem _).mp hne
    have hiff (q : ℚ) := he q a a (fun hap => ha (mem_iUnion.mpr ⟨q, hap⟩))
    have hsame : f (a, (a, false)) = f (a, (a, true)) := by
      apply le_antisymm
      · by_contra! h
        obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h
        exact (not_lt_of_gt hq₂) ((hiff q).mpr hq₁)
      · by_contra! h
        obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h
        exact (not_lt_of_gt hq₂) ((hiff q).mp hq₁)
    have singletonIntegral (b : Bool) :
        (∫⁻ x in ({(a, b)} : Set (ℝ × Bool)), ENNReal.ofReal (f (a, x)) ∂μ a) =
          (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (f (a, (a, b))) := by
      change ∫⁻ x, ENNReal.ofReal (f (a, x)) ∂
        ((((2 : ℝ≥0∞)⁻¹) • (Measure.dirac (a, false) + Measure.dirac (a, true))).restrict _) = _
      rw [Measure.restrict_smul, Measure.restrict_add, lintegral_smul_measure, lintegral_add_measure]
      cases b <;> simp [restrict_dirac, lintegral_dirac, smul_eq_mul]
    have hfalse := hd a ({(a, false)} : Set (ℝ × Bool)) (measurableSet_singleton _)
    have htrue := hd a ({(a, true)} : Set (ℝ × Bool)) (measurableSet_singleton _)
    rw [singletonIntegral false] at hfalse
    rw [singletonIntegral true] at htrue
    rw [hsame] at hfalse
    have h₁ : ν a ({(a, false)} : Set (ℝ × Bool)) = 1 := by
      change Measure.dirac (a, false) ({(a, false)} : Set (ℝ × Bool)) = 1
      simp
    have h₀ : ν a ({(a, true)} : Set (ℝ × Bool)) = 0 := by
      change Measure.dirac (a, false) ({(a, true)} : Set (ℝ × Bool)) = 0
      simp
    exact one_ne_zero (h₁.symm.trans (hfalse.symm.trans (htrue.trans h₀)))

end OMA.X_mo_340025

theorem OMA.solution : type_of% @OMA.S_mo_340025.main := by
  constructor
  · intro A X _ _ _ ν μ _ _ h
    refine ⟨fun p => (ν.rnDeriv μ p.1 p.2).toReal, ?_, fun _ => ENNReal.toReal_nonneg, ?_⟩
    · exact ENNReal.measurable_toReal.comp (ν.measurable_rnDeriv μ)
    · intro a s hs
      rw [← Kernel.setLIntegral_rnDeriv (h a) hs]
      apply setLIntegral_congr_fun_ae hs
      filter_upwards [ν.rnDeriv_ne_top μ (a := a)] with x hx _
      exact ENNReal.ofReal_toReal hx
  · exact OMA.X_mo_340025.noJointDensity
