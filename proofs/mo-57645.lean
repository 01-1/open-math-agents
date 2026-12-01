import OMAStatements.S_mo_57645

open MeasureTheory
open scoped MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_57645.main := by
  intro G X Y _ _ _ _ P _ hact I hImeas hImax hcomp
  refine ⟨?_, ?_⟩
  · intro g h
    have hmap : ∀ k : G, Measure.map I (OMA.S_mo_57645.ShiftFamily P k) = Measure.map I P := by
      intro k
      unfold OMA.S_mo_57645.ShiftFamily
      rw [Measure.map_map hImeas (hact k)]
      congr 1
      funext x
      exact hImax.1 k x
    rw [hmap g, hmap h]
  · intro Z _ _ S hSmeas hSanc
    have hprob : ∀ g : G, IsProbabilityMeasure (OMA.S_mo_57645.ShiftFamily P g) :=
      fun g => Measure.isProbabilityMeasure_map (hact g).aemeasurable
    obtain ⟨e, he_meas, he_inj⟩ :=
      MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Z
    let ind : Bool → ℝ := fun b => if b then 1 else 0
    have hind_meas : Measurable ind := measurable_of_countable ind
    let f : ℕ → X → ℝ := fun n x => ind (e (S x) n)
    have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n =>
      hind_meas.comp ((measurable_pi_apply n).comp (he_meas.comp hSmeas))
    have hf_int : ∀ n : ℕ, ∀ g : G, Integrable (f n) (OMA.S_mo_57645.ShiftFamily P g) := by
      intro n g
      haveI := hprob g
      refine Integrable.of_bound (hf_meas n).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
      change ‖ind (e (S x) n)‖ ≤ 1
      dsimp [ind]
      split_ifs <;> norm_num
    let c : ℕ → ℝ := fun n => ∫ x, f n x ∂OMA.S_mo_57645.ShiftFamily P (1 : G)
    have hf_exp : ∀ n : ℕ, ∀ g : G,
        ∫ x, f n x ∂OMA.S_mo_57645.ShiftFamily P g = c n := by
      intro n g
      have hg_meas : StronglyMeasurable (fun z : Z => ind (e z n)) :=
        (hind_meas.comp ((measurable_pi_apply n).comp he_meas)).stronglyMeasurable
      change ∫ x, (fun z => ind (e z n)) (S x) ∂OMA.S_mo_57645.ShiftFamily P g =
        ∫ x, (fun z => ind (e z n)) (S x) ∂OMA.S_mo_57645.ShiftFamily P (1 : G)
      rw [← integral_map hSmeas.aemeasurable hg_meas.aestronglyMeasurable,
        ← integral_map hSmeas.aemeasurable hg_meas.aestronglyMeasurable, hSanc g (1 : G)]
    have hf_ae : ∀ n : ℕ, ∀ g : G, f n =ᵐ[OMA.S_mo_57645.ShiftFamily P g] (fun _ => c n) :=
      fun n => hcomp (f n) (c n) (hf_int n) (hf_exp n)
    haveI := hprob (1 : G)
    have hae_one : ∀ᵐ x ∂OMA.S_mo_57645.ShiftFamily P (1 : G), ∀ n : ℕ, f n x = c n :=
      ae_all_iff.mpr fun n => (hf_ae n (1 : G) : ∀ᵐ x ∂_, f n x = c n)
    obtain ⟨x₀, hx₀⟩ := hae_one.exists
    refine ⟨fun _ => S x₀, measurable_const, fun g => ?_⟩
    have hae_g : ∀ᵐ x ∂OMA.S_mo_57645.ShiftFamily P g, ∀ n : ℕ, f n x = c n :=
      ae_all_iff.mpr fun n => (hf_ae n g : ∀ᵐ x ∂_, f n x = c n)
    filter_upwards [hae_g] with x hx
    apply he_inj
    funext n
    have hfn : ind (e (S x) n) = ind (e (S x₀) n) := (hx n).trans (hx₀ n).symm
    cases h1 : e (S x) n <;> cases h2 : e (S x₀) n <;> simp_all [ind]
