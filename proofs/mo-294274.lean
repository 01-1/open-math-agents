import OMAStatements.S_mo_294274
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Data.Int.LeastGreatest
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Separation.Connected

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace OMA.S_mo_294274

private noncomputable def convPow {A : Type*} [AddMonoid A] [MeasurableSpace A]
    (μ : Measure A) : ℕ → Measure A
  | 0 => Measure.dirac 0
  | n + 1 => convPow μ n ∗ μ

private instance convPow_prob {A : Type*} [AddMonoid A] [MeasurableSpace A]
    [MeasurableAdd₂ A] (μ : Measure A) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (convPow μ n) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
    let := ih
    change IsProbabilityMeasure (convPow μ n ∗ μ)
    infer_instance

private lemma map_convPow {A B : Type*} [AddMonoid A] [AddMonoid B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableAdd₂ A] [MeasurableAdd₂ B]
    (f : A →+ B) (hf : Measurable f) (μ : Measure A) [IsProbabilityMeasure μ] (n : ℕ) :
    (convPow μ n).map f = convPow (μ.map f) n := by
  induction n with
  | zero => simp [convPow, Measure.map_dirac' hf]
  | succ n ih =>
    rw [convPow, convPow, Measure.map_conv_addMonoidHom f hf, ih]

private lemma convolves_iff_mconv {A : Type*} [Group A] [MeasurableSpace A]
    [MeasurableMul₂ A] (μ ν ρ : ProbabilityMeasure A) :
    Convolves μ ν ρ ↔ (μ : Measure A) ∗ₘ (ν : Measure A) = (ρ : Measure A) := by
  have hmeas : Measurable (fun x : A ↦ (ν : Measure A).map (x * ·)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    let T := (fun z : A × A ↦ z.1 * z.2) ⁻¹' s
    have ht : MeasurableSet T := measurable_mul hs
    have he (x : A) : ((ν : Measure A).map (x * ·)) s =
        ∫⁻ y, T.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂(ν : Measure A) := by
      rw [Measure.map_apply (by fun_prop) hs]
      change (ν : Measure A) (Prod.mk x ⁻¹' T) =
        ∫⁻ y, ((Prod.mk x ⁻¹' T).indicator 1) y ∂(ν : Measure A)
      have hp : MeasurableSet (Prod.mk x ⁻¹' T) := ht.preimage (by fun_prop)
      exact (lintegral_indicator_one hp).symm
    simp_rw [he]
    exact Measurable.lintegral_prod_right (measurable_one.indicator ht)
  have hb : (μ : Measure A).bind (fun x : A ↦ (ν : Measure A).map (x * ·)) =
      (μ : Measure A) ∗ₘ (ν : Measure A) := by
    ext s hs
    rw [Measure.bind_apply hs hmeas.aemeasurable, Measure.mconv,
      Measure.map_apply measurable_mul hs, Measure.prod_apply (measurable_mul hs)]
    congr with x
    rw [Measure.map_apply (by fun_prop) hs]
    rfl
  simp [Convolves, hmeas.aemeasurable, hb]

private abbrev Seqs := ℕ → ℤ

private noncomputable def average (n : ℕ) (x : Seqs) : ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (x i : ℝ)

private lemma continuous_average (n : ℕ) : Continuous (average n) := by
  unfold average
  fun_prop

private noncomputable def rationalLimit : AddSubgroup Seqs where
  carrier := {x | ∃ q : ℚ, Tendsto (fun n ↦ average n x) atTop (𝓝 (q : ℝ))}
  zero_mem' := by
    refine ⟨0, ?_⟩
    simp [average]
  add_mem' := by
    rintro x y ⟨q, hq⟩ ⟨r, hr⟩
    refine ⟨q + r, ?_⟩
    simpa [average, Finset.sum_add_distrib, mul_add] using hq.add hr
  neg_mem' := by
    rintro x ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    simpa [average, Finset.sum_neg_distrib] using hq.neg

private abbrev H := ↥rationalLimit
private abbrev G := Multiplicative H

private instance : MeasurableSpace G := inferInstanceAs (MeasurableSpace H)
private instance : BorelSpace G := inferInstanceAs (BorelSpace H)
private instance : MeasurableAdd₂ H := by
  have hm : Measurable (Subtype.val : H → Seqs) := measurable_subtype_coe
  refine ⟨?_⟩
  change Measurable (fun p : H × H ↦ (⟨(p.1 : Seqs) + p.2,
    rationalLimit.add_mem p.1.property p.2.property⟩ : H))
  exact ((hm.comp measurable_fst).add (hm.comp measurable_snd)).subtype_mk
private instance : MeasurableMul₂ G := ⟨(measurable_add :
  Measurable (fun z : H × H ↦ z.1 + z.2))⟩

private noncomputable def incl : H →+ Seqs := rationalLimit.subtype

private lemma measurable_incl : Measurable incl := continuous_subtype_val.measurable

private lemma measurable_rationalLimit : MeasurableSet (rationalLimit : Set Seqs) := by
  have heq : (rationalLimit : Set Seqs) =
      ⋃ q : ℚ, {x | Tendsto (fun n ↦ average n x) atTop (𝓝 (q : ℝ))} := by
    ext x
    simp [rationalLimit]
  rw [heq]
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_tendsto _ fun n ↦
    (continuous_average n).measurable

private noncomputable def limitQ (x : H) : ℚ := x.2.choose

private lemma tendsto_limitQ (x : H) :
    Tendsto (fun n ↦ average n x) atTop (𝓝 (limitQ x : ℝ)) := x.2.choose_spec

private noncomputable def mean : H →+ ℚ where
  toFun := limitQ
  map_zero' := by
    apply Rat.cast_injective (α := ℝ)
    have h0 : Tendsto (fun n ↦ average n (0 : H)) atTop (𝓝 0) := by
      simp [average]
    simpa using tendsto_nhds_unique (tendsto_limitQ (0 : H)) h0
  map_add' x y := by
    apply Rat.cast_injective (α := ℝ)
    apply tendsto_nhds_unique (tendsto_limitQ (x + y))
    simpa [average, Finset.sum_add_distrib, mul_add] using
      (tendsto_limitQ x).add (tendsto_limitQ y)

private lemma measurable_mean : Measurable mean := by
  have hreal : Measurable (fun x : H ↦ (mean x : ℝ)) :=
    measurable_of_tendsto_metrizable (fun n ↦ (continuous_average n).measurable.comp measurable_incl)
      (tendsto_pi_nhds.2 tendsto_limitQ)
  apply measurable_to_countable'
  intro q
  have heq : mean ⁻¹' {q} = (fun x : H ↦ (mean x : ℝ)) ⁻¹' {(q : ℝ)} := by
    ext x
    simp
  rw [heq]
  exact hreal (measurableSet_singleton _)

private lemma nonneg_mean (x : H) (hx : ∀ i, 0 ≤ (x : Seqs) i) : 0 ≤ mean x := by
  have h := ge_of_tendsto' (tendsto_limitQ x) (fun n ↦ show 0 ≤ average n x by
    unfold average
    exact smul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by exact_mod_cast hx i))
  exact_mod_cast h

private noncomputable def intPoisson (r : ℝ≥0) : Measure ℤ :=
  (poissonMeasure r).map (Nat.cast : ℕ → ℤ)

private instance (r : ℝ≥0) : IsProbabilityMeasure (intPoisson r) :=
  Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable

private noncomputable def prodPoisson (r : ℝ≥0) : Measure Seqs :=
  Measure.infinitePi (fun _ : ℕ ↦ intPoisson r)

private instance (r : ℝ≥0) : IsProbabilityMeasure (prodPoisson r) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

private lemma map_eval_prodPoisson (r : ℝ≥0) (i : ℕ) :
    (prodPoisson r).map (fun x ↦ x i) = intPoisson r :=
  Measure.infinitePi_map_eval _ i

private def restrictAdd (I : Finset ℕ) : Seqs →+ (I → ℤ) where
  toFun := I.restrict
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma prodPoisson_add (r s : ℝ≥0) :
    prodPoisson r ∗ prodPoisson s = prodPoisson (r + s) := by
  refine (Measure.isProjectiveLimit_infinitePi _).unique ?_ |>.symm
  intro I
  rw [show I.restrict = (restrictAdd I : Seqs → (I → ℤ)) from rfl,
    Measure.map_conv_addMonoidHom (restrictAdd I) (measurable_restrict _)]
  change ((prodPoisson r).map I.restrict) ∗ ((prodPoisson s).map I.restrict) = _
  simp only [prodPoisson, Measure.infinitePi_map_restrict]
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℤ ℤ I
  have he : (Measure.pi fun _ : I ↦ (intPoisson r).prod (intPoisson s)).map e =
      (Measure.pi fun _ : I ↦ intPoisson r).prod (Measure.pi fun _ : I ↦ intPoisson s) :=
    (measurePreserving_arrowProdEquivProdArrow ℤ ℤ I _ _).map_eq
  rw [Measure.conv, ← he, Measure.map_map measurable_add e.measurable]
  change (Measure.pi fun _ : I ↦ (intPoisson r).prod (intPoisson s)).map
    (fun z i ↦ (z i).1 + (z i).2) = _
  rw [Measure.pi_map_pi (fun _ ↦ measurable_add.aemeasurable)]
  change (Measure.pi fun _ : I ↦ intPoisson r ∗ intPoisson s) = _
  rw [show intPoisson r ∗ intPoisson s = intPoisson (r + s) from
    (map_cast_poissonMeasure_conv (R := ℤ) r s)]

private lemma poisson_firstMoment (r : ℝ≥0) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ)^n / n.factorial)) (r : ℝ) := by
  have h := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  have h' : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
      (Real.exp (-(r : ℝ)) * (r : ℝ)^(n + 1) / (n + 1).factorial)) (r : ℝ) := by
    have he (n : ℕ) : ((n + 1 : ℕ) : ℝ) *
        (Real.exp (-(r : ℝ)) * (r : ℝ)^(n + 1) / (n + 1).factorial) =
        (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ)^n / n.factorial) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
      have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    simpa only [he, mul_one] using h
  simpa using (hasSum_nat_add_iff 1
    (f := fun n : ℕ ↦ (n : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ)^n / n.factorial))).mp h'

private lemma poisson_integrable (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  convert (poisson_firstMoment r).summable using 1
  ext n
  rw [Real.norm_of_nonneg (by positivity), mul_comm]

private lemma poisson_integral (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ∂poissonMeasure r = (r : ℝ) := by
  rw [integral_poissonMeasure]
  simpa [smul_eq_mul, mul_comm] using (poisson_firstMoment r).tsum_eq

private lemma ae_average_prodPoisson (r : ℝ≥0) :
    ∀ᵐ x ∂prodPoisson r, Tendsto (fun n ↦ average n x) atTop (𝓝 (r : ℝ)) := by
  let X : ℕ → Seqs → ℝ := fun i x ↦ x i
  have hm (i : ℕ) : Measurable (X i) := (Measurable.of_discrete : Measurable ((↑) : ℤ → ℝ)).comp
    (measurable_pi_apply i)
  have hmap (i : ℕ) : (prodPoisson r).map (X i) = (poissonMeasure r).map ((↑) : ℕ → ℝ) := by
    change (prodPoisson r).map (((↑) : ℤ → ℝ) ∘ fun x ↦ x i) = _
    have hz : Measurable ((↑) : ℤ → ℝ) := Measurable.of_discrete
    have hn : Measurable ((↑) : ℕ → ℤ) := Measurable.of_discrete
    rw [← Measure.map_map hz (measurable_pi_apply i), map_eval_prodPoisson,
      intPoisson, Measure.map_map hz hn]
    congr 1
  have hint : Integrable (X 0) (prodPoisson r) := by
    apply (integrable_map_measure (g := id) measurable_id.aestronglyMeasurable
      (hm 0).aemeasurable).mp
    rw [hmap]
    exact (integrable_map_measure (g := id) measurable_id.aestronglyMeasurable
      (Measurable.of_discrete : Measurable ((↑) : ℕ → ℝ)).aemeasurable).mpr (poisson_integrable r)
  have hind : iIndepFun X (prodPoisson r) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ intPoisson r)
      (X := fun (_ : ℕ) (x : ℤ) ↦ (x : ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) (prodPoisson r) (prodPoisson r) :=
    ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (hmap i).trans (hmap 0).symm⟩
  have havg := strong_law_ae X hint (fun _ _ hij ↦ hind.indepFun hij) hident
  have hmean : ∫ x, X 0 x ∂prodPoisson r = (r : ℝ) := by
    calc
      _ = ∫ y, id y ∂((prodPoisson r).map (X 0)) :=
        (integral_map (hm 0).aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = _ := by rw [hmap, integral_map Measurable.of_discrete.aemeasurable
          measurable_id.aestronglyMeasurable]; exact poisson_integral r
  simpa only [X, average, hmean] using havg

private lemma incl_embedding : MeasurableEmbedding incl :=
  MeasurableEmbedding.subtype_coe measurable_rationalLimit

private noncomputable def law (q : ℚ≥0) : Measure H :=
  (prodPoisson (q : ℝ≥0)).comap incl

private lemma rat_cast_bridge (q : ℚ≥0) : ((q : ℝ≥0) : ℝ) = ((q : ℚ) : ℝ) := rfl

private lemma law_map_incl (q : ℚ≥0) :
    (law q).map incl = prodPoisson (q : ℝ≥0) := by
  rw [law, incl_embedding.map_comap, show Set.range incl = (rationalLimit : Set Seqs) from
    Subtype.range_coe]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [ae_average_prodPoisson (q : ℝ≥0)] with x hx
  exact ⟨q, by simpa only [rat_cast_bridge] using hx⟩

private instance (q : ℚ≥0) : IsProbabilityMeasure (law q) := by
  have h := law_map_incl q
  constructor
  calc
    (law q) univ = ((law q).map incl) univ :=
      (Measure.map_apply measurable_incl MeasurableSet.univ).symm
    _ = 1 := by rw [h, measure_univ]

private lemma law_add (q r : ℚ≥0) : law q ∗ law r = law (q + r) := by
  apply incl_embedding.map_injective
  rw [Measure.map_conv_addMonoidHom incl measurable_incl, law_map_incl, law_map_incl,
    prodPoisson_add, law_map_incl]
  congr 1
  norm_cast

private lemma law_map_mean (q : ℚ≥0) : (law q).map mean = Measure.dirac (q : ℚ) := by
  have hset : MeasurableSet {x : Seqs | Tendsto (fun n ↦ average n x) atTop
      (𝓝 ((q : ℝ≥0) : ℝ))} :=
    measurableSet_tendsto _ fun n ↦ (continuous_average n).measurable
  have h := ae_average_prodPoisson (q : ℝ≥0)
  rw [← law_map_incl, ae_map_iff measurable_incl.aemeasurable hset] at h
  have hq : mean =ᵐ[law q] fun _ ↦ (q : ℚ) := by
    filter_upwards [h] with x hx
    apply Rat.cast_injective (α := ℝ)
    change Tendsto (fun n ↦ average n (x : Seqs)) atTop (𝓝 ((q : ℝ≥0) : ℝ)) at hx
    rw [rat_cast_bridge] at hx
    exact tendsto_nhds_unique (tendsto_limitQ x) hx
  rw [Measure.map_congr hq, Measure.map_const, measure_univ, one_smul]


private lemma charFun_convPow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) (x : E) :
    charFun (convPow μ n) x = charFun μ x ^ n := by
  induction n with
  | zero => simp [convPow, charFun_apply]
  | succ n ih => rw [convPow, charFun_conv, ih, pow_succ]

private lemma continuous_characteristic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] : Continuous (charFun μ) := by
  unfold charFun
  apply continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
  · intro t
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro t
    exact Filter.Eventually.of_forall fun x ↦ by simp [Complex.norm_exp]
  · exact integrable_const 1
  · exact Filter.Eventually.of_forall fun x ↦ by fun_prop

/-- A nowhere-zero characteristic function has at most one probabilistic convolution root
of each positive order. The quotient of the characteristic functions has finite range. -/
private lemma unique_root {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 0 < n) (hpow : convPow μ n = convPow ν n)
    (hne : ∀ x, charFun ν x ≠ 0) : μ = ν := by
  let f := fun x ↦ charFun μ x / charFun ν x
  have hf : Continuous f := (continuous_characteristic μ).div (continuous_characteristic ν) hne
  have hp (x : E) : f x ^ n = 1 := by
    have he := congrArg (fun ρ ↦ charFun ρ x) hpow
    simp only [charFun_convPow] at he
    dsimp [f]
    rw [div_pow, he, div_self (pow_ne_zero _ (hne x))]
  have hfin : (Set.range f).Finite := by
    apply (Polynomial.finite_setOfPred_isRoot
      (Polynomial.X_pow_sub_C_ne_zero hn (1 : ℂ))).subset
    rintro z ⟨x, rfl⟩
    simpa [Polynomial.IsRoot.def, sub_eq_zero] using hp x
  have hs : (Set.range f).Subsingleton := by
    by_contra h
    exact ((isPreconnected_range hf).infinite_of_nontrivial
      (Set.not_subsingleton_iff.mp h)) hfin
  apply Measure.ext_of_charFun
  funext x
  have hx := hs (Set.mem_range_self x) (Set.mem_range_self 0)
  have h0 : f 0 = 1 := by simp [f, charFun_zero]
  rw [h0] at hx
  exact (div_eq_one_iff_eq (hne x)).mp hx

private noncomputable def realTuple (I : Finset ℕ) :
    (I → ℤ) →+ EuclideanSpace ℝ I where
  toFun x := WithLp.toLp 2 fun i ↦ (x i : ℝ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [Int.cast_add]

private lemma realTuple_embedding (I : Finset ℕ) : MeasurableEmbedding (realTuple I) := by
  classical
  refine ⟨?_, Measurable.of_discrete, fun s _ ↦ ((Set.to_countable s).image _).measurableSet⟩
  intro x y h
  funext i
  have h' : (x i : ℝ) = (y i : ℝ) :=
    congrArg (fun z : EuclideanSpace ℝ I ↦ z i) h
  exact_mod_cast h'

private lemma map_restrict_poisson_nonzero (r : ℝ≥0) (I : Finset ℕ)
    (t : EuclideanSpace ℝ I) :
    charFun (((prodPoisson r).map I.restrict).map (realTuple I)) t ≠ 0 := by
  rw [prodPoisson, Measure.infinitePi_map_restrict]
  change charFun ((Measure.pi fun _ : I ↦ intPoisson r).map
    (WithLp.toLp 2 ∘ fun (x : I → ℤ) i ↦ (x i : ℝ))) t ≠ 0
  have hm : Measurable (WithLp.toLp 2 : (I → ℝ) → EuclideanSpace ℝ I) :=
    (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
  have hc : Measurable (fun (x : I → ℤ) i ↦ (x i : ℝ)) := Measurable.of_discrete
  rw [← Measure.map_map hm hc,
    Measure.pi_map_pi (fun _ ↦ Measurable.of_discrete.aemeasurable), charFun_pi]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [intPoisson, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  change charFun ((poissonMeasure r).map ((↑) : ℕ → ℝ)) (t i) ≠ 0
  rw [charFun_map_cast_poissonMeasure]
  exact Complex.exp_ne_zero _

private lemma prodPoisson_unique_root (r : ℝ≥0) (μ : Measure Seqs) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (h : convPow μ n = convPow (prodPoisson r) n) :
    μ = prodPoisson r := by
  have hbase : IsProjectiveLimit (prodPoisson r)
      (fun I : Finset ℕ ↦ Measure.pi fun _ : I ↦ intPoisson r) :=
    Measure.isProjectiveLimit_infinitePi (fun _ : ℕ ↦ intPoisson r)
  refine IsProjectiveLimit.unique ?_ hbase
  intro I
  rw [← hbase I]
  apply (realTuple_embedding I).map_injective
  have hr : Measurable (I.restrict : Seqs → (I → ℤ)) := measurable_restrict _
  let : IsProbabilityMeasure (μ.map I.restrict) := Measure.isProbabilityMeasure_map hr.aemeasurable
  let : IsProbabilityMeasure ((prodPoisson r).map I.restrict) :=
    Measure.isProbabilityMeasure_map hr.aemeasurable
  let : IsProbabilityMeasure ((μ.map I.restrict).map (realTuple I)) :=
    Measure.isProbabilityMeasure_map (realTuple_embedding I).measurable.aemeasurable
  let : IsProbabilityMeasure (((prodPoisson r).map I.restrict).map (realTuple I)) :=
    Measure.isProbabilityMeasure_map (realTuple_embedding I).measurable.aemeasurable
  apply unique_root hn _ (map_restrict_poisson_nonzero r I)
  have hp := congrArg (fun ρ : Measure Seqs ↦ (ρ.map (restrictAdd I)).map (realTuple I)) h
  change ((convPow μ n).map (restrictAdd I)).map (realTuple I) =
    ((convPow (prodPoisson r) n).map (restrictAdd I)).map (realTuple I) at hp
  rw [map_convPow (restrictAdd I) hr μ, map_convPow (restrictAdd I) hr (prodPoisson r)] at hp
  change (convPow (μ.map I.restrict) n).map (realTuple I) =
    (convPow ((prodPoisson r).map I.restrict) n).map (realTuple I) at hp
  rw [map_convPow (realTuple I) (realTuple_embedding I).measurable (μ.map I.restrict),
    map_convPow (realTuple I) (realTuple_embedding I).measurable
      ((prodPoisson r).map I.restrict)] at hp
  exact hp

private lemma power_law (q : ℚ≥0) {n : ℕ} (hn : 0 < n) :
    convPow (law q) n = law ((n : ℚ≥0) * q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction k with
  | zero => simp [convPow]
  | succ k ih =>
    rw [convPow, ih, law_add]
    congr 1
    push_cast
    ring

private noncomputable def probabilityLaw (q : ℚ≥0) : ProbabilityMeasure G :=
  ⟨law q, (inferInstance : IsProbabilityMeasure (law q))⟩

private noncomputable def underlying (μ : ProbabilityMeasure G) : Measure H :=
  (μ : Measure G)

private instance (μ : ProbabilityMeasure G) : IsProbabilityMeasure (underlying μ) := μ.2

private lemma isPower_iff (μ ν : ProbabilityMeasure G) (n : ℕ) :
    IsPower ν n μ ↔ convPow (underlying ν) n = (underlying μ) := by
  induction n generalizing μ with
  | zero => exact eq_comm
  | succ n ih =>
    constructor
    · rintro ⟨ρ, hp, hc⟩
      have h := (convolves_iff_mconv ρ ν μ).mp hc
      change ((underlying ρ) ∗ (underlying ν)) = (underlying μ) at h
      rwa [← (ih ρ).mp hp] at h
    · intro h
      let R : Measure H := convPow (underlying ν) n
      have hR : IsProbabilityMeasure R := convPow_prob (underlying ν) n
      let ρ : ProbabilityMeasure G := ⟨R, hR⟩
      refine ⟨ρ, (ih ρ).mpr ?_, (convolves_iff_mconv ρ ν μ).mpr ?_⟩
      · change convPow (underlying ν) n = R
        rfl
      · change R ∗ underlying ν = underlying μ
        exact h

private lemma infinitelyDivisible_law (q : ℚ≥0) : InfinitelyDivisible (probabilityLaw q) := by
  intro n hn
  let r : ℚ≥0 := q / n
  refine ⟨probabilityLaw r, (isPower_iff _ _ _).mpr ?_⟩
  change convPow (law r) n = law q
  rw [power_law r hn]
  congr 1
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')

private lemma sid_law : SID (probabilityLaw 1) := by
  refine ⟨infinitelyDivisible_law 1, ?_⟩
  intro n hn ν hp
  let r : ℚ≥0 := 1 / n
  have hp' := (isPower_iff _ _ _).mp hp
  have hr' : convPow (law r) n = law 1 := by
    rw [power_law r hn]
    congr 1
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have he : (underlying ν) = law r := by
    apply incl_embedding.map_injective
    rw [law_map_incl]
    let : IsProbabilityMeasure ((underlying ν).map incl) :=
      Measure.isProbabilityMeasure_map measurable_incl.aemeasurable
    apply prodPoisson_unique_root _ _ hn
    have hm := congrArg (fun ρ : Measure H ↦ ρ.map incl) (hp'.trans hr'.symm)
    rwa [map_convPow incl measurable_incl, map_convPow incl measurable_incl, law_map_incl] at hm
  have hν : ν = probabilityLaw r := Subtype.ext he
  rw [hν]
  exact infinitelyDivisible_law r


private lemma ae_atom {A : Type*} [MeasurableSpace A] [Countable A] (μ : Measure A) :
    ∀ᵐ x ∂μ, μ {x} ≠ 0 := by
  rw [ae_iff, measure_null_iff_singleton]
  · intro x hx
    simpa using hx
  · exact Set.to_countable _

private lemma exists_atom {A : Type*} [MeasurableSpace A] [Countable A]
    (μ : Measure A) [IsProbabilityMeasure μ] : ∃ x, μ {x} ≠ 0 :=
  (ae_atom μ).exists

private lemma atom_add {A : Type*} [AddMonoid A] [MeasurableSpace A]
    [MeasurableAdd₂ A] [MeasurableSingletonClass A] {μ ν : Measure A}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {x y : A}
    (hx : μ {x} ≠ 0) (hy : ν {y} ≠ 0) : (μ ∗ ν) {x + y} ≠ 0 := by
  rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton _)]
  have hle : (μ.prod ν) ({x} ×ˢ {y}) ≤ (μ.prod ν)
      ((fun z : A × A ↦ z.1 + z.2) ⁻¹' {x + y}) := by
    apply measure_mono
    rintro ⟨a, b⟩ hab
    simp only [Set.mem_prod, Set.mem_singleton_iff] at hab
    simp [hab.1, hab.2]
  rw [Measure.prod_prod] at hle
  exact (pos_iff_ne_zero.mp ((pos_iff_ne_zero.mpr (mul_ne_zero hx hy)).trans_le hle))

private lemma ae_conv {A : Type*} [AddMonoid A] [MeasurableSpace A] [MeasurableAdd₂ A]
    {μ ν : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {P : A → Prop} (hP : MeasurableSet {x | P x})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, P (x + y)) : ∀ᵐ x ∂(μ ∗ ν), P x := by
  rw [Measure.conv, ae_map_iff measurable_add.aemeasurable hP]
  exact (Measure.ae_prod_iff_ae_ae (measurable_add hP)).mpr h

private lemma atom_property {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {P : A → Prop} (hp : ∀ᵐ x ∂μ, P x) {x : A} (hx : μ {x} ≠ 0) : P x := by
  by_contra hn
  exact hx (measure_mono_null (by simpa using hn) (ae_iff.mp hp))

private def IsMinAtom (μ : Measure ℤ) (a : ℤ) : Prop :=
  μ {a} ≠ 0 ∧ ∀ z, μ {z} ≠ 0 → a ≤ z

private lemma minAtom_unique {μ : Measure ℤ} {a b : ℤ}
    (ha : IsMinAtom μ a) (hb : IsMinAtom μ b) : a = b :=
  le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)

private lemma minAtom_conv {μ ν : Measure ℤ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℤ} (ha : IsMinAtom μ a) (hb : IsMinAtom ν b) : IsMinAtom (μ ∗ ν) (a + b) := by
  refine ⟨atom_add ha.1 hb.1, fun z hz ↦ ?_⟩
  refine atom_property (P := fun x ↦ a + b ≤ x) (ae_conv MeasurableSet.of_discrete ?_) hz
  filter_upwards [ae_atom μ] with x hx
  filter_upwards [ae_atom ν] with y hy
  exact add_le_add (ha.2 x hx) (hb.2 y hy)

private noncomputable def evalAdd (i : ℕ) : H →+ ℤ where
  toFun x := (x : Seqs) i
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma measurable_evalAdd (i : ℕ) : Measurable (evalAdd i) :=
  (measurable_pi_apply i).comp measurable_incl

private lemma map_eval_law (q : ℚ≥0) (i : ℕ) :
    (law q).map (evalAdd i) = intPoisson (q : ℝ≥0) := by
  change (law q).map ((fun x : Seqs ↦ x i) ∘ incl) = _
  rw [← Measure.map_map (measurable_pi_apply _) measurable_incl, law_map_incl,
    map_eval_prodPoisson]

private lemma intPoisson_nonneg (r : ℝ≥0) : ∀ᵐ z ∂intPoisson r, 0 ≤ z := by
  apply (ae_map_iff Measurable.of_discrete.aemeasurable
    (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℤ)))).mpr
  exact Filter.Eventually.of_forall fun n ↦ Int.natCast_nonneg n

private lemma intPoisson_min (r : ℝ≥0) : IsMinAtom (intPoisson r) 0 := by
  refine ⟨?_, fun _ hz ↦ atom_property (intPoisson_nonneg r) hz⟩
  rw [intPoisson, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  rw [show (Nat.cast : ℕ → ℤ) ⁻¹' {0} = {0} by ext; simp, poissonMeasure_singleton]
  simp
  positivity

private lemma minAtom_semigroup (M : ℝ≥0 → Measure ℤ) [∀ t, IsProbabilityMeasure (M t)]
    (hM : ∀ s t, M s ∗ M t = M (s + t))
    (hNat : ∀ n : ℕ, 0 < n → IsMinAtom (M n) 0) (t : ℝ≥0) :
    ∀ᵐ x ∂M t, 0 ≤ x := by
  have he (s : ℝ≥0) : ∃ a, IsMinAtom (M s) a := by
    obtain ⟨n, hn⟩ := exists_nat_gt s
    have hn0 : 0 < n := by exact_mod_cast (show 0 ≤ s from bot_le).trans_lt hn
    let u := (n : ℝ≥0) - s
    obtain ⟨b, hb⟩ := exists_atom (M u)
    have hsum : M s ∗ M u = M n := by
      rw [hM, add_comm s, tsub_add_cancel_of_le hn.le]
    have hbd : ∀ z, M s {z} ≠ 0 → -b ≤ z := by
      intro z hz
      have h := atom_add hz hb
      rw [hsum] at h
      have := (hNat n hn0).2 _ h
      omega
    exact Int.exists_least_of_bdd ⟨-b, hbd⟩ (exists_atom (M s))
  obtain ⟨a, ha⟩ := he t
  let n : ℕ := a.natAbs + 1
  have hn : 0 < n := by omega
  let s := t / (n : ℝ≥0)
  obtain ⟨b, hb⟩ := he s
  have hd (k : ℕ) (hk : 0 < k) : IsMinAtom (M (k • s)) (k • b) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    clear hk
    induction l with
    | zero => simpa using hb
    | succ l ih =>
      rw [show (l + 1).succ • s = l.succ • s + s from succ_nsmul s l.succ,
        show (l + 1).succ • b = l.succ • b + b from succ_nsmul b l.succ, ← hM]
      exact minAtom_conv ih hb
  have hs : n • s = t := by
    rw [nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have hdiv := hd n hn
  rw [hs] at hdiv
  have hmid := minAtom_unique ha hdiv
  have hzero : a = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (n := a) (d := (n : ℤ))
    · exact ⟨b, by simpa [nsmul_eq_mul] using hmid⟩
    · rw [Int.natAbs_natCast]
      exact Nat.lt_succ_self _
  filter_upwards [ae_atom (M t)] with x hx
  simpa [hzero] using ha.2 x hx

private lemma eq_dirac_of_atom {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure A} [IsProbabilityMeasure μ] {a : A} (h : ∀ᵐ x ∂μ, x = a) :
    μ = Measure.dirac a := by
  calc
    μ = μ.map id := (Measure.map_id').symm
    _ = μ.map (fun _ ↦ a) := Measure.map_congr h
    _ = _ := by rw [Measure.map_const, measure_univ, one_smul]

private lemma factors_dirac {μ ν : Measure ℚ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {z : ℚ} (h : μ ∗ ν = Measure.dirac z) : ∃ a : ℚ, μ = Measure.dirac a := by
  obtain ⟨b, hb⟩ := exists_atom ν
  refine ⟨z - b, eq_dirac_of_atom ?_⟩
  filter_upwards [ae_atom μ] with a ha
  have hc := atom_add ha hb
  rw [h] at hc
  have hsum : a + b = z := by
    by_contra hn
    exact hc (by simp [Measure.dirac_apply', Ne.symm hn])
  exact eq_sub_of_add_eq hsum

private lemma dirac_injective_rat : Function.Injective (Measure.dirac : ℚ → Measure ℚ) := by
  intro a b h
  by_contra hn
  have h' := congrArg (fun μ : Measure ℚ ↦ μ {a}) h
  simp [Measure.dirac_apply', Ne.symm hn] at h'

private lemma nonneg_additive_real_identity (g : ℝ≥0 →+ ℝ≥0) (hg1 : g 1 = 1)
    (hmono : Monotone g) (t : ℝ≥0) : g t = t := by
  have hgrat (q : ℚ≥0) : g (q : ℝ≥0) = (q : ℝ≥0) := by
    have hd : (q.den : ℝ≥0) * (q : ℝ≥0) = (q.num : ℝ≥0) := by
      rw [← NNRat.cast_natCast, ← NNRat.cast_mul, NNRat.den_mul_eq_num, NNRat.cast_natCast]
    have he : (q.den : ℝ≥0) * g (q : ℝ≥0) = (q.den : ℝ≥0) * (q : ℝ≥0) := by
      rw [hd, ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, hd,
        ← nsmul_one, map_nsmul, hg1, nsmul_one]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr q.den_ne_zero) he
  apply le_antisymm
  · by_contra! h
    obtain ⟨q, hq0, hq, hq'⟩ := (NNReal.lt_iff_exists_rat_btwn t (g t)).mp h
    let r : ℚ≥0 := ⟨q, hq0⟩
    have hr : (r : ℝ≥0) = Real.toNNReal q := by
      apply Subtype.ext
      change (q : ℝ) = ((Real.toNNReal (q : ℝ)) : ℝ)
      exact (Real.coe_toNNReal _ (by exact_mod_cast hq0)).symm
    rw [← hr] at hq hq'
    have hh := hmono hq.le
    rw [hgrat] at hh
    exact hq'.not_ge hh
  · by_contra! h
    obtain ⟨q, hq0, hq, hq'⟩ := (NNReal.lt_iff_exists_rat_btwn (g t) t).mp h
    let r : ℚ≥0 := ⟨q, hq0⟩
    have hr : (r : ℝ≥0) = Real.toNNReal q := by
      apply Subtype.ext
      change (q : ℝ) = ((Real.toNNReal (q : ℝ)) : ℝ)
      exact (Real.coe_toNNReal _ (by exact_mod_cast hq0)).symm
    rw [← hr] at hq hq'
    have hh := hmono hq'.le
    rw [hgrat] at hh
    exact hq.not_ge hh

private lemma no_nonneg_rational_additive (f : ℝ≥0 → ℚ)
    (hadd : ∀ s t, f (s + t) = f s + f t) (h1 : f 1 = 1) (hnn : ∀ t, 0 ≤ f t) :
    False := by
  let g : ℝ≥0 →+ ℝ≥0 :=
    ⟨⟨fun t ↦ ⟨(f t : ℝ), by exact_mod_cast hnn t⟩, by
      apply Subtype.ext
      have h := hadd 0 0
      simp only [zero_add] at h
      change ((f 0 : ℚ) : ℝ) = 0
      exact_mod_cast (show f 0 = 0 by linarith)⟩, by
      intro s t
      apply Subtype.ext
      change ((f (s + t) : ℚ) : ℝ) = (f s : ℝ) + (f t : ℝ)
      exact_mod_cast hadd s t⟩
  have hg1 : g 1 = 1 := by
    apply Subtype.ext
    change ((f 1 : ℚ) : ℝ) = 1
    exact_mod_cast h1
  have hmono : Monotone g := by
    intro a b hab
    obtain ⟨c, rfl⟩ := exists_add_of_le hab
    rw [map_add]
    exact le_self_add
  let t : ℝ≥0 := ⟨Real.sqrt 2, Real.sqrt_nonneg _⟩
  have hx : (f t : ℝ) = Real.sqrt 2 :=
    congrArg NNReal.toReal (nonneg_additive_real_identity g hg1 hmono t)
  exact irrational_sqrt_two.ne_rat (f t) hx.symm

private lemma semigroup_nat (M : ℝ≥0 → Measure H) (hOne : M 1 = law 1)
    (hM : ∀ s t, M s ∗ M t = M (s + t)) (n : ℕ) (hn : 0 < n) : M n = law n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction k with
  | zero => simpa using hOne
  | succ k ih =>
    have hr : ((k + 1).succ : ℝ≥0) = (k.succ : ℝ≥0) + 1 := Nat.cast_succ k.succ
    have hq : ((k + 1).succ : ℚ≥0) = (k.succ : ℚ≥0) + 1 := Nat.cast_succ k.succ
    rw [hr, hq, ← hM, ih, hOne, law_add]

private lemma semigroup_coord_nonneg (M : ℝ≥0 → Measure H)
    [∀ t, IsProbabilityMeasure (M t)] (hOne : M 1 = law 1)
    (hM : ∀ s t, M s ∗ M t = M (s + t)) (i : ℕ) (t : ℝ≥0) :
    ∀ᵐ x : H ∂M t, 0 ≤ (x : Seqs) i := by
  let N := fun t ↦ (M t).map (evalAdd i)
  let (t : ℝ≥0) : IsProbabilityMeasure (N t) :=
    Measure.isProbabilityMeasure_map (measurable_evalAdd i).aemeasurable
  have hN s t : N s ∗ N t = N (s + t) := by
    dsimp [N]
    rw [← Measure.map_conv_addMonoidHom _ (measurable_evalAdd i), hM]
  have hNN (n : ℕ) (hn : 0 < n) : IsMinAtom (N n) 0 := by
    dsimp [N]
    rw [semigroup_nat M hOne hM n hn, map_eval_law]
    exact intPoisson_min _
  exact (ae_map_iff (measurable_evalAdd i).aemeasurable
    (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℤ)))).mp (minAtom_semigroup N hN hNN t)

private lemma no_real_semigroup :
    ¬ ∃ M : ℝ≥0 → Measure H, (∀ t, IsProbabilityMeasure (M t)) ∧
      M 1 = law 1 ∧ ∀ s t, M s ∗ M t = M (s + t) := by
  rintro ⟨M, hprob, hOne, hM⟩
  let (t : ℝ≥0) := hprob t
  let N := fun t ↦ (M t).map mean
  let (t : ℝ≥0) : IsProbabilityMeasure (N t) :=
    Measure.isProbabilityMeasure_map measurable_mean.aemeasurable
  have hN s t : N s ∗ N t = N (s + t) := by
    dsimp [N]
    rw [← Measure.map_conv_addMonoidHom _ measurable_mean, hM]
  have hdirac (t : ℝ≥0) : ∃ a : ℚ, N t = Measure.dirac a := by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have hn0 : 0 < n := by exact_mod_cast (show 0 ≤ t from bot_le).trans_lt hn
    have hsum : N t ∗ N ((n : ℝ≥0) - t) = Measure.dirac (n : ℚ) := by
      rw [hN, add_comm t, tsub_add_cancel_of_le hn.le]
      dsimp [N]
      rw [semigroup_nat M hOne hM n hn0, law_map_mean]
      norm_cast
    exact factors_dirac hsum
  let f : ℝ≥0 → ℚ := fun t ↦ (hdirac t).choose
  have hf (t) : N t = Measure.dirac (f t) := (hdirac t).choose_spec
  have hadd (s t) : f (s + t) = f s + f t := by
    apply dirac_injective_rat
    rw [← hf, ← hN, hf, hf, Measure.dirac_conv_dirac]
  have h1 : f 1 = 1 := by
    apply dirac_injective_rat
    rw [← hf]
    dsimp [N]
    rw [hOne, law_map_mean]
    norm_cast
  have hnn (t) : 0 ≤ f t := by
    have h : ∀ᵐ x ∂M t, 0 ≤ mean x := by
      filter_upwards [ae_all_iff.mpr (fun i ↦ semigroup_coord_nonneg M hOne hM i t)] with x hx
      exact nonneg_mean x hx
    have h' : ∀ᵐ x ∂N t, 0 ≤ x :=
      (ae_map_iff measurable_mean.aemeasurable (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℚ)))).mpr h
    rw [hf] at h'
    exact (ae_dirac_iff measurableSet_Ici).mp h'
  exact no_nonneg_rational_additive f hadd h1 hnn

/-- A semigroup for the convolution square root would give one for the time-one law
by doubling the time parameter. -/
private lemma half_law_not_embeddable (requireContinuous : Bool) :
    ¬ Embeddable requireContinuous (probabilityLaw (1 / 2)) := by
  rintro ⟨F, h1, hF, _⟩
  have hadd (s t : ℝ≥0) :
      underlying (F s) ∗ underlying (F t) = underlying (F (s + t)) :=
    (convolves_iff_mconv _ _ _).mp (hF s t)
  apply no_real_semigroup
  refine ⟨fun t ↦ underlying (F (t + t)), fun _ ↦ inferInstance, ?_, ?_⟩
  · change underlying (F (1 + 1)) = law 1
    rw [← hadd, h1]
    change law (1 / 2) ∗ law (1 / 2) = law 1
    rw [law_add]
    norm_num
  · intro s t
    rw [hadd]
    congr 2
    ac_rfl

private lemma not_universal (requireContinuous : Bool) : ¬ SIDImpliesSSID requireContinuous := by
  intro h
  have hs := h G (probabilityLaw 1) sid_law
  have hp : IsPower (probabilityLaw (1 / 2)) 2 (probabilityLaw 1) := by
    apply (isPower_iff _ _ _).mpr
    change convPow (law (1 / 2)) 2 = law 1
    rw [power_law _ (by decide)]
    norm_num
  exact half_law_not_embeddable requireContinuous (hs.2 2 (by decide) _ hp)

end OMA.S_mo_294274

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294274.main) := by
  intro h
  exact OMA.S_mo_294274.not_universal false h.1
