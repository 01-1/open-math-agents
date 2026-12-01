import OMAStatements.S_mo_447606
import Mathlib

/-
Disproof, following the counterexample in the answer on the page.

Take `X = Xd`, the real numbers with the discrete topology (an uncountable discrete space), with
the counting measure, and `Y = ℝ` with Lebesgue measure. Both measures are regular.

* Hypothesis of `main`. Measurable rectangles are Caratheodory measurable for the product outer
  measure (`isCaratheodory_rect`, the usual computation, valid for any two measures), hence so is
  every set of the product sigma-algebra. As `ℝ` is second countable, every Borel set of `Xd × ℝ`
  lies in the product sigma-algebra, so the hypothesis holds.
* The strip `S = Xd × {0}` is a closed set, and a measurable rectangle of premeasure `⊤ * 0 = 0`,
  so its product outer measure is `0`.
* Let `O ⊇ S` be open and suppose it has a countable cover by measurable rectangles `A n ×ˢ B n`
  of finite total cost. Then each `A n` with `B n` non-null is finite, so the union `F` of these
  `A n` is countable and there is a point `x` outside `F`. The slice of `O` over `x` is an open
  neighbourhood of `0` in `ℝ`, of positive Lebesgue measure, yet it is covered by the null sets
  `B n`, a contradiction. So every open set containing `S` has product outer measure `⊤`.

Hence the infimum over the open sets containing `S` is `⊤`, not `0`.
-/

open MeasureTheory Set

namespace OMA.Aux447606

open OMA.S_mo_447606

section general

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)

theorem rectPremeasure_le {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    rectPremeasure μ ν (A ×ˢ B) ≤ μ A * ν B :=
  iInf_le_of_le A (iInf_le_of_le B (iInf_le_of_le hA (iInf_le_of_le hB
    (iInf_le_of_le rfl le_rfl))))

theorem prodOuter_rect_le {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    prodOuter μ ν (A ×ˢ B) ≤ μ A * ν B :=
  (OuterMeasure.ofFunction_le _).trans (rectPremeasure_le μ ν hA hB)

/-- Measurable rectangles are Caratheodory measurable for the product outer measure. -/
theorem isCaratheodory_rect {A₀ : Set X} {B₀ : Set Y} (hA₀ : MeasurableSet A₀)
    (hB₀ : MeasurableSet B₀) : (prodOuter μ ν).IsCaratheodory (A₀ ×ˢ B₀) := by
  -- the inequality for a single set, in terms of the premeasure
  have key : ∀ S : Set (X × Y),
      prodOuter μ ν (S ∩ A₀ ×ˢ B₀) + prodOuter μ ν (S \ A₀ ×ˢ B₀) ≤ rectPremeasure μ ν S := by
    intro S
    unfold rectPremeasure
    refine le_iInf fun A => le_iInf fun B => le_iInf fun hA => le_iInf fun hB => le_iInf fun hS => ?_
    subst hS
    have h1 : prodOuter μ ν (A ×ˢ B ∩ A₀ ×ˢ B₀) ≤ μ (A ∩ A₀) * ν (B ∩ B₀) := by
      rw [Set.prod_inter_prod]
      exact prodOuter_rect_le μ ν (hA.inter hA₀) (hB.inter hB₀)
    have hsub : A ×ˢ B \ A₀ ×ˢ B₀ ⊆ (A \ A₀) ×ˢ B ∪ (A ∩ A₀) ×ˢ (B \ B₀) := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hnot⟩
      by_cases hx0 : x ∈ A₀
      · right
        refine ⟨⟨hx, hx0⟩, hy, fun hy0 => hnot ⟨hx0, hy0⟩⟩
      · left
        exact ⟨⟨hx, hx0⟩, hy⟩
    have h2 : prodOuter μ ν (A ×ˢ B \ A₀ ×ˢ B₀)
        ≤ μ (A \ A₀) * ν B + μ (A ∩ A₀) * ν (B \ B₀) :=
      calc prodOuter μ ν (A ×ˢ B \ A₀ ×ˢ B₀)
          ≤ prodOuter μ ν ((A \ A₀) ×ˢ B ∪ (A ∩ A₀) ×ˢ (B \ B₀)) := measure_mono hsub
        _ ≤ prodOuter μ ν ((A \ A₀) ×ˢ B) + prodOuter μ ν ((A ∩ A₀) ×ˢ (B \ B₀)) :=
            measure_union_le _ _
        _ ≤ μ (A \ A₀) * ν B + μ (A ∩ A₀) * ν (B \ B₀) :=
            add_le_add (prodOuter_rect_le μ ν (hA.diff hA₀) hB)
              (prodOuter_rect_le μ ν (hA.inter hA₀) (hB.diff hB₀))
    calc prodOuter μ ν (A ×ˢ B ∩ A₀ ×ˢ B₀) + prodOuter μ ν (A ×ˢ B \ A₀ ×ˢ B₀)
        ≤ μ (A ∩ A₀) * ν (B ∩ B₀) + (μ (A \ A₀) * ν B + μ (A ∩ A₀) * ν (B \ B₀)) :=
          add_le_add h1 h2
      _ = μ (A ∩ A₀) * (ν (B ∩ B₀) + ν (B \ B₀)) + μ (A \ A₀) * ν B := by ring
      _ = μ (A ∩ A₀) * ν B + μ (A \ A₀) * ν B := by rw [measure_inter_add_sdiff B hB₀]
      _ = (μ (A ∩ A₀) + μ (A \ A₀)) * ν B := by ring
      _ = μ A * ν B := by rw [measure_inter_add_sdiff A hA₀]
  rw [OuterMeasure.isCaratheodory_iff_le']
  intro T
  have hT : prodOuter μ ν T
      = ⨅ (t : ℕ → Set (X × Y)) (_ : T ⊆ iUnion t), ∑' n, rectPremeasure μ ν (t n) := rfl
  rw [hT]
  refine le_iInf fun t => le_iInf fun ht => ?_
  have hc1 : prodOuter μ ν (T ∩ A₀ ×ˢ B₀) ≤ ∑' n, prodOuter μ ν (t n ∩ A₀ ×ˢ B₀) := by
    refine (measure_mono ?_).trans (measure_iUnion_le _)
    intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp (ht hp.1)
    exact mem_iUnion.mpr ⟨n, hn, hp.2⟩
  have hc2 : prodOuter μ ν (T \ A₀ ×ˢ B₀) ≤ ∑' n, prodOuter μ ν (t n \ A₀ ×ˢ B₀) := by
    refine (measure_mono ?_).trans (measure_iUnion_le _)
    intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp (ht hp.1)
    exact mem_iUnion.mpr ⟨n, hn, hp.2⟩
  calc prodOuter μ ν (T ∩ A₀ ×ˢ B₀) + prodOuter μ ν (T \ A₀ ×ˢ B₀)
      ≤ ∑' n, prodOuter μ ν (t n ∩ A₀ ×ˢ B₀) + ∑' n, prodOuter μ ν (t n \ A₀ ×ˢ B₀) :=
        add_le_add hc1 hc2
    _ = ∑' n, (prodOuter μ ν (t n ∩ A₀ ×ˢ B₀) + prodOuter μ ν (t n \ A₀ ×ˢ B₀)) :=
        ENNReal.tsum_add.symm
    _ ≤ ∑' n, rectPremeasure μ ν (t n) := ENNReal.tsum_le_tsum fun n => key (t n)

/-- Every set of the product sigma-algebra is Caratheodory measurable. -/
theorem isCaratheodory_of_measurableSet {E : Set (X × Y)} (hE : MeasurableSet E) :
    (prodOuter μ ν).IsCaratheodory E := by
  have hle : (Prod.instMeasurableSpace : MeasurableSpace (X × Y))
      ≤ (prodOuter μ ν).caratheodory := by
    rw [← generateFrom_prod]
    refine MeasurableSpace.generateFrom_le ?_
    rintro s ⟨A, hA, B, hB, rfl⟩
    exact isCaratheodory_rect μ ν hA hB
  exact hle E hE

end general

/-- The real numbers as a bare set, to be given the discrete topology. -/
structure Xd : Type where
  val : ℝ

instance : TopologicalSpace Xd := ⊥

instance : DiscreteTopology Xd := ⟨rfl⟩

instance : MeasurableSpace Xd := ⊤

instance : BorelSpace Xd := ⟨borel_eq_top_of_discrete.symm⟩

instance : MeasurableSingletonClass Xd := ⟨fun _ => trivial⟩

instance : Uncountable Xd :=
  Function.Injective.uncountable (f := Xd.mk) (fun a b h => by cases h; rfl)

instance regular_count : (Measure.count : Measure Xd).Regular where
  lt_top_of_isCompact K hK := Measure.count_apply_lt_top.mpr hK.finite_of_discrete
  outerRegular A _ r hr := ⟨A, subset_rfl, isOpen_discrete A, hr⟩
  innerRegular U _ r hr := by
    by_cases hU : U.Finite
    · exact ⟨U, subset_rfl, hU.isCompact, hr⟩
    · have hinf : U.Infinite := hU
      have hrtop : r ≠ ⊤ := ne_top_of_lt hr
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hrtop
      obtain ⟨t, htU, htn⟩ := hinf.exists_subset_card_eq n
      refine ⟨↑t, htU, t.finite_toSet.isCompact, ?_⟩
      rw [Measure.count_apply_finset, htn]
      exact hn

/-- The strip `X × {0}` has product outer measure zero. -/
theorem prodOuter_strip :
    prodOuter (Measure.count : Measure Xd) (volume : Measure ℝ) {p : Xd × ℝ | p.2 = 0} = 0 := by
  have hset : {p : Xd × ℝ | p.2 = 0} = (univ : Set Xd) ×ˢ ({0} : Set ℝ) := by
    ext p
    simp
  rw [hset]
  refine le_antisymm ?_ bot_le
  refine (prodOuter_rect_le _ _ MeasurableSet.univ (measurableSet_singleton 0)).trans ?_
  simp

/-- Every open set containing the strip has infinite product outer measure. -/
theorem prodOuter_open (O : Set (Xd × ℝ)) (hO : IsOpen O)
    (hsub : {p : Xd × ℝ | p.2 = 0} ⊆ O) :
    prodOuter (Measure.count : Measure Xd) (volume : Measure ℝ) O = ⊤ := by
  have hO' : prodOuter (Measure.count : Measure Xd) (volume : Measure ℝ) O
      = ⨅ (t : ℕ → Set (Xd × ℝ)) (_ : O ⊆ iUnion t),
          ∑' n, rectPremeasure (Measure.count : Measure Xd) (volume : Measure ℝ) (t n) := rfl
  rw [hO']
  simp only [iInf_eq_top]
  intro t hcov
  by_contra hne
  have hterm : ∀ n, rectPremeasure (Measure.count : Measure Xd) (volume : Measure ℝ) (t n) ≠ ⊤ :=
    ENNReal.ne_top_of_tsum_ne_top hne
  -- each piece of the cover is a rectangle of finite cost
  have hrect : ∀ n, ∃ (A : Set Xd) (B : Set ℝ), t n = A ×ˢ B ∧
      Measure.count A * volume B ≠ ⊤ := by
    intro n
    by_contra hcon
    apply hterm n
    unfold rectPremeasure
    simp only [iInf_eq_top]
    intro A B _ _ hAB
    by_contra hfin
    exact hcon ⟨A, B, hAB, hfin⟩
  choose A B hAB hcost using hrect
  have hfin : ∀ n, volume (B n) ≠ 0 → (A n).Finite := by
    intro n hn
    by_contra hinf
    have h1 : Measure.count (A n) = ⊤ := Measure.count_apply_infinite hinf
    exact hcost n (by rw [h1]; exact ENNReal.top_mul hn)
  have hFc : (⋃ n ∈ {n | volume (B n) ≠ 0}, A n).Countable :=
    Set.Countable.biUnion (Set.to_countable _) (fun n hn => (hfin n hn).countable)
  obtain ⟨x, hx⟩ : ∃ x, x ∉ ⋃ n ∈ {n | volume (B n) ≠ 0}, A n := by
    by_contra h
    have huniv : (⋃ n ∈ {n | volume (B n) ≠ 0}, A n) = univ :=
      eq_univ_of_forall fun x => by
        by_contra hx
        exact h ⟨x, hx⟩
    rw [huniv] at hFc
    exact Set.not_countable_univ hFc
  have hOx_open : IsOpen {y : ℝ | (x, y) ∈ O} := hO.preimage (Continuous.prodMk_right x)
  have h0 : (0 : ℝ) ∈ {y : ℝ | (x, y) ∈ O} :=
    hsub (show ((x, (0 : ℝ)) : Xd × ℝ).2 = 0 from rfl)
  have hpos : 0 < volume {y : ℝ | (x, y) ∈ O} := hOx_open.measure_pos volume ⟨0, h0⟩
  have hsubB : {y : ℝ | (x, y) ∈ O} ⊆ ⋃ n ∈ {n | volume (B n) = 0}, B n := by
    intro y hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov hy)
    rw [hAB n] at hn
    have hxA : x ∈ A n := hn.1
    have hyB : y ∈ B n := hn.2
    have hz : volume (B n) = 0 := by
      by_contra hne0
      exact hx (mem_biUnion (show n ∈ {n | volume (B n) ≠ 0} from hne0) hxA)
    exact mem_biUnion (show n ∈ {n | volume (B n) = 0} from hz) hyB
  have hnull : volume (⋃ n ∈ {n | volume (B n) = 0}, B n) = 0 :=
    (measure_biUnion_null_iff (Set.to_countable _)).mpr (fun n hn => hn)
  exact (hpos.trans_le (measure_mono hsubB)).ne' hnull

/-- In `Xd × ℝ` every Borel set is Caratheodory measurable for the product outer measure. -/
theorem isCaratheodory_borel (E : Set (Xd × ℝ)) (hE : MeasurableSet[borel (Xd × ℝ)] E) :
    (prodOuter (Measure.count : Measure Xd) (volume : Measure ℝ)).IsCaratheodory E :=
  isCaratheodory_of_measurableSet _ _ (OpensMeasurableSpace.borel_le E hE)

end OMA.Aux447606

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447606.main) := by
  intro h
  have hmeas : MeasurableSet[borel (OMA.Aux447606.Xd × ℝ)]
      {p : OMA.Aux447606.Xd × ℝ | p.2 = 0} := by
    let _ : MeasurableSpace (OMA.Aux447606.Xd × ℝ) := borel _
    have : OpensMeasurableSpace (OMA.Aux447606.Xd × ℝ) := ⟨le_rfl⟩
    exact (isClosed_singleton.preimage continuous_snd).measurableSet
  have h1 := h OMA.Aux447606.Xd ℝ Measure.count volume inferInstance inferInstance
    OMA.Aux447606.isCaratheodory_borel {p | p.2 = 0} hmeas
  rw [OMA.Aux447606.prodOuter_strip] at h1
  have h2 : (⨅ (O : Set (OMA.Aux447606.Xd × ℝ)) (_ : IsOpen O)
      (_ : {p : OMA.Aux447606.Xd × ℝ | p.2 = 0} ⊆ O),
      OMA.S_mo_447606.prodOuter (Measure.count : Measure OMA.Aux447606.Xd)
        (volume : Measure ℝ) O) = ⊤ := by
    simp only [iInf_eq_top]
    intro O hO hsub
    exact OMA.Aux447606.prodOuter_open O hO hsub
  rw [h2] at h1
  exact ENNReal.zero_ne_top h1

