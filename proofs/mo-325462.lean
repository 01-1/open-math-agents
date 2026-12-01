import OMAStatements.S_mo_325462
import Mathlib
open OMA.S_mo_325462 Set Filter MeasureTheory Topology
namespace MO325462
abbrev J := Set.Ioo (0:ℝ) 1
def inc (x : J) : I := ⟨x, x.property.1.le, x.property.2.le⟩
private theorem ci : Continuous inc := continuous_subtype_val.subtype_mk _
end MO325462
open MO325462
theorem OMA.solution : type_of% @OMA.S_mo_325462.main := by
  classical
  rintro ⟨F,hF,hmax⟩
  let d (x : I) : FiniteMeasure I := ⟨Measure.dirac x, inferInstance⟩
  have hd (x : I) : d x ∈ F := by
    refine hmax {d x} ?_ (mem_singleton (d x))
    intro f _ _
    refine ⟨fun _ => ContinuousMap.const _ (f x), ?_⟩
    intro μ hμ
    rw [mem_singleton_iff] at hμ
    subst μ
    simpa [d, integral_dirac] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)))
  let S : Set I := Subtype.val ⁻¹' range (Rat.cast : ℚ → ℝ)
  have hm : MeasurableSet S := (countable_range (Rat.cast : ℚ → ℝ)).measurableSet.preimage measurable_subtype_coe
  let f := S.indicator (fun _ => (1:ℝ))
  obtain ⟨u,hu⟩ := hF f (measurable_const.indicator hm) (by refine ⟨1, fun x => ?_⟩; by_cases hx : x ∈ S <;> simp [f,hx])
  have ht (x : J) : Tendsto (fun n => u n (inc x)) atTop (𝓝 (f (inc x))) := by simpa [d, integral_dirac] using hu (d (inc x)) (hd _)
  let A (i : ℕ ⊕ ℕ) : Set J := match i with
    | .inl N => ⋂ n ≥ N, {x | u n (inc x) ≤ (1/2:ℝ)}
    | .inr N => ⋂ n ≥ N, {x | (1/2:ℝ) ≤ u n (inc x)}
  have hc (i) : IsClosed (A i) := by
    cases i <;> apply isClosed_iInter <;> intro n <;> apply isClosed_iInter <;> intro _ <;> apply isClosed_le <;> first | exact (u n).continuous.comp ci | exact continuous_const
  have hcov : ⋃ i, A i = univ := by
    apply eq_univ_of_forall; intro x
    by_cases hx : inc x ∈ S
    · have he := (ht x).eventually_const_le (u := 1/2) (by norm_num [f,hx])
      obtain ⟨N,hN⟩ := eventually_atTop.1 he
      exact mem_iUnion.2 ⟨.inr N, mem_iInter₂.2 hN⟩
    · have he := (ht x).eventually_le_const (u := 1/2) (by norm_num [f,hx])
      obtain ⟨N,hN⟩ := eventually_atTop.1 he
      exact mem_iUnion.2 ⟨.inl N, mem_iInter₂.2 hN⟩
  letI : Nonempty J := ⟨⟨1/2, by constructor <;> norm_num⟩⟩
  letI : BaireSpace J := isOpen_Ioo.baireSpace
  obtain ⟨i,hi⟩ := nonempty_interior_of_iUnion_of_closed hc hcov
  have hop : IsOpenMap (Subtype.val : J → ℝ) := isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap
  cases i with
  | inl N =>
    have dr : Dense (range (Rat.cast : ℚ → ℝ)) := Rat.denseRange_cast
    obtain ⟨x,hx,hs⟩ := (dr.preimage hop).inter_open_nonempty _ isOpen_interior hi
    have hl : f (inc x) ≤ 1/2 := le_of_tendsto (ht x) (eventually_atTop.2 ⟨N, fun n hn => mem_iInter₂.1 (interior_subset hx : x ∈ A (.inl N)) n hn⟩)
    have hh : inc x ∈ S := hs
    norm_num [f,hh] at hl
  | inr N =>
    obtain ⟨x,hx,hs⟩ := (dense_irrational.preimage hop).inter_open_nonempty _ isOpen_interior hi
    have hl : 1/2 ≤ f (inc x) := ge_of_tendsto (ht x) (eventually_atTop.2 ⟨N, fun n hn => mem_iInter₂.1 (interior_subset hx : x ∈ A (.inr N)) n hn⟩)
    have hh : inc x ∉ S := hs
    norm_num [f,hh] at hl
