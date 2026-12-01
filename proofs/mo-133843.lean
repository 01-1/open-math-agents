import OMAStatements.S_mo_133843
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.Filter.Cocardinal
import Mathlib.Topology.Compactness.SigmaCompact

open Set Filter Topology InnerProductSpace

open scoped InnerProductSpace

universe u

namespace OMA.S_mo_133843

/-- Riesz representation transfers the weak-star compact cover to the weak Hilbert space. -/
private theorem weakSigmaCompact (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : SigmaCompactSpace (WeakSpace ℝ H) := by
  let fromDual (d : WeakDual ℝ H) : WeakSpace ℝ H :=
    toWeakSpace ℝ H ((toDual ℝ H).symm d.toStrongDual)
  have hcontinuous : Continuous fromDual := by
    refine WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ H).flip fun f => ?_
    change Continuous (fun d : WeakDual ℝ H => f ((toDual ℝ H).symm d.toStrongDual))
    convert WeakDual.eval_continuous ((toDual ℝ H).symm f) using 1
    funext d
    rw [← toDual_symm_apply (y := f), real_inner_comm, toDual_symm_apply]
    exact WeakDual.toStrongDual_apply d _
  have hsurjective : Function.Surjective fromDual := by
    intro x
    refine ⟨StrongDual.toWeakDual (toDual ℝ H ((toWeakSpace ℝ H).symm x)), ?_⟩
    simp [fromDual]
  let : SigmaCompactSpace (WeakDual ℝ H) := by
    refine ⟨⟨fun n => WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (n : ℝ),
      fun n => WeakDual.isCompact_closedBall 0 (n : ℝ), ?_⟩⟩
    rw [← preimage_iUnion, Metric.iUnion_closedBall_nat, preimage_univ]
  exact ⟨hsurjective.range_eq ▸ isSigmaCompact_range hcontinuous⟩

/-- Each compact set avoiding zero contains at most countably many coordinate unit vectors. -/
private theorem puncturedLp_not_sigmaCompact (ι : Type u) [Uncountable ι] :
    ¬ IsSigmaCompact {x : WeakSpace ℝ (lp (fun _ : ι => ℝ) 2) | x ≠ 0} := by
  classical
  let H := lp (fun _ : ι => ℝ) 2
  let unitVector (i : ι) : WeakSpace ℝ H := toWeakSpace ℝ H (lp.single 2 i 1)
  have hne (i : ι) : unitVector i ≠ 0 := by
    intro heq
    have hz : lp.single 2 i (1 : ℝ) = (0 : H) :=
      (toWeakSpace ℝ H).injective (heq.trans (map_zero _).symm)
    have h := congrArg (fun x : H => x i) hz
    simp at h
  have hlimit : Tendsto unitVector (cocountable : Filter ι) (𝓝 0) := by
    let eval (x : WeakSpace ℝ H) (f : StrongDual ℝ H) : ℝ := f ((toWeakSpace ℝ H).symm x)
    have heval : IsInducing eval := ⟨rfl⟩
    rw [heval.tendsto_nhds_iff, tendsto_pi_nhds]
    intro f
    let v : H := (toDual ℝ H).symm f
    have hvalues : ∀ᶠ i in (cocountable : Filter ι), f (lp.single 2 i 1) = 0 := by
      apply mem_cocountable.mpr
      refine (lp.summable_inner (𝕜 := ℝ) v v).countable_support.mono ?_
      intro i hi
      change f (lp.single 2 i 1) ≠ 0 at hi
      apply Function.mem_support.mpr
      intro hv
      have hvi : v i = 0 := inner_self_eq_zero.mp hv
      apply hi
      rw [← toDual_symm_apply (y := f), lp.inner_single_right]
      change inner ℝ (v i) 1 = 0
      rw [hvi, inner_zero_left]
    change Tendsto (fun i => f (lp.single 2 i 1)) _ (𝓝 (f 0))
    rw [map_zero]
    exact tendsto_nhds_of_eventually_eq hvalues
  rintro ⟨K, hcompact, hcover⟩
  have hcountable (n : ℕ) : (unitVector ⁻¹' K n).Countable := by
    have hzero : (0 : WeakSpace ℝ H) ∉ K n := by
      intro h
      have hm : (0 : WeakSpace ℝ H) ∈ ⋃ j, K j := mem_iUnion.mpr ⟨n, h⟩
      rw [hcover] at hm
      exact hm rfl
    have havoid : unitVector ⁻¹' (K n)ᶜ ∈ (cocountable : Filter ι) :=
      hlimit ((hcompact n).isClosed.isOpen_compl.mem_nhds hzero)
    simpa only [preimage_compl, compl_compl] using mem_cocountable.mp havoid
  apply not_countable_univ (α := ι)
  refine (countable_iUnion hcountable).mono fun i _ => ?_
  have hi : unitVector i ∈ ⋃ n, K n := by
    rw [hcover]
    exact hne i
  obtain ⟨n, hn⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨n, hn⟩

private theorem lp_not_finiteDimensional (ι : Type u) [Infinite ι] :
    ¬ FiniteDimensional ℝ (lp (fun _ : ι => ℝ) 2) := by
  classical
  intro hfinite
  let b : HilbertBasis ι ℝ (lp (fun _ : ι => ℝ) 2) := ⟨LinearIsometryEquiv.refl ℝ _⟩
  have : Finite ι := b.orthonormal.linearIndependent.finite
  exact _root_.not_finite ι

end OMA.S_mo_133843

open OMA.S_mo_133843

/-- The real Hilbert space with one coordinate per real number refutes the universal claim. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_133843.main) := by
  intro hall
  let ι := ULift ℝ
  let H := lp (fun _ : ι => ℝ) 2
  obtain ⟨g⟩ := hall ℝ H (lp_not_finiteDimensional ι)
  let : SigmaCompactSpace (WeakSpace ℝ H) := weakSigmaCompact H
  let f (x : WeakSpace ℝ H) : WeakSpace ℝ H := (g x).val
  have hcontinuous : Continuous f := continuous_subtype_val.comp g.continuous
  have hrange : range f = {x | x ≠ 0} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (g y).property
    · intro hx
      obtain ⟨y, hy⟩ := g.surjective ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  exact puncturedLp_not_sigmaCompact ι (hrange ▸ isSigmaCompact_range hcontinuous)
