import OMAStatements.S_mo_209995

open MeasureTheory
open scoped ENNReal

namespace OMA.X_mo_209995

private noncomputable def active {Ω ι : Type*} (s : Finset ι) (E : ι → Set Ω)
    (x : Ω) : Finset ι := by
  classical
  exact s.filter (fun i => x ∈ E i)

private theorem countBound {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (E : ι → Set Ω) (S : Set Ω)
    (m : ℕ) (b : ℝ≥0∞) (hE : ∀ i ∈ s, MeasurableSet (E i))
    (hb : ∀ i ∈ s, μ (E i) ≤ b)
    (hm : ∀ x ∈ S, m ≤ (active s E x).card) :
    (m : ℝ≥0∞) * μ S ≤ (s.card : ℝ≥0∞) * b := by
  classical
  let f (i : ι) := (E i).indicator (fun _ => (1 : ℝ≥0∞))
  have hf (i) (hi : i ∈ s) : Measurable (f i) :=
    measurable_const.indicator (hE i hi)
  have hsub : S ⊆ {x | (m : ℝ≥0∞) ≤ ∑ i ∈ s, f i x} := by
    intro x hx
    have hcount : (∑ i ∈ s, f i x) =
        ((active s E x).card : ℝ≥0∞) := by
      simp [active, f, Set.indicator_apply]
    change (m : ℝ≥0∞) ≤ ∑ i ∈ s, f i x
    rw [hcount]
    exact_mod_cast hm x hx
  calc
    (m : ℝ≥0∞) * μ S ≤ (m : ℝ≥0∞) * μ {x | (m : ℝ≥0∞) ≤ ∑ i ∈ s, f i x} :=
      by gcongr
    _ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ :=
      mul_meas_ge_le_lintegral (Finset.measurable_sum s hf) _
    _ = ∑ i ∈ s, μ (E i) := by
      rw [lintegral_finsetSum s (fun i hi => measurable_const.indicator (hE i hi))]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [lintegral_indicator_const (hE i hi)]
    _ ≤ (s.card : ℝ≥0∞) * b := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hb

end OMA.X_mo_209995

open OMA.S_mo_209995 OMA.X_mo_209995

theorem OMA.solution : type_of% @OMA.S_mo_209995.main := by
  classical
  intro Ω _ μ _ n k A hA α hα hPair
  dsimp only
  let S := {x | k ≤ (hits A x).card}
  change (k : ℝ≥0∞) * μ S ≤ _ ∧ (2 ≤ k → _)
  constructor
  · simpa using countBound μ Finset.univ A S k α (fun i _ => hA i)
      (fun i _ => hα i) (fun x hx => hx)
  · intro _
    let s := (Finset.univ : Finset (Fin n)).offDiag
    let E (i : Fin n × Fin n) := A i.1 ∩ A i.2
    have hE (i) (_ : i ∈ s) : MeasurableSet (E i) := (hA i.1).inter (hA i.2)
    have hb (i) (hi : i ∈ s) : μ (E i) ≤ α ^ 2 :=
      hPair i.1 i.2 (Finset.mem_offDiag.mp hi).2.2
    have hm (x) (hx : x ∈ S) :
        k * (k - 1) ≤ (active s E x).card := by
      have hs : active s E x = (hits A x).offDiag := by
        ext i
        simp only [active, s, E, hits, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
          true_and, Set.mem_inter_iff]
        tauto
      rw [hs, Finset.offDiag_card, ← Nat.mul_sub_one]
      exact Nat.mul_le_mul hx (Nat.sub_le_sub_right hx 1)
    simpa [s, Finset.offDiag_card, Nat.mul_sub_one] using countBound μ s E S (k * (k - 1)) (α ^ 2) hE hb hm
