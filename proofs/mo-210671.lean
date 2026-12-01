import OMAStatements.S_mo_210671
import Mathlib
open MeasureTheory ProbabilityTheory Set OMA.S_mo_210671
private lemma mep (n : ℕ) : Measurable (epoch n) := by
  unfold epoch
  fun_prop
 theorem OMA.solution : type_of% @OMA.S_mo_210671.main := by
  intro Ω m P p ν μ Z hm hi hl hw hp x
  let v := fun (ω : Ω) i => Z i ω
  let C := fun (n : ℕ) => {z : ℕ → ℝ | epoch n z ≤ z 0 ∧ z 0 < epoch (n+1) z ∧ epoch (n+1) z ≤ x}
  have mc (n : ℕ) : MeasurableSet (C n) := (measurableSet_le (mep n) (measurable_pi_apply 0)).inter ((measurableSet_lt (measurable_pi_apply 0) (mep _)).inter (measurableSet_le (mep _) measurable_const))
  have mv : Measurable v := measurable_pi_lambda _ hm
  have law : P.map v = Measure.infinitePi (laws ν μ) := by
    rw [show laws ν μ = (fun i => P.map (Z i)) from funext (fun i => (hl i).symm)]
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp hi
  have mono (ω : Ω) : Monotone (fun n => epoch n (v ω)) := by
    apply monotone_nat_of_le_succ
    intro n
    simp [epoch, Finset.sum_range_succ, v, (hp n ω).le]
  have dis : Pairwise (Function.onFun Disjoint (fun n => v ⁻¹' C n)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω (a : epoch i (v ω) ≤ _ ∧ _ ∧ _) (b : epoch j (v ω) ≤ _ ∧ _ ∧ _)
    rcases lt_or_gt_of_ne hij with h|h
    · exact (not_lt_of_ge ((mono ω (Nat.succ_le_of_lt h)).trans b.1)) a.2.1
    · exact (not_lt_of_ge ((mono ω (Nat.succ_le_of_lt h)).trans a.1)) b.2.1
  classical
  have E : {ω | ∃ n, Z 0 ω < epoch n (v ω) ∧ epoch n (v ω) ≤ x} = ⋃ n, v ⁻¹' C n := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, C]
    constructor
    · rintro ⟨k,hk,hx⟩
      have h : ∃ n, Z 0 ω < epoch n (v ω) := ⟨k,hk⟩
      have hs := Nat.find_spec h
      have he := (mono ω (Nat.find_min' h hk)).trans hx
      cases eqn : Nat.find h with
      | zero => rw [eqn] at hs; simp [epoch] at hs; exact (not_lt_of_ge (hw ω) hs).elim
      | succ n =>
        have hn := Nat.find_min h (show n < Nat.find h by omega)
        exact ⟨n, le_of_not_gt hn, eqn ▸ hs, eqn ▸ he⟩
    · rintro ⟨n,-,a,b⟩; exact ⟨n+1,a,b⟩
  change P {ω | ∃ n, Z 0 ω < epoch n (v ω) ∧ epoch n (v ω) ≤ x} = _
  rw [E, measure_iUnion dis (fun i => mv (mc i))]
  apply tsum_congr
  intro n
  change P (v ⁻¹' C n) = Measure.infinitePi _ (C n)
  rw [← law, Measure.map_apply mv (mc n)]
