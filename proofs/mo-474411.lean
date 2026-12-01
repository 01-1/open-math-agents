import OMAStatements.S_mo_474411
import Mathlib
open OMA.S_mo_474411 Set
private noncomputable def K (t s : ℝ) := 2/t + (-6/t^2)*s
private lemma mass (t : ℝ) (ht : t ≠ 0) : (∫ s in 0..t, K t s) = -1 := by
  unfold K
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => 2/t) (g := fun s : ℝ => (-6/t^2)*s) (continuous_const.intervalIntegrable ..) ((continuous_const.mul continuous_id).intervalIntegrable ..), intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [sub_zero, smul_eq_mul]
  field_simp <;> ring
private lemma moment (t : ℝ) (ht : t ≠ 0) : (∫ s in 0..t, K t s * s) = -t := by
  have e : (fun s => K t s * s) = fun s => (2/t)*s + (-6/t^2)*s^2 := by funext s; unfold K; ring
  rw [e, intervalIntegral.integral_add (f := fun s : ℝ => (2/t)*s) (g := fun s : ℝ => (-6/t^2)*s^2) ((continuous_const.mul continuous_id).intervalIntegrable ..) ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable ..), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num
  field_simp <;> ring
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474411.main) := by
  intro h
  have hc : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) Delta := by
    unfold K
    apply ContinuousOn.add
    · exact continuousOn_const.div continuous_fst.continuousOn (fun p hp => ne_of_gt (lt_of_lt_of_le hp.1 hp.2.1))
    · apply ContinuousOn.mul _ continuous_snd.continuousOn
      exact continuousOn_const.div (continuous_fst.pow 2).continuousOn (fun p hp => pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hp.1 hp.2.1)))
  have hb : ∀ t ∈ D, ∃ M : ℝ, ∀ s ∈ Ioc 0 t, |K t s| ≤ M := by
    intro t ht
    refine ⟨|2/t| + |(-6/t^2)| * t, ?_⟩
    intro s hs
    unfold K
    calc
      _ ≤ |2/t| + |(-6/t^2)*s| := abs_add_le ..
      _ ≤ _ := by rw [abs_mul, abs_of_pos hs.1]; gcongr; exact hs.2
  obtain ⟨x, _, hu⟩ := h K (fun _ => 0) hc continuousOn_const hb (fun t ht => mass t ht.1.ne')
  have hz : Sol K (fun _ => 0) (fun _ => 0) := ⟨continuousOn_const, ⟨0, by simp⟩, by simp⟩
  have hi : Sol K (fun _ => 0) id := by
    refine ⟨continuous_id.continuousOn, ⟨1, fun t ht => ?_⟩, fun t ht => ?_⟩
    · exact (abs_of_pos ht.1).le.trans ht.2
    · change t + (∫ s in 0..t, K t s * s) = 0
      rw [moment t ht.1.ne', add_neg_cancel]
  obtain ⟨a, ha⟩ := hu _ hz
  obtain ⟨b, hb'⟩ := hu _ hi
  have h1 : (1:ℝ) ∈ D := by norm_num [D]
  have h2 : (1/2:ℝ) ∈ D := by norm_num [D]
  have A := ha _ h1
  have B := ha _ h2
  have C := hb' _ h1
  have E := hb' _ h2
  simp only [id_eq] at C E
  linarith
