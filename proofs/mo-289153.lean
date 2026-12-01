import OMAStatements.S_mo_289153
import Mathlib
open OMA.S_mo_289153 Filter Topology Matrix
namespace TransposeExample
private def B (z : ℂ) : Mat 3 := !![0,1,0; 0,z^2,z; 0,0,2*z^2]
private def S (z : ℂ) : Mat 3 := !![1,1,1; 0,z^2,2*z^2; 0,0,2*z^3]
private lemma diagB {z : ℂ} (hz : z ≠ 0) : Diagable (B z) := by
  refine ⟨S z, ![0,z^2,2*z^2], ?_, ?_⟩
  · simp [S, Matrix.det_fin_three]; positivity
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B,S, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> ring
private lemma nodiag : ¬ Diagable (B 0) := by
  rintro ⟨R,d,hR,e⟩
  have row (j : Fin 3) : R 1 j = 0 := by
    have a := congrArg (fun X : Mat 3 => X 0 j) e
    have b := congrArg (fun X : Mat 3 => X 1 j) e
    simp only [Matrix.mul_diagonal] at a b
    simp [B, Matrix.mul_apply, Fin.sum_univ_succ] at a b
    rcases b with h | h
    · exact h
    · simpa [h] using a
  apply hR
  simp [Matrix.det_fin_three,row]
private lemma entries {z : ℂ} (hz : z ≠ 0) {P : Mat 3} (e : B z * P = P * (B z).transpose) : P 1 1 = z^2 * P 1 0 + z * P 2 0 ∧ P 1 2 = 2*z^2*P 0 2 ∧ P 2 1 = 2*z^2*P 2 0 ∧ P 2 2 = z*P 1 2 := by
  have entry (i j : Fin 3) := congrArg (fun X : Mat 3 => X i j) e
  have a := entry 1 0
  have b := entry 0 2
  have c := entry 2 0
  have d := entry 1 2
  simp [B, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] at a b c d
  refine ⟨by linear_combination -a, by linear_combination b, by linear_combination -c, ?_⟩
  apply mul_left_cancel₀ hz
  linear_combination d
end TransposeExample
open TransposeExample
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289153.main) := by
  intro H
  let t (k : ℕ) : ℂ := 1 / ((k : ℂ) + 1)
  have ht (k) : t k ≠ 0 := by dsimp [t]; exact div_ne_zero one_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)
  have lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have cont : Continuous B := by unfold B; fun_prop
  obtain ⟨P,φ,Q,hP,hφ,hQ,hu⟩ := H 3 (by decide) (B 0) (fun k => B (t k)) nodiag (fun k => diagB (ht k)) (cont.continuousAt.tendsto.comp lim)
  have zlim := lim.comp hφ.tendsto_atTop
  have qlim (i j : Fin 3) := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hQ) i)) j
  have ent (k) := entries (ht (φ k)) (hP (φ k)).2
  have r11 : Q 1 1 = 0 := by
    have h := ((zlim.pow 2).mul (qlim 1 0)).add (zlim.mul (qlim 2 0))
    apply tendsto_nhds_unique (qlim 1 1)
    simpa [Function.comp_def, fun k => (ent k).1] using h
  have r12 : Q 1 2 = 0 := by
    have h := ((tendsto_const_nhds (x := (2:ℂ))).mul (zlim.pow 2)).mul (qlim 0 2)
    apply tendsto_nhds_unique (qlim 1 2)
    simpa [Function.comp_def, fun k => (ent k).2.1] using h
  have r21 : Q 2 1 = 0 := by
    have h := ((tendsto_const_nhds (x := (2:ℂ))).mul (zlim.pow 2)).mul (qlim 2 0)
    apply tendsto_nhds_unique (qlim 2 1)
    simpa [Function.comp_def, fun k => (ent k).2.2.1] using h
  have r22 : Q 2 2 = 0 := by
    have h := zlim.mul (qlim 1 2)
    apply tendsto_nhds_unique (qlim 2 2)
    simpa [Function.comp_def, fun k => (ent k).2.2.2] using h
  apply hu
  simp [Matrix.det_fin_three,r11,r12,r21,r22]
