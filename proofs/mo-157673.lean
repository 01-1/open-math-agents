import OMAStatements.S_mo_157673
import Mathlib
open OMA.S_mo_157673
open MvPolynomial
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157673.main) := by
  intro h
  let F : MvPolynomial (Fin 2) ℤ := X 0
  have hd : F.totalDegree = 1 := totalDegree_X 0
  obtain ⟨c,C,hc,hC,T,hT⟩ := h 2 (by decide) F (by rw [hd]; norm_num) 1 (by norm_num)
  let box : Set (Fin 2 → ℤ) := Set.pi Set.univ (fun _ => Set.Icc (-2) 2)
  have hf : box.Finite := Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  let t := max (max T 1) ((box.ncard : ℝ) / c + 1)
  have ht : T ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  have hsub : {x : Fin 2 → ℤ | |(MvPolynomial.eval x F : ℤ)| ≤ t ∧
      (∃ i, (1 : ℝ) < |(x i : ℝ)|) ∧ ∀ i, |(x i : ℝ)| ≤ 2 * 1} ⊆ box := by
    intro x hx i _
    have hi := abs_le.mp (hx.2.2 i)
    norm_num at hi
    constructor
    · exact_mod_cast hi.1
    · exact_mod_cast hi.2
  have hnc := Set.ncard_le_ncard hsub hf
  have hu : (count 2 F t 1 : ℝ) ≤ box.ncard := by
    change count 2 F t 1 ≤ box.ncard at hnc
    exact_mod_cast hnc
  have hl := (hT t ht).1
  rw [hd] at hl
  norm_num at hl
  have hh : (box.ncard : ℝ) / c < t :=
    lt_of_lt_of_le (by linarith : (box.ncard : ℝ) / c < (box.ncard : ℝ) / c + 1)
      (le_max_right _ _)
  have hprod := (div_lt_iff₀ hc).mp hh
  nlinarith [mul_nonneg (show 0 ≤ c * t by positivity) (sub_nonneg.mpr ht1)]
