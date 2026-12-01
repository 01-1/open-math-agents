import OMAStatements.S_mo_473190
import Mathlib
open OMA.S_mo_473190
private lemma tiny {z : ℤ} {t w : ℝ} (hw : w < 1) (ht : 0 ≤ t) (ht' : t ≤ w) (h : 0 ≤ (z : ℝ) + t) (h' : (z : ℝ) + t ≤ w) : z = 0 := by
  have a : (-1 : ℝ) < z := by linarith
  have b : (z : ℝ) < 1 := by linarith
  have c : (-1 : ℤ) < z := by exact_mod_cast a
  have d : z < 1 := by exact_mod_cast b
  omega

theorem OMA.solution : type_of% @OMA.S_mo_473190.main := by
  intro r hr
  have hp : 0 < r := by linarith
  have hw : r⁻¹ < 1 := by simpa using (div_lt_one hp).2 hr
  constructor
  · rw [rect, rect, Real.volume_Icc_pi, Real.volume_Icc_pi]
    norm_num [Fin.prod_univ_two]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    simp
  · rintro ⟨A,t,he⟩
    let f := fun x : Plane => (A.map (Int.cast : ℤ → ℝ)).mulVec x + t
    have bounds (x : Plane) (hx : x ∈ rect 1 1) : 0 ≤ f x 0 ∧ f x 0 ≤ 1/r := by
      have hh : f x ∈ rect (1/r) r := he ▸ Set.mem_image_of_mem _ hx
      exact ⟨hh.1 0, hh.2 0⟩
    have box (a b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) : ![a,b] ∈ rect 1 1 := by
      constructor <;> intro i <;> fin_cases i <;> simp_all [Set.mem_Icc]
    have h0 := bounds _ (box 0 0 (by constructor <;> norm_num) (by constructor <;> norm_num))
    have h1 := bounds _ (box 1 0 (by constructor <;> norm_num) (by constructor <;> norm_num))
    have h2 := bounds _ (box 0 1 (by constructor <;> norm_num) (by constructor <;> norm_num))
    simp [f] at h0 h1 h2
    have az := tiny hw h0.1 h0.2 h1.1 h1.2
    have bz := tiny hw h0.1 h0.2 h2.1 h2.2
    have constancy (y : Plane) (hy : y ∈ rect (1/r) r) : y 0 = t 0 := by
      rw [← he] at hy
      obtain ⟨x,_,rfl⟩ := hy
      change (∑ i, (A 0 i : ℝ) * x i) + t 0 = t 0
      simp [Fin.sum_univ_two, az, bz]
    have lo : (0 : Plane) ∈ rect (1/r) r := by
      refine ⟨le_rfl, ?_⟩
      intro i; fin_cases i <;> simp <;> positivity
    have hi : ![1/r,r] ∈ rect (1/r) r := ⟨lo.2,le_rfl⟩
    have h := (constancy _ hi).trans (constancy _ lo).symm
    change 1/r = 0 at h
    exact (ne_of_gt (by positivity : 0 < 1/r)) h
