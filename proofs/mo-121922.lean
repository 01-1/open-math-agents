import OMAStatements.S_mo_121922

namespace OMA.X_mo_121922

open OMA.S_mo_121922

def Lw {n : ℕ} (w : Fin n × Fin n → ℝ) (P : Joint n) : ℝ := ∑ ij, w ij * P ij

theorem Lw_nonneg {n : ℕ} (w : Fin n × Fin n → ℝ)
    (hw : ∀ p ∈ stdSimplex ℝ (Fin n), 0 ≤ Lw w (productLaw p)) :
    ∀ P ∈ mixtures n, 0 ≤ Lw w P := by
  have hconv : Convex ℝ {P : Joint n | 0 ≤ Lw w P} := by
    intro x hx y hy a b ha hb _
    have e : Lw w (a • x + b • y) = a * Lw w x + b * Lw w y := by
      simp only [Lw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ij _ => ?_
      ring
    show 0 ≤ Lw w (a • x + b • y)
    rw [e]
    have hx' : 0 ≤ Lw w x := hx
    have hy' : 0 ≤ Lw w y := hy
    positivity
  have hclosed : IsClosed {P : Joint n | 0 ≤ Lw w P} := by
    apply isClosed_le continuous_const
    exact continuous_finset_sum _ fun ij _ => continuous_const.mul (continuous_apply ij)
  intro P hP
  have hsub : productLaw '' stdSimplex ℝ (Fin n) ⊆ {P : Joint n | 0 ≤ Lw w P} := by
    rintro _ ⟨p, hp, rfl⟩
    exact hw p hp
  exact closure_minimal (convexHull_min hsub hconv) hclosed hP

theorem exp_eq {n : ℕ} (P : Joint n) (h : Fin n → ℝ) :
    expectation P h = Lw (fun ij => h ij.1 * h ij.2) P := by
  unfold expectation Lw
  rw [Fintype.sum_prod_type]

def w5 : Fin 5 × Fin 5 → ℝ := fun ij =>
  if (ij.2 : ℕ) = ((ij.1 : ℕ) + 1) % 5 then 1 - 4 else 1

theorem gap_eq (P : Joint 5) : cycleGap P = Lw w5 P := by
  unfold cycleGap Lw w5
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_five]
  simp
  ring

theorem horn (p : Fin 5 → ℝ) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ (p 0 + p 1 + p 2 + p 3 + p 4) ^ 2 -
      4 * (p 0 * p 1 + p 1 * p 2 + p 2 * p 3 + p 3 * p 4 + p 4 * p 0) := by
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3; have h4 := hp 4
  by_cases c0 : p 3 ≤ p 4
  · nlinarith [sq_nonneg (p 0 - p 1 + p 2 + p 3 - p 4), mul_nonneg h1 h3,
      mul_nonneg h2 (sub_nonneg.mpr c0)]
  by_cases c1 : p 4 ≤ p 0
  · nlinarith [sq_nonneg (p 1 - p 2 + p 3 + p 4 - p 0), mul_nonneg h2 h4,
      mul_nonneg h3 (sub_nonneg.mpr c1)]
  by_cases c2 : p 0 ≤ p 1
  · nlinarith [sq_nonneg (p 2 - p 3 + p 4 + p 0 - p 1), mul_nonneg h3 h0,
      mul_nonneg h4 (sub_nonneg.mpr c2)]
  by_cases c3 : p 1 ≤ p 2
  · nlinarith [sq_nonneg (p 3 - p 4 + p 0 + p 1 - p 2), mul_nonneg h4 h1,
      mul_nonneg h0 (sub_nonneg.mpr c3)]
  by_cases c4 : p 2 ≤ p 3
  · nlinarith [sq_nonneg (p 4 - p 0 + p 1 + p 2 - p 3), mul_nonneg h0 h2,
      mul_nonneg h1 (sub_nonneg.mpr c4)]
  push Not at c0 c1 c2 c3 c4
  linarith

def G : Fin 5 → Fin 5 → ℝ :=
  ![![6, 7, 5, 0, 5], ![7, 18, 18, 1, 0], ![5, 18, 26, 7, 0], ![0, 1, 7, 5, 2], ![5, 0, 0, 2, 9]]

noncomputable def Pw : Joint 5 := fun ij => G ij.1 ij.2 / 154

end OMA.X_mo_121922

open OMA.X_mo_121922 in
theorem OMA.solution : type_of% @OMA.S_mo_121922.main := by
  have part1 : ∀ (n : ℕ) (P : OMA.S_mo_121922.Joint n), P ∈ OMA.S_mo_121922.mixtures n →
      ∀ h : Fin n → ℝ, 0 ≤ OMA.S_mo_121922.expectation P h := by
    intro n P hP h
    rw [exp_eq]
    refine Lw_nonneg _ (fun p _ => ?_) P hP
    rw [← exp_eq]
    have : OMA.S_mo_121922.expectation (OMA.S_mo_121922.productLaw p) h =
        (∑ i, h i * p i) ^ 2 := by
      unfold OMA.S_mo_121922.expectation OMA.S_mo_121922.productLaw
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this]
    positivity
  have part2 : ∀ P ∈ OMA.S_mo_121922.mixtures 5, 0 ≤ OMA.S_mo_121922.cycleGap P := by
    intro P hP
    rw [gap_eq]
    refine Lw_nonneg _ (fun p hp => ?_) P hP
    rw [← gap_eq]
    have hs : ∑ i, p i = 1 := hp.2
    have h := horn p hp.1
    simp only [Fin.sum_univ_five] at hs
    unfold OMA.S_mo_121922.cycleGap OMA.S_mo_121922.productLaw
    simp only [Fin.sum_univ_five]
    nlinarith [h, hs]
  refine ⟨part1, part2, Pw, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Pw, G]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Pw, G]
  · simp [Fin.sum_univ_five, Pw, G]
    norm_num
  · intro h
    have e : OMA.S_mo_121922.expectation Pw h =
        ((-h 0 - 4 * h 1 - 4 * h 2 + 0 * h 3 + h 4) ^ 2 +
          (2 * h 0 + h 1 - h 2 - h 3 + 2 * h 4) ^ 2 +
          (h 0 + h 1 + 3 * h 2 + 2 * h 3 + 2 * h 4) ^ 2) / 154 := by
      unfold OMA.S_mo_121922.expectation
      simp only [Fin.sum_univ_five, Pw, G]
      simp
      ring
    rw [e]
    positivity
  · unfold OMA.S_mo_121922.cycleGap
    simp [Fin.sum_univ_five, Pw, G]
    norm_num
  · intro hP
    have := part2 Pw hP
    have h2 : OMA.S_mo_121922.cycleGap Pw < 0 := by
      unfold OMA.S_mo_121922.cycleGap
      simp [Fin.sum_univ_five, Pw, G]
      norm_num
    linarith
