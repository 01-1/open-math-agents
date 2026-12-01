import OMAStatements.S_arxiv_2503_09909
-- Credit: @Oceanswave

/-! Irrationality of `x` over `K` forces the quadratic Pell norm to equal the determinant of the
continuant matrix, which is `(-1)^period.length`. -/

open scoped Classical
open OMA.S_arxiv_2503_09909 (step unstep continuant FixedBy)

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_09909.main := by
  intro K x hx2 hx period _
  have hfixed : ∀ N : Matrix (Fin 2) (Fin 2) K, FixedBy N x →
      (N 0 0 : ℝ) ^ 2 - x ^ 2 * (N 1 0 : ℝ) ^ 2 = (N.det : ℝ) := by
    intro N hN
    have hlin : (N 0 0 : ℝ) * x + (N 0 1 : ℝ) = (N 1 0 : ℝ) * x ^ 2 + (N 1 1 : ℝ) * x := by
      unfold FixedBy at hN; rw [hN]; ring
    have hdiag : (N 0 0 : ℝ) = (N 1 1 : ℝ) := by
      by_contra hne
      have hdiff : (N 0 0 : ℝ) - (N 1 1 : ℝ) ≠ 0 := sub_ne_zero.mpr hne
      have hxe : x = ((N 1 0 : ℝ) * x ^ 2 - (N 0 1 : ℝ)) / ((N 0 0 : ℝ) - (N 1 1 : ℝ)) := by
        rw [eq_div_iff hdiff]; linarith
      exact hx (hxe ▸ K.div_mem (K.sub_mem (K.mul_mem (N 1 0).2 hx2) (N 0 1).2)
        (K.sub_mem (N 0 0).2 (N 1 1).2))
    have hoff : (N 0 1 : ℝ) = (N 1 0 : ℝ) * x ^ 2 := by rw [hdiag] at hlin; linarith
    rw [Matrix.det_fin_two, Subfield.coe_sub, Subfield.coe_mul, Subfield.coe_mul, ← hdiag, hoff]
    ring
  have hdet_all : ∀ l : List K, (continuant l).det = (-1 : K) ^ l.length := by
    intro l
    induction l with
    | nil => simp [continuant]
    | cons a l ih =>
      simp only [continuant, List.map_cons, List.prod_cons, Matrix.det_mul,
        List.length_cons, pow_succ']
      rw [← show continuant l = (l.map step).prod from rfl, ih]
      simp only [step, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
  have hdet : (continuant period).det = (-1 : K) ^ period.length := hdet_all period
  have hcoe : (((-1 : K) ^ period.length : K) : ℝ) = (-1 : ℝ) ^ period.length := by
    simp [SubmonoidClass.coe_pow]
  refine ⟨fun h => by rw [hfixed _ h, hdet, hcoe], fun a₀ h => ?_⟩
  let M := step a₀ * continuant period
  have h0 : (M * unstep a₀) 0 0 = M 0 1 := by simp [Matrix.mul_apply, unstep, Fin.sum_univ_two]
  have h1 : (M * unstep a₀) 1 0 = M 1 1 := by simp [Matrix.mul_apply, unstep, Fin.sum_univ_two]
  have hMdet : (M * unstep a₀).det = (-1 : K) ^ period.length := by
    have hs : (step a₀).det = -1 := by simp [step, Matrix.det_fin_two]
    have hu : (unstep a₀).det = -1 := by simp [unstep, Matrix.det_fin_two]
    simp only [M, Matrix.det_mul, hdet, hs, hu]; ring
  have hres := hfixed (M * unstep a₀) h
  rwa [h0, h1, hMdet, hcoe] at hres
