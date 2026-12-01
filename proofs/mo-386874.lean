import OMAStatements.S_mo_386874
import Mathlib
open MeasureTheory OMA.S_mo_386874
open scoped ENNReal
private abbrev P := ℝ × ℝ
private noncomputable def law (a b : P) : Measure P := (2:ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b)
private instance (a b : P) : IsProbabilityMeasure (law a b) := ⟨by norm_num [law, Measure.smul_apply, Measure.add_apply, ENNReal.inv_two_add_inv_two]⟩
private theorem intg (f : P → ℝ) (a b : P) : Integrable f (law a b) := by
  apply Integrable.smul_measure _ (by norm_num)
  exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
private theorem expLaw (f : P → ℝ) (a b : P) : (∫ z, f z ∂(law a b)) = (f a + f b)/2 := by
  rw [law, integral_smul_measure, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp [div_eq_inv_mul]
private noncomputable abbrev M := law (0,0) (1,4)
private noncomputable abbrev N := law (0,4) (1,0)
private def big (f : P → ℝ) := (∀ y, Continuous (fun x => f (x,y))) ∧ ∀ x, LipschitzWith 1 (fun y => f (x,y))
private noncomputable def c (x : ℝ) := max (-1) (min 1 (2*x-1))
private noncomputable def test (p : P) := c p.1 * p.2
private theorem testBig : big test := by
  constructor
  · intro y; unfold test c; fun_prop
  · intro x; apply LipschitzWith.of_dist_le_mul; intro u v
    simp only [Real.dist_eq, test, NNReal.coe_one, one_mul, ← mul_sub, abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    exact abs_le.mpr ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386874.main) := by
  intro claim
  have eqn := claim ℝ ℝ M N ⟨(0,0), intg _ _ _, intg _ _ _⟩ (by simp [law, Measure.map_smul, Measure.map_add _ _ measurable_fst, Measure.map_dirac])
  change sSup (values M N (LipschitzWith 1)) = sSup (values M N big) at eqn
  have upper : sSup (values M N (LipschitzWith 1)) ≤ 1 := by
    apply csSup_le
    · exact ⟨_, (fun _ => 0), LipschitzWith.const' 0, intg _ _ _, intg _ _ _, rfl⟩
    · rintro _ ⟨f,h,_,_,rfl⟩
      rw [expLaw, expLaw]
      have A := h.dist_le_mul (0,0) (1,0)
      have B := h.dist_le_mul (1,4) (0,4)
      norm_num [Prod.dist_eq, Real.dist_eq, abs_le] at A B
      linarith
  have bounded : BddAbove (values M N big) := by
    refine ⟨4, ?_⟩
    rintro _ ⟨f,h,_,_,rfl⟩
    rw [expLaw, expLaw]
    have A := (h.2 0).dist_le_mul 0 4
    have B := (h.2 1).dist_le_mul 4 0
    norm_num [Real.dist_eq, abs_le] at A B
    linarith
  have mem : (4:ℝ) ∈ values M N big := by
    refine ⟨test,testBig,intg _ _ _,intg _ _ _,?_⟩
    rw [expLaw, expLaw]; norm_num [test,c]
  have lower := le_csSup bounded mem
  linarith
