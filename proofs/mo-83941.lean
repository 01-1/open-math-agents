import OMAStatements.S_mo_83941
import Mathlib
open MeasureTheory ProbabilityTheory
theorem OMA.solution : type_of% @OMA.S_mo_83941.main := by
 intro X _ _ _ _ π _ P _ A hA f g hf hg μ D d u v hu hv
 have hD : MeasurableSet D := measurable_snd hA
 have ha : IntegrableOn u D μ := hu.integrableOn
 have h1 : (∫ p in D, d p * (g p.2 - g p.1) ∂μ) = (∫ p in D, v p ∂μ) - ∫ p in D, u p ∂μ := by
   rw [← integral_sub hv ha]; simp only [v,u,mul_sub]
 have h2 : (∫ p in D, d p * (g p.1 + g p.2) ∂μ) = (∫ p in D, u p ∂μ) + ∫ p in D, v p ∂μ := by
   rw [← integral_add ha hv]; simp only [v,u,mul_add]
 have h3 := integral_add_compl hD hu
 have h4 : (∫ x in A, (∫ y, (f y - f x) ∂P x) * g x ∂π) = ∫ p, u p ∂μ := by
   dsimp only [μ]; rw [Measure.integral_compProd hu]; simp only [u,d,integral_mul_const]
 rw [h1,h2,h4]; linarith
