import OMAStatements.S_mo_161039
import Mathlib
open MeasureTheory Set
open scoped ENNReal
open OMA.S_mo_161039
theorem OMA.solution : type_of% @OMA.S_mo_161039.main := by
 intro p hp m hm σ hσ A hA
 let e := homeomorphUnitSphereProd (E p)
 let g := gaussianPDF m σ
 have hg : Measurable g := by unfold g gaussianPDF; fun_prop
 have ha : MeasurableSet (Subtype.val '' A : Set (E p)) :=
   (MeasurableEmbedding.subtype_coe (Metric.isClosed_sphere.measurableSet)).measurableSet_image.mpr hA
 let B := {x : E p | ‖x‖⁻¹ • x ∈ Subtype.val '' A}
 have hB : MeasurableSet B := ha.preimage (by fun_prop : Measurable (fun x : E p => ‖x‖⁻¹ • x))
 change (volume.withDensity g) B = _
 rw [withDensity_apply _ hB, ← lintegral_indicator hB]
 let f := fun z : Metric.sphere (0 : E p) 1 × Set.Ioi (0 : ℝ) => A.indicator (fun u => g ((z.2 : ℝ) • (u : E p))) z.1
 have H := ((volume : Measure (E p)).measurePreserving_homeomorphUnitSphereProd).lintegral_comp_emb e.measurableEmbedding f
 rw [finrank_euclideanSpace, Fintype.card_fin] at H
 convert H using 1
 · have hv : (volume : Measure (E p)).restrict ({0}ᶜ) = volume := by
     apply Measure.restrict_eq_self_of_ae_mem
     apply mem_ae_iff.mpr
     simp
   conv_lhs => rw [← hv, ← lintegral_subtype_comap (measurableSet_singleton _).compl]
   apply lintegral_congr
   intro x
   change B.indicator g (x : E p) = f (e x)
   have hx : (x : E p) ≠ 0 := x.property
   have hd : ((e x).1 : E p) = ‖(x : E p)‖⁻¹ • (x : E p) := by change (1:ℝ) • _ = _; rw [one_smul]
   have hr : ((e x).2 : ℝ) = ‖(x : E p)‖ := by change _ / 1 = _; rw [div_one]
   by_cases h : (e x).1 ∈ A
   · have hb : (x : E p) ∈ B := ⟨_,h,hd⟩
     simp [f, indicator_of_mem h, indicator_of_mem hb, hr, hd, smul_smul, norm_ne_zero_iff.mpr hx]
   · have hb : (x : E p) ∉ B := by
       rintro ⟨u,hu,he⟩
       have heq : u = (e x).1 := Subtype.ext (he.trans hd.symm)
       exact h (heq ▸ hu)
     simp [f, indicator_of_notMem h, indicator_of_notMem hb]
 · rw [lintegral_prod]
   · rw [← lintegral_indicator hA]; apply lintegral_congr; intro u; by_cases hu : u ∈ A <;> simp [f,g,hu]
   · exact ((hg.comp (by fun_prop)).indicator (hA.preimage measurable_fst)).aemeasurable
