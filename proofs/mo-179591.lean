import OMAStatements.S_mo_179591
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_179591.main := by
  classical
  intro E H M _ _ _ _ I _ _ _ _ _ A hs hc r hr
  have cover : closure A ⊆ ⋃ f : A, Metric.ball (f : C(M, ℝ)) r := by
    intro x hx
    obtain ⟨f, hf, hd⟩ := Metric.mem_closure_iff.mp hx r hr
    exact mem_iUnion.mpr ⟨⟨f, hf⟩, Metric.mem_ball.mpr hd⟩
  obtain ⟨s, h⟩ := hc.elim_finite_subcover (fun f : A => Metric.ball (f : C(M, ℝ)) r)
    (fun _ => Metric.isOpen_ball) cover
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro f hf
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨g.property, hs _ g.property⟩
  · intro x hx
    obtain ⟨g, hg⟩ := mem_iUnion.mp (h (subset_closure hx))
    obtain ⟨hgs, hball⟩ := mem_iUnion.mp hg
    exact mem_iUnion.mpr ⟨g.val, mem_iUnion.mpr ⟨Finset.mem_image_of_mem _ hgs, hball⟩⟩
