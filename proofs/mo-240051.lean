import OMAStatements.S_mo_240051
import Mathlib
open OMA.S_mo_240051 MeasureTheory
private noncomputable abbrev D (f g : H) := volume.real {x : I | f x ≠ g x}
private theorem open_pos (s : Set I) (hs : IsOpen s) (hn : s.Nonempty) : 0 < volume s := by
  obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp hs
  obtain ⟨x, hx⟩ := hn
  have hc : (x : ℝ) ∈ closure (interior (Set.Icc (0 : ℝ) 1)) := by
    rw [closure_interior_Icc (by norm_num : (0 : ℝ) ≠ 1)]
    exact x.property
  have hn' := mem_closure_iff.mp hc t ht hx
  have hp := (ht.inter isOpen_interior).measure_pos volume hn'
  rw [unitInterval.volume_def, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    Set.image_preimage_eq_inter_range, Subtype.range_coe]
  exact hp.trans_le (measure_mono (Set.inter_subset_inter_right _ interior_subset))
theorem OMA.solution : type_of% @OMA.S_mo_240051.main := by
  let m : MetricSpace H := {
    dist := D
    dist_self := by intro f; simp [D]
    dist_comm := by intro f g; simp only [D, ne_comm]
    dist_triangle := by
      intro f g h
      have hs : {x : I | f x ≠ h x} ⊆ {x | f x ≠ g x} ∪ {x | g x ≠ h x} := by
        intro x hx
        by_cases he : f x = g x
        · exact Or.inr (fun hh => hx (he.trans hh))
        · exact Or.inl he
      exact (measureReal_mono hs).trans (measureReal_union_le _ _)
    eq_of_dist_eq_zero := by
      intro f g he
      apply Homeomorph.ext
      intro x
      by_contra hx
      have ho : IsOpen {y : I | f y ≠ g y} := isOpen_ne_fun f.continuous g.continuous
      have hp := open_pos _ ho ⟨x, hx⟩
      exact (ne_of_gt (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))) he }
  exact ⟨m, fun _ _ => rfl⟩
