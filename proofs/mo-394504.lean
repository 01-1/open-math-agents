import OMAStatements.S_mo_394504
import Mathlib

open OMA.S_mo_394504

theorem OMA.solution : type_of% @OMA.S_mo_394504.main := by
  intro X _ _ _ _ _ _ _ _
  have sub : ∀ P : Submodule ℝ X, Dense (P : Set X) → ∀ f : P →L[ℝ] ℝ,
      ∃! g : X →L[ℝ] ℝ, g.comp P.subtypeL = f := by
    intro P h f
    have hi : IsUniformInducing P.subtypeL := ⟨rfl⟩
    let _ : IsUniformAddGroup P := IsUniformInducing.isUniformAddGroup P.subtypeL hi
    have hd : DenseRange P.subtypeL := denseRange_subtype_val.mpr h
    refine ⟨f.extend P.subtypeL, ?_, fun g hg => (f.extend_unique hd hi g hg).symm⟩
    ext x
    exact f.extend_eq hd hi x
  refine ⟨sub, ?_⟩
  intro D hd f
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨g, hg, _⟩ := sub (Submodule.span ℝ D) (hd.mono Submodule.subset_span) u
    have hgf : ∀ d : D, g d.val = f d := by
      intro d
      rw [← hu d, ← hg]
      rfl
    refine ⟨g, hgf, ?_⟩
    intro k hk
    have he : Set.EqOn k g D := fun x hx => (hk ⟨x,hx⟩).trans (hgf ⟨x,hx⟩).symm
    have he' := he.closure k.continuous g.continuous
    ext x
    exact he' (hd x)
  · rintro ⟨g, hg, _⟩
    exact ⟨g.comp (Submodule.span ℝ D).subtypeL, hg⟩
