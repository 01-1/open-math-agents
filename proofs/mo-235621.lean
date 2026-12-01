import OMAStatements.S_mo_235621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235621.main := by
  intro F V _ _ _ T P _ hFree
  let Q := Module.AEval' T ⧸ P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property P.mkQ (LinearMap.id : Q →ₗ[Polynomial F] Q) P.mkQ_surjective
  have sec (x : Q) : P.mkQ (s x) = x := LinearMap.congr_fun hs x
  let d := LinearMap.id - s.comp P.mkQ
  have hd (x : Module.AEval' T) : d x ∈ P := by
    apply (Submodule.Quotient.mk_eq_zero P).mp
    change P.mkQ (x - s (P.mkQ x)) = 0
    rw [map_sub, sec, sub_self]
  let r := LinearMap.codRestrict P d hd
  refine ⟨r.ker, LinearMap.isCompl_of_proj ?_⟩
  intro x
  apply Subtype.ext
  change (x : Module.AEval' T) - s (P.mkQ x) = x
  have hx : P.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero P).mpr x.property
  rw [hx, map_zero, sub_zero]
