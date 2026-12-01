import OMAStatements.S_mo_489410
import Mathlib

open OMA.S_mo_489410
open scoped ComplexOrder

private theorem compose_bound {A D B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (p : A →⋆ₐ[ℂ] D) (f : D →ₐ[ℂ] B) : cbBounds f ⊆ cbBounds (f.comp p.toAlgHom) := by
  rintro c ⟨hc, h⟩
  refine ⟨hc, fun n x => ?_⟩
  have hle : ‖x.map p‖ ≤ ‖x‖ := NonUnitalStarAlgHom.norm_apply_le (CStarMatrix.mapₙₐ p.toNonUnitalStarAlgHom) x
  exact (h n (x.map p)).trans (mul_le_mul_of_nonneg_left hle hc)

theorem OMA.solution : type_of% @OMA.S_mo_489410.main := by
  intro D _ _ _ _
  refine ⟨fun a b h => congrArg Prod.fst h, ?_, ?_, ?_⟩
  · have heq : Set.range (diagonal D) = {p : D × D | p.1 = p.2} := by
      ext ⟨a,b⟩
      constructor
      · rintro ⟨x, hx⟩
        exact (congrArg Prod.fst hx).symm.trans (congrArg Prod.snd hx)
      · intro h
        exact ⟨a, Prod.ext rfl h⟩
    rw [heq]
    exact isClosed_eq continuous_fst continuous_snd
  · intro h
    obtain ⟨x, hx⟩ := h (0,1)
    have hx0 : x = 0 := congrArg Prod.fst hx
    have hx1 : x = 1 := congrArg Prod.snd hx
    exact zero_ne_one (hx0.symm.trans hx1)
  · intro H _ _ _ φ hφ
    let p := StarAlgHom.fst ℂ D D
    let ψ := φ.comp p.toAlgHom
    have eq : cbBounds ψ = cbBounds φ := Set.Subset.antisymm (compose_bound (diagonal D) ψ) (compose_bound p φ)
    exact ⟨ψ, fun _ => rfl, eq.symm ▸ hφ, eq⟩
