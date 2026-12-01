import OMAStatements.S_mo_313576
import Mathlib

open Polynomial Filter

theorem OMA.solution : type_of% @OMA.S_mo_313576.main := by
  intro d hd
  let F : Polynomial (Polynomial ℂ) := X ^ d + C X * X ^ (d+1)
  refine ⟨F, ?_, ?_⟩
  · simp [F]
  have h : ∀ᶠ z : ℂ in cofinite, (F.map (evalRingHom z)).natDegree = d + 1 := by
    have hn : ∀ᶠ z : ℂ in cofinite, z ≠ 0 := by simp [eventually_cofinite]
    filter_upwards [hn] with z hz
    have he : F.map (evalRingHom z) = X ^ d + C z * X ^ (d+1) := by simp [F]
    rw [he, natDegree_add_eq_right_of_natDegree_lt] <;> simp [natDegree_C_mul hz]
  refine ⟨h, fun hh => ?_⟩
  obtain ⟨z, hz, hz'⟩ := (h.and hh).exists
  omega
