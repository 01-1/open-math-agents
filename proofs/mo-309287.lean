import OMAStatements.S_mo_309287
import Mathlib

namespace OMA.P_mo_309287

open TensorProduct

/-- The form `u = fst ∘ rid` on `(ℤ × ℤ) ⊗ ℤ`. -/
def u0 : (ℤ × ℤ) ⊗[ℤ] ℤ →ₗ[ℤ] ℤ :=
  LinearMap.fst ℤ ℤ ℤ ∘ₗ (TensorProduct.rid ℤ (ℤ × ℤ)).toLinearMap

/-- The map `v = snd : ℤ × ℤ → ℤ`. -/
def v0 : ℤ × ℤ →ₗ[ℤ] ℤ := LinearMap.snd ℤ ℤ ℤ

end OMA.P_mo_309287

open OMA.P_mo_309287 OMA.S_mo_309287 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309287.main) := by
  intro h
  have h1 := congrFun (h ℤ (ℤ × ℤ) ℤ ℤ ((1 : ℤ), (0 : ℤ)) u0) v0
  have hl : u0 ((LinearMap.mulLeft ℤ ((1 : ℤ), (0 : ℤ))).rTensor ℤ ((1 : ℤ × ℤ) ⊗ₜ[ℤ] (1 : ℤ)))
      = 1 := by
    rw [LinearMap.rTensor_tmul]
    show (TensorProduct.rid ℤ (ℤ × ℤ) ((((1 : ℤ), (0 : ℤ)) * 1) ⊗ₜ[ℤ] (1 : ℤ))).1 = 1
    rw [TensorProduct.rid_tmul]
    rfl
  have hr : u0 ((1 : ℤ × ℤ) ⊗ₜ[ℤ] v0 (LinearMap.mulLeft ℤ ((1 : ℤ), (0 : ℤ)) 1)) = 0 := by
    have h0 : v0 (LinearMap.mulLeft ℤ ((1 : ℤ), (0 : ℤ)) 1) = 0 := rfl
    rw [h0, TensorProduct.tmul_zero, map_zero]
  have h2 : u0 ((LinearMap.mulLeft ℤ ((1 : ℤ), (0 : ℤ))).rTensor ℤ ((1 : ℤ × ℤ) ⊗ₜ[ℤ] v0 1))
      = u0 ((1 : ℤ × ℤ) ⊗ₜ[ℤ] v0 (LinearMap.mulLeft ℤ ((1 : ℤ), (0 : ℤ)) 1)) := h1
  have hv : v0 1 = 1 := rfl
  rw [hv, hl, hr] at h2
  exact one_ne_zero h2
