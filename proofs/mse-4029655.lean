import OMAStatements.S_mse_4029655
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4029655.main := by
  constructor
  · intro h k v hv i _
    exact h k v hv i
  · intro h k v hv i
    have hinj : Function.Injective (fun j : Fin k => v j - v i) := by
      intro a b hab
      exact hv (sub_left_injective hab)
    obtain ⟨t, ht, hl⟩ := h k (fun j : Fin k => v j - v i) hinj i (sub_self (v i))
    refine ⟨t, ht, ?_⟩
    intro j hj
    have h1 := hl j hj
    unfold OMA.S_mse_4029655.circDist at h1 ⊢
    have e : (v i - v i) * t - (v j - v i) * t = v i * t - v j * t := by ring
    simp only [e] at h1
    exact h1
