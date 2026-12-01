import OMAStatements.S_mo_486866
import Mathlib

open OMA.S_mo_486866

/-- The explicit isomorphism `(a, b) ↦ (b, a xor b)` from `id × not` to `not × not`. -/
private def iso : Bool × Bool ≃ Bool × Bool where
  toFun x := (x.2, xor x.1 x.2)
  invFun y := (xor y.1 y.2, y.1)
  left_inv x := by rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv y := by rcases y with ⟨a, b⟩; cases a <;> cases b <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_486866.main := by
  refine ⟨id, not, ⟨iso, ?_⟩, ?_⟩
  · rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl
  · rintro ⟨e, he⟩
    have h := he false
    simp only [id] at h
    cases hx : e false <;> simp [hx] at h
