import OMAStatements.S_mo_474898
import Mathlib

open OMA.S_mo_474898

-- The induction formula is quantifier-free; a is a free parameter.
private theorem recover (a b : Nat) : minus a b ≠ 0 → minus a b + b = a := by
  induction b with
  | zero => simp [minus]
  | succ b ih =>
    simp only [minus]
    cases e : minus a b with
    | zero => simp [pred]
    | succ k =>
      have h := ih (by rw [e]; exact Nat.succ_ne_zero _)
      rw [e] at h
      simp only [pred]
      omega

theorem OMA.solution : type_of% @OMA.S_mo_474898.main := by
  have one (x y : Nat) (e : minus (x+1) y = 1) : x = y := by
    have h := recover (x+1) y (by rw [e]; decide)
    rw [e] at h
    omega
  refine ⟨one, ?_⟩
  intro x y h
  change sg (pred (minus (x+1) y)) = 0 at h
  change sg (minus (x+1) y) = 0 ∨ x = y
  cases e : minus (x+1) y with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr (one x y e)
    | succ t => simp [e, pred, sg] at h
