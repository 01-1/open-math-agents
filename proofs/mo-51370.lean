import OMAStatements.S_mo_51370
import Mathlib

-- Both unbounded tails obstruct a single polynomial, even if the interval is
-- centered at the hinge point (c = 1) rather than at zero.
private theorem no_poly_hinge (c r : ℝ) (hr : 0 < r) (p : Polynomial ℝ)
    (h : ∀ x : ℝ, r ≤ |x - c| → p.eval x = max 0 (1 - x)) : False := by
  have hz : p = 0 := by
    apply p.eq_zero_of_infinite_isRoot
    apply (Set.Ici_infinite (max 1 (c + r))).mono
    intro x hx
    change max 1 (c + r) ≤ x at hx
    have h₁ := (le_max_left 1 (c + r)).trans hx
    have h₂ := (le_max_right 1 (c + r)).trans hx
    change p.eval x = 0
    rw [h x ((show r ≤ x - c by linarith).trans (le_abs_self _)), max_eq_left (by linarith)]
  let a := min 0 (c - r)
  have ha : a ≤ 0 := min_le_left _ _
  have hc : a ≤ c - r := min_le_right _ _
  have hr' : r ≤ |a - c| := by rw [abs_of_nonpos (by linarith)]; linarith
  have hh := h a hr'
  rw [hz, Polynomial.eval_zero, max_eq_right (by linarith)] at hh
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_51370.main) := by
  intro h
  obtain ⟨r, hr, _, p, hp⟩ := h 1 zero_lt_one
  apply no_poly_hinge 0 r hr p
  simpa using hp
