import OMAStatements.S_oeis_a366362

-- Problem: A366362: Triangle read by rows: T(n,k) = Sum_{y=1..n} Sum_{x=1..n} [GCD(f(x,y), n) = k], where f(x,y) = x^3 - x^2 - y^2 - y.
-- Upstream: formal-conjectures statements/oeis-a366362.lean:0 (declaration OMA.S_oeis_a366362.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: Int.gcd (f x y) n = n iff n divides f x y = -(y^2 + y - (x^3 - x^2)). Then swap the
-- two sums and move each index from 1..n to 0..n-1: the summand has the same value at n and at 0,
-- because the polynomial changes by a multiple of n.

open OMA.S_oeis_a366362 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a366362.main := by
  intro n _
  have s : ∀ h : ℕ → ℕ, h n = h 0 → ∑ x ∈ Icc 1 n, h x = ∑ x ∈ range n, h x := by
    intro h e
    have := sum_range_succ' h n
    rw [sum_range_succ, e] at this
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp_all [add_comm 1]
  have d : ∀ x y : ℤ, Int.gcd (f x y) n = n ↔ ((y^2+y-(x^3-x^2) : ℤ) : ZMod n) = 0 := fun x y => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← dvd_neg, ← Int.gcd_eq_natAbs_right_iff_dvd, f]
    ring_nf
    rfl
  simp only [T, a060457, d, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [sum_comm]
  simp (disch := simp) only [s]
