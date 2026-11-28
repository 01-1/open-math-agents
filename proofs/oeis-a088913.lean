import OMAStatements.S_oeis_a088913
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Proof of Bala's conjecture on OEIS A088913: a(n) = Lucas(6n) - Lucas(2n)

Write u = phi^(2n), v = psi^(2n) (so u * v = 1), F = Fibonacci(4n), x = phi / F, c = v^2.
The Euclidean algorithm on (1, x) has remainders
(1 - c) x, c x, c (1 - c) x, c^2 x, c^2 (1 - c) x, ...
with quotients fib(4n+1) - fib(4n) - 1, 1, 5 fib(2n)^2, 1, 5 fib(2n)^2, 1, ...
so kappa(x) = x / (1 - c) by two geometric series, and the claim follows from Binet.
-/

namespace OMABala

open OMA.S_oeis_a088913

/-- Conjugate of the golden ratio. -/
noncomputable def psi : ℝ := (1 - Real.sqrt 5) / 2

theorem s_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem phi_sq : phi ^ 2 = phi + 1 := by
  have h := s_sq
  unfold phi
  nlinarith

theorem psi_sq : psi ^ 2 = psi + 1 := by
  have h := s_sq
  unfold psi
  nlinarith

theorem phi_psi : phi * psi = -1 := by
  have h := s_sq
  unfold phi psi
  nlinarith

theorem phi_sub_psi : phi - psi = Real.sqrt 5 := by
  unfold phi psi
  ring

theorem phi_add_psi : phi + psi = 1 := by
  unfold phi psi
  ring

theorem phi_step (k : ℕ) : phi ^ (k + 1 + 1) = phi ^ k + phi ^ (k + 1) := by
  calc phi ^ (k + 1 + 1) = phi ^ k * phi ^ 2 := by ring
    _ = phi ^ k + phi ^ (k + 1) := by rw [phi_sq]; ring

theorem psi_step (k : ℕ) : psi ^ (k + 1 + 1) = psi ^ k + psi ^ (k + 1) := by
  calc psi ^ (k + 1 + 1) = psi ^ k * psi ^ 2 := by ring
    _ = psi ^ k + psi ^ (k + 1) := by rw [psi_sq]; ring

/-- Binet formula for Fibonacci numbers. -/
theorem binet (k : ℕ) : (Nat.fib k : ℝ) * Real.sqrt 5 = phi ^ k - psi ^ k ∧
    (Nat.fib (k + 1) : ℝ) * Real.sqrt 5 = phi ^ (k + 1) - psi ^ (k + 1) := by
  induction k with
  | zero =>
    constructor
    · simp
    · simp [phi_sub_psi]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [Nat.fib_add_two, phi_step, psi_step]
    push_cast
    rw [add_mul]
    linarith [ih.1, ih.2]

/-- Binet formula for Lucas numbers. -/
theorem lucas_binet (k : ℕ) : (lucas k : ℝ) = phi ^ k + psi ^ k ∧
    (lucas (k + 1) : ℝ) = phi ^ (k + 1) + psi ^ (k + 1) := by
  induction k with
  | zero =>
    constructor
    · simp [lucas]; norm_num
    · simp [lucas, phi_add_psi]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h : lucas (k + 1 + 1) = lucas k + lucas (k + 1) := by simp [lucas]
    rw [h, phi_step, psi_step]
    push_cast
    linarith [ih.1, ih.2]

/-- One Euclidean step, given the division with remainder. -/
theorem step_eq (p b r : ℝ) (q : ℤ) (hb : 0 < b) (h : p = q * b + r) (h0 : 0 ≤ r) (h1 : r < b) :
    euclidStep (p, b) = (b, r) := by
  have hfl : ⌊p / b⌋ = q := by
    rw [Int.floor_eq_iff, le_div_iff₀ hb, div_lt_iff₀ hb]
    constructor <;> nlinarith
  have hr : p - (q : ℝ) * b = r := by rw [h]; ring
  simp [euclidStep, hb.ne', hfl, hr]

/-- The remainder sum when the Euclidean algorithm becomes 2-periodic up to the scale factor c. -/
theorem kappa_eq (x c : ℝ) (q1 q3 : ℤ) (hx : 0 < x) (hc0 : 0 < c) (hc : c < 1 / 2)
    (h1 : 1 = q1 * x + (1 - c) * x) (h3 : 1 - c = q3 * c + c * (1 - c)) :
    kappa x = x / (1 - c) := by
  have hcx : 0 < c * x := mul_pos hc0 hx
  have hccx : 0 < c * c * x := by positivity
  have E1 : euclidStep (1, x) = (x, (1 - c) * x) :=
    step_eq 1 x _ q1 hx h1 (by nlinarith) (by nlinarith)
  have E2 : euclidStep (x, (1 - c) * x) = ((1 - c) * x, c * x) :=
    step_eq x _ _ 1 (by nlinarith) (by push_cast; ring) hcx.le (by nlinarith)
  have E3 : ∀ m : ℕ, euclidStep (c ^ m * ((1 - c) * x), c ^ m * (c * x)) =
      (c ^ m * (c * x), c ^ (m + 1) * ((1 - c) * x)) := by
    intro m
    have hm : 0 < c ^ m := pow_pos hc0 m
    have hm1 : 0 < c ^ m * (c * x) := by positivity
    have hm2 : 0 < c ^ m * (c * c * x) := by positivity
    have hm3 : 0 < c ^ m * (c * (1 - 2 * c) * x) :=
      mul_pos hm (mul_pos (mul_pos hc0 (by linarith)) hx)
    refine step_eq _ _ _ q3 hm1 ?_ ?_ ?_
    · rw [pow_succ]; linear_combination (c ^ m * x) * h3
    · rw [pow_succ]; nlinarith
    · rw [pow_succ]; nlinarith
  have E4 : ∀ m : ℕ, euclidStep (c ^ m * (c * x), c ^ (m + 1) * ((1 - c) * x)) =
      (c ^ (m + 1) * ((1 - c) * x), c ^ (m + 1) * (c * x)) := by
    intro m
    have hm : 0 < c ^ m := pow_pos hc0 m
    have hm2 : 0 < c ^ m * (c * c * x) := by positivity
    have hm3 : 0 < c ^ m * (c * (1 - 2 * c) * x) :=
      mul_pos hm (mul_pos (mul_pos hc0 (by linarith)) hx)
    have hm4 : 0 < c ^ m * (c * (1 - c) * x) :=
      mul_pos hm (mul_pos (mul_pos hc0 (by linarith)) hx)
    refine step_eq _ _ _ 1 ?_ ?_ ?_ ?_
    · rw [pow_succ]; nlinarith
    · rw [pow_succ]; push_cast; ring
    · rw [pow_succ]; nlinarith
    · rw [pow_succ]; nlinarith
  have O : ∀ m : ℕ, euclidStep^[2 * m + 1 + 1] (1, x) = (c ^ m * ((1 - c) * x), c ^ m * (c * x)) := by
    intro m
    induction m with
    | zero =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply,
        E1, E2]
      simp
    | succ m ih =>
      have e : 2 * (m + 1) + 1 + 1 = (2 * m + 1 + 1) + 1 + 1 := by ring
      rw [e, Function.iterate_succ_apply', Function.iterate_succ_apply', ih, E3, E4]
  have Oeven : ∀ m : ℕ, (euclidStep^[2 * m + 1 + 1] (1, x)).2 = c ^ m * (c * x) := by
    intro m
    rw [O m]
  have Oodd : ∀ m : ℕ, (euclidStep^[2 * m + 1] (1, x)).2 = c ^ m * ((1 - c) * x) := by
    intro m
    cases m with
    | zero =>
      rw [Function.iterate_succ_apply', Function.iterate_zero_apply, E1]
      simp
    | succ m =>
      have e : 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 := by ring
      rw [e, Function.iterate_succ_apply', O m, E3]
  have hg := hasSum_geometric_of_lt_one hc0.le (by linarith : c < 1)
  have hsum : HasSum (fun k : ℕ => (euclidStep^[k + 1] (1, x)).2)
      ((1 - c)⁻¹ * ((1 - c) * x) + (1 - c)⁻¹ * (c * x)) := by
    apply HasSum.even_add_odd
    · simpa only [Oodd] using hg.mul_right ((1 - c) * x)
    · simpa only [Oeven] using hg.mul_right (c * x)
  unfold kappa
  rw [hsum.tsum_eq]
  ring

end OMABala

open OMA.S_oeis_a088913 OMABala in
theorem OMA.solution : type_of% @OMA.S_oeis_a088913.main := by
  intro n hn
  have hs5 := s_sq
  have hs0 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : 1 < Real.sqrt 5 := by nlinarith
  have hphi1 : 1 < phi := by unfold phi; linarith
  have hphi0 : 0 < phi := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = phi ^ (2 * n) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = psi ^ (2 * n) := ⟨_, rfl⟩
  have huv : u * v = 1 := by
    rw [hu, hv, ← mul_pow, phi_psi, pow_mul]
    norm_num
  have hu2 : 2 < u := by
    have h2 : (2 : ℝ) < phi ^ 2 := by rw [phi_sq]; linarith
    have h3 : (phi ^ 2) ^ 1 ≤ (phi ^ 2) ^ n := pow_le_pow_right₀ (by linarith) hn
    rw [hu, pow_mul]
    linarith
  have hv0 : 0 < v := by
    by_contra h
    push_neg at h
    nlinarith
  have hv2 : v < 1 / 2 := by nlinarith
  have hc0 : 0 < v ^ 2 := by positivity
  have hc : v ^ 2 < 1 / 2 := by nlinarith
  have p4 : phi ^ (4 * n) = u ^ 2 := by
    rw [hu, ← pow_mul]; congr 1; ring
  have q4 : psi ^ (4 * n) = v ^ 2 := by
    rw [hv, ← pow_mul]; congr 1; ring
  have p6 : phi ^ (6 * n) = u ^ 3 := by
    rw [hu, ← pow_mul]; congr 1; ring
  have q6 : psi ^ (6 * n) = v ^ 3 := by
    rw [hv, ← pow_mul]; congr 1; ring
  have hF : (Nat.fib (4 * n) : ℝ) * Real.sqrt 5 = u ^ 2 - v ^ 2 := by
    rw [(binet (4 * n)).1, p4, q4]
  have hG : (Nat.fib (4 * n + 1) : ℝ) * Real.sqrt 5 = u ^ 2 * phi - v ^ 2 * psi := by
    rw [(binet (4 * n)).2, pow_succ, pow_succ, p4, q4]
  have hH : (Nat.fib (2 * n) : ℝ) * Real.sqrt 5 = u - v := by
    rw [(binet (2 * n)).1, hu, hv]
  have hL2 : (lucas (2 * n) : ℝ) = u + v := by
    rw [(lucas_binet (2 * n)).1, hu, hv]
  have hL2' : (lucas (2 * n + 1) : ℝ) = u * phi + v * psi := by
    rw [(lucas_binet (2 * n)).2, pow_succ, pow_succ, hu, hv]
  have hL6 : (lucas (6 * n) : ℝ) = u ^ 3 + v ^ 3 := by
    rw [(lucas_binet (6 * n)).1, p6, q6]
  have hF0 : (0 : ℝ) < (Nat.fib (4 * n) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  obtain ⟨F, hFd⟩ : ∃ F : ℝ, F = (Nat.fib (4 * n) : ℝ) := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G : ℝ, G = (Nat.fib (4 * n + 1) : ℝ) := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H : ℝ, H = (Nat.fib (2 * n) : ℝ) := ⟨_, rfl⟩
  rw [← hFd] at hF hF0
  rw [← hGd] at hG
  rw [← hHd] at hH
  have hkey : F - (G - F) * phi + phi * v ^ 2 = 0 := by
    have h : (F - (G - F) * phi + phi * v ^ 2) * Real.sqrt 5 = 0 := by
      linear_combination (1 + phi) * hF - phi * hG - (phi * v ^ 2) * phi_sub_psi
        - (u ^ 2 - v ^ 2) * phi_sq
    exact (mul_eq_zero.mp h).resolve_right hs0.ne'
  have h5 : 5 * H ^ 2 = (u - v) ^ 2 := by
    rw [← hH, mul_pow, hs5]; ring
  have hx : 0 < phi / F := div_pos hphi0 hF0
  have h1 : (1 : ℝ) = (((Nat.fib (4 * n + 1) : ℤ) - (Nat.fib (4 * n) : ℤ) - 1 : ℤ) : ℝ) * (phi / F)
      + (1 - v ^ 2) * (phi / F) := by
    push_cast
    rw [← hFd, ← hGd]
    have e : (G - F - 1 + (1 - v ^ 2)) * phi = F := by linear_combination -hkey
    calc (1 : ℝ) = F / F := (div_self hF0.ne').symm
      _ = (G - F - 1 + (1 - v ^ 2)) * phi / F := by rw [e]
      _ = (G - F - 1) * (phi / F) + (1 - v ^ 2) * (phi / F) := by ring
  have h3 : 1 - v ^ 2 = ((5 * (Nat.fib (2 * n) : ℤ) ^ 2 : ℤ) : ℝ) * v ^ 2 + v ^ 2 * (1 - v ^ 2) := by
    push_cast
    rw [← hHd, h5]
    linear_combination (-(1 + u * v - 2 * v ^ 2)) * huv
  have hk := kappa_eq (phi / F) (v ^ 2) _ _ hx hc0 hc h1 h3
  have hN : (lucas (2 * n) : ℝ) + (lucas (2 * n + 1) : ℝ) * phi = u * phi * Real.sqrt 5 := by
    rw [hL2, hL2']
    linear_combination (u + v) * phi_psi + (u * phi) * phi_sub_psi
  have hne : (1 : ℝ) - v ^ 2 ≠ 0 := by linarith
  have hfin : u * phi * Real.sqrt 5 / (phi / F / (1 - v ^ 2)) = u * (F * Real.sqrt 5) * (1 - v ^ 2) := by
    have hp := hphi0.ne'
    have hf := hF0.ne'
    field_simp
  unfold a
  rw [← hFd, hk, hN, hfin, hF, hL6, hL2]
  linear_combination (-u * (u * v + 1) - v + v ^ 3) * huv
