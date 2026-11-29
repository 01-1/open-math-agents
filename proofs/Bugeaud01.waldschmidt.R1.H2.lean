import OMAReductions.R_Bugeaud01_waldschmidt_R1
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart

/-!
# `e ^ n` is never an integer for `n ≥ 2`

Hermite's argument, in the form of the analytic part of the Lindemann-Weierstrass theorem
(`LindemannWeierstrass.exp_polynomial_approx`, Jacobson, *Basic Algebra I*, 4.12), applied to the
integer polynomial `f = X - n` whose only root is `n` (and `f(0) = -n ≠ 0`): there is a constant
`c` such that for every prime `p > n` there are an integer `N` with `p ∤ N` and `g ∈ ℤ[X]` with
`|N e^n - p g(n)| ≤ c^p / (p - 1)!`.

Suppose `e^n = m ∈ ℤ`. Since `c^p / (p - 1)! → 0`, pick a prime `p > max(n, |m|)` with
`c^p / (p - 1)! < 1`. Then `z = N m - p g(n)` is an integer with `|z| < 1`, so `z = 0` and
`p ∣ N m`. As `p ∤ N`, `p ∣ m`; but `0 < m < p`, a contradiction. Hence `e^n ≠ round (e^n)`
and the distance to the nearest integer is positive.
-/

namespace OMAProof.Bugeaud01ExpNotInt

open Polynomial Filter

theorem exp_nat_ne_int (n : ℕ) (hn : n ≠ 0) (m : ℤ) (h : Real.exp n = m) : False := by
  set f : ℤ[X] := X - C (n : ℤ) with hf
  have hf0 : f.eval 0 ≠ 0 := by simp [hf, hn]
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  have hlim : Tendsto (fun k : ℕ => 1 * c ^ k / ((k - 1).factorial : ℝ)) atTop (nhds 0) :=
    FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop 1 c 1
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (K + n + m.natAbs + 1)
  have hpn : (eval 0 f).natAbs < p := by
    have : (eval 0 f).natAbs = n := by simp [hf]
    omega
  obtain ⟨N, hN, gp, -, hbound⟩ := hc p hpn hp
  have hroot : ((n : ℤ) : ℂ) ∈ f.aroots ℂ := by
    rw [hf, aroots_X_sub_C]
    simp
  have hb := hbound hroot
  have hsmall : c ^ p / ((p - 1).factorial : ℝ) < 1 := by
    have := hK p (by omega)
    simpa using this
  set z : ℤ := N * m - p * gp.eval (n : ℤ) with hz
  have hcz : (N • Complex.exp ((n : ℤ) : ℂ) - p • aeval ((n : ℤ) : ℂ) gp) = (z : ℂ) := by
    have h1 : Complex.exp ((n : ℤ) : ℂ) = (m : ℂ) := by
      have : ((n : ℤ) : ℂ) = ((n : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ← Complex.ofReal_exp, h]
      push_cast; rfl
    have h2 : aeval ((n : ℤ) : ℂ) gp = ((gp.eval (n : ℤ) : ℤ) : ℂ) := by
      have := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (n : ℤ) gp
      simpa using this
    rw [h1, h2, hz]
    simp only [zsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  rw [hcz, Complex.norm_intCast] at hb
  have hz0 : z = 0 := by
    have : |(z : ℝ)| < 1 := lt_of_le_of_lt hb hsmall
    have : |z| < 1 := by exact_mod_cast this
    exact Int.abs_lt_one_iff.mp this
  have hdvd : (p : ℤ) ∣ N * m := ⟨gp.eval (n : ℤ), by linarith⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd hdvd with h1 | h1
  · exact hN h1
  · have hm0 : 0 < m := by
      have : (0 : ℝ) < m := h ▸ Real.exp_pos _
      exact_mod_cast this
    have := Int.le_of_dvd hm0 h1
    have hma : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm0.le
    omega

end OMAProof.Bugeaud01ExpNotInt

theorem OMA.solution : OMA.R_Bugeaud01_waldschmidt_R1.H2 := by
  intro n hn
  unfold distToNearestInt
  rw [abs_pos, sub_ne_zero]
  intro h
  exact OMAProof.Bugeaud01ExpNotInt.exp_nat_ne_int n (by omega) (round (Real.exp n)) h
