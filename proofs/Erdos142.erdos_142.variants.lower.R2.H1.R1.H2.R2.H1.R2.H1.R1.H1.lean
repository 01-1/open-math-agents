import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R1
-- Credit: @futurum-dev

/-! Behrend's construction (Mathlib: Behrend.roth_lower_bound) gives a three-term-progression-free
subset S of {0, ..., N-1} with at least N exp(-4 sqrt(log N)) elements. Its image in ZMod (2N+1) is
still progression-free, because x + z and 2y are both smaller than 2N + 1. The numerical inequality
reduces to L/4 - 8 sqrt(L) + 64 >= 0 with L = log N, a perfect square. -/

namespace OMA142Behrend

open Real

lemma numeric (N a R : ℕ) (hN : 0 < N) (ha : a ^ 4 ≤ N ^ 3)
    (hR : (N : ℝ) * exp (-4 * √(log N)) ≤ R) :
    (a : ℝ) * (2 * (N : ℝ) + 1) ^ 2 ≤ (⌈9 * exp 64⌉₊ : ℝ) * N * (R : ℝ) ^ 2 := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hxpos : (0 : ℝ) < N := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = log (N : ℝ) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.log_nonneg hx1
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √L := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hss : s ^ 2 = L := by rw [hs]; exact Real.sq_sqrt hL0
  have hxe : (N : ℝ) = exp L := by rw [hL, Real.exp_log hxpos]
  rw [← hL, ← hs] at hR
  have ha4 : (a : ℝ) ^ 4 ≤ (N : ℝ) ^ 3 := by exact_mod_cast ha
  have e4 : (exp (3 * L / 4)) ^ 4 = exp (3 * L) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : (N : ℝ) ^ 3 = exp (3 * L) := by
    rw [hxe, ← Real.exp_nat_mul]; congr 1
  have ha' : (a : ℝ) ≤ exp (3 * L / 4) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (Real.exp_pos _).le
    rw [e4, ← e3]; exact ha4
  have h9 : (2 * (N : ℝ) + 1) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by nlinarith
  have e2 : (N : ℝ) ^ 2 = exp (2 * L) := by
    rw [hxe, ← Real.exp_nat_mul]; congr 1
  have hK : 9 * exp 64 ≤ (⌈9 * exp 64⌉₊ : ℝ) := Nat.le_ceil _
  have hRsq : ((N : ℝ) * exp (-4 * s)) ^ 2 ≤ (R : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hxpos.le (Real.exp_pos _).le) hR 2
  have eR : ((N : ℝ) * exp (-4 * s)) ^ 2 = exp (2 * L - 8 * s) := by
    rw [mul_pow, e2, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hlhs : (a : ℝ) * (2 * (N : ℝ) + 1) ^ 2 ≤ 9 * exp (3 * L / 4 + 2 * L) := by
    calc (a : ℝ) * (2 * (N : ℝ) + 1) ^ 2 ≤ exp (3 * L / 4) * (9 * (N : ℝ) ^ 2) :=
          mul_le_mul ha' h9 (sq_nonneg _) (Real.exp_pos _).le
      _ = 9 * exp (3 * L / 4 + 2 * L) := by rw [e2, Real.exp_add]; ring
  have hrhs : 9 * exp (64 + L + (2 * L - 8 * s)) ≤ (⌈9 * exp 64⌉₊ : ℝ) * N * (R : ℝ) ^ 2 := by
    calc 9 * exp (64 + L + (2 * L - 8 * s)) = (9 * exp 64) * exp L * exp (2 * L - 8 * s) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ (⌈9 * exp 64⌉₊ : ℝ) * N * (R : ℝ) ^ 2 := by
          rw [← hxe, ← eR]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hK hxpos.le) hRsq (sq_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) hxpos.le)
  have hexp : exp (3 * L / 4 + 2 * L) ≤ exp (64 + L + (2 * L - 8 * s)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (s / 2 - 8)]
  linarith

theorem main : ∃ K : ℕ, ∀ N a : ℕ, 0 < N → a ^ 4 ≤ N ^ 3 →
    ∃ D : Finset (ZMod (2 * N + 1)), ThreeAPFree (D : Set (ZMod (2 * N + 1))) ∧
      a * (2 * N + 1) ^ 2 ≤ K * N * D.card ^ 2 := by
  refine ⟨⌈9 * exp 64⌉₊, ?_⟩
  intro N a hN ha
  obtain ⟨S, hS, hScard, hSfree⟩ := rothNumberNat_spec N
  have hlt : ∀ x ∈ S, x < N := fun x hx => Finset.mem_range.mp (hS hx)
  have hcast : ∀ u v : ℕ, u < 2 * N + 1 → v < 2 * N + 1 →
      ((u : ℕ) : ZMod (2 * N + 1)) = ((v : ℕ) : ZMod (2 * N + 1)) → u = v := by
    intro u v hu hv h
    have h' := (ZMod.natCast_eq_natCast_iff' u v (2 * N + 1)).mp h
    rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h'
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod (2 * N + 1))) (S : Set ℕ) := by
    intro x hx y hy h
    exact hcast x y (by have := hlt x hx; omega) (by have := hlt y hy; omega) h
  have hDcard : (S.image (fun x : ℕ => (x : ZMod (2 * N + 1)))).card = rothNumberNat N := by
    rw [Finset.card_image_of_injOn hinj, hScard]
  refine ⟨S.image (fun x : ℕ => (x : ZMod (2 * N + 1))), ?_, ?_⟩
  · intro x hx y hy z hz h
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    have h2 : ((x' + z' : ℕ) : ZMod (2 * N + 1)) = ((y' + y' : ℕ) : ZMod (2 * N + 1)) := by
      push_cast; exact h
    have h3 := hcast _ _ (by have := hlt x' hx'; have := hlt z' hz'; omega)
      (by have := hlt y' hy'; omega) h2
    have := hSfree (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hy') (Finset.mem_coe.mpr hz') h3
    rw [this]
  · rw [hDcard]
    have key := numeric N a (rothNumberNat N) hN ha Behrend.roth_lower_bound
    exact_mod_cast key

end OMA142Behrend

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1.H1 :=
  OMA142Behrend.main
