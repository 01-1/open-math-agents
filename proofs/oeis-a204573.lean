import OMAStatements.S_oeis_a204573
import Mathlib

-- Problem: OEIS A204573, squares of the form floor(x^2/6) and the recurrence with 99.
-- Upstream: statements/oeis-a204573.lean (declaration OMA.S_oeis_a204573.main)
-- Credit: @marcusbuffett

/-!
Proof outline. floor(x^2/6) = y^2 means x^2 - 6y^2 is in 0..5, and mod 3 leaves 0, 1, 3, 4.
With (p, q) the solutions of p^2 - 6q^2 = 1 generated from (1, 0) by (5p + 12q, 2p + 5q), the
admissible x in increasing order are 0 and then p, 2p, 3p + 6q for each (p, q); the matching y are
q, 2q, p + 3q. Completeness is a descent (x, y) to (5x - 12y, 5y - 2x), valid once y >= 5.
Each of the three subsequences follows (x, y) to (5x + 12y, 2x + 5y), which gives the recurrence.
-/
namespace A204573Proof
open OMA.S_oeis_a204573 PowerSeries

def pq : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | m+1 => (5 * (pq m).1 + 12 * (pq m).2, 2 * (pq m).1 + 5 * (pq m).2)

def pp (m : ℕ) : ℕ := (pq m).1
def qq (m : ℕ) : ℕ := (pq m).2

lemma pp_succ (m : ℕ) : pp (m+1) = 5 * pp m + 12 * qq m := rfl
lemma qq_succ (m : ℕ) : qq (m+1) = 2 * pp m + 5 * qq m := rfl
lemma pp_zero : pp 0 = 1 := rfl
lemma qq_zero : qq 0 = 0 := rfl

lemma pell (m : ℕ) : ((pp m : ℕ) : ℤ)^2 = 6 * ((qq m : ℕ) : ℤ)^2 + 1 := by
  induction m with
  | zero => simp [pp_zero, qq_zero]
  | succ m ih => rw [pp_succ, qq_succ]; push_cast; linear_combination ih

lemma pp_pos (m : ℕ) : 1 ≤ pp m := by
  induction m with
  | zero => simp [pp_zero]
  | succ m ih => rw [pp_succ]; omega

def f (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    if (n-1) % 3 = 0 then pp ((n-1)/3) else
    if (n-1) % 3 = 1 then 2 * pp ((n-1)/3) else 3 * pp ((n-1)/3) + 6 * qq ((n-1)/3)

def g (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    if (n-1) % 3 = 0 then qq ((n-1)/3) else
    if (n-1) % 3 = 1 then 2 * qq ((n-1)/3) else pp ((n-1)/3) + 3 * qq ((n-1)/3)

lemma fg_shift (k : ℕ) (hk : 1 ≤ k) :
    f (k+3) = 5 * f k + 12 * g k ∧ g (k+3) = 2 * f k + 5 * g k := by
  have h1 : (k + 3 - 1) % 3 = (k-1) % 3 := by omega
  have h2 : (k + 3 - 1) / 3 = (k-1)/3 + 1 := by omega
  have h0 : k ≠ 0 := by omega
  simp only [f, g, h0, show k + 3 ≠ 0 by omega, if_false, h1, h2, pp_succ, qq_succ]
  split_ifs <;> constructor <;> ring

lemma fg_sq (n : ℕ) : ∃ r, r < 6 ∧ (f n)^2 = 6 * (g n)^2 + r := by
  by_cases h0 : n = 0
  · exact ⟨0, by norm_num, by simp [f, g, h0]⟩
  have hp := pell ((n-1)/3)
  simp only [f, g, h0, if_false]
  split_ifs
  · refine ⟨1, by norm_num, ?_⟩; zify; linear_combination hp
  · refine ⟨4, by norm_num, ?_⟩; zify; linear_combination 4 * hp
  · refine ⟨3, by norm_num, ?_⟩; zify; linear_combination 3 * hp

lemma f_div (n : ℕ) : (f n)^2 / 6 = (g n)^2 := by
  obtain ⟨r, hr, h⟩ := fg_sq n
  rw [h]; omega

lemma f_strictMono : StrictMono f := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases h0 : n = 0
  · subst h0; simp [f, pp_zero]
  have hp := pp_pos ((n-1)/3)
  have hp' := pp_pos ((n-1)/3 + 1)
  have hn : n + 1 - 1 = n := by omega
  simp only [f, h0, show n + 1 ≠ 0 by omega, if_false, hn]
  have : n % 3 = ((n-1) % 3 + 1) % 3 := by omega
  rcases (show (n-1) % 3 = 0 ∨ (n-1) % 3 = 1 ∨ (n-1) % 3 = 2 by omega) with h | h | h
  · have e1 : n % 3 = 1 := by omega
    have e2 : n / 3 = (n-1)/3 := by omega
    simp only [h, e1, e2, if_true, if_false]
    norm_num; omega
  · have e1 : n % 3 = 2 := by omega
    have e2 : n / 3 = (n-1)/3 := by omega
    simp only [h, e1, e2, if_true, if_false, show (1:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 0 by omega,
      show (2:ℕ) ≠ 1 by omega]
    norm_num; omega
  · have e1 : n % 3 = 0 := by omega
    have e2 : n / 3 = (n-1)/3 + 1 := by omega
    simp only [h, e1, e2, if_true, if_false, show (2:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 1 by omega,
      pp_succ]; omega

lemma descent : ∀ x y : ℕ, 6 * y^2 ≤ x^2 → x^2 < 6 * y^2 + 6 → ∃ n, f n = x ∧ g n = y := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro y hlo hhi
  by_cases hy : y ≤ 4
  · have hx : x ≤ 10 := by nlinarith
    interval_cases y <;> interval_cases x <;> simp_all
    all_goals first
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
      | exact ⟨3, by decide, by decide⟩
      | exact ⟨4, by decide, by decide⟩
      | exact ⟨5, by decide, by decide⟩
  · push_neg at hy
    have hA : 12 * y ≤ 5 * x := by nlinarith
    have hB : 2 * x ≤ 5 * y := by nlinarith
    have hC : x < 3 * y := by nlinarith
    have hlt : 5 * x - 12 * y < x := by omega
    have key : ((5 * x - 12 * y : ℕ) : ℤ)^2 - 6 * ((5 * y - 2 * x : ℕ) : ℤ)^2 =
        (x : ℤ)^2 - 6 * (y : ℤ)^2 := by
      push_cast [Nat.cast_sub hA, Nat.cast_sub hB]; ring
    have hlo' : 6 * (5 * y - 2 * x)^2 ≤ (5 * x - 12 * y)^2 := by
      have : (6 * (y:ℤ)^2) ≤ (x:ℤ)^2 := by exact_mod_cast hlo
      zify; linarith
    have hhi' : (5 * x - 12 * y)^2 < 6 * (5 * y - 2 * x)^2 + 6 := by
      have : ((x:ℤ)^2) < 6 * (y:ℤ)^2 + 6 := by exact_mod_cast hhi
      zify; linarith
    obtain ⟨n, hfn, hgn⟩ := ih _ hlt _ hlo' hhi'
    have hn : 1 ≤ n := by
      by_contra h0
      have : n = 0 := by omega
      subst this
      simp [f, g] at hfn hgn
      omega
    obtain ⟨e1, e2⟩ := fg_shift n hn
    refine ⟨n + 3, ?_, ?_⟩
    · rw [e1, hfn, hgn]; omega
    · rw [e2, hfn, hgn]; omega

lemma f_mem (n : ℕ) : IsSquare ((f n)^2 / 6) := by
  rw [f_div]; exact ⟨g n, by ring⟩

lemma nth_eq : Nat.nth (fun x => IsSquare (x^2 / 6)) = f := by
  have hinf : (setOf fun x => IsSquare (x^2 / 6)).Infinite :=
    Set.infinite_of_injective_forall_mem f_strictMono.injective f_mem
  funext n
  symm
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn
  · intro x hx
    obtain ⟨y, hy⟩ := hx
    have hy' : x^2 / 6 = y^2 := by rw [hy]; ring
    obtain ⟨m, hm, -⟩ := descent x y (by omega) (by omega)
    exact ⟨m, fun hf => absurd hf hinf, hm⟩
  · intro m _; exact f_mem m
  · exact f_strictMono.strictMonoOn _
  · exact fun hf => absurd hf hinf

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = (g (n-1))^2 := by
  simp only [a, show n ≠ 0 by omega, if_false, nth_eq, f_div]

end A204573Proof

namespace A204573Proof
open OMA.S_oeis_a204573 PowerSeries

lemma rec_main (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = 99 * a (n-3) - 99 * a (n-6) + a (n-9) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
  rw [a_eq _ (by omega), a_eq _ (by omega), a_eq _ (by omega), a_eq _ (by omega)]
  have e0 := fg_shift (k+1) (by omega)
  have e1 := fg_shift (k+4) (by omega)
  have e2 := fg_shift (k+7) (by omega)
  rw [show k + 11 - 1 = k + 7 + 3 by omega, show k + 11 - 3 - 1 = k + 4 + 3 by omega,
    show k + 11 - 6 - 1 = k + 1 + 3 by omega, show k + 11 - 9 - 1 = k + 1 by omega]
  rw [e2.2, e1.1, e1.2, e0.1, e0.2]
  push_cast; ring

lemma a_zero : a 0 = 0 := by simp [a]

lemma a_small : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 1 ∧ a 5 = 4 ∧ a 6 = 16 ∧ a 7 = 121 ∧
    a 8 = 400 ∧ a 9 = 1600 ∧ a 10 = 11881 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [a_eq _ (by norm_num)] <;> decide

lemma gf_main : (1 - 99*X^3 + 99*X^6 - X^9) * PowerSeries.mk (fun n => (a n : ℤ)) =
      (X^4 * (X^6 + 16*X^5 + 4*X^4 + 22*X^3 + 16*X^2 + 4*X + 1) : PowerSeries ℤ) := by
  have hL : (1 - 99*X^3 + 99*X^6 - X^9) * PowerSeries.mk (fun n => (a n : ℤ)) =
      PowerSeries.mk (fun n => (a n : ℤ)) - C (99:ℤ) * (X^3 * PowerSeries.mk (fun n => (a n : ℤ)))
        + C (99:ℤ) * (X^6 * PowerSeries.mk (fun n => (a n : ℤ)))
        - X^9 * PowerSeries.mk (fun n => (a n : ℤ)) := by
    simp only [map_ofNat]; ring
  have hR : (X^4 * (X^6 + 16*X^5 + 4*X^4 + 22*X^3 + 16*X^2 + 4*X + 1) : PowerSeries ℤ) =
      X^10 + C (16:ℤ) * X^9 + C (4:ℤ) * X^8 + C (22:ℤ) * X^7 + C (16:ℤ) * X^6 + C (4:ℤ) * X^5
        + X^4 := by
    simp only [map_ofNat]; ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow,
    coeff_C_mul_X_pow]
  by_cases hn : 10 < n
  · have := rec_main n hn
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    linarith
  · push_neg at hn
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := a_small
    interval_cases n <;> simp [a_zero, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

end A204573Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a204573.main :=
  ⟨A204573Proof.rec_main, A204573Proof.gf_main⟩
