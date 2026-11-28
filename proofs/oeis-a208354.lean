import OMAStatements.S_oeis_a208354
import Mathlib

/-!
# A208354: at most one even part versus one run of ones

Both counts are computed by a transfer-matrix argument along the recursion of `completions`.

* `cA c r k` counts the lists in `completions r k` with at most `1 - c` even parts. It only
  depends on the parity of `k` and vanishes for `c ≥ 2`.
* `cB ph r k` counts the lists in `completions r k` accepted by `oneRun ph`. It only depends on
  whether `k = 1`.

Both satisfy finite linear recurrences in `r`, and a linear invariant relating the two systems
is proved by induction; one of its components is `cB 0 r 1 = cA 0 r 1`, which is the claim.
-/

namespace OMA.A208354

open OMA.S_oeis_a208354

def cA (c r k : ℕ) : ℕ :=
  List.countP (fun l : List ℕ => decide ((l.filter (fun k => k % 2 == 0)).length + c ≤ 1))
    (completions r k)

def cB (ph r k : ℕ) : ℕ := List.countP (oneRun ph) (completions r k)

theorem cA_succ (c r k : ℕ) :
    cA c (r + 1) k = cA c r (k + 1) + cA (c + if k % 2 = 0 then 1 else 0) r 1 := by
  simp only [cA, completions, List.countP_append, List.countP_map]
  congr 1
  apply List.countP_congr
  intro l _
  by_cases h : k % 2 = 0
  · simp [List.filter_cons, h, Nat.add_assoc, Nat.add_comm 1 c]
  · simp [List.filter_cons, h]

theorem cA_zero (c k : ℕ) :
    cA c 0 k = if (if k % 2 = 0 then 1 else 0) + c ≤ 1 then 1 else 0 := by
  by_cases h : k % 2 = 0
  · by_cases hc : 1 + c ≤ 1 <;> simp [cA, completions, List.filter_cons, h, hc]
  · by_cases hc : c ≤ 1 <;> simp [cA, completions, List.filter_cons, h, hc]

theorem cA_big (r : ℕ) : ∀ c k : ℕ, 2 ≤ c → cA c r k = 0 := by
  induction r with
  | zero =>
    intro c k hc
    rw [cA_zero]
    split_ifs <;> omega
  | succ r ih =>
    intro c k hc
    rw [cA_succ, ih c (k + 1) hc, ih _ 1 (by omega)]

theorem cA_period (r : ℕ) : ∀ c k : ℕ, cA c r (k + 2) = cA c r k := by
  induction r with
  | zero =>
    intro c k
    rw [cA_zero, cA_zero, Nat.add_mod_right]
  | succ r ih =>
    intro c k
    rw [cA_succ, cA_succ, Nat.add_mod_right, ih c (k + 1)]

theorem cB_succ (ph r k : ℕ) :
    cB ph (r + 1) k = cB ph r (k + 1) +
      (if k = 1 then (if ph = 2 then 0 else cB 1 r 1)
        else cB (if ph = 1 then 2 else ph) r 1) := by
  simp only [cB, completions, List.countP_append, List.countP_map]
  congr 1
  by_cases hk : k = 1
  · by_cases hp : ph = 2
    · rw [if_pos hk, if_pos hp]
      rw [List.countP_eq_zero]
      intro l _
      simp [oneRun, hk, hp]
    · rw [if_pos hk, if_neg hp]
      apply List.countP_congr
      intro l _
      simp [oneRun, hk, hp]
  · rw [if_neg hk]
    apply List.countP_congr
    intro l _
    simp [oneRun, hk]

theorem cB_zero (ph k : ℕ) :
    cB ph 0 k = if k = 1 ∧ ph = 2 then 0 else 1 := by
  by_cases hk : k = 1
  · by_cases hp : ph = 2 <;> simp [cB, completions, oneRun, hk, hp]
  · simp [cB, completions, oneRun, hk]

theorem cB_const (r : ℕ) : ∀ ph k : ℕ, cB ph r (k + 3) = cB ph r 2 := by
  induction r with
  | zero =>
    intro ph k
    simp [cB_zero]
  | succ r ih =>
    intro ph k
    have e1 : cB ph r (k + 3 + 1) = cB ph r 2 := ih ph (k + 1)
    have e2 : cB ph r (2 + 1) = cB ph r 2 := ih ph 0
    rw [cB_succ, cB_succ, e1, e2]
    simp

theorem key (r : ℕ) :
    cB 2 r 1 = cA 1 r 2 ∧ cB 2 r 2 = cA 1 r 1 ∧ cB 1 r 1 = cA 1 r 1 + cA 1 r 2 ∧
    cB 1 r 2 = cA 1 r 1 ∧ cB 0 r 1 = cA 0 r 1 ∧
    cB 0 r 2 + cA 1 r 1 + cA 1 r 2 = cA 0 r 1 + cA 0 r 2 := by
  induction r with
  | zero =>
    simp [cA_zero, cB_zero]
  | succ r ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    have a11 : cA 1 (r + 1) 1 = cA 1 r 2 + cA 1 r 1 := by rw [cA_succ]; simp
    have a12 : cA 1 (r + 1) 2 = cA 1 r 1 := by
      have e : cA 1 r (2 + 1) = cA 1 r 1 := cA_period r 1 1
      have z : cA 2 r 1 = 0 := cA_big r 2 1 le_rfl
      rw [cA_succ, e]; simp [z]
    have a01 : cA 0 (r + 1) 1 = cA 0 r 2 + cA 0 r 1 := by rw [cA_succ]; simp
    have a02 : cA 0 (r + 1) 2 = cA 0 r 1 + cA 1 r 1 := by
      have e : cA 0 r (2 + 1) = cA 0 r 1 := cA_period r 0 1
      rw [cA_succ, e]; simp
    have b21 : cB 2 (r + 1) 1 = cB 2 r 2 := by rw [cB_succ]; simp
    have b22 : cB 2 (r + 1) 2 = cB 2 r 2 + cB 2 r 1 := by
      have e : cB 2 r (2 + 1) = cB 2 r 2 := cB_const r 2 0
      rw [cB_succ, e]; simp
    have b11 : cB 1 (r + 1) 1 = cB 1 r 2 + cB 1 r 1 := by rw [cB_succ]; simp
    have b12 : cB 1 (r + 1) 2 = cB 1 r 2 + cB 2 r 1 := by
      have e : cB 1 r (2 + 1) = cB 1 r 2 := cB_const r 1 0
      rw [cB_succ, e]; simp
    have b01 : cB 0 (r + 1) 1 = cB 0 r 2 + cB 1 r 1 := by rw [cB_succ]; simp
    have b02 : cB 0 (r + 1) 2 = cB 0 r 2 + cB 0 r 1 := by
      have e : cB 0 r (2 + 1) = cB 0 r 2 := cB_const r 0 0
      rw [cB_succ, e]; simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end OMA.A208354

open OMA.S_oeis_a208354 OMA.A208354 in
theorem OMA.solution : type_of% @OMA.S_oeis_a208354.main := by
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    have h := (key n).2.2.2.2.1
    have ha : a (n + 1) = cA 0 n 1 := by
      simp only [a, compositions, cA, List.countP_eq_length_filter]
      rfl
    have hb : b (n + 1) = cB 0 n 1 := by
      simp only [b, compositions, cB, List.countP_eq_length_filter]
    rw [ha, hb, h]
