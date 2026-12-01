import OMAStatements.S_mo_472231

open OMA.S_mo_472231
open scoped BigOperators

namespace OMA.X_mo_472231

def sign (s t : ℕ) : ℤ :=
  if ((s / 8 % 2) * (t / 8 % 2) + (s / 4 % 2) * (t / 4 % 2) +
      (s / 2 % 2) * (t / 2 % 2) + (s % 2) * (t % 2)) % 2 = 0 then 1 else -1

def piece (j : Fin 4) (t : Fin 16) : ℤ :=
  if t.val / 4 = j.val then sign (4 * j.val) (4 * (t.val % 4)) else 0

def factor (a b : ℕ) : ℤ := if a = 1 ∧ b = 1 then -1 else 1

def factors : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 1
  | n + 1, s, t => factor (s / 2 ^ n) (t / 2 ^ n) * factors n (s % 2 ^ n) (t % 2 ^ n)

lemma hpow_factor (n s t : ℕ) :
    hpow n s t = (Real.sqrt (2 : ℝ))⁻¹ ^ n * (factors n s t : ℝ) := by
  induction n generalizing s t with
  | zero => simp [hpow, factors]
  | succ n ih =>
    have hf (a b : ℕ) : h a b = (Real.sqrt (2 : ℝ))⁻¹ * (factor a b : ℝ) := by
      by_cases hgood : a = 1 ∧ b = 1 <;> simp [h, factor, hgood]
    rw [hpow, factors, hf, ih, pow_succ, Int.cast_mul]
    ring

lemma hpow_four (s t : Fin 16) : hpow 4 s t = (sign s.val t.val : ℝ) / 4 := by
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  have hp : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : (Real.sqrt (2 : ℝ))⁻¹ ^ 4 = 1 / 4 := by
    rw [inv_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul, hp]
    norm_num
  have hf : ∀ s t : Fin 16, factors 4 s.val t.val = sign s.val t.val := by decide
  rw [hpow_factor, hq, hf]
  ring

end OMA.X_mo_472231

open OMA.X_mo_472231

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_472231.main := by
  let w : Fin 4 → Fin 16 → ℝ := fun j t => piece j t
  have trans (v : Fin 16 → ℤ) (s : Fin 16) :
      hmul 4 (fun t => (v t : ℝ)) s = (↑(∑ t, sign s.val t.val * v t) : ℝ) / 4 := by
    simp only [hmul, hpow_four, Int.cast_sum, Int.cast_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    ring
  have hnonzero : ∀ j : Fin 4, piece j ⟨4 * j.val, by omega⟩ = 1 := by decide
  have hpiece : ∀ (j : Fin 4) (t : Fin 16), piece j t = -1 ∨ piece j t = 0 ∨ piece j t = 1 := by decide
  have htrans : ∀ (j : Fin 4) (s : Fin 16),
      (∑ t : Fin 16, sign s.val t.val * piece j t) = -4 ∨
      (∑ t : Fin 16, sign s.val t.val * piece j t) = 0 ∨
      (∑ t : Fin 16, sign s.val t.val * piece j t) = 4 := by decide
  have hsq : (∑ j : Fin 4, ∑ t : Fin 16, (piece j t) ^ 2) = 16 := by decide
  have hsum : ∀ t : Fin 16, (∑ j : Fin 4, piece j t) = 1 ∨
      (∑ j : Fin 4, piece j t) = -1 := by decide
  have hsumtrans : ∀ s : Fin 16,
      (∑ t : Fin 16, sign s.val t.val * ∑ j : Fin 4, piece j t) = 4 ∨
      (∑ t : Fin 16, sign s.val t.val * ∑ j : Fin 4, piece j t) = -4 := by decide
  have hw : (∑ j, w j) = fun t => (↑(∑ j, piece j t) : ℝ) := by
    ext t
    simp [w, Finset.sum_apply]
  refine ⟨2, 4, w, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j he
    have hz := congrFun he (⟨4 * j.val, by omega⟩ : Fin 16)
    simp [w, hnonzero] at hz
  · intro j t
    change (piece j t : ℝ) = -1 ∨ (piece j t : ℝ) = 0 ∨ (piece j t : ℝ) = 1
    rcases hpiece j t with h | h | h <;> simp [h]
  · intro j s
    change hmul 4 (fun t => (piece j t : ℝ)) s = -1 ∨
      hmul 4 (fun t => (piece j t : ℝ)) s = 0 ∨ hmul 4 (fun t => (piece j t : ℝ)) s = 1
    rw [trans]
    rcases htrans j s with h | h | h <;> norm_num [h]
  · change (∑ j : Fin 4, ∑ t : Fin 16, ((piece j t : ℝ)) ^ 2) = (2 : ℝ) ^ (2 * 2)
    norm_num
    exact_mod_cast hsq
  · intro t
    change (∑ j, w j) t = 1 ∨ (∑ j, w j) t = -1
    rw [hw]
    rcases hsum t with h | h <;> norm_num [h]
  · intro s
    change hmul 4 (∑ j, w j) s = 1 ∨ hmul 4 (∑ j, w j) s = -1
    rw [hw]
    have ht := trans (fun t => ∑ j, piece j t) (s : Fin 16)
    rcases hsumtrans s with h | h
    · exact Or.inl (ht.trans (by norm_num [h]))
    · exact Or.inr (ht.trans (by norm_num [h]))
