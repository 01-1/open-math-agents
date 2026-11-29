import OMAStatements.S_oeis_a118006

namespace OMA.S_oeis_a118006

private theorem symbol_block (q : ℕ) (r : Fin 3) :
    symbol (3 * q + r) = image (symbol q) r := by
  have hr := r.isLt
  by_cases hz : 3 * q + (r : ℕ) = 0
  · have hq : q = 0 := by omega
    have hd : r = 0 := Fin.ext (by omega)
    subst q
    subst r
    simp [symbol, image]
  · obtain ⟨t, ht⟩ : ∃ t, 3 * q + (r : ℕ) = t + 1 := ⟨3 * q + (r : ℕ) - 1, by omega⟩
    rw [ht, symbol.eq_2, show (t + 1) / 3 = q by omega]
    congr 1
    exact Fin.ext (by change (t + 1) % 3 = (r : ℕ); omega)

private theorem coeff_block (q : ℕ) (r : Fin 3) :
    coefficient (3 * q + r) = bit (image (symbol q) r) := congrArg bit (symbol_block q r)

private theorem coeff_first (q : ℕ) : coefficient (3 * q) = bit (image (symbol q) 0) :=
  coeff_block q 0

private theorem coeff_middle (q : ℕ) : coefficient (3 * q + 1) = bit (image (symbol q) 1) :=
  coeff_block q 1

private theorem coeff_last (q : ℕ) : coefficient (3 * q + 2) = bit (image (symbol q) 2) :=
  coeff_block q 2

private def parity (n : ℕ) : Fin 2 := ⟨n % 2, by omega⟩

private def flip (p : Fin 2) : Fin 2 := ⟨(p.val + 1) % 2, by omega⟩

private abbrev allowed (p : Fin 2) (a b : Fin 4) : Prop :=
  (p.val * 4 + a.val) * 4 + b.val ∈ ([1, 11, 20, 22, 28, 30] : List ℕ)

private theorem closure : ∀ (p : Fin 2) (a b : Fin 4), allowed p a b →
    allowed p (image a 0) (image a 1) ∧
    allowed (flip p) (image a 1) (image a 2) ∧
    allowed p (image a 2) (image b 0) := by decide +kernel

private theorem child_edges (q : ℕ) (h : allowed (parity q) (symbol q) (symbol (q + 1))) :
    allowed (parity (3 * q + 0)) (symbol (3 * q + 0)) (symbol (3 * q + 0 + 1)) ∧
    allowed (parity (3 * q + 1)) (symbol (3 * q + 1)) (symbol (3 * q + 1 + 1)) ∧
    allowed (parity (3 * q + 2)) (symbol (3 * q + 2)) (symbol (3 * q + 2 + 1)) := by
  have p0 : parity (3 * q + 0) = parity q := Fin.ext (by
    change (3 * q + 0) % 2 = q % 2
    omega)
  have p1 : parity (3 * q + 1) = flip (parity q) := Fin.ext (by
    change (3 * q + 1) % 2 = (q % 2 + 1) % 2
    omega)
  have p2 : parity (3 * q + 2) = parity q := Fin.ext (by
    change (3 * q + 2) % 2 = q % 2
    omega)
  have i1 : 3 * q + 0 + 1 = 3 * q + 1 := by omega
  have i2 : 3 * q + 1 + 1 = 3 * q + 2 := by omega
  have i3 : 3 * q + 2 + 1 = 3 * (q + 1) + 0 := by omega
  have e0 : symbol (3 * q + 0) = image (symbol q) 0 := symbol_block q 0
  have e1 : symbol (3 * q + 1) = image (symbol q) 1 := symbol_block q 1
  have e2 : symbol (3 * q + 2) = image (symbol q) 2 := symbol_block q 2
  have e3 : symbol (3 * (q + 1) + 0) = image (symbol (q + 1)) 0 := symbol_block (q + 1) 0
  rw [p0, p1, p2, i1, i2, i3, e0, e1, e2, e3]
  exact closure _ _ _ h

private theorem adjacent (k : ℕ) : allowed (parity k) (symbol k) (symbol (k + 1)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hz : k = 0
      · subst k
        have h1 : symbol 1 = image (symbol 0) 1 := symbol_block 0 1
        rw [h1, symbol.eq_1]
        decide +kernel
      · obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 3 ∧ k = 3 * q + r :=
          ⟨k / 3, k % 3, by omega, by omega⟩
        have hq : q < 3 * q + r := by omega
        have children := child_edges q (ih q hq)
        interval_cases r
        · exact children.1
        · exact children.2.1
        · exact children.2.2

private theorem local_pair : ∀ (p : Fin 2) (a b : Fin 4), allowed p a b →
    bit (image b 0) + bit (image a 2) + bit (image a 1) = (if p = 0 then 2 else 1) ∧
    bit (image b 1) + bit (image b 0) + bit (image a 2) = (if p = 0 then 2 else 1) := by decide +kernel

private theorem local_block : ∀ a : Fin 4,
    bit (image a 2) + bit (image a 1) + bit (image a 0) - bit a = 1 := by decide +kernel

private theorem periodic_first (q : ℕ) :
    periodic (3 * (q + 1)) = (if parity q = 0 then 2 else 1) ∧
    periodic (3 * (q + 1) + 1) = (if parity q = 0 then 2 else 1) := by
  have h : parity q = 0 ↔ q % 2 = 0 := by
    constructor
    · intro eq
      exact congrArg Fin.val eq
    · intro eq
      apply Fin.ext
      exact eq
  by_cases he : q % 2 = 0
  · have m0 : (3 * (q + 1)) % 6 = 3 := by omega
    have m1 : (3 * (q + 1) + 1) % 6 = 4 := by omega
    simp [periodic, h, he, m0, m1]
  · have m0 : (3 * (q + 1)) % 6 = 0 := by omega
    have m1 : (3 * (q + 1) + 1) % 6 = 1 := by omega
    simp [periodic, h, he, m0, m1]

private theorem previous_at {n j : ℕ} (h : j ≤ n) : previous n j = coefficient (n - j) := if_pos h

private theorem composed_zero {n : ℕ} (h : (n - 2) % 3 ≠ 0) : composed n = 0 :=
  if_neg fun hn => h hn.2

private theorem step_zero (q : ℕ) : leftCoefficient (3 * (q + 1)) = periodic (3 * (q + 1)) := by
  have matchPair := (local_pair _ _ _ (adjacent q)).1
  unfold leftCoefficient
  rw [previous_at (by omega), previous_at (by omega), composed_zero (by omega), sub_zero]
  rw [show 3 * (q + 1) - 1 = 3 * q + 2 by omega, show 3 * (q + 1) - 2 = 3 * q + 1 by omega]
  rw [coeff_first (q + 1), coeff_last q, coeff_middle q, (periodic_first q).1]
  exact matchPair

private theorem step_one (q : ℕ) :
    leftCoefficient (3 * (q + 1) + 1) = periodic (3 * (q + 1) + 1) := by
  have matchPair := (local_pair _ _ _ (adjacent q)).2
  unfold leftCoefficient
  rw [previous_at (by omega), previous_at (by omega), composed_zero (by omega), sub_zero]
  rw [show 3 * (q + 1) + 1 - 1 = 3 * (q + 1) by omega,
      show 3 * (q + 1) + 1 - 2 = 3 * q + 2 by omega]
  rw [coeff_middle (q + 1), coeff_first (q + 1), coeff_last q, (periodic_first q).2]
  exact matchPair

private theorem step_two (q : ℕ) : leftCoefficient (3 * q + 2) = periodic (3 * q + 2) := by
  have h0 : 2 ≤ 3 * q + 2 ∧ (3 * q + 2 - 2) % 3 = 0 := by omega
  have h1 : periodic (3 * q + 2) = 1 := by
    unfold periodic
    rw [if_neg (by omega), if_neg (by omega)]
  unfold leftCoefficient composed
  rw [if_pos h0, h1, previous_at (by omega), previous_at (by omega)]
  rw [show 3 * q + 2 - 1 = 3 * q + 1 by omega, show 3 * q + 2 - 2 = 3 * q by omega,
      show (3 * q) / 3 = q by omega]
  rw [coeff_last q, coeff_middle q, coeff_first q]
  exact local_block (symbol q)

end OMA.S_oeis_a118006

open OMA.S_oeis_a118006

theorem OMA.solution : type_of% @OMA.S_oeis_a118006.main := by
  intro n
  by_cases small : n < 3
  · have f0 : coefficient 0 = 0 := by simp [coefficient, symbol, bit]
    have f1 : coefficient 1 = 1 := by
      have h : coefficient 1 = bit (image (symbol 0) 1) := coeff_block 0 1
      simpa [symbol.eq_1, bit, image] using h
    interval_cases n
    · norm_num [leftCoefficient, previous, composed, periodic, f0]
    · norm_num [leftCoefficient, previous, composed, periodic, f0, f1]
    · exact step_two 0
  · obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 3 ∧ n = 3 * (q + 1) + r :=
      ⟨n / 3 - 1, n % 3, by omega, by omega⟩
    interval_cases r
    · exact step_zero q
    · exact step_one q
    · exact step_two (q + 1)
