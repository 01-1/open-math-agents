import OMAStatements.S_oeis_a267610
/-!
# A267610: Rule 182 generating function over the rationals

Source: https://oeis.org/A267610
Credit: @ddanila

This proof targets @ppleskov’s merged GF-only statement. It works directly with
the statement's Rule 182 cells. Even cropped positions are ON; the OFF indicator
at odd position 2k+1 is the parity of choose(n+1,k+1), by Pascal's recurrence.
Counting the odd interior entries gives the OFF count directly in terms of
the statement’s A006046. The two omitted endpoints supply the linear correction. The generating
function is then proved over ℚ, without a binary-weight formula or a ring map.

Prior mathematics: Hwang, Janson and Tsai, arXiv:2210.10968, section 4.3,
Example 4.9, explicitly gives the cumulative identity. This formalizes known
mathematics; no first-discovery claim is made.
-/

namespace A267610
open OMA.S_oeis_a267610 Finset PowerSeries
def series : PowerSeries ℚ := mk (fun n => (a n : ℚ))
def pascalSeries : PowerSeries ℚ := mk (fun n => (A006046 n : ℚ))

/-- Cells outside the light cone remain OFF. -/
lemma outside (n : ℕ) (x : ℤ) (h : x < -(n:ℤ) ∨ (n:ℤ) < x) : (cell 182) n x = false := by
  induction n generalizing x with
  | zero => simp [cell, show x ≠ 0 by omega]
  | succ n ih =>
    simp only [cell, ih (x-1) (by omega), ih x (by omega), ih (x+1) (by omega)]
    decide

lemma even_rule : ∀ c : Bool, (ruleOut 182) true c true = true := by decide
lemma odd_rule : ∀ l r : Bool, (ruleOut 182) l true r = !(xor l r) := by decide

/-- Even cells are ON. The odd-cell formula includes the OFF cell at each end
of the crop, corresponding to the two endpoint entries of the Pascal row. -/
lemma rows (n : ℕ) :
    (∀ k : ℕ, k ≤ n → (cell 182) n (2*(k:ℤ)-n) = true) ∧
    (∀ k : ℕ, k ≤ n+1 → (cell 182) n (2*(k:ℤ)-n-1) = decide (Nat.choose (n+1) k % 2 = 0)) := by
  induction n with
  | zero => constructor <;> intro k hk <;> interval_cases k <;> decide
  | succ n ih =>
    constructor
    · intro k hk
      simp only [cell]
      cases k with
      | zero =>
        have e := ih.1 0 (by omega)
        simp (disch := omega) only [outside]
        push_cast at *
        ring_nf at e ⊢
        rw [e]; decide
      | succ k =>
        have e := ih.1 k (by omega)
        by_cases h : k < n
        · have r := ih.1 (k+1) (by omega)
          simp +arith at e r ⊢
          simp only [neg_one_mul] at *
          rw [e,r,even_rule]
        · simp (disch := omega) only [outside]
          have : k = n := by omega
          subst k
          push_cast at *
          ring_nf at e ⊢
          rw [e]; decide
    · intro k hk
      cases k with
      | zero => rw [outside n.succ _ (by omega)]; simp
      | succ k =>
        by_cases h : k ≤ n
        · simp only [cell]
          rw [show 2*((k+1:ℕ):ℤ)-((n+1:ℕ):ℤ)-1 = 2*(k:ℤ)-n by omega,
            ih.1 k h, ih.2 k (by omega),
            show 2*(k:ℤ)-n+1 = 2*((k+1:ℕ):ℤ)-n-1 by omega, ih.2 (k+1) (by omega), odd_rule]
          conv_rhs => rw [Nat.choose_succ_succ]
          generalize (n+1).choose k = u
          generalize (n+1).choose (k+1) = v
          by_cases hu : u%2=0 <;> by_cases hv : v%2=0 <;> simp [hu,hv] <;> omega
        · have : k = n+1 := by omega
          subst k
          rw [outside n.succ _ (by omega)]
          simp

/-- Splitting a prefix into consecutive pairs. -/
lemma sum_pairs (f : ℕ → ℕ) (m : ℕ) :
    (∑ k ∈ range (2*m), f k) = ∑ k ∈ range m, (f (2*k)+f (2*k+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    omega

/-- Each interior odd position contributes once to the ON count or Pascal count.
The last even cell and the two endpoints of the Pascal row contribute three. -/
lemma row_count (n : ℕ) : onCount 182 n +
    ((range (n+2)).filter (fun k => Odd ((n+1).choose k))).card = 2*n+3 := by
  unfold onCount
  rw [sum_range_succ, sum_pairs, card_eq_sum_ones, sum_filter,
    sum_range_succ' _ (n+1), sum_range_succ]
  have last := (rows n).1 n (by omega)
  push_cast
  simp [last]
  rw [card_eq_sum_ones, sum_filter, show ∀ u v : ℕ, u+1+(v+1+1)=u+v+3 by omega,
    ← sum_add_distrib, sum_congr rfl (g := fun _ => 2) ?_]
  · simp [Nat.mul_comm]
  · intro k hk
    have h := mem_range.mp hk
    rw [show 2*(k:ℤ)+1-n = 2*((k+1:ℕ):ℤ)-n-1 by omega,
      (rows n).2 (k+1) (by omega), (rows n).1 k (by omega)]
    simp [Nat.odd_iff]; split_ifs <;> omega

/-- Accumulating row counts gives the Pascal total with its linear correction. -/
lemma total_count (n : ℕ) : a n + (2*(n+1)+1) = (A006046 (n+2) : ℤ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold a A006046 at ih ⊢
    rw [sum_range_succ _ (n+1), sum_range_succ _ (n+2)]
    have hr := row_count (n+1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    push_cast at *
    omega

/-- The linear coefficient sequence removed by the two divisions by X. -/
def linearSeries : PowerSeries ℚ := mk (fun n => 2*(n:ℚ)+1)

lemma series_decomposition : pascalSeries = X^2 * series + X * linearSeries := by
  ext n
  simp only [map_add, pascalSeries, coeff_mk, coeff_X_pow_mul']
  rcases n with _ | _ | n
  · simp [linearSeries, A006046]
  · simp [linearSeries, A006046]
    decide
  · rw [coeff_succ_X_mul]
    simp [series, linearSeries]
    exact_mod_cast (total_count n).symm

lemma linear_gf : linearSeries * (1-X)^2 = 1+X := by
  rw [pow_two, ← mul_assoc]
  simp only [mul_sub, mul_one]
  ext n
  rcases n with _ | _ | n <;> simp [linearSeries, coeff_succ_mul_X, coeff_X, coeff_one] <;> ring

end A267610

open A267610 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267610.main := by
  change X^2 * (1-X)^2 * series = (1-X)^2 * pascalSeries - X*(1+X)
  linear_combination -(1-X)^2 * series_decomposition - X * linear_gf
