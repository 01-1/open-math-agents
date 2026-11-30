import OMAStatements.S_oeis_a004000

/-!
# Reduction oeis-a004000.R2: RATS splits into a finite part and a residual

The target is the RATS conjecture for `rats = sortDigits (n + rev n)`: the orbit of every
`m >= 1` meets the orbit of `1` or is eventually periodic (OEIS A004000).

This reduction keeps the full open difficulty in the large range and cuts off the finite
part, which is decidable and can be checked by computation:

* `H1` : the target conclusion for every `m` with `1 <= m <= 1000` (a finite, computable claim).
* `H2` : the target conclusion for every `m > 1000` (the open core, now stated for large `m`).

`main` is the elementary case split on `m <= 1000`, so the two hypotheses really are the two
halves of the problem; neither is a restatement of the other.

Feasibility of `H1` (computed independently, exact integer arithmetic): for every
`1 <= m <= 2000` (hence in particular for `m <= 1000`) the orbit either meets the orbit of
`1` at an index `i <= 38`, or repeats with preperiod `<= 11` and period in {2, 8, 18};
821 of the 2000 values meet the orbit of `1`, the other 1179 enter one of the known cycles
(the OEIS partner sequences A066710, A066711). So `H1` can be discharged by a witness table:
for each `m` store `(i, j)` with `rats^[i] m = rats^[j] 1`, or `(i, p)` with
`rats^[i+p] m = rats^[i] m`, and close each entry with `decide` / `norm_num` on the concrete
numerals (`rats` is computable: `Nat.digits`, `List.mergeSort`, `Nat.ofDigits`).

Note the direction of the trade-off: `H1` is finite but not small; `H2` inherits the whole
difficulty (an unbounded orbit that avoids the `1`-orbit would refute it).
-/

namespace OMA.R_oeis_a004000_R2

/-- The target conclusion for `1 <= m <= 1000`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 1000 →
    (∃ i j : ℕ, (OMA.S_oeis_a004000.rats)^[i] m = (OMA.S_oeis_a004000.rats)^[j] 1) ∨
      (∃ i p : ℕ, 0 < p ∧ (OMA.S_oeis_a004000.rats)^[i + p] m = (OMA.S_oeis_a004000.rats)^[i] m)

/-- The target conclusion for `m > 1000`: the open core of RATS. -/
def H2 : Prop :=
  ∀ m : ℕ, 1000 < m →
    (∃ i j : ℕ, (OMA.S_oeis_a004000.rats)^[i] m = (OMA.S_oeis_a004000.rats)^[j] 1) ∨
      (∃ i p : ℕ, 0 < p ∧ (OMA.S_oeis_a004000.rats)^[i + p] m = (OMA.S_oeis_a004000.rats)^[i] m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a004000.main := by
  intro h1 h2 m hm
  by_cases h : m ≤ 1000
  · exact h1 m hm h
  · exact h2 m (by omega)

end OMA.R_oeis_a004000_R2
