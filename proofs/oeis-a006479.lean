import OMAStatements.S_oeis_a006479

open OMA.S_oeis_a006479 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a006479.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n, ih with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp [a, u, v, Nat.fib_add_two]
  | m + 7, ih =>
    rw [a, ih (m + 6) (by omega), ih (m + 5) (by omega), ih (m + 4) (by omega),
      ih (m + 3) (by omega), ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
    simp only [u, v, Nat.fib_add_two, Nat.add_assoc, Nat.reduceAdd]
    push_cast
    ring
