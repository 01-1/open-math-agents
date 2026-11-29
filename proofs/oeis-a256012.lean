import OMAStatements.S_oeis_a256012

/-! Shorter proof: every `n > 23` is a sum of two distinct non-squarefree numbers, chosen by
`n % 4` (multiples of `4` or `9`); `27 = 9 + 18`. -/

namespace OMA.P_oeis_a256012

theorem ns (d : ℕ) {k : ℕ} (hk : d * d ∣ k) (hd : 2 ≤ d := by norm_num) : ¬Squarefree k :=
  fun h => by have := Nat.isUnit_iff.1 (h d hk); omega

theorem w {n : ℕ} (x y : ℕ) (hx : ¬Squarefree x) (hy : ¬Squarefree y) (hxy : x ≠ y := by omega)
    (h1 : 0 < x := by omega) (h2 : 0 < y := by omega) (hs : x + y = n := by omega) :
    0 < OMA.S_oeis_a256012.a n :=
  Finset.card_pos.2 ⟨{x, y}, by simp [Finset.insert_subset_iff, Finset.sum_pair hxy, hx, hy, hs] <;> omega⟩

end OMA.P_oeis_a256012

open OMA.P_oeis_a256012 in
theorem OMA.solution : type_of% @OMA.S_oeis_a256012.main := by
  intro n hn
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n = 27 ∨ n % 4 = 3 ∧ n ≠ 27) with
    h | h | h | rfl | h
  exacts [w 4 (n - 4) (ns 2 (by norm_num)) (ns 2 (by omega)),
    w 9 (n - 9) (ns 3 (by norm_num)) (ns 2 (by omega)),
    w 18 (n - 18) (ns 3 (by norm_num)) (ns 2 (by omega)),
    w 9 18 (ns 3 (by norm_num)) (ns 3 (by norm_num)),
    w 27 (n - 27) (ns 3 (by norm_num)) (ns 2 (by omega))]
