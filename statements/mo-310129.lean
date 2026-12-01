import Mathlib
/-! # Piece rank probability in this Stratego-like game
https://mathoverflow.net/questions/310129

Ranks and pieces are numbered from zero. Under a uniform hidden permutation, conditioning on all challenge domains makes all compatible permutations equally likely. `count` branches only over allowed, still available ranks. -/
namespace OMA.S_mo_310129
abbrev R (n : ℕ) := Fin n
def count {n : ℕ} (A : R n → Finset (R n)) : List (R n) → Finset (R n) → ℕ
| [], _ => 1
| i :: l, s => ∑ r ∈ A i ∩ s, count A l (s.erase r)
def deals {n : ℕ} (A : R n → Finset (R n)) := Finset.univ.filter (fun p : Equiv.Perm (R n) => ∀ i, p i ∈ A i)
theorem main : ∀ (n : ℕ) (A : R n → Finset (R n)) (h : (deals A).Nonempty) (i r : R n),
  (((deals A).filter (fun p => p i = r)).card : ℚ) / (deals A).card =
  (count (fun j => if j = i then A j ∩ {r} else A j) (List.finRange n) Finset.univ : ℚ) / count A (List.finRange n) Finset.univ := by sorry
end OMA.S_mo_310129
