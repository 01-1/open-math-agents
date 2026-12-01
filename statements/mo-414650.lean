import Mathlib

/-! # How many orthogonal matrices (not orthonormal) are there with entries in {0,1,-1}?
Source: https://mathoverflow.net/questions/414650

An upper bound by counting unordered selections of distinct nonzero rows.
-/
namespace OMA.S_mo_414650

/-- Entry code: 0,1,2 stand for 0,1,-1 respectively. -/
def val (a : Fin 3) : ℤ := if a = 2 then -1 else a.val

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) (Fin 3)

abbrev Good (n : ℕ) := { A : Mat n //
  (∀ i j, i ≠ j → ∑ k, val (A i k) * val (A j k) = 0) ∧
  Matrix.det (fun i j => val (A i j)) ≠ 0 }

def flip (s : Bool) (a : Fin 3) : Fin 3 := if s then -a else a

def Step {n : ℕ} (A B : Good n) : Prop :=
  ∃ (p q : Equiv.Perm (Fin n)) (r c : Fin n → Bool),
    ∀ i j, B.val i j = flip (r i) (flip (c j) (A.val (p i) (q j)))

def matrixSetoid (n : ℕ) : Setoid (Good n) :=
  Relation.EqvGen.setoid Step

abbrev Classes (n : ℕ) := Quotient (matrixSetoid n)

theorem main : ∀ n : ℕ, 0 < n →
    Nat.card (Classes n) ≤ (3 ^ n - 1).choose n := by sorry

end OMA.S_mo_414650
