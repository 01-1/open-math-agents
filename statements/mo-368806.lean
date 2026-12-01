import Mathlib

/-! # Probability of a given string being a substring of another string
https://mathoverflow.net/questions/368806

Scan left to right. The state lists unfinished suffixes of matches started earlier.
An empty residual means success. At each letter also start a fresh match.
-/
namespace OMA.S_mo_368806

variable {A : Type*} [Fintype A] [DecidableEq A]

def advance (a : A) (rs : List (List A)) : List (List A) :=
  rs.filterMap fun r => match r with
    | [] => none
    | b :: t => if b = a then some t else none

def hit (D : A → ℝ) (s : List A) : ℕ → List (List A) → ℝ
  | 0, rs => if [] ∈ s :: rs then 1 else 0
  | n+1, rs => if [] ∈ s :: rs then 1 else
      ∑ a, D a * hit D s n (advance a (s :: rs))

theorem main : ∀ (D : A → ℝ), (∀ a, 0 ≤ D a) → (∑ a, D a = 1) →
    ∀ (s : List A) (n : ℕ),
    (∑ w : Fin n → A, if s <:+: List.ofFn w then ∏ i, D (w i) else 0) = hit D s n [] := by sorry

end OMA.S_mo_368806
