import Mathlib
/-! # QR code problem
https://mathoverflow.net/questions/503280

An inclusion-exclusion formula, using the number of pixel classes after identifying
all pixels in each of a chosen family of squares.
-/
namespace OMA.S_mo_503280
open Finset
abbrev Pixel (n : ℕ) := Fin n × Fin n
abbrev Box (n : ℕ) := Pixel n × Fin (n+1)
def valid {n} (s : Box n) : Prop := 0 < s.2.val ∧ s.1.1.val + s.2.val ≤ n ∧ s.1.2.val + s.2.val ≤ n
def inside {n} (s : Box n) (p : Pixel n) : Prop := s.1.1.val ≤ p.1.val ∧ p.1.val < s.1.1.val + s.2.val ∧ s.1.2.val ≤ p.2.val ∧ p.2.val < s.1.2.val + s.2.val
def monoBox {n} (c : Pixel n → Bool) (s : Box n) := ∀ p q, inside s p → inside s q → c p = c q
noncomputable def largest {n} (c : Pixel n → Bool) : ℕ := by classical exact (univ.filter fun s : Box n => valid s ∧ monoBox c s).sup fun s => s.2.val
noncomputable def candidates (n k : ℕ) : Finset (Box n) := by classical exact univ.filter fun s => valid s ∧ k ≤ s.2.val
def link {n} (T : Finset (Box n)) (p q : Pixel n) := ∃ s ∈ T, inside s p ∧ inside s q
noncomputable def classes {n} (T : Finset (Box n)) := Nat.card (Quot (link T))
noncomputable def numerator (n : ℕ) : ℤ := ∑ i ∈ range n, ∑ T ∈ (candidates n (i+1)).powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (T.card+1) * 2 ^ classes T
 theorem main : ∀ n : ℕ, 0 < n → (∑ c : Pixel n → Bool, (largest c : ℚ)) / 2^(n^2) = (numerator n : ℚ) / 2^(n^2) := by sorry
end OMA.S_mo_503280
