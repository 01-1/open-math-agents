import Mathlib
/-! # Even-supported Z/2-graded A-infinity algebras
https://mathoverflow.net/questions/396641
-/
namespace OMA.S_mo_396641
abbrev V := ℚ × ℚ
abbrev Ops := (k : ℕ) → MultilinearMap ℚ (fun _ : Fin k => V) V
/-- All inputs are even. Insert the operation of arity j+1 after r inputs. -/
def inserted (m : Ops) (n r j : ℕ) (x : ℕ → V) : Fin (n-j) → V := fun i =>
  if i.val < r then x i.val else if i.val = r then m (j+1) (fun a => x (r+a.val)) else x (i.val+j)
/-- Uncurved Stasheff identities on the purely even space, with sign (-1)^(r+st). -/
def identities (m : Ops) : Prop := ∀ (n : ℕ), 0 < n → ∀ x : ℕ → V,
  (∑ r ∈ Finset.range n, ∑ j ∈ Finset.range (n-r), ((-1 : ℚ)^(r+(j+1)*(n-r-j-1))) • m (n-j) (inserted m n r j x)) = 0
/-- V is the entire even component, the odd component being zero. Thus the degree condition is vanishing at odd arities. -/
theorem main : ∃ m : Ops, m 0 = 0 ∧ (∀ k, Odd k → m k = 0) ∧ identities m ∧ m 4 ≠ 0 := by sorry
end OMA.S_mo_396641
