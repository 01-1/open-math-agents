import Mathlib

/-! # Where is the flaw in this argument with p-adic extensions?
https://mathoverflow.net/questions/359679

Use monomials with nonnegative exponents of the form `m / p^n` to model the polynomial ring with all p-power roots of t.
-/
namespace OMA.S_mo_359679
noncomputable section

def exps (p : ℕ) [Fact p.Prime] : AddSubmonoid ℚ where
  carrier := {q | ∃ m n : ℕ, q = (m : ℚ) / (p : ℚ)^n}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨m,n,rfl⟩ ⟨k,l,rfl⟩
    refine ⟨m*p^l+k*p^n,n+l,?_⟩
    push_cast
    rw [pow_add]
    have h : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
    field_simp

def cutoff (p : ℕ) [Fact p.Prime] : exps p := ⟨(↑(p-1 : ℕ) : ℚ), p-1, 0, by simp⟩

abbrev A (p : ℕ) [Fact p.Prime] := AddMonoidAlgebra (ZMod p) (exps p)
def I (p : ℕ) [Fact p.Prime] : Ideal (A p) := Ideal.span {AddMonoidAlgebra.single (cutoff p) 1}
abbrev R (p : ℕ) [Fact p.Prime] := A p ⧸ I p

theorem main : ∀ (p : ℕ) [Fact p.Prime], ¬ PerfectRing (R p) p := by sorry
end
end OMA.S_mo_359679
