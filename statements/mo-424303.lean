import Mathlib
/-! # Is it possible to find UNSATisfiable solutions to a SAT problem with a SAT problem?
Source: https://mathoverflow.net/questions/424303

Boolean formulas, with variables partitioned into hidden inputs and visible configuration bits.
The conversion is effective; no polynomial size bound is asserted. -/
namespace OMA.S_mo_424303
inductive Formula (V : Type) where
  | lit : Bool → Formula V
  | var : V → Formula V
  | neg : Formula V → Formula V
  | conj : Formula V → Formula V → Formula V

def Formula.eval {V : Type} (a : V → Bool) : Formula V → Bool
  | .lit b => b
  | .var v => a v
  | .neg p => !(p.eval a)
  | .conj p q => p.eval a && q.eval a

/-- Plug in all the hidden inputs, leaving a formula in the configuration bits. -/
def plug {n m : Nat} (x : Fin n → Bool) : Formula (Fin n ⊕ Fin m) → Formula (Fin m)
  | .lit b => .lit b
  | .var (.inl i) => .lit (x i)
  | .var (.inr j) => .var j
  | .neg p => .neg (plug x p)
  | .conj p q => .conj (plug x p) (plug x q)

/-- Syntactic universal expansion over bit strings. -/
def expand {V : Type} : (n : Nat) → ((Fin n → Bool) → Formula V) → Formula V
  | 0, k => k (fun i => nomatch i)
  | n+1, k => .conj (expand n (fun t => k (Fin.cons false t)))
                      (expand n (fun t => k (Fin.cons true t)))

def convert {n m : Nat} (p : Formula (Fin n ⊕ Fin m)) : Formula (Fin m) :=
  expand n (fun x => .neg (plug x p))

theorem main : ∀ (n m : Nat) (p : Formula (Fin n ⊕ Fin m)) (y : Fin m → Bool),
    (convert p).eval y = true ↔ ¬ ∃ x : Fin n → Bool, p.eval (Sum.elim x y) = true := by sorry
end OMA.S_mo_424303
