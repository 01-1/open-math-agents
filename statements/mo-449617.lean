import Mathlib
/-! # A formula which is true in all possibilities for variables in IPL
https://mathoverflow.net/questions/449617 -/
namespace OMA.S_mo_449617
-- k = n-2. The bit strings index the 2^m members of the distinguished layer.
inductive World (k m : ℕ) where
  | root
  | mid (bits : Fin m → Bool)
  | upper (i : Fin k) (j : Bool)

def level {k m} : World k m → ℕ
  | .root => k+1
  | .mid _ => k
  | .upper i _ => i.val

def reach {k m} (x y : World k m) := x = y ∨ level y < level x

inductive Formula (m : ℕ) where
  | atom (t : Fin m)
  | bot
  | conj (a b : Formula m)
  | disj (a b : Formula m)
  | imp (a b : Formula m)

structure Val (k m : ℕ) where
  holds : World k m → Fin m → Prop
  persist : ∀ x y t, reach x y → holds x t → holds y t

def forces {k m} (v : Val k m) (x : World k m) : Formula m → Prop
  | .atom t => v.holds x t
  | .bot => False
  | .conj a b => forces v x a ∧ forces v x b
  | .disj a b => forces v x a ∨ forces v x b
  | .imp a b => ∀ y, reach x y → forces v y a → forces v y b

def modelValid {k m} (v : Val k m) (a : Formula m) := ∀ x, forces v x a

theorem main : ∀ k m : ℕ, 0 < k → 0 < m → ∃ (a : Formula m) (v : Val k m),
  (¬ ∀ u : Val k m, modelValid u a) ∧ modelValid v a ∧
  (∀ x y : Fin m → Bool, x ≠ y → ∃ t, (v.holds (.mid x) t ↔ ¬ v.holds (.mid y) t)) := by sorry
end OMA.S_mo_449617
