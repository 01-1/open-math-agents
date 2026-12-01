import Mathlib

/-! ## Can one optimize the probability that an identity is satisfied until the probability is 1?
https://mathoverflow.net/questions/321799

The proposed universal convergence property, restricted to an identity `F(c,d,z) = e`.
The reduct consists of the ternary operation `F` and constant `e`; the expansion
adds two nullary symbols `c,d`. A path may even use probability-preserving steps. -/
namespace OMA.S_mo_321799

variable {X : Type} [Fintype X] [DecidableEq X]

def score (F : X → X → X → X) (e : X) (p : X × X) : ℕ :=
  (Finset.univ.filter fun z => F p.1 p.2 z = e).card

def step (F : X → X → X → X) (e : X) (p q : X × X) : Prop :=
  (p.1 = q.1 ∨ p.2 = q.2) ∧ score F e p ≤ score F e q

theorem main : ∀ (X : Type) [Fintype X] [DecidableEq X]
    (F : X → X → X → X) (e : X),
    (∃ q : X × X, ∀ z, F q.1 q.2 z = e) →
    ∀ p : X × X, ∃ q : X × X,
      Relation.ReflTransGen (step F e) p q ∧ ∀ z, F q.1 q.2 z = e := by sorry

end OMA.S_mo_321799
