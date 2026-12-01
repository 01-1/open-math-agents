import Mathlib

/-! # (MK) universal class = von Neumann universe?
Source: https://mathoverflow.net/questions/466606

An axiomatic proof, with variables for the set domain and its membership
relation. Classes are expressed by predicates. We list only principles of MK
used below: set induction, strong collection, union, ordinal successor, and
the cumulative hierarchy recursion `V(a) = ⋃ b ∈ a, P(V(b))`. In the
presence of foundation a von Neumann ordinal is a transitive set of
transitive sets. Strong collection here is the usual class-parameter schema
(read the predicate variables schematically); in MK with class choice one
can also obtain it by collecting chosen witnesses by class replacement.
-/
namespace OMA.S_mo_466606

def sub {S : Type*} (E : S → S → Prop) (a b : S) : Prop := ∀ z, E z a → E z b

def transSet {S : Type*} (E : S → S → Prop) (a : S) : Prop := ∀ z, E z a → sub E z a

def ord {S : Type*} (E : S → S → Prop) (a : S) : Prop := transSet E a ∧ ∀ z, E z a → transSet E z

theorem main : ∀ {S : Type*} [Nonempty S] (E : S → S → Prop) (V : S → S),
    (∀ P : S → Prop, (∀ x, (∀ y, E y x → P y) → P x) → ∀ x, P x) →
    (∀ (R : S → S → Prop) (x : S), (∀ y, E y x → ∃ b, R y b) →
      ∃ c, (∀ y, E y x → ∃ b, E b c ∧ R y b) ∧ (∀ b, E b c → ∃ y, E y x ∧ R y b)) →
    (∀ c, ∃ u, ∀ z, E z u ↔ ∃ b, E b c ∧ E z b) →
    (∀ a, ord E a → ∃ s, ord E s ∧ E a s) →
    (∀ a, ord E a → ∀ x, E x (V a) ↔ ∃ b, E b a ∧ sub E x (V b)) →
    {x : S | ∃ y, E x y} = {x : S | ∃ a, ord E a ∧ E x (V a)} := by sorry

end OMA.S_mo_466606
