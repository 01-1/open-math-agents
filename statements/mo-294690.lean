import Mathlib

/-! # An ideal with a unique ideal maximal with respect to not containing it
https://mathoverflow.net/questions/294690

A criterion using the maximal proper subideals of I and a test on pairs of ring elements.
-/
namespace OMA.S_mo_294690

def coat {R : Type*} [CommRing R] (I H : Ideal R) : Prop :=
  H < I ∧ ∀ K : Ideal R, H ≤ K → K < I → K = H

def bad {R : Type*} [CommRing R] (I H : Ideal R) (r : R) : Prop :=
  ¬ I ≤ H ⊔ Ideal.span {r}

theorem main : ∀ {R : Type*} [CommRing R] (I : Ideal R), I ≠ ⊥ →
    ((∃! J : Ideal R, Maximal (fun K => ¬ I ≤ K) J) ↔
    ∃ H : Ideal R, coat I H ∧ (∀ H', coat I H' → H' = H) ∧
      ∀ a b : R, bad I H a → bad I H b → bad I H (a + b)) := by sorry
end OMA.S_mo_294690
