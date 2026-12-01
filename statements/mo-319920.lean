import Mathlib
/-! # Homotopy type of box topology

Source: https://mathoverflow.net/questions/319920

Here `WeakPoint` is the standard weak contractibility condition expressed as
path-connectedness together with trivial positive homotopy groups. -/
namespace OMA.S_mo_319920

def WeakPoint (X : Type*) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧
    ∀ (n : ℕ) (x : X), Subsingleton (HomotopyGroup.Pi (n+1) X x)

def box (I X : Type*) [TopologicalSpace X] : TopologicalSpace (I → X) :=
  TopologicalSpace.generateFrom
    {s | ∃ U : I → Set X, (∀ i, IsOpen (U i)) ∧
      s = {f | ∀ i, f i ∈ U i}}

theorem main : ∀ (X I : Type) [t : TopologicalSpace X],
    WeakPoint X → @WeakPoint (I → X) (box I X) := by sorry
end OMA.S_mo_319920
