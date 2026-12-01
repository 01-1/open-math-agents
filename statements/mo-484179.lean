import Mathlib

/-! # Is there a natural topology for subsets of a fixed topological space?
Source: https://mathoverflow.net/questions/484179

Use the Vietoris topology on the entire powerset, with hit and containment
opens. Direct image is continuous for every continuous map.
-/
namespace OMA.S_mo_484179
open Set

def hit {α : Type*} (U : Set α) : Set (Set α) := {A | (A ∩ U).Nonempty}
def inside {α : Type*} (U : Set α) : Set (Set α) := {A | A ⊆ U}

abbrev vietoris {α : Type*} [TopologicalSpace α] : TopologicalSpace (Set α) :=
  TopologicalSpace.generateFrom {s | ∃ U : Set α, IsOpen U ∧ (s = hit U ∨ s = inside U)}

theorem main :
    ∀ (M N : Type*) [TopologicalSpace M] [TopologicalSpace N]
      (f : M → N), Continuous f →
      letI : TopologicalSpace (Set M) := vietoris
      letI : TopologicalSpace (Set N) := vietoris
      Continuous (fun A : Set M => f '' A) ∧
        Continuous (fun x : M => ({x} : Set M)) := by
  sorry
end OMA.S_mo_484179
