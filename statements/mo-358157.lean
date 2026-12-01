import Mathlib
/-! # Borel measurability
Source: https://mathoverflow.net/questions/358157

Both spaces are locally compact Hausdorff (`T2Space`). The continuous injection gives
an isomorphism onto its range exactly when images of closed sets are relatively Borel.
In particular it suffices for the source to be sigma-compact.
-/
namespace OMA.S_mo_358157
open Set
theorem main : ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [hausdorffX : T2Space X] [hausdorffY : T2Space Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (i : X → Y) (_hi : Continuous i) (hinj : Function.Injective i),
    let e := Equiv.ofInjective i hinj
    let P := ∃ b : X ≃ᵐ range i, b.toEquiv = e
    (P ↔ ∀ s : Set X, IsClosed s → MeasurableSet (e '' s)) ∧
      (SigmaCompactSpace X → P) := by sorry
end OMA.S_mo_358157
