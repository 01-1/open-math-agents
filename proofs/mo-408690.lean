import OMAStatements.S_mo_408690
import Mathlib

universe u

open CategoryTheory SSet Limits Simplicial MonoidalCategory HomotopicalAlgebra

private noncomputable def prodIsoTensor {X Y : SSet.{u}} : X ⨯ Y ≅ X ⊗ Y where
  hom := CartesianMonoidalCategory.lift prod.fst prod.snd
  inv := prod.lift (CartesianMonoidalCategory.fst X Y) (CartesianMonoidalCategory.snd X Y)
  hom_inv_id := by
    apply prod.hom_ext <;> simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [prod.lift_fst, prod.lift_snd]

private theorem aux {K : SSet.{u}} [KanComplex K] (n m : ℕ) (k : Fin (m + 2))
    (f : ((Δ[n] : SSet.{u}) ⨯ (horn (m + 1) k : SSet.{u})) ⟶ K) :
    ∃ g : ((Δ[n] : SSet.{u}) ⨯ (Δ[m + 1] : SSet.{u})) ⟶ K,
      prod.map (𝟙 (Δ[n] : SSet.{u})) (horn (m + 1) k).ι ≫ g = f := by
  have h1 : anodyneExtensions ((Δ[n] : SSet.{u}) ◁ (horn (m + 1) k).ι) :=
    (anodyneExtensions.horn_ι k).whiskerLeft (Δ[n] : SSet.{u})
  have h2 : HasLiftingProperty ((Δ[n] : SSet.{u}) ◁ (horn (m + 1) k).ι) (terminal.from K) :=
    h1 (terminal.from K) (by rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
  have iso : Arrow.mk (prod.map (𝟙 (Δ[n] : SSet.{u})) (horn (m + 1) k).ι) ≅
      Arrow.mk ((Δ[n] : SSet.{u}) ◁ (horn (m + 1) k).ι) :=
    Arrow.isoMk prodIsoTensor prodIsoTensor (by
      apply CartesianMonoidalCategory.hom_ext <;> simp [prodIsoTensor])
  have : HasLiftingProperty (prod.map (𝟙 (Δ[n] : SSet.{u})) (horn (m + 1) k).ι)
      (terminal.from K) :=
    (HasLiftingProperty.iff_of_arrow_iso_left iso (terminal.from K)).2 h2
  have sq : CommSq f (prod.map (𝟙 (Δ[n] : SSet.{u})) (horn (m + 1) k).ι)
      (terminal.from K) (terminal.from _) :=
    ⟨by apply terminal.hom_ext⟩
  exact ⟨sq.lift, sq.fac_left⟩

theorem OMA.solution : type_of% @OMA.S_mo_408690.main :=
  fun {_} _ n m k f => aux n m k f
