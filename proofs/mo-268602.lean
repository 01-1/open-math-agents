import OMAStatements.S_mo_268602
import Mathlib
open CategoryTheory MonoidalCategory MonoidalClosed

theorem OMA.solution : type_of% @OMA.S_mo_268602.main := by
  intro C _ _ _ D _ _ _ F _ _ G sep liftG X Y
  let e := (ihom.ev X).app Y
  let k := Functor.LaxMonoidal.μ F X ((ihom X).obj Y) ≫ F.map e
  change Mono (curry k)
  constructor
  intro A f g h
  apply sep f g
  intro p
  obtain ⟨a, ha⟩ := liftG _ (p ≫ f)
  obtain ⟨b, hb⟩ := liftG _ (p ≫ g)
  have he : F.map a ≫ curry k = F.map b ≫ curry k := by rw [ha, hb, Category.assoc, Category.assoc, h]
  have evalEq := congrArg (fun q => MonoidalClosed.uncurry (A := F.obj X) q) he
  simp only [uncurry_natural_left, uncurry_curry] at evalEq
  dsimp only [k] at evalEq
  rw [← Category.assoc, ← Category.assoc, Functor.LaxMonoidal.μ_natural_right, Functor.LaxMonoidal.μ_natural_right, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp] at evalEq
  have hab := F.map_injective ((cancel_epi (Functor.LaxMonoidal.μ F X G)).mp evalEq)
  have ident (z : G ⟶ (ihom X).obj Y) : MonoidalClosed.uncurry z = X ◁ z ≫ e := by
    have hh := uncurry_natural_left z (𝟙 ((ihom X).obj Y))
    simpa only [Category.comp_id, uncurry_id_eq_ev, e] using hh
  have hz : a = b := by
    simpa only [curry_uncurry] using congrArg (fun q => curry q) ((ident a).trans (hab.trans (ident b).symm))
  rw [← ha, ← hb, hz]
