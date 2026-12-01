import OMAStatements.S_mo_201234

open OMA.S_mo_201234
open AlgebraicGeometry CategoryTheory Limits

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201234.main) := by
  intro h
  have hloc := h Scheme.zariskiPrecoverage (Or.inl rfl)
  let Pt : Scheme.{0} := Scheme.Spec.obj (Opposite.op (CommRingCat.of ℚ))
  let 𝒰 := coprodOpenCover.{0, 0} Pt Pt
  have hid : Surjective (𝟙 (Pt ⨿ Pt)) := inferInstance
  have hcomp : Surjective (𝒰.f (Sum.inl PUnit.unit) ≫ 𝟙 (Pt ⨿ Pt)) :=
    hloc.comp 𝒰.mem₀ (𝒰.f (Sum.inl PUnit.unit)) ⟨Sum.inl PUnit.unit⟩ hid
  rw [Category.comp_id] at hcomp
  have hsurj : Function.Surjective (coprod.inl : Pt ⟶ Pt ⨿ Pt) := hcomp.surj
  let x₀ : Pt := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨x, hx⟩ := hsurj ((coprod.inr : Pt ⟶ Pt ⨿ Pt) x₀)
  exact inl_ne_inr Pt Pt x x₀ hx
