import OMAStatements.S_mo_307693

open CategoryTheory CategoryTheory.Limits Cardinal

namespace OMA.X_mo_307693

private theorem groupoidAccessible (C : Type) [Groupoid.{0} C] :
    IsFinitelyAccessibleCategory.{0} C := by
  have : Fact aleph0.{0}.IsRegular := fact_isRegular_aleph0
  have hcolim : HasCardinalFilteredColimits.{0} C aleph0.{0} := by
    constructor
    intro J _ _
    have : IsFiltered J := isFiltered_of_isCardinalFiltered J aleph0.{0}
    let j : J := IsFiltered.nonempty.some
    refine ⟨fun F => ?_⟩
    have hconst : F.IsEventuallyConstantFrom j := fun f => by infer_instance
    exact hconst.hasColimit
  have hpresent (X : C) : IsCardinalPresentable X aleph0.{0} := by
    constructor
    intro J _ _
    have : IsFiltered J := isFiltered_of_isCardinalFiltered J aleph0.{0}
    let j : J := IsFiltered.nonempty.some
    refine ⟨fun {F} => ⟨fun {c} _ => ?_⟩⟩
    let G := coyoneda.obj (Opposite.op X)
    have hconst : (F ⋙ G).IsEventuallyConstantFrom j := by
      intro j' f
      change IsIso (G.map (F.map f))
      infer_instance
    have : IsIso ((G.mapCocone c).ι.app j) := by
      change IsIso (G.map (c.ι.app j))
      infer_instance
    exact ⟨hconst.isColimitOfIsIso (G.mapCocone c)⟩
  have hgen : (⊤ : ObjectProperty C).IsCardinalFilteredGenerator aleph0.{0} := by
    refine ⟨fun X _ => hpresent X, fun X => ?_⟩
    have hfilter : IsCardinalFiltered PUnit.{1} aleph0.{0} :=
      (isCardinalFiltered_aleph0_iff PUnit).mpr inferInstance
    refine ⟨PUnit.{1}, inferInstance, hfilter, ?_⟩
    exact ⟨{ toColimitPresentation := ColimitPresentation.self X
             prop_diag_obj := fun _ => trivial }⟩
  have := hgen.hasCardinalFilteredGenerator
  exact {}

end OMA.X_mo_307693

open OMA.X_mo_307693

theorem OMA.solution : type_of% @OMA.S_mo_307693.main := by
  let G := Multiplicative ℤ
  let C := SingleObj G
  refine ⟨C, inferInstance, groupoidAccessible C, ?_⟩
  obtain ⟨f, g, h⟩ := exists_pair_ne G
  exact ⟨SingleObj.star G, SingleObj.star G, f, g, h⟩
