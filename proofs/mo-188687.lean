import OMAStatements.S_mo_188687
import Mathlib
open CategoryTheory OMA.S_mo_188687
theorem OMA.solution : type_of% @OMA.S_mo_188687.main := by
  intro A B C D ca cb cc cd L G M F K H Kr Hr g f k h θ gfull gfaith ffull ffaith
  constructor
  · intro hm X Y p hp
    have e := (mate g f θ).naturality p
    dsimp only [Functor.comp_map] at e
    exact IsIso.of_isIso_fac_right e
  · intro hp
    letI : IsIso f.counit := f.counit_isIso_of_R_fully_faithful
    letI : IsIso g.counit := g.counit_isIso_of_R_fully_faithful
    letI : ∀ X, IsIso ((mate g f θ).app X) := by
      intro X
      have hi : IsIso (𝟙 (L.obj X)) := inferInstance
      have hu : IsIso (L.map (g.unit.app X)) := IsIso.of_isIso_fac_right (g.left_triangle_components X)
      letI := hp (g.unit.app X) hu
      dsimp only [mate]
      infer_instance
    exact NatIso.isIso_of_isIso_app _
