import OMAStatements.S_mo_188179
import Mathlib

open OMA.S_mo_188179
open CategoryTheory Category Functor

theorem OMA.solution : type_of% @OMA.S_mo_188179.main := by
  intro C D E H _ _ _ _ G F G' F' G'' F'' a b c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U T
    let S : G' ⟶ G ⋙ U :=
      { app := fun X => G'.map (a.unit.app X ≫ T.app (G.obj X)) ≫ b.counit.app (U.obj (G.obj X))
        naturality := fun X Y f => by
          dsimp
          have ha := a.unit.naturality f
          dsimp at ha
          have hT := T.naturality (G.map f)
          dsimp at hT
          have hb := b.counit.naturality (U.map (G.map f))
          dsimp at hb
          rw [← assoc, ← G'.map_comp, ← assoc, ha, assoc, hT, ← assoc, G'.map_comp,
            G'.map_comp, assoc, assoc, hb]
          simp }
    refine ⟨S, ⟨fun X => ?_, fun X => rfl⟩, fun S' ⟨_, hS'⟩ => ?_⟩
    · dsimp [S]
      have hb := b.unit.naturality (a.unit.app X ≫ T.app (G.obj X))
      dsimp at hb
      have htri := b.right_triangle_components (U.obj (G.obj X))
      rw [F'.map_comp, ← assoc, ← hb, assoc, htri, comp_id]
    · ext X
      exact hS' X
  · intro X
    simp
  · intro U V T T' S S' h1 h2 X
    dsimp [IsMate] at h1 h2 ⊢
    have hT' := T'.naturality (S.app X)
    dsimp at hT'
    rw [F''.map_comp, ← assoc, h2 X, assoc, ← hT', ← assoc, h1 X, assoc]
  · intro U V θ T S h X
    dsimp [IsMate] at h ⊢
    rw [F'.map_comp, ← assoc, h X, assoc]
