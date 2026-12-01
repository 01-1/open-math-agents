import OMAStatements.S_mo_415675
import Mathlib
open CategoryTheory CategoryTheory.Functor
theorem OMA.solution : type_of% @OMA.S_mo_415675.main := by
  intro A B _ _ D E _ _ Q F G h L M a b
  have hA : (whiskeringRight A D E).obj F ⊣ (whiskeringRight A E D).obj G := by exact?
  have hB : (whiskeringRight B D E).obj F ⊣ (whiskeringRight B E D).obj G := by exact?
  exact ⟨Adjunction.leftAdjointUniq (a.comp hB) (hA.comp b)⟩
