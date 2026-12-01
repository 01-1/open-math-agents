import OMAStatements.S_mo_187644

open CategoryTheory CategoryTheory.Abelian in
theorem OMA.solution : type_of% @OMA.S_mo_187644.main := by
  intro X Y f S h n V W i x j
  show (Ext.mk₀ _).comp (Ext.comp x h.extClass rfl) (zero_add _) =
    Ext.comp ((Ext.mk₀ _).comp x (zero_add _)) h.extClass rfl
  exact (Ext.comp_assoc _ _ _ _ _ (by omega)).symm
