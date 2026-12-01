import OMAStatements.S_mo_38499

open CategoryTheory TopCat

theorem OMA.solution : type_of% @OMA.S_mo_38499.main := by
  intro X F G φ hφ x a b hab
  have : Mono φ := hφ
  have hmono_pre : Mono φ.1 := (TopCat.Sheaf.forget (Type _) X).map_mono φ
  have hinj_app : ∀ U : (TopologicalSpace.Opens X)ᵒᵖ, Function.Injective (φ.1.app U) := by
    intro U
    have : Mono (φ.1.app U) := (NatTrans.mono_iff_mono_app φ.1).mp hmono_pre U
    exact (mono_iff_injective (φ.1.app U)).mp inferInstance
  obtain ⟨U, hU, s, rfl⟩ := F.presheaf.exists_germ_eq a
  obtain ⟨V, hV, t, rfl⟩ := F.presheaf.exists_germ_eq b
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply] at hab
  obtain ⟨W, hW, iU, iV, hEq⟩ := G.presheaf.germ_eq x hU hV _ _ hab
  have hnatU : φ.1.app (Opposite.op W) (F.presheaf.map iU.op s) =
      G.presheaf.map iU.op (φ.1.app (Opposite.op U) s) :=
    NatTrans.naturality_apply φ.1 iU.op s
  have hnatV : φ.1.app (Opposite.op W) (F.presheaf.map iV.op t) =
      G.presheaf.map iV.op (φ.1.app (Opposite.op V) t) :=
    NatTrans.naturality_apply φ.1 iV.op t
  have hEq' : φ.1.app (Opposite.op W) (F.presheaf.map iU.op s) =
      φ.1.app (Opposite.op W) (F.presheaf.map iV.op t) := by
    rw [hnatU, hnatV, hEq]
  have hst : F.presheaf.map iU.op s = F.presheaf.map iV.op t := hinj_app (Opposite.op W) hEq'
  have h1 := TopCat.Presheaf.germ_res_apply F.presheaf iU x hW s
  have h2 := TopCat.Presheaf.germ_res_apply F.presheaf iV x hW t
  rw [← h1, ← h2, hst]
