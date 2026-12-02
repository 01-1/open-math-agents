import OMAStatements.S_mo_323878
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323878.main := by
  intro k V _ _ _ C hC
  have aux (L : Submodule k V) (h : Disjoint L C) :
      Module.finrank k (L.map C.mkQ) = Module.finrank k L ∧
        Function.Injective (fun x : L => C.mkQ x) := by
    have hd : Disjoint L (LinearMap.ker C.mkQ) := by rwa [Submodule.ker_mkQ]
    have hi : Set.InjOn C.mkQ (L : Set V) := LinearMap.injOn_of_disjoint_ker (fun _ hx => hx) hd
    have hj : Function.Injective (C.mkQ.comp L.subtype) := fun a b hab => Subtype.ext (hi a.property b.property hab)
    have hr : (C.mkQ.comp L.subtype).range = L.map C.mkQ := by rw [LinearMap.range_comp, Submodule.range_subtype]
    exact ⟨hr ▸ LinearMap.finrank_range_of_inj hj, hj⟩
  constructor
  · intro L hL hd
    simpa [hL] using aux L hd
  · intro A G hA hG h
    obtain ⟨L, hL⟩ := hG
    refine ⟨(aux A ((h L hL).2.2.mono_left (h L hL).2.1)).1.trans hA, ?_, ?_⟩
    · intro M hM
      obtain ⟨hr, ha, hd⟩ := h M hM
      exact ⟨(aux M hd).1.trans hr, Submodule.map_mono ha⟩
    · simp only [Set.image_iUnion, Submodule.map_coe]
