import OMAStatements.S_mo_357918
import Mathlib

open OMA.S_mo_357918

theorem OMA.solution : type_of% @OMA.S_mo_357918.main := by
  intro n H
  constructor
  · rintro ⟨hc, hi⟩
    let f : E n →+ E n × E n := (AddMonoidHom.id (E n)).prod 0
    let K := H.comap f
    have hk (v : E n) : v ∈ K ↔ (v, (0 : E n)) ∈ H := Iff.rfl
    refine ⟨K, ?_, ?_⟩
    · exact hc.preimage (show Continuous (fun v : E n => (v,(0 : E n))) from continuous_id.prodMk continuous_const)
    · have rot (v w : E n) (h : (v,w) ∈ H) : (-w,v) ∈ H := by
        simpa using hi 0 (-1) 1 0 (by decide) v w h
      ext p
      obtain ⟨v,w⟩ := p
      change (v,w) ∈ H ↔ v ∈ K ∧ w ∈ K
      constructor
      · intro h
        have h' : (v+w,w) ∈ H := by simpa using hi 1 0 (-1) 1 (by decide) v w h
        have hw : (w,(0 : E n)) ∈ H := by simpa using H.sub_mem h' h
        have hz : ((0 : E n),w) ∈ H := by simpa using rot w 0 hw
        exact ⟨hk v |>.mpr (by simpa using H.sub_mem h hz), (hk w).mpr hw⟩
      · rintro ⟨hv,hw⟩
        have hz : ((0 : E n),w) ∈ H := by simpa using rot w 0 ((hk w).mp hw)
        simpa using H.add_mem ((hk v).mp hv) hz
  · rintro ⟨K,hc,rfl⟩
    refine ⟨hc.prod hc, ?_⟩
    intro a b c d _ v w h
    exact ⟨K.sub_mem (K.zsmul_mem h.1 d) (K.zsmul_mem h.2 c), K.add_mem (K.neg_mem (K.zsmul_mem h.1 b)) (K.zsmul_mem h.2 a)⟩
