import OMAStatements.S_mo_393920
import Mathlib
open Set Filter Topology OMA.S_mo_393920
theorem OMA.solution : type_of% @OMA.S_mo_393920.main := by
  intro G _ _ _ _
  constructor
  · intro h
    have ev : Continuous (fun p : G × C(G, ℂ) => p.2 p.1) := by
      have hh := (continuous_eval_const (F := C(G, ℂ)) (1 : G)).comp (h.comp ((continuous_fst (X := G) (Y := C(G, ℂ))).inv.prodMk continuous_snd))
      simpa [Function.comp_def, OMA.S_mo_393920.translate] using hh
    letI : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
    haveI : CompletelyRegularSpace G := UniformSpace.toCompletelyRegularSpace
    constructor
    intro x N hN
    obtain ⟨D,hD,hDc,hDN⟩ := exists_mem_nhds_isClosed_subset hN
    have hh := ev.continuousAt (x := (x, (0 : C(G, ℂ)))) (Metric.ball_mem_nhds (0 : ℂ) (show 0 < (1 : ℝ) by norm_num))
    rw [nhds_prod_eq] at hh
    obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hh
    obtain ⟨S,⟨hf,hs⟩,hSB⟩ := (ContinuousMap.hasBasis_nhds (0 : C(G, ℂ))).mem_iff.mp hB
    let K := ⋃ p ∈ S, p.1
    have hK : IsCompact K := hf.isCompact_biUnion (fun p hp => (hs _ _ hp).1)
    have sub : A ⊆ K := by
      intro y hy
      by_contra hn
      obtain ⟨f,hf',hfy,hfK⟩ := CompletelyRegularSpace.completely_regular y K hK.isClosed hn
      let g : C(G, ℂ) := ⟨fun z => (1 : ℂ) - ((f z : ℝ) : ℂ), by fun_prop⟩
      have hg : g ∈ B := by
        apply hSB
        simp only [mem_iInter]
        intro p hp z hz
        have hzK : z ∈ K := mem_iUnion₂.mpr ⟨p,hp,hz⟩
        have eq : g z = 0 := by simp [g,hfK hzK]
        rw [eq]; exact (hs _ _ hp).2.2 hz
      have bad := hAB (show (y,g) ∈ A ×ˢ B from ⟨hy,hg⟩)
      change g y ∈ Metric.ball (0 : ℂ) 1 at bad
      simpa [g,hfy,Metric.mem_ball] using bad
    exact ⟨K ∩ D, inter_mem (mem_of_superset hA sub) hD, inter_subset_right.trans hDN, hK.inter_right hDc⟩
  · intro h
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (G × C(G, ℂ)) × G => p.1.2 (p.1.1⁻¹ * p.2))
    fun_prop
