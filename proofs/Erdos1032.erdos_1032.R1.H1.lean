import OMAReductions.R_Erdos1032_erdos_1032_R1

open Filter SimpleGraph

theorem OMA.solution : OMA.R_Erdos1032_erdos_1032_R1.H1 := by
  classical
  rintro ⟨d,hd,h⟩
  have pd : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  refine ⟨1/(d:ℝ),by positivity,frequently_atTop.2 (fun N => ?_)⟩
  obtain ⟨n,hn,G,degs,no3,⟨f,hf⟩,del⟩ := h N
  have pn : 0<n := by omega
  letI : Nonempty (Fin n) := ⟨⟨0,pn⟩⟩
  have h4 : G.Colorable 4 := ⟨Coloring.mk f (fun {u v} => hf u v)⟩
  have h3 : ¬ G.Colorable 3 := fun ⟨c⟩ => no3 ⟨c,fun _ _ h => c.valid h⟩
  have chi : G.chromaticNumber=4 := chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨h4,h3⟩
  have deg (v : Fin n) : n≤d*G.degree v := by
    simpa only [degree,neighborFinset_eq_filter] using degs v
  have vert (v : Fin n) : (⊤ : G.Subgraph).IsCriticalVertex v := by
    have pos : 0<G.degree v := by
      by_contra! hz
      have hh := deg v
      rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hh
      omega
    obtain ⟨w,hw⟩ := (G.degree_pos_iff_exists_adj v).mp pos
    obtain ⟨g,hg⟩ := del v w hw
    let H := (⊤ : G.Subgraph).deleteVerts {v}
    have col : H.coe.Colorable 3 := by
      refine ⟨Coloring.mk (fun x => g x.val) (fun {x y} hxy => ?_)⟩
      have ht := Subgraph.deleteVerts_adj.mp hxy
      apply hg _ _ ht.2.2.2.2
      intro he
      have hm : v ∈ s(x.val,y.val) := he ▸ Sym2.mem_mk_left v w
      rcases Sym2.mem_iff.mp hm with h | h
      · exact ht.2.1 h.symm
      · exact ht.2.2.2.1 h.symm
    change H.coe.chromaticNumber < (⊤ : G.Subgraph).coe.chromaticNumber
    rw [SimpleGraph.chromaticNumber_congr (Subgraph.topIso (G:=G)), chi]
    exact lt_of_le_of_lt col.chromaticNumber_le (by decide : (3 : ℕ∞)<4)
  have edge (e : Sym2 (Fin n)) (he : e ∈ G.edgeSet) : G.IsCriticalEdge e := by
    induction e using Sym2.ind with | h u v =>
      obtain ⟨g,hg⟩ := del u v he
      have col : (G.deleteEdges {s(u,v)}).Colorable 3 := by
        refine ⟨Coloring.mk g (fun {x y} hxy => ?_)⟩
        exact hg x y (SimpleGraph.deleteEdges_adj.mp hxy).1 (SimpleGraph.deleteEdges_adj.mp hxy).2
      change (G.deleteEdges {s(u,v)}).chromaticNumber < G.chromaticNumber
      rw [chi]
      exact lt_of_le_of_lt col.chromaticNumber_le (by decide : (3 : ℕ∞)<4)
  refine ⟨n,by omega,G,⟨⟨chi,vert⟩,edge⟩,?_⟩
  obtain ⟨v,hv⟩ := G.exists_minimal_degree_vertex
  rw [hv,one_div,inv_mul_eq_div,div_le_iff₀ pd]
  exact_mod_cast (by simpa [Nat.mul_comm] using deg v : n ≤ G.degree v*d)
