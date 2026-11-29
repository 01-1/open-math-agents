import OMAReductions.R_Erdos1032_erdos_1032_variants_five_R1

-- Credit: @Oceanswave
/-! Edge-to-vertex criticality (via `deg ≥ 1`) and explicit `Fin 4`/`Fin 5` coloring bridge
(`Erdos1032.erdos_1032.variants.five.R1.H1`). -/

open Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1032_erdos_1032_variants_five_R1.H1 := by
  rintro ⟨d, hd1, hinf⟩
  refine ⟨1 / (d : ℝ), by positivity, ?_⟩
  rw [frequently_atTop]
  intro N
  obtain ⟨n, hn, G, hdeg, hnot4, hcol5, hedge⟩ := hinf N
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hcol5' : G.Colorable 5 := by
    obtain ⟨f, hf⟩ := hcol5
    exact ⟨SimpleGraph.Coloring.mk f (fun h => hf _ _ h)⟩
  have hnot4' : ¬ G.Colorable 4 := by
    rintro ⟨c⟩
    exact hnot4 ⟨c, fun u v h => c.valid h⟩
  have hchi5 : G.chromaticNumber = 5 := by
    apply le_antisymm
    · exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol5'
    · by_contra hlt
      push Not at hlt
      have hle4 : G.chromaticNumber ≤ 4 := by
        cases h : G.chromaticNumber with
        | top => rw [h] at hlt; exact absurd hlt (not_lt_of_ge le_top)
        | coe m =>
          rw [h] at hlt
          have hm : m < 5 := by exact_mod_cast hlt
          exact_mod_cast (by omega : m ≤ 4)
      exact hnot4' (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle4)
  refine ⟨n, hnN, G, ⟨⟨hchi5, ?_⟩, ?_⟩, ?_⟩
  · intro v
    change ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber < (⊤ : G.Subgraph).coe.chromaticNumber
    have htop_chi : (⊤ : G.Subgraph).coe.chromaticNumber = 5 := by
      have hiso : (⊤ : G.Subgraph).coe ≃g G := SimpleGraph.Subgraph.topIso
      apply le_antisymm
      · obtain ⟨c⟩ := hcol5'
        exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr ⟨c.comp hiso.toHom⟩
      · by_contra hlt
        push Not at hlt
        have hle4 : (⊤ : G.Subgraph).coe.chromaticNumber ≤ 4 := by
          cases h : (⊤ : G.Subgraph).coe.chromaticNumber with
          | top => rw [h] at hlt; exact absurd hlt (not_lt_of_ge le_top)
          | coe m =>
            rw [h] at hlt
            have hm : m < 5 := by exact_mod_cast hlt
            exact_mod_cast (by omega : m ≤ 4)
        obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle4
        exact hnot4' ⟨c.comp hiso.symm.toHom⟩
    rw [htop_chi]
    have hdeg_pos : 0 < (Finset.univ.filter fun w : Fin n => G.Adj v w).card := by
      have h1 := hdeg v
      by_contra h0
      have hz : (Finset.univ.filter fun w : Fin n => G.Adj v w).card = 0 := by omega
      rw [hz, mul_zero] at h1
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg_pos
    have hvw : G.Adj v w := (Finset.mem_filter.mp hw).2
    obtain ⟨f, hf⟩ := hedge v w hvw
    have hdel_col4 : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Colorable 4 := by
      refine ⟨SimpleGraph.Coloring.mk (fun x => f x.1) ?_⟩
      intro x y hxy
      have hx_ne : x.1 ≠ v := by
        have hx := x.2
        simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
          Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hx
        exact hx
      have hy_ne : y.1 ≠ v := by
        have hy := y.2
        simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
          Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hy
        exact hy
      have hxy' : ((⊤ : G.Subgraph).deleteVerts {v}).Adj x.1 y.1 := hxy
      have hGxy : G.Adj x.1 y.1 := hxy'.adj_sub
      have hne_edge : s(x.1, y.1) ≠ s(v, w) := by
        intro heq
        have hv_mem : v ∈ s(v, w) := Sym2.mem_mk_left v w
        rw [← heq, Sym2.mem_iff] at hv_mem
        rcases hv_mem with h1 | h1
        · exact hx_ne h1.symm
        · exact hy_ne h1.symm
      exact hf x.1 y.1 hGxy hne_edge
    have hle4 : ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber ≤ 4 :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr hdel_col4
    exact lt_of_le_of_lt hle4 (by decide : (4 : ℕ∞) < 5)
  · intro e he
    change (G.deleteEdges {e}).chromaticNumber < G.chromaticNumber
    rw [hchi5]
    have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
    have hadj_out : G.Adj e.out.1 e.out.2 := by
      have hmem : s(e.out.1, e.out.2) ∈ G.edgeSet := by rwa [hout]
      simpa using hmem
    obtain ⟨f, hf⟩ := hedge e.out.1 e.out.2 hadj_out
    have hdel_col4 : (G.deleteEdges {e}).Colorable 4 := by
      refine ⟨SimpleGraph.Coloring.mk f ?_⟩
      intro x y hxy
      rw [SimpleGraph.deleteEdges_adj] at hxy
      refine hf x y hxy.1 ?_
      rw [hout]
      exact hxy.2
    have hle4 : (G.deleteEdges {e}).chromaticNumber ≤ 4 :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr hdel_col4
    exact lt_of_le_of_lt hle4 (by decide : (4 : ℕ∞) < 5)
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    have hdeg_eq : G.degree v = (Finset.univ.filter fun w : Fin n => G.Adj v w).card := by
      rw [SimpleGraph.degree]
      congr 1
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    have hnat : n ≤ d * G.minDegree := by
      rw [hv, hdeg_eq]
      exact hdeg v
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hr : (n : ℝ) ≤ (d : ℝ) * (G.minDegree : ℝ) := by exact_mod_cast hnat
    rw [one_div_mul_eq_div, div_le_iff₀ hd_pos]
    linarith
