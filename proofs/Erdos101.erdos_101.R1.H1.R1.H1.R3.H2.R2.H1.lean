import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2

/-! Three-color averaging, adapting the four-color count in the merged proof of Erdos101 R2.H1.R2.H1. -/
open EuclideanGeometry
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2.H1 := by
  intro S A hA
  let part (f : ↥S → Fin 3) (i : Fin 3) : Finset ℝ² :=
    S.filter (fun p => ∃ h : p ∈ S, f ⟨p, h⟩ = i)
  let good (f : ↥S → Fin 3) (L : AffineSubspace ℝ ℝ²) : Prop :=
    ((part f 0).filter (fun p => p ∈ L)).Nonempty ∧
    ((part f 1).filter (fun p => p ∈ L)).Nonempty ∧
    ((part f 2).filter (fun p => p ∈ L)).Nonempty
  have hL_cnt : ∀ L ∈ A,
      Fintype.card (↥S → Fin 3) ≤
        27 * (Finset.univ.filter (fun f : ↥S → Fin 3 => good f L)).card := by
    intro L hL
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,rfl,hzL⟩ := hA L hL
    let P : Finset ℝ² := {x,y,z}
    have hPsub : P ⊆ S := by
      intro t ht
      simp only [P,Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> assumption
    have hPline : ∀ q ∈ P, q ∈ line[ℝ,x,y] := by
      simpa [P] using And.intro (left_mem_affineSpan_pair ℝ x y)
        (And.intro (right_mem_affineSpan_pair ℝ x y) hzL)
    have hPcard : P.card = 3 := by simp [P,hxy,hxz,hyz]
    have hPcard' : Fintype.card ↥P = Fintype.card (Fin 3) := by
      rw [Fintype.card_coe, hPcard, Fintype.card_fin]
    let e : Fin 3 ≃ ↥P := (Fintype.equivOfCardEq hPcard').symm
    let ι : (↥(S \ P) → Fin 3) → (↥S → Fin 3) := fun g x =>
      if hx : (x : ℝ²) ∈ P then e.symm ⟨x, hx⟩
      else g ⟨x, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      funext y
      have hy := Finset.mem_sdiff.mp y.2
      have hx := congr_fun h ⟨y.1, hy.1⟩
      simp only [ι, dif_neg hy.2] at hx
      exact hx
    have hgood : ∀ g : ↥(S \ P) → Fin 3, good (ι g) (line[ℝ,x,y]) := by
      intro g
      have hits (i : Fin 3) : ((part (ι g) i).filter (fun t => t ∈ line[ℝ,x,y])).Nonempty := by
        have hm := (e i).property
        refine ⟨(e i).val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hPsub hm,hPsub hm,?_⟩,hPline _ hm⟩⟩
        simp [ι,hm]
      exact ⟨hits 0,hits 1,hits 2⟩
    have hsub : Finset.univ.image ι ⊆ Finset.univ.filter (fun f : ↥S → Fin 3 => good f (line[ℝ,x,y])) := by
      intro f hf
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood g⟩
    have hle : Fintype.card (↥(S \ P) → Fin 3) ≤
        (Finset.univ.filter (fun f : ↥S → Fin 3 => good f (line[ℝ,x,y]))).card := by
      calc Fintype.card (↥(S \ P) → Fin 3)
          = (Finset.univ : Finset (↥(S \ P) → Fin 3)).card := (Finset.card_univ).symm
        _ = (Finset.univ.image ι).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ.filter (fun f : ↥S → Fin 3 => good f (line[ℝ,x,y]))).card := Finset.card_le_card hsub
    have hadd : (S \ P).card + 3 = S.card := by
      rw [← hPcard]
      exact Finset.card_sdiff_add_card_eq_card hPsub
    have hcards : Fintype.card (↥S → Fin 3) = 27 * Fintype.card (↥(S \ P) → Fin 3) := by
      simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [← hadd, pow_add]
      norm_num
      ring
    omega
  have hsum :
      A.card * Fintype.card (↥S → Fin 3) ≤
        ∑ f : ↥S → Fin 3, 27 * (A.filter (fun L => good f L)).card := by
    calc A.card * Fintype.card (↥S → Fin 3)
        = ∑ _L ∈ A, Fintype.card (↥S → Fin 3) := by simp
      _ ≤ ∑ L ∈ A, 27 * (Finset.univ.filter (fun f : ↥S → Fin 3 => good f L)).card :=
          Finset.sum_le_sum fun L hL => hL_cnt L hL
      _ = 27 * ∑ L ∈ A, (Finset.univ.filter (fun f : ↥S → Fin 3 => good f L)).card := by
          rw [Finset.mul_sum]
      _ = 27 * ∑ f ∈ (Finset.univ : Finset (↥S → Fin 3)), (A.filter (fun L => good f L)).card := by
          congr 1
          exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L f => good f L)
      _ = ∑ f : ↥S → Fin 3, 27 * (A.filter (fun L => good f L)).card := by
          rw [Finset.mul_sum]
  have hex : ∃ f : ↥S → Fin 3, A.card ≤ 27 * (A.filter (fun L => good f L)).card := by
    by_contra h
    push Not at h
    have hlt : ∑ f : ↥S → Fin 3, 27 * (A.filter (fun L => good f L)).card <
        ∑ _f : ↥S → Fin 3, A.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => h f)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    rw [mul_comm (Fintype.card _)] at hlt
    omega
  obtain ⟨f, hf⟩ := hex
  have hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (part f i) (part f j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hp2
    exact hij (h1.symm.trans h2)
  refine ⟨part f 0,part f 1,part f 2,Finset.filter_subset ..,Finset.filter_subset ..,Finset.filter_subset ..,
    hdisj 0 1 (by decide),hdisj 0 2 (by decide),hdisj 1 2 (by decide),
    A.filter (fun L => good f L), Finset.filter_subset _ A, hf, ?_⟩
  intro L hL
  exact (Finset.mem_filter.mp hL).2
