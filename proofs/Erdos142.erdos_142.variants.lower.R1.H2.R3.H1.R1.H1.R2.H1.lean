import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2

/-! The finite Turán clique bound is from @midnitefox (#43296) and uses
Mathlib’s extremal graph theorem. We apply it to pairs avoiding each given
directed edge in both orientations. The exact-target Caro–Wei approach
appears in work by @ivillar and @mijuny (#41718). @Mapika provided the current merged proof. -/
open Finset SimpleGraph

private theorem clique_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∃ C : Finset V, G.IsClique C ∧ Fintype.card V ^ 2 ≤
      C.card * (univ.filter fun u : V × V => ¬G.Adj u.1 u.2).card := by
  classical
  obtain ⟨C, hC, hcard⟩ := G.exists_isNClique_cliqueNum
  refine ⟨C, hC, ?_⟩
  have cf : G.CliqueFree (G.cliqueNum + 1) := by
    intro s hs
    have hle := hs.isClique.card_le_cliqueNum
    have := hs.card_eq
    omega
  cases h : G.cliqueNum with
  | zero =>
    rw [h, zero_add, cliqueFree_one] at cf
    letI := cf
    simp
  | succ r =>
    obtain ⟨H, _, hH⟩ := exists_isTuranMaximal (V := V) (Nat.succ_pos r)
    rw [h] at cf
    have he := hH.2 cf
    rw [((isTuranMaximal_iff_nonempty_iso_turanGraph (Nat.succ_pos r)).mp hH).some.card_edgeFinset_eq] at he
    have est := (Nat.mul_le_mul_left (2 * (r+1)) he).trans mul_card_edgeFinset_turanGraph_le
    simp only [Nat.add_sub_cancel] at est
    let e : {u : V × V // G.Adj u.1 u.2} ≃ G.Dart :=
      ⟨fun u => ⟨u.val, u.property⟩, fun d => ⟨d.toProd, d.adj⟩,
       fun _ => rfl, fun _ => rfl⟩
    have total := card_filter_add_card_filter_not (s := univ)
      (fun u : V × V => G.Adj u.1 u.2)
    rw [← Fintype.card_subtype, Fintype.card_congr e, G.dart_card_eq_twice_card_edges,
      card_univ, Fintype.card_prod, ← sq] at total
    rw [hcard, h]
    nlinarith only [total, congrArg (fun a : ℕ => r * a) total, est]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2.H1 := by
  classical
  intro V A E hloop
  let G : SimpleGraph A := {
    Adj := fun x y => x ≠ y ∧ (x.val,y.val) ∉ E ∧ (y.val,x.val) ∉ E
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun x h => h.1 rfl⟩ }
  obtain ⟨C,hC,hsize⟩ := clique_bound G
  refine ⟨C.image Subtype.val, ?_, ?_, ?_⟩
  · rintro _ hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact u.property
  · let F := A.diag ∪ (E ∪ E.image Prod.swap)
    have hbad : (univ.filter fun u : A × A => ¬G.Adj u.1 u.2).card ≤ F.card := by
      apply card_le_card_of_injOn (fun u : A × A => (u.1.val,u.2.val))
      · rintro ⟨x,y⟩ hu
        by_cases heq : x=y
        · exact mem_union_left _ (mem_diag.mpr ⟨x.property,congrArg Subtype.val heq⟩)
        by_cases hxy : (x.val,y.val) ∈ E
        · exact mem_union_right _ (mem_union_left _ hxy)
        have hyx : (y.val,x.val) ∈ E := by
          by_contra h
          exact (mem_filter.mp hu).2 ⟨heq,hxy,h⟩
        exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,hyx,rfl⟩))
      · intro x _ y _ h
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    have hf : F.card ≤ A.card + 2*E.card := calc
      _ ≤ A.diag.card + (E ∪ E.image Prod.swap).card := card_union_le _ _
      _ ≤ A.diag.card + (E.card + (E.image Prod.swap).card) :=
        Nat.add_le_add_left (card_union_le _ _) _
      _ ≤ A.card + 2*E.card := by
        rw [Finset.diag, card_map, two_mul]
        exact Nat.add_le_add_left (Nat.add_le_add_left card_image_le _) _
    rw [card_image_of_injective _ Subtype.val_injective, Nat.mul_comm (A.card + 2*E.card) C.card]
    exact (by simpa using hsize : A.card^2 ≤ _).trans (Nat.mul_le_mul_left _ (hbad.trans hf))
  · rintro ⟨a,b⟩ he ha hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact (hC hx hy (fun h => hloop _ he (congrArg Subtype.val h))).2.1 he
