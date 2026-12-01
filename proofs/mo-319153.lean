import OMAStatements.S_mo_319153

/-!
Disproof of `mo-319153`: `TopCat.toSSet` does not preserve all reflexive coequalizers.

Let `B = [0, 1] ⊕ [1, 2]` and `A = B ⊕ Unit`, with `f, g : A ⟶ B` equal to the identity on `B` and
sending the extra point to `inl 1` and `inr 1` respectively. Then `(f, g)` is a reflexive pair via
`inl : B ⟶ A`, and its coequalizer in `TopCat` is `q : B ⟶ [0, 2]` gluing the two half-intervals
at `1`. However, the 1-simplex `Δ¹ → [0, 2]` given by `t ↦ 2 * t₁` does not factor through `q`,
because `Δ¹` is connected while `B` is the disjoint union of two open halves whose images under `q`
miss `2` and `0` respectively. Hence `TopCat.toSSet.map q` is not surjective on 1-simplices, so
`TopCat.toSSet` does not preserve this reflexive coequalizer.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_319153

noncomputable section

private abbrev I₁ : Type := Set.Icc (0 : ℝ) 1
private abbrev I₂ : Type := Set.Icc (1 : ℝ) 2
private abbrev QType : Type := Set.Icc (0 : ℝ) 2
private abbrev BType : Type := I₁ ⊕ I₂
private abbrev AType : Type := BType ⊕ Unit

private def B : TopCat.{0} := TopCat.of BType
private def A : TopCat.{0} := TopCat.of AType
private def Q : TopCat.{0} := TopCat.of QType

private def mid₁ : I₁ := ⟨1, by norm_num⟩
private def mid₂ : I₂ := ⟨1, by norm_num⟩

private def f : A ⟶ B :=
  TopCat.ofHom ⟨Sum.elim id (fun _ => Sum.inl mid₁), by fun_prop⟩

private def g : A ⟶ B :=
  TopCat.ofHom ⟨Sum.elim id (fun _ => Sum.inr mid₂), by fun_prop⟩

private def s : B ⟶ A :=
  TopCat.ofHom ⟨Sum.inl, continuous_inl⟩

private lemma isReflexive : IsReflexivePair f g :=
  ⟨⟨s, by ext x; rfl, by ext x; rfl⟩⟩

private def qFn : BType → QType :=
  Sum.elim (fun x => ⟨x.1, x.2.1, x.2.2.trans (by norm_num)⟩)
    (fun y => ⟨y.1, (by norm_num : (0 : ℝ) ≤ 1).trans y.2.1, y.2.2⟩)

private def q : B ⟶ Q :=
  TopCat.ofHom ⟨qFn, by
    unfold qFn
    refine continuous_sum_dom.mpr ⟨?_, ?_⟩ <;> fun_prop⟩

private lemma fg_q : f ≫ q = g ≫ q := by
  ext x
  cases x with
  | inl b => rfl
  | inr u =>
    apply Subtype.ext
    rfl

private def cofork : Cofork f g := Cofork.ofπ q fg_q

private lemma c_mid (c : Cofork f g) : c.π (Sum.inl mid₁) = c.π (Sum.inr mid₂) :=
  ConcreteCategory.congr_hom c.condition (Sum.inr ())

private def descHom (c : Cofork f g) : Q ⟶ c.pt :=
  let h := c.π
  let f₁ : QType → c.pt := fun x =>
    h (Sum.inl ⟨min x.1 1, le_min x.2.1 (by norm_num), min_le_right _ _⟩)
  let f₂ : QType → c.pt := fun x =>
    h (Sum.inr ⟨max x.1 1, le_max_right _ _, max_le x.2.2 (by norm_num)⟩)
  have hf₁ : Continuous f₁ := by
    refine h.hom.continuous.comp (continuous_inl.comp ?_)
    fun_prop
  have hf₂ : Continuous f₂ := by
    refine h.hom.continuous.comp (continuous_inr.comp ?_)
    fun_prop
  TopCat.ofHom
    ⟨fun x => if x.1 ≤ 1 then f₁ x else f₂ x,
      Continuous.if_le hf₁ hf₂ continuous_subtype_val continuous_const fun x hx => by
        have h1 : (⟨min x.1 1, le_min x.2.1 (by norm_num), min_le_right _ _⟩ : I₁) = mid₁ := by
          ext; simp [mid₁, hx]
        have h2 : (⟨max x.1 1, le_max_right _ _, max_le x.2.2 (by norm_num)⟩ : I₂) = mid₂ := by
          ext; simp [mid₂, hx]
        simp only [f₁, f₂, h1, h2, h, c_mid c]⟩

private def isColimitCofork : IsColimit cofork :=
  Cofork.IsColimit.mk cofork descHom
    (fun c => by
      ext x
      cases x with
      | inl a =>
        have ha : a.1 ≤ 1 := a.2.2
        have hmin : (⟨min a.1 1, le_min a.2.1 (by norm_num), min_le_right _ _⟩ : I₁) = a := by
          ext; exact min_eq_left ha
        change (if a.1 ≤ 1 then
            c.π (Sum.inl ⟨min a.1 1, le_min a.2.1 (by norm_num), min_le_right _ _⟩)
          else _) = c.π (Sum.inl a)
        rw [if_pos ha, hmin]
      | inr b =>
        by_cases hb : b.1 ≤ 1
        · have hb1 : b.1 = 1 := le_antisymm hb b.2.1
          have hmin : (⟨min b.1 1, le_min ((by norm_num : (0 : ℝ) ≤ 1).trans b.2.1) (by norm_num),
              min_le_right _ _⟩ : I₁) = mid₁ := by
            ext; simp [mid₁, hb1]
          have hbm : b = mid₂ := by ext; exact hb1
          change (if b.1 ≤ 1 then
              c.π (Sum.inl ⟨min b.1 1, le_min ((by norm_num : (0 : ℝ) ≤ 1).trans b.2.1) (by norm_num),
                min_le_right _ _⟩)
            else _) = c.π (Sum.inr b)
          rw [if_pos hb, hmin, c_mid c, ← hbm]
        · have hmax : (⟨max b.1 1, le_max_right _ _, max_le b.2.2 (by norm_num)⟩ : I₂) = b := by
            ext; exact max_eq_left b.2.1
          change (if b.1 ≤ 1 then _ else
              c.π (Sum.inr ⟨max b.1 1, le_max_right _ _, max_le b.2.2 (by norm_num)⟩)) =
            c.π (Sum.inr b)
          rw [if_neg hb, hmax])
    (fun c m hm => by
      ext x
      by_cases hx : x.1 ≤ 1
      · let a : I₁ := ⟨x.1, x.2.1, hx⟩
        have hq : q (Sum.inl a) = x := Subtype.ext rfl
        have hm' : m (q (Sum.inl a)) = c.π (Sum.inl a) :=
          ConcreteCategory.congr_hom hm (Sum.inl a)
        have hmin : (⟨min x.1 1, le_min x.2.1 (by norm_num), min_le_right _ _⟩ : I₁) = a := by
          ext; exact min_eq_left hx
        change m x = if x.1 ≤ 1 then
            c.π (Sum.inl ⟨min x.1 1, le_min x.2.1 (by norm_num), min_le_right _ _⟩)
          else _
        rw [if_pos hx, hmin, ← hq]
        exact hm'
      · have hx1 : 1 ≤ x.1 := le_of_not_ge hx
        let b : I₂ := ⟨x.1, hx1, x.2.2⟩
        have hq : q (Sum.inr b) = x := Subtype.ext rfl
        have hm' : m (q (Sum.inr b)) = c.π (Sum.inr b) :=
          ConcreteCategory.congr_hom hm (Sum.inr b)
        have hmax : (⟨max x.1 1, le_max_right _ _, max_le x.2.2 (by norm_num)⟩ : I₂) = b := by
          ext; exact max_eq_left hx1
        change m x = if x.1 ≤ 1 then _ else
            c.π (Sum.inr ⟨max x.1 1, le_max_right _ _, max_le x.2.2 (by norm_num)⟩)
        rw [if_neg hx, hmax, ← hq]
        exact hm')

private def Δ1 : TopCat.{0} := SimplexCategory.toTop.{0}.obj (SimplexCategory.mk 1)

private def sigmaHom : Δ1 ⟶ Q :=
  TopCat.ofHom
    ⟨fun t =>
        ⟨2 * t.down.1 1,
          by
            have h0 : 0 ≤ t.down.1 1 := t.down.2.1 1
            linarith,
          by
            have h0 : 0 ≤ t.down.1 0 := t.down.2.1 0
            have hsum : t.down.1 0 + t.down.1 1 = 1 := by
              simpa [Fin.sum_univ_two] using t.down.2.2
            linarith⟩,
      by
        refine Continuous.subtype_mk ?_ _
        refine continuous_const.mul ((continuous_apply 1).comp ?_)
        exact continuous_subtype_val.comp continuous_uliftDown⟩

private def v₀ : Δ1 :=
  ULift.up ⟨![1, 0], by
    refine ⟨fun i => by fin_cases i <;> norm_num, ?_⟩
    simp [Fin.sum_univ_two]⟩

private def v₁ : Δ1 :=
  ULift.up ⟨![0, 1], by
    refine ⟨fun i => by fin_cases i <;> norm_num, ?_⟩
    simp [Fin.sum_univ_two]⟩

private lemma sigma_not_in_range :
    ∀ τ : (TopCat.toSSet.{0}.obj B).obj (Opposite.op (SimplexCategory.mk 1)),
      ((TopCat.toSSet.{0}.map q).app (Opposite.op (SimplexCategory.mk 1))) τ ≠
        ULift.up sigmaHom := by
  intro τ hτ
  let τ' : Δ1 ⟶ B := τ.down
  have hcomp : τ' ≫ q = sigmaHom := congrArg ULift.down hτ
  have hv₀ : q (τ' v₀) = sigmaHom v₀ := ConcreteCategory.congr_hom hcomp v₀
  have hv₁ : q (τ' v₁) = sigmaHom v₁ := ConcreteCategory.congr_hom hcomp v₁
  have h0val : (q (τ' v₀)).1 = 0 := by
    have h := congrArg Subtype.val hv₀
    change (q (τ' v₀)).1 = 2 * (![1, 0] : Fin 2 → ℝ) 1 at h
    norm_num at h
    exact h
  have h1val : (q (τ' v₁)).1 = 2 := by
    have h := congrArg Subtype.val hv₁
    change (q (τ' v₁)).1 = 2 * (![0, 1] : Fin 2 → ℝ) 1 at h
    norm_num at h
    exact h
  have h_in_l : τ' v₀ ∈ Set.range (Sum.inl : I₁ → BType) := by
    cases h : τ' v₀ with
    | inl a => exact ⟨a, rfl⟩
    | inr b =>
      rw [h] at h0val
      change b.1 = 0 at h0val
      linarith [b.2.1]
  have h_in_r : τ' v₁ ∈ Set.range (Sum.inr : I₂ → BType) := by
    cases h : τ' v₁ with
    | inl a =>
      rw [h] at h1val
      change a.1 = 2 at h1val
      linarith [a.2.2]
    | inr b => exact ⟨b, rfl⟩
  let gτ : ↑(stdSimplex ℝ (Fin 2)) → BType := fun x => τ' (ULift.up x)
  have hgτ : Continuous gτ := τ'.hom.continuous.comp continuous_uliftUp
  have hpre : _root_.IsPreconnected (Set.univ : Set ↑(stdSimplex ℝ (Fin 2))) :=
    (isPreconnected_iff_preconnectedSpace.mp
      (convex_stdSimplex ℝ (Fin 2)).isPreconnected).isPreconnected_univ
  have hsub : (Set.univ : Set ↑(stdSimplex ℝ (Fin 2))) ⊆ gτ ⁻¹' Set.range Sum.inl := by
    refine hpre.subset_left_of_subset_union
      (isOpen_range_inl.preimage hgτ)
      (isOpen_range_inr.preimage hgτ) ?_ ?_ ?_
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      rcases hx1 with ⟨a, ha⟩
      rcases hx2 with ⟨b, hb⟩
      exact Sum.inl_ne_inr (ha.trans hb.symm)
    · intro x _
      cases h : gτ x with
      | inl a => exact Or.inl ⟨a, h.symm⟩
      | inr b => exact Or.inr ⟨b, h.symm⟩
    · exact ⟨v₀.down, trivial, h_in_l⟩
  have h1l : gτ v₁.down ∈ Set.range (Sum.inl : I₁ → BType) := hsub (Set.mem_univ v₁.down)
  rcases h1l with ⟨a, ha⟩
  rcases h_in_r with ⟨b, hb⟩
  exact Sum.inl_ne_inr (ha.trans hb.symm)

end

end OMA.P_mo_319153

open Classical OMA.P_mo_319153 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319153.main) := by
  intro hmain
  have : PreservesColimit (parallelPair f g) TopCat.toSSet.{0} := hmain A B f g isReflexive
  have hc1 : IsColimit (TopCat.toSSet.{0}.mapCocone cofork) :=
    isColimitOfPreserves TopCat.toSSet.{0} isColimitCofork
  let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (Opposite.op (SimplexCategory.mk 1))
  let c2 := ev.mapCocone (TopCat.toSSet.{0}.mapCocone cofork)
  have hc2 : IsColimit c2 := isColimitOfPreserves ev hc1
  let σ : c2.pt := ULift.up sigmaHom
  let u : c2.pt ⟶ Bool := TypeCat.ofHom (fun _ => true)
  let v : c2.pt ⟶ Bool := TypeCat.ofHom (fun x => decide (x ≠ σ))
  have huv : u = v := by
    apply hc2.hom_ext
    intro j
    have hq_eq : c2.ι.app WalkingParallelPair.one ≫ u = c2.ι.app WalkingParallelPair.one ≫ v := by
      ext τ
      change true = decide (_ ≠ σ)
      exact (decide_eq_true (sigma_not_in_range τ)).symm
    cases j with
    | one => exact hq_eq
    | zero =>
      have hw := c2.w WalkingParallelPairHom.left
      rw [← hw, Category.assoc, Category.assoc, hq_eq]
  have hσ := ConcreteCategory.congr_hom huv σ
  change true = decide (σ ≠ σ) at hσ
  simp at hσ
