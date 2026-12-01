import OMAStatements.S_mo_417227

/-!
Disproof for MathOverflow 417227. The counterexample lives in the homotopy category of
K-injective complexes of abelian groups (the right orthogonal of the acyclic complexes in
`HomotopyCategory AddCommGrpCat (ComplexShape.up ℤ)`, a model of the derived category of
abelian groups). `X` is `ℚ/ℤ` in degree `0`: it is a cogenerator because `ℚ/ℤ` is an injective
cogenerator of abelian groups. The morphism `f : C ⟶ C⟦1⟧`, where `C` is a cone of
`2 : X ⟶ X` (a model of `ℤ/2`), is the nonzero class of `Ext¹(ℤ/2, ℤ/2)`; it is killed by
every map to a shift of `X`.
-/

namespace OMA.P_mo_417227
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe u

/-- Abstract part: in a pretriangulated category, let `X` be an object with no nonzero map
`X ⟶ X⟦i⟧` for `i ≠ 0`, whose endomorphism group has no 2-torsion and in which `𝟙 X` is not
divisible by 2. Complete `2 • 𝟙 X` to a distinguished triangle `X ⟶ X ⟶ C ⟶ X⟦1⟧` with maps
`a : X ⟶ C` and `b : C ⟶ X⟦1⟧`. Then `f = b ≫ a⟦1⟧' : C ⟶ C⟦1⟧` is nonzero, although
`f ≫ g = 0` for every `g : C⟦1⟧ ⟶ X⟦i⟧`. -/
theorem abstract_part {T : Type (u + 1)} [Category.{u} T] [Preadditive T] [HasZeroObject T]
    [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    (X : T)
    (E1 : ∀ (i : ℤ), i ≠ 0 → ∀ g : X ⟶ X⟦i⟧, g = 0)
    (E2 : ∀ g : X ⟶ X, (2 : ℤ) • g = 0 → g = 0)
    (E3 : ∀ h : X ⟶ X, 𝟙 X ≠ (2 : ℤ) • h) :
    ∃ (M N : T) (f : M ⟶ N), (∀ (i : ℤ) (g : N ⟶ X⟦i⟧), f ≫ g = 0) ∧ f ≠ 0 := by
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle ((2 : ℤ) • 𝟙 X)
  have h12 : ((2 : ℤ) • 𝟙 X) ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ hT
  refine ⟨C, C⟦(1 : ℤ)⟧, b ≫ a⟦(1 : ℤ)⟧', ?_, ?_⟩
  · intro i g
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i - 1, by omega⟩
    let e : X⟦j + 1⟧ ≅ (X⟦j⟧)⟦(1 : ℤ)⟧ := (shiftFunctorAdd' T j 1 (j + 1) rfl).app X
    obtain ⟨g', hg'⟩ := (shiftFunctor T (1 : ℤ)).map_surjective (g ≫ e.hom)
    have key : a ≫ g' = 0 := by
      by_cases hj : j = 0
      · subst hj
        have h2 : (2 : ℤ) • (a ≫ g' ≫ (shiftFunctorZero T ℤ).hom.app X) = 0 := by
          have := congrArg (· ≫ g' ≫ (shiftFunctorZero T ℤ).hom.app X) h12
          simpa using this
        have h3 := E2 _ h2
        rw [← Category.assoc] at h3
        exact (cancel_mono ((shiftFunctorZero T ℤ).hom.app X)).1 (by simpa using h3)
      · exact E1 j hj _
    have : (a⟦(1 : ℤ)⟧' ≫ g) ≫ e.hom = 0 := by
      rw [Category.assoc, ← hg', ← Functor.map_comp, key, Functor.map_zero]
    have h4 : a⟦(1 : ℤ)⟧' ≫ g = 0 := (cancel_mono e.hom).1 (by simpa using this)
    rw [Category.assoc, h4, comp_zero]
  · intro h0
    have hT2 := rot_of_distTriang _ (rot_of_distTriang _ hT)
    obtain ⟨c, hc⟩ := Triangle.yoneda_exact₂ _ hT2 (a⟦(1 : ℤ)⟧') h0
    obtain ⟨(c' : X ⟶ C), rfl⟩ := (shiftFunctor T (1 : ℤ)).map_surjective c
    have hc' : a = (-((2 : ℤ) • 𝟙 X)) ≫ c' := by
      apply (shiftFunctor T (1 : ℤ)).map_injective
      have hc2 : (shiftFunctor T (1 : ℤ)).map a = (-((shiftFunctor T (1 : ℤ)).map ((2 : ℤ) • 𝟙 X))) ≫
          (shiftFunctor T (1 : ℤ)).map c' := hc
      rw [Functor.map_comp, Functor.map_neg]
      exact hc2
    obtain ⟨(e : X ⟶ X), he⟩ := Triangle.coyoneda_exact₃ _ hT c' (E1 1 (by decide) _)
    have t1 : a = (-((2 : ℤ) • 𝟙 X)) ≫ e ≫ a := by
      calc a = (-((2 : ℤ) • 𝟙 X)) ≫ c' := hc'
        _ = (-((2 : ℤ) • 𝟙 X)) ≫ e ≫ a := by rw [he]; rfl
    have t2 : a = -((2 : ℤ) • (e ≫ a)) := by simpa using t1
    have h5 : (𝟙 X + (2 : ℤ) • e) ≫ a = 0 := by
      rw [Preadditive.add_comp, Category.id_comp, Preadditive.zsmul_comp]
      nth_rewrite 1 [t2]
      exact neg_add_cancel _
    obtain ⟨(h : X ⟶ X), hh⟩ := Triangle.coyoneda_exact₂ _ hT _ h5
    refine E3 (h - e) ?_
    have hh' : 𝟙 X + (2 : ℤ) • e = h ≫ ((2 : ℤ) • 𝟙 X) := hh
    have : h ≫ ((2 : ℤ) • 𝟙 X) = (2 : ℤ) • h := by simp
    rw [this] at hh'
    rw [smul_sub, ← hh']
    abel

abbrev A := AddCommGrpCat.{u}
abbrev K := HomotopyCategory A.{u} (ComplexShape.up ℤ)
abbrev P : ObjectProperty K.{u} := (HomotopyCategory.subcategoryAcyclic A.{u}).rightOrthogonal
abbrev T := (P.{u}).FullSubcategory
abbrev Qf : CochainComplex A.{u} ℤ ⥤ K.{u} := HomotopyCategory.quotient _ _

abbrev G := ULift.{u} (AddCircle (1 : ℚ))
noncomputable abbrev Q : A.{u} := AddCommGrpCat.of G.{u}
instance : Injective Q.{u} := by unfold Q; infer_instance

theorem Q_two (h : Q.{u} ⟶ Q) (hh : (2 : ℤ) • h = 0) : h = 0 := by
  have key : ∀ x : G.{u}, h.hom x = 0 := by
    intro x
    have hx : x = (2 : ℤ) • (ULift.up (DivisibleBy.div x.down (2 : ℤ)) : G.{u}) :=
      ULift.ext _ _ (DivisibleBy.div_cancel x.down (by decide)).symm
    rw [hx, map_zsmul]
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hh)
      (ULift.up (DivisibleBy.div x.down (2 : ℤ)))
  ext x
  exact congrArg ULift.down (key x)

theorem half_ne : (((1 / 2 : ℚ) : AddCircle (1 : ℚ))) ≠ 0 := by
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by
    push_cast
    simp at hn
    linarith
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

theorem half_two : (2 : ℤ) • (((1 / 2 : ℚ) : AddCircle (1 : ℚ))) = 0 := by
  have : (2 : ℤ) • (((1 / 2 : ℚ) : AddCircle (1 : ℚ))) = (((1 : ℚ)) : AddCircle (1 : ℚ)) := by
    rw [← AddCircle.coe_zsmul]
    norm_num
  rw [this]
  exact AddCircle.coe_period 1

theorem Q_id (h : Q.{u} ⟶ Q) : 𝟙 Q ≠ (2 : ℤ) • h := by
  intro e
  have h2 : (2 : ℤ) • (ULift.up ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) : G.{u}) = 0 :=
    ULift.ext _ _ half_two
  have h1 : (ULift.up ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) : G.{u})
      = (2 : ℤ) • h.hom (ULift.up ((1 / 2 : ℚ) : AddCircle (1 : ℚ))) :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) _
  rw [← map_zsmul, h2, map_zero] at h1
  exact half_ne (congrArg ULift.down h1)

theorem exists_char (H : A.{u}) (hH : ¬ IsZero H) : ∃ χ : H ⟶ Q, χ ≠ 0 := by
  by_contra hall
  apply hH
  have hz : ∀ a : H, a = 0 := by
    intro a
    by_contra ha
    obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ha
    apply hall
    refine ⟨AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
        (c : H →+ AddCircle (1 : ℚ))), fun h0 => hc ?_⟩
    exact congrArg ULift.down (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom h0) a)
  have : Subsingleton H := ⟨fun a b => by rw [hz a, hz b]⟩
  exact AddCommGrpCat.isZero_of_subsingleton H

noncomputable abbrev S (n : ℤ) : A.{u} ⥤ CochainComplex A.{u} ℤ :=
  HomologicalComplex.single A.{u} (ComplexShape.up ℤ) n

noncomputable abbrev Xc : CochainComplex A.{u} ℤ := (S 0).obj Q

theorem Xc_zero (n : ℤ) (hn : n ≠ 0) : IsZero (Xc.{u}.X n) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Q n hn

theorem Xc_inj (n : ℤ) : Injective (Xc.{u}.X n) := by
  by_cases hn : n = 0
  · subst hn
    exact Injective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Q).symm
      inferInstance
  · exact (Xc_zero n hn).injective
instance : CochainComplex.IsStrictlyGE Xc.{u} 0 := by unfold Xc; infer_instance
instance : Xc.{u}.IsKInjective := by
  have := Xc_inj.{u}
  exact CochainComplex.isKInjective_of_injective _ 0
noncomputable abbrev X : T.{u} :=
  ⟨Qf.obj Xc, CochainComplex.IsKInjective.rightOrthogonal _⟩

theorem cyc_zero {Yc L : CochainComplex A.{u} ℤ} (hL : ∀ p q, L.d p q = 0) (φ : Yc ⟶ L)
    (h : Qf.map φ = 0) (n : ℤ) : Yc.iCycles n ≫ φ.f n = 0 := by
  have ht : Homotopy φ 0 := HomotopyCategory.homotopyOfEq _ _ (by simpa using h)
  rw [ht.comm n, dNext_eq _ (rfl : (ComplexShape.up ℤ).Rel n (n + 1)),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp), hL]
  simp

theorem inj0 (h : Q.{u} ⟶ Q) (hh : Qf.map ((S 0).map h) = 0) :
    h = 0 := by
  have ht : Homotopy ((S 0).map h) 0 :=
    HomotopyCategory.homotopyOfEq _ _ (by simpa using hh)
  have h0 : ((S 0).map h).f 0 = 0 := by
    rw [ht.comm 0, dNext_eq _ (rfl : (ComplexShape.up ℤ).Rel 0 (0 + 1)),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (0 - 1) 0 by simp)]
    simp
  apply (S 0).map_injective
  rw [Functor.map_zero]
  exact HomologicalComplex.from_single_hom_ext h0

noncomputable def ε (i : ℤ) : P.ι.obj (X.{u}⟦i⟧) ≅ Qf.obj (Xc⟦i⟧) :=
  (P.ι.commShiftIso i).app X ≪≫ ((Qf.commShiftIso i).app Xc).symm

theorem B1 (Yc : CochainComplex A.{u} ℤ) (hP : P (Qf.obj Yc)) (i : ℤ)
    (g : (⟨Qf.obj Yc, hP⟩ : T) ⟶ X⟦i⟧) :
    ∃ φ : Yc ⟶ Xc⟦i⟧, P.ι.map g ≫ (ε i).hom = Qf.map φ := by
  obtain ⟨φ, hφ⟩ := Qf.map_surjective (P.ι.map g ≫ (ε i).hom)
  exact ⟨φ, hφ.symm⟩

theorem B2 (Yc : CochainComplex A.{u} ℤ) (hP : P (Qf.obj Yc)) (i : ℤ)
    (φ : Yc ⟶ Xc⟦i⟧) :
    ∃ g : (⟨Qf.obj Yc, hP⟩ : T) ⟶ X⟦i⟧, P.ι.map g ≫ (ε i).hom = Qf.map φ := by
  obtain ⟨g, hg⟩ := P.ι.map_surjective (X := (⟨Qf.obj Yc, hP⟩ : T)) (Y := X⟦i⟧)
    (Qf.map φ ≫ (ε i).inv)
  exact ⟨g, by rw [hg]; simp⟩

theorem X_E1 (i : ℤ) (hi : i ≠ 0) (g : X.{u} ⟶ X⟦i⟧) : g = 0 := by
  obtain ⟨φ, hφ⟩ := B1 Xc _ i g
  have h0 : φ = 0 := by
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    by_cases hn : n = 0
    · apply IsZero.eq_of_tgt
      subst hn
      exact Xc_zero (0 + i) (by omega)
    · exact (Xc_zero n hn).eq_of_src _ _
  rw [h0, Functor.map_zero] at hφ
  apply P.ι.map_injective
  rw [Functor.map_zero]
  exact (cancel_mono (ε i).hom).1 (by rw [hφ, zero_comp])

theorem liftEnd (g : X.{u} ⟶ X) :
    ∃ h : Q ⟶ Q, P.ι.map g = Qf.map ((S 0).map h) := by
  obtain ⟨φ, hφ⟩ := Qf.map_surjective (X := Xc) (Y := Xc) (P.ι.map g)
  obtain ⟨h, rfl⟩ := (S 0).map_surjective φ
  exact ⟨h, hφ.symm⟩

theorem X_E2 (g : X.{u} ⟶ X) (hg : (2 : ℤ) • g = 0) : g = 0 := by
  obtain ⟨h, hh⟩ := liftEnd g
  have h1 : Qf.map ((S 0).map ((2 : ℤ) • h)) = 0 := by
    calc Qf.map ((S 0).map ((2 : ℤ) • h)) = (2 : ℤ) • Qf.map ((S 0).map h) := by
          rw [Functor.map_zsmul, Functor.map_zsmul]
      _ = (2 : ℤ) • P.ι.map g := by rw [hh]
      _ = P.ι.map ((2 : ℤ) • g) := (P.ι.map_zsmul).symm
      _ = 0 := by rw [hg, Functor.map_zero]
  have h2 := Q_two h (inj0 _ h1)
  apply P.ι.map_injective
  rw [hh, h2, Functor.map_zero, Functor.map_zero, Functor.map_zero]

theorem X_E3 (k : X.{u} ⟶ X) : 𝟙 X ≠ (2 : ℤ) • k := by
  intro e
  obtain ⟨h, hh⟩ := liftEnd k
  have h1 : Qf.map ((S 0).map (𝟙 Q - (2 : ℤ) • h)) = 0 := by
    calc Qf.map ((S 0).map (𝟙 Q - (2 : ℤ) • h))
        = 𝟙 _ - (2 : ℤ) • Qf.map ((S 0).map h) := by
          rw [Functor.map_sub, Functor.map_sub, Functor.map_zsmul, Functor.map_zsmul,
            CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      _ = P.ι.map (𝟙 X) - (2 : ℤ) • P.ι.map k := by rw [hh, CategoryTheory.Functor.map_id]; rfl
      _ = P.ι.map (𝟙 X - (2 : ℤ) • k) := by rw [Functor.map_sub, Functor.map_zsmul]
      _ = 0 := by rw [← e, sub_self, Functor.map_zero]
  exact Q_id h (sub_eq_zero.1 (inj0 _ h1))

theorem X_cogen : OMA.S_mo_417227.IsCogenerator X.{u} := by
  intro Y H
  obtain ⟨Yo, hP⟩ := Y
  obtain ⟨Yc, rfl⟩ := HomotopyCategory.quotient_obj_surjective Yo
  have hac : Yc.Acyclic := by
    intro n
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    by_contra hne
    obtain ⟨χ, hχ⟩ := exists_char _ hne
    apply hχ
    let φn : Yc.X n ⟶ Q := Injective.factorThru (Yc.homologyπ n ≫ χ) (Yc.iCycles n)
    have hφn : Yc.iCycles n ≫ φn = Yc.homologyπ n ≫ χ := Injective.comp_factorThru _ _
    let φ' : Yc ⟶ (S n).obj Q :=
      HomologicalComplex.mkHomToSingle φn (fun i _ => by
        rw [← Yc.toCycles_i i n, Category.assoc, hφn, Yc.toCycles_comp_homologyπ_assoc,
          zero_comp])
    let e : Xc.{u}⟦-n⟧ ≅ (S n).obj Q :=
      ((CochainComplex.singleFunctors A.{u}).shiftIso (-n) n 0 (by omega)).app Q
    obtain ⟨g, hg⟩ := B2 Yc hP (-n) (φ' ≫ e.inv)
    rw [H (-n) g, Functor.map_zero, zero_comp] at hg
    have h1 : Qf.map φ' = 0 := by
      have : Qf.map φ' = Qf.map (φ' ≫ e.inv) ≫ Qf.map e.hom := by
        rw [← Functor.map_comp, Category.assoc, e.inv_hom_id, Category.comp_id]
      rw [this, ← hg, zero_comp]
    have h2 := cyc_zero (fun _ _ => rfl) φ' h1 n
    have h3 : Yc.iCycles n ≫ φn = 0 := by
      have h4 : φ'.f n = φn ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n Q).inv :=
        HomologicalComplex.mkHomToSingle_f _ _
      rw [h4] at h2
      exact (cancel_mono (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n Q).inv).1
        (by rw [Category.assoc, h2, zero_comp])
    rw [hφn] at h3
    exact (cancel_epi (Yc.homologyπ n)).1 (by rw [h3, comp_zero])
  have h0 : 𝟙 (Qf.obj Yc) = 0 :=
    hP _ ((HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic Yc).2 hac)
  rw [IsZero.iff_id_eq_zero]
  apply P.ι.map_injective
  simpa using h0
end OMA.P_mo_417227

open OMA.P_mo_417227 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417227.main) := by
  intro h
  obtain ⟨M, N, f, hf, hne⟩ := abstract_part X X_E1 X_E2 X_E3
  exact hne (h T X X_cogen M N f hf)
