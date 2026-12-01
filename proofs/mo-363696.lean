import OMAStatements.S_mo_363696

open CategoryTheory CategoryTheory.Limits

private def G (α β : Type) : AddCommGrpCat.{0} :=
  AddCommGrpCat.of ((α → ZMod 2) × (β → ZMod 2 × ZMod 3))

private def addEquivToIso {A B : Type} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    AddCommGrpCat.of A ≅ AddCommGrpCat.of B where
  hom := AddCommGrpCat.ofHom e.toAddMonoidHom
  inv := AddCommGrpCat.ofHom e.symm.toAddMonoidHom
  hom_inv_id := by ext x; simp
  inv_hom_id := by ext x; simp

private def P : ObjectProperty AddCommGrpCat.{0} :=
  fun A => ∃ (α β : Type), Nonempty (A ≅ G α β)

private lemma P_closed (n : ℕ) : P.IsClosedUnderLimitsOfShape (Discrete (Fin n)) := by
  refine ⟨fun X ⟨pres, hdiag⟩ => ?_⟩
  let F := pres.diag
  let cone : Cone F :=
    { pt := AddCommGrpCat.of (∀ i : Fin n, F.obj ⟨i⟩)
      π :=
        { app := fun ⟨i⟩ => AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun j => F.obj ⟨j⟩) i)
          naturality := by
            intro ⟨i⟩ ⟨j⟩ f
            obtain rfl : i = j := Discrete.eq_of_hom f
            have hf : f = 𝟙 ({ as := i } : Discrete (Fin n)) := Subsingleton.elim _ _
            subst hf
            simp } }
  have isLim : IsLimit cone :=
    { lift := fun s => AddCommGrpCat.ofHom (AddMonoidHom.pi fun i => (s.π.app ⟨i⟩).hom)
      fac := fun s ⟨i⟩ => by ext x; rfl
      uniq := fun s m hm => by
        ext x i
        exact ConcreteCategory.congr_hom (hm ⟨i⟩) x }
  have hX : X ≅ cone.pt := IsLimit.conePointUniqueUpToIso pres.isLimit isLim
  choose α β hiso using fun i : Fin n => hdiag ⟨i⟩
  let e1 : (∀ i : Fin n, F.obj ⟨i⟩) ≃+ ∀ i : Fin n, (α i → ZMod 2) × (β i → ZMod 2 × ZMod 3) :=
    AddEquiv.piCongrRight fun i =>
      { toFun := fun x => (Classical.choice (hiso i)).hom x
        invFun := fun y => (Classical.choice (hiso i)).inv y
        left_inv := fun x => ConcreteCategory.congr_hom (Classical.choice (hiso i)).hom_inv_id x
        right_inv := fun y => ConcreteCategory.congr_hom (Classical.choice (hiso i)).inv_hom_id y
        map_add' := fun x y => map_add _ x y }
  let e2 : (∀ i : Fin n, (α i → ZMod 2) × (β i → ZMod 2 × ZMod 3)) ≃+
      ((Σ i : Fin n, α i) → ZMod 2) × ((Σ i : Fin n, β i) → ZMod 2 × ZMod 3) :=
    { toFun := fun f => (fun ⟨i, a⟩ => (f i).1 a, fun ⟨i, b⟩ => (f i).2 b)
      invFun := fun p i => (fun a => p.1 ⟨i, a⟩, fun b => p.2 ⟨i, b⟩)
      left_inv := fun f => rfl
      right_inv := fun p => rfl
      map_add' := fun f g => rfl }
  exact ⟨Σ i, α i, Σ i, β i, ⟨hX ≪≫ addEquivToIso (e1.trans e2)⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_363696.main := by
  have : ∀ n : ℕ, P.IsClosedUnderLimitsOfShape (Discrete (Fin n)) := P_closed
  have : HasFiniteProducts P.FullSubcategory := ⟨fun n => inferInstance⟩
  have : HasFiniteBiproducts P.FullSubcategory := HasFiniteBiproducts.of_hasFiniteProducts
  refine ⟨P.FullSubcategory, inferInstance, inferInstance, inferInstance, ?_⟩
  let eX : ZMod 2 × ZMod 3 ≃+ (Empty → ZMod 2) × (Unit → ZMod 2 × ZMod 3) :=
    { toFun := fun x => (Empty.elim, fun _ => x)
      invFun := fun p => p.2 ()
      left_inv := fun _ => rfl
      right_inv := fun ⟨f, g⟩ => Prod.ext (funext fun x => Empty.elim x) rfl
      map_add' := fun _ _ => Prod.ext (funext fun x => Empty.elim x) rfl }
  let eI : ZMod 2 ≃+ (Unit → ZMod 2) × (Empty → ZMod 2 × ZMod 3) :=
    { toFun := fun x => (fun _ => x, Empty.elim)
      invFun := fun p => p.1 ()
      left_inv := fun _ => rfl
      right_inv := fun ⟨f, g⟩ => Prod.ext rfl (funext fun x => Empty.elim x)
      map_add' := fun _ _ => Prod.ext rfl (funext fun x => Empty.elim x) }
  let X : P.FullSubcategory := ⟨AddCommGrpCat.of (ZMod 2 × ZMod 3), ⟨Empty, Unit, ⟨addEquivToIso eX⟩⟩⟩
  let I : P.FullSubcategory := ⟨AddCommGrpCat.of (ZMod 2), ⟨Unit, Empty, ⟨addEquivToIso eI⟩⟩⟩
  let r : X ⟶ I := ObjectProperty.homMk (AddCommGrpCat.ofHom (AddMonoidHom.fst (ZMod 2) (ZMod 3)))
  let i : I ⟶ X := ObjectProperty.homMk (AddCommGrpCat.ofHom (AddMonoidHom.inl (ZMod 2) (ZMod 3)))
  let e : X ⟶ X := r ≫ i
  refine ⟨X, e, ?_, ⟨I, r, i, ?_, rfl⟩, ?_⟩
  · apply ObjectProperty.hom_ext
    ext ⟨x, y⟩ <;> rfl
  · apply ObjectProperty.hom_ext
    ext x
    rfl
  · rintro ⟨K, s, p, hsp, hpe⟩
    rcases K.property with ⟨α, β, ⟨isoK⟩⟩
    have hpe_apply : ∀ v : ZMod 2 × ZMod 3, s.hom (p.hom v) + (v.1, 0) = v := by
      intro v
      have h1 := ConcreteCategory.congr_hom (congrArg (fun f : X ⟶ X => f.hom) hpe) v
      exact h1
    have hps_01 : s.hom (p.hom (0, (1 : ZMod 3))) = (0, 1) := by
      have h1 := hpe_apply (0, 1)
      change s.hom (p.hom (0, 1)) + 0 = (0, 1) at h1
      rwa [add_zero] at h1
    have hp_ne : p.hom (0, (1 : ZMod 3)) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hps_01
      exact one_ne_zero (congrArg Prod.snd hps_01).symm
    let homK : K.obj →+ (α → ZMod 2) × (β → ZMod 2 × ZMod 3) := isoK.hom.hom
    let invK : (α → ZMod 2) × (β → ZMod 2 × ZMod 3) →+ K.obj := isoK.inv.hom
    have h_hom_inv : ∀ z, homK (invK z) = z := fun z =>
      ConcreteCategory.congr_hom isoK.inv_hom_id z
    have h_inv_hom : ∀ a, invK (homK a) = a := fun a =>
      ConcreteCategory.congr_hom isoK.hom_inv_id a
    have hne : Nonempty α ∨ Nonempty β := by
      by_contra h
      rw [not_or] at h
      have : IsEmpty α := not_nonempty_iff.mp h.1
      have : IsEmpty β := not_nonempty_iff.mp h.2
      have : Subsingleton ((α → ZMod 2) × (β → ZMod 2 × ZMod 3)) := inferInstance
      have hsub : Subsingleton K.obj :=
        ⟨fun a b => by
          calc a = invK (homK a) := (h_inv_hom a).symm
            _ = invK (homK b) := congrArg invK (Subsingleton.elim (homK a) (homK b))
            _ = b := h_inv_hom b⟩
      exact hp_ne (Subsingleton.elim _ _)
    obtain ⟨z, hz_ne, hz_add⟩ :
        ∃ z : (α → ZMod 2) × (β → ZMod 2 × ZMod 3), z ≠ 0 ∧ z + z = 0 := by
      classical
      rcases hne with ha | hb
      · obtain ⟨a⟩ := ha
        refine ⟨(Pi.single a 1, 0), ?_, ?_⟩
        · intro h
          have ha' := congrArg (fun q : (α → ZMod 2) × (β → ZMod 2 × ZMod 3) => q.1 a) h
          simp at ha'
        · ext x
          · by_cases hx : x = a <;> simp [hx]; decide
          · simp
          · simp
      · obtain ⟨b⟩ := hb
        refine ⟨(0, Pi.single b (1, 0)), ?_, ?_⟩
        · intro h
          have hb' := congrArg (fun q : (α → ZMod 2) × (β → ZMod 2 × ZMod 3) => (q.2 b).1) h
          simp at hb'
        · ext x
          · simp
          · by_cases hx : x = b <;> simp [hx]; decide
          · by_cases hx : x = b <;> simp [hx]
    let k : K.obj := invK z
    have hk_ne : k ≠ 0 := by
      intro hk0
      apply hz_ne
      calc z = homK (invK z) := (h_hom_inv z).symm
        _ = homK 0 := congrArg homK hk0
        _ = 0 := map_zero _
    have hk_add : k + k = 0 := by
      change invK z + invK z = 0
      rw [← map_add, hz_add, map_zero]
    have hsk_ne : s.hom k ≠ 0 := by
      intro h0
      apply hk_ne
      calc k = p.hom (s.hom k) :=
          (ConcreteCategory.congr_hom (congrArg (fun f : K ⟶ K => f.hom) hsp) k).symm
        _ = p.hom 0 := congrArg p.hom h0
        _ = 0 := map_zero _
    have hsk_add : s.hom k + s.hom k = 0 := by
      rw [← map_add, hk_add, map_zero]
    have hsk_1 : (s.hom k).1 = 0 := by
      have h1 := hpe_apply (s.hom k)
      have hps : p.hom (s.hom k) = k :=
        ConcreteCategory.congr_hom (congrArg (fun f : K ⟶ K => f.hom) hsp) k
      rw [hps] at h1
      have hfst : (s.hom k).1 + (s.hom k).1 = (s.hom k).1 := congrArg Prod.fst h1
      exact add_eq_right.mp hfst
    have hsk_2 : (s.hom k).2 = 0 := by
      have h2 : (s.hom k).2 + (s.hom k).2 = 0 := congrArg Prod.snd hsk_add
      revert h2
      generalize (s.hom k).2 = y
      decide +revert
    apply hsk_ne
    exact Prod.ext hsk_1 hsk_2
