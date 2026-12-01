import OMAStatements.S_mo_312051

/-!
# Proof of mo-312051: A category with a virtual strong generator and no real generator

Let `P` be the two-object parallel-arrow category (`false ⇉ true` with two distinct morphisms
`false, true : false ⟶ true` and identities), and let `K := Type × Bool` be the `Type`-indexed
disjoint union `∐_{i : Type} P`.

1. Define `U : K ⥤ Type` by `U (i, false) = PUnit` and `U (i, true) = Bool`, sending the two
   parallel arrows to `fun _ => false` and `fun _ => true`. Then `U` is faithful and
   conservative (`U.ReflectsIsomorphisms`), and on each connected component `{i} × P` it is
   naturally isomorphic to `Hom_K((i, false), -)`.
2. For any small connected category `J`, any diagram `D : J ⥤ K` and any limit cone `c` for `D`
   must take values in a single connected component `{i₀} × P`, on which `U` coincides with the
   representable functor `Hom_K((i₀, false), -)` and therefore preserves the limit `c`.
3. Any small object property `S : ObjectProperty K` cannot contain `(i, false)` for all
   `i : Type` (contradicting `not_small_type`). Choosing `i₀` with `¬ S ⟨i₀, false⟩`, no object
   in `S` has a morphism into `⟨i₀, false⟩`, so the two parallel morphisms
   `⟨i₀, false⟩ ⟶ ⟨i₀, true⟩` vacuously agree on all morphisms from `S`, contradicting
   `S.IsSeparating`.
-/

namespace MO312051

open CategoryTheory

private def PHom : Bool → Bool → Type
  | false, false => PUnit
  | true, true => PUnit
  | false, true => Bool
  | true, false => Empty

private def pId : (a : Bool) → PHom a a
  | false => PUnit.unit
  | true => PUnit.unit

private def pComp : {a b c : Bool} → PHom a b → PHom b c → PHom a c
  | false, false, false, _, _ => PUnit.unit
  | false, false, true, _, g => g
  | false, true, true, f, _ => f
  | true, true, true, _, _ => PUnit.unit
  | false, true, false, _, g => Empty.elim g
  | true, false, _, f, _ => Empty.elim f
  | true, true, false, _, g => Empty.elim g

private lemma pId_comp : ∀ {a b : Bool} (f : PHom a b), pComp (pId a) f = f
  | false, false, _ => rfl
  | false, true, _ => rfl
  | true, true, _ => rfl
  | true, false, f => Empty.elim f

private lemma pComp_id : ∀ {a b : Bool} (f : PHom a b), pComp f (pId b) = f
  | false, false, _ => rfl
  | false, true, _ => rfl
  | true, true, _ => rfl
  | true, false, f => Empty.elim f

private lemma pAssoc : ∀ {a b c d : Bool} (f : PHom a b) (g : PHom b c) (h : PHom c d),
    pComp (pComp f g) h = pComp f (pComp g h)
  | false, false, false, false, _, _, _ => rfl
  | false, false, false, true, _, _, _ => rfl
  | false, false, true, true, _, _, _ => rfl
  | false, true, true, true, _, _, _ => rfl
  | true, true, true, true, _, _, _ => rfl
  | false, false, true, false, _, _, h => Empty.elim h
  | false, true, false, _, _, g, _ => Empty.elim g
  | false, true, true, false, _, _, h => Empty.elim h
  | true, false, _, _, f, _, _ => Empty.elim f
  | true, true, false, _, _, g, _ => Empty.elim g
  | true, true, true, false, _, _, h => Empty.elim h

private structure K : Type 1 where
  idx : Type
  obj : Bool

private def KHom (x y : K) : Type :=
  PLift (x.idx = y.idx) × PHom x.obj y.obj

private instance : Category.{0} K where
  Hom := KHom
  id x := ⟨⟨rfl⟩, pId x.obj⟩
  comp f g := ⟨⟨f.1.down.trans g.1.down⟩, pComp f.2 g.2⟩
  id_comp f := Prod.ext rfl (pId_comp f.2)
  comp_id f := Prod.ext rfl (pComp_id f.2)
  assoc f g h := Prod.ext rfl (pAssoc f.2 g.2 h.2)

private def uObj : Bool → Type
  | false => PUnit
  | true => Bool

private def uMap : {a b : Bool} → PHom a b → uObj a → uObj b
  | false, false, _, _ => PUnit.unit
  | true, true, _, x => x
  | false, true, f, _ => f
  | true, false, f, _ => Empty.elim f

private lemma uMap_id : ∀ (a : Bool), uMap (pId a) = id
  | false => rfl
  | true => rfl

private lemma uMap_comp : ∀ {a b c : Bool} (f : PHom a b) (g : PHom b c),
    uMap (pComp f g) = uMap g ∘ uMap f
  | false, false, false, _, _ => rfl
  | false, false, true, _, _ => rfl
  | false, true, true, _, _ => rfl
  | true, true, true, _, _ => rfl
  | false, true, false, _, g => Empty.elim g
  | true, false, _, f, _ => Empty.elim f
  | true, true, false, _, g => Empty.elim g

private def uEquiv : (b : Bool) → uObj b ≃ PHom false b
  | false => Equiv.refl PUnit
  | true => Equiv.refl Bool

private lemma uEquiv_nat : ∀ {a b : Bool} (α : PHom a b) (u : uObj a),
    pComp (uEquiv a u) α = uEquiv b (uMap α u)
  | false, false, _, _ => rfl
  | false, true, _, _ => rfl
  | true, true, _, _ => rfl
  | true, false, α, _ => Empty.elim α

private def U : K ⥤ Type where
  obj x := uObj x.obj
  map f := ↾(uMap f.2)
  map_id x := by ext u; exact congr_fun (uMap_id x.obj) u
  map_comp f g := by ext u; exact congr_fun (uMap_comp f.2 g.2) u

end MO312051

open CategoryTheory MO312051 in
theorem OMA.solution : type_of% @OMA.S_mo_312051.main := by
  refine ⟨K, inferInstance, U, ?_, ?_, ?_, ?_⟩
  · constructor
    rintro ⟨ix, ax⟩ ⟨iy, ay⟩ f g hfg
    refine Prod.ext (Subsingleton.elim _ _) ?_
    cases ax <;> cases ay
    · rfl
    · exact ConcreteCategory.congr_hom hfg PUnit.unit
    · exact Empty.elim f.2
    · rfl
  · constructor
    rintro ⟨ix, ax⟩ ⟨iy, ay⟩ f hf
    cases ax <;> cases ay
    · exact ⟨⟨⟨⟨f.1.down.symm⟩, PUnit.unit⟩, Prod.ext rfl rfl, Prod.ext rfl rfl⟩⟩
    · have h := ConcreteCategory.congr_hom (IsIso.inv_hom_id (U.map f)) (!f.2)
      change uMap f.2 ((inv (U.map f)) (!f.2)) = !f.2 at h
      change f.2 = !f.2 at h
      cases h2 : f.2 <;> simp [h2] at h
    · exact Empty.elim f.2
    · exact ⟨⟨⟨⟨f.1.down.symm⟩, PUnit.unit⟩, Prod.ext rfl rfl, Prod.ext rfl rfl⟩⟩
  · intro J _ _
    constructor
    intro D
    constructor
    intro c hc
    rw [Limits.Types.isLimit_iff]
    intro s hs
    let j₀ : J := Classical.arbitrary J
    let i₀ : Type := (D.obj j₀).idx
    have hD : ∀ j : J, (D.obj j).idx = i₀ := fun j =>
      constant_of_preserves_morphisms (fun k => (D.obj k).idx)
        (fun _ _ α => (D.map α).1.down) j j₀
    have hcpt : c.pt.idx = i₀ := (c.π.app j₀).1.down.trans (hD j₀)
    let sc : Limits.Cone D :=
      { pt := ⟨i₀, false⟩
        π :=
          { app := fun j => ⟨⟨(hD j).symm⟩, uEquiv (D.obj j).obj (s j)⟩
            naturality := fun j₁ j₂ α => by
              refine Prod.ext (Subsingleton.elim _ _) ?_
              have h1 : pComp (pId false) ((uEquiv (D.obj j₂).obj) (s j₂)) =
                  (uEquiv (D.obj j₂).obj) (s j₂) := pId_comp _
              have h2 : pComp ((uEquiv (D.obj j₁).obj) (s j₁)) (D.map α).2 =
                  (uEquiv (D.obj j₂).obj) (uMap (D.map α).2 (s j₁)) := uEquiv_nat _ _
              change pComp (pId false) ((uEquiv (D.obj j₂).obj) (s j₂)) =
                  pComp ((uEquiv (D.obj j₁).obj) (s j₁)) (D.map α).2
              rw [h1, h2]
              exact congrArg (uEquiv (D.obj j₂).obj) (hs α).symm } }
    let m : (⟨i₀, false⟩ : K) ⟶ c.pt := hc.lift sc
    refine ⟨(uEquiv c.pt.obj).symm m.2, ?_, ?_⟩
    · intro j
      apply (uEquiv (D.obj j).obj).injective
      change uEquiv (D.obj j).obj (uMap (c.π.app j).2 ((uEquiv c.pt.obj).symm m.2)) =
        uEquiv (D.obj j).obj (s j)
      rw [← uEquiv_nat]
      have heq : uEquiv c.pt.obj ((uEquiv c.pt.obj).symm m.2) = m.2 :=
        Equiv.apply_symm_apply (uEquiv c.pt.obj) m.2
      change pComp (uEquiv c.pt.obj ((uEquiv c.pt.obj).symm m.2)) (c.π.app j).2 = _
      rw [heq]
      exact congrArg Prod.snd (hc.fac sc j)
    · intro x' hx'
      let m' : (⟨i₀, false⟩ : K) ⟶ c.pt := ⟨⟨hcpt.symm⟩, uEquiv c.pt.obj x'⟩
      have hm' : m' = m := hc.uniq sc m' fun j => by
        refine Prod.ext (Subsingleton.elim _ _) ?_
        exact (uEquiv_nat (c.π.app j).2 x').trans (congrArg (uEquiv (D.obj j).obj) (hx' j))
      have hm2 := congrArg Prod.snd hm'
      exact (uEquiv c.pt.obj).injective (by simpa [m'] using hm2)
  · rintro ⟨S, hSmall, hSep⟩
    have hnot : ∃ i₀ : Type, ¬ S ⟨i₀, false⟩ := by
      by_contra h
      push Not at h
      have hinj : Function.Injective (fun i : Type => (⟨⟨i, false⟩, h i⟩ : S.FullSubcategory)) :=
        fun i₁ i₂ hii => congrArg (fun x => x.1.idx) hii
      exact not_small_type.{0, 0} (small_of_injective hinj)
    obtain ⟨i₀, hi₀⟩ := hnot
    let f : (⟨i₀, false⟩ : K) ⟶ ⟨i₀, true⟩ := ⟨⟨rfl⟩, false⟩
    let g : (⟨i₀, false⟩ : K) ⟶ ⟨i₀, true⟩ := ⟨⟨rfl⟩, true⟩
    have hfg : f ≠ g := fun h => Bool.false_ne_true (congrArg Prod.snd h)
    apply hfg
    apply hSep f g
    intro ⟨i, b⟩ hG h
    have hi : i = i₀ := h.1.down
    subst hi
    cases b
    · exact absurd hG hi₀
    · exact Empty.elim h.2
