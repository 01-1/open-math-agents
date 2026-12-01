import OMAStatements.S_mo_224369
import Mathlib

open OMA.S_mo_224369 in
theorem OMA.solution : type_of% @OMA.S_mo_224369.main := by
  intro N Q X Y _ _ _ _ φ
  have gen_r : ∀ a b : X, generatingPair φ a b → Relation.EqvGen (generatingPair φ) a b :=
    fun a b h => Relation.EqvGen.rel _ _ h
  have wd : ∀ (n : N) (a b : X), Relation.EqvGen (generatingPair φ) a b →
      Relation.EqvGen (generatingPair φ) (n • a) (n • b) := by
    intro n a b h
    induction h with
    | rel a b hab =>
      obtain ⟨q, m, z, rfl, rfl⟩ := hab
      have h1 : Relation.EqvGen (generatingPair φ) (n • m • z) (φ q (n * m) • z) :=
        gen_r _ _ ⟨q, n * m, z, by rw [mul_smul], rfl⟩
      have h2 : Relation.EqvGen (generatingPair φ) (n • (φ q m • z)) (φ q (n * m) • z) :=
        gen_r _ _ ⟨q, n, φ q m • z, rfl, by rw [map_mul, mul_smul]⟩
      exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  let act : (N ⋊[φ] Q) → Quotient (quotientRel (X := X) φ) × Y →
      Quotient (quotientRel (X := X) φ) × Y :=
    fun g p => (Quotient.map' (fun x => g.left • x) (fun a b h => wd g.left a b h) p.1,
      g.right • p.2)
  have act_mk : ∀ (g : N ⋊[φ] Q) (x : X) (y : Y),
      act g (Quotient.mk _ x, y) = (Quotient.mk _ (g.left • x), g.right • y) := fun _ _ _ => rfl
  letI inst : MulAction (N ⋊[φ] Q) (Quotient (quotientRel (X := X) φ) × Y) :=
    { smul := act
      one_smul := by
        rintro ⟨p, y⟩
        induction p using Quotient.inductionOn with
        | h x =>
          show act 1 (Quotient.mk _ x, y) = (Quotient.mk _ x, y)
          rw [act_mk, SemidirectProduct.one_left, SemidirectProduct.one_right, one_smul, one_smul]
      mul_smul := by
        rintro g h ⟨p, y⟩
        induction p using Quotient.inductionOn with
        | h x =>
          show act (g * h) (Quotient.mk _ x, y) = act g (act h (Quotient.mk _ x, y))
          rw [act_mk, act_mk, act_mk, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
            mul_smul, mul_smul]
          congr 1
          apply Quotient.sound
          exact wd g.left _ _ (Relation.EqvGen.symm _ _
            (gen_r _ _ ⟨g.right, h.left, x, rfl, rfl⟩)) }
  refine ⟨⟨MulAction.toPermHom (N ⋊[φ] Q) (Quotient (quotientRel (X := X) φ) × Y), fun g x y => rfl⟩,
    fun hφ => ?_⟩
  apply Setoid.ext
  intro a b
  rw [Setoid.bot_def]
  constructor
  · intro h
    change Relation.EqvGen (generatingPair φ) a b at h
    induction h with
    | rel a b hab =>
      obtain ⟨q, m, z, rfl, rfl⟩ := hab
      rw [hφ]
      rfl
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · rintro rfl
    exact Relation.EqvGen.refl _
