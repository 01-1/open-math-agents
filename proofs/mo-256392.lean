import OMAStatements.S_mo_256392
import Mathlib
open CategoryTheory OMA.S_mo_256392
universe u
namespace OMA
private abbrev alg (X : EndoObj.{u}) : T.Algebra where
  A := X.A
  a := TypeCat.ofHom fun p => X.step^[p.1] p.2
  unit := by apply ConcreteCategory.hom_ext; intro x; rfl
  assoc := by
    apply ConcreteCategory.hom_ext
    intro p
    exact Function.iterate_add_apply X.step p.1 p.2.1 p.2.2
private abbrev endo (B : T.Algebra) : EndoObj where
  A := B.A
  step x := B.a (1,x)
private theorem iter (B : T.Algebra) (n : ℕ) (x : B.A) : (endo B).step^[n] x = B.a (n,x) := by
  induction n with
  | zero => exact (congrArg (fun k : B.A ⟶ B.A => k x) B.unit).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have h := congrArg (fun k : T.obj (T.obj B.A) ⟶ B.A => k (1,n,x)) B.assoc
    change B.a (1+n,x) = B.a (1,B.a (n,x)) at h
    simpa only [Nat.one_add] using h.symm
private def obj : EndoObj.{u} ≃ T.{u}.Algebra where
  toFun := alg
  invFun := endo
  left_inv X := by cases X; rfl
  right_inv B := by
    have h : (alg (endo B)).a = B.a := by
      apply ConcreteCategory.hom_ext
      intro p
      exact iter B p.1 p.2
    cases B
    unfold alg
    congr 1
private def hom (X Y : EndoObj.{u}) : (X ⟶ Y) ≃ (alg X ⟶ alg Y) where
  toFun f := ⟨TypeCat.ofHom f.val, by
    apply ConcreteCategory.hom_ext
    intro p
    exact ((show Function.Semiconj f.val X.step Y.step from f.property).iterate_right p.1 p.2).symm⟩
  invFun g := ⟨fun x => g.f x, by
    intro x
    exact (congrArg (fun k : T.obj X.A ⟶ Y.A => k (1,x)) g.h).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
end OMA
theorem OMA.solution : type_of% @OMA.S_mo_256392.main := by
  exact ⟨OMA.obj, OMA.hom, fun _ => rfl, fun _ _ _ _ _ => rfl⟩
