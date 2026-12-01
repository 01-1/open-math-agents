import OMAStatements.S_mo_376294
import Mathlib
open OMA.S_mo_376294
namespace Build
universe u
variable (C : Cross.{u})
inductive T : Bool → Type u where
| gen {i} : C.A i → T i
| one (i) : T i
| mul {i} : T i → T i → T i
| inv {i} : T i → T i
| d : T false → T true
| act : T true → T false → T false
| br : T true → T true → T false
variable {C}
def ev (D : Stable.{u}) (f : Hom C D.toCross) : ∀ {i}, T C i → D.A i
| _, .gen x => f.map x
| _, .one i => D.one i
| _, .mul x y => D.mul (ev D f x) (ev D f y)
| _, .inv x => D.inv (ev D f x)
| _, .d x => D.d (ev D f x)
| _, .act x y => D.act (ev D f x) (ev D f y)
| _, .br x y => D.br (ev D f x) (ev D f y)
def R {i} (x y : T C i) := ∀ (D : Stable.{u}) (f : Hom C D.toCross), ev D f x = ev D f y
abbrev Q (C : Cross) (i) := Quot (@R C i)
def unary {i j} (o : T C i → T C j) (h : ∀ x y, R x y → R (o x) (o y)) : Q C i → Q C j := Quot.map o h
def binary {i j k} (o : T C i → T C j → T C k) (h : ∀ x x' y y', R x x' → R y y' → R (o x y) (o x' y')) : Q C i → Q C j → Q C k := fun x y => Quot.liftOn₂ x y (fun a b => Quot.mk _ (o a b)) (fun a b c e => Quot.sound (h _ _ _ _ (fun _ _ => rfl) e)) (fun a b c e => Quot.sound (h _ _ _ _ e (fun _ _ => rfl)))
def mkS (C : Cross.{u}) : Stable.{u} where
  A := Q C
  one i := Quot.mk _ (.one i)
  mul := binary T.mul (by intro x a y b h k D f; exact congrArg₂ D.mul (h D f) (k D f))
  inv := unary T.inv (by intro x y h D f; exact congrArg D.inv (h D f))
  d := unary T.d (by intro x y h D f; exact congrArg D.d (h D f))
  act := binary T.act (by intro x a y b h k D f; exact congrArg₂ D.act (h D f) (k D f))
  br := binary T.br (by intro x a y b h k D f; exact congrArg₂ D.br (h D f) (k D f))
  assoc := by intros i x y z; induction x using Quot.ind; induction y using Quot.ind; induction z using Quot.ind; apply Quot.sound; intro D f; apply D.assoc
  unitL := by intros i x; induction x using Quot.ind; apply Quot.sound; intro D f; apply D.unitL
  invL := by intros i x; induction x using Quot.ind; apply Quot.sound; intro D f; apply D.invL
  dm := by intros x y; induction x using Quot.ind; induction y using Quot.ind; apply Quot.sound; intro D f; apply D.dm
  am := by intros x y z; induction x using Quot.ind; induction y using Quot.ind; induction z using Quot.ind; apply Quot.sound; intro D f; apply D.am
  a1 := by intro x; induction x using Quot.ind; apply Quot.sound; intro D f; apply D.a1
  aa := by intros x y z; induction x using Quot.ind; induction y using Quot.ind; induction z using Quot.ind; apply Quot.sound; intro D f; apply D.aa
  equiv := by intros x y; induction x using Quot.ind; induction y using Quot.ind; apply Quot.sound; intro D f; apply D.equiv
  peiffer := by intros x y; induction x using Quot.ind; induction y using Quot.ind; apply Quot.sound; intro D f; apply D.peiffer
  b1 := by intros x y; induction x using Quot.ind; induction y using Quot.ind; apply Quot.sound; intro D f; apply D.b1
  b2 := by intros x y; induction x using Quot.ind; induction y using Quot.ind; apply Quot.sound; intro D f; apply D.b2
  b3 := by intros x y; induction x using Quot.ind; induction y using Quot.ind; apply Quot.sound; intro D f; apply D.b3
  b4 := by intros x y z; induction x using Quot.ind; induction y using Quot.ind; induction z using Quot.ind; apply Quot.sound; intro D f; apply D.b4
  ba := by intros x y; induction x using Quot.ind; induction y using Quot.ind; apply Quot.sound; intro D f; apply D.ba
def eta (C : Cross.{u}) : Hom C (mkS C).toCross where
  map x := Quot.mk _ (.gen x)
  h1 := by intro i; apply Quot.sound; intro D f; apply f.h1
  hm := by intros; apply Quot.sound; intro D f; apply f.hm
  hi := by intros; apply Quot.sound; intro D f; apply f.hi
  hd := by intros; apply Quot.sound; intro D f; apply f.hd
  ha := by intros; apply Quot.sound; intro D f; apply f.ha
def extF (D : Stable.{u}) (f : Hom C D.toCross) : Hom (mkS C).toCross D.toCross where
  map := Quot.lift (ev D f) (fun _ _ h => h D f)
  h1 := by intros; rfl
  hm := by intro i x y; induction x using Quot.ind; induction y using Quot.ind; rfl
  hi := by intro i x; induction x using Quot.ind; rfl
  hd := by intro x; induction x using Quot.ind; rfl
  ha := by intro x y; induction x using Quot.ind; induction y using Quot.ind; rfl
end Build
open Build
theorem OMA.solution : type_of% @OMA.S_mo_376294.main := by
  intro C
  refine ⟨mkS C, eta C, ?_⟩
  intro D f
  refine ⟨extF D f, ⟨?_, by intros; rfl⟩, ?_⟩
  · intro x y; induction x using Quot.ind; induction y using Quot.ind; rfl
  · intro g hg
    have H {i} (t : T C i) : g.map (Quot.mk _ t) = ev D f t := by
      induction t with
      | gen x => exact hg.2 x
      | one i => exact g.h1 i
      | mul x y hx hy => exact (g.hm (Quot.mk _ x) (Quot.mk _ y)).trans (congrArg₂ D.mul hx hy)
      | inv x hx => exact (g.hi (Quot.mk _ x)).trans (congrArg D.inv hx)
      | d x hx => exact (g.hd (Quot.mk _ x)).trans (congrArg D.d hx)
      | act x y hx hy => exact (g.ha (Quot.mk _ x) (Quot.mk _ y)).trans (congrArg₂ D.act hx hy)
      | br x y hx hy => exact (hg.1 (Quot.mk _ x) (Quot.mk _ y)).trans (congrArg₂ D.br hx hy)
    have E : @g.map = @(extF D f).map := by funext i x; induction x using Quot.ind; apply H
    have inj (a b : Hom (mkS C).toCross D.toCross) (e : @a.map = @b.map) : a = b := by cases a; cases b; congr
    exact inj _ _ E
