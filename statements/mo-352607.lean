import Mathlib

/-! # When is every element of a coend of abelian groups contained in one of the summands?
Source: https://mathoverflow.net/questions/352607

An exact finite-flow criterion. Use the usual direct-sum presentation of the
coend. To test a pair of diagonal entries one may assign finitely supported
off-diagonal entries to *arbitrary arrows*, with prescribed net boundary at
each object, instead of requiring two lifts on a common span.
-/
namespace OMA.S_mo_352607
open CategoryTheory Opposite
universe u v
variable {I : Type u} [SmallCategory I] (D : Iᵒᵖ × I ⥤ AddCommGrpCat.{v})
abbrev diag (i : I) := (D.obj (op i, i) : Type v)
abbrev Ar (I : Type u) [SmallCategory I] := Σ i : I, Σ j : I, i ⟶ j
abbrev mixed (a : Ar I) := (D.obj (op a.2.1, a.1) : Type v)
variable [DecidableEq I] [DecidableEq (Ar I)]
noncomputable def edge (a : Ar I) : mixed D a →+ DirectSum I (diag D) :=
  (DirectSum.of (diag D) a.1).comp (D.map (Prod.mkHom a.2.2.op (𝟙 a.1))).hom -
  (DirectSum.of (diag D) a.2.1).comp (D.map (Prod.mkHom (𝟙 (op a.2.1)) a.2.2)).hom
noncomputable def boundary : DirectSum (Ar I) (mixed D) →+ DirectSum I (diag D) :=
  DirectSum.toAddMonoid (edge D)
/-- Cokernel presentation: the image of `boundary` consists of finite sums of the coend relations. -/
abbrev CoendGroup := DirectSum I (diag D) ⧸ (boundary D).range

theorem main :
    (∀ c : CoendGroup D, ∃ (i : I) (x : diag D i),
      QuotientAddGroup.mk' (boundary D).range (DirectSum.of (diag D) i x) = c) ↔
    Nonempty I ∧ ∀ (i j : I) (x : diag D i) (y : diag D j),
      ∃ (k : I) (z : diag D k) (t : DirectSum (Ar I) (mixed D)),
        boundary D t = DirectSum.of (diag D) i x + DirectSum.of (diag D) j y - DirectSum.of (diag D) k z := by sorry
end OMA.S_mo_352607
