import Mathlib
/-! # Stabilisation of crossed modules?
https://mathoverflow.net/questions/376294

Two-sorted algebraic presentation: false denotes L and true denotes M.
The universal arrow formulation of the left adjoint specifies the stabilisation up to unique isomorphism. -/
namespace OMA.S_mo_376294
universe u
structure Cross where
  A : Bool → Type u
  one : ∀ i, A i
  mul : ∀ {i}, A i → A i → A i
  inv : ∀ {i}, A i → A i
  d : A false → A true
  act : A true → A false → A false
  assoc : ∀ {i} (x y z : A i), mul (mul x y) z = mul x (mul y z)
  unitL : ∀ {i} (x : A i), mul (one i) x = x
  invL : ∀ {i} (x : A i), mul (inv x) x = one i
  dm : ∀ x y, d (mul x y) = mul (d x) (d y)
  am : ∀ m x y, act m (mul x y) = mul (act m x) (act m y)
  a1 : ∀ x, act (one true) x = x
  aa : ∀ m n x, act (mul m n) x = act m (act n x)
  equiv : ∀ m x, d (act m x) = mul (mul m (d x)) (inv m)
  peiffer : ∀ x y, act (d x) y = mul (mul x y) (inv x)
def Cross.comm (C : Cross) {i} (x y : C.A i) := C.mul (C.mul (C.mul x y) (C.inv x)) (C.inv y)
structure Stable extends Cross.{u} where
  br : A true → A true → A false
  b1 : ∀ m n, d (br m n) = toCross.comm m n
  b2 : ∀ x y, br (d x) (d y) = toCross.comm x y
  b3 : ∀ m n, br n m = inv (br m n)
  b4 : ∀ m n p, br (mul m n) p = mul (br (mul (mul m n) (inv m)) (mul (mul m p) (inv m))) (br m p)
  ba : ∀ m x, act m x = mul (br m (d x)) x
structure Hom (C D : Cross.{u}) where
  map : ∀ {i}, C.A i → D.A i
  h1 : ∀ i, map (C.one i) = D.one i
  hm : ∀ {i} (x y : C.A i), map (C.mul x y) = D.mul (map x) (map y)
  hi : ∀ {i} (x : C.A i), map (C.inv x) = D.inv (map x)
  hd : ∀ x, map (C.d x) = D.d (map x)
  ha : ∀ m x, map (C.act m x) = D.act (map m) (map x)
theorem main : ∀ C : Cross.{u}, ∃ (S : Stable.{u}) (η : Hom C S.toCross), ∀ (D : Stable.{u}) (f : Hom C D.toCross), ∃! g : Hom S.toCross D.toCross, (∀ m n, g.map (S.br m n) = D.br (g.map m) (g.map n)) ∧ ∀ {i} (x : C.A i), g.map (η.map x) = f.map x := by sorry
end OMA.S_mo_376294
