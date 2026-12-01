import Mathlib
/-! # Quotients of topological groupoids
https://mathoverflow.net/questions/47118 -/
namespace OMA.S_mo_47118
/-- Internal groupoid; `mul a b` is only used for composable pairs. -/
structure TG (X A : Type) [TopologicalSpace X] [TopologicalSpace A] where
  s : A → X
  t : A → X
  e : X → A
  inv : A → A
  mul : A → A → A
  se : ∀ x, s (e x) = x
  te : ∀ x, t (e x) = x
  si : ∀ a, s (inv a) = t a
  ti : ∀ a, t (inv a) = s a
  sm : ∀ a b, s a = t b → s (mul a b) = s b
  tm : ∀ a b, s a = t b → t (mul a b) = t a
  assoc : ∀ a b c, s a = t b → s b = t c → mul (mul a b) c = mul a (mul b c)
  left : ∀ a, mul (e (t a)) a = a
  right : ∀ a, mul a (e (s a)) = a
  li : ∀ a, mul (inv a) a = e (s a)
  ri : ∀ a, mul a (inv a) = e (t a)
  cs : Continuous s
  ct : Continuous t
  ce : Continuous e
  ci : Continuous inv
  cm : Continuous (fun p : {p : A × A // s p.1 = t p.2} => mul p.val.1 p.val.2)
variable {X A : Type} [TopologicalSpace X] [TopologicalSpace A]
structure Normal (G : TG X A) where
  mem : A → Prop
  loops : ∀ a, mem a → G.s a = G.t a
  units : ∀ x, mem (G.e x)
  inv : ∀ a, mem a → mem (G.inv a)
  mul : ∀ a b, G.s a = G.t b → mem a → mem b → mem (G.mul a b)
  conj : ∀ a n, G.s a = G.t n → mem n → mem (G.mul (G.mul a n) (G.inv a))
/-- Arrow cosets: parallel arrows whose difference is in N. -/
def Rel (G : TG X A) (N : Normal G) (a b : A) := G.s a = G.s b ∧ G.t a = G.t b ∧ N.mem (G.mul (G.inv a) b)
/-- The second clause gives a sufficient condition: cosets are orbits of homeomorphisms preserving the projection. -/
theorem main : (∃ (X A : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace A) (G : TG X A) (N : Normal G), ¬ IsOpenMap (Quot.mk (Rel G N))) ∧ (∀ (X A : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace A) (G : TG X A) (N : Normal G), (∀ a b, Quot.mk (Rel G N) a = Quot.mk (Rel G N) b → ∃ h : A ≃ₜ A, h a = b ∧ ∀ c, Quot.mk (Rel G N) (h c) = Quot.mk (Rel G N) c) → IsOpenMap (Quot.mk (Rel G N))) := by sorry
end OMA.S_mo_47118