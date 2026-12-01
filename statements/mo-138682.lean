import Mathlib
/-! # Filtered colimits of complete semilattices
https://mathoverflow.net/questions/138682

Use arbitrary-join-preserving maps. The elements of the colimit are closed sets of tagged generators, ordered by inclusion. -/
namespace OMA.S_mo_138682
open CategoryTheory
universe u v w
variable {J : Type u} [Category.{v} J] (A : J → Type w) [∀ i, CompleteLattice (A i)]
variable (D : ∀ {i j : J}, (i ⟶ j) → sSupHom (A i) (A j))
def Closed (S : Set (Sigma A)) : Prop :=
  (∀ i (t : Set (A i)), (⟨i,sSup t⟩ ∈ S ↔ ∀ x ∈ t, Sigma.mk i x ∈ S)) ∧
  (∀ i j (f : i ⟶ j) x, (Sigma.mk i x ∈ S ↔ Sigma.mk j (D f x) ∈ S))
abbrev Carrier := {S : Set (Sigma A) // Closed A D S}
def hull (t : Set (Sigma A)) : Carrier A D :=
  ⟨{x | ∀ S, Closed A D S → t ⊆ S → x ∈ S}, by
    constructor
    · intro i r; constructor
      · intro h x hx S hS ht; exact (hS.1 i r).1 (h S hS ht) x hx
      · intro h S hS ht; exact (hS.1 i r).2 (fun x hx => h x hx S hS ht)
    · intro i j f x; constructor
      · intro h S hS ht; exact (hS.2 i j f x).1 (h S hS ht)
      · intro h S hS ht; exact (hS.2 i j f x).2 (h S hS ht)⟩
instance : SupSet (Carrier A D) := ⟨fun r => hull A D {x | ∃ S ∈ r, x ∈ S.val}⟩
def gen (i : J) (x : A i) := hull A D {Sigma.mk i x}
theorem main : ∀ [IsFiltered J],
  (∀ i, D (𝟙 i) = sSupHom.id _) → (∀ i j k (f : i ⟶ j) (g : j ⟶ k), D (f ≫ g) = (D g).comp (D f)) →
  (∀ r : Set (Carrier A D), IsLUB r (sSup r)) ∧
  (∀ i (t : Set (A i)), gen A D i (sSup t) = sSup (gen A D i '' t)) ∧
  (∀ i j (f : i ⟶ j) x, gen A D j (D f x) = gen A D i x) ∧
  ∀ (B : Type (max u w)) [CompleteLattice B] (g : ∀ i, sSupHom (A i) B),
    (∀ i j (f : i ⟶ j) x, g j (D f x) = g i x) →
    ∃! h : sSupHom (Carrier A D) B, ∀ i x, h (gen A D i x) = g i x := by sorry
end OMA.S_mo_138682
