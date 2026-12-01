import Mathlib
/-! # Iglesias-Zemmour's definition of dimension of a diffeological space
https://mathoverflow.net/questions/508027 -/
namespace OMA.S_mo_508027
abbrev E (n : ℕ) := Fin n → ℝ
structure Plot (X : Type) where
  n : ℕ
  U : TopologicalSpace.Opens (E n)
  f : U → X
abbrev Family (X : Type) := Set (Plot X)
def C {X} (p : Plot X) (V : Set (E p.n)) := ∃ x, ∀ u : p.U, u.val ∈ V → p.f u = x
/-- Local constant or local smooth pullback of a generator. -/
def gen {X} (F : Family X) : Family X := {p | ∀ u : p.U, ∃ V : Set (E p.n), IsOpen V ∧ u.val ∈ V ∧ V ⊆ p.U ∧ (C p V ∨ ∃ q ∈ F, ∃ g : E p.n → E q.n, ContDiffOn ℝ ⊤ g V ∧ ∀ w : p.U, w.val ∈ V → ∃ v : q.U, v.val = g w.val ∧ p.f w = q.f v)}
def discrete {X} : Family X := {p | ∀ u : p.U, ∃ V : Set (E p.n), IsOpen V ∧ u.val ∈ V ∧ V ⊆ p.U ∧ C p V}
abbrev Dim := WithBot ℕ∞
noncomputable def pd {X} (p : Plot X) : Dim := by classical exact if (p.U : Set (E p.n)).Nonempty then ((p.n : ℕ∞) : Dim) else ⊥
noncomputable def fd {X} (F : Family X) : Dim := ⨆ p : F, pd p.val
noncomputable def dim {X} (d : Family X) : Dim := ⨅ F : {F : Family X // gen F = d}, fd F.val
noncomputable def fixed {X} (d : Family X) : Dim := ⨅ F : {F : Family X // gen F = d ∧ ∃ p ∈ F, (p.U : Set (E p.n)).Nonempty}, fd F.val
theorem main : ∀ (X : Type) [Nonempty X], gen (∅ : Family X) = discrete ∧ dim (discrete : Family X) = ⊥ ∧ fixed (discrete : Family X) = ((0 : ℕ∞) : Dim) := by sorry
end OMA.S_mo_508027
