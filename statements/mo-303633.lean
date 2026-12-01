import Mathlib

/-! # Contracting the rational bar cocomplex for a finite group G

Source: https://mathoverflow.net/questions/303633
-/
namespace OMA.S_mo_303633
universe u

/-- Head-tail representation of a tuple. -/
def Tuple (G : Type u) : ℕ → Type u
  | 0 => PUnit
  | n+1 => G × Tuple G n
abbrev C (G : Type*) (n : ℕ) := Tuple G n → ℚ

/-- Bar differential: peel off the first face and first multiplication face,
then use the negative tail differential with its first face removed. -/
def d {G : Type*} [Group G] : (n : ℕ) → C G n → C G (n+1)
  | 0, f => fun x => f x.2 - f x.2
  | n+1, f => fun x => f x.2 - f (x.1 * x.2.1, x.2.2) + f (x.1, x.2.2) - d n (fun t => f (x.1,t)) x.2

/-- The averaging formula gives a linear homotopy in every positive degree;
in degree zero there cannot be a contraction of the unaugmented complex. -/
theorem main : ∀ (G : Type*) [Group G] [Fintype G],
    (∃ s : (n : ℕ) → C G (n+1) →ₗ[ℚ] C G n,
      (∀ n f t, s n f t = (∑ a : G, f (a,t)) / Fintype.card G) ∧
      ∀ n f, d n (s n f) + s (n+1) (d (n+1) f) = f) ∧
    ¬ ∃ u : C G 1 →ₗ[ℚ] C G 0, ∀ f, u (d 0 f) = f := by sorry
end OMA.S_mo_303633
