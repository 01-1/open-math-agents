import Mathlib

/-! # A question on Carnap's modal semantics on the basis of Cochiarelli's primary semantics
Source: https://mathoverflow.net/questions/172331
-/
namespace OMA.S_mo_172331

/-- An interpretation of each primitive predicate at its declared arity. -/
abbrev Interpretation (S : Type) (arity : S → ℕ) (D : Type) :=
  (s : S) → Set (Fin (arity s) → D)

/-- Clause (2) for an atom whose arguments are variables. -/
def atom {S D V : Type} {arity : S → ℕ} (s : S) (x : Fin (arity s) → V)
    (R : Interpretation S arity D) (A : V → D) : Prop :=
  (fun i => A (x i)) ∈ R s

/-- Clause (6): change the predicate interpretation but keep the assignment. -/
def box {S D V : Type} {arity : S → ℕ}
    (φ : Interpretation S arity D → (V → D) → Prop)
    (_R : Interpretation S arity D) (A : V → D) : Prop := ∀ R', φ R' A

/-- Possibility by duality with necessity. -/
def diamond {S D V : Type} {arity : S → ℕ}
    (φ : Interpretation S arity D → (V → D) → Prop)
    (R : Interpretation S arity D) (A : V → D) : Prop :=
  ¬ box (fun R' A' => ¬ φ R' A') R A

theorem main : ∀ (S D V : Type) [Nonempty D] (arity : S → ℕ) (F : S)
    (x : Fin (arity F) → V) (R : Interpretation S arity D) (A : V → D),
    diamond (atom F x) R A := by sorry

end OMA.S_mo_172331
