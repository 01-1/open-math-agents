import Mathlib
/-! # Admissibility of Harrop's rule, computationally
https://mathoverflow.net/questions/256795 -/
namespace OMA.S_mo_256795
inductive F where
| atom : Nat → F
| bot : F
| conj : F → F → F
| disj : F → F → F
| arr : F → F → F
deriving DecidableEq
abbrev neg (a : F) := F.arr a .bot
/-- Natural deduction with explicit simultaneous substitution. -/
inductive D : List F → F → Type where
| hyp {g : List F} {a : F} : a ∈ g → D g a
| abort {g : List F} {a : F} : D g .bot → D g a
| pair {g : List F} {a b : F} : D g a → D g b → D g (.conj a b)
| fst {g : List F} {a b : F} : D g (.conj a b) → D g a
| snd {g : List F} {a b : F} : D g (.conj a b) → D g b
| inl {g : List F} {a b : F} : D g a → D g (.disj a b)
| inr {g : List F} {a b : F} : D g b → D g (.disj a b)
| cases {g : List F} {a b c : F} : D g (.disj a b) → D (a :: g) c → D (b :: g) c → D g c
| lam {g : List F} {a b : F} : D (a :: g) b → D g (.arr a b)
| app {g : List F} {a b : F} : D g (.arr a b) → D g a → D g b
| sub {g h : List F} {a : F} : D g a → ((z : F) → z ∈ g → D h z) → D h a
/-- A computational rule on closed deduction trees. -/
theorem main : Nonempty ((a b c : F) → D [] (.arr (neg a) (.disj b c)) → D [] (.disj (.arr (neg a) b) (.arr (neg a) c))) := by sorry
end OMA.S_mo_256795
