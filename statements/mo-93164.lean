import Mathlib
/-! # Finding a maximal tableau for a sum of Jucys-Murphy elements
https://mathoverflow.net/questions/93164

Lists record boxes in descending label order. At each shape, compare the optimal
continuations after removing each outer corner (the subshape DP recurrence).
-/
namespace OMA.S_mo_93164
abbrev Cell := ℕ × ℕ
def corner (s : Finset Cell) (x : Cell) := x ∈ s ∧ ∀ y ∈ s, x.1 ≤ y.1 → x.2 ≤ y.2 → y = x
instance (s : Finset Cell) (x : Cell) : Decidable (corner s x) := by unfold corner; infer_instance
inductive Tableau : Finset Cell → List Cell → Prop
| nil : Tableau ∅ []
| step {s x t} : corner s x → Tableau (s.erase x) t → Tableau s (x :: t)
def score (J : Finset ℕ) : ℕ → List Cell → ℤ
| _, [] => 0
| k, x :: t => (if k ∈ J then (x.2 : ℤ) - x.1 else 0) + score J (k-1) t
def enum {α : Type} [LinearOrder α] (s : Finset α) := s.sort
abbrev ord : LinearOrder Cell := LinearOrder.lift' Encodable.encode Encodable.encode_injective
def boxes := @enum Cell ord
def pick (f : List Cell → ℤ) (a : List Cell) : List (List Cell) → List Cell
| [] => a
| b :: bs => pick f (if f a < f b then b else a) bs
def solve (J : Finset ℕ) : ℕ → Finset Cell → List Cell
| 0, _ => []
| k+1, s => match ((boxes (s.filter (corner s))).map fun x => x :: solve J k (s.erase x)) with
  | [] => []
  | a :: as => pick (score J (k+1)) a as

theorem main : ∀ (D : YoungDiagram) (J : Finset ℕ),
  let s := D.cells
  let T := solve J s.card s
  Tableau s T ∧ ∀ U, Tableau s U → score J s.card U ≤ score J s.card T := by sorry
end OMA.S_mo_93164
