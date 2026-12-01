import Mathlib
/-! # Disjoint Common Transversals of Two Families of Sets
https://mathoverflow.net/questions/336535 -/
namespace OMA.S_mo_336535
variable {E : Type} {m n : ℕ}
/-- Assign distinct representatives' indices to the elements (inverse of the partial transversal map). -/
def PT (A : Fin m → Set E) (S : Set E) := ∃ f : S ↪ Fin m, ∀ x, x.val ∈ A (f x)
/-- Admissible records: element, color, and the two representative indices. -/
def Record (A : Fin m → Set E) (B : Fin n → Set E) (d : ℕ) := {p : E × Fin d × Fin m × Fin n // p.1 ∈ A p.2.2.1 ∧ p.1 ∈ B p.2.2.2}
/-- Partition matroid with capacity one per key. -/
noncomputable def keyMat {X Y : Type} (f : X → Y) : Matroid X := (Matroid.freeOn Set.univ).comap f
 theorem main : ∀ (E : Type) [Fintype E] (m n d : ℕ) (A : Fin m → Set E) (B : Fin n → Set E) (k : ℕ),
 (∃ S : Fin d → Set E, (∀ c, PT A (S c) ∧ PT B (S c)) ∧ (∃ g : Fin k ↪ E, Set.range g = ⋃ c, S c)) ↔
 (∃ h : Fin k ↪ Record A B d, (keyMat (fun p : Record A B d => p.val.1)).Indep (Set.range h) ∧ (keyMat (fun p : Record A B d => (p.val.2.1,p.val.2.2.1))).Indep (Set.range h) ∧ (keyMat (fun p : Record A B d => (p.val.2.1,p.val.2.2.2))).Indep (Set.range h)) := by sorry
end OMA.S_mo_336535
