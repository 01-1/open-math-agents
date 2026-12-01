import Mathlib
/-! # Computing bipartite matching of size k?
https://mathoverflow.net/questions/391426

Scan ordered k-tuples of potential edges. For fixed k the candidate count is polynomial in n; testing a candidate uses only its at most k edges and graph membership tests.
-/
namespace OMA.S_mo_391426
abbrev Edge (n : ℕ) := Fin n × Fin n

def matching {n : ℕ} (G M : Finset (Edge n)) (k : ℕ) : Prop :=
  M.card = k ∧ M ⊆ G ∧ (∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b) ∧
    (∀ a ∈ M, ∀ b ∈ M, a.2 = b.2 → a = b)

instance {n} (G M : Finset (Edge n)) (k) : Decidable (matching G M k) := by
  unfold matching
  infer_instance

def candidates (n k : ℕ) : Finset (Fin k → Edge n) := Finset.univ

def edges {n k : ℕ} (t : Fin k → Edge n) : Finset (Edge n) := Finset.univ.image t

def enumerate {n : ℕ} (G : Finset (Edge n)) (k : ℕ) :=
  ((candidates n k).filter (fun t => matching G (edges t) k)).image edges

theorem main : ∀ (n k : ℕ) (G : Finset (Edge n)),
    (∀ M, M ∈ enumerate G k ↔ matching G M k) ∧
    (candidates n k).card = n^(2*k) := by sorry
end OMA.S_mo_391426
