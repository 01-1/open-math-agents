import Mathlib
/-! # Euclidean realizations of a configuration of 27 points and 45 lines
https://mathoverflow.net/questions/262555 -/
namespace OMA.S_mo_262555
-- Double-six labels: E_i, Q_i, followed by L_ij in lexicographic order.
def edges : List (Nat × Nat) := (List.range 6).flatMap fun i => ((List.range 6).filter (i < ·)).map (i, ·)
def edge (a : Fin 27) := edges[a.val - 12]!
def disj (p q : Nat × Nat) : Prop := p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2
def block (a b c : Fin 27) : Prop := (a.val < 6 ∧ 6 ≤ b.val ∧ b.val < 12 ∧ 12 ≤ c.val ∧ (edge c = (a.val,b.val-6) ∨ edge c = (b.val-6,a.val))) ∨ (12 ≤ a.val ∧ disj (edge a) (edge b) ∧ disj (edge a) (edge c) ∧ disj (edge b) (edge c))
-- Zero signed area means lying on one affine straight line.
def area {K : Type*} [Ring K] (p q r : K × K) := (q.1-p.1)*(r.2-p.2)-(r.1-p.1)*(q.2-p.2)
theorem main : ∃ p : Fin 27 → ℝ × ℝ, Function.Injective p ∧ ∀ a b c, a < b → b < c → (area (p a) (p b) (p c) = 0 ↔ block a b c) := by sorry
end OMA.S_mo_262555
