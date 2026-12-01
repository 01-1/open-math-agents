import Mathlib
/-! # An unsigned rectangular Young symmetrizer
https://mathoverflow.net/questions/364633
-/
namespace OMA.S_mo_364633
abbrev Box (p q : ℕ) := Fin p × Fin q
abbrev R (p q : ℕ) := {s : Equiv.Perm (Box p q) // ∀ x, (s x).1 = x.1}
abbrev C (p q : ℕ) := {s : Equiv.Perm (Box p q) // ∀ x, (s x).2 = x.2}
def closed {p q} (t : R p q × C p q × R p q × C p q) : Prop :=
 t.1.val * t.2.1.val * t.2.2.1.val * t.2.2.2.val = 1
def test {p q} (c : C p q) (r : R p q) (j : Fin q) := Function.Injective (fun i : Fin p => (c.val (r.val (i,j))).1)
instance {p q} (c : C p q) (r : R p q) (j : Fin q) : Decidable (test c r j) := by unfold test Function.Injective; infer_instance
/-- Two-factor sum: retain a middle pair when its output rows are distinct in each input column. -/
theorem main : ∀ (p q : ℕ), 0 < p → 0 < q →
 Nat.card {t : R p q × C p q × R p q × C p q // closed t} =
 ∑ c : C p q, ∑ r : R p q, ∏ j : Fin q, (if test c r j then 1 else 0 : ℕ) := by sorry
end OMA.S_mo_364633
