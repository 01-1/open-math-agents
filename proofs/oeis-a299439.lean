import OMAStatements.S_oeis_a299439
import Mathlib

/-!
# OEIS A299439: the conjecture "the next n with a(n) = n is 4354" fails, since a(4354) ≤ 1452

Credit: @Squee451. The counterexample was found with Codex (gpt-6-astra) and checked by Claude; the
Lean text was written by Claude (claude-fable-5-2).

Outline. Take the 4354 numbers 1 (4352 times), 4 and 1452. Their sum is 4352 + 4 + 1452 = 5808 and
their product is 4 * 1452 = 5808, and all lie in [1, 1452]. So 1452 belongs to the set whose least
element is claimed to be 4354, which is impossible.
-/

open OMA.S_oeis_a299439

namespace OMA.A299439Proof

/-- The witness: `4` and `1452` in the first two places, `1` elsewhere. -/
def w : Fin 4354 → ℕ := fun j => if j.val = 0 then 4 else if j.val = 1 then 1452 else 1

lemma w_bounds : ∀ j, 1 ≤ w j ∧ w j ≤ 1452 := by
  intro j
  unfold w
  split_ifs <;> omega

lemma prod_w : ∏ j, w j = 5808 := by
  have h : ∀ m : ℕ, ∏ j : Fin (m + 2), (if j.val = 0 then 4 else if j.val = 1 then 1452 else 1 : ℕ)
      = 5808 := by
    intro m
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp
  exact h 4352

lemma sum_w : ∑ j, w j = 5808 := by
  have h : ∀ m : ℕ, ∑ j : Fin (m + 2), (if j.val = 0 then 4 else if j.val = 1 then 1452 else 1 : ℕ)
      = 1456 + m := by
    intro m
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp
    omega
  exact h 4352

lemma represents : Represents 1452 4354 :=
  ⟨w, w_bounds, by rw [prod_w, sum_w]⟩

end OMA.A299439Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a299439.main) := by
  intro h
  have hle : 4354 ≤ 1452 := h.1.2 OMA.A299439Proof.represents
  omega
