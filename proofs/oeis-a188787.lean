import OMAStatements.S_oeis_a188787
import Mathlib

open OMA.S_oeis_a188787

namespace P188787

theorem term (w : Profile) (h : w.2.1 ≤ 3 ∧ w.2.2.1 ≤ 3 ∧ w.2.2.2.1 ≤ 3 ∧ w.2.2.2.2 ≤ 3) (k : ℕ) :
    placed (k+8) w = 5*placed (k+7) w - 10*placed (k+6) w + 10*placed (k+5) w - 5*placed (k+4) w + placed (k+3) w := by
  obtain ⟨c, a, b, e, f⟩ := w
  obtain ⟨ha, hb, he, hf⟩ := h
  simp only at ha hb he hf
  simp (disch := omega) only [placed, Nat.cast_sub]
  push_cast
  ring

theorem lsum (L : List Profile) (hL : ∀ w ∈ L, w.2.1 ≤ 3 ∧ w.2.2.1 ≤ 3 ∧ w.2.2.2.1 ≤ 3 ∧ w.2.2.2.2 ≤ 3) (k : ℕ) :
    (L.map (placed (k+8))).sum = 5*(L.map (placed (k+7))).sum - 10*(L.map (placed (k+6))).sum + 10*(L.map (placed (k+5))).sum - 5*(L.map (placed (k+4))).sum + (L.map (placed (k+3))).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [term w (hL w (by simp)) k, ih (fun x hx => hL x (by simp [hx]))]
    ring

theorem spans : ∀ w ∈ shapes, w.2.1 ≤ 3 ∧ w.2.2.1 ≤ 3 ∧ w.2.2.2.1 ≤ 3 ∧ w.2.2.2.2 ≤ 3 := by
  have h : shapes.all (fun w => decide (w.2.1 ≤ 3 ∧ w.2.2.1 ≤ 3 ∧ w.2.2.2.1 ≤ 3 ∧ w.2.2.2.2 ≤ 3)) = true := by decide +kernel
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

theorem rec2 (k : ℕ) : sequence (k+8) = 5*sequence (k+7) - 10*sequence (k+6) + 10*sequence (k+5) - 5*sequence (k+4) + sequence (k+3) := lsum shapes spans k

end P188787

theorem OMA.solution : type_of% @OMA.S_oeis_a188787.main := by
  refine ⟨fun n => ?_, P188787.rec2⟩
  rcases Nat.lt_or_ge n 8 with hn | hn
  · interval_cases n <;> decide +kernel
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    simp [lag, numerator]
    linarith [P188787.rec2 k]
