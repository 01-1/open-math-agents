import OMAStatements.S_mo_370686
import Mathlib

open OMA.S_mo_370686
noncomputable section
private def p : Fin 2 → ℝ := ![1/16,15/16]
private def A (_ : Fin 2) : Fin 2 → ℝ := ![1/3,2/3]
private def B (_ : Fin 2) : Fin 2 → ℝ := ![2/3,1/3]
private def K (x y : Fin 2) : ℝ := if x = y then 1 else 0
private lemma info (q : Fin 2 → ℝ) : condKL q K = q 0 * Real.log (1/q 0) + q 1 * Real.log (1/q 1) := by
  simp [condKL, output, Fin.sum_univ_two, K, add_comm]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370686.main) := by
  intro h
  have hp : Law p := by constructor <;> norm_num [p, Fin.sum_univ_two, Fin.forall_fin_two]
  have ha : ∀ x, Law (A x) := by intro x; constructor <;> norm_num [A, Fin.sum_univ_two, Fin.forall_fin_two]
  have hb : ∀ x, Law (B x) := by intro x; constructor <;> norm_num [B, Fin.sum_univ_two, Fin.forall_fin_two]
  have hk : ∀ x, Law (K x) := by intro x; fin_cases x <;> constructor <;> norm_num [K, Fin.sum_univ_two, Fin.forall_fin_two]
  obtain ⟨t, ht, hh⟩ := h 2 2 (by decide) (by decide) p A B K hp ha hb hk
  let q := selected p A B t
  have q0 : q 0 = t * (1/3) + (1-t)*(2/3) := by norm_num [q, selected, output, p, A, B, Fin.sum_univ_two]
  have q1 : q 1 = t * (2/3) + (1-t)*(1/3) := by norm_num [q, selected, output, p, A, B, Fin.sum_univ_two]
  have bounds : ∀ x, 1/3 ≤ q x ∧ q x ≤ 2/3 := by
    intro x; fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one] <;> constructor <;> linarith [ht.1, ht.2, q0, q1]
  have lb (x : Fin 2) : q x * (1/3) ≤ q x * Real.log (1/q x) := by
    have hx := bounds x
    have hpos : 0 < q x := by linarith [hx.1]
    have L := Real.log_le_sub_one_of_pos hpos
    rw [one_div (q x), Real.log_inv]
    apply mul_le_mul_of_nonneg_left _ hpos.le
    linarith [hx.2]
  have hsum : q 0 + q 1 = 1 := by rw [q0, q1]; ring
  have low : 1/3 ≤ condKL q K := by rw [info]; linarith [lb 0, lb 1]
  have z := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have z' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16/15)
  have eq16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
  have high : condKL p K < 1/3 := by
    rw [info]
    change (1/16:ℝ) * Real.log (1/(1/16)) + (15/16:ℝ) * Real.log (1/(15/16)) < 1/3
    rw [show (1/(1/16):ℝ) = 16 by norm_num, show (1/(15/16):ℝ) = 16/15 by norm_num, eq16]
    linarith
  exact (not_lt_of_ge (low.trans hh)) high
