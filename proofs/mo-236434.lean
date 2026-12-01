import OMAStatements.S_mo_236434
import Mathlib
open OMA.S_mo_236434
open Classical in
private theorem aux {P m} (n : ℕ) (y : Word P m) (r : ℕ) (h : Fin P → ℕ) : ways n y r h = ∑ x : Word P r, (if ranks n y (fun v => h v + hist x v) then 1 else 0 : ℕ) := by
 classical
 induction r generalizing h with
 | zero => simp [ways, hist]
 | succ r ih =>
   rw [ways]
   simp_rw [ih]
   rw [← Fintype.sum_prod_type']
   apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (r+1) => Fin P))
   intro p
   obtain ⟨a,x⟩ := p
   congr 1
   congr 1
   funext v
   simp [hist, Fin.sum_univ_succ, add_assoc, -Finset.sum_boole]
theorem OMA.solution : type_of% @OMA.S_mo_236434.main := by
 classical
 intro P n m hP hm s y
 congr 1
 · congr 1
   rw [Finset.card_filter, Fintype.sum_prod_type, aux]
   apply Finset.sum_congr rfl
   intro x hx
   simp [ite_and]
 · simp [Word, pow_add]
