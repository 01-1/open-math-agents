import OMAStatements.S_mo_334778
import Mathlib
open OMA.S_mo_334778
private lemma entries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (i j : Fin n) : (A^(k+1)) i j = ∑ p : Fin k → Fin n, weight (fun u v => A u v) i j (List.ofFn p) := by
  induction k generalizing i with
  | zero => simp [weight, List.zipWith]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih, Finset.mul_sum]
    let e := Fin.consEquiv (fun _ : Fin (k+1) => Fin n)
    rw [← e.sum_comp (fun p => weight (fun u v => A u v) i j (List.ofFn p)), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro p hp
    change _ = weight _ i j (List.ofFn (Fin.cons u p))
    simp only [List.ofFn_cons, weight, List.cons_append, List.zipWith_cons_cons, List.prod_cons]

theorem OMA.solution : type_of% @OMA.S_mo_334778.main := by
  intro N M k hN hM b t hs hd
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Matrix.diag_apply, entries, Matrix.diagonal_mul, Matrix.of_apply]
