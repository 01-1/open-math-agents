import OMAStatements.S_mo_396641
import Mathlib
namespace EvenExample
open OMA.S_mo_396641
private def m : Ops := fun k => if k = 4 then
  (LinearMap.inr ℚ ℚ ℚ).compMultilinearMap ((MultilinearMap.mkPiAlgebra ℚ (Fin k) ℚ).compLinearMap (fun _ => LinearMap.fst ℚ ℚ ℚ)) else 0
private theorem fst_zero (k) (y : Fin k → V) : (m k y).1 = 0 := by
  by_cases h : k = 4 <;> simp [m,h]
private theorem kill (k) (y : Fin k → V) (i : Fin k) (h : (y i).1 = 0) : m k y = 0 := by
  by_cases hk : k = 4
  · simp [m,hk,MultilinearMap.mkPiAlgebra_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h
  · simp [m,hk]
theorem result : type_of% @OMA.S_mo_396641.main := by
  refine ⟨m, by simp [m], ?_, ?_, ?_⟩
  · intro k hk
    have h : k ≠ 4 := by rcases hk with ⟨t,ht⟩; omega
    simp [m,h]
  · intro n _ x
    apply Finset.sum_eq_zero
    intro r hr
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_range] at hr hj
    let i : Fin (n-j) := ⟨r, by omega⟩
    have hz : (inserted m n r j x i).1 = 0 := by simp [inserted,i,fst_zero]
    rw [kill _ _ i hz, smul_zero]
  · intro h
    have hh := congrArg (fun f : MultilinearMap ℚ (fun _ : Fin 4 => V) V => (f (fun _ => (1,0))).2) h
    simpa [m,MultilinearMap.mkPiAlgebra_apply] using hh
end EvenExample
theorem OMA.solution : type_of% @OMA.S_mo_396641.main := EvenExample.result
