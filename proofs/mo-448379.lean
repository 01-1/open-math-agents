import OMAStatements.S_mo_448379
import Mathlib
open OMA.S_mo_448379
private def a : Curve := (1,0)
private def b : Curve := (-1,0)
private noncomputable def z : Chains := e a - e b
private noncomputable def test : Chains →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ Prod.fst
private theorem test_e (x : Curve) : test (e x) = x.1 := by simp [test,e]
private theorem ker_z (y : Curve) : pairWith y z = 0 := by simp [pairWith,z,e,a,b,geom]
private theorem nztest : test z ≠ 0 := by rw [z,map_sub,test_e,test_e]; decide
private theorem notspan : z ∉ Submodule.span ℤ relations := by
  intro h
  apply nztest
  apply LinearMap.mem_ker.mp
  refine (Submodule.mem_span.mp h) (LinearMap.ker test) ?_
  rintro r ⟨x,n,rfl⟩
  simp [LinearMap.mem_ker,test_e,nsmul_eq_mul]
private theorem p_unit (x : Curve) (h : x.1 = 1 ∨ x.1 = -1) : prim x := by
  rintro ⟨y,n,hn,rfl⟩
  simp [nsmul_eq_mul] at h
  have hd : (n : ℤ) ∣ (1 : ℤ) := by
    rcases h with h|h
    · exact ⟨y.1,h.symm⟩
    · exact ⟨-y.1,by rw [mul_neg,h]; norm_num⟩
  have := Int.le_of_dvd (by decide : (0:ℤ) < 1) hd
  omega
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448379.main) := by
  rintro ⟨H,P⟩
  exact notspan ((H z).mp ker_z)
