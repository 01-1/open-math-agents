import OMAStatements.S_mo_250529
import Mathlib

open OMA.S_mo_250529

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250529.main) := by
  intro h
  specialize h 4 2 3 (by norm_num) (by norm_num) (by norm_num) (fun n => if n = 4 then 1 else 0) 0
  have hp : primes 2 3 = {2,3} := by norm_num [primes, interval]; decide
  rw [hp] at h
  simp only [Finset.sum_insert (by decide : (2:ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton] at h
  norm_num [interval,term] at h
  have h48 : Finset.Icc (4:ℕ) 8 = {4,5,6,7,8} := by decide
  have h24 : Finset.Icc (2:ℕ) 4 = {2,3,4} := by decide
  have h22 : Finset.Icc (2:ℕ) 2 = {2} := by decide
  have hf : ({3} : Finset ℕ).filter (fun q => q ∣ 2) = ∅ := by decide
  norm_num [h48,h24,h22,hf,Finset.filter_insert,Finset.sum_insert,Finset.prod_insert,Nat.Coprime] at h
