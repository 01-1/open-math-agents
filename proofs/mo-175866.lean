import OMAStatements.S_mo_175866
import Mathlib

open OMA.S_mo_175866

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_175866.main) := by
  intro h
  let P : Matrix (Fin 2) (Fin 3) ℝ := ![![1,-1,0], ![1,1,-2]]
  obtain ⟨L, hL⟩ := h 2 3 (by decide) (by decide) P
  have ha := hL 0 0
  have hb := hL 1 1
  have hc := hL 0 1
  norm_num [cov, mean, P, Fin.sum_univ_succ] at ha hb hc
  rcases hc with hz | hz <;> nlinarith [ha, hb]
