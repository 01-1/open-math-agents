import OMAStatements.S_mo_290942
import Mathlib
open OMA.S_mo_290942

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290942.main) := by
  intro H
  obtain ⟨h, nat, _, bot, top, _⟩ := H 1 0 1 (by decide)
  let x : Sim 1 1 := OrderHom.const _ 0
  let t : Sim 1 1 := OrderHom.id
  have ends (b : Ord 1) : h 1 x t b = h 0 (OrderHom.const _ 0) (OrderHom.const _ b) 0 := by
    have e := nat 1 0 (OrderHom.const _ b) x t
    exact (congrArg (fun f : Sim 0 2 => f 0) e).symm
  have le := (h 1 x t).monotone (show (0 : Ord 1) ≤ 1 by decide)
  rw [ends 0, ends 1, bot, top] at le
  exact (by decide : ¬ (face (0 : Ord 2) (0 : Ord 1) ≤ face (1 : Ord 2) (0 : Ord 1))) le
