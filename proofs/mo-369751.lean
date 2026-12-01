import OMAStatements.S_mo_369751
import Mathlib
open OMA.S_mo_369751

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369751.main) := by
  intro h
  obtain ⟨e, he, _hsym, _hint⟩ := h 12 (by decide)
  let s : Opens 12 := ⟨Nat.primeFactors 2, 2, by decide, rfl⟩
  have hsval : s.val = Nat.primeFactors 2 := rfl
  have hv : radSet s.val = 2 := by
    rw [hsval]
    norm_num [radSet, Nat.primeFactors]
  have hc := (e s).property.2
  rw [he s, hv] at hc
  norm_num at hc
