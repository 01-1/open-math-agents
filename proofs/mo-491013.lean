import OMAStatements.S_mo_491013
import Mathlib
open OMA.S_mo_491013

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491013.main) := by
  intro h
  obtain ⟨F, hi, _⟩ := h 4 1 (by decide) (by decide)
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  simpa [H, W, Module.End, Module.finrank_linearMap, Module.finrank_pi, Fintype.card_perm, Nat.factorial] using hd
