import OMAStatements.S_mo_243842
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_243842.main := by
  constructor
  · intro I hI d
    let s := Set.range d
    have hs : s.Nonempty := Set.range_nonempty d
    refine ⟨sInf s, ?_, ?_⟩
    · intro a ha
      exact Nat.sInf_le ha
    · intro b hb
      exact hb (Nat.sInf_mem hs)
  · intro h
    obtain ⟨p, hp⟩ := h ℕ (fun n => OrderDual.toDual n)
    let k := OrderDual.ofDual p
    have hn := hp.1 (show OrderDual.toDual (k + 1) ∈ Set.range (fun n : ℕ => OrderDual.toDual n) from ⟨k + 1, rfl⟩)
    change k + 1 ≤ k at hn
    omega
