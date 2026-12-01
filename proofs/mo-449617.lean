import OMAStatements.S_mo_449617
import Mathlib
open OMA.S_mo_449617
namespace Witness449617
private def canonical (k m : ℕ) : Val k m where
  holds x t := match x with
    | .root => False
    | .mid b => b t = true
    | .upper _ _ => True
  persist := by
    intro x y t h hx
    rcases h with rfl | h
    · exact hx
    · cases x <;> cases y <;> simp_all [level] <;> omega
private def blank (k m : ℕ) : Val k m where
  holds _ _ := False
  persist _ _ _ _ h := h
end Witness449617
open Witness449617
 theorem OMA.solution : type_of% @OMA.S_mo_449617.main := by
  intro k m hk hm
  let t : Fin m := ⟨0, hm⟩
  let a : Formula m := .imp (.imp (.atom t) .bot) .bot
  refine ⟨a, canonical k m, ?_, ?_, ?_⟩
  · intro h
    have hh := h (blank k m) .root
    exact hh .root (Or.inl rfl) (by intro y _ hy; exact hy)
  · intro x y _ hn
    cases y with
    | root => exact hn (.upper ⟨0,hk⟩ false) (Or.inr (by simp [level])) trivial
    | mid b => exact hn (.upper ⟨0,hk⟩ false) (Or.inr hk) trivial
    | upper i j => exact hn (.upper i j) (Or.inl rfl) trivial
  · intro x y h
    obtain ⟨t, ht⟩ : ∃ t, x t ≠ y t := by
      by_contra! hc
      exact h (funext hc)
    refine ⟨t, ?_⟩
    change (x t = true ↔ ¬ y t = true)
    cases hx : x t <;> cases hy : y t <;> simp_all
