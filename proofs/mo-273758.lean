import OMAStatements.S_mo_273758
import Mathlib

open OMA.S_mo_273758

theorem OMA.solution : type_of% @OMA.S_mo_273758.main := by
  intro A H _ _ _ _ _ π hu
  obtain ⟨v, hv, uniq⟩ := hu
  have hn : CyclicSeparating π (-v) := by
    constructor
    · have he : Set.range (fun a : A => π a (-v)) = Set.range (fun a : A => π a v) := by
        ext y
        constructor <;> rintro ⟨a, rfl⟩ <;> exact ⟨-a, by simp⟩
      change Dense (Set.range (fun a : A => π a (-v)))
      rw [he]
      exact hv.1
    · intro a ha
      exact hv.2 a (by simpa using ha)
  have heq := uniq (-v) hn
  have hz : v = 0 := by
    have hs : (2 : ℂ) • v = 0 := by rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; calc
          v + v = -v + v := congrArg (· + v) heq.symm
          _ = 0 := neg_add_cancel v
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  have h := hv.2 (1 : A) (by simp [hz])
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  apply hx
  simpa using DFunLike.congr_fun h x
