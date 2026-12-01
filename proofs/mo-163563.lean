import OMAStatements.S_mo_163563
import Mathlib

open OMA.S_mo_163563

theorem OMA.solution : type_of% @OMA.S_mo_163563.main := by
  intro G K _ _ _ _ _
  constructor
  · refine ⟨fun s => (s.card : K), ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro s t h
      simp [Finset.card_union_of_disjoint h]
    · simp
    · intro s
      exact?
  · intro μ hμ
    obtain ⟨_, h1, _, hinv, _⟩ := hμ
    have hatom (g : G) : μ {g} = 1 := by
      simpa using (hinv g {1}).trans h1
    constructor
    · intro h
      apply Set.finite_univ_iff.mp
      exact (h 1 zero_lt_one).subset (by intro x _; change 1 ≤ ‖μ {x}‖; simp [hatom])
    · intro h ε _
      exact Set.toFinite _
