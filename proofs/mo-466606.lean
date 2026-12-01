import OMAStatements.S_mo_466606
import Mathlib

open OMA.S_mo_466606

theorem OMA.solution : type_of% @OMA.S_mo_466606.main := by
  intro S _ E V ind coll unions next stage
  have cover : ∀ x, ∃ a, ord E a ∧ E x (V a) := by
    apply ind
    intro x ih
    obtain ⟨c, hc, hc'⟩ := coll (fun y b => ord E b ∧ E y (V b)) x ih
    obtain ⟨u, hu⟩ := unions c
    have oc : ∀ b, E b c → ord E b := by
      intro b hb
      obtain ⟨_, _, ho, _⟩ := hc' b hb
      exact ho
    have ou : ord E u := by
      constructor
      · intro z hz w hw
        obtain ⟨b, hb, hz'⟩ := (hu z).mp hz
        exact (hu w).mpr ⟨b, hb, (oc b hb).1 z hz' w hw⟩
      · intro z hz
        obtain ⟨b, hb, hz'⟩ := (hu z).mp hz
        exact (oc b hb).2 z hz'
    obtain ⟨s, os, hus⟩ := next u ou
    refine ⟨s, os, (stage s os x).mpr ⟨u, hus, ?_⟩⟩
    intro y hy
    obtain ⟨b, hb, ob, hyb⟩ := hc y hy
    obtain ⟨d, hd, hsub⟩ := (stage b ob y).mp hyb
    exact (stage u ou y).mpr ⟨d, (hu d).mpr ⟨b, hb, hd⟩, hsub⟩
  apply Set.ext
  intro x
  constructor
  · exact fun _ => cover x
  · rintro ⟨a, _, hx⟩
    exact ⟨V a, hx⟩
