import OMAStatements.S_mo_288993
import Mathlib
open OMA.S_mo_288993
theorem OMA.solution : type_of% @OMA.S_mo_288993.main := by
  intro V _ _ G _ a b
  constructor
  · intro h
    obtain ⟨s, hs, ht⟩ := Finset.mem_biUnion.mp h
    obtain ⟨t, hb, hp⟩ := Finset.mem_image.mp ht
    change (s,t) = (a,b) at hp
    cases hp
    obtain ⟨_, ha, hc⟩ := Finset.mem_filter.mp hs
    obtain ⟨hts, hne, hd⟩ := Finset.mem_filter.mp hb
    have sub := Finset.mem_powerset.mp hts
    refine ⟨ha, hne, hc, hd, Finset.disjoint_left.mpr ?_, ?_⟩
    · intro x hx hy
      exact (Finset.mem_filter.mp (sub hy)).2.1 hx
    · intro x hx y hy
      exact (Finset.mem_filter.mp (sub hy)).2.2 x hx
  · rintro ⟨ha,hb,hc,hd,hdis,hcross⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ha, hc⟩, Finset.mem_image.mpr ⟨b, ?_, rfl⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hb, hd⟩
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hx => Finset.disjoint_left.mp hdis hx hy, fun x hx => hcross x hx y hy⟩
