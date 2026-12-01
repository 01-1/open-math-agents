import OMAStatements.S_mo_324179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324179.main := by
  intro X Y _ _ f hf _ hs n hX k U hU hcov
  obtain ⟨s, hsc, hsf⟩ := hs
  obtain ⟨l, V, hV, hc, hr, hm⟩ := hX k (fun i => f ⁻¹' U i)
    (fun i => (hU i).preimage hf) (fun x => hcov (f x))
  refine ⟨l, fun j => s ⁻¹' V j, fun j => (hV j).preimage hsc,
    fun y => hc (s y), ?_, fun y => hm (s y)⟩
  intro j
  obtain ⟨i, hi⟩ := hr j
  refine ⟨i, ?_⟩
  intro y hy
  have h : f (s y) ∈ U i := hi hy
  rwa [hsf y] at h
