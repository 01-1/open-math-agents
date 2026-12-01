import OMAStatements.S_mo_392570
import Mathlib
open OMA.S_mo_392570

private theorem fiveT0 : T0Space Five := by
  constructor
  intro x y h
  let N (p : Five) : Set Five := {q | p = q ∨ step p q}
  have ho (p : Five) : IsOpen (N p) := by
    intro s t r hs
    change p = s ∨ step p s at hs
    change p = t ∨ step p t
    rcases hs with rfl | i
    · exact Or.inr r
    · unfold step at i r
      grind
  have hx := (h.mem_open_iff (ho x)).mp (show x ∈ N x from Or.inl rfl)
  have hy := (h.mem_open_iff (ho y)).mpr (show y ∈ N y from Or.inl rfl)
  change x = y ∨ step x y at hx
  change y = x ∨ step y x at hy
  unfold step at hx hy
  grind

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392570.main) := by
  intro claim
  let f : ℝ × Bool → ℝ := Prod.fst
  letI : TopologicalSpace (ℝ × Bool) := TopologicalSpace.induced f inferInstance
  let s : ℝ → ℝ × Bool := fun t => (t,false)
  have hs : Continuous s := continuous_induced_rng.mpr (show Continuous (id : ℝ → ℝ) from continuous_id)
  letI : T0Space Five := fiveT0
  have H := (claim _ _ f continuous_induced_dom).2 (by
    intro u v hu hv comm
    refine ⟨u ∘ s, hu.comp hs, ?_, ?_⟩
    · funext p
      have hi : Inseparable (s (f p)) p := (Topology.IsInducing.induced f).inseparable_iff.mp Inseparable.rfl
      exact inseparable_iff_eq.mp (hi.map hu)
    · funext t
      exact congrFun comm (s t))
  have he := H.toIsEmbedding.injective (show f (0,true) = f (0,false) from rfl)
  exact Bool.noConfusion (congrArg Prod.snd he)
