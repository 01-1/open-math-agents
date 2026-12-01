import OMAStatements.S_mo_419317
import Mathlib
open CategoryTheory HomologicalComplex

theorem OMA.solution : type_of% @OMA.S_mo_419317.main := by
  intro A instA ab K L src tgt e
  choose r hr using src
  choose s hs using tgt
  let f : K ⟶ L := {
    f := fun i => r i ≫ K.homologyπ i ≫ (e i).hom ≫ s i ≫ L.iCycles i
    comm' := by
      intro i j hij
      rw [← K.toCycles_i i j]
      simp only [Category.assoc, reassoc_of% (hr j), Category.id_comp]
      simp }
  have h (i : ℤ) : homologyMap f i = (e i).hom := by
    have hc : cyclesMap f i = K.homologyπ i ≫ (e i).hom ≫ s i := by
      apply (cancel_mono (L.iCycles i)).1
      rw [cyclesMap_i]
      simp [f, reassoc_of% (hr i)]
    apply (cancel_epi (K.homologyπ i)).1
    rw [homologyπ_naturality, hc]
    simp [hs]
  refine ⟨f, ?_, h⟩
  constructor
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, h]
  infer_instance
