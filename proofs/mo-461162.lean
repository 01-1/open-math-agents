import OMAStatements.S_mo_461162
import Mathlib
open CategoryTheory TopCat TopologicalSpace Opposite OMA.S_mo_461162

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461162.main) := by
  intro h
  let X := TopCat.of (Fin 3)
  haveI : DiscreteTopology X := inferInstanceAs (DiscreteTopology (Fin 3))
  let U : Opens X := ⊤
  let F := TopCat.sheafToTypes X (fun _ => Bool)
  obtain ⟨e⟩ := h X F U
  change ((x : U) → Bool) ≃ (Σ x : U, (y : pointOpen X x) → Bool) at e
  let u : U ≃ Fin 3 := ⟨Subtype.val, fun i => ⟨i, by trivial⟩, fun _ => rfl, fun _ => rfl⟩
  letI : Fintype U := Fintype.ofEquiv _ u.symm
  let p (x : U) : pointOpen X x ≃ PUnit.{1} :=
    ⟨fun _ => PUnit.unit, fun _ => ⟨x, rfl⟩, fun y => Subtype.ext (show y.val = x.val from y.property).symm, fun _ => rfl⟩
  letI (x : U) : Fintype (pointOpen X x) := Fintype.ofEquiv _ (p x).symm
  have hu : Fintype.card U = 3 := (Fintype.card_congr u).trans (Fintype.card_fin _)
  have hp (x : U) : Fintype.card (pointOpen X x) = 1 := (Fintype.card_congr (p x)).trans (by simp)
  have he := Fintype.card_congr e
  simp [Fintype.card_fun, Fintype.card_sigma, hp, hu] at he
