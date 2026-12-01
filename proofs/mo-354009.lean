import OMAStatements.S_mo_354009
import Mathlib
open OMA.S_mo_354009

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354009.main) := by
  intro h
  let M := ModuleCat.of ℚ (ℚ × ℚ)
  let N := ModuleCat.of ℚ ℚ
  let C : ModuleCat.{0} ℚ → Prop := fun X => Module.Finite ℚ X ∧ Even (Module.finrank ℚ X)
  have hc : AdditiveClass C := by
    refine ⟨fun X hx => hx.1, ?_, ?_, ?_⟩
    · intro X Y hx e
      let _ : Module.Finite ℚ X := hx.1
      exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, e.finrank_eq ▸ hx.2⟩
    · intro X hX
      exact ⟨inferInstance, by rw [Module.finrank_eq_zero_of_subsingleton ℚ X]; exact Even.zero⟩
    · intro X Y hx hy
      let _ : Module.Finite ℚ X := hx.1
      let _ : Module.Finite ℚ Y := hy.1
      change Module.Finite ℚ (Prod X Y) ∧ Even (Module.finrank ℚ (Prod X Y))
      exact ⟨inferInstance, by rw [Module.finrank_prod]; exact hx.2.add hy.2⟩
  have hm : C M := by
    change Module.Finite ℚ (ℚ × ℚ) ∧ Even (Module.finrank ℚ (ℚ × ℚ))
    exact ⟨inferInstance, by simp [Module.finrank_prod]⟩
  have hs : InAdd M N := by
    let e := LinearEquiv.funUnique (Fin 1) ℚ (ℚ × ℚ)
    refine ⟨1, e.symm.toLinearMap.comp (LinearMap.inl ℚ ℚ ℚ), (LinearMap.fst ℚ ℚ ℚ).comp e.toLinearMap, ?_⟩
    apply LinearMap.ext
    intro x
    simp [LinearMap.comp_apply]
    rfl
  have hn := ((h ℚ ℚ M N hm.1 (by change Module.Finite ℚ ℚ; infer_instance)).mp hs C hc hm).2
  change Even (Module.finrank ℚ ℚ) at hn
  simp at hn
