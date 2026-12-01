import OMAStatements.S_mo_498332
import Mathlib
open CategoryTheory OMA.S_mo_498332

theorem OMA.solution : type_of% @OMA.S_mo_498332.main := by
  intro C D _ _ sk _ L
  constructor
  · rintro ⟨R, ⟨a⟩⟩ Y
    have hb : ∀ A, Function.Bijective (fun f : A ⟶ R.obj Y => L.map f ≫ a.counit.app Y) := fun A => (a.homEquiv A Y).symm.bijective
    refine ⟨R.obj Y, ⟨_, hb⟩, ?_⟩
    rintro X ⟨e, he⟩
    obtain ⟨f, hf⟩ := (hb X).surjective e
    obtain ⟨g, hg⟩ := (he (R.obj Y)).surjective (a.counit.app Y)
    change L.map f ≫ a.counit.app Y = e at hf
    change L.map g ≫ e = a.counit.app Y at hg
    apply sk
    refine ⟨⟨f, g, ?_, ?_⟩⟩
    · apply (he X).injective
      simp [Functor.map_comp, Category.assoc, hg, hf]
    · apply (hb _).injective
      simp [Functor.map_comp, Category.assoc, hf, hg]
  · intro h
    classical
    choose R hR using fun Y => (h Y).exists
    choose e he using hR
    let b := fun A Y => (Equiv.ofBijective _ (he Y A)).symm
    have hn : ∀ A' A Y (f : A' ⟶ A) (g : L.obj A ⟶ Y), b A' Y (L.map f ≫ g) = f ≫ b A Y g := by
      intro A' A Y f g
      apply (b A' Y).symm.injective
      rw [Equiv.symm_apply_apply]
      change _ = L.map (f ≫ _) ≫ e Y
      rw [Functor.map_comp, Category.assoc]
      exact congrArg (L.map f ≫ ·) ((b A Y).symm_apply_apply g).symm
    refine ⟨Adjunction.rightAdjointOfEquiv b hn, ⟨?_⟩⟩
    exact?
