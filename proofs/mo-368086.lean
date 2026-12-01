import OMAStatements.S_mo_368086
import Mathlib
open OMA.S_mo_368086

theorem OMA.solution : type_of% @OMA.S_mo_368086.main := by
  intro H _ G X _ hn q hq R hR p hp ρ
  classical
  let π := QuotientGroup.mk' (Inn H)
  constructor
  · rintro ⟨σ, hσ⟩
    have hs := QuotientGroup.mk'_surjective (Inn H)
    choose A hA using fun x : X => hs (σ (q (FreeGroup.of x)))
    refine ⟨A, ?_, ?_⟩
    · intro x h
      rw [← hp, hA]
      exact DFunLike.congr_fun (DFunLike.congr_fun hσ _) _
    · have he : π.comp (FreeGroup.lift A) = σ.comp q := by
        apply FreeGroup.ext_hom
        intro x
        simpa [π] using hA x
      intro r hr
      apply (QuotientGroup.eq_one_iff _).mp
      change (π.comp (FreeGroup.lift A)) r = 1
      rw [he, MonoidHom.comp_apply]
      have hr' : r ∈ q.ker := hR ▸ Subgroup.subset_normalClosure hr
      rw [show q r = 1 from hr', map_one]
  · rintro ⟨A, hA, hrel⟩
    let f := π.comp (FreeGroup.lift A)
    have hk : q.ker ≤ f.ker := by
      rw [← hR]
      apply Subgroup.normalClosure_le_normal
      intro r hr
      exact (QuotientGroup.eq_one_iff _).mpr (hrel r hr)
    let σ := MonoidHom.liftOfRightInverse q (Function.surjInv hq) (Function.rightInverse_surjInv hq) ⟨f,hk⟩
    have he : σ.comp q = f := by simp [σ]
    refine ⟨σ, ?_⟩
    have hh : (p.comp σ).comp q = ρ.comp q := by
      apply FreeGroup.ext_hom
      intro x
      change p ((σ.comp q) (FreeGroup.of x)) = ρ _
      rw [he]
      ext z
      induction z using QuotientGroup.induction_on with
      | _ h =>
        change p (π (A x)) (Abelianization.of h) = ρ (q (FreeGroup.of x)) (Abelianization.of h)
        exact (hp (A x) h).trans (hA x h)
    ext g : 1
    obtain ⟨w,rfl⟩ := hq g
    exact DFunLike.congr_fun hh w
