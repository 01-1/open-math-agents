import OMAStatements.S_mo_438314
import Mathlib
universe u
theorem OMA.solution : type_of% @OMA.S_mo_438314.main := by
  intro M inst
  classical
  constructor
  · rintro ⟨ι, f, hf⟩
    let c : ι → (M →+ ℕ) := fun i => (Finsupp.applyAddHom i).comp f
    refine ⟨Set.range c, ?_, ?_⟩
    · intro x y h
      apply hf
      apply Finsupp.ext
      intro i
      exact h (c i) ⟨i, rfl⟩
    · intro x
      apply ((f x).finite_support.image c).subset
      rintro h ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
  · rintro ⟨S, hsep, hfin⟩
    have hs (x : M) : (Function.support (fun h : S => h.val x)).Finite := by
      have ht := (hfin x).preimage (f := fun h : S => h.val) (by
        intro a ha b hb hab
        exact Subtype.ext hab)
      exact ht.subset (by intro h hh; exact ⟨h.property, hh⟩)
    let f : M →+ (S →₀ ℕ) :=
      { toFun := fun x => Finsupp.ofSupportFinite (fun h : S => h.val x) (hs x)
        map_zero' := by
          ext h
          exact h.val.map_zero
        map_add' := by
          intro x y
          ext h
          exact h.val.map_add x y }
    refine ⟨S, f, ?_⟩
    intro x y hxy
    apply hsep x y
    intro h hh
    exact congrArg (fun v : S →₀ ℕ => v ⟨h, hh⟩) hxy
