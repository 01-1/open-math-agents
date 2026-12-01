import OMAStatements.S_mo_441268
import Mathlib
open OMA.S_mo_441268
theorem OMA.solution : type_of% @OMA.S_mo_441268.main := by
  intro K _ D leib hn C
  rintro ⟨p, pc, comp, add, mul⟩
  classical
  have total (a : K) (x : C) : ∃ u, p a x = some u := by
    cases h : p a x with
    | some u => exact ⟨u,rfl⟩
    | none =>
      obtain ⟨g, -, unique⟩ := comp a x.val
      have allg (v : K) : Agree (p v) (fun t => (p x.val t).bind (p a)) := by
        intro t u w _ hw
        simp [pc, h] at hw
      exact (zero_ne_one ((unique 0 (allg 0)).trans (unique 1 (allg 1)).symm)).elim
  let x : C := ⟨0, map_zero D⟩
  choose f hf using fun a => total a x
  have fixc (c : C) : f c.val = c := Option.some.inj ((hf _).symm.trans (pc c x))
  have d1 : D 1 = 0 := by have := leib 1 1; simp at this; exact this
  let F : K →+* K := {
    toFun := fun a => (f a).val
    map_zero' := congrArg Subtype.val (fixc x)
    map_one' := congrArg Subtype.val (fixc ⟨1,d1⟩)
    map_add' := fun a b => add a b x _ _ _ (hf _) (hf _) (hf _)
    map_mul' := fun a b => mul a b x _ _ _ (hf _) (hf _) (hf _) }
  obtain ⟨a, ha⟩ := hn
  have he : (f a).val = a := F.injective (congrArg Subtype.val (fixc (f a)))
  exact ha (he ▸ (f a).property)
