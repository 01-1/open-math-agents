import OMAStatements.S_mo_291405
import Mathlib
open OMA.S_mo_291405
 theorem OMA.solution : type_of% @OMA.S_mo_291405.main := by
  classical
  intro n r s l m hn hsum hanti₁ hanti₂ hl hm
  let F (g : signed (Box l m)) : tab l m := ⟨_, g, rfl⟩
  have key (a b : signed (Box l m)) : F a = F b ↔ a⁻¹*b ∈ rows l m := by
    constructor
    · intro h x
      have hh := congrFun (congrArg Subtype.val h) (b.val x)
      change color (a.val.symm (b.val x)) = color (b.val.symm (b.val x)) at hh
      simpa using hh
    · intro h
      apply Subtype.ext
      funext x
      have hh := h (b.val.symm x)
      change color (a.val.symm (b.val (b.val.symm x))) = color (b.val.symm x) at hh
      simpa [F] using hh
  let f : (signed (Box l m) ⧸ rows l m) → tab l m := Quotient.lift F (fun a b hab => (key a b).2 ((QuotientGroup.leftRel_apply).mp hab))
  have inj : Function.Injective f := by
    intro x y
    induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
        intro h; apply Quotient.sound; exact QuotientGroup.leftRel_apply.mpr ((key a b).1 h)
  have sur : Function.Surjective f := by
    rintro ⟨t,g,rfl⟩; exact ⟨⟦g⟧, rfl⟩
  let e := Equiv.ofBijective f ⟨inj,sur⟩
  refine ⟨e, ?_, Finsupp.domLCongr e, ?_⟩
  · intro g q; induction q using Quotient.inductionOn with | _ a => rfl
  · intro q c; simp
