import OMAStatements.S_mo_150136
import Mathlib
open FirstOrder FirstOrder.Language
theorem OMA.solution : type_of% @OMA.S_mo_150136.main := by
  classical
  intro L M N _ _ _ _ hM hN h
  let m : L.Term Empty → M := Term.realize default
  let n : L.Term Empty → N := Term.realize default
  have agree (φ : L.Sentence) : φ.Realize M ↔ φ.Realize N := by
    change φ ∈ L.completeTheory M ↔ φ ∈ L.completeTheory N
    rw [show L.completeTheory M = L.completeTheory N from h]
  have eqt (s t : L.Term Empty) : m s = m t ↔ n s = n t := by
    simpa [Sentence.Realize,m,n] using agree (s.equal t)
  choose rep hr using hM
  let f : M → N := fun x => n (rep x)
  have act (t : L.Term Empty) : f (m t) = n t := (eqt _ _).mp (hr _)
  have bij : Function.Bijective f := by
    constructor
    · intro x y e
      exact (hr x).symm.trans (((eqt _ _).mpr e).trans (hr y))
    · intro y
      obtain ⟨t,ht⟩ := hN y
      exact ⟨m t,(act t).trans ht⟩
  refine ⟨{ toEquiv := _root_.Equiv.ofBijective f bij, map_fun' := ?_, map_rel' := ?_ }⟩
  · intro k g x
    have A := act (Term.func g (rep ∘ x))
    simpa [m,n,Function.comp_def,hr,f] using A
  · intro k r x
    have H := agree (r.formula (rep ∘ x))
    simpa [Sentence.Realize,f,n,Function.comp_def,hr] using H.symm
