import OMAStatements.S_mo_429191
import Mathlib
open CategoryTheory OMA.S_mo_429191

theorem OMA.solution : type_of% @OMA.S_mo_429191.main := by
  intro C inst X
  let e : Sieve X ↪ Set (Incoming C X) :=
    { toFun := fun S a => S a.2
      inj' := by
        intro S T h
        ext Y f
        exact Iff.of_eq (congrFun h (⟨Y, f⟩ : Incoming C X)) }
  refine ⟨e, fun _ _ _ => Iff.rfl, ?_⟩
  ext A
  constructor
  · rintro ⟨S, rfl⟩ Y Z f g hf
    exact S.downward_closed hf g
  · intro h
    let S : Sieve X :=
      { arrows := fun {Y} f => (⟨Y, f⟩ : Incoming C X) ∈ A
        downward_closed := fun hf g => h _ _ _ g hf }
    exact ⟨S, rfl⟩
