import OMAStatements.S_mo_340111
import Mathlib
open CategoryTheory OMA.S_mo_340111
private def J : GrothendieckTopology ℕ where
  sieves X := {S | S (homOfLE (Nat.zero_le X))}
  top_mem' _ := trivial
  pullback_stable' := by
    intro X Y S f h
    exact h
  transitive' := by
    intro X S h R k
    exact @k 0 (homOfLE (Nat.zero_le X)) h
private def S : Sieve (1 : ℕ) where
  arrows := fun {Y} _ => Y ≤ 0
  downward_closed := by intro Y Z f h g; exact le_trans (leOfHom g) h
private def d : Desc 1 (0 : ℕ) S := Discrete.mk ⟨fun _ _ h => homOfLE h, by
  intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e
  exact @Subsingleton.elim (Z ⟶ (0 : ℕ)) inferInstance _ _⟩
private theorem cover : S ∈ J 1 := by change (0 : ℕ) ≤ 0; rfl
theorem OMA.solution : type_of% @OMA.S_mo_340111.main := by
  refine ⟨ℕ, inferInstance, J, 0, ?_, ?_⟩
  · intro h
    obtain ⟨t, _⟩ := h S cover d.as.val d.as.property
    exact Nat.not_succ_le_zero 0 (leOfHom t)
  · intro h
    letI := h 1 S cover
    exact Nat.not_succ_le_zero 0 (leOfHom (((comparison 1 0 S).objPreimage d).as))
