import OMAStatements.S_mo_130950

-- Problem: groupoids vs. action groupoids (MathOverflow 130950)
-- Disproof via Borovoi's five-object pair groupoid: let Γ = Perm X act on the pair
-- groupoid on a five-element set X. An action-groupoid structure would give a group G
-- acting simply transitively on X whose image is normalized by every permutation of X.
-- The element g with g • 0 = 1 must then commute with the transpositions (2 3) and (3 4),
-- which forces g • 1 = 0 and leaves no possible value for g • 2.

namespace OMA.P130950

open CategoryTheory

universe u

/-- A five-element type in universe `u`. -/
abbrev X5 : Type u := ULift.{u} (Fin 5)

/-- The pair (codiscrete) groupoid on `X5`: exactly one arrow between any two objects. -/
instance pairGroupoid : Groupoid.{u} X5.{u} where
  Hom _ _ := PUnit.{u + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  inv _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

lemma hom_eq {x y : X5.{u}} (a b : x ⟶ y) : a = b :=
  Subsingleton.elim (α := PUnit.{u + 1}) a b

/-- Finite check on the five points. -/
lemma fin_core : ∀ a b : X5.{u},
    Equiv.swap (⟨2⟩ : X5.{u}) ⟨3⟩ a = a → Equiv.swap (⟨3⟩ : X5.{u}) ⟨4⟩ a = a → a ≠ ⟨1⟩ →
    Equiv.swap (⟨3⟩ : X5.{u}) ⟨4⟩ b = b → b ≠ ⟨2⟩ → b ≠ ⟨1⟩ → b ≠ a → False := by
  decide

/-- The combinatorial core: a fixed-point-free injective self-map of a five-element set
with `s 0 = 1` cannot commute with both transpositions `(2 3)` and `(3 4)`. -/
lemma core (s : X5.{u} → X5.{u}) (hinj : Function.Injective s) (hfree : ∀ x, s x ≠ x)
    (h0 : s ⟨0⟩ = ⟨1⟩)
    (c23 : ∀ x, Equiv.swap (⟨2⟩ : X5.{u}) ⟨3⟩ (s x) = s (Equiv.swap (⟨2⟩ : X5.{u}) ⟨3⟩ x))
    (c34 : ∀ x, Equiv.swap (⟨3⟩ : X5.{u}) ⟨4⟩ (s x) = s (Equiv.swap (⟨3⟩ : X5.{u}) ⟨4⟩ x)) :
    False := by
  have f231 : Equiv.swap (⟨2⟩ : X5.{u}) ⟨3⟩ ⟨1⟩ = ⟨1⟩ := by decide
  have f341 : Equiv.swap (⟨3⟩ : X5.{u}) ⟨4⟩ ⟨1⟩ = ⟨1⟩ := by decide
  have f342 : Equiv.swap (⟨3⟩ : X5.{u}) ⟨4⟩ ⟨2⟩ = ⟨2⟩ := by decide
  refine fin_core (s ⟨1⟩) (s ⟨2⟩) ?_ ?_ (hfree _) ?_ (hfree _) ?_ ?_
  · rw [c23, f231]
  · rw [c34, f341]
  · rw [c34, f342]
  · intro h
    exact absurd (hinj (h.trans h0.symm)) (by decide)
  · intro h
    exact absurd (hinj h) (by decide)

end OMA.P130950

open OMA.P130950

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130950.main) := by
  intro h
  obtain ⟨G, hG, a, ρ, e, hcomm, -, -, -⟩ :=
    h (Equiv.Perm X5) X5 ⟨⟨0⟩⟩ (fun _ _ => ⟨PUnit.unit⟩)
      (fun _ _ _ _ => PUnit.unit)
      (fun x y f => heq_of_eq (hom_eq _ f))
      (fun _ _ _ _ _ => HEq.rfl)
      (fun _ _ => rfl)
      (fun _ _ _ _ _ _ => rfl)
  let _ : Group G := hG
  let _ : MulAction G X5 := a
  -- uniqueness of the group element carrying `x` to `y`
  have uniq : ∀ (x y : X5) (g k : G), g • x = y → k • x = y → g = k := by
    intro x y g k hg hk
    have := (e x y).symm.injective (hom_eq ((e x y).symm ⟨g, hg⟩) ((e x y).symm ⟨k, hk⟩))
    exact congrArg Subtype.val this
  obtain ⟨g, hg⟩ := e ⟨0⟩ ⟨1⟩ PUnit.unit
  -- `g` commutes with every permutation fixing `0` and `1`
  have comm : ∀ γ : Equiv.Perm X5, γ ⟨0⟩ = ⟨0⟩ → γ ⟨1⟩ = ⟨1⟩ →
      ∀ x, γ (g • x) = g • γ x := by
    intro γ h0 h1 x
    have hρ : ρ γ g = g := by
      refine uniq ⟨0⟩ ⟨1⟩ _ _ ?_ hg
      have := hcomm γ g ⟨0⟩
      change γ (g • _) = (ρ γ g) • γ _ at this
      rw [hg, h0, h1] at this
      exact this.symm
    have := hcomm γ g x
    change γ (g • x) = (ρ γ g) • γ x at this
    rw [hρ] at this
    exact this
  refine core (fun x => g • x) (MulAction.injective g) ?_ hg ?_ ?_
  · intro x hx
    have h1 : g = 1 := uniq x x g 1 hx (one_smul G x)
    rw [h1, one_smul] at hg
    exact absurd hg (by decide)
  · exact comm _ (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
      (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
  · exact comm _ (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
      (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
