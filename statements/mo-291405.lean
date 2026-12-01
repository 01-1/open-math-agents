import Mathlib
/-! # Tabloid construction of the permutation representation of the hyperoctahedral group
https://mathoverflow.net/questions/291405
-/
namespace OMA.S_mo_291405
abbrev Box {r s : ℕ} (l : Fin r → ℕ) (m : Fin s → ℕ) := (Σ i, Fin (l i)) ⊕ (Σ j, Fin (m j))
abbrev Letter (X : Type) := X × Bool
def flip {X : Type} (x : Letter X) : Letter X := (x.1, !x.2)
def signed (X : Type) : Subgroup (Equiv.Perm (Letter X)) where
  carrier := {g | ∀ x, g (flip x) = flip (g x)}
  one_mem' := by intro x; rfl
  mul_mem' := by intro g h hg hh x; change g (h (flip x)) = _; rw [hh, hg]; rfl
  inv_mem' := by intro g hg x; apply g.injective; simpa using (hg (g.symm x)).symm
-- The two diagrams have different rules for forgetting signs within a row.
def color {r s} {l : Fin r → ℕ} {m : Fin s → ℕ} (x : Letter (Box l m)) : (Fin r × Bool) ⊕ Fin s :=
  match x.1 with
  | .inl a => .inl (a.1,x.2)
  | .inr b => .inr b.1
-- The row subgroup permutes boxes within rows and can flip signs only in mu.
def rows {r s} (l : Fin r → ℕ) (m : Fin s → ℕ) : Subgroup (signed (Box l m)) where
  carrier := {g | ∀ x, color (g.val x) = color x}
  one_mem' := by intro x; rfl
  mul_mem' := by intro g h hg hh x; exact (hg _).trans (hh x)
  inv_mem' := by intro g hg x; exact (by simpa using (hg (g.val.symm x)).symm)
def tab {r s} (l : Fin r → ℕ) (m : Fin s → ℕ) := {f : Letter (Box l m) → (Fin r × Bool) ⊕ Fin s // ∃ g : signed (Box l m), f = color ∘ g.val.symm}
def move {r s} {l : Fin r → ℕ} {m : Fin s → ℕ} (g : signed (Box l m)) (t : tab l m) : tab l m :=
  ⟨t.val ∘ g.val.symm, by obtain ⟨h,hh⟩ := t.property; exact ⟨g*h, by rw [hh]; rfl⟩⟩
-- Coset-basis realization of induction of the trivial complex representation.
theorem main : ∀ (n : ℕ) {r s : ℕ} (l : Fin r → ℕ) (m : Fin s → ℕ),
    0 < n → (∑ i, l i) + (∑ j, m j) = n → Antitone l → Antitone m →
    (∀ i, 0 < l i) → (∀ j, 0 < m j) →
    ∃ e : (signed (Box l m) ⧸ rows l m) ≃ tab l m,
      (∀ (g : signed (Box l m)) q, e (g • q) = move g (e q)) ∧
      ∃ L : ((signed (Box l m) ⧸ rows l m) →₀ ℂ) ≃ₗ[ℂ] (tab l m →₀ ℂ), ∀ q c, L (Finsupp.single q c) = Finsupp.single (e q) c := by sorry
end OMA.S_mo_291405
