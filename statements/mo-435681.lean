import Mathlib
/-! # Explicit cochain for Shapiro's lemma with trivial coefficients
https://mathoverflow.net/questions/435681

Use a left transversal normalized at the identity coset. Evaluation there after
restriction to H is the degree-one Shapiro map in the reverse direction.
-/
namespace OMA.S_mo_435681

def factor {G : Type*} [Group G] (H : Subgroup G) (s : G ⧸ H → G)
    (hs : ∀ x, QuotientGroup.mk (s x) = x) (g : G) (x : G ⧸ H) : H :=
  ⟨(s x)⁻¹ * (g * s (g⁻¹ • x)), QuotientGroup.eq.mp (by
    rw [hs x]
    change x = g • (QuotientGroup.mk (s (g⁻¹ • x)) : G ⧸ H)
    rw [hs]; simp)⟩

theorem main : ∀ {G : Type*} [Group G] (H : Subgroup G), H.FiniteIndex →
    (c : H → ℤ) → (∀ a b, c (a*b) = c a + c b) →
    ∀ (s : G ⧸ H → G) (hs : ∀ x, QuotientGroup.mk (s x) = x),
    s (QuotientGroup.mk (1 : G)) = 1 →
    let C := fun g x => c (factor H s hs g x)
    (∀ g k x, C (g*k) x = C g x + C k (g⁻¹ • x)) ∧
    (∀ h : H, C (h : G) (QuotientGroup.mk (1 : G)) = c h) := by sorry
end OMA.S_mo_435681
