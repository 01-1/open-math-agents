import Mathlib

/-! # Probability that a graph and its complement are connected
https://mathoverflow.net/questions/389701

For the uniform distribution on labeled simple graphs, the joint probability
is exactly twice the usual connectivity probability minus one.
-/
namespace OMA.S_mo_389701

noncomputable def event {n : ℕ} (P : SimpleGraph (Fin n) → Prop) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter P

noncomputable def probability (n : ℕ) (P : SimpleGraph (Fin n) → Prop) : ℚ :=
  ((event P).card : ℚ) / Fintype.card (SimpleGraph (Fin n))

theorem main : ∀ n : ℕ, 0 < n →
    probability n (fun G => G.Connected ∧ Gᶜ.Connected) =
      2 * probability n (fun G => G.Connected) - 1 := by sorry

end OMA.S_mo_389701
