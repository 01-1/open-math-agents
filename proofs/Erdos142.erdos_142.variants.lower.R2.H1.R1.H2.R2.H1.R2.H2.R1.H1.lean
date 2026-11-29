import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1
import Mathlib

/-!
# Step H1 of the reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1

The colouring (0,0,1,0,0,1,1,2,2,1,2,2) of the residues modulo twelve has no monochromatic
three-term progression with nonzero step (finite check). Writing a natural number in base
twelve and colouring each of its lowest k digits this way gives a colouring with 3^k colours:
equal colours at a, a+t, a+2t force 12 to divide t on the last digit, and after removing that
digit the step t/12 is again the step of a monochromatic progression one level down.
-/

namespace OMA.Helpers

/-- Three colours on Z/12 avoiding monochromatic progressions of nonzero step. -/
def e142Tricolor : ZMod 12 → Fin 3 := ![0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2]

theorem e142Tricolor_noAP : ∀ x s : ZMod 12, e142Tricolor x = e142Tricolor (x + s) →
    e142Tricolor (x + s) = e142Tricolor (x + 2 * s) → s = 0 := by
  unfold e142Tricolor
  decide +kernel

/-- Colour of the last base-twelve digit. -/
def e142Digit (a : ℕ) : Fin 3 := e142Tricolor (a : ZMod 12)

theorem e142Digit_step (a t : ℕ) (h1 : e142Digit a = e142Digit (a + t))
    (h2 : e142Digit (a + t) = e142Digit (a + 2 * t)) : 12 ∣ t := by
  unfold e142Digit at h1 h2
  push_cast at h1 h2
  exact (ZMod.natCast_eq_zero_iff t 12).mp (e142Tricolor_noAP _ _ h1 h2)

/-- Colours of the lowest k base-twelve digits, packed into one value. -/
def e142Code : (k : ℕ) → ℕ → Fin (3 ^ k)
  | 0 => fun _ => ⟨0, by norm_num⟩
  | k + 1 => fun a =>
      Fin.cast (pow_succ 3 k).symm (finProdFinEquiv (e142Code k (a / 12), e142Digit a))

theorem e142Code_split (k x y : ℕ) (h : e142Code (k + 1) x = e142Code (k + 1) y) :
    e142Code k (x / 12) = e142Code k (y / 12) ∧ e142Digit x = e142Digit y := by
  simp only [e142Code] at h
  exact Prod.ext_iff.mp (finProdFinEquiv.injective (Fin.cast_injective _ h))

theorem e142Code_spec (k : ℕ) : ∀ a t : ℕ, e142Code k a = e142Code k (a + t) →
    e142Code k (a + t) = e142Code k (a + 2 * t) → 12 ^ k ∣ t := by
  induction k with
  | zero => intro a t _ _; simp
  | succ k ih =>
    intro a t h1 h2
    obtain ⟨c1, d1⟩ := e142Code_split k _ _ h1
    obtain ⟨c2, d2⟩ := e142Code_split k _ _ h2
    obtain ⟨s, rfl⟩ := e142Digit_step a t d1 d2
    have e1 : (a + 12 * s) / 12 = a / 12 + s := by omega
    have e2 : (a + 2 * (12 * s)) / 12 = a / 12 + 2 * s := by omega
    rw [e1] at c1 c2
    rw [e2] at c2
    obtain ⟨u, rfl⟩ := ih (a / 12) s c1 c2
    exact ⟨u, by ring⟩

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1.H1 := by
  intro k
  exact ⟨OMA.Helpers.e142Code k, OMA.Helpers.e142Code_spec k⟩
-- Re-run after the statement or reduction merged upstream.
