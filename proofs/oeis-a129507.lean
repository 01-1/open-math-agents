import OMAStatements.S_oeis_a129507
import Mathlib

namespace OMA.S_oeis_a129507

open PowerSeries

lemma vanish (u q D : ℕ → ℚ⟦X⟧) (hu : ∀ k, IsUnit (u k))
    (h : ∀ k, u k * D k = X * (q k * D (k + 1))) : ∀ k, D k = 0 := by
  have key : ∀ m k, (X : ℚ⟦X⟧) ^ m ∣ D k := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      have h1 : (X : ℚ⟦X⟧) ^ (m + 1) ∣ u k * D k := by
        rw [h k, pow_succ']
        exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right (ih (k + 1)) _)
      exact (hu k).dvd_mul_left.1 h1
  intro k
  ext n
  have := X_pow_dvd_iff.1 (key (n + 1) k) n (by omega)
  simpa using this

end OMA.S_oeis_a129507

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a129507.main := by
  intro G invG0 h0' h hi
  have h0 : ∀ k, constantCoeff (G k) = 1 := fun k => by
    have := h0' k
    rwa [coeff_zero_eq_constantCoeff_apply] at this
  have hq : ∀ k, ∃ q : ℚ⟦X⟧, 1 + X - G (k + 1) = X * q := by
    intro k
    exact X_dvd_iff.2 (by simp [h0 (k + 1)])
  choose q hq using hq
  have hu : ∀ k, IsUnit (G (k + 1) + X ^ 2) := by
    intro k
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [h0 (k + 1)]
  have hrel : ∀ k, (G (k + 1) + X ^ 2) * (G (k + 1) - G k) = X * (q k * (G (k + 2) - G (k + 1))) := by
    intro k
    have e1 := h k
    have e2 := h (k + 1)
    have e3 := hq k
    linear_combination (-1 : ℚ⟦X⟧) * e1 + e2 + (G (k + 2) - G (k + 1)) * e3
  have hz := OMA.S_oeis_a129507.vanish (fun k => G (k + 1) + X ^ 2) q (fun k => G (k + 1) - G k) hu hrel
  have hconst : ∀ k, G k = G 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => have := hz k; rw [← ih]; exact (sub_eq_zero.1 this)
  have hG : (G 0 + X ^ 2) * (G 0 - 1) = X * G 0 := by
    have := h 0
    rwa [hconst 1] at this
  have c2 : (C (2 : ℚ) : ℚ⟦X⟧) = 2 := map_ofNat C 2
  have c3 : (C (3 : ℚ) : ℚ⟦X⟧) = 3 := map_ofNat C 3
  have c4 : (C (4 : ℚ) : ℚ⟦X⟧) = 4 := map_ofNat C 4
  have hC : (C (1 / 2 : ℚ) : ℚ⟦X⟧) * C 4 = 2 := by
    rw [← map_mul, show ((1 / 2 : ℚ) * 4) = 2 by norm_num]; exact c2
  have hA : (C (1 / 2 : ℚ) : ℚ⟦X⟧) * (C 4 * X ^ 2 * (1 - invG0)) = 2 * X ^ 2 * (1 - invG0) := by
    linear_combination (X ^ 2 * (1 - invG0)) * hC
  show (1 + X + X ^ 2 - C (1 / 2 : ℚ) * (C 4 * X ^ 2 * (1 - invG0))) ^ 2 = _
  rw [hA, c2, c3]
  linear_combination (-4 * X ^ 2 * invG0 ^ 2) * hG + 4 * X ^ 2 * (G 0 * invG0 + 1 - (1 + X - X ^ 2) * invG0) * hi
