import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R1
import Mathlib

/-!
# Bohr sets contain long progressions through zero (step `H3`)

For `Λ ⊆ ZMod p` and `(4M)^|Λ| < p` there is `q ≠ 0` with `cos (2π (j q γ).val / p) ≥ 0` for all `j ≤ M`,
`γ ∈ Λ`.

Proof. Cut `[0, p)` into `4M` boxes `{a : ⌊4M a / p⌋ = t}`. By pigeonhole two residues `d₁ ≠ d₂` have every
`γ d₁`, `γ d₂` (`γ ∈ Λ`) in the same box, so `q = d₁ - d₂ ≠ 0` has `γ q = ± r` with `4M r < p` (`dirichlet`).
Then `j q γ = ± j r` with `4 j r < p`, and the cosine of an angle in `[0, π/2]` (or `2π` minus it) is
nonnegative.
-/

namespace E142BohrAP

variable {p : ℕ} [Fact p.Prime]

lemma box_close (a b L n : ℕ) (hn : 0 < n) (_hab : b ≤ a) (h : a * L / n = b * L / n) :
    (a - b) * L < n := by
  have h1 : a * L < n * (a * L / n) + n := by
    have h0 := Nat.lt_mul_div_succ (a * L) hn
    rwa [mul_add, mul_one] at h0
  have h2 : n * (b * L / n) ≤ b * L := Nat.mul_div_le _ _
  rw [h] at h1
  rw [Nat.sub_mul]
  omega

/-- Simultaneous approximation by pigeonhole. -/
lemma dirichlet (m L : ℕ) (ξ : Fin m → ZMod p) (hL : 0 < L) (hp : L ^ m < p) :
    ∃ d : ZMod p, d ≠ 0 ∧ ∀ i, ∃ r : ℕ, r * L < p ∧
      (ξ i * d = (r : ZMod p) ∨ ξ i * d = -(r : ZMod p)) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hlt : ∀ (d : ZMod p) (i : Fin m), (ξ i * d).val * L / p < L := by
    intro d i
    rw [Nat.div_lt_iff_lt_mul hp0]
    have hv := ZMod.val_lt (ξ i * d)
    nlinarith
  obtain ⟨φ, hφ⟩ : ∃ φ : ZMod p → (Fin m → Fin L),
      ∀ d i, ((φ d i : Fin L) : ℕ) = (ξ i * d).val * L / p :=
    ⟨fun d i => ⟨(ξ i * d).val * L / p, hlt d i⟩, fun _ _ => rfl⟩
  have hcard : Fintype.card (Fin m → Fin L) < Fintype.card (ZMod p) := by
    simpa [ZMod.card] using hp
  obtain ⟨d₁, d₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  have hcoord : ∀ i, (ξ i * d₁).val * L / p = (ξ i * d₂).val * L / p := by
    intro i
    rw [← hφ d₁ i, ← hφ d₂ i, heq]
  have key : ∀ (u v : ZMod p), u.val * L / p = v.val * L / p → v.val ≤ u.val →
      ∃ r : ℕ, r * L < p ∧ u - v = (r : ZMod p) := by
    intro u v h hle
    refine ⟨u.val - v.val, box_close _ _ L p hp0 hle h, ?_⟩
    rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  refine ⟨d₁ - d₂, sub_ne_zero.mpr hne, fun i => ?_⟩
  rw [mul_sub]
  rcases le_total (ξ i * d₂).val (ξ i * d₁).val with hle | hle
  · obtain ⟨r, hr, he⟩ := key _ _ (hcoord i) hle
    exact ⟨r, hr, Or.inl he⟩
  · obtain ⟨r, hr, he⟩ := key _ _ (hcoord i).symm hle
    refine ⟨r, hr, Or.inr ?_⟩
    rw [← he, neg_sub]

/-- The cosine at a residue `± s` with `4 s < p` is nonnegative. -/
lemma cos_nonneg_of_small (z : ZMod p) (s : ℕ) (hs : 4 * s < p)
    (hz : z = (s : ZMod p) ∨ z = -(s : ZMod p)) :
    0 ≤ Real.cos (2 * Real.pi * ((z.val : ℕ) : ℝ) / (p : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsp : s < p := by omega
  have hval : ((s : ZMod p)).val = s := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hsp]
  have hcos : 0 ≤ Real.cos (2 * Real.pi * (s : ℝ) / (p : ℝ)) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · have h0 : 0 ≤ 2 * Real.pi * (s : ℝ) / (p : ℝ) := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_iff₀ hp0]
      have h4 : (4 * s : ℝ) ≤ p := by exact_mod_cast hs.le
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h4)]
  rcases hz with rfl | rfl
  · rw [hval]
    exact hcos
  · by_cases h0 : s = 0
    · subst h0
      simp
    · have hneg : (-(s : ZMod p)).val = p - s := by
        rw [ZMod.neg_val', hval, Nat.mod_eq_of_lt (by omega)]
      rw [hneg, Nat.cast_sub hsp.le]
      have harg : 2 * Real.pi * ((p : ℝ) - (s : ℝ)) / (p : ℝ) =
          2 * Real.pi - 2 * Real.pi * (s : ℝ) / (p : ℝ) := by
        field_simp
      rw [harg, Real.cos_two_pi_sub]
      exact hcos

theorem h3_main : ∀ (p : ℕ) [Fact p.Prime] (Λ : Finset (ZMod p)) (M : ℕ),
    1 ≤ M → ((4 * M : ℕ) : ℝ) ^ Λ.card < (p : ℝ) →
    ∃ q : ZMod p, q ≠ 0 ∧
      ∀ j : ℕ, j ≤ M → ∀ γ ∈ Λ,
        0 ≤ Real.cos (2 * Real.pi * ((((j : ZMod p) * q * γ).val : ℕ) : ℝ) / (p : ℝ)) := by
  intro p _ Λ M hM hlt
  have hlt' : (4 * M) ^ Λ.card < p := by exact_mod_cast hlt
  obtain ⟨d, hd, hall⟩ := dirichlet Λ.card (4 * M)
    (fun i => ((Λ.equivFin.symm i : Λ) : ZMod p)) (by omega) hlt'
  refine ⟨d, hd, fun j hj γ hγ => ?_⟩
  obtain ⟨r, hr, hrd⟩ := hall (Λ.equivFin ⟨γ, hγ⟩)
  simp only [Equiv.symm_apply_apply] at hrd
  have hsmall : 4 * (j * r) < p := by
    calc 4 * (j * r) ≤ 4 * (M * r) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right r hj)
      _ = r * (4 * M) := by ring
      _ < p := hr
  have hre : (j : ZMod p) * d * γ = (j : ZMod p) * (γ * d) := by ring
  refine cos_nonneg_of_small _ (j * r) hsmall ?_
  rcases hrd with h | h
  · left
    rw [hre, h]
    push_cast
    ring
  · right
    rw [hre, h]
    push_cast
    ring

end E142BohrAP

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R1.H3 :=
  E142BohrAP.h3_main
