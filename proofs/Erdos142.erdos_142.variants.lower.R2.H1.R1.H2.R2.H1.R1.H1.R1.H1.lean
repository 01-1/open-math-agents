import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1
import Mathlib

namespace E142W

open Erdos142 Filter Real

lemma roth_le_r (L : ℕ) : rothNumberNat L ≤ r 4 L := by
  obtain ⟨t, ht, hcard, hfree⟩ := rothNumberNat_spec L
  have hS : t.image (· + 1) ⊆ Finset.Icc 1 L := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp (ht hy)
    simp only [Finset.mem_Icc]; omega
  have hSc : (t.image (· + 1)).card = t.card :=
    Finset.card_image_of_injective _ (add_left_injective 1)
  have hfS : ((t.image (· + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞) := by
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by norm_num)
    rintro ⟨a, d, hd, hmem⟩
    have h0 := hmem 0 (by norm_num)
    have h1 := hmem 1 (by norm_num)
    have h2 := hmem 2 (by norm_num)
    simp only [Finset.mem_image] at h0 h1 h2
    obtain ⟨x0, hx0, e0⟩ := h0
    obtain ⟨x1, hx1, e1⟩ := h1
    obtain ⟨x2, hx2, e2⟩ := h2
    have := threeAPFree_iff_eq_right.mp hfree (Finset.mem_coe.mpr hx0)
      (Finset.mem_coe.mpr hx1) (Finset.mem_coe.mpr hx2) (by omega)
    omega
  have := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hS hfS
  rw [← hcard, ← hSc]; exact this

lemma eventually_sq : ∀ᶠ L : ℕ in atTop, 4 * L < (rothNumberNat L) ^ 2 := by
  rw [Filter.eventually_atTop]
  refine ⟨⌈exp 81⌉₊, fun L hL => ?_⟩
  have hL' : exp 81 ≤ (L : ℝ) := Nat.ceil_le.mp hL
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (exp_pos _) hL'
  have hlog : 81 ≤ log L := by
    rw [← log_exp 81]; exact log_le_log (exp_pos _) hL'
  have hs : 9 ≤ √(log L) := by
    rw [show (9 : ℝ) = √81 by
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hlog
  have hss : √(log L) ^ 2 = log L := sq_sqrt (by linarith)
  have hB := Behrend.roth_lower_bound (N := L)
  have hexp : 4 < exp (log L - 8 * √(log L)) := by
    have h1 : log L - 8 * √(log L) ≥ 9 := by nlinarith
    have h2 := add_one_le_exp (log L - 8 * √(log L))
    linarith
  have e1 : exp (log L - 8 * √(log L)) =
      (L : ℝ) * exp (-4 * √(log L)) * exp (-4 * √(log L)) := by
    rw [show log L - 8 * √(log L) = log L + (-4 * √(log L)) + (-4 * √(log L)) by ring,
      exp_add, exp_add, exp_log hLpos]
  have hm0 : 0 ≤ (L : ℝ) * exp (-4 * √(log L)) := by positivity
  have hR : ((L : ℝ) * exp (-4 * √(log L))) ^ 2 ≤ (rothNumberNat L : ℝ) ^ 2 :=
    pow_le_pow_left₀ hm0 hB 2
  have hfin : (4 * L : ℝ) < (rothNumberNat L : ℝ) ^ 2 := by
    have : ((L : ℝ) * exp (-4 * √(log L))) ^ 2 = L * exp (log L - 8 * √(log L)) := by
      rw [e1]; ring
    nlinarith
  exact_mod_cast hfin

lemma free_union (L : ℕ) (X E : Finset ℕ) (hX : X ⊆ Finset.Icc 1 L)
    (hE : E ⊆ Finset.Icc 1 L)
    (hXf : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ X)
    (hEf : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ E) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ X ∪ E.image (· + 3 * L) := by
  rintro ⟨a, d, hd, hmem⟩
  have key : ∀ i < 4, (a + i * d ∈ X ∧ a + i * d ≤ L) ∨
      (a + i * d - 3 * L ∈ E ∧ 3 * L < a + i * d ∧ a + i * d ≤ 4 * L) := by
    intro i hi
    rcases Finset.mem_union.mp (hmem i hi) with h | h
    · left; exact ⟨h, (Finset.mem_Icc.mp (hX h)).2⟩
    · right
      obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp h
      have := Finset.mem_Icc.mp (hE hy)
      refine ⟨?_, ?_, ?_⟩
      · rw [← hye, Nat.add_sub_cancel]; exact hy
      · omega
      · omega
  have hle : ∀ i < 4, i * d ≤ 3 * d := fun i hi => Nat.mul_le_mul_right d (by omega)
  have k0 := key 0 (by norm_num)
  have k1 := key 1 (by norm_num)
  have k2 := key 2 (by norm_num)
  have k3 := key 3 (by norm_num)
  simp only [zero_mul, add_zero, one_mul] at k0 k1
  by_cases hA : a + 3 * d ≤ L
  · exact hXf ⟨a, d, hd, fun i hi =>
      ((key i hi).resolve_right (by have := hle i hi; omega)).1⟩
  by_cases hB : 3 * L < a
  · refine hEf ⟨a - 3 * L, d, hd, fun i hi => ?_⟩
    have h := ((key i hi).resolve_left (by have := Nat.zero_le (i * d); omega)).1
    have e : a - 3 * L + i * d = a + i * d - 3 * L := by omega
    rw [e]; exact h
  · exfalso
    omega

end E142W

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1.H1
  filter_upwards [E142W.eventually_sq] with L hL
  intro X hX hXf
  obtain ⟨E, hE, hEf, hEc⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2.extremizer (k := 4) (by norm_num) L
  have hXf' : (X : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞) := by exact_mod_cast hXf
  have hdisj : Disjoint X (E.image (· + 3 * L)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have h1 := Finset.mem_Icc.mp (hX hx)
    have h2 := Finset.mem_Icc.mp (hE hy)
    omega
  have hcard : (X ∪ E.image (· + 3 * L)).card = X.card + Erdos142.r 4 L := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_left_injective (3 * L)), hEc]
  have hfree : ((X ∪ E.image (· + 3 * L) : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞) :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by norm_num)
      (E142W.free_union L X E hX hE
        (OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by norm_num) hXf')
        (OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by norm_num) hEf))
  refine ⟨X ∪ E.image (· + 3 * L), Finset.subset_union_left, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · have := Finset.mem_Icc.mp (hX h)
      simp only [Finset.mem_Icc]; omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      have := Finset.mem_Icc.mp (hE hy)
      simp only [Finset.mem_Icc]; omega
  · exact_mod_cast hfree
  · omega
  · have h1 := E142W.roth_le_r L
    have h2 : rothNumberNat L ≤ (X ∪ E.image (· + 3 * L)).card := by omega
    calc 4 * L < (rothNumberNat L) ^ 2 := hL
      _ ≤ _ := Nat.pow_le_pow_left h2 2
