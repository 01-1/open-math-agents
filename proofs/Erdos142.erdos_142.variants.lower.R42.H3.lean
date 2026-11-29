import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42
import Mathlib

namespace OMA.S18f
open Erdos142

theorem free_explicit {k : ℕ} (hk : 2 ≤ k) {S : Set ℕ} (hS : S.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  rintro ⟨a, d, hd, h⟩
  have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
    intro x y hxy
    have : x * d = y * d := by simpa using hxy
    exact Nat.eq_of_mul_eq_mul_right hd this
  have hset : {x | ∃ (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞)), a + n • d = x} =
      ((Finset.range k).image (fun n : ℕ => a + n * d) : Set ℕ) := by
    ext x
    simp only [Set.mem_setOf_eq, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      Nat.cast_lt, exists_prop, smul_eq_mul]
  have h1 := hS {x | ∃ (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞)), a + n • d = x} (by
    rintro x ⟨n, hn, rfl⟩
    exact h n (by exact_mod_cast hn)) ⟨a, d, by
      show Set.encard _ = _
      rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
        Finset.card_range], rfl⟩
  have : k ≤ 1 := by exact_mod_cast h1
  omega

theorem explicit_free {k : ℕ} {S : Set ℕ}
    (h : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) : S.IsAPOfLengthFree k := by
  rintro t ht ⟨a, d, hcard, heq⟩
  by_contra hk
  have hk1 : (1 : ℕ∞) < (k : ℕ∞) := not_le.mp hk
  have hk2 : 1 < k := by exact_mod_cast hk1
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have ht1 : t = {a} := by
      rw [heq]
      ext x
      simp only [Set.mem_setOf_eq, smul_zero, add_zero, Set.mem_singleton_iff, exists_prop]
      constructor
      · rintro ⟨n, hn, rfl⟩; rfl
      · rintro rfl; exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
    have h1 : Set.encard t = 1 := by rw [ht1]; simp
    have h2 : Set.encard t = (k : ℕ∞) := hcard
    rw [h1] at h2
    have : (1 : ℕ) = k := by exact_mod_cast h2
    omega
  · refine h ⟨a, d, hd, fun i hi => ht ?_⟩
    rw [heq]
    exact ⟨i, by exact_mod_cast hi, by simp⟩

theorem bdd (k N : ℕ) : BddAbove {n | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = n} := by
  refine ⟨N, ?_⟩
  rintro n ⟨S, hS, -, rfl⟩
  simpa using Finset.card_le_card hS

theorem le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N :=
  le_csSup (bdd k N) ⟨S, hS, hf, rfl⟩

end OMA.S18f


open Erdos142 Filter Asymptotics Real in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42.H3 := by
  have hr : ∀ N : ℕ, r 2 N ≤ 1 := by
    intro N
    have hne : {n | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
        ∃ _ : (S : Set ℕ).IsAPOfLengthFree 2, S.card = n}.Nonempty := by
      refine ⟨0, ∅, by simp, ?_, by simp⟩
      refine OMA.S18f.explicit_free ?_
      rintro ⟨a, d, -, h⟩
      simpa using h 0 Nat.zero_lt_two
    refine csSup_le hne ?_
    rintro n ⟨S, hS, hf, rfl⟩
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hne'
    have key : ∀ x y : ℕ, x ∈ S → y ∈ S → x < y → False := by
      intro x y hx hy hxy
      refine OMA.S18f.free_explicit le_rfl hf ⟨x, y - x, by omega, fun i hi => ?_⟩
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · simpa using hx
      · have : x + 1 * (y - x) = y := by omega
        rw [this]; exact Finset.mem_coe.mpr hy
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact key a b ha hb h
    · exact key b a hb ha h
  show (fun N : ℕ => (r 2 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / (N : ℝ).log)
  rw [isLittleO_iff]
  intro c hc
  have h1 := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).bound hc
  filter_upwards [h1, eventually_ge_atTop 3] with N hN hN3
  simp only [Function.comp_apply, id_eq] at hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlog : 0 < log (N : ℝ) := Real.log_pos hN1
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (by positivity)] at hN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h2 : (r 2 N : ℝ) ≤ 1 := by exact_mod_cast hr N
  have h3 : 1 ≤ c * ((N : ℝ) / log (N : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hlog]
    linarith
  linarith
