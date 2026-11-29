import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R2
import Mathlib

namespace OMA.Cover
open Finset

theorem free_of_no {S : Set ℕ} {k : ℕ} (hk : 2 ≤ k)
    (h : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) : S.IsAPOfLengthFree (k : ℕ∞) := by
  intro T hT hAP
  obtain ⟨a, d, hcard, hT'⟩ := hAP
  exfalso
  have hmem : ∀ i : ℕ, i < k → a + i * d ∈ T := by
    intro i hi
    rw [hT']
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hd : 0 < d := by
    by_contra hd0
    have hd' : d = 0 := by omega
    have hs : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hT', hd']
        rintro _ ⟨i, -, rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using hmem 0 (by omega)
    rw [hs] at hcard
    have h1 : (1 : ℕ∞) = (k : ℕ∞) := by simpa using hcard
    have h2 : (1 : ℕ) = k := by exact_mod_cast h1
    omega
  exact h ⟨a, d, hd, fun i hi => hT (hmem i hi)⟩

theorem no_of_free {S : Set ℕ} {k : ℕ} (hk : 2 ≤ k) (h : S.IsAPOfLengthFree (k : ℕ∞)) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  rintro ⟨a, d, hd, hall⟩
  let f : ℕ → ℕ := fun i => a + i * d
  let U : Finset ℕ := (Finset.range k).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hU : ((U : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} := by
    ext x
    simp [U, f]
  have hcardU : U.card = k := by simp [U, Finset.card_image_of_injective _ hf]
  have hsub : (U : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hall i (Finset.mem_range.mp hi)
  have h3 := h _ hsub ⟨a, d, by simp [hcardU], hU⟩
  have h4 : k ≤ 1 := by exact_mod_cast h3
  omega

/-- the translate of `D` by `σ - (N-1)`, cut to `[1,N]` -/
def tr (N : ℕ) (D : Finset ℕ) (σ : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun x => σ ≤ x + (N - 1) ∧ x + (N - 1) - σ ∈ D)

theorem tr_free (N : ℕ) (D : Finset ℕ) (σ : ℕ) (hD : (D : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞)) :
    ((tr N D σ : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
  apply free_of_no (by norm_num)
  rintro ⟨a, d, hd, hall⟩
  apply no_of_free (by norm_num) hD
  have h0 := hall 0 (by norm_num)
  simp only [zero_mul, add_zero, tr, coe_filter, Set.mem_setOf_eq] at h0
  refine ⟨a + (N - 1) - σ, d, hd, ?_⟩
  intro i hi
  have hi' := hall i hi
  simp only [tr, coe_filter, Set.mem_setOf_eq] at hi'
  have e : a + (N - 1) - σ + i * d = a + i * d + (N - 1) - σ := by
    have := h0.2.1
    omega
  rw [e]
  exact hi'.2.2

theorem avg (N : ℕ) (hN : 0 < N) (D U : Finset ℕ) (hD : D ⊆ Icc 1 N) (hU : U ⊆ Icc 1 N) :
    ∃ σ, U.card * D.card ≤ 2 * N * (U ∩ tr N D σ).card := by
  classical
  have hsum : U.card * D.card ≤ ∑ σ ∈ range (2 * N), (U ∩ tr N D σ).card := by
    rw [← card_product, ← card_sigma]
    refine card_le_card_of_injOn (fun xd => ⟨xd.1 + (N - 1) - xd.2, xd.1⟩) ?_ ?_
    · intro xd hxd
      have hx := mem_Icc.mp (hU (mem_product.mp hxd).1)
      have hd := mem_Icc.mp (hD (mem_product.mp hxd).2)
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, mem_inter, tr, mem_filter,
        mem_Icc]
      refine ⟨by omega, (mem_product.mp hxd).1, ⟨by omega, by omega⟩, by omega, ?_⟩
      have : xd.1 + (N - 1) - (xd.1 + (N - 1) - xd.2) = xd.2 := by omega
      rw [this]
      exact (mem_product.mp hxd).2
    · intro x hx y hy hxy
      have hx1 := mem_Icc.mp (hU (mem_product.mp hx).1)
      have hx2 := mem_Icc.mp (hD (mem_product.mp hx).2)
      have hy1 := mem_Icc.mp (hU (mem_product.mp hy).1)
      have hy2 := mem_Icc.mp (hD (mem_product.mp hy).2)
      simp only [Sigma.mk.injEq, heq_eq_eq] at hxy
      ext
      · exact hxy.2
      · omega
  by_contra hcon
  push_neg at hcon
  have h2 : ∑ σ ∈ range (2 * N), 2 * N * (U ∩ tr N D σ).card <
      ∑ _σ ∈ range (2 * N), U.card * D.card :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (by omega)⟩ (fun σ _ => hcon σ)
  rw [← mul_sum, sum_const, card_range, smul_eq_mul] at h2
  have h3 := Nat.mul_le_mul_left (2 * N) hsum
  omega

theorem iterate (N : ℕ) (hN : 0 < N) (D : Finset ℕ) (hD : D ⊆ Icc 1 N) :
    ∀ t : ℕ, ∃ Sg : Finset ℕ, Sg.card ≤ t ∧
      (((Icc 1 N) \ Sg.biUnion (tr N D)).card : ℝ) ≤ N * (1 - (D.card : ℝ) / (2 * N)) ^ t := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hDN : (D.card : ℝ) ≤ N := by
    have := card_le_card hD
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact_mod_cast this
  have hδ : 0 ≤ 1 - (D.card : ℝ) / (2 * N) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  intro t
  induction t with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨Sg, hSg, hbound⟩ := ih
    set U := (Icc 1 N) \ Sg.biUnion (tr N D) with hUdef
    obtain ⟨σ, hσ⟩ := avg N hN D U hD sdiff_subset
    refine ⟨insert σ Sg, (card_insert_le _ _).trans (by omega), ?_⟩
    have hsub : (Icc 1 N) \ (insert σ Sg).biUnion (tr N D) ⊆ U \ tr N D σ := by
      intro x hx
      rw [mem_sdiff] at hx ⊢
      have hx2 : ∀ s, s = σ ∨ s ∈ Sg → x ∉ tr N D s := by
        intro s hs hxs
        exact hx.2 (mem_biUnion.mpr ⟨s, mem_insert.mpr hs, hxs⟩)
      refine ⟨?_, hx2 σ (Or.inl rfl)⟩
      rw [hUdef, mem_sdiff]
      refine ⟨hx.1, fun h => ?_⟩
      obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp h
      exact hx2 s (Or.inr hs) hxs
    have hcard : (U \ tr N D σ).card + (U ∩ tr N D σ).card = U.card :=
      card_sdiff_add_card_inter U (tr N D σ)
    have h1 : (((Icc 1 N) \ (insert σ Sg).biUnion (tr N D)).card : ℝ) ≤ ((U \ tr N D σ).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    have h2 : ((U \ tr N D σ).card : ℝ) + ((U ∩ tr N D σ).card : ℝ) = (U.card : ℝ) := by
      exact_mod_cast hcard
    have h3 : (U.card : ℝ) * D.card ≤ 2 * N * ((U ∩ tr N D σ).card : ℝ) := by exact_mod_cast hσ
    have h4 : ((U \ tr N D σ).card : ℝ) ≤ (U.card : ℝ) * (1 - (D.card : ℝ) / (2 * N)) := by
      have : (U.card : ℝ) * ((D.card : ℝ) / (2 * N)) ≤ ((U ∩ tr N D σ).card : ℝ) := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      linarith
    calc (((Icc 1 N) \ (insert σ Sg).biUnion (tr N D)).card : ℝ)
        ≤ (U.card : ℝ) * (1 - (D.card : ℝ) / (2 * N)) := h1.trans h4
      _ ≤ (N * (1 - (D.card : ℝ) / (2 * N)) ^ t) * (1 - (D.card : ℝ) / (2 * N)) :=
          mul_le_mul_of_nonneg_right hbound hδ
      _ = N * (1 - (D.card : ℝ) / (2 * N)) ^ (t + 1) := by ring

end OMA.Cover

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R2.H2 := by
  classical
  intro N hN
  have hN0 : 0 < N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  -- an extremal set
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree 3, S.card = m}
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  have h1mem : 1 ∈ C := by
    refine ⟨{1}, by simp; omega, ?_, by simp⟩
    have := OMA.Cover.free_of_no (S := (({1} : Finset ℕ) : Set ℕ)) (k := 3) (by norm_num) (by
      rintro ⟨a, d, hd, hall⟩
      have h0 := hall 0 (by norm_num)
      have h1 := hall 1 (by norm_num)
      simp at h0 h1
      omega)
    exact_mod_cast this
  obtain ⟨D, hDsub, hDfree, hDcard⟩ := Nat.sSup_mem ⟨1, h1mem⟩ hb
  have hr : Erdos142.r 3 N = D.card := hDcard.symm
  have hrpos : 1 ≤ D.card := by
    rw [hDcard]
    exact le_csSup hb h1mem
  have hDfree' : (D : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by exact_mod_cast hDfree
  set r : ℝ := (D.card : ℝ) with hrdef
  have hr1 : (1 : ℝ) ≤ r := by rw [hrdef]; exact_mod_cast hrpos
  have hrN : r ≤ N := by
    have := card_le_card hDsub
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
    rw [hrdef]; exact_mod_cast this
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  set t := ⌊2 * N * Real.log (N : ℝ) / r⌋₊ + 1 with ht
  obtain ⟨Sg, hSgcard, hbound⟩ := OMA.Cover.iterate N hN0 D hDsub t
  have hNpos : (0 : ℝ) < N := by linarith
  set δ := r / (2 * N) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have htlt : 2 * N * Real.log (N : ℝ) / r < t := by
    rw [ht]; push_cast; exact Nat.lt_floor_add_one _
  have hδt : Real.log (N : ℝ) < δ * t := by
    rw [hδ]
    rw [div_lt_iff₀ (by linarith)] at htlt
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith
  have hsmall : (((Icc 1 N) \ Sg.biUnion (OMA.Cover.tr N D)).card : ℝ) < 1 := by
    refine lt_of_le_of_lt hbound ?_
    have h1 : (1 - δ) ^ t ≤ Real.exp (-δ) ^ t :=
      pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg δ) t
    rw [← Real.exp_nat_mul] at h1
    have h2 : Real.exp (t * -δ) < Real.exp (-Real.log (N : ℝ)) :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log hNpos] at h2
    calc (N : ℝ) * (1 - δ) ^ t ≤ N * Real.exp (t * -δ) := mul_le_mul_of_nonneg_left h1 hNpos.le
      _ < N * (N : ℝ)⁻¹ := mul_lt_mul_of_pos_left h2 hNpos
      _ = 1 := mul_inv_cancel₀ hNpos.ne'
  have hempty : (Icc 1 N) \ Sg.biUnion (OMA.Cover.tr N D) = ∅ := by
    rw [← card_eq_zero]
    have : ((Icc 1 N) \ Sg.biUnion (OMA.Cover.tr N D)).card < 1 := by exact_mod_cast hsmall
    omega
  refine ⟨Sg.card, fun i => OMA.Cover.tr N D (Sg.equivFin.symm i).1, ?_, ?_, ?_⟩
  · intro x hx
    have : x ∈ Sg.biUnion (OMA.Cover.tr N D) := by
      by_contra hcon
      have : x ∈ (Icc 1 N) \ Sg.biUnion (OMA.Cover.tr N D) := mem_sdiff.mpr ⟨hx, hcon⟩
      rw [hempty] at this
      simp at this
    obtain ⟨σ, hσ, hxσ⟩ := mem_biUnion.mp this
    refine mem_biUnion.mpr ⟨Sg.equivFin ⟨σ, hσ⟩, mem_univ _, ?_⟩
    simpa using hxσ
  · intro i
    refine ⟨filter_subset _ _, ?_⟩
    have := OMA.Cover.tr_free N D (Sg.equivFin.symm i).1 hDfree'
    exact_mod_cast this
  · rw [hr]
    have hSg' : (Sg.card : ℝ) ≤ t := by exact_mod_cast hSgcard
    have htr : (t : ℝ) * r ≤ 2 * N * Real.log (N : ℝ) + r := by
      have hfl : (⌊2 * N * Real.log (N : ℝ) / r⌋₊ : ℝ) ≤ 2 * N * Real.log (N : ℝ) / r :=
        Nat.floor_le (by positivity)
      rw [ht]; push_cast
      have : (⌊2 * (N : ℝ) * Real.log (N : ℝ) / r⌋₊ : ℝ) * r ≤ 2 * N * Real.log (N : ℝ) := by
        rw [← le_div_iff₀ (by linarith)]; exact hfl
      linarith
    have : (Sg.card : ℝ) * r ≤ t * r := mul_le_mul_of_nonneg_right hSg' (by linarith)
    nlinarith
