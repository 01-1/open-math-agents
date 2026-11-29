import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3
import Mathlib

/-!
# Extremal AP-Free Pigeonhole and Contrapositive Extraction Helpers
-/

-- Credit: @DPS0340

namespace ScratchColoringPigeonhole

open Erdos142

private lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

private lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

theorem ap_of_r_lt_card :
    ∀ k N : ℕ, 4 ≤ k → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → r k N < S.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  intro k N hk S hS hlt
  by_contra hno
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    exact hno ⟨a, d, hd, fun i hi => Finset.mem_coe.mp (hmem i hi)⟩
  exact (not_le_of_gt hlt) (card_le_r hS hfree)

theorem coloring_pigeonhole :
    ∀ k M q : ℕ, 4 ≤ k → 1 ≤ M → ∀ f : ℕ → ℕ,
      (∀ x ∈ Finset.Icc 1 M, f x < q) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 M ∧ f (a + i * d) = f a) →
      M ≤ q * r k M := by
  classical
  intro k M q hk hM f hf hno
  have hmaps : (Finset.Icc 1 M : Set ℕ).MapsTo f (Finset.range q) := fun x hx =>
    Finset.mem_range.mpr (hf x hx)
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  have hIcc : (Finset.Icc 1 M).card = M := by rw [Nat.card_Icc]; omega
  rw [hIcc] at hpart
  have hfib : ∀ c ∈ Finset.range q,
      ((Finset.Icc 1 M).filter (fun x => f x = c)).card ≤ r k M := by
    intro c _
    by_contra! hgt
    obtain ⟨a, d, hd, hmem⟩ :=
      ap_of_r_lt_card k M hk _ (Finset.filter_subset _ _) hgt
    have ha0 : a ∈ (Finset.Icc 1 M).filter (fun x => f x = c) := by
      simpa using hmem 0 (by omega)
    have hfa : f a = c := (Finset.mem_filter.mp ha0).2
    refine hno ⟨a, d, hd, fun i hi => ?_⟩
    obtain ⟨hiM, hfi⟩ := Finset.mem_filter.mp (hmem i hi)
    exact ⟨hiM, hfi.trans hfa.symm⟩
  calc
    M = ∑ c ∈ Finset.range q, ((Finset.Icc 1 M).filter (fun x => f x = c)).card := hpart
    _ ≤ ∑ _c ∈ Finset.range q, r k M := Finset.sum_le_sum hfib
    _ = q * r k M := by simp

end ScratchColoringPigeonhole

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3.H1 := ScratchColoringPigeonhole.coloring_pigeonhole
