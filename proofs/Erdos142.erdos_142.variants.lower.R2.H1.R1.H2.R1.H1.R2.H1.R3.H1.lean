import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3
import Mathlib

/-!
# Cyclic Window-Sampling Submultiplicativity in `ZMod p`
-/

-- Credit: @DPS0340

namespace ScratchCyclicWindowSampling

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

theorem cyclic_window_sampling_card_le {k p M : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (_hM1 : 1 ≤ M) (hMp : M ≤ p) (E : Finset (ZMod p))
    (hno : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    M * E.card ≤ p * r k M := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let S : ZMod p → Finset ℕ := fun x =>
    (Finset.Icc 1 M).filter (fun m : ℕ => x + (m : ZMod p) ∈ E)
  have hS_le : ∀ x : ZMod p, (S x).card ≤ r k M := by
    intro x
    apply card_le_r (Finset.filter_subset _ _)
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    have ha0 : a ∈ S x := by
      have h := hmem 0 (by omega)
      simp only [zero_mul, add_zero, Finset.mem_coe] at h
      exact h
    have ha1 : a + d ∈ S x := by
      have h := hmem 1 (by omega)
      simp only [one_mul, Finset.mem_coe] at h
      exact h
    have ha_lo : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha0).1).1
    have ha_hi : a + d ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha1).1).2
    have hdp : d < p := by omega
    have hd_ne : (d : ZMod p) ≠ 0 := by
      intro hz
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hdp, ZMod.val_zero] at hv
      omega
    refine hno ⟨x + (a : ZMod p), (d : ZMod p), hd_ne, fun i hi => ?_⟩
    have hmi_mem : a + i * d ∈ S x := Finset.mem_coe.mp (hmem i hi)
    have hmi : x + ((a + i * d : ℕ) : ZMod p) ∈ E :=
      (Finset.mem_filter.mp hmi_mem).2
    have heq : x + (a : ZMod p) + (i : ZMod p) * (d : ZMod p) =
        x + ((a + i * d : ℕ) : ZMod p) := by
      push_cast
      ring
    rwa [heq]
  have hsum_eq : ∑ x : ZMod p, (S x).card = M * E.card := by
    have h1 : ∀ x : ZMod p,
        (S x).card = ∑ m ∈ Finset.Icc 1 M, (if x + (m : ZMod p) ∈ E then 1 else 0) := by
      intro x
      dsimp [S]
      rw [Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hinner : ∀ m : ℕ,
        (∑ x : ZMod p, (if x + (m : ZMod p) ∈ E then 1 else 0)) = E.card := by
      intro m
      rw [Finset.sum_boole, Nat.cast_id]
      refine Finset.card_nbij' (fun x : ZMod p => x + (m : ZMod p))
        (fun y : ZMod p => y - (m : ZMod p)) ?_ ?_ ?_ ?_
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [sub_add_cancel] using hy⟩
      · intro x _; simp
      · intro y _; simp
    simp_rw [hinner]
    have hIcc : (Finset.Icc 1 M).card = M := by
      rw [Nat.card_Icc]; omega
    simp [hIcc]
  calc
    M * E.card = ∑ x : ZMod p, (S x).card := hsum_eq.symm
    _ ≤ ∑ _x : ZMod p, r k M := Finset.sum_le_sum (fun x _ => hS_le x)
    _ = Fintype.card (ZMod p) * r k M := by simp
    _ = p * r k M := by rw [ZMod.card]

theorem h1_four :
    ∀ (p M : ℕ), p.Prime → 1 ≤ M → M ≤ p → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
      M * E.card ≤ p * r 4 M :=
  fun _ _ hp hM1 hMp E hno => cyclic_window_sampling_card_le (by norm_num) hp hM1 hMp E hno

theorem h1_ge_four :
    ∀ (k p M : ℕ), 4 ≤ k → p.Prime → 1 ≤ M → M ≤ p → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      M * E.card ≤ p * r k M :=
  fun _ _ _ hk hp hM1 hMp E hno => cyclic_window_sampling_card_le (by omega) hp hM1 hMp E hno

end ScratchCyclicWindowSampling

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3.H1 := ScratchCyclicWindowSampling.h1_ge_four
