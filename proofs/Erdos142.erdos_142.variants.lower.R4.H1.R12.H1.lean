import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R12
import Mathlib
/-!
Erdős 142, step lower.R4.H1.R12.H1: for every k ≥ 3 there is a set A of naturals without
k-term progressions such that r_k(N) ≤ |A ∩ [1, 20 N]| for all N.

Construction: let B j be a subset of [1, 4 ^ j] without k-term progressions and with r_k(4 ^ j)
elements (the supremum defining r is attained), and let A be the union of the translates
4 * 4 ^ j + B j, which lie in the blocks (4 * 4 ^ j, 5 * 4 ^ j].

No progression: if the first two terms of a progression with at least three terms lay in
different blocks, the third term would fall into a gap between blocks. So they share a block
j, the step is smaller than 4 ^ j, and by induction every term stays in block j; translating
back gives a progression in B j. (This packing argument is the one of the steps lower.R2.H2
and lower.R1.H2.R4.H2; it is repeated here because this file can only import the R4 chain.)

Count: for N ≥ 1 put j = Nat.log 4 N + 1. Then N < 4 ^ j and 5 * 4 ^ j ≤ 20 N, so block j
lies in A ∩ [1, 20 N] and has r_k(4 ^ j) ≥ r_k(N) elements. For N = 0, r_k(0) = 0.
-/

namespace E142Universal

open Erdos142

/-- A progression-free subset of `[1, N]` has at most `r k N` elements. -/
lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

/-- The extremal function never exceeds the length of the interval. -/
lemma r_le (k N : ℕ) : r k N ≤ N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨U, hU, _, rfl⟩
  exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)

/-- The extremal function is monotone in the length of the interval. -/
lemma r_mono (k : ℕ) {M N : ℕ} (hMN : M ≤ N) : r k M ≤ r k N := by
  have key : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M → (S : Set ℕ).IsAPOfLengthFree k →
      S.card ≤ r k N := fun S hS hfree =>
    card_le_r (hS.trans (Finset.Icc_subset_Icc_right hMN)) hfree
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard at key ⊢
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  exact key S hS hfree

/-- A progression-free set contains no explicit progression of positive step. -/
lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  obtain ⟨P, hP⟩ : ∃ P : Finset ℕ, P = (Finset.range k).image (fun i : ℕ => a + i * d) :=
    ⟨_, rfl⟩
  have hcard : P.card = k := by
    rw [hP, Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hsub : (P : Set ℕ) ⊆ A := by
    intro x hx
    rw [hP] at hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hmem i (Finset.mem_range.mp hi)
  have hap : (P : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, ?_, ?_⟩
    · simpa using congrArg (fun n : ℕ => (n : ℕ∞)) hcard
    · ext x
      simp [hP]
  exact hk'.not_ge (hfree _ hsub hap)

/-- The supremum defining the extremal function is attained. -/
lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  have hnon : ({Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k)} : Set ℕ).Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove ({Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k)} : Set ℕ) := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩

lemma pow4_cases (j j' : ℕ) : j = j' ∨ 4 * 4 ^ j ≤ 4 ^ j' ∨ 4 * 4 ^ j' ≤ 4 ^ j := by
  have step {i k : ℕ} (h : i < k) : 4 * 4 ^ i ≤ 4 ^ k := by
    simpa only [pow_succ'] using
      (show (4 : ℕ) ^ (i + 1) ≤ 4 ^ k from Nat.pow_le_pow_right (by decide) h)
  rcases lt_trichotomy j j' with h | h | h
  · exact Or.inr (Or.inl (step h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (step h))

/-- Translates of progression-free subsets of `[1, 4 ^ j]` into the blocks
`(4 * 4 ^ j, 5 * 4 ^ j]` contain no progression with at least three terms. -/
lemma packing (k : ℕ) (hk : 3 ≤ k) (B : ℕ → Finset ℕ) (hB : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j))
    (hfree : ∀ j, ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B j) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, ∃ j b, b ∈ B j ∧ a + i * d = 4 * 4 ^ j + b := by
  intro ⟨a, d, hd, h⟩
  have bounds {j b : ℕ} (hb : b ∈ B j) := Finset.mem_Icc.mp (hB j hb)
  obtain ⟨j0, b0, hb0, e0⟩ := h 0 (by omega)
  obtain ⟨j1, b1, hb1, e1⟩ := h 1 (by omega)
  obtain ⟨j2, b2, hb2, e2⟩ := h 2 (by omega)
  have B0 := bounds hb0
  have B1 := bounds hb1
  have B2 := bounds hb2
  simp only [zero_mul, add_zero, one_mul] at e0 e1
  have j10 : j1 = j0 := by
    rcases pow4_cases j0 j1 with h01 | h01 | h01
    · exact h01.symm
    · rcases pow4_cases j1 j2 with h12 | h12 | h12
      · subst h12; omega
      all_goals omega
    · omega
  subst j10
  have hdP : d < 4 ^ j1 := by omega
  have all : ∀ i, i < k → ∃ b ∈ B j1, a + i * d = 4 * 4 ^ j1 + b := by
    intro i
    induction i with
    | zero => intro _; exact ⟨b0, hb0, by simpa using e0⟩
    | succ i ih =>
      intro hi
      obtain ⟨b, hb, e⟩ := ih (by omega)
      obtain ⟨j, b', hb', e'⟩ := h (i + 1) hi
      have Bi := bounds hb
      have Bs := bounds hb'
      rw [add_mul, one_mul] at e'
      rcases pow4_cases j1 j with rfl | hj | hj
      · exact ⟨b', hb', by simpa [add_mul] using e'⟩
      all_goals exfalso; omega
  apply hfree j1
  refine ⟨a - 4 * 4 ^ j1, d, hd, fun i hi => ?_⟩
  obtain ⟨b, hb, e⟩ := all i hi
  rwa [show a - 4 * 4 ^ j1 + i * d = b by omega]

end E142Universal

open E142Universal Erdos142 in
/-- The union of translated extremizers is a universal progression-free set. -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12.H1 := by
  intro k hk
  have hk1 : 1 < k := by omega
  choose B hB hfree hcard using fun j : ℕ => extremizer hk1 (4 ^ j)
  refine ⟨{x | ∃ j b, b ∈ B j ∧ x = 4 * 4 ^ j + b}, ?_, ?_⟩
  · rintro ⟨a, d, hd, h⟩
    exact packing k hk B hB (fun j => no_positive_step hk1 (hfree j)) ⟨a, d, hd, h⟩
  · intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact (r_le k 0).trans (Nat.zero_le _)
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, j = Nat.log 4 N + 1 := ⟨_, rfl⟩
      have hlt : N < 4 ^ j := by
        rw [hj]
        exact Nat.lt_pow_succ_log_self (by decide) N
      have hfloor : 4 ^ Nat.log 4 N ≤ N := Nat.pow_log_le_self 4 (by omega)
      have e : 4 ^ j = 4 ^ Nat.log 4 N * 4 := by
        rw [hj, pow_succ]
      have hinj : Function.Injective (fun b : ℕ => 4 * 4 ^ j + b) :=
        fun _ _ h => Nat.add_left_cancel h
      have hsub : (fun b : ℕ => 4 * 4 ^ j + b) '' (B j : Set ℕ) ⊆
          {x | ∃ j b, b ∈ B j ∧ x = 4 * 4 ^ j + b} ∩ Set.Icc 1 (20 * N) := by
        rintro _ ⟨b, hb, rfl⟩
        have hb' : b ∈ B j := Finset.mem_coe.mp hb
        have hbd := Finset.mem_Icc.mp (hB j hb')
        have h1 : 1 ≤ 4 * 4 ^ j + b := by omega
        have h2 : 4 * 4 ^ j + b ≤ 20 * N := by omega
        exact ⟨⟨j, b, hb', rfl⟩, Set.mem_Icc.mpr ⟨h1, h2⟩⟩
      calc
        r k N ≤ r k (4 ^ j) := r_mono k hlt.le
        _ = (B j).card := (hcard j).symm
        _ = ((fun b : ℕ => 4 * 4 ^ j + b) '' (B j : Set ℕ)).ncard := by
          rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
        _ ≤ ({x | ∃ j b, b ∈ B j ∧ x = 4 * 4 ^ j + b} ∩ Set.Icc 1 (20 * N)).ncard :=
          Set.ncard_le_ncard hsub ((Set.finite_Icc 1 (20 * N)).inter_of_right _)
