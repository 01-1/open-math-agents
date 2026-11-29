import OMAStatements.S_mo_375920
import Mathlib

/-!
# Proof of mo-375920

By induction on `n`, if `w i ≤ 1 + ∑ j ∈ range i, w j` for all `i < n`, then every natural
number `t ≤ ∑ j ∈ range n, w j` is representable as `∑ j ∈ J, w j` for some `J ⊆ range n`.
Applying this to half the total sum yields the desired partition.
-/

open Finset

private lemma subset_sum_representable :
    ∀ (n : ℕ) (w : ℕ → ℕ),
      (∀ i < n, w i ≤ 1 + ∑ j ∈ range i, w j) →
      ∀ t ≤ ∑ j ∈ range n, w j,
        ∃ J ⊆ range n, ∑ j ∈ J, w j = t
  | 0, w, _, t, ht => by
      simp only [range_zero, sum_empty, nonpos_iff_eq_zero] at ht
      exact ⟨∅, Subset.refl _, by simp [ht]⟩
  | n + 1, w, hw, t, ht => by
      rw [sum_range_succ] at ht
      by_cases hle : t ≤ ∑ j ∈ range n, w j
      · obtain ⟨J, hJ, hsum⟩ :=
          subset_sum_representable n w (fun i hi => hw i (Nat.lt_succ_of_lt hi)) t hle
        exact ⟨J, hJ.trans (range_mono (Nat.le_succ n)), hsum⟩
      · have hwn : w n ≤ 1 + ∑ j ∈ range n, w j := hw n (Nat.lt_succ_self n)
        have hsub : t - w n ≤ ∑ j ∈ range n, w j := by omega
        obtain ⟨J, hJ, hsum⟩ :=
          subset_sum_representable n w (fun i hi => hw i (Nat.lt_succ_of_lt hi)) (t - w n) hsub
        have hnJ : n ∉ J := fun hn => (mem_range.mp (hJ hn)).ne rfl
        refine ⟨insert n J, insert_subset (mem_range.mpr (Nat.lt_succ_self n))
          (hJ.trans (range_mono (Nat.le_succ n))), ?_⟩
        rw [sum_insert hnJ, hsum]
        omega

theorem OMA.solution : type_of% @OMA.S_mo_375920.main := by
  intro n w _ hw heven
  obtain ⟨k, hk⟩ := heven
  have hkle : k ≤ ∑ j ∈ range n, w j := by omega
  obtain ⟨J, hJ, hsum⟩ := subset_sum_representable n w hw k hkle
  refine ⟨J, hJ, ?_⟩
  have hsplit : ∑ j ∈ range n \ J, w j + ∑ j ∈ J, w j = ∑ j ∈ range n, w j :=
    sum_sdiff hJ
  omega
