import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4
import Mathlib

-- Step Erdos101.erdos_101.R5.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R4
-- Credit: @futurum-dev
-- Uses bary_exists_unique and bary_ne_zero_of_not_mem_sides from the reduction file.

/-! Every point of W has barycentric coordinates (b1, b2, b3) with respect to the triangle, all nonzero because the
point is off the three side lines, and not all negative because they sum to 1. So W is covered by the seven sign
chambers, and one of them contains at least |W| / 7 >= (eta / 7) |V| points. -/

namespace OMA101Bary

lemma seven {α : Type*} [DecidableEq α] (W : Finset α) (F : Fin 7 → Finset α)
    (hcov : W ⊆ Finset.univ.biUnion F) (x : ℝ) (hx : 7 * x ≤ W.card) :
    ∃ i, x ≤ ((F i).card : ℝ) := by
  by_contra h
  have h' : ∀ i, ((F i).card : ℝ) < x := fun i => not_le.mp fun hle => h ⟨i, hle⟩
  have h1 : (W.card : ℝ) ≤ ∑ i, ((F i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have h2 : ∑ i : Fin 7, ((F i).card : ℝ) < ∑ _i : Fin 7, x :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h' i)
  simp at h2
  linarith

end OMA101Bary

open EuclideanGeometry OMA101Bary in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R4.H1 := by
  intro η hη V W hWV q1 q2 q3 hnc hW hsize
  choose b1 b2 b3 hsum hrec huniq using
    fun p => OMA.R_Erdos101_erdos_101_R5_H2_R4.bary_exists_unique hnc p
  let s1 : Fin 7 → ℝ := ![1, 1, 1, 1, -1, -1, -1]
  let s2 : Fin 7 → ℝ := ![1, 1, -1, -1, 1, 1, -1]
  let s3 : Fin 7 → ℝ := ![1, -1, 1, -1, 1, -1, 1]
  let F : Fin 7 → Finset ℝ² := fun i =>
    W.filter (fun p => 0 < s1 i * b1 p ∧ 0 < s2 i * b2 p ∧ 0 < s3 i * b3 p)
  have hcov : W ⊆ Finset.univ.biUnion F := by
    intro p hp
    obtain ⟨h12, h23, h31⟩ := hW p hp
    obtain ⟨n1, n2, n3⟩ := OMA.R_Erdos101_erdos_101_R5_H2_R4.bary_ne_zero_of_not_mem_sides
      (hsum p) (hrec p) h12 h23 h31
    have mk : ∀ i : Fin 7, (0 < s1 i * b1 p ∧ 0 < s2 i * b2 p ∧ 0 < s3 i * b3 p) →
        p ∈ Finset.univ.biUnion F := fun i h =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, h⟩⟩
    have hs := hsum p
    rcases lt_trichotomy (b1 p) 0 with a | a | a
    · rcases lt_trichotomy (b2 p) 0 with b | b | b
      · rcases lt_trichotomy (b3 p) 0 with c | c | c
        · exfalso
          linarith
        · exact absurd c n3
        · exact mk 6 (by simp [s1, s2, s3, a, b, c])
      · exact absurd b n2
      · rcases lt_trichotomy (b3 p) 0 with c | c | c
        · exact mk 5 (by simp [s1, s2, s3, a, b, c])
        · exact absurd c n3
        · exact mk 4 (by simp [s1, s2, s3, a, b, c])
    · exact absurd a n1
    · rcases lt_trichotomy (b2 p) 0 with b | b | b
      · rcases lt_trichotomy (b3 p) 0 with c | c | c
        · exact mk 3 (by simp [s1, s2, s3, a, b, c])
        · exact absurd c n3
        · exact mk 2 (by simp [s1, s2, s3, a, b, c])
      · exact absurd b n2
      · rcases lt_trichotomy (b3 p) 0 with c | c | c
        · exact mk 1 (by simp [s1, s2, s3, a, b, c])
        · exact absurd c n3
        · exact mk 0 (by simp [s1, s2, s3, a, b, c])
  obtain ⟨i, hi⟩ := seven W F hcov ((η / 7) * (V.card : ℝ)) (by linarith)
  refine ⟨s1 i, s2 i, s3 i, ?_, ?_, ?_, ?_, F i, Finset.filter_subset _ _, hi, ?_⟩
  · fin_cases i <;> simp [s1]
  · fin_cases i <;> simp [s2]
  · fin_cases i <;> simp [s3]
  · fin_cases i <;> norm_num [s1, s2, s3]
  · intro p hp
    exact ⟨b1 p, b2 p, b3 p, hsum p, hrec p, (Finset.mem_filter.mp hp).2⟩
