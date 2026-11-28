import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1

/-! Count the three witnesses on each of the disjoint vertical lines. -/
open EuclideanGeometry
open scoped Classical

namespace VerticalElimination

-- The coordinate description is from the merged Erdos101.R1.H2.R1.H1.R1 reduction.
lemma vertical_line_eq {p q : ℝ²} (hpq : p ≠ q) (h0 : p 0 = q 0) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z 0 = p 0} := by
  have h1 : p 1 ≠ q 1 := by
    intro h1eq
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact h1eq
  ext z
  constructor
  · intro hz
    have hmem : z -ᵥ p ∈ vectorSpan ℝ ({p, q} : Set ℝ²) := by
      rw [← direction_affineSpan ℝ ({p, q} : Set ℝ²)]
      exact AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)
    rw [vectorSpan_pair ℝ p q] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have hzp : z = t • (p -ᵥ q) +ᵥ p := by rw [ht, vsub_vadd]
    rw [hzp]
    change (t • (p -ᵥ q) +ᵥ p) 0 = p 0
    simp [h0]
  · intro hz
    change z 0 = p 0 at hz
    let t : ℝ := (z 1 - p 1) / (q 1 - p 1)
    have hline : t • (q -ᵥ p) +ᵥ p = z := by
      ext i
      fin_cases i
      · simp [h0, hz]
      · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.sub_apply]
        have hsub : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr h1.symm
        dsimp [t]
        field_simp
        ring
    rw [← hline]
    exact AffineSubspace.smul_vsub_vadd_mem line[ℝ, p, q] t
      (right_mem_affineSpan_pair ℝ p q) (left_mem_affineSpan_pair ℝ p q)
      (left_mem_affineSpan_pair ℝ p q)


end VerticalElimination

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro S A hA
  let V := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let pts (L : AffineSubspace ℝ ℝ²) := S.filter (fun p => p ∈ L)
  have fiber (L) (hL : L ∈ V) : ∃ x : ℝ, (L : Set ℝ²) = {z : ℝ² | z 0 = x} := by
    obtain ⟨ha,p,_,q,_,hp,hq,hne,heq⟩ := Finset.mem_filter.mp hL
    obtain ⟨a,_,b,_,z,_,_,_,_,rfl,_⟩ := hA L ha
    have h := affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne
    exact ⟨p 0, h ▸ VerticalElimination.vertical_line_eq hne heq⟩
  have disj : (V : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro z hzL hzM
    obtain ⟨a,ha⟩ := fiber L hL
    obtain ⟨b,hb⟩ := fiber M hM
    have hl : z ∈ (L : Set ℝ²) := (Finset.mem_filter.mp hzL).2
    have hm : z ∈ (M : Set ℝ²) := (Finset.mem_filter.mp hzM).2
    rw [ha] at hl
    rw [hb] at hm
    have hab : a = b := (show z 0 = a from hl).symm.trans hm
    exact hne (SetLike.coe_injective (ha.trans (hab ▸ hb.symm)))
  constructor
  · calc 3 * V.card = ∑ _ ∈ V, 3 := by simp [Nat.mul_comm]
         _ ≤ ∑ L ∈ V, (pts L).card := by
           apply Finset.sum_le_sum
           intro L hL
           obtain ⟨a,ha,b,hb,z,hz,hab,hza,hzb,rfl,hzL⟩ := hA L (Finset.mem_filter.mp hL).1
           have sub : ({a,b,z} : Finset ℝ²) ⊆ pts (line[ℝ,a,b]) := by
             intro w hw
             simp only [Finset.mem_insert,Finset.mem_singleton] at hw
             rcases hw with rfl|rfl|rfl
             · exact Finset.mem_filter.mpr ⟨ha,left_mem_affineSpan_pair ..⟩
             · exact Finset.mem_filter.mpr ⟨hb,right_mem_affineSpan_pair ..⟩
             · exact Finset.mem_filter.mpr ⟨hz,hzL⟩
           simpa [hab,hza.symm,hzb.symm] using Finset.card_le_card sub
         _ = (V.biUnion pts).card := (Finset.card_biUnion disj).symm
         _ ≤ S.card := Finset.card_le_card fun z hz => by
           obtain ⟨L,_,hzL⟩ := Finset.mem_biUnion.mp hz
           exact (Finset.mem_filter.mp hzL).1
  · intro p hp
    apply Finset.card_le_one_iff.mpr
    intro L M hL hM
    obtain ⟨hLV,hl⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMV,hm⟩ := Finset.mem_filter.mp hM
    by_contra hne
    exact Finset.disjoint_left.mp (disj hLV hMV hne)
      (Finset.mem_filter.mpr ⟨hp,hl⟩) (Finset.mem_filter.mpr ⟨hp,hm⟩)
