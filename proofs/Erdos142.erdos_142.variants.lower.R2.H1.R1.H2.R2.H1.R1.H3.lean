import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1

/-! Based on the greedy cover of @Mapika (#37407) and @rpinho (#41027,
team notes 195318 and 195327). The image of the whole square accounts for
accepted and rejected sites at once. Diagonal pairs cover the accepted sites. -/

-- uses note #195318
-- uses note #195327
namespace OMA
open Finset

private def Free (B : Finset ℕ) := ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B,
  a < b → b < c → a+c ≠ 2*b

private def span (B : Finset ℕ) := (B ×ˢ B).image fun p => 2*p.2-p.1

private theorem pair_mem {B : Finset ℕ} {a b : ℕ} (ha : a ∈ B) (hb : b ∈ B) :
    2*b-a ∈ span B := mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩

private theorem greedy (S : Finset ℕ) : ∃ B ⊆ S, Free B ∧ S ⊆ span B := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨∅,subset_rfl,by simp [Free],empty_subset _⟩
  | insert x S hx ih =>
    obtain ⟨B,hBS,hfree,hspan⟩ := ih
    by_cases h : ∃ a ∈ B, ∃ b ∈ B, a<b ∧ b<x ∧ a+x=2*b
    · obtain ⟨a,ha,b,hb,_,_,he⟩ := h
      exact ⟨B,hBS.trans (subset_insert _ _),hfree,
        insert_subset (by simpa only [show 2*b-a=x by omega] using pair_mem ha hb) hspan⟩
    · have below {a b : ℕ} (ha : a ∈ insert x B) (hb : b ∈ insert x B)
          (hab : a < b) : a ∈ B := by
        rcases mem_insert.mp ha with rfl | ha
        · rcases mem_insert.mp hb with rfl | hb
          · omega
          · exact ((hx _ (hBS hb)).not_gt hab).elim
        · exact ha
      refine ⟨insert x B,insert_subset_insert _ hBS,?_,insert_subset ?_ ?_⟩
      · intro a ha b hb c hc hab hbc he
        have ha' := below ha hb hab
        have hb' := below hb hc hbc
        rcases mem_insert.mp hc with rfl | hc
        · exact h ⟨a,ha',b,hb',hab,hbc,he⟩
        · exact hfree a ha' b hb' c hc hab hbc he
      · simpa only [show 2*x-x=x by omega] using pair_mem (mem_insert_self x B) (mem_insert_self x B)
      · exact hspan.trans (image_subset_image (product_subset_product (subset_insert _ _) (subset_insert _ _)))

private theorem cover (S : Finset ℕ) : ∃ (q : ℕ) (B : Fin q → Finset ℕ),
    S ⊆ univ.biUnion B ∧ (∀ i, B i ⊆ S ∧ Free (B i)) ∧ q^2 ≤ 4*S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain rfl | hS := S.eq_empty_or_nonempty
    · exact ⟨0,Fin.elim0,empty_subset _,fun i => Fin.elim0 i,by simp⟩
    obtain ⟨A,hAS,hf,hs⟩ := greedy S
    obtain rfl | hA := A.eq_empty_or_nonempty
    · simp [span,hS.ne_empty] at hs
    have hcard : S.card ≤ A.card^2 := calc
      _ ≤ (span A).card := card_le_card hs
      _ ≤ (A ×ˢ A).card := card_image_le
      _ = _ := by simp [pow_two]
    obtain ⟨q,B,hcov,hB,hq⟩ := ih (S \ A) (sdiff_ssubset hAS hA)
    have hsum := card_sdiff_add_card_eq_card hAS
    have hpos := card_pos.mpr hA
    have hb : q < 2*A.card := by
      by_contra! hn
      have := Nat.pow_le_pow_left hn 2
      nlinarith
    refine ⟨q+1,Fin.cases A B,?_,?_,?_⟩
    · intro x hx
      by_cases ha : x ∈ A
      · exact mem_biUnion.mpr ⟨0,mem_univ _,ha⟩
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hcov (mem_sdiff.mpr ⟨hx,ha⟩))
        exact mem_biUnion.mpr ⟨i.succ,mem_univ _,hi⟩
    · intro i
      exact Fin.cases ⟨hAS,hf⟩ (fun j => ⟨(hB j).1.trans sdiff_subset,(hB j).2⟩) i
    · have : 2*q+1 ≤ 4*A.card := by omega
      nlinarith

end OMA

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1.H3 := by
  intro N S hS _ hN
  obtain ⟨q,B,hcov,hB,hq⟩ := cover S
  refine ⟨q,B,hcov,fun i => ⟨(hB i).1.trans hS,?_⟩,?_⟩
  · apply R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
    rintro ⟨a,d,hd,H⟩
    exact (hB i).2 a (by simpa using H 0 (by decide)) (a+d) (by simpa using H 1 (by decide))
      (a+2*d) (H 2 (by decide)) (by omega) (by omega) (by omega)
  · exact_mod_cast (calc
      q^2*S.card ≤ (4*S.card)*S.card := Nat.mul_le_mul_right _ hq
      _ = 4*S.card^2 := by ring
      _ ≤ 4*N := Nat.mul_le_mul_left _ hN)
