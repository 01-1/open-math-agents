import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1
import Mathlib

/-! Count equal-parity pairs, then choose a midpoint with a largest fiber.
The original formal proof is by @futurum-dev. -/

namespace OMA142Pm

open Finset

private def pairs (T : Finset ℕ) : Finset (ℕ × ℕ) :=
  (T ×ˢ T).filter fun q => q.1 < q.2 ∧ (q.1 + q.2) % 2 = 0

private theorem mem_pairs {T : Finset ℕ} {q : ℕ × ℕ} :
    q ∈ pairs T ↔ q.1 ∈ T ∧ q.2 ∈ T ∧ q.1 < q.2 ∧ (q.1 + q.2) % 2 = 0 := by
  simp only [pairs, mem_filter, mem_product, and_assoc]

/-- The same-parity count before absorbing the cost of the diagonal. -/
theorem pairs_with_diagonal (T : Finset ℕ) :
    T.card ^ 2 ≤ 2 * T.card + 4 * (pairs T).card := by
  let E := T.filter (fun n => n % 2 = 0)
  let O := T.filter (fun n => n % 2 = 1)
  have hdis : Disjoint E O := disjoint_filter.mpr fun _ _ h h' => by omega
  have hsplit : E.card + O.card = T.card := by
    rw [← card_union_of_disjoint hdis]
    congr 1
    ext n
    simp only [E, O, mem_union, mem_filter, ← and_or_left, Nat.mod_two_eq_zero_or_one, and_true]
  let D := T.image fun n => (n,n)
  let Q := pairs T
  have cover : (E ×ˢ E) ∪ (O ×ˢ O) ⊆ (D ∪ Q) ∪ Q.image Prod.swap := by
    rintro ⟨a,b⟩ h
    have hm : a ∈ T ∧ b ∈ T ∧ (a+b)%2=0 := by
      rcases mem_union.mp h with h | h
      all_goals
        obtain ⟨h1,h2⟩ := mem_product.mp h
        obtain ⟨ha,hpa⟩ := mem_filter.mp h1
        obtain ⟨hb,hpb⟩ := mem_filter.mp h2
        exact ⟨ha, hb, by rw [Nat.add_mod, hpa, hpb]⟩
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact mem_union_left _ (mem_union_right _ (mem_pairs.mpr ⟨hm.1, hm.2.1, hab, hm.2.2⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨a, hm.1, rfl⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨(b,a), mem_pairs.mpr
        ⟨hm.2.1, hm.1, hba, by simpa [Nat.add_comm] using hm.2.2⟩, rfl⟩)
  have hcover := card_le_card cover
  rw [card_union_of_disjoint (disjoint_product.mpr (.inl hdis)), card_product, card_product] at hcover
  have hunion := card_union_le (D ∪ Q) (Q.image Prod.swap)
  have hDQ := card_union_le D Q
  have hQ : (Q.image Prod.swap).card ≤ Q.card := card_image_le
  have hD : D.card ≤ T.card := card_image_le
  have hsq : T.card ^ 2 ≤ 2 * (E.card * E.card + O.card * O.card) := by
    have hp : (T.card : ℤ) = (E.card : ℤ) + (O.card : ℤ) := by exact_mod_cast hsplit.symm
    have hh : (T.card : ℤ)^2 ≤ 2*((E.card : ℤ)*E.card+(O.card : ℤ)*O.card) := by
      rw [hp]
      nlinarith [sq_nonneg ((E.card : ℤ) - (O.card : ℤ))]
    exact_mod_cast hh
  change _ ≤ _ + 4 * Q.card
  omega

end OMA142Pm

open Finset OMA142Pm in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1.H1 := by
  intro N T hT ht
  let Q := pairs T
  let mid (q : ℕ × ℕ) := (q.1+q.2)/2
  let rad (q : ℕ × ℕ) := (q.2-q.1)/2
  let F c := Q.filter (fun q => mid q = c)
  have hcard := card_le_card hT
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have hN : 1 ≤ N := by omega
  obtain ⟨c, _, hc⟩ := exists_max_image (Icc 1 N) (fun c => (F c).card) ⟨1, mem_Icc.mpr ⟨le_rfl,hN⟩⟩
  have hmap (q : ℕ × ℕ) (hq : q ∈ Q) : mid q ∈ Icc 1 N := by
    obtain ⟨ha,hb,_,_⟩ := mem_pairs.mp hq
    rcases mem_Icc.mp (hT ha) with ⟨h1,h2⟩
    rcases mem_Icc.mp (hT hb) with ⟨h3,h4⟩
    exact mem_Icc.mpr ⟨by dsimp [mid]; omega, by dsimp [mid]; omega⟩
  have hbound : Q.card ≤ N * (F c).card := by
    rw [card_eq_sum_card_fiberwise hmap]
    simpa [F, Nat.card_Icc, smul_eq_mul] using sum_le_card_nsmul (Icc 1 N) (fun j => (F j).card) _ hc
  have hinj : Set.InjOn rad (F c : Set (ℕ × ℕ)) := by
    intro p hp q hq hr
    obtain ⟨hp,hpm⟩ := mem_filter.mp (mem_coe.mp hp)
    obtain ⟨hq,hqm⟩ := mem_filter.mp (mem_coe.mp hq)
    obtain ⟨_,_,hpl,hpe⟩ := mem_pairs.mp hp
    obtain ⟨_,_,hql,hqe⟩ := mem_pairs.mp hq
    dsimp [mid, rad] at *
    exact Prod.ext (by omega) (by omega)
  have hdiag := pairs_with_diagonal T
  change T.card ^ 2 ≤ 2 * T.card + 4 * Q.card at hdiag
  have hlarge : 4*T.card ≤ T.card ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right T.card ht
  refine ⟨c,(F c).image rad,?_,?_,?_⟩
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    obtain ⟨hq,_⟩ := mem_filter.mp hq
    obtain ⟨ha,hb,hl,he⟩ := mem_pairs.mp hq
    have h := (mem_Icc.mp (hT hb)).2
    exact mem_Icc.mpr ⟨by dsimp [rad]; omega, by dsimp [rad]; omega⟩
  · rw [card_image_of_injOn hinj]
    rw [show 8*N*(F c).card = 8*(N*(F c).card) by ring]
    omega
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    obtain ⟨hq,hm⟩ := mem_filter.mp hq
    obtain ⟨ha,hb,hl,he⟩ := mem_pairs.mp hq
    dsimp [mid, rad] at hm ⊢
    exact ⟨⟨q.1,ha,by omega⟩,by rwa [show c + (q.2-q.1)/2 = q.2 by omega]⟩
