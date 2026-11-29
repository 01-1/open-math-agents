import OMAReductions.R_Erdos101_erdos_101_R6_H2_R3

/-! Fix a first anchor and consider all lines meeting it at a four-fold point.
Each of these lines has many choices for a second anchor after omitting the
first intersection. Averaging over the second anchor gives the transverse family. -/

open EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R6_H2_R3 (dual_two_lines_inter_unique)

namespace OMA.DualTransversals

private abbrev incident (a q : ℝ²) : Prop := q 1 = a 0 * q 0 - a 1

/-- On a fixed line, distinct marked crossings give distinct partner lines. -/
private theorem partner_count (A T : Finset ℝ²) (b : ℝ²)
    (hb : ∀ q ∈ T, incident b q)
    (hcross : ∀ q ∈ T, 1 < (A.filter fun a => incident a q).card) :
    T.card ≤ (A.filter fun a => a ≠ b ∧ ∃ q ∈ T, incident a q).card := by
  have pick (q) (hq : q ∈ T) : ∃ a ∈ A, a ≠ b ∧ incident a q := by
    obtain ⟨a, ha, hne⟩ := exists_mem_ne (hcross q hq) b
    exact ⟨a, (mem_filter.mp ha).1, hne, (mem_filter.mp ha).2⟩
  let f (q : ℝ²) := if hq : q ∈ T then (pick q hq).choose else b
  have spec (q) (hq : q ∈ T) : f q ∈ A ∧ f q ≠ b ∧ incident (f q) q := by
    simpa only [f, dif_pos hq] using (pick q hq).choose_spec
  apply card_le_card_of_injOn f
  · intro q hq
    obtain ⟨ha, hne, hi⟩ := spec q hq
    exact mem_filter.mpr ⟨ha, hne, q, hq, hi⟩
  · intro q hq r hr he
    obtain ⟨_, hne, hi⟩ := spec q hq
    exact dual_two_lines_inter_unique hne hi (hb q hq)
      (he ▸ (spec r hr).2.2) (hb r hr)

private theorem extract : OMA.R_Erdos101_erdos_101_R6_H2_R3.H1 := by
  intro η hη
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / η)
  refine ⟨η ^ 2 / 2, by positivity, N, ?_⟩
  intro A Q hNA _ hfour hdeg
  have hsize : 2 ≤ η * (A.card : ℝ) := by
    have h := (div_le_iff₀ hη).mp (hN.trans (by exact_mod_cast hNA : (N : ℝ) ≤ A.card))
    linarith
  have hpos : 0 < A.card := by
    by_contra! h
    have hz : A.card = 0 := by omega
    norm_num [hz] at hsize
  obtain ⟨a₁, h₁⟩ := card_pos.mp hpos
  let points (b : ℝ²) := Q.filter (incident b)
  let S := A.filter fun b => b ≠ a₁ ∧ ∃ q ∈ points a₁, incident b q
  have cross (q) (hq : q ∈ Q) : 1 < (A.filter fun a => incident a q).card := by
    rw [show (A.filter fun a => incident a q).card = 4 from hfour q hq]
    decide
  have hS : η * A.card ≤ (S.card : ℝ) := by
    apply (hdeg a₁ h₁).trans
    exact_mod_cast partner_count A (points a₁) a₁ (fun q h => (mem_filter.mp h).2)
      (fun q h => cross q (mem_filter.mp h).1)
  let R (b a : ℝ²) := a ≠ a₁ ∧ a ≠ b ∧ ∃ q₁ q₂ : ℝ², q₁ ∈ Q ∧ q₂ ∈ Q ∧
    q₁ ≠ q₂ ∧ incident a₁ q₁ ∧ incident b q₁ ∧ incident a q₂ ∧ incident b q₂
  have rows (b) (hb : b ∈ S) : η * A.card / 2 ≤ ((A.bipartiteAbove R b).card : ℝ) := by
    obtain ⟨hbA, hbne, q₁, hq₁, hb₁⟩ := mem_filter.mp hb
    obtain ⟨hq₁Q, ha₁⟩ := mem_filter.mp hq₁
    let T := (points b).erase q₁
    have hT (q) (hq : q ∈ T) : q ≠ q₁ ∧ q ∈ Q ∧ incident b q := by
      obtain ⟨hne, hp⟩ := mem_erase.mp hq
      exact ⟨hne, mem_filter.mp hp⟩
    have hc := partner_count A T b (fun q h => (hT q h).2.2) (fun q h => cross q (hT q h).2.1)
    have hsub : (A.filter fun a => a ≠ b ∧ ∃ q ∈ T, incident a q) ⊆ A.bipartiteAbove R b := by
      intro a ha
      obtain ⟨haA, hab, q₂, hq₂, ha₂⟩ := mem_filter.mp ha
      obtain ⟨hne, hq₂Q, hb₂⟩ := hT q₂ hq₂
      have haa : a ≠ a₁ := by
        rintro rfl
        exact hne (dual_two_lines_inter_unique hbne hb₂ ha₂ hb₁ ha₁)
      exact mem_filter.mpr ⟨haA, haa, hab, q₁, q₂, hq₁Q, hq₂Q, hne.symm, ha₁, hb₁, ha₂, hb₂⟩
    have he : T.card + 1 = (points b).card :=
      card_erase_add_one (mem_filter.mpr ⟨hq₁Q, hb₁⟩)
    have hcount : (points b).card ≤ (A.bipartiteAbove R b).card + 1 :=
      he ▸ Nat.add_le_add_right (hc.trans (card_le_card hsub)) 1
    have hd : η * A.card ≤ ((points b).card : ℝ) := hdeg b hbA
    have hcount' : ((points b).card : ℝ) ≤ (A.bipartiteAbove R b).card + 1 := by exact_mod_cast hcount
    linarith
  obtain ⟨a₂, h₂, hmax⟩ := exists_max_image A (fun a => (S.bipartiteBelow R a).card) ⟨a₁, h₁⟩
  let B := S.bipartiteBelow R a₂
  have havg := card_nsmul_le_card_nsmul (R := ℝ) R rows
    (show ∀ a ∈ A, ((S.bipartiteBelow R a).card : ℝ) ≤ B.card from
      fun a ha => by exact_mod_cast hmax a ha)
  simp only [nsmul_eq_mul] at havg
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast hpos
  have hB : η ^ 2 / 2 * A.card ≤ (B.card : ℝ) := by
    apply le_of_mul_le_mul_left (a := (A.card : ℝ)) _ hn
    calc
      _ = (η * A.card) * (η * A.card / 2) := by ring
      _ ≤ (S.card : ℝ) * (η * A.card / 2) := mul_le_mul_of_nonneg_right hS (by positivity)
      _ ≤ _ := havg
  have hBpos : 0 < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hB
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < B.card by exact_mod_cast hBpos)
  have info (b) (hb : b ∈ B) : b ∈ S ∧ R b a₂ := (mem_bipartiteBelow R).mp hb
  refine ⟨a₁, a₂, h₁, h₂, (info b hb).2.1.symm, B, ?_, ?_, ?_, hB, ?_⟩
  · exact fun b hb => (mem_filter.mp (info b hb).1).1
  · exact fun h => (mem_filter.mp (info a₁ h).1).2.1 rfl
  · exact fun h => (info a₂ h).2.2.1 rfl
  · exact fun b hb => (info b hb).2.2.2

end OMA.DualTransversals

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R3.H1 :=
  OMA.DualTransversals.extract
