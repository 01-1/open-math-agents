import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R2.H3: induction on D; the elements outside T inject into the elements having a parent, whose ranks are at most D - 1.

namespace OMA.P_Erdos1052_rankcount

open Classical in
theorem rank_count : ∀ (D : ℕ) (P T : Finset ℕ) (R : ℕ → ℕ → Prop) (rank : ℕ → ℕ),
    (∀ p ∈ P, rank p ≤ D) →
    (∀ p ∈ P, p ∉ T → ∃ r ∈ P, R p r) →
    (∀ p ∈ P, ∀ r ∈ P, R p r → rank r < rank p) →
    (∀ p ∈ P, ∀ s ∈ P, ∀ r ∈ P, R p r → R s r → p = s) →
    P.card ≤ (D+1)*T.card := by
  intro D
  induction D with
  | zero =>
    intro P T R rank hD hex hlt _
    have hsub : P ⊆ T := by
      intro p hp
      by_contra hpT
      obtain ⟨r, hr, hR⟩ := hex p hp hpT
      have h1 := hlt p hp r hr hR
      have h2 := hD p hp
      omega
    simpa using Finset.card_le_card hsub
  | succ D ih =>
    intro P T R rank hD hex hlt hinj
    have hQ : (P.filter (fun p => p ∉ T)).card ≤
        (P.filter (fun r => ∃ p ∈ P, p ∉ T ∧ R p r)).card := by
      have hch : ∀ p ∈ P.filter (fun p => p ∉ T), ∃ r ∈ P, R p r :=
        fun p hp => hex p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
      choose! f hf using hch
      apply Finset.card_le_card_of_injOn f
      · intro p hp
        have hp' : p ∈ P.filter (fun p => p ∉ T) := hp
        have hpQ := Finset.mem_filter.1 hp'
        show f p ∈ P.filter (fun r => ∃ p ∈ P, p ∉ T ∧ R p r)
        exact Finset.mem_filter.2 ⟨(hf p hp').1, p, hpQ.1, hpQ.2, (hf p hp').2⟩
      · intro p hp s hs hps
        have hp' : p ∈ P.filter (fun p => p ∉ T) := hp
        have hs' : s ∈ P.filter (fun p => p ∉ T) := hs
        exact hinj p (Finset.mem_filter.1 hp').1 s (Finset.mem_filter.1 hs').1 (f p) (hf p hp').1
          (hf p hp').2 (hps ▸ (hf s hs').2)
    have h1 : (P.filter (fun r => ∃ p ∈ P, p ∉ T ∧ R p r)).card ≤ (D+1) * T.card := by
      apply ih _ T R rank
      · intro r hr
        obtain ⟨hrP, p, hp, _, hR⟩ := Finset.mem_filter.1 hr
        have h1 := hlt p hp r hrP hR
        have h2 := hD p hp
        omega
      · intro p hp hpT
        have hpP := (Finset.mem_filter.1 hp).1
        obtain ⟨r, hr, hR⟩ := hex p hpP hpT
        exact ⟨r, Finset.mem_filter.2 ⟨hr, p, hpP, hpT, hR⟩, hR⟩
      · intro p hp r hr hR
        exact hlt p (Finset.mem_filter.1 hp).1 r (Finset.mem_filter.1 hr).1 hR
      · intro p hp s hs r hr h1 h2
        exact hinj p (Finset.mem_filter.1 hp).1 s (Finset.mem_filter.1 hs).1 r (Finset.mem_filter.1 hr).1 h1 h2
    have h2 : (P.filter (fun p => p ∈ T)).card ≤ T.card :=
      Finset.card_le_card (fun p hp => (Finset.mem_filter.1 hp).2)
    have h3 : P.card ≤ (P.filter (fun p => p ∈ T)).card + (P.filter (fun p => p ∉ T)).card := by
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro p hp
      by_cases h : p ∈ T
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, h⟩)
    have h4 : (D + 1 + 1) * T.card = (D + 1) * T.card + T.card := by ring
    omega

end OMA.P_Erdos1052_rankcount

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2.H3 :=
  fun P T R rank D => OMA.P_Erdos1052_rankcount.rank_count D P T R rank
