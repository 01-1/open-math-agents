import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2

/-! For each line choose one witness in each part and prune the three resulting roles.
The two pruning lemmas are from the merged Erdos101 R1.H2.R1.H2.R2 reduction. -/
open EuclideanGeometry
open scoped Classical BigOperators
namespace AstraCore
lemma card_sdiff_erase_step {α : Type*} [DecidableEq α] {X X' : Finset α} {p : α}
    (hp : p ∈ X) (hsub : X' ⊆ X.erase p) :
    (X \ X').card = ((X.erase p) \ X').card + 1 := by
  have hpnot : p ∉ (X.erase p) \ X' := by simp
  have heq : X \ X' = insert p ((X.erase p) \ X') := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro ⟨hqX, hqX'⟩
      by_cases hqp : q = p
      · exact Or.inl hqp
      · exact Or.inr ⟨⟨hqp, hqX⟩, hqX'⟩
    · rintro (rfl | ⟨⟨_, hqX⟩, hqX'⟩)
      · exact ⟨hp, fun h => (Finset.mem_erase.mp (hsub h)).1 rfl⟩
      · exact ⟨hqX, hqX'⟩
  rw [heq, Finset.card_insert_of_notMem hpnot]

/-- Iterative pruning of low-degree role vertices with a linear loss bound. -/
lemma heavy_core_prune {A : Finset (AffineSubspace ℝ ℝ²)}
    (m₁ m₂ m₃ : AffineSubspace ℝ ℝ² → ℝ²) (t : ℝ) :
    ∀ k : ℕ, ∀ X Y Z : Finset ℝ², X.card + Y.card + Z.card = k →
      ∃ X' Y' Z' : Finset ℝ², X' ⊆ X ∧ Y' ⊆ Y ∧ Z' ⊆ Z ∧
        ((A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z)).card : ℝ) ≤
          ((A.filter (fun L => m₁ L ∈ X' ∧ m₂ L ∈ Y' ∧ m₃ L ∈ Z')).card : ℝ) +
            t * (((X \ X').card + (Y \ Y').card + (Z \ Z').card : ℕ) : ℝ) ∧
        (∀ p ∈ X', t ≤
          (((A.filter (fun L => m₁ L ∈ X' ∧ m₂ L ∈ Y' ∧ m₃ L ∈ Z')).filter
            (fun L => m₁ L = p)).card : ℝ)) ∧
        (∀ p ∈ Y', t ≤
          (((A.filter (fun L => m₁ L ∈ X' ∧ m₂ L ∈ Y' ∧ m₃ L ∈ Z')).filter
            (fun L => m₂ L = p)).card : ℝ)) ∧
        (∀ p ∈ Z', t ≤
          (((A.filter (fun L => m₁ L ∈ X' ∧ m₂ L ∈ Y' ∧ m₃ L ∈ Z')).filter
            (fun L => m₃ L = p)).card : ℝ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro X Y Z hcard
    let B := A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z)
    by_cases hX : ∃ p ∈ X, ((B.filter (fun L => m₁ L = p)).card : ℝ) < t
    · obtain ⟨p, hpX, hpt⟩ := hX
      let X₁ := X.erase p
      have hlt : X₁.card + Y.card + Z.card < k := by
        have : X₁.card < X.card := Finset.card_erase_lt_of_mem hpX
        omega
      obtain ⟨X', Y', Z', hX', hY', hZ', hloss, hdX, hdY, hdZ⟩ := ih _ hlt X₁ Y Z rfl
      refine ⟨X', Y', Z', hX'.trans (Finset.erase_subset p X), hY', hZ', ?_, hdX, hdY, hdZ⟩
      have hsubB : B ⊆ A.filter (fun L => m₁ L ∈ X₁ ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z) ∪
          B.filter (fun L => m₁ L = p) := by
        intro L hL
        obtain ⟨hLA, hm1, hm2, hm3⟩ := Finset.mem_filter.mp hL
        by_cases hmp : m₁ L = p
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hmp⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hLA, Finset.mem_erase.mpr ⟨hmp, hm1⟩, hm2, hm3⟩)
      have hstep : (B.card : ℝ) ≤
          ((A.filter (fun L => m₁ L ∈ X₁ ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z)).card : ℝ) + t := by
        have hnat : B.card ≤ (A.filter (fun L => m₁ L ∈ X₁ ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z)).card +
            (B.filter (fun L => m₁ L = p)).card :=
          (Finset.card_le_card hsubB).trans (Finset.card_union_le ..)
        have hr : (B.card : ℝ) ≤
            ((A.filter (fun L => m₁ L ∈ X₁ ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z)).card : ℝ) +
              ((B.filter (fun L => m₁ L = p)).card : ℝ) := by exact_mod_cast hnat
        linarith
      have hdiff := card_sdiff_erase_step hpX hX'
      have hdiffR : (((X \ X').card + (Y \ Y').card + (Z \ Z').card : ℕ) : ℝ) =
          (((X₁ \ X').card + (Y \ Y').card + (Z \ Z').card : ℕ) : ℝ) + 1 := by
        dsimp only [X₁]
        rw [hdiff]
        push_cast
        ring
      rw [hdiffR]
      linarith
    · by_cases hY : ∃ p ∈ Y, ((B.filter (fun L => m₂ L = p)).card : ℝ) < t
      · obtain ⟨p, hpY, hpt⟩ := hY
        let Y₁ := Y.erase p
        have hlt : X.card + Y₁.card + Z.card < k := by
          have : Y₁.card < Y.card := Finset.card_erase_lt_of_mem hpY
          omega
        obtain ⟨X', Y', Z', hX', hY', hZ', hloss, hdX, hdY, hdZ⟩ := ih _ hlt X Y₁ Z rfl
        refine ⟨X', Y', Z', hX', hY'.trans (Finset.erase_subset p Y), hZ', ?_, hdX, hdY, hdZ⟩
        have hsubB : B ⊆ A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y₁ ∧ m₃ L ∈ Z) ∪
            B.filter (fun L => m₂ L = p) := by
          intro L hL
          obtain ⟨hLA, hm1, hm2, hm3⟩ := Finset.mem_filter.mp hL
          by_cases hmp : m₂ L = p
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hmp⟩)
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hLA, hm1, Finset.mem_erase.mpr ⟨hmp, hm2⟩, hm3⟩)
        have hstep : (B.card : ℝ) ≤
            ((A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y₁ ∧ m₃ L ∈ Z)).card : ℝ) + t := by
          have hnat : B.card ≤ (A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y₁ ∧ m₃ L ∈ Z)).card +
              (B.filter (fun L => m₂ L = p)).card :=
            (Finset.card_le_card hsubB).trans (Finset.card_union_le ..)
          have hr : (B.card : ℝ) ≤
              ((A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y₁ ∧ m₃ L ∈ Z)).card : ℝ) +
                ((B.filter (fun L => m₂ L = p)).card : ℝ) := by exact_mod_cast hnat
          linarith
        have hdiff := card_sdiff_erase_step hpY hY'
        have hdiffR : (((X \ X').card + (Y \ Y').card + (Z \ Z').card : ℕ) : ℝ) =
            (((X \ X').card + (Y₁ \ Y').card + (Z \ Z').card : ℕ) : ℝ) + 1 := by
          dsimp only [Y₁]
          rw [hdiff]
          push_cast
          ring
        rw [hdiffR]
        linarith
      · by_cases hZ : ∃ p ∈ Z, ((B.filter (fun L => m₃ L = p)).card : ℝ) < t
        · obtain ⟨p, hpZ, hpt⟩ := hZ
          let Z₁ := Z.erase p
          have hlt : X.card + Y.card + Z₁.card < k := by
            have : Z₁.card < Z.card := Finset.card_erase_lt_of_mem hpZ
            omega
          obtain ⟨X', Y', Z', hX', hY', hZ', hloss, hdX, hdY, hdZ⟩ := ih _ hlt X Y Z₁ rfl
          refine ⟨X', Y', Z', hX', hY', hZ'.trans (Finset.erase_subset p Z), ?_, hdX, hdY, hdZ⟩
          have hsubB : B ⊆ A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z₁) ∪
              B.filter (fun L => m₃ L = p) := by
            intro L hL
            obtain ⟨hLA, hm1, hm2, hm3⟩ := Finset.mem_filter.mp hL
            by_cases hmp : m₃ L = p
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hmp⟩)
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hLA, hm1, hm2, Finset.mem_erase.mpr ⟨hmp, hm3⟩⟩)
          have hstep : (B.card : ℝ) ≤
              ((A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z₁)).card : ℝ) + t := by
            have hnat : B.card ≤ (A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z₁)).card +
                (B.filter (fun L => m₃ L = p)).card :=
              (Finset.card_le_card hsubB).trans (Finset.card_union_le ..)
            have hr : (B.card : ℝ) ≤
                ((A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z₁)).card : ℝ) +
                  ((B.filter (fun L => m₃ L = p)).card : ℝ) := by exact_mod_cast hnat
            linarith
          have hdiff := card_sdiff_erase_step hpZ hZ'
          have hdiffR : (((X \ X').card + (Y \ Y').card + (Z \ Z').card : ℕ) : ℝ) =
              (((X \ X').card + (Y \ Y').card + (Z₁ \ Z').card : ℕ) : ℝ) + 1 := by
            dsimp only [Z₁]
            rw [hdiff]
            push_cast
            ring
          rw [hdiffR]
          linarith
        · push Not at hX hY hZ
          refine ⟨X, Y, Z, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, ?_, hX, hY, hZ⟩
          simp

end AstraCore

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2.H2 := by
  intro ρ hρ W X Y Z hx hy hz _ _ _ A hd ht
  let pick (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := if h : (T.filter (fun x => x ∈ L)).Nonempty
    then h.choose else (0:ℝ²)
  have hit (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) (h : (T.filter (fun x => x ∈ L)).Nonempty) :
      pick T L ∈ T ∧ pick T L ∈ L := by
    simpa only [pick,dif_pos h] using Finset.mem_filter.mp h.choose_spec
  let t := ρ/6 * W.card
  have t0 : 0 ≤ t := by dsimp [t]; positivity
  obtain ⟨X',Y',Z',h1,h2,h3,loss,d1,d2,d3⟩ := AstraCore.heavy_core_prune (A:=A) (pick X) (pick Y) (pick Z)
    t _ X Y Z rfl
  let A' := A.filter (fun L => pick X L ∈ X' ∧ pick Y L ∈ Y' ∧ pick Z L ∈ Z')
  have Afull : A.filter (fun L => pick X L ∈ X ∧ pick Y L ∈ Y ∧ pick Z L ∈ Z) = A := by
    apply Finset.filter_eq_self.mpr
    intro L hL
    obtain ⟨a,b,c⟩ := ht L hL
    exact ⟨(hit _ _ a).1,(hit _ _ b).1,(hit _ _ c).1⟩
  rw [Afull] at loss
  have diff (T T' : Finset ℝ²) (hT : T ⊆ W) : (T \ T').card ≤ W.card :=
    Finset.card_le_card (Finset.sdiff_subset.trans hT)
  have bound : (((X \ X').card + (Y \ Y').card + (Z \ Z').card : ℕ) : ℝ) ≤ 3 * W.card := by
    exact_mod_cast (show (X \ X').card + (Y \ Y').card + (Z \ Z').card ≤ 3*W.card by
      have := diff X X' hx; have := diff Y Y' hy; have := diff Z Z' hz; omega)
  refine ⟨X',h1,Y',h2,Z',h3,A',Finset.filter_subset ..,?_,?_,?_⟩
  · change (A.card:ℝ) ≤ A'.card + t * _ at loss
    have hh := mul_le_mul_of_nonneg_left bound t0
    dsimp only [t] at hh loss
    nlinarith
  · intro L hL
    obtain ⟨ha,a,b,c⟩ := Finset.mem_filter.mp hL
    obtain ⟨u,v,w⟩ := ht L ha
    exact ⟨⟨_,Finset.mem_filter.mpr ⟨a,(hit _ _ u).2⟩⟩,
      ⟨_,Finset.mem_filter.mpr ⟨b,(hit _ _ v).2⟩⟩,⟨_,Finset.mem_filter.mpr ⟨c,(hit _ _ w).2⟩⟩⟩
  · have role (T : Finset ℝ²) (h : ∀ L ∈ A, (T.filter (fun p => p ∈ L)).Nonempty) (x : ℝ²) :
        (A'.filter (fun L => pick T L = x)).card ≤ (A'.filter (fun L => x ∈ L)).card := by
      apply Finset.card_le_card
      intro L hL
      obtain ⟨ha,he⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_filter.mpr ⟨ha,he ▸ (hit _ _ (h L (Finset.mem_filter.mp ha).1)).2⟩
    intro x hx'
    rcases Finset.mem_union.mp hx' with hxy|hz'
    · rcases Finset.mem_union.mp hxy with hx'|hy'
      · exact (d1 x hx').trans (Nat.cast_le.mpr (role X (fun L h => (ht L h).1) x))
      · exact (d2 x hy').trans (Nat.cast_le.mpr (role Y (fun L h => (ht L h).2.1) x))
    · exact (d3 x hz').trans (Nat.cast_le.mpr (role Z (fun L h => (ht L h).2.2) x))
