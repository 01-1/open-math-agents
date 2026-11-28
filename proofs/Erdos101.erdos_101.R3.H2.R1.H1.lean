import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1
import Mathlib

/-!
# Pre-verified proof of PR #39800 H1 (`Erdos101.erdos_101.R3.H2.R1.H1`)
Credit: @DPS0340
-/

namespace Scratch39800H1

open EuclideanGeometry
open scoped Classical Finset

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma exists_rainbow_4 {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S ∧ V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
      ∃ B ⊆ A, A.card ≤ 256 * B.card ∧
        ∀ L ∈ B,
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1 := by
  let part (f : ↥S → Fin 4) (i : Fin 4) : Finset ℝ² :=
    S.filter (fun p => ∃ h : p ∈ S, f ⟨p, h⟩ = i)
  let good (f : ↥S → Fin 4) (L : AffineSubspace ℝ ℝ²) : Prop :=
    ((part f 0).filter (fun p => p ∈ L)).card = 1 ∧
    ((part f 1).filter (fun p => p ∈ L)).card = 1 ∧
    ((part f 2).filter (fun p => p ∈ L)).card = 1 ∧
    ((part f 3).filter (fun p => p ∈ L)).card = 1
  have hL_cnt : ∀ L ∈ A,
      Fintype.card (↥S → Fin 4) ≤
        256 * (Finset.univ.filter (fun f : ↥S → Fin 4 => good f L)).card := by
    intro L hL
    let P := S.filter (fun p => p ∈ L)
    have hPsub : P ⊆ S := Finset.filter_subset _ S
    have hPcard : P.card = 4 := four_points (hA L hL)
    have hPcard' : Fintype.card ↥P = Fintype.card (Fin 4) := by
      rw [Fintype.card_coe, hPcard, Fintype.card_fin]
    let e : Fin 4 ≃ ↥P := (Fintype.equivOfCardEq hPcard').symm
    let ι : (↥(S \ P) → Fin 4) → (↥S → Fin 4) := fun g x =>
      if hx : (x : ℝ²) ∈ P then e.symm ⟨x, hx⟩
      else g ⟨x, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      funext y
      have hy := Finset.mem_sdiff.mp y.2
      have hx := congr_fun h ⟨y.1, hy.1⟩
      simp only [ι, dif_neg hy.2] at hx
      exact hx
    have hgood : ∀ g : ↥(S \ P) → Fin 4, good (ι g) L := by
      intro g
      have hcard_i : ∀ i : Fin 4, ((part (ι g) i).filter (fun p => p ∈ L)).card = 1 := by
        intro i
        have heq : (part (ι g) i).filter (fun p => p ∈ L) = {(e i : ℝ²)} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_singleton, part]
          constructor
          · rintro ⟨⟨hqS, _, hfq⟩, hqL⟩
            have hqP : q ∈ P := Finset.mem_filter.mpr ⟨hqS, hqL⟩
            simp only [ι, dif_pos hqP] at hfq
            have hqe : (⟨q, hqP⟩ : ↥P) = e i := by
              rw [← hfq, Equiv.apply_symm_apply]
            exact congrArg Subtype.val hqe
          · rintro rfl
            have hmemP : (e i : ℝ²) ∈ P := (e i).2
            obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp hmemP
            refine ⟨⟨hqS, hqS, ?_⟩, hqL⟩
            simp only [ι, dif_pos hmemP]
            exact e.symm_apply_apply i
        rw [heq, Finset.card_singleton]
      exact ⟨hcard_i 0, hcard_i 1, hcard_i 2, hcard_i 3⟩
    have hsub : Finset.univ.image ι ⊆ Finset.univ.filter (fun f : ↥S → Fin 4 => good f L) := by
      intro f hf
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood g⟩
    have hle : Fintype.card (↥(S \ P) → Fin 4) ≤
        (Finset.univ.filter (fun f : ↥S → Fin 4 => good f L)).card := by
      calc Fintype.card (↥(S \ P) → Fin 4)
          = (Finset.univ : Finset (↥(S \ P) → Fin 4)).card := (Finset.card_univ).symm
        _ = (Finset.univ.image ι).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ.filter (fun f : ↥S → Fin 4 => good f L)).card := Finset.card_le_card hsub
    have hadd : (S \ P).card + 4 = S.card := by
      rw [← hPcard]
      exact Finset.card_sdiff_add_card_eq_card hPsub
    have hcards : Fintype.card (↥S → Fin 4) = 256 * Fintype.card (↥(S \ P) → Fin 4) := by
      simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [← hadd, pow_add]
      norm_num
      ring
    omega
  have hsum :
      A.card * Fintype.card (↥S → Fin 4) ≤
        ∑ f : ↥S → Fin 4, 256 * (A.filter (fun L => good f L)).card := by
    calc A.card * Fintype.card (↥S → Fin 4)
        = ∑ _L ∈ A, Fintype.card (↥S → Fin 4) := by simp
      _ ≤ ∑ L ∈ A, 256 * (Finset.univ.filter (fun f : ↥S → Fin 4 => good f L)).card :=
          Finset.sum_le_sum fun L hL => hL_cnt L hL
      _ = 256 * ∑ L ∈ A, (Finset.univ.filter (fun f : ↥S → Fin 4 => good f L)).card := by
          rw [Finset.mul_sum]
      _ = 256 * ∑ f ∈ (Finset.univ : Finset (↥S → Fin 4)), (A.filter (fun L => good f L)).card := by
          congr 1
          exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L f => good f L)
      _ = ∑ f : ↥S → Fin 4, 256 * (A.filter (fun L => good f L)).card := by
          rw [Finset.mul_sum]
  have hex : ∃ f : ↥S → Fin 4, A.card ≤ 256 * (A.filter (fun L => good f L)).card := by
    by_contra h
    push Not at h
    have hlt : ∑ f : ↥S → Fin 4, 256 * (A.filter (fun L => good f L)).card <
        ∑ _f : ↥S → Fin 4, A.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => h f)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    rw [mul_comm (Fintype.card _)] at hlt
    omega
  obtain ⟨f, hf⟩ := hex
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (part f i) (part f j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hp2
    exact hij (h1.symm.trans h2)
  refine ⟨part f 0, part f 1, part f 2, part f 3,
    Finset.filter_subset _ S, Finset.filter_subset _ S,
    Finset.filter_subset _ S, Finset.filter_subset _ S,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide),
    A.filter (fun L => good f L), Finset.filter_subset _ A, hf, ?_⟩
  intro L hL
  exact (Finset.mem_filter.mp hL).2

theorem h1 :
    ∀ τ : ℝ, 0 < τ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ V : Finset ℝ²,
      N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      (∀ p ∈ V, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * (V.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      ∃ V0 V1 V2 V3 : Finset ℝ²,
        V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V ∧
        Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
        Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
        ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ^ 2 ≤ A.card ∧
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
            (V0.filter (fun p => p ∈ L)).card = 1 ∧
            (V1.filter (fun p => p ∈ L)).card = 1 ∧
            (V2.filter (fun p => p ∈ L)).card = 1 ∧
            (V3.filter (fun p => p ∈ L)).card = 1) ∧
          ∀ p ∈ V0, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card := by
  intro τ hτ
  let η : ℝ := τ / 2048
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, 0, ?_⟩
  intro V _ _ hdeg
  let hfin := four_lines_finite V
  let Aall := hfin.toFinset
  have hAall_mem : ∀ L ∈ Aall, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L hL =>
    hfin.mem_toFinset.mp hL
  have hAall_card : τ * (V.card : ℝ) ^ 2 ≤ 4 * (Aall.card : ℝ) := by
    have hdeg_all : ∀ p ∈ V, τ * (V.card : ℝ) ≤ ((Aall.filter (fun L => p ∈ L)).card : ℝ) := by
      intro p hp
      obtain ⟨Ap, hAp_card, hAp⟩ := hdeg p hp
      have hsub : Ap ⊆ Aall.filter (fun L => p ∈ L) := by
        intro L hL
        exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (hAp L hL).2, (hAp L hL).1⟩
      have hle : (Ap.card : ℝ) ≤ ((Aall.filter (fun L => p ∈ L)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      linarith
    have hsum_lb : τ * (V.card : ℝ) ^ 2 ≤
        ∑ p ∈ V, ((Aall.filter (fun L => p ∈ L)).card : ℝ) := by
      calc τ * (V.card : ℝ) ^ 2
          = ∑ _p ∈ V, τ * (V.card : ℝ) := by simp [sq]; ring
        _ ≤ ∑ p ∈ V, ((Aall.filter (fun L => p ∈ L)).card : ℝ) :=
            Finset.sum_le_sum fun p hp => hdeg_all p hp
    have hcount_nat :
        (∑ L ∈ Aall, (V.filter (fun p => p ∈ L)).card) =
          ∑ p ∈ V, (Aall.filter (fun L => p ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
    have hfour_nat : (∑ L ∈ Aall, (V.filter (fun p => p ∈ L)).card) = 4 * Aall.card := by
      have hc : ∀ L ∈ Aall, (V.filter (fun p => p ∈ L)).card = 4 := fun L hL =>
        four_points (hAall_mem L hL)
      rw [Finset.sum_congr rfl hc]
      simp [mul_comm]
    have hcount_real :
        (∑ p ∈ V, ((Aall.filter (fun L => p ∈ L)).card : ℝ)) = 4 * (Aall.card : ℝ) := by
      have hnat : (∑ p ∈ V, (Aall.filter (fun L => p ∈ L)).card) = 4 * Aall.card :=
        hcount_nat.symm.trans hfour_nat
      exact_mod_cast hnat
    linarith
  obtain ⟨U0, U1, U2, U3, hU0, hU1, hU2, hU3, hd01, hd02, hd03, hd12, hd13, hd23,
    B, hBA, hBcard, hBrainbow⟩ := exists_rainbow_4 hAall_mem
  have hBcard_real : 2 * η * (V.card : ℝ) ^ 2 ≤ (B.card : ℝ) := by
    have hBnat : (Aall.card : ℝ) ≤ 256 * (B.card : ℝ) := by exact_mod_cast hBcard
    dsimp [η]
    linarith
  let V0 := U0.filter (fun p => η * (V.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ))
  let A := B.filter (fun L => (V0.filter (fun p => p ∈ L)).card = 1)
  have hV0_sub : V0 ⊆ U0 := Finset.filter_subset _ U0
  have hA_eq : A = B.filter (fun L => ∃ p ∈ V0, p ∈ L) := by
    ext L
    simp only [A, Finset.mem_filter]
    constructor
    · rintro ⟨hLB, hcard⟩
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (V0.filter (fun p => p ∈ L)).card)
      obtain ⟨hpV0, hpL⟩ := Finset.mem_filter.mp hp
      exact ⟨hLB, p, hpV0, hpL⟩
    · rintro ⟨hLB, p, hpV0, hpL⟩
      refine ⟨hLB, ?_⟩
      have hsub : V0.filter (fun q => q ∈ L) ⊆ U0.filter (fun q => q ∈ L) :=
        Finset.filter_subset_filter _ hV0_sub
      have hle : (V0.filter (fun q => q ∈ L)).card ≤ 1 := by
        calc (V0.filter (fun q => q ∈ L)).card
            ≤ (U0.filter (fun q => q ∈ L)).card := Finset.card_le_card hsub
          _ = 1 := (hBrainbow L hLB).1
      have hge : 1 ≤ (V0.filter (fun q => q ∈ L)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpV0, hpL⟩⟩
      omega
  have hB_minus_A : B \ A ⊆ (U0 \ V0).biUnion (fun p => B.filter (fun L => p ∈ L)) := by
    intro L hL
    obtain ⟨hLB, hLA⟩ := Finset.mem_sdiff.mp hL
    have hU0_pos : 0 < (U0.filter (fun p => p ∈ L)).card := by rw [(hBrainbow L hLB).1]; omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hU0_pos
    obtain ⟨hpU0, hpL⟩ := Finset.mem_filter.mp hp
    have hpNotV0 : p ∉ V0 := by
      intro hpV0
      apply hLA
      rw [hA_eq]
      exact Finset.mem_filter.mpr ⟨hLB, p, hpV0, hpL⟩
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpU0, hpNotV0⟩,
      Finset.mem_filter.mpr ⟨hLB, hpL⟩⟩
  have hlost_le : ((B \ A).card : ℝ) ≤ η * (V.card : ℝ) ^ 2 := by
    have h1 : (B \ A).card ≤ ∑ p ∈ U0 \ V0, (B.filter (fun L => p ∈ L)).card :=
      (Finset.card_le_card hB_minus_A).trans Finset.card_biUnion_le
    have h1R : ((B \ A).card : ℝ) ≤ ∑ p ∈ U0 \ V0, ((B.filter (fun L => p ∈ L)).card : ℝ) := by
      exact_mod_cast h1
    have h2 : ∑ p ∈ U0 \ V0, ((B.filter (fun L => p ∈ L)).card : ℝ) ≤
        ∑ _p ∈ U0 \ V0, η * (V.card : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpU0, hpNotV0⟩ := Finset.mem_sdiff.mp hp
      have hnot : ¬ (η * (V.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ)) := by
        intro h
        exact hpNotV0 (Finset.mem_filter.mpr ⟨hpU0, h⟩)
      linarith
    have hU0subV : U0 \ V0 ⊆ V := (Finset.sdiff_subset).trans hU0
    have hcard_le : ((U0 \ V0).card : ℝ) ≤ (V.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hU0subV
    have h3 : (∑ _p ∈ U0 \ V0, η * (V.card : ℝ)) ≤ η * (V.card : ℝ) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have h0 : 0 ≤ η * (V.card : ℝ) := by positivity
      calc ((U0 \ V0).card : ℝ) * (η * (V.card : ℝ))
          ≤ (V.card : ℝ) * (η * (V.card : ℝ)) := mul_le_mul_of_nonneg_right hcard_le h0
        _ = η * (V.card : ℝ) ^ 2 := by ring
    linarith
  have hAcard_real : η * (V.card : ℝ) ^ 2 ≤ (A.card : ℝ) := by
    have hAsubB : A ⊆ B := Finset.filter_subset _ B
    have hadd : (B \ A).card + A.card = B.card := Finset.card_sdiff_add_card_eq_card hAsubB
    have haddR : ((B \ A).card : ℝ) + (A.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hadd
    linarith
  refine ⟨V0, U1, U2, U3, hV0_sub.trans hU0, hU1, hU2, hU3,
    hd01.mono_left hV0_sub, hd02.mono_left hV0_sub, hd03.mono_left hV0_sub,
    hd12, hd13, hd23, A, hAcard_real, ?_, ?_⟩
  · intro L hLA
    obtain ⟨hLB, h0⟩ := Finset.mem_filter.mp hLA
    obtain ⟨_, c1, c2, c3⟩ := hBrainbow L hLB
    exact ⟨hAall_mem L (hBA hLB), h0, c1, c2, c3⟩
  · intro p hpV0
    have hdeg_B : η * (V.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) :=
      (Finset.mem_filter.mp hpV0).2
    have hfilt_sub : B.filter (fun L => p ∈ L) ⊆ A.filter (fun L => p ∈ L) := by
      intro L hL
      obtain ⟨hLB, hpL⟩ := Finset.mem_filter.mp hL
      refine Finset.mem_filter.mpr ⟨?_, hpL⟩
      rw [hA_eq]
      exact Finset.mem_filter.mpr ⟨hLB, p, hpV0, hpL⟩
    have hle : ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hfilt_sub
    linarith

end Scratch39800H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1.H1 := Scratch39800H1.h1
