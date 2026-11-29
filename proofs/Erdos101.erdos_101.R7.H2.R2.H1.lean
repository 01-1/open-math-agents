import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2

/-!
Extracting four-point lines while excluding prescribed directions.

The parent reduction by yhay81 singles out four canonical directions. The
pruning argument follows the active-line method of SlipstreamAI in R3.H1.
We first remove forbidden directions, so every incidence guaranteed by the
minimum-degree estimate belongs to the same surviving line family.
-/

namespace Erdos101.ObliqueCore

open EuclideanGeometry
open scoped Classical Finset
open OMA.R_Erdos101_erdos_101_R7

/-- Parallel lines with the same nonzero normal are disjoint. Selecting one
point on each of them bounds the number lost in a single direction. -/
private theorem bad_lines_card (W : Finset ℝ²) (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (F : Finset (AffineSubspace ℝ ℝ²))
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
    (F.filter (fun L => ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      a * p 0 + b * p 1 = a * q 0 + b * q 1)).card ≤ W.card := by
  let f (p : ℝ²) := a * p 0 + b * p 1
  let B := F.filter (fun L => ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ f p = f q)
  change B.card ≤ W.card
  have col {p q r : ℝ²} (hq : f p = f q) (hr : f p = f r) :
      Collinear ℝ ({p, q, r} : Set ℝ²) := by
    rw [collinear_triple_iff_det_zero]
    dsimp [f] at hq hr
    rcases hab with ha | hb
    · apply (mul_right_inj' ha).mp
      linear_combination -(r 1 - p 1) * hq + (q 1 - p 1) * hr
    · apply (mul_right_inj' hb).mp
      linear_combination (r 0 - p 0) * hq - (q 0 - p 0) * hr
  have fiber {L : AffineSubspace ℝ ℝ²} (hL : L ∈ B) :
      ∀ r ∈ L, ∀ s ∈ L, f r = f s := by
    obtain ⟨hLF, p, _, q, _, hp, hq, hpq, hf⟩ := Finset.mem_filter.mp hL
    have hline := line_through (hF L hLF) hp hq hpq
    have he (r : ℝ²) (hr : r ∈ L) : f r = f p := by
      rw [← hline] at hr
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hr
      obtain ⟨t, rfl⟩ := hr
      dsimp [f] at hf ⊢
      rw [lineMap_coord, lineMap_coord]
      linear_combination -t * hf
    exact fun r hr s hs => (he r hr).trans (he s hs).symm
  have choosePt (L : {L // L ∈ B}) : ∃ p ∈ W, p ∈ L.val := by
    obtain ⟨_, p, hp, _, _, hpL, _⟩ := Finset.mem_filter.mp L.property
    exact ⟨p, hp, hpL⟩
  choose pt hpt hptL using choosePt
  rw [← Fintype.card_coe B, ← Fintype.card_coe W]
  apply Fintype.card_le_of_injective (fun L : {L // L ∈ B} => (⟨pt L, hpt L⟩ : {p // p ∈ W}))
  intro L M hLM
  apply Subtype.ext
  have hptEq : pt L = pt M := congrArg Subtype.val hLM
  obtain ⟨hLF, p, _, q, _, hp, hq, hpq, _⟩ := Finset.mem_filter.mp L.property
  obtain ⟨hMF, r, _, s, _, hr, hs, hrs, _⟩ := Finset.mem_filter.mp M.property
  have hEq (x : ℝ²) (hx : x ∈ M.val) : x ∈ L.val := by
    rw [← line_through (hF L.val hLF) hp hq hpq, mem_line_iff_collinear_triple hpq]
    apply col (fiber L.property p hp q hq)
    exact (fiber L.property p hp (pt L) (hptL L)).trans
      (hptEq ▸ (fiber M.property (pt M) (hptL M) x hx))
  rw [← line_through (hF L.val hLF) (hEq r hr) (hEq s hs) hrs,
    line_through (hF M.val hMF) hr hs hrs]

private theorem active_mem {U W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) (hWU : W ⊆ U)
    (hpoints : U.filter (fun p => p ∈ L) ⊆ W) :
    L ∈ linesWithPointsFor 4 (W : Set ℝ²) := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, hn⟩ := hL
  have hpL : p ∈ L := he ▸ left_mem_affineSpan_pair ℝ p q
  have hqL : q ∈ L := he ▸ right_mem_affineSpan_pair ℝ p q
  refine ⟨⟨p, hpoints (Finset.mem_filter.mpr ⟨hp, hpL⟩),
    q, hpoints (Finset.mem_filter.mpr ⟨hq, hqL⟩), hpq, he⟩, ?_⟩
  rwa [show (L : Set ℝ²) ∩ W = (L : Set ℝ²) ∩ U from by
    ext r
    exact ⟨fun h => ⟨h.1, hWU h.2⟩,
      fun h => ⟨h.1, hpoints (Finset.mem_filter.mpr ⟨h.2, h.1⟩)⟩⟩]

private theorem exists_core (U : Finset ℝ²) (F₀ : Finset (AffineSubspace ℝ ℝ²))
    (hF₀ : ∀ L ∈ F₀, L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (η : ℝ) (hη : 0 < η) (hU : 0 < U.card)
    (hdense : η * (U.card : ℝ) ^ 2 ≤ F₀.card) :
    ∃ W ⊆ U, ∃ F : Finset (AffineSubspace ℝ ℝ²),
      (η / 2) * (U.card : ℝ) ≤ W.card ∧
      (η / 2) * (W.card : ℝ) ^ 2 ≤ F.card ∧
      F ⊆ F₀ ∧ (∀ L ∈ F, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) ∧
      ∀ p ∈ W, (η / 2) * (W.card : ℝ) ≤ (F.filter (fun L => p ∈ L)).card := by
  let active (W : Finset ℝ²) := F₀.filter (fun L => U.filter (fun p => p ∈ L) ⊆ W)
  let c := (η / 2) * (U.card : ℝ)
  -- At a maximum, erasing any point must lose at least c active lines.
  let score (W : Finset ℝ²) : ℝ := (active W).card - c * W.card
  obtain ⟨W, hW, hmax⟩ := Finset.exists_max_image U.powerset score
    ⟨U, Finset.mem_powerset.mpr (Finset.Subset.refl U)⟩
  have hWU := Finset.mem_powerset.mp hW
  have hcard : (W.card : ℝ) ≤ U.card := by exact_mod_cast Finset.card_le_card hWU
  have hact : active U = F₀ := by simp [active, Finset.filter_subset]
  have hscore := hmax U (Finset.mem_powerset.mpr (Finset.Subset.refl U))
  dsimp [score] at hscore
  rw [hact] at hscore
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hFbig : (η / 2) * (U.card : ℝ) ^ 2 ≤ (active W).card := by
    have := mul_nonneg hc (Nat.cast_nonneg W.card)
    dsimp [c] at hscore this
    nlinarith only [hscore, hdense, this]
  have hF (L) (hL : L ∈ active W) : L ∈ linesWithPointsFor 4 (W : Set ℝ²) := by
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hL
    exact active_mem (hF₀ L hm) hWU hs
  have hcardLe : (active W).card ≤ W.card ^ 2 := by
    have hsub : active W ⊆
        (W ×ˢ W).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2]) := by
      intro L hL
      obtain ⟨p, hp, q, hq, _, he⟩ := (hF L hL).1
      exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, he⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [pow_two]))
  have hcardLeR : ((active W).card : ℝ) ≤ (W.card : ℝ)^2 := by exact_mod_cast hcardLe
  have hWbig : c ≤ (W.card : ℝ) := by
    have haux := mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg W.card)
    have hUreal : 0 < (U.card : ℝ) := by exact_mod_cast hU
    apply le_of_mul_le_mul_right _ hUreal
    dsimp [c]
    nlinarith only [hFbig, hcardLeR, haux]
  refine ⟨W, hWU, active W, hWbig, ?_, Finset.filter_subset _ _, hF, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg W.card) hcard 2)
      (by positivity)).trans hFbig
  · intro p hp
    let W' := W.erase p
    have hW'sub : W' ⊆ W := Finset.erase_subset p W
    have hscore' := hmax W' (Finset.mem_powerset.mpr (hW'sub.trans hWU))
    have hW' : (W'.card : ℝ) + 1 = W.card := by
      exact_mod_cast Finset.card_erase_add_one hp
    have hlineSub : active W \ active W' ⊆ (active W).filter (fun L => p ∈ L) := by
      intro L hL
      obtain ⟨hLW, hLW'⟩ := Finset.mem_sdiff.mp hL
      refine Finset.mem_filter.mpr ⟨hLW, ?_⟩
      by_contra hpL
      obtain ⟨hLU, hs⟩ := Finset.mem_filter.mp hLW
      apply hLW'
      refine Finset.mem_filter.mpr ⟨hLU, fun q hq => Finset.mem_erase.mpr ⟨?_, hs hq⟩⟩
      intro he
      exact hpL (he ▸ (Finset.mem_filter.mp hq).2)
    have hactSub : active W' ⊆ active W := fun L hL => by
      obtain ⟨hLU, hs⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_filter.mpr ⟨hLU, hs.trans hW'sub⟩
    have hle : (active W).card ≤ (active W').card + ((active W).filter (fun L => p ∈ L)).card := by
      have hdiff := Finset.card_le_card hlineSub
      rw [Finset.card_sdiff_of_subset hactSub] at hdiff
      have := Finset.card_le_card hactSub
      omega
    have hleR : ((active W).card : ℝ) ≤
        (active W').card + ((active W).filter (fun L => p ∈ L)).card := by exact_mod_cast hle
    have hdeg : c ≤ ((active W).filter (fun L => p ∈ L)).card := by
      dsimp [score] at hscore'
      nlinarith only [hscore', hW', hleR]
    exact (mul_le_mul_of_nonneg_left hcard (by positivity)).trans hdeg

/-- Two points on an allowed line have different projections for each
prescribed normal vector. -/
def Allowed (D : Finset (ℝ × ℝ)) (U : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : Prop :=
  ∀ v ∈ D, ∀ p ∈ U, ∀ q ∈ U, p ∈ L → q ∈ L → p ≠ q →
    v.1 * p 0 + v.2 * p 1 ≠ v.1 * q 0 + v.2 * q 1

/-- An arbitrary family of exact four-point lines retains a dense core after
excluding up to η |U| / 2 directions. Every point of the core lies on many
lines of the retained family. -/
theorem core_avoiding_directions (U : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (D : Finset (ℝ × ℝ)) (η : ℝ) (hη : 0 < η) (hU : 0 < U.card)
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (hdense : η * (U.card : ℝ)^2 ≤ F.card)
    (hnormal : ∀ v ∈ D, v.1 ≠ 0 ∨ v.2 ≠ 0)
    (hbudget : (D.card : ℝ) ≤ η / 2 * U.card) :
    ∃ W ⊆ U, ∃ G ⊆ F,
      η / 4 * (U.card : ℝ) ≤ W.card ∧ η / 4 * (W.card : ℝ)^2 ≤ G.card ∧
      (∀ L ∈ G, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ Allowed D U L) ∧
      ∀ p ∈ W, η / 4 * (W.card : ℝ) ≤ (G.filter (fun L => p ∈ L)).card := by
  classical
  let bad (v : ℝ × ℝ) := F.filter (fun L => ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
    v.1 * p 0 + v.2 * p 1 = v.1 * q 0 + v.2 * q 1)
  let removed := D.biUnion bad
  have hremoved : removed.card ≤ D.card * U.card := calc
    removed.card ≤ ∑ v ∈ D, (bad v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ D, U.card := Finset.sum_le_sum fun v hv =>
      bad_lines_card U v.1 v.2 (hnormal v hv) F hF
    _ = _ := by simp
  let good := F \ removed
  have hcount : F.card ≤ good.card + removed.card := by
    have h := Finset.card_sdiff_add_card_inter F removed
    have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := F) (s₂ := removed))
    dsimp [good]
    omega
  have hcountR : (F.card : ℝ) ≤ good.card + removed.card := by exact_mod_cast hcount
  have hremovedR : (removed.card : ℝ) ≤ (D.card : ℝ) * U.card := by exact_mod_cast hremoved
  have hgood : (η / 2) * (U.card : ℝ)^2 ≤ good.card := by
    have hcost := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg U.card)
    linarith
  obtain ⟨W, hWU, G, hW, hG, hsub, hfour, hdeg⟩ :=
    exists_core U good (fun L hL => hF L (Finset.mem_sdiff.mp hL).1) (η/2) (by positivity) hU hgood
  have hquarter : η / 2 / 2 = η / 4 := by ring
  rw [hquarter] at hW hG hdeg
  refine ⟨W, hWU, G, hsub.trans Finset.sdiff_subset, hW, hG, ?_, hdeg⟩
  intro L hL
  refine ⟨hfour L hL, ?_⟩
  obtain ⟨hLF, ha⟩ := Finset.mem_sdiff.mp (hsub hL)
  intro v hv p hp q hq hpL hqL hpq eq
  exact ha (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr
    ⟨hLF, p, hp, q, hq, hpL, hqL, hpq, eq⟩⟩)

end Erdos101.ObliqueCore

open EuclideanGeometry Erdos101.ObliqueCore
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2.H1 := by
  classical
  intro η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / η)
  refine ⟨η / 4, by positivity, N, ?_⟩
  intro U hsize _ hdense lam _ _
  let D : Finset (ℝ × ℝ) := {(1, 0), (0, 1), (1, 1), (-lam, 1)}
  have hD : D.card ≤ 4 := by
    dsimp [D]
    calc
      _ ≤ _ := Finset.card_insert_le ..
      _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le ..) 1
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le ..) 1) 1
      _ = _ := by simp
  have hnorm : ∀ v ∈ D, v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    simp [D]
  have hlarge : 8 < (U.card : ℝ) * η := (div_lt_iff₀ hη).mp
    (hN.trans_le (by exact_mod_cast hsize))
  have hU : 0 < U.card := by
    by_contra! hz
    have : U.card = 0 := by omega
    norm_num [this] at hlarge
  let F := (OMA.R_Erdos101_erdos_101_R7.four_lines_finite U).toFinset
  have hcount : F.card = (linesWithPointsFor 4 (U : Set ℝ²)).ncard :=
    (Set.ncard_eq_toFinset_card _ _).symm
  have hbudget : (D.card : ℝ) ≤ η / 2 * U.card := by
    have hcard : (D.card : ℝ) ≤ 4 := by exact_mod_cast hD
    linarith
  obtain ⟨W, hsub, G, _, hW, hG, hlines, hthrough⟩ :=
    core_avoiding_directions U F D η hη hU (fun _ h => (OMA.R_Erdos101_erdos_101_R7.four_lines_finite U).mem_toFinset.mp h)
      (by rwa [hcount]) hnorm hbudget
  refine ⟨W, hsub, hW, ?_, G, hG, ?_⟩
  · intro p hp
    exact ⟨G.filter (fun L => p ∈ L), hthrough p hp, fun L hL =>
      ⟨(Finset.mem_filter.mp hL).2, (hlines L (Finset.mem_filter.mp hL).1).1⟩⟩
  · intro L hL
    refine ⟨(hlines L hL).1, ?_⟩
    intro p hp q hq hpL hqL hpq
    have proj (v : ℝ × ℝ) (hv : v ∈ D) :=
      (hlines L hL).2 v hv p (hsub hp) q (hsub hq) hpL hqL hpq
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using proj (1,0) (by simp [D])
    · simpa using proj (0,1) (by simp [D])
    · simpa using proj (1,1) (by simp [D])
    · simpa [sub_eq_add_neg, add_comm] using proj (-lam,1) (by simp [D])
