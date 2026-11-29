import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1
import Mathlib

/-!
# Pencil-counting reduction at `v` (`R3.H2.R3.H2.R3.H3.R2.H2.R1.H2`)

Parent statement and incidence hypotheses: @weed1231, #71804.
Mathematical background: P. Erdős (1984), Problem #101 on four-rich lines with no five
collinear; J. Solymosi and M. Stojaković (2013), *Discrete Comput. Geom.* 50, 811–820;
parent reduction step `R3.H2.R3.H2.R3.H3.R2.H2.R1`.

We carry out the pencil-counting transfer at a high-degree vertex `v ∈ T \ B`:
* `H1` isolates the basic four-point cap on four-rich lines under `NonCollinearFor 5`.
* Every anchored incidence triangle `s ∈ Δ` through `v` maps canonically via `s ↦ affineSpan (s \ {v})`
  to a four-rich transversal line `L` (`v ∉ L`) meeting at least two `Δ`-admissible full columns
  `F_v` at points of `T \ B`, partitioning the image into `L₂` (exactly 2 full columns) and `L₃₊`
  (3 or 4 full columns).
* We prove `deg_Δ(v) ≤ L₂.card + 6 * L₃₊.card` and `deg_Δ(v) ≤ 6 * (L₂.card + L₃₊.card)`,
  checking line-uniqueness and non-collinearity degeneracies without choice.
* We prove both full-column lower bounds: `T.card < 6 * C_full.card + 4 * B.card` for `B`-free
  four-rich columns `C_full` from the pencil degree at `v`, and
  `2 * T.card ^ 2 ≤ 3 * c * (F_v.card * (F_v.card - 1))` for `Δ`-admissible full columns `F_v`
  from the triangle degree at `v`.
* `H2` transfers the triangle minimum degree and pencil degree into explicit line-count
  inequalities while eliminating the parameter `K` (and `linesWithPointsFor 2`), the `B.card ^ 4`
  premise, the 3-uniform hypergraph `Δ`, and the global degree-square sum over `T \ B`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1_H2_R1


open EuclideanGeometry Finset
open scoped BigOperators Classical

private lemma mem_line_left (x y : ℝ²) : x ∈ line[ℝ, x, y] := by
  apply subset_affineSpan ℝ
  simp

private lemma mem_line_right (x y : ℝ²) : y ∈ line[ℝ, x, y] := by
  apply subset_affineSpan ℝ
  simp

private lemma exists_smul_vsub_of_mem_line {x y z : ℝ²} (hz : z ∈ line[ℝ, x, y]) :
    ∃ r : ℝ, r • (x -ᵥ y) = z -ᵥ y := by
  let Q : AffineSubspace ℝ ℝ² := AffineSubspace.mk' y (Submodule.span ℝ ({x -ᵥ y} : Set ℝ²))
  have hle : line[ℝ, x, y] ≤ Q := by
    rw [affineSpan_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · rw [SetLike.mem_coe, AffineSubspace.mem_mk']
      exact Submodule.subset_span (Set.mem_singleton _)
    · rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_self]
      exact Submodule.zero_mem _
  have hzQ : z ∈ AffineSubspace.mk' y (Submodule.span ℝ ({x -ᵥ y} : Set ℝ²)) := hle hz
  rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton] at hzQ
  exact hzQ

private lemma line_eq_of_mem {x y p q : ℝ²} (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, x, y]) (hq : q ∈ line[ℝ, x, y]) :
    line[ℝ, p, q] = line[ℝ, x, y] := by
  apply le_antisymm
  · rw [affineSpan_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hp
    · exact hq
  · obtain ⟨r₁, hr₁⟩ := exists_smul_vsub_of_mem_line hp
    obtain ⟨r₂, hr₂⟩ := exists_smul_vsub_of_mem_line hq
    have hdiff : (r₁ - r₂) • (x -ᵥ y) = p -ᵥ q := by
      rw [sub_smul, hr₁, hr₂, vsub_sub_vsub_cancel_right]
    have hr_ne : r₁ - r₂ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hdiff
      exact hpq (vsub_eq_zero_iff_eq.mp hdiff.symm)
    have hxy_dir : x -ᵥ y ∈ (line[ℝ, p, q]).direction := by
      have hpq_dir : p -ᵥ q ∈ (line[ℝ, p, q]).direction :=
        AffineSubspace.vsub_mem_direction (mem_line_left p q) (mem_line_right p q)
      have hsmul : (r₁ - r₂)⁻¹ • (p -ᵥ q) ∈ (line[ℝ, p, q]).direction :=
        Submodule.smul_mem _ (r₁ - r₂)⁻¹ hpq_dir
      rwa [← hdiff, inv_smul_smul₀ hr_ne] at hsmul
    have hy_mem : y ∈ line[ℝ, p, q] := by
      have hyq_dir : y -ᵥ q ∈ (line[ℝ, p, q]).direction := by
        have hqy : y -ᵥ q = (-r₂) • (x -ᵥ y) := by
          rw [neg_smul, hr₂, neg_vsub_eq_vsub_rev]
        rw [hqy]
        exact Submodule.smul_mem _ (-r₂) hxy_dir
      have hy_eq : (y -ᵥ q) +ᵥ q = y := vsub_vadd y q
      rw [← hy_eq]
      exact AffineSubspace.vadd_mem_of_mem_direction hyq_dir (mem_line_right p q)
    have hx_mem : x ∈ line[ℝ, p, q] := by
      have hx_eq : (x -ᵥ y) +ᵥ y = x := vsub_vadd x y
      rw [← hx_eq]
      exact AffineSubspace.vadd_mem_of_mem_direction hxy_dir hy_mem
    rw [affineSpan_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hx_mem
    · exact hy_mem

private lemma collinear_of_mem_line {v x y : ℝ²} (hv : v ∈ line[ℝ, x, y]) :
    Collinear ℝ ({v, x, y} : Set ℝ²) := by
  have hspan : affineSpan ℝ ({v, x, y} : Set ℝ²) = line[ℝ, x, y] := by
    apply le_antisymm
    · rw [affineSpan_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp | hp
      · rw [hp]
        exact hv
      · rw [hp]
        exact mem_line_left x y
      · rw [hp]
        exact mem_line_right x y
    · rw [affineSpan_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · apply subset_affineSpan ℝ
        simp
      · apply subset_affineSpan ℝ
        simp
  have hdir : vectorSpan ℝ ({v, x, y} : Set ℝ²) = vectorSpan ℝ ({x, y} : Set ℝ²) := by
    rw [← direction_affineSpan, ← direction_affineSpan, hspan]
  have hc : Collinear ℝ ({x, y} : Set ℝ²) := collinear_pair ℝ x y
  unfold Collinear at hc ⊢
  rwa [hdir]

private lemma card_distinct_pairs {α : Type*} [DecidableEq α] (s : Finset α) :
    (((s ×ˢ s).filter (fun xy => xy.1 ≠ xy.2))).card = s.card * (s.card - 1) := by
  let row : α → Finset (α × α) := fun x => (s.erase x).image (fun y => (x, y))
  have h_eq : (s ×ˢ s).filter (fun xy => xy.1 ≠ xy.2) = s.biUnion row := by
    ext ⟨a, b⟩
    simp only [row, mem_filter, mem_product, mem_biUnion, mem_image, mem_erase]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      exact ⟨a, ha, b, ⟨hab.symm, hb⟩, rfl⟩
    · rintro ⟨x, hx, y, ⟨hyx, hy⟩, hxy⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      exact ⟨⟨hx, hy⟩, hyx.symm⟩
  rw [h_eq, Finset.card_biUnion]
  · have h_row : ∀ x ∈ s, (row x).card = s.card - 1 := by
      intro x hx
      dsimp only [row]
      rw [Finset.card_image_of_injOn, card_erase_of_mem hx]
      intro y₁ _ y₂ _ h
      exact (Prod.mk.inj h).2
    rw [Finset.sum_congr rfl h_row, Finset.sum_const]
    simp
  · intro x₁ _ x₂ _ hne
    change Disjoint (row x₁) (row x₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [row, mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨y₁, _, rfl⟩
    rcases hp₂ with ⟨y₂, _, h₂⟩
    exact hne (Prod.mk.inj h₂).1.symm

private lemma erase_pairs_disjoint {v : ℝ²} {s₁ s₂ : Finset ℝ²}
    (hv₁ : v ∈ s₁) (hv₂ : v ∈ s₂) (hc₁ : s₁.card = 3) (hc₂ : s₂.card = 3) (hne : s₁ ≠ s₂) :
    Disjoint (((s₁.erase v) ×ˢ (s₁.erase v)).filter (fun xy => xy.1 ≠ xy.2))
             (((s₂.erase v) ×ˢ (s₂.erase v)).filter (fun xy => xy.1 ≠ xy.2)) := by
  rw [Finset.disjoint_left]
  intro pq hpq₁ hpq₂
  rcases pq with ⟨x, y⟩
  simp only [mem_filter, mem_product] at hpq₁ hpq₂
  rcases hpq₁ with ⟨⟨hx₁, hy₁⟩, hxy⟩
  rcases hpq₂ with ⟨⟨hx₂, hy₂⟩, _⟩
  have hx_not_y : x ∉ ({y} : Finset ℝ²) := by simp [hxy]
  have hpair_card : ({x, y} : Finset ℝ²).card = 2 := by simp [hx_not_y]
  have hcard₁ : (s₁.erase v).card = 2 := by rw [card_erase_of_mem hv₁, hc₁]
  have hcard₂ : (s₂.erase v).card = 2 := by rw [card_erase_of_mem hv₂, hc₂]
  have hsub₁ : ({x, y} : Finset ℝ²) ⊆ s₁.erase v := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx₁
    · exact hy₁
  have hsub₂ : ({x, y} : Finset ℝ²) ⊆ s₂.erase v := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx₂
    · exact hy₂
  have heq₁ : ({x, y} : Finset ℝ²) = s₁.erase v :=
    Finset.eq_of_subset_of_card_le hsub₁ (by omega)
  have heq₂ : ({x, y} : Finset ℝ²) = s₂.erase v :=
    Finset.eq_of_subset_of_card_le hsub₂ (by omega)
  have h_er : s₁.erase v = s₂.erase v := heq₁.symm.trans heq₂
  have hs_eq : s₁ = s₂ := by rw [← insert_erase hv₁, ← insert_erase hv₂, h_er]
  exact hne hs_eq

private lemma column_pts_le_three
    (T B : Finset ℝ²) (v : ℝ²) (hv : v ∈ T \ B)
    (h4 : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) →
      (T.filter (fun p => p ∈ line[ℝ, x, y])).card = 4)
    (L : AffineSubspace ℝ ℝ²)
    (hL : L ∈ (((T \ B).filter (fun p => p ≠ v ∧
      line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))).image (fun p => line[ℝ, v, p]))) :
    (((T \ B).filter (fun p => p ≠ v ∧
      line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))).filter (fun p => p ∈ L)).card ≤ 3 := by
  have hvT : v ∈ T := (mem_sdiff.mp hv).1
  rcases mem_image.mp hL with ⟨p₀, hp₀, rfl⟩
  have hp₀T : p₀ ∈ T := (mem_sdiff.mp (mem_filter.mp hp₀).1).1
  have hp₀_ne : p₀ ≠ v := ((mem_filter.mp hp₀).2).1
  have hp₀_4 : line[ℝ, v, p₀] ∈ linesWithPointsFor 4 (T : Set ℝ²) := ((mem_filter.mp hp₀).2).2
  have hcard4 : (T.filter (fun p => p ∈ line[ℝ, v, p₀])).card = 4 :=
    h4 v hvT p₀ hp₀T hp₀_ne.symm hp₀_4
  have hv_in : v ∈ T.filter (fun p => p ∈ line[ℝ, v, p₀]) :=
    mem_filter.mpr ⟨hvT, mem_line_left v p₀⟩
  have hsub : ((T \ B).filter (fun p => p ≠ v ∧
      line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))).filter (fun p => p ∈ line[ℝ, v, p₀]) ⊆
      (T.filter (fun p => p ∈ line[ℝ, v, p₀])).erase v := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpPv, hpL⟩
    have hpT : p ∈ T := (mem_sdiff.mp (mem_filter.mp hpPv).1).1
    have hp_ne : p ≠ v := ((mem_filter.mp hpPv).2).1
    exact mem_erase.mpr ⟨hp_ne, mem_filter.mpr ⟨hpT, hpL⟩⟩
  have hle := card_le_card hsub
  rw [card_erase_of_mem hv_in, hcard4] at hle
  exact hle

private lemma full_columns_card_bound
    (T B : Finset ℝ²) (v : ℝ²) (hTB : B ⊆ T) (hv : v ∈ T \ B)
    (h4 : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) →
      (T.filter (fun p => p ∈ line[ℝ, x, y])).card = 4)
    (hpencil : T.card < 2 * ((T \ B).filter (fun p => p ≠ v ∧
      line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card) :
    let P_v := (T \ B).filter (fun p => p ≠ v ∧
      line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))
    let C_full := (P_v.image (fun p => line[ℝ, v, p])).filter (fun L =>
      ∀ a ∈ B, a ∉ L)
    T.card < 6 * C_full.card + 4 * B.card := by
  intro P_v C_full
  have hpencil' : T.card < 2 * P_v.card := hpencil
  have hvT : v ∈ T := (mem_sdiff.mp hv).1
  have hvB : v ∉ B := (mem_sdiff.mp hv).2
  let M_v := P_v.image (fun p => line[ℝ, v, p])
  let C_bad := M_v.filter (fun L => ¬ ∀ a ∈ B, a ∉ L)
  have hPv_sub : P_v ⊆ C_full.biUnion (fun L => P_v.filter (fun p => p ∈ L)) ∪
      C_bad.biUnion (fun L => P_v.filter (fun p => p ∈ L)) := by
    intro p hp
    have hL : line[ℝ, v, p] ∈ M_v := mem_image.mpr ⟨p, hp, rfl⟩
    by_cases hgood : ∀ a ∈ B, a ∉ line[ℝ, v, p]
    · exact mem_union.mpr (Or.inl (mem_biUnion.mpr
        ⟨line[ℝ, v, p], mem_filter.mpr ⟨hL, hgood⟩, mem_filter.mpr ⟨hp, mem_line_right v p⟩⟩))
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨line[ℝ, v, p], mem_filter.mpr ⟨hL, hgood⟩, mem_filter.mpr ⟨hp, mem_line_right v p⟩⟩))
  have hgood_le : ∀ L ∈ C_full, (P_v.filter (fun p => p ∈ L)).card ≤ 3 := by
    intro L hL
    exact column_pts_le_three T B v hv h4 L (mem_filter.mp hL).1
  have hbad_le : ∀ L ∈ C_bad, (P_v.filter (fun p => p ∈ L)).card ≤ 2 := by
    intro L hL
    rcases mem_filter.mp hL with ⟨hLM, hnot⟩
    have hex : ∃ a, a ∈ B ∧ a ∈ L := by
      by_contra hall
      exact hnot (fun a haB haL => hall ⟨a, haB, haL⟩)
    rcases hex with ⟨a, haB, haL⟩
    rcases mem_image.mp hLM with ⟨p₀, hp₀, rfl⟩
    have hp₀T : p₀ ∈ T := (mem_sdiff.mp (mem_filter.mp hp₀).1).1
    have hp₀_ne : p₀ ≠ v := ((mem_filter.mp hp₀).2).1
    have hp₀_4 : line[ℝ, v, p₀] ∈ linesWithPointsFor 4 (T : Set ℝ²) := ((mem_filter.mp hp₀).2).2
    have hcard4 : (T.filter (fun p => p ∈ line[ℝ, v, p₀])).card = 4 :=
      h4 v hvT p₀ hp₀T hp₀_ne.symm hp₀_4
    have hv_in : v ∈ T.filter (fun p => p ∈ line[ℝ, v, p₀]) :=
      mem_filter.mpr ⟨hvT, mem_line_left v p₀⟩
    have ha_ne_v : a ≠ v := by
      rintro rfl
      exact hvB haB
    have ha_in : a ∈ (T.filter (fun p => p ∈ line[ℝ, v, p₀])).erase v :=
      mem_erase.mpr ⟨ha_ne_v, mem_filter.mpr ⟨hTB haB, haL⟩⟩
    have hsub : P_v.filter (fun p => p ∈ line[ℝ, v, p₀]) ⊆
        ((T.filter (fun p => p ∈ line[ℝ, v, p₀])).erase v).erase a := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpPv, hpL⟩
      have hpTB : p ∈ T \ B := (mem_filter.mp hpPv).1
      have hpT : p ∈ T := (mem_sdiff.mp hpTB).1
      have hpB : p ∉ B := (mem_sdiff.mp hpTB).2
      have hp_ne_v : p ≠ v := ((mem_filter.mp hpPv).2).1
      have hp_ne_a : p ≠ a := by
        rintro rfl
        exact hpB haB
      exact mem_erase.mpr ⟨hp_ne_a, mem_erase.mpr ⟨hp_ne_v, mem_filter.mpr ⟨hpT, hpL⟩⟩⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem ha_in, card_erase_of_mem hv_in, hcard4] at hle
    exact hle
  have hbad_card : C_bad.card ≤ B.card := by
    have h_one : ∀ L ∈ C_bad, 1 ≤ (B.filter (fun a => a ∈ L)).card := by
      intro L hL
      have hnot := (mem_filter.mp hL).2
      have hex : ∃ a, a ∈ B ∧ a ∈ L := by
        by_contra hall
        exact hnot (fun a haB haL => hall ⟨a, haB, haL⟩)
      rcases hex with ⟨a, haB, haL⟩
      exact Finset.card_pos.mpr ⟨a, mem_filter.mpr ⟨haB, haL⟩⟩
    have h_disj : ∀ L₁ ∈ C_bad, ∀ L₂ ∈ C_bad, L₁ ≠ L₂ →
        Disjoint (B.filter (fun a => a ∈ L₁)) (B.filter (fun a => a ∈ L₂)) := by
      intro L₁ hL₁ L₂ hL₂ hne
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      have haB : a ∈ B := (mem_filter.mp ha₁).1
      have haL₁ : a ∈ L₁ := (mem_filter.mp ha₁).2
      have haL₂ : a ∈ L₂ := (mem_filter.mp ha₂).2
      have hv_ne_a : v ≠ a := by
        rintro rfl
        exact hvB haB
      rcases mem_image.mp (mem_filter.mp hL₁).1 with ⟨p₁, _, hp₁_eq⟩
      rcases mem_image.mp (mem_filter.mp hL₂).1 with ⟨p₂, _, hp₂_eq⟩
      have haL₁' : a ∈ line[ℝ, v, p₁] := by rwa [hp₁_eq]
      have haL₂' : a ∈ line[ℝ, v, p₂] := by rwa [hp₂_eq]
      have heq₁ : line[ℝ, v, a] = L₁ := by
        rw [← hp₁_eq]
        exact line_eq_of_mem hv_ne_a (mem_line_left v p₁) haL₁'
      have heq₂ : line[ℝ, v, a] = L₂ := by
        rw [← hp₂_eq]
        exact line_eq_of_mem hv_ne_a (mem_line_left v p₂) haL₂'
      exact hne (heq₁.symm.trans heq₂)
    calc C_bad.card
        = ∑ _L ∈ C_bad, 1 := by simp
      _ ≤ ∑ L ∈ C_bad, (B.filter (fun a => a ∈ L)).card := Finset.sum_le_sum h_one
      _ = (C_bad.biUnion (fun L => B.filter (fun a => a ∈ L))).card := by
          symm
          exact Finset.card_biUnion (fun L₁ hL₁ L₂ hL₂ hne => by
            simp only [Finset.mem_coe] at hL₁ hL₂
            exact h_disj L₁ hL₁ L₂ hL₂ hne)
      _ ≤ B.card := by
          apply card_le_card
          intro a ha
          rcases mem_biUnion.mp ha with ⟨L, _, haL⟩
          exact (mem_filter.mp haL).1
  have hPv_card : P_v.card ≤ 3 * C_full.card + 2 * B.card := by
    calc P_v.card
        ≤ (C_full.biUnion (fun L => P_v.filter (fun p => p ∈ L)) ∪
           C_bad.biUnion (fun L => P_v.filter (fun p => p ∈ L))).card := card_le_card hPv_sub
      _ ≤ (C_full.biUnion (fun L => P_v.filter (fun p => p ∈ L))).card +
          (C_bad.biUnion (fun L => P_v.filter (fun p => p ∈ L))).card := card_union_le _ _
      _ ≤ (∑ L ∈ C_full, (P_v.filter (fun p => p ∈ L)).card) +
          (∑ L ∈ C_bad, (P_v.filter (fun p => p ∈ L)).card) :=
          Nat.add_le_add card_biUnion_le card_biUnion_le
      _ ≤ (∑ _L ∈ C_full, 3) + (∑ _L ∈ C_bad, 2) :=
          Nat.add_le_add (Finset.sum_le_sum hgood_le) (Finset.sum_le_sum hbad_le)
      _ = C_full.card * 3 + C_bad.card * 2 := by simp
      _ ≤ 3 * C_full.card + 2 * B.card := by omega
  omega

private lemma delta_v_pair_props
    (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²) (v : ℝ²) (s : Finset ℝ²)
    (hs : s ∈ (((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
        (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
          p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).filter
      (fun s => v ∈ s))
    {x y : ℝ²}
    (hxy_mem : (x, y) ∈ ((s.erase v) ×ˢ (s.erase v)).filter (fun xy => xy.1 ≠ xy.2)) :
    let P_v := (T \ B).filter (fun p => p ≠ v ∧
      line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))
    let C_full := (P_v.image (fun p => line[ℝ, v, p])).filter (fun L =>
      ∀ a ∈ B, a ∉ L)
    let F_v := C_full.filter (fun L =>
      ∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ L → q ∈ L → Disjoint (W p) (W q))
    let pairsTB := ((T \ B) ×ˢ (T \ B)).filter (fun xy => xy.1 ≠ xy.2)
    let goodTransversals := (pairsTB.image (fun xy => line[ℝ, xy.1, xy.2])).filter (fun L =>
      v ∉ L ∧
      L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ L) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ L → q ∈ L → Disjoint (W p) (W q)))
    x ∈ P_v ∧ y ∈ P_v ∧ line[ℝ, v, x] ∈ F_v ∧ line[ℝ, v, y] ∈ F_v ∧
      line[ℝ, v, x] ≠ line[ℝ, v, y] ∧
      affineSpan ℝ ((s.erase v : Finset ℝ²) : Set ℝ²) = line[ℝ, x, y] ∧
      line[ℝ, x, y] ∈ goodTransversals := by
  intro P_v C_full F_v pairsTB goodTransversals
  rcases mem_filter.mp hs with ⟨hsΔ, hv_s⟩
  rcases mem_filter.mp hsΔ with ⟨hs_pow, hnc, hedges⟩
  rcases mem_powersetCard.mp hs_pow with ⟨hs_sub, hs_card⟩
  rcases mem_filter.mp hxy_mem with ⟨hxy_prod, hxy_ne⟩
  rcases mem_product.mp hxy_prod with ⟨hx_er, hy_er⟩
  rcases mem_erase.mp hx_er with ⟨hx_ne_v, hx_s⟩
  rcases mem_erase.mp hy_er with ⟨hy_ne_v, hy_s⟩
  have hx_TB : x ∈ T \ B := hs_sub hx_s
  have hy_TB : y ∈ T \ B := hs_sub hy_s
  have her_card : (s.erase v).card = 2 := by
    rw [card_erase_of_mem hv_s, hs_card]
  have hx_not_y : x ∉ ({y} : Finset ℝ²) := by simp [hxy_ne]
  have hpair_card : ({x, y} : Finset ℝ²).card = 2 := by simp [hx_not_y]
  have hpair_sub : ({x, y} : Finset ℝ²) ⊆ s.erase v := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx_er
    · exact hy_er
  have her_eq : ({x, y} : Finset ℝ²) = s.erase v :=
    Finset.eq_of_subset_of_card_le hpair_sub (by omega)
  have hs_eq : s = insert v ({x, y} : Finset ℝ²) := by
    rw [← insert_erase hv_s, her_eq]
  have hv_not_xy : v ∉ line[ℝ, x, y] := by
    intro hv_in
    apply hnc
    have hs_set : (s : Set ℝ²) = ({v, x, y} : Set ℝ²) := by
      ext z
      rw [hs_eq]
      simp
    rw [hs_set]
    exact collinear_of_mem_line hv_in
  have hcol_ne : line[ℝ, v, x] ≠ line[ℝ, v, y] := by
    intro heq
    apply hnc
    have hy_in : y ∈ line[ℝ, v, x] := by
      rw [heq]
      exact mem_line_right v y
    have hs_set : (s : Set ℝ²) = ({y, v, x} : Set ℝ²) := by
      ext z
      rw [hs_eq]
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hs_set]
    exact collinear_of_mem_line hy_in
  obtain ⟨hvx_4, hvx_B, hvx_W⟩ := hedges v hv_s x hx_s hx_ne_v.symm
  obtain ⟨hvy_4, hvy_B, hvy_W⟩ := hedges v hv_s y hy_s hy_ne_v.symm
  obtain ⟨hxy_4, hxy_B, hxy_W⟩ := hedges x hx_s y hy_s hxy_ne
  have hx_Pv : x ∈ P_v := mem_filter.mpr ⟨hx_TB, hx_ne_v, hvx_4⟩
  have hy_Pv : y ∈ P_v := mem_filter.mpr ⟨hy_TB, hy_ne_v, hvy_4⟩
  have hvx_F : line[ℝ, v, x] ∈ F_v :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨x, hx_Pv, rfl⟩, hvx_B⟩, hvx_W⟩
  have hvy_F : line[ℝ, v, y] ∈ F_v :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨y, hy_Pv, rfl⟩, hvy_B⟩, hvy_W⟩
  have hopp : affineSpan ℝ ((s.erase v : Finset ℝ²) : Set ℝ²) = line[ℝ, x, y] := by
    rw [← her_eq]
    congr 1
    ext z
    simp
  have hxy_good : line[ℝ, x, y] ∈ goodTransversals := by
    refine mem_filter.mpr ⟨?_, hv_not_xy, hxy_4, hxy_B, hxy_W⟩
    exact mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx_TB, hy_TB⟩, hxy_ne⟩, rfl⟩
  exact ⟨hx_Pv, hy_Pv, hvx_F, hvy_F, hcol_ne, hopp, hxy_good⟩

private lemma adm_columns_card_bound
    (c : ℕ) (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²) (v : ℝ²) (hv : v ∈ T \ B)
    (h4 : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) →
      (T.filter (fun p => p ∈ line[ℝ, x, y])).card = 4)
    (hdeg : 3 * T.card ^ 2 ≤ c * ((((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
        (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
          p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).filter
      (fun s => v ∈ s)).card) :
    let P_v := (T \ B).filter (fun p => p ≠ v ∧
      line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))
    let C_full := (P_v.image (fun p => line[ℝ, v, p])).filter (fun L =>
      ∀ a ∈ B, a ∉ L)
    let F_v := C_full.filter (fun L =>
      ∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ L → q ∈ L → Disjoint (W p) (W q))
    2 * T.card ^ 2 ≤ 3 * c * (F_v.card * (F_v.card - 1)) := by
  intro P_v C_full F_v
  let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
  let Δ_v := Δ.filter (fun s => v ∈ s)
  have hdeg' : 3 * T.card ^ 2 ≤ c * Δ_v.card := hdeg
  let colPairs := (F_v ×ˢ F_v).filter (fun CC => CC.1 ≠ CC.2)
  let ordPairs := colPairs.biUnion (fun CC =>
    (P_v.filter (fun p => p ∈ CC.1)) ×ˢ (P_v.filter (fun p => p ∈ CC.2)))
  let spairs : Finset ℝ² → Finset (ℝ² × ℝ²) :=
    fun s => ((s.erase v) ×ˢ (s.erase v)).filter (fun xy => xy.1 ≠ xy.2)
  have hcol_le9 : ∀ CC ∈ colPairs,
      ((P_v.filter (fun p => p ∈ CC.1)) ×ˢ (P_v.filter (fun p => p ∈ CC.2))).card ≤ 9 := by
    intro CC hCC
    rcases mem_product.mp (mem_filter.mp hCC).1 with ⟨hC₁, hC₂⟩
    have h₁ : (P_v.filter (fun p => p ∈ CC.1)).card ≤ 3 :=
      column_pts_le_three T B v hv h4 CC.1 (mem_filter.mp (mem_filter.mp hC₁).1).1
    have h₂ : (P_v.filter (fun p => p ∈ CC.2)).card ≤ 3 :=
      column_pts_le_three T B v hv h4 CC.2 (mem_filter.mp (mem_filter.mp hC₂).1).1
    rw [card_product]
    exact Nat.mul_le_mul h₁ h₂
  have hord_le : ordPairs.card ≤ 9 * (F_v.card * (F_v.card - 1)) := by
    calc ordPairs.card
        ≤ ∑ CC ∈ colPairs,
            ((P_v.filter (fun p => p ∈ CC.1)) ×ˢ (P_v.filter (fun p => p ∈ CC.2))).card :=
          card_biUnion_le
      _ ≤ ∑ _CC ∈ colPairs, 9 := Finset.sum_le_sum hcol_le9
      _ = colPairs.card * 9 := by simp
      _ = (F_v.card * (F_v.card - 1)) * 9 := by
          dsimp only [colPairs]
          rw [card_distinct_pairs]
      _ = 9 * (F_v.card * (F_v.card - 1)) := by ring
  have hsp_card : ∀ s ∈ Δ_v, (spairs s).card = 2 := by
    intro s hs
    rcases mem_filter.mp hs with ⟨hsΔ, hv_s⟩
    have hs_card : s.card = 3 := (mem_powersetCard.mp (mem_filter.mp hsΔ).1).2
    have her_card : (s.erase v).card = 2 := by
      rw [card_erase_of_mem hv_s, hs_card]
    dsimp only [spairs]
    rw [card_distinct_pairs, her_card]
  have hsp_disj : ∀ s₁ ∈ Δ_v, ∀ s₂ ∈ Δ_v, s₁ ≠ s₂ → Disjoint (spairs s₁) (spairs s₂) := by
    intro s₁ hs₁ s₂ hs₂ hne
    rcases mem_filter.mp hs₁ with ⟨hs₁Δ, hv₁⟩
    rcases mem_filter.mp hs₂ with ⟨hs₂Δ, hv₂⟩
    have hc₁ : s₁.card = 3 := (mem_powersetCard.mp (mem_filter.mp hs₁Δ).1).2
    have hc₂ : s₂.card = 3 := (mem_powersetCard.mp (mem_filter.mp hs₂Δ).1).2
    exact erase_pairs_disjoint hv₁ hv₂ hc₁ hc₂ hne
  have hsub : Δ_v.biUnion spairs ⊆ ordPairs := by
    intro pq hpq
    rcases mem_biUnion.mp hpq with ⟨s, hs, hpq_s⟩
    rcases pq with ⟨x, y⟩
    obtain ⟨hx_Pv, hy_Pv, hvx_F, hvy_F, hcol_ne, _, _⟩ :=
      delta_v_pair_props T B W v s hs hpq_s
    refine mem_biUnion.mpr ⟨(line[ℝ, v, x], line[ℝ, v, y]), ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hvx_F, hvy_F⟩, hcol_ne⟩
    · exact mem_product.mpr ⟨mem_filter.mpr ⟨hx_Pv, mem_line_right v x⟩,
        mem_filter.mpr ⟨hy_Pv, mem_line_right v y⟩⟩
  have h2deg : 2 * Δ_v.card ≤ 9 * (F_v.card * (F_v.card - 1)) := by
    have hbi : (Δ_v.biUnion spairs).card = 2 * Δ_v.card := by
      rw [Finset.card_biUnion (fun s₁ hs₁ s₂ hs₂ hne => by
        simp only [Finset.mem_coe] at hs₁ hs₂
        exact hsp_disj s₁ hs₁ s₂ hs₂ hne)]
      rw [Finset.sum_congr rfl hsp_card, Finset.sum_const]
      simp [Nat.mul_comm]
    calc 2 * Δ_v.card
        = (Δ_v.biUnion spairs).card := hbi.symm
      _ ≤ ordPairs.card := card_le_card hsub
      _ ≤ 9 * (F_v.card * (F_v.card - 1)) := hord_le
  have h6 : 6 * T.card ^ 2 ≤ 9 * (c * (F_v.card * (F_v.card - 1))) := by
    calc 6 * T.card ^ 2
        = 2 * (3 * T.card ^ 2) := by ring
      _ ≤ 2 * (c * Δ_v.card) := Nat.mul_le_mul_left 2 hdeg'
      _ = c * (2 * Δ_v.card) := by ring
      _ ≤ c * (9 * (F_v.card * (F_v.card - 1))) := Nat.mul_le_mul_left c h2deg
      _ = 9 * (c * (F_v.card * (F_v.card - 1))) := by ring
  have hgoal : 2 * T.card ^ 2 ≤ 3 * (c * (F_v.card * (F_v.card - 1))) := by omega
  simpa only [mul_assoc] using hgoal

private lemma triangle_deg_le_transversals_sharp
    (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²) (v : ℝ²)
    (h4 : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) →
      (T.filter (fun p => p ∈ line[ℝ, x, y])).card = 4) :
    let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
        (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
          p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
    let P_v := (T \ B).filter (fun p => p ≠ v ∧
      line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))
    let C_full := (P_v.image (fun p => line[ℝ, v, p])).filter (fun L =>
      ∀ a ∈ B, a ∉ L)
    let F_v := C_full.filter (fun L =>
      ∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ L → q ∈ L → Disjoint (W p) (W q))
    let pairsTB := ((T \ B) ×ˢ (T \ B)).filter (fun xy => xy.1 ≠ xy.2)
    let goodTransversals := (pairsTB.image (fun xy => line[ℝ, xy.1, xy.2])).filter (fun L =>
      v ∉ L ∧
      L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ L) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ L → q ∈ L → Disjoint (W p) (W q)))
    let L₂ := goodTransversals.filter (fun L =>
      (F_v.filter (fun col => ∃ p ∈ T \ B, p ∈ L ∧ p ∈ col)).card = 2)
    let L₃ := goodTransversals.filter (fun L =>
      3 ≤ (F_v.filter (fun col => ∃ p ∈ T \ B, p ∈ L ∧ p ∈ col)).card)
    (Δ.filter (fun s => v ∈ s)).card ≤ L₂.card + 6 * L₃.card := by
  intro Δ P_v C_full F_v pairsTB goodTransversals L₂ L₃
  let Δ_v := Δ.filter (fun s => v ∈ s)
  let oppLine : Finset ℝ² → AffineSubspace ℝ ℝ² :=
    fun s => affineSpan ℝ ((s.erase v : Finset ℝ²) : Set ℝ²)
  let hitCols : AffineSubspace ℝ ℝ² → Finset (AffineSubspace ℝ ℝ²) :=
    fun L => F_v.filter (fun col => ∃ p ∈ T \ B, p ∈ L ∧ p ∈ col)
  let hitPts : AffineSubspace ℝ ℝ² → Finset ℝ² :=
    fun L => (T \ B).filter (fun p => p ∈ L ∧ line[ℝ, v, p] ∈ F_v)
  have hitCols_card_eq : ∀ L ∈ goodTransversals, (hitCols L).card = (hitPts L).card := by
    intro L hL
    rcases mem_filter.mp hL with ⟨hL_img, hv_not_L, _, _, _⟩
    rcases mem_image.mp hL_img with ⟨⟨x₀, y₀⟩, _, hL_eq⟩
    have h_img_eq : hitCols L = (hitPts L).image (fun p => line[ℝ, v, p]) := by
      ext col
      simp only [hitCols, hitPts, mem_filter, mem_image]
      constructor
      · rintro ⟨hcolF, p, hpTB, hpL, hpcol⟩
        have hcolM : col ∈ P_v.image (fun q => line[ℝ, v, q]) :=
          (mem_filter.mp (mem_filter.mp hcolF).1).1
        rcases mem_image.mp hcolM with ⟨p₀, _, hp₀_eq⟩
        have hv_ne_p : v ≠ p := by
          rintro rfl
          exact hv_not_L hpL
        have hv_col : v ∈ line[ℝ, v, p₀] := mem_line_left v p₀
        have hp_col₀ : p ∈ line[ℝ, v, p₀] := by rwa [hp₀_eq]
        have heq_vp : line[ℝ, v, p] = col := by
          rw [← hp₀_eq]
          exact line_eq_of_mem hv_ne_p hv_col hp_col₀
        refine ⟨p, ⟨hpTB, hpL, ?_⟩, heq_vp⟩
        rwa [heq_vp]
      · rintro ⟨p, ⟨hpTB, hpL, hpF⟩, rfl⟩
        exact ⟨hpF, p, hpTB, hpL, mem_line_right v p⟩
    have h_inj : Set.InjOn (fun p => line[ℝ, v, p]) (hitPts L) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, hitPts, mem_filter] at hp₁ hp₂
      by_contra hp₁₂
      have hp₁_L₀ : p₁ ∈ line[ℝ, x₀, y₀] := by
        rw [hL_eq]
        exact hp₁.2.1
      have hp₂_L₀ : p₂ ∈ line[ℝ, x₀, y₀] := by
        rw [hL_eq]
        exact hp₂.2.1
      have h_lineL : line[ℝ, p₁, p₂] = L := by
        rw [← hL_eq]
        exact line_eq_of_mem hp₁₂ hp₁_L₀ hp₂_L₀
      have hp₂_vp₁ : p₂ ∈ line[ℝ, v, p₁] := by
        have heq' : line[ℝ, v, p₁] = line[ℝ, v, p₂] := heq
        rw [heq']
        exact mem_line_right v p₂
      have h_lineV : line[ℝ, p₁, p₂] = line[ℝ, v, p₁] :=
        line_eq_of_mem hp₁₂ (mem_line_right v p₁) hp₂_vp₁
      have hLV : L = line[ℝ, v, p₁] := h_lineL.symm.trans h_lineV
      have hvL : v ∈ L := by
        rw [hLV]
        exact mem_line_left v p₁
      exact hv_not_L hvL
    rw [h_img_eq, Finset.card_image_of_injOn h_inj]
  have hitPts_card_le_four : ∀ L ∈ goodTransversals, (hitPts L).card ≤ 4 := by
    intro L hL
    rcases mem_filter.mp hL with ⟨hL_img, _, hL_4, _, _⟩
    rcases mem_image.mp hL_img with ⟨⟨x₀, y₀⟩, hxy₀_mem, rfl⟩
    rcases mem_filter.mp hxy₀_mem with ⟨hxy₀_prod, hxy₀_ne⟩
    rcases mem_product.mp hxy₀_prod with ⟨hx₀_TB, hy₀_TB⟩
    have hx₀_T : x₀ ∈ T := (mem_sdiff.mp hx₀_TB).1
    have hy₀_T : y₀ ∈ T := (mem_sdiff.mp hy₀_TB).1
    have hcard4 : (T.filter (fun p => p ∈ line[ℝ, x₀, y₀])).card = 4 :=
      h4 x₀ hx₀_T y₀ hy₀_T hxy₀_ne hL_4
    have hsub : hitPts (line[ℝ, x₀, y₀]) ⊆ T.filter (fun p => p ∈ line[ℝ, x₀, y₀]) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpTB, hpL, _⟩
      exact mem_filter.mpr ⟨(mem_sdiff.mp hpTB).1, hpL⟩
    have hle := card_le_card hsub
    rw [hcard4] at hle
    exact hle
  have hfib_two : ∀ L : AffineSubspace ℝ ℝ²,
      2 * (Δ_v.filter (fun s => oppLine s = L)).card ≤
        (hitPts L).card * ((hitPts L).card - 1) := by
    intro L
    let fib := Δ_v.filter (fun s => oppLine s = L)
    let spairs : Finset ℝ² → Finset (ℝ² × ℝ²) :=
      fun s => ((s.erase v) ×ˢ (s.erase v)).filter (fun xy => xy.1 ≠ xy.2)
    have hsp_card : ∀ s ∈ fib, (spairs s).card = 2 := by
      intro s hs
      have hsΔv : s ∈ Δ_v := (mem_filter.mp hs).1
      rcases mem_filter.mp hsΔv with ⟨hsΔ, hv_s⟩
      have hs_card : s.card = 3 := (mem_powersetCard.mp (mem_filter.mp hsΔ).1).2
      have her_card : (s.erase v).card = 2 := by
        rw [card_erase_of_mem hv_s, hs_card]
      dsimp only [spairs]
      rw [card_distinct_pairs, her_card]
    have hsp_disj : ∀ s₁ ∈ fib, ∀ s₂ ∈ fib, s₁ ≠ s₂ → Disjoint (spairs s₁) (spairs s₂) := by
      intro s₁ hs₁ s₂ hs₂ hne
      rcases mem_filter.mp (mem_filter.mp hs₁).1 with ⟨hs₁Δ, hv₁⟩
      rcases mem_filter.mp (mem_filter.mp hs₂).1 with ⟨hs₂Δ, hv₂⟩
      have hc₁ : s₁.card = 3 := (mem_powersetCard.mp (mem_filter.mp hs₁Δ).1).2
      have hc₂ : s₂.card = 3 := (mem_powersetCard.mp (mem_filter.mp hs₂Δ).1).2
      exact erase_pairs_disjoint hv₁ hv₂ hc₁ hc₂ hne
    have hsub : fib.biUnion spairs ⊆
        ((hitPts L) ×ˢ (hitPts L)).filter (fun xy => xy.1 ≠ xy.2) := by
      intro pq hpq
      rcases mem_biUnion.mp hpq with ⟨s, hs_fib, hpq_s⟩
      rcases mem_filter.mp hs_fib with ⟨hsΔv, hopp_eq⟩
      rcases pq with ⟨x, y⟩
      obtain ⟨_, _, hvx_F, hvy_F, _, hopp_xy, _⟩ :=
        delta_v_pair_props T B W v s hsΔv hpq_s
      have hL_eq : line[ℝ, x, y] = L := hopp_xy.symm.trans hopp_eq
      rcases mem_filter.mp hpq_s with ⟨hxy_prod, hxy_ne⟩
      rcases mem_product.mp hxy_prod with ⟨hx_er, hy_er⟩
      rcases mem_filter.mp hsΔv with ⟨hsΔ, _⟩
      have hs_sub : s ⊆ T \ B := (mem_powersetCard.mp (mem_filter.mp hsΔ).1).1
      have hx_TB : x ∈ T \ B := hs_sub (mem_erase.mp hx_er).2
      have hy_TB : y ∈ T \ B := hs_sub (mem_erase.mp hy_er).2
      have hx_L : x ∈ L := by
        rw [← hL_eq]
        exact mem_line_left x y
      have hy_L : y ∈ L := by
        rw [← hL_eq]
        exact mem_line_right x y
      have hx_hit : x ∈ hitPts L := mem_filter.mpr ⟨hx_TB, hx_L, hvx_F⟩
      have hy_hit : y ∈ hitPts L := mem_filter.mpr ⟨hy_TB, hy_L, hvy_F⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx_hit, hy_hit⟩, hxy_ne⟩
    have hbi : (fib.biUnion spairs).card = 2 * fib.card := by
      rw [Finset.card_biUnion (fun s₁ hs₁ s₂ hs₂ hne => by
        simp only [Finset.mem_coe] at hs₁ hs₂
        exact hsp_disj s₁ hs₁ s₂ hs₂ hne)]
      rw [Finset.sum_congr rfl hsp_card, Finset.sum_const]
      simp [Nat.mul_comm]
    calc 2 * fib.card
        = (fib.biUnion spairs).card := hbi.symm
      _ ≤ (((hitPts L) ×ˢ (hitPts L)).filter (fun xy => xy.1 ≠ xy.2)).card := card_le_card hsub
      _ = (hitPts L).card * ((hitPts L).card - 1) := card_distinct_pairs (hitPts L)
  have hΔ_sub : Δ_v ⊆ L₂.biUnion (fun L => Δ_v.filter (fun s => oppLine s = L)) ∪
      L₃.biUnion (fun L => Δ_v.filter (fun s => oppLine s = L)) := by
    intro s hs
    rcases mem_filter.mp hs with ⟨hsΔ, hv_s⟩
    have hs_card : s.card = 3 := (mem_powersetCard.mp (mem_filter.mp hsΔ).1).2
    have her_card : (s.erase v).card = 2 := by
      rw [card_erase_of_mem hv_s, hs_card]
    rcases Finset.card_eq_two.mp her_card with ⟨x, y, hxy, her_eq⟩
    have hxy_mem : (x, y) ∈ ((s.erase v) ×ˢ (s.erase v)).filter (fun xy => xy.1 ≠ xy.2) := by
      rw [her_eq]
      simp [hxy]
    obtain ⟨hx_Pv, hy_Pv, hvx_F, hvy_F, _, hopp_xy, hxy_good⟩ :=
      delta_v_pair_props T B W v s hs hxy_mem
    have hopp_eq : oppLine s = line[ℝ, x, y] := hopp_xy
    have hopp_good : oppLine s ∈ goodTransversals := by
      rw [hopp_eq]
      exact hxy_good
    have hx_TB : x ∈ T \ B := (mem_filter.mp hx_Pv).1
    have hy_TB : y ∈ T \ B := (mem_filter.mp hy_Pv).1
    have hx_opp : x ∈ oppLine s := by
      rw [hopp_eq]
      exact mem_line_left x y
    have hy_opp : y ∈ oppLine s := by
      rw [hopp_eq]
      exact mem_line_right x y
    have hx_hit : x ∈ hitPts (oppLine s) := mem_filter.mpr ⟨hx_TB, hx_opp, hvx_F⟩
    have hy_hit : y ∈ hitPts (oppLine s) := mem_filter.mpr ⟨hy_TB, hy_opp, hvy_F⟩
    have hx_not_y : x ∉ ({y} : Finset ℝ²) := by simp [hxy]
    have hpair_card : ({x, y} : Finset ℝ²).card = 2 := by simp [hx_not_y]
    have hpair_sub : ({x, y} : Finset ℝ²) ⊆ hitPts (oppLine s) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx_hit
      · exact hy_hit
    have h2_le_pts : 2 ≤ (hitPts (oppLine s)).card := by
      have hle := card_le_card hpair_sub
      omega
    have h2_le_cols : 2 ≤ (hitCols (oppLine s)).card := by
      rw [hitCols_card_eq (oppLine s) hopp_good]
      exact h2_le_pts
    have hcases : (hitCols (oppLine s)).card = 2 ∨ 3 ≤ (hitCols (oppLine s)).card := by omega
    rcases hcases with h_eq2 | h_ge3
    · exact mem_union.mpr (Or.inl (mem_biUnion.mpr
        ⟨oppLine s, mem_filter.mpr ⟨hopp_good, h_eq2⟩, mem_filter.mpr ⟨hs, rfl⟩⟩))
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨oppLine s, mem_filter.mpr ⟨hopp_good, h_ge3⟩, mem_filter.mpr ⟨hs, rfl⟩⟩))
  have hfib_L₂ : ∀ L ∈ L₂, (Δ_v.filter (fun s => oppLine s = L)).card ≤ 1 := by
    intro L hL
    rcases mem_filter.mp hL with ⟨hL_good, hL_two⟩
    have h_pts : (hitPts L).card = 2 := (hitCols_card_eq L hL_good).symm.trans hL_two
    have h2 := hfib_two L
    rw [h_pts] at h2
    omega
  have hfib_L₃ : ∀ L ∈ L₃, (Δ_v.filter (fun s => oppLine s = L)).card ≤ 6 := by
    intro L hL
    rcases mem_filter.mp hL with ⟨hL_good, _⟩
    have h_le4 : (hitPts L).card ≤ 4 := hitPts_card_le_four L hL_good
    have h_sub : (hitPts L).card - 1 ≤ 3 := by omega
    have h_mul : (hitPts L).card * ((hitPts L).card - 1) ≤ 12 :=
      Nat.mul_le_mul h_le4 h_sub
    have h2 := hfib_two L
    omega
  calc Δ_v.card
      ≤ (L₂.biUnion (fun L => Δ_v.filter (fun s => oppLine s = L)) ∪
         L₃.biUnion (fun L => Δ_v.filter (fun s => oppLine s = L))).card :=
        card_le_card hΔ_sub
    _ ≤ (L₂.biUnion (fun L => Δ_v.filter (fun s => oppLine s = L))).card +
        (L₃.biUnion (fun L => Δ_v.filter (fun s => oppLine s = L))).card :=
        card_union_le _ _
    _ ≤ (∑ L ∈ L₂, (Δ_v.filter (fun s => oppLine s = L)).card) +
        (∑ L ∈ L₃, (Δ_v.filter (fun s => oppLine s = L)).card) :=
        Nat.add_le_add card_biUnion_le card_biUnion_le
    _ ≤ (∑ _L ∈ L₂, 1) + (∑ _L ∈ L₃, 6) :=
        Nat.add_le_add (Finset.sum_le_sum hfib_L₂) (Finset.sum_le_sum hfib_L₃)
    _ = L₂.card + L₃.card * 6 := by simp
    _ = L₂.card + 6 * L₃.card := by ring

private lemma triangle_deg_le_six_transversals
    (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²) (v : ℝ²)
    (h4 : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) →
      (T.filter (fun p => p ∈ line[ℝ, x, y])).card = 4) :
    let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
        (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
          p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
    let P_v := (T \ B).filter (fun p => p ≠ v ∧
      line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))
    let C_full := (P_v.image (fun p => line[ℝ, v, p])).filter (fun L =>
      ∀ a ∈ B, a ∉ L)
    let F_v := C_full.filter (fun L =>
      ∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ L → q ∈ L → Disjoint (W p) (W q))
    let pairsTB := ((T \ B) ×ˢ (T \ B)).filter (fun xy => xy.1 ≠ xy.2)
    let goodTransversals := (pairsTB.image (fun xy => line[ℝ, xy.1, xy.2])).filter (fun L =>
      v ∉ L ∧
      L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ L) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ L → q ∈ L → Disjoint (W p) (W q)))
    let L₂ := goodTransversals.filter (fun L =>
      (F_v.filter (fun col => ∃ p ∈ T \ B, p ∈ L ∧ p ∈ col)).card = 2)
    let L₃ := goodTransversals.filter (fun L =>
      3 ≤ (F_v.filter (fun col => ∃ p ∈ T \ B, p ∈ L ∧ p ∈ col)).card)
    (Δ.filter (fun s => v ∈ s)).card ≤ 6 * (L₂.card + L₃.card) := by
  intro Δ P_v C_full F_v pairsTB goodTransversals L₂ L₃
  have hsharp : (Δ.filter (fun s => v ∈ s)).card ≤ L₂.card + 6 * L₃.card :=
    triangle_deg_le_transversals_sharp T B W v h4
  omega

/-- Under `NonCollinearFor 5`, every four-rich line spanned by two distinct points of `T`
contains exactly four points of `T`. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², NonCollinearFor 5 (T : Set ℝ²) →
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) →
      (T.filter (fun p => p ∈ line[ℝ, x, y])).card = 4

/-- Transversal four-rich line bound across the full-column pencil at `v`, after eliminating
the triangle hypergraph `Δ`, the global degree-square sum, the 2-rich line parameter `K`,
and the `B.card ^ 4` bound, and transferring both degree hypotheses at `v` into explicit
full-column and transversal line-count inequalities. -/
def H2 : Prop :=
  ∀ c C : ℕ, 6 ≤ c →
    ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        ∀ v ∈ T \ B,
          let P_v := (T \ B).filter (fun p => p ≠ v ∧
            line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))
          let C_full := (P_v.image (fun p => line[ℝ, v, p])).filter (fun L =>
            ∀ a ∈ B, a ∉ L)
          let F_v := C_full.filter (fun L =>
            ∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ L → q ∈ L → Disjoint (W p) (W q))
          let pairsTB := ((T \ B) ×ˢ (T \ B)).filter (fun xy => xy.1 ≠ xy.2)
          let goodTransversals := (pairsTB.image (fun xy => line[ℝ, xy.1, xy.2])).filter (fun L =>
            v ∉ L ∧
            L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ L) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ L → q ∈ L → Disjoint (W p) (W q)))
          let L₂ := goodTransversals.filter (fun L =>
            (F_v.filter (fun col => ∃ p ∈ T \ B, p ∈ L ∧ p ∈ col)).card = 2)
          let L₃ := goodTransversals.filter (fun L =>
            3 ≤ (F_v.filter (fun col => ∃ p ∈ T \ B, p ∈ L ∧ p ∈ col)).card)
          T.card < 6 * C_full.card + 4 * B.card →
          2 * T.card ^ 2 ≤ 3 * c * (F_v.card * (F_v.card - 1)) →
          T.card ^ 2 ≤ 2 * c * (L₂.card + L₃.card) →
          c * (L₂.card + 6 * L₃.card) < 3 * T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1.H2
  intro c C hc
  obtain ⟨N, hN⟩ := h2 c C hc
  refine ⟨0, N, ?_⟩
  intro T B hm0 hm1 hm2 hm3 _hm4 W hW _hTB4 Δ v hv hdeg hpencil
  have h4 := h1 T hm1
  let P_v := (T \ B).filter (fun p => p ≠ v ∧
    line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let C_full := (P_v.image (fun p => line[ℝ, v, p])).filter (fun L =>
    ∀ a ∈ B, a ∉ L)
  let F_v := C_full.filter (fun L =>
    ∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
      p ∈ L → q ∈ L → Disjoint (W p) (W q))
  let pairsTB := ((T \ B) ×ˢ (T \ B)).filter (fun xy => xy.1 ≠ xy.2)
  let goodTransversals := (pairsTB.image (fun xy => line[ℝ, xy.1, xy.2])).filter (fun L =>
    v ∉ L ∧
    L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
    (∀ a ∈ B, a ∉ L) ∧
    (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
      p ∈ L → q ∈ L → Disjoint (W p) (W q)))
  let L₂ := goodTransversals.filter (fun L =>
    (F_v.filter (fun col => ∃ p ∈ T \ B, p ∈ L ∧ p ∈ col)).card = 2)
  let L₃ := goodTransversals.filter (fun L =>
    3 ≤ (F_v.filter (fun col => ∃ p ∈ T \ B, p ∈ L ∧ p ∈ col)).card)
  have hCfull : T.card < 6 * C_full.card + 4 * B.card :=
    full_columns_card_bound T B v hm2 hv h4 hpencil
  have hFv : 2 * T.card ^ 2 ≤ 3 * c * (F_v.card * (F_v.card - 1)) :=
    adm_columns_card_bound c T B W v hv h4 hdeg
  have hsharp : (Δ.filter (fun s => v ∈ s)).card ≤ L₂.card + 6 * L₃.card :=
    triangle_deg_le_transversals_sharp T B W v h4
  have hsix : (Δ.filter (fun s => v ∈ s)).card ≤ 6 * (L₂.card + L₃.card) :=
    triangle_deg_le_six_transversals T B W v h4
  have h3_low : 3 * T.card ^ 2 ≤ 3 * (2 * c * (L₂.card + L₃.card)) := by
    calc 3 * T.card ^ 2
        ≤ c * (Δ.filter (fun s => v ∈ s)).card := hdeg
      _ ≤ c * (6 * (L₂.card + L₃.card)) := Nat.mul_le_mul_left c hsix
      _ = 3 * (2 * c * (L₂.card + L₃.card)) := by ring
  have hL_low : T.card ^ 2 ≤ 2 * c * (L₂.card + L₃.card) := by
    have h_aux : 3 * T.card ^ 2 ≤ 3 * (2 * (c * (L₂.card + L₃.card))) := by
      simpa only [mul_assoc] using h3_low
    have h_res : T.card ^ 2 ≤ 2 * (c * (L₂.card + L₃.card)) := by omega
    simpa only [mul_assoc] using h_res
  have hcontra : c * (L₂.card + 6 * L₃.card) < 3 * T.card ^ 2 :=
    hN T B hm0 hm1 hm2 hm3 W hW v hv hCfull hFv hL_low
  have h_up : 3 * T.card ^ 2 ≤ c * (L₂.card + 6 * L₃.card) :=
    le_trans hdeg (Nat.mul_le_mul_left c hsharp)
  have hfalse : False := by omega
  exact False.elim hfalse

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1_H2_R1
