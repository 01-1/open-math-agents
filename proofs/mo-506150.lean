import OMAStatements.S_mo_506150

open Set OMA.S_mo_506150
open scoped BigOperators

noncomputable section

namespace PolytopeFacets

variable {d : ℕ}

lemma hull_level (V : Finset (Point d)) (ℓ : Point d →ₗ[ℝ] ℝ) (c : ℝ)
    (hℓ : ∀ y ∈ V, ℓ y ≤ c) :
    convexHull ℝ (V : Set (Point d)) ∩ {y | ℓ y = c} =
      convexHull ℝ (↑(V.filter fun y => ℓ y = c) : Set (Point d)) := by
  classical
  let T := V.filter fun y => ℓ y = c
  ext x
  constructor
  · intro hx
    have hxc : ℓ x = c := hx.2
    obtain ⟨w, hw₀, hw₁, hwx⟩ := Finset.mem_convexHull'.mp hx.1
    have hsum_ℓ : ∑ y ∈ V, w y * ℓ y = c := calc
      _ = ℓ (∑ y ∈ V, w y • y) := by rw [map_sum]; simp
      _ = ℓ x := congrArg ℓ hwx
      _ = c := hxc
    have hsum : ∑ y ∈ V, w y * (c - ℓ y) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul, hsum_ℓ, sub_self]
    have hz (y : Point d) (hy : y ∈ V) (hne : ℓ y ≠ c) : w y = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (fun z hz => mul_nonneg (hw₀ z hz) (sub_nonneg.mpr (hℓ z hz)))).mp hsum y hy
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne.symm)
    change x ∈ convexHull ℝ (T : Set (Point d))
    apply Finset.mem_convexHull'.mpr
    refine ⟨w, fun y hy => hw₀ y (Finset.mem_filter.mp hy).1, ?_, ?_⟩
    · rw [← hw₁]
      simp only [T, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hc : ℓ y = c
      · simp [hc]
      · simp [hc, hz y hy hc]
    · rw [← hwx]
      simp only [T, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hc : ℓ y = c
      · simp [hc]
      · simp [hc, hz y hy hc]
  · change x ∈ convexHull ℝ (T : Set (Point d)) → _
    intro hx
    refine ⟨convexHull_mono (show (T : Set (Point d)) ⊆ V from Finset.filter_subset _ _) hx, ?_⟩
    obtain ⟨w, hw₀, hw₁, hwx⟩ := Finset.mem_convexHull'.mp hx
    change ℓ x = c
    rw [← hwx, map_sum]
    simp only [map_smul, smul_eq_mul]
    calc
      (∑ y ∈ T, w y * ℓ y) = ∑ y ∈ T, w y * c :=
        Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2])
      _ = c := by rw [← Finset.sum_mul, hw₁, one_mul]

lemma facet_recovered (V : Finset (Point d)) {F : Set (Point d)} (hF : isFacet V F) :
    F = convexHull ℝ (V : Set (Point d)) ∩ (affineSpan ℝ F : Set (Point d)) := by
  obtain ⟨_, _, ℓ, c, hle, he⟩ := hF
  let H := (affineSpan ℝ ({c} : Set ℝ)).comap ℓ.toAffineMap
  have hh (y : Point d) : y ∈ H ↔ ℓ y = c := by
    change ℓ y ∈ affineSpan ℝ ({c} : Set ℝ) ↔ _
    exact AffineSubspace.mem_affineSpan_singleton _ _
  have hs : affineSpan ℝ F ≤ H := by
    apply affineSpan_le.mpr
    intro y hy
    rw [he] at hy
    exact (hh y).mpr hy.2
  ext y
  constructor
  · intro hy
    have hy' := hy
    rw [he] at hy'
    exact ⟨hy'.1, subset_affineSpan ℝ F hy⟩
  · rintro ⟨hy, hy'⟩
    rw [he]
    exact ⟨hy, (hh y).mp (hs hy')⟩

lemma facet_basis (V : Finset (Point d)) {F : Set (Point d)} (hF : isFacet V F) :
    ∃ B ∈ V.powersetCard (affineDimension (V : Set (Point d))),
      affineSpan ℝ (B : Set (Point d)) = affineSpan ℝ F := by
  classical
  obtain ⟨hFn, hr, ℓ, c, hle, hF⟩ := hF
  let T := V.filter fun y => ℓ y = c
  have he : F = convexHull ℝ (T : Set (Point d)) := hF.trans (hull_level V ℓ c hle)
  obtain ⟨s, hs, hspan, hind⟩ := exists_affineIndependent ℝ (Point d) (T : Set (Point d))
  have hsFin : s.Finite := T.finite_toSet.subset hs
  let B := hsFin.toFinset
  have hB : (B : Set (Point d)) = s := hsFin.coe_toFinset
  have hBF : affineSpan ℝ (B : Set (Point d)) = affineSpan ℝ F := by
    rw [hB, hspan, he, affineSpan_convexHull]
  have hBV : B ⊆ V := by
    intro y hy
    have hy' : y ∈ s := by rw [← hB]; exact hy
    exact Finset.filter_subset _ _ (hs hy')
  have hsN : s.Nonempty := by
    by_contra hn
    have hempty : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    obtain ⟨x, hx⟩ := hFn
    have h := subset_affineSpan ℝ F hx
    rw [← hBF, hB, hempty] at h
    simpa using h
  letI : Nonempty s := hsN.to_subtype
  letI : Fintype s := hsFin.fintype
  have hcard := hind.finrank_vectorSpan_add_one
  have hrange : Set.range (fun p : s => (p : Point d)) = s := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hsF : affineSpan ℝ s = affineSpan ℝ F :=
    (congrArg (affineSpan ℝ) hB).symm.trans hBF
  rw [hrange, ← direction_affineSpan, hsF] at hcard
  have hr' : Fintype.card s = affineDimension (V : Set (Point d)) := by
    change Module.finrank ℝ (affineSpan ℝ F).direction + 1 = _ at hr
    exact hcard.symm.trans hr
  have hBc : B.card = affineDimension (V : Set (Point d)) := by
    rw [← hr']
    exact hsFin.card_toFinset
  exact ⟨B, Finset.mem_powersetCard.mpr ⟨hBV, hBc⟩, hBF⟩

lemma facets_count (V : Finset (Point d)) :
    ({F : Set (Point d) | isFacet V F} : Set (Set (Point d))).Finite ∧
    ({F : Set (Point d) | isFacet V F} : Set (Set (Point d))).ncard ≤
      Nat.choose V.card (affineDimension (V : Set (Point d))) := by
  classical
  let fs : Set (Set (Point d)) := {F | isFacet V F}
  let bs := V.powersetCard (affineDimension (V : Set (Point d)))
  have hb (F : fs) : ∃ B ∈ bs, affineSpan ℝ (B : Set (Point d)) = affineSpan ℝ (F : Set (Point d)) :=
    facet_basis V F.property
  choose B hB hspan using hb
  let f : fs → bs := fun F => ⟨B F, hB F⟩
  have hfi : Function.Injective f := by
    intro F G he
    have hb' : B F = B G := congrArg Subtype.val he
    have hh : affineSpan ℝ (F : Set (Point d)) = affineSpan ℝ (G : Set (Point d)) :=
      (hspan F).symm.trans ((congrArg (fun t : Finset (Point d) => affineSpan ℝ (t : Set (Point d))) hb').trans (hspan G))
    apply Subtype.ext
    rw [facet_recovered V F.property, facet_recovered V G.property, hh]
  letI : Finite fs := Finite.of_injective f hfi
  refine ⟨Set.toFinite fs, ?_⟩
  have hc := Nat.card_le_card_of_injective f hfi
  simpa only [fs, bs, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard] using hc

end PolytopeFacets

theorem OMA.solution : type_of% @OMA.S_mo_506150.main := by
  intro d V
  exact PolytopeFacets.facets_count V
