import OMAReductions.R_Erdos101_erdos_101_R6_H2_R3

/-!
# Two anchor lines with a positive proportion of common transversals

The three other lines at each quadruple point give nine ordered anchor pairs
per ordered pair of distinct points. Average the resulting exact count.

Credit: @manolosake
-/

open EuclideanGeometry Finset
open scoped Classical Finset

private abbrev Incident (a q : ℝ²) :=
  q 1 = a 0 * q 0 - a 1

private def Transverse (Q : Finset ℝ²) (b : ℝ²) (p : ℝ² × ℝ²) : Prop :=
  p.1 ≠ p.2 ∧ b ≠ p.1 ∧ b ≠ p.2 ∧
    ∃ q r, q ∈ Q ∧ r ∈ Q ∧ q ≠ r ∧
      Incident p.1 q ∧ Incident b q ∧ Incident p.2 r ∧ Incident b r

/-- Each marked point on `b` lies on three further lines. Distinct points have
 disjoint sets of partners. An ordered pair of points therefore gives nine
 different ordered pairs of anchors. -/
private theorem anchor_pairs (A Q : Finset ℝ²) {b : ℝ²} (hb : b ∈ A)
    (hfour : ∀ q ∈ Q, (A.filter (fun a => Incident a q)).card = 4) :
    9 * (Q.filter (Incident b)).offDiag.card ≤
      ((A ×ˢ A).bipartiteAbove (Transverse Q) b).card := by
  let marks := Q.filter (Incident b)
  let partners (q : ℝ²) := (A.filter (fun a => Incident a q)).erase b
  let patch (u : ℝ² × ℝ²) := partners u.1 ×ˢ partners u.2
  have three {q} (hq : q ∈ marks) : (partners q).card = 3 := by
    have mark := mem_filter.mp hq
    dsimp [partners]
    rw [card_erase_of_mem (mem_filter.mpr ⟨hb, mark.2⟩), hfour q mark.1]
  have info {a q} (h : a ∈ partners q) : a ≠ b ∧ a ∈ A ∧ Incident a q :=
    by simpa [partners] using h
  have unique {q r a} (hq : q ∈ marks) (hr : r ∈ marks)
      (h₁ : a ∈ partners q) (h₂ : a ∈ partners r) : q = r :=
    OMA.R_Erdos101_erdos_101_R6_H2_R3.dual_two_lines_inter_unique (info h₁).1
      (info h₁).2.2 (mem_filter.mp hq).2 (info h₂).2.2 (mem_filter.mp hr).2
  have hd : (marks.offDiag : Set _).PairwiseDisjoint patch := by
    intro u hu v hv hne
    apply disjoint_left.mpr
    simp only [patch, mem_product]
    rintro p ⟨hp₁, hp₂⟩ ⟨ht₁, ht₂⟩
    have left := mem_offDiag.mp hu
    have right := mem_offDiag.mp hv
    exact hne (Prod.ext (unique left.1 right.1 hp₁ ht₁) (unique left.2.1 right.2.1 hp₂ ht₂))
  have hcard : (marks.offDiag.biUnion patch).card = 9 * marks.offDiag.card := by
    rw [card_biUnion hd]
    have each u (hu : u ∈ marks.offDiag) : (patch u).card = 9 := by
      obtain ⟨h₁, h₂, _⟩ := mem_offDiag.mp hu
      simp [patch, three h₁, three h₂]
    simp [sum_congr rfl each, Nat.mul_comm]
  rw [← hcard]
  apply card_le_card
  intro p hp
  obtain ⟨u, hu, hp⟩ := mem_biUnion.mp hp
  obtain ⟨h₁, h₂, hne⟩ := mem_offDiag.mp hu
  obtain ⟨ha, hc⟩ := mem_product.mp hp
  exact mem_filter.mpr
    ⟨mem_product.mpr ⟨(info ha).2.1, (info hc).2.1⟩,
     fun h => hne (unique h₁ h₂ ha (h ▸ hc)), (info ha).1.symm, (info hc).1.symm,
     u.1, u.2, (mem_filter.mp h₁).1, (mem_filter.mp h₂).1, hne, (info ha).2.2,
     (mem_filter.mp h₁).2, (info hc).2.2, (mem_filter.mp h₂).2⟩

private theorem many_pairs {M : Finset ℝ²} {x : ℝ}
    (hx : 2 ≤ x) (hk : x ≤ M.card) :
    x ^ 2 / 2 ≤ (M.offDiag.card : ℝ) := by
  have size : 2 ≤ M.card := by exact_mod_cast hx.trans hk
  rw [offDiag_card, ← Nat.mul_sub_one, Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ M.card by omega)]
  have hs := mul_self_le_mul_self (by linarith : 0 ≤ x) hk
  nlinarith [mul_nonneg (Nat.cast_nonneg M.card) (sub_nonneg.mpr (hx.trans hk))]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R3.H1 := by
  intro η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / η)
  let c := 9 * η ^ 2 / 2
  have hc : 0 < c := by positivity
  refine ⟨c, hc, N, ?_⟩
  intro A Q hAN _ hfour hdegree
  have hn : 2 / η < (A.card : ℝ) := hN.trans_le (by exact_mod_cast hAN)
  have hpos := (by positivity : 0 < 2 / η).trans hn
  have htwo : 2 ≤ η * (A.card : ℝ) := by
    linarith only [(div_lt_iff₀ hη).mp hn]
  have hA : A.Nonempty := card_pos.mp (by exact_mod_cast hpos)
  let R := Transverse Q
  have hrow (b : ℝ²) (hb : b ∈ A) :
      c * (A.card : ℝ) ^ 2 ≤ (((A ×ˢ A).bipartiteAbove R b).card : ℝ) := by
    have count := (Nat.cast_le (α := ℝ)).mpr (anchor_pairs A Q hb hfour)
    push_cast at count
    dsimp [c, R]
    nlinarith only [count, many_pairs htwo (hdegree b hb)]
  have hpair : ∃ p ∈ A ×ˢ A, c * (A.card : ℝ) ≤ ((A.bipartiteBelow R p).card : ℝ) := by
    by_contra! hall
    have h := card_nsmul_lt_card_nsmul_of_le_of_lt R (hA.product hA) hrow hall
    simp only [nsmul_eq_mul, card_product, Nat.cast_mul] at h
    nlinarith only [h]
  obtain ⟨⟨u,v⟩, huv, hB⟩ := hpair
  let B := A.bipartiteBelow R (u,v)
  have spec {b : ℝ²} (hb : b ∈ B) : Transverse Q b (u,v) :=
    (mem_filter.mp hb).2
  have positive := (mul_pos hc hpos).trans_le hB
  obtain ⟨b, hb⟩ : B.Nonempty := card_pos.mp (by exact_mod_cast positive)
  exact ⟨u, v, (mem_product.mp huv).1, (mem_product.mp huv).2, (spec hb).1,
    B, filter_subset ..,
    fun hu => (spec hu).2.1 rfl, fun hv => (spec hv).2.2.1 rfl,
    hB, fun _ hx => (spec hx).2.2.2⟩
