import OMAStatements.S_mo_41063

namespace OMA.X_mo_41063

open Metric


theorem tangent {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) (hcl : IsClosed C) (hconv : Convex ℝ C)
    (hint : (interior C).Nonempty) (p : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    (hsupp : ∀ x ∈ C, inner ℝ u x ≤ inner ℝ u p)
    (huniq : ∀ w : EuclideanSpace ℝ (Fin d), w ≠ 0 → (∀ x ∈ C, inner ℝ w x ≤ inner ℝ w p) →
      {x | inner ℝ w x = inner ℝ w p} = {x | inner ℝ u x = inner ℝ u p})
    (z : EuclideanSpace ℝ (Fin d)) (hz : inner ℝ u z < 0) :
    ∃ t : ℝ, 0 < t ∧ p + t • z ∈ C := by
  by_contra hcon
  push_neg at hcon
  set s : Set (EuclideanSpace ℝ (Fin d)) := {w | ∃ t : ℝ, 0 < t ∧ p + t • w ∈ interior C} with hs
  have hzs : z ∉ s := by
    rintro ⟨t, ht, hmem⟩
    exact hcon t ht (interior_subset hmem)
  have hsopen : IsOpen s := by
    have : s = ⋃ t ∈ Set.Ioi (0 : ℝ), (fun w => p + t • w) ⁻¹' interior C := by
      ext w; simp only [hs, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_Ioi,
        exists_prop]
    rw [this]
    exact isOpen_biUnion fun t _ => isOpen_interior.preimage (by fun_prop)
  have hsconv : Convex ℝ s := by
    intro w1 hw1 w2 hw2 a b ha hb hab
    obtain ⟨t1, ht1, h1⟩ := hw1
    obtain ⟨t2, ht2, h2⟩ := hw2
    set q : ℝ := a / t1 + b / t2 with hq
    have hqpos : 0 < q := by
      rcases ha.lt_or_eq with ha' | ha'
      · have : 0 < a / t1 := div_pos ha' ht1
        have : 0 ≤ b / t2 := div_nonneg hb ht2.le
        linarith
      · subst ha'
        have hb' : b = 1 := by linarith
        subst hb'
        simp [hq, ht2]
    refine ⟨1 / q, by positivity, ?_⟩
    have hconvI : Convex ℝ (interior C) := hconv.interior
    have key := hconvI h1 h2 (a := a / t1 / q) (b := b / t2 / q) (by positivity) (by positivity)
      (by rw [← add_div, ← hq, div_self hqpos.ne'])
    have e1 : a / t1 / q + b / t2 / q = 1 := by rw [← add_div, ← hq, div_self hqpos.ne']
    have k1 : a / t1 / q * t1 = 1 / q * a := by field_simp
    have k2 : b / t2 / q * t2 = 1 / q * b := by field_simp
    have hE : (a / t1 / q) • (p + t1 • w1) + (b / t2 / q) • (p + t2 • w2) =
        (a / t1 / q + b / t2 / q) • p + (1 / q) • (a • w1 + b • w2) := by
      simp only [smul_add, smul_smul, k1, k2]; module
    rw [hE, e1, one_smul] at key
    exact key
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hsconv hsopen hzs
  obtain ⟨c0, hc0⟩ := hint
  have hw0 : c0 - p ∈ s := ⟨1, one_pos, by simpa using hc0⟩
  have hcone : ∀ w ∈ s, ∀ l : ℝ, 0 < l → l • w ∈ s := by
    rintro w ⟨t, ht, hmem⟩ l hl
    refine ⟨t / l, div_pos ht hl, ?_⟩
    rwa [smul_smul, div_mul_cancel₀ _ hl.ne']
  have hfle : ∀ w ∈ s, f w ≤ 0 := by
    intro w hw
    by_contra hpos
    push_neg at hpos
    have := hf _ (hcone w hw ((|f z| + 1) / f w) (by positivity))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
    have := le_abs_self (f z)
    linarith
  have hfz : 0 ≤ f z := by
    by_contra hneg
    push_neg at hneg
    have h0 := hfle _ hw0
    have := hf _ (hcone _ hw0 (-(f z) / (2 * (|f (c0 - p)| + 1)))
      (div_pos (by linarith) (by positivity)))
    rw [map_smul, smul_eq_mul] at this
    have habs : -|f (c0 - p)| ≤ f (c0 - p) := neg_abs_le _
    have hpos : 0 < -(f z) / (2 * (|f (c0 - p)| + 1)) := div_pos (by linarith) (by positivity)
    have : -(f z) / (2 * (|f (c0 - p)| + 1)) * f (c0 - p) ≥
        -(f z) / (2 * (|f (c0 - p)| + 1)) * -(|f (c0 - p)| + 1) := by
      apply mul_le_mul_of_nonneg_left _ hpos.le; linarith
    have e : -(f z) / (2 * (|f (c0 - p)| + 1)) * -(|f (c0 - p)| + 1) = f z / 2 := by
      field_simp
    linarith
  have hfC : ∀ x ∈ C, f (x - p) ≤ 0 := by
    have hcl' : closure (interior C) = C := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨c0, hc0⟩, hcl.closure_eq]
    have hclosed : IsClosed {x | f (x - p) ≤ 0} :=
      isClosed_le (by fun_prop) continuous_const
    intro x hx
    rw [← hcl'] at hx
    refine closure_minimal (fun y hy => ?_) hclosed hx
    exact hfle _ ⟨1, one_pos, by simpa using hy⟩
  set w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f with hwdef
  have hwf : ∀ x, inner ℝ w x = f x := by
    intro x; simp [hwdef, InnerProductSpace.toDual_symm_apply]
  have hwne : w ≠ 0 := by
    intro h0
    have := hf _ hw0
    rw [← hwf, ← hwf, h0, inner_zero_left, inner_zero_left] at this
    exact lt_irrefl _ this
  have hwsupp : ∀ x ∈ C, inner ℝ w x ≤ inner ℝ w p := by
    intro x hx
    have := hfC x hx
    rw [← hwf, inner_sub_right] at this
    linarith
  have hseteq := huniq w hwne hwsupp
  have horth : ∀ y, inner ℝ u y = 0 → inner ℝ w y = 0 := by
    intro y hy
    have hmem : p + y ∈ {x | inner ℝ u x = inner ℝ u p} := by
      simp [inner_add_right, hy]
    rw [← hseteq] at hmem
    simpa [inner_add_right] using hmem
  have hu0 : u ≠ 0 := by
    rintro rfl; simp at hz
  have huu : 0 < inner ℝ u u := real_inner_self_pos.mpr hu0
  set c : ℝ := inner ℝ w u / inner ℝ u u with hc
  have hwc : w = c • u := by
    have hy : inner ℝ u (w - c • u) = 0 := by
      rw [inner_sub_right, inner_smul_right, hc, real_inner_comm w u]
      field_simp; ring
    have h2 := horth _ hy
    have h3 : inner ℝ (w - c • u) (w - c • u) = 0 := by
      rw [inner_sub_left, h2, inner_smul_left, hy]; simp
    have := inner_self_eq_zero.mp h3
    exact sub_eq_zero.mp this
  have hfz' : f z = c * inner ℝ u z := by
    rw [← hwf, hwc, inner_smul_left]; simp
  have hcneg : c < 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · exact h
    · exfalso; apply hwne; rw [hwc, h, zero_smul]
    · exfalso
      have : c * inner ℝ u z < 0 := mul_neg_of_pos_of_neg h hz
      linarith
  -- now C lies in the hyperplane, contradiction with the interior point
  have hflat : ∀ x ∈ C, inner ℝ u x = inner ℝ u p := by
    intro x hx
    have h1 := hsupp x hx
    have h2 := hwsupp x hx
    rw [hwc, inner_smul_left, inner_smul_left] at h2
    simp only [RCLike.conj_to_real] at h2
    have : inner ℝ u p ≤ inner ℝ u x := by
      by_contra hlt; push_neg at hlt
      have := mul_lt_mul_of_neg_left hlt hcneg
      linarith
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c0 hc0
  have hx1 : c0 + (ε / 2 / ‖u‖) • u ∈ C := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu0)]
    linarith
  have e1 := hflat _ hx1
  have e2 := hflat _ (interior_subset hc0)
  rw [inner_add_right, inner_smul_right, e2] at e1
  have : ε / 2 / ‖u‖ * inner ℝ u u = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · have : 0 < ε / 2 / ‖u‖ := by have := norm_pos_iff.mpr hu0; positivity
    linarith
  · linarith


open MeasureTheory Filter Topology Metric
open scoped Pointwise

theorem density {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) (hcpt : IsCompact C)
    (hconv : Convex ℝ C) (hint : (interior C).Nonempty)
    (hH : ∀ q ∈ frontier C, ∃! H, OMA.S_mo_41063.IsSupportingHyperplaneAt C q H)
    (p : EuclideanSpace ℝ (Fin d)) (hp : p ∈ frontier C) :
    Tendsto (fun r : ℝ => (volume (ball p r ∩ C)).toReal / (volume (ball p r)).toReal)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hcl : IsClosed C := hcpt.isClosed
  have hpC : p ∈ C := hcl.frontier_subset hp
  obtain ⟨H, ⟨u, a, hu0, rfl, hpH, hCa⟩, huniqH⟩ := hH p hp
  have ha : a = inner ℝ u p := hpH.symm
  subst ha
  have huniq : ∀ w : EuclideanSpace ℝ (Fin d), w ≠ 0 → (∀ x ∈ C, inner ℝ w x ≤ inner ℝ w p) →
      {x | inner ℝ w x = inner ℝ w p} = {x | inner ℝ u x = inner ℝ u p} := by
    intro w hw hwC
    exact huniqH _ ⟨w, inner ℝ w p, hw, rfl, rfl, hwC⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_of_ne u 0 hu0
  set n := Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) with hn
  let S : ℝ → Set (EuclideanSpace ℝ (Fin d)) := fun r => {z | z ∈ ball 0 1 ∧ p + r • z ∈ C}
  let Dm : Set (EuclideanSpace ℝ (Fin d)) := ball 0 1 ∩ {z | inner ℝ u z < 0}
  let Pm : Set (EuclideanSpace ℝ (Fin d)) := ball 0 1 ∩ {z | 0 < inner ℝ u z}
  let Hyp : Set (EuclideanSpace ℝ (Fin d)) := {z | inner ℝ u z = 0}
  -- measure facts
  have hB1fin : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hB1pos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    measure_ball_pos _ _ one_pos
  have hHyp : volume Hyp = 0 := by
    have : Hyp = (LinearMap.ker (innerₛₗ ℝ u) : Set (EuclideanSpace ℝ (Fin d))) := by
      ext z; simp [Hyp]
    rw [this]
    apply Measure.addHaar_submodule
    intro htop
    have : u ∈ LinearMap.ker (innerₛₗ ℝ u) := by rw [htop]; trivial
    simp only [LinearMap.mem_ker, innerₛₗ_apply_apply] at this
    exact hu0 (inner_self_eq_zero.mp this)
  have hPm : volume Pm = volume Dm := by
    have : Pm = (-1 : ℝ) • Dm := by
      ext z
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num)]
      simp [Pm, Dm, inner_neg_right]
    rw [this, Measure.addHaar_smul]
    simp
  have hDmeas : MeasurableSet Dm :=
    measurableSet_ball.inter (measurableSet_lt (by fun_prop) measurable_const)
  have hPmeas : MeasurableSet Pm :=
    measurableSet_ball.inter (measurableSet_lt measurable_const (by fun_prop))
  have hdisj : Disjoint Dm Pm := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact lt_asymm (show inner ℝ u z < 0 from hz.2) (show 0 < inner ℝ u z from hz'.2)
  have hle1 : volume Dm + volume Pm ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [← measure_union hdisj hPmeas]
    exact measure_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  have hle2 : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤ volume Dm + volume Pm := by
    calc volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤ volume (Dm ∪ Hyp ∪ Pm) := by
          apply measure_mono
          intro z hz
          rcases lt_trichotomy (inner ℝ u z) 0 with h | h | h
          · exact Or.inl (Or.inl ⟨hz, h⟩)
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨hz, h⟩
      _ ≤ volume (Dm ∪ Hyp) + volume Pm := measure_union_le _ _
      _ ≤ volume Dm + volume Hyp + volume Pm := by gcongr; exact measure_union_le _ _
      _ = volume Dm + volume Pm := by rw [hHyp, add_zero]
  have hDm2 : 2 * volume Dm = volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [two_mul]; nth_rewrite 2 [← hPm]; exact le_antisymm hle1 hle2
  have hDmfin : volume Dm ≠ ⊤ := ne_top_of_le_ne_top hB1fin (measure_mono Set.inter_subset_left)
  have hDmreal : (volume Dm).toReal = (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal / 2 := by
    rw [← hDm2, ENNReal.toReal_mul]; simp
  -- S r ⊆ Dm ∪ Hyp
  have hSsub : ∀ r, 0 < r → S r ⊆ Dm ∪ Hyp := by
    intro r hr z ⟨hz, hzC⟩
    have h := hCa _ hzC
    simp only [inner_add_right, inner_smul_right] at h
    have : inner ℝ u z ≤ 0 := by
      by_contra hc; push_neg at hc; nlinarith
    rcases this.lt_or_eq with h' | h'
    · exact Or.inl ⟨hz, h'⟩
    · exact Or.inr h'
  have hSle : ∀ r, 0 < r → volume (S r) ≤ volume Dm := by
    intro r hr
    calc volume (S r) ≤ volume (Dm ∪ Hyp) := measure_mono (hSsub r hr)
      _ ≤ volume Dm + volume Hyp := measure_union_le _ _
      _ = volume Dm := by rw [hHyp, add_zero]
  have hSfin : ∀ r, volume (S r) ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top hB1fin (measure_mono (fun z hz => hz.1))
  -- monotonicity
  have hSmono : ∀ r r', 0 < r' → r' ≤ r → S r ⊆ S r' := by
    intro r r' hr' hrr z ⟨hz, hzC⟩
    refine ⟨hz, ?_⟩
    have hr : 0 < r := lt_of_lt_of_le hr' hrr
    have := hconv.add_smul_mem hpC (by simpa using hzC) (t := r' / r)
      ⟨by positivity, (div_le_one hr).mpr hrr⟩
    rwa [smul_smul, div_mul_cancel₀ _ hr.ne'] at this
  -- Dm is covered
  let T : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k => S (1 / ((k : ℝ) + 1))
  have hTmono : Monotone T := by
    intro k l hkl
    apply hSmono _ _ (by positivity)
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hkl 1
  have hcover : Dm ⊆ ⋃ k, T k := by
    intro z ⟨hz, hzu⟩
    obtain ⟨t, ht, htC⟩ := tangent C hcl hconv hint p u hCa huniq z hzu
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt ht
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    exact hSmono t _ (by positivity) hk.le ⟨hz, htC⟩
  have hsup : volume Dm ≤ ⨆ k, volume (T k) := by
    rw [← hTmono.measure_iUnion]
    exact measure_mono hcover
  -- ratio identity
  have hratio : ∀ r, 0 < r → (volume (ball p r ∩ C)).toReal / (volume (ball p r)).toReal =
      (volume (S r)).toReal / (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
    intro r hr
    have hset : (fun h => p + h) ⁻¹' (ball p r ∩ C) = r • S r := by
      ext h
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
      have e1 : dist (p + h) p = ‖h‖ := by rw [dist_eq_norm, add_sub_cancel_left]
      have e2 : dist (r⁻¹ • h) 0 = r⁻¹ * ‖h‖ := by
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
      show (dist (p + h) p < r ∧ p + h ∈ C) ↔ (dist (r⁻¹ • h) 0 < 1 ∧ p + r • r⁻¹ • h ∈ C)
      rw [e1, e2, inv_mul_lt_iff₀ hr, mul_one, smul_inv_smul₀ hr.ne']
    have h1 : volume (ball p r ∩ C) = ENNReal.ofReal (|r ^ n|) * volume (S r) := by
      rw [← measure_preimage_add volume p, hset, Measure.addHaar_smul]
    have h2 : volume (ball p r) = ENNReal.ofReal (r ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      Measure.addHaar_ball _ _ hr.le
    rw [h1, h2, abs_of_pos (by positivity), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    have : 0 < r ^ n := by positivity
    field_simp
  have hMpos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos hB1pos.ne' hB1fin
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun r hr => (hratio r hr).symm) ?_
  rw [tendsto_order]
  constructor
  · intro a ha
    have hc : ENNReal.ofReal (a * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) <
        volume Dm := by
      rcases le_or_gt a 0 with ha0 | ha0
      · rw [ENNReal.ofReal_of_nonpos (by nlinarith)]
        rw [← hDm2] at hB1pos
        exact pos_of_ne_zero (fun h => by simp [h] at hB1pos)
      · rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hDmfin, hDmreal]
        nlinarith
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp (lt_of_lt_of_le hc hsup)
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))] with r hr
    have hle : volume (T k) ≤ volume (S r) := measure_mono (hSmono _ _ hr.1 hr.2.le)
    have := lt_of_lt_of_le hk hle
    rw [lt_div_iff₀ hMpos]
    rcases le_or_gt 0 (a * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) with h0 | h0
    · exact (ENNReal.ofReal_lt_iff_lt_toReal h0 (hSfin r)).mp this
    · exact lt_of_lt_of_le h0 ENNReal.toReal_nonneg
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [div_lt_iff₀ hMpos]
    have := ENNReal.toReal_mono hDmfin (hSle r hr)
    rw [hDmreal] at this
    nlinarith

end OMA.X_mo_41063

open OMA.X_mo_41063 in
theorem OMA.solution : type_of% @OMA.S_mo_41063.main := by
  intro d C hcpt hconv hint hH p hp
  exact density C hcpt hconv hint hH p hp
