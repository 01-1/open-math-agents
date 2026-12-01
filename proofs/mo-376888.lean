import OMAStatements.S_mo_376888
import Mathlib

open MeasureTheory Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_376888.main := by
  constructor
  · refine ⟨fun x => |x|, ⟨1, ?_⟩, ?_, ?_, 1, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ?_⟩
    · simpa only [← Real.norm_eq_abs] using (lipschitzWith_one_norm : LipschitzWith 1 (norm : ℝ → ℝ))
    · have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
      filter_upwards [hn] with x hx
      rcases lt_or_gt_of_ne hx with h | h
      · have he : (fun t : ℝ => |t|) =ᶠ[𝓝 x] (fun t => -t) := (eventually_lt_nhds h).mono fun t ht => abs_of_neg ht
        rw [he.deriv_eq]; simp
      · have he : (fun t : ℝ => |t|) =ᶠ[𝓝 x] id := (eventually_gt_nhds h).mono fun t ht => abs_of_pos ht
        rw [he.deriv_eq]; simp
    · simpa using (isCompact_singleton (x := (0:ℝ)))
    · rintro ⟨e⟩
      let a : {x : ℝ // |x| = 1} := ⟨1, by norm_num⟩
      let b : {x : ℝ // |x| = 1} := ⟨-1, by norm_num⟩
      have h : e.symm a = e.symm b := Subtype.ext ((abs_eq_zero.mp (e.symm a).property).trans (abs_eq_zero.mp (e.symm b).property).symm)
      have := congrArg Subtype.val (e.symm.injective h)
      norm_num [a,b] at this
  · intro d hd g r hr hgr hm hs c hc
    obtain ⟨s, hs0, hgs⟩ := hs c hc
    have hrs : r ≤ s := by
      by_contra! ht
      have := hm hs0 hr.le ht
      linarith
    have hsp : 0 < s := hr.trans_le hrs
    let u : ℝˣ := Units.mk0 (s / r) (div_ne_zero hsp.ne' hr.ne')
    let L := u • (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)))
    refine ⟨L, ?_⟩
    have hn (x : EuclideanSpace ℝ (Fin d)) : ‖L x‖ = (s / r) * ‖x‖ := by
      change ‖(s / r) • x‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hsp hr)]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxr : ‖x‖ = r := hm.injOn (norm_nonneg x) hr.le (hx.trans hgr.symm)
      change g ‖L x‖ = c
      rw [hn, hxr, div_mul_cancel₀ _ hr.ne', hgs]
    · intro hy
      have hys : ‖y‖ = s := hm.injOn (norm_nonneg y) hs0 (hy.trans hgs.symm)
      refine ⟨L.symm y, ?_, L.apply_symm_apply y⟩
      have hh := hn (L.symm y)
      rw [L.apply_symm_apply, hys] at hh
      have hh' : ‖L.symm y‖ = r := by field_simp at hh; nlinarith
      change g ‖L.symm y‖ = 0
      rw [hh', hgr]
