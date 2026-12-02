import OMAStatements.S_mo_355043
import Mathlib

open Set
open scoped Pointwise

namespace OMA.P_mo_355043

open OMA.S_mo_355043

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {P : PointedCone ℝ E} {ν : E → ℝ}

private def majorantBounds (P : PointedCone ℝ E) (ν : E → ℝ) (x : E) : Set ℝ :=
  {r | ∃ a ∈ P, a - x ∈ P ∧ ν a ≤ r}

private theorem majorantBounds_nonempty
    (hgen : ∀ x, ∃ a ∈ P, ∃ b ∈ P, x = a - b) (x : E) :
    (majorantBounds P ν x).Nonempty := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hgen x
  exact ⟨ν a, a, ha, by simpa using hb, le_rfl⟩

private theorem majorantBounds_bddBelow (hν : IsMonotoneConeNorm P ν) (x : E) :
    BddBelow (majorantBounds P ν x) :=
  ⟨0, fun _ ⟨a, ha, _, hr⟩ => (hν.nonneg a ha).trans hr⟩

private theorem majorantBounds_smul (hν : IsMonotoneConeNorm P ν)
    {c : ℝ} (hc : 0 < c) (x : E) :
    majorantBounds P ν (c • x) = (fun r => c * r) '' majorantBounds P ν x := by
  ext r
  constructor
  · rintro ⟨a, ha, hax, hr⟩
    have hi : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
    refine ⟨c⁻¹ * r, ⟨c⁻¹ • a, P.smul_mem hi ha, ?_, ?_⟩, ?_⟩
    · have h := P.smul_mem hi hax
      rwa [smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
    · rw [hν.smul _ hi a ha]
      exact mul_le_mul_of_nonneg_left hr hi
    · change c * (c⁻¹ * r) = r
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  · rintro ⟨r, ⟨a, ha, hax, hr⟩, rfl⟩
    refine ⟨c • a, P.smul_mem hc.le ha, ?_, ?_⟩
    · rw [← smul_sub]
      exact P.smul_mem hc.le hax
    · rw [hν.smul _ hc.le a ha]
      exact mul_le_mul_of_nonneg_left hr hc.le

private theorem majorantBounds_add (hν : IsMonotoneConeNorm P ν) (x y : E) :
    majorantBounds P ν x + majorantBounds P ν y ⊆ majorantBounds P ν (x + y) := by
  rintro r ⟨s, ⟨a, ha, hax, hs⟩, t, ⟨b, hb, hby, ht⟩, rfl⟩
  refine ⟨a + b, P.add_mem ha hb, ?_, (hν.add_le a ha b hb).trans (add_le_add hs ht)⟩
  convert P.add_mem hax hby using 1
  abel

private theorem norm_zero (hν : IsMonotoneConeNorm P ν) : ν 0 = 0 :=
  (hν.eq_zero_iff 0 P.zero_mem).2 rfl

private theorem exists_norming (hν : IsMonotoneConeNorm P ν)
    (hgen : ∀ x, ∃ a ∈ P, ∃ b ∈ P, x = a - b) {x : E} (hx : x ∈ P) :
    ∃ f : E →ₗ[ℝ] ℝ, (∀ y ∈ P, 0 ≤ f y ∧ f y ≤ ν y) ∧ f x = ν x := by
  by_cases hx0 : x = 0
  · subst x
    exact ⟨0, fun y hy => ⟨le_rfl, hν.nonneg y hy⟩, (norm_zero hν).symm⟩

  -- The infimum of the norms of positive majorants agrees with the cone norm.
  let N : E → ℝ := fun y => sInf (majorantBounds P ν y)
  have hne (y : E) : (majorantBounds P ν y).Nonempty := majorantBounds_nonempty hgen y
  have hbdd (y : E) : BddBelow (majorantBounds P ν y) := majorantBounds_bddBelow hν y
  have hnonneg (y : E) : 0 ≤ N y := by
    refine le_csInf (hne y) ?_
    rintro r ⟨a, ha, _, hr⟩
    exact (hν.nonneg a ha).trans hr
  have hpos {y : E} (hy : y ∈ P) : N y = ν y := by
    refine le_antisymm (csInf_le (hbdd y) ⟨y, hy, by simp, le_rfl⟩) ?_
    refine le_csInf (hne y) ?_
    rintro r ⟨a, ha, hay, hr⟩
    exact (hν.mono y hy a ha hay).trans hr
  have hneg {y : E} (hy : y ∈ P) : N (-y) = 0 := by
    refine le_antisymm (csInf_le (hbdd (-y)) ?_) (hnonneg _)
    exact ⟨0, P.zero_mem, by simpa using hy, (norm_zero hν).le⟩
  have hsmul (c : ℝ) (hc : 0 < c) (y : E) : N (c • y) = c * N y := by
    change sInf (majorantBounds P ν (c • y)) = c * sInf (majorantBounds P ν y)
    rw [majorantBounds_smul hν hc]
    exact ((OrderIso.mulLeft₀ c hc).map_csInf' (hne y) (hbdd y)).symm
  have hadd (y z : E) : N (y + z) ≤ N y + N z := by
    change sInf (majorantBounds P ν (y + z)) ≤
      sInf (majorantBounds P ν y) + sInf (majorantBounds P ν z)
    rw [← csInf_add (hne y) (hbdd y) (hne z) (hbdd z)]
    exact csInf_le_csInf (hbdd _) ((hne y).add (hne z)) (majorantBounds_add hν y z)

  let f : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton x (ν x) hx0
  have hf : ∀ y : f.domain, f y ≤ N y := by
    rintro ⟨y, hy⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    change f ⟨c • x, _⟩ ≤ N (c • x)
    rw [LinearPMap.mkSpanSingleton'_apply]
    simp only [RingHom.id_apply, smul_eq_mul]
    rcases le_or_gt c 0 with hc | hc
    · exact (mul_nonpos_of_nonpos_of_nonneg hc (hν.nonneg x hx)).trans (hnonneg _)
    · rw [hsmul c hc, hpos hx]

  obtain ⟨g, hg_eq, hg_le⟩ := exists_extension_of_le_sublinear f N hsmul hadd hf
  refine ⟨g, ?_, ?_⟩
  · intro y hy
    have hg_neg := hg_le (-y)
    rw [map_neg, hneg hy] at hg_neg
    exact ⟨by linarith, (hg_le y).trans_eq (hpos hy)⟩
  · exact (hg_eq ⟨x, Submodule.mem_span_singleton_self x⟩).trans
      (LinearPMap.mkSpanSingleton_apply ℝ ℝ hx0 (ν x))

private theorem apply_le_norm_of_mem_dualUnitBall (hν : IsMonotoneConeNorm P ν)
    {f : E →ₗ[ℝ] ℝ} (hf : f ∈ positiveDualUnitBall P ν) {x : E} (hx : x ∈ P) : f x ≤ ν x := by
  by_cases hx0 : x = 0
  · subst x
    simp [norm_zero hν]
  have hνx : 0 < ν x := lt_of_le_of_ne (hν.nonneg x hx) (fun h => hx0 ((hν.eq_zero_iff x hx).1 h.symm))
  have hi : 0 ≤ (ν x)⁻¹ := inv_nonneg.mpr hνx.le
  have hunit : ν ((ν x)⁻¹ • x) ≤ 1 := by
    rw [hν.smul _ hi x hx, inv_mul_cancel₀ hνx.ne']
  have hbound := hf.2 _ (P.smul_mem hi hx) hunit
  rw [map_smul, smul_eq_mul] at hbound
  exact (inv_mul_le_one₀ hνx).1 hbound

end OMA.P_mo_355043

open OMA.S_mo_355043 OMA.P_mo_355043

theorem OMA.solution : type_of% @OMA.S_mo_355043.main := by
  intro E _ _ P ν _ hgen hν x hx
  obtain ⟨f, hf, hfx⟩ := exists_norming hν hgen hx
  have hfball : f ∈ positiveDualUnitBall P ν :=
    ⟨fun y hy => (hf y hy).1, fun y hy hn => (hf y hy).2.trans hn⟩
  have hmax : IsGreatest ((fun g : E →ₗ[ℝ] ℝ => g x) '' positiveDualUnitBall P ν) (ν x) :=
    ⟨⟨f, hfball, hfx⟩, by
      rintro _ ⟨g, hg, rfl⟩
      exact apply_le_norm_of_mem_dualUnitBall hν hg hx⟩
  exact hmax.csSup_eq
