import OMAStatements.S_mo_458927
import Mathlib

open OMA.S_mo_458927 Set

private def field (k : ℝ) (x t : ℝ) : Set ℝ := {x * k / (1 + k*t)}

private theorem endpoints (k a : ℝ) (hk : 0 ≤ k) : Reach (field k) {a} = {a * (1+k)} := by
  let D : ℝ → ℝ := fun t => 1 + k*t
  have hd (t : ℝ) : HasDerivAt D k t := by
    simpa [D] using (HasDerivAt.const_mul k (hasDerivAt_id t)).const_add 1
  have hpos {t : ℝ} (ht : 0 ≤ t) : D t ≠ 0 := by dsimp [D]; positivity
  ext x
  constructor
  · rintro ⟨Y, ⟨h0, hc, hs⟩, rfl⟩
    change Y 0 = a at h0
    change Y 1 = _
    let f : ℝ → ℝ := fun t => Y t / D t
    have hf : ContinuousOn f (Icc 0 1) := hc.div (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t ht => hpos ht.1)
    have hdf (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt f 0 t := by
      obtain ⟨v,hv,hy⟩ := hs t ht
      change v = Y t * k / D t at hv
      subst v
      change HasDerivAt (Y / D) 0 t
      convert hy.div (hd t) (hpos ht.1.le) using 1 <;> first | rfl | simp [div_mul_cancel₀ _ (hpos ht.1.le)]
    obtain ⟨c, hci, he⟩ := exists_deriv_eq_slope f (by norm_num : (0:ℝ) < 1) hf (fun t ht => (hdf t ht).differentiableAt.differentiableWithinAt)
    rw [(hdf c hci).deriv] at he
    simp [f,D,h0] at he
    have hn := hpos (show (0:ℝ) ≤ 1 by norm_num)
    simp [D] at hn
    field_simp [hn] at he
    linarith
  · intro hx
    change x = a * (1+k) at hx
    subst x
    refine ⟨fun t => a * D t, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp [D]
    · exact fun t _ => ((hd t).const_mul a).continuousAt.continuousWithinAt
    · intro t ht
      refine ⟨a*k, ?_, (hd t).const_mul a⟩
      change a*k = a * D t * k / D t
      field_simp [hpos ht.1.le]
      <;> ring
    · simp [D]

theorem OMA.solution : type_of% @OMA.S_mo_458927.main := by
  intro M
  let k := |M|
  have e0 := endpoints k 0 (abs_nonneg M)
  have e1 := endpoints k 1 (abs_nonneg M)
  simp only [zero_mul, one_mul] at e0 e1
  refine ⟨field k, 0, 1+k, fun x t => ⟨_, rfl⟩, fun x t => by simp, ?_, e0, e1, ?_⟩
  · norm_num [Metric.hausdorffDist_singleton, Real.dist_eq]
  · rw [e0,e1,Metric.hausdorffDist_singleton,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (by dsimp [k]; positivity)]
    dsimp [k]
    linarith [le_abs_self M]
