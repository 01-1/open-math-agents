import OMAStatements.S_mo_70444
import Mathlib
open ProbabilityTheory MeasureTheory Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_70444.main := by
  intro Ω m μ hp n hn X hm hi r hr a b ha hb he hg
  have H (t : ℝ) (ht : 0 < t) : (b / (b+t)) ^ a = ∏ i, r i / (r i+t) := by
    rw [← hg t ht, hi.mgf_sum hm]
    exact Finset.prod_congr rfl fun i _ => he i t ht
  have ratio (t : ℝ) (ht : 0 < t) : ((b+t)/(b+2*t)) ^ a = ∏ i, (r i+t)/(r i+2*t) := by
    have aux (c : ℝ) (hc : 0 < c) : (c+t)/(c+2*t) = (c/(c+2*t))/(c/(c+t)) := by field_simp
    rw [aux b hb, Real.div_rpow (by positivity) (by positivity), H _ (by positivity), H _ ht, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => (aux _ (hr i)).symm
  have lim (c : ℝ) : Tendsto (fun t : ℝ => (c+t)/(c+2*t)) atTop (𝓝 (1/2 : ℝ)) := by
    have h := (tendsto_const_nhds (x := c)).div_atTop (tendsto_id (α := ℝ) (x := atTop))
    have hh := (h.add (tendsto_const_nhds (x := (1:ℝ)))).div (h.add (tendsto_const_nhds (x := (2:ℝ)))) (by norm_num)
    norm_num at hh ⊢
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp
    field_simp
  have L := (lim b).rpow_const (p := a) (by norm_num)
  have R := tendsto_finsetProd Finset.univ fun i _ => lim (r i)
  have eq := tendsto_nhds_unique (L.congr' (eventually_gt_atTop (0:ℝ) |>.mono fun t ht => ratio t ht)) R
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at eq
  rw [← Real.rpow_natCast] at eq
  exact (Real.strictAnti_rpow_of_base_lt_one (by norm_num) (by norm_num)).injective eq
