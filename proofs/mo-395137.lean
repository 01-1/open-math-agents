import OMAStatements.S_mo_395137

open Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_395137.main := by
  intro u hterm _ htime hspace hpos hlog
  let K (t : ℝ) := -deriv (fun y => deriv (fun z => u t z) y) 0
  let E (t : ℝ) := Real.exp (2 * deriv (fun s => u s 0) t)
  have hK : Continuous K := hspace.neg
  have hE : Continuous E := Real.continuous_exp.comp (continuous_const.mul htime)
  have hK1 : K 1 = 0 := by
    have he : (u 1) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
      exact hterm x hx
    have hh := he.deriv.deriv_eq
    unfold K
    simpa only [deriv_const', Pi.zero_apply, neg_zero] using congrArg Neg.neg hh
  have heq : EqOn K E (Ioo (0 : ℝ) 1) := by
    intro t ht
    have hp := hpos t ht 0 (by norm_num)
    have he := hlog t ht 0 (by norm_num)
    change 2 * deriv (fun s => u s 0) t = Real.log (K t) at he
    unfold E
    rw [he, Real.exp_log hp]
  have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num
  have hh := heq.closure hK hE h1
  exact (Real.exp_pos _).ne' (hh.symm.trans hK1)
