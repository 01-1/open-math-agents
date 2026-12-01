import OMAStatements.S_mo_440632

open Set Topology

namespace OMA.X_mo_440632

private def re (z : Circle) : ℝ := (z : ℂ).re
private def im (z : Circle) : ℝ := (z : ℂ).im
private noncomputable def arc (z : Circle) : Circle := Circle.exp (re z)

private theorem reBound (z : Circle) : |re z| ≤ 1 := by
  simpa [re, Circle.norm_coe] using Complex.abs_re_le_norm (z : ℂ)

private theorem unitEquation (z : Circle) : re z ^ 2 + im z ^ 2 = 1 := by
  calc
    _ = Complex.normSq (z : ℂ) := by simp only [re, im, Complex.normSq_apply, pow_two]
    _ = 1 := by simp [Complex.normSq_eq_norm_sq, Circle.norm_coe]

private theorem expReal (x : ℝ) : re (Circle.exp x) = Real.cos x := by
  simp [re, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem expImag (x : ℝ) : im (Circle.exp x) = Real.sin x := by
  simp [im, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem continuousArc : Continuous arc := by
  apply Continuous.subtype_mk
  change Continuous (fun z : Circle => Complex.exp ((re z : ℂ) * Complex.I))
  unfold re
  fun_prop

private theorem re_eq_of_arc_eq {x y : Circle} (h : arc x = arc y) : re x = re y := by
  have inInterval (z : Circle) : re z ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    obtain ⟨hl, hr⟩ := abs_le.mp (reBound z)
    have := Real.pi_gt_three
    exact ⟨by linarith, by linarith⟩
  apply Real.strictMonoOn_sin.injOn (inInterval x) (inInterval y)
  simpa only [arc, expImag] using congrArg im h

private theorem finiteArcFiber (v : Circle) : (arc ⁻¹' {v}).Finite := by
  by_cases hf : (arc ⁻¹' {v}).Nonempty
  · obtain ⟨x, hx⟩ := hf
    have re_eq (y : Circle) (hy : y ∈ arc ⁻¹' {v}) : re y = re x :=
      re_eq_of_arc_eq ((mem_singleton_iff.mp hy).trans (mem_singleton_iff.mp hx).symm)
    refine ((finite_singleton (-im x)).insert (im x)).of_injOn (f := im) ?_ ?_
    · intro y hy
      have hsq : im y ^ 2 = im x ^ 2 := by
        have hh := unitEquation y
        rw [re_eq y hy] at hh
        linarith [unitEquation x]
      have hh : (im y - im x) * (im y + im x) = 0 := by nlinarith
      rcases mul_eq_zero.mp hh with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by simpa using (show im y = - im x by linarith))
    · intro y hy z hz hi
      apply Subtype.ext
      exact Complex.ext ((re_eq y hy).trans (re_eq z hz).symm) hi
  · rw [not_nonempty_iff_eq_empty.mp hf]
    exact finite_empty

private theorem rangeArc_notOpen : ¬ IsOpen (range arc) := by
  intro ho
  have hc : IsClosed (range arc) := (isCompact_range continuousArc).isClosed
  have hall := IsClopen.eq_univ ⟨hc, ho⟩ (range_nonempty arc)
  have hπ : Circle.exp Real.pi ∈ range arc := hall ▸ mem_univ _
  obtain ⟨z, hz⟩ := hπ
  have hneg : Real.cos (re z) = -1 := by
    simpa only [arc, expReal, Real.cos_pi] using congrArg re hz
  have hp : 0 < Real.cos (re z) := by
    apply Real.cos_pos_of_mem_Ioo
    obtain ⟨hl, hr⟩ := abs_le.mp (reBound z)
    have := Real.pi_gt_three
    exact ⟨by linarith, by linarith⟩
  linarith

end OMA.X_mo_440632

open OMA.X_mo_440632

theorem OMA.solution : type_of% @OMA.S_mo_440632.main := by
  intro H
  let f : Circle ⊕ Circle → Circle := Sum.elim id arc
  have hcont : Continuous f := continuous_id.sumElim continuousArc
  have hsurj : Function.Surjective f := fun y => ⟨Sum.inl y, rfl⟩
  have hfin (y : Circle) : (f ⁻¹' {y}).Finite := by
    refine (((finite_singleton y).image (Sum.inl : Circle → Circle ⊕ Circle)).union
      ((finiteArcFiber y).image Sum.inr)).subset ?_
    rintro (z | z) hz
    · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr ⟨z, hz, rfl⟩
  obtain ⟨m, Y, tY, _, _, _, g, e, _, hg, _, he, hcomp⟩ :=
    H 1 1 (Circle ⊕ Circle) Circle f hcont hsurj hcont.isClosedMap hfin
  letI := tY
  have hop : IsOpenMap f := hcomp ▸ hg.comp he.isOpenMap
  have heq : f '' range (Sum.inr : Circle → Circle ⊕ Circle) = range arc := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, hx⟩
      exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨Sum.inr x, ⟨x, rfl⟩, hx⟩
  exact rangeArc_notOpen (heq ▸ hop _ isOpen_range_inr)
