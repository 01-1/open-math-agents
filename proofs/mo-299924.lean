import OMAStatements.S_mo_299924
import Mathlib
open Filter
open scoped Topology
theorem OMA.solution : type_of% @OMA.S_mo_299924.main := by
  intro U V X Y _ _ _ _ _ _ _ _ p q a b f h k s t r dp dq dh dk da db ds dt hs ht ps qt fh fk dr rp
  have dq' : DifferentiableAt ℝ q (s 0) := by simpa only [hs] using dq
  have dp' : DifferentiableAt ℝ p (t 0) := by simpa only [ht] using dp
  have P := ps.fderiv_eq.trans (fderiv_comp 0 dq' ds)
  have Q := qt.fderiv_eq.trans (fderiv_comp 0 dp' dt)
  rw [hs] at P
  rw [ht] at Q
  have R := (fderiv_comp 0 dr dp).symm.trans rp.fderiv_eq
  have L : ∀ u, fderiv ℝ r (p 0) (fderiv ℝ p 0 u) = u := by
    intro u
    simpa using DFunLike.congr_fun R u
  refine ⟨Set.Subset.antisymm ?_ ?_, L, ?_⟩
  · rintro _ ⟨u,rfl⟩
    exact ⟨_, (DFunLike.congr_fun P u).symm⟩
  · rintro _ ⟨v,rfl⟩
    exact ⟨_, (DFunLike.congr_fun Q v).symm⟩
  · intro u v huv
    have uv : u = fderiv ℝ t 0 v := by
      rw [← L u, huv, Q, ContinuousLinearMap.comp_apply, L]
    have ev : b ∘ k =ᶠ[𝓝 0] (a ∘ h) ∘ t := by
      have tend := dt.continuousAt.tendsto
      rw [ht] at tend
      filter_upwards [fk, qt, tend.eventually fh] with z hz ez az
      exact hz.symm.trans ((congrArg f ez).trans az)
    have A := fderiv_comp 0 da dh
    have B := fderiv_comp 0 db dk
    have dAH : DifferentiableAt ℝ (a ∘ h) (t 0) := by simpa only [ht] using da.comp 0 dh
    have E := ev.fderiv_eq.trans (fderiv_comp 0 dAH dt)
    rw [ht, A, B] at E
    rw [uv]
    exact (DFunLike.congr_fun E v).symm
