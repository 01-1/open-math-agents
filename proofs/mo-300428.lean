import OMAStatements.S_mo_300428
import Mathlib.Analysis.Calculus.Deriv.Add

open OMA.S_mo_300428

section

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem affineVariation (p v : E) :
    HasDerivAt (fun ε : 𝕜 => p + ε • v) v 0 := by
  simpa only [one_smul, zero_add] using
    HasDerivAt.fun_add (hasDerivAt_const (0 : 𝕜) p) ((hasDerivAt_id' (0 : 𝕜)).smul_const v)

private theorem perturbVelocity {r x : 𝕜 → E} {t : 𝕜}
    (hr : DifferentiableAt 𝕜 r t) (hx : DifferentiableAt 𝕜 x t) (ε : 𝕜) :
    D (perturb r x ε) t = D r t + ε • D x t :=
  (HasDerivAt.add hr.hasDerivAt (hx.hasDerivAt.const_smul ε)).deriv

end

theorem OMA.solution : type_of% @OMA.S_mo_300428.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro 𝕜 _ n x t v hx
    have hProduct (g : 𝕜 → 𝕜) (hg : DifferentiableAt 𝕜 g t) :
        D (scalarMulOp x g) t = scalarMulOp (D x) g t + scalarMulOp x (D g) t :=
      calc
        D (scalarMulOp x g) t = g t • v + D g t • x t :=
          (hg.hasDerivAt.smul hx).deriv
        _ = scalarMulOp (D x) g t + scalarMulOp x (D g) t := by
          simp only [scalarMulOp, show D x t = v from hx.deriv]
    refine ⟨hx.deriv, ?_, ?_, ?_, ?_⟩
    · intro g hg
      refine ⟨hProduct g hg, ?_⟩
      rw [hProduct g hg, add_sub_cancel_right]
    · have h : scalarMulOp x (fun _ => 1) = x := by
        funext s
        exact one_smul 𝕜 (x s)
      rw [h]
      exact hx.deriv
    · simp [scalarMulOp, D]
    · have hg : HasDerivAt (fun s : 𝕜 => 1 + (s - t)) 1 t :=
        ((hasDerivAt_id' t).sub_const t).const_add 1
      simpa only [scalarMulOp, sub_self, add_zero, one_smul,
        show D x t = v from hx.deriv, show D (fun s : 𝕜 => 1 + (s - t)) t = 1 from hg.deriv]
        using hProduct _ hg.differentiableAt
  · intro n f r x t hr hx hf
    refine ⟨?_, sub_eq_zero⟩
    have hPosition : HasDerivAt (fun ε : ℝ => r t + ε • x t) (x t) 0 :=
      affineVariation (r t) (x t)
    have hVelocity : HasDerivAt (fun ε : ℝ => D r t + ε • D x t) (D x t) 0 :=
      affineVariation (D r t) (D x t)
    have hComposition := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hPosition
      (by simp : r t = r t + (0 : ℝ) • x t)
    have hResidual : (fun ε : ℝ => D (perturb r x ε) t - f (perturb r x ε t)) =
        (fun ε : ℝ => (D r t + ε • D x t) - f (r t + ε • x t)) := by
      funext ε
      simp only [perturbVelocity hr hx, perturb]
    rw [hResidual]
    exact HasDerivAt.sub hVelocity hComposition
  · intro n m F r x t hr hx hF
    have hCurve :
        HasDerivAt (fun ε : ℝ => stateVelocity (perturb r x ε) t) (x t, D x t) 0 := by
      have h :
          (fun ε : ℝ => stateVelocity (perturb r x ε) t) =
            (fun ε : ℝ => (r t + ε • x t, D r t + ε • D x t)) := by
        funext ε
        change (r t + ε • x t, D (perturb r x ε) t) = _
        rw [perturbVelocity hr hx]
      rw [h]
      exact (affineVariation (r t) (x t)).prodMk (affineVariation (D r t) (D x t))
    have hStart : stateVelocity r t = stateVelocity (perturb r x 0) t := by
      change (r t, D r t) = (r t + (0 : ℝ) • x t, D (perturb r x 0) t)
      rw [perturbVelocity hr hx, zero_smul, zero_smul, add_zero, add_zero]
    apply (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hCurve hStart).congr_deriv
    let L := fderiv ℝ F (stateVelocity r t)
    change L (x t, D x t) = L (0, D x t) + L (x t, 0)
    rw [← map_add]
    simp
  · intro 𝕜 _ n m A B t hB
    have hProduct (x : 𝕜 → State 𝕜 n) (hx : DifferentiableAt 𝕜 x t) :
        D (mulOp B x) t = mulOp (D B) x t + mulOp B (D x) t :=
      deriv_clm_apply hB hx
    have hOrder (x : 𝕜 → State 𝕜 n) (hx : DifferentiableAt 𝕜 x t) :
        rightOrdered A B x t = leftOrdered A B x t + mulOp (D B) x t := by
      change D (mulOp B x) t + mulOp A x t =
        (mulOp B (D x) t + mulOp A x t) + mulOp (D B) x t
      rw [hProduct x hx]
      ac_rfl
    refine ⟨fun x hx => ⟨hProduct x hx, hOrder x hx⟩, ?_⟩
    constructor
    · intro h
      apply ContinuousLinearMap.ext
      intro z
      have hz := h (fun _ => z) (differentiableAt_const z)
      rw [hOrder _ (differentiableAt_const z)] at hz
      have hz' := add_left_cancel (hz.trans (add_zero _).symm)
      simpa only [mulOp, zero_apply] using hz'
    · intro h x hx
      simpa [mulOp, h] using hOrder x hx
  · intro F r x
    have hDerivR (t : ℝ) : HasDerivAt r 1 t := (hasDerivAt_id' t).add_const 1
    have hr (t : ℝ) : D r t = 1 := (hDerivR t).deriv
    have hx (t : ℝ) : D x t = 0 :=
      (hasDerivAt_const t (1 : ℝ)).deriv
    have hF (p : ℝ × ℝ) : HasFDerivAt F
        (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (p.2 - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      hasFDerivAt_fst.mul (hasFDerivAt_snd.sub_const 1)
    have hPosition (t z : ℝ) : positionCoeff F r t z = 0 := by
      change fderiv ℝ F (stateVelocity r t) (z, 0) = 0
      rw [(hF _).fderiv]
      simp [stateVelocity, hr]
    have hVelocity (t z : ℝ) : velocityCoeff F r t z = r t * z := by
      change fderiv ℝ F (stateVelocity r t) (0, z) = r t * z
      rw [(hF _).fderiv]
      simp [stateVelocity, smul_eq_mul]
    have hMul : mulOp (velocityCoeff F r) x = r := by
      funext t
      change velocityCoeff F r t 1 = r t
      simp [hVelocity]
    have hMulR : mulOp (velocityCoeff F r) r = fun t => r t * r t := by
      funext t
      exact hVelocity t (r t)
    refine ⟨?_, fun p => (hF p).differentiableAt, ?_, ?_, ?_, ?_⟩
    · intro t
      change r t * (D r t - 1) = 0
      simp [hr]
    · intro t
      simp [leftOrdered, mulOp, hx, hPosition, hVelocity]
    · simp [rightOrdered, hMul, hr, mulOp, hPosition]
    · simp [leftOrdered, mulOp, hr, hPosition, hVelocity, r]
    · have hAtZero : r 0 = 1 := by simp [r]
      have hSquareValue : D (fun t => r t * r t) 0 = 2 := by
        change deriv (fun t => r t * r t) 0 = 2
        rw [deriv_fun_mul (hDerivR 0).differentiableAt (hDerivR 0).differentiableAt]
        change D r 0 * r 0 + r 0 * D r 0 = 2
        simp only [hr, hAtZero, one_mul, one_add_one_eq_two]
      simp [rightOrdered, hMulR, hSquareValue, mulOp, hPosition]
