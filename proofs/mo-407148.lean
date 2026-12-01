import OMAStatements.S_mo_407148
import Mathlib

namespace MO407148
open Real Filter Topology
noncomputable def q (t : ℝ) : Fin 2 → ℝ := ![cos t, sin t]
noncomputable def v (t : ℝ) : Fin 2 → ℝ := ![-sin t, cos t]
noncomputable def M (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![3 + 2 * cos t * sin t, sin t ^ 2 - cos t ^ 2;
     sin t ^ 2 - cos t ^ 2, 3 - 2 * cos t * sin t]

private theorem bounds (t : ℝ) (z : Fin 2 → ℝ) :
    2 * (∑ i, z i ^ 2) ≤ ∑ i, z i * ((M t).mulVec z) i ∧
    (∑ i, z i * ((M t).mulVec z) i) ≤ 4 * ∑ i, z i ^ 2 := by
  simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h := sin_sq_add_cos_sq t
  have he : (sin t ^ 2 + cos t ^ 2) * ((z 0)^2 + (z 1)^2) = (z 0)^2 + (z 1)^2 := by rw [h, one_mul]
  constructor
  · nlinarith only [he, sq_nonneg ((cos t + sin t) * z 0 + (sin t - cos t) * z 1)]
  · nlinarith only [he, sq_nonneg ((cos t - sin t) * z 0 + (sin t + cos t) * z 1)]
end MO407148

open MO407148 Real Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407148.main) := by
  intro H
  obtain ⟨hq, -⟩ := H 2 (by decide) (1/3) 2 4 (by norm_num) (by norm_num) (by norm_num) M
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [M] <;> fun_prop)
    (by intro t ht; ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (fun t _ z => (MO407148.bounds t z).1) (fun t _ z => (MO407148.bounds t z).2) q v
    (by intro t ht i; fin_cases i
        · exact (hasDerivAt_cos t).hasDerivWithinAt
        · exact (hasDerivAt_sin t).hasDerivWithinAt)
    (by intro t ht i
        have h := sin_sq_add_cos_sq t
        fin_cases i
        · have he : -(1/3 : ℝ) * ((M t).mulVec (q t)) 0 - 1/3 * v t 0 = -cos t := by
            simp [M, q, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            linear_combination -(sin t / 3) * h
          change HasDerivWithinAt (fun s => -sin s) (-(1/3 : ℝ) * ((M t).mulVec (q t)) 0 - 1/3 * v t 0) _ t
          rw [he]; exact (hasDerivAt_sin t).neg.hasDerivWithinAt
        · have he : -(1/3 : ℝ) * ((M t).mulVec (q t)) 1 - 1/3 * v t 1 = -sin t := by
            simp [M, q, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            linear_combination (cos t / 3) * h
          change HasDerivWithinAt cos (-(1/3 : ℝ) * ((M t).mulVec (q t)) 1 - 1/3 * v t 1) _ t
          rw [he]; exact (hasDerivAt_cos t).hasDerivWithinAt)
  have hc := (tendsto_pi_nhds.mp hq 0).pow 2
  have hs := (tendsto_pi_nhds.mp hq 1).pow 2
  have hz : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 0) := by simpa [q, sin_sq_add_cos_sq] using hs.add hc
  have := tendsto_nhds_unique hz (tendsto_const_nhds (x := (1 : ℝ)))
  norm_num at this
