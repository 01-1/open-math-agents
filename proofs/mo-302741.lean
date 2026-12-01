import OMAStatements.S_mo_302741
import Mathlib
open Matrix OMA.S_mo_302741
theorem OMA.solution : type_of% @OMA.S_mo_302741.main := by
 intro n k hn hk A U d hsym hA hd hU hD
 have hu := Matrix.mem_unitaryGroup_iff.mp hU
 change U * U.conjTranspose = 1 at hu
 have hdet := congrArg Matrix.det hu
 rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hdet
 have hnorm : ‖U.det‖ = 1 := by
  have H := congrArg norm hdet
  simp only [norm_mul, norm_star, norm_one] at H
  nlinarith [norm_nonneg U.det]
 have hne : U.det ≠ 0 := by intro H; simp [H] at hnorm
 constructor
 · obtain ⟨t, ht⟩ : ∃ t : ℂ, t^n = U.det⁻¹ := IsAlgClosed.exists_pow_nat_eq _ hn
   have ht1 : ‖t‖ = 1 := by
    have H := congrArg norm ht
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (Nat.ne_of_gt hn)).mp (by simpa [hnorm] using H)
   refine ⟨t,ht1,?_⟩
   intro r hr
   constructor
   · refine ⟨r,t • U,hr,?_,?_, by rw [smul_smul]⟩
     · apply Matrix.mem_unitaryGroup_iff.mpr
       change (t • U) * (t • U).conjTranspose = 1
       rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, hu, smul_smul, mul_comm (star t) t, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ht1]
       simp
     · simp [Matrix.det_smul, ht, hne]
   · rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hD, smul_smul, pow_two]
 · intro W z hw hz
   obtain ⟨r,S,hr,hs,hds,rfl⟩ := hw
   have H := congrArg Matrix.det hz
   simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin, hds, mul_one, Matrix.det_diagonal] at H
   simpa only [mul_pow, ← pow_mul, hr, one_mul, mul_one] using congrArg (fun x : ℂ => x ^ k) H.symm
