import OMAStatements.S_mo_282840
import Mathlib
open Matrix
open scoped Matrix
private theorem expInBasis {n : ℕ} (V : Matrix.unitaryGroup (Fin n) ℂ) (a : Fin n → ℝ) : NormedSpace.exp (Complex.I • (V.val * diagonal (fun j => (a j : ℂ)) * V.valᴴ)) = V.val * diagonal (fun j => Complex.exp (Complex.I * a j)) * V.valᴴ := by
 rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
 let v := Unitary.toUnits V
 change NormedSpace.exp (v.val * _ * v.inv) = v.val * _ * v.inv
 rw [show v.inv = (v⁻¹).val from rfl, Matrix.exp_units_conj, Matrix.exp_diagonal]
 congr 2
 congr 1
 ext j
 simp [← Complex.exp_eq_exp_ℂ]

theorem OMA.solution : type_of% @OMA.S_mo_282840.main := by
 intro n N hn hN U hU g hg
 constructor
 · rintro ⟨c, hc⟩
   have h : (∑ k, c k • g k).IsHermitian := by
     change (∑ k, c k • g k)ᴴ = _
     rw [Matrix.conjTranspose_sum]
     exact Finset.sum_congr rfl (fun k _ => (hg k).smul (show IsSelfAdjoint (c k) from rfl))
   have hd : ∑ k, c k • g k = h.eigenvectorUnitary.val * diagonal (fun j => (h.eigenvalues j : ℂ)) * h.eigenvectorUnitary.valᴴ := h.spectral_theorem
   refine ⟨h.eigenvectorUnitary, h.eigenvalues, c, hc.symm.trans ?_, hd⟩
   exact (congrArg (fun M => NormedSpace.exp (Complex.I • M)) hd).trans (expInBasis _ _)
 · rintro ⟨V,a,c,rfl,h⟩
   exact ⟨c, by rw [h, expInBasis]⟩
