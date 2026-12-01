import OMAStatements.S_mo_336193
import Mathlib
open OMA.S_mo_336193
open scoped Topology
private theorem adjPartial {d n} (A : X d → Mat n) (x : X d) (v : Fin d) (h : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) :
 (partialM A x v).conjTranspose = partialM (fun y => (A y).conjTranspose) x v := by
 apply Matrix.ext; intro i j
 exact congrArg (fun a : X d →L[ℝ] ℂ => a (Pi.single v 1)) ((Complex.conjCLE.hasFDerivAt.comp x (h j i).hasFDerivAt).fderiv.symm)

theorem OMA.solution : type_of% @OMA.S_mo_336193.main := by
 intro d n O ho U P du dp hu hp x hx
 have nh := ho.mem_nhds hx
 have u v i j := (du v i j x hx).differentiableAt nh
 have p v i j := (dp v i j x hx).differentiableAt nh
 have au v w : (partialM (U v) x w).conjTranspose = -partialM (U v) x w := by
  rw [adjPartial _ _ _ (u v)]
  apply Matrix.ext; intro i j
  have e : (fun y => (U v y).conjTranspose i j) =ᶠ[𝓝 x] (fun y => -(U v y i j)) := Filter.mem_of_superset nh fun y hy => congrArg (fun a : Mat n => a i j) (hu v y hy)
  simp only [partialM, Matrix.neg_apply, e.fderiv_eq (𝕜 := ℝ), fderiv_fun_neg, ContinuousLinearMap.neg_apply]
 have ap v w : (partialM (P v) x w).conjTranspose = partialM (P v) x w := by
  rw [adjPartial _ _ _ (p v)]
  apply Matrix.ext; intro i j
  have e : (fun y => (P v y).conjTranspose i j) =ᶠ[𝓝 x] (fun y => P v y i j) := Filter.mem_of_superset nh fun y hy => congrArg (fun a : Mat n => a i j) (hp v y hy)
  simp only [partialM, e.fderiv_eq (𝕜 := ℝ)]
 have addp v w : partialM ((U+P) v) x w = partialM (U v) x w + partialM (P v) x w := by
  apply Matrix.ext; intro i j
  exact congrArg (fun a : X d →L[ℝ] ℂ => a (Pi.single w 1)) (fderiv_add (u v i j) (p v i j))
 have splitF v w : curv (U+P) x v w = (curv U x v w + mcomm (P v x) (P w x)) + covD U P x v w := by
  simp only [curv, covD, extD, addp]
  simp only [Pi.add_apply, mcomm, add_mul, mul_add]
  abel
 have us v := hu v x hx
 have ps v := hp v x hx
 have skew v w : (curv U x v w + mcomm (P v x) (P w x)).conjTranspose = -(curv U x v w + mcomm (P v x) (P w x)) := by
  simp only [curv, extD, mcomm, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, au, us, ps, neg_mul, mul_neg, neg_neg]
  abel
 have herm v w : (covD U P x v w).conjTranspose = covD U P x v w := by
  simp only [covD, extD, mcomm, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, ap, us, ps, neg_mul, mul_neg]
  abel
 constructor
 · intro h
   have both v w := h v w
   simp only [splitF] at both
   have first v w : curv U x v w + mcomm (P v x) (P w x) = 0 := by
    have e := congrArg Matrix.conjTranspose (both v w)
    rw [Matrix.conjTranspose_add, skew, herm, Matrix.conjTranspose_zero] at e
    apply Matrix.ext; intro i j
    have a := congrArg (fun M : Mat n => M i j) (both v w)
    have b := congrArg (fun M : Mat n => M i j) e
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at a b ⊢
    linear_combination (a-b)/2
   exact ⟨first, fun v w => by simpa only [first, zero_add] using both v w⟩
 · rintro ⟨a,b⟩ v w
   rw [splitF, a, b, add_zero]
