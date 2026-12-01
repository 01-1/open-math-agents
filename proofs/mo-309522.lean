import OMAStatements.S_mo_309522
import Mathlib
open OMA.S_mo_309522
private theorem prodD {d : ℕ} (k : Fin d) {a b : X d → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (x : X d) : D k (a*b) x = a x * D k b x + b x * D k a x := by
 simp [D, fderiv_mul (ha x) (hb x), smul_eq_mul]
theorem OMA.solution : type_of% @OMA.S_mo_309522.main := by
 intro d k
 have general : ∀ A B u : X d → ℝ, Differentiable ℝ A → Differentiable ℝ B → Differentiable ℝ u → ∀ x, bracket k A B u x = -2 * B x * D k A x * u x := by
  intro A B u ha hb hu x
  simp only [bracket,T,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,prodD k hb hu,prodD k ha hu,prodD k hb (ha.mul hu)]
  ring
 refine ⟨general, ?_⟩
 intro W h u hu x
 have hw (i) := (h i).differentiable (by norm_num)
 have hd (i) : Differentiable ℝ (D i (W i)) := by
  have hh := (h i).fderiv_right (m := 1) (by norm_num)
  exact (hh.clm_apply (contDiff_const (c := Pi.single i (1 : ℝ)))).differentiable (by norm_num)
 have hs : Differentiable ℝ (square W) := by
  simpa [square] using (Differentiable.sum (u := Finset.univ) (fun i _ => (hw i).mul (hw i)))
 have hv : Differentiable ℝ (divergence W) := by
  simpa [divergence] using (Differentiable.sum (u := Finset.univ) (fun i _ => hd i))
 rw [general _ _ _ (hs.sub hv) (hw k) hu]
 have hfsub : fderiv ℝ (square W - divergence W) x = fderiv ℝ (square W) x - fderiv ℝ (divergence W) x := fderiv_sub (hs x) (hv x)
 have hfsum : fderiv ℝ (divergence W) x = ∑ i, fderiv ℝ (D i (W i)) x := by
  simpa [divergence] using (fderiv_sum (x := x) (u := Finset.univ) (fun i _ => (hd i) x))
 simp only [D, hfsub, hfsum, sub_apply, sum_apply]
