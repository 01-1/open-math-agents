import OMAStatements.S_mo_479492
import Mathlib

namespace OMA.Counter
private abbrev V := ℕ → ℚ
private def pr (n : ℕ) : V →ₗ[ℚ] (Fin n → ℚ) := LinearMap.pi fun i => LinearMap.proj i.val
private noncomputable def form (n : ℕ) : V [⋀^Fin n]→ₗ[ℚ] ℚ := Matrix.detRowAlternating.compLinearMap (pr n)
private def vec (n : ℕ) (i : Fin n) : V := fun j => if i.val = j then 1 else 0
private lemma form_vec (n : ℕ) : form n (vec n) = 1 := by
  change Matrix.det (Matrix.of fun (i j : Fin n) => if i.val = j.val then (1:ℚ) else 0) = 1
  convert Matrix.det_one (R := ℚ) (n := Fin n) using 2
  ext i j
  simp [Matrix.one_apply, Fin.ext_iff]
private noncomputable def allDegrees : Module.Dual ℚ (ExteriorAlgebra ℚ V) :=
  (DirectSum.toModule ℚ ℕ ℚ (fun n => exteriorPower.alternatingMapLinearEquiv (form n))).comp
    (DirectSum.decomposeLinearEquiv (fun n => ⋀[ℚ]^n V)).toLinearMap
private lemma eval_vec (n : ℕ) : allDegrees (ExteriorAlgebra.ιMulti ℚ n (vec n)) = 1 := by
  change DirectSum.toModule ℚ ℕ ℚ _ (DirectSum.decompose (fun n => ⋀[ℚ]^n V) ((exteriorPower.ιMulti ℚ n (vec n) : ⋀[ℚ]^n V) : ExteriorAlgebra ℚ V)) = 1
  rw [DirectSum.decompose_coe]
  change DirectSum.toModule ℚ ℕ ℚ _ (DirectSum.lof ℚ ℕ _ n _) = 1
  rw [DirectSum.toModule_lof, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, form_vec]
end OMA.Counter

open OMA.Counter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479492.main) := by
  intro h
  obtain ⟨e, -, hdeg⟩ := h ℚ V
  let test := fun n => ExteriorAlgebra.ιMulti ℚ n (vec n)
  have bounded (x : ExteriorAlgebra ℚ (Module.Dual ℚ V)) : ∃ k : ℕ, ∀ n > k, e x (test n) = 0 := by
    have hx : x ∈ _ := (ExteriorAlgebra.ιMulti_span ℚ (Module.Dual ℚ V)) ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨k,f⟩,rfl⟩ := hx
      exact ⟨k, fun n hn => hdeg k n (by omega) f (vec n)⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k,hk⟩ := hx
      obtain ⟨l,hl⟩ := hy
      exact ⟨max k l, fun n hn => by simp [hk n (lt_of_le_of_lt (le_max_left _ _) hn), hl n (lt_of_le_of_lt (le_max_right _ _) hn)]⟩
    | smul r x _ hx =>
      obtain ⟨k,hk⟩ := hx
      exact ⟨k, fun n hn => by simp [hk n hn]⟩
  obtain ⟨x,hx⟩ := e.surjective allDegrees
  obtain ⟨k,hk⟩ := bounded x
  have hz := hk (k+1) (by omega)
  rw [hx, show allDegrees (test (k+1)) = 1 from eval_vec _] at hz
  norm_num at hz
