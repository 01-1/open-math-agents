import OMAStatements.S_mo_202553
import Mathlib
open Polynomial OMA.S_mo_202553
noncomputable section
private def L (a : Polynomial ℚ) : Ideal R := RingHom.ker (evalRingHom a)
private lemma lmem (a : Polynomial ℚ) (f : R) : f ∈ L a ↔ f.eval a = 0 := Iff.rfl
private lemma lc (a : Polynomial ℚ) : closedFromU (L a) := by
  intro f h _
  obtain ⟨n,hn⟩ := h
  rw [lmem] at hn ⊢
  simpa [x, eval_mul, eval_pow, X_ne_zero] using hn
private lemma ic {A B : Ideal R} (a : closedFromU A) (b : closedFromU B) : closedFromU (A ⊓ B) := by
  rintro f ⟨n,hn⟩ ⟨m,hm⟩
  exact ⟨a f ⟨n,hn.1⟩ ⟨m,hm.1⟩, b f ⟨n,hn.2⟩ ⟨m,hm.2⟩⟩
private lemma fac {a : Polynomial ℚ} {f : R} (h : f ∈ L a) : y - C a ∣ f := dvd_iff_isRoot.mpr h
private lemma small {a : Polynomial ℚ} (ha : a ≠ 0) (hz : a.eval 0 = 0) {f : R} (hf : f ∈ L 0 ⊓ L a) : (f.derivative.eval 0).eval 0 = 0 := by
  obtain ⟨g,hg⟩ := fac hf.1
  simp only [map_zero,sub_zero] at hg
  have h : f.eval a = 0 := hf.2
  have hga : g ∈ L a := by simpa [lmem,hg,y, eval_mul, ha] using h
  obtain ⟨q,hq⟩ := fac hga
  rw [hg,hq]
  simp [y,derivative_mul,eval_mul,eval_sub,hz]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202553.main) := by
  intro H
  let K := L 0
  let A := K ⊓ L X
  let B := K ⊓ L (X+X)
  have kd : K ≤ D := by
    intro f hf
    obtain ⟨g,hg⟩ := fac hf
    simp only [map_zero,sub_zero] at hg
    rw [hg,mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have sk : A ⊔ B ≤ K := sup_le inf_le_left inf_le_left
  have eqn := H A B K (ic (lc _) (lc _)) (ic (lc _) (lc _)) (lc _) (RingHom.ker_isPrime _) sk (by
    intro f hf t ht
    have u : (y-x)*f ∈ A := ⟨K.mul_mem_left _ hf, by simp [lmem,y,x,eval_mul,eval_sub]⟩
    have v : (y-(x+x))*f ∈ B := ⟨K.mul_mem_left _ hf, by simp [lmem,y,x,eval_mul,eval_sub,eval_add]⟩
    have hu := (le_sup_left : A ≤ A ⊔ B) u
    have hv := (le_sup_right : B ≤ A ⊔ B) v
    have hx : x*f ∈ A ⊔ B := by convert (A ⊔ B).sub_mem hu hv using 1 <;> ring
    rcases ht with h|h <;> subst t <;> refine ⟨1,?_⟩ <;> rw [pow_one]
    · exact hx
    · convert (A ⊔ B).add_mem hx hu using 1 <;> ring) (by rw [sup_eq_right.mpr kd,sup_eq_right.mpr (inf_le_left.trans kd)]) (by rw [sup_eq_right.mpr kd,sup_eq_right.mpr (inf_le_left.trans kd)])
  have hy : y ∈ K := by simp [K,lmem,y]
  rw [eqn] at hy
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hy
  have h₁ := small X_ne_zero (by simp) ha
  have hhx : (X + X : Polynomial ℚ) ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (by norm_num) X_ne_zero
  have h₂ := small hhx (by simp [eval_add]) hb
  have hh := congrArg (fun f : R => (f.derivative.eval 0).eval 0) hab
  simp [y,derivative_add,eval_add,h₁,h₂] at hh
end
