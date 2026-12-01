import Mathlib

/-! # Embedding Iwahori-Hecke algebra inside q-Schur algebra
https://mathoverflow.net/questions/491013

Use the standard permutation basis of the Hecke algebra over ℂ(q), with
quadratic relation (T-q)(T+1)=0. Use the word tensor basis for the Schur
algebra, the centralizer of the adjacent Hecke operators on tensor space.
Multiplicativity is tested on right multiplication by simple generators.
-/
namespace OMA.S_mo_491013
abbrev K := RatFunc ℂ
noncomputable def q : K := RatFunc.X
abbrev H (n : ℕ) := Equiv.Perm (Fin n) → K
abbrev W (n r : ℕ) := (Fin r → Fin n) → K
noncomputable def basisVec {A : Type} [DecidableEq A] (a : A) : A → K := Pi.single a 1
noncomputable def productSimple {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) (h : i.val+1<n) : H n :=
  let j : Fin n := ⟨i.val+1,h⟩
  let v := w * Equiv.swap i j
  if w i < w j then basisVec v else q • basisVec v + (q-1) • basisVec w
noncomputable def tensorSimple {n r : ℕ} (a : Fin r → Fin n) (i : Fin r) (h : i.val+1<r) : W n r :=
  let j : Fin r := ⟨i.val+1,h⟩
  let b := a ∘ Equiv.swap i j
  if a i = a j then q • basisVec a else if a i < a j then basisVec b else q • basisVec b + (q-1) • basisVec a

theorem main : ∀ n r : ℕ, 2 ≤ n → 0 < r →
  ∃ F : H n →ₗ[K] Module.End K (W n r), Function.Injective F ∧
    (∀ x i h a, F x (tensorSimple a i h) = ∑ b, (F x (basisVec a) b) • tensorSimple b i h) ∧
    (∀ w i h, F (productSimple w i h) = F (basisVec w) * F (basisVec (Equiv.swap i ⟨i.val+1,h⟩))) := by sorry
end OMA.S_mo_491013
