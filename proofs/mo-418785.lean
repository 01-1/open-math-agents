import OMAStatements.S_mo_418785
import Mathlib

namespace OMA.X_mo_418785

open OMA.S_mo_418785 IsLocalRing Module

theorem result {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    (L : Module.End R (Fin n → R)) :
    (∃ (b : Module.Basis (Fin n) R (Fin n → R)) (μ : Fin n → R),
      ∀ i, L (b i) = μ i • b i) ↔
    Submodule.span (ResidueField R) (eigenvectorReductions L) = ⊤ := by
  classical
  let K := ResidueField R
  constructor
  · rintro ⟨b, μ, hμ⟩
    apply top_unique
    intro w _
    have hw (j : Fin n) : ∃ x : R, residue R x = w j := residue_surjective _
    choose v hv using hw
    have hs : w = ∑ i, (residue R (b.repr v i)) • (fun j => residue R (b i j)) := by
      ext j
      have h := congrArg (fun x : Fin n → R => residue R (x j)) (b.sum_repr v)
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, hv] using h.symm
    rw [hs]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨μ i, b i, hμ i, rfl⟩
  · intro hspan
    change Submodule.span K (eigenvectorReductions L) = ⊤ at hspan
    obtain ⟨t, ht, htCard, htSpan, htLin⟩ :=
      Submodule.exists_finset_span_eq_linearIndepOn K (eigenvectorReductions L)
    have htTop : Submodule.span K (t : Set (Fin n → K)) = ⊤ := htSpan.trans hspan
    have hCard : t.card = n := by
      calc
        _ = Module.finrank K (Submodule.span K (t : Set (Fin n → K))) :=
          htCard.trans (congrArg (fun P : Submodule K (Fin n → K) => Module.finrank K P) htSpan).symm
        _ = n := by rw [htTop, finrank_top, Module.finrank_pi, Fintype.card_fin]
    let e := (Finset.equivFinOfCardEq hCard).symm
    let w : Fin n → Fin n → K := fun i => (e i).val
    have hw (i : Fin n) : w i ∈ eigenvectorReductions L := ht (e i).property
    have hlin : LinearIndependent K w := htLin.comp _ e.injective
    have hRange : Set.range w = (t : Set (Fin n → K)) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).property
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
    have hsp : Submodule.span K (Set.range w) = ⊤ := hRange.symm ▸ htTop
    change ∀ i, ∃ (μ : R) (v : Fin n → R), L v = μ • v ∧
      (fun j => residue R (v j)) = w i at hw
    choose μ v hv hred using hw
    let bK := Module.Basis.mk hlin hsp.ge
    let B : Matrix (Fin n) (Fin n) R := fun j i => v i j
    let eK := Pi.basisFun K (Fin n)
    have hB : (residue R).mapMatrix B = eK.toMatrix bK := by
      ext j i
      change residue R (v i j) = eK.repr (bK i) j
      rw [Pi.basisFun_repr, Module.Basis.mk_apply]
      exact congrFun (hred i) j
    have hdet : IsUnit B.det := by
      apply (residue_ne_zero_iff_isUnit _).1
      rw [RingHom.map_det, hB]
      exact (Matrix.isUnit_det_of_right_inverse (eK.toMatrix_mul_toMatrix_flip bK)).ne_zero
    let eR := Pi.basisFun R (Fin n)
    let b := eR.map (Matrix.toLinearEquiv eR B hdet)
    have hb (i : Fin n) : b i = v i := by
      rw [Module.Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin']
      rw [Matrix.toLin'_apply]
      rw [show eR i = Pi.single i 1 from Pi.basisFun_apply _ _ _, Matrix.mulVec_single_one]
      rfl
    exact ⟨b, μ, fun i => by rw [hb, hv]⟩

end OMA.X_mo_418785

theorem OMA.solution : type_of% @OMA.S_mo_418785.main := by
  intro R _ _ _ n L
  exact OMA.X_mo_418785.result L
