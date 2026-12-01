import OMAStatements.S_mo_380669

open OMA.S_mo_380669 MvPolynomial

namespace ConormalExamples

theorem of_variables_lift {k : Type*} [Field k] {n : ℕ} {A : Type*} [CommRing A]
    [Algebra k A] (p : A →ₐ[k] Base k n) (s : Fin n → A)
    (hs : ∀ i, p (s i) = X i) : conormalInjective k p := by
  classical
  let B := Base k n
  letI := p.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algHom p
  have section_eq : p.comp (aeval s) = AlgHom.id k B := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X]
    exact hs i
  have surj : Function.Surjective (algebraMap A B) := fun b =>
    ⟨aeval s b, DFunLike.congr_fun section_eq b⟩
  let I := RingHom.ker (algebraMap A B)
  let lift := (IsScalarTower.toAlgHom k A (A ⧸ I ^ 2)).comp (aeval s)
  have section_sq : (IsScalarTower.toAlgHom k A B).kerSquareLift.comp lift = AlgHom.id k B := by
    apply AlgHom.ext
    intro x
    exact DFunLike.congr_fun section_eq x
  obtain ⟨l, hl⟩ := (retractionKerCotangentToTensorEquivSection (R := k) surj).symm
    ⟨lift, section_sq⟩
  intro x y h
  calc
    x = l (KaehlerDifferential.kerCotangentToTensor k A B x) := (LinearMap.congr_fun hl x).symm
    _ = l (KaehlerDifferential.kerCotangentToTensor k A B y) := congrArg l h
    _ = y := LinearMap.congr_fun hl y

theorem hypersurface {k : Type*} [Field k] {n : ℕ}
    (r : Coordinates k n) (hr : project k n r = 0) :
    conormalInjective k (hypersurfaceMap k r hr) := by
  apply of_variables_lift _ (fun i => Ideal.Quotient.mk _ (retained k n i))
  intro i
  change project k n (retained k n i) = X i
  simp [retained, project]

end ConormalExamples

theorem OMA.solution : type_of% @OMA.S_mo_380669.main := by
  intro k _
  exact ⟨ConormalExamples.hypersurface _ _, ConormalExamples.hypersurface _ _⟩
