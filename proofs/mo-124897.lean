import OMAStatements.S_mo_124897
import Mathlib
open OMA.S_mo_124897
theorem OMA.solution : type_of% @OMA.S_mo_124897.main := by
  intro A _ _ _ _ D hn C hp hf hu hm
  have build (s : Ind C → A) (hg : good D C s) : realizes D C (valPoly D s).range := by
    obtain ⟨hl,ht⟩ := hg
    constructor
    · rintro _ ⟨p,rfl⟩
      induction p using MvPolynomial.induction_on with
      | C a => simp [valPoly]
      | add p q h₁ h₂ => simpa only [map_add] using (valPoly D s).range.add_mem h₁ h₂
      | mul_X p j ih =>
        have hj : D (valPoly D s (MvPolynomial.X j)) ∈ (valPoly D s).range := by
          refine ⟨MvPolynomial.X (j.1,j.2+1),?_⟩
          simp [valPoly,Function.iterate_succ_apply']
        rw [map_mul, D.leibniz]
        exact (valPoly D s).range.add_mem ((valPoly D s).range.mul_mem ⟨_,rfl⟩ hj) ((valPoly D s).range.mul_mem ⟨_,rfl⟩ ih)
    · intro n x
      constructor
      · intro hx
        let i : Ind C := ⟨n,x,hx⟩
        exact ⟨s i,⟨MvPolynomial.X (i,0),by simp [valPoly]⟩,hl i⟩
      · rintro ⟨b,⟨p,rfl⟩,hb,he⟩
        simpa using (C n).add_mem (hp n he) (ht p n hb)
  refine ⟨⟨?_,?_⟩,build⟩
  · rintro ⟨B,hB,hC⟩
    have hex (i : Ind C) := (hC i.1 i.2).mp i.2.property
    choose s hs hsf he using hex
    have hd (i : Ind C) (k : ℕ) : D^[k] (s i) ∈ B := by
      induction k with
      | zero => exact hs i
      | succ k ih => rw [Function.iterate_succ_apply']; exact hB _ ih
    have incl (p) : valPoly D s p ∈ B := by
      induction p using MvPolynomial.induction_on with
      | C a => simpa [valPoly] using B.algebraMap_mem a
      | add p q h₁ h₂ => simpa using B.add_mem h₁ h₂
      | mul_X p j ih => simpa [valPoly] using B.mul_mem ih (hd j.1 j.2)
    refine ⟨s,fun i => ⟨hsf i,he i⟩,fun p n h => (hC n _).mpr ⟨_,incl p,h,?_⟩⟩
    simp [prev, Function.iterate_fixed (map_zero D)]
  · rintro ⟨s,h⟩
    exact ⟨_,build s h⟩
