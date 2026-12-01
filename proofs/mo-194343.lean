import OMAStatements.S_mo_194343
import Mathlib
open NumberField OMA.S_mo_194343
theorem OMA.solution : type_of% @OMA.S_mo_194343.main := by
  intro p hp hnp hp3 ζ hζ q hq
  constructor
  · rintro ⟨s,P,hs,hP,hu,hm⟩
    refine ⟨s, Nat.mem_primeFactors.mpr ⟨hq, ?_, ?_⟩⟩
    · let I := Ideal.span {subsetSum hζ s}
      have hl : I ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr hm
      have hh : (I.absNorm : ℤ) ∈ P.under ℤ := hl (Ideal.absNorm_mem I)
      rw [hu, Ideal.mem_span_singleton] at hh
      have hd := Int.natCast_dvd_natCast.mp hh
      simpa [I, Ideal.absNorm_span_singleton] using hd
    · simpa using hs
  · rintro ⟨s,hs⟩
    obtain ⟨_,hd,hn⟩ := Nat.mem_primeFactors.mp hs
    let I := Ideal.span {subsetSum hζ s}
    have hd' : (q : ℤ) ∣ (I.absNorm : ℤ) := Int.natCast_dvd_natCast.mpr (by simpa [I, Ideal.absNorm_span_singleton] using hd)
    obtain ⟨P,hP,hu,hI⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm (Nat.prime_iff_prime_int.mp hq) I hd'
    refine ⟨s,P,?_,hP.isPrime,hu,(Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hI)⟩
    intro hz
    simp [hz] at hn
