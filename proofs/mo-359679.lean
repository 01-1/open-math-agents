import OMAStatements.S_mo_359679
import Mathlib
open OMA.S_mo_359679

theorem OMA.solution : type_of% @OMA.S_mo_359679.main := by
  intro p hp h
  have hprime := hp.out
  have hpos : 0 < (p : ℚ) := by exact_mod_cast hprime.pos
  let e : exps p := ⟨(↑(p-1 : ℕ) : ℚ) / p,p-1,1,by simp⟩
  let x : A p := AddMonoidAlgebra.single e 1
  have he : p • e = cutoff p := by
    apply Subtype.ext
    change (p • ((↑(p-1 : ℕ) : ℚ) / p)) = _
    rw [nsmul_eq_mul]
    change (p : ℚ) * _ = (↑(p-1 : ℕ) : ℚ)
    field_simp
  have hxp : x^p = AddMonoidAlgebra.single (cutoff p) 1 := by
    simp [x, AddMonoidAlgebra.single_pow, he]
  let f := Ideal.Quotient.mk (I p)
  have hz : (f x)^p = 0 := by
    rw [← map_pow, hxp]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hx := h.bijective_frobenius.1 (show (f x)^p = (0 : R p)^p by simpa [zero_pow hprime.ne_zero] using hz)
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx : x ∈ I p)
  have hlt : (e : ℚ) < (cutoff p : ℚ) := by
    change (↑(p-1 : ℕ) : ℚ) / p < ↑(p-1 : ℕ)
    apply (div_lt_iff₀ hpos).2
    have h1 : (1 : ℚ) < p := by exact_mod_cast hprime.one_lt
    have h2 : 0 < (↑(p-1 : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hprime.one_lt
    nlinarith
  have hnot (i : exps p) : cutoff p + i ≠ e := by
    intro heq
    obtain ⟨m,n,hm⟩ := i.property
    have hi : 0 ≤ (i : ℚ) := by rw [hm]; positivity
    have hh := congrArg Subtype.val heq
    change (cutoff p : ℚ) + (i : ℚ) = (e : ℚ) at hh
    linarith
  have hh := congrArg (fun z : A p => z.coeff e) hy
  simp [x, AddMonoidAlgebra.mul_apply, AddMonoidAlgebra.coeff_single, hnot] at hh
