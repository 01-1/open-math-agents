import OMAStatements.S_mo_291281
import Mathlib
open OMA.S_mo_291281
private theorem crit {R : Type*} [CommRing R] [IsNoetherianRing R] (p : Ideal R) [p.IsPrime] : IsIntegrallyClosed (R ⧸ p) ↔ Criterion p := by
  let Q := R ⧸ p
  let K := FractionRing Q
  let f := algebraMap Q K
  let q := Ideal.Quotient.mk p
  have inj : Function.Injective f := IsFractionRing.injective Q K
  have nz (b : R) (hb : b ∉ p) : f (q b) ≠ 0 := fun he => hb (Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff f inj).mp he))
  have conv (a b d : R) : a - b*d ∈ p ↔ f (q a) = f (q b) * f (q d) := by
    calc
      a - b*d ∈ p ↔ q (a - b*d) = 0 := Ideal.Quotient.eq_zero_iff_mem.symm
      _ ↔ q a = q b * q d := by rw [map_sub, map_mul, sub_eq_zero]
      _ ↔ f (q a) = f (q b * q d) := inj.eq_iff.symm
      _ ↔ _ := by rw [map_mul]
  rw [isIntegrallyClosed_iff K]
  constructor
  · intro h a b c hb hc H
    let x := f (q a) / f (q b)
    have hi : IsAlmostIntegral Q x := by
      refine ⟨q c, mem_nonZeroDivisors_iff_ne_zero.mpr (fun he => hc (Ideal.Quotient.eq_zero_iff_mem.mp he)), ?_⟩
      intro n
      obtain ⟨d,hd⟩ := H n
      refine ⟨q d, ?_⟩
      have e := (conv _ _ _).mp hd
      simp only [map_mul,map_pow] at e
      rw [Algebra.smul_def]
      change f (q d) = f (q c) * (f (q a) / f (q b)) ^ n
      rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero _ (nz b hb))]
      linear_combination -e
    obtain ⟨y,hy⟩ := h (isAlmostIntegral_iff_isIntegral.mp hi)
    obtain ⟨d,rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨d,(conv _ _ _).mpr ?_⟩
    change f (q d) = f (q a) / f (q b) at hy
    have e := (eq_div_iff (nz b hb)).mp hy
    linear_combination -e
  · intro h x hx
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective Q x
    obtain ⟨A,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨B,rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨c,hc,H⟩ := isAlmostIntegral_iff_isIntegral.mpr hx
    obtain ⟨C,rfl⟩ := Ideal.Quotient.mk_surjective c
    have hB : B ∉ p := fun he => mem_nonZeroDivisors_iff_ne_zero.mp hb (Ideal.Quotient.eq_zero_iff_mem.mpr he)
    have hC : C ∉ p := fun he => mem_nonZeroDivisors_iff_ne_zero.mp hc (Ideal.Quotient.eq_zero_iff_mem.mpr he)
    obtain ⟨d,hd⟩ := h A B C hB hC (by
      intro n
      obtain ⟨y,hy⟩ := H n
      obtain ⟨d,rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨d,(conv _ _ _).mpr ?_⟩
      simp only [map_mul,map_pow]
      rw [Algebra.smul_def] at hy
      change f (q d) = f (q C) * (f (q A) / f (q B))^n at hy
      rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero _ (nz B hB))] at hy
      linear_combination -hy)
    refine ⟨q d,(eq_div_iff (nz B hB)).mpr ?_⟩
    change f (q d) * f (q B) = f (q A)
    have e := (conv _ _ _).mp hd
    linear_combination -e

theorem OMA.solution : type_of% @OMA.S_mo_291281.main := by
  exact ⟨fun _ p _ => crit p, fun _ _ _ p _ => crit p⟩