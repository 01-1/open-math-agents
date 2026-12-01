import OMAStatements.S_mo_326776
import Mathlib

open OMA.S_mo_326776

theorem OMA.solution : type_of% @OMA.S_mo_326776.main := by
  intro B
  let a : ℤ := B + 1
  have ha : 0 < a := by dsimp [a]; omega
  refine ⟨(a,0), ?_, rfl, ?_, ?_⟩
  · intro h
    have := congrArg Prod.fst h
    change a = 0 at this
    omega
  · ext p
    constructor
    · intro h
      have he := h (a,0) ⟨1, (one_smul ℤ _).symm⟩
      change p.1 * a + p.2 * 0 = 0 at he
      have hz : p.1 = 0 := (mul_eq_zero.mp (by simpa using he : p.1 * a = 0)).resolve_right (ne_of_gt ha)
      exact ⟨p.2, Prod.ext (by simpa using hz) (by simp)⟩
    · rintro ⟨k,rfl⟩ q ⟨m,rfl⟩
      simp
  · rintro p ⟨k,rfl⟩ hp
    have hk : k ≠ 0 := by rintro rfl; simp at hp
    change (B : ℤ) < (k • a)^2 + (k • (0 : ℤ))^2
    simp only [zsmul_eq_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, mul_pow]
    have hk' : 1 ≤ k^2 := by have := sq_pos_of_ne_zero hk; omega
    have h := mul_le_mul_of_nonneg_right hk' (sq_nonneg a)
    dsimp [a] at *
    nlinarith [sq_nonneg (B : ℤ)]
