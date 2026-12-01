import OMAStatements.S_mo_308204
import Mathlib
open OMA.S_mo_308204
private def mass (v : Fin 3 → ℝ) := v 0 + v 1 + v 2
private def diff (v : Fin 3 → ℝ) := v 0 - v 1
private theorem bounds (n : ℕ) (y : Fin 3 → ℝ) (hy : ∀ i, 0 ≤ y i) :
    let v := (A^n).mulVec y
    (∀ i, 0 ≤ v i) ∧ (3:ℝ)^n * |diff v| ≤ mass v := by
  induction n with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, one_mul]
    refine ⟨hy, abs_le.mpr ⟨?_, ?_⟩⟩ <;> unfold mass diff <;> linarith [hy 0, hy 1, hy 2]
  | succ n ih =>
    let v := (A^n).mulVec y
    obtain ⟨hv,hb⟩ := ih
    change (3:ℝ)^n * |diff v| ≤ mass v at hb
    change ∀ i, 0 ≤ v i at hv
    rw [pow_succ' A, ← Matrix.mulVec_mulVec]
    change (∀ i, 0 ≤ (A.mulVec v) i) ∧ _ ≤ mass (A.mulVec v)
    have hh : A.mulVec v = ![2*v 0 + v 1 + v 2, v 0 + 2*v 1 + v 2, mass v] := by
      ext i
      have h (a b c : ℤ) : (![a,b,c] : Fin 3 → ℤ) 2 = c := rfl
      fin_cases i <;> norm_num [A,M,Matrix.mulVec,dotProduct,Fin.sum_univ_three,mass,h]
    have hd : diff (A.mulVec v) = diff v := by rw [hh]; simp [diff]; ring
    change _ ∧ (3:ℝ)^(n+1) * |diff (A.mulVec v)| ≤ mass (A.mulVec v)
    rw [hd,hh,pow_succ]
    constructor
    · intro i; fin_cases i <;> simp [mass] <;> linarith [hv 0,hv 1,hv 2]
    · simp [mass] at hb ⊢
      linarith [hv 0,hv 1]

theorem OMA.solution : type_of% @OMA.S_mo_308204.main := by
  refine ⟨by norm_num [M,Matrix.det_fin_three] <;> decide, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  intro x hs hx hi
  have hn : diff x ≠ 0 := sub_ne_zero.mpr (fun h => (by decide : (0 : Fin 3) ≠ 1) (hi.injective h))
  have hp := abs_pos.mpr hn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / |diff x|) (by norm_num : (1:ℝ)<3)
  obtain ⟨y,hy,he⟩ := hx (n+1) (by omega)
  have hb := (bounds (n+1) y hy).2
  rw [he] at hb
  have hh := (div_lt_iff₀ hp).mp hn
  simp [Fin.sum_univ_three] at hs
  unfold mass at hb
  rw [pow_succ] at hb
  linarith
