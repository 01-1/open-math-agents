import OMAStatements.S_mo_168459
import Mathlib

-- Disproof: every quoted generator g satisfies Inv (g * N) iff Inv N, where Inv N says that the
-- first two columns of N mod 2 span a totally singular plane of one fixed family (A or C block of
-- odd determinant, A^T C symmetric with even diagonal). Inv holds for 1 and fails for E.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_168459
open OMA.S_mo_168459
open Matrix

/-- Reduction mod 2 of the `A` block of the first two columns. -/
def tp (N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j => ((N (Sum.inl i) (Sum.inl j) : ℤ) : ZMod 2)

/-- Reduction mod 2 of the `C` block of the first two columns. -/
def bt (N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j => ((N (Sum.inr i) (Sum.inl j) : ℤ) : ZMod 2)

/-- Reduction mod 2 of a `2 x 2` block. -/
def cz (P : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  P.map (Int.castRingHom (ZMod 2))

/-- The span of the columns `(t; b)` is a totally singular plane of the first family. -/
def P8 (a00 a01 a10 a11 c00 c01 c10 c11 : ZMod 2) : Prop :=
  (a00 * a11 - a01 * a10 = 1 ∨ c00 * c11 - c01 * c10 = 1) ∧
    a00 * c01 + a10 * c11 = a01 * c00 + a11 * c10 ∧ a00 * c00 + a10 * c10 = 0 ∧
    a01 * c01 + a11 * c11 = 0

/-- The invariant in matrix form. -/
def I2 (t b : Matrix (Fin 2) (Fin 2) (ZMod 2)) : Prop :=
  (t.det = 1 ∨ b.det = 1) ∧ (tᵀ * b) 0 1 = (tᵀ * b) 1 0 ∧ (tᵀ * b) 0 0 = 0 ∧
    (tᵀ * b) 1 1 = 0

lemma I2_iff (t b : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    I2 t b ↔ P8 (t 0 0) (t 0 1) (t 1 0) (t 1 1) (b 0 0) (b 0 1) (b 1 0) (b 1 1) := by
  simp [I2, P8, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

lemma P8_J : ∀ a00 a01 a10 a11 c00 c01 c10 c11 : ZMod 2,
    P8 c00 c01 c10 c11 (-a00) (-a01) (-a10) (-a11) ↔ P8 a00 a01 a10 a11 c00 c01 c10 c11 := by
  unfold P8; decide

lemma P8_T : ∀ s a00 a01 a10 a11 c00 c01 c10 c11 : ZMod 2,
    P8 (a00 + s * c10) (a01 + s * c11) (a10 + s * c00) (a11 + s * c01) c00 c01 c10 c11 ↔
      P8 a00 a01 a10 a11 c00 c01 c10 c11 := by
  unfold P8; decide

lemma tp_mul (P Q R S : Matrix (Fin 2) (Fin 2) ℤ) (N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) :
    tp (fromBlocks P Q R S * N) = cz P * tp N + cz Q * bt N := by
  ext i j
  simp [tp, bt, cz, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

lemma bt_mul (P Q R S : Matrix (Fin 2) (Fin 2) ℤ) (N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) :
    bt (fromBlocks P Q R S * N) = cz R * tp N + cz S * bt N := by
  ext i j
  simp [tp, bt, cz, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

lemma cz_zero : cz 0 = 0 := by ext i j; simp [cz]

lemma cz_one : cz 1 = 1 := by
  ext i j
  simp [cz, Matrix.one_apply]

lemma cz_neg_one : cz (-1) = -1 := by
  ext i j
  simp [cz, Matrix.one_apply]

lemma det_cz_unit (A : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    (cz (A : Matrix (Fin 2) (Fin 2) ℤ)).det = 1 := by
  have h := Matrix.isUnits_det_units A
  rw [Int.isUnit_iff] at h
  have : (cz (A : Matrix (Fin 2) (Fin 2) ℤ)).det =
      Int.castRingHom (ZMod 2) (A : Matrix (Fin 2) (Fin 2) ℤ).det := by
    rw [RingHom.map_det]; rfl
  rw [this]
  rcases h with h | h <;> rw [h] <;> decide

lemma I2_U (A A' t b : Matrix (Fin 2) (Fin 2) (ZMod 2)) (h : Aᵀ * A' = 1) (hA : A.det = 1)
    (hA' : A'.det = 1) : I2 (A * t) (A' * b) ↔ I2 t b := by
  have hX : (A * t)ᵀ * (A' * b) = tᵀ * b := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, h, Matrix.one_mul]
  simp only [I2, hX, Matrix.det_mul, hA, hA', one_mul]

/-- The invariant of a matrix: the image of `span(e1, e2)` mod 2 lies in the first family. -/
def Inv (N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) : Prop := I2 (tp N) (bt N)

lemma gen_inv (g : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)ˣ) (hg : g ∈ mumfordGens)
    (N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) :
    Inv ((g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) * N) ↔ Inv N := by
  rcases hg with hg | ⟨A, hg⟩ | ⟨B, hBs, hBe, hg⟩
  · rw [hg, Inv, Inv, tp_mul, bt_mul, cz_zero, cz_one, cz_neg_one]
    simp only [Matrix.zero_mul, zero_add, Matrix.one_mul, add_zero, Matrix.neg_mul]
    rw [I2_iff, I2_iff]
    simpa using P8_J (tp N 0 0) (tp N 0 1) (tp N 1 0) (tp N 1 1)
      (bt N 0 0) (bt N 0 1) (bt N 1 0) (bt N 1 1)
  · rw [hg, Inv, Inv, tp_mul, bt_mul, cz_zero]
    simp only [Matrix.zero_mul, add_zero, zero_add]
    refine I2_U _ _ _ _ ?_ (det_cz_unit A) ?_
    · rw [cz, cz, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.transpose_mul, A.inv_mul,
        Matrix.transpose_one]
      exact map_one (Int.castRingHom (ZMod 2)).mapMatrix
    · rw [cz, Matrix.transpose_map, Matrix.det_transpose]
      exact det_cz_unit A⁻¹
  · have h2 : (2 : ZMod 2) = 0 := rfl
    have h00 : ((B 0 0 : ℤ) : ZMod 2) = 0 := by
      obtain ⟨r, hr⟩ := hBe 0
      rw [hr, Int.cast_add, ← two_mul, h2, zero_mul]
    have h11 : ((B 1 1 : ℤ) : ZMod 2) = 0 := by
      obtain ⟨r, hr⟩ := hBe 1
      rw [hr, Int.cast_add, ← two_mul, h2, zero_mul]
    have h10 : ((B 1 0 : ℤ) : ZMod 2) = ((B 0 1 : ℤ) : ZMod 2) := by
      have := congrFun (congrFun hBs 0) 1
      rw [Matrix.transpose_apply] at this
      rw [this]
    have hB : cz B = !![0, ((B 0 1 : ℤ) : ZMod 2); ((B 0 1 : ℤ) : ZMod 2), 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [cz, h00, h11, h10]
    rw [hg, Inv, Inv, tp_mul, bt_mul, cz_zero, cz_one, hB]
    simp only [Matrix.zero_mul, zero_add, Matrix.one_mul]
    rw [I2_iff, I2_iff]
    convert P8_T ((B 0 1 : ℤ) : ZMod 2) (tp N 0 0) (tp N 0 1) (tp N 1 0) (tp N 1 1)
      (bt N 0 0) (bt N 0 1) (bt N 1 0) (bt N 1 1) using 2 <;>
      simp [Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- The subgroup of units whose left action preserves the invariant. -/
def H : Subgroup (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)ˣ where
  carrier := {u | ∀ N, Inv ((u : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) * N) ↔ Inv N}
  mul_mem' := fun {u v} hu hv N => by
    rw [Units.val_mul, Matrix.mul_assoc]
    exact (hu _).trans (hv N)
  one_mem' := fun N => by simp
  inv_mem' := fun {u} hu N => by
    rw [← hu ((↑u⁻¹ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) * N), ← Matrix.mul_assoc,
      Units.mul_inv, Matrix.one_mul]

theorem solution : ¬ (∃ u ∈ Subgroup.closure mumfordGens,
    (u : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) = E) := by
  rintro ⟨u, hu, hE⟩
  have hle : Subgroup.closure mumfordGens ≤ H := by
    rw [Subgroup.closure_le]
    intro g hg N
    exact gen_inv g hg N
  have h1 := hle hu 1
  rw [Matrix.mul_one, hE] at h1
  have hI1 : Inv 1 := by
    rw [Inv, I2_iff]
    simp [tp, bt, P8]
  have hIE : ¬ Inv E := by
    rw [Inv, I2_iff]
    simp [tp, bt, E, P8]
  exact hIE (h1.mpr hI1)

end OMA.P_mo_168459

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168459.main) := OMA.P_mo_168459.solution
