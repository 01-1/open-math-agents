import OMAStatements.S_oeis_a396563
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace A396563Proof

open Finset Matrix Polynomial OMA.S_oeis_a396563

/-! ### Step 1: Stirling inversion and Jacobi complementary minor identity -/

private lemma stirling_inv (r c : ℕ) :
    ∑ t ∈ Finset.range (r + 1),
      (-1 : ℚ) ^ (r - t) * (r.stirlingFirst t : ℚ) * (t.stirlingSecond c : ℚ) =
      if r = c then 1 else 0 := by
  induction r generalizing c with
  | zero =>
    cases c with
    | zero => simp
    | succ d => simp
  | succ r ih =>
    cases c with
    | zero =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro t _
      cases t with
      | zero => simp
      | succ u => simp
    | succ d =>
      rw [Finset.sum_range_succ']
      simp only [Nat.stirlingFirst_succ_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have hsplit :
          ∑ u ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ (r + 1 - (u + 1)) * ((r + 1).stirlingFirst (u + 1) : ℚ) *
              ((u + 1).stirlingSecond (d + 1) : ℚ) =
          (r : ℚ) * (∑ u ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ (r - u) * (r.stirlingFirst (u + 1) : ℚ) *
              ((u + 1).stirlingSecond (d + 1) : ℚ)) +
          ∑ u ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ (r - u) * (r.stirlingFirst u : ℚ) *
              ((u + 1).stirlingSecond (d + 1) : ℚ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u _
        rw [Nat.add_sub_add_right, Nat.stirlingFirst_succ_succ]
        push_cast
        ring
      rw [hsplit]
      have h1 :
          ∑ u ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ (r - u) * (r.stirlingFirst (u + 1) : ℚ) *
              ((u + 1).stirlingSecond (d + 1) : ℚ) =
          -(if r = d + 1 then (1 : ℚ) else 0) := by
        rw [Finset.sum_range_succ]
        have hlast : r.stirlingFirst (r + 1) = 0 := Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self r)
        simp only [hlast, Nat.cast_zero, mul_zero, zero_mul, add_zero]
        have hih := ih (d + 1)
        rw [Finset.sum_range_succ'] at hih
        simp only [Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero, add_zero] at hih
        rw [← hih, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.mem_range] at hu
        have hpow : (-1 : ℚ) ^ (r - u) = -((-1 : ℚ) ^ (r - (u + 1))) := by
          have : r - u = (r - (u + 1)) + 1 := by omega
          rw [this, pow_succ]
          ring
        rw [hpow]
        ring
      have h2 :
          ∑ u ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ (r - u) * (r.stirlingFirst u : ℚ) *
              ((u + 1).stirlingSecond (d + 1) : ℚ) =
          ((d + 1 : ℕ) : ℚ) * (if r = d + 1 then (1 : ℚ) else 0) +
            (if r = d then (1 : ℚ) else 0) := by
        rw [← ih (d + 1), ← ih d, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u _
        rw [Nat.stirlingSecond_succ_succ]
        push_cast
        ring
      rw [h1, h2]
      by_cases h1' : r = d + 1 <;> by_cases h2' : r = d
      · omega
      · subst h1'; simp [Nat.add_comm]
      · subst h2'; simp
      · simp [h1', h2']

private lemma sign_finRotate_pow_mul (m k : ℕ) :
    (Equiv.Perm.sign ((finRotate (m + k)) ^ m) : ℚ) = (-1 : ℚ) ^ (m * k) := by
  cases m with
  | zero => simp
  | succ m =>
    have hrot : Equiv.Perm.sign (finRotate (m + 1 + k)) = (-1 : ℤˣ) ^ (m + k) := by
      have hcomm : m + 1 + k = (m + k) + 1 := by omega
      rw [hcomm, sign_finRotate]
      simp
    rw [map_pow, hrot, ← pow_mul]
    push_cast
    have hev : Even ((m + 1) * m) := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(t + t + 1) * t, by ring⟩
      · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
    have hexp : (m + k) * (m + 1) = (m + 1) * k + (m + 1) * m := by ring
    rw [hexp, pow_add, hev.neg_one_pow, mul_one]

private lemma step1_jacobi (n k m : ℕ) :
    original n k m =
      (Matrix.of fun (a b : Fin m) =>
        ((n + k + a.val + 1).stirlingSecond (n + b.val + 1) : ℚ)).det := by
  let A : Matrix (Fin (m + k)) (Fin (m + k)) ℚ :=
    Matrix.of fun r c => (-1 : ℚ) ^ (r.val - c.val) * ((n + r.val + 1).stirlingFirst (n + c.val + 1) : ℚ)
  let B : Matrix (Fin (m + k)) (Fin (m + k)) ℚ :=
    Matrix.of fun r c => ((n + r.val + 1).stirlingSecond (n + c.val + 1) : ℚ)
  have hAB : A * B = 1 := by
    ext r c
    simp only [Matrix.mul_apply, A, B, Matrix.of_apply, Matrix.one_apply]
    have hsum :
        ∑ t : Fin (m + k),
          (-1 : ℚ) ^ (r.val - t.val) * ((n + r.val + 1).stirlingFirst (n + t.val + 1) : ℚ) *
            ((n + t.val + 1).stirlingSecond (n + c.val + 1) : ℚ) =
        ∑ u ∈ Finset.range (n + r.val + 1 + 1),
          (-1 : ℚ) ^ (n + r.val + 1 - u) * ((n + r.val + 1).stirlingFirst u : ℚ) *
            (u.stirlingSecond (n + c.val + 1) : ℚ) := by
      symm
      rw [← Finset.sum_subset (s₁ := Finset.image (fun t : Fin (m + k) => n + t.val + 1) (Finset.univ.filter (fun t => t.val ≤ r.val)))]
      · rw [Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; exact Fin.ext (by omega))]
        rw [Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun t : Fin (m + k) => t.val ≤ r.val))]
        · apply Finset.sum_congr rfl
          intro t ht
          have : n + r.val + 1 - (n + t.val + 1) = r.val - t.val := by omega
          rw [this]
        · intro t _ ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ht
          have h0 : (n + r.val + 1).stirlingFirst (n + t.val + 1) = 0 :=
            Nat.stirlingFirst_eq_zero_of_lt (by omega)
          simp [h0]
      · intro u hu
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases hu with ⟨t, ht, rfl⟩
        rw [Finset.mem_range]; omega
      · intro u hu hnot
        rw [Finset.mem_range] at hu
        by_cases hlt : u < n + 1
        · have h0 : u.stirlingSecond (n + c.val + 1) = 0 :=
            Nat.stirlingSecond_eq_zero_of_lt (by omega)
          simp [h0]
        · exfalso
          apply hnot
          refine Finset.mem_image.mpr ⟨⟨u - n - 1, by omega⟩, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
    rw [hsum, stirling_inv]
    by_cases hrc : r = c
    · subst hrc; simp
    · have hne : n + r.val + 1 ≠ n + c.val + 1 := by
        intro h; apply hrc; exact Fin.ext (by omega)
      rw [if_neg hrc, if_neg hne]
  have hBdet : B.det = 1 := by
    have htri : B.IsLowerTriangular := by
      intro r c hlt
      have hlt' : r.val < c.val := hlt
      simp only [B, Matrix.of_apply]
      have h0 : (n + r.val + 1).stirlingSecond (n + c.val + 1) = 0 :=
        Nat.stirlingSecond_eq_zero_of_lt (by omega)
      simp [h0]
    rw [Matrix.det_of_isLowerTriangular B htri]
    apply Finset.prod_eq_one
    intro i _
    simp [B, Nat.stirlingSecond_self]
  have hBA : B * A = 1 := by
    have hBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (by rw [hBdet]; exact isUnit_one)
    have hAinv : A = B⁻¹ := by
      calc A = A * 1 := (Matrix.mul_one A).symm
        _ = A * (B * B⁻¹) := by rw [hBinv]
        _ = (A * B) * B⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = B⁻¹ := by rw [hAB, Matrix.one_mul]
    rw [hAinv, hBinv]
  let e₁ : Fin m ⊕ Fin k ≃ Fin (m + k) := finSumFinEquiv
  let e₂ : Fin k ⊕ Fin m ≃ Fin (m + k) := finSumFinEquiv.trans (finCongr (add_comm k m))
  let A₁₁ : Matrix (Fin m) (Fin k) ℚ := A.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)
  let A₂₁ : Matrix (Fin k) (Fin k) ℚ := A.submatrix (e₁ ∘ Sum.inr) (e₂ ∘ Sum.inl)
  let X_blk : Matrix (Fin m ⊕ Fin k) (Fin k ⊕ Fin m) ℚ := Matrix.fromBlocks A₁₁ 1 A₂₁ 0
  let X₀ : Matrix (Fin (m + k)) (Fin (m + k)) ℚ := X_blk.submatrix e₁.symm e₂.symm
  let B₁₁ : Matrix (Fin k) (Fin m) ℚ := B.submatrix (e₂ ∘ Sum.inl) (e₁ ∘ Sum.inl)
  let B₂₁ : Matrix (Fin m) (Fin m) ℚ := B.submatrix (e₂ ∘ Sum.inr) (e₁ ∘ Sum.inl)
  have hBX : (B * X₀).submatrix e₂ e₂ = Matrix.fromBlocks 1 B₁₁ 0 B₂₁ := by
    ext r c
    rcases c with j | i
    · have hcol : ∀ t : Fin (m + k), X₀ t (e₂ (Sum.inl j)) = A t (e₂ (Sum.inl j)) := by
        intro t
        obtain ⟨s, rfl⟩ := e₁.surjective t
        rcases s with a | b <;> simp [X₀, X_blk, A₁₁, A₂₁]
      simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      have : ∑ t, B (e₂ r) t * X₀ t (e₂ (Sum.inl j)) = (B * A) (e₂ r) (e₂ (Sum.inl j)) := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun t _ => by rw [hcol t]
      rw [this, hBA, Matrix.one_apply]
      rcases r with j' | i'
      · simp [Matrix.fromBlocks, Matrix.one_apply, e₂.injective.eq_iff]
      · simp [Matrix.fromBlocks, e₂.injective.eq_iff]
    · simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      have hcol : ∀ t : Fin (m + k), X₀ t (e₂ (Sum.inr i)) = if t = e₁ (Sum.inl i) then 1 else 0 := by
        intro t
        obtain ⟨s, rfl⟩ := e₁.surjective t
        rcases s with a | b
        · simp [X₀, X_blk, Matrix.one_apply, e₁.injective.eq_iff]
        · simp [X₀, X_blk, e₁.injective.eq_iff]
      have : ∑ t, B (e₂ r) t * X₀ t (e₂ (Sum.inr i)) = B (e₂ r) (e₁ (Sum.inl i)) := by
        simp [hcol]
      rw [this]
      rcases r with j' | i' <;> simp [Matrix.fromBlocks, B₁₁, B₂₁]
  have hX₀_eq_B₂₁ : X₀.det = B₂₁.det := by
    have h1 : (B * X₀).det = X₀.det := by rw [Matrix.det_mul, hBdet, one_mul]
    rw [← h1, ← Matrix.det_submatrix_equiv_self e₂ (B * X₀), hBX,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  let Y : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℚ := Matrix.fromBlocks 1 A₁₁ 0 A₂₁
  let τ : Equiv.Perm (Fin m ⊕ Fin k) := e₁.trans (e₂.symm.trans (Equiv.sumComm (Fin m) (Fin k)).symm)
  have hX₀_Y : X₀.submatrix e₁ e₁ = Y.submatrix id τ := by
    ext r c
    simp only [X₀, Y, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply, τ, Equiv.trans_apply]
    rcases r with a | b <;> cases h : e₂.symm (e₁ c) <;> simp [X_blk, Matrix.fromBlocks]
  have hY_det : Y.det = A₂₁.det := by
    simp [Y, Matrix.det_fromBlocks_zero₂₁]
  have hX₀_eq_A₂₁ : X₀.det = (Equiv.Perm.sign τ : ℚ) * A₂₁.det := by
    rw [← Matrix.det_submatrix_equiv_self e₁ X₀, hX₀_Y, Matrix.det_permute', hY_det]
  have hsign_τ : (Equiv.Perm.sign τ : ℚ) = (-1 : ℚ) ^ (m * k) := by
    let p : Equiv.Perm (Fin (m + k)) := e₁.symm.trans (τ.trans e₁)
    have hconj : Equiv.Perm.sign τ = Equiv.Perm.sign p := by
      have : p = Equiv.permCongr e₁ τ := rfl
      rw [this, Equiv.Perm.sign_permCongr]
    rw [hconj]
    have hp_eq : p = (finRotate (m + k)) ^ m := by
      have hrot_one : ∀ (N : ℕ) (y : Fin N), (finRotate N y).val = (y.val + 1) % N := by
        intro N y
        cases N with
        | zero => exact Fin.elim0 y
        | succ N =>
          rw [finRotate_apply, Fin.val_add, Fin.val_one']
          simp [Nat.add_mod_mod]
      have hrot_pow : ∀ (t : ℕ) (a : Fin (m + k)),
          (((finRotate (m + k)) ^ t) a).val = (a.val + t) % (m + k) := by
        intro t
        induction t with
        | zero =>
          intro a
          simp [Nat.mod_eq_of_lt a.isLt]
        | succ t iht =>
          intro a
          rw [pow_succ', Equiv.Perm.mul_apply, hrot_one, iht, Nat.mod_add_mod, add_assoc]
      ext ⟨x, hx⟩
      rw [hrot_pow]
      simp only [p, τ, Equiv.trans_apply, Equiv.apply_symm_apply]
      by_cases hxk : x < k
      · have he2 : e₂.symm ⟨x, hx⟩ = Sum.inl ⟨x, hxk⟩ := by
          apply e₂.injective
          simp [e₂, finSumFinEquiv_apply_left]
        rw [he2]
        simp only [Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inl, e₁,
          finSumFinEquiv_apply_right, Fin.natAdd_mk]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · have he2 : e₂.symm ⟨x, hx⟩ = Sum.inr ⟨x - k, by omega⟩ := by
          apply e₂.injective
          simp only [Equiv.apply_symm_apply, e₂, Equiv.trans_apply, finSumFinEquiv_apply_right,
            finCongr_apply]
          ext; dsimp; omega
        rw [he2]
        simp only [Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inr, e₁,
          finSumFinEquiv_apply_left, Fin.castAdd_mk]
        have : x + m = (x - k) + (m + k) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hp_eq, sign_finRotate_pow_mul]
  have hA₂₁_det : A₂₁.det = (-1 : ℚ) ^ (k * m) * original n k m := by
    let S₁ : Matrix (Fin k) (Fin k) ℚ :=
      square k (fun i j => ((n + m + i + 1).stirlingFirst (n + j + 1) : ℚ))
    have hA₂₁_eq :
        A₂₁ = Matrix.diagonal (fun i : Fin k => (-1 : ℚ) ^ m * (-1 : ℚ) ^ i.val) * S₁ *
          Matrix.diagonal (fun j : Fin k => (-1 : ℚ) ^ j.val) := by
      ext i j
      simp only [A₂₁, A, S₁, square, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Function.comp_apply, e₁, e₂, finSumFinEquiv_apply_right,
        finSumFinEquiv_apply_left, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
        Fin.val_castAdd, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.sum_ite_eq]
      have hidx : n + (m + i.val) + 1 = n + m + i.val + 1 := by omega
      rw [hidx]
      by_cases hle : j.val ≤ m + i.val
      · have hsign : (-1 : ℚ) ^ (m + i.val - j.val) =
            (-1 : ℚ) ^ m * (-1 : ℚ) ^ i.val * (-1 : ℚ) ^ j.val := by
          have hev : Even (2 * j.val) := ⟨j.val, by ring⟩
          have h1 : (-1 : ℚ) ^ (m + i.val - j.val + 2 * j.val) =
              (-1 : ℚ) ^ (m + i.val - j.val) := by
            rw [pow_add, hev.neg_one_pow, mul_one]
          rw [← h1]
          have h2 : m + i.val - j.val + 2 * j.val = m + i.val + j.val := by omega
          rw [h2, pow_add, pow_add]
        rw [hsign]; ring
      · have h0 : (n + m + i.val + 1).stirlingFirst (n + j.val + 1) = 0 :=
          Nat.stirlingFirst_eq_zero_of_lt (by omega)
        simp [h0]
    rw [hA₂₁_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    have hprod :
        (∏ i : Fin k, (-1 : ℚ) ^ m * (-1 : ℚ) ^ i.val) * S₁.det * (∏ j : Fin k, (-1 : ℚ) ^ j.val) =
        (-1 : ℚ) ^ (k * m) * S₁.det := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      have hsq : (∏ i : Fin k, (-1 : ℚ) ^ i.val) * (∏ j : Fin k, (-1 : ℚ) ^ j.val) = 1 := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_eq_one
        intro i _
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc
        (-1 : ℚ) ^ (m * k) * (∏ i : Fin k, (-1 : ℚ) ^ i.val) * S₁.det *
            (∏ j : Fin k, (-1 : ℚ) ^ j.val)
          = (-1 : ℚ) ^ (m * k) *
              ((∏ i : Fin k, (-1 : ℚ) ^ i.val) * (∏ j : Fin k, (-1 : ℚ) ^ j.val)) * S₁.det := by
            ring
        _ = (-1 : ℚ) ^ (k * m) * S₁.det := by rw [hsq, mul_one, mul_comm m k]
    rw [hprod]
    rfl
  have hB₂₁_eq :
      B₂₁ = Matrix.of fun (a b : Fin m) =>
        ((n + k + a.val + 1).stirlingSecond (n + b.val + 1) : ℚ) := by
    ext a b
    simp only [B₂₁, B, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply, e₁, e₂,
      Equiv.trans_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finCongr_apply,
      Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]
    congr 2
    omega
  rw [← hB₂₁_eq, ← hX₀_eq_B₂₁, hX₀_eq_A₂₁, hsign_τ, hA₂₁_det]
  rw [← mul_assoc, ← pow_add, mul_comm k m, ← two_mul, pow_mul]
  norm_num

/-! ### Step 2: Explicit inclusion-exclusion formula for Stirling numbers of the second kind -/

private lemma stirlingSecond_explicit (N c : ℕ) :
    ((N + 1).stirlingSecond (c + 1) : ℚ) =
      ∑ r ∈ Finset.range (c + 1),
        ((r + 1 : ℕ) : ℚ) ^ N * (-1 : ℚ) ^ (c - r) /
          ((r.factorial : ℚ) * ((c - r).factorial : ℚ)) := by
  induction N generalizing c with
  | zero =>
    have hmul : (c.factorial : ℚ) *
        (∑ r ∈ Finset.range (c + 1),
          ((r + 1 : ℕ) : ℚ) ^ 0 * (-1 : ℚ) ^ (c - r) /
            ((r.factorial : ℚ) * ((c - r).factorial : ℚ))) =
        ∑ r ∈ Finset.range (c + 1), (c.choose r : ℚ) * (1 : ℚ) ^ r * (-1 : ℚ) ^ (c - r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      have hle : r ≤ c := by omega
      have hch : (c.choose r : ℚ) * (r.factorial : ℚ) * ((c - r).factorial : ℚ) = (c.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
      have hr0 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hcr0 : ((c - r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (c - r))
      field_simp
      rw [← hch]
      ring
    have hbin : ∑ r ∈ Finset.range (c + 1), (c.choose r : ℚ) * (1 : ℚ) ^ r * (-1 : ℚ) ^ (c - r) =
        (1 + (-1 : ℚ)) ^ c := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro r _
      ring
    have hc0 : (c.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
    have hsum0 : ∑ r ∈ Finset.range (c + 1),
          ((r + 1 : ℕ) : ℚ) ^ 0 * (-1 : ℚ) ^ (c - r) /
            ((r.factorial : ℚ) * ((c - r).factorial : ℚ)) =
        if c = 0 then 1 else 0 := by
      cases c with
      | zero => simp
      | succ d =>
        have hzero : ((d + 1).factorial : ℚ) *
            (∑ r ∈ Finset.range (d + 2),
              ((r + 1 : ℕ) : ℚ) ^ 0 * (-1 : ℚ) ^ (d + 1 - r) /
                ((r.factorial : ℚ) * ((d + 1 - r).factorial : ℚ))) = 0 := by
          rw [hmul, hbin]
          norm_num
        have hne : ((d + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have := (mul_eq_zero.mp hzero).resolve_left hne
        simpa using this
    rw [hsum0]
    cases c with
    | zero => simp [Nat.stirlingSecond_self]
    | succ d =>
      have h0 : (1 : ℕ).stirlingSecond (d + 2) = 0 := Nat.stirlingSecond_eq_zero_of_lt (by omega)
      simp [h0]
  | succ N ih =>
    rw [Nat.stirlingSecond_succ_succ]
    cases c with
    | zero =>
      simp [ih 0]
    | succ d =>
      push_cast
      rw [ih (d + 1), ih d]
      have hdiff :
          ((d + 2 : ℕ) : ℚ) * (∑ r ∈ Finset.range (d + 2),
            ((r + 1 : ℕ) : ℚ) ^ N * (-1 : ℚ) ^ (d + 1 - r) /
              ((r.factorial : ℚ) * ((d + 1 - r).factorial : ℚ))) -
          (∑ r ∈ Finset.range (d + 2),
            ((r + 1 : ℕ) : ℚ) ^ (N + 1) * (-1 : ℚ) ^ (d + 1 - r) /
              ((r.factorial : ℚ) * ((d + 1 - r).factorial : ℚ))) =
          -(∑ r ∈ Finset.range (d + 1),
            ((r + 1 : ℕ) : ℚ) ^ N * (-1 : ℚ) ^ (d - r) /
              ((r.factorial : ℚ) * ((d - r).factorial : ℚ))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
        have hlast :
            ((d + 2 : ℕ) : ℚ) * (((d + 2 : ℕ) : ℚ) ^ N * (-1 : ℚ) ^ 0 /
              (((d + 1).factorial : ℚ) * (Nat.factorial 0 : ℚ))) -
            ((d + 2 : ℕ) : ℚ) ^ (N + 1) * (-1 : ℚ) ^ 0 /
              (((d + 1).factorial : ℚ) * (Nat.factorial 0 : ℚ)) = 0 := by
          rw [pow_succ']
          ring
        simp only [Nat.sub_self, hlast, add_zero, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_range] at hr
        have hsub : d + 1 - r = (d - r) + 1 := by omega
        have hfac : ((d + 1 - r).factorial : ℚ) = ((d - r + 1 : ℕ) : ℚ) * ((d - r).factorial : ℚ) := by
          rw [hsub, Nat.factorial_succ]
          push_cast
          ring
        have hpow : (-1 : ℚ) ^ (d + 1 - r) = -((-1 : ℚ) ^ (d - r)) := by
          rw [hsub, pow_succ]
          ring
        have hnum : ((d + 2 : ℕ) : ℚ) - ((r + 1 : ℕ) : ℚ) = ((d - r + 1 : ℕ) : ℚ) := by
          have hnat : d + 2 = (d - r + 1) + (r + 1) := by omega
          have hq : ((d + 2 : ℕ) : ℚ) = ((d - r + 1 : ℕ) : ℚ) + ((r + 1 : ℕ) : ℚ) := by
            exact_mod_cast hnat
          linarith
        have hne1 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        have hne2 : ((d - r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne3 : ((d - r + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hfac, hpow, pow_succ']
        field_simp
        nlinarith [hnum]
      push_cast at hdiff ⊢
      linarith

/-! ### Step 3: Cauchy–Binet formula -/

private lemma cauchy_binet {m N : ℕ} (M₁ : Matrix (Fin m) (Fin N) ℚ) (M₂ : Matrix (Fin N) (Fin m) ℚ) :
    (M₁ * M₂).det =
      ∑ f : Fin m ↪o Fin N, (M₁.submatrix id f).det * (M₂.submatrix f id).det := by
  have hexp :
      (M₁ * M₂).det =
        ∑ g : Fin m → Fin N, (∏ i : Fin m, M₂ (g i) i) * (M₁.submatrix id g).det := by
    rw [Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul]
    have hstep : ∀ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℚ) * (∏ i : Fin m, (M₁ * M₂) (σ i) i) =
        ∑ g : Fin m → Fin N,
          ((Equiv.Perm.sign σ : ℤ) : ℚ) * (∏ i : Fin m, M₁ (σ i) (g i) * M₂ (g i) i) := by
      intro σ
      have hprod : (∏ i : Fin m, (M₁ * M₂) (σ i) i) =
          ∑ g : Fin m → Fin N, ∏ i : Fin m, M₁ (σ i) (g i) * M₂ (g i) i := by
        calc
          (∏ i : Fin m, (M₁ * M₂) (σ i) i)
            = ∏ i : Fin m, ∑ r : Fin N, M₁ (σ i) r * M₂ r i := by
              apply Finset.prod_congr rfl; intro i _; exact Matrix.mul_apply
          _ = ∑ g : Fin m → Fin N, ∏ i : Fin m, M₁ (σ i) (g i) * M₂ (g i) i :=
              Fintype.prod_sum (fun i r => M₁ (σ i) r * M₂ r i)
      rw [hprod, Finset.mul_sum]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    rw [Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.submatrix_apply, id_eq, Finset.prod_mul_distrib]
    ring
  rw [hexp]
  have hzero :
      ∑ g : Fin m → Fin N, (∏ i : Fin m, M₂ (g i) i) * (M₁.submatrix id g).det =
      ∑ g ∈ Finset.univ.filter (fun g : Fin m → Fin N => Function.Injective g),
        (∏ i : Fin m, M₂ (g i) i) * (M₁.submatrix id g).det := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro g _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    unfold Function.Injective at hnot
    push Not at hnot
    rcases hnot with ⟨i, j, hij, hne⟩
    have hdet0 : (M₁.submatrix id g).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun r => by simp [hij])
    simp [hdet0]
  rw [hzero]
  let Φ : (Fin m ↪o Fin N) × Equiv.Perm (Fin m) → Fin m → Fin N :=
    fun p => fun i => p.1 (p.2 i)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨f₁, τ₁⟩ ⟨f₂, τ₂⟩ h
    have hrange : Finset.univ.image f₁ = Finset.univ.image f₂ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨τ₂ (τ₁.symm i), ?_⟩
        have := congrFun h (τ₁.symm i)
        simpa [Φ] using this.symm
      · rintro ⟨i, rfl⟩
        refine ⟨τ₁ (τ₂.symm i), ?_⟩
        have := congrFun h (τ₂.symm i)
        simpa [Φ] using this
    have hf : f₁ = f₂ := by
      have hc : (Finset.univ.image f₁).card = m := by
        rw [Finset.card_image_of_injective _ f₁.injective, Finset.card_univ, Fintype.card_fin]
      have h1 := Finset.orderEmbOfFin_unique hc (fun i => by simp) f₁.strictMono
      have h2 := Finset.orderEmbOfFin_unique hc
        (fun i => by rw [hrange]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)) f₂.strictMono
      exact RelEmbedding.ext (congrFun (h1.trans h2.symm))
    subst hf
    have hτ : τ₁ = τ₂ := by
      apply Equiv.ext
      intro i
      exact f₁.injective (congrFun h i)
    subst hτ
    rfl
  have hΦ_mem : ∀ p, Φ p ∈ Finset.univ.filter (fun g : Fin m → Fin N => Function.Injective g) := by
    rintro ⟨f, τ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact f.injective.comp τ.injective
  have hΦ_surj :
      ∀ g ∈ Finset.univ.filter (fun g : Fin m → Fin N => Function.Injective g),
        ∃ p, Φ p = g := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    let s := Finset.univ.image g
    have hs : s.card = m := by
      rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
    let f : Fin m ↪o Fin N := s.orderEmbOfFin hs
    have hrange : ∀ i : Fin m, ∃ j : Fin m, f j = g i := by
      intro i
      have hmem : g i ∈ s := Finset.mem_image_of_mem g (Finset.mem_univ i)
      have hmem' : g i ∈ Set.range f := by
        rw [Finset.range_orderEmbOfFin]
        exact hmem
      exact hmem'
    choose τfun hτfun using hrange
    have hτ_inj : Function.Injective τfun := by
      intro i j hij
      apply hg
      rw [← hτfun i, ← hτfun j, hij]
    let τ : Equiv.Perm (Fin m) := Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτ_inj)
    refine ⟨⟨f, τ⟩, ?_⟩
    funext i
    exact hτfun i
  have hsum_eq :
      ∑ p : (Fin m ↪o Fin N) × Equiv.Perm (Fin m),
        (∏ i : Fin m, M₂ (Φ p i) i) * (M₁.submatrix id (Φ p)).det =
      ∑ g ∈ Finset.univ.filter (fun g : Fin m → Fin N => Function.Injective g),
        (∏ i : Fin m, M₂ (g i) i) * (M₁.submatrix id g).det := by
    refine Finset.sum_nbij Φ (fun p _ => hΦ_mem p) (fun p₁ _ p₂ _ h => hΦ_inj h) ?_ (fun _ _ => rfl)
    intro g hg
    rcases hΦ_surj g hg with ⟨p, rfl⟩
    exact ⟨p, Finset.mem_univ p, rfl⟩
  rw [← hsum_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  rw [Matrix.det_apply (M₂.submatrix f id)]
  simp only [Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  have hsub : M₁.submatrix id (Φ (f, τ)) = (M₁.submatrix id f).submatrix id τ := by
    ext a i; rfl
  rw [hsub, Matrix.det_permute']
  simp only [Φ, Matrix.submatrix_apply, id_eq]
  ring

/-! ### Step 4: Sign of `Fin.revPerm` and evaluating the two Vandermonde determinants -/

private lemma sign_revPerm (m : ℕ) :
    (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℚ) =
      ∏ i : Fin m, (-1 : ℚ) ^ i.val := by
  induction m with
  | zero =>
    have h1 : (Fin.revPerm : Equiv.Perm (Fin 0)) = 1 := Subsingleton.elim _ _
    simp [h1]
  | succ m ih =>
    let emb : Equiv.Perm (Fin (m + 1)) :=
      { toFun := fun i =>
          if h : i.val < m then (Fin.revPerm ⟨i.val, h⟩).castSucc else Fin.last m
        invFun := fun i =>
          if h : i.val < m then (Fin.revPerm ⟨i.val, h⟩).castSucc else Fin.last m
        left_inv := by
          intro i
          by_cases h : i.val < m
          · have h' : ((Fin.revPerm ⟨i.val, h⟩).castSucc : Fin (m + 1)).val < m :=
              (Fin.revPerm ⟨i.val, h⟩).isLt
            simp only [dif_pos h, dif_pos h']
            apply Fin.ext
            simp only [Fin.val_castSucc, Fin.revPerm_apply, Fin.val_rev]
            omega
          · have hlast : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
            simp [hlast]
        right_inv := by
          intro i
          by_cases h : i.val < m
          · have h' : ((Fin.revPerm ⟨i.val, h⟩).castSucc : Fin (m + 1)).val < m :=
              (Fin.revPerm ⟨i.val, h⟩).isLt
            simp only [dif_pos h, dif_pos h']
            apply Fin.ext
            simp only [Fin.val_castSucc, Fin.revPerm_apply, Fin.val_rev]
            omega
          · have hlast : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
            simp [hlast] }
    have hcomp : (Fin.revPerm : Equiv.Perm (Fin (m + 1))) = finRotate (m + 1) * emb := by
      ext i
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
      by_cases h : i.val < m
      · have hemb : emb i = (Fin.revPerm ⟨i.val, h⟩).castSucc := by simp [emb, h]
        rw [hemb, finRotate_apply, Fin.val_add, Fin.val_one']
        simp only [Fin.val_castSucc, Fin.revPerm_apply, Fin.val_rev, Nat.add_mod_mod]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · have hlast : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
        have hemb : emb i = Fin.last m := by simp [emb, h]
        rw [hemb, finRotate_apply, hlast]
        simp
    have hemb_sign : (Equiv.Perm.sign emb : ℚ) = (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℚ) := by
      let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ).submatrix id emb
      have hM1 : M.det = (Equiv.Perm.sign emb : ℚ) := by
        simp [M, Matrix.det_permute']
      have hM2 : M.submatrix finSumFinEquiv finSumFinEquiv =
          Matrix.fromBlocks ((1 : Matrix (Fin m) (Fin m) ℚ).submatrix id Fin.revPerm) 0 0 1 := by
        ext r c
        rcases r with i | a <;> rcases c with j | b
        · simp only [M, Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₁,
            finSumFinEquiv_apply_left, emb, Equiv.coe_fn_mk, Fin.val_castAdd, j.isLt, ↓reduceDIte,
            Matrix.one_apply, Fin.revPerm_apply]
          have hinj : (Fin.castAdd 1 i = j.rev.castSucc) ↔ (i = j.rev) := by
            simp [Fin.ext_iff]
          simp only [hinj]
        · have hb : (finSumFinEquiv (Sum.inr b) : Fin (m + 1)).val = m := by
            simp [Fin.eq_zero b]
          have hnot : ¬ (finSumFinEquiv (Sum.inr b) : Fin (m + 1)).val < m := by omega
          simp only [M, Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
            finSumFinEquiv_apply_left, emb, Equiv.coe_fn_mk, dif_neg hnot, Matrix.one_apply]
          have hne : Fin.castAdd 1 i ≠ Fin.last m := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hne]
        · simp only [M, Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, emb, Equiv.coe_fn_mk,
            Fin.val_castAdd, j.isLt, ↓reduceDIte, Matrix.one_apply, Fin.revPerm_apply]
          have hne : Fin.natAdd m a ≠ j.rev.castSucc := by
            intro h; have := congrArg Fin.val h
            have hjlt := j.rev.isLt
            simp [Fin.eq_zero a] at this; omega
          simp [hne]
        · simp only [M, Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₂,
            emb, Equiv.coe_fn_mk, Matrix.one_apply, Fin.eq_zero a, Fin.eq_zero b,
            finSumFinEquiv_apply_right]
          have heq : Fin.natAdd m (0 : Fin 1) = Fin.last m := by ext; simp
          simp [heq]
      have hM3 : M.det = (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℚ) := by
        rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv M, hM2,
          Matrix.det_fromBlocks_zero₂₁, Matrix.det_permute', Matrix.det_one, mul_one,
          Matrix.det_one, mul_one]
      rw [← hM1, hM3]
    rw [hcomp, map_mul, sign_finRotate]
    push_cast
    rw [hemb_sign, ih, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

private lemma prod_sub_coeff_eq (c : ℕ → ℚ) (d : ℕ) :
    (∏ t ∈ Finset.range d, (Polynomial.C (c t) - Polynomial.X)).coeff d = (-1 : ℚ) ^ d ∧
      ∀ j, d < j → (∏ t ∈ Finset.range d, (Polynomial.C (c t) - Polynomial.X)).coeff j = 0 := by
  induction d with
  | zero =>
    refine ⟨by simp, fun j hj => ?_⟩
    simp [Polynomial.coeff_one, Nat.ne_of_gt hj]
  | succ d ih =>
    rw [Finset.prod_range_succ]
    set P := ∏ t ∈ Finset.range d, (Polynomial.C (c t) - Polynomial.X)
    have hcoeff : ∀ j, (P * (Polynomial.C (c d) - Polynomial.X)).coeff j =
        c d * P.coeff j - (if j = 0 then 0 else P.coeff (j - 1)) := by
      intro j
      rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
      cases j with
      | zero => simp [mul_comm]
      | succ j => rw [Polynomial.coeff_mul_X]; simp [mul_comm]
    refine ⟨?_, ?_⟩
    · rw [hcoeff (d + 1), ih.2 (d + 1) (Nat.lt_succ_self d)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, ih.1]
      rw [pow_succ]; ring
    · intro j hj
      rw [hcoeff j, ih.2 j (by omega)]
      have hne : j ≠ 0 := by omega
      rw [if_neg hne, ih.2 (j - 1) (by omega)]
      ring

private lemma det_M1_submatrix {n k m : ℕ} (f : Fin m ↪o Fin (n + m)) :
    let M₁ : Matrix (Fin m) (Fin (n + m)) ℚ :=
      Matrix.of fun a r => ((r.val + 1 : ℕ) : ℚ) ^ (n + k + a.val)
    (M₁.submatrix id f).det =
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((((f j).val + 1 : ℕ) : ℚ) - (((f i).val + 1 : ℕ) : ℚ))) *
        (∏ i : Fin m, (((f i).val + 1 : ℕ) : ℚ) ^ (n + k)) := by
  intro M₁
  let x : Fin m → ℚ := fun i => (((f i).val + 1 : ℕ) : ℚ)
  have hmat :
      M₁.submatrix id f =
        (Matrix.vandermonde x)ᵀ * Matrix.diagonal (fun i => (x i) ^ (n + k)) := by
    ext a i
    simp only [M₁, x, Matrix.submatrix_apply, Matrix.of_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, id_eq, pow_add]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, Matrix.det_vandermonde, Matrix.det_diagonal]

private lemma orderEmb_add_le {m N : ℕ} (f : Fin m ↪o Fin N) (i j : Fin m) (hij : i ≤ j) :
    (f i).val + (j.val - i.val) ≤ (f j).val := by
  have hstep : ∀ d : ℕ, (hd : i.val + d < m) → (f i).val + d ≤ (f ⟨i.val + d, hd⟩).val := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ihd =>
      intro hd
      have hlt : (f ⟨i.val + d, by omega⟩).val < (f ⟨i.val + (d + 1), hd⟩).val :=
        f.strictMono (by simp [Fin.lt_def])
      have := ihd (by omega)
      omega
  have h1 := hstep (j.val - i.val) (by have := j.isLt; omega)
  have heq : (⟨i.val + (j.val - i.val), by have := j.isLt; omega⟩ : Fin m) = j :=
    Fin.ext (by dsimp; omega)
  rwa [heq] at h1

private lemma orderEmb_val_le {n m : ℕ} (f : Fin m ↪o Fin (n + m)) (i : Fin m) :
    (f i).val ≤ n + i.val := by
  have hlast : i ≤ ⟨m - 1, by have := i.isLt; omega⟩ := by
    simp only [Fin.le_def]; have := i.isLt; omega
  have h1 := orderEmb_add_le f i ⟨m - 1, by have := i.isLt; omega⟩ hlast
  have hlt := (f ⟨m - 1, by have := i.isLt; omega⟩).isLt
  dsimp at h1
  have := i.isLt
  omega

private lemma det_M2_submatrix {n m : ℕ} (f : Fin m ↪o Fin (n + m)) :
    let M₂ : Matrix (Fin (n + m)) (Fin m) ℚ :=
      Matrix.of fun r b =>
        if r.val ≤ n + b.val then
          (-1 : ℚ) ^ (n + b.val - r.val) /
            ((r.val.factorial : ℚ) * ((n + b.val - r.val).factorial : ℚ))
        else 0
    (M₂.submatrix f id).det =
      ((-1 : ℚ) ^ (∑ i : Fin m, (n + i.val - (f i).val))) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((((f j).val + 1 : ℕ) : ℚ) - (((f i).val + 1 : ℕ) : ℚ))) /
        (∏ i : Fin m, (((f i).val.factorial : ℚ) * ((n + m - 1 - (f i).val).factorial : ℚ))) := by
  intro M₂
  let x : Fin m → ℚ := fun i => (((f i).val + 1 : ℕ) : ℚ)
  let h : Fin m → ℕ := fun i => n + i.val - (f i).val
  have hf_le : ∀ i : Fin m, (f i).val ≤ n + i.val := orderEmb_val_le f
  let q : Fin m → Polynomial ℚ := fun b =>
    ∏ t ∈ Finset.range (m - 1 - b.val), (Polynomial.C (((n + m - t : ℕ) : ℚ)) - Polynomial.X)
  let P : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i b => (q b).eval (x i)
  let rowScale : Fin m → ℚ := fun i =>
    (-1 : ℚ) ^ (h i) * (-1 : ℚ) ^ i.val /
      (((f i).val.factorial : ℚ) * ((n + m - 1 - (f i).val).factorial : ℚ))
  let colScale : Fin m → ℚ := fun b => (-1 : ℚ) ^ b.val
  have hM2_fac : M₂.submatrix f id = Matrix.diagonal rowScale * P * Matrix.diagonal colScale := by
    ext i b
    simp only [M₂, Matrix.submatrix_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, id_eq, P, rowScale, colScale]
    set D : ℕ := n + m - 1 - (f i).val
    have hq_eval :
        (q b).eval (x i) = ∏ t ∈ Finset.range (m - 1 - b.val), ((D : ℚ) - (t : ℚ)) := by
      simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, x]
      apply Finset.prod_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      have hfi_lt : (f i).val < n + m := (f i).isLt
      have ht_le : t ≤ n + m := by omega
      have hDq : (D : ℚ) = (n : ℚ) + m - 1 - ((f i).val : ℚ) := by
        have hnat : D + ((f i).val + 1) = n + m := by omega
        have hq : (D : ℚ) + ((f i).val : ℚ) + 1 = (n : ℚ) + m := by exact_mod_cast hnat
        linarith
      rw [Nat.cast_sub ht_le, hDq]
      push_cast
      ring
    rw [hq_eval]
    by_cases hle : (f i).val ≤ n + b.val
    · rw [if_pos hle]
      have hD_eq : D = (n + b.val - (f i).val) + (m - 1 - b.val) := by
        have := (f i).isLt; have := b.isLt; omega
      have hdesc :
          (∏ t ∈ Finset.range (m - 1 - b.val), ((D : ℚ) - (t : ℚ))) *
            ((n + b.val - (f i).val).factorial : ℚ) = (D.factorial : ℚ) := by
        have hnat : ∀ (a d : ℕ),
            (∏ t ∈ Finset.range d, (((a + d : ℕ) : ℚ) - (t : ℚ))) * (a.factorial : ℚ) =
              ((a + d).factorial : ℚ) := by
          intro a d
          induction d with
          | zero => simp
          | succ d ihd =>
            rw [Finset.prod_range_succ']
            have hshift :
                ∏ t ∈ Finset.range d, (((a + (d + 1) : ℕ) : ℚ) - ((t + 1 : ℕ) : ℚ)) =
                ∏ t ∈ Finset.range d, (((a + d : ℕ) : ℚ) - (t : ℚ)) := by
              apply Finset.prod_congr rfl
              intro t _
              push_cast; ring
            rw [hshift]
            simp only [Nat.cast_zero, sub_zero]
            have hfac : ((a + (d + 1)).factorial : ℚ) =
                ((a + (d + 1) : ℕ) : ℚ) * ((a + d).factorial : ℚ) := by
              rw [← add_assoc, Nat.factorial_succ]
              push_cast; ring
            rw [hfac, ← ihd]
            ring
        rw [hD_eq]
        exact hnat (n + b.val - (f i).val) (m - 1 - b.val)
      have hsign : (-1 : ℚ) ^ (n + b.val - (f i).val) =
          (-1 : ℚ) ^ (h i) * (-1 : ℚ) ^ i.val * (-1 : ℚ) ^ b.val := by
        have hfi := hf_le i
        have hsum : (n + b.val - (f i).val) + 2 * i.val = h i + i.val + b.val := by
          dsimp [h]; omega
        have hev : Even (2 * i.val) := ⟨i.val, by ring⟩
        have h1 : (-1 : ℚ) ^ ((n + b.val - (f i).val) + 2 * i.val) =
            (-1 : ℚ) ^ (n + b.val - (f i).val) := by
          rw [pow_add, hev.neg_one_pow, mul_one]
        rw [← h1, hsum, pow_add, pow_add]
      have hne1 : ((f i).val.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : (D.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne3 : ((n + b.val - (f i).val).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hsign]
      field_simp
      nlinarith [hdesc]
    · rw [if_neg hle]
      have hD_lt : D < m - 1 - b.val := by
        have := (f i).isLt; have := b.isLt; omega
      have hprod0 : ∏ t ∈ Finset.range (m - 1 - b.val), ((D : ℚ) - (t : ℚ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hD_lt) (sub_self _)
      rw [hprod0]
      ring
  let U : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun j b => (q b).coeff j.val
  have hP_eq : P = Matrix.vandermonde x * U := by
    ext i b
    simp only [P, U, Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply]
    have hdeg : ∀ j, m ≤ j → (q b).coeff j = 0 := by
      intro j hj
      exact (prod_sub_coeff_eq (fun t => ((n + m - t : ℕ) : ℚ)) (m - 1 - b.val)).2 j (by omega)
    rw [Polynomial.eval_eq_sum_range' (n := m)]
    · rw [Fin.sum_univ_eq_sum_range (fun j => (x i) ^ j * (q b).coeff j)]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · rw [Polynomial.natDegree_lt_iff_degree_lt]
      · refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
        have hbd : (q b).natDegree ≤ m - 1 - b.val := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro j hj
          exact (prod_sub_coeff_eq (fun t => ((n + m - t : ℕ) : ℚ)) (m - 1 - b.val)).2 j hj
        have : m - 1 - b.val < m := by have := b.isLt; omega
        exact WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hbd this)
      · intro hq0
        have h1 : (q b).coeff (m - 1 - b.val) = (-1 : ℚ) ^ (m - 1 - b.val) :=
          (prod_sub_coeff_eq (fun t => ((n + m - t : ℕ) : ℚ)) (m - 1 - b.val)).1
        rw [hq0, Polynomial.coeff_zero] at h1
        have hne : (-1 : ℚ) ^ (m - 1 - b.val) ≠ 0 := pow_ne_zero _ (by norm_num)
        exact hne h1.symm
  have hU_det : U.det = 1 := by
    let U' : Matrix (Fin m) (Fin m) ℚ := U.submatrix id Fin.revPerm
    have htri : U'.IsUpperTriangular := by
      intro j b hlt
      simp only [U', U, q, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.revPerm_apply,
        Fin.val_rev]
      have hgt : m - 1 - (m - (b.val + 1)) < j.val := by
        have hlt' : b.val < j.val := hlt
        have := b.isLt; omega
      exact (prod_sub_coeff_eq (fun t => ((n + m - t : ℕ) : ℚ)) (m - 1 - (m - (b.val + 1)))).2 j.val hgt
    have hU'_det : U'.det = ∏ j : Fin m, (-1 : ℚ) ^ j.val := by
      rw [Matrix.det_of_isUpperTriangular htri]
      apply Finset.prod_congr rfl
      intro j _
      simp only [U', U, q, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.revPerm_apply,
        Fin.val_rev]
      have heq : m - 1 - (m - (j.val + 1)) = j.val := by have := j.isLt; omega
      rw [heq]
      exact (prod_sub_coeff_eq (fun t => ((n + m - t : ℕ) : ℚ)) j.val).1
    have hperm : U'.det = (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℚ) * U.det :=
      Matrix.det_permute' Fin.revPerm U
    rw [hperm, sign_revPerm] at hU'_det
    have hne : (∏ j : Fin m, (-1 : ℚ) ^ j.val) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (by norm_num)
    exact mul_left_cancel₀ hne (hU'_det.trans (mul_one _).symm)
  rw [hM2_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    hP_eq, Matrix.det_mul, Matrix.det_vandermonde, hU_det, mul_one]
  have hrow_prod :
      ∏ i : Fin m, rowScale i =
        ((-1 : ℚ) ^ (∑ i : Fin m, h i)) * (∏ i : Fin m, (-1 : ℚ) ^ i.val) /
          (∏ i : Fin m, (((f i).val.factorial : ℚ) * ((n + m - 1 - (f i).val).factorial : ℚ))) := by
    simp only [rowScale, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsq : (∏ i : Fin m, (-1 : ℚ) ^ i.val) * (∏ b : Fin m, colScale b) = 1 := by
    simp only [colScale, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [hrow_prod]
  calc
    (-1 : ℚ) ^ (∑ i : Fin m, h i) * (∏ i : Fin m, (-1 : ℚ) ^ i.val) /
        (∏ i : Fin m, ((f i).val.factorial : ℚ) * ((n + m - 1 - (f i).val).factorial : ℚ)) *
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i)) * (∏ b : Fin m, colScale b)
      = (-1 : ℚ) ^ (∑ i : Fin m, h i) *
          ((∏ i : Fin m, (-1 : ℚ) ^ i.val) * (∏ b : Fin m, colScale b)) *
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i)) /
          (∏ i : Fin m, ((f i).val.factorial : ℚ) * ((n + m - 1 - (f i).val).factorial : ℚ)) := by
        ring
    _ = (-1 : ℚ) ^ (∑ i : Fin m, h i) *
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i)) /
          (∏ i : Fin m, ((f i).val.factorial : ℚ) * ((n + m - 1 - (f i).val).factorial : ℚ)) := by
        rw [hsq, mul_one]

/-! ### Step 5: Bijection between `Chain n m` and `Fin m ↪o Fin (n + m)` and final assembly -/

private def chainEquivOrderEmb (n m : ℕ) : Chain n m ≃ (Fin m ↪o Fin (n + m)) where
  toFun a :=
    OrderEmbedding.ofStrictMono
      (fun i => ⟨n + i.val - height a i, by
        have hlt : height a i < n + 1 := (a.val i).isLt
        omega⟩)
      (by
        intro i j hij
        simp only [Fin.lt_def]
        have hanti : height a j ≤ height a i := a.property (le_of_lt hij)
        have hlt : height a i < n + 1 := (a.val i).isLt
        omega)
  invFun f :=
    ⟨fun i => ⟨n + i.val - (f i).val, by
      have hf_ge : i.val ≤ (f i).val := by
        have h0 : (⟨0, by have := i.isLt; omega⟩ : Fin m) ≤ i := by simp [Fin.le_def]
        have h1 := orderEmb_add_le f ⟨0, by have := i.isLt; omega⟩ i h0
        dsimp at h1; omega
      omega⟩,
    by
      intro i j hij
      simp only [Fin.le_def]
      have hstep := orderEmb_add_le f i j hij
      omega⟩
  left_inv a := by
    ext i
    simp only [OrderEmbedding.coe_ofStrictMono, height]
    have hlt : (a.val i).val < n + 1 := (a.val i).isLt
    omega
  right_inv f := by
    ext i
    simp only [OrderEmbedding.coe_ofStrictMono, height]
    have hf_le := orderEmb_val_le f i
    omega

private theorem main_proof (n k m : ℕ) : original n k m = prediction n k m := by
  rw [step1_jacobi]
  let M₁ : Matrix (Fin m) (Fin (n + m)) ℚ :=
    Matrix.of fun a r => ((r.val + 1 : ℕ) : ℚ) ^ (n + k + a.val)
  let M₂ : Matrix (Fin (n + m)) (Fin m) ℚ :=
    Matrix.of fun r b =>
      if r.val ≤ n + b.val then
        (-1 : ℚ) ^ (n + b.val - r.val) /
          ((r.val.factorial : ℚ) * ((n + b.val - r.val).factorial : ℚ))
      else 0
  have hprod_mat :
      (Matrix.of fun (a b : Fin m) =>
        ((n + k + a.val + 1).stirlingSecond (n + b.val + 1) : ℚ)) = M₁ * M₂ := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_apply, M₁, M₂]
    rw [stirlingSecond_explicit]
    rw [Fin.sum_univ_eq_sum_range (fun r =>
      ((r + 1 : ℕ) : ℚ) ^ (n + k + a.val) *
        if r ≤ n + b.val then
          (-1 : ℚ) ^ (n + b.val - r) / ((r.factorial : ℚ) * ((n + b.val - r).factorial : ℚ))
        else 0)]
    rw [← Finset.sum_subset (Finset.range_mono (show n + b.val + 1 ≤ n + m by have := b.isLt; omega))]
    · apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      rw [if_pos (by omega)]
      ring
    · intro r hr hnot
      rw [Finset.mem_range] at hr hnot
      rw [if_neg (by omega), mul_zero]
  rw [hprod_mat, cauchy_binet]
  unfold prediction
  rw [Finset.sum_div]
  rw [← Equiv.sum_comp (chainEquivOrderEmb n m)]
  apply Finset.sum_congr rfl
  intro a _
  let f := chainEquivOrderEmb n m a
  rw [det_M1_submatrix f, det_M2_submatrix f]
  have hf_val : ∀ i : Fin m, (f i).val = n + i.val - height a i := fun _ => rfl
  have hf_node : ∀ i : Fin m, (f i).val + 1 = node a i := by
    intro i
    simp only [hf_val, node, height]
    have hlt : (a.val i).val < n + 1 := (a.val i).isLt
    omega
  have hf_height : ∀ i : Fin m, n + i.val - (f i).val = height a i := by
    intro i
    simp only [hf_val, height]
    have hlt : (a.val i).val < n + 1 := (a.val i).isLt
    omega
  have hf_compl : ∀ i : Fin m, n + m - 1 - (f i).val = height a i + m - (i.val + 1) := by
    intro i
    simp only [hf_val, height]
    have hlt : (a.val i).val < n + 1 := (a.val i).isLt
    have hi : i.val < m := i.isLt
    omega
  have hspread :
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((((f j).val + 1 : ℕ) : ℚ) - (((f i).val + 1 : ℕ) : ℚ))) *
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((((f j).val + 1 : ℕ) : ℚ) - (((f i).val + 1 : ℕ) : ℚ))) =
      spread a := by
    unfold spread
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [hf_node i, hf_node j, sq]
    have hni : (node a i : ℚ) = (n : ℚ) + i.val + 1 - (height a i : ℚ) := by
      unfold node
      have hle : height a i ≤ n + i.val + 1 := by
        have := (a.val i).isLt; unfold height; omega
      rw [Nat.cast_sub hle]; push_cast; ring
    have hnj : (node a j : ℚ) = (n : ℚ) + j.val + 1 - (height a j : ℚ) := by
      unfold node
      have hle : height a j ≤ n + j.val + 1 := by
        have := (a.val j).isLt; unfold height; omega
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [hni, hnj]
    ring
  have hpiece :
      (∏ i : Fin m, piece k a i) / (∏ i : Fin m, ((n + i.val).factorial : ℚ)) =
      (∏ i : Fin m, (((f i).val + 1 : ℕ) : ℚ) ^ (n + k)) /
        (∏ i : Fin m, (((f i).val.factorial : ℚ) * ((n + m - 1 - (f i).val).factorial : ℚ))) := by
    rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    unfold piece
    rw [hf_node i, hf_compl i]
    have hle : height a i ≤ n + i.val := by
      have := (a.val i).isLt; unfold height; omega
    have hdesc_nat : ∀ (a b : ℕ), b ≤ a → a.descFactorial b * (a - b).factorial = a.factorial := by
      intro a b
      induction b with
      | zero => intro _; simp
      | succ b ihb =>
        intro hba
        rw [Nat.descFactorial_succ]
        have hsub : a - b = (a - (b + 1)) + 1 := by omega
        have hfac : (a - b).factorial = (a - b) * (a - (b + 1)).factorial := by
          conv_lhs => rw [hsub, Nat.factorial_succ]
          rw [← hsub]
        calc
          (a - b) * a.descFactorial b * (a - (b + 1)).factorial
            = a.descFactorial b * ((a - b) * (a - (b + 1)).factorial) := by ring
          _ = a.descFactorial b * (a - b).factorial := by rw [hfac]
          _ = a.factorial := ihb (by omega)
    have hdesc : ((n + i.val).descFactorial (height a i) : ℚ) * ((f i).val.factorial : ℚ) =
        ((n + i.val).factorial : ℚ) := by
      rw [hf_val i]
      exact_mod_cast hdesc_nat (n + i.val) (height a i) hle
    have hne1 : ((n + i.val).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((f i).val.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : ((height a i + m - (i.val + 1)).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    calc
      ((n + i.val).descFactorial (height a i) : ℚ) * (node a i : ℚ) ^ (n + k) *
          ((f i).val.factorial : ℚ)
        = (node a i : ℚ) ^ (n + k) *
            (((n + i.val).descFactorial (height a i) : ℚ) * ((f i).val.factorial : ℚ)) := by
          ring
      _ = (node a i : ℚ) ^ (n + k) * ((n + i.val).factorial : ℚ) := by rw [hdesc]
  unfold summand
  simp_rw [hf_height]
  calc
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((((f j).val + 1 : ℕ) : ℚ) - (((f i).val + 1 : ℕ) : ℚ))) *
        (∏ i : Fin m, (((f i).val + 1 : ℕ) : ℚ) ^ (n + k)) *
      ((-1 : ℚ) ^ (∑ i : Fin m, height a i) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((((f j).val + 1 : ℕ) : ℚ) - (((f i).val + 1 : ℕ) : ℚ))) /
        (∏ i : Fin m, (((f i).val.factorial : ℚ) * ((n + m - 1 - (f i).val).factorial : ℚ))))
      = (-1 : ℚ) ^ (∑ i : Fin m, height a i) *
          ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((((f j).val + 1 : ℕ) : ℚ) - (((f i).val + 1 : ℕ) : ℚ))) *
           (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((((f j).val + 1 : ℕ) : ℚ) - (((f i).val + 1 : ℕ) : ℚ)))) *
          ((∏ i : Fin m, (((f i).val + 1 : ℕ) : ℚ) ^ (n + k)) /
           (∏ i : Fin m, (((f i).val.factorial : ℚ) * ((n + m - 1 - (f i).val).factorial : ℚ)))) := by
        ring
    _ = (-1 : ℚ) ^ (∑ i : Fin m, height a i) * spread a *
          ((∏ i : Fin m, piece k a i) / (∏ i : Fin m, ((n + i.val).factorial : ℚ))) := by
        rw [hspread, ← hpiece]
    _ = (-1 : ℚ) ^ (∑ i : Fin m, height a i) * spread a * (∏ i : Fin m, piece k a i) /
          (∏ i : Fin m, ((n + i.val).factorial : ℚ)) := by
        ring

end A396563Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a396563.main :=
  A396563Proof.main_proof
