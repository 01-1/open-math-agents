import OMAStatements.S_mo_251576
import Mathlib

/-!
Proof outline. Adjoining the unit vector of all ones to the frame gives an orthogonal matrix;
both centered sums have constant column sums, so conjugating by it splits off a one-by-one
block (0 or m-1) and leaves the compression, which factors the characteristic polynomials.
For the limit, the characteristic function of the normalized compression is the m-th power
of the average over permutations of exp(i⟨Y,ξ⟩/√m). Counting permutations with one or two
prescribed values gives mean zero and identity covariance for Y (the kernel G(i,j) of ξ in
the frame has zero row and column sums, and its squared entries sum to ‖ξ‖²). A third-order
Taylor bound then gives m(φ_m - 1) → -‖ξ‖²/2, hence φ_m^m → exp(-‖ξ‖²/2), and Lévy's
continuity theorem yields weak convergence to the standard Gaussian. The coefficients of the
characteristic polynomial are signed sums of principal minors, hence continuous, and the
continuous mapping theorem transfers the limit.
-/

namespace MO251576
open OMA.S_mo_251576 Finset Matrix Polynomial

lemma s_sq (d : ℕ) : ((Real.sqrt ((d:ℝ)+1))⁻¹)^2 = ((d:ℝ)+1)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by positivity)]

@[simp] lemma frame_none (d : ℕ) (a : Fin d) :
    frame d none a = -(Real.sqrt ((d:ℝ)+1))⁻¹ := rfl
@[simp] lemma frame_some (d : ℕ) (j a : Fin d) :
    frame d (some j) a = (if j = a then 1 else 0) - (1 - (Real.sqrt ((d:ℝ)+1))⁻¹) / d := rfl

lemma frame_sum {d : ℕ} (hd : 0 < d) (a : Fin d) : ∑ i, frame d i a = 0 := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  simp only [Fintype.sum_option, frame_none, frame_some, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma frame_orth {d : ℕ} (hd : 0 < d) : (frame d).transpose * frame d = 1 := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have hs := s_sq d
  ext a b
  simp only [mul_apply, transpose_apply, Fintype.sum_option, frame_none, frame_some]
  set s := (Real.sqrt ((d:ℝ)+1))⁻¹
  have e : ∀ j : Fin d, ((if j = a then (1:ℝ) else 0) - (1 - s) / d) * ((if j = b then 1 else 0) - (1 - s) / d)
      = (if j = a then (if j = b then 1 else 0) else 0) - (1-s)/d * (if j = a then 1 else 0)
        - (1-s)/d * (if j = b then 1 else 0) + ((1-s)/d)^2 := by
    intro j; split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, one_apply]
  have hs2 : s * s = ((d:ℝ)+1)⁻¹ := by rw [← hs]; ring
  have key : s * s - 2 * ((1 - s) / d) + d * ((1 - s) / d) ^ 2 = 0 := by
    field_simp
    have : s * s * ((d:ℝ) + 1) = 1 := by rw [hs2]; field_simp
    linear_combination this
  by_cases hab : a = b
  · subst hab; simp only [if_true]
    linear_combination key
  · simp only [hab, if_false]
    linear_combination key


noncomputable def Qm (d : ℕ) : Matrix (I d) (I d) ℝ := fun i c => c.elim (Real.sqrt ((d:ℝ)+1))⁻¹ (frame d i)

lemma Qm_orth {d : ℕ} (hd : 0 < d) : (Qm d).transpose * Qm d = 1 := by
  have hs := s_sq d
  have hF := frame_orth hd
  ext c c'
  rcases c with _ | a <;> rcases c' with _ | b
  · simp only [mul_apply, transpose_apply, Qm, Option.elim, Finset.sum_const, Finset.card_univ,
      Fintype.card_option, Fintype.card_fin, nsmul_eq_mul, one_apply_eq]
    push_cast; rw [← sq, hs]; field_simp
  · simp only [mul_apply, transpose_apply, Qm, Option.elim, ← Finset.mul_sum, frame_sum hd,
      mul_zero]; simp [one_apply]
  · simp only [mul_apply, transpose_apply, Qm, Option.elim, ← Finset.sum_mul, frame_sum hd,
      zero_mul]; simp [one_apply]
  · have := congrFun (congrFun hF a) b
    simp only [mul_apply, transpose_apply] at this
    simp only [mul_apply, transpose_apply, Qm, Option.elim, this, one_apply, Option.some.injEq]

lemma conj_apply {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℝ) (M : Matrix ι ι ℝ)
    (B : Matrix ι κ ℝ) (c c' : κ) :
    (A.transpose * M * B) c c' = ∑ i, ∑ j, A i c * M i j * B j c' := by
  simp only [mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma charpoly_block {d : ℕ} (hd : 0 < d) (M : Matrix (I d) (I d) ℝ) (l : ℝ)
    (hcol : ∀ j, ∑ i, M i j = l) :
    M.charpoly = (X - C l) * ((frame d).transpose * M * frame d).charpoly := by
  have hO := Qm_orth hd
  have hO' : Qm d * (Qm d).transpose = 1 := mul_eq_one_comm.mp hO
  let U : (Matrix (I d) (I d) ℝ)ˣ := ⟨Qm d, (Qm d).transpose, hO', hO⟩
  have hinv : (↑U : Matrix (I d) (I d) ℝ)⁻¹ = (Qm d).transpose := Matrix.inv_eq_left_inv hO
  set N := (Qm d).transpose * M * Qm d
  have hN : M.charpoly = N.charpoly := by
    rw [← Matrix.charpoly_units_conj' U M, hinv]
  have hs := s_sq d
  have e00 : N none none = l := by
    simp only [N, conj_apply, Qm, Option.elim]
    have : ∀ i, ∑ j, (Real.sqrt ((d:ℝ)+1))⁻¹ * M i j * (Real.sqrt ((d:ℝ)+1))⁻¹ =
        (Real.sqrt ((d:ℝ)+1))⁻¹ * (∑ j, M i j) * (Real.sqrt ((d:ℝ)+1))⁻¹ := by
      intro i; rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp only [this, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [show (∑ i, ∑ j, M i j) = ∑ j, ∑ i, M i j from Finset.sum_comm]
    simp only [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      nsmul_eq_mul]
    have : (Real.sqrt ((d:ℝ)+1))⁻¹ * (Real.sqrt ((d:ℝ)+1))⁻¹ * ((d:ℝ)+1) = 1 := by
      rw [← sq, hs]; field_simp
    push_cast
    linear_combination l * this
  have e0b : ∀ b, N none (some b) = 0 := by
    intro b
    simp only [N, conj_apply, Qm, Option.elim]
    rw [Finset.sum_comm]
    have : ∀ x, ∑ y, (Real.sqrt ((d:ℝ)+1))⁻¹ * M y x * frame d x b =
        (Real.sqrt ((d:ℝ)+1))⁻¹ * l * frame d x b := by
      intro x; rw [← Finset.sum_mul, ← Finset.mul_sum, hcol]
    simp only [this, ← Finset.mul_sum, frame_sum hd, mul_zero]
  have eab : ∀ a b, N (some a) (some b) = ((frame d).transpose * M * frame d) a b := by
    intro a b; simp [N, mul_apply, Qm]
  rw [hN, ← Matrix.charpoly_reindex (Equiv.optionEquivSumPUnit.{0} (Fin d)) N]
  have hb : Matrix.reindex (Equiv.optionEquivSumPUnit.{0} (Fin d)) (Equiv.optionEquivSumPUnit.{0} (Fin d)) N =
      Matrix.fromBlocks ((frame d).transpose * M * frame d) (Matrix.of fun a _ => N (some a) none) 0
        (Matrix.of fun _ _ => l) := by
    ext i j
    rcases i with a | u <;> rcases j with b | u'
    · simp [eab] <;> rfl
    · simp <;> rfl
    · simp [e0b] <;> rfl
    · simp [e00] <;> rfl
  rw [hb]
  refine (Matrix.charpoly_fromBlocks_zero₂₁ _ _ _).trans ?_
  rw [mul_comm]
  congr 1
  unfold Matrix.charpoly
  rw [Matrix.det_unique, charmatrix_apply_eq, of_apply]


lemma permMat_col {d : ℕ} (π : Perm d) (j : I d) : ∑ i, permMat π i j = 1 := by
  simp only [permMat]
  have : ∀ i, (if π i = j then (1:ℝ) else 0) = if i = π.symm j then 1 else 0 := by
    intro i; simp [Equiv.apply_eq_iff_eq_symm_apply]
  simp [this]

lemma permMat_row {d : ℕ} (π : Perm d) (i : I d) : ∑ j, permMat π i j = 1 := by
  simp [permMat]

lemma mean_col (d : ℕ) (j : I d) : ∑ i, meanMat d i j = 1 := by
  simp [meanMat, Finset.sum_const, Finset.card_univ, Fintype.card_option]
  field_simp

lemma mean_row (d : ℕ) (i : I d) : ∑ j, meanMat d i j = 1 := by
  simp [meanMat, Finset.sum_const, Finset.card_univ, Fintype.card_option]
  field_simp

lemma conj_perm {d : ℕ} (π : Perm d) :
    (frame d).transpose * permMat π * frame d = Matrix.of (fun a b => entry π a b) := by
  ext a b
  rw [conj_apply]
  simp only [permMat, entry, of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

lemma conj_mean {d : ℕ} (hd : 0 < d) : (frame d).transpose * meanMat d * frame d = 0 := by
  ext a b
  rw [conj_apply]
  simp only [meanMat, Matrix.zero_apply]
  have : ∀ i, ∑ j, frame d i a * ((d:ℝ)+1)⁻¹ * frame d j b = frame d i a * ((d:ℝ)+1)⁻¹ * 0 := by
    intro i; rw [← Finset.mul_sum, frame_sum hd]
  simp [this]

lemma conj_comp {d m : ℕ} (hd : 0 < d) (p : Fin m → Perm d) (c : ℝ) :
    (frame d).transpose * ((∑ j, permMat (p j)) - c • meanMat d) * frame d = compressed p := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, conj_mean hd, smul_zero,
    sub_zero, Matrix.mul_sum, Matrix.sum_mul]
  ext a b
  simp only [conj_perm, Matrix.sum_apply, of_apply, compressed]

lemma sumP_col {d m : ℕ} (p : Fin m → Perm d) (j : I d) :
    ∑ i, (∑ t, permMat (p t)) i j = m := by
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm]; simp only [permMat_col]; simp

lemma part1 {d : ℕ} (hd : 0 < d) (m : ℕ) (p : Fin m → Perm d) :
    ((∑ j, permMat (p j)) - (m:ℝ) • meanMat d).charpoly = X * (compressed p).charpoly ∧
    ((∑ j, permMat (p j)) - meanMat d).charpoly = (X - C ((m:ℝ)-1)) * (compressed p).charpoly ∧
    (∀ i, ∑ j, ((∑ t, permMat (p t)) - meanMat d) i j = (m:ℝ)-1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [charpoly_block hd _ 0, conj_comp hd, map_zero, sub_zero]
    intro j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Finset.sum_sub_distrib, sumP_col, smul_eq_mul]
    rw [← Finset.mul_sum, mean_col]; ring
  · have := charpoly_block hd ((∑ j, permMat (p j)) - meanMat d) ((m:ℝ)-1) (by
      intro j; simp only [Matrix.sub_apply, Finset.sum_sub_distrib, sumP_col, mean_col])
    rw [this]
    have h1 := conj_comp hd p 1
    rw [one_smul] at h1
    rw [h1]
  · intro i
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.sum_apply, mean_row]
    rw [Finset.sum_comm]; simp only [permMat_row]; simp

end MO251576

namespace PermMom
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma B_const (i j : α) :
    (∑ π : Equiv.Perm α, if π i = j then (1:ℝ) else 0) =
      ∑ π : Equiv.Perm α, if π i = i then (1:ℝ) else 0 := by
  refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i j)) _ _ (fun π => ?_)
  change (if π i = j then (1:ℝ) else 0) = if Equiv.swap i j (π i) = i then 1 else 0
  simp only [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

lemma perm1 (i : α) (h : α → ℝ) :
    (Fintype.card α : ℝ) * ∑ π : Equiv.Perm α, h (π i) =
      (Fintype.card (Equiv.Perm α) : ℝ) * ∑ j, h j := by
  set B := ∑ π : Equiv.Perm α, if π i = i then (1:ℝ) else 0
  have e1 : ∑ π : Equiv.Perm α, h (π i) = B * ∑ j, h j := by
    have : ∀ π : Equiv.Perm α, h (π i) = ∑ j, (if π i = j then (1:ℝ) else 0) * h j := by
      intro π; simp
    simp only [this]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, B_const, Finset.mul_sum]
    rfl
  have e2 : (Fintype.card α : ℝ) * B = Fintype.card (Equiv.Perm α) := by
    have : ∑ j : α, ∑ π : Equiv.Perm α, (if π i = j then (1:ℝ) else 0) =
        Fintype.card (Equiv.Perm α) := by
      rw [Finset.sum_comm]; simp
    simp only [B_const] at this
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact this
  rw [e1, ← mul_assoc, e2]


lemma A_const (i i' : α) (hii : i ≠ i') (j j' : α) (hjj : j ≠ j') :
    (∑ π : Equiv.Perm α, (if π i = j then (1:ℝ) else 0) * (if π i' = j' then (1:ℝ) else 0)) =
      ∑ π : Equiv.Perm α, (if π i = i then (1:ℝ) else 0) * (if π i' = i' then (1:ℝ) else 0) := by
  set x := Equiv.swap i j i'
  have hx : x ≠ j := by
    intro h
    have : Equiv.swap i j i' = Equiv.swap i j i := by rw [Equiv.swap_apply_left]; exact h
    exact hii (Equiv.injective _ this).symm
  set σ : Equiv.Perm α := Equiv.swap x j' * Equiv.swap i j
  have hσi : σ i = j := by
    simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hx) hjj
  have hσi' : σ i' = j' := by
    simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply]
    exact Equiv.swap_apply_left _ _
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun π => ?_)
  change _ = (if σ (π i) = j then (1:ℝ) else 0) * (if σ (π i') = j' then (1:ℝ) else 0)
  rw [← hσi, ← hσi']
  simp only [EmbeddingLike.apply_eq_iff_eq]

lemma perm2 (i i' : α) (hii : i ≠ i') (h : α → α → ℝ) :
    ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) * ∑ π : Equiv.Perm α, h (π i) (π i') =
      (Fintype.card (Equiv.Perm α) : ℝ) * ∑ j, ∑ j', (if j = j' then 0 else h j j') := by
  set A0 := ∑ π : Equiv.Perm α, (if π i = i then (1:ℝ) else 0) * (if π i' = i' then (1:ℝ) else 0)
  have gen : ∀ g : α → α → ℝ, ∑ π : Equiv.Perm α, g (π i) (π i') =
      A0 * ∑ j, ∑ j', (if j = j' then 0 else g j j') := by
    intro g
    have : ∀ π : Equiv.Perm α, g (π i) (π i') = ∑ j, ∑ j',
        ((if π i = j then (1:ℝ) else 0) * (if π i' = j' then (1:ℝ) else 0)) * g j j' := by
      intro π; simp
    simp only [this]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [← Finset.sum_mul]
    by_cases hjj : j = j'
    · subst hjj
      simp only [if_true, mul_zero]
      have : ∀ π : Equiv.Perm α, (if π i = j then (1:ℝ) else 0) * (if π i' = j then 1 else 0) = 0 := by
        intro π
        by_cases h1 : π i = j
        · have : π i' ≠ j := fun h2 => hii (π.injective (h1.trans h2.symm))
          simp [this]
        · simp [h1]
      simp [this]
    · rw [A_const i i' hii j j' hjj, if_neg hjj]
  have hN := gen (fun _ _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hN
  have hS : ∑ j : α, ∑ j' : α, (if j = j' then (0:ℝ) else 1) =
      (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) := by
    have : ∀ j : α, ∑ j' : α, (if j = j' then (0:ℝ) else 1) = (Fintype.card α : ℝ) - 1 := by
      intro j
      have : ∀ j' : α, (if j = j' then (0:ℝ) else 1) = 1 - if j = j' then 1 else 0 := by
        intro j'; split_ifs <;> ring
      simp [this, Finset.sum_sub_distrib]
    simp [this]; ring
  rw [hS] at hN
  rw [gen h, hN]; ring


lemma mom1 (G : α → α → ℝ) (hrow : ∀ i, ∑ j, G i j = 0) (hk : 0 < Fintype.card α) :
    ∑ π : Equiv.Perm α, ∑ i, G i (π i) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := perm1 i (G i)
  rw [hrow, mul_zero] at this
  have hk' : (Fintype.card α : ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp this).resolve_left hk'

lemma mom2 (G : α → α → ℝ) (hrow : ∀ i, ∑ j, G i j = 0) (hcol : ∀ j, ∑ i, G i j = 0)
    (hk : 2 ≤ Fintype.card α) :
    ((Fintype.card α : ℝ) - 1) * ∑ π : Equiv.Perm α, (∑ i, G i (π i))^2 =
      (Fintype.card (Equiv.Perm α) : ℝ) * ∑ i, ∑ j, (G i j)^2 := by
  have hk0 : ((Fintype.card α : ℕ) : ℝ) ≠ 0 := by
    have : (0:ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
    exact this.ne'
  set k : ℝ := ((Fintype.card α : ℕ) : ℝ)
  set N : ℝ := ((Fintype.card (Equiv.Perm α) : ℕ) : ℝ)
  have hV : ∀ i i', k * (k - 1) * ∑ π : Equiv.Perm α, G i (π i) * G i' (π i') =
      if i = i' then (k - 1) * N * ∑ j, (G i j)^2 else -N * ∑ j, G i j * G i' j := by
    intro i i'
    by_cases hii : i = i'
    · subst hii
      rw [if_pos rfl]
      have := perm1 i (fun j => (G i j)^2)
      simp only [sq] at this ⊢
      rw [show k * (k - 1) * ∑ π : Equiv.Perm α, G i (π i) * G i (π i) =
        (k - 1) * (k * ∑ π : Equiv.Perm α, G i (π i) * G i (π i)) by ring, this]
      ring
    · rw [if_neg hii, perm2 i i' hii (fun j j' => G i j * G i' j')]
      have : ∀ j, ∑ j', (if j = j' then 0 else G i j * G i' j') = - (G i j * G i' j) := by
        intro j
        have : ∀ j', (if j = j' then 0 else G i j * G i' j') =
            G i j * G i' j' - if j = j' then G i j * G i' j' else 0 := by
          intro j'; split_ifs <;> ring
        simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring
      simp only [this, Finset.sum_neg_distrib]; ring
  have hsq : ∀ π : Equiv.Perm α, (∑ i, G i (π i))^2 = ∑ i, ∑ i', G i (π i) * G i' (π i') := by
    intro π; rw [sq, Finset.sum_mul_sum]
  have hmain : k * (k - 1) * ∑ π : Equiv.Perm α, (∑ i, G i (π i))^2 =
      ∑ i, ∑ i', (if i = i' then (k - 1) * N * ∑ j, (G i j)^2 else -N * ∑ j, G i j * G i' j) := by
    have : k * (k - 1) * ∑ π : Equiv.Perm α, (∑ i, G i (π i))^2 =
        ∑ i, ∑ i', k * (k - 1) * ∑ π : Equiv.Perm α, G i (π i) * G i' (π i') := by
      simp only [hsq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [this]; simp only [hV]
  have hcross : ∑ i, ∑ i', (if i = i' then (0:ℝ) else ∑ j, G i j * G i' j) =
      - ∑ i, ∑ j, (G i j)^2 := by
    have : ∀ i i', (if i = i' then (0:ℝ) else ∑ j, G i j * G i' j) =
        ∑ j, G i j * G i' j - if i = i' then ∑ j, (G i j)^2 else 0 := by
      intro i i'; split_ifs with h
      · subst h; simp [sq]
      · ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h0 : ∑ i, ∑ i', ∑ j, G i j * G i' j = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_mul, hcol, zero_mul]
    rw [h0]; ring
  have hsplit : ∀ i i', (if i = i' then (k - 1) * N * ∑ j, (G i j)^2 else -N * ∑ j, G i j * G i' j)
      = (if i = i' then (k - 1) * N * ∑ j, (G i j)^2 else 0) +
        (-N) * (if i = i' then (0:ℝ) else ∑ j, G i j * G i' j) := by
    intro i i'; split_ifs <;> ring
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at hmain
  rw [hcross] at hmain
  have : k * ((k - 1) * ∑ π : Equiv.Perm α, (∑ i, G i (π i))^2) =
      k * (N * ∑ i, ∑ j, (G i j)^2) := by
    linear_combination hmain
  exact mul_left_cancel₀ hk0 this

end PermMom

namespace CLTAux
open Filter Topology

lemma pow_sub_pow_norm (a b : ℂ) (M : ℝ) (hM : 1 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ∀ m : ℕ, ‖a^m - b^m‖ ≤ m * M^m * ‖a - b‖ := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have e : a^(m+1) - b^(m+1) = a * (a^m - b^m) + (a - b) * b^m := by ring
    rw [e]
    have hbm : ‖b^m‖ ≤ M^m := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb m
    have hMm : M^m ≤ M^(m+1) := pow_le_pow_right₀ hM (Nat.le_succ m)
    have hM0 : 0 ≤ M := by linarith
    calc ‖a * (a^m - b^m) + (a - b) * b^m‖
        ≤ ‖a‖ * ‖a^m - b^m‖ + ‖a - b‖ * ‖b^m‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ M * (m * M^m * ‖a - b‖) + ‖a - b‖ * M^(m+1) := by
          gcongr
          · exact hbm.trans hMm
      _ = ((m:ℝ)+1) * M^(m+1) * ‖a - b‖ := by ring
      _ = ((m+1 : ℕ):ℝ) * M^(m+1) * ‖a - b‖ := by push_cast; ring

lemma pow_tendsto (φ : ℕ → ℂ) (z : ℂ)
    (h : Tendsto (fun m : ℕ => (m:ℂ) * (φ m - 1)) atTop (𝓝 z)) :
    Tendsto (fun m : ℕ => φ m ^ m) atTop (𝓝 (Complex.exp z)) := by
  set w := fun m : ℕ => (m:ℂ) * (φ m - 1)
  set B := ‖z‖ + 1
  have hev : ∀ᶠ m : ℕ in atTop, ‖w m - z‖ ≤ 1 ∧ 1 ≤ m := by
    have h1 : ∀ᶠ m : ℕ in atTop, dist (w m) z < 1 := (Metric.tendsto_nhds.mp h) 1 one_pos
    filter_upwards [h1, eventually_ge_atTop 1] with m hm hm1
    exact ⟨(by rw [← dist_eq_norm]; exact hm.le), hm1⟩
  have hbound : ∀ᶠ m : ℕ in atTop,
      dist (φ m ^ m) ((1 + z / m) ^ m) ≤ Real.exp B * ‖w m - z‖ := by
    filter_upwards [hev] with m ⟨hwz, hm1⟩
    have hm0 : (m:ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hmr : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hφ : φ m = 1 + w m / m := by simp only [w]; field_simp; ring
    have hw : ‖w m‖ ≤ B := by
      have := norm_le_norm_add_norm_sub' (w m) z
      simp only [B]; linarith [norm_sub_rev (w m) z]
    set M := 1 + B / m
    have hM : 1 ≤ M := by simp only [M]; have : 0 ≤ B / m := by positivity
                          linarith
    have hnorm : ∀ u : ℂ, ‖u‖ ≤ B → ‖1 + u / m‖ ≤ M := by
      intro u hu
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_div, Complex.norm_natCast]
      simp only [M]; gcongr
    have hzB : ‖z‖ ≤ B := by simp only [B]; linarith
    rw [dist_eq_norm, hφ]
    have key := pow_sub_pow_norm (1 + w m / m) (1 + z / m) M hM (hnorm _ hw) (hnorm _ hzB) m
    have hdiff : ‖(1 + w m / m) - (1 + z / m)‖ = ‖w m - z‖ / m := by
      rw [show (1 + w m / m) - (1 + z / m) = (w m - z) / m by ring, norm_div, Complex.norm_natCast]
    rw [hdiff] at key
    have hMm : M ^ m ≤ Real.exp B := by
      have : M ≤ Real.exp (B / m) := by
        simp only [M]; have := Real.add_one_le_exp (B / m); linarith
      calc M ^ m ≤ (Real.exp (B / m)) ^ m := pow_le_pow_left₀ (by linarith) this m
        _ = Real.exp B := by rw [← Real.exp_nat_mul]; congr 1; field_simp
    calc ‖(1 + w m / m) ^ m - (1 + z / m) ^ m‖ ≤ m * M ^ m * (‖w m - z‖ / m) := key
      _ = M ^ m * ‖w m - z‖ := by field_simp
      _ ≤ Real.exp B * ‖w m - z‖ := by gcongr
  have hlim : Tendsto (fun m : ℕ => Real.exp B * ‖w m - z‖) atTop (𝓝 0) := by
    have : Tendsto (fun m : ℕ => ‖w m - z‖) atTop (𝓝 0) := by
      rw [← tendsto_iff_norm_sub_tendsto_zero]; exact h
    simpa using this.const_mul (Real.exp B)
  refine (Complex.tendsto_one_add_div_pow_exp z).congr_dist ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [hbound] with m hm
  rwa [dist_comm]


lemma taylor3 (t : ℝ) :
    ‖Complex.exp (↑t * Complex.I) - (1 + ↑t * Complex.I - ↑(t^2) / 2)‖ ≤ |t|^3 * Real.exp |t| := by
  have := Complex.norm_exp_sub_sum_le_norm_mul_exp (↑t * Complex.I) 3
  have e : ∑ m ∈ Finset.range 3, (↑t * Complex.I) ^ m / (m.factorial : ℂ) =
      1 + ↑t * Complex.I - ↑(t^2) / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring
  rw [e] at this
  have hn : ‖(↑t * Complex.I : ℂ)‖ = |t| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hn] at this
  exact this

lemma taylor_lim {α : Type*} [Fintype α] [Nonempty α] (u : α → ℝ) (V : ℝ)
    (h1 : ∑ a, u a = 0) (h2 : ∑ a, (u a)^2 = (Fintype.card α : ℝ) * V) :
    Tendsto (fun m : ℕ => (m:ℂ) * (((Fintype.card α : ℂ))⁻¹ *
      ∑ a, Complex.exp (↑((Real.sqrt m)⁻¹ * u a) * Complex.I) - 1)) atTop (𝓝 (-(V:ℂ)/2)) := by
  have hN : (0:ℝ) < ((Fintype.card α : ℕ) : ℝ) := by exact_mod_cast Fintype.card_pos
  set N : ℝ := ((Fintype.card α : ℕ) : ℝ)
  set K : ℝ := ∑ a, |u a|^3 * Real.exp |u a|
  have hK : 0 ≤ K := Finset.sum_nonneg fun a _ => by positivity
  have hb : ∀ᶠ m : ℕ in atTop, dist ((m:ℂ) * (((Fintype.card α : ℂ))⁻¹ *
      ∑ a, Complex.exp (↑((Real.sqrt m)⁻¹ * u a) * Complex.I) - 1)) (-(V:ℂ)/2) ≤
      N⁻¹ * K * (Real.sqrt m)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    set s := (Real.sqrt m)⁻¹
    have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 := by
      simp only [s]; apply inv_le_one_of_one_le₀
      rw [Real.one_le_sqrt]; exact_mod_cast hm
    have hms : (m:ℝ) * s^2 = 1 := by
      simp only [s]; rw [inv_pow, Real.sq_sqrt hm0.le]; field_simp
    set R : α → ℂ := fun a => Complex.exp (↑(s * u a) * Complex.I) -
      (1 + ↑(s * u a) * Complex.I - ↑((s * u a)^2) / 2)
    have hsum : ∑ a, Complex.exp (↑(s * u a) * Complex.I) =
        ∑ a, R a + (N : ℂ) + ↑(s * ∑ a, u a) * Complex.I - ↑(s^2 * ∑ a, (u a)^2) / 2 := by
      simp only [R]
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      rw [show (N : ℂ) = ∑ _a : α, (1:ℂ) by simp [N]]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hexpr : (m:ℂ) * (((Fintype.card α : ℂ))⁻¹ *
        ∑ a, Complex.exp (↑(s * u a) * Complex.I) - 1) - (-(V:ℂ)/2) =
        (m:ℂ) * (N:ℂ)⁻¹ * ∑ a, R a := by
      rw [hsum, h1, h2]
      have hms' : (m:ℂ) * (s:ℂ)^2 = 1 := by exact_mod_cast hms
      change (m:ℂ) * ((N:ℂ)⁻¹ * _ - 1) - _ = _
      push_cast
      field_simp
      linear_combination (-(N:ℂ) * V) * hms'
    rw [dist_eq_norm, hexpr]
    have hR : ∀ a, ‖R a‖ ≤ s^3 * (|u a|^3 * Real.exp |u a|) := by
      intro a
      refine (taylor3 (s * u a)).trans ?_
      rw [abs_mul, abs_of_pos hs0, mul_pow]
      have : Real.exp (s * |u a|) ≤ Real.exp |u a| := by
        apply Real.exp_le_exp.mpr
        nlinarith [abs_nonneg (u a)]
      have h3 : 0 ≤ s^3 * |u a|^3 := by positivity
      calc s ^ 3 * |u a| ^ 3 * Real.exp (s * |u a|) ≤ s ^ 3 * |u a| ^ 3 * Real.exp |u a| := by
            gcongr
        _ = _ := by ring
    calc ‖(m:ℂ) * (N:ℂ)⁻¹ * ∑ a, R a‖ = m * N⁻¹ * ‖∑ a, R a‖ := by
          rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hN]
      _ ≤ m * N⁻¹ * ∑ a, s^3 * (|u a|^3 * Real.exp |u a|) := by
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hR a)
      _ = N⁻¹ * K * s * ((m:ℝ) * s^2) := by
          rw [← Finset.mul_sum]; ring
      _ = N⁻¹ * K * s := by rw [hms, mul_one]
  have hlim : Tendsto (fun m : ℕ => N⁻¹ * K * (Real.sqrt m)⁻¹) atTop (𝓝 0) := by
    have : Tendsto (fun m : ℕ => (Real.sqrt m)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using this.const_mul (N⁻¹ * K)
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hb hlim

end CLTAux

namespace MO251576
open OMA.S_mo_251576 Finset Matrix MeasureTheory ProbabilityTheory Filter Topology

noncomputable def Gk (d : ℕ) (ξ : E d) (i j : I d) : ℝ :=
  ∑ a, ∑ b, ξ (a, b) * frame d i a * frame d j b

lemma Gk_row {d : ℕ} (hd : 0 < d) (ξ : E d) (i : I d) : ∑ j, Gk d ξ i j = 0 := by
  simp only [Gk]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.mul_sum, frame_sum hd, mul_zero]

lemma Gk_col {d : ℕ} (hd : 0 < d) (ξ : E d) (j : I d) : ∑ i, Gk d ξ i j = 0 := by
  simp only [Gk]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, frame_sum hd, mul_zero, zero_mul]


lemma sumsq_trace {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    ∑ i, ∑ j, (M i j)^2 = (M * M.transpose).trace := by
  simp [Matrix.trace, mul_apply, sq]

lemma Gk_sq {d : ℕ} (hd : 0 < d) (ξ : E d) : ∑ i, ∑ j, (Gk d ξ i j)^2 = ‖ξ‖^2 := by
  set F := frame d
  set Ξ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b => ξ (a, b)
  have hM : ∀ i j, Gk d ξ i j = (F * Ξ * F.transpose) i j := by
    intro i j
    simp only [Gk, mul_apply, transpose_apply, Ξ, of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  simp only [hM]
  rw [sumsq_trace]
  have hF := frame_orth hd
  have e : F * Ξ * F.transpose * (F * Ξ * F.transpose).transpose =
      F * (Ξ * Ξ.transpose * F.transpose) := by
    rw [transpose_mul, transpose_mul, transpose_transpose]
    have : F * Ξ * F.transpose * (F * (Ξ.transpose * F.transpose)) =
        F * Ξ * (F.transpose * F) * Ξ.transpose * F.transpose := by
      simp only [Matrix.mul_assoc]
    rw [this, hF, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc, hF, Matrix.mul_one, ← sumsq_trace,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  rfl


lemma sum4 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ a, ∑ c, ∑ b, ∑ e, f a b c e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ e, ∑ b, f a b c e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ e, ∑ b, f a b c e := Finset.sum_comm
    _ = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := Finset.sum_congr rfl fun c _ => Finset.sum_comm

lemma inner_obs {d m : ℕ} (p : Fin m → Perm d) (ξ : E d) :
    inner ℝ (observed p) ξ = (Real.sqrt m)⁻¹ * (Real.sqrt d * ∑ j, ∑ i, Gk d ξ i (p j i)) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Gk, observed, WithLp.ofLp_toLp, compressed, entry, Real.inner_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [sum4]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring


noncomputable def hv (d : ℕ) (ξ : E d) (π : Perm d) : ℝ := ∑ i, Gk d ξ i (π i)

lemma charFun_law (d m : ℕ) (ξ : E d) :
    charFun ((law d m : ProbabilityMeasure (E d)) : Measure (E d)) ξ =
      (((Fintype.card (Perm d) : ℂ))⁻¹ *
        ∑ π : Perm d, Complex.exp (↑((Real.sqrt m)⁻¹ * (Real.sqrt d * hv d ξ π)) * Complex.I))^m := by
  letI : MeasurableSpace (Fin m → Perm d) := ⊤
  haveI : MeasurableSingletonClass (Fin m → Perm d) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hmeas : Measurable (observed : (Fin m → Perm d) → E d) :=
    fun _ _ => MeasurableSpace.measurableSet_top
  change charFun ((PMF.uniformOfFintype (Fin m → Perm d)).map observed).toMeasure ξ = _
  rw [← PMF.toMeasure_map _ _ hmeas, charFun_apply,
    integral_map hmeas.aemeasurable (by fun_prop), PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, inner_obs]
  have hprod : ∀ p : Fin m → Perm d,
      Complex.exp (↑((Real.sqrt m)⁻¹ * (Real.sqrt d * ∑ j, ∑ i, Gk d ξ i (p j i))) * Complex.I) =
        ∏ j, Complex.exp (↑((Real.sqrt m)⁻¹ * (Real.sqrt d * hv d ξ (p j))) * Complex.I) := by
    intro p
    rw [← Complex.exp_sum]
    congr 1
    simp only [hv, Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul]
  simp only [hprod]
  set f : Perm d → ℂ := fun π =>
    Complex.exp (↑((Real.sqrt m)⁻¹ * (Real.sqrt d * hv d ξ π)) * Complex.I)
  have e1 : (∑ π, f π)^m = ∑ p : Fin m → Perm d, ∏ j, f (p j) := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) π => f π)]
    simp [Finset.prod_const]
  rw [mul_pow, e1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.real_smul, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun,
    Fintype.card_fin]
  simp only [f]
  push_cast
  rw [inv_pow]


lemma clt {d : ℕ} (hd : 0 < d) :
    Tendsto (law d) atTop (𝓝 (⟨stdGaussian (E d), inferInstance⟩ : ProbabilityMeasure (E d))) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun ξ => ?_
  simp only [charFun_law]
  change Tendsto _ _ (𝓝 (charFun (stdGaussian (E d)) ξ))
  rw [charFun_stdGaussian]
  apply CLTAux.pow_tendsto
  have hcard : Fintype.card (I d) = d + 1 := by simp [I]
  have h1 : ∑ π : Perm d, Real.sqrt d * hv d ξ π = 0 := by
    rw [← Finset.mul_sum]
    have := PermMom.mom1 (Gk d ξ) (Gk_row hd ξ) (by rw [hcard]; omega)
    simp only [hv]; rw [this, mul_zero]
  have h2 : ∑ π : Perm d, (Real.sqrt d * hv d ξ π)^2 =
      (Fintype.card (Perm d) : ℝ) * ‖ξ‖^2 := by
    have := PermMom.mom2 (Gk d ξ) (Gk_row hd ξ) (Gk_col hd ξ) (by rw [hcard]; omega)
    rw [hcard, Gk_sq hd] at this
    push_cast at this
    simp only [add_sub_cancel_right] at this
    simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), ← Finset.mul_sum, hv]
    exact this
  have := CLTAux.taylor_lim (α := Perm d) (fun π => Real.sqrt d * hv d ξ π) (‖ξ‖^2) h1 h2
  convert this using 2
  push_cast; ring

lemma coeff_cont (d : ℕ) : Continuous (coefficients d) := by
  refine continuous_pi fun k => ?_
  have hk : k.val ≤ Fintype.card (Fin d) := by simpa using Nat.lt_succ_iff.mp k.isLt
  have e : (fun x => coefficients d x k) = fun x : E d => (-1 : ℝ)^k.val *
      ∑ s ∈ Finset.powersetCard k.val Finset.univ,
        ((Matrix.of fun i j : Fin d => x (i, j)).submatrix
          (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det := by
    funext x
    simp only [coefficients]
    have := Matrix.charpoly_coeff_eq_sum_minors (Matrix.of fun i j : Fin d => x (i, j)) k.val hk
    rw [Fintype.card_fin] at this
    exact this
  rw [e]
  refine continuous_const.mul (continuous_finset_sum _ fun s _ => ?_)
  refine Continuous.matrix_det (Continuous.matrix_submatrix ?_ _ _)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (PiLp.continuous_apply 2 _ (i, j))

end MO251576

open MO251576 in
theorem OMA.solution : type_of% @OMA.S_mo_251576.main := by
  intro d hd
  refine ⟨frame_orth hd, fun m p => part1 hd m p, ?_⟩
  have hclt := clt hd
  refine ⟨hclt, coeff_cont d, ?_⟩
  exact MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hclt (coeff_cont d)
