import OMAStatements.S_mo_335769
import Mathlib

open OMA.S_mo_335769

namespace OMA.P_mo_335769

/-- Symmetric alternating edge weights on the 4-cycle $0 - 1 - 2 - 3 - 0$ inside $K_4$. -/
private def w : Fin 4 → Fin 4 → ℝ
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 2 => -1
  | 2, 1 => -1
  | 2, 3 => 1
  | 3, 2 => 1
  | 3, 0 => -1
  | 0, 3 => -1
  | _, _ => 0

private lemma w_self (b : Fin 4) : w b b = 0 := by
  fin_cases b <;> rfl

private lemma w_symm (a b : Fin 4) : w a b = w b a := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma w_row_sum (b : Fin 4) : ∑ y : Fin 4, w b y = 0 := by
  fin_cases b <;> simp [Fin.sum_univ_four, w]

/-- The dart vector on $K_4$ induced by `w`. -/
private def v (e : (⊤ : SimpleGraph (Fin 4)).Dart) : ℝ := w e.fst e.snd

/-- Equivalence between darts of $K_4$ and ordered pairs of distinct vertices in `Fin 4`. -/
private def dartEquiv :
    (⊤ : SimpleGraph (Fin 4)).Dart ≃ {p : Fin 4 × Fin 4 // p.1 ≠ p.2} where
  toFun e := ⟨(e.fst, e.snd), e.adj⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv e := by cases e; rfl
  right_inv p := by cases p; rfl

private lemma v_ne_zero : v ≠ 0 := by
  intro hv
  have h01 : v ⟨(0, 1), by decide⟩ = 0 := congrFun hv ⟨(0, 1), by decide⟩
  simp [v, w] at h01

private lemma mulVec_v_eq_zero :
    (nonBacktrackingMatrix (⊤ : SimpleGraph (Fin 4)) -
      (-1 : ℝ) • (1 : Matrix (⊤ : SimpleGraph (Fin 4)).Dart
        (⊤ : SimpleGraph (Fin 4)).Dart ℝ)).mulVec v = 0 := by
  ext e
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Pi.zero_apply, neg_mul, one_mul, sub_neg_eq_add, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum :
      ∑ e' : (⊤ : SimpleGraph (Fin 4)).Dart,
        nonBacktrackingMatrix (⊤ : SimpleGraph (Fin 4)) e e' * v e' =
      ∑ p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2},
        (if e.snd = p.1.1 ∧ e.fst ≠ p.1.2 then (1 : ℝ) else 0) * w p.1.1 p.1.2 := by
    refine Fintype.sum_equiv dartEquiv _ _ (fun e' => ?_)
    rfl
  rw [hsum]
  have hsum2 :
      ∑ p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2},
        (if e.snd = p.1.1 ∧ e.fst ≠ p.1.2 then (1 : ℝ) else 0) * w p.1.1 p.1.2 =
      ∑ p : Fin 4 × Fin 4,
        if p.1 ≠ p.2 then (if e.snd = p.1 ∧ e.fst ≠ p.2 then (1 : ℝ) else 0) * w p.1 p.2 else 0 := by
    rw [← Finset.sum_filter]
    symm
    exact Finset.sum_subtype (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)
      (by simp) (fun p => (if e.snd = p.1 ∧ e.fst ≠ p.2 then (1 : ℝ) else 0) * w p.1 p.2)
  rw [hsum2, Fintype.sum_prod_type]
  have hsum3 :
      ∑ x : Fin 4, ∑ y : Fin 4,
        (if x ≠ y then (if e.snd = x ∧ e.fst ≠ y then (1 : ℝ) else 0) * w x y else 0) =
      ∑ y : Fin 4, if e.fst ≠ y then w e.snd y else 0 := by
    have hinner : ∀ x : Fin 4,
        (∑ y : Fin 4, if x ≠ y then (if e.snd = x ∧ e.fst ≠ y then (1 : ℝ) else 0) * w x y else 0) =
        if e.snd = x then ∑ y : Fin 4, if e.fst ≠ y then w e.snd y else 0 else 0 := by
      intro x
      by_cases hx : e.snd = x
      · subst hx
        rw [if_pos rfl]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hxy : e.snd = y
        · subst hxy
          simp [w_self]
        · by_cases hay : e.fst = y
          · simp [hxy, hay]
          · simp [hxy, hay]
      · rw [if_neg hx]
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [hx]
    simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  dsimp only
  rw [hsum3]
  have hv_eq : v e = ∑ y : Fin 4, if e.fst = y then w e.snd y else 0 := by
    simp only [v, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, w_symm]
  rw [hv_eq, ← Finset.sum_add_distrib]
  have hcomb :
      ∑ y : Fin 4, ((if e.fst ≠ y then w e.snd y else 0) + (if e.fst = y then w e.snd y else 0)) =
      ∑ y : Fin 4, w e.snd y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : e.fst = y <;> simp [h]
  rw [hcomb]
  exact w_row_sum e.snd

private lemma degree_top_fin4 (i : Fin 4) : (⊤ : SimpleGraph (Fin 4)).degree i = 3 := by
  fin_cases i <;> decide

private lemma target_matrix_apply (i j : Fin 4) :
    ((-1 : ℝ) ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
      (-1 : ℝ) • (⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ +
      (degreeMatrix (⊤ : SimpleGraph (Fin 4)) - 1)) i j =
    if i = j then 3 else 1 := by
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj, degreeMatrix, Matrix.diagonal_apply,
    degree_top_fin4, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    norm_num
  · simp [hij]

private lemma det_ne_zero :
    ((-1 : ℝ) ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
      (-1 : ℝ) • (⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ +
      (degreeMatrix (⊤ : SimpleGraph (Fin 4)) - 1)).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx_ne, hx_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hrow : ∀ i : Fin 4,
      ∑ j : Fin 4, (if i = j then (3 : ℝ) else 1) * x j = 0 := by
    intro i
    have hi := congrFun hx_mul i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, target_matrix_apply] at hi
    exact hi
  have h0 := hrow 0
  have h1 := hrow 1
  have h2 := hrow 2
  have h3 := hrow 3
  simp only [Fin.sum_univ_four, Fin.isValue, ↓reduceIte, Fin.reduceEq] at h0 h1 h2 h3
  apply hx_ne
  ext i
  fin_cases i
  · exact show x 0 = 0 by linarith
  · exact show x 1 = 0 by linarith
  · exact show x 2 = 0 by linarith
  · exact show x 3 = 0 by linarith

end OMA.P_mo_335769

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335769.main) := by
  intro h
  have hdet := h (Fin 4) (⊤ : SimpleGraph (Fin 4)) (-1) (by norm_num)
    (Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨OMA.P_mo_335769.v, OMA.P_mo_335769.v_ne_zero, OMA.P_mo_335769.mulVec_v_eq_zero⟩)
  exact OMA.P_mo_335769.det_ne_zero hdet
