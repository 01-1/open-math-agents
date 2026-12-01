import OMAStatements.S_mo_455276

namespace OMA.S_mo_455276.Aux

open Matrix

/-- Walk counts are entries of powers of the adjacency matrix. -/
lemma card_walk_eq {R : Type*} [Semiring R] {d : ℕ} (G : SimpleGraph (Fin d))
    [DecidableRel G.Adj] (k : ℕ) (v u : Fin d) :
    ((Fintype.card {p : G.Walk v u // p.length = k} : ℕ) : R) =
      (G.adjMatrix R ^ k) v u := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  congr 1

lemma weightedWalk_eq {R : Type*} [Semiring R] {d : ℕ} (G : SimpleGraph (Fin d))
    [DecidableRel G.Adj] (w : Fin d → R) (k : ℕ) (v : Fin d) :
    weightedWalk G w k v = (G.adjMatrix R ^ k *ᵥ w) v := by
  simp only [weightedWalk, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [card_walk_eq]

lemma weightedWalk_nat_cast {K : Type*} [Field K] {d : ℕ} (G : SimpleGraph (Fin d))
    [DecidableRel G.Adj] (c : Fin d → ℕ) (k : ℕ) (v : Fin d) :
    ((weightedWalk G c k v : ℕ) : K) =
      (G.adjMatrix K ^ k *ᵥ fun u => (c u : K)) v := by
  simp only [weightedWalk, mulVec, dotProduct, Nat.cast_sum, Nat.cast_mul, Nat.cast_id]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [card_walk_eq (R := K)]

lemma companion_castSucc {K : Type*} [Field K] {n : ℕ} (p : Polynomial K)
    (i : Fin (n + 1)) (k : Fin n) :
    companion (n := n) p i k.castSucc = if i = k.succ then 1 else 0 := by
  simp [companion]

lemma companion_last {K : Type*} [Field K] {n : ℕ} (p : Polynomial K)
    (i : Fin (n + 1)) :
    companion (n := n) p i (Fin.last n) = -p.coeff i := by
  simp [companion]

lemma mul_companion_castSucc {K : Type*} [Field K] {n : ℕ} (p : Polynomial K)
    (W : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (v : Fin (n + 1)) (k : Fin n) :
    (W * companion (n := n) p) v k.castSucc = W v k.succ := by
  simp only [mul_apply, companion_castSucc, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma mul_companion_last {K : Type*} [Field K] {n : ℕ} (p : Polynomial K)
    (W : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (v : Fin (n + 1)) :
    (W * companion (n := n) p) v (Fin.last n) = -∑ i : Fin (n + 1), p.coeff i * W v i := by
  simp only [mul_apply, companion_last, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Cayley–Hamilton in the form used for the last column. -/
lemma pow_succ_eq {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    A ^ (n + 1) = -∑ i : Fin (n + 1), A.charpoly.coeff i • A ^ (i : ℕ) := by
  have h := Matrix.aeval_self_charpoly A
  have hdeg : A.charpoly.natDegree = n + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim]; simp
  rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ] at h
  have hlead : A.charpoly.coeff (n + 1) = 1 := by
    have := (Matrix.charpoly_monic A).leadingCoeff
    rwa [Polynomial.leadingCoeff, hdeg] at this
  rw [hlead, one_smul] at h
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => A.charpoly.coeff i • A ^ i)]
  exact eq_neg_of_add_eq_zero_right h

/-- A Krylov matrix intertwines `A` and the companion matrix of its charpoly. -/
lemma krylov_intertwines {K : Type*} [Field K] {n : ℕ}
    (A W : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (y : Fin (n + 1) → K)
    (hW : ∀ v j, W v j = (A ^ (j : ℕ) *ᵥ y) v) :
    A * W = W * companion (n := n) A.charpoly := by
  ext v j
  have hAW : ∀ j : Fin (n + 1), (A * W) v j = (A ^ ((j : ℕ) + 1) *ᵥ y) v := by
    intro j
    rw [pow_succ', ← mulVec_mulVec]
    simp only [mul_apply, mulVec, dotProduct, hW]
  induction j using Fin.lastCases with
  | last =>
    rw [hAW, mul_companion_last]
    simp only [Fin.val_last, pow_succ_eq, neg_mulVec, Pi.neg_apply, hW]
    congr 1
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  | cast k =>
    rw [hAW, mul_companion_castSucc, hW]
    simp

/-- From `A * U = U * C`, the columns of `U` are the Krylov vectors of its first column. -/
lemma cols_krylov {K : Type*} [Field K] {n : ℕ}
    (A U : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (h : A * U = U * companion (n := n) A.charpoly) :
    ∀ v j, U v j = (A ^ (j : ℕ) *ᵥ U.col 0) v := by
  suffices H : ∀ m (hm : m < n + 1) v, U v ⟨m, hm⟩ = (A ^ m *ᵥ U.col 0) v by
    intro v j; exact H j.val j.isLt v
  intro m
  induction m with
  | zero => intro hm v; simp [Matrix.col_apply]
  | succ m ih =>
    intro hm v
    have hk : m < n := by omega
    have e := congrFun (congrFun h v) (⟨m, hk⟩ : Fin n).castSucc
    rw [mul_companion_castSucc] at e
    have e2 : (⟨m, hk⟩ : Fin n).succ = ⟨m + 1, hm⟩ := rfl
    rw [e2] at e
    rw [← e, pow_succ', ← mulVec_mulVec]
    simp only [mul_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show ((⟨m, hk⟩ : Fin n).castSucc) = ⟨m, by omega⟩ from rfl, ih (by omega) u]
    rfl

lemma signedFamilies_eq_det {K : Type*} [Field K] {d m : ℕ}
    (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (w : Fin d → K)
    (U : Matrix (Fin d) (Fin d) K) (hU : ∀ v j, U v j = weightedWalk G w j.val v)
    (rows cols : Fin m → Fin d) :
    signedFamilies G w rows cols = (U.submatrix rows cols).det := by
  rw [Matrix.det_apply, signedFamilies]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [submatrix_apply, hU]

/-- A nonzero polynomial does not vanish on all natural points (char 0). -/
lemma exists_nat_eval_ne_zero {K : Type*} [Field K] [CharZero K] {σ : Type*} [Finite σ]
    (P : MvPolynomial σ K) (hP : P ≠ 0) :
    ∃ c : σ → ℕ, MvPolynomial.eval (fun i => (c i : K)) P ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  apply hP
  let N := P.totalDegree + 1
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P
    (fun _ => (Finset.range N).image (Nat.cast : ℕ → K)) ?_ ?_
  · intro i
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree P i)
  · intro x hx
    have : ∀ i, ∃ c : ℕ, (c : K) = x i := by
      intro i
      obtain ⟨c, -, hc⟩ := Finset.mem_image.mp (hx i)
      exact ⟨c, hc⟩
    choose c hc using this
    have hx' : x = fun i => (c i : K) := funext fun i => (hc i).symm
    rw [hx']
    exact hcon c

end OMA.S_mo_455276.Aux

open Matrix OMA.S_mo_455276 OMA.S_mo_455276.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_455276.main := by
  intro K _ _ n G _ U A C hdet hA w
  have hAU : A * U = U * C := by
    rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
  have hcols : ∀ v j, U v j = (A ^ (j : ℕ) *ᵥ w) v := cols_krylov A U hAU
  have hU : U = walkMatrix G w 0 := by
    ext v j
    simp only [walkMatrix, of_apply, add_zero, weightedWalk_eq]
    exact hcols v j
  have hUw : ∀ v j, U v j = weightedWalk G w j.val v := by
    intro v j; rw [hU]; simp [walkMatrix]
  refine ⟨hU, ?_, ?_, ?_⟩
  · ext v j
    simp only [walkMatrix, of_apply, weightedWalk_eq]
    rw [pow_succ', ← mulVec_mulVec]
    simp only [mul_apply, mulVec, dotProduct, hcols]
    rfl
  · intro j v
    rw [signedFamilies_eq_det G w U hUw, signedFamilies_eq_det G w U hUw]
    rw [Matrix.inv_def, Matrix.smul_apply, adjugate_fin_succ_eq_det_submatrix,
      Ring.inverse_eq_inv', smul_eq_mul]
    have hid : U.submatrix (id : Fin (n + 1) → Fin (n + 1)) id = U := by
      ext; simp
    rw [hid]
    field_simp
  · classical
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) K) :=
      Matrix.of fun v j => ∑ u, MvPolynomial.C ((A ^ (j : ℕ)) v u) * MvPolynomial.X u
    have hev : ∀ x : Fin (n + 1) → K, MvPolynomial.eval x M.det =
        (Matrix.of fun v (j : Fin (n + 1)) => (A ^ (j : ℕ) *ᵥ x) v).det := by
      intro x
      rw [RingHom.map_det]
      congr 1
      ext v j
      simp [M, mulVec, dotProduct]
    have hP : M.det ≠ 0 := by
      intro h0
      apply hdet
      have := hev w
      rw [h0, map_zero] at this
      have hUe : U = Matrix.of fun v (j : Fin (n + 1)) => (A ^ (j : ℕ) *ᵥ w) v := by
        ext v j; exact hcols v j
      rw [hUe]; exact this.symm
    obtain ⟨c, hc⟩ := exists_nat_eval_ne_zero _ hP
    refine ⟨c, ?_⟩
    intro V
    have hV : ∀ v j, V v j = (A ^ (j : ℕ) *ᵥ fun u => (c u : K)) v := by
      intro v j
      simp only [V, map_apply, walkMatrix, of_apply, add_zero]
      exact weightedWalk_nat_cast G c j v
    have hVe : V = Matrix.of fun v (j : Fin (n + 1)) =>
        (A ^ (j : ℕ) *ᵥ fun u => (c u : K)) v := by
      ext v j; exact hV v j
    have hVdet : V.det ≠ 0 := by
      rw [hVe, ← hev]; exact hc
    refine ⟨hVdet, ?_⟩
    have hAV : A * V = V * C := krylov_intertwines A V _ hV
    calc A = A * V * V⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hVdet),
            Matrix.mul_one]
      _ = V * C * V⁻¹ := by rw [hAV]
