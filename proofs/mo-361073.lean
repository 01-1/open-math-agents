import OMAStatements.S_mo_361073

open scoped Matrix.Norms.L2Operator
open OMA.S_mo_361073

private lemma signAt_mul_self (p b : Bool) : signAt p b * signAt p b = 1 := by
  cases p <;> cases b <;> simp [signAt]

private lemma signAt_mul_ne (p a b : Bool) (h : a ≠ b) : signAt p a * signAt p b = -1 := by
  cases p <;> cases a <;> cases b <;> simp_all [signAt]

private lemma signAt_not (p b : Bool) : signAt p (!b) = -signAt p b := by
  cases p <;> cases b <;> simp [signAt]

private lemma norm_signAt (p b : Bool) : ‖signAt p b‖ = 1 := by
  cases p <;> cases b <;> simp [signAt]

private lemma star_signAt (p b : Bool) : star (signAt p b) = signAt p b := by
  cases p <;> cases b <;> simp [signAt]

private lemma signAt_proj_entry (p a b : Bool) :
    (1 / 2 : ℂ) + (signAt p a / 2) * signAt p b = if b = a then 1 else 0 := by
  cases p <;> cases a <;> cases b <;> simp [signAt] <;> norm_num

private lemma obs_mul_self (n : ℕ) (p : Bool) (i : Fin n) : obs p i * obs p i = 1 := by
  rw [obs, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext x
  exact signAt_mul_self p (x i)

private lemma obs_comm (n : ℕ) (p : Bool) (i j : Fin n) : obs p i * obs p j = obs p j * obs p i := by
  simp only [obs, Matrix.diagonal_mul_diagonal]
  congr 1
  ext x
  ring

private lemma norm_obs (n : ℕ) (p : Bool) (i : Fin n) : ‖obs (n := n) p i‖ = 1 := by
  rw [obs, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => (norm_signAt p (x i)).le
  · let x0 : Bits n := fun _ => false
    exact (norm_signAt p (x0 i)).symm.le.trans (norm_le_pi_norm (fun x : Bits n => signAt p (x i)) x0)

private noncomputable def avg {n : ℕ} (p : Bool) (i : Fin n) (M : Op n) : Op n :=
  (1 / 2 : ℂ) • (M + obs p i * M * obs p i)

private lemma norm_avg_le {n : ℕ} (p : Bool) (i : Fin n) (A : Op n) : ‖avg p i A‖ ≤ ‖A‖ := by
  rw [avg, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  calc
    (1 / 2 : ℝ) * ‖A + obs p i * A * obs p i‖
        ≤ (1 / 2 : ℝ) * (‖A‖ + ‖obs p i * A * obs p i‖) := by gcongr; exact norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * (‖A‖ + ‖obs p i‖ * ‖A‖ * ‖obs p i‖) := by
        gcongr
        calc
          ‖obs p i * A * obs p i‖ ≤ ‖obs p i * A‖ * ‖obs p i‖ := norm_mul_le _ _
          _ ≤ ‖obs p i‖ * ‖A‖ * ‖obs p i‖ := by gcongr; exact norm_mul_le _ _
    _ = ‖A‖ := by rw [norm_obs]; ring

private lemma sub_avg_norm_le {n : ℕ} (p : Bool) (i : Fin n) (M : Op n) :
    ‖M - avg p i M‖ ≤ (1 / 2 : ℝ) * ‖M * obs p i - obs p i * M‖ := by
  have h : M - avg p i M = (1 / 2 : ℂ) • ((M * obs p i - obs p i * M) * obs p i) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, obs_mul_self, Matrix.mul_one, avg]
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [h, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  calc
    (1 / 2 : ℝ) * ‖(M * obs p i - obs p i * M) * obs p i‖
        ≤ (1 / 2 : ℝ) * (‖M * obs p i - obs p i * M‖ * ‖obs p i‖) := by
          gcongr; exact norm_mul_le _ _
    _ = (1 / 2 : ℝ) * ‖M * obs p i - obs p i * M‖ := by rw [norm_obs, mul_one]

private lemma avg_comm_norm_le {n : ℕ} (p : Bool) (j i : Fin n) (M : Op n) :
    ‖avg p j M * obs p i - obs p i * avg p j M‖ ≤ ‖M * obs p i - obs p i * M‖ := by
  have h : avg p j M * obs p i - obs p i * avg p j M = avg p j (M * obs p i - obs p i * M) := by
    simp only [avg, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, ← smul_sub]
    congr 1
    have h1 : obs p j * M * obs p j * obs p i = obs p j * (M * obs p i) * obs p j := by
      simp only [Matrix.mul_assoc, obs_comm n p j i]
    have h2 : obs p i * (obs p j * M * obs p j) = obs p j * (obs p i * M) * obs p j := by
      simp only [← Matrix.mul_assoc, obs_comm n p i j]
    rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [h]
  exact norm_avg_le p j _

private lemma avg_apply {n : ℕ} (p : Bool) (i : Fin n) (M : Op n) (x y : Bits n) :
    avg p i M x y = if x i = y i then M x y else 0 := by
  simp only [avg, Matrix.smul_apply, Matrix.add_apply, obs, Matrix.diagonal_mul,
    Matrix.mul_diagonal, smul_eq_mul]
  by_cases h : x i = y i
  · rw [if_pos h, h]
    rw [show signAt p (y i) * M x y * signAt p (y i) =
      (signAt p (y i) * signAt p (y i)) * M x y by ring, signAt_mul_self, one_mul]
    ring
  · rw [if_neg h]
    rw [show signAt p (x i) * M x y * signAt p (y i) =
      (signAt p (x i) * signAt p (y i)) * M x y by ring, signAt_mul_ne p (x i) (y i) h]
    ring

private noncomputable def avgUpTo {n : ℕ} (p : Bool) : ℕ → Op n → Op n
  | 0, M => M
  | k + 1, M => if hk : k < n then avg p ⟨k, hk⟩ (avgUpTo p k M) else avgUpTo p k M

private lemma avgUpTo_comm_norm_le {n : ℕ} (p : Bool) (M : Op n)
    (hM : ∀ i, ‖M * obs p i - obs p i * M‖ ≤ 1) :
    ∀ k (i : Fin n), ‖avgUpTo p k M * obs p i - obs p i * avgUpTo p k M‖ ≤ 1 := by
  intro k
  induction k with
  | zero => exact hM
  | succ k ih =>
    intro i
    simp only [avgUpTo]
    split_ifs with hk
    · exact (avg_comm_norm_le p ⟨k, hk⟩ i _).trans (ih i)
    · exact ih i

private lemma sub_avgUpTo_norm_le {n : ℕ} (p : Bool) (M : Op n)
    (hM : ∀ i, ‖M * obs p i - obs p i * M‖ ≤ 1) :
    ∀ k, ‖M - avgUpTo p k M‖ ≤ (k : ℝ) / 2 := by
  intro k
  induction k with
  | zero => simp [avgUpTo]
  | succ k ih =>
    simp only [avgUpTo]
    split_ifs with hk
    · have hstep : ‖avgUpTo p k M - avg p ⟨k, hk⟩ (avgUpTo p k M)‖ ≤ 1 / 2 := by
        calc
          ‖avgUpTo p k M - avg p ⟨k, hk⟩ (avgUpTo p k M)‖
              ≤ (1 / 2 : ℝ) * ‖avgUpTo p k M * obs p ⟨k, hk⟩ - obs p ⟨k, hk⟩ * avgUpTo p k M‖ :=
                sub_avg_norm_le p ⟨k, hk⟩ _
          _ ≤ (1 / 2 : ℝ) * 1 := by gcongr; exact avgUpTo_comm_norm_le p M hM k ⟨k, hk⟩
          _ = 1 / 2 := by ring
      calc
        ‖M - avg p ⟨k, hk⟩ (avgUpTo p k M)‖
            = ‖(M - avgUpTo p k M) + (avgUpTo p k M - avg p ⟨k, hk⟩ (avgUpTo p k M))‖ := by
              congr 1; abel
        _ ≤ ‖M - avgUpTo p k M‖ + ‖avgUpTo p k M - avg p ⟨k, hk⟩ (avgUpTo p k M)‖ :=
            norm_add_le _ _
        _ ≤ (k : ℝ) / 2 + 1 / 2 := add_le_add ih hstep
        _ = ((k + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
    · exact ih.trans (by push_cast; linarith)

private lemma avgUpTo_apply {n : ℕ} (p : Bool) (M : Op n) :
    ∀ k (x y : Bits n), avgUpTo p k M x y = if ∀ j : Fin n, j.val < k → x j = y j then M x y else 0 := by
  intro k
  induction k with
  | zero =>
    intro x y
    simp [avgUpTo]
  | succ k ih =>
    intro x y
    by_cases hk : k < n
    · rw [avgUpTo, dif_pos hk, avg_apply, ih]
      by_cases hall : ∀ j : Fin n, j.val < k + 1 → x j = y j
      · have hk_eq : x ⟨k, hk⟩ = y ⟨k, hk⟩ := hall ⟨k, hk⟩ (Nat.lt_succ_self k)
        have hprev : ∀ j : Fin n, j.val < k → x j = y j := fun j hj =>
          hall j (Nat.lt_succ_of_lt hj)
        rw [if_pos hk_eq, if_pos hprev, if_pos hall]
      · rw [if_neg hall]
        by_cases hk_eq : x ⟨k, hk⟩ = y ⟨k, hk⟩
        · have hnotprev : ¬ ∀ j : Fin n, j.val < k → x j = y j := by
            intro hprev
            apply hall
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
            · exact hprev j hj'
            · have : j = ⟨k, hk⟩ := Fin.ext hj'
              simpa [this] using hk_eq
          rw [if_pos hk_eq, if_neg hnotprev]
        · rw [if_neg hk_eq]
    · rw [avgUpTo, dif_neg hk, ih]
      congr 1
      ext
      constructor
      · intro h j _
        exact h j (Nat.lt_of_lt_of_le j.isLt (not_lt.mp hk))
      · intro h j hj
        exact h j (Nat.lt_succ_of_lt hj)

private lemma avgUpTo_n_eq_diagonal {n : ℕ} (p : Bool) (M : Op n) :
    avgUpTo p n M = Matrix.diagonal (Matrix.diag M) := by
  ext x y
  rw [avgUpTo_apply]
  by_cases h : x = y
  · subst h
    simp
  · have hnot : ¬ ∀ j : Fin n, j.val < n → x j = y j := by
      intro hall
      apply h
      ext j
      exact hall j j.isLt
    rw [if_neg hnot, Matrix.diagonal_apply_ne _ h]

private noncomputable def projUpTo {n : ℕ} (p : Bool) (x : Bits n) : ℕ → Op n
  | 0 => 1
  | k + 1 =>
    if hk : k < n then
      projUpTo p x k * ((1 / 2 : ℂ) • (1 : Op n) + (signAt p (x ⟨k, hk⟩) / 2) • obs p ⟨k, hk⟩)
    else projUpTo p x k

private lemma projUpTo_mem {n : ℕ} (p : Bool) (x : Bits n) :
    ∀ k, projUpTo p x k ∈ Algebra.adjoin ℂ (Set.range (obs (n := n) p)) := by
  intro k
  induction k with
  | zero => exact Subalgebra.one_mem _
  | succ k ih =>
    by_cases hk : k < n
    · rw [projUpTo, dif_pos hk]
      refine Subalgebra.mul_mem _ ih ?_
      refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _) ?_
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (⟨k, hk⟩ : Fin n))) _
    · rw [projUpTo, dif_neg hk]
      exact ih

private lemma projUpTo_eq {n : ℕ} (p : Bool) (x : Bits n) :
    ∀ k, projUpTo p x k =
      Matrix.diagonal (fun y => if ∀ j : Fin n, j.val < k → y j = x j then (1 : ℂ) else 0) := by
  intro k
  induction k with
  | zero =>
    simp [projUpTo, Matrix.diagonal_one]
  | succ k ih =>
    by_cases hk : k < n
    · rw [projUpTo, dif_pos hk]
      have hfac : (1 / 2 : ℂ) • (1 : Op n) + (signAt p (x ⟨k, hk⟩) / 2) • obs p ⟨k, hk⟩ =
          Matrix.diagonal (fun y => if y ⟨k, hk⟩ = x ⟨k, hk⟩ then (1 : ℂ) else 0) := by
        ext y z
        by_cases hyz : y = z
        · subst hyz
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
            obs, Matrix.diagonal_apply_eq]
          exact signAt_proj_entry p (x ⟨k, hk⟩) (y ⟨k, hk⟩)
        · simp [obs, Matrix.one_apply_ne hyz, Matrix.diagonal_apply_ne _ hyz]
      rw [ih, hfac, Matrix.diagonal_mul_diagonal]
      congr 1
      ext y
      by_cases hall : ∀ j : Fin n, j.val < k + 1 → y j = x j
      · have hk_eq : y ⟨k, hk⟩ = x ⟨k, hk⟩ := hall ⟨k, hk⟩ (Nat.lt_succ_self k)
        have hprev : ∀ j : Fin n, j.val < k → y j = x j := fun j hj =>
          hall j (Nat.lt_succ_of_lt hj)
        rw [if_pos hprev, if_pos hk_eq, if_pos hall, mul_one]
      · rw [if_neg hall]
        by_cases hk_eq : y ⟨k, hk⟩ = x ⟨k, hk⟩
        · have hnotprev : ¬ ∀ j : Fin n, j.val < k → y j = x j := by
            intro hprev
            apply hall
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
            · exact hprev j hj'
            · have : j = ⟨k, hk⟩ := Fin.ext hj'
              simpa [this] using hk_eq
          rw [if_neg hnotprev, zero_mul]
        · rw [if_neg hk_eq, mul_zero]
    · rw [projUpTo, dif_neg hk, ih]
      congr 1
      ext y
      congr 1
      ext
      constructor
      · intro h j _
        exact h j (Nat.lt_of_lt_of_le j.isLt (not_lt.mp hk))
      · intro h j hj
        exact h j (Nat.lt_succ_of_lt hj)

private lemma diagonal_mem_adjoin {n : ℕ} (p : Bool) (d : Bits n → ℂ) :
    Matrix.diagonal d ∈ (Algebra.adjoin ℂ (Set.range (obs (n := n) p)) : Set (Op n)) := by
  let A := Algebra.adjoin ℂ (Set.range (obs (n := n) p))
  have hproj_eq : ∀ x : Bits n,
      projUpTo p x n = Matrix.diagonal (fun y => if y = x then (1 : ℂ) else 0) := by
    intro x
    rw [projUpTo_eq]
    congr 1
    ext y
    by_cases hyx : y = x
    · subst hyx; simp
    · have hnot : ¬ ∀ j : Fin n, j.val < n → y j = x j := by
        intro hall; apply hyx; ext j; exact hall j j.isLt
      rw [if_neg hnot, if_neg hyx]
  have hsum : Matrix.diagonal d = ∑ x : Bits n, d x • projUpTo p x n := by
    ext y z
    simp only [hproj_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hyz : y = z
    · subst hyz
      simp [eq_comm]
    · rw [Matrix.diagonal_apply_ne _ hyz]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hzx : z = x
      · subst hzx; simp [hyz]
      · simp [hyz]
  change Matrix.diagonal d ∈ A
  rw [hsum]
  exact Subalgebra.sum_mem A fun x _ => Subalgebra.smul_mem A (projUpTo_mem p x n) _

private def flipAt {n : ℕ} (x : Bits n) (j : Fin n) : Bits n := Function.update x j (!x j)

private lemma flipAt_eq_comm {n : ℕ} (x y : Bits n) (j : Fin n) :
    y = flipAt x j ↔ x = flipAt y j := by
  constructor <;> rintro rfl <;> ext k <;> by_cases hk : k = j <;> simp [flipAt, hk]

private lemma flipAt_ne_apply {n : ℕ} (x : Bits n) {i j : Fin n} (h : j ≠ i) :
    flipAt x j i = x i := by
  simp [flipAt, h.symm]

private lemma flipAt_same_apply {n : ℕ} (x : Bits n) (j : Fin n) :
    flipAt x j j = !x j := by
  simp [flipAt]

private noncomputable def pauliX {n : ℕ} (j : Fin n) : Op n :=
  Matrix.of (fun x y => if y = flipAt x j then (1 : ℂ) else 0)

private lemma pauliX_isHermitian {n : ℕ} (j : Fin n) : (pauliX j).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliX, Matrix.of_apply]
  by_cases h : x = flipAt y j
  · have h' : y = flipAt x j := (flipAt_eq_comm x y j).mpr h
    rw [if_pos h, if_pos h', star_one]
  · have h' : ¬ y = flipAt x j := fun hy => h ((flipAt_eq_comm x y j).mp hy)
    rw [if_neg h, if_neg h', star_zero]

private lemma pauliX_mul_self {n : ℕ} (j : Fin n) : pauliX j * pauliX j = 1 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [pauliX, Matrix.of_apply, mul_boole]
  rw [Finset.sum_eq_single (flipAt x j)]
  · have hflip : flipAt (flipAt x j) j = x := by
      ext k; by_cases hk : k = j <;> simp [flipAt, hk]
    rw [hflip]
    by_cases h : x = z
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro y _ hy
    simp [hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma norm_pauliX {n : ℕ} (j : Fin n) : ‖pauliX (n := n) j‖ = 1 := by
  have h1 : ‖(1 : Op n)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
    · let x0 : Bits n := fun _ => false
      exact (by simp : (1 : ℝ) ≤ ‖(1 : ℂ)‖).trans (norm_le_pi_norm (fun _ : Bits n => (1 : ℂ)) x0)
  have hsq : ‖pauliX (n := n) j‖ * ‖pauliX (n := n) j‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, (pauliX_isHermitian j).eq, pauliX_mul_self, h1]
  nlinarith [norm_nonneg (pauliX (n := n) j)]

private lemma pauliX_comm_obs_ne {n : ℕ} (p : Bool) {i j : Fin n} (h : j ≠ i) :
    pauliX j * obs p i = obs p i * pauliX j := by
  ext x y
  simp only [obs, Matrix.mul_diagonal, Matrix.diagonal_mul, pauliX, Matrix.of_apply]
  by_cases hy : y = flipAt x j
  · subst hy
    simp [flipAt_ne_apply x h]
  · simp [hy]

private lemma pauliX_anticomm_obs {n : ℕ} (p : Bool) (i : Fin n) :
    pauliX i * obs p i = -(obs p i * pauliX i) := by
  ext x y
  simp only [obs, Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, pauliX, Matrix.of_apply]
  by_cases hy : y = flipAt x i
  · subst hy
    simp [flipAt_same_apply, signAt_not]
  · simp [hy]

private noncomputable def M0 {n : ℕ} : Op n :=
  (1 / 2 : ℂ) • ∑ j : Fin n, pauliX j

private lemma M0_isHermitian {n : ℕ} : (M0 (n := n)).IsHermitian := by
  rw [M0, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [star_div₀, star_one, star_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun j _ => (pauliX_isHermitian j).eq

private lemma M0_comm_norm_le {n : ℕ} (p : Bool) (i : Fin n) :
    ‖M0 * obs p i - obs p i * M0‖ ≤ 1 := by
  have hcomm : M0 * obs p i - obs p i * M0 = -(obs p i * pauliX i) := by
    rw [M0, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    have hsum : ∑ j : Fin n, (pauliX j * obs p i - obs p i * pauliX j) =
        -(2 : ℂ) • (obs p i * pauliX i) := by
      rw [Finset.sum_eq_single i]
      · rw [pauliX_anticomm_obs p i]
        ext x y
        simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      · intro j _ hji
        rw [pauliX_comm_obs_ne p hji, sub_self]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    ext x y
    simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rw [hcomm, norm_neg]
  calc
    ‖obs p i * pauliX i‖ ≤ ‖obs p i‖ * ‖pauliX i‖ := norm_mul_le _ _
    _ = 1 := by rw [norm_obs, norm_pauliX, mul_one]

private noncomputable def zAll {n : ℕ} (p : Bool) : Op n :=
  Matrix.diagonal (fun x => ∏ i : Fin n, signAt p (x i))

private lemma zAll_mul_self {n : ℕ} (p : Bool) : zAll (n := n) p * zAll p = 1 := by
  rw [zAll, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext x
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => signAt_mul_self p (x i)

private lemma norm_zAll {n : ℕ} (p : Bool) : ‖zAll (n := n) p‖ = 1 := by
  rw [zAll, Matrix.l2_opNorm_diagonal]
  have hentry : ∀ x : Bits n, ‖∏ i : Fin n, signAt p (x i)‖ = 1 := fun x => by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => norm_signAt p (x i)
  refine le_antisymm ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => (hentry x).le
  · let x0 : Bits n := fun _ => false
    exact (hentry x0).symm.le.trans
      (norm_le_pi_norm (fun x : Bits n => ∏ i : Fin n, signAt p (x i)) x0)

private lemma zAll_comm_of_mem {n : ℕ} (p : Bool) {D : Op n}
    (hD : D ∈ Algebra.adjoin ℂ (Set.range (obs (n := n) p))) :
    zAll p * D = D * zAll p := by
  let S : Subalgebra ℂ (Op n) :=
    { carrier := {A | zAll p * A = A * zAll p}
      mul_mem' := fun {A B} hA hB => by
        calc
          zAll p * (A * B) = (zAll p * A) * B := by rw [Matrix.mul_assoc]
          _ = (A * zAll p) * B := by rw [hA]
          _ = A * (zAll p * B) := by rw [Matrix.mul_assoc]
          _ = A * (B * zAll p) := by rw [hB]
          _ = (A * B) * zAll p := by rw [Matrix.mul_assoc]
      one_mem' := by simp
      add_mem' := fun {A B} hA hB => by
        change zAll p * (A + B) = (A + B) * zAll p
        change zAll p * A = A * zAll p at hA
        change zAll p * B = B * zAll p at hB
        rw [Matrix.mul_add, Matrix.add_mul, hA, hB]
      zero_mem' := by simp
      algebraMap_mem' := fun c => by
        change zAll p * algebraMap ℂ (Op n) c = algebraMap ℂ (Op n) c * zAll p
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul] }
  have hle : Algebra.adjoin ℂ (Set.range (obs (n := n) p)) ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    change zAll p * obs p i = obs p i * zAll p
    rw [zAll, obs, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext x
    ring
  exact hle hD

private lemma zAll_mul_pauliX_mul_zAll {n : ℕ} (p : Bool) (j : Fin n) :
    zAll p * pauliX j * zAll p = -pauliX j := by
  ext x y
  simp only [zAll, Matrix.mul_diagonal, Matrix.diagonal_mul, pauliX, Matrix.of_apply, Matrix.neg_apply]
  by_cases hy : y = flipAt x j
  · subst hy
    rw [if_pos rfl, mul_one, ← Finset.prod_mul_distrib]
    have hprod : (∏ i : Fin n, signAt p (x i) * signAt p (flipAt x j i)) = -1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hj : signAt p (x j) * signAt p (flipAt x j j) = -1 := by
        rw [flipAt_same_apply]
        exact signAt_mul_ne p (x j) (!x j) (by simp)
      have hrest : ∏ i ∈ Finset.univ.erase j, signAt p (x i) * signAt p (flipAt x j i) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        rw [flipAt_ne_apply x (Finset.ne_of_mem_erase hi).symm]
        exact signAt_mul_self p (x i)
      rw [hj, hrest, mul_one]
    rw [hprod]
  · simp [hy]

private lemma zAll_mul_M0_mul_zAll {n : ℕ} (p : Bool) :
    zAll (n := n) p * M0 * zAll (n := n) p = -M0 := by
  rw [M0, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  simp_rw [zAll_mul_pauliX_mul_zAll, Finset.sum_neg_distrib, smul_neg]

private lemma norm_M0_ge {n : ℕ} : (n : ℝ) / 2 ≤ ‖M0 (n := n)‖ := by
  let onesFun : Bits n → ℂ := fun _ => 1
  let ones : EuclideanSpace ℂ (Bits n) := WithLp.toLp 2 onesFun
  have hmulVec : Matrix.mulVec (M0 (n := n)) onesFun = fun _ => (n : ℂ) / 2 := by
    ext x
    simp only [M0, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.sum_mulVec,
      Finset.sum_apply]
    have hpx : ∀ j : Fin n, Matrix.mulVec (pauliX j) onesFun x = 1 := by
      intro j
      simp only [Matrix.mulVec, dotProduct, pauliX, Matrix.of_apply, onesFun, mul_one]
      rw [Finset.sum_eq_single (flipAt x j)]
      · simp
      · intro y _ hy
        simp [hy]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [hpx, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hclm : Matrix.toEuclideanCLM (n := Bits n) (𝕜 := ℂ) (M0 (n := n)) ones =
      ((n : ℂ) / 2) • ones := by
    ext x
    change (WithLp.ofLp (Matrix.toEuclideanCLM (n := Bits n) (𝕜 := ℂ) M0 ones)) x =
      ((n : ℂ) / 2) * onesFun x
    rw [Matrix.ofLp_toEuclideanCLM, hmulVec]
    simp [onesFun]
  have hle : ((n : ℝ) / 2) * ‖ones‖ ≤ ‖M0 (n := n)‖ * ‖ones‖ := by
    have hnorm : ‖((n : ℂ) / 2) • ones‖ = ((n : ℝ) / 2) * ‖ones‖ := by
      rw [norm_smul, show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [← hnorm, ← hclm, ← Matrix.l2_opNorm_toEuclideanCLM (M0 (n := n))]
    exact (Matrix.toEuclideanCLM (n := Bits n) (𝕜 := ℂ) M0).le_opNorm ones
  have hpos : 0 < ‖ones‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    have := congr_arg (fun v : EuclideanSpace ℂ (Bits n) => v.ofLp (fun _ => false)) h
    simp [ones, onesFun] at this
  exact le_of_mul_le_mul_right hle hpos

theorem OMA.solution : type_of% @OMA.S_mo_361073.main := by
  intro n _hn p
  let A : Set (Op n) := (Algebra.adjoin ℂ (Set.range (obs (n := n) p)) : Set (Op n))
  refine ⟨?_, ?_⟩
  · refine ⟨M0, M0_isHermitian, M0_comm_norm_le p, ?_⟩
    refine le_antisymm ?_ ?_
    · refine (Metric.le_infDist ⟨0, Subalgebra.zero_mem _⟩).mpr fun D hD => ?_
      have hconj_D : zAll p * D * zAll p = D := by
        rw [zAll_comm_of_mem p hD, Matrix.mul_assoc, zAll_mul_self, Matrix.mul_one]
      have hconj_sub : zAll p * (M0 - D) * zAll p = -M0 - D := by
        rw [Matrix.mul_sub, Matrix.sub_mul, zAll_mul_M0_mul_zAll, hconj_D]
      have hnorm_neg : ‖-M0 - D‖ ≤ ‖M0 - D‖ := by
        rw [← hconj_sub]
        calc
          ‖zAll p * (M0 - D) * zAll p‖ ≤ ‖zAll p * (M0 - D)‖ * ‖zAll p‖ := norm_mul_le _ _
          _ ≤ ‖zAll p‖ * ‖M0 - D‖ * ‖zAll p‖ := by gcongr; exact norm_mul_le _ _
          _ = ‖M0 - D‖ := by rw [norm_zAll]; ring
      have h2 : 2 * ‖M0 (n := n)‖ ≤ 2 * ‖M0 - D‖ := by
        calc
          2 * ‖M0 (n := n)‖ = ‖(2 : ℂ) • M0‖ := by
            rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
          _ = ‖(M0 - D) - (-M0 - D)‖ := by
            congr 1; ext x y; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
              smul_eq_mul]; ring
          _ ≤ ‖M0 - D‖ + ‖-M0 - D‖ := norm_sub_le _ _
          _ ≤ ‖M0 - D‖ + ‖M0 - D‖ := add_le_add_right hnorm_neg _
          _ = 2 * ‖M0 - D‖ := by ring
      calc
        (n : ℝ) / 2 ≤ ‖M0 (n := n)‖ := norm_M0_ge
        _ ≤ ‖M0 - D‖ := by linarith
        _ = dist M0 D := (dist_eq_norm _ _).symm
    · have hmem : avgUpTo p n M0 ∈ A := by
        rw [avgUpTo_n_eq_diagonal]
        exact diagonal_mem_adjoin p _
      calc
        Metric.infDist M0 A ≤ dist M0 (avgUpTo p n M0) := Metric.infDist_le_dist_of_mem hmem
        _ = ‖M0 - avgUpTo p n M0‖ := dist_eq_norm _ _
        _ ≤ (n : ℝ) / 2 := sub_avgUpTo_norm_le p M0 (M0_comm_norm_le p) n
  · rintro d ⟨M, _hMh, hMcomm, rfl⟩
    have hmem : avgUpTo p n M ∈ A := by
      rw [avgUpTo_n_eq_diagonal]
      exact diagonal_mem_adjoin p _
    calc
      Metric.infDist M A ≤ dist M (avgUpTo p n M) := Metric.infDist_le_dist_of_mem hmem
      _ = ‖M - avgUpTo p n M‖ := dist_eq_norm _ _
      _ ≤ (n : ℝ) / 2 := sub_avgUpTo_norm_le p M hMcomm n
