import OMAStatements.S_mo_416732

open OMA.S_mo_416732

private lemma edgeWeight_self {m : ℕ} (a : ℝ) (i : Fin m) : edgeWeight a i i = 0 := by
  unfold edgeWeight
  simp

private lemma edgeWeight_rev {m : ℕ} (a : ℝ) (i j : Fin m) :
    edgeWeight a i.rev j.rev = edgeWeight a i j := by
  unfold edgeWeight
  have hi : i.rev.val = m - (i.val + 1) := Fin.val_rev i
  have hj : j.rev.val = m - (j.val + 1) := Fin.val_rev j
  have h1 : (i.rev.val + 1 = j.rev.val ∨ j.rev.val + 1 = i.rev.val) ↔
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
  have h2 : (i.rev.val + 2 = j.rev.val ∨ j.rev.val + 2 = i.rev.val) ↔
      (i.val + 2 = j.val ∨ j.val + 2 = i.val) := by omega
  simp only [h1, h2]

private lemma sum_edgeWeight_mul {m : ℕ} (a : ℝ) (i : Fin m) (f : Fin m → ℂ) :
    ∑ j : Fin m, edgeWeight a i j * f j =
      (if h : 2 ≤ i.val then (a : ℂ) * f ⟨i.val - 2, by omega⟩ else 0) +
      (if h : 1 ≤ i.val then f ⟨i.val - 1, by omega⟩ else 0) +
      (if h : i.val + 1 < m then f ⟨i.val + 1, h⟩ else 0) +
      (if h : i.val + 2 < m then (a : ℂ) * f ⟨i.val + 2, h⟩ else 0) := by
  have hsplit : ∀ j : Fin m,
      edgeWeight a i j * f j =
        (if j.val + 2 = i.val then (a : ℂ) * f j else 0) +
        (if j.val + 1 = i.val then f j else 0) +
        (if i.val + 1 = j.val then f j else 0) +
        (if i.val + 2 = j.val then (a : ℂ) * f j else 0) := by
    intro j
    unfold edgeWeight
    by_cases h1 : i.val + 1 = j.val
    · have ha : ¬(j.val + 2 = i.val) := by omega
      have hb : ¬(j.val + 1 = i.val) := by omega
      have hc : ¬(i.val + 2 = j.val) := by omega
      simp [h1, ha, hb, hc]
    · by_cases h2 : j.val + 1 = i.val
      · have ha : ¬(j.val + 2 = i.val) := by omega
        have hc : ¬(i.val + 2 = j.val) := by omega
        simp [h1, h2, ha, hc]
      · by_cases h3 : i.val + 2 = j.val
        · have ha : ¬(j.val + 2 = i.val) := by omega
          simp [h1, h2, h3, ha]
        · by_cases h4 : j.val + 2 = i.val
          · simp [h1, h2, h3, h4]
          · simp [h1, h2, h3, h4]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1; congr 1; congr 1
  · by_cases h : 2 ≤ i.val
    · rw [dif_pos h]
      rw [Finset.sum_eq_single ⟨i.val - 2, by omega⟩]
      · simp [Nat.sub_add_cancel h]
      · intro j _ hne
        have hne' : j.val + 2 ≠ i.val := by
          intro heq
          apply hne
          ext
          simp
          omega
        simp [hne']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dif_neg h]
      apply Finset.sum_eq_zero
      intro j _
      have : j.val + 2 ≠ i.val := by omega
      simp [this]
  · by_cases h : 1 ≤ i.val
    · rw [dif_pos h]
      rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · simp [Nat.sub_add_cancel h]
      · intro j _ hne
        have hne' : j.val + 1 ≠ i.val := by
          intro heq
          apply hne
          ext
          simp
          omega
        simp [hne']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dif_neg h]
      apply Finset.sum_eq_zero
      intro j _
      have : j.val + 1 ≠ i.val := by omega
      simp [this]
  · by_cases h : i.val + 1 < m
    · rw [dif_pos h]
      rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
      · simp
      · intro j _ hne
        have hne' : i.val + 1 ≠ j.val := by
          intro heq
          apply hne
          ext
          simp
          omega
        simp [hne']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dif_neg h]
      apply Finset.sum_eq_zero
      intro j _
      have : i.val + 1 ≠ j.val := by omega
      simp [this]
  · by_cases h : i.val + 2 < m
    · rw [dif_pos h]
      rw [Finset.sum_eq_single ⟨i.val + 2, h⟩]
      · simp
      · intro j _ hne
        have hne' : i.val + 2 ≠ j.val := by
          intro heq
          apply hne
          ext
          simp
          omega
        simp [hne']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dif_neg h]
      apply Finset.sum_eq_zero
      intro j _
      have : i.val + 2 ≠ j.val := by omega
      simp [this]

private lemma norm_sum_edgeWeight_le {m : ℕ} {a : ℝ} (ha : 0 < a) (i : Fin m) :
    ‖∑ k : Fin m, edgeWeight a i k‖ ≤ 2 + 2 * a := by
  have h := sum_edgeWeight_mul a i (fun _ => (1 : ℂ))
  simp only [mul_one] at h
  rw [h]
  set x1 : ℂ := if h : 2 ≤ i.val then (a : ℂ) else 0
  set x2 : ℂ := if h : 1 ≤ i.val then (1 : ℂ) else 0
  set x3 : ℂ := if h : i.val + 1 < m then (1 : ℂ) else 0
  set x4 : ℂ := if h : i.val + 2 < m then (a : ℂ) else 0
  have h1 : ‖x1‖ ≤ a := by dsimp [x1]; split_ifs <;> simp [abs_of_pos ha, ha.le]
  have h2 : ‖x2‖ ≤ 1 := by dsimp [x2]; split_ifs <;> simp
  have h3 : ‖x3‖ ≤ 1 := by dsimp [x3]; split_ifs <;> simp
  have h4 : ‖x4‖ ≤ a := by dsimp [x4]; split_ifs <;> simp [abs_of_pos ha, ha.le]
  have t1 : ‖x1 + x2 + x3 + x4‖ ≤ ‖x1 + x2 + x3‖ + ‖x4‖ := norm_add_le _ _
  have t2 : ‖x1 + x2 + x3‖ ≤ ‖x1 + x2‖ + ‖x3‖ := norm_add_le _ _
  have t3 : ‖x1 + x2‖ ≤ ‖x1‖ + ‖x2‖ := norm_add_le _ _
  linarith

private lemma sum_norm_edgeWeight_le {m : ℕ} {a : ℝ} (ha : 0 < a) (i : Fin m) :
    ∑ k : Fin m, ‖edgeWeight a i k‖ ≤ 2 + 2 * a := by
  have hcast : ∀ k : Fin m, ‖edgeWeight a i k‖ = (edgeWeight a i k).re := by
    intro k
    unfold edgeWeight
    split_ifs <;> simp [ha.le]
  simp_rw [hcast, ← Complex.re_sum]
  exact (Complex.re_le_norm _).trans (norm_sum_edgeWeight_le ha i)

private lemma mulVec_row_eq {n : ℕ} (a : ℝ) (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    (A n a).mulVec v i =
      (∑ k : Fin (n + 1), edgeWeight a i k) * v i -
      ∑ j : Fin (n + 1), edgeWeight a i j * v j := by
  simp only [Matrix.mulVec, dotProduct, A]
  have hsplit : ∀ j : Fin (n + 1),
      (if i = j then ∑ k : Fin (n + 1), edgeWeight a i k else -edgeWeight a i j) * v j =
        (if i = j then (∑ k : Fin (n + 1), edgeWeight a i k) * v i else 0) -
        edgeWeight a i j * v j := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp [edgeWeight_self]
    · simp [hij]
  simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma eigenval_norm_le {n : ℕ} {a : ℝ} (ha : 0 < a) {μ : ℂ}
    {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) (heig : (A n a).mulVec v = μ • v) :
    ‖μ‖ ≤ 4 + 4 * a := by
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun j : Fin (n + 1) => ‖v j‖)
    Finset.univ_nonempty
  have hvi_pos : 0 < ‖v i‖ := by
    by_contra hle
    push Not at hle
    apply hv
    funext j
    have hj : ‖v j‖ ≤ 0 := (hi_max j (Finset.mem_univ j)).trans hle
    exact norm_le_zero_iff.mp hj
  have hrow := congrFun heig i
  rw [mulVec_row_eq] at hrow
  simp only [Pi.smul_apply, smul_eq_mul] at hrow
  have h1 : ‖μ‖ * ‖v i‖ ≤ ‖(∑ k : Fin (n + 1), edgeWeight a i k) * v i‖ +
      ‖∑ j : Fin (n + 1), edgeWeight a i j * v j‖ := by
    rw [← norm_mul, ← hrow]
    exact norm_sub_le _ _
  have h2 : ‖(∑ k : Fin (n + 1), edgeWeight a i k) * v i‖ ≤ (2 + 2 * a) * ‖v i‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_sum_edgeWeight_le ha i) hvi_pos.le
  have h3 : ‖∑ j : Fin (n + 1), edgeWeight a i j * v j‖ ≤ (2 + 2 * a) * ‖v i‖ := by
    calc
      ‖∑ j : Fin (n + 1), edgeWeight a i j * v j‖
          ≤ ∑ j : Fin (n + 1), ‖edgeWeight a i j * v j‖ :=
            norm_sum_le Finset.univ (fun j : Fin (n + 1) => edgeWeight a i j * v j)
      _ ≤ ∑ j : Fin (n + 1), ‖edgeWeight a i j‖ * ‖v i‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hi_max j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j : Fin (n + 1), ‖edgeWeight a i j‖) * ‖v i‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 + 2 * a) * ‖v i‖ :=
            mul_le_mul_of_nonneg_right (sum_norm_edgeWeight_le ha i) hvi_pos.le
  nlinarith

private lemma first_entry_ne_zero {n : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 100)
    {μ : ℂ} {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) (heig : (A n a).mulVec v = μ • v) :
    v 0 ≠ 0 := by
  intro hv0
  have hμ : ‖μ‖ ≤ 4 + 4 * a := eigenval_norm_le ha0 hv heig
  have hd_sub_μ : ∀ i : Fin (n + 1),
      ‖(∑ k : Fin (n + 1), edgeWeight a i k) - μ‖ ≤ 7 := by
    intro i
    calc
      ‖(∑ k : Fin (n + 1), edgeWeight a i k) - μ‖
          ≤ ‖∑ k : Fin (n + 1), edgeWeight a i k‖ + ‖μ‖ := norm_sub_le _ _
      _ ≤ (2 + 2 * a) + (4 + 4 * a) := add_le_add (norm_sum_edgeWeight_le ha0 i) hμ
      _ ≤ 7 := by linarith
  have ha_norm : ‖(a : ℂ)‖ = a := by simp [Complex.norm_real, abs_of_pos ha0]
  have hrow_eq : ∀ i : Fin (n + 1),
      ((∑ k : Fin (n + 1), edgeWeight a i k) - μ) * v i =
        (if h : 2 ≤ i.val then (a : ℂ) * v ⟨i.val - 2, by omega⟩ else 0) +
        (if h : 1 ≤ i.val then v ⟨i.val - 1, by omega⟩ else 0) +
        (if h : i.val + 1 < n + 1 then v ⟨i.val + 1, h⟩ else 0) +
        (if h : i.val + 2 < n + 1 then (a : ℂ) * v ⟨i.val + 2, h⟩ else 0) := by
    intro i
    have h := congrFun heig i
    rw [mulVec_row_eq, sum_edgeWeight_mul] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    linear_combination h
  by_cases hn0 : n = 0
  · subst hn0
    apply hv
    funext i
    have hi : i = 0 := Fin.eq_zero i
    simp [hi, hv0]
  · by_cases hn1 : n = 1
    · subst hn1
      have hr0 := hrow_eq 0
      simp [hv0] at hr0
      apply hv
      funext i
      fin_cases i
      · exact hv0
      · exact hr0.symm
    · have hn2 : 2 ≤ n := by omega
      have hgrowth : ∀ k : ℕ, (hk : k < n + 1) → 1 ≤ k →
          10 * ‖v ⟨k - 1, by omega⟩‖ ≤ ‖v ⟨k, hk⟩‖ := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk hk1
          rcases k with _ | _ | k'
          · omega
          · have h0 : (⟨1 - 1, by omega⟩ : Fin (n + 1)) = 0 := rfl
            rw [h0, hv0]
            simp
          · let i : Fin (n + 1) := ⟨k', by omega⟩
            have hr := hrow_eq i
            have hlt1 : i.val + 1 < n + 1 := by simp [i]; omega
            have hlt2 : i.val + 2 < n + 1 := by simp [i]; omega
            rw [dif_pos hlt1, dif_pos hlt2] at hr
            have hi1 : (⟨i.val + 1, hlt1⟩ : Fin (n + 1)) = ⟨k' + 1, by omega⟩ := rfl
            have hi2 : (⟨i.val + 2, hlt2⟩ : Fin (n + 1)) = ⟨k' + 2, hk⟩ := rfl
            rw [hi1, hi2] at hr
            have h_av : (a : ℂ) * v ⟨k' + 2, hk⟩ =
                ((∑ j : Fin (n + 1), edgeWeight a i j) - μ) * v i -
                (if h : 2 ≤ i.val then (a : ℂ) * v ⟨i.val - 2, by omega⟩ else 0) -
                (if h : 1 ≤ i.val then v ⟨i.val - 1, by omega⟩ else 0) -
                v ⟨k' + 1, by omega⟩ := by
              linear_combination -hr
            have h10_i : 10 * ‖v i‖ ≤ ‖v ⟨k' + 1, by omega⟩‖ :=
              ih (k' + 1) (by omega) (by omega) (by omega)
            have hterm1 : ‖if h : 1 ≤ i.val then v ⟨i.val - 1, by omega⟩ else 0‖ ≤
                (1 / 100 : ℝ) * ‖v ⟨k' + 1, by omega⟩‖ := by
              split_ifs with h1
              · have hstep : 10 * ‖v ⟨i.val - 1, by omega⟩‖ ≤ ‖v i‖ :=
                  ih k' (by omega) (by omega) h1
                linarith
              · simp
            have hterm2 : ‖if h : 2 ≤ i.val then (a : ℂ) * v ⟨i.val - 2, by omega⟩ else 0‖ ≤
                (1 / 1000 : ℝ) * ‖v ⟨k' + 1, by omega⟩‖ := by
              split_ifs with h2
              · have hk'2 : 2 ≤ k' := h2
                rw [norm_mul, ha_norm]
                have hs1 : 10 * ‖v ⟨i.val - 2, by omega⟩‖ ≤ ‖v ⟨i.val - 1, by omega⟩‖ := by
                  have h := ih (k' - 1) (by omega) (by omega) (by omega)
                  have e1 : (⟨k' - 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨i.val - 2, by omega⟩ := by
                    ext; simp [i]; omega
                  have e2 : (⟨k' - 1, by omega⟩ : Fin (n + 1)) = ⟨i.val - 1, by omega⟩ := by
                    ext; simp [i]
                  rwa [e1, e2] at h
                have hs2 : 10 * ‖v ⟨i.val - 1, by omega⟩‖ ≤ ‖v i‖ :=
                  ih k' (by omega) (by omega) (by omega)
                have hnonneg : 0 ≤ ‖v ⟨i.val - 2, by omega⟩‖ := norm_nonneg _
                nlinarith
              · simp
            have hmain : ‖((∑ j : Fin (n + 1), edgeWeight a i j) - μ) * v i‖ ≤
                (7 / 10 : ℝ) * ‖v ⟨k' + 1, by omega⟩‖ := by
              rw [norm_mul]
              have := mul_le_mul_of_nonneg_right (hd_sub_μ i) (norm_nonneg (v i))
              linarith
            have htri : ‖v ⟨k' + 1, by omega⟩‖ ≤
                ‖(a : ℂ) * v ⟨k' + 2, hk⟩‖ +
                ‖((∑ j : Fin (n + 1), edgeWeight a i j) - μ) * v i‖ +
                ‖if h : 2 ≤ i.val then (a : ℂ) * v ⟨i.val - 2, by omega⟩ else 0‖ +
                ‖if h : 1 ≤ i.val then v ⟨i.val - 1, by omega⟩ else 0‖ := by
              have heq : v ⟨k' + 1, by omega⟩ =
                  -((a : ℂ) * v ⟨k' + 2, hk⟩) +
                  ((∑ j : Fin (n + 1), edgeWeight a i j) - μ) * v i -
                  (if h : 2 ≤ i.val then (a : ℂ) * v ⟨i.val - 2, by omega⟩ else 0) -
                  (if h : 1 ≤ i.val then v ⟨i.val - 1, by omega⟩ else 0) := by
                linear_combination h_av
              rw [heq]
              have t1 := norm_sub_le
                (-((a : ℂ) * v ⟨k' + 2, hk⟩) +
                  ((∑ j : Fin (n + 1), edgeWeight a i j) - μ) * v i -
                  (if h : 2 ≤ i.val then (a : ℂ) * v ⟨i.val - 2, by omega⟩ else 0))
                (if h : 1 ≤ i.val then v ⟨i.val - 1, by omega⟩ else 0)
              have t2 := norm_sub_le
                (-((a : ℂ) * v ⟨k' + 2, hk⟩) +
                  ((∑ j : Fin (n + 1), edgeWeight a i j) - μ) * v i)
                (if h : 2 ≤ i.val then (a : ℂ) * v ⟨i.val - 2, by omega⟩ else 0)
              have t3 := norm_add_le
                (-((a : ℂ) * v ⟨k' + 2, hk⟩))
                (((∑ j : Fin (n + 1), edgeWeight a i j) - μ) * v i)
              rw [norm_neg] at t3
              linarith
            rw [norm_mul, ha_norm] at htri
            have hnonneg1 : 0 ≤ ‖v ⟨k' + 1, by omega⟩‖ := norm_nonneg _
            have hlower : (1 / 5 : ℝ) * ‖v ⟨k' + 1, by omega⟩‖ ≤ a * ‖v ⟨k' + 2, hk⟩‖ := by
              linarith
            have hnonneg2 : 0 ≤ ‖v ⟨k' + 2, hk⟩‖ := norm_nonneg _
            change 10 * ‖v ⟨k' + 1, by omega⟩‖ ≤ ‖v ⟨k' + 2, hk⟩‖
            nlinarith
      have hmono_diff : ∀ d : ℕ, d ≤ n → ‖v ⟨n - d, by omega⟩‖ ≤ ‖v (Fin.last n)‖ := by
        intro d
        induction d with
        | zero =>
          intro _
          rfl
        | succ d ih =>
          intro hd
          have hstep := hgrowth (n - d) (by omega) (by omega)
          have heq1 : (⟨n - d - 1, by omega⟩ : Fin (n + 1)) = ⟨n - (d + 1), by omega⟩ := by
            ext; simp; omega
          rw [heq1] at hstep
          have hih := ih (by omega)
          have hnonneg : 0 ≤ ‖v ⟨n - (d + 1), by omega⟩‖ := norm_nonneg _
          linarith
      have hvn_pos : 0 < ‖v (Fin.last n)‖ := by
        by_contra hle
        push Not at hle
        apply hv
        funext j
        have hjm : ‖v j‖ ≤ ‖v (Fin.last n)‖ := by
          have h := hmono_diff (n - j.val) (by omega)
          have hj_eq : (⟨n - (n - j.val), by omega⟩ : Fin (n + 1)) = j := by
            ext; simp; omega
          rwa [hj_eq] at h
        exact norm_le_zero_iff.mp (hjm.trans hle)
      let i : Fin (n + 1) := ⟨n - 1, by omega⟩
      have hr := hrow_eq i
      have hlt1 : i.val + 1 < n + 1 := by simp [i]; omega
      have hnlt2 : ¬(i.val + 2 < n + 1) := by simp [i]; omega
      rw [dif_pos hlt1, dif_neg hnlt2, add_zero] at hr
      have hlast : (⟨i.val + 1, hlt1⟩ : Fin (n + 1)) = Fin.last n := by
        ext; simp [i, Fin.last]; omega
      rw [hlast] at hr
      have hvn_eq : v (Fin.last n) =
          ((∑ j : Fin (n + 1), edgeWeight a i j) - μ) * v i -
          (if h : 2 ≤ i.val then (a : ℂ) * v ⟨i.val - 2, by omega⟩ else 0) -
          (if h : 1 ≤ i.val then v ⟨i.val - 1, by omega⟩ else 0) := by
        linear_combination -hr
      have h10_n : 10 * ‖v i‖ ≤ ‖v (Fin.last n)‖ := by
        have h := hgrowth n (by omega) (by omega)
        have hlast_eq : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
        rwa [hlast_eq] at h
      have hterm1 : ‖if h : 1 ≤ i.val then v ⟨i.val - 1, by omega⟩ else 0‖ ≤
          (1 / 100 : ℝ) * ‖v (Fin.last n)‖ := by
        split_ifs with h1
        · have h : 10 * ‖v ⟨i.val - 1, by omega⟩‖ ≤ ‖v i‖ :=
            hgrowth (n - 1) (by omega) h1
          linarith
        · simp
      have hterm2 : ‖if h : 2 ≤ i.val then (a : ℂ) * v ⟨i.val - 2, by omega⟩ else 0‖ ≤
          (1 / 1000 : ℝ) * ‖v (Fin.last n)‖ := by
        split_ifs with h2
        · have hn3 : 3 ≤ n := by dsimp [i] at h2; omega
          rw [norm_mul, ha_norm]
          have hs1 : 10 * ‖v ⟨i.val - 2, by omega⟩‖ ≤ ‖v ⟨i.val - 1, by omega⟩‖ := by
            have h := hgrowth (n - 2) (by omega) (by omega)
            have e1 : (⟨n - 2 - 1, by omega⟩ : Fin (n + 1)) = ⟨i.val - 2, by omega⟩ := by
              ext; simp [i]; omega
            have e2 : (⟨n - 2, by omega⟩ : Fin (n + 1)) = ⟨i.val - 1, by omega⟩ := by
              ext; simp [i]; omega
            rwa [e1, e2] at h
          have hs2 : 10 * ‖v ⟨i.val - 1, by omega⟩‖ ≤ ‖v i‖ :=
            hgrowth (n - 1) (by omega) (by omega)
          have hnonneg : 0 ≤ ‖v ⟨i.val - 2, by omega⟩‖ := norm_nonneg _
          nlinarith
        · simp
      have hmain : ‖((∑ j : Fin (n + 1), edgeWeight a i j) - μ) * v i‖ ≤
          (7 / 10 : ℝ) * ‖v (Fin.last n)‖ := by
        rw [norm_mul]
        have := mul_le_mul_of_nonneg_right (hd_sub_μ i) (norm_nonneg (v i))
        linarith
      have hbound : ‖v (Fin.last n)‖ ≤
          ‖((∑ j : Fin (n + 1), edgeWeight a i j) - μ) * v i‖ +
          ‖if h : 2 ≤ i.val then (a : ℂ) * v ⟨i.val - 2, by omega⟩ else 0‖ +
          ‖if h : 1 ≤ i.val then v ⟨i.val - 1, by omega⟩ else 0‖ := by
        rw [hvn_eq]
        have t1 := norm_sub_le
          (((∑ j : Fin (n + 1), edgeWeight a i j) - μ) * v i -
            (if h : 2 ≤ i.val then (a : ℂ) * v ⟨i.val - 2, by omega⟩ else 0))
          (if h : 1 ≤ i.val then v ⟨i.val - 1, by omega⟩ else 0)
        have t2 := norm_sub_le
          (((∑ j : Fin (n + 1), edgeWeight a i j) - μ) * v i)
          (if h : 2 ≤ i.val then (a : ℂ) * v ⟨i.val - 2, by omega⟩ else 0)
        linarith
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_416732.main := by
  refine ⟨1 / 100, by norm_num, fun n a ha0 ha1 μ v hv heig => ?_⟩
  refine ⟨first_entry_ne_zero ha0 ha1 hv heig, ?_⟩
  let w : Fin (n + 1) → ℂ := fun i => v i.rev
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv
    funext i
    have := congrFun hw0 i.rev
    simpa [w] using this
  have hw_eig : (A n a).mulVec w = μ • w := by
    funext i
    rw [mulVec_row_eq]
    have hrev_eq := congrFun heig i.rev
    rw [mulVec_row_eq] at hrev_eq
    simp only [Pi.smul_apply, smul_eq_mul] at hrev_eq ⊢
    have hs1 : ∑ k : Fin (n + 1), edgeWeight a i k =
        ∑ k : Fin (n + 1), edgeWeight a i.rev k := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simpa using (edgeWeight_rev a i k.rev).symm
    have hs2 : ∑ j : Fin (n + 1), edgeWeight a i j * w j =
        ∑ j : Fin (n + 1), edgeWeight a i.rev j * v j := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have he : edgeWeight a i j.rev = edgeWeight a i.rev j := by
        simpa using (edgeWeight_rev a i j.rev).symm
      simp [w, he]
    rw [hs1, hs2]
    exact hrev_eq
  have hw0 := first_entry_ne_zero ha0 ha1 hw_ne hw_eig
  simpa [w] using hw0
