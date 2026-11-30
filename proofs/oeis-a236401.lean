import OMAStatements.S_oeis_a236401
import Mathlib.LinearAlgebra.Matrix.Block

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.A236401Proof

open Filter Matrix BigOperators
open OMA.S_oeis_a236401

private noncomputable def S (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ)

private noncomputable def c (j : ℕ) : ℝ :=
  1 - ((j + 4 : ℕ) : ℝ) * S (j + 4)

private lemma S_succ (r : ℕ) :
    S (r + 1) = S r + (-1 : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
  simp [S, Finset.sum_range_succ]

private lemma c_zero_eq : 1 + 2 * c 0 = 0 := by
  simp only [c, S, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

private lemma c_one_eq : 1 - 3 * c 0 + 3 * c 1 = 0 := by
  simp only [c, S, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

private lemma c_rec (k : ℕ) :
    1 - c k - ((k + 4 : ℕ) : ℝ) * c (k + 1) + ((k + 4 : ℕ) : ℝ) * c (k + 2) = 0 := by
  simp only [c]
  have h1 : S (k + 5) = S (k + 4) + (-1 : ℝ) ^ (k + 5) / ((k + 5).factorial : ℝ) := S_succ (k + 4)
  have h2 : S (k + 6) = S (k + 5) + (-1 : ℝ) ^ (k + 6) / ((k + 6).factorial : ℝ) := S_succ (k + 5)
  have hfac : ((k + 6).factorial : ℝ) = ((k + 6 : ℕ) : ℝ) * ((k + 5).factorial : ℝ) := by
    rw [show k + 6 = (k + 5) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have hne5 : ((k + 5).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne6 : ((k + 6 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow : (-1 : ℝ) ^ (k + 6) = -((-1 : ℝ) ^ (k + 5)) := by
    rw [show k + 6 = (k + 5) + 1 by omega, pow_succ]
    ring
  rw [show k + 1 + 4 = k + 5 by omega, show k + 2 + 4 = k + 6 by omega]
  rw [h2, h1, hfac, hpow]
  field_simp
  push_cast
  ring

private def shiftPerm (m : ℕ) : (k : ℕ) → k < m → Equiv.Perm (Fin m)
  | 0, _ => 1
  | k + 1, hk =>
    Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ * shiftPerm m k (Nat.lt_of_succ_lt hk)

private lemma shiftPerm_apply_zero (m k : ℕ) (hk : k < m) :
    (shiftPerm m k hk ⟨0, Nat.zero_lt_of_lt hk⟩).val = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [shiftPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    have hprev : shiftPerm m k (Nat.lt_of_succ_lt hk) ⟨0, Nat.zero_lt_of_lt hk⟩ =
        ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext (ih (Nat.lt_of_succ_lt hk))
    rw [hprev, Equiv.swap_apply_left]

private lemma shiftPerm_apply_gt (m k : ℕ) (hk : k < m) (j : Fin m) (hjk : k < j.val) :
    shiftPerm m k hk j = j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [shiftPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [ih (Nat.lt_of_succ_lt hk) (by omega)]
    apply Equiv.swap_apply_of_ne_of_ne <;> (intro h; have := congrArg Fin.val h; simp at this; omega)

private lemma shiftPerm_apply_le (m k : ℕ) (hk : k < m) (j : Fin m)
    (hj0 : 0 < j.val) (hjk : j.val ≤ k) :
    (shiftPerm m k hk j).val = j.val - 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [shiftPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hle : j.val ≤ k
    · have hprev : (shiftPerm m k (Nat.lt_of_succ_lt hk) j).val = j.val - 1 :=
        ih (Nat.lt_of_succ_lt hk) hle
      have hne1 : shiftPerm m k (Nat.lt_of_succ_lt hk) j ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hne2 : shiftPerm m k (Nat.lt_of_succ_lt hk) j ≠ ⟨k + 1, hk⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hprev]
    · have hjeq : j.val = k + 1 := by omega
      rw [shiftPerm_apply_gt m k (Nat.lt_of_succ_lt hk) j (by omega)]
      have hjeq' : j = ⟨k + 1, hk⟩ := Fin.ext hjeq
      rw [hjeq', Equiv.swap_apply_right]
      simp

private lemma shiftPerm_sign (m k : ℕ) (hk : k < m) :
    ((Equiv.Perm.sign (shiftPerm m k hk) : ℤ) : ℝ) = (-1 : ℝ) ^ k := by
  induction k with
  | zero => simp [shiftPerm]
  | succ k ih =>
    simp only [shiftPerm, map_mul]
    have hne : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m) ≠ ⟨k + 1, hk⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [Equiv.Perm.sign_swap hne]
    push_cast
    rw [ih (Nat.lt_of_succ_lt hk), pow_succ]
    ring

private def Mmat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (original m).map (Int.castRingHom ℝ)

private def Ua (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j =>
    if i = j then 1
    else if i.val = j.val + 1 ∧ j.val + 2 < m then -1
    else 0

private lemma det_of_lower {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ i j : Fin m, i < j → A i j = 0) :
    A.det = ∏ i : Fin m, A i i := by
  have hut : Aᵀ.IsUpperTriangular := fun i j hij => h j i hij
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hut]
  rfl

private lemma Ua_det (m : ℕ) : (Ua m).det = 1 := by
  rw [det_of_lower]
  · simp [Ua]
  · intro i j hij
    simp only [Ua]
    split_ifs with h1 h2
    · subst h1; exact (lt_irrefl _ hij).elim
    · omega
    · rfl

private noncomputable def Ub (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j =>
    if i = j then 1
    else if j.val + 2 = m ∧ i.val + 2 < m then c i.val
    else if j.val + 1 = m ∧ i.val + 2 < m then -c i.val
    else if j.val + 1 = m ∧ i.val + 2 = m then -3
    else 0

private lemma Ub_det (m : ℕ) : (Ub m).det = 1 := by
  have hut : (Ub m).IsUpperTriangular := by
    intro i j hij
    have hij' : j < i := hij
    simp only [Ub]
    split_ifs with h1 h2 h3 h4
    · subst h1; exact (lt_irrefl _ hij').elim
    · omega
    · omega
    · omega
    · rfl
  rw [Matrix.det_of_isUpperTriangular hut]
  simp [Ub]

private lemma Mmat_mul_Ua_apply (m : ℕ) (i j : Fin m) :
    (Mmat m * Ua m) i j =
      if h : j.val + 2 < m then
        Mmat m i j - Mmat m i ⟨j.val + 1, by omega⟩
      else
        Mmat m i j := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · let j1 : Fin m := ⟨j.val + 1, by omega⟩
    have hjne : j ≠ j1 := by intro heq; have := congrArg Fin.val heq; simp [j1] at this
    have hsub : ∑ k : Fin m, Mmat m i k * Ua m k j =
        ∑ k ∈ ({j, j1} : Finset (Fin m)), Mmat m i k * Ua m k j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp only [Ua, hk.1, ↓reduceIte]
      split_ifs with hk3
      · exfalso; apply hk.2; exact Fin.ext hk3.1
      · ring
    rw [hsub, Finset.sum_pair hjne]
    simp only [Ua, ↓reduceIte, hjne.symm, j1, h, and_self]
    ring
  · rw [Finset.sum_eq_single j]
    · simp [Ua]
    · intro k _ hkj
      simp only [Ua, hkj, ↓reduceIte, h, and_false]
      ring
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma N_entry_explicit (m : ℕ) (_hm : 3 ≤ m) (i j : Fin m) :
    (j.val + 2 < m →
      (Mmat m * Ua m) i j =
        if i.val = 0 then 0
        else if i.val + 1 = m then (if j.val + 3 = m then -1 else 0)
        else if i.val = j.val + 1 then ((j.val + 2 : ℕ) : ℝ)
        else if i.val = j.val + 2 then -((j.val + 3 : ℕ) : ℝ)
        else if i.val = j.val + 3 then -1
        else 0) ∧
    (j.val + 2 = m → (Mmat m * Ua m) i j = 1) ∧
    (j.val + 1 = m →
      (Mmat m * Ua m) i j = if i.val = 0 then 3 else if i.val + 1 = m then -4 else 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hj
    rw [Mmat_mul_Ua_apply, dif_pos hj]
    simp only [Mmat, Matrix.map_apply, original, entry]
    split_ifs <;> try omega
    all_goals
      simp only [map_add, map_natCast, map_one, map_zero, map_ofNat]
      first
      | (norm_num; done)
      | (have hi : (i : ℕ) = (j : ℕ) + 1 := by omega
         simp only [hi]; push_cast; ring)
      | (have hi : (i : ℕ) = (j : ℕ) + 2 := by omega
         simp only [hi]; push_cast; ring)
  · intro hj
    rw [Mmat_mul_Ua_apply, dif_neg (by omega)]
    simp only [Mmat, Matrix.map_apply, original, entry]
    split_ifs <;> try omega
    all_goals simp
  · intro hj
    rw [Mmat_mul_Ua_apply, dif_neg (by omega)]
    simp only [Mmat, Matrix.map_apply, original, entry]
    split_ifs <;> try omega
    all_goals simp

private lemma T_col_lt (m : ℕ) (i j : Fin m) (hj : j.val + 2 < m) :
    ((Mmat m * Ua m) * Ub m) i j = (Mmat m * Ua m) i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [Ub]
  · intro k _ hkj
    simp only [Ub, hkj, ↓reduceIte]
    have h1 : ¬(j.val + 2 = m) := by omega
    have h2 : ¬(j.val + 1 = m) := by omega
    simp [h1, h2]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma T_col_penult (m : ℕ) (hm : 3 ≤ m) (i j : Fin m) (hj : j.val + 2 = m) :
    ((Mmat m * Ua m) * Ub m) i j =
      if i.val = 0 then 1
      else if i.val + 1 = m then ((m + 1 : ℕ) : ℝ) * S (m + 1)
      else 0 := by
  let N := Mmat m * Ua m
  have hsum : (N * Ub m) i j =
      N i j + ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val + 2 < m), N i k * c k.val := by
    rw [Matrix.mul_apply]
    have hsplit : ∑ k : Fin m, N i k * Ub m k j =
        (∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val + 2 < m), N i k * Ub m k j) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin m => ¬(k.val + 2 < m)), N i k * Ub m k j) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [hsplit, add_comm]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp [Ub]
      · intro k hk hkj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Ub, hkj, ↓reduceIte]
        have h1 : ¬(k.val + 2 < m) := hk
        have h2 : ¬(j.val + 1 = m) := by omega
        simp [h1, h2]
      · intro hnot
        exfalso; apply hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    · refine Finset.sum_congr rfl ?_
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hkj : k ≠ j := by intro h; subst h; omega
      simp [Ub, hkj, hj, hk]
  have hN1 : ∀ k : Fin m, k.val + 2 < m →
      N i k =
        if i.val = 0 then 0
        else if i.val + 1 = m then (if k.val + 3 = m then -1 else 0)
        else if i.val = k.val + 1 then ((k.val + 2 : ℕ) : ℝ)
        else if i.val = k.val + 2 then -((k.val + 3 : ℕ) : ℝ)
        else if i.val = k.val + 3 then -1
        else 0 := fun k => (N_entry_explicit m hm i k).1
  have hN2 : N i j = 1 := (N_entry_explicit m hm i j).2.1 hj
  change (N * Ub m) i j = _
  rw [hsum, hN2]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val + 2 < m), N i k * c k.val = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [hN1 k hk]
      simp [hi0]
    rw [h0, add_zero]
  · by_cases him : i.val + 1 = m
    · simp only [hi0, him, ↓reduceIte]
      let k0 : Fin m := ⟨m - 3, by omega⟩
      have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val + 2 < m), N i k * c k.val =
          N i k0 * c k0.val := by
        apply Finset.sum_eq_single k0
        · intro k hk hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [hN1 k hk]
          have hk3 : ¬(k.val + 3 = m) := by
            intro h3; apply hne; exact Fin.ext (by simp [k0]; omega)
          simp [hi0, him, hk3]
        · intro hnot
          exfalso; apply hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, k0]
          omega
      rw [h1, hN1 k0 (by simp [k0]; omega)]
      have hk3 : k0.val + 3 = m := by simp [k0]; omega
      simp only [hi0, him, hk3, ↓reduceIte, c, k0]
      rw [show m - 3 + 4 = m + 1 by omega]
      ring
    · simp only [hi0, him, ↓reduceIte]
      by_cases hi1 : i.val = 1
      · let k0 : Fin m := ⟨0, by omega⟩
        have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val + 2 < m), N i k * c k.val =
            N i k0 * c k0.val := by
          apply Finset.sum_eq_single k0
          · intro k hk hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            rw [hN1 k hk]
            have hne0 : k.val ≠ 0 := by intro h0; apply hne; exact Fin.ext h0
            have c1 : ¬(i.val = k.val + 1) := by omega
            have c2 : ¬(i.val = k.val + 2) := by omega
            have c3 : ¬(i.val = k.val + 3) := by omega
            simp [hi0, him, c1, c2, c3]
          · intro hnot; exfalso; apply hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, k0]; omega
        rw [h1, hN1 k0 (by simp [k0]; omega)]
        simp only [hi0, him, ↓reduceIte]
        simp only [hi1, k0, ↓reduceIte]
        simpa using c_zero_eq
      · by_cases hi2 : i.val = 2
        · let k0 : Fin m := ⟨0, by omega⟩
          let k1 : Fin m := ⟨1, by omega⟩
          have hk01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
          have hsub01 : ({k0, k1} : Finset (Fin m)) ⊆
              Finset.univ.filter (fun k : Fin m => k.val + 2 < m) := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hk with rfl | rfl <;> (simp [k0, k1]; omega)
          have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val + 2 < m), N i k * c k.val =
              N i k0 * c k0.val + N i k1 * c k1.val := by
            rw [← Finset.sum_pair (f := fun k : Fin m => N i k * c k.val) hk01]
            symm
            apply Finset.sum_subset hsub01
            intro k hk hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rw [hN1 k hk]
            have hk0 : k.val ≠ 0 := by intro h; apply hnot.1; exact Fin.ext h
            have hk1 : k.val ≠ 1 := by intro h; apply hnot.2; exact Fin.ext h
            have c1 : ¬(i.val = k.val + 1) := by omega
            have c2 : ¬(i.val = k.val + 2) := by omega
            have c3 : ¬(i.val = k.val + 3) := by omega
            simp [hi0, him, c1, c2, c3]
          rw [h1, hN1 k0 (by simp [k0]; omega), hN1 k1 (by simp [k1]; omega)]
          simp only [hi0, him, ↓reduceIte]
          simp only [hi2, k0, k1, ↓reduceIte]
          have hne01 : ¬((2 : ℕ) = 0 + 1) := by omega
          simp only [hne01, ↓reduceIte]
          have := c_one_eq
          push_cast; linarith
        · -- i.val ≥ 3 and i.val + 1 < m
          let k0 : Fin m := ⟨i.val - 3, by omega⟩
          let k1 : Fin m := ⟨i.val - 2, by omega⟩
          let k2 : Fin m := ⟨i.val - 1, by omega⟩
          have hsub : ({k0, k1, k2} : Finset (Fin m)) ⊆
              Finset.univ.filter (fun k : Fin m => k.val + 2 < m) := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hk with rfl | rfl | rfl <;> (simp [k0, k1, k2]; omega)
          have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val + 2 < m), N i k * c k.val =
              ∑ k ∈ ({k0, k1, k2} : Finset (Fin m)), N i k * c k.val := by
            symm
            apply Finset.sum_subset hsub
            intro k hk hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rw [hN1 k hk]
            have c1 : ¬(i.val = k.val + 1) := by
              intro h; apply hnot.2.2; exact Fin.ext (by simp [k2]; omega)
            have c2 : ¬(i.val = k.val + 2) := by
              intro h; apply hnot.2.1; exact Fin.ext (by simp [k1]; omega)
            have c3 : ¬(i.val = k.val + 3) := by
              intro h; apply hnot.1; exact Fin.ext (by simp [k0]; omega)
            simp [hi0, him, c1, c2, c3]
          have hk01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this; omega
          have hk02 : k0 ≠ k2 := by intro h; have := congrArg Fin.val h; simp [k0, k2] at this; omega
          have hk12 : k1 ≠ k2 := by intro h; have := congrArg Fin.val h; simp [k1, k2] at this; omega
          have v0 : N i k0 = -1 := by
            rw [hN1 k0 (by simp [k0]; omega)]
            dsimp only [k0]
            split_ifs <;> first | omega | rfl
          have v1 : N i k1 = -(((i.val - 3) + 4 : ℕ) : ℝ) := by
            rw [hN1 k1 (by simp [k1]; omega)]
            dsimp only [k1]
            split_ifs <;> try omega
            congr 2; omega
          have v2 : N i k2 = (((i.val - 3) + 4 : ℕ) : ℝ) := by
            rw [hN1 k2 (by simp [k2]; omega)]
            dsimp only [k2]
            split_ifs <;> try omega
            congr 1; omega
          rw [h1, Finset.sum_insert (by simp [hk01, hk02]),
              Finset.sum_insert (by simp [hk12]), Finset.sum_singleton, v0, v1, v2]
          have hrec := c_rec (i.val - 3)
          have hidx0 : k0.val = i.val - 3 := rfl
          have hidx1 : k1.val = (i.val - 3) + 1 := by simp [k1]; omega
          have hidx2 : k2.val = (i.val - 3) + 2 := by simp [k2]; omega
          rw [hidx0, hidx1, hidx2]
          linarith

private lemma T_col_last (m : ℕ) (hm : 3 ≤ m) (i j : Fin m) (hj : j.val + 1 = m) :
    ((Mmat m * Ua m) * Ub m) i j =
      if i.val + 1 = m then -(6 + ((m + 1 : ℕ) : ℝ) * S (m + 1)) else 0 := by
  let N := Mmat m * Ua m
  let jpen : Fin m := ⟨m - 2, by omega⟩
  have hrel : (N * Ub m) i j = N i j - 2 * N i jpen - (N * Ub m) i jpen := by
    simp only [Matrix.mul_apply]
    have hcomb : ∀ k : Fin m,
        N i k * Ub m k j + N i k * Ub m k jpen =
          if k = j then N i j else if k = jpen then -2 * N i jpen else 0 := by
      intro k
      by_cases hkj : k = j
      · rw [hkj]
        have hne : j ≠ jpen := by intro h; have := congrArg Fin.val h; simp [jpen] at this; omega
        simp only [Ub, ↓reduceIte, hne]
        have h1 : ¬(j.val + 2 < m) := by omega
        have h2 : ¬(jpen.val + 1 = m) := by simp [jpen]; omega
        simp [h1, h2]
      · by_cases hkp : k = jpen
        · rw [hkp]
          have hne : jpen ≠ j := by intro h; exact hkj (hkp.trans h)
          have hp2 : jpen.val + 2 = m := by simp [jpen]; omega
          simp [Ub, hne, hj, hp2]
          ring
        · have hklt : k.val + 2 < m := by
            have hk1 : k.val ≠ m - 1 := by intro h; apply hkj; exact Fin.ext (by omega)
            have hk2 : k.val ≠ m - 2 := by intro h; apply hkp; exact Fin.ext (by simp [jpen]; omega)
            omega
          have hp2 : jpen.val + 2 = m := by simp [jpen]; omega
          have hj2 : ¬(j.val + 2 = m) := by omega
          simp only [Ub, hkj, hkp, ↓reduceIte, hj, hp2, hj2, hklt, and_self, false_and]
          ring
    have hsum : (∑ k : Fin m, N i k * Ub m k j) + (∑ k : Fin m, N i k * Ub m k jpen) =
        N i j - 2 * N i jpen := by
      rw [← Finset.sum_add_distrib]
      simp_rw [hcomb]
      have hne : j ≠ jpen := by intro h; have := congrArg Fin.val h; simp [jpen] at this; omega
      have hsub : ∑ k : Fin m, (if k = j then N i j else if k = jpen then -2 * N i jpen else 0) =
          ∑ k ∈ ({j, jpen} : Finset (Fin m)),
            (if k = j then N i j else if k = jpen then -2 * N i jpen else 0) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2]
      rw [hsub, Finset.sum_pair hne]
      simp [hne.symm]
      ring
    linarith
  change (N * Ub m) i j = _
  rw [hrel]
  dsimp only [N]
  rw [(N_entry_explicit m hm i j).2.2 hj,
      (N_entry_explicit m hm i jpen).2.1 (by simp [jpen]; omega),
      T_col_penult m hm i jpen (by simp [jpen]; omega)]
  by_cases hi0 : i.val = 0
  · have him : ¬(i.val + 1 = m) := by omega
    simp only [him, ↓reduceIte]
    simp [hi0]
    ring
  · by_cases him : i.val + 1 = m
    · simp [hi0, him]; ring
    · simp [hi0, him]

private lemma prod_range_succ_eq_factorial (k : ℕ) :
    (∏ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ)) = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma det_original_formula (m : ℕ) (hm : 3 ≤ m) :
    ((original m).det : ℝ) =
      (-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) * (6 + ((m + 1 : ℕ) : ℝ) * S (m + 1)) := by
  have hcast : ((original m).det : ℝ) = (Mmat m).det := by
    simp only [Mmat]
    exact RingHom.map_det (Int.castRingHom ℝ) (original m)
  let T := (Mmat m * Ua m) * Ub m
  have hTdet : T.det = (Mmat m).det := by
    simp [T, Matrix.det_mul, Ua_det, Ub_det]
  let σ : Equiv.Perm (Fin m) := shiftPerm m (m - 2) (by omega)
  let L : Matrix (Fin m) (Fin m) ℝ := T.submatrix id σ
  have hLdet_rel : L.det = (-1 : ℝ) ^ (m - 2) * T.det := by
    change (T.submatrix id σ).det = _
    rw [Matrix.det_permute', shiftPerm_sign m (m - 2) (by omega)]
  have hL_lt : ∀ i j : Fin m, i < j → L i j = 0 := by
    intro i j hij
    change ((Mmat m * Ua m) * Ub m) i (σ j) = 0
    by_cases hjm : j.val + 1 = m
    · have hσj : (σ j).val + 1 = m := by
        have := shiftPerm_apply_gt m (m - 2) (by omega) j (by omega)
        change σ j = j at this
        rw [this]; exact hjm
      rw [T_col_last m hm i (σ j) hσj]
      have him : ¬(i.val + 1 = m) := by omega
      simp [him]
    · have hj0 : 0 < j.val := by omega
      have hjk : j.val ≤ m - 2 := by omega
      have hσj : (σ j).val = j.val - 1 := shiftPerm_apply_le m (m - 2) (by omega) j hj0 hjk
      have hlt2 : (σ j).val + 2 < m := by omega
      rw [T_col_lt m i (σ j) hlt2, (N_entry_explicit m hm i (σ j)).1 hlt2]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · have him : ¬(i.val + 1 = m) := by omega
        have c1 : ¬(i.val = (σ j).val + 1) := by omega
        have c2 : ¬(i.val = (σ j).val + 2) := by omega
        have c3 : ¬(i.val = (σ j).val + 3) := by omega
        simp [hi0, him, c1, c2, c3]
  have hL_diag : ∀ i : Fin m,
      L i i = if i.val + 1 = m then -(6 + ((m + 1 : ℕ) : ℝ) * S (m + 1)) else ((i.val + 1 : ℕ) : ℝ) := by
    intro i
    change ((Mmat m * Ua m) * Ub m) i (σ i) = _
    by_cases hi0 : i.val = 0
    · have hσ0 : (σ i).val = m - 2 := by
        have hiz : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hiz]
        exact shiftPerm_apply_zero m (m - 2) (by omega)
      have him : ¬(i.val + 1 = m) := by omega
      rw [T_col_penult m hm i (σ i) (by omega)]
      simp only [him, ↓reduceIte]
      simp [hi0]
    · by_cases him : i.val + 1 = m
      · have hσm : (σ i).val + 1 = m := by
          have := shiftPerm_apply_gt m (m - 2) (by omega) i (by omega)
          change σ i = i at this
          rw [this]; exact him
        rw [T_col_last m hm i (σ i) hσm]
        simp [him]
      · have hσi : (σ i).val = i.val - 1 :=
          shiftPerm_apply_le m (m - 2) (by omega) i (by omega) (by omega)
        have hlt2 : (σ i).val + 2 < m := by omega
        rw [T_col_lt m i (σ i) hlt2, (N_entry_explicit m hm i (σ i)).1 hlt2]
        have heq : i.val = (σ i).val + 1 := by omega
        have hval : (σ i).val + 2 = i.val + 1 := by omega
        simp [him, heq, hval]
  have hLdet_val : L.det = ((m - 1).factorial : ℝ) * (-(6 + ((m + 1 : ℕ) : ℝ) * S (m + 1))) := by
    rw [det_of_lower L hL_lt]
    simp_rw [hL_diag]
    rw [Fin.prod_univ_eq_prod_range
      (fun k => if k + 1 = m then -(6 + ((m + 1 : ℕ) : ℝ) * S (m + 1)) else ((k + 1 : ℕ) : ℝ)) m]
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [Finset.prod_range_succ]
    have hlast : (m - 1) + 1 = m := by omega
    simp only [hlast, ↓reduceIte]
    congr 1
    calc
      ∏ x ∈ Finset.range (m - 1),
          (if x + 1 = m then -(6 + ((m + 1 : ℕ) : ℝ) * S (m + 1)) else ((x + 1 : ℕ) : ℝ))
          = ∏ x ∈ Finset.range (m - 1), ((x + 1 : ℕ) : ℝ) := by
            refine Finset.prod_congr rfl ?_
            intro x hx
            rw [Finset.mem_range] at hx
            have hxne : ¬(x + 1 = m) := by omega
            simp [hxne]
      _ = ((m - 1).factorial : ℝ) := prod_range_succ_eq_factorial (m - 1)
  have hsign_sq : (-1 : ℝ) ^ (m - 2) * (-1 : ℝ) ^ (m - 2) = 1 := by
    rw [← mul_pow]; norm_num
  have hsign_shift : (-1 : ℝ) ^ (m - 2) * (-1 : ℝ) = (-1 : ℝ) ^ (m - 1) := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
  rw [hcast, ← hTdet]
  have hT_eq : T.det = (-1 : ℝ) ^ (m - 2) * L.det := by
    rw [hLdet_rel, ← mul_assoc, hsign_sq, one_mul]
  rw [hT_eq, hLdet_val]
  calc
    (-1 : ℝ) ^ (m - 2) * (((m - 1).factorial : ℝ) * -(6 + ((m + 1 : ℕ) : ℝ) * S (m + 1)))
        = ((-1 : ℝ) ^ (m - 2) * (-1 : ℝ)) * ((m - 1).factorial : ℝ) *
            (6 + ((m + 1 : ℕ) : ℝ) * S (m + 1)) := by ring
    _ = (-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) *
          (6 + ((m + 1 : ℕ) : ℝ) * S (m + 1)) := by rw [hsign_shift]

private lemma tendsto_S : Tendsto S atTop (nhds (Real.exp (-1))) := by
  have hsum : HasSum (fun k : ℕ => (-1 : ℝ) ^ k / (k.factorial : ℝ)) (Real.exp (-1)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)
  exact hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private lemma tendsto_inv_sub_nat (c : ℝ) :
    Tendsto (fun n : ℕ => 1 - c / (n : ℝ)) atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.sub h1

private lemma main_proof :
    Tendsto (fun n => (kurepa n : ℝ) / equivalent n) atTop (nhds 1) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (kurepa n : ℝ) / equivalent n =
        (1 / ((1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * (1 - 4 / (n : ℝ)))) *
          ((6 / ((n - 3 : ℕ) : ℝ) + S (n - 3)) / Real.exp (-1)) := by
    filter_upwards [eventually_ge_atTop 7] with n hn
    unfold kurepa equivalent
    have hm : 3 ≤ n - 4 := by omega
    rw [det_original_formula (n - 4) hm]
    have h5 : n - 4 - 1 = n - 5 := by omega
    have h3 : n - 4 + 1 = n - 3 := by omega
    rw [h5, h3]
    have hfac : (n.factorial : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n - 3 : ℕ) : ℝ) * ((n : ℝ) - 4) *
          ((n - 5).factorial : ℝ) := by
      have h0 : n = (n - 5) + 5 := by omega
      have hcast3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hcast3]
      conv_lhs => rw [h0]
      simp only [Nat.factorial_succ]
      push_cast
      have : ((n - 5 : ℕ) : ℝ) = (n : ℝ) - 5 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [this]
      ring
    have hsign : -((-1 : ℝ) ^ n) = (-1 : ℝ) ^ (n - 5) := by
      conv_lhs => rw [show n = (n - 5) + 5 by omega, pow_add]
      norm_num
    rw [hfac, hsign]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hn2 : (n : ℝ) - 2 ≠ 0 := by
      have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hn3 : ((n - 3 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < n - 3 := by omega
      exact_mod_cast this.ne'
    have hn4 : (n : ℝ) - 4 ≠ 0 := by
      have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hfac0 : ((n - 5).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hexp0 : Real.exp (-1) ≠ 0 := Real.exp_ne_zero _
    have hsgn0 : (-1 : ℝ) ^ (n - 5) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hd1 : 1 - 1 / (n : ℝ) ≠ 0 := by
      have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      intro h; field_simp at h; linarith
    have hd2 : 1 - 2 / (n : ℝ) ≠ 0 := by
      have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      intro h; field_simp at h; linarith
    have hd4 : 1 - 4 / (n : ℝ) ≠ 0 := by
      have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      intro h; field_simp at h; linarith
    field_simp
  rw [tendsto_congr' hev]
  have hpart1 :
      Tendsto (fun n : ℕ => 1 / ((1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * (1 - 4 / (n : ℝ))))
        atTop (nhds 1) := by
    have hprod :
        Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * (1 - 4 / (n : ℝ)))
          atTop (nhds 1) := by
      simpa using ((tendsto_inv_sub_nat 1).mul (tendsto_inv_sub_nat 2)).mul (tendsto_inv_sub_nat 4)
    have hdiv := tendsto_const_nhds (x := (1 : ℝ)).div hprod one_ne_zero
    rwa [div_one] at hdiv
  have hsub3 : Tendsto (fun n : ℕ => n - 3) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b + 3, fun n hn => by omega⟩
  have h6 : Tendsto (fun n : ℕ => 6 / ((n - 3 : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hsub3)
  have hS : Tendsto (fun n : ℕ => S (n - 3)) atTop (nhds (Real.exp (-1))) :=
    tendsto_S.comp hsub3
  have hpart2 :
      Tendsto (fun n : ℕ => (6 / ((n - 3 : ℕ) : ℝ) + S (n - 3)) / Real.exp (-1))
        atTop (nhds 1) := by
    have hnum : Tendsto (fun n : ℕ => 6 / ((n - 3 : ℕ) : ℝ) + S (n - 3))
        atTop (nhds (Real.exp (-1))) := by
      simpa using h6.add hS
    simpa [div_self (Real.exp_ne_zero (-1))] using hnum.div_const (Real.exp (-1))
  simpa using hpart1.mul hpart2

end OMA.A236401Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a236401.main :=
  OMA.A236401Proof.main_proof
