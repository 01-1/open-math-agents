import OMAStatements.S_mo_204215

open OMA.S_mo_204215

namespace Mo204215Proof

/-! ### Part 1: `b² = 0` -/

/-- All `n + 2` Hochschild faces unified into a single family indexed by `Fin (n + 2)`. -/
def faceAll {A : Type*} [Mul A] {n : ℕ} (j : Fin (n + 2)) (a : Fin (n + 2) → A) :
    Fin (n + 1) → A :=
  Fin.lastCases (lastFace a) (fun j' => face j' a) j

lemma faceAll_castSucc {A : Type*} [Mul A] {n : ℕ} (j : Fin (n + 1)) (a : Fin (n + 2) → A) :
    faceAll j.castSucc a = face j a := by
  simp [faceAll]

lemma faceAll_last {A : Type*} [Mul A] {n : ℕ} (a : Fin (n + 2) → A) :
    faceAll (Fin.last (n + 1)) a = lastFace a := by
  simp [faceAll]

lemma lastFace_zero {A : Type*} [Mul A] {n : ℕ} (a : Fin (n + 2) → A) :
    lastFace a 0 = a (Fin.last (n + 1)) * a 0 := by
  simp [lastFace]

lemma lastFace_succ {A : Type*} [Mul A] {n : ℕ} (a : Fin (n + 2) → A) (i : Fin n) :
    lastFace a i.succ = a i.succ.castSucc := by
  simp [lastFace]

lemma hochschildCoboundary_eq_sum_faceAll {A M : Type*} [Mul A] [AddCommGroup M] {n : ℕ}
    (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 2) → A) :
    hochschildCoboundary φ a =
      ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • φ (faceAll j a) := by
  rw [Fin.sum_univ_castSucc]
  simp [hochschildCoboundary, faceAll]

lemma face_face {A : Type*} [Semigroup A] {n : ℕ} (i₁ j₀ : Fin (n + 1)) (h : j₀ ≤ i₁)
    (a : Fin (n + 3) → A) :
    face j₀ (face i₁.succ a) = face i₁ (face j₀.castSucc a) := by
  funext m
  simp only [face]
  by_cases hm1 : m < j₀
  · have hm2 : m < i₁ := lt_of_lt_of_le hm1 h
    have hm3 : m.castSucc < i₁.succ := Fin.castSucc_lt_succ_iff.mpr (le_of_lt hm2)
    have hm4 : m.castSucc < j₀.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hm1
    simp [hm1, hm2, hm3, hm4]
  · by_cases hm1e : m = j₀
    · subst hm1e
      by_cases hj : m < i₁
      · have h1 : m.castSucc < i₁.succ := Fin.castSucc_lt_succ_iff.mpr (le_of_lt hj)
        have h2 : m.succ < i₁.succ := Fin.succ_lt_succ_iff.mpr hj
        simp [hj, h1, h2]
      · have heq : m = i₁ := le_antisymm h (le_of_not_gt hj)
        subst heq
        have h1 : m.castSucc < m.succ := Fin.castSucc_lt_succ
        have h5 : ¬ m.succ = m.castSucc := ne_of_gt h1
        have h6 : ¬ m.succ < m.castSucc := not_lt_of_gt h1
        simp [h1, h5, h6, mul_assoc]
    · have hgt : j₀ < m := lt_of_le_of_ne (le_of_not_gt hm1) (Ne.symm hm1e)
      by_cases hm2 : m < i₁
      · have h1 : m.succ < i₁.succ := Fin.succ_lt_succ_iff.mpr hm2
        have h2 : ¬ m.castSucc < j₀.castSucc := not_lt_of_gt (Fin.castSucc_lt_castSucc_iff.mpr hgt)
        have h3 : m.castSucc ≠ j₀.castSucc := ne_of_gt (Fin.castSucc_lt_castSucc_iff.mpr hgt)
        simp [hm1, hm1e, hm2, h1, h2, h3]
      · by_cases hm2e : m = i₁
        · subst hm2e
          have h2 : ¬ m.castSucc < j₀.castSucc := not_lt_of_gt (Fin.castSucc_lt_castSucc_iff.mpr hgt)
          have h3 : m.castSucc ≠ j₀.castSucc := ne_of_gt (Fin.castSucc_lt_castSucc_iff.mpr hgt)
          have h4 : ¬ m.succ < j₀.castSucc := by
            rw [Fin.lt_def] at hgt ⊢; simp only [Fin.val_succ, Fin.val_castSucc]; omega
          have h5 : m.succ ≠ j₀.castSucc := by
            intro hc; have := congrArg Fin.val hc; rw [Fin.lt_def] at hgt
            simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
          simp [hm1, hm1e, h2, h3, h4, h5]
        · have hgt2 : i₁ < m := lt_of_le_of_ne (le_of_not_gt hm2) (Ne.symm hm2e)
          have h1 : ¬ m.succ < i₁.succ := not_lt_of_gt (Fin.succ_lt_succ_iff.mpr hgt2)
          have h2 : m.succ ≠ i₁.succ := ne_of_gt (Fin.succ_lt_succ_iff.mpr hgt2)
          have h3 : ¬ m.succ < j₀.castSucc := by
            rw [Fin.lt_def] at hgt ⊢; simp only [Fin.val_succ, Fin.val_castSucc]; omega
          have h4 : m.succ ≠ j₀.castSucc := by
            intro hc; have := congrArg Fin.val hc; rw [Fin.lt_def] at hgt
            simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
          simp [hm1, hm1e, hm2, hm2e, h1, h2, h3, h4]

lemma face_lastFace {A : Type*} [Semigroup A] {n : ℕ} (j₀ : Fin (n + 1)) (a : Fin (n + 3) → A) :
    face j₀ (lastFace a) = lastFace (face j₀.castSucc a) := by
  funext m
  refine Fin.cases ?_ ?_ m
  · rw [lastFace_zero]
    simp only [face]
    by_cases hj : (0 : Fin (n + 1)) < j₀
    · have hjc : (0 : Fin (n + 2)) < j₀.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hj
      have hlast1 : ¬ Fin.last (n + 1) < j₀.castSucc := not_lt_of_ge (Fin.le_last _)
      have hlast2 : Fin.last (n + 1) ≠ j₀.castSucc := ne_of_gt (Fin.castSucc_lt_last j₀)
      simp [hj, hjc, hlast1, hlast2, lastFace_zero]
    · have hj0 : j₀ = 0 := le_antisymm (le_of_not_gt hj) (Fin.zero_le _)
      subst hj0
      have hlast1 : ¬ Fin.last (n + 1) < (0 : Fin (n + 2)) := not_lt_of_ge (Fin.zero_le _)
      have hlast2 : Fin.last (n + 1) ≠ (0 : Fin (n + 2)) := by
        intro hc; exact absurd (congrArg Fin.val hc) (by simp)
      have h1 : lastFace a (0 : Fin (n + 1)).succ = a 1 := by
        rw [lastFace_succ]; rfl
      simp [hlast1, hlast2, lastFace_zero, mul_assoc]
      change a (Fin.last (n + 2)) * (a 0 * lastFace a (0 : Fin (n + 1)).succ) =
        a (Fin.last (n + 2)) * (a 0 * a 1)
      rw [h1]
  · intro r
    rw [lastFace_succ]
    simp only [face]
    by_cases hr1 : r.succ < j₀
    · have hrc : r.succ.castSucc < j₀.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hr1
      have h1 : r.succ.castSucc = r.castSucc.succ := rfl
      simp only [hr1, hrc, ↓reduceIte]
      rw [h1, lastFace_succ]
    · by_cases hr1e : r.succ = j₀
      · have hrc : ¬ r.succ.castSucc < j₀.castSucc := by rw [hr1e]; exact lt_irrefl _
        have hrce : r.succ.castSucc = j₀.castSucc := by rw [hr1e]
        have h1 : r.succ.castSucc = r.castSucc.succ := rfl
        rw [if_neg hr1, if_pos hr1e, if_neg hrc, if_pos hrce]
        rw [h1, lastFace_succ, lastFace_succ]
        rfl
      · have hgt : j₀ < r.succ := lt_of_le_of_ne (le_of_not_gt hr1) (Ne.symm hr1e)
        have hrc : ¬ r.succ.castSucc < j₀.castSucc :=
          not_lt_of_gt (Fin.castSucc_lt_castSucc_iff.mpr hgt)
        have hrce : r.succ.castSucc ≠ j₀.castSucc :=
          ne_of_gt (Fin.castSucc_lt_castSucc_iff.mpr hgt)
        simp only [hr1, hr1e, hrc, hrce, ↓reduceIte]
        rw [lastFace_succ]
        rfl

lemma lastFace_lastFace {A : Type*} [Semigroup A] {n : ℕ} (a : Fin (n + 3) → A) :
    lastFace (lastFace a) = lastFace (face (Fin.last (n + 1)) a) := by
  funext m
  refine Fin.cases ?_ ?_ m
  · rw [lastFace_zero, lastFace_zero]
    have hlast_eq : Fin.last (n + 1) = (Fin.last n).succ := rfl
    rw [hlast_eq, lastFace_succ, lastFace_zero]
    simp only [face]
    have h0 : (0 : Fin (n + 2)) < Fin.last (n + 1) := by
      rw [Fin.lt_def]; simp
    simp [h0, mul_assoc]
  · intro r
    rw [lastFace_succ, lastFace_succ]
    have h1 : r.succ.castSucc = r.castSucc.succ := rfl
    rw [h1, lastFace_succ]
    simp only [face]
    have hlt : r.castSucc.succ < Fin.last (n + 1) := by
      rw [← h1]; exact Fin.castSucc_lt_last r.succ
    simp [hlt]

lemma faceAll_faceAll {A : Type*} [Semigroup A] {n : ℕ} (i : Fin (n + 3)) (j : Fin (n + 2))
    (h : j.castSucc < i) (a : Fin (n + 3) → A) :
    faceAll j (faceAll i a) =
      faceAll (i.pred (Fin.ne_zero_of_lt h)) (faceAll j.castSucc a) := by
  refine Fin.lastCases ?_ ?_ i h
  · intro h
    rw [faceAll_last]
    have hpred : (Fin.last (n + 2)).pred (Fin.ne_zero_of_lt h) = Fin.last (n + 1) := by
      ext; simp
    rw [hpred, faceAll_last]
    refine Fin.lastCases ?_ ?_ j
    · rw [faceAll_last, faceAll_castSucc]
      exact lastFace_lastFace a
    · intro j₀
      rw [faceAll_castSucc, faceAll_castSucc]
      exact face_lastFace j₀ a
  · intro i₀ h
    rw [faceAll_castSucc]
    refine Fin.lastCases ?_ ?_ j h
    · intro h
      rw [Fin.lt_def] at h
      simp only [Fin.val_castSucc, Fin.val_last] at h
      omega
    · intro j₀ h
      rw [faceAll_castSucc, faceAll_castSucc]
      have hi0 : i₀ ≠ 0 := by
        intro hc; subst hc
        rw [Fin.lt_def] at h; simp only [Fin.val_castSucc, Fin.val_zero] at h; omega
      have hpred : i₀.castSucc.pred (Fin.ne_zero_of_lt h) = (i₀.pred hi0).castSucc := by
        ext; simp
      rw [hpred, faceAll_castSucc]
      have hle : j₀ ≤ i₀.pred hi0 := by
        rw [Fin.le_def]; rw [Fin.lt_def] at h
        simp only [Fin.val_pred, Fin.val_castSucc] at h ⊢; omega
      have heq : (i₀.pred hi0).succ = i₀ := Fin.succ_pred i₀ hi0
      conv_lhs => rw [← heq]
      exact face_face (i₀.pred hi0) j₀ hle a

lemma hochschildCoboundary_sq {A M : Type*} [Semigroup A] [AddCommGroup M] {n : ℕ}
    (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 3) → A) :
    hochschildCoboundary (hochschildCoboundary φ) a = 0 := by
  rw [hochschildCoboundary_eq_sum_faceAll]
  simp_rw [hochschildCoboundary_eq_sum_faceAll, Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Fintype.sum_prod_type']
  let S : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter (fun p => p.2.castSucc < p.1)
  let T : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter (fun p => ¬ p.2.castSucc < p.1)
  have hsplit :
      (∑ p : Fin (n + 3) × Fin (n + 2),
        ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) • φ (faceAll p.2 (faceAll p.1 a))) =
      (∑ p ∈ S, ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) • φ (faceAll p.2 (faceAll p.1 a))) +
      (∑ p ∈ T, ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) • φ (faceAll p.2 (faceAll p.1 a))) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  rw [hsplit]
  have hT :
      (∑ p ∈ T, ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) • φ (faceAll p.2 (faceAll p.1 a))) =
      ∑ p ∈ S,
        ((-1 : ℤ) ^ ((p.2.castSucc : ℕ) + ((p.1.val - 1) : ℕ))) •
          φ (faceAll p.2 (faceAll p.1 a)) := by
    refine (Finset.sum_bij
      (fun (p : Fin (n + 3) × Fin (n + 2)) (hp : p ∈ S) =>
        (p.2.castSucc, p.1.pred (Fin.ne_zero_of_lt (Finset.mem_filter.mp hp).2)))
      ?_ ?_ ?_ ?_).symm
    · intro p hp
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt := (Finset.mem_filter.mp hp).2
      rw [Fin.lt_def] at hlt ⊢
      simp only [Fin.val_castSucc, Fin.val_pred] at hlt ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt₁ := (Finset.mem_filter.mp hp₁).2
      have hlt₂ := (Finset.mem_filter.mp hp₂).2
      have h1 : p₁.2 = p₂.2 := Fin.castSucc_injective _ (congrArg Prod.fst heq)
      have h2 : p₁.1 = p₂.1 := by
        have hp := congrArg Prod.snd heq
        ext; have := congrArg Fin.val hp; rw [Fin.lt_def] at hlt₁ hlt₂
        simp only [Fin.val_pred, Fin.val_castSucc] at this hlt₁ hlt₂; omega
      exact Prod.ext h2 h1
    · intro q hq
      have hle : q.1 ≤ q.2.castSucc := le_of_not_gt (Finset.mem_filter.mp hq).2
      have hne : q.1 ≠ Fin.last (n + 2) := by
        intro hc; rw [hc, Fin.le_def] at hle
        simp only [Fin.val_last, Fin.val_castSucc] at hle; omega
      refine ⟨(q.2.succ, q.1.castPred hne), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fin.lt_def]; rw [Fin.le_def] at hle
        have hcp : ((q.1.castPred hne) : ℕ) = (q.1 : ℕ) := rfl
        simp only [Fin.val_castSucc, hcp, Fin.val_succ] at hle ⊢; omega
      · ext <;> simp
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      rw [← faceAll_faceAll p.1 p.2 hlt a]
      rfl
  rw [hT, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero ?_
  intro p hp
  have hlt := (Finset.mem_filter.mp hp).2
  rw [Fin.lt_def] at hlt
  simp only [Fin.val_castSucc] at hlt
  have hexp : (p.1 : ℕ) + (p.2 : ℕ) = ((p.2.castSucc : ℕ) + ((p.1 : ℕ) - 1)) + 1 := by
    simp; omega
  rw [hexp, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]

/-! ### Part 2: Permutation building blocks `insertLast` and `liftLast` -/

/-- The permutation of `Fin (n + 1)` sending `Fin.last n ↦ m` and `j.castSucc ↦ m.succAbove j`. -/
def insertLast {n : ℕ} (m : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases m m.succAbove
  invFun := Fin.succAboveCases m (Fin.last n) Fin.castSucc
  left_inv := by
    intro x
    refine Fin.lastCases ?_ ?_ x <;> simp
  right_inv := by
    intro y
    refine Fin.succAboveCases m ?_ ?_ y <;> simp

@[simp] lemma insertLast_last {n : ℕ} (m : Fin (n + 1)) :
    insertLast m (Fin.last n) = m := by
  simp [insertLast]

@[simp] lemma insertLast_castSucc {n : ℕ} (m : Fin (n + 1)) (j : Fin n) :
    insertLast m j.castSucc = m.succAbove j := by
  simp [insertLast]

@[simp] lemma insertLast_symm_self {n : ℕ} (m : Fin (n + 1)) :
    (insertLast m).symm m = Fin.last n := by
  simp [insertLast]

@[simp] lemma insertLast_inv_self {n : ℕ} (m : Fin (n + 1)) :
    (insertLast m)⁻¹ m = Fin.last n :=
  insertLast_symm_self m

@[simp] lemma insertLast_symm_succAbove {n : ℕ} (m : Fin (n + 1)) (j : Fin n) :
    (insertLast m).symm (m.succAbove j) = j.castSucc := by
  simp [insertLast]

@[simp] lemma insertLast_inv_succAbove {n : ℕ} (m : Fin (n + 1)) (j : Fin n) :
    (insertLast m)⁻¹ (m.succAbove j) = j.castSucc :=
  insertLast_symm_succAbove m j

lemma insertLast_last_eq_one {n : ℕ} : insertLast (Fin.last n) = 1 := by
  ext x
  refine Fin.lastCases ?_ ?_ x
  · simp
  · intro j
    simp [Fin.succAbove_last]

lemma insertLast_castSucc_eq_swap_mul {n : ℕ} (m : Fin n) :
    insertLast m.castSucc = Equiv.swap m.castSucc m.succ * insertLast m.succ := by
  ext x
  refine Fin.lastCases ?_ ?_ x
  · simp
  · intro j
    simp only [insertLast_castSucc, Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases h1 : j < m
    · have h2 : j.castSucc < m.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h1
      have h3 : j.castSucc < m.succ := Fin.castSucc_lt_succ_iff.mpr (le_of_lt h1)
      rw [Fin.succAbove_of_castSucc_lt _ _ h2, Fin.succAbove_of_castSucc_lt _ _ h3]
      rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt h2) (ne_of_lt h3)]
    · by_cases h1e : j = m
      · subst h1e
        rw [Fin.succAbove_castSucc_self, Fin.succAbove_succ_self, Equiv.swap_apply_left]
      · have hgt : m < j := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h1e)
        have h2 : m.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr (le_of_lt hgt)
        have h3 : m.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
        rw [Fin.succAbove_of_le_castSucc _ _ h2, Fin.succAbove_of_le_castSucc _ _ h3]
        have hne1 : j.succ ≠ m.castSucc := by
          intro hc; have := congrArg Fin.val hc; rw [Fin.lt_def] at hgt
          simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
        have hne2 : j.succ ≠ m.succ := ne_of_gt (Fin.succ_lt_succ_iff.mpr hgt)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]

lemma sign_insertLast {n : ℕ} (m : Fin (n + 1)) :
    Equiv.Perm.sign (insertLast m) = (-1 : ℤˣ) ^ (n - (m : ℕ)) := by
  suffices ∀ d : ℕ, ∀ m : Fin (n + 1), n - (m : ℕ) = d →
      Equiv.Perm.sign (insertLast m) = (-1 : ℤˣ) ^ d from this (n - m) m rfl
  intro d
  induction d with
  | zero =>
    intro m hm
    have hml : m = Fin.last n := by ext; simp; omega
    subst hml
    rw [insertLast_last_eq_one, map_one, pow_zero]
  | succ d ih =>
    intro m hm
    have hlt : (m : ℕ) < n := by omega
    let m' : Fin n := ⟨m, hlt⟩
    have hmeq : m = m'.castSucc := by ext; rfl
    rw [hmeq, insertLast_castSucc_eq_swap_mul, map_mul]
    have hne : m'.castSucc ≠ m'.succ := ne_of_lt Fin.castSucc_lt_succ
    rw [Equiv.Perm.sign_swap hne]
    have hnext : n - (m'.succ : ℕ) = d := by simp [m']; omega
    rw [ih m'.succ hnext, pow_succ']

@[simp] lemma insertLast_zero_castSucc {n : ℕ} (j : Fin n) :
    insertLast (0 : Fin (n + 1)) j.castSucc = j.succ := by
  simp

@[simp] lemma insertLast_zero_symm_succ {n : ℕ} (j : Fin n) :
    (insertLast (0 : Fin (n + 1))).symm j.succ = j.castSucc := by
  have h : (0 : Fin (n + 1)).succAbove j = j.succ := congrFun Fin.succAbove_zero j
  rw [← h, insertLast_symm_succAbove]

@[simp] lemma insertLast_zero_inv_succ {n : ℕ} (j : Fin n) :
    (insertLast (0 : Fin (n + 1)))⁻¹ j.succ = j.castSucc :=
  insertLast_zero_symm_succ j

lemma int_units_pow_val (m : ℕ) : (((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) = (-1 : ℤ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => simp [pow_succ, ih]

lemma int_units_inv_val (u : ℤˣ) : ((u⁻¹ : ℤˣ) : ℤ) = (u : ℤ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

/-- Extend `σ : Equiv.Perm (Fin n)` to `Equiv.Perm (Fin (n + 1))` by fixing `Fin.last n`. -/
def liftLast {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun j => (σ j).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun j => (σ.symm j).castSucc)
  left_inv := by
    intro x
    refine Fin.lastCases ?_ ?_ x <;> simp
  right_inv := by
    intro x
    refine Fin.lastCases ?_ ?_ x <;> simp

@[simp] lemma liftLast_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    liftLast σ (Fin.last n) = Fin.last n := by
  simp [liftLast]

@[simp] lemma liftLast_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    liftLast σ j.castSucc = (σ j).castSucc := by
  simp [liftLast]

lemma liftLast_one {n : ℕ} : liftLast (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x; refine Fin.lastCases ?_ ?_ x <;> simp

lemma liftLast_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    liftLast (σ * τ) = liftLast σ * liftLast τ := by
  ext x; refine Fin.lastCases ?_ ?_ x <;> simp

lemma liftLast_swap {n : ℕ} (i j : Fin n) :
    liftLast (Equiv.swap i j) = Equiv.swap i.castSucc j.castSucc := by
  ext x
  refine Fin.lastCases ?_ ?_ x
  · rw [liftLast_last]
    rw [Equiv.swap_apply_of_ne_of_ne
      (ne_of_gt (Fin.castSucc_lt_last i)) (ne_of_gt (Fin.castSucc_lt_last j))]
  · intro k
    rw [liftLast_castSucc]
    by_cases h1 : k = i
    · subst h1; simp
    · by_cases h2 : k = j
      · subst h2; simp
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
            Equiv.swap_apply_of_ne_of_ne
              (fun hc => h1 (Fin.castSucc_injective _ hc))
              (fun hc => h2 (Fin.castSucc_injective _ hc))]

lemma liftLast_injective {n : ℕ} : Function.Injective (@liftLast n) := by
  intro σ₁ σ₂ h
  ext j
  have h1 := congrArg (fun p : Equiv.Perm (Fin (n + 1)) => p j.castSucc) h
  simp only [liftLast_castSucc] at h1
  exact congrArg Fin.val (Fin.castSucc_injective _ h1)

lemma sign_liftLast {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (liftLast σ) = Equiv.Perm.sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rw [liftLast_one, map_one, map_one]
  | swap_mul f x y hxy ih =>
    rw [liftLast_mul, liftLast_swap, map_mul, map_mul, ih,
        Equiv.Perm.sign_swap hxy,
        Equiv.Perm.sign_swap (fun hc => hxy (Fin.castSucc_injective _ hc))]

lemma exists_liftLast_of_fix_last {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1)))
    (hρ : ρ (Fin.last n) = Fin.last n) :
    ∃ σ : Equiv.Perm (Fin n), liftLast σ = ρ := by
  have hne : ∀ j : Fin n, ρ j.castSucc ≠ Fin.last n := by
    intro j hc
    have := ρ.injective (hc.trans hρ.symm)
    exact absurd this (ne_of_lt (Fin.castSucc_lt_last j))
  have hρ_symm : ρ.symm (Fin.last n) = Fin.last n :=
    (Equiv.symm_apply_eq ρ).mpr hρ.symm
  have hne_symm : ∀ j : Fin n, ρ.symm j.castSucc ≠ Fin.last n := by
    intro j hc
    have := ρ.symm.injective (hc.trans hρ_symm.symm)
    exact absurd this (ne_of_lt (Fin.castSucc_lt_last j))
  refine ⟨⟨fun j => (ρ j.castSucc).castPred (hne j),
           fun j => (ρ.symm j.castSucc).castPred (hne_symm j), ?_, ?_⟩, ?_⟩
  · intro j; apply Fin.castSucc_injective; simp
  · intro j; apply Fin.castSucc_injective; simp
  · ext x
    refine Fin.lastCases ?_ ?_ x
    · simp [hρ]
    · intro j; simp

/-! ### Part 3: Commutation of `face` / `lastFace` with `permTail` -/

lemma face_succ_permTail_swap {A : Type*} [CommSemigroup A] {n : ℕ}
    (k : Fin n) (τ : Equiv.Perm (Fin (n + 1))) (a : Fin (n + 2) → A) :
    face k.succ (permTail (τ * Equiv.swap k.castSucc k.succ) a) =
      face k.succ (permTail τ a) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [face, permTail]
  · intro j
    simp only [face, permTail]
    by_cases h1 : j < k
    · have h1s : j.succ < k.succ := Fin.succ_lt_succ_iff.mpr h1
      have hne1 : j.castSucc ≠ k.castSucc := ne_of_lt (Fin.castSucc_lt_castSucc_iff.mpr h1)
      have hne2 : j.castSucc ≠ k.succ := ne_of_lt (Fin.castSucc_lt_succ_iff.mpr (le_of_lt h1))
      simp only [h1s, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply]
      have hcs : j.succ.castSucc = j.castSucc.succ := rfl
      rw [hcs, Fin.cons_succ, Fin.cons_succ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · by_cases h1e : j = k
      · subst h1e
        simp only [lt_irrefl, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply]
        have hcs : j.succ.castSucc = j.castSucc.succ := rfl
        rw [hcs, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ,
            Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]
      · have hgt : k < j := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h1e)
        have hns : ¬ j.succ < k.succ := not_lt_of_gt (Fin.succ_lt_succ_iff.mpr hgt)
        have hne : j.succ ≠ k.succ := ne_of_gt (Fin.succ_lt_succ_iff.mpr hgt)
        have hne1 : j.succ ≠ k.castSucc := by
          intro hc; have := congrArg Fin.val hc; rw [Fin.lt_def] at hgt
          simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
        simp only [hns, hne, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply]
        rw [Fin.cons_succ, Fin.cons_succ, Equiv.swap_apply_of_ne_of_ne hne1 hne]

lemma lastFace_permTail_cycle {A : Type*} [CommSemigroup A] {n : ℕ}
    (τ : Equiv.Perm (Fin (n + 1))) (a : Fin (n + 2) → A) :
    lastFace (permTail (τ * insertLast 0) a) = face 0 (permTail τ a) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rw [lastFace_zero]
    simp only [face, permTail, lt_irrefl, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply]
    have hlast : Fin.last (n + 1) = (Fin.last n).succ := rfl
    have h0 : (0 : Fin (n + 1)).castSucc = 0 := rfl
    rw [hlast, h0, Fin.cons_succ, Fin.cons_zero, Fin.cons_zero, Fin.cons_succ,
        insertLast_last, mul_comm]
  · intro j
    rw [lastFace_succ]
    simp only [face, permTail, Equiv.Perm.coe_mul, Function.comp_apply]
    have hns : ¬ j.succ < 0 := not_lt_of_ge (Fin.zero_le _)
    have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
    have hcs : j.succ.castSucc = j.castSucc.succ := rfl
    simp only [hns, hne, ↓reduceIte]
    rw [hcs, Fin.cons_succ, Fin.cons_succ, insertLast_zero_castSucc]

/-! ### Part 4: `invAsc` difference lemmas -/

lemma invAsc_sub_swap {n : ℕ} (k : Fin n) (τ : Equiv.Perm (Fin (n + 1)))
    (hlt : τ k.castSucc < τ k.succ) :
    (invAsc τ : ℤ) - (invAsc (τ * Equiv.swap k.castSucc k.succ) : ℤ) =
      if ∃ r : Fin n, τ k.castSucc = r.castSucc ∧ τ k.succ = r.succ then 1 else 0 := by
  let τ' := τ * Equiv.swap k.castSucc k.succ
  let A := Finset.univ.filter (fun r : Fin n => τ.symm r.castSucc < τ.symm r.succ)
  let B := Finset.univ.filter (fun r : Fin n => τ'.symm r.castSucc < τ'.symm r.succ)
  change (A.card : ℤ) - (B.card : ℤ) = _
  have hsymm : ∀ x : Fin (n + 1), τ'.symm x = Equiv.swap k.castSucc k.succ (τ.symm x) := by
    intro x
    change (Equiv.swap k.castSucc k.succ * τ.symm) x = _
    rfl
  have hswap_lt : ∀ u v : Fin (n + 1), u ≠ v →
      (Equiv.swap k.castSucc k.succ u < Equiv.swap k.castSucc k.succ v ↔
        if u = k.castSucc ∧ v = k.succ then False
        else if u = k.succ ∧ v = k.castSucc then True
        else u < v) := by
    intro u v huv
    have hks : k.castSucc < k.succ := Fin.castSucc_lt_succ
    by_cases hu1 : u = k.castSucc
    · subst hu1
      by_cases hv2 : v = k.succ
      · subst hv2
        simp [not_lt_of_ge (le_of_lt hks)]
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne huv.symm hv2]
        simp only [true_and, hv2, ↓reduceIte, ne_of_lt hks, false_and]
        have h1 : (v : ℕ) ≠ (k : ℕ) := fun hc => huv (by ext; simpa using hc.symm)
        have h2 : (v : ℕ) ≠ (k : ℕ) + 1 := fun hc => hv2 (by ext; simpa using hc)
        simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega
    · by_cases hu2 : u = k.succ
      · subst hu2
        by_cases hv1 : v = k.castSucc
        · subst hv1; simp [hks, ne_of_gt hks]
        · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hv1 huv.symm]
          simp only [hu1, false_and, ↓reduceIte, true_and, hv1]
          have h1 : (v : ℕ) ≠ (k : ℕ) := fun hc => hv1 (by ext; simpa using hc)
          have h2 : (v : ℕ) ≠ (k : ℕ) + 1 := fun hc => huv (by ext; simpa using hc.symm)
          simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hu1 hu2]
        have hu1' : (u : ℕ) ≠ (k : ℕ) := fun hc => hu1 (by ext; simpa using hc)
        have hu2' : (u : ℕ) ≠ (k : ℕ) + 1 := fun hc => hu2 (by ext; simpa using hc)
        by_cases hv1 : v = k.castSucc
        · subst hv1
          rw [Equiv.swap_apply_left]
          simp only [hu1, false_and, ↓reduceIte, hu2]
          simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega
        · by_cases hv2 : v = k.succ
          · subst hv2
            rw [Equiv.swap_apply_right]
            simp only [hu1, false_and, ↓reduceIte, hu2]
            simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hv1 hv2]
            simp [hu1, hu2]
  have hiff : ∀ r : Fin n,
      (r ∈ B ↔ if τ k.castSucc = r.castSucc ∧ τ k.succ = r.succ then False else r ∈ A) := by
    intro r
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, hsymm]
    have hne : τ.symm r.castSucc ≠ τ.symm r.succ :=
      fun hc => ne_of_lt Fin.castSucc_lt_succ (τ.symm.injective hc)
    rw [hswap_lt _ _ hne]
    have h1 : (τ.symm r.castSucc = k.castSucc ∧ τ.symm r.succ = k.succ) ↔
        (τ k.castSucc = r.castSucc ∧ τ k.succ = r.succ) := by
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by rw [← h1]; simp, by rw [← h2]; simp⟩
    have h2 : ¬ (τ.symm r.castSucc = k.succ ∧ τ.symm r.succ = k.castSucc) := by
      rintro ⟨ha, hb⟩
      have ha' : τ k.succ = r.castSucc := by rw [← ha]; simp
      have hb' : τ k.castSucc = r.succ := by rw [← hb]; simp
      rw [ha', hb'] at hlt
      exact not_lt_of_gt Fin.castSucc_lt_succ hlt
    simp [h1, h2]
  split_ifs with hex
  · rcases hex with ⟨r₀, hr1, hr2⟩
    have hr₀A : r₀ ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hr1, ← hr2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact Fin.castSucc_lt_succ
    have hr₀B : r₀ ∉ B := by
      rw [hiff]
      simp [hr1, hr2]
    have hAB : A = insert r₀ B := by
      ext r
      rw [Finset.mem_insert, hiff]
      by_cases hr : r = r₀
      · subst hr; simp [hr1, hr2, hr₀A]
      · have hne : ¬ (τ k.castSucc = r.castSucc ∧ τ k.succ = r.succ) := by
          rintro ⟨ha, _⟩
          exact hr (Fin.castSucc_injective _ (ha.symm.trans hr1))
        simp [hr, hne]
    rw [hAB, Finset.card_insert_of_notMem hr₀B]
    omega
  · have hAB : A = B := by
      ext r
      rw [hiff]
      have hne : ¬ (τ k.castSucc = r.castSucc ∧ τ k.succ = r.succ) :=
        fun h => hex ⟨r, h⟩
      simp [hne]
    rw [hAB, sub_self]

lemma invAsc_sub_cycle {n : ℕ} (τ : Equiv.Perm (Fin (n + 2))) :
    (invAsc τ : ℤ) - (invAsc (τ * insertLast 0) : ℤ) =
      if τ 0 = 0 then 1 else if τ 0 = Fin.last (n + 1) then -1 else 0 := by
  let τ' := τ * insertLast 0
  let A := Finset.univ.filter (fun r : Fin (n + 1) => τ.symm r.castSucc < τ.symm r.succ)
  let B := Finset.univ.filter (fun r : Fin (n + 1) => τ'.symm r.castSucc < τ'.symm r.succ)
  change (A.card : ℤ) - (B.card : ℤ) = _
  have hsymm : ∀ x : Fin (n + 2), τ'.symm x = (insertLast 0).symm (τ.symm x) := by
    intro x
    change ((insertLast (0 : Fin (n + 2)))⁻¹ * τ⁻¹) x = _
    rfl
  have hcyc_lt : ∀ u v : Fin (n + 2), u ≠ v →
      ((insertLast 0).symm u < (insertLast 0).symm v ↔
        if u = 0 then False
        else if v = 0 then True
        else u < v) := by
    intro u v huv
    refine Fin.cases ?_ ?_ u huv
    · intro _
      simp [insertLast_symm_self, not_lt_of_ge (Fin.le_last _)]
    · intro u' huv
      refine Fin.cases ?_ ?_ v huv
      · intro _
        simp [insertLast_symm_self, insertLast_zero_symm_succ, Fin.castSucc_lt_last]
      · intro v' _
        simp [insertLast_zero_symm_succ]
  have hiff : ∀ r : Fin (n + 1),
      (r ∈ B ↔ if τ 0 = r.castSucc then False else if τ 0 = r.succ then True else r ∈ A) := by
    intro r
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, hsymm]
    have hne : τ.symm r.castSucc ≠ τ.symm r.succ :=
      fun hc => ne_of_lt Fin.castSucc_lt_succ (τ.symm.injective hc)
    rw [hcyc_lt _ _ hne]
    have h1 : (τ.symm r.castSucc = 0) ↔ (τ 0 = r.castSucc) :=
      ⟨fun h => by rw [← h]; simp, fun h => by rw [← h]; simp⟩
    have h2 : (τ.symm r.succ = 0) ↔ (τ 0 = r.succ) :=
      ⟨fun h => by rw [← h]; simp, fun h => by rw [← h]; simp⟩
    simp [h1, h2]
  split_ifs with h0 hlast
  · have h0A : (0 : Fin (n + 1)) ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      have h0c : (0 : Fin (n + 1)).castSucc = 0 := rfl
      rw [h0c, ← h0, Equiv.symm_apply_apply]
      exact Fin.pos_of_ne_zero (fun hc => by
        have := congrArg τ hc
        rw [Equiv.apply_symm_apply, h0] at this
        exact Fin.succ_ne_zero _ this)
    have h0B : (0 : Fin (n + 1)) ∉ B := by
      rw [hiff]; simp [h0]
    have hAB : A = insert 0 B := by
      ext r
      rw [Finset.mem_insert, hiff]
      by_cases hr : r = 0
      · subst hr; simp [h0, h0A]
      · have hne1 : τ 0 ≠ r.castSucc := by
          rw [h0]; intro hc; exact hr (by ext; simpa using congrArg Fin.val hc.symm)
        have hne2 : τ 0 ≠ r.succ := by rw [h0]; exact (Fin.succ_ne_zero r).symm
        simp [hr, hne1, hne2]
    rw [hAB, Finset.card_insert_of_notMem h0B]
    omega
  · have hlA : Fin.last n ∉ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      have hls : (Fin.last n).succ = Fin.last (n + 1) := rfl
      rw [hls, ← hlast, Equiv.symm_apply_apply]
      exact Fin.zero_le _
    have hne1_last : τ 0 ≠ (Fin.last n).castSucc := by
      rw [hlast]; exact ne_of_gt (Fin.castSucc_lt_last _)
    have heq2_last : τ 0 = (Fin.last n).succ := hlast
    have hBA : B = insert (Fin.last n) A := by
      ext r
      rw [Finset.mem_insert, hiff]
      by_cases hr : r = Fin.last n
      · subst hr
        rw [if_neg hne1_last, if_pos heq2_last]
        simp
      · have hne1 : τ 0 ≠ r.castSucc := by
          rw [hlast]; exact ne_of_gt (Fin.castSucc_lt_last r)
        have hne2 : τ 0 ≠ r.succ := by
          rw [hlast]
          intro hc
          exact hr (Fin.succ_injective _ hc.symm)
        simp [hr, hne1, hne2]
    rw [hBA, Finset.card_insert_of_notMem hlA]
    omega
  · let r₀ : Fin (n + 1) := (τ 0).pred h0
    let r₁ : Fin (n + 1) := (τ 0).castPred hlast
    have hr₀ : r₀.succ = τ 0 := Fin.succ_pred (τ 0) h0
    have hr₁ : r₁.castSucc = τ 0 := Fin.castSucc_castPred (τ 0) hlast
    have hr₁A : r₁ ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hr₁, Equiv.symm_apply_apply]
      exact Fin.pos_of_ne_zero (fun hc => by
        have := congrArg τ hc
        rw [Equiv.apply_symm_apply] at this
        exact ne_of_lt Fin.castSucc_lt_succ (hr₁.trans this.symm))
    have hr₀B : r₀ ∈ B := by
      rw [hiff]
      have hne1 : τ 0 ≠ r₀.castSucc := by
        rw [← hr₀]; exact ne_of_gt Fin.castSucc_lt_succ
      rw [if_neg hne1, if_pos hr₀.symm]
      trivial
    have herase : A.erase r₁ = B.erase r₀ := by
      ext r
      rw [Finset.mem_erase, Finset.mem_erase, hiff]
      by_cases hrr₁ : r = r₁
      · subst hrr₁; simp [hr₁]
      · by_cases hrr₀ : r = r₀
        · subst hrr₀
          have : r₀ ∉ A := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hr₀, Equiv.symm_apply_apply, not_lt]
            exact Fin.zero_le _
          simp [this]
        · have hne1 : τ 0 ≠ r.castSucc := by
            rw [← hr₁]; intro hc; exact hrr₁ (Fin.castSucc_injective _ hc.symm)
          have hne2 : τ 0 ≠ r.succ := by
            rw [← hr₀]; intro hc; exact hrr₀ (Fin.succ_injective _ hc.symm)
          simp [hrr₁, hrr₀, hne1, hne2]
    have hcardA := Finset.card_erase_add_one hr₁A
    have hcardB := Finset.card_erase_add_one hr₀B
    rw [herase] at hcardA
    omega

/-! ### Part 5: Explicit bijections for interior and boundary terms -/

/-- The interior bijection: given `r : Fin n` and `σ : Equiv.Perm (Fin n)`, produces a
permutation `τ : Equiv.Perm (Fin (n + 1))` placing `(r, r + 1)` adjacently at `(k, k + 1)`
where `k = σ.symm r`. -/
def expandPerm {n : ℕ} (r : Fin n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  insertLast r.succ * liftLast σ * (insertLast (σ.symm r).succ)⁻¹

lemma expandPerm_apply_succ {n : ℕ} (r : Fin n) (σ : Equiv.Perm (Fin n)) :
    expandPerm r σ (σ.symm r).succ = r.succ := by
  simp [expandPerm]

lemma expandPerm_apply_succAbove {n : ℕ} (r : Fin n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    expandPerm r σ ((σ.symm r).succ.succAbove j) = r.succ.succAbove (σ j) := by
  simp [expandPerm]

lemma expandPerm_apply_castSucc {n : ℕ} (r : Fin n) (σ : Equiv.Perm (Fin n)) :
    expandPerm r σ (σ.symm r).castSucc = r.castSucc := by
  have h1 : (σ.symm r).succ.succAbove (σ.symm r) = (σ.symm r).castSucc :=
    Fin.succAbove_succ_self (σ.symm r)
  have h2 : r.succ.succAbove r = r.castSucc := Fin.succAbove_succ_self r
  rw [← h1, expandPerm_apply_succAbove, Equiv.apply_symm_apply, h2]

lemma sign_expandPerm {n : ℕ} (r : Fin n) (σ : Equiv.Perm (Fin n)) :
    ((-1 : ℤ) ^ (((σ.symm r).succ : Fin (n + 1)) : ℕ)) *
      (Equiv.Perm.sign (expandPerm r σ) : ℤ) =
    ((-1 : ℤ) ^ ((r.succ : Fin (n + 1)) : ℕ)) * (Equiv.Perm.sign σ : ℤ) := by
  simp only [expandPerm, map_mul, map_inv, sign_insertLast, sign_liftLast,
    Units.val_mul, int_units_inv_val, int_units_pow_val]
  set a : ℕ := ((σ.symm r).succ : ℕ)
  set b : ℕ := (r.succ : ℕ)
  have ha : a ≤ n := by dsimp [a]; omega
  have hb : b ≤ n := by dsimp [b]; omega
  have hparity : a + (n - b) + (n - a) = b + 2 * (n - b) := by omega
  calc
    (-1 : ℤ) ^ a * ((-1 : ℤ) ^ (n - b) * (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ (n - a))
      = (-1 : ℤ) ^ (a + (n - b) + (n - a)) * (Equiv.Perm.sign σ : ℤ) := by
        rw [pow_add, pow_add]; ring
    _ = (-1 : ℤ) ^ (b + 2 * (n - b)) * (Equiv.Perm.sign σ : ℤ) := by
        rw [hparity]
    _ = (-1 : ℤ) ^ b * (Equiv.Perm.sign σ : ℤ) := by
        rw [pow_add, pow_mul]; norm_num

lemma face_expandPerm {A : Type*} [Mul A] {n : ℕ} (r : Fin n) (σ : Equiv.Perm (Fin n))
    (a : Fin (n + 2) → A) :
    face (σ.symm r).succ (permTail (expandPerm r σ) a) = permTail σ (face r.succ a) := by
  set k := σ.symm r with hk_def
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [face, permTail]
  · intro j
    change face k.succ (permTail (expandPerm r σ) a) j.succ = face r.succ a (σ j).succ
    simp only [face, permTail]
    by_cases h1 : j < k
    · have h1s : j.succ < k.succ := Fin.succ_lt_succ_iff.mpr h1
      have hne : σ j ≠ r := by
        intro hc; exact ne_of_lt h1 (by rw [hk_def, ← hc, Equiv.symm_apply_apply])
      have hcs : j.succ.castSucc = j.castSucc.succ := rfl
      have hsa : k.succ.succAbove j = j.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr (le_of_lt h1))
      simp only [h1s, ↓reduceIte]
      rw [hcs, Fin.cons_succ, ← hsa, hk_def, expandPerm_apply_succAbove]
      by_cases hσ : σ j < r
      · have hσs : (σ j).succ < r.succ := Fin.succ_lt_succ_iff.mpr hσ
        have hs2 : r.succ.succAbove (σ j) = (σ j).castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr (le_of_lt hσ))
        simp only [hσs, ↓reduceIte, hs2]; rfl
      · have hgt : r < σ j := lt_of_le_of_ne (le_of_not_gt hσ) hne.symm
        have hns : ¬ (σ j).succ < r.succ := not_lt_of_gt (Fin.succ_lt_succ_iff.mpr hgt)
        have hne' : (σ j).succ ≠ r.succ := ne_of_gt (Fin.succ_lt_succ_iff.mpr hgt)
        have hs2 : r.succ.succAbove (σ j) = (σ j).succ :=
          Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)
        simp only [hns, hne', ↓reduceIte, hs2]
    · by_cases h1e : j = k
      · subst h1e
        have hσj : σ k = r := by rw [hk_def, Equiv.apply_symm_apply]
        have hcs : k.succ.castSucc = k.castSucc.succ := rfl
        simp only [lt_irrefl, ↓reduceIte, hσj]
        rw [hcs, Fin.cons_succ, Fin.cons_succ, hk_def,
            expandPerm_apply_castSucc, expandPerm_apply_succ]
        rfl
      · have hgt : k < j := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h1e)
        have hns : ¬ j.succ < k.succ := not_lt_of_gt (Fin.succ_lt_succ_iff.mpr hgt)
        have hne : j.succ ≠ k.succ := ne_of_gt (Fin.succ_lt_succ_iff.mpr hgt)
        have hneσ : σ j ≠ r := by
          intro hc; exact ne_of_gt hgt (by rw [hk_def, ← hc, Equiv.symm_apply_apply])
        have hsa : k.succ.succAbove j = j.succ :=
          Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)
        simp only [hns, hne, ↓reduceIte]
        rw [Fin.cons_succ, ← hsa, hk_def, expandPerm_apply_succAbove]
        by_cases hσ : σ j < r
        · have hσs : (σ j).succ < r.succ := Fin.succ_lt_succ_iff.mpr hσ
          have hs2 : r.succ.succAbove (σ j) = (σ j).castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr (le_of_lt hσ))
          simp only [hσs, ↓reduceIte, hs2]; rfl
        · have hgt2 : r < σ j := lt_of_le_of_ne (le_of_not_gt hσ) hneσ.symm
          have hns2 : ¬ (σ j).succ < r.succ := not_lt_of_gt (Fin.succ_lt_succ_iff.mpr hgt2)
          have hne2 : (σ j).succ ≠ r.succ := ne_of_gt (Fin.succ_lt_succ_iff.mpr hgt2)
          have hs2 : r.succ.succAbove (σ j) = (σ j).succ :=
            Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt2)
          simp only [hns2, hne2, ↓reduceIte, hs2]

/-- Interior terms of the RHS sum equal `∑ r : Fin n, (-1)^(r+1) • (unnormAntisym φ)(face r.succ a)`. -/
lemma sum_interior_terms {A M : Type*} [CommRing A] [AddCommGroup M] {n : ℕ}
    (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 2) → A) :
    (∑ k : Fin n, ∑ τ : Equiv.Perm (Fin (n + 1)),
      (((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ)) *
        ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ))) •
        φ (face k.succ (permTail τ a))) =
    ∑ r : Fin n, ((-1 : ℤ) ^ ((r.succ : Fin (n + 1)) : ℕ)) •
      unnormAntisym φ (face r.succ a) := by
  have hstep1 : ∀ k : Fin n,
      (∑ τ : Equiv.Perm (Fin (n + 1)),
        (((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ)) *
          ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ))) •
          φ (face k.succ (permTail τ a))) =
      ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (n + 1)) =>
          ∃ r : Fin n, τ k.castSucc = r.castSucc ∧ τ k.succ = r.succ),
        (((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ)) * (Equiv.Perm.sign τ : ℤ)) •
          φ (face k.succ (permTail τ a)) := by
    intro k
    let S := Finset.univ.filter (fun τ : Equiv.Perm (Fin (n + 1)) => τ k.castSucc < τ k.succ)
    let T := Finset.univ.filter (fun τ : Equiv.Perm (Fin (n + 1)) => ¬ τ k.castSucc < τ k.succ)
    rw [(Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun τ : Equiv.Perm (Fin (n + 1)) => τ k.castSucc < τ k.succ) _).symm]
    have hT :
        (∑ τ ∈ T, (((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ)) *
            ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ))) •
            φ (face k.succ (permTail τ a))) =
        ∑ τ ∈ S, (((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ)) *
            ((-(Equiv.Perm.sign τ : ℤ)) * (invAsc (τ * Equiv.swap k.castSucc k.succ) : ℤ))) •
            φ (face k.succ (permTail τ a)) := by
      refine (Finset.sum_bij (fun τ _ => τ * Equiv.swap k.castSucc k.succ) ?_ ?_ ?_ ?_).symm
      · intro τ hτ
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact not_lt_of_gt hτ
      · intro τ₁ _ τ₂ _ h
        exact mul_right_cancel h
      · intro τ hτ
        refine ⟨τ * Equiv.swap k.castSucc k.succ, ?_, by simp [mul_assoc]⟩
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        have hne : τ k.succ ≠ τ k.castSucc :=
          fun hc => ne_of_gt Fin.castSucc_lt_succ (τ.injective hc)
        exact lt_of_le_of_ne (le_of_not_gt hτ) hne
      · intro τ _
        rw [face_succ_permTail_swap, map_mul,
            Equiv.Perm.sign_swap (ne_of_lt Fin.castSucc_lt_succ)]
        simp
    rw [hT, ← Finset.sum_add_distrib]
    have hcomb : ∀ τ ∈ S,
        (((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ)) *
          ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ))) • φ (face k.succ (permTail τ a)) +
        (((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ)) *
          ((-(Equiv.Perm.sign τ : ℤ)) * (invAsc (τ * Equiv.swap k.castSucc k.succ) : ℤ))) •
          φ (face k.succ (permTail τ a)) =
        if ∃ r : Fin n, τ k.castSucc = r.castSucc ∧ τ k.succ = r.succ then
          (((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ)) * (Equiv.Perm.sign τ : ℤ)) •
            φ (face k.succ (permTail τ a))
        else 0 := by
      intro τ hτ
      rw [← add_smul]
      have hcoef :
          ((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ)) * ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ)) +
          ((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ)) *
            ((-(Equiv.Perm.sign τ : ℤ)) * (invAsc (τ * Equiv.swap k.castSucc k.succ) : ℤ)) =
          ((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ)) * (Equiv.Perm.sign τ : ℤ) *
            ((invAsc τ : ℤ) - (invAsc (τ * Equiv.swap k.castSucc k.succ) : ℤ)) := by ring
      rw [hcoef, invAsc_sub_swap k τ (Finset.mem_filter.mp hτ).2]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hcomb, ← Finset.sum_filter]
    congr 1
    ext τ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact And.right
    · rintro ⟨r, h1, h2⟩
      exact ⟨by rw [h1, h2]; exact Fin.castSucc_lt_succ, ⟨r, h1, h2⟩⟩
  simp_rw [hstep1]
  have hstep2 :
      (∑ k : Fin n, ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (n + 1)) =>
          ∃ r : Fin n, τ k.castSucc = r.castSucc ∧ τ k.succ = r.succ),
        (((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ)) * (Equiv.Perm.sign τ : ℤ)) •
          φ (face k.succ (permTail τ a))) =
      ∑ r : Fin n, ∑ σ : Equiv.Perm (Fin n),
        (((-1 : ℤ) ^ ((r.succ : Fin (n + 1)) : ℕ)) * (Equiv.Perm.sign σ : ℤ)) •
          φ (permTail σ (face r.succ a)) := by
    have hsig := Finset.sum_sigma' (Finset.univ : Finset (Fin n))
      (fun k => Finset.univ.filter (fun τ : Equiv.Perm (Fin (n + 1)) =>
        ∃ r : Fin n, τ k.castSucc = r.castSucc ∧ τ k.succ = r.succ))
      (fun k τ => (((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ)) * (Equiv.Perm.sign τ : ℤ)) •
        φ (face k.succ (permTail τ a)))
    rw [hsig]
    rw [← Fintype.sum_prod_type']
    refine (Finset.sum_bij
      (fun (p : Fin n × Equiv.Perm (Fin n)) _ =>
        (⟨p.2.symm p.1, expandPerm p.1 p.2⟩ : Sigma (fun _ : Fin n => Equiv.Perm (Fin (n + 1)))))
      ?_ ?_ ?_ ?_).symm
    · intro p _
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨p.1, expandPerm_apply_castSucc p.1 p.2, expandPerm_apply_succ p.1 p.2⟩
    · intro ⟨r₁, σ₁⟩ _ ⟨r₂, σ₂⟩ _ h
      have hk : σ₁.symm r₁ = σ₂.symm r₂ := congrArg Sigma.fst h
      have hτ : expandPerm r₁ σ₁ = expandPerm r₂ σ₂ := eq_of_heq (Sigma.ext_iff.mp h).2
      have hr : r₁ = r₂ := by
        have h1 := expandPerm_apply_succ r₁ σ₁
        have h2 := expandPerm_apply_succ r₂ σ₂
        rw [hk, hτ] at h1
        exact Fin.succ_injective _ (h1.symm.trans h2)
      subst hr
      have hlift : liftLast σ₁ = liftLast σ₂ := by
        simp only [expandPerm, hk] at hτ
        exact mul_left_cancel (mul_right_cancel hτ)
      exact Prod.ext rfl (liftLast_injective hlift)
    · intro ⟨k, τ⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hmem
      rcases hmem with ⟨r, h1, h2⟩
      let ρ : Equiv.Perm (Fin (n + 1)) := (insertLast r.succ)⁻¹ * τ * insertLast k.succ
      have hρ : ρ (Fin.last n) = Fin.last n := by
        simp [ρ, h2]
      obtain ⟨σ, hσ⟩ := exists_liftLast_of_fix_last ρ hρ
      have hσk : σ k = r := by
        apply Fin.castSucc_injective
        have := congrArg (fun p : Equiv.Perm (Fin (n + 1)) => p k.castSucc) hσ
        simp only [liftLast_castSucc, ρ, Equiv.Perm.coe_mul, Function.comp_apply,
          insertLast_castSucc, Fin.succAbove_succ_self, h1] at this
        have hr' : r.castSucc = r.succ.succAbove r := (Fin.succAbove_succ_self r).symm
        rw [hr', insertLast_inv_succAbove] at this
        exact this
      have hk_eq : σ.symm r = k := by rw [← hσk]; simp
      refine ⟨(r, σ), Finset.mem_univ _, ?_⟩
      refine Sigma.ext hk_eq (heq_of_eq ?_)
      simp only [expandPerm, hk_eq, hσ, ρ]
      group
    · intro ⟨r, σ⟩ _
      rw [sign_expandPerm, face_expandPerm]
  rw [hstep2]
  simp only [unnormAntisym, Finset.smul_sum, smul_smul]

/-- Boundary terms (`j = 0` and `lastFace`) of the RHS sum equal
`(unnormAntisym φ)(face 0 a) + (-1)^(n+2) • (unnormAntisym φ)(lastFace a)` for `n + 1`. -/
lemma sum_boundary_terms_succ {A M : Type*} [CommRing A] [AddCommGroup M] {n : ℕ}
    (φ : (Fin (n + 2) → A) → M) (a : Fin (n + 3) → A) :
    (∑ τ : Equiv.Perm (Fin (n + 2)),
      ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ)) • φ (face 0 (permTail τ a))) +
    (∑ τ : Equiv.Perm (Fin (n + 2)),
      (((-1 : ℤ) ^ (n + 2)) * ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ))) •
        φ (lastFace (permTail τ a))) =
    unnormAntisym φ (face 0 a) + ((-1 : ℤ) ^ (n + 2)) • unnormAntisym φ (lastFace a) := by
  have h2 :
      (∑ τ : Equiv.Perm (Fin (n + 2)),
        (((-1 : ℤ) ^ (n + 2)) * ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ))) •
          φ (lastFace (permTail τ a))) =
      ∑ τ : Equiv.Perm (Fin (n + 2)),
        ((-(Equiv.Perm.sign τ : ℤ)) * (invAsc (τ * insertLast 0) : ℤ)) •
          φ (face 0 (permTail τ a)) := by
    refine (Fintype.sum_equiv (Equiv.mulRight (insertLast (0 : Fin (n + 2)))) _ _ ?_).symm
    intro τ
    symm
    change (((-1 : ℤ) ^ (n + 2)) *
        ((Equiv.Perm.sign (τ * insertLast 0) : ℤ) * (invAsc (τ * insertLast 0) : ℤ))) •
        φ (lastFace (permTail (τ * insertLast 0) a)) = _
    rw [lastFace_permTail_cycle, map_mul, sign_insertLast]
    simp only [Units.val_mul, int_units_pow_val, Fin.val_zero, Nat.sub_zero]
    congr 1
    have hmul : (-1 : ℤ) ^ (n + 2) * (-1 : ℤ) ^ (n + 1) = -1 := by
      rw [← pow_add]
      have : n + 2 + (n + 1) = 2 * (n + 1) + 1 := by omega
      rw [this, pow_succ, pow_mul]; norm_num
    calc
      (-1 : ℤ) ^ (n + 2) * ((Equiv.Perm.sign τ : ℤ) * (-1 : ℤ) ^ (n + 1) *
          (invAsc (τ * insertLast 0) : ℤ))
        = ((-1 : ℤ) ^ (n + 2) * (-1 : ℤ) ^ (n + 1)) * (Equiv.Perm.sign τ : ℤ) *
            (invAsc (τ * insertLast 0) : ℤ) := by ring
      _ = -(Equiv.Perm.sign τ : ℤ) * (invAsc (τ * insertLast 0) : ℤ) := by rw [hmul]; ring
  rw [h2, ← Finset.sum_add_distrib]
  have hcomb : ∀ τ : Equiv.Perm (Fin (n + 2)),
      ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ)) • φ (face 0 (permTail τ a)) +
      ((-(Equiv.Perm.sign τ : ℤ)) * (invAsc (τ * insertLast 0) : ℤ)) • φ (face 0 (permTail τ a)) =
      (if τ 0 = 0 then (Equiv.Perm.sign τ : ℤ) • φ (face 0 (permTail τ a)) else 0) +
      (if τ 0 = Fin.last (n + 1) then (-(Equiv.Perm.sign τ : ℤ)) • φ (face 0 (permTail τ a)) else 0) := by
    intro τ
    rw [← add_smul]
    have hcoef :
        (Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ) +
        (-(Equiv.Perm.sign τ : ℤ)) * (invAsc (τ * insertLast 0) : ℤ) =
        (Equiv.Perm.sign τ : ℤ) * ((invAsc τ : ℤ) - (invAsc (τ * insertLast 0) : ℤ)) := by ring
    rw [hcoef, invAsc_sub_cycle]
    have h0ne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
      intro hc; exact absurd (congrArg Fin.val hc) (by simp)
    split_ifs with h0 hlast
    · exfalso; exact h0ne (h0.symm.trans hlast)
    · simp
    · simp
    · simp
  simp_rw [hcomb, Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  · -- First sum: `τ 0 = 0` ↔ `σ ↦ insertLast 0 * liftLast σ * (insertLast 0)⁻¹`
    simp only [unnormAntisym]
    refine (Finset.sum_bij
      (fun (σ : Equiv.Perm (Fin (n + 1))) _ =>
        insertLast (0 : Fin (n + 2)) * liftLast σ * (insertLast (0 : Fin (n + 2)))⁻¹)
      ?_ ?_ ?_ ?_).symm
    · intro σ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.Perm.coe_mul, Function.comp_apply, insertLast_inv_self, liftLast_last, insertLast_last]
    · intro σ₁ _ σ₂ _ h
      exact liftLast_injective (mul_left_cancel (mul_right_cancel h))
    · intro τ hτ
      have h0 : τ 0 = 0 := (Finset.mem_filter.mp hτ).2
      let ρ := (insertLast (0 : Fin (n + 2)))⁻¹ * τ * insertLast (0 : Fin (n + 2))
      have hρ : ρ (Fin.last (n + 1)) = Fin.last (n + 1) := by
        simp [ρ, h0]
      obtain ⟨σ, hσ⟩ := exists_liftLast_of_fix_last ρ hρ
      refine ⟨σ, Finset.mem_univ _, ?_⟩
      rw [hσ]; simp only [ρ]; group
    · intro σ _
      have hsign : Equiv.Perm.sign
          (insertLast (0 : Fin (n + 2)) * liftLast σ * (insertLast (0 : Fin (n + 2)))⁻¹) =
          Equiv.Perm.sign σ := by
        rw [map_mul, map_mul, map_inv, sign_liftLast, mul_right_comm, mul_inv_cancel, one_mul]
      rw [hsign]
      congr 2
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [face, permTail]
      · intro j
        simp only [face, permTail, Equiv.Perm.coe_mul, Function.comp_apply,
          insertLast_zero_inv_succ, liftLast_castSucc, insertLast_zero_castSucc,
          Fin.cons_succ]
        have hns : ¬ (σ j).succ < 0 := not_lt_of_ge (Fin.zero_le _)
        have hne : (σ j).succ ≠ 0 := Fin.succ_ne_zero _
        have hns2 : ¬ j.succ < 0 := not_lt_of_ge (Fin.zero_le _)
        have hne2 : j.succ ≠ 0 := Fin.succ_ne_zero _
        simp [hns, hne, hns2, hne2]
  · -- Second sum: `τ 0 = Fin.last (n + 1)` ↔ `σ ↦ liftLast σ * (insertLast 0)⁻¹`
    simp only [unnormAntisym, Finset.smul_sum, smul_smul]
    refine (Finset.sum_bij
      (fun (σ : Equiv.Perm (Fin (n + 1))) _ =>
        liftLast σ * (insertLast (0 : Fin (n + 2)))⁻¹)
      ?_ ?_ ?_ ?_).symm
    · intro σ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.Perm.coe_mul, Function.comp_apply, insertLast_inv_self, liftLast_last]
    · intro σ₁ _ σ₂ _ h
      exact liftLast_injective (mul_right_cancel h)
    · intro τ hτ
      have hl : τ 0 = Fin.last (n + 1) := (Finset.mem_filter.mp hτ).2
      let ρ := τ * insertLast (0 : Fin (n + 2))
      have hρ : ρ (Fin.last (n + 1)) = Fin.last (n + 1) := by
        simp [ρ, hl]
      obtain ⟨σ, hσ⟩ := exists_liftLast_of_fix_last ρ hρ
      refine ⟨σ, Finset.mem_univ _, ?_⟩
      rw [hσ]; simp only [ρ]; group
    · intro σ _
      have hsign : -(Equiv.Perm.sign (liftLast σ * (insertLast (0 : Fin (n + 2)))⁻¹) : ℤ) =
          (-1 : ℤ) ^ (n + 2) * (Equiv.Perm.sign σ : ℤ) := by
        simp only [map_mul, map_inv, sign_liftLast, sign_insertLast,
          Units.val_mul, int_units_inv_val, int_units_pow_val, Fin.val_zero, Nat.sub_zero]
        rw [pow_succ]; ring
      rw [hsign]
      congr 2
      funext i
      refine Fin.cases ?_ ?_ i
      · simp only [face, permTail, lastFace_zero, lt_irrefl, ↓reduceIte,
          Equiv.Perm.coe_mul, Function.comp_apply]
        have h0c : (0 : Fin (n + 2)).castSucc = 0 := rfl
        have hlast : (Fin.last (n + 1)).succ = Fin.last (n + 2) := rfl
        rw [h0c, Fin.cons_zero, Fin.cons_zero, Fin.cons_succ,
            insertLast_inv_self, liftLast_last, hlast, mul_comm]
      · intro j
        simp only [face, permTail, lastFace_succ, Equiv.Perm.coe_mul, Function.comp_apply,
          insertLast_zero_inv_succ, liftLast_castSucc, Fin.cons_succ]
        have hns : ¬ j.succ < 0 := not_lt_of_ge (Fin.zero_le _)
        have hne : j.succ ≠ 0 := Fin.succ_ne_zero _
        simp [hns, hne]

/-! ### Part 6: Main denominator-free identity and corollaries -/

theorem hochschildCoboundary_unnormAntisym {A M : Type*} [CommRing A] [AddCommGroup M] (n : ℕ)
    (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 2) → A) :
    hochschildCoboundary (unnormAntisym φ) a =
      ∑ τ : Equiv.Perm (Fin (n + 1)),
        ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ)) •
          hochschildCoboundary φ (permTail τ a) := by
  cases n with
  | zero =>
    have hinv : ∀ τ : Equiv.Perm (Fin 1), invAsc τ = 0 := by
      intro τ; simp [invAsc]
    simp only [hinv, CharP.cast_eq_zero, mul_zero, zero_smul, Finset.sum_const_zero]
    have hf : face (0 : Fin 1) a = lastFace a := by
      funext i
      fin_cases i
      simp only [face, lastFace]
      exact mul_comm _ _
    simp [hochschildCoboundary, unnormAntisym, hf]
  | succ n =>
    simp only [hochschildCoboundary]
    have hLHS :
        (∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • unnormAntisym φ (face j a)) +
          ((-1 : ℤ) ^ (n + 2)) • unnormAntisym φ (lastFace a) =
        (unnormAntisym φ (face 0 a) + ((-1 : ℤ) ^ (n + 2)) • unnormAntisym φ (lastFace a)) +
          ∑ r : Fin (n + 1), ((-1 : ℤ) ^ ((r.succ : Fin (n + 2)) : ℕ)) •
            unnormAntisym φ (face r.succ a) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul]
      abel
    have hRHS :
        (∑ τ : Equiv.Perm (Fin (n + 2)),
          ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ)) •
            ((∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • φ (face j (permTail τ a))) +
              ((-1 : ℤ) ^ (n + 2)) • φ (lastFace (permTail τ a)))) =
        ((∑ τ : Equiv.Perm (Fin (n + 2)),
            ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ)) • φ (face 0 (permTail τ a))) +
          (∑ τ : Equiv.Perm (Fin (n + 2)),
            (((-1 : ℤ) ^ (n + 2)) * ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ))) •
              φ (lastFace (permTail τ a)))) +
        (∑ k : Fin (n + 1), ∑ τ : Equiv.Perm (Fin (n + 2)),
          (((-1 : ℤ) ^ ((k.succ : Fin (n + 2)) : ℕ)) *
            ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ))) •
            φ (face k.succ (permTail τ a))) := by
      have hterm : ∀ τ : Equiv.Perm (Fin (n + 2)),
          ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ)) •
            ((∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • φ (face j (permTail τ a))) +
              ((-1 : ℤ) ^ (n + 2)) • φ (lastFace (permTail τ a))) =
          (((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ)) • φ (face 0 (permTail τ a)) +
            (((-1 : ℤ) ^ (n + 2)) * ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ))) •
              φ (lastFace (permTail τ a))) +
          ∑ k : Fin (n + 1),
            (((-1 : ℤ) ^ ((k.succ : Fin (n + 2)) : ℕ)) *
              ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ))) •
              φ (face k.succ (permTail τ a)) := by
        intro τ
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, one_smul, smul_add, Finset.smul_sum, smul_smul]
        have h1 : ∀ k : Fin (n + 1),
            ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ)) *
              ((-1 : ℤ) ^ ((k.succ : Fin (n + 2)) : ℕ)) =
            ((-1 : ℤ) ^ ((k.succ : Fin (n + 2)) : ℕ)) *
              ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ)) := fun k => mul_comm _ _
        simp_rw [h1]
        rw [mul_comm ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ)) ((-1 : ℤ) ^ (n + 2))]
        abel
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
    rw [hLHS, hRHS, sum_boundary_terms_succ, sum_interior_terms]

theorem hochschildCoboundary_antisym {A : Type*} [CommRing A] [Algebra ℂ A] (n : ℕ)
    (φ : (Fin (n + 1) → A) → ℂ) (a : Fin (n + 2) → A) :
    hochschildCoboundary (antisym φ) a =
      ((n.factorial : ℂ)⁻¹) *
        ∑ τ : Equiv.Perm (Fin (n + 1)),
          ((Equiv.Perm.sign τ : ℤ) : ℂ) * (invAsc τ : ℂ) *
            hochschildCoboundary φ (permTail τ a) := by
  have hantisym : antisym φ = fun x => ((n.factorial : ℂ)⁻¹) * unnormAntisym φ x := by
    funext x
    simp [antisym, unnormAntisym]
  rw [hantisym]
  have hlin :
      hochschildCoboundary (fun x => ((n.factorial : ℂ)⁻¹) * unnormAntisym φ x) a =
      ((n.factorial : ℂ)⁻¹) * hochschildCoboundary (unnormAntisym φ) a := by
    simp only [hochschildCoboundary, zsmul_eq_mul, Finset.mul_sum, mul_add]
    congr 1
    · congr 1; ext j; ring
    · ring
  rw [hlin, hochschildCoboundary_unnormAntisym]
  congr 1
  congr 1; ext τ
  simp [zsmul_eq_mul]

theorem unnormAntisym_hochschildCoboundary {A M : Type*} [CommRing A] [AddCommGroup M] (n : ℕ)
    (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 2) → A) :
    unnormAntisym (hochschildCoboundary φ) a = 0 := by
  simp only [unnormAntisym, hochschildCoboundary]
  have hsplit :
      (∑ τ : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign τ : ℤ) •
          ((∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j : ℕ)) • φ (face j (permTail τ a))) +
            ((-1 : ℤ) ^ (n + 1)) • φ (lastFace (permTail τ a)))) =
      ((∑ τ : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign τ : ℤ) • φ (face 0 (permTail τ a))) +
        (∑ τ : Equiv.Perm (Fin (n + 1)),
          ((Equiv.Perm.sign τ : ℤ) * ((-1 : ℤ) ^ (n + 1))) • φ (lastFace (permTail τ a)))) +
      (∑ k : Fin n, ∑ τ : Equiv.Perm (Fin (n + 1)),
        ((Equiv.Perm.sign τ : ℤ) * ((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ))) •
          φ (face k.succ (permTail τ a))) := by
    have hterm : ∀ τ : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign τ : ℤ) •
          ((∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j : ℕ)) • φ (face j (permTail τ a))) +
            ((-1 : ℤ) ^ (n + 1)) • φ (lastFace (permTail τ a))) =
        ((Equiv.Perm.sign τ : ℤ) • φ (face 0 (permTail τ a)) +
          ((Equiv.Perm.sign τ : ℤ) * ((-1 : ℤ) ^ (n + 1))) • φ (lastFace (permTail τ a))) +
        ∑ k : Fin n,
          ((Equiv.Perm.sign τ : ℤ) * ((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ))) •
            φ (face k.succ (permTail τ a)) := by
      intro τ
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, smul_add, Finset.smul_sum, smul_smul]
      abel
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
  rw [hsplit]
  have hbdry :
      (∑ τ : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign τ : ℤ) • φ (face 0 (permTail τ a))) +
      (∑ τ : Equiv.Perm (Fin (n + 1)),
        ((Equiv.Perm.sign τ : ℤ) * ((-1 : ℤ) ^ (n + 1))) • φ (lastFace (permTail τ a))) = 0 := by
    have h2 :
        (∑ τ : Equiv.Perm (Fin (n + 1)),
          ((Equiv.Perm.sign τ : ℤ) * ((-1 : ℤ) ^ (n + 1))) • φ (lastFace (permTail τ a))) =
        ∑ τ : Equiv.Perm (Fin (n + 1)),
          (-(Equiv.Perm.sign τ : ℤ)) • φ (face 0 (permTail τ a)) := by
      refine (Fintype.sum_equiv (Equiv.mulRight (insertLast (0 : Fin (n + 1)))) _ _ ?_).symm
      intro τ
      symm
      change ((Equiv.Perm.sign (τ * insertLast 0) : ℤ) * ((-1 : ℤ) ^ (n + 1))) •
          φ (lastFace (permTail (τ * insertLast 0) a)) = _
      rw [lastFace_permTail_cycle, map_mul, sign_insertLast]
      simp only [Units.val_mul, int_units_pow_val, Fin.val_zero, Nat.sub_zero]
      congr 1
      have hmul : (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n + 1) = -1 := by
        rw [← pow_add]
        have : n + (n + 1) = 2 * n + 1 := by omega
        rw [this, pow_succ, pow_mul]; norm_num
      calc
        (Equiv.Perm.sign τ : ℤ) * (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n + 1)
          = (Equiv.Perm.sign τ : ℤ) * ((-1 : ℤ) ^ n * (-1 : ℤ) ^ (n + 1)) := by ring
        _ = -(Equiv.Perm.sign τ : ℤ) := by rw [hmul]; ring
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero ?_
    intro τ _
    rw [neg_smul, add_neg_cancel]
  have hint :
      (∑ k : Fin n, ∑ τ : Equiv.Perm (Fin (n + 1)),
        ((Equiv.Perm.sign τ : ℤ) * ((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ))) •
          φ (face k.succ (permTail τ a))) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro k _
    let S := Finset.univ.filter (fun τ : Equiv.Perm (Fin (n + 1)) => τ k.castSucc < τ k.succ)
    let T := Finset.univ.filter (fun τ : Equiv.Perm (Fin (n + 1)) => ¬ τ k.castSucc < τ k.succ)
    rw [(Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun τ : Equiv.Perm (Fin (n + 1)) => τ k.castSucc < τ k.succ) _).symm]
    have hT :
        (∑ τ ∈ T, ((Equiv.Perm.sign τ : ℤ) * ((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ))) •
          φ (face k.succ (permTail τ a))) =
        ∑ τ ∈ S, (-((Equiv.Perm.sign τ : ℤ) * ((-1 : ℤ) ^ ((k.succ : Fin (n + 1)) : ℕ)))) •
          φ (face k.succ (permTail τ a)) := by
      refine (Finset.sum_bij (fun τ _ => τ * Equiv.swap k.castSucc k.succ) ?_ ?_ ?_ ?_).symm
      · intro τ hτ
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact not_lt_of_gt hτ
      · intro τ₁ _ τ₂ _ h; exact mul_right_cancel h
      · intro τ hτ
        refine ⟨τ * Equiv.swap k.castSucc k.succ, ?_, by simp [mul_assoc]⟩
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        have hne : τ k.succ ≠ τ k.castSucc :=
          fun hc => ne_of_gt Fin.castSucc_lt_succ (τ.injective hc)
        exact lt_of_le_of_ne (le_of_not_gt hτ) hne
      · intro τ _
        rw [face_succ_permTail_swap, map_mul,
            Equiv.Perm.sign_swap (ne_of_lt Fin.castSucc_lt_succ)]
        simp
    rw [hT, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero ?_
    intro τ _
    rw [neg_smul, add_neg_cancel]
  rw [hbdry, hint, add_zero]

end Mo204215Proof

theorem OMA.solution : type_of% @OMA.S_mo_204215.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A M _ _ n φ a
    exact Mo204215Proof.hochschildCoboundary_sq φ a
  · intro A M _ _ n φ a
    exact Mo204215Proof.hochschildCoboundary_unnormAntisym n φ a
  · intro A _ _ n φ a
    exact Mo204215Proof.hochschildCoboundary_antisym n φ a
  · intro A _ _ n φ
    refine ⟨?_, ?_⟩
    · intro hφ a
      rw [Mo204215Proof.hochschildCoboundary_antisym]
      simp [hφ]
    · intro a
      have h : antisym (hochschildCoboundary φ) a =
          (((n + 1).factorial : ℂ)⁻¹) * unnormAntisym (hochschildCoboundary φ) a := by
        simp [antisym, unnormAntisym]
      rw [h, Mo204215Proof.unnormAntisym_hochschildCoboundary, mul_zero]
