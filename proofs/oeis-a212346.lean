import OMAStatements.S_oeis_a212346

open OMA.S_oeis_a212346

namespace A212346Proof

open Classical

/-- Number of elements strictly to the left and strictly greater than `σ j`. -/
noncomputable def nwCount {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i < j ∧ σ j < σ i).card

/-- `σ` avoids `132` and has no element with `≥ b` elements in its NW quadrant. -/
def Good (b : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  Avoids132 σ ∧ ∀ j : Fin n, nwCount σ j < b

/-- Number of good permutations of `Fin n` for threshold `b`. -/
noncomputable def goodCount (b n : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Good b σ)).card

/-! ## Step 1: Connect `A212346 n` to `goodCount 4 n` -/

lemma A212346_eq_goodCount (n : ℕ) : A212346 n = goodCount 4 n := by
  dsimp only [A212346, Q132_0400, goodCount]
  rw [Polynomial.finset_sum_coeff]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (Polynomial.X ^ mmp0400 σ : Polynomial ℕ).coeff 0 =
        if ∀ j : Fin n, nwCount σ j < 4 then 1 else 0 := by
    intro σ
    rw [Polynomial.coeff_X_pow]
    have hiff : mmp0400 σ = 0 ↔ ∀ j : Fin n, nwCount σ j < 4 := by
      dsimp only [mmp0400, nwCount]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      simp [not_le]
    by_cases h : ∀ j : Fin n, nwCount σ j < 4
    · rw [if_pos h, if_pos (hiff.mpr h).symm]
    · rw [if_neg h, if_neg (fun heq => h (hiff.mp heq.symm))]
  rw [Finset.sum_congr rfl fun σ _ => hterm σ]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext σ
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Good]

/-! ## Step 2: Block decomposition of 132-avoiding permutations around the position of `n` -/

/-- Glue `(α : Perm (Fin k), β : Perm (Fin (n - k)))` around `n` placed at position `k : Fin (n + 1)`. -/
def gluePerm {n : ℕ} (k : Fin (n + 1))
    (α : Equiv.Perm (Fin k.1)) (β : Equiv.Perm (Fin (n - k.1))) :
    Equiv.Perm (Fin (n + 1)) where
  toFun i :=
    if hlt : i.1 < k.1 then
      ⟨(n - k.1) + (α ⟨i.1, hlt⟩).1, by have := (α ⟨i.1, hlt⟩).2; omega⟩
    else if heq : i.1 = k.1 then
      Fin.last n
    else
      ⟨(β ⟨i.1 - k.1 - 1, by omega⟩).1, by have := (β ⟨i.1 - k.1 - 1, by omega⟩).2; omega⟩
  invFun v :=
    if hgt : n - k.1 ≤ v.1 ∧ v.1 < n then
      ⟨(α.symm ⟨v.1 - (n - k.1), by omega⟩).1, by
        have := (α.symm ⟨v.1 - (n - k.1), by omega⟩).2; omega⟩
    else if heq : v.1 = n then
      k
    else
      ⟨k.1 + 1 + (β.symm ⟨v.1, by omega⟩).1, by
        have := (β.symm ⟨v.1, by omega⟩).2; omega⟩
  left_inv i := by
    by_cases hlt : i.1 < k.1
    · simp only [dif_pos hlt]
      have hcond : n - k.1 ≤ (n - k.1) + (α ⟨i.1, hlt⟩).1 ∧ (n - k.1) + (α ⟨i.1, hlt⟩).1 < n := by
        have := (α ⟨i.1, hlt⟩).2; omega
      rw [dif_pos hcond]
      apply Fin.ext
      dsimp only
      have hsub : (⟨(n - k.1) + (α ⟨i.1, hlt⟩).1 - (n - k.1), by omega⟩ : Fin k.1) =
          α ⟨i.1, hlt⟩ := by
        apply Fin.ext; simp
      rw [hsub, α.symm_apply_apply]
    · by_cases heq : i.1 = k.1
      · simp only [dif_neg hlt, dif_pos heq]
        have hnc : ¬ (n - k.1 ≤ (Fin.last n).1 ∧ (Fin.last n).1 < n) := by simp
        rw [dif_neg hnc, dif_pos (by simp)]
        exact Fin.ext heq.symm
      · simp only [dif_neg hlt, dif_neg heq]
        have hβlt : (β ⟨i.1 - k.1 - 1, by omega⟩).1 < n - k.1 :=
          (β ⟨i.1 - k.1 - 1, by omega⟩).2
        have hnc : ¬ (n - k.1 ≤ (β ⟨i.1 - k.1 - 1, by omega⟩).1 ∧
            (β ⟨i.1 - k.1 - 1, by omega⟩).1 < n) := by omega
        have hne : (β ⟨i.1 - k.1 - 1, by omega⟩).1 ≠ n := by omega
        rw [dif_neg hnc, dif_neg hne]
        apply Fin.ext
        dsimp only
        have hsub : (⟨(β ⟨i.1 - k.1 - 1, by omega⟩).1, by omega⟩ : Fin (n - k.1)) =
            β ⟨i.1 - k.1 - 1, by omega⟩ := by
          apply Fin.ext; rfl
        rw [hsub, β.symm_apply_apply]
        dsimp only; omega
  right_inv v := by
    by_cases hgt : n - k.1 ≤ v.1 ∧ v.1 < n
    · simp only [dif_pos hgt]
      have hlt : (α.symm ⟨v.1 - (n - k.1), by omega⟩).1 < k.1 :=
        (α.symm ⟨v.1 - (n - k.1), by omega⟩).2
      rw [dif_pos hlt]
      apply Fin.ext
      dsimp only
      have hsub : (⟨(α.symm ⟨v.1 - (n - k.1), by omega⟩).1, hlt⟩ : Fin k.1) =
          α.symm ⟨v.1 - (n - k.1), by omega⟩ := by
        apply Fin.ext; rfl
      rw [hsub, α.apply_symm_apply]
      dsimp only; omega
    · by_cases heq : v.1 = n
      · simp only [dif_neg hgt, dif_pos heq]
        simp only [lt_irrefl, ↓reduceDIte]
        exact Fin.ext heq.symm
      · simp only [dif_neg hgt, dif_neg heq]
        have h1 : ¬ k.1 + 1 + (β.symm ⟨v.1, by omega⟩).1 < k.1 := by omega
        have h2 : ¬ k.1 + 1 + (β.symm ⟨v.1, by omega⟩).1 = k.1 := by omega
        rw [dif_neg h1, dif_neg h2]
        apply Fin.ext
        dsimp only
        have hsub : (⟨k.1 + 1 + (β.symm ⟨v.1, by omega⟩).1 - k.1 - 1, by omega⟩ : Fin (n - k.1)) =
            β.symm ⟨v.1, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hsub, β.apply_symm_apply]

lemma gluePerm_val_lt {n : ℕ} (k : Fin (n + 1))
    (α : Equiv.Perm (Fin k.1)) (β : Equiv.Perm (Fin (n - k.1)))
    (i : Fin (n + 1)) (hlt : i.1 < k.1) :
    (gluePerm k α β i).1 = (n - k.1) + (α ⟨i.1, hlt⟩).1 := by
  dsimp only [gluePerm, Equiv.coe_fn_mk]
  rw [dif_pos hlt]

lemma gluePerm_val_eq {n : ℕ} (k : Fin (n + 1))
    (α : Equiv.Perm (Fin k.1)) (β : Equiv.Perm (Fin (n - k.1))) :
    gluePerm k α β k = Fin.last n := by
  dsimp only [gluePerm, Equiv.coe_fn_mk]
  rw [dif_neg (lt_irrefl _), dif_pos rfl]

lemma gluePerm_val_gt {n : ℕ} (k : Fin (n + 1))
    (α : Equiv.Perm (Fin k.1)) (β : Equiv.Perm (Fin (n - k.1)))
    (i : Fin (n + 1)) (hgt : k.1 < i.1) :
    (gluePerm k α β i).1 = (β ⟨i.1 - k.1 - 1, by omega⟩).1 := by
  have h1 : ¬ i.1 < k.1 := by omega
  have h2 : i.1 ≠ k.1 := by omega
  dsimp only [gluePerm, Equiv.coe_fn_mk]
  rw [dif_neg h1, dif_neg h2]

lemma gluePerm_avoids132_iff {n : ℕ} (k : Fin (n + 1))
    (α : Equiv.Perm (Fin k.1)) (β : Equiv.Perm (Fin (n - k.1))) :
    Avoids132 (gluePerm k α β) ↔ Avoids132 α ∧ Avoids132 β := by
  constructor
  · intro h
    constructor
    · intro i j l hij hjl ⟨h1, h2⟩
      have hi : i.1 < n + 1 := by omega
      have hj : j.1 < n + 1 := by omega
      have hl : l.1 < n + 1 := by omega
      apply h ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨l.1, hl⟩ hij hjl
      rw [Fin.lt_def, Fin.lt_def,
          gluePerm_val_lt k α β ⟨i.1, hi⟩ i.2,
          gluePerm_val_lt k α β ⟨j.1, hj⟩ j.2,
          gluePerm_val_lt k α β ⟨l.1, hl⟩ l.2]
      have hi' : (⟨(⟨i.1, hi⟩ : Fin (n + 1)).1, i.2⟩ : Fin k.1) = i := Fin.ext rfl
      have hj' : (⟨(⟨j.1, hj⟩ : Fin (n + 1)).1, j.2⟩ : Fin k.1) = j := Fin.ext rfl
      have hl' : (⟨(⟨l.1, hl⟩ : Fin (n + 1)).1, l.2⟩ : Fin k.1) = l := Fin.ext rfl
      rw [hi', hj', hl']
      rw [Fin.lt_def] at h1 h2
      omega
    · intro i j l hij hjl ⟨h1, h2⟩
      have hi : k.1 + 1 + i.1 < n + 1 := by omega
      have hj : k.1 + 1 + j.1 < n + 1 := by omega
      have hl : k.1 + 1 + l.1 < n + 1 := by omega
      apply h ⟨k.1 + 1 + i.1, hi⟩ ⟨k.1 + 1 + j.1, hj⟩ ⟨k.1 + 1 + l.1, hl⟩
        (by rw [Fin.lt_def]; dsimp; rw [Fin.lt_def] at hij; omega)
        (by rw [Fin.lt_def]; dsimp; rw [Fin.lt_def] at hjl; omega)
      rw [Fin.lt_def, Fin.lt_def,
          gluePerm_val_gt k α β _ (by dsimp; omega),
          gluePerm_val_gt k α β _ (by dsimp; omega),
          gluePerm_val_gt k α β _ (by dsimp; omega)]
      have hi' : (⟨(⟨k.1 + 1 + i.1, hi⟩ : Fin (n + 1)).1 - k.1 - 1, by omega⟩ : Fin (n - k.1)) = i := Fin.ext (by dsimp; omega)
      have hj' : (⟨(⟨k.1 + 1 + j.1, hj⟩ : Fin (n + 1)).1 - k.1 - 1, by omega⟩ : Fin (n - k.1)) = j := Fin.ext (by dsimp; omega)
      have hl' : (⟨(⟨k.1 + 1 + l.1, hl⟩ : Fin (n + 1)).1 - k.1 - 1, by omega⟩ : Fin (n - k.1)) = l := Fin.ext (by dsimp; omega)
      rw [hi', hj', hl']
      exact ⟨h1, h2⟩
  · rintro ⟨hα, hβ⟩ i j l hij hjl ⟨h1, h2⟩
    rw [Fin.lt_def] at hij hjl h1 h2
    by_cases hlk : l.1 < k.1
    · have hik : i.1 < k.1 := by omega
      have hjk : j.1 < k.1 := by omega
      rw [gluePerm_val_lt k α β i hik, gluePerm_val_lt k α β l hlk] at h1
      rw [gluePerm_val_lt k α β j hjk, gluePerm_val_lt k α β l hlk] at h2
      exact hα ⟨i.1, hik⟩ ⟨j.1, hjk⟩ ⟨l.1, hlk⟩ hij hjl ⟨by omega, by omega⟩
    · by_cases hik : k.1 < i.1
      · have hjk : k.1 < j.1 := by omega
        have hlk' : k.1 < l.1 := by omega
        rw [gluePerm_val_gt k α β i hik, gluePerm_val_gt k α β l hlk'] at h1
        rw [gluePerm_val_gt k α β j hjk, gluePerm_val_gt k α β l hlk'] at h2
        exact hβ ⟨i.1 - k.1 - 1, by omega⟩ ⟨j.1 - k.1 - 1, by omega⟩ ⟨l.1 - k.1 - 1, by omega⟩
          (by rw [Fin.lt_def]; dsimp; omega) (by rw [Fin.lt_def]; dsimp; omega) ⟨h1, h2⟩
      · by_cases hi_eq : i.1 = k.1
        · have heq : i = k := Fin.ext hi_eq
          rw [heq, gluePerm_val_eq] at h1
          have := (gluePerm k α β l).2
          simp at h1; omega
        · have hi_lt : i.1 < k.1 := by omega
          by_cases hl_eq : l.1 = k.1
          · have heq : l = k := Fin.ext hl_eq
            rw [heq, gluePerm_val_eq] at h2
            have := (gluePerm k α β j).2
            simp at h2; omega
          · have hl_gt : k.1 < l.1 := by omega
            rw [gluePerm_val_lt k α β i hi_lt, gluePerm_val_gt k α β l hl_gt] at h1
            have := (β ⟨l.1 - k.1 - 1, by omega⟩).2
            omega

lemma nwCount_gluePerm_lt {n : ℕ} (k : Fin (n + 1))
    (α : Equiv.Perm (Fin k.1)) (β : Equiv.Perm (Fin (n - k.1)))
    (j : Fin (n + 1)) (hjk : j.1 < k.1) :
    nwCount (gluePerm k α β) j = nwCount α ⟨j.1, hjk⟩ := by
  dsimp only [nwCount]
  apply Finset.card_bij (fun i hi => ⟨i.1, by
    rw [Finset.mem_filter] at hi
    rw [Fin.lt_def] at hi
    omega⟩)
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, hi.2.1, ?_⟩
    have hlt := hi.2.2
    rw [Fin.lt_def] at hlt ⊢
    rw [gluePerm_val_lt k α β j hjk, gluePerm_val_lt k α β i (by have := hi.2.1; rw [Fin.lt_def] at this; omega)] at hlt
    omega
  · intro i1 _ i2 _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i hi
    rw [Finset.mem_filter] at hi
    refine ⟨⟨i.1, by omega⟩, ?_, Fin.ext rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hi.2.1, ?_⟩
    rw [Fin.lt_def, gluePerm_val_lt k α β j hjk, gluePerm_val_lt k α β _ i.2]
    have hi' : (⟨(⟨i.1, by omega⟩ : Fin (n + 1)).1, i.2⟩ : Fin k.1) = i := Fin.ext rfl
    rw [hi']
    have hlt := hi.2.2
    rw [Fin.lt_def] at hlt
    omega

lemma nwCount_gluePerm_eq {n : ℕ} (k : Fin (n + 1))
    (α : Equiv.Perm (Fin k.1)) (β : Equiv.Perm (Fin (n - k.1))) :
    nwCount (gluePerm k α β) k = 0 := by
  dsimp only [nwCount]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ ⟨_, hlt⟩
  rw [gluePerm_val_eq, Fin.lt_def] at hlt
  have := (gluePerm k α β i).2
  simp at hlt; omega

lemma nwCount_gluePerm_gt {n : ℕ} (k : Fin (n + 1))
    (α : Equiv.Perm (Fin k.1)) (β : Equiv.Perm (Fin (n - k.1)))
    (j : Fin (n + 1)) (hjk : k.1 < j.1) :
    nwCount (gluePerm k α β) j = (k.1 + 1) + nwCount β ⟨j.1 - k.1 - 1, by omega⟩ := by
  dsimp only [nwCount]
  set S := Finset.univ.filter (fun i : Fin (n + 1) => i < j ∧ gluePerm k α β j < gluePerm k α β i)
  have hsplit := (Finset.card_filter_add_card_filter_not (s := S) (p := fun i : Fin (n + 1) => i.1 ≤ k.1)).symm
  rw [hsplit]
  congr 1
  · -- Elements `i ≤ k`: ALL `k + 1` of them lie in `S`!
    have hcard_le : (S.filter fun i : Fin (n + 1) => i.1 ≤ k.1).card =
        (Finset.univ : Finset (Fin (k.1 + 1))).card := by
      symm
      apply Finset.card_bij (fun r _ => ⟨r.1, by omega⟩)
      · intro r _
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, by rw [Fin.lt_def]; dsimp; omega, ?_⟩, by dsimp; omega⟩
        rw [Fin.lt_def, gluePerm_val_gt k α β j hjk]
        have hβlt := (β ⟨j.1 - k.1 - 1, by omega⟩).2
        by_cases hr : r.1 < k.1
        · rw [gluePerm_val_lt k α β _ hr]; omega
        · have heq : (⟨r.1, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
          rw [heq, gluePerm_val_eq]; simp; omega
      · intro r1 _ r2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hcard_le, Finset.card_univ, Fintype.card_fin]
  · -- Elements `i > k` in `S`: biject with NW elements of `⟨j - k - 1, _⟩` in `β`!
    apply Finset.card_bij (fun i hi => ⟨i.1 - k.1 - 1, by
      rw [Finset.mem_filter] at hi; omega⟩)
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_filter] at hi
      rw [Finset.mem_filter]
      have hik : k.1 < i.1 := by omega
      have hij : i.1 < j.1 := hi.1.2.1
      refine ⟨Finset.mem_univ _, by rw [Fin.lt_def]; dsimp; omega, ?_⟩
      have hlt := hi.1.2.2
      rw [Fin.lt_def, gluePerm_val_gt k α β j hjk, gluePerm_val_gt k α β i hik] at hlt
      exact hlt
    · intro i1 hi1 i2 hi2 h
      rw [Finset.mem_filter] at hi1 hi2
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro r hr
      rw [Finset.mem_filter] at hr
      refine ⟨⟨k.1 + 1 + r.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, by rw [Fin.lt_def]; dsimp; have := hr.2.1; rw [Fin.lt_def] at this; dsimp at this; omega, ?_⟩,
        by dsimp; omega⟩
      rw [Fin.lt_def, gluePerm_val_gt k α β j hjk, gluePerm_val_gt k α β _ (by dsimp; omega)]
      have hsub : (⟨(⟨k.1 + 1 + r.1, by omega⟩ : Fin (n + 1)).1 - k.1 - 1, by omega⟩ : Fin (n - k.1)) = r := Fin.ext (by dsimp; omega)
      rw [hsub]
      exact hr.2.2

lemma gluePerm_good_iff {n b : ℕ} (hb : 1 ≤ b) (k : Fin (n + 1))
    (α : Equiv.Perm (Fin k.1)) (β : Equiv.Perm (Fin (n - k.1))) :
    Good b (gluePerm k α β) ↔
      Good b α ∧ (k.1 = n ∨ (k.1 + 1 < b ∧ Good (b - (k.1 + 1)) β)) := by
  dsimp only [Good]
  rw [gluePerm_avoids132_iff]
  constructor
  · rintro ⟨⟨hα, hβ⟩, hnw⟩
    refine ⟨⟨hα, fun i => ?_⟩, ?_⟩
    · have := hnw ⟨i.1, by omega⟩
      rwa [nwCount_gluePerm_lt k α β _ i.2] at this
    · by_cases hkn : k.1 = n
      · left; exact hkn
      · right
        have hpos : 0 < n - k.1 := by omega
        have h0 := hnw ⟨k.1 + 1, by omega⟩
        rw [nwCount_gluePerm_gt k α β _ (by dsimp; omega)] at h0
        refine ⟨by omega, hβ, fun r => ?_⟩
        have hr := hnw ⟨k.1 + 1 + r.1, by omega⟩
        rw [nwCount_gluePerm_gt k α β _ (by dsimp; omega)] at hr
        have hsub : (⟨(⟨k.1 + 1 + r.1, by omega⟩ : Fin (n + 1)).1 - k.1 - 1, by omega⟩ : Fin (n - k.1)) = r := Fin.ext (by dsimp; omega)
        rw [hsub] at hr
        omega
  · rintro ⟨⟨hα, hnwα⟩, hright⟩
    rcases hright with hkn | ⟨hklt, hβ, hnwβ⟩
    · refine ⟨⟨hα, ?_⟩, ?_⟩
      · intro i; exfalso; have := i.2; omega
      · intro j
        by_cases hjk : j.1 < k.1
        · rw [nwCount_gluePerm_lt k α β j hjk]; exact hnwα ⟨j.1, hjk⟩
        · have heq : j = k := Fin.ext (by omega)
          rw [heq, nwCount_gluePerm_eq]; omega
    · refine ⟨⟨hα, hβ⟩, fun j => ?_⟩
      by_cases hjk : j.1 < k.1
      · rw [nwCount_gluePerm_lt k α β j hjk]; exact hnwα ⟨j.1, hjk⟩
      · by_cases heq : j.1 = k.1
        · have hj : j = k := Fin.ext heq
          rw [hj, nwCount_gluePerm_eq]; omega
        · rw [nwCount_gluePerm_gt k α β j (by omega)]
          have := hnwβ ⟨j.1 - k.1 - 1, by omega⟩
          omega

/-- Every 132-avoiding permutation of `Fin (n + 1)` is of the form `gluePerm k α β`. -/
lemma exists_gluePerm_of_avoids132 {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (hσ : Avoids132 σ) :
    ∃ (k : Fin (n + 1)) (α : Equiv.Perm (Fin k.1)) (β : Equiv.Perm (Fin (n - k.1))),
      σ = gluePerm k α β := by
  let k : Fin (n + 1) := σ.symm (Fin.last n)
  have hσk : σ k = Fin.last n := σ.apply_symm_apply (Fin.last n)
  -- Every `i < k` and `j > k` satisfy `σ j < σ i`!
  have hsep : ∀ i j : Fin (n + 1), i.1 < k.1 → k.1 < j.1 → (σ j).1 < (σ i).1 := by
    intro i j hik hkj
    by_contra hle
    have hneq : σ i ≠ σ j := fun h => by have := congrArg Fin.val (σ.injective h); omega
    have hlt : σ i < σ j := by
      rw [Fin.lt_def]
      have : (σ i).1 ≠ (σ j).1 := fun h => hneq (Fin.ext h)
      omega
    have hjk_lt : σ j < σ k := by
      rw [hσk, Fin.lt_def]
      have hne : σ j ≠ Fin.last n := fun h => by
        have := σ.injective (h.trans hσk.symm)
        have := congrArg Fin.val this; omega
      have h2 := (σ j).2
      simp only [Fin.val_last]
      have : (σ j).1 ≠ n := fun h => hne (Fin.ext h)
      omega
    exact hσ i k j hik hkj ⟨hlt, hjk_lt⟩
  -- Therefore `i < k → n - k ≤ σ i` and `j > k → σ j < n - k`!
  have hleft_ge : ∀ i : Fin (n + 1), i.1 < k.1 → n - k.1 ≤ (σ i).1 := by
    intro i hik
    have hsub : (Finset.univ.filter fun j : Fin (n + 1) => k.1 < j.1).image σ ⊆
        Finset.univ.filter fun v : Fin (n + 1) => v.1 < (σ i).1 := by
      intro v hv
      rw [Finset.mem_image] at hv
      rcases hv with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, hsep i j hik hj.2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ σ.injective] at hcard
    have hc1 : (Finset.univ.filter fun j : Fin (n + 1) => k.1 < j.1).card = n - k.1 := by
      rw [show n - k.1 = (Finset.univ : Finset (Fin (n - k.1))).card by simp]
      symm
      apply Finset.card_bij (fun r _ => ⟨k.1 + 1 + r.1, by omega⟩)
      · intro r _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro r1 _ r2 _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
      · intro j hj; rw [Finset.mem_filter] at hj
        exact ⟨⟨j.1 - k.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    have hc2 : (Finset.univ.filter fun v : Fin (n + 1) => v.1 < (σ i).1).card = (σ i).1 := by
      conv_rhs => rw [show (σ i).1 = (Finset.univ : Finset (Fin (σ i).1)).card by simp]
      symm
      apply Finset.card_bij (fun r _ => ⟨r.1, by have := (σ i).2; omega⟩)
      · intro r _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, r.2⟩
      · intro r1 _ r2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro v hv; rw [Finset.mem_filter] at hv
        exact ⟨⟨v.1, hv.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    omega
  have hright_lt : ∀ j : Fin (n + 1), k.1 < j.1 → (σ j).1 < n - k.1 := by
    intro j hkj
    have hsub : (Finset.univ.filter fun i : Fin (n + 1) => i.1 ≤ k.1).image σ ⊆
        Finset.univ.filter fun v : Fin (n + 1) => (σ j).1 < v.1 := by
      intro v hv
      rw [Finset.mem_image] at hv
      rcases hv with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases hik : i.1 < k.1
      · exact hsep i j hik hkj
      · have heq : i = k := Fin.ext (by omega)
        rw [heq, hσk]
        have hne : σ j ≠ Fin.last n := fun h => by
          have := congrArg Fin.val (σ.injective (h.trans hσk.symm)); omega
        have h2 := (σ j).2
        simp only [Fin.val_last]
        have : (σ j).1 ≠ n := fun h => hne (Fin.ext h)
        omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ σ.injective] at hcard
    have hc1 : (Finset.univ.filter fun i : Fin (n + 1) => i.1 ≤ k.1).card = k.1 + 1 := by
      conv_rhs => rw [show k.1 + 1 = (Finset.univ : Finset (Fin (k.1 + 1))).card by simp]
      symm
      apply Finset.card_bij (fun r _ => ⟨r.1, by omega⟩)
      · intro r _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro r1 _ r2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi; rw [Finset.mem_filter] at hi
        exact ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hc2 : (Finset.univ.filter fun v : Fin (n + 1) => (σ j).1 < v.1).card = n - (σ j).1 := by
      conv_rhs => rw [show n - (σ j).1 = (Finset.univ : Finset (Fin (n - (σ j).1))).card by simp]
      symm
      apply Finset.card_bij (fun r _ => ⟨(σ j).1 + 1 + r.1, by omega⟩)
      · intro r _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro r1 _ r2 _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
      · intro v hv; rw [Finset.mem_filter] at hv
        exact ⟨⟨v.1 - (σ j).1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    omega
  -- Construct `α : Perm (Fin k.1)` and `β : Perm (Fin (n - k.1))` via `Equiv.ofBijective`!
  have hα_lt : ∀ i : Fin k.1, (σ ⟨i.1, by omega⟩).1 < n := by
    intro i
    have hne : σ ⟨i.1, by omega⟩ ≠ Fin.last n := fun h => by
      have := congrArg Fin.val (σ.injective (h.trans hσk.symm))
      dsimp at this; omega
    have h2 := (σ ⟨i.1, by omega⟩).2
    have : (σ ⟨i.1, by omega⟩).1 ≠ n := fun h => hne (Fin.ext h)
    omega
  let αf : Fin k.1 → Fin k.1 := fun i =>
    ⟨(σ ⟨i.1, by omega⟩).1 - (n - k.1), by
      have := hα_lt i
      have := hleft_ge ⟨i.1, by omega⟩ i.2
      omega⟩
  have hα_inj : Function.Injective αf := by
    intro i1 i2 h
    have hv := congrArg Fin.val h
    dsimp only [αf] at hv
    have hge1 := hleft_ge ⟨i1.1, by omega⟩ i1.2
    have hge2 := hleft_ge ⟨i2.1, by omega⟩ i2.2
    have heq : σ ⟨i1.1, by omega⟩ = σ ⟨i2.1, by omega⟩ := Fin.ext (by omega)
    exact Fin.ext (by simpa using congrArg Fin.val (σ.injective heq))
  let α : Equiv.Perm (Fin k.1) := Equiv.ofBijective αf (Finite.injective_iff_bijective.mp hα_inj)
  let βf : Fin (n - k.1) → Fin (n - k.1) := fun r =>
    ⟨(σ ⟨k.1 + 1 + r.1, by omega⟩).1, hright_lt ⟨k.1 + 1 + r.1, by omega⟩ (by dsimp; omega)⟩
  have hβ_inj : Function.Injective βf := by
    intro r1 r2 h
    have hv := congrArg Fin.val h
    dsimp only [βf] at hv
    have heq : σ ⟨k.1 + 1 + r1.1, by omega⟩ = σ ⟨k.1 + 1 + r2.1, by omega⟩ := Fin.ext hv
    have hval := congrArg Fin.val (σ.injective heq)
    dsimp only at hval
    exact Fin.ext (by omega)
  let β : Equiv.Perm (Fin (n - k.1)) := Equiv.ofBijective βf (Finite.injective_iff_bijective.mp hβ_inj)
  refine ⟨k, α, β, ?_⟩
  ext i
  by_cases hik : i.1 < k.1
  · rw [gluePerm_val_lt k α β i hik]
    dsimp only [α]
    rw [Equiv.ofBijective_apply]
    dsimp only [αf]
    have hge := hleft_ge i hik
    have hi_eq : (⟨i.1, by omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
    rw [hi_eq]; omega
  · by_cases heq : i.1 = k.1
    · have hi : i = k := Fin.ext heq
      rw [hi, gluePerm_val_eq, hσk]
    · rw [gluePerm_val_gt k α β i (by omega)]
      dsimp only [β]
      rw [Equiv.ofBijective_apply]
      dsimp only [βf]
      have hi_eq : (⟨k.1 + 1 + (i.1 - k.1 - 1), by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
      rw [hi_eq]

lemma gluePerm_injective {n : ℕ}
    {k1 k2 : Fin (n + 1)}
    {α1 : Equiv.Perm (Fin k1.1)} {β1 : Equiv.Perm (Fin (n - k1.1))}
    {α2 : Equiv.Perm (Fin k2.1)} {β2 : Equiv.Perm (Fin (n - k2.1))}
    (h : gluePerm k1 α1 β1 = gluePerm k2 α2 β2) :
    k1 = k2 := by
  have h1 := gluePerm_val_eq k1 α1 β1
  have h2 := gluePerm_val_eq k2 α2 β2
  rw [h] at h1
  exact (gluePerm k2 α2 β2).injective (h1.trans h2.symm)

lemma gluePerm_same_k_injective {n : ℕ} (k : Fin (n + 1))
    {α1 α2 : Equiv.Perm (Fin k.1)} {β1 β2 : Equiv.Perm (Fin (n - k.1))}
    (h : gluePerm k α1 β1 = gluePerm k α2 β2) :
    α1 = α2 ∧ β1 = β2 := by
  constructor
  · ext i
    have hi := congrArg (fun σ => (σ ⟨i.1, by omega⟩).1) h
    rw [gluePerm_val_lt k α1 β1 _ i.2, gluePerm_val_lt k α2 β2 _ i.2] at hi
    have hi' : (⟨(⟨i.1, by omega⟩ : Fin (n + 1)).1, i.2⟩ : Fin k.1) = i := Fin.ext rfl
    rw [hi'] at hi
    omega
  · ext r
    have hr := congrArg (fun σ => (σ ⟨k.1 + 1 + r.1, by omega⟩).1) h
    have hgt : k.1 < (⟨k.1 + 1 + r.1, by omega⟩ : Fin (n + 1)).1 := by dsimp; omega
    rw [gluePerm_val_gt k α1 β1 _ hgt, gluePerm_val_gt k α2 β2 _ hgt] at hr
    have hsub : (⟨(⟨k.1 + 1 + r.1, by omega⟩ : Fin (n + 1)).1 - k.1 - 1, by omega⟩ : Fin (n - k.1)) = r :=
      Fin.ext (by dsimp; omega)
    rw [hsub] at hr
    exact hr

/-! ## Step 3: Universal Recurrence for `goodCount b n` -/

lemma goodCount_zero (b : ℕ) : goodCount b 0 = 1 := by
  dsimp only [goodCount]
  have huniv : Finset.univ.filter (fun σ : Equiv.Perm (Fin 0) => Good b σ) = Finset.univ := by
    ext σ
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, iff_true, Good, Avoids132]
    exact ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
  rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_zero]

lemma goodCount_succ (b n : ℕ) (hb : 1 ≤ b) :
    goodCount b (n + 1) =
      goodCount b n +
        ∑ k ∈ Finset.range (min n (b - 1)), goodCount b k * goodCount (b - (k + 1)) (n - k) := by
  dsimp only [goodCount]
  set S := Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => Good b σ)
  -- Partition `S` by `k = σ.symm (Fin.last n)`!
  have hfiber : S.card =
      ∑ k : Fin (n + 1), (S.filter fun σ => σ.symm (Fin.last n) = k).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext σ; simp
    · intro k1 _ k2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hfiber, Fin.sum_univ_castSucc]
  -- Last term `k = Fin.last n`: equals `goodCount b n`!
  have hlast : (S.filter fun σ => σ.symm (Fin.last n) = Fin.last n).card =
      (Finset.univ.filter (fun α : Equiv.Perm (Fin n) => Good b α)).card := by
    symm
    apply Finset.card_bij (fun α _ => gluePerm (Fin.last n) α (Equiv.refl _))
    · intro α hα
      rw [Finset.mem_filter] at hα
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, (gluePerm_good_iff hb (Fin.last n) α (Equiv.refl _)).mpr
        ⟨hα.2, Or.inl (by simp)⟩⟩, ?_⟩
      apply (gluePerm (Fin.last n) α (Equiv.refl _)).injective
      rw [Equiv.apply_symm_apply, gluePerm_val_eq]
    · intro α1 _ α2 _ h
      exact (gluePerm_same_k_injective (Fin.last n) h).1
    · intro σ hσ
      rw [Finset.mem_filter, Finset.mem_filter] at hσ
      obtain ⟨k, α, β, rfl⟩ := exists_gluePerm_of_avoids132 σ hσ.1.2.1
      have hk : k = Fin.last n := by
        have h1 : (gluePerm k α β).symm (Fin.last n) = k := by
          apply (gluePerm k α β).injective
          rw [Equiv.apply_symm_apply, gluePerm_val_eq]
        exact h1.symm.trans hσ.2
      subst hk
      have hβ : β = Equiv.refl _ := by ext r; exact Fin.elim0 (Fin.cast (by simp) r)
      subst hβ
      have hα := ((gluePerm_good_iff hb (Fin.last n) α (Equiv.refl _)).mp hσ.1.2).1
      exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩, rfl⟩
  rw [hlast, add_comm]
  congr 1
  -- Remaining terms `k : Fin n` (`k.1 < n`)
  have hterm : ∀ k : Fin n,
      (S.filter fun σ => σ.symm (Fin.last n) = k.castSucc).card =
        if k.1 < b - 1 then
          (Finset.univ.filter (fun α : Equiv.Perm (Fin k.1) => Good b α)).card *
            (Finset.univ.filter (fun β : Equiv.Perm (Fin (n - k.1)) => Good (b - (k.1 + 1)) β)).card
        else 0 := by
    intro k
    by_cases hkb : k.1 < b - 1
    · rw [if_pos hkb, ← Finset.card_product]
      symm
      apply Finset.card_bij (fun p _ => gluePerm k.castSucc p.1 p.2)
      · rintro ⟨α, β⟩ hp
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, (gluePerm_good_iff hb k.castSucc α β).mpr
          ⟨hp.1.2, Or.inr ⟨by simp; omega, hp.2.2⟩⟩⟩, ?_⟩
        apply (gluePerm k.castSucc α β).injective
        rw [Equiv.apply_symm_apply, gluePerm_val_eq]
      · rintro ⟨α1, β1⟩ _ ⟨α2, β2⟩ _ h
        obtain ⟨h1, h2⟩ := gluePerm_same_k_injective k.castSucc h
        exact Prod.ext h1 h2
      · intro σ hσ
        rw [Finset.mem_filter, Finset.mem_filter] at hσ
        obtain ⟨k', α, β, rfl⟩ := exists_gluePerm_of_avoids132 σ hσ.1.2.1
        have hk' : k' = k.castSucc := by
          have h1 : (gluePerm k' α β).symm (Fin.last n) = k' := by
            apply (gluePerm k' α β).injective
            rw [Equiv.apply_symm_apply, gluePerm_val_eq]
          exact h1.symm.trans hσ.2
        subst hk'
        have hgood := (gluePerm_good_iff hb k.castSucc α β).mp hσ.1.2
        have hne : k.castSucc.1 ≠ n := by simp; omega
        rcases hgood.2 with hkn | ⟨_, hβ⟩
        · exact absurd hkn hne
        · exact ⟨⟨α, β⟩, Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood.1⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩⟩, rfl⟩
    · rw [if_neg hkb, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ hσ hsym
      rw [Finset.mem_filter] at hσ
      obtain ⟨k', α, β, rfl⟩ := exists_gluePerm_of_avoids132 σ hσ.2.1
      have hk' : k' = k.castSucc := by
        have h1 : (gluePerm k' α β).symm (Fin.last n) = k' := by
          apply (gluePerm k' α β).injective
          rw [Equiv.apply_symm_apply, gluePerm_val_eq]
        exact h1.symm.trans hsym
      subst hk'
      have hgood := (gluePerm_good_iff hb k.castSucc α β).mp hσ.2
      rcases hgood.2 with hkn | ⟨hklt, _⟩
      · simp at hkn; omega
      · simp at hklt; omega
  rw [Finset.sum_congr rfl fun k _ => hterm k, Fin.sum_univ_eq_sum_range
    (fun k => if k < b - 1 then
      (Finset.univ.filter (fun α : Equiv.Perm (Fin k) => Good b α)).card *
        (Finset.univ.filter (fun β : Equiv.Perm (Fin (n - k)) => Good (b - (k + 1)) β)).card
      else 0)]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range n).filter (fun k => k < b - 1) = Finset.range (min n (b - 1)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]

/-! ## Step 4: Closed Forms for `b = 1, 2, 3, 4` -/

lemma goodCount_one (n : ℕ) : goodCount 1 n = 1 := by
  induction n with
  | zero => exact goodCount_zero 1
  | succ n ih =>
    rw [goodCount_succ 1 n (by omega)]
    simp [ih]

lemma goodCount_two (n : ℕ) (hn : 1 ≤ n) : goodCount 2 n = n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [goodCount_succ 2 0 (by omega)]
    simp [goodCount_zero]
  | succ n hn ih =>
    rw [goodCount_succ 2 n (by omega)]
    have hmin : min n (2 - 1) = 1 := by omega
    rw [hmin, Finset.sum_range_one, ih, goodCount_zero, goodCount_one]

lemma goodCount_three_two : goodCount 3 2 = 2 := by
  have h1 : goodCount 3 1 = 1 := by
    rw [goodCount_succ 3 0 (by omega)]; simp [goodCount_zero]
  rw [goodCount_succ 3 1 (by omega)]
  have hmin : min 1 (3 - 1) = 1 := by omega
  rw [hmin, Finset.sum_range_one, h1, goodCount_zero, goodCount_two 1 le_rfl]

lemma goodCount_three (n : ℕ) (hn : 2 ≤ n) : 2 * goodCount 3 n = n * (n + 1) - 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [goodCount_three_two]
  | succ n hn ih =>
    rw [goodCount_succ 3 n (by omega)]
    have hmin : min n (3 - 1) = 2 := by omega
    rw [hmin, Finset.sum_range_succ, Finset.sum_range_one]
    have h31 : goodCount 3 1 = 1 := by
      rw [goodCount_succ 3 0 (by omega)]; simp [goodCount_zero]
    rw [goodCount_zero, h31, Nat.sub_zero, goodCount_two n (by omega), goodCount_one]
    have hge : 2 ≤ n * (n + 1) := by nlinarith
    have hge2 : 2 ≤ (n + 1) * (n + 1 + 1) := by nlinarith
    zify [hge, hge2] at ih ⊢
    linarith

lemma goodCount_four_small :
    goodCount 4 0 = 1 ∧ goodCount 4 1 = 1 ∧ goodCount 4 2 = 2 ∧ goodCount 4 3 = 5 := by
  have h0 : goodCount 4 0 = 1 := goodCount_zero 4
  have h1 : goodCount 4 1 = 1 := by
    rw [goodCount_succ 4 0 (by omega)]; simp [h0]
  have h2 : goodCount 4 2 = 2 := by
    rw [goodCount_succ 4 1 (by omega)]
    have hmin : min 1 (4 - 1) = 1 := by omega
    have h31 : goodCount 3 1 = 1 := by
      rw [goodCount_succ 3 0 (by omega)]; simp [goodCount_zero]
    rw [hmin, Finset.sum_range_one, h1, h0, h31]
  have h3 : goodCount 4 3 = 5 := by
    rw [goodCount_succ 4 2 (by omega)]
    have hmin : min 2 (4 - 1) = 2 := by omega
    rw [hmin, Finset.sum_range_succ, Finset.sum_range_one, h2, h0, h1, Nat.sub_zero,
        goodCount_three_two, goodCount_two 1 le_rfl]
    norm_num
  exact ⟨h0, h1, h2, h3⟩

lemma goodCount_four_mul_six (n : ℕ) (hn : 3 ≤ n) :
    6 * goodCount 4 n = (n + 3) * (n ^ 2 - 4) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [goodCount_four_small.2.2.2]
    norm_num
  | succ n hn ih =>
    rw [goodCount_succ 4 n (by omega)]
    have hmin : min n (4 - 1) = 3 := by omega
    rw [hmin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hs := goodCount_four_small
    rw [hs.1, hs.2.1, hs.2.2.1, Nat.sub_zero, goodCount_two (n - 1) (by omega), goodCount_one]
    have h3 := goodCount_three n (by omega)
    have hge1 : 4 ≤ n ^ 2 := by nlinarith
    have hge2 : 4 ≤ (n + 1) ^ 2 := by nlinarith
    have hge3 : 2 ≤ n * (n + 1) := by nlinarith
    have hge4 : 1 ≤ n := by omega
    zify [hge1, hge2, hge3, hge4] at ih h3 ⊢
    linarith

/-! ## Step 5: All Three OEIS A212346 Conjectures -/

lemma claim_closed_form (n : ℕ) (hn : 3 ≤ n) :
    A212346 n = (n + 3) * (n ^ 2 - 4) / 6 := by
  rw [A212346_eq_goodCount, ← goodCount_four_mul_six n hn, Nat.mul_div_cancel_left _ (by omega)]

lemma A212346_val_int (n : ℕ) (hn : 3 ≤ n) :
    6 * (A212346 n : ℤ) = ((n : ℤ) + 3) * ((n : ℤ) ^ 2 - 4) := by
  have h := goodCount_four_mul_six n hn
  rw [← A212346_eq_goodCount] at h
  have hge : 4 ≤ n ^ 2 := by nlinarith
  zify [hge] at h
  exact h

lemma A212346_small :
    A212346 0 = 1 ∧ A212346 1 = 1 ∧ A212346 2 = 2 ∧ A212346 3 = 5 ∧
    A212346 4 = 14 ∧ A212346 5 = 28 ∧ A212346 6 = 48 := by
  have hs := goodCount_four_small
  have h0 : A212346 0 = 1 := by rw [A212346_eq_goodCount]; exact hs.1
  have h1 : A212346 1 = 1 := by rw [A212346_eq_goodCount]; exact hs.2.1
  have h2 : A212346 2 = 2 := by rw [A212346_eq_goodCount]; exact hs.2.2.1
  have h3 : A212346 3 = 5 := by rw [A212346_eq_goodCount]; exact hs.2.2.2
  have h4 : A212346 4 = 14 := by rw [claim_closed_form 4 (by omega)]; norm_num
  have h5 : A212346 5 = 28 := by rw [claim_closed_form 5 (by omega)]; norm_num
  have h6 : A212346 6 = 48 := by rw [claim_closed_form 6 (by omega)]; norm_num
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

lemma claim_barker_rec (n : ℕ) (hn : 6 < n) :
    (A212346 n : ℤ) =
      4 * (A212346 (n - 1) : ℤ) - 6 * (A212346 (n - 2) : ℤ) +
        4 * (A212346 (n - 3) : ℤ) - (A212346 (n - 4) : ℤ) := by
  have h0 := A212346_val_int n (by omega)
  have h1 := A212346_val_int (n - 1) (by omega)
  have h2 := A212346_val_int (n - 2) (by omega)
  have h3 := A212346_val_int (n - 3) (by omega)
  have h4 := A212346_val_int (n - 4) (by omega)
  have c1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have c2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have c3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  have c4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
  rw [c1] at h1; rw [c2] at h2; rw [c3] at h3; rw [c4] at h4
  linarith

lemma claim_barker_gf :
    (PowerSeries.X - (1 : PowerSeries ℤ)) ^ 4 * gfA212346 =
      2 * PowerSeries.X ^ 6 - 5 * PowerSeries.X ^ 5 + 3 * PowerSeries.X ^ 4 -
        PowerSeries.X ^ 3 + 4 * PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1 := by
  have hexp : (PowerSeries.X - (1 : PowerSeries ℤ)) ^ 4 =
      PowerSeries.X ^ 4 - 4 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 -
        4 * PowerSeries.X + 1 := by ring
  rw [hexp]
  ext n
  have hcoeff_lhs :
      PowerSeries.coeff n
        ((PowerSeries.X ^ 4 - 4 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 -
          4 * PowerSeries.X + 1) * gfA212346) =
        (if 4 ≤ n then (A212346 (n - 4) : ℤ) else 0) -
          4 * (if 3 ≤ n then (A212346 (n - 3) : ℤ) else 0) +
          6 * (if 2 ≤ n then (A212346 (n - 2) : ℤ) else 0) -
          4 * (if 1 ≤ n then (A212346 (n - 1) : ℤ) else 0) +
          (A212346 n : ℤ) := by
    have hmul :
        (PowerSeries.X ^ 4 - 4 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 -
            4 * PowerSeries.X + 1) * gfA212346 =
          PowerSeries.X ^ 4 * gfA212346 - PowerSeries.C 4 * (PowerSeries.X ^ 3 * gfA212346) +
            PowerSeries.C 6 * (PowerSeries.X ^ 2 * gfA212346) -
            PowerSeries.C 4 * (PowerSeries.X ^ 1 * gfA212346) + gfA212346 := by
      have h4 : (4 : PowerSeries ℤ) = PowerSeries.C 4 := rfl
      have h6 : (6 : PowerSeries ℤ) = PowerSeries.C 6 := rfl
      rw [← h4, ← h6]; ring
    rw [hmul]
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      gfA212346, PowerSeries.coeff_mk]
  rw [hcoeff_lhs]
  have hcoeff_rhs :
      PowerSeries.coeff n
        (2 * PowerSeries.X ^ 6 - 5 * PowerSeries.X ^ 5 + 3 * PowerSeries.X ^ 4 -
          PowerSeries.X ^ 3 + 4 * PowerSeries.X ^ 2 - 3 * PowerSeries.X + (1 : PowerSeries ℤ)) =
        2 * (if n = 6 then 1 else 0) - 5 * (if n = 5 then 1 else 0) +
          3 * (if n = 4 then 1 else 0) - (if n = 3 then 1 else 0) +
          4 * (if n = 2 then 1 else 0) - 3 * (if n = 1 then 1 else 0) +
          (if n = 0 then 1 else 0) := by
    have h2 : (2 : PowerSeries ℤ) = PowerSeries.C 2 := rfl
    have h5 : (5 : PowerSeries ℤ) = PowerSeries.C 5 := rfl
    have h3 : (3 : PowerSeries ℤ) = PowerSeries.C 3 := rfl
    have h4 : (4 : PowerSeries ℤ) = PowerSeries.C 4 := rfl
    have hX1 : (PowerSeries.X : PowerSeries ℤ) = PowerSeries.X ^ 1 := (pow_one _).symm
    conv_lhs =>
      rw [h2, h5, h3, h4]
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X, PowerSeries.coeff_one]
  rw [hcoeff_rhs]
  have hs := A212346_small
  match n with
  | 0 => simp [hs.1]
  | 1 => simp [hs.1, hs.2.1]
  | 2 => simp [hs.1, hs.2.1, hs.2.2.1]
  | 3 => simp [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1]
  | 4 => simp [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1]
  | 5 => simp [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1]
  | 6 => simp [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2]
  | n + 7 =>
    have hrec := claim_barker_rec (n + 7) (by omega)
    simp only [show 4 ≤ n + 7 by omega, show 3 ≤ n + 7 by omega,
      show 2 ≤ n + 7 by omega, show 1 ≤ n + 7 by omega, ↓reduceIte,
      show ¬ n + 7 = 6 by omega, show ¬ n + 7 = 5 by omega,
      show ¬ n + 7 = 4 by omega, show ¬ n + 7 = 3 by omega,
      show ¬ n + 7 = 2 by omega, show ¬ n + 7 = 1 by omega,
      show ¬ n + 7 = 0 by omega]
    linarith

end A212346Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a212346.main :=
  ⟨A212346Proof.claim_closed_form, A212346Proof.claim_barker_rec, A212346Proof.claim_barker_gf⟩
