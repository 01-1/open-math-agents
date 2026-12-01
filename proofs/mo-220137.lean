import OMAStatements.S_mo_220137

open OMA.S_mo_220137 MeasureTheory Set

namespace OMA.P_mo_220137

private noncomputable def h (A : Set ℝ) : ℝ :=
  (volume (A ∩ Icc 0 (1 / 2))).toReal

private noncomputable def f (A : Set ℝ) : ℝ :=
  let m := (volume A).toReal
  if m ≤ 1 / 2 then m else 1 / 2 + (m - 1 / 2) / 2 + h A / 2

private lemma adm_measure_le_one {A : Set ℝ} (hA : Adm A) : volume A ≤ 1 := by
  calc volume A ≤ volume (Icc (0 : ℝ) 1) := measure_mono hA.2
    _ = 1 := by simp

private lemma adm_measure_ne_top {A : Set ℝ} (hA : Adm A) : volume A ≠ ⊤ :=
  (adm_measure_le_one hA).trans_lt ENNReal.one_lt_top |>.ne

private lemma adm_toReal_le_one {A : Set ℝ} (hA : Adm A) : (volume A).toReal ≤ 1 := by
  have := adm_measure_le_one hA
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top this

private lemma h_le_half {A : Set ℝ} : h A ≤ 1 / 2 := by
  have hm : volume (A ∩ Icc (0 : ℝ) (1 / 2)) ≤ volume (Icc (0 : ℝ) (1 / 2)) :=
    measure_mono inter_subset_right
  have h12 : volume (Icc (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 2) := by
    rw [Real.volume_Icc]
    norm_num
  rw [h12] at hm
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  simpa [h] using hto

private lemma g_additive : Additive (fun A => (volume A).toReal) := by
  intro A B hA hB hAB
  dsimp only
  rw [measure_union hAB hB.1, ENNReal.toReal_add (adm_measure_ne_top hA) (adm_measure_ne_top hB)]

private lemma adm_diff {A B : Set ℝ} (hA : Adm A) (hB : Adm B) : Adm (A \ B) :=
  ⟨hA.1.diff hB.1, sdiff_subset.trans hA.2⟩

end OMA.P_mo_220137

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220137.main) := by
  intro hmain
  have hf_null : ∀ A, Adm A → volume A = 0 → OMA.P_mo_220137.f A = 0 := by
    intro A _ hA0
    simp [OMA.P_mo_220137.f, hA0]
  have hf_mono : ∀ A B, Adm A → Adm B → A ⊆ B → OMA.P_mo_220137.f A ≤ OMA.P_mo_220137.f B := by
    intro A B hA hB hAB
    have hm : (volume A).toReal ≤ (volume B).toReal :=
      ENNReal.toReal_mono (OMA.P_mo_220137.adm_measure_ne_top hB) (measure_mono hAB)
    have hB_half_ne_top : volume (B ∩ Icc (0 : ℝ) (1 / 2)) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt
        ((OMA.P_mo_220137.adm_measure_le_one hB).trans_lt ENNReal.one_lt_top)).ne
    have hh : OMA.P_mo_220137.h A ≤ OMA.P_mo_220137.h B :=
      ENNReal.toReal_mono hB_half_ne_top (measure_mono (inter_subset_inter_left _ hAB))
    have hhB0 : 0 ≤ OMA.P_mo_220137.h B := ENNReal.toReal_nonneg
    dsimp [OMA.P_mo_220137.f]
    split_ifs <;> linarith
  have hf_one : OMA.P_mo_220137.f (Icc 0 1) = 1 := by
    have hv1 : (volume (Icc (0 : ℝ) 1)).toReal = 1 := by simp
    have hinter : Icc (0 : ℝ) 1 ∩ Icc (0 : ℝ) (1 / 2) = Icc 0 (1 / 2) :=
      inter_eq_right.mpr (Icc_subset_Icc_right (by norm_num))
    have hh1 : OMA.P_mo_220137.h (Icc 0 1) = 1 / 2 := by
      rw [OMA.P_mo_220137.h, hinter]
      simp
    dsimp [OMA.P_mo_220137.f]
    rw [hv1, hh1]
    norm_num
  have hg : ∃ g : Set ℝ → ℝ, Additive g ∧
      (∀ A, Adm A → OMA.P_mo_220137.f A = 0 → g A = 0) ∧
      (∀ A, Adm A → OMA.P_mo_220137.f A = 1 → g A = 1) ∧
      (∀ A B C, Adm A → Adm B → Adm C → A ⊆ B → B ⊆ C →
        OMA.P_mo_220137.f (C \ B) = OMA.P_mo_220137.f (B \ A) → g B = (g C + g A) / 2) := by
    refine ⟨fun A => (volume A).toReal, OMA.P_mo_220137.g_additive, ?_, ?_, ?_⟩
    · intro A _ hf0
      have hh0 : 0 ≤ OMA.P_mo_220137.h A := ENNReal.toReal_nonneg
      dsimp [OMA.P_mo_220137.f] at hf0
      split_ifs at hf0 <;> linarith
    · intro A hA hf1
      have hm1 : (volume A).toReal ≤ 1 := OMA.P_mo_220137.adm_toReal_le_one hA
      have hh1 : OMA.P_mo_220137.h A ≤ 1 / 2 := OMA.P_mo_220137.h_le_half
      dsimp [OMA.P_mo_220137.f] at hf1
      split_ifs at hf1 <;> linarith
    · intro A B C hA hB hC hAB hBC hf_eq
      have hBA : Adm (B \ A) := OMA.P_mo_220137.adm_diff hB hA
      have hCB : Adm (C \ B) := OMA.P_mo_220137.adm_diff hC hB
      have hdisj : Disjoint (C \ B) (B \ A) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        exact hx1.2 hx2.1
      have hsum_le : (volume (C \ B)).toReal + (volume (B \ A)).toReal ≤ 1 := by
        rw [← OMA.P_mo_220137.g_additive (C \ B) (B \ A) hCB hBA hdisj]
        exact OMA.P_mo_220137.adm_toReal_le_one ⟨hCB.1.union hBA.1, union_subset hCB.2 hBA.2⟩
      have hhCB0 : 0 ≤ OMA.P_mo_220137.h (C \ B) := ENNReal.toReal_nonneg
      have hhBA0 : 0 ≤ OMA.P_mo_220137.h (B \ A) := ENNReal.toReal_nonneg
      have hm_eq : (volume (C \ B)).toReal = (volume (B \ A)).toReal := by
        dsimp [OMA.P_mo_220137.f] at hf_eq
        split_ifs at hf_eq <;> linarith
      have hB_eq : B = A ∪ (B \ A) := (union_sdiff_cancel hAB).symm
      have hC_eq : C = B ∪ (C \ B) := (union_sdiff_cancel hBC).symm
      have hdisj1 : Disjoint A (B \ A) := disjoint_sdiff_self_right
      have hdisj2 : Disjoint B (C \ B) := disjoint_sdiff_self_right
      have hgB : (volume B).toReal = (volume A).toReal + (volume (B \ A)).toReal := by
        conv_lhs => rw [hB_eq]
        exact OMA.P_mo_220137.g_additive A (B \ A) hA hBA hdisj1
      have hgC : (volume C).toReal = (volume B).toReal + (volume (C \ B)).toReal := by
        conv_lhs => rw [hC_eq]
        exact OMA.P_mo_220137.g_additive B (C \ B) hB hCB hdisj2
      linarith
  obtain ⟨ν, hν, φ, hφ, hrep⟩ := hmain OMA.P_mo_220137.f hf_null hf_mono hf_one hg
  let X : Set ℝ := Ico 0 (1 / 4)
  let M : Set ℝ := Icc (1 / 4) (3 / 4)
  let Y : Set ℝ := Ioc (3 / 4) 1
  have hX : Adm X := ⟨measurableSet_Ico, Ico_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))⟩
  have hM : Adm M := ⟨measurableSet_Icc, Icc_subset_Icc (by norm_num) (by norm_num)⟩
  have hY : Adm Y := ⟨measurableSet_Ioc, Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))⟩
  have hXM : Adm (X ∪ M) := ⟨hX.1.union hM.1, union_subset hX.2 hM.2⟩
  have hYM : Adm (Y ∪ M) := ⟨hY.1.union hM.1, union_subset hY.2 hM.2⟩
  have hdisjX : Disjoint X M := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have : x < 1 / 4 := hx1.2
    have : 1 / 4 ≤ x := hx2.1
    linarith
  have hdisjY : Disjoint Y M := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have : 3 / 4 < x := hx1.1
    have : x ≤ 3 / 4 := hx2.2
    linarith
  have hfX : OMA.P_mo_220137.f X = 1 / 4 := by
    have hv : (volume X).toReal = 1 / 4 := by
      simp [X, Real.volume_Ico]
    dsimp [OMA.P_mo_220137.f]
    rw [hv]
    norm_num
  have hfY : OMA.P_mo_220137.f Y = 1 / 4 := by
    have hv : (volume Y).toReal = 1 / 4 := by
      simp [Y, Real.volume_Ioc]
      norm_num
    dsimp [OMA.P_mo_220137.f]
    rw [hv]
    norm_num
  have hνXY : ν X = ν Y := by
    apply hφ.injective
    rw [← hrep X hX, ← hrep Y hY, hfX, hfY]
  have hν_eq : ν (X ∪ M) = ν (Y ∪ M) := by
    rw [hν X M hX hM hdisjX, hν Y M hY hM hdisjY, hνXY]
  have hf_eq : OMA.P_mo_220137.f (X ∪ M) = OMA.P_mo_220137.f (Y ∪ M) := by
    rw [hrep (X ∪ M) hXM, hrep (Y ∪ M) hYM, hν_eq]
  have hXM_eq : X ∪ M = Icc (0 : ℝ) (3 / 4) := by
    ext x
    simp only [mem_union, mem_Ico, mem_Icc, X, M]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      rcases lt_or_ge x (1 / 4) with hlt | hge
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨hge, h2⟩
  have hYM_eq : Y ∪ M = Icc (1 / 4 : ℝ) 1 := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Icc, Y, M]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      rcases le_or_gt x (3 / 4) with hle | hgt
      · exact Or.inr ⟨h1, hle⟩
      · exact Or.inl ⟨hgt, h2⟩
  have hfXM : OMA.P_mo_220137.f (X ∪ M) = 7 / 8 := by
    rw [hXM_eq]
    have hv : (volume (Icc (0 : ℝ) (3 / 4))).toReal = 3 / 4 := by
      simp [Real.volume_Icc]
      norm_num
    have hinter : Icc (0 : ℝ) (3 / 4) ∩ Icc (0 : ℝ) (1 / 2) = Icc 0 (1 / 2) :=
      inter_eq_right.mpr (Icc_subset_Icc_right (by norm_num))
    have hh : OMA.P_mo_220137.h (Icc (0 : ℝ) (3 / 4)) = 1 / 2 := by
      rw [OMA.P_mo_220137.h, hinter]
      simp
    dsimp [OMA.P_mo_220137.f]
    rw [hv, hh]
    norm_num
  have hfYM : OMA.P_mo_220137.f (Y ∪ M) = 3 / 4 := by
    rw [hYM_eq]
    have hv : (volume (Icc (1 / 4 : ℝ) 1)).toReal = 3 / 4 := by
      simp [Real.volume_Icc]
      norm_num
    have hinter : Icc (1 / 4 : ℝ) 1 ∩ Icc (0 : ℝ) (1 / 2) = Icc (1 / 4) (1 / 2) := by
      ext x
      simp only [mem_inter_iff, mem_Icc]
      constructor
      · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; exact ⟨h1, h4⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, ⟨by linarith, h2⟩⟩
    have hh : OMA.P_mo_220137.h (Icc (1 / 4 : ℝ) 1) = 1 / 4 := by
      rw [OMA.P_mo_220137.h, hinter]
      simp
      norm_num
    dsimp [OMA.P_mo_220137.f]
    rw [hv, hh]
    norm_num
  rw [hfXM, hfYM] at hf_eq
  norm_num at hf_eq
