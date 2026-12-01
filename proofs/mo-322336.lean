import OMAStatements.S_mo_322336
import Mathlib

open OMA.S_mo_322336 Filter MeasureTheory ProbabilityTheory Finset Set
open scoped Topology BigOperators

namespace OMA.P_mo_322336

private noncomputable def negOrdered {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  -ordered x (Fin.rev i)

private lemma monotone_ordered {n : ℕ} (x : Fin n → ℝ) : Monotone (ordered x) :=
  Tuple.monotone_sort x

private lemma monotone_negOrdered {n : ℕ} (x : Fin n → ℝ) : Monotone (negOrdered x) := by
  intro i j hij
  unfold negOrdered
  exact neg_le_neg (monotone_ordered x (Fin.rev_le_rev.2 hij))

private lemma sum_ordered_comp {n : ℕ} (x : Fin n → ℝ) (g : ℝ → ℝ) :
    ∑ i : Fin n, g (ordered x i) = ∑ j : Fin n, g (x j) :=
  Equiv.sum_comp (Tuple.sort x) (fun j => g (x j))

private lemma sum_negOrdered_comp {n : ℕ} (x : Fin n → ℝ) (g : ℝ → ℝ) :
    ∑ i : Fin n, g (negOrdered x i) = ∑ j : Fin n, g (-x j) := by
  have h1 : ∑ i : Fin n, g (negOrdered x i) = ∑ i : Fin n, g (-ordered x i) :=
    Equiv.sum_comp Fin.revPerm (fun i => g (-ordered x i))
  rw [h1]
  exact sum_ordered_comp x (fun u => g (-u))

private lemma stat_sub_one_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    |statistic x - 1| ≤
      |(∑ j : Fin n, (x j ^ 2 - 1)) / (n : ℝ)| +
        (∑ i : Fin n, (ordered x i - negOrdered x i) ^ 2) / (2 * (n : ℝ)) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hid : -(∑ i : Fin n, ordered x i * ordered x (Fin.rev i)) =
      (∑ j : Fin n, x j ^ 2) - (1 / 2 : ℝ) * ∑ i : Fin n, (ordered x i - negOrdered x i) ^ 2 := by
    have hsum_y2 : ∑ i : Fin n, ordered x i ^ 2 = ∑ j : Fin n, x j ^ 2 :=
      sum_ordered_comp x (fun u => u ^ 2)
    have hsum_z2 : ∑ i : Fin n, negOrdered x i ^ 2 = ∑ j : Fin n, x j ^ 2 := by
      rw [sum_negOrdered_comp x (fun u => u ^ 2)]
      simp [neg_sq]
    have hsq : ∑ i : Fin n, (ordered x i - negOrdered x i) ^ 2 =
        (∑ i : Fin n, ordered x i ^ 2) + (∑ i : Fin n, negOrdered x i ^ 2) +
          2 * ∑ i : Fin n, ordered x i * ordered x (Fin.rev i) := by
      have hterm : ∀ i : Fin n, (ordered x i - negOrdered x i) ^ 2 =
          ordered x i ^ 2 + negOrdered x i ^ 2 + 2 * (ordered x i * ordered x (Fin.rev i)) := by
        intro i; unfold negOrdered; ring
      simp_rw [hterm, sum_add_distrib, ← mul_sum]
    rw [hsq, hsum_y2, hsum_z2]
    ring
  have hmean : (∑ j : Fin n, (x j ^ 2 - 1)) / (n : ℝ) = (∑ j : Fin n, x j ^ 2) / (n : ℝ) - 1 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div,
      div_self hn'.ne']
  have hneg : statistic x =
      |((∑ j : Fin n, x j ^ 2) / (n : ℝ) -
        (∑ i : Fin n, (ordered x i - negOrdered x i) ^ 2) / (2 * (n : ℝ)))| := by
    unfold statistic
    rw [← abs_neg, ← neg_div, hid]
    congr 1
    field_simp
  calc
    |statistic x - 1|
      = abs (abs ((∑ j : Fin n, x j ^ 2) / (n : ℝ) -
          (∑ i : Fin n, (ordered x i - negOrdered x i) ^ 2) / (2 * (n : ℝ))) - abs (1 : ℝ)) := by
          rw [hneg, abs_one]
    _ ≤ |((∑ j : Fin n, x j ^ 2) / (n : ℝ) -
          (∑ i : Fin n, (ordered x i - negOrdered x i) ^ 2) / (2 * (n : ℝ))) - 1| :=
          abs_abs_sub_abs_le_abs_sub _ _
    _ = |((∑ j : Fin n, (x j ^ 2 - 1)) / (n : ℝ)) -
          (∑ i : Fin n, (ordered x i - negOrdered x i) ^ 2) / (2 * (n : ℝ))| := by
          rw [hmean]; congr 1; ring
    _ ≤ |(∑ j : Fin n, (x j ^ 2 - 1)) / (n : ℝ)| +
          |(∑ i : Fin n, (ordered x i - negOrdered x i) ^ 2) / (2 * (n : ℝ))| :=
          abs_sub _ _
    _ = |(∑ j : Fin n, (x j ^ 2 - 1)) / (n : ℝ)| +
          (∑ i : Fin n, (ordered x i - negOrdered x i) ^ 2) / (2 * (n : ℝ)) := by
          congr 1
          exact abs_of_nonneg (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

private noncomputable def indDiff (t u : ℝ) : ℝ :=
  (if u ≤ t then (1 : ℝ) else 0) - (if -u ≤ t then (1 : ℝ) else 0)

private lemma card_cross_eq {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    ((univ.filter (fun i : Fin n =>
        (ordered x i ≤ t ∧ t < negOrdered x i) ∨
          (negOrdered x i ≤ t ∧ t < ordered x i))).card : ℝ) =
      |∑ j : Fin n, indDiff t (x j)| := by
  classical
  let A : Finset (Fin n) := univ.filter (fun i : Fin n => ordered x i ≤ t)
  let B : Finset (Fin n) := univ.filter (fun i : Fin n => negOrdered x i ≤ t)
  let D : Finset (Fin n) := univ.filter (fun i : Fin n =>
    (ordered x i ≤ t ∧ t < negOrdered x i) ∨ (negOrdered x i ≤ t ∧ t < ordered x i))
  have hA : ∀ i : Fin n, i ∈ A ↔ (i : ℕ) < A.card := fun i => by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Tuple.lt_card_le_iff_apply_le_of_monotone (monotone_ordered x)).symm
  have hB : ∀ i : Fin n, i ∈ B ↔ (i : ℕ) < B.card := fun i => by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Tuple.lt_card_le_iff_apply_le_of_monotone (monotone_negOrdered x)).symm
  have hcard_D : (D.card : ℝ) = |(A.card : ℝ) - (B.card : ℝ)| := by
    by_cases hle : B.card ≤ A.card
    · have hsub : B ⊆ A := fun i hi => (hA i).2 (lt_of_lt_of_le ((hB i).1 hi) hle)
      have hDeq : D = A \ B := by
        ext i
        simp only [D, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_le]
        constructor
        · rintro (h | h)
          · exact h
          · exfalso
            have hiB : i ∈ B := by simp [B, h.1]
            have hiA : i ∈ A := hsub hiB
            have : ordered x i ≤ t := by simpa [A] using hiA
            linarith [h.2]
        · exact Or.inl
      rw [hDeq, Finset.card_sdiff, Finset.inter_eq_left.2 hsub, Nat.cast_sub hle, abs_of_nonneg]
      have : (B.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hle
      linarith
    · have hle' : A.card ≤ B.card := (not_le.1 hle).le
      have hsub : A ⊆ B := fun i hi => (hB i).2 (lt_of_lt_of_le ((hA i).1 hi) hle')
      have hDeq : D = B \ A := by
        ext i
        simp only [D, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_le]
        constructor
        · rintro (h | h)
          · exfalso
            have hiA : i ∈ A := by simp [A, h.1]
            have hiB : i ∈ B := hsub hiA
            have : negOrdered x i ≤ t := by simpa [B] using hiB
            linarith [h.2]
          · exact h
        · exact Or.inr
      rw [hDeq, Finset.card_sdiff, Finset.inter_eq_left.2 hsub, Nat.cast_sub hle', abs_of_nonpos]
      · ring
      · have : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hle'
        linarith
  have hA_sum : (A.card : ℝ) = ∑ j : Fin n, (if x j ≤ t then (1 : ℝ) else 0) := by
    have : (A.card : ℝ) = ∑ i : Fin n, (if ordered x i ≤ t then (1 : ℝ) else 0) := by
      simp [A]
    rw [this]
    exact sum_ordered_comp x (fun u => if u ≤ t then (1 : ℝ) else 0)
  have hB_sum : (B.card : ℝ) = ∑ j : Fin n, (if -x j ≤ t then (1 : ℝ) else 0) := by
    have : (B.card : ℝ) = ∑ i : Fin n, (if negOrdered x i ≤ t then (1 : ℝ) else 0) := by
      simp [B]
    rw [this]
    exact sum_negOrdered_comp x (fun u => if u ≤ t then (1 : ℝ) else 0)
  rw [hcard_D, hA_sum, hB_sum, ← sum_sub_distrib]
  rfl

private lemma sq_ordered_sub_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (M : ℝ) (hM : 0 < M) (K : ℕ) (hK : 0 < K) :
    let grid : Fin (K + 1) → ℝ := fun r => -M + (r : ℝ) * (2 * M / (K : ℝ))
    (∑ i : Fin n, (ordered x i - negOrdered x i) ^ 2) / (n : ℝ) ≤
      (2 * M / (K : ℝ)) ^ 2 +
        4 * M ^ 2 * ∑ r : Fin (K + 1), |(∑ j : Fin n, indDiff (grid r) (x j)) / (n : ℝ)| +
        (8 / M ^ 2) * ((∑ j : Fin n, x j ^ 4) / (n : ℝ)) := by
  classical
  intro grid
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  set h : ℝ := 2 * M / (K : ℝ) with hh_def
  have hh_pos : 0 < h := by positivity
  have hpt : ∀ i : Fin n,
      (ordered x i - negOrdered x i) ^ 2 ≤
        h ^ 2 +
          4 * M ^ 2 * ∑ r : Fin (K + 1),
            (if (ordered x i ≤ grid r ∧ grid r < negOrdered x i) ∨
                (negOrdered x i ≤ grid r ∧ grid r < ordered x i) then (1 : ℝ) else 0) +
          (4 / M ^ 2) * (ordered x i ^ 4 + negOrdered x i ^ 4) := by
    intro i
    set a := ordered x i
    set b := negOrdered x i
    have hsum_nn : 0 ≤ ∑ r : Fin (K + 1),
        (if (a ≤ grid r ∧ grid r < b) ∨ (b ≤ grid r ∧ grid r < a) then (1 : ℝ) else 0) :=
      sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hpow_nn : 0 ≤ (4 / M ^ 2) * (a ^ 4 + b ^ 4) := by positivity
    by_cases hbox : |a| ≤ M ∧ |b| ≤ M
    · by_cases hclose : |a - b| ≤ h
      · have h1 : (a - b) ^ 2 ≤ h ^ 2 := by
          rw [← sq_abs (a - b)]
          nlinarith [abs_nonneg (a - b)]
        have : 0 ≤ 4 * M ^ 2 * ∑ r : Fin (K + 1),
            (if (a ≤ grid r ∧ grid r < b) ∨ (b ≤ grid r ∧ grid r < a) then (1 : ℝ) else 0) :=
          mul_nonneg (by positivity) hsum_nn
        linarith
      · have hfar : h < |a - b| := not_le.1 hclose
        have hsq_le : (a - b) ^ 2 ≤ 4 * M ^ 2 := by
          have hab : |a - b| ≤ 2 * M := by
            calc |a - b| ≤ |a| + |b| := abs_sub a b
              _ ≤ M + M := add_le_add hbox.1 hbox.2
              _ = 2 * M := by ring
          rw [← sq_abs (a - b)]
          nlinarith [abs_nonneg (a - b)]
        have hex : ∃ r : Fin (K + 1), (a ≤ grid r ∧ grid r < b) ∨ (b ≤ grid r ∧ grid r < a) := by
          have hbetween : ∀ u v : ℝ, -M ≤ u → v ≤ M → u + h < v →
              ∃ r : Fin (K + 1), u ≤ grid r ∧ grid r < v := by
            intro u v hu hv huv
            have hnonneg : 0 ≤ (u + M) / h := div_nonneg (by linarith) hh_pos.le
            set r0 : ℕ := Nat.floor ((u + M) / h) + 1
            have hr0_le : r0 ≤ K := by
              have hlt : (u + M) / h < (K : ℝ) - 1 := by
                rw [div_lt_iff₀ hh_pos]
                have hKh : (K : ℝ) * h = 2 * M := by
                  rw [hh_def]; field_simp
                linarith
              have hfl : Nat.floor ((u + M) / h) < K := by
                rw [Nat.floor_lt hnonneg]
                linarith
              omega
            refine ⟨⟨r0, by omega⟩, ?_, ?_⟩
            · simp only [grid, Fin.val_mk]
              have h1 : (u + M) / h < (r0 : ℝ) := by
                simp only [r0, Nat.cast_add, Nat.cast_one]
                exact Nat.lt_floor_add_one _
              have h2 : u + M < (r0 : ℝ) * h := (div_lt_iff₀ hh_pos).1 h1
              linarith
            · simp only [grid, Fin.val_mk]
              have h1 : (Nat.floor ((u + M) / h) : ℝ) ≤ (u + M) / h := Nat.floor_le hnonneg
              have h2 : (Nat.floor ((u + M) / h) : ℝ) * h ≤ u + M := (le_div_iff₀ hh_pos).1 h1
              have hr0_cast : (r0 : ℝ) = (Nat.floor ((u + M) / h) : ℝ) + 1 := by
                simp [r0]
              rw [hr0_cast]
              linarith
          rcases le_or_gt a b with hab | hba
          · have : h < b - a := by rwa [abs_of_nonpos (by linarith), neg_sub] at hfar
            obtain ⟨r, hr⟩ := hbetween a b (neg_le_of_abs_le hbox.1) (le_of_abs_le hbox.2) (by linarith)
            exact ⟨r, Or.inl hr⟩
          · have : h < a - b := by rwa [abs_of_pos (by linarith)] at hfar
            obtain ⟨r, hr⟩ := hbetween b a (neg_le_of_abs_le hbox.2) (le_of_abs_le hbox.1) (by linarith)
            exact ⟨r, Or.inr hr⟩
        obtain ⟨r, hr⟩ := hex
        have hge1 : (1 : ℝ) ≤ ∑ s : Fin (K + 1),
            (if (a ≤ grid s ∧ grid s < b) ∨ (b ≤ grid s ∧ grid s < a) then (1 : ℝ) else 0) := by
          calc
            (1 : ℝ) = if (a ≤ grid r ∧ grid r < b) ∨ (b ≤ grid r ∧ grid r < a) then (1 : ℝ) else 0 := by
              rw [if_pos hr]
            _ ≤ _ := single_le_sum
              (f := fun s : Fin (K + 1) =>
                if (a ≤ grid s ∧ grid s < b) ∨ (b ≤ grid s ∧ grid s < a) then (1 : ℝ) else 0)
              (fun s _ => by split_ifs <;> norm_num) (Finset.mem_univ r)
        nlinarith [sq_nonneg h, sq_nonneg M]
    · have hgt : M < |a| ∨ M < |b| := by
        by_contra hle; push Not at hle; exact hbox hle
      have h4 : (a - b) ^ 2 ≤ (4 / M ^ 2) * (a ^ 4 + b ^ 4) := by
        have hM2 : 0 < M ^ 2 := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ hM2]
        have hmax : M ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
          rcases hgt with ha | hb
          · exact le_trans (by rw [← sq_abs a]; nlinarith [abs_nonneg a]) (le_max_left _ _)
          · exact le_trans (by rw [← sq_abs b]; nlinarith [abs_nonneg b]) (le_max_right _ _)
        have hsq2 : (a - b) ^ 2 ≤ 4 * max (a ^ 2) (b ^ 2) := by
          have : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a + b)]
          linarith [le_max_left (a ^ 2) (b ^ 2), le_max_right (a ^ 2) (b ^ 2)]
        have hsq4 : max (a ^ 2) (b ^ 2) ^ 2 ≤ a ^ 4 + b ^ 4 := by
          rcases le_total (a ^ 2) (b ^ 2) with h1 | h1
          · rw [max_eq_right h1]; nlinarith [sq_nonneg (a ^ 2)]
          · rw [max_eq_left h1]; nlinarith [sq_nonneg (b ^ 2)]
        nlinarith [sq_nonneg (a - b), sq_nonneg (max (a ^ 2) (b ^ 2))]
      have : 0 ≤ 4 * M ^ 2 * ∑ r : Fin (K + 1),
          (if (a ≤ grid r ∧ grid r < b) ∨ (b ≤ grid r ∧ grid r < a) then (1 : ℝ) else 0) :=
        mul_nonneg (by positivity) hsum_nn
      nlinarith [sq_nonneg h]
  have hsum_le := sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  have hrhs_eq :
      ∑ i : Fin n, (h ^ 2 +
          4 * M ^ 2 * ∑ r : Fin (K + 1),
            (if (ordered x i ≤ grid r ∧ grid r < negOrdered x i) ∨
                (negOrdered x i ≤ grid r ∧ grid r < ordered x i) then (1 : ℝ) else 0) +
          (4 / M ^ 2) * (ordered x i ^ 4 + negOrdered x i ^ 4)) =
      (n : ℝ) * h ^ 2 +
        4 * M ^ 2 * ∑ r : Fin (K + 1), |∑ j : Fin n, indDiff (grid r) (x j)| +
        (8 / M ^ 2) * ∑ j : Fin n, x j ^ 4 := by
    simp_rw [sum_add_distrib, ← mul_sum]
    congr 1
    · congr 1
      · simp
      · rw [sum_comm]
        congr 1
        refine sum_congr rfl fun r _ => ?_
        rw [← card_cross_eq x (grid r)]
        simp
    · rw [sum_add_distrib, sum_ordered_comp x (fun u => u ^ 4),
        sum_negOrdered_comp x (fun u => u ^ 4)]
      have hneg4 : ∀ j : Fin n, (-x j) ^ 4 = x j ^ 4 := fun j => by ring
      simp_rw [hneg4]
      ring
  rw [hrhs_eq] at hsum_le
  rw [div_le_iff₀ hn']
  calc
    ∑ i : Fin n, (ordered x i - negOrdered x i) ^ 2
      ≤ (n : ℝ) * h ^ 2 +
          4 * M ^ 2 * ∑ r : Fin (K + 1), |∑ j : Fin n, indDiff (grid r) (x j)| +
          (8 / M ^ 2) * ∑ j : Fin n, x j ^ 4 := hsum_le
    _ = (h ^ 2 +
          4 * M ^ 2 * ∑ r : Fin (K + 1), |(∑ j : Fin n, indDiff (grid r) (x j)) / (n : ℝ)| +
          (8 / M ^ 2) * ((∑ j : Fin n, x j ^ 4) / (n : ℝ))) * (n : ℝ) := by
        have habs_div : ∀ r : Fin (K + 1),
            |(∑ j : Fin n, indDiff (grid r) (x j)) / (n : ℝ)| =
              |∑ j : Fin n, indDiff (grid r) (x j)| / (n : ℝ) := fun r => by
          rw [abs_div, abs_of_pos hn']
        simp_rw [habs_div, ← sum_div]
        field_simp

private lemma gaussian_integral_sq :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  simp only [id_eq] at hv
  rw [integral_id_gaussianReal] at hv
  simpa using hv

private lemma gaussian_integrable_pow4 :
    Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
  have h4 := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) 4).integrable_norm_pow
    (by norm_num : (4 : ℕ) ≠ 0)
  refine h4.congr (ae_of_all _ fun x => ?_)
  simp [Real.norm_eq_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
  ring

private lemma gaussian_integrable_sq_sub_one_sq :
    Integrable (fun x : ℝ => (x ^ 2 - 1) ^ 2) (gaussianReal 0 1) := by
  have h2 := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) 2).integrable_sq
  have h4 := gaussian_integrable_pow4
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
  have heq : (fun x : ℝ => (x ^ 2 - 1) ^ 2) = fun x => x ^ 4 - 2 * x ^ 2 + 1 := by
    ext x; ring
  rw [heq]
  exact (h4.sub (h2.const_mul 2)).add h1

private lemma measurable_indDiff (t : ℝ) : Measurable (indDiff t) := by
  unfold indDiff
  have h1 : Measurable (fun u : ℝ => if u ≤ t then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_Iic) measurable_const measurable_const
  have h2 : Measurable (fun u : ℝ => if -u ≤ t then (1 : ℝ) else 0) :=
    h1.comp measurable_neg
  exact h1.sub h2

private lemma gaussian_integral_indDiff (t : ℝ) :
    ∫ x : ℝ, indDiff t x ∂(gaussianReal 0 1) = 0 := by
  have hf : Measurable (fun u : ℝ => if u ≤ t then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have h1 : Integrable (fun u : ℝ => if u ≤ t then (1 : ℝ) else 0) (gaussianReal 0 1) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun u => by split_ifs <;> norm_num)
  have h2 : Integrable (fun u : ℝ => if -u ≤ t then (1 : ℝ) else 0) (gaussianReal 0 1) :=
    Integrable.of_bound (hf.comp measurable_neg).aestronglyMeasurable 1
      (ae_of_all _ fun u => by split_ifs <;> norm_num)
  unfold indDiff
  rw [integral_sub h1 h2]
  have hmap : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal))
  have heq : ∫ x : ℝ, (if -x ≤ t then (1 : ℝ) else 0) ∂(gaussianReal 0 1) =
      ∫ x : ℝ, (if x ≤ t then (1 : ℝ) else 0) ∂(gaussianReal 0 1) := by
    calc
      ∫ x : ℝ, (if -x ≤ t then (1 : ℝ) else 0) ∂(gaussianReal 0 1)
        = ∫ x : ℝ, (if x ≤ t then (1 : ℝ) else 0) ∂((gaussianReal 0 1).map (fun x => -x)) :=
          (integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable).symm
      _ = ∫ x : ℝ, (if x ≤ t then (1 : ℝ) else 0) ∂(gaussianReal 0 1) := by rw [hmap]
  rw [heq, sub_self]

private lemma integral_sq_sum_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {f : Fin n → Ω → ℝ}
    (hmeas : ∀ i, Measurable (f i)) (hindep : iIndepFun f μ)
    (hsq : ∀ i, Integrable (fun ω => f i ω ^ 2) μ)
    (hmean : ∀ i, ∫ ω, f i ω ∂μ = 0) :
    ∫ ω, (∑ i : Fin n, f i ω) ^ 2 ∂μ = ∑ i : Fin n, ∫ ω, f i ω ^ 2 ∂μ := by
  have hprod_int : ∀ i j : Fin n, Integrable (fun ω => f i ω * f j ω) μ := by
    intro i j
    refine ((hsq i).add (hsq j)).mono' ((hmeas i).mul (hmeas j)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    have h1 : f i ω * f j ω ≤ f i ω ^ 2 + f j ω ^ 2 := by nlinarith [sq_nonneg (f i ω - f j ω)]
    have h2 : -(f i ω * f j ω) ≤ f i ω ^ 2 + f j ω ^ 2 := by nlinarith [sq_nonneg (f i ω + f j ω)]
    exact abs_le.2 ⟨by linarith, h1⟩
  have hexp : ∀ ω : Ω, (∑ i : Fin n, f i ω) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, f i ω * f j ω := by
    intro ω
    rw [sq, sum_mul_sum]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod_int i j]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hprod_int i j]
  rw [Finset.sum_eq_single i]
  · simp_rw [sq]
  · intro j _ hji
    have hind : IndepFun (f i) (f j) μ := hindep.indepFun (Ne.symm hji)
    rw [hind.integral_fun_mul_eq_mul_integral (hmeas i).aestronglyMeasurable
      (hmeas j).aestronglyMeasurable, hmean i, zero_mul]
  · intro hi; exact (hi (mem_univ i)).elim

private lemma hasLaw_integrable_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure ℝ} {Z : Ω → ℝ} (hZ : HasLaw Z ν μ) {f : ℝ → ℝ}
    (hf : Integrable f ν) : Integrable (fun ω => f (Z ω)) μ := by
  have h1 : Integrable f (μ.map Z) := by rwa [hZ.map_eq]
  exact (integrable_map_measure h1.aestronglyMeasurable hZ.aemeasurable).1 h1

private lemma bound_sq_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε / 4 ≤ |(∑ j : Fin n, (X j ω ^ 2 - 1)) / (n : ℝ)|} ≤
      16 * (∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1)) / (ε ^ 2 * (n : ℝ)) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set C₂ : ℝ := ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1)
  let Y : Fin n → Ω → ℝ := fun j ω => X j ω ^ 2 - 1
  have hY_meas : ∀ j, Measurable (Y j) := fun j => ((hmeas j).pow_const 2).sub measurable_const
  have hY_indep : iIndepFun Y μ :=
    hindep.comp (fun _ => fun u : ℝ => u ^ 2 - 1) fun _ =>
      (measurable_id.pow_const 2).sub measurable_const
  have hY_sq_int : ∀ j, Integrable (fun ω => Y j ω ^ 2) μ := fun j =>
    hasLaw_integrable_comp (hlaw j) gaussian_integrable_sq_sub_one_sq
  have hY_mean : ∀ j, ∫ ω, Y j ω ∂μ = 0 := fun j => by
    have hcomp := (hlaw j).integral_comp (f := fun u : ℝ => u ^ 2 - 1)
      ((measurable_id.pow_const 2).sub measurable_const).aestronglyMeasurable
    change ∫ ω, (fun u : ℝ => u ^ 2 - 1) (X j ω) ∂μ = 0
    have hsq_int : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) 2).integrable_sq
    rw [show (fun ω => (fun u : ℝ => u ^ 2 - 1) (X j ω)) = (fun u : ℝ => u ^ 2 - 1) ∘ X j from rfl,
      hcomp, integral_sub hsq_int (integrable_const 1),
      gaussian_integral_sq, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hY_sq_eq : ∀ j, ∫ ω, Y j ω ^ 2 ∂μ = C₂ := fun j =>
    (hlaw j).integral_comp (f := fun u : ℝ => (u ^ 2 - 1) ^ 2)
      (((measurable_id.pow_const 2).sub measurable_const).pow_const 2).aestronglyMeasurable
  have hsum_sq := integral_sq_sum_of_iIndepFun hY_meas hY_indep hY_sq_int hY_mean
  simp_rw [hY_sq_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_sq
  have hZ_int : Integrable (fun ω => ((∑ j : Fin n, Y j ω) / (n : ℝ)) ^ 2) μ := by
    have hsum_int : Integrable (fun ω => (∑ j : Fin n, Y j ω) ^ 2) μ := by
      have h1 : ∀ ω, (∑ j : Fin n, Y j ω) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, Y i ω * Y j ω :=
        fun ω => by rw [sq, sum_mul_sum]
      simp_rw [h1]
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
      refine ((hY_sq_int i).add (hY_sq_int j)).mono' ((hY_meas i).mul (hY_meas j)).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
      exact ⟨by nlinarith [sq_nonneg (Y i ω + Y j ω)], by nlinarith [sq_nonneg (Y i ω - Y j ω)]⟩
    simpa [div_pow] using hsum_int.div_const ((n : ℝ) ^ 2)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
    hZ_int ((ε / 4) ^ 2)
  have hsub1 : {ω | ε / 4 ≤ |(∑ j : Fin n, Y j ω) / (n : ℝ)|} ⊆
      {ω | (ε / 4) ^ 2 ≤ ((∑ j : Fin n, Y j ω) / (n : ℝ)) ^ 2} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    rw [← sq_abs ((∑ j : Fin n, Y j ω) / (n : ℝ))]
    exact pow_le_pow_left₀ (by positivity) hω 2
  have hm1 : μ.real {ω | ε / 4 ≤ |(∑ j : Fin n, Y j ω) / (n : ℝ)|} ≤
      μ.real {ω | (ε / 4) ^ 2 ≤ ((∑ j : Fin n, Y j ω) / (n : ℝ)) ^ 2} :=
    measureReal_mono hsub1
  have hint_eq : ∫ ω, ((∑ j : Fin n, Y j ω) / (n : ℝ)) ^ 2 ∂μ = C₂ / (n : ℝ) := by
    simp_rw [div_pow, integral_div, hsum_sq]
    field_simp
  rw [hint_eq] at hmarkov
  have h1 : (ε / 4) ^ 2 * μ.real {ω | ε / 4 ≤ |(∑ j : Fin n, Y j ω) / (n : ℝ)|} ≤ C₂ / (n : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hm1 (by positivity)) hmarkov
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hn'] at h1
  linarith

private lemma bound_pow4_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    μ.real {ω | ε / 4 ≤ (4 / M ^ 2) * ((∑ j : Fin n, X j ω ^ 4) / (n : ℝ))} ≤
      16 * (∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1)) / (ε * M ^ 2) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set C₄ : ℝ := ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1)
  have hX4_int : ∀ j : Fin n, Integrable (fun ω => X j ω ^ 4) μ := fun j =>
    hasLaw_integrable_comp (hlaw j) gaussian_integrable_pow4
  have hX4_eq : ∀ j : Fin n, ∫ ω, X j ω ^ 4 ∂μ = C₄ := fun j =>
    (hlaw j).integral_comp (f := fun u : ℝ => u ^ 4)
      (measurable_id.pow_const 4).aestronglyMeasurable
  have hT_int : Integrable
      (fun ω => (4 / M ^ 2) * ((∑ j : Fin n, X j ω ^ 4) / (n : ℝ))) μ :=
    ((integrable_finsetSum _ fun j _ => hX4_int j).div_const (n : ℝ)).const_mul _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => mul_nonneg (by positivity)
      (div_nonneg (sum_nonneg fun _ _ => by positivity) hn'.le))
    hT_int (ε / 4)
  have hint_eq : ∫ ω, (4 / M ^ 2) * ((∑ j : Fin n, X j ω ^ 4) / (n : ℝ)) ∂μ = 4 * C₄ / M ^ 2 := by
    rw [integral_const_mul, integral_div, integral_finsetSum _ fun j _ => hX4_int j]
    simp_rw [hX4_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hint_eq] at hmarkov
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hmarkov
  linarith

private lemma bound_indDiff_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) (t : ℝ) {η : ℝ} (hη : 0 < η) :
    μ.real {ω | η ≤ |(∑ j : Fin n, indDiff t (X j ω)) / (n : ℝ)|} ≤ 1 / (η ^ 2 * (n : ℝ)) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let D : Fin n → Ω → ℝ := fun j ω => indDiff t (X j ω)
  have hD_meas : ∀ j, Measurable (D j) := fun j => (measurable_indDiff t).comp (hmeas j)
  have hD_indep : iIndepFun D μ := hindep.comp (fun _ => indDiff t) fun _ => measurable_indDiff t
  have hD_bound : ∀ j ω, |D j ω| ≤ 1 := fun j ω => by
    unfold D indDiff; split_ifs <;> norm_num
  have hD_sq_le : ∀ j ω, D j ω ^ 2 ≤ 1 := fun j ω => by
    rw [← sq_abs]; nlinarith [hD_bound j ω, abs_nonneg (D j ω)]
  have hD_sq_int : ∀ j, Integrable (fun ω => D j ω ^ 2) μ := fun j =>
    Integrable.of_bound ((hD_meas j).pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hD_sq_le j ω)
  have hD_mean : ∀ j, ∫ ω, D j ω ∂μ = 0 := fun j =>
    ((hlaw j).integral_comp (f := indDiff t)
      (measurable_indDiff t).aestronglyMeasurable).trans (gaussian_integral_indDiff t)
  have hsum_sq := integral_sq_sum_of_iIndepFun hD_meas hD_indep hD_sq_int hD_mean
  have hsum_le : ∑ j : Fin n, ∫ ω, D j ω ^ 2 ∂μ ≤ (n : ℝ) := by
    calc
      ∑ j : Fin n, ∫ ω, D j ω ^ 2 ∂μ
        ≤ ∑ _j : Fin n, ∫ _ω : Ω, (1 : ℝ) ∂μ :=
          sum_le_sum fun j _ => integral_mono (hD_sq_int j) (integrable_const 1) (hD_sq_le j)
      _ = (n : ℝ) := by simp
  have hZ_int : Integrable (fun ω => ((∑ j : Fin n, D j ω) / (n : ℝ)) ^ 2) μ := by
    refine Integrable.of_bound
      ((((Finset.measurable_sum _ fun j _ => hD_meas j).div_const (n : ℝ)).pow_const 2).aestronglyMeasurable)
      1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |(∑ j : Fin n, D j ω) / (n : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hn', div_le_one hn']
      calc
        |∑ j : Fin n, D j ω| ≤ ∑ j : Fin n, |D j ω| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, (1 : ℝ) := sum_le_sum fun j _ => hD_bound j ω
        _ = (n : ℝ) := by simp
    rw [← sq_abs]
    nlinarith [abs_nonneg ((∑ j : Fin n, D j ω) / (n : ℝ))]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
    hZ_int (η ^ 2)
  have hsub3 : {ω | η ≤ |(∑ j : Fin n, D j ω) / (n : ℝ)|} ⊆
      {ω | η ^ 2 ≤ ((∑ j : Fin n, D j ω) / (n : ℝ)) ^ 2} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    rw [← sq_abs ((∑ j : Fin n, D j ω) / (n : ℝ))]
    exact pow_le_pow_left₀ hη.le hω 2
  have hm3 : μ.real {ω | η ≤ |(∑ j : Fin n, D j ω) / (n : ℝ)|} ≤
      μ.real {ω | η ^ 2 ≤ ((∑ j : Fin n, D j ω) / (n : ℝ)) ^ 2} :=
    measureReal_mono hsub3
  have hint_le : ∫ ω, ((∑ j : Fin n, D j ω) / (n : ℝ)) ^ 2 ∂μ ≤ 1 / (n : ℝ) := by
    simp_rw [div_pow, integral_div, hsum_sq]
    rw [div_le_div_iff₀ (by positivity) hn']
    nlinarith
  have h1 : η ^ 2 * μ.real {ω | η ≤ |(∑ j : Fin n, D j ω) / (n : ℝ)|} ≤ 1 / (n : ℝ) :=
    le_trans (le_trans (mul_le_mul_of_nonneg_left hm3 (by positivity)) hmarkov) hint_le
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hn'] at h1
  linarith

end OMA.P_mo_322336

open OMA.P_mo_322336 in
theorem OMA.solution : type_of% @OMA.S_mo_322336.main := by
  intro Ω _ μ _ X hmeas hindep hlaw
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set γ : Measure ℝ := gaussianReal 0 1
  set C₄ : ℝ := ∫ x : ℝ, x ^ 4 ∂γ
  have hC₄_nn : 0 ≤ C₄ := integral_nonneg fun x => by positivity
  set C₂ : ℝ := ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂γ
  have hC₂_nn : 0 ≤ C₂ := integral_nonneg fun x => sq_nonneg _
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (Real.sqrt (48 * C₄ / (ε * δ)) + 1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith [Real.sqrt_nonneg (48 * C₄ / (ε * δ))]
  have hM_bound : 16 * C₄ / (ε * (M : ℝ) ^ 2) < δ / 3 := by
    have h1 : Real.sqrt (48 * C₄ / (ε * δ)) < (M : ℝ) := by linarith
    have h2 : 48 * C₄ / (ε * δ) < (M : ℝ) ^ 2 := by
      have hnn : 0 ≤ 48 * C₄ / (ε * δ) := by positivity
      calc
        48 * C₄ / (ε * δ) = Real.sqrt (48 * C₄ / (ε * δ)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ < (M : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg (48 * C₄ / (ε * δ))]
    rw [div_lt_iff₀ (by positivity)] at h2
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (Real.sqrt (8 * (M : ℝ) ^ 2 / ε) + 1)
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < (K : ℝ) := by linarith [Real.sqrt_nonneg (8 * (M : ℝ) ^ 2 / ε)]
    exact_mod_cast this
  have hK_bound : (2 * (M : ℝ) / (K : ℝ)) ^ 2 / 2 < ε / 4 := by
    have h1 : Real.sqrt (8 * (M : ℝ) ^ 2 / ε) < (K : ℝ) := by linarith
    have h2 : 8 * (M : ℝ) ^ 2 / ε < (K : ℝ) ^ 2 := by
      have hnn : 0 ≤ 8 * (M : ℝ) ^ 2 / ε := by positivity
      calc
        8 * (M : ℝ) ^ 2 / ε = Real.sqrt (8 * (M : ℝ) ^ 2 / ε) ^ 2 := (Real.sq_sqrt hnn).symm
        _ < (K : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg (8 * (M : ℝ) ^ 2 / ε)]
    rw [div_lt_iff₀ hε] at h2
    have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    rw [div_pow, div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let grid : Fin (K + 1) → ℝ := fun r => -(M : ℝ) + (r : ℝ) * (2 * (M : ℝ) / (K : ℝ))
  set η : ℝ := ε / (8 * (M : ℝ) ^ 2 * ((K : ℝ) + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨N, hN_gt⟩ := exists_nat_gt
    (max (48 * C₂ / (ε ^ 2 * δ)) (3 * ((K : ℝ) + 1) / (η ^ 2 * δ)) + 1)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let E₁ : Set Ω := {ω | ε / 4 ≤ |(∑ j : Fin n, (X n j ω ^ 2 - 1)) / (n : ℝ)|}
  let E₂ : Set Ω := {ω | ε / 4 ≤ (4 / (M : ℝ) ^ 2) * ((∑ j : Fin n, X n j ω ^ 4) / (n : ℝ))}
  let E₃ : Fin (K + 1) → Set Ω :=
    fun r => {ω | η ≤ |(∑ j : Fin n, indDiff (grid r) (X n j ω)) / (n : ℝ)|}
  have hsub : {ω | ε ≤ dist (statistic (fun i : Fin n => X n i ω)) 1} ⊆
      E₁ ∪ E₂ ∪ ⋃ r : Fin (K + 1), E₃ r := by
    intro ω hω
    simp only [mem_ofPred_eq, Real.dist_eq] at hω
    have hstat := stat_sub_one_le hn_pos (fun i : Fin n => X n i ω)
    have hsq := sq_ordered_sub_le hn_pos (fun i : Fin n => X n i ω) (M : ℝ) hM_pos K hK_pos
    dsimp only at hsq
    have hcomb : |statistic (fun i : Fin n => X n i ω) - 1| ≤
        |(∑ j : Fin n, (X n j ω ^ 2 - 1)) / (n : ℝ)| +
          (2 * (M : ℝ) / (K : ℝ)) ^ 2 / 2 +
          2 * (M : ℝ) ^ 2 *
            ∑ r : Fin (K + 1), |(∑ j : Fin n, indDiff (grid r) (X n j ω)) / (n : ℝ)| +
          (4 / (M : ℝ) ^ 2) * ((∑ j : Fin n, X n j ω ^ 4) / (n : ℝ)) := by
      have hdiv2 : (∑ i : Fin n, (ordered (fun i => X n i ω) i -
          negOrdered (fun i => X n i ω) i) ^ 2) / (2 * (n : ℝ)) =
          ((∑ i : Fin n, (ordered (fun i => X n i ω) i -
          negOrdered (fun i => X n i ω) i) ^ 2) / (n : ℝ)) / 2 := by ring
      have hsq' : (∑ i : Fin n, (ordered (fun i => X n i ω) i -
          negOrdered (fun i => X n i ω) i) ^ 2) / (n : ℝ) ≤
          (2 * (M : ℝ) / (K : ℝ)) ^ 2 +
            4 * (M : ℝ) ^ 2 *
              ∑ r : Fin (K + 1), |(∑ j : Fin n, indDiff (grid r) (X n j ω)) / (n : ℝ)| +
            (8 / (M : ℝ) ^ 2) * ((∑ j : Fin n, X n j ω ^ 4) / (n : ℝ)) := by
        simpa [grid] using hsq
      calc
        |statistic (fun i : Fin n => X n i ω) - 1|
          ≤ |(∑ j : Fin n, (X n j ω ^ 2 - 1)) / (n : ℝ)| +
              ((∑ i : Fin n, (ordered (fun i => X n i ω) i -
                negOrdered (fun i => X n i ω) i) ^ 2) / (n : ℝ)) / 2 := by
            rwa [hdiv2] at hstat
        _ ≤ |(∑ j : Fin n, (X n j ω ^ 2 - 1)) / (n : ℝ)| +
              ((2 * (M : ℝ) / (K : ℝ)) ^ 2 +
                4 * (M : ℝ) ^ 2 *
                  ∑ r : Fin (K + 1), |(∑ j : Fin n, indDiff (grid r) (X n j ω)) / (n : ℝ)| +
                (8 / (M : ℝ) ^ 2) * ((∑ j : Fin n, X n j ω ^ 4) / (n : ℝ))) / 2 := by
            linarith
        _ = _ := by ring
    by_contra hnot
    have h1 : |(∑ j : Fin n, (X n j ω ^ 2 - 1)) / (n : ℝ)| < ε / 4 := by
      by_contra h; exact hnot (Or.inl (Or.inl (not_lt.1 h)))
    have h2 : (4 / (M : ℝ) ^ 2) * ((∑ j : Fin n, X n j ω ^ 4) / (n : ℝ)) < ε / 4 := by
      by_contra h; exact hnot (Or.inl (Or.inr (not_lt.1 h)))
    have h3 : ∀ r : Fin (K + 1), |(∑ j : Fin n, indDiff (grid r) (X n j ω)) / (n : ℝ)| < η := by
      intro r
      by_contra h
      exact hnot (Or.inr (mem_iUnion.2 ⟨r, not_lt.1 h⟩))
    have hsum3 : 2 * (M : ℝ) ^ 2 *
        ∑ r : Fin (K + 1), |(∑ j : Fin n, indDiff (grid r) (X n j ω)) / (n : ℝ)| < ε / 4 := by
      have hsum_lt : ∑ r : Fin (K + 1), |(∑ j : Fin n, indDiff (grid r) (X n j ω)) / (n : ℝ)| <
          ((K : ℝ) + 1) * η := by
        have hlt := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin (K + 1))) fun r _ => h3 r
        simpa [Nat.cast_add, Nat.cast_one] using hlt
      calc
        2 * (M : ℝ) ^ 2 *
            ∑ r : Fin (K + 1), |(∑ j : Fin n, indDiff (grid r) (X n j ω)) / (n : ℝ)|
          < 2 * (M : ℝ) ^ 2 * (((K : ℝ) + 1) * η) := by gcongr
        _ = ε / 4 := by simp only [η]; field_simp; ring
    linarith
  have hE₁ : μ.real E₁ < δ / 3 := by
    have hle := bound_sq_mean hn_pos (hmeas n) (hindep n) (hlaw n) hε
    have hltN : 48 * C₂ / (ε ^ 2 * δ) < (n : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) (by linarith)) hnN
    rw [div_lt_iff₀ (by positivity)] at hltN
    calc
      μ.real E₁ ≤ 16 * C₂ / (ε ^ 2 * (n : ℝ)) := hle
      _ < δ / 3 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hE₂ : μ.real E₂ < δ / 3 :=
    lt_of_le_of_lt (bound_pow4_mean hn_pos (hlaw n) hM_pos hε) hM_bound
  have hE₃ : μ.real (⋃ r : Fin (K + 1), E₃ r) < δ / 3 := by
    have h_each : ∀ r : Fin (K + 1), μ.real (E₃ r) ≤ 1 / (η ^ 2 * (n : ℝ)) := fun r =>
      bound_indDiff_mean hn_pos (hmeas n) (hindep n) (hlaw n) (grid r) hη_pos
    have hltN : 3 * ((K : ℝ) + 1) / (η ^ 2 * δ) < (n : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) (by linarith)) hnN
    rw [div_lt_iff₀ (by positivity)] at hltN
    calc
      μ.real (⋃ r : Fin (K + 1), E₃ r)
        ≤ ∑ r : Fin (K + 1), μ.real (E₃ r) := measureReal_iUnion_fintype_le E₃
      _ ≤ ∑ _r : Fin (K + 1), (1 / (η ^ 2 * (n : ℝ))) := sum_le_sum fun r _ => h_each r
      _ = ((K : ℝ) + 1) / (η ^ 2 * (n : ℝ)) := by simp [div_eq_mul_inv]
      _ < δ / 3 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  calc
    μ.real {ω | ε ≤ dist (statistic (fun i : Fin n => X n i ω)) 1}
      ≤ μ.real (E₁ ∪ E₂ ∪ ⋃ r : Fin (K + 1), E₃ r) := measureReal_mono hsub
    _ ≤ μ.real (E₁ ∪ E₂) + μ.real (⋃ r : Fin (K + 1), E₃ r) := measureReal_union_le _ _
    _ ≤ (μ.real E₁ + μ.real E₂) + μ.real (⋃ r : Fin (K + 1), E₃ r) :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ < δ / 3 + δ / 3 + δ / 3 := by linarith
    _ = δ := by ring
