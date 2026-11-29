import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.Bk
open Real

noncomputable def xs (p : ℝ) (C E : ℕ) : ℕ → ℝ
  | 0 => (2 + p) ^ C
  | i + 1 => (2 + xs p C E i) ^ E

noncomputable def gs (H κ : ℝ) : ℕ → ℝ
  | 0 => H
  | i + 1 => κ * gs H κ i ^ 2

theorem gs_formula (H κ : ℝ) (hκ : κ ≠ 0) : ∀ i, gs H κ i = (κ * H) ^ (2 ^ i) / κ
  | 0 => by
    simp only [gs, pow_zero, pow_one]
    field_simp
  | i + 1 => by
    rw [gs, gs_formula H κ hκ i, pow_succ 2 i, pow_mul]
    field_simp

theorem xs_ge (p : ℝ) (hp : 2 ≤ p) (C E : ℕ) (hC : 1 ≤ C) (hE : 1 ≤ E) :
    ∀ i, p ≤ xs p C E i
  | 0 => by
    rw [xs]
    exact le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ 2 + p) (by omega))
  | i + 1 => by
    have ih := xs_ge p hp C E hC hE i
    rw [xs]
    exact le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ 2 + xs p C E i) (by omega))

theorem xs_log (p : ℝ) (hp : 2 ≤ p) (C E : ℕ) (hC : 1 ≤ C) (hE : 2 ≤ E) :
    ∀ i, log (2 + xs p C E i) + log 2 ≤ (E : ℝ) ^ i * (log (2 + xs p C E 0) + log 2)
  | 0 => by simp
  | i + 1 => by
    have ih := xs_log p hp C E hC hE i
    have hx := xs_ge p hp C E hC (by omega) i
    have hy : (1 : ℝ) ≤ 2 + xs p C E i := by linarith
    have hyE : (1 : ℝ) ≤ (2 + xs p C E i) ^ E := one_le_pow₀ hy
    have hyE2 : (2 : ℝ) ≤ (2 + xs p C E i) ^ E :=
      le_trans (by linarith) (le_self_pow₀ hy (by omega))
    have h1 : 2 + (2 + xs p C E i) ^ E ≤ 2 * (2 + xs p C E i) ^ E := by linarith
    have h2 : log (2 + xs p C E (i + 1)) ≤ log 2 + E * log (2 + xs p C E i) := by
      rw [xs]
      calc log (2 + (2 + xs p C E i) ^ E) ≤ log (2 * (2 + xs p C E i) ^ E) :=
            log_le_log (by linarith) h1
        _ = log 2 + E * log (2 + xs p C E i) := by
            rw [log_mul (by norm_num) (by positivity), log_pow]
    have hlog2 : 0 ≤ log 2 := log_nonneg (by norm_num)
    have hE' : (2 : ℝ) ≤ E := by exact_mod_cast hE
    calc log (2 + xs p C E (i + 1)) + log 2
        ≤ E * (log (2 + xs p C E i) + log 2) := by nlinarith
      _ ≤ E * ((E : ℝ) ^ i * (log (2 + xs p C E 0) + log 2)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (E : ℝ) ^ (i + 1) * (log (2 + xs p C E 0) + log 2) := by ring

theorem pow_floor_le (m : ℕ) (hm : 1 ≤ m) (t p : ℝ) (ht : 0 ≤ t) (hp : 1 ≤ p) :
    (m : ℝ) ^ ⌊t * log p⌋₊ ≤ p ^ (t * log m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlm : 0 ≤ log m := log_nonneg hm'
  have hj : (⌊t * log p⌋₊ : ℝ) ≤ t * log p := Nat.floor_le (mul_nonneg ht (log_nonneg hp))
  rw [rpow_def_of_pos (by linarith), ← rpow_natCast, rpow_def_of_pos (by linarith)]
  apply exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left hj hlm
  linarith

set_option maxHeartbeats 1600000 in
theorem main (b C E : ℕ) (H κ : ℝ) (hb : 1 ≤ b) (hC : 1 ≤ C) (hE : 2 ≤ E) (hH : 1 < H)
    (hκ : 0 < κ) (hκ1 : κ < 1) (hκH : 1 ≤ κ ^ 2 * H) (t β : ℝ) (ht : t = 1 / (4 * log E))
    (hβ : β = 1 - t * log 2 / 2) :
    ∃ B D T : ℝ, 0 < B ∧ 0 < D ∧ 2 ≤ T ∧ ∀ p > T,
      ∃ x G : ℕ → ℝ, x 0 = (2 + p) ^ C ∧ G 0 = H ∧
        (∀ i, x (i + 1) = (2 + x i) ^ E ∧ G (i + 1) = κ * G i ^ 2) ∧
        (∀ i, p ≤ x i ∧ 1 < G i ∧ 1 ≤ κ ^ 2 * G i) ∧
        G ⌊t * log p⌋₊ ^ 2 * exp (-p) ≤ 1 ∧ (κ * H) ^ (2 ^ ⌊t * log p⌋₊) ≤ G ⌊t * log p⌋₊ ∧
        (∀ d ≤ b ^ ⌊t * log p⌋₊ * ⌊(2 + p) ^ C⌋₊, log ((d : ℝ) + 1) ≤ B * log (2 + p)) ∧
        1 ≤ (2 + x ⌊t * log p⌋₊) ^ 2 ∧
        log ((2 + x ⌊t * log p⌋₊) ^ 2) ≤ D * p ^ (1 / 4 : ℝ) * log (2 + p) ∧
        ∀ N : ℕ, 1 < N → p ^ β + log 2 ≤ log (log N) → exp ((2 + x ⌊t * log p⌋₊) ^ 2) ≤ N := by
  have hE' : (2 : ℝ) ≤ E := by exact_mod_cast hE
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlogE : log 2 ≤ log E := log_le_log (by norm_num) hE'
  have hlogEpos : 0 < log (E : ℝ) := lt_of_lt_of_le hlog2 hlogE
  have ht0 : 0 < t := by rw [ht]; positivity
  have htE : t * log E = 1 / 4 := by rw [ht]; field_simp
  have ht2 : t * log 2 ≤ 1 / 4 := by
    rw [← htE]; exact mul_le_mul_of_nonneg_left hlogE ht0.le
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hlogb : 0 ≤ log (b : ℝ) := log_nonneg hb'
  set a := κ * H with ha
  have ha1 : 1 < a := by nlinarith
  have ha0 : 0 < a := by linarith
  set L := log a with hL
  have hLpos : 0 < L := log_pos ha1
  set K₀ := -2 * log κ with hK₀
  have hK₀pos : 0 < K₀ := by
    have := log_neg hκ hκ1
    rw [hK₀]; linarith
  set B := 1 + t * log b + C with hB
  set D : ℝ := 2 * (C + 2) with hD
  have hDpos : 0 < D := by rw [hD]; positivity
  refine ⟨B, D, 2 + (2 * L + K₀ + 1) ^ 2 + (16 * D) ^ 2, by rw [hB]; positivity, hDpos,
    by nlinarith [sq_nonneg (2 * L + K₀ + 1), sq_nonneg (16 * D)], ?_⟩
  intro p hpT
  have hp2 : 2 < p := by nlinarith [sq_nonneg (2 * L + K₀ + 1), sq_nonneg (16 * D)]
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  set j := ⌊t * log p⌋₊ with hj
  set s := Real.sqrt p with hs
  have hs2 : s ^ 2 = p := Real.sq_sqrt hp0.le
  have hs1 : 2 * L + K₀ + 1 < s := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [sq_nonneg (16 * D)]
  have hs16 : 16 * D < s := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [sq_nonneg (2 * L + K₀ + 1)]
  have hq4 : p ^ (1 / 4 : ℝ) ≤ s := by
    rw [hs, Real.sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  have hlog2p : 0 < log (2 + p) := log_pos (by linarith)
  have hl2le : log 2 ≤ log (2 + p) := log_le_log (by norm_num) (by linarith)
  -- G facts
  have hGf := gs_formula H κ hκ.ne'
  have hpowge : ∀ i : ℕ, 1 ≤ a ^ (2 ^ i) := fun i => one_le_pow₀ ha1.le
  have hpowge' : ∀ i : ℕ, a ≤ a ^ (2 ^ i) := fun i => le_self_pow₀ ha1.le (by positivity)
  have hκa : 1 ≤ κ * a := by rw [ha]; nlinarith
  refine ⟨xs p C E, gs H κ, rfl, rfl, fun i => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨xs_ge p hp2.le C E hC (by omega) i, ?_, ?_⟩
    · rw [hGf i, lt_div_iff₀ hκ]
      have := hpowge i
      linarith
    · rw [hGf i]
      have e : κ ^ 2 * ((κ * H) ^ 2 ^ i / κ) = κ * a ^ 2 ^ i := by
        rw [ha]; field_simp
      rw [e]
      have := hpowge' i
      nlinarith
  · -- G j ^ 2 * exp (-p) ≤ 1
    have h2j : ((2 : ℝ)) ^ j ≤ s := by
      have := pow_floor_le 2 (by norm_num) t p ht0.le hp1
      push_cast at this
      exact this.trans ((rpow_le_rpow_of_exponent_le hp1 ht2).trans hq4)
    have e1 : a ^ (2 ^ j) = exp ((2 : ℝ) ^ j * L) := by
      rw [← Real.exp_log (pow_pos ha0 (2 ^ j)), Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
    have e2 : exp (K₀ / 2) = κ⁻¹ := by
      rw [hK₀, show -2 * log κ / 2 = -log κ by ring, exp_neg, exp_log hκ]
    have hG : gs H κ j = exp ((2 : ℝ) ^ j * L + K₀ / 2) := by
      rw [hGf j, exp_add, ← e1, e2, div_eq_mul_inv]
    have e : gs H κ j ^ 2 * exp (-p) = exp (2 * ((2 : ℝ) ^ j * L + K₀ / 2) - p) := by
      rw [hG, sq, ← exp_add, ← exp_add]
      congr 1
      ring
    rw [e, Real.exp_le_one_iff]
    have hs0 : 1 ≤ s := by linarith
    have hss : s * s = p := by rw [← sq]; exact hs2
    have k1 : (2 : ℝ) ^ j * L ≤ s * L := mul_le_mul_of_nonneg_right h2j hLpos.le
    have k2 : s * (2 * L + K₀ + 1) ≤ s * s := mul_le_mul_of_nonneg_left hs1.le (by linarith)
    have k3 : K₀ ≤ s * K₀ := le_mul_of_one_le_left hK₀pos.le hs0
    linarith
  · rw [hGf j, le_div_iff₀ hκ]
    have := hpowge j
    nlinarith
  · intro d hd
    have hfl : ((⌊(2 + p) ^ C⌋₊ : ℕ) : ℝ) ≤ (2 + p) ^ C := Nat.floor_le (by positivity)
    have hbj : (b : ℝ) ^ j ≤ (2 + p) ^ (t * log b) := by
      refine (pow_floor_le b hb t p ht0.le hp1).trans ?_
      exact rpow_le_rpow hp0.le (by linarith) (mul_nonneg ht0.le hlogb)
    have hd' : (d : ℝ) ≤ (b : ℝ) ^ j * (2 + p) ^ C := by
      have : (d : ℝ) ≤ ((b ^ j * ⌊(2 + p) ^ C⌋₊ : ℕ) : ℝ) := by exact_mod_cast hd
      push_cast at this
      exact this.trans (mul_le_mul_of_nonneg_left hfl (by positivity))
    have hpc : (1 : ℝ) ≤ (2 + p) ^ C := one_le_pow₀ (by linarith)
    have hbj1 : (1 : ℝ) ≤ (b : ℝ) ^ j := one_le_pow₀ hb'
    have hrp : (1 : ℝ) ≤ (2 + p) ^ (t * log b) := le_trans hbj1 hbj
    have hd2 : (d : ℝ) + 1 ≤ 2 * ((2 + p) ^ (t * log b) * (2 + p) ^ C) := by
      have h1 : (b : ℝ) ^ j * (2 + p) ^ C ≤ (2 + p) ^ (t * log b) * (2 + p) ^ C :=
        mul_le_mul_of_nonneg_right hbj (by positivity)
      have h2 : (1 : ℝ) ≤ (2 + p) ^ (t * log b) * (2 + p) ^ C := by nlinarith
      linarith
    have hdpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    calc log ((d : ℝ) + 1) ≤ log (2 * ((2 + p) ^ (t * log b) * (2 + p) ^ C)) :=
          log_le_log hdpos hd2
      _ = log 2 + (t * log b * log (2 + p) + C * log (2 + p)) := by
          rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
            log_rpow (by linarith), log_pow]
      _ ≤ B * log (2 + p) := by rw [hB]; nlinarith
  · have := xs_ge p hp2.le C E hC (by omega) j
    nlinarith
  · -- log U
    have hxl := xs_log p hp2.le C E hC hE j
    have hx0 : log (2 + xs p C E 0) ≤ log 2 + C * log (2 + p) := by
      rw [xs]
      have hpc : (2 : ℝ) ≤ (2 + p) ^ C :=
        le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ 2 + p) (by omega))
      calc log (2 + (2 + p) ^ C) ≤ log (2 * (2 + p) ^ C) := log_le_log (by positivity) (by linarith)
        _ = log 2 + C * log (2 + p) := by
          rw [log_mul (by norm_num) (by positivity), log_pow]
    have hEj : (E : ℝ) ^ j ≤ p ^ (1 / 4 : ℝ) := by
      have := pow_floor_le E (by omega) t p ht0.le hp1
      rwa [htE] at this
    have hEj0 : (0 : ℝ) ≤ (E : ℝ) ^ j := by positivity
    have hxj := xs_ge p hp2.le C E hC (by omega) j
    rw [log_pow]
    push_cast
    have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
    have h1 : log (2 + xs p C E j) ≤ (E : ℝ) ^ j * ((C + 2) * log (2 + p)) := by
      have : log (2 + xs p C E 0) + log 2 ≤ (C + 2) * log (2 + p) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hEj0]
    have h2 : (E : ℝ) ^ j * ((C + 2) * log (2 + p)) ≤ p ^ (1 / 4 : ℝ) * ((C + 2) * log (2 + p)) :=
      mul_le_mul_of_nonneg_right hEj (by positivity)
    rw [hD]
    nlinarith
  · intro N hN hNp
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hlogN : 0 < log (N : ℝ) := log_pos (by linarith)
    -- same bound as previous bullet
    have hxl := xs_log p hp2.le C E hC hE j
    have hx0 : log (2 + xs p C E 0) ≤ log 2 + C * log (2 + p) := by
      rw [xs]
      have hpc : (2 : ℝ) ≤ (2 + p) ^ C :=
        le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ 2 + p) (by omega))
      calc log (2 + (2 + p) ^ C) ≤ log (2 * (2 + p) ^ C) := log_le_log (by positivity) (by linarith)
        _ = log 2 + C * log (2 + p) := by
          rw [log_mul (by norm_num) (by positivity), log_pow]
    have hEj : (E : ℝ) ^ j ≤ p ^ (1 / 4 : ℝ) := by
      have := pow_floor_le E (by omega) t p ht0.le hp1
      rwa [htE] at this
    have hEj0 : (0 : ℝ) ≤ (E : ℝ) ^ j := by positivity
    have hxj := xs_ge p hp2.le C E hC (by omega) j
    have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
    have h1 : log (2 + xs p C E j) ≤ (E : ℝ) ^ j * ((C + 2) * log (2 + p)) := by
      have : log (2 + xs p C E 0) + log 2 ≤ (C + 2) * log (2 + p) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hEj0]
    have h2 : (E : ℝ) ^ j * ((C + 2) * log (2 + p)) ≤ p ^ (1 / 4 : ℝ) * ((C + 2) * log (2 + p)) :=
      mul_le_mul_of_nonneg_right hEj (by positivity)
    have hlogU : log ((2 + xs p C E j) ^ 2) ≤ D * p ^ (1 / 4 : ℝ) * log (2 + p) := by
      rw [log_pow]; push_cast; rw [hD]; nlinarith
    -- log (2+p) ≤ 16 p^(1/8)
    have hl8 : log (2 + p) ≤ 16 * p ^ (1 / 8 : ℝ) := by
      have h3 : log (2 + p) ≤ log (p * p) := log_le_log (by linarith) (by nlinarith)
      rw [log_mul hp0.ne' hp0.ne'] at h3
      have h4 := Real.log_le_rpow_div hp0.le (by norm_num : (0 : ℝ) < 1 / 8)
      linarith
    have hq : 0 < p ^ (1 / 4 : ℝ) := rpow_pos_of_pos hp0 _
    have hq8 : 0 < p ^ (1 / 8 : ℝ) := rpow_pos_of_pos hp0 _
    have hprod : p ^ (1 / 4 : ℝ) * p ^ (1 / 8 : ℝ) * s = p ^ (7 / 8 : ℝ) := by
      rw [hs, Real.sqrt_eq_rpow, ← rpow_add hp0, ← rpow_add hp0]
      norm_num
    have hβ78 : p ^ (7 / 8 : ℝ) ≤ p ^ β := by
      refine rpow_le_rpow_of_exponent_le hp1 ?_
      rw [hβ]; linarith
    have hkey : D * p ^ (1 / 4 : ℝ) * log (2 + p) ≤ p ^ β := by
      refine le_trans ?_ hβ78
      rw [← hprod]
      have h5 : D * p ^ (1 / 4 : ℝ) * log (2 + p) ≤ D * p ^ (1 / 4 : ℝ) * (16 * p ^ (1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left hl8 (by positivity)
      have h6 : 0 < p ^ (1 / 4 : ℝ) * p ^ (1 / 8 : ℝ) := by positivity
      nlinarith
    have hUpos : (0 : ℝ) < (2 + xs p C E j) ^ 2 := pow_pos (by linarith) 2
    have hU : (2 + xs p C E j) ^ 2 ≤ log (N : ℝ) := by
      calc (2 + xs p C E j) ^ 2 = exp (log ((2 + xs p C E j) ^ 2)) := (exp_log hUpos).symm
        _ ≤ exp (log (log (N : ℝ))) := exp_le_exp.mpr (by linarith)
        _ = log (N : ℝ) := exp_log hlogN
    calc exp ((2 + xs p C E j) ^ 2) ≤ exp (log (N : ℝ)) := exp_le_exp.mpr hU
      _ = N := exp_log (by linarith)

end OMA.Bk

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro b C E H κ hb hC hE hH hκ hκ1 hκH t β
  exact OMA.Bk.main b C E H κ hb hC hE hH hκ hκ1 hκH t β rfl rfl
