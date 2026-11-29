import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H1_R1
import Mathlib

namespace OMA.BohrDir
open Finset

theorem norm_small {p : ℕ} [Fact p.Prime] (n : ℤ) :
    ‖ZMod.toAddCircle ((n : ℤ) : ZMod p)‖ ≤ |(n : ℝ)| / p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [ZMod.toAddCircle_intCast, UnitAddCircle.norm_eq]
  have h := round_le ((n : ℝ) / p) 0
  simp only [Int.cast_zero, sub_zero] at h
  rwa [abs_div, abs_of_pos hp] at h

end OMA.BohrDir

set_option maxHeartbeats 1000000 in
open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H1_R1.H2 := by
  classical
  intro p _ F u D hu hu8 hD hDp
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  set m : ℕ := max 1 F.card with hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_max_left 1 F.card
  have hFm : F.card ≤ m := le_max_right 1 F.card
  set lp := Real.log (p : ℝ) with hlp
  set ℓ := Real.log (8 / u) with hℓ
  -- log 64 ≥ 4
  have he4 : Real.exp 4 ≤ 64 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have h3 : Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 4
    refine h3.trans (by norm_num)
  have hℓ4 : 4 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    refine he4.trans ?_
    rw [le_div_iff₀ hu]
    linarith
  have hD' : 2 * (m : ℝ) * ℓ ≤ D := hD
  have hD8 : 8 * (m : ℝ) ≤ D := by nlinarith
  have hD0 : 0 < D := by linarith
  have hlp8 : 8 ≤ lp := by linarith
  set X := Real.exp (lp / D) with hX
  have hX1 : 1 ≤ X := by rw [hX]; exact Real.one_le_exp (by positivity)
  set y := Real.exp (lp / 8) with hy
  have hy2 : 2 ≤ y := by
    have h1 : Real.exp 1 ≤ y := by rw [hy]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hy8 : y ^ 8 = p := by
    rw [hy, ← Real.exp_nat_mul]
    have : ((8 : ℕ) : ℝ) * (lp / 8) = lp := by push_cast; ring
    rw [this, hlp, Real.exp_log hpr]
  have hXy : X ≤ y := by
    rw [hX, hy]
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ hD0 (by norm_num)]
    nlinarith
  set L : ℕ := max 3 ⌈X⌉₊ with hL
  have hL3 : 3 ≤ L := le_max_left _ _
  have hXL : X ≤ L := (Nat.le_ceil X).trans (by exact_mod_cast le_max_right 3 ⌈X⌉₊)
  have hLX : (L : ℝ) ≤ X + 4 := by
    have h1 : L ≤ ⌈X⌉₊ + 3 := by rw [hL]; omega
    have h2 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
    have h3 : (L : ℝ) ≤ (⌈X⌉₊ : ℝ) + 3 := by exact_mod_cast h1
    linarith
  have hy7 : (2 : ℝ) ^ 7 ≤ y ^ 7 := pow_le_pow_left₀ (by norm_num) hy2 7
  have hLp : L ≤ p := by
    have : (L : ℝ) ≤ p := by
      rw [← hy8]
      have : y ^ 8 = y * y ^ 7 := by ring
      rw [this]
      nlinarith
    exact_mod_cast this
  set K : ℕ := ⌈(L : ℝ) / u⌉₊ + 1 with hK
  have hK1 : 1 ≤ K := by omega
  have hLK : (L : ℝ) / u < K := by
    rw [hK]; push_cast
    have := Nat.le_ceil ((L : ℝ) / u)
    linarith
  have hKle : (K : ℝ) ≤ 8 / u * X := by
    have h1 : (⌈(L : ℝ) / u⌉₊ : ℝ) < (L : ℝ) / u + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [hK]; push_cast
    have h2 : (L : ℝ) / u ≤ (X + 4) / u := div_le_div_of_nonneg_right hLX hu.le
    have h3 : (2 : ℝ) ≤ 1 / u := by rw [le_div_iff₀ hu]; linarith
    have h4 : (X + 4) / u + 1 / u = (X + 5) / u := by ring
    have h5 : (X + 5) / u ≤ 8 / u * X := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hu]
      linarith
    linarith
  -- K ^ |F| < p
  have hKpow : K ^ F.card < p := by
    have h0 : (0 : ℝ) < 8 / u := by positivity
    have h1 : (K : ℝ) ^ F.card ≤ (K : ℝ) ^ m :=
      pow_le_pow_right₀ (by exact_mod_cast hK1) hFm
    have h2 : (K : ℝ) ^ m ≤ (8 / u * X) ^ m := pow_le_pow_left₀ (by positivity) hKle m
    have h3 : (8 / u) ^ m = Real.exp (m * ℓ) := by
      rw [Real.exp_nat_mul, hℓ, Real.exp_log h0]
    have h4 : X ^ m = Real.exp (m * (lp / D)) := by
      rw [Real.exp_nat_mul]
    have h5 : (8 / u * X) ^ m = Real.exp (m * ℓ + m * (lp / D)) := by
      rw [mul_pow, h3, h4, Real.exp_add]
    have h6 : (m : ℝ) * ℓ + m * (lp / D) < lp := by
      have a1 : (m : ℝ) * ℓ ≤ lp / 2 := by linarith
      have a2 : (m : ℝ) * (lp / D) ≤ lp / 8 := by
        rw [← mul_div_assoc, div_le_div_iff₀ hD0 (by norm_num)]
        nlinarith
      linarith
    have h7 : (K : ℝ) ^ F.card < p := by
      calc (K : ℝ) ^ F.card ≤ Real.exp (m * ℓ + m * (lp / D)) := by rw [← h5]; exact h1.trans h2
        _ < Real.exp lp := Real.exp_lt_exp.mpr h6
        _ = p := by rw [hlp, Real.exp_log hpr]
    exact_mod_cast h7
  have hcard : (Fintype.piFinset (fun _ : {γ // γ ∈ F} => range K)).card <
      (univ : Finset (ZMod p)).card := by
    simpa [ZMod.card] using hKpow
  obtain ⟨d₁, -, d₂, -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun d γ => (γ.1 * d).val * K / p) (by
      intro d _
      simp only [Finset.mem_coe, Fintype.mem_piFinset, mem_range]
      intro γ
      exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) hK1))
  refine ⟨L, d₁ - d₂, sub_ne_zero.mpr hne, hL3, hXL, hLp, ?_⟩
  intro j hj s hs
  have hjL : j < L := mem_range.mp hj
  set a := (s * d₁).val with ha
  set b := (s * d₂).val with hb
  have h : a * K / p = b * K / p := congr_fun heq ⟨s, hs⟩
  have h1 := Nat.mul_div_le (a * K) p
  have h2 := Nat.lt_mul_div_succ (a * K) hp
  have h3 := Nat.mul_div_le (b * K) p
  have h4 := Nat.lt_mul_div_succ (b * K) hp
  rw [h] at h1 h2
  rw [mul_add, mul_one] at h2 h4
  have hab : |((a : ℤ) - b)| * K < p := by
    have h1' : ((p * (b * K / p) : ℕ) : ℤ) ≤ (a : ℤ) * K := by exact_mod_cast h1
    have h2' : (a : ℤ) * K < ((p * (b * K / p) : ℕ) : ℤ) + p := by exact_mod_cast h2
    have h3' : ((p * (b * K / p) : ℕ) : ℤ) ≤ (b : ℤ) * K := by exact_mod_cast h3
    have h4' : (b : ℤ) * K < ((p * (b * K / p) : ℕ) : ℤ) + p := by exact_mod_cast h4
    have e : |((a : ℤ) - b)| * K = |(a : ℤ) * K - b * K| := by
      rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (K : ℤ))]
    rw [e, abs_lt]
    constructor <;> linarith
  have ecast : s * (j • (d₁ - d₂)) = (((j : ℤ) * ((a : ℤ) - b) : ℤ) : ZMod p) := by
    push_cast
    rw [ha, hb, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, nsmul_eq_mul]
    ring
  rw [ecast]
  refine lt_of_le_of_lt (OMA.BohrDir.norm_small _) ?_
  rw [div_lt_iff₀ hpr]
  push_cast
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ))]
  have habr : |((a : ℝ) - b)| * K < p := by exact_mod_cast hab
  have hjr : (j : ℝ) ≤ L := by exact_mod_cast hjL.le
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hLuK : (L : ℝ) < K * u := by rwa [div_lt_iff₀ hu] at hLK
  have hnn : 0 ≤ |((a : ℝ) - b)| := abs_nonneg _
  -- j * |t| * K ≤ L * |t| * K < K u p  →  j |t| < u p
  have h5 : (j : ℝ) * |((a : ℝ) - b)| * K ≤ L * (|((a : ℝ) - b)| * K) := by
    have := mul_le_mul_of_nonneg_right hjr (mul_nonneg hnn hKpos.le)
    linarith
  have h6 : (L : ℝ) * (|((a : ℝ) - b)| * K) ≤ L * p :=
    mul_le_mul_of_nonneg_left habr.le (Nat.cast_nonneg _)
  have h7 : (L : ℝ) * p < K * u * p := mul_lt_mul_of_pos_right hLuK hpr
  have h8 : (j : ℝ) * |((a : ℝ) - b)| * K < u * p * K := by linarith
  exact lt_of_mul_lt_mul_right h8 hKpos.le
