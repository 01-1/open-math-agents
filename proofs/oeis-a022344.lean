import OMAStatements.S_oeis_a022344
import Mathlib

/-! # Draft sublemmas for oeis-a022344 (norm form of the Binet embedding)

For a Fibonacci sequence `F` put `β = F 1 - F 0 * ψ ∈ ℤ[goldenRatio]`. Then
`F 1 ^ 2 - F 0 * F 2 = N(β)`, a shift multiplies `β` by `goldenRatio`, and the product
sequence `F3` of the statement has `β₃ = β₁ * conj β₂ * ψ ^ j`.
The lemmas below are the integer shadows of these facts, plus the description
of Wythoff rows by the window `1/goldenRatio < b - n goldenRatio < goldenRatio` for the conjugate.
-/

namespace A022344Proof
open OMA.S_oeis_a022344

open Real

/-- The norm form at index `i`: `N(β goldenRatio^i)`. -/
def nrm (F : ℤ → ℤ) (i : ℤ) : ℤ := F (i + 1) ^ 2 - F i * F (i + 2)

theorem fib3 {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) : F (i + 3) = F (i + 2) + F (i + 1) := by
  have h := hF (i + 1)
  rwa [show i + 1 + 2 = i + 3 by ring, show i + 1 + 1 = i + 2 by ring] at h

/-- Cassini: a shift multiplies the norm by `N(goldenRatio) = -1`. -/
theorem nrm_succ {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) : nrm F (i + 1) = -nrm F i := by
  unfold nrm
  rw [show i + 1 + 1 = i + 2 by ring, show i + 1 + 2 = i + 3 by ring, fib3 hF i, hF i]
  ring

theorem nrm_natAbs {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) :
    (nrm F i).natAbs = (nrm F 0).natAbs := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [nrm_succ hF, Int.natAbs_neg, ih]
  | pred k ih =>
    have h := nrm_succ hF (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -k by ring] at h
    rw [h, Int.natAbs_neg] at ih
    exact ih

theorem fibChar_eq_nrm (F : ℤ → ℤ) : fibChar F = (nrm F 0).natAbs := by
  simp [fibChar, nrm]

/-- The characteristic is invariant under index shifts. -/
theorem fibChar_shift {F : ℤ → ℤ} (hF : IsFibSeq F) (s : ℤ) :
    fibChar (fun i => F (i + s)) = fibChar F := by
  rw [fibChar_eq_nrm, fibChar_eq_nrm, ← nrm_natAbs hF s]
  simp only [nrm]
  rw [show (0 : ℤ) + 1 + s = s + 1 by ring, show (0 : ℤ) + s = s by ring,
    show (0 : ℤ) + 2 + s = s + 2 by ring]

/-- Ramsey's product sequence, for fixed `j`. -/
def F3 (F1 F2 : ℤ → ℤ) (j : ℤ) : ℤ → ℤ :=
  fun i => F1 i * F2 (j + 1) - F1 (i + 1) * F2 j

theorem F3_isFib {F1 : ℤ → ℤ} (h1 : IsFibSeq F1) (F2 : ℤ → ℤ) (j : ℤ) :
    IsFibSeq (F3 F1 F2 j) := by
  intro i
  simp only [F3]
  rw [show i + 2 + 1 = i + 3 by ring, show i + 1 + 1 = i + 2 by ring, fib3 h1 i, h1 i]
  ring

/-- `β₃(j+1) = ψ β₃(j) = -goldenRatio⁻¹ β₃(j)`: raising `j` shifts the product sequence and flips its sign. -/
theorem F3_succ {F1 F2 : ℤ → ℤ} (h1 : IsFibSeq F1) (h2 : IsFibSeq F2) (j i : ℤ) :
    F3 F1 F2 (j + 1) (i + 1) = -F3 F1 F2 j i := by
  simp only [F3]
  rw [show j + 1 + 1 = j + 2 by ring, show i + 1 + 1 = i + 2 by ring, h1 i, h2 j]
  ring

/-- Multiplicativity of the norm: `N(β₁ conj β₂ ψ^j) = N(β₁) N(β₂ goldenRatio^j)`. -/
theorem nrm_F3 {F1 F2 : ℤ → ℤ} (h1 : IsFibSeq F1) (h2 : IsFibSeq F2) (j : ℤ) :
    nrm (F3 F1 F2 j) 0 = nrm F1 0 * nrm F2 j := by
  simp only [nrm, F3]
  rw [show (0 : ℤ) + 1 + 1 = 0 + 2 by ring, show (0 : ℤ) + 2 + 1 = 0 + 3 by ring,
    fib3 h1 0, h1 0, h2 j]
  ring

/-- Ramsey's multiplication rule for characteristics, for every `j`. -/
theorem fibChar_F3 {F1 F2 : ℤ → ℤ} (h1 : IsFibSeq F1) (h2 : IsFibSeq F2) (j : ℤ) :
    fibChar (F3 F1 F2 j) = fibChar F1 * fibChar F2 := by
  rw [fibChar_eq_nrm, fibChar_eq_nrm, fibChar_eq_nrm, nrm_F3 h1 h2, Int.natAbs_mul,
    nrm_natAbs h2 j]

theorem fibExt_zero (a b : ℤ) : fibExt a b 0 = a := rfl
theorem fibExt_one (a b : ℤ) : fibExt a b 1 = b := rfl
theorem fibExt_two (a b : ℤ) : fibExt a b 2 = b + a := rfl

theorem fibExt_isFib (a b : ℤ) : IsFibSeq (fibExt a b) := by
  intro i
  match i with
  | Int.ofNat k =>
    show fibExt a b (Int.ofNat (k + 2)) = fibExt a b (Int.ofNat (k + 1)) + fibExt a b (Int.ofNat k)
    rfl
  | Int.negSucc 0 =>
    show b = a + (b - a)
    ring
  | Int.negSucc 1 =>
    show a = (b - a) + (2 * a - b)
    ring
  | Int.negSucc (k + 2) =>
    show fibNeg a b k = fibNeg a b (k + 1) + fibNeg a b (k + 2)
    simp only [fibNeg]
    ring

theorem wythoffRow_isFib (n : ℕ) : IsFibSeq (wythoffRow n) := fibExt_isFib _ _

/-- The characteristic of row `n` is `a(n)`. -/
theorem fibChar_wythoffRow (n : ℕ) : fibChar (wythoffRow n) = a022344 n := by
  simp only [fibChar, a022344, wythoffRow, fibExt_zero, fibExt_one, fibExt_two]
  congr 1
  ring

/-- Part of claim 1 that needs no existence argument: appearing in row `n` forces
characteristic `a(n)`. -/
theorem fibChar_of_appears {F : ℤ → ℤ} (hF : IsFibSeq F) {n : ℕ} (h : AppearsInRow F n) :
    fibChar F = a022344 n := by
  obtain ⟨s, hs⟩ := h
  rw [← fibChar_wythoffRow, ← fibChar_shift hF s]
  congr 1
  funext i
  exact hs i

/-- Row window: the conjugate `β' = b - n goldenRatio` of row `n` lies in `(1/goldenRatio, goldenRatio)`. -/
theorem row_window (n : ℕ) :
    goldenRatio - 1 < (⌊((n + 1 : ℕ) : ℝ) * goldenRatio⌋ : ℝ) - n * goldenRatio ∧
      (⌊((n + 1 : ℕ) : ℝ) * goldenRatio⌋ : ℝ) - n * goldenRatio < goldenRatio := by
  have h1 := Int.floor_le (((n + 1 : ℕ) : ℝ) * goldenRatio)
  have h2 := Int.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * goldenRatio)
  have hirr : Irrational (((n + 1 : ℕ) : ℝ) * goldenRatio) :=
    goldenRatio_irrational.natCast_mul (Nat.succ_ne_zero n)
  have hne := hirr.ne_int ⌊((n + 1 : ℕ) : ℝ) * goldenRatio⌋
  have h3 := lt_of_le_of_ne h1 (Ne.symm hne)
  push_cast at h2 h3 ⊢
  constructor <;> nlinarith

/-- Converse: integers `n, b` with `β = b - n ψ > 0` and `β' = b - n goldenRatio ∈ (1/goldenRatio, goldenRatio)`
are exactly the first two entries of row `n ≥ 0`. -/
theorem row_of_window (n b : ℤ) (hpos : 0 < (b : ℝ) + n * (goldenRatio - 1))
    (hlo : goldenRatio - 1 < (b : ℝ) - n * goldenRatio)
    (hhi : (b : ℝ) - n * goldenRatio < goldenRatio) :
    0 ≤ n ∧ ⌊((n : ℝ) + 1) * goldenRatio⌋ = b := by
  have hgoldenRatio := one_lt_goldenRatio
  refine ⟨?_, ?_⟩
  · by_contra hn
    have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    have e1 := mul_nonneg (by linarith : (0 : ℝ) ≤ -(n + 1)) (by linarith : (0 : ℝ) ≤ goldenRatio)
    have e2 := mul_nonneg (by linarith : (0 : ℝ) ≤ -n) (by linarith : (0 : ℝ) ≤ goldenRatio - 1)
    nlinarith
  · rw [Int.floor_eq_iff]
    constructor <;> nlinarith


/-! ## Binet coordinates `β_i = F(i+1) - F(i) ψ` and `β'_i = F(i+1) - F(i) goldenRatio` -/

/-- `β` at index `i`. -/
noncomputable def bet (F : ℤ → ℤ) (i : ℤ) : ℝ := F (i + 1) + F i * (goldenRatio - 1)

/-- The conjugate `β'` at index `i`. -/
noncomputable def gam (F : ℤ → ℤ) (i : ℤ) : ℝ := F (i + 1) - F i * goldenRatio

theorem bet_zero (F : ℤ → ℤ) : bet F 0 = F 1 + F 0 * (goldenRatio - 1) := by simp [bet]
theorem gam_zero (F : ℤ → ℤ) : gam F 0 = F 1 - F 0 * goldenRatio := by simp [gam]

theorem bet_succ {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) : bet F (i + 1) = goldenRatio * bet F i := by
  have h : (F (i + 2) : ℝ) = F (i + 1) + F i := by exact_mod_cast hF i
  unfold bet
  rw [show i + 1 + 1 = i + 2 by ring]
  linear_combination h - (F i : ℝ) * goldenRatio_sq

theorem gam_succ {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) : gam F (i + 1) * goldenRatio = -gam F i := by
  have h : (F (i + 2) : ℝ) = F (i + 1) + F i := by exact_mod_cast hF i
  unfold gam
  rw [show i + 1 + 1 = i + 2 by ring]
  linear_combination goldenRatio * h - (F (i + 1) : ℝ) * goldenRatio_sq

theorem abs_gam_succ {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) : |gam F (i + 1)| * goldenRatio = |gam F i| := by
  have h := congrArg abs (gam_succ hF i)
  rwa [abs_mul, abs_neg, abs_of_pos goldenRatio_pos] at h

theorem bet_zpow {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) : bet F i = bet F 0 * goldenRatio ^ i := by
  have h0 : goldenRatio ≠ 0 := goldenRatio_pos.ne'
  induction i using Int.induction_on with
  | zero => simp
  | succ k ih => rw [bet_succ hF, ih, zpow_add_one₀ h0]; ring
  | pred k ih =>
    have h := bet_succ hF (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -k by ring, ih] at h
    rw [zpow_sub_one₀ h0]
    have e : bet F (-(k : ℤ) - 1) = goldenRatio⁻¹ * (goldenRatio * bet F (-(k : ℤ) - 1)) := by
      rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    rw [e, ← h]; ring

theorem abs_gam_zpow {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) : |gam F i| * goldenRatio ^ i = |gam F 0| := by
  have h0 : goldenRatio ≠ 0 := goldenRatio_pos.ne'
  induction i using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one₀ h0, ← ih, ← abs_gam_succ hF k]; ring
  | pred k ih =>
    have h := abs_gam_succ hF (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -k by ring] at h
    rw [← ih, ← h, zpow_sub_one₀ h0]
    have e : goldenRatio * (goldenRatio ^ (-(k : ℤ)) * goldenRatio⁻¹) = goldenRatio ^ (-(k : ℤ)) := by
      rw [mul_comm (goldenRatio ^ (-(k : ℤ))), ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    rw [mul_assoc, e]

/-- Eventual positivity forces `β > 0`. -/
theorem bet_pos_of_evpos {F : ℤ → ℤ} (hF : IsFibSeq F) (hp : EventuallyPos F) : 0 < bet F 0 := by
  obtain ⟨I, hI⟩ := hp
  have a : (0 : ℝ) < F I := by exact_mod_cast hI I le_rfl
  have b : (0 : ℝ) < F (I + 1) := by exact_mod_cast hI (I + 1) (by omega)
  have h : 0 < bet F I := by
    unfold bet
    nlinarith [one_lt_goldenRatio]
  rw [bet_zpow hF I] at h
  by_contra hc
  push_neg at hc
  nlinarith [zpow_pos goldenRatio_pos I]

/-! ## Fibonacci sequences are determined by two consecutive values -/

theorem isFib_shift {F : ℤ → ℤ} (hF : IsFibSeq F) (s : ℤ) : IsFibSeq (fun i => F (i + s)) := by
  intro i
  have h := hF (i + s)
  show F (i + 2 + s) = F (i + 1 + s) + F (i + s)
  rw [show i + 2 + s = i + s + 2 by ring, show i + 1 + s = i + s + 1 by ring]
  exact h

theorem fib_ext {F G : ℤ → ℤ} (hF : IsFibSeq F) (hG : IsFibSeq G) (h0 : F 0 = G 0)
    (h1 : F 1 = G 1) : ∀ i, F i = G i := by
  have key : ∀ i : ℤ, F i = G i ∧ F (i + 1) = G (i + 1) := by
    intro i
    induction i using Int.induction_on with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show (k : ℤ) + 1 + 1 = k + 2 by ring, hF k, hG k, ih.1, ih.2]
    | pred k ih =>
      have a := hF (-(k : ℤ) - 1)
      have b := hG (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 2 = -k + 1 by ring, show -(k : ℤ) - 1 + 1 = -k by ring] at a b
      refine ⟨by linarith [ih.1, ih.2], ?_⟩
      rw [show -(k : ℤ) - 1 + 1 = -k by ring]
      exact ih.1
  exact fun i => (key i).1

/-! ## Rows: window, positivity, nonzero characteristic -/

/-- Window lemma with a closed lower end; the endpoint is excluded by irrationality. -/
theorem row_of_window' (n b : ℤ) (hpos : 0 < (b : ℝ) + n * (goldenRatio - 1))
    (hlo : goldenRatio - 1 ≤ (b : ℝ) - n * goldenRatio) (hhi : (b : ℝ) - n * goldenRatio < goldenRatio) :
    0 ≤ n ∧ ⌊((n : ℝ) + 1) * goldenRatio⌋ = b := by
  have hgoldenRatio := one_lt_goldenRatio
  have hn : 0 ≤ n := by
    by_contra hn
    have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    have e1 := mul_nonneg (by linarith : (0 : ℝ) ≤ -(n + 1)) (by linarith : (0 : ℝ) ≤ goldenRatio)
    have e2 := mul_nonneg (by linarith : (0 : ℝ) ≤ -n) (by linarith : (0 : ℝ) ≤ goldenRatio - 1)
    nlinarith
  refine ⟨hn, ?_⟩
  have hirr := (goldenRatio_irrational.intCast_mul (by omega : n + 1 ≠ 0)).ne_int (b + 1)
  push_cast at hirr
  rw [Int.floor_eq_iff]
  exact ⟨by nlinarith, lt_of_le_of_ne (by nlinarith) hirr⟩

theorem window_of_appears {F : ℤ → ℤ} {n : ℕ} {s : ℤ} (hs : ∀ i, F (i + s) = wythoffRow n i) :
    goldenRatio - 1 < gam F s ∧ gam F s < goldenRatio := by
  have h0 := hs 0
  have h1 := hs 1
  rw [zero_add, show wythoffRow n 0 = (n : ℤ) from rfl] at h0
  rw [add_comm, show wythoffRow n 1 = ⌊((n + 1 : ℕ) : ℝ) * goldenRatio⌋ from rfl] at h1
  unfold gam
  rw [h0, h1, Int.cast_natCast]
  exact row_window n

theorem row_b_pos (n : ℕ) : 0 < ⌊((n + 1 : ℕ) : ℝ) * goldenRatio⌋ := by
  have h := (row_window n).1
  have h2 : (0 : ℝ) < (⌊((n + 1 : ℕ) : ℝ) * goldenRatio⌋ : ℝ) := by
    have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) goldenRatio_pos.le
    linarith [one_lt_goldenRatio]
  exact_mod_cast h2

theorem fibNat_pos (a b : ℤ) (ha : 0 ≤ a) (hb : 0 < b) (k : ℕ) :
    0 ≤ fibNat a b k ∧ 0 < fibNat a b (k + 1) := by
  induction k with
  | zero => exact ⟨ha, hb⟩
  | succ k ih =>
    refine ⟨ih.2.le, ?_⟩
    show 0 < fibNat a b (k + 1) + fibNat a b k
    linarith [ih.1, ih.2]

theorem evpos_of_appears {F : ℤ → ℤ} {n : ℕ} (h : AppearsInRow F n) : EventuallyPos F := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s + 1, fun j hj => ?_⟩
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j - s - 1)
  have e := hs (j - s)
  rw [show j - s + s = j by ring] at e
  rw [e, show j - s = ((k + 1 : ℕ) : ℤ) by push_cast; omega]
  exact (fibNat_pos _ _ (by omega) (row_b_pos n) k).2

theorem norm_ne (n : ℕ) (b : ℤ) (lo : goldenRatio - 1 < (b : ℝ) - n * goldenRatio) :
    b ^ 2 - (n : ℤ) * b - (n : ℤ) ^ 2 ≠ 0 := by
  intro h
  have hr : (b : ℝ) ^ 2 - (n : ℝ) * b - (n : ℝ) ^ 2 = 0 := by exact_mod_cast h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hgoldenRatio := one_lt_goldenRatio
  have e := mul_nonneg hn goldenRatio_pos.le
  have p1 : 0 < (b : ℝ) - n * goldenRatio := by linarith
  have p2 : 0 < (b : ℝ) + n * (goldenRatio - 1) := by nlinarith
  have key : ((b : ℝ) - n * goldenRatio) * (b + n * (goldenRatio - 1)) = (b : ℝ) ^ 2 - n * b - (n : ℝ) ^ 2 := by
    linear_combination (-(n : ℝ) ^ 2) * goldenRatio_sq
  have := mul_pos p1 p2
  linarith

theorem a_ne_zero (n : ℕ) : a022344 n ≠ 0 := by
  unfold a022344
  rw [Int.natAbs_ne_zero]
  exact norm_ne n _ (row_window n).1

/-! ## Existence and uniqueness of the row -/

/-- The window can be occupied at one index only. -/
theorem window_not_lt {F : ℤ → ℤ} (hF : IsFibSeq F) {s t : ℤ}
    (hs : goldenRatio - 1 < gam F s ∧ gam F s < goldenRatio) (ht : goldenRatio - 1 < gam F t ∧ gam F t < goldenRatio) : ¬ s < t := by
  intro hlt
  have hgoldenRatio := goldenRatio_pos
  have h1 := one_lt_goldenRatio
  have gs : 0 < gam F s := by linarith [hs.1]
  have gt : 0 < gam F t := by linarith [ht.1]
  have es := abs_gam_zpow hF s
  have et := abs_gam_zpow hF t
  rw [abs_of_pos gs] at es
  rw [abs_of_pos gt] at et
  rcases (by omega : t = s + 1 ∨ s + 2 ≤ t) with h | h
  · subst h
    have e := gam_succ hF s
    have := mul_pos gt hgoldenRatio
    linarith
  · have hmono : goldenRatio ^ (s + 2) ≤ goldenRatio ^ t := zpow_le_zpow_right₀ h1.le h
    have h2 : goldenRatio ^ (s + 2) = goldenRatio ^ s * goldenRatio * goldenRatio := by
      rw [show s + 2 = s + 1 + 1 by ring, zpow_add_one₀ hgoldenRatio.ne', zpow_add_one₀ hgoldenRatio.ne']
    have hp := zpow_pos hgoldenRatio s
    have h3 : gam F t * (goldenRatio ^ s * goldenRatio * goldenRatio) ≤ gam F s * goldenRatio ^ s := by
      rw [es, ← et, ← h2]
      exact mul_le_mul_of_nonneg_left hmono gt.le
    have h4 : gam F t * goldenRatio * goldenRatio ≤ gam F s := by
      by_contra h'
      push_neg at h'
      nlinarith
    have h5 : 0 < (gam F t - (goldenRatio - 1)) * (goldenRatio * goldenRatio) := mul_pos (by linarith [ht.1]) (mul_pos hgoldenRatio hgoldenRatio)
    have h6 : (goldenRatio - 1) * (goldenRatio * goldenRatio) = goldenRatio := by linear_combination goldenRatio * goldenRatio_sq
    nlinarith [hs.2]

theorem row_unique {F : ℤ → ℤ} (hF : IsFibSeq F) {n m : ℕ} (hn : AppearsInRow F n)
    (hm : AppearsInRow F m) : n = m := by
  obtain ⟨s, hs⟩ := hn
  obtain ⟨t, ht⟩ := hm
  have ws := window_of_appears hs
  have wt := window_of_appears ht
  have e : s = t :=
    le_antisymm (not_lt.mp (window_not_lt hF wt ws)) (not_lt.mp (window_not_lt hF ws wt))
  subst e
  have h : (n : ℤ) = (m : ℤ) := (hs 0).symm.trans (ht 0)
  exact_mod_cast h

/-- Every Fibonacci sequence with `β > 0` is a shift of a Wythoff row. -/
theorem exists_row {F : ℤ → ℤ} (hF : IsFibSeq F) (hb : 0 < bet F 0) :
    ∃ n : ℕ, AppearsInRow F n := by
  have hgoldenRatio := goldenRatio_pos
  have hgoldenRatio1 := one_lt_goldenRatio
  have hbpos : ∀ i, 0 < bet F i := fun i => by
    rw [bet_zpow hF i]
    exact mul_pos hb (zpow_pos hgoldenRatio i)
  have hg0 : gam F 0 ≠ 0 := by
    intro h
    rw [gam_zero] at h
    rw [bet_zero] at hb
    by_cases h0 : F 0 = 0
    · have h0' : (F 0 : ℝ) = 0 := by exact_mod_cast h0
      rw [h0'] at h hb
      linarith
    · exact (goldenRatio_irrational.intCast_mul h0).ne_int (F 1) (by linarith)
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow (abs_pos.mpr hg0) hgoldenRatio1
  rw [zpow_add_one₀ hgoldenRatio.ne'] at hk2
  have hQ := abs_gam_zpow hF k
  have hp := zpow_pos hgoldenRatio k
  have hA1 : 1 ≤ |gam F k| := by
    by_contra h
    push_neg at h
    nlinarith
  have hA2 : |gam F k| < goldenRatio := by
    by_contra h
    push_neg at h
    nlinarith
  have key : ∃ s, goldenRatio - 1 ≤ gam F s ∧ gam F s < goldenRatio := by
    rcases lt_or_ge 0 (gam F k) with hpos | hneg
    · rw [abs_of_pos hpos] at hA1 hA2
      exact ⟨k, by linarith [goldenRatio_lt_two], hA2⟩
    · rw [abs_of_nonpos hneg] at hA1 hA2
      have hs := gam_succ hF k
      refine ⟨k + 1, ?_, ?_⟩
      · by_contra h
        push_neg at h
        nlinarith [goldenRatio_sq]
      · by_contra h
        push_neg at h
        nlinarith [goldenRatio_sq]
  obtain ⟨s, hlo, hhi⟩ := key
  obtain ⟨hn, hfl⟩ := row_of_window' (F s) (F (s + 1)) (hbpos s) hlo hhi
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn
  refine ⟨m, s, ?_⟩
  refine fib_ext (isFib_shift hF s) (wythoffRow_isFib m) ?_ ?_
  · show F (0 + s) = (m : ℤ)
    rw [zero_add]
    exact hm
  · show F (1 + s) = ⌊((m + 1 : ℕ) : ℝ) * goldenRatio⌋
    rw [add_comm, ← hfl, hm]
    simp

/-! ## The product sequence over all `j` -/

theorem bet_ne_zero {G : ℤ → ℤ} (h : fibChar G ≠ 0) : bet G 0 ≠ 0 := by
  intro hb
  rw [bet_zero] at hb
  by_cases h0 : G 0 = 0
  · have h0' : (G 0 : ℝ) = 0 := by exact_mod_cast h0
    rw [h0'] at hb
    have h1 : G 1 = 0 := by exact_mod_cast (by linarith : (G 1 : ℝ) = 0)
    apply h
    simp [fibChar, h0, h1]
  · exact (goldenRatio_irrational.intCast_mul h0).ne_int (G 0 - G 1) (by push_cast; linarith)

theorem F3_bet {F1 F2 : ℤ → ℤ} (h1 : IsFibSeq F1) (h2 : IsFibSeq F2) (j : ℤ) :
    bet (F3 F1 F2 (j + 1)) 1 = -bet (F3 F1 F2 j) 0 := by
  have e0 := F3_succ h1 h2 j 0
  have e1 := F3_succ h1 h2 j 1
  rw [zero_add] at e0
  unfold bet
  rw [zero_add, e1, e0]
  push_cast
  ring

theorem flip {F1 F2 : ℤ → ℤ} (h1 : IsFibSeq F1) (h2 : IsFibSeq F2) (j : ℤ)
    (h : bet (F3 F1 F2 j) 0 < 0) : 0 < bet (F3 F1 F2 (j + 1)) 0 := by
  have e1 := F3_bet h1 h2 j
  have e2 := bet_succ (F3_isFib h1 F2 (j + 1)) 0
  rw [zero_add] at e2
  by_contra hcon
  push_neg at hcon
  nlinarith [goldenRatio_pos]

/-- `F3_j` or its negative appears in row `p`. -/
abbrev Both (F1 F2 : ℤ → ℤ) (p : ℕ) (j : ℤ) : Prop :=
  AppearsInRow (F3 F1 F2 j) p ∨ AppearsInRow (fun i => -F3 F1 F2 j i) p

theorem stepU {F1 F2 : ℤ → ℤ} (h1 : IsFibSeq F1) (h2 : IsFibSeq F2) (p : ℕ) (j : ℤ)
    (h : Both F1 F2 p j) : Both F1 F2 p (j + 1) := by
  rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
  · right
    refine ⟨s + 1, fun i => ?_⟩
    show -F3 F1 F2 (j + 1) (i + (s + 1)) = wythoffRow p i
    rw [← add_assoc, F3_succ h1 h2, neg_neg]
    exact hs i
  · left
    refine ⟨s + 1, fun i => ?_⟩
    rw [← add_assoc, F3_succ h1 h2]
    exact hs i

theorem stepD {F1 F2 : ℤ → ℤ} (h1 : IsFibSeq F1) (h2 : IsFibSeq F2) (p : ℕ) (j : ℤ)
    (h : Both F1 F2 p (j + 1)) : Both F1 F2 p j := by
  rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
  · right
    refine ⟨s - 1, fun i => ?_⟩
    show -F3 F1 F2 j (i + (s - 1)) = wythoffRow p i
    have e := F3_succ h1 h2 j (i + (s - 1))
    rw [show i + (s - 1) + 1 = i + s by ring] at e
    rw [← e]
    exact hs i
  · left
    refine ⟨s - 1, fun i => ?_⟩
    have e := F3_succ h1 h2 j (i + (s - 1))
    rw [show i + (s - 1) + 1 = i + s by ring] at e
    have e' : -F3 F1 F2 (j + 1) (i + s) = wythoffRow p i := hs i
    rw [e, neg_neg] at e'
    exact e'

theorem all_j {F1 F2 : ℤ → ℤ} (h1 : IsFibSeq F1) (h2 : IsFibSeq F2) {p : ℕ} {j0 : ℤ}
    (hp : AppearsInRow (F3 F1 F2 j0) p) (j : ℤ) : Both F1 F2 p j := by
  have up : ∀ d : ℕ, Both F1 F2 p (j0 + d) := by
    intro d
    induction d with
    | zero => left; simpa using hp
    | succ d ih =>
      have h := stepU h1 h2 p _ ih
      rwa [show j0 + (d : ℤ) + 1 = j0 + ((d + 1 : ℕ) : ℤ) by push_cast; ring] at h
  have down : ∀ d : ℕ, Both F1 F2 p (j0 - d) := by
    intro d
    induction d with
    | zero => left; simpa using hp
    | succ d ih =>
      have e : j0 - (d : ℤ) = (j0 - ((d + 1 : ℕ) : ℤ)) + 1 := by push_cast; ring
      rw [e] at ih
      exact stepD h1 h2 p _ ih
  rcases le_total j0 j with h | h
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    have h' := up d
    rwa [← hd, show j0 + (j - j0) = j by ring] at h'
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    have h' := down d
    rwa [← hd, show j0 - (j0 - j) = j by ring] at h'

/-! ## The two claims -/

theorem part1 (F : ℤ → ℤ) (hF : IsFibSeq F) (hp : EventuallyPos F) :
    ∃! n : ℕ, AppearsInRow F n ∧ fibChar F = a022344 n := by
  obtain ⟨n, hn⟩ := exists_row hF (bet_pos_of_evpos hF hp)
  exact ⟨n, ⟨hn, fibChar_of_appears hF hn⟩, fun m hm => row_unique hF hm.1 hn⟩

theorem part2 (F1 F2 : ℤ → ℤ) (h1 : IsFibSeq F1) (h2 : IsFibSeq F2) (n m : ℕ)
    (a1 : AppearsInRow F1 n) (a2 : AppearsInRow F2 m) :
    ∃! p : ℕ, a022344 p = a022344 n * a022344 m ∧
      (∃ j : ℤ, IsFibSeq (F3 F1 F2 j) ∧ EventuallyPos (F3 F1 F2 j) ∧
        AppearsInRow (F3 F1 F2 j) p ∧ fibChar (F3 F1 F2 j) = a022344 p) ∧
      (∀ j : ℤ, IsFibSeq (F3 F1 F2 j) ∧ fibChar (F3 F1 F2 j) = a022344 p ∧
        (AppearsInRow (F3 F1 F2 j) p ∨ AppearsInRow (fun i => -F3 F1 F2 j i) p)) := by
  have hc : ∀ j, fibChar (F3 F1 F2 j) = a022344 n * a022344 m := fun j => by
    rw [fibChar_F3 h1 h2, fibChar_of_appears h1 a1, fibChar_of_appears h2 a2]
  have hne : a022344 n * a022344 m ≠ 0 := Nat.mul_ne_zero (a_ne_zero n) (a_ne_zero m)
  have hfib : ∀ j, IsFibSeq (F3 F1 F2 j) := fun j => F3_isFib h1 F2 j
  have hj0 : ∃ j0, 0 < bet (F3 F1 F2 j0) 0 := by
    have hnz := bet_ne_zero (G := F3 F1 F2 0) (by rw [hc]; exact hne)
    rcases lt_or_gt_of_ne hnz with hlt | hgt
    · exact ⟨0 + 1, flip h1 h2 0 hlt⟩
    · exact ⟨0, hgt⟩
  obtain ⟨j0, hj0⟩ := hj0
  obtain ⟨p, hp⟩ := exists_row (hfib j0) hj0
  have hap : a022344 p = a022344 n * a022344 m := by
    rw [← hc j0, fibChar_of_appears (hfib j0) hp]
  have hall : ∀ j, Both F1 F2 p j := all_j h1 h2 hp
  refine ⟨p, ⟨hap, ⟨j0, hfib j0, evpos_of_appears hp, hp, by rw [hc, hap]⟩,
    fun j => ⟨hfib j, by rw [hc, hap], hall j⟩⟩, ?_⟩
  rintro q ⟨-, ⟨j, -, -, hq, -⟩, -⟩
  rcases hall j with h | h
  · exact row_unique (hfib j) hq h
  · exfalso
    obtain ⟨I1, hI1⟩ := evpos_of_appears hq
    obtain ⟨I2, hI2⟩ := evpos_of_appears h
    have x := hI1 (max I1 I2) (le_max_left _ _)
    have y : 0 < -F3 F1 F2 j (max I1 I2) := hI2 _ (le_max_right _ _)
    linarith

end A022344Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a022344.main :=
  ⟨A022344Proof.part1, fun F1 F2 h1 _ h2 _ n m a1 a2 => A022344Proof.part2 F1 F2 h1 h2 n m a1 a2⟩
