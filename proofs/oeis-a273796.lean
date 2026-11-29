import OMAStatements.S_oeis_a273796
import Mathlib

namespace OeisA273796

open OMA.S_oeis_a273796

/-- Number of ON cells among the four von Neumann neighbours of `(x, y)`. -/
def nc (P : ℤ → ℤ → Bool) (x y : ℤ) : ℕ :=
  (P (x + 1) y).toNat + (P (x - 1) y).toNat + (P x (y + 1)).toNat + (P x (y - 1)).toNat

/-- The Ulam–Warburton automaton (Wolfram rule 686): ON stays ON, OFF turns ON iff exactly one
neighbour is ON. -/
def U : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | t + 1 => fun x y => U t x y || nc (U t) x y == 1

/-- `(x, y)` is a hole of `U t`: OFF, with all four neighbours ON. -/
def hole (t : ℕ) (x y : ℤ) : Bool := !U t x y && nc (U t) x y == 4

lemma U_mono {t : ℕ} {x y : ℤ} (h : U t x y = true) : U (t + 1) x y = true := by
  simp [U, h]

/-! ### Part A: rule 942 is Ulam–Warburton plus filled holes -/

lemma cell_zero (x y : ℤ) : cell 942 0 x y = U 0 x y := rfl

lemma cell_step (t : ℕ) (H : ℤ → ℤ → Bool)
    (hH : ∀ x y, H x y = true → U t x y = false ∧ U t (x + 1) y = true ∧ U t (x - 1) y = true ∧
      U t x (y + 1) = true ∧ U t x (y - 1) = true)
    (hc : ∀ x y, cell 942 t x y = (U t x y || H x y)) (x y : ℤ) :
    cell 942 (t + 1) x y = (U (t + 1) x y || hole t x y) := by
  have n1 : H (x + 1) y = true → U t x y = true := fun h => by simpa using (hH _ _ h).2.2.1
  have n2 : H (x - 1) y = true → U t x y = true := fun h => by simpa using (hH _ _ h).2.1
  have n3 : H x (y + 1) = true → U t x y = true := fun h => by simpa using (hH _ _ h).2.2.2.2
  have n4 : H x (y - 1) = true → U t x y = true := fun h => by simpa using (hH _ _ h).2.2.2.1
  have hb : ∀ a b c d : Bool,
      Nat.testBit 942 (1 + 2 * (a.toNat + b.toNat + c.toNat + d.toNat)) = true := by decide
  have hb0 : ∀ a b c d : Bool, Nat.testBit 942 (0 + 2 * (a.toNat + b.toNat + c.toNat + d.toNat)) =
      ((a.toNat + b.toNat + c.toNat + d.toNat == 1) || (a.toNat + b.toNat + c.toNat + d.toNat == 4)) := by
    decide
  show Nat.testBit 942 ((cell 942 t x y).toNat + 2 * ((cell 942 t (x + 1) y).toNat +
    (cell 942 t (x - 1) y).toNat + (cell 942 t x (y + 1)).toNat + (cell 942 t x (y - 1)).toNat)) = _
  by_cases hon : (U t x y || H x y) = true
  · rw [hc x y, hon]
    rw [show true.toNat = 1 from rfl, hb]
    symm
    rcases Bool.or_eq_true _ _ |>.mp hon with h | h
    · simp [U_mono h]
    · obtain ⟨a, b, c, d, e⟩ := hH x y h
      simp [hole, nc, a, b, c, d, e, U]
  · have hU : U t x y = false := by simpa using (by simpa using hon : _ ∧ _).1
    have hHf : H x y = false := by simpa using (by simpa using hon : _ ∧ _).2
    have e1 : cell 942 t (x + 1) y = U t (x + 1) y := by
      rw [hc]; cases h : H (x + 1) y
      · simp
      · simp [n1 h] at hU
    have e2 : cell 942 t (x - 1) y = U t (x - 1) y := by
      rw [hc]; cases h : H (x - 1) y
      · simp
      · simp [n2 h] at hU
    have e3 : cell 942 t x (y + 1) = U t x (y + 1) := by
      rw [hc]; cases h : H x (y + 1)
      · simp
      · simp [n3 h] at hU
    have e4 : cell 942 t x (y - 1) = U t x (y - 1) := by
      rw [hc]; cases h : H x (y - 1)
      · simp
      · simp [n4 h] at hU
    rw [hc x y, hU, hHf, e1, e2, e3, e4]
    have := hb0 (U t (x + 1) y) (U t (x - 1) y) (U t x (y + 1)) (U t x (y - 1))
    simp only [show (false || false).toNat = 0 from rfl]
    rw [this]
    simp [U, hole, nc, hU]

lemma cell_inv (t : ℕ) : ∃ H : ℤ → ℤ → Bool,
    (∀ x y, H x y = true → U t x y = false ∧ U t (x + 1) y = true ∧ U t (x - 1) y = true ∧
      U t x (y + 1) = true ∧ U t x (y - 1) = true) ∧
    ∀ x y, cell 942 t x y = (U t x y || H x y) := by
  induction t with
  | zero => exact ⟨fun _ _ => false, by simp, fun x y => by simp [cell_zero]⟩
  | succ t ih =>
    obtain ⟨H, hH, hc⟩ := ih
    refine ⟨hole t, fun x y h => ?_, fun x y => cell_step t H hH hc x y⟩
    simp only [hole, nc, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨h0, h4⟩ := h
    have : ∀ a b c d : Bool, a.toNat + b.toNat + c.toNat + d.toNat = 4 →
        a = true ∧ b = true ∧ c = true ∧ d = true := by decide
    obtain ⟨a, b, c, d⟩ := this _ _ _ _ h4
    refine ⟨?_, U_mono a, U_mono b, U_mono c, U_mono d⟩
    simp [U, h0, nc, a, b, c, d]

lemma cell_succ_eq (t : ℕ) (x y : ℤ) :
    cell 942 (t + 1) x y = (U (t + 1) x y || hole t x y) := by
  obtain ⟨H, hH, hc⟩ := cell_inv t
  exact cell_step t H hH hc x y

/-! ### Part B: halving lemma for Ulam–Warburton -/

private lemma b_succ (t : ℕ) (x y : ℤ) : U (t + 1) x y = (U t x y || nc (U t) x y == 1) := rfl

private lemma b_symt (t : ℕ) : ∀ x y : ℤ, U t y x = U t x y := by
  induction t with
  | zero => intro x y; simp [U, and_comm]
  | succ t ih =>
    intro x y
    have h : nc (U t) y x = nc (U t) x y := by
      simp only [nc]; rw [ih x (y + 1), ih x (y - 1), ih (x + 1) y, ih (x - 1) y]; omega
    rw [b_succ, b_succ, ih x y, h]

private lemma b_mono {a b : ℕ} (hab : a ≤ b) {x y : ℤ} (h : U a x y = true) : U b x y = true := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact U_mono ih

private lemma b_tle (t : ℕ) (a b : ℤ) : (U t a b).toNat ≤ (U (t + 1) a b).toNat := by
  cases h : U t a b
  · simp
  · simp [U_mono h]

private lemma b_par : ∀ (t : ℕ) (x y : ℤ), U (t + 1) x y = true → U t x y = false →
    (x + y + t + 1) % 2 = 0 := by
  intro t
  induction t with
  | zero =>
    intro x y h1 h0
    have hn : nc (U 0) x y = 1 := by
      rw [b_succ, h0] at h1; simpa using h1
    by_contra hp
    have e : ∀ a b : ℤ, (a + b - x - y = 1 ∨ a + b - x - y = -1) → U 0 a b = false :=
      fun a b hab => by simp only [U, decide_eq_false_iff_not, not_and]; omega
    rw [nc, e (x + 1) y (by omega), e (x - 1) y (by omega), e x (y + 1) (by omega),
      e x (y - 1) (by omega)] at hn
    simp at hn
  | succ t ih =>
    intro x y h1 h0
    have hn1 : nc (U (t + 1)) x y = 1 := by
      rw [b_succ, h0] at h1; simpa using h1
    have h00 : U t x y = false := by
      cases h : U t x y
      · rfl
      · rw [U_mono h] at h0; exact h0
    have hle : nc (U t) x y ≤ nc (U (t + 1)) x y := by
      simp only [nc]
      have := b_tle t (x + 1) y; have := b_tle t (x - 1) y
      have := b_tle t x (y + 1); have := b_tle t x (y - 1)
      omega
    have hne : nc (U t) x y ≠ 1 := by
      intro h
      have : U (t + 1) x y = true := by rw [b_succ, h]; simp
      rw [this] at h0; exact Bool.noConfusion h0
    have hn0 : nc (U t) x y = 0 := by omega
    by_contra hp
    have g : ∀ a b : ℤ, U t a b = false → (a + b - x - y = 1 ∨ a + b - x - y = -1) →
        U (t + 1) a b = false := fun a b ha hab => by
      by_contra h; have := ih a b (by simpa using h) ha; push_cast at hp this; omega
    have z : ∀ c : Bool, c.toNat = 0 → c = false := by decide
    simp only [nc] at hn0 hn1
    rw [g (x + 1) y (z _ (by omega)) (by omega), g (x - 1) y (z _ (by omega)) (by omega),
      g x (y + 1) (z _ (by omega)) (by omega), g x (y - 1) (z _ (by omega)) (by omega)] at hn1
    simp at hn1

private lemma b_adj {m : ℕ} {x y a b : ℤ} (hab : a + b = x + y + 1) (h1 : U m x y = true)
    (h2 : U m a b = true) : ∃ k, m = k + 1 ∧ (U k x y = true ∨ U k a b = true) := by
  cases m with
  | zero => simp only [U, decide_eq_true_eq] at h1 h2; omega
  | succ k =>
    refine ⟨k, rfl, ?_⟩
    by_contra h
    simp only [not_or, Bool.not_eq_true] at h
    have := b_par k x y h1 h.1
    have := b_par k a b h2 h.2
    omega

private lemma b_half (s : ℕ) :
    (∀ x y : ℤ, U s (2 * x) (2 * y) = U (s / 2) x y) ∧
    (∀ x y : ℤ, U s (2 * x + 1) (2 * y) =
      (decide (1 ≤ s) && (U ((s - 1) / 2) x y || U ((s - 1) / 2) (x + 1) y))) ∧
    (∀ x y : ℤ, U s (2 * x + 1) (2 * y + 1) = false) := by
  induction s with
  | zero =>
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩ <;> simp [U] <;> omega
  | succ s ih =>
    obtain ⟨hee, hoe, hoo⟩ := ih
    have heo : ∀ x y : ℤ, U s (2 * x) (2 * y + 1) =
        (decide (1 ≤ s) && (U ((s - 1) / 2) x y || U ((s - 1) / 2) x (y + 1))) := fun x y => by
      rw [← b_symt s, hoe y x, b_symt _ x y, b_symt _ x (y + 1)]
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
    · rw [b_succ s]
      simp only [nc]
      rw [show 2 * x - 1 = 2 * (x - 1) + 1 by ring, show 2 * y - 1 = 2 * (y - 1) + 1 by ring,
        hee, hoe, hoe, heo, heo, show x - 1 + 1 = x by ring, show y - 1 + 1 = y by ring]
      rcases Nat.even_or_odd' s with ⟨j, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp
        · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          rw [show (2 * (i + 1) + 1) / 2 = i + 1 by omega, show 2 * (i + 1) / 2 = i + 1 by omega,
            show (2 * (i + 1) - 1) / 2 = i by omega,
            show decide (1 ≤ 2 * (i + 1)) = true from decide_eq_true (by omega)]
          simp only [Bool.true_and]
          rw [b_succ i x y]
          simp only [nc]
          have key : ∀ a0 a1 a2 a3 a4 : Bool,
              ((a0 || (a1.toNat + a2.toNat + a3.toNat + a4.toNat == 1)) ||
                ((a0 || a1).toNat + (a2 || a0).toNat + (a0 || a3).toNat + (a4 || a0).toNat == 1)) =
              (a0 || (a1.toNat + a2.toNat + a3.toNat + a4.toNat == 1)) := by decide
          exact key _ _ _ _ _
      · rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1) / 2 = j by omega,
          show (2 * j + 1 - 1) / 2 = j by omega, show decide (1 ≤ 2 * j + 1) = true from decide_eq_true (by omega)]
        simp only [Bool.true_and]
        rw [b_succ j x y]
        simp only [nc]
        have key : ∀ a0 a1 a2 a3 a4 : Bool,
            (a0 || ((a0 || a1).toNat + (a2 || a0).toNat + (a0 || a3).toNat + (a4 || a0).toNat == 1)) =
            (a0 || (a1.toNat + a2.toNat + a3.toNat + a4.toNat == 1)) := by decide
        exact key _ _ _ _ _
    · rw [show s + 1 - 1 = s by omega, show decide (1 ≤ s + 1) = true from decide_eq_true (by omega), Bool.true_and,
        b_succ s]
      simp only [nc]
      rw [show 2 * x + 1 + 1 = 2 * (x + 1) by ring, show 2 * x + 1 - 1 = 2 * x by ring,
        show 2 * y - 1 = 2 * (y - 1) + 1 by ring, hoe, hee, hee, hoo, hoo]
      have hC : U ((s - 1) / 2) x y = true → U (s / 2) x y = true := b_mono (by omega)
      have hD : U ((s - 1) / 2) (x + 1) y = true → U (s / 2) (x + 1) y = true := b_mono (by omega)
      have hAB : U (s / 2) x y = true → U (s / 2) (x + 1) y = true →
          decide (1 ≤ s) = true ∧ (U ((s - 1) / 2) x y = true ∨ U ((s - 1) / 2) (x + 1) y = true) := by
        intro hA hB
        obtain ⟨k, hk, hk'⟩ := b_adj (by ring) hA hB
        refine ⟨decide_eq_true (by omega), ?_⟩
        rcases hk' with h | h
        · exact Or.inl (b_mono (by omega) h)
        · exact Or.inr (b_mono (by omega) h)
      have key : ∀ A B C D F : Bool, (C = true → A = true) → (D = true → B = true) →
          (A = true → B = true → F = true ∧ (C = true ∨ D = true)) →
          ((F && (C || D)) || (B.toNat + A.toNat + false.toNat + false.toNat == 1)) = (A || B) := by
        decide
      exact key _ _ _ _ _ hC hD hAB
    · rw [b_succ s]
      simp only [nc]
      rw [show 2 * x + 1 + 1 = 2 * (x + 1) by ring, show 2 * x + 1 - 1 = 2 * x by ring,
        show 2 * y + 1 + 1 = 2 * (y + 1) by ring, show 2 * y + 1 - 1 = 2 * y by ring,
        hoo, heo, heo, hoe, hoe]
      have key : ∀ F a b c e : Bool, (false || ((F && (b || e)).toNat + (F && (a || c)).toNat +
          (F && (c || e)).toNat + (F && (a || b)).toNat == 1)) = false := by decide
      exact key _ _ _ _ _

lemma U_half_ee (s : ℕ) (x y : ℤ) : U s (2 * x) (2 * y) = U (s / 2) x y := (b_half s).1 x y

lemma U_half_oe (s : ℕ) (x y : ℤ) :
    U s (2 * x + 1) (2 * y) = (decide (1 ≤ s) && (U ((s - 1) / 2) x y || U ((s - 1) / 2) (x + 1) y)) :=
  (b_half s).2.1 x y

lemma U_half_eo (s : ℕ) (x y : ℤ) :
    U s (2 * x) (2 * y + 1) = (decide (1 ≤ s) && (U ((s - 1) / 2) x y || U ((s - 1) / 2) x (y + 1))) := by
  rw [← b_symt s, (b_half s).2.1 y x, b_symt _ x y, b_symt _ x (y + 1)]

lemma U_half_oo (s : ℕ) (x y : ℤ) : U s (2 * x + 1) (2 * y + 1) = false := (b_half s).2.2 x y

/-! ### Part E: algebra from the closed form -/

lemma a_zero : a 0 = 1 := by
  decide +kernel

lemma a_one : a 1 = 5 := by
  decide +kernel

open PowerSeries in
lemma main_of_closed
    (h : ∀ n : ℕ, 2 ≤ n → (a n : ℚ) = 2 * (4 : ℚ) ^ n - 16 * (3 : ℚ) ^ (n - 2) + (2 : ℚ) ^ n + 1) :
    (∀ n : ℕ, 2 ≤ n → (a n : ℚ) = 2 * (4 : ℚ) ^ n - 16 * (3 : ℚ) ^ (n - 2) + (2 : ℚ) ^ n + 1) ∧
    (∀ n : ℕ, 6 ≤ n → (a n : ℚ) = 10 * a (n - 1) - 35 * a (n - 2) + 50 * a (n - 3) - 24 * a (n - 4)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) : PowerSeries ℚ) = 1 - 5 * X + 6 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 - 16 * X ^ 5) := by
  have h6 : ∀ n : ℕ, 6 ≤ n → (a n : ℚ) = 10 * a (n - 1) - 35 * a (n - 2) + 50 * a (n - 3) - 24 * a (n - 4) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have e1 := h (m + 6) (by omega)
    have e2 := h (m + 5) (by omega)
    have e3 := h (m + 4) (by omega)
    have e4 := h (m + 3) (by omega)
    have e5 := h (m + 2) (by omega)
    have i1 : m + 6 - 1 = m + 5 := by omega
    have i2 : m + 6 - 2 = m + 4 := by omega
    have i3 : m + 6 - 3 = m + 3 := by omega
    have i4 : m + 6 - 4 = m + 2 := by omega
    rw [i1, i2, i3, i4, e1, e2, e3, e4, e5]
    have j1 : m + 6 - 2 = m + 4 := by omega
    have j2 : m + 5 - 2 = m + 3 := by omega
    have j3 : m + 4 - 2 = m + 2 := by omega
    have j4 : m + 3 - 2 = m + 1 := by omega
    have j5 : m + 2 - 2 = m := by omega
    rw [j1, j2, j3, j4, j5]
    ring
  have a2 : (a 2 : ℚ) = 21 := by rw [h 2 le_rfl]; norm_num
  have a3 : (a 3 : ℚ) = 89 := by rw [h 3 (by norm_num)]; norm_num
  have a4 : (a 4 : ℚ) = 385 := by rw [h 4 (by norm_num)]; norm_num
  have a5 : (a 5 : ℚ) = 1649 := by rw [h 5 (by norm_num)]; norm_num
  have a0' : (a 0 : ℚ) = 1 := by rw [a_zero]; norm_num
  have a1' : (a 1 : ℚ) = 5 := by rw [a_one]; norm_num
  refine ⟨h, h6, ?_⟩
  have e : ((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) : PowerSeries ℚ)
      = 1 - C (10 : ℚ) * X + C (35 : ℚ) * X ^ 2 - C (50 : ℚ) * X ^ 3 + C (24 : ℚ) * X ^ 4 := by
    simp only [map_ofNat]; ring
  have e2 : (1 - 5 * X + 6 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 - 16 * X ^ 5 : PowerSeries ℚ)
      = 1 - C (5 : ℚ) * X ^ 1 + C (6 : ℚ) * X ^ 2 + C (4 : ℚ) * X ^ 3 + C (4 : ℚ) * X ^ 4
        - C (16 : ℚ) * X ^ 5 := by
    simp only [map_ofNat]; ring
  have e3 : PowerSeries.mk (fun n => (a n : ℚ)) * (1 - C (10 : ℚ) * X + C (35 : ℚ) * X ^ 2 - C (50 : ℚ) * X ^ 3 + C (24 : ℚ) * X ^ 4)
      = PowerSeries.mk (fun n => (a n : ℚ)) - C (10 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 1)
        + C (35 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2)
        - C (50 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 3)
        + C (24 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 4) := by ring
  rw [e, e2, e3]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_one,
    coeff_C]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · interval_cases n <;> simp [a0', a1', a2, a3, a4, a5] <;> norm_num
  · have := h6 n hn
    have k1 : n - 1 ≠ 0 := by omega
    have k2 : ¬ n = 0 := by omega
    simp only [k2, if_false, show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show 5 ≤ n by omega, show ¬ n - 1 = 0 by omega,
      show ¬ n - 2 = 0 by omega, show ¬ n - 3 = 0 by omega, show ¬ n - 4 = 0 by omega,
      show ¬ n - 5 = 0 by omega, if_true, show ¬ n = 1 by omega, show ¬ n = 2 by omega,
      show ¬ n = 3 by omega, show ¬ n = 4 by omega, show ¬ n = 5 by omega]
    linarith

/-! ### Part D: counting -/

/-- The square `[-R, R]²`. -/
noncomputable def box (R : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R

/-- Number of ON cells of `U t`. -/
noncomputable def nU (t : ℕ) : ℕ := ((box t).filter (fun p => U t p.1 p.2)).card

/-- Number of holes of `U t`. -/
noncomputable def nH (t : ℕ) : ℕ := ((box (t + 1)).filter (fun p => hole t p.1 p.2)).card

/-- Number of adjacent (horizontal or vertical) pairs of ON cells of `U t`. -/
noncomputable def nE (t : ℕ) : ℕ :=
  ((box t).filter (fun p => U t p.1 p.2 && U t (p.1 + 1) p.2)).card +
  ((box t).filter (fun p => U t p.1 p.2 && U t p.1 (p.2 + 1))).card

/-- Number of unit squares `{x, x+1} × {y, y+1}` one of whose diagonals lies in `U t`. -/
noncomputable def nD (t : ℕ) : ℕ :=
  ((box (t + 1)).filter (fun p => (U t (p.1 + 1) p.2 && U t p.1 (p.2 + 1)) ||
    (U t p.1 p.2 && U t (p.1 + 1) (p.2 + 1)))).card

/-- `∑` over OFF cells of (number of ON horizontal neighbours) × (number of ON vertical neighbours). -/
noncomputable def nK (t : ℕ) : ℕ :=
  ∑ p ∈ box (t + 1), if U t p.1 p.2 then 0 else
    ((U t (p.1 + 1) p.2).toNat + (U t (p.1 - 1) p.2).toNat) *
    ((U t p.1 (p.2 + 1)).toNat + (U t p.1 (p.2 - 1)).toNat)

/-- Light cone. -/
lemma U_cone {t : ℕ} {x y : ℤ} (h : U t x y = true) : |x| + |y| ≤ t := by
  induction t generalizing x y with
  | zero =>
    simp only [U, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ t ih =>
    simp only [U, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · have := ih h
      omega
    · have key : ∀ a b c d : Bool, a.toNat + b.toNat + c.toNat + d.toNat = 1 →
          a = true ∨ b = true ∨ c = true ∨ d = true := by decide
      rcases key _ _ _ _ h with h | h | h | h
      · have := ih h
        have h1 := abs_cases (x + 1); have h2 := abs_cases x; have h3 := abs_cases y
        have h4 := abs_cases (y + 0); omega
      · have := ih h
        have h1 := abs_cases (x - 1); have h2 := abs_cases x; have h3 := abs_cases y; omega
      · have := ih h
        have h1 := abs_cases (y + 1); have h2 := abs_cases x; have h3 := abs_cases y; omega
      · have := ih h
        have h1 := abs_cases (y - 1); have h2 := abs_cases x; have h3 := abs_cases y; omega

private lemma d1_sum_Icc (T : ℕ) (f : ℤ → ℕ) :
    ∑ x ∈ Finset.Icc (-(T : ℤ)) T, f x = ∑ i ∈ Finset.range (2 * T + 1), f ((i : ℤ) - T) := by
  symm
  refine Finset.sum_nbij' (fun i => (i : ℤ) - T) (fun x => (x + T).toNat) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
  · intro x hx; simp only [Finset.mem_Icc] at hx; simp only [Finset.mem_range]; omega
  · intro i hi; simp only [Finset.mem_range] at hi; simp <;> omega
  · intro x hx; simp only [Finset.mem_Icc] at hx; simp <;> omega
  · intro i hi; rfl

private lemma d1_onCount (code T : ℕ) :
    onCount code T = ((box T).filter (fun p => cell code T p.1 p.2)).card := by
  rw [Finset.card_filter, box, Finset.sum_product, onCount, d1_sum_Icc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [d1_sum_Icc T (fun y => if cell code T (↑i - ↑T) y = true then 1 else 0)]

private lemma d1_hole_box (t : ℕ) (x y : ℤ) (h : hole t x y = true) : (x, y) ∈ box (t + 1) := by
  simp only [hole, nc, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨h0, h4⟩ := h
  have : ∀ a b c d : Bool, a.toNat + b.toNat + c.toNat + d.toNat = 4 →
      a = true ∧ b = true ∧ c = true ∧ d = true := by decide
  obtain ⟨a, b, c, d⟩ := this _ _ _ _ h4
  have h1 := U_cone a; have h2 := U_cone b; have h3 := U_cone c; have h4 := U_cone d
  have := abs_cases (x + 1); have := abs_cases (x - 1); have := abs_cases (y + 1)
  have := abs_cases (y - 1); have := abs_cases x; have := abs_cases y
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  push_cast
  omega

/-- D1: the 942 count is the Ulam–Warburton count plus the hole count. -/
lemma onCount_eq (t : ℕ) : onCount 942 (t + 1) = nU (t + 1) + nH t := by
  rw [d1_onCount, nU, nH]
  have e : (box (t + 1)).filter (fun p => cell 942 (t + 1) p.1 p.2 = true) =
      (box (t + 1)).filter (fun p => U (t + 1) p.1 p.2 = true) ∪
      (box (t + 1)).filter (fun p => hole t p.1 p.2 = true) := by
    rw [← Finset.filter_or]
    refine Finset.filter_congr fun p _ => ?_
    rw [cell_succ_eq]; simp
  rw [e, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  intro p _ h1 h2
  simp only [hole, nc, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
  obtain ⟨h0, h4⟩ := h2
  have : ∀ a b c d : Bool, a.toNat + b.toNat + c.toNat + d.toNat = 4 →
      a = true ∧ b = true ∧ c = true ∧ d = true := by decide
  obtain ⟨a, b, c, d⟩ := this _ _ _ _ h4
  have : U (t + 1) p.1 p.2 = false := by simp [U, h0, nc, a, b, c, d]
  simp [this] at h1

private lemma d2_mem {t R : ℕ} {x y : ℤ} (h : U t x y = true) (hR : t ≤ R) : (x, y) ∈ box R := by
  have h1 := U_cone h
  have hx : |x| ≤ (R : ℤ) := by have := abs_nonneg y; omega
  have hy : |y| ≤ (R : ℤ) := by have := abs_nonneg x; omega
  rw [abs_le] at hx hy
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  exact ⟨hx, hy⟩

private lemma d2_sum_box (f : ℤ × ℤ → ℕ) {r R : ℕ} (hr : r ≤ R) (hf : ∀ p, f p ≠ 0 → p ∈ box r) :
    ∑ p ∈ box r, f p = ∑ p ∈ box R, f p := by
  apply Finset.sum_subset
  · intro p hp
    simp only [box, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    omega
  · intro p _ hp
    by_contra h
    exact hp (hf p h)

private lemma d2_shift (f : ℤ × ℤ → ℕ) (a b : ℤ) (hab : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1))
    {r R : ℕ} (hr : r + 1 ≤ R) (hf : ∀ p, f p ≠ 0 → p ∈ box r) :
    ∑ p ∈ box R, f (p + (a, b)) = ∑ p ∈ box R, f p := by
  have s1 : Function.support f ⊆ (box R : Set (ℤ × ℤ)) := by
    intro p hp
    have := hf p hp
    simp only [Finset.mem_coe, box, Finset.mem_product, Finset.mem_Icc] at this ⊢
    omega
  have s2 : Function.support (fun p => f (p + (a, b))) ⊆ (box R : Set (ℤ × ℤ)) := by
    intro p hp
    have := hf _ hp
    simp only [Finset.mem_coe, box, Finset.mem_product, Finset.mem_Icc, Prod.fst_add,
      Prod.snd_add] at this ⊢
    omega
  rw [← finsum_eq_sum_of_support_subset _ s1, ← finsum_eq_sum_of_support_subset _ s2]
  exact finsum_comp_equiv (Equiv.addRight (a, b))

private lemma d2_tn {b : Bool} (h : b.toNat ≠ 0) : b = true := by cases b <;> simp_all

private lemma d2_ite (b : Bool) : (if b = true then 1 else 0) = b.toNat := by cases b <;> rfl

private lemma d2_nU (t R : ℕ) (hR : t ≤ R) : nU t = ∑ p ∈ box R, (U t p.1 p.2).toNat := by
  rw [nU, Finset.card_filter]
  simp only [d2_ite]
  exact d2_sum_box _ hR fun p hp => d2_mem (d2_tn hp) le_rfl

private lemma d2_nE (t R : ℕ) (hR : t ≤ R) :
    nE t = ∑ p ∈ box R, (U t p.1 p.2 && U t (p.1 + 1) p.2).toNat +
      ∑ p ∈ box R, (U t p.1 p.2 && U t p.1 (p.2 + 1)).toNat := by
  rw [nE, Finset.card_filter, Finset.card_filter]
  simp only [d2_ite]
  congr 1 <;> apply d2_sum_box _ hR <;> intro p hp <;>
    exact d2_mem ((Bool.and_eq_true _ _).mp (d2_tn hp)).1 le_rfl

private lemma d2_nc_pos {P : ℤ → ℤ → Bool} {x y : ℤ} (h : nc P x y = 1) :
    P (x + 1) y = true ∨ P (x - 1) y = true ∨ P x (y + 1) = true ∨ P x (y - 1) = true := by
  revert h; unfold nc
  cases P (x + 1) y <;> cases P (x - 1) y <;> cases P x (y + 1) <;> cases P x (y - 1) <;> simp

private lemma d2_nc_zero {Q : ℤ → ℤ → Bool} {x y : ℤ} (h : nc Q x y = 0) :
    Q (x + 1) y = false ∧ Q (x - 1) y = false ∧ Q x (y + 1) = false ∧ Q x (y - 1) = false := by
  revert h; unfold nc
  cases Q (x + 1) y <;> cases Q (x - 1) y <;> cases Q x (y + 1) <;> cases Q x (y - 1) <;> simp

private lemma d2_born {t : ℕ} {x y : ℤ} (h1 : U (t + 1) x y = true) (h0 : U t x y = false) :
    nc (U t) x y = 1 := by
  simpa [U, h0] using h1

private lemma d2_old {t : ℕ} {x y : ℤ} (h1 : U (t + 1 + 1) x y = true)
    (h0 : U (t + 1) x y = false) : nc (U t) x y = 0 := by
  have hn := d2_born h1 h0
  have ht : U t x y = false := by
    cases h : U t x y
    · rfl
    · simp [U_mono h] at h0
  have hne : nc (U t) x y ≠ 1 := by
    intro h; simp [U, ht, h] at h0
  have m : ∀ a b, (U t a b).toNat ≤ (U (t + 1) a b).toNat := fun a b => by
    cases h : U t a b
    · simp
    · simp [U_mono h]
  have := m (x + 1) y; have := m (x - 1) y; have := m x (y + 1); have := m x (y - 1)
  unfold nc at hn hne ⊢
  omega

private lemma d2_par (t : ℕ) :
    ∀ x y : ℤ, U (t + 1) x y = true → U t x y = false → (x + y + t + 1) % 2 = 0 := by
  induction t with
  | zero =>
    intro x y h1 h0
    have := d2_nc_pos (d2_born h1 h0)
    simp [U] at this
    push_cast
    omega
  | succ t ih =>
    intro x y h1 h0
    have hz := d2_nc_zero (d2_old h1 h0)
    rcases d2_nc_pos (d2_born h1 h0) with h | h | h | h
    · have := ih _ _ h hz.1; push_cast; omega
    · have := ih _ _ h hz.2.1; push_cast; omega
    · have := ih _ _ h hz.2.2.1; push_cast; omega
    · have := ih _ _ h hz.2.2.2; push_cast; omega

private lemma d2_bool_u (a a' : Bool) (h : a = true → a' = true) :
    a'.toNat = a.toNat + (a' && !a).toNat := by
  revert h; cases a <;> cases a' <;> decide

private lemma d2_bool_e (a a' c c' : Bool) (ha : a = true → a' = true) (hc : c = true → c' = true)
    (hn : (a' && !a) = true → (c' && !c) = true → False) :
    (a' && c').toNat = (a && c).toNat + ((a' && !a) && c).toNat + (a && (c' && !c)).toNat := by
  revert ha hc hn; cases a <;> cases a' <;> cases c <;> cases c' <;> decide

private lemma d2_bool_n (b p q r s : Bool) :
    (b && p).toNat + (b && q).toNat + (b && r).toNat + (b && s).toNat =
      b.toNat * (p.toNat + q.toNat + r.toNat + s.toNat) := by
  cases b <;> simp

private lemma d2_newb (t : ℕ) (x y : ℤ) :
    ((U (t + 1) x y && !U t x y) && U t (x + 1) y).toNat +
      ((U (t + 1) x y && !U t x y) && U t (x - 1) y).toNat +
      ((U (t + 1) x y && !U t x y) && U t x (y + 1)).toNat +
      ((U (t + 1) x y && !U t x y) && U t x (y - 1)).toNat = (U (t + 1) x y && !U t x y).toNat := by
  rw [d2_bool_n]
  cases h : (U (t + 1) x y && !U t x y)
  · simp
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have := d2_born h.1 h.2
    unfold nc at this
    show 1 * _ = 1
    rw [one_mul]; exact this

private lemma d2_step (t : ℕ) :
    nU (t + 1) = nU t + ∑ p ∈ box (t + 2), (U (t + 1) p.1 p.2 && !U t p.1 p.2).toNat ∧
    nE (t + 1) = nE t + ∑ p ∈ box (t + 2), (U (t + 1) p.1 p.2 && !U t p.1 p.2).toNat := by
  have mono : ∀ x y, U t x y = true → U (t + 1) x y = true := fun x y h => U_mono h
  have nadj1 : ∀ x y, (U (t + 1) x y && !U t x y) = true →
      (U (t + 1) (x + 1) y && !U t (x + 1) y) = true → False := by
    intro x y h1 h2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
    have := d2_par t x y h1.1 h1.2
    have := d2_par t (x + 1) y h2.1 h2.2
    omega
  have nadj2 : ∀ x y, (U (t + 1) x y && !U t x y) = true →
      (U (t + 1) x (y + 1) && !U t x (y + 1)) = true → False := by
    intro x y h1 h2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
    have := d2_par t x y h1.1 h1.2
    have := d2_par t x (y + 1) h2.1 h2.2
    omega
  have supp : ∀ (g : ℤ × ℤ → Bool) (p : ℤ × ℤ),
      (U (t + 1) p.1 p.2 && !U t p.1 p.2 && g p).toNat ≠ 0 → p ∈ box (t + 1) := by
    intro g p hp
    have h := d2_tn hp
    simp only [Bool.and_eq_true] at h
    exact d2_mem h.1.1 le_rfl
  have sh1 : ∑ p ∈ box (t + 2), (U t p.1 p.2 && (U (t + 1) (p.1 + 1) p.2 && !U t (p.1 + 1) p.2)).toNat =
      ∑ p ∈ box (t + 2), ((U (t + 1) p.1 p.2 && !U t p.1 p.2) && U t (p.1 - 1) p.2).toNat := by
    refine Eq.trans ?_ (d2_shift (fun q => ((U (t + 1) q.1 q.2 && !U t q.1 q.2) &&
      U t (q.1 - 1) q.2).toNat) 1 0 (Or.inl ⟨rfl, rfl⟩) (r := t + 1) (by omega)
      fun p hp => supp (fun q => U t (q.1 - 1) q.2) p hp)
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right, add_zero]
    rw [Bool.and_comm]
  have sh2 : ∑ p ∈ box (t + 2), (U t p.1 p.2 && (U (t + 1) p.1 (p.2 + 1) && !U t p.1 (p.2 + 1))).toNat =
      ∑ p ∈ box (t + 2), ((U (t + 1) p.1 p.2 && !U t p.1 p.2) && U t p.1 (p.2 - 1)).toNat := by
    refine Eq.trans ?_ (d2_shift (fun q => ((U (t + 1) q.1 q.2 && !U t q.1 q.2) &&
      U t q.1 (q.2 - 1)).toNat) 0 1 (Or.inr ⟨rfl, rfl⟩) (r := t + 1) (by omega)
      fun p hp => supp (fun q => U t q.1 (q.2 - 1)) p hp)
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right, add_zero]
    rw [Bool.and_comm]
  constructor
  · rw [d2_nU t (t + 2) (by omega), d2_nU (t + 1) (t + 2) (by omega), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => d2_bool_u _ _ (mono p.1 p.2)
  · have hE1 : ∑ p ∈ box (t + 2), (U (t + 1) p.1 p.2 && U (t + 1) (p.1 + 1) p.2).toNat =
        ∑ p ∈ box (t + 2), ((U t p.1 p.2 && U t (p.1 + 1) p.2).toNat +
          ((U (t + 1) p.1 p.2 && !U t p.1 p.2) && U t (p.1 + 1) p.2).toNat +
          (U t p.1 p.2 && (U (t + 1) (p.1 + 1) p.2 && !U t (p.1 + 1) p.2)).toNat) :=
      Finset.sum_congr rfl fun p _ => d2_bool_e _ _ _ _ (mono _ _) (mono _ _) (nadj1 _ _)
    have hE2 : ∑ p ∈ box (t + 2), (U (t + 1) p.1 p.2 && U (t + 1) p.1 (p.2 + 1)).toNat =
        ∑ p ∈ box (t + 2), ((U t p.1 p.2 && U t p.1 (p.2 + 1)).toNat +
          ((U (t + 1) p.1 p.2 && !U t p.1 p.2) && U t p.1 (p.2 + 1)).toNat +
          (U t p.1 p.2 && (U (t + 1) p.1 (p.2 + 1) && !U t p.1 (p.2 + 1))).toNat) :=
      Finset.sum_congr rfl fun p _ => d2_bool_e _ _ _ _ (mono _ _) (mono _ _) (nadj2 _ _)
    have hN := Finset.sum_congr rfl fun p (_ : p ∈ box (t + 2)) => d2_newb t p.1 p.2
    simp only [Finset.sum_add_distrib] at hE1 hE2 hN
    rw [d2_nE t (t + 2) (by omega), d2_nE (t + 1) (t + 2) (by omega), hE1, hE2, sh1, sh2]
    omega

/-- D2: the ON cells of Ulam–Warburton form a tree. -/
lemma nE_succ (t : ℕ) : nE t + 1 = nU t := by
  induction t with
  | zero => simp [nE, nU, box, U, Finset.filter_singleton]
  | succ t ih =>
    obtain ⟨h1, h2⟩ := d2_step t
    omega

private lemma d3_mem_box (R : ℕ) (p : ℤ × ℤ) :
    p ∈ box R ↔ -(R : ℤ) ≤ p.1 ∧ p.1 ≤ R ∧ -(R : ℤ) ≤ p.2 ∧ p.2 ≤ R := by
  simp [box, Finset.mem_product, Finset.mem_Icc, and_assoc]

private lemma d3_cone {t : ℕ} {x y : ℤ} (h : U t x y = true) :
    -(t : ℤ) ≤ x ∧ x ≤ t ∧ -(t : ℤ) ≤ y ∧ y ≤ t := by
  have := U_cone h
  have := abs_nonneg x; have := abs_nonneg y
  have := le_abs_self x; have := neg_abs_le x; have := le_abs_self y; have := neg_abs_le y
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma d3_U_box {t R : ℕ} (h : t ≤ R) (p : ℤ × ℤ) (hU : U t p.1 p.2 = true) :
    p ∈ box R := by
  have := d3_cone hU
  have : (t : ℤ) ≤ R := by exact_mod_cast h
  rw [d3_mem_box]; omega

/-- Transfer a filter count along a bijection between the supports. -/
private lemma d3_congr (P Q : ℤ × ℤ → Bool) (S T : Finset (ℤ × ℤ)) (f g : ℤ × ℤ → ℤ × ℤ)
    (hgf : ∀ p, g (f p) = p) (hfg : ∀ q, f (g q) = q) (hPQ : ∀ p, Q (f p) = P p)
    (hS : ∀ p, P p = true → p ∈ S) (hT : ∀ q, Q q = true → q ∈ T) :
    (S.filter (fun p => P p)).card = (T.filter (fun q => Q q)).card := by
  apply Finset.card_nbij' f g
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp ⊢
    have : Q (f p) = true := by rw [hPQ]; exact hp.2
    exact ⟨hT _ this, this⟩
  · intro q hq
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hq ⊢
    have : P (g q) = true := by rw [← hPQ, hfg]; exact hq.2
    exact ⟨hS _ this, this⟩
  · intro p _; exact hgf p
  · intro q _; exact hfg q

private lemma d3_enl (P : ℤ × ℤ → Bool) (S T : Finset (ℤ × ℤ))
    (hS : ∀ p, P p = true → p ∈ S) (hT : ∀ p, P p = true → p ∈ T) :
    (S.filter (fun p => P p)).card = (T.filter (fun p => P p)).card :=
  d3_congr P P S T id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hS hT

/-- Split a count over `box (2N)` by the parity of the coordinates. -/
private lemma d3_split (P : ℤ × ℤ → Bool) (N : ℕ) (hP : ∀ p, P p = true → p ∈ box (2 * N)) :
    ((box (2 * N)).filter (fun p => P p)).card =
      ((box N).filter (fun q => P (2 * q.1 + 0, 2 * q.2 + 0))).card +
      ((box N).filter (fun q => P (2 * q.1 + 1, 2 * q.2 + 0))).card +
      ((box N).filter (fun q => P (2 * q.1 + 0, 2 * q.2 + 1))).card +
      ((box N).filter (fun q => P (2 * q.1 + 1, 2 * q.2 + 1))).card := by
  obtain ⟨A, hAd⟩ : ∃ A : ℤ → ℤ → Finset (ℤ × ℤ), ∀ i j, A i j =
      ((box N).filter (fun q => P (2 * q.1 + i, 2 * q.2 + j))).image
        (fun q => (2 * q.1 + i, 2 * q.2 + j)) := ⟨_, fun _ _ => rfl⟩
  have hc : ∀ i j, ((box N).filter (fun q => P (2 * q.1 + i, 2 * q.2 + j))).card = (A i j).card := by
    intro i j
    rw [hAd, Finset.card_image_of_injective]
    intro a b h
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  have hA : ∀ i j : ℤ, 0 ≤ i → i < 2 → 0 ≤ j → j < 2 → ∀ p,
      p ∈ A i j ↔ P p = true ∧ p.1 % 2 = i ∧ p.2 % 2 = j := by
    intro i j hi0 hi1 hj0 hj1 p
    rw [hAd]
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨q, ⟨_, hq⟩, rfl⟩
      exact ⟨hq, by omega, by omega⟩
    · rintro ⟨hp, h1, h2⟩
      have e : (2 * (p.1 / 2) + i, 2 * (p.2 / 2) + j) = p := by
        ext
        · show 2 * (p.1 / 2) + i = p.1
          omega
        · show 2 * (p.2 / 2) + j = p.2
          omega
      refine ⟨(p.1 / 2, p.2 / 2), ⟨?_, ?_⟩, e⟩
      · have := (d3_mem_box _ _).1 (hP p hp)
        rw [d3_mem_box]
        push_cast at this ⊢
        omega
      · simp only
        rw [e]; exact hp
  have h00 := hA 0 0 le_rfl (by norm_num) le_rfl (by norm_num)
  have h10 := hA 1 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
  have h01 := hA 0 1 le_rfl (by norm_num) (by norm_num) (by norm_num)
  have h11 := hA 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hE : (box (2 * N)).filter (fun p => P p) = ((A 0 0 ∪ A 1 0) ∪ A 0 1) ∪ A 1 1 := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, h00, h10, h01, h11]
    constructor
    · rintro ⟨_, hp⟩
      rcases Int.emod_two_eq_zero_or_one p.1 with e1 | e1 <;>
        rcases Int.emod_two_eq_zero_or_one p.2 with e2 | e2 <;> simp [hp, e1, e2]
    · rintro (((h | h) | h) | h) <;> exact ⟨hP p h.1, h.1⟩
  rw [hE, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, hc, hc, hc, hc]
  all_goals
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_union, h00, h10, h01, h11] at h1 h2
    omega

/-- Or-of-shift count: card (A or shifted A) + card (A and shifted A) = 2 card A. -/
private lemma d3_or (t : ℕ) (d1 d2 : ℤ) (hd1 : -1 ≤ d1 ∧ d1 ≤ 1) (hd2 : -1 ≤ d2 ∧ d2 ≤ 1) :
    ((box (t + 1)).filter (fun q => U t q.1 q.2 || U t (q.1 + d1) (q.2 + d2))).card +
    ((box t).filter (fun q => U t q.1 q.2 && U t (q.1 + d1) (q.2 + d2))).card = 2 * nU t := by
  have hU : (box (t + 1)).filter (fun q => U t q.1 q.2 || U t (q.1 + d1) (q.2 + d2)) =
      (box (t + 1)).filter (fun q => U t q.1 q.2) ∪
        (box (t + 1)).filter (fun q => U t (q.1 + d1) (q.2 + d2)) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_union, Bool.or_eq_true]; tauto
  have hI : (box (t + 1)).filter (fun q => U t q.1 q.2 && U t (q.1 + d1) (q.2 + d2)) =
      (box (t + 1)).filter (fun q => U t q.1 q.2) ∩
        (box (t + 1)).filter (fun q => U t (q.1 + d1) (q.2 + d2)) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_inter, Bool.and_eq_true]; tauto
  have e1 : ((box (t + 1)).filter (fun q => U t q.1 q.2)).card = nU t :=
    d3_enl (fun q => U t q.1 q.2) _ _ (d3_U_box (by omega)) (d3_U_box le_rfl)
  have e2 : ((box (t + 1)).filter (fun q => U t (q.1 + d1) (q.2 + d2))).card = nU t := by
    refine d3_congr (fun q => U t (q.1 + d1) (q.2 + d2)) (fun q => U t q.1 q.2) _ _
      (fun q => (q.1 + d1, q.2 + d2)) (fun q => (q.1 - d1, q.2 - d2)) ?_ ?_ (fun _ => rfl) ?_
      (d3_U_box le_rfl)
    · intro p; ext <;> simp
    · intro p; ext <;> simp
    · intro p hp
      have := d3_cone hp
      rw [d3_mem_box]; push_cast; omega
  have e3 : ((box t).filter (fun q => U t q.1 q.2 && U t (q.1 + d1) (q.2 + d2))).card =
      ((box (t + 1)).filter (fun q => U t q.1 q.2 && U t (q.1 + d1) (q.2 + d2))).card := by
    refine d3_enl (fun q => U t q.1 q.2 && U t (q.1 + d1) (q.2 + d2)) _ _ ?_ ?_ <;>
    · intro p hp
      simp only [Bool.and_eq_true] at hp
      exact d3_U_box (by omega) p hp.1
  rw [e3, hU, hI, Finset.card_union_add_card_inter, e1, e2]; ring

private lemma d3_main (s t : ℕ) (h1 : (s - 1) / 2 = t) (h2 : 1 ≤ s) :
    nU s = ((box (t + 1)).filter (fun q => U (s / 2) q.1 q.2)).card + 3 * nU t + 1 := by
  have hs : s ≤ 2 * (t + 1) := by omega
  have e0 : nU s = ((box (2 * (t + 1))).filter (fun p => U s p.1 p.2)).card :=
    d3_enl (fun p => U s p.1 p.2) _ _ (d3_U_box le_rfl) (d3_U_box hs)
  rw [e0, d3_split (fun p => U s p.1 p.2) (t + 1) (d3_U_box hs)]
  simp only [add_zero, U_half_ee, U_half_oe, U_half_eo, U_half_oo, h1, h2, decide_true,
    Bool.true_and, Bool.false_eq_true, Finset.filter_false, Finset.card_empty]
  have a1 := d3_or t 1 0 (by norm_num) (by norm_num)
  have a2 := d3_or t 0 1 (by norm_num) (by norm_num)
  have a3 := nE_succ t
  simp only [add_zero] at a1 a2
  unfold nE at a3
  omega

/-- D3: counting under halving. -/
lemma nU_odd (t : ℕ) : nU (2 * t + 1) = 4 * nU t + 1 := by
  rw [d3_main (2 * t + 1) t (by omega) (by omega), show (2 * t + 1) / 2 = t by omega,
    d3_enl (fun q => U t q.1 q.2) (box (t + 1)) (box t) (d3_U_box (by omega)) (d3_U_box le_rfl)]
  unfold nU; ring

lemma nU_even (t : ℕ) : nU (2 * t + 2) = nU (t + 1) + 3 * nU t + 1 := by
  rw [d3_main (2 * t + 2) t (by omega) (by omega), show (2 * t + 2) / 2 = t + 1 by omega]
  rfl

private lemma d4_cone {t : ℕ} {x y : ℤ} (h : U t x y = true) :
    -(t : ℤ) ≤ x ∧ x ≤ t ∧ -(t : ℤ) ≤ y ∧ y ≤ t := by
  have h1 := U_cone h
  have := le_abs_self x; have := neg_abs_le x; have := le_abs_self y; have := neg_abs_le y
  omega

private lemma d4_mem_box {R : ℕ} {x y : ℤ} :
    (x, y) ∈ box R ↔ -(R : ℤ) ≤ x ∧ x ≤ R ∧ -(R : ℤ) ≤ y ∧ y ≤ R := by
  simp [box, and_assoc]

private lemma d4_nc4 (a b c d : Bool) :
    (a.toNat + b.toNat + c.toNat + d.toNat == 4) = (a && b && c && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma d4_U_succ (t : ℕ) (x y : ℤ) : U (t + 1) x y = (U t x y || nc (U t) x y == 1) := rfl

private lemma d4_hole_box {t : ℕ} {x y : ℤ} (h : hole t x y = true) : (x, y) ∈ box (t + 1) := by
  simp only [hole, nc, d4_nc4, Bool.and_eq_true] at h
  have := d4_cone h.2.1.1.1
  rw [d4_mem_box]; push_cast; omega

private lemma d4_D_box {t : ℕ} {x y : ℤ}
    (h : ((U t (x + 1) y && U t x (y + 1)) || (U t x y && U t (x + 1) (y + 1))) = true) :
    (x, y) ∈ box (t + 1) := by
  rw [d4_mem_box]; push_cast
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> have := d4_cone h <;> omega

private lemma d4_hole_ee (t : ℕ) (x y : ℤ) : hole (2 * t + 2) (2 * x) (2 * y) = hole t x y := by
  have e1 : 2 * x - 1 = 2 * (x - 1) + 1 := by ring
  have e2 : 2 * y - 1 = 2 * (y - 1) + 1 := by ring
  have k1 : (2 * t + 2) / 2 = t + 1 := by omega
  have k2 : (2 * t + 2 - 1) / 2 = t := by omega
  have k3 : decide (1 ≤ 2 * t + 2) = true := by simp
  simp only [hole, nc, e1, e2, U_half_ee, U_half_oe, U_half_eo, k1, k2, k3, Bool.true_and,
    sub_add_cancel]
  rw [d4_U_succ]
  simp only [nc]
  cases U t x y <;> cases U t (x + 1) y <;> cases U t (x - 1) y <;> cases U t x (y + 1) <;>
    cases U t x (y - 1) <;> rfl

private lemma d4_hole_oo (t : ℕ) (x y : ℤ) : hole (2 * t + 2) (2 * x + 1) (2 * y + 1) =
    ((U t (x + 1) y && U t x (y + 1)) || (U t x y && U t (x + 1) (y + 1))) := by
  have e1 : 2 * x + 1 + 1 = 2 * (x + 1) := by ring
  have e2 : 2 * y + 1 + 1 = 2 * (y + 1) := by ring
  have e3 : 2 * x + 1 - 1 = 2 * x := by ring
  have e4 : 2 * y + 1 - 1 = 2 * y := by ring
  have k2 : (2 * t + 2 - 1) / 2 = t := by omega
  have k3 : decide (1 ≤ 2 * t + 2) = true := by simp
  simp only [hole, nc, e1, e2, e3, e4, U_half_oo, U_half_oe, U_half_eo, k2, k3, Bool.true_and,
    d4_nc4]
  cases U t x y <;> cases U t (x + 1) y <;> cases U t x (y + 1) <;> cases U t (x + 1) (y + 1) <;>
    rfl

private lemma d4_hole_oe (t : ℕ) (x y : ℤ) : hole (2 * t + 2) (2 * x + 1) (2 * y) = false := by
  have e : 2 * y - 1 = 2 * (y - 1) + 1 := by ring
  simp only [hole, nc, e, U_half_oo, d4_nc4, Bool.and_false]

private lemma d4_hole_eo (t : ℕ) (x y : ℤ) : hole (2 * t + 2) (2 * x) (2 * y + 1) = false := by
  have e : 2 * x - 1 = 2 * (x - 1) + 1 := by ring
  simp only [hole, nc, e, U_half_oo, d4_nc4, Bool.and_false, Bool.false_and]

/-- D4: holes under halving. -/
lemma nH_even (t : ℕ) : nH (2 * t + 2) = nH t + nD t := by
  unfold nH nD
  have key : (box (2 * t + 2 + 1)).filter (fun p => hole (2 * t + 2) p.1 p.2) =
      ((box (t + 1)).filter (fun p => hole t p.1 p.2)).image (fun q => (2 * q.1, 2 * q.2)) ∪
      ((box (t + 1)).filter (fun p => (U t (p.1 + 1) p.2 && U t p.1 (p.2 + 1)) ||
        (U t p.1 p.2 && U t (p.1 + 1) (p.2 + 1)))).image (fun q => (2 * q.1 + 1, 2 * q.2 + 1)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Prod.exists, Prod.mk.injEq]
    obtain ⟨a, rfl | rfl⟩ := Int.even_or_odd' u <;> obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' v
    · rw [d4_hole_ee]
      constructor
      · rintro ⟨-, h⟩
        exact Or.inl ⟨a, b, ⟨d4_hole_box h, h⟩, rfl, rfl⟩
      · rintro (⟨x, y, ⟨hb, h⟩, h1, h2⟩ | ⟨x, y, -, h1, h2⟩)
        · obtain rfl : x = a := by omega
          obtain rfl : y = b := by omega
          rw [d4_mem_box] at hb ⊢; push_cast at hb ⊢
          exact ⟨by omega, h⟩
        · omega
    · simp only [d4_hole_eo, Bool.false_eq_true, and_false, false_iff, not_or, not_exists,
        not_and]
      constructor <;> intros <;> omega
    · simp only [d4_hole_oe, Bool.false_eq_true, and_false, false_iff, not_or, not_exists,
        not_and]
      constructor <;> intros <;> omega
    · rw [d4_hole_oo]
      constructor
      · rintro ⟨-, h⟩
        exact Or.inr ⟨a, b, ⟨d4_D_box h, h⟩, rfl, rfl⟩
      · rintro (⟨x, y, -, h1, h2⟩ | ⟨x, y, ⟨hb, h⟩, h1, h2⟩)
        · omega
        · obtain rfl : x = a := by omega
          obtain rfl : y = b := by omega
          rw [d4_mem_box] at hb ⊢; push_cast at hb ⊢
          exact ⟨by omega, h⟩
  rw [key, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective]
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_image, Prod.exists, Prod.mk.injEq] at h1 h2
    obtain ⟨x, y, -, h1, -⟩ := h1
    obtain ⟨x', y', -, h2, -⟩ := h2
    omega

private lemma d5_bd {t : ℕ} {x y : ℤ} (h : U t x y = true) :
    -(t : ℤ) ≤ x ∧ x ≤ t ∧ -(t : ℤ) ≤ y ∧ y ≤ t := by
  have := U_cone h
  have := le_abs_self x; have := neg_abs_le x; have := le_abs_self y; have := neg_abs_le y
  omega

private lemma d5_mem_box {R : ℕ} {p : ℤ × ℤ} :
    p ∈ box R ↔ -(R : ℤ) ≤ p.1 ∧ p.1 ≤ R ∧ -(R : ℤ) ≤ p.2 ∧ p.2 ≤ R := by
  simp only [box, Finset.mem_product, Finset.mem_Icc, and_assoc]

private lemma d5_box_mono {R R' : ℕ} (h : R ≤ R') : box R ⊆ box R' := by
  intro p hp
  rw [d5_mem_box] at hp ⊢
  have : (R : ℤ) ≤ R' := by exact_mod_cast h
  omega

private lemma d5_oo (s : ℕ) (a b x y : ℤ) (ha : a = 2 * x + 1) (hb : b = 2 * y + 1) :
    U s a b = false := by
  subst ha hb; exact U_half_oo s x y

private lemma d5_oe (t : ℕ) (a b x y x' : ℤ) (ha : a = 2 * x + 1) (hb : b = 2 * y)
    (hx : x' = x + 1) : U (2 * t + 2) a b = (U t x y || U t x' y) := by
  subst ha hb hx
  rw [U_half_oe, show (2 * t + 2 - 1) / 2 = t by omega]
  simp

private lemma d5_eo (t : ℕ) (a b x y y' : ℤ) (ha : a = 2 * x) (hb : b = 2 * y + 1)
    (hy : y' = y + 1) : U (2 * t + 2) a b = (U t x y || U t x y') := by
  subst ha hb hy
  rw [U_half_eo, show (2 * t + 2 - 1) / 2 = t by omega]
  simp

private lemma d5_two (a b : Bool) (h : a.toNat + b.toNat ≠ 0) : a = true ∨ b = true := by
  revert h; cases a <;> cases b <;> decide

private lemma d5_point (t : ℕ) (D : ℤ × ℤ → Bool)
    (hD : ∀ p : ℤ × ℤ, D p = ((U (2 * t + 2) (p.1 + 1) p.2 && U (2 * t + 2) p.1 (p.2 + 1)) ||
      (U (2 * t + 2) p.1 p.2 && U (2 * t + 2) (p.1 + 1) (p.2 + 1)))) (u v : ℤ) :
    ((if D (2 * u, 2 * v) = true then 1 else 0) + (if D (2 * u - 1, 2 * v) = true then 1 else 0) +
      (if D (2 * u, 2 * v - 1) = true then 1 else 0) +
      (if D (2 * u - 1, 2 * v - 1) = true then 1 else 0) : ℕ) =
    4 * (if U t u v = true then 1 else 0) + (if U t u v = true then 0 else
      ((U t (u + 1) v).toNat + (U t (u - 1) v).toNat) *
      ((U t u (v + 1)).toNat + (U t u (v - 1)).toNat)) := by
  rw [hD, hD, hD, hD]
  dsimp only
  rw [d5_oo _ (2 * u + 1) (2 * v + 1) u v rfl rfl,
    d5_oo _ (2 * u - 1) (2 * v + 1) (u - 1) v (by ring) rfl,
    d5_oo _ (2 * u + 1) (2 * v - 1) u (v - 1) rfl (by ring),
    d5_oo _ (2 * u - 1) (2 * v - 1) (u - 1) (v - 1) (by ring) (by ring),
    d5_oe t (2 * u + 1) (2 * v) u v (u + 1) rfl rfl rfl,
    d5_oe t (2 * u - 1) (2 * v) (u - 1) v u (by ring) rfl (by ring),
    d5_oe t (2 * u + 1) (2 * v - 1 + 1) u v (u + 1) rfl (by ring) rfl,
    d5_oe t (2 * u - 1) (2 * v - 1 + 1) (u - 1) v u (by ring) (by ring) (by ring),
    d5_eo t (2 * u) (2 * v + 1) u v (v + 1) rfl rfl rfl,
    d5_eo t (2 * u - 1 + 1) (2 * v + 1) u v (v + 1) (by ring) rfl rfl,
    d5_eo t (2 * u) (2 * v - 1) u (v - 1) v rfl (by ring) (by ring),
    d5_eo t (2 * u - 1 + 1) (2 * v - 1) u (v - 1) v (by ring) (by ring) (by ring)]
  generalize U t u v = A
  generalize U t (u + 1) v = B
  generalize U t (u - 1) v = C
  generalize U t u (v + 1) = E
  generalize U t u (v - 1) = F
  cases A <;> cases B <;> cases C <;> cases E <;> cases F <;> simp

/-- D5: diagonal squares under halving. -/
lemma nD_even (t : ℕ) : nD (2 * t + 2) = 4 * nU t + nK t := by
  obtain ⟨D, hD⟩ : ∃ D : ℤ × ℤ → Bool, ∀ p : ℤ × ℤ,
      D p = ((U (2 * t + 2) (p.1 + 1) p.2 && U (2 * t + 2) p.1 (p.2 + 1)) ||
        (U (2 * t + 2) p.1 p.2 && U (2 * t + 2) (p.1 + 1) (p.2 + 1))) := ⟨_, fun _ => rfl⟩
  have e0 : nD (2 * t + 2) = ∑ p ∈ box (2 * t + 2 + 1), if D p = true then 1 else 0 := by
    rw [nD, Finset.card_filter]; simp only [hD]
  have e1 : ∑ p ∈ box (2 * t + 2 + 1), (if D p = true then 1 else 0) =
      ∑ p ∈ Finset.Icc (-2 * ((t : ℤ) + 2) - 1) (2 * ((t : ℤ) + 2)) ×ˢ
        Finset.Icc (-2 * ((t : ℤ) + 2) - 1) (2 * ((t : ℤ) + 2)),
        (if D p = true then 1 else 0) := by
    apply Finset.sum_subset
    · intro p hp
      rw [d5_mem_box] at hp
      simp only [Finset.mem_product, Finset.mem_Icc]
      push_cast at hp
      omega
    · intro p _ hp
      rw [if_neg]
      intro hDp
      apply hp
      rw [hD] at hDp
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hDp
      rw [d5_mem_box]
      push_cast
      rcases hDp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := d5_bd h1; have := d5_bd h2; push_cast at *; omega
      · have := d5_bd h1; have := d5_bd h2; push_cast at *; omega
  have e2 : ∑ p ∈ Finset.Icc (-2 * ((t : ℤ) + 2) - 1) (2 * ((t : ℤ) + 2)) ×ˢ
        Finset.Icc (-2 * ((t : ℤ) + 2) - 1) (2 * ((t : ℤ) + 2)),
        (if D p = true then 1 else 0) =
      ∑ x ∈ box (t + 2) ×ˢ (({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ)),
        (if D (2 * x.1.1 - x.2.1, 2 * x.1.2 - x.2.2) = true then 1 else 0) := by
    symm
    apply Finset.sum_nbij' (fun x => (2 * x.1.1 - x.2.1, 2 * x.1.2 - x.2.2))
      (fun p => (((p.1 + 1) / 2, (p.2 + 1) / 2),
        (2 * ((p.1 + 1) / 2) - p.1, 2 * ((p.2 + 1) / 2) - p.2)))
    · intro x hx
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, d5_mem_box] at hx
      simp only [Finset.mem_product, Finset.mem_Icc]
      push_cast at hx
      omega
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, d5_mem_box]
      push_cast
      omega
    · intro x hx
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hx
      ext <;> simp only <;> omega
    · intro p _
      ext <;> simp only <;> omega
    · intro x _
      rfl
  have e3 : ∑ x ∈ box (t + 2) ×ˢ (({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ)),
        (if D (2 * x.1.1 - x.2.1, 2 * x.1.2 - x.2.2) = true then 1 else 0) =
      ∑ q ∈ box (t + 2), (4 * (if U t q.1 q.2 = true then 1 else 0) +
        (if U t q.1 q.2 = true then 0 else
          ((U t (q.1 + 1) q.2).toNat + (U t (q.1 - 1) q.2).toNat) *
          ((U t q.1 (q.2 + 1)).toNat + (U t q.1 (q.2 - 1)).toNat))) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro q _
    rw [← d5_point t D hD q.1 q.2, Finset.sum_product,
      Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num)]
    simp only [sub_zero]
    ring
  have e4 : 4 * nU t + nK t = ∑ q ∈ box (t + 2), (4 * (if U t q.1 q.2 = true then 1 else 0) +
        (if U t q.1 q.2 = true then 0 else
          ((U t (q.1 + 1) q.2).toNat + (U t (q.1 - 1) q.2).toNat) *
          ((U t q.1 (q.2 + 1)).toNat + (U t q.1 (q.2 - 1)).toNat))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, nU, nK, Finset.card_filter]
    congr 1
    · congr 1
      apply Finset.sum_subset (d5_box_mono (by omega))
      intro q _ hq
      rw [if_neg]
      intro h
      apply hq
      have := d5_bd h
      rw [d5_mem_box]
      omega
    · apply Finset.sum_subset (d5_box_mono (by omega))
      intro q _ hq
      split_ifs with h0
      · rfl
      · by_contra hne
        obtain ⟨ha, hb⟩ := Nat.mul_ne_zero_iff.mp hne
        apply hq
        rw [d5_mem_box]
        push_cast
        rcases d5_two _ _ ha with h | h <;> rcases d5_two _ _ hb with h' | h' <;>
          (have := d5_bd h; have := d5_bd h'; omega)
  rw [e0, e1, e2, e3, e4]

private def d6_k (P : ℤ → ℤ → Bool) (p : ℤ × ℤ) : ℕ :=
  if P p.1 p.2 then 0 else
    ((P (p.1 + 1) p.2).toNat + (P (p.1 - 1) p.2).toNat) *
    ((P p.1 (p.2 + 1)).toNat + (P p.1 (p.2 - 1)).toNat)

private def d6_d (P : ℤ → ℤ → Bool) (p : ℤ × ℤ) : ℕ :=
  if ((P (p.1 + 1) p.2 && P p.1 (p.2 + 1)) || (P p.1 p.2 && P (p.1 + 1) (p.2 + 1))) then 1 else 0

private lemma d6_box_mem {R : ℕ} {p : ℤ × ℤ} :
    p ∈ box R ↔ -(R : ℤ) ≤ p.1 ∧ p.1 ≤ R ∧ -(R : ℤ) ≤ p.2 ∧ p.2 ≤ R := by
  simp [box, Finset.mem_product, Finset.mem_Icc, and_assoc]

private lemma d6_cone {s : ℕ} {x y : ℤ} (h : U s x y = true) :
    -(s : ℤ) ≤ x ∧ x ≤ s ∧ -(s : ℤ) ≤ y ∧ y ≤ s := by
  have := U_cone h
  have h3 := le_abs_self x; have h4 := neg_abs_le x
  have h5 := le_abs_self y; have h6 := neg_abs_le y
  have h1 := abs_nonneg x; have h2 := abs_nonneg y
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma d6_k_supp {s : ℕ} {p : ℤ × ℤ} (h : d6_k (U s) p ≠ 0) : p ∈ box (s + 1) := by
  rw [d6_box_mem]; push_cast
  unfold d6_k at h
  split_ifs at h with h0
  · exact absurd rfl h
  · have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    have a : U s (p.1 + 1) p.2 = true ∨ U s (p.1 - 1) p.2 = true := by
      cases h3 : U s (p.1 + 1) p.2 <;> cases h4 : U s (p.1 - 1) p.2 <;> simp_all
    have b : U s p.1 (p.2 + 1) = true ∨ U s p.1 (p.2 - 1) = true := by
      cases h3 : U s p.1 (p.2 + 1) <;> cases h4 : U s p.1 (p.2 - 1) <;> simp_all
    rcases a with a | a <;> rcases b with b | b <;> have := d6_cone a <;> have := d6_cone b <;> omega

private lemma d6_d_supp {s : ℕ} {p : ℤ × ℤ} (h : d6_d (U s) p ≠ 0) : p ∈ box (s + 1) := by
  rw [d6_box_mem]; push_cast
  unfold d6_d at h
  split_ifs at h with h0
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h0
    rcases h0 with ⟨a, b⟩ | ⟨a, b⟩ <;> have := d6_cone a <;> have := d6_cone b <;> omega
  · exact absurd rfl h

private lemma d6_split1 (R : ℕ) (g : ℤ → ℕ) :
    ∑ x ∈ Finset.Icc (-(2 * (R : ℤ))) (2 * R + 1), g x =
      ∑ w ∈ Finset.Icc (-(R : ℤ)) R, (g (2 * w) + g (2 * w + 1)) := by
  have e : ∀ w : ℤ, g (2 * w) + g (2 * w + 1) = ∑ i ∈ Finset.Icc (0 : ℤ) 1, g (2 * w + i) := by
    intro w
    rw [show Finset.Icc (0 : ℤ) 1 = {0, 1} by ext; simp; omega, Finset.sum_pair (by norm_num)]
    simp
  simp_rw [e]
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_nbij' (fun q => 2 * q.1 + q.2) (fun x => (x / 2, x % 2))
  · intro q hq; simp only [Finset.mem_product, Finset.mem_Icc] at hq ⊢; omega
  · intro x hx; simp only [Finset.mem_product, Finset.mem_Icc] at hx ⊢; omega
  · intro q hq; simp only [Finset.mem_product, Finset.mem_Icc] at hq; ext <;> simp <;> omega
  · intro x hx; simp; omega
  · intro q hq; rfl

private lemma d6_split2 (R : ℕ) (f : ℤ × ℤ → ℕ) :
    ∑ p ∈ Finset.Icc (-(2 * (R : ℤ))) (2 * R + 1) ×ˢ Finset.Icc (-(2 * (R : ℤ))) (2 * R + 1), f p =
      ∑ q ∈ box R, (f (2 * q.1, 2 * q.2) + f (2 * q.1 + 1, 2 * q.2) + f (2 * q.1, 2 * q.2 + 1) +
        f (2 * q.1 + 1, 2 * q.2 + 1)) := by
  simp only [Finset.sum_product, d6_split1, box, Finset.sum_add_distrib]
  ring

private lemma d6_oo (P : ℤ → ℤ → Bool) (hP : ∀ a b, P (2 * a + 1) (2 * b + 1) = false) (w v : ℤ) :
    d6_k P (2 * w + 1, 2 * v + 1) = d6_d P (2 * w, 2 * v) + d6_d P (2 * w + 1, 2 * v) +
      d6_d P (2 * w, 2 * v + 1) + d6_d P (2 * w + 1, 2 * v + 1) := by
  simp only [d6_k, d6_d, hP, add_sub_cancel_right]
  generalize P (2 * w + 1 + 1) (2 * v + 1) = a, P (2 * w) (2 * v + 1) = b,
    P (2 * w + 1) (2 * v + 1 + 1) = c, P (2 * w + 1) (2 * v) = d
  cases a <;> cases b <;> cases c <;> cases d <;> simp

private lemma d6_oe (P : ℤ → ℤ → Bool) (hP : ∀ a b, P (2 * a + 1) (2 * b + 1) = false) (w v : ℤ) :
    d6_k P (2 * w + 1, 2 * v) = 0 := by
  simp only [d6_k]
  rw [show 2 * v - 1 = 2 * (v - 1) + 1 by ring]
  simp [hP]

private lemma d6_eo (P : ℤ → ℤ → Bool) (hP : ∀ a b, P (2 * a + 1) (2 * b + 1) = false) (w v : ℤ) :
    d6_k P (2 * w, 2 * v + 1) = 0 := by
  simp only [d6_k]
  rw [show 2 * w - 1 = 2 * (w - 1) + 1 by ring]
  simp [hP]

private lemma d6_ee (t : ℕ) (w v : ℤ) : d6_k (U (2 * t + 2)) (2 * w, 2 * v) = d6_k (U t) (w, v) := by
  have hee : ∀ a b, U (2 * t + 2) (2 * a) (2 * b) = U (t + 1) a b := fun a b => by
    rw [U_half_ee, show (2 * t + 2) / 2 = t + 1 by omega]
  have hoe : ∀ a b, U (2 * t + 2) (2 * a + 1) (2 * b) = (U t a b || U t (a + 1) b) := fun a b => by
    rw [U_half_oe, decide_eq_true (show 1 ≤ 2 * t + 2 by omega),
      show (2 * t + 2 - 1) / 2 = t by omega, Bool.true_and]
  have heo : ∀ a b, U (2 * t + 2) (2 * a) (2 * b + 1) = (U t a b || U t a (b + 1)) := fun a b => by
    rw [U_half_eo, decide_eq_true (show 1 ≤ 2 * t + 2 by omega),
      show (2 * t + 2 - 1) / 2 = t by omega, Bool.true_and]
  simp only [d6_k]
  rw [show 2 * w - 1 = 2 * (w - 1) + 1 by ring, show 2 * v - 1 = 2 * (v - 1) + 1 by ring]
  simp only [hee, hoe, heo, sub_add_cancel]
  rw [show U (t + 1) w v = (U t w v || nc (U t) w v == 1) from rfl]
  simp only [nc]
  have key : ∀ A B C D E : Bool, (if (A || B.toNat + C.toNat + D.toNat + E.toNat == 1) = true then 0
      else ((A || B).toNat + (C || A).toNat) * ((A || D).toNat + (E || A).toNat)) =
      if A = true then 0 else (B.toNat + C.toNat) * (D.toNat + E.toNat) := by decide
  exact key _ _ _ _ _

/-- D6: the `K` statistic under halving. -/
lemma nK_even (t : ℕ) : nK (2 * t + 2) = nK t + nD (2 * t + 2) := by
  have hK : ∀ s, nK s = ∑ p ∈ box (s + 1), d6_k (U s) p := fun s => rfl
  have hD : ∀ s, nD s = ∑ p ∈ box (s + 1), d6_d (U s) p := fun s => by
    rw [nD, Finset.card_filter]; rfl
  have hsub : box (2 * t + 2 + 1) ⊆ Finset.Icc (-(2 * ((t + 2 : ℕ) : ℤ))) (2 * ((t + 2 : ℕ) : ℤ) + 1) ×ˢ
      Finset.Icc (-(2 * ((t + 2 : ℕ) : ℤ))) (2 * ((t + 2 : ℕ) : ℤ) + 1) := by
    intro p hp
    rw [d6_box_mem] at hp
    simp only [Finset.mem_product, Finset.mem_Icc]
    push_cast at hp ⊢; omega
  have hP : ∀ a b, U (2 * t + 2) (2 * a + 1) (2 * b + 1) = false := fun a b => U_half_oo _ a b
  have e3 : nK t = ∑ q ∈ box (t + 2), d6_k (U t) q := by
    rw [hK]
    apply Finset.sum_subset
    · intro p hp; rw [d6_box_mem] at hp ⊢; push_cast at hp ⊢; omega
    · intro p _ hp; by_contra h; exact hp (d6_k_supp h)
  rw [hK, hD, e3, Finset.sum_subset hsub (fun p _ hp => by by_contra h; exact hp (d6_k_supp h)),
    Finset.sum_subset hsub (fun p _ hp => by by_contra h; exact hp (d6_d_supp h)),
    d6_split2, d6_split2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [d6_ee, d6_oe _ hP, d6_eo _ hP, d6_oo _ hP]
  ring

lemma n_base : nU 0 = 1 ∧ nH 0 = 0 ∧ nK 0 = 0 ∧ nD 0 = 0 := by
  have u0 : ∀ x y : ℤ, U 0 x y = true ↔ (x = 0 ∧ y = 0) := fun x y => by simp [U]
  have tn : ∀ x y : ℤ, (U 0 x y).toNat = if x = 0 ∧ y = 0 then 1 else 0 := by
    intro x y
    by_cases h : x = 0 ∧ y = 0 <;> simp [U, h]
  have nc1 : ∀ x y : ℤ, nc (U 0) x y ≤ 1 := by
    intro x y
    simp only [nc, tn]
    split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (box 0).filter (fun p => U 0 p.1 p.2) = {((0 : ℤ), (0 : ℤ))} := by
      ext ⟨x, y⟩
      simp [box, u0]
    simp [nU, this]
  · simp only [nH, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ h
    have := nc1 p.1 p.2
    simp [hole] at h
    omega
  · simp only [nK]
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : U 0 p.1 p.2 = true
    · simp [hp]
    · rw [if_neg hp]
      have hp' := mt (u0 p.1 p.2).2 hp
      rw [tn, tn, tn, tn]
      split_ifs <;> omega
  · simp only [nD, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ h
    have e1 := u0 (p.1 + 1) p.2
    have e2 := u0 p.1 (p.2 + 1)
    have e3 := u0 p.1 p.2
    have e4 := u0 (p.1 + 1) (p.2 + 1)
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [e1] at h1; rw [e2] at h2; omega
    · rw [e3] at h1; rw [e4] at h2; omega

private noncomputable def d7T : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * d7T m + 2

private lemma d7T_pow (m : ℕ) : d7T m + 2 = 2 ^ (m + 1) := by
  induction m with
  | zero => simp [d7T]
  | succ m ih => rw [d7T, pow_succ 2 (m + 1)]; omega

private lemma d7_rec (m : ℕ) :
    nU (d7T (m + 1) + 1) = 4 * nU (d7T m + 1) + 1 ∧
    nU (d7T (m + 1)) = nU (d7T m + 1) + 3 * nU (d7T m) + 1 ∧
    nH (d7T (m + 1)) = nH (d7T m) + nD (d7T m) ∧
    nD (d7T (m + 1)) = 4 * nU (d7T m) + nK (d7T m) ∧
    nK (d7T (m + 1)) = nK (d7T m) + nD (d7T (m + 1)) := by
  have e : d7T (m + 1) = 2 * d7T m + 2 := rfl
  have e1 : d7T (m + 1) + 1 = 2 * (d7T m + 1) + 1 := by omega
  rw [e1, e]
  exact ⟨nU_odd _, nU_even _, nH_even _, nD_even _, nK_even _⟩

/-- closed forms in rational numbers, index shifted: `n = m + 1` -/
private lemma d7_closed (m : ℕ) :
    (3 : ℚ) * nU (d7T m + 1) = 4 ^ (m + 2) - 1 ∧
    (nU (d7T m) : ℚ) + 4 * 3 ^ m = nU (d7T m + 1) ∧
    nK (d7T m) = nH (d7T (m + 1)) ∧
    (3 : ℚ) * nH (d7T (m + 1)) = 2 * 4 ^ (m + 2) + 4 - 48 * 3 ^ m + 3 * 2 ^ (m + 2) := by
  obtain ⟨b1, b2, b3, b4⟩ := n_base
  have hu1 : nU (d7T 0 + 1) = 5 := by
    have := nU_odd 0
    simp only [d7T, Nat.mul_zero, Nat.zero_add] at this ⊢
    omega
  have hu0 : nU (d7T 0) = 1 := by simpa [d7T] using b1
  induction m with
  | zero =>
    have r := d7_rec 0
    have hh1 : nH (d7T 1) = 0 := by
      have h : nH (d7T 1) = nH (d7T 0) + nD (d7T 0) := r.2.2.1
      have z : d7T 0 = 0 := rfl
      have y2 : nH (d7T 0) = 0 := by rw [z]; exact b2
      have y4 : nD (d7T 0) = 0 := by rw [z]; exact b4
      omega
    have hk : nK (d7T 0) = 0 := by simpa [d7T] using b3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hu1]; norm_num
    · rw [hu0, hu1]; norm_num
    · exact hk.trans hh1.symm
    · rw [hh1]; norm_num
  | succ m ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    obtain ⟨r1, r2, r3, r4, r5⟩ := d7_rec m
    obtain ⟨s1, s2, s3, s4, s5⟩ := d7_rec (m + 1)
    have c1 : (nU (d7T (m + 1) + 1) : ℚ) = 4 * nU (d7T m + 1) + 1 := by exact_mod_cast r1
    have c2 : (nU (d7T (m + 1)) : ℚ) = nU (d7T m + 1) + 3 * nU (d7T m) + 1 := by exact_mod_cast r2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [c1]; linear_combination 4 * i1
    · rw [c2, c1]; push_cast; linear_combination 3 * i2
    · have : nK (d7T (m + 1)) = nK (d7T m) + nD (d7T (m + 1)) := r5
      have h2 : nH (d7T (m + 2)) = nH (d7T (m + 1)) + nD (d7T (m + 1)) := s3
      omega
    · have h2 : nH (d7T (m + 2)) = nH (d7T (m + 1)) + nD (d7T (m + 1)) := s3
      have h3 : nD (d7T (m + 1)) = 4 * nU (d7T m) + nK (d7T m) := r4
      have h4 : (nH (d7T (m + 2)) : ℚ) = 2 * nH (d7T (m + 1)) + 4 * nU (d7T m) := by
        rw [i3] at h3
        have : nH (d7T (m + 2)) = 2 * nH (d7T (m + 1)) + 4 * nU (d7T m) := by omega
        exact_mod_cast this
      rw [h4]
      linear_combination 2 * i4 + 12 * i2 + 4 * i1

/-- D7: solve the recursions. -/
lemma count_closed (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) = 2 * (4 : ℚ) ^ n - 16 * (3 : ℚ) ^ (n - 2) + (2 : ℚ) ^ n + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e : 2 ^ (m + 2) - 1 = (d7T (m + 1) + 1) := by
    have : d7T (m + 1) + 2 = 2 ^ (m + 2) := d7T_pow (m + 1)
    omega
  have ha : a (m + 2) = ((nU (d7T (m + 1) + 1) + nH (d7T (m + 1)) : ℕ) : ℤ) := by
    simp only [a]
    rw [e, onCount_eq]
  obtain ⟨c1, -, -, -⟩ := d7_closed (m + 1)
  obtain ⟨-, -, -, c4⟩ := d7_closed m
  rw [ha]
  have e2 : m + 2 - 2 = m := by omega
  rw [e2]
  push_cast
  linear_combination (1 / 3 : ℚ) * c1 + (1 / 3 : ℚ) * c4

end OeisA273796

theorem OMA.solution : type_of% @OMA.S_oeis_a273796.main :=
  OeisA273796.main_of_closed OeisA273796.count_closed
