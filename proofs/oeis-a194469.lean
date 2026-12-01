import OMAStatements.S_oeis_a194469

/-!
For `x = √(a² + 1) - a`, the identity `x⁻¹ = 2*a + x` lets us compare the
discrepancy of the rotations by `x` and `x⁻¹`. At the end of each
pair of constant-sign runs, the discrepancy equals that of a shorter
prefix. This specializes the floor counting in Lemma 2 of Boshernitzan
and Ralston, *Continued Fractions and Heavy Sequences* (arXiv:0911.2054).
-/

namespace OMA.A194469Proof

open OMA.S_oeis_a194469

private noncomputable def halfStep (y : ℝ) : ℤ :=
  if Int.fract y < 1 / 2 then 1 else -1

private def runSign (j : ℕ) : ℤ :=
  if j % 2 = 0 then 1 else -1

private noncomputable def discrepancy (x : ℝ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Ioc 0 n, halfStep ((k : ℝ) * x)

private lemma halfStep_of_bounds {y : ℝ} {j : ℕ}
    (hl : (j : ℝ) ≤ 2 * y) (hu : 2 * y < (j : ℝ) + 1) :
    halfStep y = runSign j := by
  let q := j / 2
  have hj : j = 2 * q ∨ j = 2 * q + 1 := by dsimp [q]; omega
  have hq : (q : ℝ) ≤ y ∧ y < (q : ℝ) + 1 := by
    rcases hj with h | h <;> rw [h] at hl hu <;> push_cast at hl hu <;>
      constructor <;> linarith
  have hf : Int.fract y = y - q := by
    unfold Int.fract
    have hfloor : ⌊y⌋ = (q : ℤ) := Int.floor_eq_iff.mpr (by push_cast; exact hq)
    rw [hfloor, Int.cast_natCast]
  rcases hj with hj | hj
  · rw [hj] at hu ⊢
    push_cast at hu
    have h : Int.fract y < 1 / 2 := by rw [hf]; linarith
    rw [halfStep, if_pos h]
    simp [runSign]
  · rw [hj] at hl ⊢
    push_cast at hl
    have h : ¬ Int.fract y < 1 / 2 := by rw [hf]; linarith
    rw [halfStep, if_neg h]
    simp [runSign, Nat.add_mod]

private lemma fract_difference (y : ℝ) :
    2 * (Int.fract (1 / 2 + y) - Int.fract y) = (halfStep y : ℝ) := by
  have hy : Int.fract (1 / 2 + y) = Int.fract (1 / 2 + Int.fract y) := by
    conv_lhs => rw [← Int.fract_add_floor y, ← add_assoc, Int.fract_add_intCast]
  rw [hy]
  have hl := Int.fract_nonneg y
  have hu := Int.fract_lt_one y
  by_cases h : Int.fract y < 1 / 2
  · rw [Int.fract_eq_self.mpr (show 0 ≤ 1 / 2 + Int.fract y ∧
        1 / 2 + Int.fract y < 1 from ⟨by linarith, by linarith⟩)]
    rw [halfStep, if_pos h]
    push_cast
    ring
  · have he : Int.fract (1 / 2 + Int.fract y) = 1 / 2 + Int.fract y - 1 := by
      rw [← Int.fract_sub_one]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [he]
    rw [halfStep, if_neg h]
    push_cast
    ring

private lemma discrepancy_eq (x : ℝ) (n : ℕ) :
    (discrepancy x n : ℝ) = 2 * s x (1 / 2) n := by
  have hI : Finset.Ioc (0 : ℕ) n = Finset.Icc 1 n := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  unfold discrepancy s
  rw [Int.cast_sum, Finset.mul_sum, hI]
  exact Finset.sum_congr rfl fun k _ => (fract_difference ((k : ℝ) * x)).symm

private lemma discrepancy_add_nat (x : ℝ) (a n : ℕ) :
    discrepancy (x + a) n = discrepancy x n := by
  unfold discrepancy
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold halfStep
  rw [mul_add, ← Nat.cast_mul, Int.fract_add_natCast]

private lemma discrepancy_interval {x : ℝ} {u v : ℕ} (huv : u ≤ v) (e : ℤ)
    (h : ∀ k ∈ Finset.Ioc u v, halfStep ((k : ℝ) * x) = e) :
    discrepancy x v = discrepancy x u + ((v : ℤ) - u) * e := by
  have hsum := Finset.sum_Ioc_consecutive (fun k : ℕ => halfStep ((k : ℝ) * x))
    (Nat.zero_le u) huv
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc,
    Nat.cast_sub huv] at hsum
  exact hsum.symm

/-- For positive `x`, the largest index `k` satisfying `k * x ≤ j / 2`. -/
private noncomputable def boundary (x : ℝ) (j : ℕ) : ℕ :=
  ⌊(j : ℝ) * x⁻¹ / 2⌋₊

private lemma le_boundary_iff {x : ℝ} (hx : 0 < x) {j k : ℕ} :
    k ≤ boundary x j ↔ 2 * ((k : ℝ) * x) ≤ (j : ℝ) := by
  rw [boundary, show (j : ℝ) * x⁻¹ / 2 = (j : ℝ) / (2 * x) by ring]
  rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
  rw [mul_left_comm]

private lemma boundary_mono {x : ℝ} (hx : 0 < x) : Monotone (boundary x) := by
  intro i j hij
  apply (le_boundary_iff hx).mpr
  exact ((le_boundary_iff hx).mp le_rfl).trans (by exact_mod_cast hij)

private lemma halfStep_on_run {x : ℝ} (hx : 0 < x) (hi : Irrational x) {j k : ℕ}
    (hk : k ∈ Finset.Ioc (boundary x j) (boundary x (j + 1))) :
    halfStep ((k : ℝ) * x) = runSign j := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hk
  have hl' : (j : ℝ) < 2 * ((k : ℝ) * x) :=
    lt_of_not_ge fun h => (not_le_of_gt hl) ((le_boundary_iff hx).mpr h)
  have hu' := (le_boundary_iff hx).mp hu
  have hki : Irrational (2 * ((k : ℝ) * x)) := by
    have hh := hi.natCast_mul (m := 2 * k) (by omega)
    push_cast at hh
    simpa only [mul_assoc] using hh
  have hlt : 2 * ((k : ℝ) * x) < ((j + 1 : ℕ) : ℝ) :=
    lt_of_le_of_ne hu' (hki.ne_nat (j + 1))
  push_cast at hlt
  exact halfStep_of_bounds hl'.le hlt

private lemma discrepancy_run {x : ℝ} (hx : 0 < x) (hi : Irrational x) (j : ℕ) :
    discrepancy x (boundary x (j + 1)) =
      discrepancy x (boundary x j) +
        ((boundary x (j + 1) : ℤ) - boundary x j) * runSign j :=
  discrepancy_interval (boundary_mono hx (Nat.le_succ j)) (runSign j)
    (fun _ hk => halfStep_on_run hx hi hk)

private lemma boundary_shift {x : ℝ} (hx : 0 < x) {a : ℕ}
    (hinv : x⁻¹ = x + ↑(2 * a : ℕ)) (j : ℕ) :
    boundary x j = boundary x⁻¹ j + a * j := by
  have hscaled : (j : ℝ) * x⁻¹ / 2 = (j : ℝ) * x / 2 + ↑(a * j : ℕ) := by
    rw [hinv]
    push_cast
    ring
  rw [boundary, boundary, inv_inv, hscaled, Nat.floor_add_natCast (by positivity)]

/-- A completed run for `x` includes `a` more steps of the same sign than
the corresponding run for `x⁻¹`. -/
private lemma discrepancy_boundary {x : ℝ} (hx : 0 < x) (hi : Irrational x) {a : ℕ}
    (hinv : x⁻¹ = x + ↑(2 * a : ℕ)) (j : ℕ) :
    discrepancy x (boundary x j) =
      discrepancy x (boundary x⁻¹ j) + (if j % 2 = 0 then 0 else (a : ℤ)) := by
  induction j with
  | zero => simp [boundary]
  | succ j ih =>
    have hrew (n : ℕ) : discrepancy x⁻¹ n = discrepancy x n := by
      rw [hinv, discrepancy_add_nat]
    have hdiff :
        (boundary x (j + 1) : ℤ) - boundary x j =
          (boundary x⁻¹ (j + 1) : ℤ) - boundary x⁻¹ j + a := by
      rw [boundary_shift hx hinv (j + 1), boundary_shift hx hinv j]
      push_cast
      ring
    have hrun := discrepancy_run (inv_pos.mpr hx) hi.inv j
    rw [hrew, hrew] at hrun
    rw [discrepancy_run hx hi j, ih, hdiff, hrun]
    by_cases hj : j % 2 = 0
    · have hnext : (j + 1) % 2 ≠ 0 := by omega
      simp only [runSign, if_pos hj, if_neg hnext]
      ring
    · have hnext : (j + 1) % 2 = 0 := by omega
      simp only [runSign, if_neg hj, if_pos hnext]
      ring

private lemma discrepancy_nonneg {x : ℝ} (hx : 0 < x) (hx₁ : x < 1)
    (hi : Irrational x) {a : ℕ} (hinv : x⁻¹ = x + ↑(2 * a : ℕ)) (n : ℕ) :
    0 ≤ discrepancy x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, discrepancy]
    have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    let t := ⌊(n : ℝ) * x⌋₊
    have ht_le : (t : ℝ) ≤ (n : ℝ) * x := Nat.floor_le (by positivity)
    have ht_lt : (n : ℝ) * x < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    have hnx : (n : ℝ) * x < n := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hx₁ hnR
    have ht_n : t < n := (Nat.floor_lt (by positivity)).mpr hnx
    have hleft : boundary x (2 * t) ≤ n := by
      by_contra! h
      have h' := (le_boundary_iff hx).mp (Nat.succ_le_of_lt h)
      push_cast at h'
      nlinarith
    have hright : n ≤ boundary x (2 * (t + 1)) := by
      apply (le_boundary_iff hx).mpr
      push_cast
      linarith
    have hend (m : ℕ) (hm : m ≤ t + 1) : 0 ≤ discrepancy x (boundary x (2 * m)) := by
      have hmR : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
      have hsmall : boundary x⁻¹ (2 * m) < n := by
        rw [boundary, inv_inv, Nat.floor_lt (by positivity)]
        push_cast
        linarith only [(mul_le_mul_of_nonneg_right hmR hx.le).trans_lt hnx]
      rw [discrepancy_boundary hx hi hinv]
      simpa using ih _ hsmall
    by_cases hmid : n ≤ boundary x (2 * t + 1)
    · have hstep := discrepancy_interval (x := x) hleft 1 (fun k hk => by
        obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hk
        have hk' : k ∈ Finset.Ioc (boundary x (2 * t)) (boundary x (2 * t + 1)) :=
          Finset.mem_Ioc.mpr ⟨hl, hu.trans hmid⟩
        simpa [runSign] using halfStep_on_run hx hi hk')
      have hcast : (boundary x (2 * t) : ℤ) ≤ n := by exact_mod_cast hleft
      linarith [hend t (by omega)]
    · have hidx : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
      have hstep := discrepancy_interval (x := x) hright (-1) (fun k hk => by
        obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hk
        have hk' : k ∈ Finset.Ioc (boundary x (2 * t + 1)) (boundary x (2 * t + 1 + 1)) :=
          Finset.mem_Ioc.mpr ⟨(lt_of_not_ge hmid).trans hl, by rwa [hidx]⟩
        simpa [runSign, Nat.add_mod] using halfStep_on_run hx hi hk')
      have hcast : (n : ℤ) ≤ boundary x (2 * (t + 1)) := by exact_mod_cast hright
      linarith [hend (t + 1) le_rfl]

private lemma nonsquare_family {a : ℕ} (ha : 1 ≤ a) : ¬ IsSquare (a ^ 2 + 1) := by
  rintro ⟨b, hb⟩
  have hb' : a ^ 2 + 1 = b ^ 2 := by simpa [pow_two] using hb
  by_cases h : b ≤ a
  · have hsq := Nat.pow_le_pow_left h 2
    omega
  · have hsq := Nat.pow_le_pow_left (show a + 1 ≤ b by omega) 2
    nlinarith

private lemma failure_family {a : ℕ} (ha : 1 ≤ a) :
    ¬ CurbedBy (Real.sqrt (↑(a ^ 2 + a + 1 : ℕ))) (1 / 2) := by
  let r := Real.sqrt (↑(a ^ 2 + a + 1 : ℕ))
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hlow : (a : ℝ) + 1 / 2 < r := by
    apply (Real.lt_sqrt (by positivity)).mpr
    push_cast
    nlinarith
  have hhigh : r < (a : ℝ) + 1 := by
    apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    push_cast
    nlinarith
  have he : halfStep r = -1 := by
    have h := halfStep_of_bounds (y := r) (j := 2 * a + 1)
      (by push_cast; linarith) (by push_cast; linarith)
    simpa [runSign, Nat.add_mod] using h
  intro hc
  have hs := hc 1 le_rfl
  change 0 ≤ s r (1 / 2) 1 at hs
  have hd : (discrepancy r 1 : ℝ) = -1 := by
    have hI : Finset.Ioc (0 : ℕ) 1 = {1} := by decide
    simp [discrepancy, hI, he]
  linarith [discrepancy_eq r 1]

private lemma curbed_family {a : ℕ} (ha : 1 ≤ a) :
    CurbedBy (Real.sqrt (↑(a ^ 2 + 1 : ℕ))) (1 / 2) := by
  let r := Real.sqrt (↑(a ^ 2 + 1 : ℕ))
  let x := r - (a : ℝ)
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hsq : r ^ 2 = (a : ℝ) ^ 2 + 1 := by
    dsimp [r]
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hx : 0 < x := by
    apply sub_pos.mpr
    apply (Real.lt_sqrt (by positivity)).mpr
    push_cast
    linarith
  have hx₁ : x < 1 := by
    have hr : r < (a : ℝ) + 1 := by
      apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
      push_cast
      nlinarith
    dsimp [x]
    linarith
  have hi : Irrational x :=
    (irrational_sqrt_natCast_iff.mpr (nonsquare_family ha)).sub_natCast a
  have hmul : x * (x + ↑(2 * a : ℕ)) = 1 := by
    dsimp [x]
    push_cast
    nlinarith
  have hinv : x⁻¹ = x + ↑(2 * a : ℕ) := by
    calc
      x⁻¹ = x⁻¹ * (x * (x + ↑(2 * a : ℕ))) := by rw [hmul, mul_one]
      _ = x + ↑(2 * a : ℕ) := by rw [← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
  have hxa : x + (a : ℝ) = r := by dsimp [x]; ring
  intro n _
  have hd : 0 ≤ discrepancy r n := by
    rw [← hxa, discrepancy_add_nat]
    exact discrepancy_nonneg hx hx₁ hi hinv n
  have hdR : 0 ≤ (discrepancy r n : ℝ) := by exact_mod_cast hd
  rw [discrepancy_eq] at hdR
  change 0 ≤ s r (1 / 2) n
  linarith

end OMA.A194469Proof

open OMA.A194469Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a194469.main := by
  constructor
  · apply Set.infinite_of_forall_exists_gt
    intro n
    refine ⟨(n + 1) ^ 2 + 1, ⟨nonsquare_family (by omega), curbed_family (by omega)⟩, ?_⟩
    nlinarith
  · apply Set.infinite_of_forall_exists_gt
    intro n
    refine ⟨(n + 1) ^ 2 + (n + 1) + 1, failure_family (by omega), ?_⟩
    omega
