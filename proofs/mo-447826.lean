import OMAStatements.S_mo_447826

namespace OMA.Proof_mo_447826

open OMA.S_mo_447826

private lemma h_cb (k : ℕ) : (k + 1) * (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * k + 2) (k := k + 1) (by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (n := 2 * k) (k := k) (by omega)
  rw [show 2 * k + 2 - (k + 1) = k + 1 by omega] at h1
  rw [show 2 * k - k = k by omega] at h2
  have pos : 0 < (k + 1).factorial * (k + 1).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right pos
  calc
    (k + 1) * (2 * k + 2).choose (k + 1) * ((k + 1).factorial * (k + 1).factorial)
        = (k + 1) * ((2 * k + 2).choose (k + 1) * (k + 1).factorial * (k + 1).factorial) := by ring
    _ = (k + 1) * (2 * k + 2).factorial := by rw [h1]
    _ = 2 * (2 * k + 1) * ((k + 1) * (k + 1)) * (2 * k).factorial := by
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
    _ = 2 * (2 * k + 1) * ((k + 1) * (k + 1)) * ((2 * k).choose k * k.factorial * k.factorial) := by rw [h2]
    _ = 2 * (2 * k + 1) * (2 * k).choose k * ((k + 1).factorial * (k + 1).factorial) := by
        rw [Nat.factorial_succ k]
        ring

private lemma h_choose_top (n j : ℕ) (hj : j ≤ n) :
    (n + 1 - j) * (n + 1).choose j = (n + 1) * n.choose j := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := n + 1) (k := j) (by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (n := n) (k := j) hj
  have pos : 0 < j.factorial * (n + 1 - j).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right pos
  have hf : (n + 1 - j).factorial = (n + 1 - j) * (n - j).factorial := by
    rw [show n + 1 - j = (n - j) + 1 by omega, Nat.factorial_succ]
  calc
    (n + 1 - j) * (n + 1).choose j * (j.factorial * (n + 1 - j).factorial)
        = (n + 1 - j) * ((n + 1).choose j * j.factorial * (n + 1 - j).factorial) := by ring
    _ = (n + 1 - j) * (n + 1).factorial := by rw [h1]
    _ = (n + 1 - j) * ((n + 1) * n.factorial) := by rw [Nat.factorial_succ]
    _ = (n + 1 - j) * ((n + 1) * (n.choose j * j.factorial * (n - j).factorial)) := by rw [h2]
    _ = (n + 1) * n.choose j * (j.factorial * ((n + 1 - j) * (n - j).factorial)) := by ring
    _ = (n + 1) * n.choose j * (j.factorial * (n + 1 - j).factorial) := by rw [← hf]

private lemma h_choose_bot (n j : ℕ) (hj : j ≤ n + 1) :
    ((n : ℤ) + 1) * (n.choose j : ℤ) = ((n : ℤ) + 1 - j) * ((n + 1).choose j : ℤ) := by
  by_cases hjn : j = n + 1
  · subst hjn
    simp
  · have h := h_choose_top n j (by omega)
    have hZ := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast [show j ≤ n + 1 by omega] at hZ
    linarith

private lemma h_choose_succ (n j : ℕ) (hj : j ≤ n) :
    (j + 1) * (n + 1).choose (j + 1) = (n + 1) * n.choose j := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := n + 1) (k := j + 1) (by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (n := n) (k := j) hj
  rw [show n + 1 - (j + 1) = n - j by omega] at h1
  have pos : 0 < (j + 1).factorial * (n - j).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right pos
  calc
    (j + 1) * (n + 1).choose (j + 1) * ((j + 1).factorial * (n - j).factorial)
        = (j + 1) * ((n + 1).choose (j + 1) * (j + 1).factorial * (n - j).factorial) := by ring
    _ = (j + 1) * (n + 1).factorial := by rw [h1]
    _ = (j + 1) * ((n + 1) * n.factorial) := by rw [Nat.factorial_succ]
    _ = (j + 1) * ((n + 1) * (n.choose j * j.factorial * (n - j).factorial)) := by rw [h2]
    _ = (n + 1) * n.choose j * ((j + 1).factorial * (n - j).factorial) := by
        rw [Nat.factorial_succ j]
        ring

private def genF (c_base : ℤ) (B : ℕ → ℕ) (n j : ℕ) : ℤ :=
  (-1) ^ n * ((2 * n).choose n : ℤ) * c_base ^ (n - j) * (n.choose j : ℤ) * (B j : ℤ)

private def genSeq (c_base : ℤ) (B : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), genF c_base B n j

private lemma recurrence_of_B (c_base a b : ℤ) (hc : c_base ≠ 0) (B : ℕ → ℕ) (B_ratio : ℤ → ℤ)
    (hB : ∀ j : ℕ, ((j : ℤ) + 1) ^ 2 * (B (j + 1) : ℤ) = B_ratio (j : ℤ) * (B j : ℤ))
    (hpoly : ∀ m j : ℤ,
      ((m + 2) ^ 3 - j ^ 3) * (4 * (2 * m + 3) * (2 * m + 1)) * (m + 2) * c_base ^ 2 +
      (2 * m + 3) * (a * (m + 1) ^ 2 + a * (m + 1) + b) * (2 * (2 * m + 1) * (m + 2)) * (m + 2 - j) * c_base +
      (a / 2) ^ 2 * (m + 1) * (4 * (m + 1) ^ 2 - 1) * (m + 2) * (m + 2 - j) * (m + 1 - j) +
      (4 * (2 * m + 3) * (2 * m + 1)) * (m + 2) * (m + 2 - j) * c_base * B_ratio j = 0)
    (m : ℕ) :
    ((m + 1 : ℤ) + 1) ^ 3 * genSeq c_base B (m + 2) =
      (2 * (m + 1 : ℤ) + 1) * (a * (m + 1 : ℤ) ^ 2 + a * (m + 1 : ℤ) + b) * genSeq c_base B (m + 1) -
      (a / 2) ^ 2 * (m + 1 : ℤ) * (4 * (m + 1 : ℤ) ^ 2 - 1) * genSeq c_base B m := by
  let G : ℕ → ℤ := fun j => -(j : ℤ) ^ 3 * genF c_base B (m + 2) j
  have hpoint : ∀ j ∈ Finset.range (m + 3),
      ((m + 1 : ℤ) + 1) ^ 3 * genF c_base B (m + 2) j -
      (2 * (m + 1 : ℤ) + 1) * (a * (m + 1 : ℤ) ^ 2 + a * (m + 1 : ℤ) + b) * genF c_base B (m + 1) j +
      (a / 2) ^ 2 * (m + 1 : ℤ) * (4 * (m + 1 : ℤ) ^ 2 - 1) * genF c_base B m j =
      G (j + 1) - G j := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hjm : j = m + 2
    · subst hjm
      simp only [G, genF, Nat.choose_eq_zero_of_lt (by omega : m + 1 < m + 2),
        Nat.choose_eq_zero_of_lt (by omega : m < m + 2),
        Nat.choose_eq_zero_of_lt (by omega : m + 2 < m + 3)]
      push_cast
      ring
    · have hjle : j ≤ m + 1 := by omega
      have hfactor : ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((m : ℤ) + 2 - j) * c_base ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hc
        · positivity
        · positivity
        · have : (j : ℤ) ≤ m + 1 := by exact_mod_cast hjle
          omega
      rw [← sub_eq_zero]
      apply mul_left_cancel₀ hfactor
      rw [mul_zero]
      have hc1 : ((m : ℤ) + 1) * ((2 * m + 2).choose (m + 1) : ℤ) =
          2 * (2 * (m : ℤ) + 1) * ((2 * m).choose m : ℤ) := by
        exact_mod_cast h_cb m
      have hc2 : ((m : ℤ) + 2) * ((2 * m + 4).choose (m + 2) : ℤ) =
          2 * (2 * (m : ℤ) + 3) * ((2 * m + 2).choose (m + 1) : ℤ) := by
        have := h_cb (m + 1)
        rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega, show 2 * (m + 1) = 2 * m + 2 by omega] at this
        exact_mod_cast this
      have hc12 : ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((2 * m + 4).choose (m + 2) : ℤ) =
          4 * (2 * (m : ℤ) + 3) * (2 * (m : ℤ) + 1) * ((2 * m).choose m : ℤ) := by
        calc
          ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((2 * m + 4).choose (m + 2) : ℤ)
              = ((m : ℤ) + 1) * (((m : ℤ) + 2) * ((2 * m + 4).choose (m + 2) : ℤ)) := by ring
          _ = ((m : ℤ) + 1) * (2 * (2 * (m : ℤ) + 3) * ((2 * m + 2).choose (m + 1) : ℤ)) := by rw [hc2]
          _ = 2 * (2 * (m : ℤ) + 3) * (((m : ℤ) + 1) * ((2 * m + 2).choose (m + 1) : ℤ)) := by ring
          _ = 2 * (2 * (m : ℤ) + 3) * (2 * (2 * (m : ℤ) + 1) * ((2 * m).choose m : ℤ)) := by rw [hc1]
          _ = 4 * (2 * (m : ℤ) + 3) * (2 * (m : ℤ) + 1) * ((2 * m).choose m : ℤ) := by ring
      have hch_top : ((m : ℤ) + 2 - j) * ((m + 2).choose j : ℤ) = ((m : ℤ) + 2) * ((m + 1).choose j : ℤ) := by
        have := h_choose_top (m + 1) j hjle
        have hZ := congrArg (Nat.cast : ℕ → ℤ) this
        push_cast [show j ≤ m + 2 by omega] at hZ
        exact hZ
      have hch_bot : ((m : ℤ) + 1) * (m.choose j : ℤ) = ((m : ℤ) + 1 - j) * ((m + 1).choose j : ℤ) :=
        h_choose_bot m j hjle
      have hch_next : ((j : ℤ) + 1) * ((m + 2).choose (j + 1) : ℤ) = ((m : ℤ) + 2) * ((m + 1).choose j : ℤ) := by
        exact_mod_cast h_choose_succ (m + 1) j hjle
      have hpow1 : c_base ^ (m + 2 - j) = c_base * c_base ^ (m + 1 - j) := by
        rw [show m + 2 - j = (m + 1 - j) + 1 by omega, pow_succ']
      have hpow2 : c_base ^ (m + 2 - (j + 1)) = c_base ^ (m + 1 - j) := by
        rw [show m + 2 - (j + 1) = m + 1 - j by omega]
      have hm_term : c_base * ((m : ℤ) + 1) * (c_base ^ (m - j) * (m.choose j : ℤ)) =
          c_base ^ (m + 1 - j) * ((m : ℤ) + 1 - j) * ((m + 1).choose j : ℤ) := by
        by_cases hjm1 : j = m + 1
        · subst hjm1
          simp
        · have hjle_m : j ≤ m := by omega
          have hp : c_base * c_base ^ (m - j) = c_base ^ (m + 1 - j) := by
            rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ']
          calc
            c_base * ((m : ℤ) + 1) * (c_base ^ (m - j) * (m.choose j : ℤ))
                = (c_base * c_base ^ (m - j)) * (((m : ℤ) + 1) * (m.choose j : ℤ)) := by ring
            _ = c_base ^ (m + 1 - j) * (((m : ℤ) + 1 - j) * ((m + 1).choose j : ℤ)) := by rw [hp, hch_bot]
            _ = c_base ^ (m + 1 - j) * ((m : ℤ) + 1 - j) * ((m + 1).choose j : ℤ) := by ring
      have hB_j := hB j
      have h2m4 : 2 * (m + 2) = 2 * m + 4 := by omega
      have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
      have hp1 : (-1 : ℤ) ^ (m + 2) = (-1 : ℤ) ^ m := by rw [pow_add]; norm_num
      have hp2 : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by rw [pow_succ]; ring
      have hT1 : ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((m : ℤ) + 2 - j) * c_base *
          ((((m + 1 : ℤ) + 1) ^ 3 - (j : ℤ) ^ 3) * genF c_base B (m + 2) j) =
          (-1 : ℤ) ^ m * c_base ^ (m + 1 - j) * ((2 * m).choose m : ℤ) * ((m + 1).choose j : ℤ) * (B j : ℤ) *
          (((m : ℤ) + 2) ^ 3 - (j : ℤ) ^ 3) * (4 * (2 * (m : ℤ) + 3) * (2 * (m : ℤ) + 1)) * ((m : ℤ) + 2) * c_base ^ 2 := by
        simp only [genF, h2m4, hp1, hpow1]
        calc
          ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((m : ℤ) + 2 - j) * c_base *
              ((((m + 1 : ℤ) + 1) ^ 3 - (j : ℤ) ^ 3) *
                ((-1 : ℤ) ^ m * ((2 * m + 4).choose (m + 2) : ℤ) * (c_base * c_base ^ (m + 1 - j)) *
                  ((m + 2).choose j : ℤ) * (B j : ℤ)))
              = (-1 : ℤ) ^ m * c_base ^ (m + 1 - j) * (B j : ℤ) *
                (((m : ℤ) + 2) ^ 3 - (j : ℤ) ^ 3) * c_base ^ 2 *
                (((m : ℤ) + 2) * ((m : ℤ) + 1) * ((2 * m + 4).choose (m + 2) : ℤ)) *
                (((m : ℤ) + 2 - j) * ((m + 2).choose j : ℤ)) := by ring
          _ = _ := by rw [hc12, hch_top]; ring
      have hT2 : ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((m : ℤ) + 2 - j) * c_base *
          (-(2 * (m + 1 : ℤ) + 1) * (a * (m + 1 : ℤ) ^ 2 + a * (m + 1 : ℤ) + b) * genF c_base B (m + 1) j) =
          (-1 : ℤ) ^ m * c_base ^ (m + 1 - j) * ((2 * m).choose m : ℤ) * ((m + 1).choose j : ℤ) * (B j : ℤ) *
          (2 * (m : ℤ) + 3) * (a * ((m : ℤ) + 1) ^ 2 + a * ((m : ℤ) + 1) + b) * (2 * (2 * (m : ℤ) + 1) * ((m : ℤ) + 2)) *
          ((m : ℤ) + 2 - j) * c_base := by
        simp only [genF, h2m2, hp2]
        calc
          ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((m : ℤ) + 2 - j) * c_base *
              (-(2 * ((m : ℤ) + 1) + 1) * (a * ((m : ℤ) + 1) ^ 2 + a * ((m : ℤ) + 1) + b) *
                (-(-1 : ℤ) ^ m * ((2 * m + 2).choose (m + 1) : ℤ) * c_base ^ (m + 1 - j) *
                  ((m + 1).choose j : ℤ) * (B j : ℤ)))
              = (-1 : ℤ) ^ m * c_base ^ (m + 1 - j) * ((m + 1).choose j : ℤ) * (B j : ℤ) *
                (2 * (m : ℤ) + 3) * (a * ((m : ℤ) + 1) ^ 2 + a * ((m : ℤ) + 1) + b) * ((m : ℤ) + 2) *
                ((m : ℤ) + 2 - j) * c_base * (((m : ℤ) + 1) * ((2 * m + 2).choose (m + 1) : ℤ)) := by ring
          _ = _ := by rw [hc1]; ring
      have hT3 : ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((m : ℤ) + 2 - j) * c_base *
          ((a / 2) ^ 2 * (m + 1 : ℤ) * (4 * (m + 1 : ℤ) ^ 2 - 1) * genF c_base B m j) =
          (-1 : ℤ) ^ m * c_base ^ (m + 1 - j) * ((2 * m).choose m : ℤ) * ((m + 1).choose j : ℤ) * (B j : ℤ) *
          (a / 2) ^ 2 * ((m : ℤ) + 1) * (4 * ((m : ℤ) + 1) ^ 2 - 1) * ((m : ℤ) + 2) * ((m : ℤ) + 2 - j) *
          ((m : ℤ) + 1 - j) := by
        simp only [genF]
        calc
          ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((m : ℤ) + 2 - j) * c_base *
              ((a / 2) ^ 2 * ((m : ℤ) + 1) * (4 * ((m : ℤ) + 1) ^ 2 - 1) *
                ((-1 : ℤ) ^ m * ((2 * m).choose m : ℤ) * c_base ^ (m - j) * (m.choose j : ℤ) * (B j : ℤ)))
              = (-1 : ℤ) ^ m * ((2 * m).choose m : ℤ) * (B j : ℤ) *
                (a / 2) ^ 2 * ((m : ℤ) + 1) * (4 * ((m : ℤ) + 1) ^ 2 - 1) * ((m : ℤ) + 2) * ((m : ℤ) + 2 - j) *
                (c_base * ((m : ℤ) + 1) * (c_base ^ (m - j) * (m.choose j : ℤ))) := by ring
          _ = _ := by rw [hm_term]; ring
      have hT4 : ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((m : ℤ) + 2 - j) * c_base *
          (((j : ℤ) + 1) ^ 3 * genF c_base B (m + 2) (j + 1)) =
          (-1 : ℤ) ^ m * c_base ^ (m + 1 - j) * ((2 * m).choose m : ℤ) * ((m + 1).choose j : ℤ) * (B j : ℤ) *
          (4 * (2 * (m : ℤ) + 3) * (2 * (m : ℤ) + 1)) * ((m : ℤ) + 2) * ((m : ℤ) + 2 - j) * c_base * B_ratio j := by
        simp only [genF, h2m4, hp1, hpow2]
        calc
          ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((m : ℤ) + 2 - j) * c_base *
              (((j : ℤ) + 1) ^ 3 *
                ((-1 : ℤ) ^ m * ((2 * m + 4).choose (m + 2) : ℤ) * c_base ^ (m + 1 - j) *
                  ((m + 2).choose (j + 1) : ℤ) * (B (j + 1) : ℤ)))
              = (-1 : ℤ) ^ m * c_base ^ (m + 1 - j) * ((m : ℤ) + 2 - j) * c_base *
                (((m : ℤ) + 2) * ((m : ℤ) + 1) * ((2 * m + 4).choose (m + 2) : ℤ)) *
                (((j : ℤ) + 1) * ((m + 2).choose (j + 1) : ℤ)) *
                (((j : ℤ) + 1) ^ 2 * (B (j + 1) : ℤ)) := by ring
          _ = _ := by rw [hc12, hch_next, hB_j]; ring
      have hcomb :
          ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((m : ℤ) + 2 - j) * c_base *
            (((m + 1 : ℤ) + 1) ^ 3 * genF c_base B (m + 2) j -
              (2 * (m + 1 : ℤ) + 1) * (a * (m + 1 : ℤ) ^ 2 + a * (m + 1 : ℤ) + b) * genF c_base B (m + 1) j +
              (a / 2) ^ 2 * (m + 1 : ℤ) * (4 * (m + 1 : ℤ) ^ 2 - 1) * genF c_base B m j -
              (G (j + 1) - G j)) =
          ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((m : ℤ) + 2 - j) * c_base *
            ((((m + 1 : ℤ) + 1) ^ 3 - (j : ℤ) ^ 3) * genF c_base B (m + 2) j) +
          ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((m : ℤ) + 2 - j) * c_base *
            (-(2 * (m + 1 : ℤ) + 1) * (a * (m + 1 : ℤ) ^ 2 + a * (m + 1 : ℤ) + b) * genF c_base B (m + 1) j) +
          ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((m : ℤ) + 2 - j) * c_base *
            ((a / 2) ^ 2 * (m + 1 : ℤ) * (4 * (m + 1 : ℤ) ^ 2 - 1) * genF c_base B m j) +
          ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((m : ℤ) + 2 - j) * c_base *
            (((j : ℤ) + 1) ^ 3 * genF c_base B (m + 2) (j + 1)) := by
        simp only [G]
        push_cast
        ring
      rw [hcomb, hT1, hT2, hT3, hT4]
      have hp := hpoly m j
      linear_combination ((-1 : ℤ) ^ m * c_base ^ (m + 1 - j) * ((2 * m).choose m : ℤ) * ((m + 1).choose j : ℤ) * (B j : ℤ)) * hp
  have hsum := Finset.sum_congr rfl hpoint
  rw [Finset.sum_range_sub G (m + 3)] at hsum
  have hG0 : G 0 = 0 := by simp [G]
  have hGtop : G (m + 3) = 0 := by simp [G, genF]
  rw [hG0, hGtop, sub_zero] at hsum
  have hs1 : ∑ j ∈ Finset.range (m + 3), ((m + 1 : ℤ) + 1) ^ 3 * genF c_base B (m + 2) j =
      ((m + 1 : ℤ) + 1) ^ 3 * genSeq c_base B (m + 2) := by
    rw [← Finset.mul_sum]; rfl
  have hs2 : ∑ j ∈ Finset.range (m + 3),
      (2 * (m + 1 : ℤ) + 1) * (a * (m + 1 : ℤ) ^ 2 + a * (m + 1 : ℤ) + b) * genF c_base B (m + 1) j =
      (2 * (m + 1 : ℤ) + 1) * (a * (m + 1 : ℤ) ^ 2 + a * (m + 1 : ℤ) + b) * genSeq c_base B (m + 1) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_range_succ]
    simp [genSeq, genF]
  have hs3 : ∑ j ∈ Finset.range (m + 3),
      (a / 2) ^ 2 * (m + 1 : ℤ) * (4 * (m + 1 : ℤ) ^ 2 - 1) * genF c_base B m j =
      (a / 2) ^ 2 * (m + 1 : ℤ) * (4 * (m + 1 : ℤ) ^ 2 - 1) * genSeq c_base B m := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp [genSeq, genF, Nat.choose_eq_zero_of_lt (by omega : m < m + 2)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs1, hs2, hs3] at hsum
  linarith

private lemma h_B_alpha (j : ℕ) :
    ((j : ℤ) + 1) ^ 2 * (((3 * (j + 1)).choose (j + 1) * (6 * (j + 1)).choose (3 * (j + 1)) : ℕ) : ℤ) =
      (12 * (6 * (j : ℤ) + 5) * (6 * (j : ℤ) + 1)) * (((3 * j).choose j * (6 * j).choose (3 * j) : ℕ) : ℤ) := by
  have hN : (j + 1) ^ 2 * ((3 * (j + 1)).choose (j + 1) * (6 * (j + 1)).choose (3 * (j + 1))) =
      12 * (6 * j + 5) * (6 * j + 1) * ((3 * j).choose j * (6 * j).choose (3 * j)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := 3 * j + 3) (k := j + 1) (by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (n := 6 * j + 6) (k := 3 * j + 3) (by omega)
    have h3 := Nat.choose_mul_factorial_mul_factorial (n := 3 * j) (k := j) (by omega)
    have h4 := Nat.choose_mul_factorial_mul_factorial (n := 6 * j) (k := 3 * j) (by omega)
    rw [show 3 * j + 3 - (j + 1) = 2 * j + 2 by omega] at h1
    rw [show 6 * j + 6 - (3 * j + 3) = 3 * j + 3 by omega] at h2
    rw [show 3 * j - j = 2 * j by omega] at h3
    rw [show 6 * j - 3 * j = 3 * j by omega] at h4
    have pos : 0 < (j + 1).factorial * (2 * j + 2).factorial * (3 * j + 3).factorial * (3 * j + 3).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [show 3 * (j + 1) = 3 * j + 3 by omega, show 6 * (j + 1) = 6 * j + 6 by omega]
    have lhs_eq : (j + 1) ^ 2 * ((3 * j + 3).choose (j + 1) * (6 * j + 6).choose (3 * j + 3)) *
        ((j + 1).factorial * (2 * j + 2).factorial * (3 * j + 3).factorial * (3 * j + 3).factorial) =
        (j + 1) ^ 2 * (3 * j + 3).factorial * (6 * j + 6).factorial := by
      calc
        _ = (j + 1) ^ 2 * ((3 * j + 3).choose (j + 1) * (j + 1).factorial * (2 * j + 2).factorial) *
            ((6 * j + 6).choose (3 * j + 3) * (3 * j + 3).factorial * (3 * j + 3).factorial) := by ring
        _ = (j + 1) ^ 2 * (3 * j + 3).factorial * (6 * j + 6).factorial := by rw [h1, h2]
    rw [lhs_eq]
    have f1 : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
    have f2 : (2 * j + 2).factorial = (2 * j + 2) * (2 * j + 1) * (2 * j).factorial := by
      rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
    have f3 : (3 * j + 3).factorial = (3 * j + 3) * (3 * j + 2) * (3 * j + 1) * (3 * j).factorial := by
      rw [show 3 * j + 3 = (3 * j + 2) + 1 by omega, Nat.factorial_succ,
          show 3 * j + 2 = (3 * j + 1) + 1 by omega, Nat.factorial_succ,
          show 3 * j + 1 = (3 * j) + 1 by omega, Nat.factorial_succ]; ring
    have f6 : (6 * j + 6).factorial = (6 * j + 6) * (6 * j + 5) * (6 * j + 4) * (6 * j + 3) * (6 * j + 2) * (6 * j + 1) * (6 * j).factorial := by
      rw [show 6 * j + 6 = (6 * j + 5) + 1 by omega, Nat.factorial_succ,
          show 6 * j + 5 = (6 * j + 4) + 1 by omega, Nat.factorial_succ,
          show 6 * j + 4 = (6 * j + 3) + 1 by omega, Nat.factorial_succ,
          show 6 * j + 3 = (6 * j + 2) + 1 by omega, Nat.factorial_succ,
          show 6 * j + 2 = (6 * j + 1) + 1 by omega, Nat.factorial_succ,
          show 6 * j + 1 = (6 * j) + 1 by omega, Nat.factorial_succ]; ring
    calc
      (j + 1) ^ 2 * (3 * j + 3).factorial * (6 * j + 6).factorial
          = 12 * (6 * j + 5) * (6 * j + 1) * ((j + 1) * (2 * j + 2) * (2 * j + 1) *
            ((3 * j + 3) * (3 * j + 2) * (3 * j + 1)) ^ 2) * (3 * j).factorial * (6 * j).factorial := by
            rw [f3, f6]; ring
      _ = 12 * (6 * j + 5) * (6 * j + 1) * ((j + 1) * (2 * j + 2) * (2 * j + 1) *
            ((3 * j + 3) * (3 * j + 2) * (3 * j + 1)) ^ 2) *
            ((3 * j).choose j * j.factorial * (2 * j).factorial) *
            ((6 * j).choose (3 * j) * (3 * j).factorial * (3 * j).factorial) := by rw [h3, h4]
      _ = 12 * (6 * j + 5) * (6 * j + 1) * ((3 * j).choose j * (6 * j).choose (3 * j)) *
            ((j + 1).factorial * (2 * j + 2).factorial * (3 * j + 3).factorial * (3 * j + 3).factorial) := by
            rw [f1, f2, f3]; ring
  exact_mod_cast hN

private lemma h_B_beta (j : ℕ) :
    ((j : ℤ) + 1) ^ 2 * (((2 * (j + 1)).choose (j + 1) * (4 * (j + 1)).choose (2 * (j + 1)) : ℕ) : ℤ) =
      (4 * (4 * (j : ℤ) + 3) * (4 * (j : ℤ) + 1)) * (((2 * j).choose j * (4 * j).choose (2 * j) : ℕ) : ℤ) := by
  have hN : (j + 1) ^ 2 * ((2 * (j + 1)).choose (j + 1) * (4 * (j + 1)).choose (2 * (j + 1))) =
      4 * (4 * j + 3) * (4 * j + 1) * ((2 * j).choose j * (4 * j).choose (2 * j)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * j + 2) (k := j + 1) (by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (n := 4 * j + 4) (k := 2 * j + 2) (by omega)
    have h3 := Nat.choose_mul_factorial_mul_factorial (n := 2 * j) (k := j) (by omega)
    have h4 := Nat.choose_mul_factorial_mul_factorial (n := 4 * j) (k := 2 * j) (by omega)
    rw [show 2 * j + 2 - (j + 1) = j + 1 by omega] at h1
    rw [show 4 * j + 4 - (2 * j + 2) = 2 * j + 2 by omega] at h2
    rw [show 2 * j - j = j by omega] at h3
    rw [show 4 * j - 2 * j = 2 * j by omega] at h4
    have pos : 0 < (j + 1).factorial * (j + 1).factorial * (2 * j + 2).factorial * (2 * j + 2).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, show 4 * (j + 1) = 4 * j + 4 by omega]
    have lhs_eq : (j + 1) ^ 2 * ((2 * j + 2).choose (j + 1) * (4 * j + 4).choose (2 * j + 2)) *
        ((j + 1).factorial * (j + 1).factorial * (2 * j + 2).factorial * (2 * j + 2).factorial) =
        (j + 1) ^ 2 * (2 * j + 2).factorial * (4 * j + 4).factorial := by
      calc
        _ = (j + 1) ^ 2 * ((2 * j + 2).choose (j + 1) * (j + 1).factorial * (j + 1).factorial) *
            ((4 * j + 4).choose (2 * j + 2) * (2 * j + 2).factorial * (2 * j + 2).factorial) := by ring
        _ = (j + 1) ^ 2 * (2 * j + 2).factorial * (4 * j + 4).factorial := by rw [h1, h2]
    rw [lhs_eq]
    have f1 : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
    have f2 : (2 * j + 2).factorial = (2 * j + 2) * (2 * j + 1) * (2 * j).factorial := by
      rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
    have f4 : (4 * j + 4).factorial = (4 * j + 4) * (4 * j + 3) * (4 * j + 2) * (4 * j + 1) * (4 * j).factorial := by
      rw [show 4 * j + 4 = (4 * j + 3) + 1 by omega, Nat.factorial_succ,
          show 4 * j + 3 = (4 * j + 2) + 1 by omega, Nat.factorial_succ,
          show 4 * j + 2 = (4 * j + 1) + 1 by omega, Nat.factorial_succ,
          show 4 * j + 1 = (4 * j) + 1 by omega, Nat.factorial_succ]; ring
    calc
      (j + 1) ^ 2 * (2 * j + 2).factorial * (4 * j + 4).factorial
          = 4 * (4 * j + 3) * (4 * j + 1) * ((j + 1) ^ 2 * ((2 * j + 2) * (2 * j + 1)) ^ 2) *
            (2 * j).factorial * (4 * j).factorial := by
            rw [f2, f4]; ring
      _ = 4 * (4 * j + 3) * (4 * j + 1) * ((j + 1) ^ 2 * ((2 * j + 2) * (2 * j + 1)) ^ 2) *
            ((2 * j).choose j * j.factorial * j.factorial) *
            ((4 * j).choose (2 * j) * (2 * j).factorial * (2 * j).factorial) := by rw [h3, h4]
      _ = 4 * (4 * j + 3) * (4 * j + 1) * ((2 * j).choose j * (4 * j).choose (2 * j)) *
            ((j + 1).factorial * (j + 1).factorial * (2 * j + 2).factorial * (2 * j + 2).factorial) := by
            rw [f1, f2]; ring
  exact_mod_cast hN

private lemma h_B_gamma (j : ℕ) :
    ((j : ℤ) + 1) ^ 2 * (((2 * (j + 1)).choose (j + 1) * (3 * (j + 1)).choose (j + 1) : ℕ) : ℤ) =
      (3 * (3 * (j : ℤ) + 2) * (3 * (j : ℤ) + 1)) * (((2 * j).choose j * (3 * j).choose j : ℕ) : ℤ) := by
  have hN : (j + 1) ^ 2 * ((2 * (j + 1)).choose (j + 1) * (3 * (j + 1)).choose (j + 1)) =
      3 * (3 * j + 2) * (3 * j + 1) * ((2 * j).choose j * (3 * j).choose j) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * j + 2) (k := j + 1) (by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (n := 3 * j + 3) (k := j + 1) (by omega)
    have h3 := Nat.choose_mul_factorial_mul_factorial (n := 2 * j) (k := j) (by omega)
    have h4 := Nat.choose_mul_factorial_mul_factorial (n := 3 * j) (k := j) (by omega)
    rw [show 2 * j + 2 - (j + 1) = j + 1 by omega] at h1
    rw [show 3 * j + 3 - (j + 1) = 2 * j + 2 by omega] at h2
    rw [show 2 * j - j = j by omega] at h3
    rw [show 3 * j - j = 2 * j by omega] at h4
    have pos : 0 < (j + 1).factorial * (j + 1).factorial * (j + 1).factorial * (2 * j + 2).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, show 3 * (j + 1) = 3 * j + 3 by omega]
    have lhs_eq : (j + 1) ^ 2 * ((2 * j + 2).choose (j + 1) * (3 * j + 3).choose (j + 1)) *
        ((j + 1).factorial * (j + 1).factorial * (j + 1).factorial * (2 * j + 2).factorial) =
        (j + 1) ^ 2 * (2 * j + 2).factorial * (3 * j + 3).factorial := by
      calc
        _ = (j + 1) ^ 2 * ((2 * j + 2).choose (j + 1) * (j + 1).factorial * (j + 1).factorial) *
            ((3 * j + 3).choose (j + 1) * (j + 1).factorial * (2 * j + 2).factorial) := by ring
        _ = (j + 1) ^ 2 * (2 * j + 2).factorial * (3 * j + 3).factorial := by rw [h1, h2]
    rw [lhs_eq]
    have f1 : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
    have f2 : (2 * j + 2).factorial = (2 * j + 2) * (2 * j + 1) * (2 * j).factorial := by
      rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
    have f3 : (3 * j + 3).factorial = (3 * j + 3) * (3 * j + 2) * (3 * j + 1) * (3 * j).factorial := by
      rw [show 3 * j + 3 = (3 * j + 2) + 1 by omega, Nat.factorial_succ,
          show 3 * j + 2 = (3 * j + 1) + 1 by omega, Nat.factorial_succ,
          show 3 * j + 1 = (3 * j) + 1 by omega, Nat.factorial_succ]; ring
    calc
      (j + 1) ^ 2 * (2 * j + 2).factorial * (3 * j + 3).factorial
          = 3 * (3 * j + 2) * (3 * j + 1) * ((j + 1) ^ 3 * (2 * j + 2) * (2 * j + 1)) *
            (2 * j).factorial * (3 * j).factorial := by
            rw [f2, f3]; ring
      _ = 3 * (3 * j + 2) * (3 * j + 1) * ((j + 1) ^ 3 * (2 * j + 2) * (2 * j + 1)) *
            ((2 * j).choose j * j.factorial * j.factorial) *
            ((3 * j).choose j * j.factorial * (2 * j).factorial) := by rw [h3, h4]
      _ = 3 * (3 * j + 2) * (3 * j + 1) * ((2 * j).choose j * (3 * j).choose j) *
            ((j + 1).factorial * (j + 1).factorial * (j + 1).factorial * (2 * j + 2).factorial) := by
            rw [f1, f2]; ring
  exact_mod_cast hN

private lemma h_B_delta (j : ℕ) :
    ((j : ℤ) + 1) ^ 2 * (((2 * (j + 1)).choose (j + 1) * (2 * (j + 1)).choose (j + 1) : ℕ) : ℤ) =
      (4 * (2 * (j : ℤ) + 1) * (2 * (j : ℤ) + 1)) * (((2 * j).choose j * (2 * j).choose j : ℕ) : ℤ) := by
  have hN := h_cb j
  have hZ : ((j : ℤ) + 1) * ((2 * j + 2).choose (j + 1) : ℤ) = 2 * (2 * (j : ℤ) + 1) * ((2 * j).choose j : ℤ) := by
    exact_mod_cast hN
  rw [show 2 * (j + 1) = 2 * j + 2 by omega]
  push_cast
  calc
    ((j : ℤ) + 1) ^ 2 * (((2 * j + 2).choose (j + 1) : ℤ) * ((2 * j + 2).choose (j + 1) : ℤ))
        = (((j : ℤ) + 1) * ((2 * j + 2).choose (j + 1) : ℤ)) *
          (((j : ℤ) + 1) * ((2 * j + 2).choose (j + 1) : ℤ)) := by ring
    _ = (2 * (2 * (j : ℤ) + 1) * ((2 * j).choose j : ℤ)) *
          (2 * (2 * (j : ℤ) + 1) * ((2 * j).choose j : ℤ)) := by rw [hZ]
    _ = 4 * (2 * (j : ℤ) + 1) * (2 * (j : ℤ) + 1) * (((2 * j).choose j : ℤ) * ((2 * j).choose j : ℤ)) := by ring

private lemma alpha_eq_genSeq (n : ℕ) :
    alpha n = genSeq (-432) (fun j => (3 * j).choose j * (6 * j).choose (3 * j)) n := by
  simp only [alpha, genSeq, genF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

private lemma beta_eq_genSeq (n : ℕ) :
    beta n = genSeq (-64) (fun j => (2 * j).choose j * (4 * j).choose (2 * j)) n := by
  simp only [beta, genSeq, genF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

private lemma gamma_eq_genSeq (n : ℕ) :
    gamma n = genSeq (-27) (fun j => (2 * j).choose j * (3 * j).choose j) n := by
  simp only [gamma, genSeq, genF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

private lemma delta_eq_genSeq (n : ℕ) :
    delta n = genSeq (-16) (fun j => (2 * j).choose j * (2 * j).choose j) n := by
  simp only [delta, genSeq, genF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

end OMA.Proof_mo_447826

theorem OMA.solution : type_of% @OMA.S_mo_447826.main := by
  intro n _
  cases n with
  | zero =>
    simp [OMA.S_mo_447826.alpha, OMA.S_mo_447826.beta,
      OMA.S_mo_447826.gamma, OMA.S_mo_447826.delta]
    decide
  | succ m =>
    have hα := OMA.Proof_mo_447826.recurrence_of_B (-432) 1728 744 (by norm_num)
      (fun j => (3 * j).choose j * (6 * j).choose (3 * j))
      (fun j => 12 * (6 * j + 5) * (6 * j + 1)) OMA.Proof_mo_447826.h_B_alpha (fun m j => by ring) m
    have hβ := OMA.Proof_mo_447826.recurrence_of_B (-64) 256 104 (by norm_num)
      (fun j => (2 * j).choose j * (4 * j).choose (2 * j))
      (fun j => 4 * (4 * j + 3) * (4 * j + 1)) OMA.Proof_mo_447826.h_B_beta (fun m j => by ring) m
    have hγ := OMA.Proof_mo_447826.recurrence_of_B (-27) 108 42 (by norm_num)
      (fun j => (2 * j).choose j * (3 * j).choose j)
      (fun j => 3 * (3 * j + 2) * (3 * j + 1)) OMA.Proof_mo_447826.h_B_gamma (fun m j => by ring) m
    have hδ := OMA.Proof_mo_447826.recurrence_of_B (-16) 64 24 (by norm_num)
      (fun j => (2 * j).choose j * (2 * j).choose j)
      (fun j => 4 * (2 * j + 1) * (2 * j + 1)) OMA.Proof_mo_447826.h_B_delta (fun m j => by ring) m
    simp only [← OMA.Proof_mo_447826.alpha_eq_genSeq, ← OMA.Proof_mo_447826.beta_eq_genSeq,
      ← OMA.Proof_mo_447826.gamma_eq_genSeq, ← OMA.Proof_mo_447826.delta_eq_genSeq] at hα hβ hγ hδ
    norm_num at hα hβ hγ hδ ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination hα
    · linear_combination hβ
    · linear_combination hγ
    · linear_combination hδ
