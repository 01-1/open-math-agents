import OMAStatements.S_mo_262924

open Filter OMA.S_mo_262924
open scoped Topology

private theorem natural_power_le (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    x^n ≤ (n.factorial : ℝ)*Real.exp x := by
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [mul_comm]
  exact (div_le_iff₀ hn).mp (Real.pow_div_factorial_le_exp x hx n)

private theorem integer_power_le (A : ℝ) (hA : 0 < A) (k : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → x^k ≤ C*Real.exp (x+A/x) := by
  cases k with
  | ofNat n =>
    refine ⟨n.factorial, by exact_mod_cast Nat.factorial_pos n, ?_⟩
    intro x hx
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact (natural_power_le x hx.le n).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_add_of_nonneg_right (div_nonneg hA.le hx.le)))
        (Nat.cast_nonneg _))
  | negSucc n =>
    let m := n+1
    let C := (m.factorial : ℝ)/A^m
    have hC : 0 < C := by dsimp [C]; exact div_pos (by exact_mod_cast Nat.factorial_pos m) (pow_pos hA _)
    refine ⟨C, hC, ?_⟩
    intro x hx
    have he : x^(Int.negSucc n) * A^m = (A/x)^m := by
      rw [zpow_negSucc, div_pow, div_eq_mul_inv]
      exact mul_comm _ _
    calc
      x^(Int.negSucc n) ≤ C*Real.exp (A/x) := by
        unfold C
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ (pow_pos hA _)).mpr (he.trans_le (natural_power_le _ (div_nonneg hA.le hx.le) m))
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (le_add_of_nonneg_left hx.le)) hC.le

private theorem pair_gap (A B x : ℝ) (hA : 0 < A) (hx : 0 < x) :
    2*B ≤ A/x+(B^2/A)*x := by
  have he : A/x+(B^2/A)*x-2*B = (B*x-A)^2/(A*x) := by
    field_simp [hA.ne', hx.ne']
    ring
  have h := div_nonneg (sq_nonneg (B*x-A)) (mul_nonneg hA.le hx.le)
  linarith only [he, h]

theorem OMA.solution : type_of% @OMA.S_mo_262924.main := by
  intro a ε D ha hε hD k
  let A := a/2
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨C, hC, hgrowth⟩ := integer_power_le A hA k
  let B := D*C/ε+1
  have hB : 0 < B := by dsimp [B]; positivity
  let L := B^2/A+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hDC : D*C ≤ ε*Real.exp (2*B) := by
    rw [mul_comm ε]
    apply (div_le_iff₀ hε).mp
    refine le_trans ?_ (Real.add_one_le_exp (2*B))
    dsimp [B]
    linarith [div_nonneg (show 0 ≤ D*C by positivity) hε.le]
  have heq (x : ℝ) (hx : 0 < x) :
      Real.exp (a/x)*signal a D L k x / x^k = D*Real.exp (-L*x) := by
    have hz : x^k ≠ 0 := zpow_ne_zero _ hx.ne'
    unfold signal
    calc
      _ = D * (Real.exp (a/x) * Real.exp (-a/x-L*x)) := by field_simp [hz]
      _ = _ := by
        rw [← Real.exp_add]
        congr 2
        ring
  refine ⟨L,hL,?_,?_⟩
  · intro x hx
    refine ⟨by unfold signal; positivity, ?_, heq x hx⟩
    have hp : (0 : ℝ) ≤ D*Real.exp (-a/x-L*x) := by positivity
    have h₁ := mul_le_mul_of_nonneg_left (hgrowth x hx) hp
    have hE (h : ℝ) : Real.exp h * Real.exp (-h) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      signal a D L k x ≤ D*C*Real.exp (-(A/x+(B^2/A)*x)) := by
        unfold signal
        calc
          _ ≤ (D*Real.exp (-a/x-L*x))*(C*Real.exp (x+A/x)) := by
            simpa only [mul_assoc, mul_comm, mul_left_comm] using h₁
          _ = _ := by
            rw [show (D*Real.exp (-a/x-L*x))*(C*Real.exp (x+A/x)) =
              D*C*(Real.exp (-a/x-L*x)*Real.exp (x+A/x)) by ring,
              ← Real.exp_add]
            congr 2
            dsimp [L,A]
            ring
      _ ≤ D*C*Real.exp (-(2*B)) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (pair_gap A B x hA hx))) (by positivity)
      _ ≤ (ε*Real.exp (2*B))*Real.exp (-(2*B)) := mul_le_mul_of_nonneg_right hDC (Real.exp_pos _).le
      _ = ε := by rw [mul_assoc, hE, mul_one]
  · have hc : Continuous (fun x : ℝ => D*Real.exp (-L*x)) := by fun_prop
    have hlim : Tendsto (fun x : ℝ => D*Real.exp (-L*x)) (𝓝[>] 0) (𝓝 D) := by
      have h : ContinuousWithinAt (fun x : ℝ => D*Real.exp (-L*x)) (Set.Ioi 0) 0 :=
        hc.continuousAt.continuousWithinAt
      simpa [ContinuousWithinAt] using h
    refine Tendsto.congr' ?_ hlim
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with x hx
    exact (heq x hx).symm

