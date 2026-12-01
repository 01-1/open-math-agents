import OMAStatements.S_mo_272771

open Filter Set

namespace OMA.X_mo_272771

private lemma convex_shifted (k : ℕ) {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hbound : 2 * (k : ℝ) ≤ a * B) :
    ConvexOn ℝ (Ici 0) (fun x : ℝ => Real.exp (-a*x) * (x+B)^k) := by
  let e (x : ℝ) := Real.exp (-a*x)
  let p (j : ℕ) (x : ℝ) := (x+B)^j
  have he (x : ℝ) : HasDerivAt e (-a*e x) x := by
    simpa [e, mul_comm] using (((hasDerivAt_id x).const_mul (-a)).exp)
  have hp (j : ℕ) (x : ℝ) :
      HasDerivAt (p j) ((j : ℝ) * p (j-1) x) x := by
    simpa [p] using (((hasDerivAt_id x).add_const B).fun_pow j)
  have hd (j : ℕ) (x : ℝ) :
      HasDerivAt (fun x => e x * p j x)
        ((j : ℝ) * (e x * p (j-1) x) - a*(e x * p j x)) x := by
    convert (he x).mul (hp j x) using 1 <;> first | rfl | ring
  have hd' : deriv (fun x => e x * p k x) =
      fun x => (k : ℝ) * (e x * p (k-1) x) - a*(e x * p k x) :=
    funext fun x => (hd k x).deriv
  have hdd (x : ℝ) : HasDerivAt (deriv (fun x => e x * p k x))
      (e x * ((k : ℝ) * ((k-1 : ℕ) : ℝ) * p (k-1-1) x -
        2*a*(k : ℝ)*p (k-1) x + a^2 * p k x)) x := by
    rw [hd']
    convert ((hd (k-1) x).const_mul (k : ℝ)).sub ((hd k x).const_mul a) using 1 <;> first | rfl | ring
  change ConvexOn ℝ (Ici 0) (fun x => e x * p k x)
  apply convexOn_of_deriv2_nonneg' (convex_Ici 0)
    (fun x _ => (hd k x).differentiableAt.differentiableWithinAt)
    (fun x _ => (hdd x).differentiableAt.differentiableWithinAt)
  intro x hx
  have hx₀ : 0 ≤ x := hx
  change 0 ≤ deriv (deriv (fun x => e x * p k x)) x
  rw [(hdd x).deriv]
  have hne : 0 ≤ e x := Real.exp_nonneg _
  refine mul_nonneg hne ?_
  have hsum : 0 ≤ (k : ℝ) * ((k-1 : ℕ) : ℝ) * p (k-1-1) x := by
    dsimp [p]
    positivity
  have hmain : 0 ≤ a^2 * p k x - 2*a*(k : ℝ)*p (k-1) x := by
    cases k with
    | zero => simp [p, sq_nonneg]
    | succ k =>
      have hsmall : 0 ≤ a * (a*(x+B) - 2*(↑(k+1) : ℝ)) := by
        apply mul_nonneg ha.le
        nlinarith
      have hh := mul_nonneg hsmall (show 0 ≤ p k x from pow_nonneg (by linarith) _)
      simp only [p, Nat.add_sub_cancel, pow_succ] at hh ⊢
      nlinarith
  linarith

private lemma sum_choose_bounds (k n : ℕ) {B : ℝ} (hB : 0 < B) :
    (n+B)^k ≤ ((2*(k : ℝ)+B)^k + (2+B)^k * (k.factorial : ℝ) + 1) *
      ∑ i ∈ Finset.range (k+1), (n.choose i : ℝ) := by
  let C := (2*(k : ℝ)+B)^k + (2+B)^k * (k.factorial : ℝ) + 1
  let S := ∑ i ∈ Finset.range (k+1), (n.choose i : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hS : 1 ≤ S := by
    have h := Finset.single_le_sum
      (f := fun i => (n.choose i : ℝ)) (fun i _ => by positivity)
      (show 0 ∈ Finset.range (k+1) by simp)
    simpa [S] using h
  change (n+B)^k ≤ C*S
  by_cases hsmall : n ≤ 2*k
  · have hs : (n : ℝ) ≤ 2*(k : ℝ) := by exact_mod_cast hsmall
    calc
      (n+B)^k ≤ (2*(k : ℝ)+B)^k := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ C := by
        dsimp [C]
        linarith [show 0 ≤ (2+B)^k * (k.factorial : ℝ) by positivity]
      _ ≤ C*S := le_mul_of_one_le_right hC hS
  · let t : ℕ := n+1-k
    have ht : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by dsimp [t]; omega)
    have hn : (n : ℝ) ≤ 2*(t : ℝ) := by exact_mod_cast (show n ≤ 2*t by dsimp [t]; omega)
    have hbt : B ≤ B * (t : ℝ) := le_mul_of_one_le_right hB.le ht
    have hpow : (n+B)^k ≤ ((2+B)*(t : ℝ))^k :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hchoose : (t : ℝ)^k ≤ (n.choose k : ℝ) * k.factorial :=
      (div_le_iff₀ hf).mp (by simpa [t] using (Nat.pow_le_choose (α := ℝ) k n))
    have hsum : (n.choose k : ℝ) ≤ S := Finset.single_le_sum
      (f := fun i => (n.choose i : ℝ)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self _))
    calc
      (n+B)^k ≤ ((2+B)*(t : ℝ))^k := hpow
      _ ≤ (2+B)^k * ((n.choose k : ℝ) * k.factorial) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hchoose (by positivity)
      _ = ((2+B)^k * k.factorial) * (n.choose k : ℝ) := by ring
      _ ≤ C * S := by
        apply mul_le_mul _ hsum (by positivity) hC
        dsimp [C]
        linarith [show 0 ≤ (2*(k : ℝ)+B)^k by positivity]

end OMA.X_mo_272771

open OMA.X_mo_272771

theorem OMA.solution : type_of% @OMA.S_mo_272771.main := by
  intro k
  let a := Real.log 2
  have ha : 0 < a := Real.log_pos (by norm_num)
  let B := (2*(k : ℝ)+1)/a
  have hB : 0 < B := by dsimp [B]; positivity
  have hb : 2 * (k : ℝ) ≤ a*B := by
    rw [show a*B = 2*(k : ℝ)+1 by dsimp [B]; field_simp]
    linarith
  let C := (2*(k : ℝ)+B)^k + (2+B)^k * (k.factorial : ℝ) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let f (x : ℝ) := Real.exp (-a*x) * (x+B)^k
  have he (x : ℝ) : (2 : ℝ)^(-x) = Real.exp (-a*x) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    dsimp [a]
    ring
  refine ⟨fun x => C⁻¹ * f x,
    (convex_shifted k ha hB hb).smul (inv_nonneg.mpr hC.le), ?_, C⁻¹, inv_pos.mpr hC, ?_⟩
  · intro n
    rw [he]
    have h := sum_choose_bounds k n hB
    change (n+B)^k ≤ C * _ at h
    have h' : C⁻¹ * ((n+B)^k) ≤ _ := (inv_mul_le_iff₀ hC).mpr h
    unfold f
    linear_combination
      (norm := ring_nf) (Real.exp (-a*(n : ℝ))) * h' <;> positivity
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [he]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (by linarith) _) (Real.exp_nonneg _))
      (inv_nonneg.mpr hC.le)
