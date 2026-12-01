import OMAStatements.S_mo_476959

open OMA.S_mo_476959 Matrix
open scoped BigOperators Matrix

private theorem gram_residual (k n : ℕ) (s : ℕ → ℝ) (v : Fin k → ℝ) :
    let X := lagWindows s k n;
    let C := X * Xᵀ;
    v ⬝ᵥ (C *ᵥ v) = ∑ j : Fin n, (∑ i : Fin k, v i * s (i.val+j.val))^2 ∧
      (C *ᵥ v = 0 ↔ ∀ j : Fin n, (∑ i : Fin k, v i * s (i.val+j.val)) = 0) := by
  dsimp only
  let X := lagWindows s k n
  let u := Xᵀ *ᵥ v
  have hu (j : Fin n) : u j = ∑ i : Fin k, v i * s (i.val+j.val) := by
    simp [u, X, lagWindows, mulVec, dotProduct, mul_comm]
  have htrans : v ᵥ* X = u := by
    conv_lhs => rw [← transpose_transpose X, vecMul_transpose]
  change v ⬝ᵥ ((X * Xᵀ) *ᵥ v) = _ ∧ (((X * Xᵀ) *ᵥ v = 0) ↔ _)
  rw [← mulVec_mulVec, dotProduct_mulVec, htrans]
  change u ⬝ᵥ u = _ ∧ ((X *ᵥ u = 0) ↔ _)
  constructor
  · simp only [dotProduct, hu, pow_two]
  · constructor
    · intro h j
      have hh := congrArg (fun w => v ⬝ᵥ w) h
      rw [dotProduct_mulVec, htrans, dotProduct_zero] at hh
      have hz : u = 0 := dotProduct_self_eq_zero.mp hh
      rw [← hu, hz]
      rfl
    · intro hz
      have h : u = 0 := funext (fun j => (hu j).trans (hz j))
      simp [h]

private theorem same_window_gram :
    ∃ x y : ℕ → ℝ,
      lagWindows x 2 5 * (lagWindows x 2 5)ᵀ = lagWindows y 2 5 * (lagWindows y 2 5)ᵀ ∧
      (∑ t : Fin 4, x t.val * x (t.val+2)) ≠ ∑ t : Fin 4, y t.val * y (t.val+2) := by
  let x (t : ℕ) : ℝ := if t = 1 ∨ t = 3 then 1 else 0
  let y (t : ℕ) : ℝ := if t = 1 ∨ t = 4 then 1 else 0
  refine ⟨x,y,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [lagWindows, Matrix.mul_apply, Fin.sum_univ_succ, x, y]
  · norm_num [Fin.sum_univ_succ, x, y]

section

variable {d : ℕ}

private def toggle (i : Fin d) (p : Sample d) : Sample d :=
  (p.1, fun j => if j = i then !p.2 j else p.2 j)

private theorem toggle_twice (i : Fin d) (p : Sample d) : toggle i (toggle i p) = p := by
  apply Prod.ext
  · rfl
  · funext j
    by_cases h : j = i <;> simp [toggle, h]

private theorem average_antisymmetric (i : Fin d) (f : Sample d → ℝ)
    (h : ∀ p, f (toggle i p) = -f p) : average f = 0 := by
  let e : Sample d ≃ Sample d := ⟨toggle i, toggle i, toggle_twice i, toggle_twice i⟩
  have ht := Equiv.sum_comp e f
  change (∑ p, f (toggle i p)) = (∑ p, f p) at ht
  simp only [h, Finset.sum_neg_distrib] at ht
  have hsum : (∑ p, f p) = 0 := by linarith
  simp [average, hsum]

private theorem sign_toggle (i : Fin d) (p : Sample d) :
    signValue (toggle i p) i = -signValue p i := by
  cases h : p.2 i <;> simp [toggle, signValue,h]

private theorem sign_other (i j : Fin d) (h : j ≠ i) (p : Sample d) :
    signValue (toggle i p) j = signValue p j := by
  simp [toggle, signValue, h]

private theorem sign_sq (p : Sample d) (i : Fin d) : (signValue p i)^2 = 1 := by
  unfold signValue
  split <;> norm_num

private theorem average_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    average (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [average, h, nsmul_eq_mul]

private theorem mean_amplitude (k : ℕ) (h : 0 < k) :
    average (fun p : Sample d => (amplitude p.1)^k) = (Real.sqrt 2)^k / 2 := by
  let N := Fintype.card (Fin d → Bool)
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold average
  rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.sum_bool, amplitude,
    Bool.false_eq_true, if_false, if_true, zero_pow h.ne', mul_zero, add_zero, Nat.cast_ofNat]
  change (N : ℝ) * (Real.sqrt 2)^k / (2 * N) = _
  field_simp [hn]

private theorem moment_counterexample (i j : Fin d) :
    average (fun p : Sample d => signValue p i) = 0 ∧
    average (fun p : Sample d => scaledSign p i) = 0 ∧
    average (fun p : Sample d => signValue p i * signValue p j) = (if i=j then 1 else 0) ∧
    average (fun p : Sample d => scaledSign p i * scaledSign p j) = (if i=j then 1 else 0) ∧
    average (fun p : Sample d => (signValue p i)^2 * (signValue p j)^2) = 1 ∧
    average (fun p : Sample d => (scaledSign p i)^2 * (scaledSign p j)^2) = 2 := by
  have hscaled (p : Sample d) (l : Fin d) :
      (scaledSign p l)^2 = (amplitude p.1)^2 := by
    rw [scaledSign, mul_pow, sign_sq, mul_one]
  refine ⟨average_antisymmetric i (fun p => signValue p i) (sign_toggle i), ?_, ?_, ?_, ?_, ?_⟩
  · apply average_antisymmetric i
    intro p
    change amplitude p.1 * signValue (toggle i p) i =
      -(amplitude p.1 * signValue p i)
    rw [sign_toggle, mul_neg]
  · by_cases he : i=j
    · subst j
      rw [if_pos rfl]
      simpa only [← pow_two, sign_sq] using
        (average_const (α := Sample d) (1 : ℝ))
    · rw [if_neg he]
      apply average_antisymmetric i
      intro p
      simp only [sign_toggle, sign_other i j (Ne.symm he), neg_mul]
  · by_cases he : i=j
    · subst j
      rw [if_pos rfl]
      simpa only [← pow_two, hscaled, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        div_self (by norm_num : (2 : ℝ) ≠ 0)] using (mean_amplitude (d := d) 2 (by decide))
    · rw [if_neg he]
      apply average_antisymmetric i
      intro p
      change amplitude p.1 * signValue (toggle i p) i *
        (amplitude p.1 * signValue (toggle i p) j) =
        -(amplitude p.1 * signValue p i * (amplitude p.1 * signValue p j))
      rw [sign_toggle, sign_other i j (Ne.symm he), mul_neg, neg_mul]
  · simpa only [sign_sq, one_mul] using (average_const (α := Sample d) (1 : ℝ))
  · have hh (p : Sample d) : (scaledSign p i)^2 * (scaledSign p j)^2 = (amplitude p.1)^4 := by
      rw [hscaled, hscaled, ← pow_add]
    simp_rw [hh]
    rw [mean_amplitude (d := d) 4 (by decide)]
    have hfour : (Real.sqrt 2)^4 = 4 := by
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    norm_num [hfour]

end

theorem OMA.solution : type_of% @OMA.S_mo_476959.main := by
  exact ⟨gram_residual, same_window_gram, fun _ => moment_counterexample⟩
