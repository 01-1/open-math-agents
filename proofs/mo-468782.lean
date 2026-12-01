import OMAStatements.S_mo_468782
import Mathlib

open MeasureTheory
open scoped Interval

theorem OMA.solution : type_of% @OMA.S_mo_468782.main := by
  intro N a g f L M hN ha hg hf hL hM hLip hBound
  have hf' := hf.continuous
  let t : ℕ → ℝ := fun n => a * n
  have ht : Monotone t := fun i j hij => mul_le_mul_of_nonneg_left (by exact_mod_cast hij) ha.le
  have ht0 : t 0 = 0 := by simp [t]
  have hstep (n : ℕ) : t (n+1) - t n = a := by simp [t, Nat.cast_add]; ring
  have hig (u v : ℝ) : IntervalIntegrable (fun x => g x * f x) volume u v :=
    (hg.mul hf').intervalIntegrable _ _
  let e : ℕ → ℝ := fun n => ∫ x in t n..t (n+1), g x * (f x - f (t (n+1)))
  have he (n : ℕ) : e n = (∫ x in t n..t (n+1), g x * f x) -
      f (t (n+1)) * (∫ x in t n..t (n+1), g x) := by
    have h2 : IntervalIntegrable (fun x => g x * f (t (n+1))) volume (t n) (t (n+1)) :=
      (hg.mul continuous_const).intervalIntegrable _ _
    simpa only [e, mul_sub, mul_comm (g _) (f (t (n+1))), intervalIntegral.integral_const_mul] using
      intervalIntegral.integral_sub (hig (t n) (t (n+1))) h2
  have htel (k : ℕ) : (∫ x in t 0..t k, g x * f x) -
      (∑ n ∈ Finset.range k, f (t (n+1)) * (∫ x in t n..t (n+1), g x)) =
        ∑ n ∈ Finset.range k, e n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hig (t 0) (t k)) (hig (t k) (t (k+1)))
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc
        (∫ x in t 0..t (k + 1), g x * f x) -
            ((∑ x ∈ Finset.range k, f (t (x + 1)) *
                (∫ x in t x..t (x + 1), g x)) +
              f (t (k + 1)) * (∫ x in t k..t (k + 1), g x)) =
            ((∫ x in t 0..t k, g x * f x) +
              (∫ x in t k..t (k + 1), g x * f x)) -
              ((∑ x ∈ Finset.range k, f (t (x + 1)) *
                (∫ x in t x..t (x + 1), g x)) +
              f (t (k + 1)) * (∫ x in t k..t (k + 1), g x)) := by rw [hadd]
        _ = ((∫ x in t 0..t k, g x * f x) -
              (∑ x ∈ Finset.range k, f (t (x + 1)) *
                (∫ x in t x..t (x + 1), g x))) +
              ((∫ x in t k..t (k + 1), g x * f x) -
                f (t (k + 1)) * (∫ x in t k..t (k + 1), g x)) := by ring
        _ = (∑ x ∈ Finset.range k, e x) + e k := by rw [ih, he]
  have herr (n : ℕ) (hn : n ∈ Finset.range N) : |e n| ≤ M * L * a * a := by
    have hnn : n+1 ≤ N := by simpa [Finset.mem_range, Nat.succ_le_iff] using hn
    have hab : t n ≤ t (n+1) := ht (Nat.le_succ n)
    have hleft : 0 ≤ t n := ht0 ▸ ht (Nat.zero_le n)
    have hright : t (n+1) ≤ t N := ht hnn
    have hend : t (n+1) ∈ Set.Icc 0 (a * N) := ⟨hleft.trans hab, hright⟩
    have hb (x : ℝ) (hx : x ∈ Set.Icc (t n) (t (n+1))) :
        ‖g x * (f x - f (t (n+1)))‖ ≤ M * L * a := by
      have hx' : x ∈ Set.Icc 0 (a * N) := ⟨hleft.trans hx.1, hx.2.trans hright⟩
      have hd : |x - t (n+1)| ≤ a := by
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2), ← hstep n]
        linarith [hx.1]
      rw [Real.norm_eq_abs, abs_mul]
      calc
        _ ≤ M * (L * |x - t (n+1)|) :=
          mul_le_mul (hBound x hx') (hLip x hx' _ hend) (abs_nonneg _) hM
        _ ≤ M * L * a := by rw [mul_assoc]; gcongr
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => g x * (f x - f (t (n+1))))
      (a := t n) (b := t (n+1)) (C := M * L * a)
      (fun x hx => by
        rw [Set.uIoc_of_le hab] at hx
        exact hb x ⟨hx.1.le, hx.2⟩)
    simpa [e, Real.norm_eq_abs, hstep, abs_of_pos ha] using h
  change |(∫ x in (0 : ℝ)..t N, g x * f x) - _| ≤ _
  rw [← ht0]
  change |(∫ x in t 0..t N, g x * f x) -
    (∑ n ∈ Finset.range N, f (t (n+1)) * (∫ x in t n..t (n+1), g x))| ≤ _
  rw [htel]
  calc
    _ ≤ ∑ n ∈ Finset.range N, |e n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.range N, M * L * a * a := Finset.sum_le_sum herr
    _ = _ := by simp; ring
