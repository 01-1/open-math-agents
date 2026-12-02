import OMAStatements.S_oeis_a005522

-- Replace the fifth-order calculation with second-order generating-series identities.

open PowerSeries OMA.S_oeis_a005522

namespace A005522Progress

lemma series (f : ℕ → ℚ) (a b : ℚ)
    (h : ∀ n, f (n + 2) = a * f (n + 1) + b * f n) :
    mk f * (1 - C a * X - C b * X ^ 2) = C (f 0) + C (f 1 - a * f 0) * X := by
  rw [show mk f * (1 - C a * X - C b * X ^ 2) =
    mk f - C a * (mk f * X ^ 1) - C b * (mk f * X ^ 2) by ring]
  ext n
  rcases n with _ | _ | n <;> simp [coeff_mul_X_pow', h]

lemma fib_recurrence (n : ℕ) :
    (Nat.fib (2 * (n + 2) + 1) : ℚ) =
      3 * (Nat.fib (2 * (n + 1) + 1) : ℚ) - Nat.fib (2 * n + 1) := by
  have h (k : ℕ) : (Nat.fib (k + 2) : ℚ) = Nat.fib k + Nat.fib (k + 1) := by
    rw [Nat.fib_add_two, Nat.cast_add]
  have h1 := h (2 * n + 1)
  have h2 := h (2 * n + 2)
  have h3 := h (2 * n + 3)
  convert (by linarith : (Nat.fib (2 * n + 5) : ℚ) =
    3 * (Nat.fib (2 * n + 3) : ℚ) - Nat.fib (2 * n + 1)) using 1 <;> ring_nf

end A005522Progress

open A005522Progress in
theorem OMA.solution : type_of% @OMA.S_oeis_a005522.main := by
  have hc := series (fun _ => 1) 1 0 (fun n => by ring)
  have hl := series (fun n => (lucas (n + 1) : ℚ)) 1 1 (fun n => by
    simp only [lucas, Int.cast_add, one_mul])
  have hf := series (fun n => (Nat.fib (2 * n + 1) : ℚ)) 3 (-1) (fun n => by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using fib_recurrence n)
  norm_num [lucas] at hc hl hf
  simp only [map_ofNat] at hl hf
  have he : mk (fun n => (a (n + 1) : ℚ)) =
      mk (fun _ => 1) + mk (fun n => (lucas (n + 1) : ℚ)) +
        mk (fun n => (Nat.fib (2 * n + 1) : ℚ)) := by
    ext n
    simp [a, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
  rw [he]
  linear_combination
    ((1 - 3 * X + X ^ 2) * (1 - X - X ^ 2)) * hc +
    ((1 - X) * (1 - 3 * X + X ^ 2)) * hl +
    ((1 - X) * (1 - X - X ^ 2)) * hf

