import OMAStatements.S_oeis_a264866

/-!
A264866: infinitely many primes `p = 2^x + y` with `y < 2^x` such that no shift
`2^(x+a) + (y-a)` with `0 < a ≤ y` is prime.

Start from any prime `P > N`, written `P = 2^x + y` with `x = log₂ P`. Among the shifts
`a ≤ y` for which `2^(x+a) + (y-a)` is prime (the shift `0` is one) take the largest, `a₀`.
The prime `2^(x+a₀) + (y-a₀)` is at least `P`, and it admits no further prime shift, because a
further shift by `b` would be the shift `a₀ + b` of `P`, contradicting maximality.
-/

namespace OMA.A264866

lemma shift_ge (x y a : ℕ) (ha : a ≤ y) : 2 ^ x + y ≤ 2 ^ (x + a) + (y - a) := by
  have h1 : a < 2 ^ a := Nat.lt_two_pow_self
  have h2 : 1 ≤ 2 ^ x := Nat.one_le_two_pow
  have h3 : 2 ^ (x + a) = 2 ^ x * 2 ^ a := pow_add 2 x a
  have h4 : 2 ^ x * (a + 1) ≤ 2 ^ x * 2 ^ a := Nat.mul_le_mul_left _ h1
  have h5 : a + 1 ≤ 2 ^ x * (a + 1) := Nat.le_mul_of_pos_left _ h2
  have h6 : 2 ^ x * (a + 1) = 2 ^ x * a + 2 ^ x := by ring
  have h7 : a ≤ 2 ^ x * a := Nat.le_mul_of_pos_left _ h2
  omega

end OMA.A264866

theorem OMA.solution : type_of% @OMA.S_oeis_a264866.main := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨P, hPN, hP⟩ := Nat.exists_infinite_primes (N + 1)
  set x := Nat.log 2 P with hx
  set y := P - 2 ^ x with hy
  have hle : 2 ^ x ≤ P := Nat.pow_log_le_self 2 hP.ne_zero
  have hlt : P < 2 ^ (x + 1) := Nat.lt_pow_succ_log_self (by norm_num) P
  have hPxy : 2 ^ x + y = P := by omega
  have hyx : y < 2 ^ x := by
    have : 2 ^ (x + 1) = 2 * 2 ^ x := by ring
    omega
  classical
  let T : Finset ℕ := (Finset.range (y + 1)).filter (fun a => (2 ^ (x + a) + (y - a)).Prime)
  have h0T : 0 ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by simpa [hPxy] using hP⟩
  have hne : T.Nonempty := ⟨0, h0T⟩
  set a₀ := T.max' hne with ha₀
  have ha₀T : a₀ ∈ T := Finset.max'_mem T hne
  have ha₀y : a₀ ≤ y := by
    have := (Finset.mem_filter.mp ha₀T).1
    simp only [Finset.mem_range] at this
    omega
  have ha₀p : (2 ^ (x + a₀) + (y - a₀)).Prime := (Finset.mem_filter.mp ha₀T).2
  refine ⟨2 ^ (x + a₀) + (y - a₀), ⟨ha₀p, x + a₀, y - a₀, rfl, ?_, ?_⟩, ?_⟩
  · have h1 : 2 ^ x ≤ 2 ^ (x + a₀) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · intro b hb hby hprime
    have hmem : a₀ + b ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have e1 : x + (a₀ + b) = x + a₀ + b := by ring
      have e2 : y - (a₀ + b) = y - a₀ - b := by omega
      rw [e1, e2]
      exact hprime
    have := Finset.le_max' T (a₀ + b) hmem
    omega
  · have := OMA.A264866.shift_ge x y a₀ ha₀y
    omega
