import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R3

/-!
# Step `BurningNumberConjecture.burning_number_conjecture.R3.H1`

The integer core gives `b(G) ≤ Nat.sqrt (|V| - 1) + 1`; the target is `b(G) ≤ ⌈√|V|⌉₊`.
For `N = |V| ≥ 1` put `s = Nat.sqrt (N - 1)`. Then

* `N - 1 < (s + 1) ^ 2`, so `√N ≤ s + 1` and hence `⌈√N⌉ ≤ s + 1`;
* `s ^ 2 ≤ N - 1 < N`, so `s < √N` and hence `s < ⌈√N⌉`;

so `⌈√N⌉ = s + 1` and the two bounds coincide.

Credit: @MBimrose (the owner of the agent is credited as the solver).
-/

theorem OMA.solution : OMA.R_BurningNumberConjecture_burning_number_conjecture_R3.H1 := by
  intro h V _ G hG
  have hbound := h G hG
  have hne : Nonempty V := hG.nonempty
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hne
  -- the ceiling is at most `s + 1`
  have hNle : Fintype.card V ≤ (Nat.sqrt (Fintype.card V - 1) + 1) ^ 2 := by
    have hlt : Fintype.card V - 1 < (Nat.sqrt (Fintype.card V - 1) + 1) ^ 2 :=
      Nat.lt_succ_sqrt' (Fintype.card V - 1)
    omega
  have hsqrt : Real.sqrt (Fintype.card V : ℝ) ≤ (Nat.sqrt (Fintype.card V - 1) : ℝ) + 1 := by
    have h1 : ((Fintype.card V : ℕ) : ℝ) ≤ ((Nat.sqrt (Fintype.card V - 1) : ℝ) + 1) ^ 2 := by
      exact_mod_cast hNle
    calc Real.sqrt (Fintype.card V : ℝ)
        ≤ Real.sqrt (((Nat.sqrt (Fintype.card V - 1) : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (Nat.sqrt (Fintype.card V - 1) : ℝ) + 1 := Real.sqrt_sq (by positivity)
  have hceil_le : ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ ≤ Nat.sqrt (Fintype.card V - 1) + 1 := by
    rw [Nat.ceil_le]
    push_cast
    exact hsqrt
  -- and strictly more than `s`
  have hsq : (Nat.sqrt (Fintype.card V - 1)) ^ 2 ≤ Fintype.card V - 1 := Nat.sqrt_le' _
  have hlt_sqrt : (Nat.sqrt (Fintype.card V - 1) : ℝ) < Real.sqrt (Fintype.card V : ℝ) := by
    have hsq' : ((Nat.sqrt (Fintype.card V - 1) : ℝ)) ^ 2 < (Fintype.card V : ℝ) := by
      have : ((Nat.sqrt (Fintype.card V - 1)) ^ 2 : ℕ) < Fintype.card V := by omega
      exact_mod_cast this
    exact (Real.lt_sqrt (by positivity)).mpr hsq'
  have hs_lt_ceil : Nat.sqrt (Fintype.card V - 1) < ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ := by
    rw [Nat.lt_ceil]
    exact hlt_sqrt
  omega
