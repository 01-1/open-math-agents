import OMAStatements.S_oeis_a273708

open OMA.S_oeis_a273708

theorem OMA.solution : type_of% @OMA.S_oeis_a273708.main := by
  have W : ∀ t b (f : ℤ → ℤ → Bool) x y, cell t b (fill t f) x y =
      if -(t : ℤ) ≤ x ∧ x ≤ t ∧ -(t : ℤ) ≤ y ∧ y ≤ t then f x y else b := fun t b f x y => by
    unfold cell fill
    split_ifs with h
    · simp [Vector.get, Int.toNat_of_nonneg (show 0 ≤ y + t by omega),
        Int.toNat_of_nonneg (show 0 ≤ x + t by omega)]
    · rfl
  have S : ∀ r t x y, stage r (t + 1) x y =
      if -((t + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ (t + 1 : ℕ) ∧ -((t + 1 : ℕ) : ℤ) ≤ y ∧ y ≤ (t + 1 : ℕ) then
        bit r (stage r t x y) (stage r t (x - 1) y) (stage r t (x + 1) y)
          (stage r t x (y - 1)) (stage r t x (y + 1))
      else background r (t + 1) := fun r t x y => W _ _ _ x y
  have U : ∀ n, background 873 (n + 1) = true ∧ background 889 (n + 1) = true := fun n => by
    induction n with
    | zero => decide
    | succ n ih => constructor <;> rw [background] <;> simp only [ih.1, ih.2] <;> decide
  have O : ∀ l r d u, bit 873 true l r d u = bit 889 true l r d u := by decide
  have T : ∀ c, bit 873 c true true true true = true ∧ bit 889 c true true true true = true := by decide
  have C : ∀ k x y, stage 873 (k + 2) x y = stage 889 (k + 2) x y ∧
      ((x + y - (k + 2 : ℕ)) % 2 ≠ 0 → stage 873 (k + 2) x y = true) := fun k => by
    induction k with
    | zero =>
      intro x y
      by_cases h : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2
      · obtain ⟨h₀, h₁, h₂, h₃⟩ := h
        interval_cases x <;> interval_cases y <;> decide
      · simp [S 873 1, S 889 1, show ((1 + 1 : ℕ) : ℤ) = 2 by decide, if_neg h, (U 1).1, (U 1).2]
    | succ k ih =>
      intro x y
      simp only [S 873 (k + 2), S 889 (k + 2), fun i j => (ih i j).1.symm]
      split_ifs
      · by_cases p : (x + y - (k + 2 : ℕ)) % 2 = 0
        · simp [(ih (x - 1) y).2 (by omega), (ih (x + 1) y).2 (by omega),
            (ih x (y - 1)).2 (by omega), (ih x (y + 1)).2 (by omega), T]
        · rw [(ih x y).2 p]
          exact ⟨O _ _ _ _, fun _ => by omega⟩
      · simp [(U _).1, (U _).2]
  have E : ∀ t, stage 873 t = stage 889 t := fun t => by
    funext x y
    rcases t with _ | _ | k
    · rfl
    · by_cases h : -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1
      · obtain ⟨h₀, h₁, h₂, h₃⟩ := h
        interval_cases x <;> interval_cases y <;> decide
      · rw [S 873 0, S 889 0, show ((0 + 1 : ℕ) : ℤ) = 1 by decide, if_neg h, if_neg h]; decide
    · exact (C k x y).1
  intro n
  exact congrArg (fun s : ℤ → ℤ → Bool => ∑ j ∈ Finset.range _, ∑ i ∈ Finset.range _,
    (s ((i : ℤ) - (2 ^ n - 1 : ℕ)) ((j : ℤ) - (2 ^ n - 1 : ℕ))).toNat) (E (2 ^ n - 1))
