import OMAReductions.R_oeis_a117339_R2_H2_R1_H1_R1

/-!
# A117339: unequal pairs and divisibility by the first new term

Let `S = a+b` and suppose the new term `reduceSum S` divides `b`. Since
`S` is 7-smooth and at least 64, write `S = p*t` with `p` its largest
prime factor. Then `b = c*t` for `1 ≤ c < p ≤ 7`. This gives finitely many
coefficient patterns with an unrestricted common factor. The first step
asks for a smooth sum at most half of `S` in at most four updates.

For the other pairs, reaching a pair of the first kind without exceeding
the starting sum suffices. A direct return to a small smooth sum also suffices.

Credit: @lozeio
-/

namespace OMA.R_oeis_a117339_R2_H2_R1_H1_R1_H3_R1

open OMA.S_oeis_a117339

/-- Divisibility by the first new term forces a return in one to four updates. -/
def H1 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → a ≠ b → (Odd a ∨ Odd b) →
  (∀ p ∈ (a+b).primeFactorsList, p ≤ 7) → 64 ≤ a+b → reduceSum (a+b) ∣ b →
  ∃ i : ℕ, 0 < i ∧ i ≤ 4 ∧
    (∀ p ∈ (term a b i + term a b (i+1)).primeFactorsList, p ≤ 7) ∧
    term a b i + term a b (i+1) ≤ (a+b)/2

/-- The remaining starts may also stop on reaching another eligible pair
of no larger sum whose second entry is divisible by its first new term. -/
def H2 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → a ≠ b → (Odd a ∨ Odd b) →
  (∀ p ∈ (a+b).primeFactorsList, p ≤ 7) → 64 ≤ a+b → ¬ (reduceSum (a+b) ∣ b) →
  ∃ i : ℕ, 0 < i ∧
    let x := term a b i
    let y := term a b (i+1)
    (∀ p ∈ (x+y).primeFactorsList, p ≤ 7) ∧
    (x+y ≤ (a+b)/2 ∨
      (0 < x ∧ 0 < y ∧ x ≠ y ∧ (Odd x ∨ Odd y) ∧ 64 ≤ x+y ∧
        x+y ≤ a+b ∧ reduceSum (x+y) ∣ y))

theorem main : H1 → H2 → OMA.R_oeis_a117339_R2_H2_R1_H1_R1.H3 := by
  intro haligned hrest a b ha hb hne ho hs h64
  by_cases hd : reduceSum (a+b) ∣ b
  · obtain ⟨i, _, _, hi⟩ := haligned a b ha hb hne ho hs h64 hd
    exact ⟨i, hi⟩
  · obtain ⟨i, _, hs', hi⟩ := hrest a b ha hb hne ho hs h64 hd
    rcases hi with hsmall | ⟨hx, hy, hxy, ho', h64', hle, hd'⟩
    · exact ⟨i, hs', hsmall⟩
    · obtain ⟨j, _, _, hj, hbnd⟩ := haligned _ _ hx hy hxy ho' hs' h64' hd'
      simp only [OMA.R_oeis_a117339_R2.shift] at hj hbnd
      refine ⟨i+j, ?_, ?_⟩
      · simpa only [Nat.add_assoc] using hj
      · have h := hbnd.trans (Nat.div_le_div_right hle)
        simpa only [Nat.add_assoc] using h

end OMA.R_oeis_a117339_R2_H2_R1_H1_R1_H3_R1
