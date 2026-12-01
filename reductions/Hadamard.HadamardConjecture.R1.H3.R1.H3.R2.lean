import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1

/-!
# Construction families and the remaining balanced-block problem

One step constructs the matrix in six explicit families and at order 2572.
A second step completes either balanced design, with eight or nine rows missing.
The remaining obligation asks for one of the designs at each uncovered order.
-/

open scoped BigOperators

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2

/-- Construct a square matrix in the explicit families and at order 2572. -/
def H1 : Prop := ∀ k : ℕ, Odd k → 2 ≤ k →
    ((((∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*k=q^t*(q+1)) ∨
      (∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ k=q^2+q+1 ∧ (Nat.Prime k ∨ IsPrimePow (2*k+1))) ∨
      (∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q+2) ∧ q%4=1 ∧ 4*k=(q+1)^2) ∨
      (∃ q u : ℕ, IsPrimePow q ∧ q%8=3 ∧ 4*k=(u+1)*(q+1) ∧
        ∃ rows : Fin 4 → ZMod (u+1) → ℝ,
          (∀ x, ∃ i, (rows i x=1 ∨ rows i x = -1) ∧ ∀ j, j ≠ i → rows j x=0) ∧
          ∀ h, (∑ i, ∑ x, rows i x * rows i (x+h)) =
            if h=0 then ((u+1 : ℕ) : ℝ) else 0)) ∨
    (∃ m : ℕ, ¬ 8 ∣ m ∧ 4*k = 2*(5*9^m+1))) ∨
    (∃ q r : ℕ, IsPrimePow q ∧ q%4=1 ∧ 4*k = 2*q^r*(q+1)) ∨
    k = 643) →
    ∃ M, Hadamard.IsHadamard' (n := 4*k) M

/-- Complete either balanced design at the given order. -/
def H2 : Prop := ∀ k : ℕ, Odd k → 2 ≤ k →
    ((∃ B : Fin (4*k-10) → Finset (Fin (4*k)),
      (∀ i, (B i).card = 2*k) ∧
      (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k) ∧
      (Finset.univ.filter (fun x => Odd ((Finset.univ.filter (fun i => x ∈ B i)).card))).card ≠ 2*k) ∨
    (∃ B : Fin (4*k-9) → Finset (Fin (4*k)),
      (∀ i, (B i).card = 2*k) ∧
      (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k) ∧
      ∃ x y, x ≠ y ∧ Odd ((Finset.univ.filter (fun i =>
        (x ∈ B i ∧ y ∉ B i) ∨ (x ∉ B i ∧ y ∈ B i))).card))) →
    ∃ M, Hadamard.IsHadamard' (n := 4*k) M

/-- Construct one of the two balanced-block designs at the remaining orders. -/
def H3 : Prop := ∀ k : ℕ, Odd k → 2 ≤ k → k ≠ 23 → k ≠ 29 →
    ¬ IsPrimePow (4*k-1) → ¬ IsPrimePow (2*k-1) →
    ¬ ((∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*k=q^t*(q+1)) ∨
      (∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ k=q^2+q+1 ∧ (Nat.Prime k ∨ IsPrimePow (2*k+1))) ∨
      (∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q+2) ∧ q%4=1 ∧ 4*k=(q+1)^2) ∨
      (∃ q u : ℕ, IsPrimePow q ∧ q%8=3 ∧ 4*k=(u+1)*(q+1) ∧
        ∃ rows : Fin 4 → ZMod (u+1) → ℝ,
          (∀ x, ∃ i, (rows i x=1 ∨ rows i x = -1) ∧ ∀ j, j ≠ i → rows j x=0) ∧
          ∀ h, (∑ i, ∑ x, rows i x * rows i (x+h)) =
            if h=0 then ((u+1 : ℕ) : ℝ) else 0) ∨
      (∃ m : ℕ, ¬ 8 ∣ m ∧ 4*k = 2*(5*9^m+1))) →
    (¬ ∃ q r : ℕ, IsPrimePow q ∧ q%4=1 ∧ 4*k = 2*q^r*(q+1)) →
    k ≠ 643 →
    (∃ B : Fin (4*k-10) → Finset (Fin (4*k)),
      (∀ i, (B i).card = 2*k) ∧
      (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k) ∧
      (Finset.univ.filter (fun x => Odd ((Finset.univ.filter (fun i => x ∈ B i)).card))).card ≠ 2*k) ∨
    ∃ B : Fin (4*k-9) → Finset (Fin (4*k)),
      (∀ i, (B i).card = 2*k) ∧
      (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k) ∧
      ∃ x y, x ≠ y ∧ Odd ((Finset.univ.filter (fun i =>
        (x ∈ B i ∧ y ∉ B i) ∨ (x ∉ B i ∧ y ∈ B i))).card)

theorem main : H1 → H2 → H3 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1.H3 := by
  intro construct complete rest k odd h23 h29 h4 h2
  have hk : 2 ≤ k := by
    have pos := odd.pos
    by_contra hn
    have one : k=1 := by omega
    subst k
    exact h4 (by decide +kernel)
  by_cases family : ((∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*k=q^t*(q+1)) ∨
      (∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ k=q^2+q+1 ∧ (Nat.Prime k ∨ IsPrimePow (2*k+1))) ∨
      (∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q+2) ∧ q%4=1 ∧ 4*k=(q+1)^2) ∨
      (∃ q u : ℕ, IsPrimePow q ∧ q%8=3 ∧ 4*k=(u+1)*(q+1) ∧
        ∃ rows : Fin 4 → ZMod (u+1) → ℝ,
          (∀ x, ∃ i, (rows i x=1 ∨ rows i x = -1) ∧ ∀ j, j ≠ i → rows j x=0) ∧
          ∀ h, (∑ i, ∑ x, rows i x * rows i (x+h)) =
            if h=0 then ((u+1 : ℕ) : ℝ) else 0) ∨
      (∃ m : ℕ, ¬ 8 ∣ m ∧ 4*k = 2*(5*9^m+1)))
  · rcases family with h | h | h | h | ⟨m,hm,he⟩
    · exact construct k odd hk (.inl (.inl (.inl h)))
    · exact construct k odd hk (.inl (.inl (.inr (.inl h))))
    · exact construct k odd hk (.inl (.inl (.inr (.inr (.inl h)))))
    · exact construct k odd hk (.inl (.inl (.inr (.inr (.inr h)))))
    · exact construct k odd hk (.inl (.inr ⟨m,hm,he⟩))
  · by_cases tower : ∃ q r : ℕ, IsPrimePow q ∧ q%4=1 ∧ 4*k = 2*q^r*(q+1)
    · exact construct k odd hk (.inr (.inl tower))
    · by_cases yamada : k = 643
      · exact construct k odd hk (.inr (.inr yamada))
      · exact complete k odd hk (rest k odd hk h23 h29 h4 h2 family tower yamada)

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2
