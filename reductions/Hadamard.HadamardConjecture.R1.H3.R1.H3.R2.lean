import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1

/-!
# Construction families and the remaining balanced-block problem

The first step collects the Spence tower, the projective sign-pair and
twin-field constructions, periodic T substitution into Paley blocks,
and
five-row completion. The second step supplies the Mathon orders at every exponent of nine outside multiples of eight. The third asks for the remaining partial block
systems. The block-to-matrix calculation below supplies the interface to
the merged odd-order target.
-/

open scoped BigOperators

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2

/-- Construct the matrix in each explicit family or complete a codimension-five partial matrix. -/
def H1 : Prop := ∀ k : ℕ, Odd k → 2 ≤ k →
    (((∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*k=q^t*(q+1)) ∨
      (∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ k=q^2+q+1 ∧ (Nat.Prime k ∨ IsPrimePow (2*k+1))) ∨
      (∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q+2) ∧ q%4=1 ∧ 4*k=(q+1)^2) ∨
      (∃ q u : ℕ, IsPrimePow q ∧ q%8=3 ∧ 4*k=(u+1)*(q+1) ∧
        ∃ rows : Fin 4 → ZMod (u+1) → ℝ,
          (∀ x, ∃ i, (rows i x=1 ∨ rows i x = -1) ∧ ∀ j, j ≠ i → rows j x=0) ∧
          ∀ h, (∑ i, ∑ x, rows i x * rows i (x+h)) =
            if h=0 then ((u+1 : ℕ) : ℝ) else 0)) ∨
    (∃ A : Matrix (Fin (4*k-5)) (Fin ((4*k-5)+5)) ℝ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A*A.transpose = ↑((4*k-5)+5 : ℕ))) →
    ∃ M, Hadamard.IsHadamard' (n := 4*k) M

/-- Orthogonal sign matrices from odd powers of the three Mathon seeds. -/
def H2 : Prop := ∀ m : ℕ, ¬ 8 ∣ m →
    ∃ M, Hadamard.IsHadamard' (n := 2*(5*9^m+1)) M

/-- Outside the listed constructions, find balanced blocks with constant pairwise intersection. -/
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
    ∃ B : Fin (4*k-6) → Finset (Fin (4*k)),
      (∀ i, (B i).card = 2*k) ∧
      (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k)

/-- Balanced blocks supply the required codimension-five partial sign matrix. -/
theorem partial_of_balanced_blocks (k : ℕ) (hk : 2 ≤ k)
    (B : Fin (4*k-6) → Finset (Fin (4*k)))
    (hsize : ∀ i, (B i).card = 2*k)
    (hinter : ∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k) :
    ∃ A : Matrix (Fin (4*k-5)) (Fin ((4*k-5)+5)) ℝ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A*A.transpose = ↑((4*k-5)+5 : ℕ) := by
  classical
  let indicator (C : Finset (Fin (4*k))) (x : Fin (4*k)) : ℝ := if x ∈ C then 1 else 0
  let sign (C : Finset (Fin (4*k))) (x : Fin (4*k)) : ℝ := 2 * indicator C x - 1
  have sum_indicator (C : Finset (Fin (4*k))) : (∑ x, indicator C x) = C.card := by simp [indicator]
  have indicator_mul (C D : Finset (Fin (4*k))) (x : Fin (4*k)) :
      indicator C x * indicator D x = indicator (C ∩ D) x := by
    by_cases h : x ∈ C <;> by_cases h' : x ∈ D <;> simp [indicator, h, h']
  have sum_sign (C : Finset (Fin (4*k))) :
      (∑ x, sign C x) = 2 * (C.card : ℝ) - 4*k := by
    simp [sign, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_indicator]
  have sum_sign_mul (C D : Finset (Fin (4*k))) :
      (∑ x, sign C x * sign D x) =
        4 * ((C ∩ D).card : ℝ) - 2 * (C.card : ℝ) - 2 * (D.card : ℝ) + 4*k := by
    have h (x : Fin (4*k)) : sign C x * sign D x =
        4 * (indicator C x * indicator D x) - 2 * indicator C x - 2 * indicator D x + 1 := by
      unfold sign; ring
    simp_rw [h, indicator_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_indicator]
    simp
  let R : Option (Fin (4*k-6)) → Fin (4*k) → ℝ := fun i x =>
    match i with | none => 1 | some j => sign (B j) x
  have signs (i : Option (Fin (4*k-6))) (x : Fin (4*k)) : R i x = 1 ∨ R i x = -1 := by
    cases i with
    | none => exact Or.inl rfl
    | some i => by_cases h : x ∈ B i <;> norm_num [R, sign, indicator, h]
  have dot (i j : Option (Fin (4*k-6))) :
      (∑ x, R i x * R j x) = if i = j then ((4*k : ℕ) : ℝ) else 0 := by
    cases i with
    | none =>
      cases j with
      | none => simp [R]
      | some j => simp [R, sum_sign, hsize]; ring
    | some i =>
      cases j with
      | none => simp [R, sum_sign, hsize]; ring
      | some j =>
        simp only [R, Option.some.injEq]
        rw [sum_sign_mul, hsize, hsize]
        by_cases he : i = j
        · subst j; simp [hsize]; ring
        · rw [if_neg he, hinter _ _ he]; push_cast; ring
  have hcard : Fintype.card (Option (Fin (4*k-6))) = 4*k-5 := by simp; omega
  let e : Fin (4*k-5) ≃ Option (Fin (4*k-6)) := (Fintype.equivFinOfCardEq hcard).symm
  have hc : (4*k-5)+5 = 4*k := by omega
  let f : Fin ((4*k-5)+5) ≃ Fin (4*k) := finCongr hc
  let A : Matrix (Fin (4*k-5)) (Fin ((4*k-5)+5)) ℝ := fun i j => R (e i) (f j)
  refine ⟨A, fun i j => signs (e i) (f j), ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.natCast_apply]
  change (∑ x, R (e i) (f x) * R (e j) (f x)) = _
  rw [f.sum_comp (fun x => R (e i) x * R (e j) x), dot]
  simp [e.injective.eq_iff, hc]

theorem main : H1 → H2 → H3 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1.H3 := by
  intro construct mathon rest k odd h23 h29 h4 h2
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
    · exact construct k odd hk (.inl (.inl h))
    · exact construct k odd hk (.inl (.inr (.inl h)))
    · exact construct k odd hk (.inl (.inr (.inr (.inl h))))
    · exact construct k odd hk (.inl (.inr (.inr (.inr h))))
    · rw [he]
      exact mathon m hm
  · obtain ⟨B,hs,hi⟩ := rest k odd hk h23 h29 h4 h2 family
    exact construct k odd hk (.inr (partial_of_balanced_blocks k hk B hs hi))

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2
