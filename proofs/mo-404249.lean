import OMAStatements.S_mo_404249

open OMA.S_mo_404249

private lemma commutingPairs_eq_sum {M N : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] (e : N ≃ M) (mul : N → N → N)
    (hmul : ∀ x y, e (mul x y) = e x * e y) :
    commutingPairs M = ∑ x : N, ∑ y : N, if mul x y = mul y x then 1 else 0 := by
  unfold commutingPairs
  rw [Finset.card_filter, Fintype.sum_prod_type]
  rw [← Fintype.sum_equiv e (fun x => ∑ b : M, if e x * b = b * e x then 1 else 0)
    (fun a => ∑ b : M, if a * b = b * a then 1 else 0) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Fintype.sum_equiv e (fun y => if mul x y = mul y x then 1 else 0)
    (fun b => if e x * b = b * e x then 1 else 0)]
  intro y
  simp only [← hmul x y, ← hmul y x, e.injective.eq_iff]

private lemma card_mat2_zmod2 : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 16 := by
  change Fintype.card (Fin 2 → Fin 2 → ZMod 2) = 16
  simp [ZMod.card]

private lemma pairs_mat2_zmod2 :
    commutingPairs (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 88 := by
  let e : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ≃ Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    { toFun := fun p => !![p.1, p.2.1; p.2.2.1, p.2.2.2]
      invFun := fun M => (M 0 0, M 0 1, M 1 0, M 1 1)
      left_inv := fun ⟨a, b, c, d⟩ => rfl
      right_inv := fun M => by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl }
  let mul : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) →
      (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :=
    fun p q =>
      (p.1 * q.1 + p.2.1 * q.2.2.1,
       p.1 * q.2.1 + p.2.1 * q.2.2.2,
       p.2.2.1 * q.1 + p.2.2.2 * q.2.2.1,
       p.2.2.1 * q.2.1 + p.2.2.2 * q.2.2.2)
  have hmul : ∀ x y, e (mul x y) = e x * e y := fun ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ => by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [commutingPairs_eq_sum e mul hmul]
  decide

private lemma card_end2 : Fintype.card (Function.End (Fin 2)) = 4 := by
  change Fintype.card (Fin 2 → Fin 2) = 4
  simp

private lemma pairs_end2 : commutingPairs (Function.End (Fin 2)) = 10 := by
  let eval2 : (Fin 2 × Fin 2) → Function.End (Fin 2) :=
    fun p x => if x = 0 then p.1 else p.2
  let e : (Fin 2 × Fin 2) ≃ Function.End (Fin 2) :=
    { toFun := eval2
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨a, b⟩ => rfl
      right_inv := fun f => by
        funext x
        fin_cases x <;> rfl }
  let mul : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → (Fin 2 × Fin 2) :=
    fun p q => (eval2 p q.1, eval2 p q.2)
  have hmul : ∀ x y, e (mul x y) = e x * e y := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
    funext x
    fin_cases x <;> rfl
  rw [commutingPairs_eq_sum e mul hmul]
  decide

private lemma card_end3 : Fintype.card (Function.End (Fin 3)) = 27 := by
  change Fintype.card (Fin 3 → Fin 3) = 27
  simp

private lemma pairs_end3 : commutingPairs (Function.End (Fin 3)) = 141 := by
  let eval3 : (Fin 3 × Fin 3 × Fin 3) → Function.End (Fin 3) :=
    fun p x => if x = 0 then p.1 else if x = 1 then p.2.1 else p.2.2
  let e : (Fin 3 × Fin 3 × Fin 3) ≃ Function.End (Fin 3) :=
    { toFun := eval3
      invFun := fun f => (f 0, f 1, f 2)
      left_inv := fun ⟨a, b, c⟩ => rfl
      right_inv := fun f => by
        funext x
        fin_cases x <;> rfl }
  let mul : (Fin 3 × Fin 3 × Fin 3) → (Fin 3 × Fin 3 × Fin 3) → (Fin 3 × Fin 3 × Fin 3) :=
    fun p q => (eval3 p q.1, eval3 p q.2.1, eval3 p q.2.2)
  have hmul : ∀ x y, e (mul x y) = e x * e y := fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ => by
    funext x
    fin_cases x <;> rfl
  rw [commutingPairs_eq_sum e mul hmul]
  decide

theorem OMA.solution : type_of% @OMA.S_mo_404249.main := by
  rw [card_mat2_zmod2, pairs_mat2_zmod2, card_end2, pairs_end2, card_end3, pairs_end3]
  decide
