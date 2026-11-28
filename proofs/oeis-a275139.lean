import OMAStatements.S_oeis_a275139
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proof of OEIS A275139 (Colin Barker conjectures)

We prove both Barker conjectures for the number `a(n)` of `n x 5` arrays over `{0, 1, 2}`
avoiding offsets `(-2, -2)`, `(-1, -2)`, `(0, -1)` with new values introduced in row-major order:
1. Under `Cond offs`, `RowMajorNew` is equivalent to `x 0 0 = 0 ∧ x 0 1 = 1` for `n >= 1`,
   and the free `S_3` color action gives `T n = 6 * a n`.
2. Partitioning valid `(k + 2) x 5` arrays by the first three entries `(p2, p1)` of their last
   two rows gives a pointwise count `N k p2 p1` that is constant on three equivalence classes,
   obeying `(A, B, C) -> (A + 2C, 2A + B + 3C, A + 2B + C)` from `(8, 12, 4)`.
3. Summing over `(p2, p1)` yields `a (k + 2) = 4 A_k + 8 B_k + 4 C_k`, hence
   `a (k + 5) = 3 a (k + 4) + 5 a (k + 3) + a (k + 2)` with `a 1 = 8, a 2 = 144, a 3 = 528, a 4 = 2320`.
4. Both the rational generating function in `PowerSeries Q` and the real closed form for `n > 1`
   follow directly from the recurrence and initial values.
-/

namespace OeisA275139Proof

open Finset PowerSeries

private abbrev Row := Fin 5 → Fin 3
private abbrev Triple := Fin 3 × Fin 3 × Fin 3

private def ValidTriple (t : Triple) : Prop :=
  t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2

private instance : DecidablePred ValidTriple := fun t => by
  unfold ValidTriple; infer_instance

private def head3 (r : Row) : Triple := (r 0, r 1, r 2)

private def ValidRow (r : Row) : Prop :=
  r 0 ≠ r 1 ∧ r 1 ≠ r 2 ∧ r 2 ≠ r 3 ∧ r 3 ≠ r 4

private instance : DecidablePred ValidRow := fun r => by
  unfold ValidRow; infer_instance

private def Compat (prev cur : Row) : Prop :=
  cur 2 ≠ prev 0 ∧ cur 3 ≠ prev 1 ∧ cur 4 ≠ prev 2

private instance : DecidableRel Compat := fun prev cur => by
  unfold Compat; infer_instance

private def mkRow (q : Triple) (e : Fin 3 × Fin 3) : Row := fun j =>
  match j with
  | ⟨0, _⟩ => q.1
  | ⟨1, _⟩ => q.2.1
  | ⟨2, _⟩ => q.2.2
  | ⟨3, _⟩ => e.1
  | ⟨4, _⟩ => e.2

private lemma mkRow_head3 (q : Triple) (e : Fin 3 × Fin 3) : head3 (mkRow q e) = q := rfl

private lemma mkRow_eta (r : Row) : mkRow (head3 r) (r 3, r 4) = r := by
  funext j
  fin_cases j <;> rfl

/-- Total number of `Cond offs` arrays without `RowMajorNew`. -/
private def T (n : ℕ) : ℕ :=
  ((univ : Finset (Fin n → Row)).filter (fun x => OMA.S_oeis_a275139.Cond OMA.S_oeis_a275139.offs x)).card

/-- For `n ≥ 1`, `Cond offs x` forces `x 0 0 ≠ x 0 1`. -/
private lemma cond_zero_ne_one {m : ℕ} {x : Fin (m + 1) → Row}
    (hx : OMA.S_oeis_a275139.Cond OMA.S_oeis_a275139.offs x) :
    x 0 0 ≠ x 0 1 := by
  exact hx 0 0 1 0 (by simp [OMA.S_oeis_a275139.offs])

/-- Under `Cond offs`, `RowMajorNew` is equivalent to fixing the first two entries to `0` and `1`. -/
private lemma rowMajorNew_iff {m : ℕ} {x : Fin (m + 1) → Row}
    (hx : OMA.S_oeis_a275139.Cond OMA.S_oeis_a275139.offs x) :
    OMA.S_oeis_a275139.RowMajorNew x ↔ x 0 0 = 0 ∧ x 0 1 = 1 := by
  have hne : x 0 0 ≠ x 0 1 := cond_zero_ne_one hx
  constructor
  · intro hrm
    have h0 : x 0 0 = 0 := by
      by_contra h0ne
      have hlt : (0 : Fin 3) < x 0 0 := Fin.pos_of_ne_zero h0ne
      obtain ⟨i', j', hord, _⟩ := hrm 0 0 0 hlt
      rcases hord with hlti | ⟨_, hltj⟩
      · exact absurd hlti (Fin.not_lt_zero _)
      · exact absurd hltj (Fin.not_lt_zero _)
    have h1 : x 0 1 = 1 := by
      have h01 : x 0 1 ≠ 0 := by rw [← h0]; exact hne.symm
      by_contra h1ne
      have h2 : x 0 1 = 2 := by
        have := (x 0 1).isLt
        have h0v : (x 0 1).val ≠ 0 := fun h => h01 (Fin.ext h)
        have h1v : (x 0 1).val ≠ 1 := fun h => h1ne (Fin.ext h)
        exact Fin.ext (by omega)
      have hlt : (1 : Fin 3) < x 0 1 := by rw [h2]; decide
      obtain ⟨i', j', hord, heq⟩ := hrm 0 1 1 hlt
      rcases hord with hlti | ⟨hi', hltj⟩
      · exact absurd hlti (Fin.not_lt_zero _)
      · have hj' : j' = 0 := Fin.ext (by have : j'.val < 1 := hltj; omega)
        rw [hi', hj', h0] at heq
        exact absurd heq (by decide)
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ i j u hu
    have hu_lt : u.val < 2 := by
      have : (x i j).val < 3 := (x i j).isLt
      have : u.val < (x i j).val := hu
      omega
    by_cases hu0 : u.val = 0
    · have hu_eq : u = 0 := Fin.ext hu0
      refine ⟨0, 0, ?_, by rw [h0, hu_eq]⟩
      by_cases hi0 : i = 0
      · subst hi0
        right
        refine ⟨rfl, ?_⟩
        by_cases hj0 : j = 0
        · subst hj0
          rw [h0] at hu
          exact absurd hu (Fin.not_lt_zero _)
        · exact Fin.pos_of_ne_zero hj0
      · left; exact Fin.pos_of_ne_zero hi0
    · have hu1 : u = 1 := Fin.ext (by omega)
      refine ⟨0, 1, ?_, by rw [h1, hu1]⟩
      by_cases hi0 : i = 0
      · subst hi0
        right
        refine ⟨rfl, ?_⟩
        by_cases hj1 : (1 : Fin 5) < j
        · exact hj1
        · have hle : j.val ≤ 1 := Nat.le_of_not_lt hj1
          by_cases hjz : j.val = 0
          · have : j = 0 := Fin.ext hjz
            subst this; rw [h0] at hu; exact absurd hu (Fin.not_lt_zero _)
          · have : j = 1 := Fin.ext (by omega)
            subst this; rw [h1, hu1] at hu; exact absurd hu (lt_irrefl _)
      · left; exact Fin.pos_of_ne_zero hi0

/-- The unique permutation of `Fin 3` sending `0 ↦ c0` and `1 ↦ c1` for distinct `c0, c1`. -/
private def permOfPair (c0 c1 : Fin 3) (hne : c0 ≠ c1) : Equiv.Perm (Fin 3) :=
  let c2 : Fin 3 := ⟨3 - c0.val - c1.val, by
    have := c0.isLt; have := c1.isLt; have : c0.val ≠ c1.val := fun h => hne (Fin.ext h); omega⟩
  { toFun := fun k => match k with | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2
    invFun := fun k => if k = c0 then 0 else if k = c1 then 1 else 2
    left_inv := fun k => by
      have hc0 : c0.val < 3 := c0.isLt
      have hc1 : c1.val < 3 := c1.isLt
      have hne' : c0.val ≠ c1.val := fun h => hne (Fin.ext h)
      fin_cases k
      · simp
      · simp [hne.symm]
      · have h20 : c2 ≠ c0 := fun h => by
          have := congr_arg Fin.val h; dsimp [c2] at this; omega
        have h21 : c2 ≠ c1 := fun h => by
          have := congr_arg Fin.val h; dsimp [c2] at this; omega
        simp [h20, h21]
    right_inv := fun k => by
      have hc0 : c0.val < 3 := c0.isLt
      have hc1 : c1.val < 3 := c1.isLt
      have hk : k.val < 3 := k.isLt
      have hne' : c0.val ≠ c1.val := fun h => hne (Fin.ext h)
      by_cases hk0 : k = c0
      · simp [hk0]
      · by_cases hk1 : k = c1
        · simp [hk1, hne.symm]
        · simp only [hk0, hk1, ↓reduceIte]
          apply Fin.ext
          have hk0' : k.val ≠ c0.val := fun h => hk0 (Fin.ext h)
          have hk1' : k.val ≠ c1.val := fun h => hk1 (Fin.ext h)
          dsimp [c2]; omega }

/-- `T (m + 1) = 6 * a (m + 1)` by free `S_3` action on valid colorings. -/
private lemma T_eq_six_mul_a (m : ℕ) : T (m + 1) = 6 * OMA.S_oeis_a275139.a (m + 1) := by
  have hcard1 : T (m + 1) =
      Fintype.card {x : Fin (m + 1) → Row //
        OMA.S_oeis_a275139.Cond OMA.S_oeis_a275139.offs x} := by
    rw [T, Fintype.card_subtype]
  have hcard2 : OMA.S_oeis_a275139.a (m + 1) =
      Fintype.card {x : Fin (m + 1) → Row //
        OMA.S_oeis_a275139.Cond OMA.S_oeis_a275139.offs x ∧ x 0 0 = 0 ∧ x 0 1 = 1} := by
    rw [OMA.S_oeis_a275139.a, Fintype.card_subtype]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨hx, hrm⟩ => ⟨hx, (rowMajorNew_iff hx).mp hrm⟩,
      fun ⟨hx, h01⟩ => ⟨hx, (rowMajorNew_iff hx).mpr h01⟩⟩
  have hperm : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  rw [hcard1, hcard2, ← hperm, ← Fintype.card_prod]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨x, hx⟩ =>
        let σ := permOfPair (x 0 0) (x 0 1) (cond_zero_ne_one hx)
        (σ, ⟨fun i j => σ.symm (x i j),
          fun i i' j j' hmem => by
            intro heq
            exact hx i i' j j' hmem (σ.symm.injective heq),
          by
            dsimp only
            have : σ 0 = x 0 0 := rfl
            rw [← this, Equiv.symm_apply_apply],
          by
            dsimp only
            have : σ 1 = x 0 1 := rfl
            rw [← this, Equiv.symm_apply_apply]⟩)
      invFun := fun ⟨σ, ⟨y, hy, _, _⟩⟩ =>
        ⟨fun i j => σ (y i j),
          fun i i' j j' hmem heq => hy i i' j j' hmem (σ.injective heq)⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        funext i j
        simp
      right_inv := fun ⟨σ, ⟨y, hy, hy0, hy1⟩⟩ => by
        have hσeq : permOfPair (σ (y 0 0)) (σ (y 0 1))
            (fun h => cond_zero_ne_one hy (σ.injective h)) = σ := by
          apply Equiv.ext
          intro k
          set τ := permOfPair (σ (y 0 0)) (σ (y 0 1))
            (fun h => cond_zero_ne_one hy (σ.injective h))
          have h0 : τ 0 = σ 0 := by simp [τ, permOfPair, hy0]
          have h1 : τ 1 = σ 1 := by simp [τ, permOfPair, hy1]
          fin_cases k
          · exact h0
          · exact h1
          · change τ 2 = σ 2
            have hτ20 : τ 2 ≠ σ 0 := by rw [← h0]; exact τ.injective.ne (by decide)
            have hτ21 : τ 2 ≠ σ 1 := by rw [← h1]; exact τ.injective.ne (by decide)
            have hσ20 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
            have hσ21 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
            have hσ01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
            apply Fin.ext
            have := (τ 2).isLt; have := (σ 2).isLt; have := (σ 0).isLt; have := (σ 1).isLt
            have : (τ 2).val ≠ (σ 0).val := fun h => hτ20 (Fin.ext h)
            have : (τ 2).val ≠ (σ 1).val := fun h => hτ21 (Fin.ext h)
            have : (σ 2).val ≠ (σ 0).val := fun h => hσ20 (Fin.ext h)
            have : (σ 2).val ≠ (σ 1).val := fun h => hσ21 (Fin.ext h)
            have : (σ 0).val ≠ (σ 1).val := fun h => hσ01 (Fin.ext h)
            omega
        apply Prod.ext
        · exact hσeq
        · apply Subtype.ext
          funext i j
          simp [hσeq] }

/-- Characterization of `Cond offs` for `n = 1`. -/
private lemma cond_one_iff (x : Fin 1 → Row) :
    OMA.S_oeis_a275139.Cond OMA.S_oeis_a275139.offs x ↔ ValidRow (x 0) := by
  constructor
  · intro hx
    refine ⟨hx 0 0 1 0 (by simp [OMA.S_oeis_a275139.offs]),
      hx 0 0 2 1 (by simp [OMA.S_oeis_a275139.offs]),
      hx 0 0 3 2 (by simp [OMA.S_oeis_a275139.offs]),
      hx 0 0 4 3 (by simp [OMA.S_oeis_a275139.offs])⟩
  · intro hr i i' j j' hmem
    have hi : i = 0 := Fin.ext (by omega)
    have hi' : i' = 0 := Fin.ext (by omega)
    subst hi; subst hi'
    simp only [OMA.S_oeis_a275139.offs, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, sub_self] at hmem
    rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hj⟩
    · omega
    · omega
    · fin_cases j <;> fin_cases j' <;> simp at hj ⊢
      · exact hr.1
      · exact hr.2.1
      · exact hr.2.2.1
      · exact hr.2.2.2

private lemma T_one : T 1 = 48 := by
  have h1 : T 1 = Fintype.card {p : Triple × (Fin 3 × Fin 3) // ValidRow (mkRow p.1 p.2)} := by
    rw [T, ← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ =>
          ⟨(head3 (x 0), (x 0 3, x 0 4)), by
            rw [mkRow_eta]; exact (cond_one_iff x).mp hx⟩
        invFun := fun ⟨p, hp⟩ =>
          ⟨fun _ => mkRow p.1 p.2, (cond_one_iff _).mpr hp⟩
        left_inv := fun ⟨x, _⟩ => by
          apply Subtype.ext
          funext i
          have : i = 0 := Fin.ext (by omega)
          dsimp only
          rw [this, mkRow_eta]
        right_inv := fun ⟨p, _⟩ => by
          apply Subtype.ext
          rfl }
  rw [h1, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have hrow : ∀ t : Triple,
      (∑ e : Fin 3 × Fin 3, if ValidRow (mkRow t e) then 1 else 0) =
      if ValidTriple t then 4 else 0 := by
    intro t
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, ValidRow, ValidTriple, mkRow]
    revert t; decide
  simp_rw [hrow]
  decide

private lemma a_one : OMA.S_oeis_a275139.a 1 = 8 := by
  have h := T_eq_six_mul_a 0
  simp only [Nat.zero_add] at h
  rw [T_one] at h
  omega

/-- Characterization of `Cond offs` for `n = 2`. -/
private lemma cond_two_iff (x : Fin 2 → Row) :
    OMA.S_oeis_a275139.Cond OMA.S_oeis_a275139.offs x ↔
      ValidRow (x 0) ∧ ValidRow (x 1) ∧ Compat (x 0) (x 1) := by
  constructor
  · intro hx
    refine ⟨⟨hx 0 0 1 0 (by simp [OMA.S_oeis_a275139.offs]),
        hx 0 0 2 1 (by simp [OMA.S_oeis_a275139.offs]),
        hx 0 0 3 2 (by simp [OMA.S_oeis_a275139.offs]),
        hx 0 0 4 3 (by simp [OMA.S_oeis_a275139.offs])⟩,
      ⟨hx 1 1 1 0 (by simp [OMA.S_oeis_a275139.offs]),
        hx 1 1 2 1 (by simp [OMA.S_oeis_a275139.offs]),
        hx 1 1 3 2 (by simp [OMA.S_oeis_a275139.offs]),
        hx 1 1 4 3 (by simp [OMA.S_oeis_a275139.offs])⟩,
      ⟨(hx 1 0 2 0 (by simp [OMA.S_oeis_a275139.offs])).symm,
        (hx 1 0 3 1 (by simp [OMA.S_oeis_a275139.offs])).symm,
        (hx 1 0 4 2 (by simp [OMA.S_oeis_a275139.offs])).symm⟩⟩
  · rintro ⟨hr0, hr1, hcmp⟩ i i' j j' hmem
    simp only [OMA.S_oeis_a275139.offs, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;> simp at hmem ⊢
    all_goals first
      | exact hr0.1 | exact hr0.2.1 | exact hr0.2.2.1 | exact hr0.2.2.2
      | exact hr1.1 | exact hr1.2.1 | exact hr1.2.2.1 | exact hr1.2.2.2
      | exact hcmp.1.symm | exact hcmp.2.1.symm | exact hcmp.2.2.symm

/-- Splitting `Cond offs` for `k + 3` rows into prefix `k + 2` rows plus last row. -/
private lemma cond_succ_iff (k : ℕ) (x : Fin (k + 3) → Row) :
    OMA.S_oeis_a275139.Cond OMA.S_oeis_a275139.offs x ↔
      OMA.S_oeis_a275139.Cond OMA.S_oeis_a275139.offs (fun i : Fin (k + 2) => x i.castSucc) ∧
      ValidRow (x (Fin.last (k + 2))) ∧
      Compat (x ⟨k + 1, by omega⟩) (x (Fin.last (k + 2))) ∧
      Compat (x ⟨k, by omega⟩) (x (Fin.last (k + 2))) := by
  have hk0 : k < k + 3 := by omega
  have hk1 : k + 1 < k + 3 := by omega
  constructor
  · intro hx
    refine ⟨fun i i' j j' hmem => hx i.castSucc i'.castSucc j j' (by simpa using hmem),
      ⟨hx (Fin.last (k + 2)) (Fin.last (k + 2)) 1 0 (by simp [OMA.S_oeis_a275139.offs]),
       hx (Fin.last (k + 2)) (Fin.last (k + 2)) 2 1 (by simp [OMA.S_oeis_a275139.offs]),
       hx (Fin.last (k + 2)) (Fin.last (k + 2)) 3 2 (by simp [OMA.S_oeis_a275139.offs]),
       hx (Fin.last (k + 2)) (Fin.last (k + 2)) 4 3 (by simp [OMA.S_oeis_a275139.offs])⟩,
      ⟨(hx (Fin.last (k + 2)) ⟨k + 1, hk1⟩ 2 0 (by simp [OMA.S_oeis_a275139.offs])).symm,
       (hx (Fin.last (k + 2)) ⟨k + 1, hk1⟩ 3 1 (by simp [OMA.S_oeis_a275139.offs])).symm,
       (hx (Fin.last (k + 2)) ⟨k + 1, hk1⟩ 4 2 (by simp [OMA.S_oeis_a275139.offs])).symm⟩,
      ⟨(hx (Fin.last (k + 2)) ⟨k, hk0⟩ 2 0 (by simp [OMA.S_oeis_a275139.offs])).symm,
       (hx (Fin.last (k + 2)) ⟨k, hk0⟩ 3 1 (by simp [OMA.S_oeis_a275139.offs])).symm,
       (hx (Fin.last (k + 2)) ⟨k, hk0⟩ 4 2 (by simp [OMA.S_oeis_a275139.offs])).symm⟩⟩
  · rintro ⟨hinit, hlast, hcmp1, hcmp2⟩ i i' j j' hmem
    simp only [OMA.S_oeis_a275139.offs, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem
    by_cases hi : i.val < k + 2
    · have hi' : i'.val < k + 2 := by
        rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hres := hinit ⟨i.val, hi⟩ ⟨i'.val, hi'⟩ j j' (by
        simp only [OMA.S_oeis_a275139.offs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        exact hmem)
      simpa using hres
    · have hil : i = Fin.last (k + 2) := Fin.ext (by simp [Fin.last]; omega)
      subst hil
      rcases hmem with ⟨hdi, hdj⟩ | ⟨hdi, hdj⟩ | ⟨hdi, hdj⟩
      · have hi'v : i'.val = k := by simp [Fin.last] at hdi; omega
        have hi' : i' = ⟨k, hk0⟩ := Fin.ext hi'v
        rw [hi']
        fin_cases j <;> fin_cases j' <;> simp at hdj ⊢
        · exact hcmp2.1.symm
        · exact hcmp2.2.1.symm
        · exact hcmp2.2.2.symm
      · have hi'v : i'.val = k + 1 := by simp [Fin.last] at hdi; omega
        have hi' : i' = ⟨k + 1, hk1⟩ := Fin.ext hi'v
        rw [hi']
        fin_cases j <;> fin_cases j' <;> simp at hdj ⊢
        · exact hcmp1.1.symm
        · exact hcmp1.2.1.symm
        · exact hcmp1.2.2.symm
      · have hi' : i' = Fin.last (k + 2) := Fin.ext (by simp [Fin.last] at hdi ⊢; omega)
        rw [hi']
        fin_cases j <;> fin_cases j' <;> simp at hdj ⊢
        · exact hlast.1
        · exact hlast.2.1
        · exact hlast.2.2.1
        · exact hlast.2.2.2

/-- Count of valid `(k + 2) × 5` arrays whose last two rows have head triples `(p2, p1)`. -/
private def N (k : ℕ) (p2 p1 : Triple) : ℕ :=
  ((univ : Finset (Fin (k + 2) → Row)).filter (fun x =>
    OMA.S_oeis_a275139.Cond OMA.S_oeis_a275139.offs x ∧
    head3 (x ⟨k, by omega⟩) = p2 ∧
    head3 (x ⟨k + 1, by omega⟩) = p1)).card

private lemma T_eq_sum_N (k : ℕ) :
    T (k + 2) = ∑ p2 : Triple, ∑ p1 : Triple, N k p2 p1 := by
  rw [T, ← Fintype.sum_prod_type']
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun x : Fin (k + 2) → Row => (head3 (x ⟨k, by omega⟩), head3 (x ⟨k + 1, by omega⟩)))
    (s := (univ : Finset (Fin (k + 2) → Row)).filter
      (fun x => OMA.S_oeis_a275139.Cond OMA.S_oeis_a275139.offs x))
    (t := (univ : Finset (Triple × Triple)))
    (fun _ _ => mem_univ _)
  rw [hpart]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [N, Finset.filter_filter]
  congr 1
  ext x
  simp [Prod.ext_iff, and_assoc]

/-- Transition weight: number of completions `(r3, r4)` for a new row with head `q` after `(p2, p1)`. -/
private def ValidExt (p2 p1 q : Triple) (e : Fin 3 × Fin 3) : Prop :=
  ValidTriple q ∧
  q.2.2 ≠ e.1 ∧ e.1 ≠ e.2 ∧
  q.2.2 ≠ p1.1 ∧ e.1 ≠ p1.2.1 ∧ e.2 ≠ p1.2.2 ∧
  q.2.2 ≠ p2.1 ∧ e.1 ≠ p2.2.1 ∧ e.2 ≠ p2.2.2

private instance (p2 p1 q : Triple) : DecidablePred (ValidExt p2 p1 q) := fun e => by
  unfold ValidExt; infer_instance

private def W (p2 p1 q : Triple) : ℕ :=
  ((univ : Finset (Fin 3 × Fin 3)).filter (ValidExt p2 p1 q)).card

/-- Fast O(1) evaluator for `W`. -/
private def cntR4 (r3 a b : Fin 3) : ℕ :=
  (if (0 : Fin 3) ≠ r3 ∧ (0 : Fin 3) ≠ a ∧ (0 : Fin 3) ≠ b then 1 else 0) +
  (if (1 : Fin 3) ≠ r3 ∧ (1 : Fin 3) ≠ a ∧ (1 : Fin 3) ≠ b then 1 else 0) +
  (if (2 : Fin 3) ≠ r3 ∧ (2 : Fin 3) ≠ a ∧ (2 : Fin 3) ≠ b then 1 else 0)

private def Wfast (p2 p1 q : Triple) : ℕ :=
  if ValidTriple q ∧ q.2.2 ≠ p1.1 ∧ q.2.2 ≠ p2.1 then
    (if (0 : Fin 3) ≠ q.2.2 ∧ (0 : Fin 3) ≠ p1.2.1 ∧ (0 : Fin 3) ≠ p2.2.1 then cntR4 0 p1.2.2 p2.2.2 else 0) +
    (if (1 : Fin 3) ≠ q.2.2 ∧ (1 : Fin 3) ≠ p1.2.1 ∧ (1 : Fin 3) ≠ p2.2.1 then cntR4 1 p1.2.2 p2.2.2 else 0) +
    (if (2 : Fin 3) ≠ q.2.2 ∧ (2 : Fin 3) ≠ p1.2.1 ∧ (2 : Fin 3) ≠ p2.2.1 then cntR4 2 p1.2.2 p2.2.2 else 0)
  else 0

private lemma W_eq_Wfast (p2 p1 q : Triple) : W p2 p1 q = Wfast p2 p1 q := by
  rw [W, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Wfast, cntR4, ValidExt]
  by_cases hq : ValidTriple q ∧ q.2.2 ≠ p1.1 ∧ q.2.2 ≠ p2.1
  · rw [if_pos hq]
    rcases hq with ⟨hvt, h1, h2⟩
    have hstep : ∀ r3 : Fin 3,
        ((if ValidTriple q ∧ q.2.2 ≠ r3 ∧ r3 ≠ 0 ∧ q.2.2 ≠ p1.1 ∧ r3 ≠ p1.2.1 ∧ (0 : Fin 3) ≠ p1.2.2 ∧
            q.2.2 ≠ p2.1 ∧ r3 ≠ p2.2.1 ∧ (0 : Fin 3) ≠ p2.2.2 then 1 else 0) +
         (if ValidTriple q ∧ q.2.2 ≠ r3 ∧ r3 ≠ 1 ∧ q.2.2 ≠ p1.1 ∧ r3 ≠ p1.2.1 ∧ (1 : Fin 3) ≠ p1.2.2 ∧
            q.2.2 ≠ p2.1 ∧ r3 ≠ p2.2.1 ∧ (1 : Fin 3) ≠ p2.2.2 then 1 else 0) +
         (if ValidTriple q ∧ q.2.2 ≠ r3 ∧ r3 ≠ 2 ∧ q.2.2 ≠ p1.1 ∧ r3 ≠ p1.2.1 ∧ (2 : Fin 3) ≠ p1.2.2 ∧
            q.2.2 ≠ p2.1 ∧ r3 ≠ p2.2.1 ∧ (2 : Fin 3) ≠ p2.2.2 then 1 else 0)) =
        (if r3 ≠ q.2.2 ∧ r3 ≠ p1.2.1 ∧ r3 ≠ p2.2.1 then
          (if (0 : Fin 3) ≠ r3 ∧ (0 : Fin 3) ≠ p1.2.2 ∧ (0 : Fin 3) ≠ p2.2.2 then 1 else 0) +
          (if (1 : Fin 3) ≠ r3 ∧ (1 : Fin 3) ≠ p1.2.2 ∧ (1 : Fin 3) ≠ p2.2.2 then 1 else 0) +
          (if (2 : Fin 3) ≠ r3 ∧ (2 : Fin 3) ≠ p1.2.2 ∧ (2 : Fin 3) ≠ p2.2.2 then 1 else 0)
        else 0) := by
      intro r3
      by_cases hr3 : r3 ≠ q.2.2 ∧ r3 ≠ p1.2.1 ∧ r3 ≠ p2.2.1
      · rw [if_pos hr3]
        congr 1; congr 1
        · congr 1; exact propext ⟨fun h => ⟨h.2.2.1.symm, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩,
            fun h => ⟨hvt, hr3.1.symm, h.1.symm, h1, hr3.2.1, h.2.1, h2, hr3.2.2, h.2.2⟩⟩
        · congr 1; exact propext ⟨fun h => ⟨h.2.2.1.symm, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩,
            fun h => ⟨hvt, hr3.1.symm, h.1.symm, h1, hr3.2.1, h.2.1, h2, hr3.2.2, h.2.2⟩⟩
        · congr 1; exact propext ⟨fun h => ⟨h.2.2.1.symm, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩,
            fun h => ⟨hvt, hr3.1.symm, h.1.symm, h1, hr3.2.1, h.2.1, h2, hr3.2.2, h.2.2⟩⟩
      · rw [if_neg hr3]
        have hf : ∀ r4 : Fin 3, ¬(ValidTriple q ∧ q.2.2 ≠ r3 ∧ r3 ≠ r4 ∧ q.2.2 ≠ p1.1 ∧
            r3 ≠ p1.2.1 ∧ r4 ≠ p1.2.2 ∧ q.2.2 ≠ p2.1 ∧ r3 ≠ p2.2.1 ∧ r4 ≠ p2.2.2) :=
          fun _ h => hr3 ⟨h.2.1.symm, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
        simp [hf]
    rw [hstep 0, hstep 1, hstep 2]
  · rw [if_neg hq]
    have hf : ∀ r3 r4 : Fin 3, ¬(ValidTriple q ∧ q.2.2 ≠ r3 ∧ r3 ≠ r4 ∧ q.2.2 ≠ p1.1 ∧
        r3 ≠ p1.2.1 ∧ r4 ≠ p1.2.2 ∧ q.2.2 ≠ p2.1 ∧ r3 ≠ p2.2.1 ∧ r4 ≠ p2.2.2) :=
      fun _ _ h => hq ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.2.1⟩
    simp only [hf, ↓reduceIte, add_zero]

/-- Recurrence for `N (k + 1) p1 q`. -/
private lemma N_succ (k : ℕ) (p1 q : Triple) :
    N (k + 1) p1 q = ∑ p2 : Triple, N k p2 p1 * W p2 p1 q := by
  rw [N]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun x : Fin (k + 3) → Row => head3 (x ⟨k, by omega⟩))
    (s := (univ : Finset (Fin (k + 3) → Row)).filter (fun x =>
      OMA.S_oeis_a275139.Cond OMA.S_oeis_a275139.offs x ∧
      head3 (x ⟨k + 1, by omega⟩) = p1 ∧
      head3 (x ⟨k + 2, by omega⟩) = q))
    (t := (univ : Finset Triple))
    (fun _ _ => mem_univ _)
  rw [hpart]
  refine Finset.sum_congr rfl fun p2 _ => ?_
  rw [Finset.filter_filter, N, W, ← Finset.card_product]
  refine Finset.card_bij
    (fun x _ => (fun i : Fin (k + 2) => x i.castSucc, (x (Fin.last (k + 2)) 3, x (Fin.last (k + 2)) 4)))
    ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx
    rcases hx with ⟨_, ⟨hcond, hp1, hq⟩, hp2⟩
    rw [cond_succ_iff] at hcond
    rcases hcond with ⟨hinit, hlast, hcmp1, hcmp2⟩
    rw [mem_product, mem_filter, mem_filter]
    refine ⟨⟨mem_univ _, hinit, hp2, hp1⟩, ⟨mem_univ _, ?_⟩⟩
    have hq0 : x (Fin.last (k + 2)) 0 = q.1 := congr_arg Prod.fst hq
    have hq1 : x (Fin.last (k + 2)) 1 = q.2.1 := congr_arg (fun t : Triple => t.2.1) hq
    have hq2 : x (Fin.last (k + 2)) 2 = q.2.2 := congr_arg (fun t : Triple => t.2.2) hq
    have hp10 : x ⟨k + 1, by omega⟩ 0 = p1.1 := congr_arg Prod.fst hp1
    have hp11 : x ⟨k + 1, by omega⟩ 1 = p1.2.1 := congr_arg (fun t : Triple => t.2.1) hp1
    have hp12 : x ⟨k + 1, by omega⟩ 2 = p1.2.2 := congr_arg (fun t : Triple => t.2.2) hp1
    have hp20 : x ⟨k, by omega⟩ 0 = p2.1 := congr_arg Prod.fst hp2
    have hp21 : x ⟨k, by omega⟩ 1 = p2.2.1 := congr_arg (fun t : Triple => t.2.1) hp2
    have hp22 : x ⟨k, by omega⟩ 2 = p2.2.2 := congr_arg (fun t : Triple => t.2.2) hp2
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hq0, ← hq1]; exact hlast.1
    · rw [← hq1, ← hq2]; exact hlast.2.1
    · rw [← hq2]; exact hlast.2.2.1
    · exact hlast.2.2.2
    · rw [← hq2, ← hp10]; exact hcmp1.1
    · rw [← hp11]; exact hcmp1.2.1
    · rw [← hp12]; exact hcmp1.2.2
    · rw [← hq2, ← hp20]; exact hcmp2.1
    · rw [← hp21]; exact hcmp2.2.1
    · rw [← hp22]; exact hcmp2.2.2
  · intro x1 hx1 x2 hx2 heq
    rw [mem_filter] at hx1 hx2
    have hinit : (fun i : Fin (k + 2) => x1 i.castSucc) = (fun i : Fin (k + 2) => x2 i.castSucc) :=
      congr_arg Prod.fst heq
    have htail : (x1 (Fin.last (k + 2)) 3, x1 (Fin.last (k + 2)) 4) =
        (x2 (Fin.last (k + 2)) 3, x2 (Fin.last (k + 2)) 4) := congr_arg Prod.snd heq
    funext i
    refine Fin.lastCases ?_ (fun j => congr_fun hinit j) i
    rw [← mkRow_eta (x1 (Fin.last (k + 2))), ← mkRow_eta (x2 (Fin.last (k + 2))),
      htail, show head3 (x1 (Fin.last (k + 2))) = q from hx1.2.1.2.2,
      show head3 (x2 (Fin.last (k + 2))) = q from hx2.2.1.2.2]
  · intro y hy
    rw [mem_product, mem_filter, mem_filter] at hy
    rcases hy with ⟨⟨_, hinit, hp2, hp1⟩, ⟨_, hvt, h23, h34, hc10, hc11, hc12, hc20, hc21, hc22⟩⟩
    let x : Fin (k + 3) → Row := Fin.snoc y.1 (mkRow q y.2)
    refine ⟨x, ?_, ?_⟩
    · rw [mem_filter]
      have hxinit : (fun i : Fin (k + 2) => x i.castSucc) = y.1 := by
        funext i; simp [x]
      have hxlast : x (Fin.last (k + 2)) = mkRow q y.2 := by
        simp [x]
      have hxk : x ⟨k, by omega⟩ = y.1 ⟨k, by omega⟩ := by
        have := congr_fun hxinit ⟨k, by omega⟩; simpa using this
      have hxk1 : x ⟨k + 1, by omega⟩ = y.1 ⟨k + 1, by omega⟩ := by
        have := congr_fun hxinit ⟨k + 1, by omega⟩; simpa using this
      have hp10 : x ⟨k + 1, by omega⟩ 0 = p1.1 := by rw [hxk1]; exact congr_arg Prod.fst hp1
      have hp11 : x ⟨k + 1, by omega⟩ 1 = p1.2.1 := by rw [hxk1]; exact congr_arg (fun t : Triple => t.2.1) hp1
      have hp12 : x ⟨k + 1, by omega⟩ 2 = p1.2.2 := by rw [hxk1]; exact congr_arg (fun t : Triple => t.2.2) hp1
      have hp20 : x ⟨k, by omega⟩ 0 = p2.1 := by rw [hxk]; exact congr_arg Prod.fst hp2
      have hp21 : x ⟨k, by omega⟩ 1 = p2.2.1 := by rw [hxk]; exact congr_arg (fun t : Triple => t.2.1) hp2
      have hp22 : x ⟨k, by omega⟩ 2 = p2.2.2 := by rw [hxk]; exact congr_arg (fun t : Triple => t.2.2) hp2
      refine ⟨mem_univ _, ⟨(cond_succ_iff k x).mpr ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · rwa [hxinit]
      · rw [hxlast]; exact ⟨hvt.1, hvt.2, h23, h34⟩
      · rw [hxlast, Compat, hp10, hp11, hp12]; exact ⟨hc10, hc11, hc12⟩
      · rw [hxlast, Compat, hp20, hp21, hp22]; exact ⟨hc20, hc21, hc22⟩
      · rw [hxk1]; exact hp1
      · rw [show (⟨k + 2, by omega⟩ : Fin (k + 3)) = Fin.last (k + 2) from rfl, hxlast]; rfl
      · rw [hxk]; exact hp2
    · apply Prod.ext
      · funext i; simp [x]
      · simp [x, mkRow]

/-- The 3-parameter class function partitioning all `Triple × Triple` pairs into 3 nonzero classes. -/
private def val (cA cB cC : ℕ) (p2 p1 : Triple) : ℕ :=
  if ValidTriple p2 ∧ ValidTriple p1 ∧ p1.2.2 ≠ p2.1 then
    if p1.2.2 = p2.2.1 then cB
    else if p2.1 = p2.2.2 then cA
    else cC
  else 0

private lemma val_decomp (cA cB cC : ℕ) (p2 p1 : Triple) :
    val cA cB cC p2 p1 =
      cA * val 1 0 0 p2 p1 + cB * val 0 1 0 p2 p1 + cC * val 0 0 1 p2 p1 := by
  unfold val
  split_ifs <;> ring

/-- Explicit list of all 12 valid triples for fast kernel verification. -/
private def validTripleList : List Triple :=
  [(0, 1, 0), (0, 1, 2), (0, 2, 0), (0, 2, 1),
   (1, 0, 1), (1, 0, 2), (1, 2, 0), (1, 2, 1),
   (2, 0, 1), (2, 0, 2), (2, 1, 0), (2, 1, 2)]

private lemma validTripleList_nodup : validTripleList.Nodup := by decide

private lemma mem_validTripleList (t : Triple) : t ∈ validTripleList ↔ ValidTriple t := by
  revert t; decide

private lemma sum_over_validTripleList (f : Triple → ℕ)
    (hf : ∀ t, ¬ ValidTriple t → f t = 0) :
    ∑ t : Triple, f t = (validTripleList.map f).sum := by
  rw [← List.sum_toFinset _ validTripleList_nodup]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot => ?_
  rw [List.mem_toFinset, mem_validTripleList] at hnot
  exact hf t hnot

private lemma val_step_A_list :
    ∀ p1 ∈ validTripleList, ∀ q ∈ validTripleList,
      (validTripleList.map (fun p2 => val 1 0 0 p2 p1 * Wfast p2 p1 q)).sum = val 1 2 1 p1 q := by
  decide

private lemma val_step_B_list :
    ∀ p1 ∈ validTripleList, ∀ q ∈ validTripleList,
      (validTripleList.map (fun p2 => val 0 1 0 p2 p1 * Wfast p2 p1 q)).sum = val 0 1 2 p1 q := by
  decide

private lemma val_step_C_list :
    ∀ p1 ∈ validTripleList, ∀ q ∈ validTripleList,
      (validTripleList.map (fun p2 => val 0 0 1 p2 p1 * Wfast p2 p1 q)).sum = val 2 3 1 p1 q := by
  decide

private lemma val_step_basis (a0 b0 c0 a1 b1 c1 : ℕ)
    (hlist : ∀ p1 ∈ validTripleList, ∀ q ∈ validTripleList,
      (validTripleList.map (fun p2 => val a0 b0 c0 p2 p1 * Wfast p2 p1 q)).sum =
        val a1 b1 c1 p1 q)
    (p1 q : Triple) :
    ∑ p2 : Triple, val a0 b0 c0 p2 p1 * W p2 p1 q = val a1 b1 c1 p1 q := by
  simp_rw [W_eq_Wfast]
  by_cases hp1 : ValidTriple p1
  · by_cases hq : ValidTriple q
    · rw [sum_over_validTripleList]
      · exact hlist p1 ((mem_validTripleList p1).mpr hp1) q ((mem_validTripleList q).mpr hq)
      · intro t ht; simp [val, ht]
    · have hlhs : ∀ p2, val a0 b0 c0 p2 p1 * Wfast p2 p1 q = 0 := fun p2 => by
        simp [Wfast, hq]
      rw [Finset.sum_eq_zero (fun p2 _ => hlhs p2)]
      simp [val, hq]
  · have hlhs : ∀ p2, val a0 b0 c0 p2 p1 * Wfast p2 p1 q = 0 := fun p2 => by
      simp [val, hp1]
    rw [Finset.sum_eq_zero (fun p2 _ => hlhs p2)]
    simp [val, hp1]

private lemma val_step (cA cB cC : ℕ) (p1 q : Triple) :
    ∑ p2 : Triple, val cA cB cC p2 p1 * W p2 p1 q =
      val (cA + 2 * cC) (2 * cA + cB + 3 * cC) (cA + 2 * cB + cC) p1 q := by
  have hterm : ∀ p2, val cA cB cC p2 p1 * W p2 p1 q =
      cA * (val 1 0 0 p2 p1 * W p2 p1 q) +
      cB * (val 0 1 0 p2 p1 * W p2 p1 q) +
      cC * (val 0 0 1 p2 p1 * W p2 p1 q) := fun p2 => by
    rw [val_decomp cA cB cC p2 p1]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [val_step_basis 1 0 0 1 2 1 val_step_A_list,
    val_step_basis 0 1 0 0 1 2 val_step_B_list,
    val_step_basis 0 0 1 2 3 1 val_step_C_list,
    val_decomp (cA + 2 * cC) (2 * cA + cB + 3 * cC) (cA + 2 * cB + cC),
    val_decomp 1 2 1, val_decomp 0 1 2, val_decomp 2 3 1]
  ring

/-- Base case `N 0 p2 p1 = val 8 12 4 p2 p1`. -/
private def initCount (p2 p1 : Triple) : ℕ :=
  ((univ : Finset ((Fin 3 × Fin 3) × (Fin 3 × Fin 3))).filter (fun ee =>
    ValidRow (mkRow p2 ee.1) ∧ ValidRow (mkRow p1 ee.2) ∧
    Compat (mkRow p2 ee.1) (mkRow p1 ee.2))).card

private lemma initCount_eq : ∀ p2 p1 : Triple, initCount p2 p1 = val 8 12 4 p2 p1 := by
  decide

private lemma N_zero (p2 p1 : Triple) : N 0 p2 p1 = val 8 12 4 p2 p1 := by
  rw [← initCount_eq, N, initCount]
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hcond, hp2, hp1⟩ =>
        ⟨((x 0 3, x 0 4), (x 1 3, x 1 4)), by
          have h2 := (cond_two_iff x).mp hcond
          have h0 : mkRow p2 (x 0 3, x 0 4) = x 0 := by rw [← hp2]; exact mkRow_eta (x 0)
          have h1 : mkRow p1 (x 1 3, x 1 4) = x 1 := by rw [← hp1]; exact mkRow_eta (x 1)
          rw [h0, h1]
          exact h2⟩
      invFun := fun ⟨ee, hee⟩ =>
        let x : Fin 2 → Row := fun i => match i with | ⟨0, _⟩ => mkRow p2 ee.1 | ⟨1, _⟩ => mkRow p1 ee.2
        ⟨x, (cond_two_iff x).mpr hee, rfl, rfl⟩
      left_inv := fun ⟨x, _, hp2, hp1⟩ => by
        apply Subtype.ext
        funext i
        fin_cases i
        · change mkRow p2 (x 0 3, x 0 4) = x 0
          rw [← hp2]; exact mkRow_eta (x 0)
        · change mkRow p1 (x 1 3, x 1 4) = x 1
          rw [← hp1]; exact mkRow_eta (x 1)
      right_inv := fun ⟨ee, _⟩ => by
        apply Subtype.ext
        rfl }

/-- The 3-state linear recurrence `(seqA, seqB, seqC)`. -/
private def seqABC : ℕ → ℕ × ℕ × ℕ
  | 0 => (8, 12, 4)
  | k + 1 =>
    let s := seqABC k
    (s.1 + 2 * s.2.2, 2 * s.1 + s.2.1 + 3 * s.2.2, s.1 + 2 * s.2.1 + s.2.2)

private lemma N_eq_val (k : ℕ) (p2 p1 : Triple) :
    N k p2 p1 = val (seqABC k).1 (seqABC k).2.1 (seqABC k).2.2 p2 p1 := by
  induction k generalizing p2 p1 with
  | zero => exact N_zero p2 p1
  | succ k ih =>
    rw [N_succ]
    simp_rw [ih]
    exact val_step (seqABC k).1 (seqABC k).2.1 (seqABC k).2.2 p2 p1

private lemma sum_val_A : ∑ p2 : Triple, ∑ p1 : Triple, val 1 0 0 p2 p1 = 24 := by decide
private lemma sum_val_B : ∑ p2 : Triple, ∑ p1 : Triple, val 0 1 0 p2 p1 = 48 := by decide
private lemma sum_val_C : ∑ p2 : Triple, ∑ p1 : Triple, val 0 0 1 p2 p1 = 24 := by decide

private lemma a_shift_eq (k : ℕ) :
    OMA.S_oeis_a275139.a (k + 2) =
      4 * (seqABC k).1 + 8 * (seqABC k).2.1 + 4 * (seqABC k).2.2 := by
  have hT := T_eq_six_mul_a (k + 1)
  rw [T_eq_sum_N] at hT
  have hterm : ∀ p2 p1, N k p2 p1 =
      (seqABC k).1 * val 1 0 0 p2 p1 +
      (seqABC k).2.1 * val 0 1 0 p2 p1 +
      (seqABC k).2.2 * val 0 0 1 p2 p1 := fun p2 p1 => by
    rw [N_eq_val, val_decomp]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum] at hT
  rw [sum_val_A, sum_val_B, sum_val_C, show k + 1 + 1 = k + 2 by omega] at hT
  omega

private lemma a_two : OMA.S_oeis_a275139.a 2 = 144 := by
  simpa [seqABC] using a_shift_eq 0

private lemma a_three : OMA.S_oeis_a275139.a 3 = 528 := by
  simpa [seqABC] using a_shift_eq 1

private lemma a_four : OMA.S_oeis_a275139.a 4 = 2320 := by
  simpa [seqABC] using a_shift_eq 2

private lemma a_rec (k : ℕ) :
    OMA.S_oeis_a275139.a (k + 5) =
      3 * OMA.S_oeis_a275139.a (k + 4) +
      5 * OMA.S_oeis_a275139.a (k + 3) +
      OMA.S_oeis_a275139.a (k + 2) := by
  rw [a_shift_eq (k + 3), a_shift_eq (k + 2), a_shift_eq (k + 1), a_shift_eq k]
  simp only [seqABC]
  ring

/-- Part 1: Generating function identity in `PowerSeries ℚ`. -/
private lemma gf_proof :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (OMA.S_oeis_a275139.a n : ℚ)) *
        ((1 + X) * (1 - 4 * X - X ^ 2)) =
      8 * X * (1 + 15 * X + 7 * X ^ 2 + X ^ 3) := by
  set A : PowerSeries ℚ :=
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (OMA.S_oeis_a275139.a n : ℚ))
  have hC3 : (PowerSeries.C (3 : ℚ) : PowerSeries ℚ) = 3 := map_ofNat PowerSeries.C 3
  have hC5 : (PowerSeries.C (5 : ℚ) : PowerSeries ℚ) = 5 := map_ofNat PowerSeries.C 5
  have hC8 : (PowerSeries.C (8 : ℚ) : PowerSeries ℚ) = 8 := map_ofNat PowerSeries.C 8
  have hC56 : (PowerSeries.C (56 : ℚ) : PowerSeries ℚ) = 56 := map_ofNat PowerSeries.C 56
  have hC120 : (PowerSeries.C (120 : ℚ) : PowerSeries ℚ) = 120 := map_ofNat PowerSeries.C 120
  have hlhs : A * ((1 + X) * (1 - 4 * X - X ^ 2)) =
      A - PowerSeries.C (3 : ℚ) * (X * A) - PowerSeries.C (5 : ℚ) * (X ^ 2 * A) - X ^ 3 * A := by
    rw [hC3, hC5]; ring
  have hrhs : (8 : PowerSeries ℚ) * X * (1 + 15 * X + 7 * X ^ 2 + X ^ 3) =
      PowerSeries.C (8 : ℚ) * X ^ 1 + PowerSeries.C (120 : ℚ) * X ^ 2 +
      PowerSeries.C (56 : ℚ) * X ^ 3 + PowerSeries.C (8 : ℚ) * X ^ 4 := by
    rw [hC8, hC56, hC120]; ring
  rw [hlhs, hrhs]
  ext n
  rw [map_sub, map_sub, map_sub, map_add, map_add, map_add,
    coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_X_pow, coeff_X_pow, coeff_X_pow, coeff_X_pow]
  have hA : ∀ m, coeff m A = if m = 0 then (0 : ℚ) else (OMA.S_oeis_a275139.a m : ℚ) := fun m => by
    simp [A]
  match n with
  | 0 =>
    rw [hA 0, coeff_zero_X_mul, coeff_X_pow_mul' (n := 2) (d := 0),
      coeff_X_pow_mul' (n := 3) (d := 0)]
    norm_num
  | 1 =>
    rw [hA 1, coeff_succ_X_mul, hA 0, coeff_X_pow_mul' (n := 2) (d := 1),
      coeff_X_pow_mul' (n := 3) (d := 1)]
    norm_num [a_one]
  | 2 =>
    rw [hA 2, coeff_succ_X_mul, hA 1, coeff_X_pow_mul' (n := 2) (d := 2),
      coeff_X_pow_mul' (n := 3) (d := 2)]
    simp [hA 0, a_one, a_two]; norm_num
  | 3 =>
    rw [hA 3, coeff_succ_X_mul, hA 2, coeff_X_pow_mul' (n := 2) (d := 3),
      coeff_X_pow_mul' (n := 3) (d := 3)]
    simp [hA 0, hA 1, a_one, a_two, a_three]; norm_num
  | 4 =>
    rw [hA 4, coeff_succ_X_mul, hA 3, coeff_X_pow_mul' (n := 2) (d := 4),
      coeff_X_pow_mul' (n := 3) (d := 4)]
    simp [hA 1, hA 2, a_one, a_two, a_three, a_four]; norm_num
  | k + 5 =>
    have hApos : ∀ m, coeff (m + 1) A = (OMA.S_oeis_a275139.a (m + 1) : ℚ) := fun m => by
      simp [A]
    have hX2 : coeff (k + 5) (X ^ 2 * A) = (OMA.S_oeis_a275139.a (k + 3) : ℚ) := by
      rw [coeff_X_pow_mul' (n := 2) (d := k + 5), if_pos (by omega), show k + 5 - 2 = k + 3 by omega,
        hApos (k + 2)]
    have hX3 : coeff (k + 5) (X ^ 3 * A) = (OMA.S_oeis_a275139.a (k + 2) : ℚ) := by
      rw [coeff_X_pow_mul' (n := 3) (d := k + 5), if_pos (by omega), show k + 5 - 3 = k + 2 by omega,
        hApos (k + 1)]
    rw [hApos (k + 4), coeff_succ_X_mul, hApos (k + 3), hX2, hX3]
    have hn1 : k + 5 ≠ 1 := by omega
    have hn2 : k + 5 ≠ 2 := by omega
    have hn3 : k + 5 ≠ 3 := by omega
    have hn4 : k + 5 ≠ 4 := by omega
    simp only [hn1, hn2, hn3, hn4, ↓reduceIte, mul_zero, add_zero]
    have hrecQ : (OMA.S_oeis_a275139.a (k + 5) : ℚ) =
        3 * (OMA.S_oeis_a275139.a (k + 4) : ℚ) +
        5 * (OMA.S_oeis_a275139.a (k + 3) : ℚ) +
        (OMA.S_oeis_a275139.a (k + 2) : ℚ) := by
      exact_mod_cast a_rec k
    linarith

/-- Part 2: Real closed form for `n > 1`. -/
private noncomputable def closedForm (n : ℕ) : ℝ :=
  8 * (2 * (-1 : ℝ) ^ n -
    (2 * ((2 - Real.sqrt 5) ^ n - (2 + Real.sqrt 5) ^ n)) / Real.sqrt 5)

private lemma closedForm_rec (k : ℕ) :
    closedForm (k + 5) =
      3 * closedForm (k + 4) + 5 * closedForm (k + 3) + closedForm (k + 2) := by
  unfold closedForm
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hα : (2 - Real.sqrt 5) ^ 2 = 4 * (2 - Real.sqrt 5) + 1 := by
    nlinarith [hsq]
  have hβ : (2 + Real.sqrt 5) ^ 2 = 4 * (2 + Real.sqrt 5) + 1 := by
    nlinarith [hsq]
  have hα3 : (2 - Real.sqrt 5) ^ (k + 5) =
      3 * (2 - Real.sqrt 5) ^ (k + 4) + 5 * (2 - Real.sqrt 5) ^ (k + 3) +
      (2 - Real.sqrt 5) ^ (k + 2) := by
    calc
      (2 - Real.sqrt 5) ^ (k + 5)
        = (2 - Real.sqrt 5) ^ (k + 2) * (2 - Real.sqrt 5) ^ 3 := by rw [← pow_add]
      _ = (2 - Real.sqrt 5) ^ (k + 2) *
            (3 * (2 - Real.sqrt 5) ^ 2 + 5 * (2 - Real.sqrt 5) + 1) := by
          congr 1; nlinarith [hα]
      _ = 3 * (2 - Real.sqrt 5) ^ (k + 4) + 5 * (2 - Real.sqrt 5) ^ (k + 3) +
            (2 - Real.sqrt 5) ^ (k + 2) := by
          have : (2 - Real.sqrt 5) ^ (k + 4) = (2 - Real.sqrt 5) ^ (k + 2) * (2 - Real.sqrt 5) ^ 2 :=
            pow_add _ (k + 2) 2
          have : (2 - Real.sqrt 5) ^ (k + 3) = (2 - Real.sqrt 5) ^ (k + 2) * (2 - Real.sqrt 5) :=
            pow_succ _ (k + 2)
          linarith
  have hβ3 : (2 + Real.sqrt 5) ^ (k + 5) =
      3 * (2 + Real.sqrt 5) ^ (k + 4) + 5 * (2 + Real.sqrt 5) ^ (k + 3) +
      (2 + Real.sqrt 5) ^ (k + 2) := by
    calc
      (2 + Real.sqrt 5) ^ (k + 5)
        = (2 + Real.sqrt 5) ^ (k + 2) * (2 + Real.sqrt 5) ^ 3 := by rw [← pow_add]
      _ = (2 + Real.sqrt 5) ^ (k + 2) *
            (3 * (2 + Real.sqrt 5) ^ 2 + 5 * (2 + Real.sqrt 5) + 1) := by
          congr 1; nlinarith [hβ]
      _ = 3 * (2 + Real.sqrt 5) ^ (k + 4) + 5 * (2 + Real.sqrt 5) ^ (k + 3) +
            (2 + Real.sqrt 5) ^ (k + 2) := by
          have : (2 + Real.sqrt 5) ^ (k + 4) = (2 + Real.sqrt 5) ^ (k + 2) * (2 + Real.sqrt 5) ^ 2 :=
            pow_add _ (k + 2) 2
          have : (2 + Real.sqrt 5) ^ (k + 3) = (2 + Real.sqrt 5) ^ (k + 2) * (2 + Real.sqrt 5) :=
            pow_succ _ (k + 2)
          linarith
  have hm3 : (-1 : ℝ) ^ (k + 5) =
      3 * (-1 : ℝ) ^ (k + 4) + 5 * (-1 : ℝ) ^ (k + 3) + (-1 : ℝ) ^ (k + 2) := by
    have h1 : (-1 : ℝ) ^ (k + 5) = (-1 : ℝ) ^ (k + 2) * (-1) ^ 3 := by rw [← pow_add]
    have h2 : (-1 : ℝ) ^ (k + 4) = (-1 : ℝ) ^ (k + 2) * (-1) ^ 2 := by rw [← pow_add]
    have h3 : (-1 : ℝ) ^ (k + 3) = (-1 : ℝ) ^ (k + 2) * (-1) := pow_succ _ (k + 2)
    rw [h1, h2, h3]; ring
  rw [hα3, hβ3, hm3]
  field_simp
  ring

private lemma closedForm_proof : ∀ n : ℕ, 1 < n → (OMA.S_oeis_a275139.a n : ℝ) = closedForm n := by
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcu : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
    rw [pow_succ, hsq]
  have h2 : (OMA.S_oeis_a275139.a 2 : ℝ) = closedForm 2 := by
    rw [a_two]; unfold closedForm; field_simp; push_cast; ring
  have h3 : (OMA.S_oeis_a275139.a 3 : ℝ) = closedForm 3 := by
    rw [a_three]; unfold closedForm; field_simp; push_cast
    have hexp : (2 - Real.sqrt 5) ^ 3 - (2 + Real.sqrt 5) ^ 3 =
        -24 * Real.sqrt 5 - 2 * Real.sqrt 5 ^ 3 := by ring
    rw [hexp, hcu]; ring
  have h4 : (OMA.S_oeis_a275139.a 4 : ℝ) = closedForm 4 := by
    rw [a_four]; unfold closedForm; field_simp; push_cast
    have hexp : (2 - Real.sqrt 5) ^ 4 - (2 + Real.sqrt 5) ^ 4 =
        -64 * Real.sqrt 5 - 16 * Real.sqrt 5 ^ 3 := by ring
    rw [hexp, hcu]; ring
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 => omega
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | k + 5 =>
      have hrecR : (OMA.S_oeis_a275139.a (k + 5) : ℝ) =
          3 * (OMA.S_oeis_a275139.a (k + 4) : ℝ) +
          5 * (OMA.S_oeis_a275139.a (k + 3) : ℝ) +
          (OMA.S_oeis_a275139.a (k + 2) : ℝ) := by
        exact_mod_cast a_rec k
      rw [hrecR, closedForm_rec,
        ih (k + 4) (by omega) (by omega),
        ih (k + 3) (by omega) (by omega),
        ih (k + 2) (by omega) (by omega)]

theorem main_proof :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (OMA.S_oeis_a275139.a n : ℚ)) *
        ((1 + X) * (1 - 4 * X - X ^ 2)) =
      8 * X * (1 + 15 * X + 7 * X ^ 2 + X ^ 3) ∧
    ∀ n : ℕ, 1 < n → (OMA.S_oeis_a275139.a n : ℝ) =
      8 * (2 * (-1) ^ n - (2 * ((2 - Real.sqrt 5) ^ n - (2 + Real.sqrt 5) ^ n)) /
        Real.sqrt 5) :=
  ⟨gf_proof, closedForm_proof⟩

end OeisA275139Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a275139.main :=
  OeisA275139Proof.main_proof
