import OMAStatements.S_mo_347877

/-!
Construction: let `B` be the Sylvester-Hadamard matrix of size `N = 4 ^ k` (a `±1` matrix with
pairwise orthogonal rows) and `A = [[0, B], [-B, 0]]` of size `2 N`. Then `A` has zero diagonal,
zero total sum, pairwise orthogonal rows of squared norm `N`, and `l_1` norm `2 N ^ 2`. By
Cauchy-Schwarz every `|∑_{i ∈ S, j ∈ T} A i j|` is at most `2 * 8 ^ k`, so its cut norm `C`
satisfies `1 ≤ C ≤ 2 * 8 ^ k`, and `A / C` has cut norm `1` and `l_1` norm `≥ 2 ^ k`.
-/

namespace OMA.MO347877Proof

open OMA.S_mo_347877

/-- Cauchy-Schwarz bound for a matrix with pairwise orthogonal rows of squared norm `c`. -/
theorem cut_sq_le {α : Type*} [Fintype α] [DecidableEq α] (A : α → α → ℝ) (c : ℝ)
    (hA : ∀ p p', ∑ q, A p q * A p' q = if p = p' then c else 0) (S T : Finset α) :
    (∑ p ∈ S, ∑ q ∈ T, A p q) ^ 2 ≤ T.card * (S.card * c) := by
  rw [Finset.sum_comm]
  calc (∑ q ∈ T, ∑ p ∈ S, A p q) ^ 2 ≤ T.card * ∑ q ∈ T, (∑ p ∈ S, A p q) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ T.card * ∑ q, (∑ p ∈ S, A p q) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_univ_sum_of_nonneg (fun q => sq_nonneg _)
    _ = T.card * (S.card * c) := by
        congr 1
        have hsq : ∀ q, (∑ p ∈ S, A p q) ^ 2 = ∑ p ∈ S, ∑ p' ∈ S, A p q * A p' q := by
          intro q; rw [sq, Finset.sum_mul_sum]
        simp_rw [hsq]
        rw [Finset.sum_comm]
        have h2 : ∀ p ∈ S, ∑ q, ∑ p' ∈ S, A p q * A p' q = c := by
          intro p hp
          rw [Finset.sum_comm]
          simp_rw [hA]
          rw [Finset.sum_ite_eq]
          simp [hp]
        rw [Finset.sum_congr rfl h2]
        simp

/-- The sign `(-1) ^ (a ∧ b)`. -/
def sgn (a b : Bool) : ℝ := if (a && b) = true then -1 else 1

/-- The Sylvester-Hadamard matrix indexed by `Fin m → Bool`. -/
def had (m : ℕ) (x y : Fin m → Bool) : ℝ := ∏ t, sgn (x t) (y t)

theorem sgn_sum (a a' : Bool) : ∑ b, sgn a b * sgn a' b = if a = a' then 2 else 0 := by
  cases a <;> cases a' <;> simp [sgn, Fintype.sum_bool] <;> norm_num

theorem had_orth (m : ℕ) (x x' : Fin m → Bool) :
    ∑ y, had m x y * had m x' y = if x = x' then (2 : ℝ) ^ m else 0 := by
  simp only [had, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t b => sgn (x t) b * sgn (x' t) b)]
  simp_rw [sgn_sum]
  split_ifs with h
  · subst h; simp
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

theorem abs_had (m : ℕ) (x y : Fin m → Bool) : |had m x y| = 1 := by
  rw [had, Finset.abs_prod]
  apply Finset.prod_eq_one
  intro t _
  unfold sgn
  split_ifs <;> simp

/-- The block matrix `[[0, B], [-B, 0]]`. -/
def blk (m : ℕ) (p q : Bool × (Fin m → Bool)) : ℝ :=
  if p.1 = false ∧ q.1 = true then had m p.2 q.2
  else if p.1 = true ∧ q.1 = false then -had m p.2 q.2 else 0

theorem blk_orth (m : ℕ) (p p' : Bool × (Fin m → Bool)) :
    ∑ q, blk m p q * blk m p' q = if p = p' then (2 : ℝ) ^ m else 0 := by
  obtain ⟨a, i⟩ := p
  obtain ⟨a', i'⟩ := p'
  cases a <;> cases a' <;> simp [blk, Fintype.sum_prod_type, had_orth]

theorem blk_diag (m : ℕ) (p : Bool × (Fin m → Bool)) : blk m p p = 0 := by
  obtain ⟨a, i⟩ := p
  cases a <;> simp [blk]

theorem blk_sum (m : ℕ) : ∑ p, ∑ q, blk m p q = 0 := by
  simp [blk, Fintype.sum_prod_type]

theorem blk_l1 (m : ℕ) : ∑ p, ∑ q, |blk m p q| = 2 * ((2 : ℝ) ^ m * 2 ^ m) := by
  simp [blk, Fintype.sum_prod_type, abs_had]
  ring

theorem sum_sum_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → β → ℝ) :
    ∑ i, ∑ j, f (e i) (e j) = ∑ p, ∑ q, f p q := by
  rw [← Equiv.sum_comp e (fun p => ∑ q, f p q)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact Equiv.sum_comp e (fun q => f (e i) q)

end OMA.MO347877Proof

open OMA.MO347877Proof in
theorem OMA.solution : type_of% @OMA.S_mo_347877.main := by
  intro k
  classical
  have hcard : Fintype.card (Fin (2 * 4 ^ k)) = Fintype.card (Bool × (Fin (2 * k) → Bool)) := by
    simp [Fintype.card_prod, Fintype.card_fun, pow_mul]
  let e : Fin (2 * 4 ^ k) ≃ Bool × (Fin (2 * k) → Bool) := Fintype.equivOfCardEq hcard
  let A : Matrix (Fin (2 * 4 ^ k)) (Fin (2 * 4 ^ k)) ℝ := fun i j => blk (2 * k) (e i) (e j)
  have h4 : (2 : ℝ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
  have hAorth : ∀ i i', ∑ j, A i j * A i' j = if i = i' then (4 : ℝ) ^ k else 0 := by
    intro i i'
    simp only [A]
    rw [Equiv.sum_comp e (fun q => blk (2 * k) (e i) q * blk (2 * k) (e i') q), blk_orth]
    simp only [e.injective.eq_iff, h4]
  have h48 : ((4 : ℝ) ^ k) ^ 3 = ((8 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm k 3, mul_comm k 2, pow_mul, pow_mul]; norm_num
  have hcut : ∀ S T : Finset (Fin (2 * 4 ^ k)),
      |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ 2 * 8 ^ k := by
    intro S T
    have h1 := cut_sq_le A ((4 : ℝ) ^ k) hAorth S T
    have hS : (S.card : ℝ) ≤ 2 * 4 ^ k := by
      have := Finset.card_le_univ S
      simp only [Fintype.card_fin] at this
      exact_mod_cast this
    have hT : (T.card : ℝ) ≤ 2 * 4 ^ k := by
      have := Finset.card_le_univ T
      simp only [Fintype.card_fin] at this
      exact_mod_cast this
    have h2 : (∑ i ∈ S, ∑ j ∈ T, A i j) ^ 2 ≤ (2 * 8 ^ k) ^ 2 := by
      calc (∑ i ∈ S, ∑ j ∈ T, A i j) ^ 2 ≤ T.card * (S.card * 4 ^ k) := h1
        _ ≤ (2 * 4 ^ k) * ((2 * 4 ^ k) * 4 ^ k) := by gcongr
        _ = 4 * ((4 : ℝ) ^ k) ^ 3 := by ring
        _ = (2 * 8 ^ k) ^ 2 := by rw [h48]; ring
    have h3 := sq_le_sq.mp h2
    rwa [abs_of_pos (by positivity : (0 : ℝ) < 2 * 8 ^ k)] at h3
  -- the set whose supremum is the cut norm of `A`
  set W : Set ℝ := {r | ∃ S T : Finset (Fin (2 * 4 ^ k)), Disjoint S T ∧
    r = |∑ i ∈ S, ∑ j ∈ T, A i j|} with hW
  have hWne : W.Nonempty := ⟨_, ∅, ∅, disjoint_bot_left, rfl⟩
  have hWbdd : BddAbove W := ⟨2 * 8 ^ k, by rintro r ⟨S, T, _, rfl⟩; exact hcut S T⟩
  have hWfin : W.Finite :=
    (Set.finite_range (fun p : Finset (Fin (2 * 4 ^ k)) × Finset (Fin (2 * 4 ^ k)) =>
      |∑ i ∈ p.1, ∑ j ∈ p.2, A i j|)).subset (by rintro r ⟨S, T, _, rfl⟩; exact ⟨(S, T), rfl⟩)
  set C := sSup W with hCdef
  have hCmem : C ∈ W := hWne.csSup_mem hWfin
  have hle : ∀ S T : Finset (Fin (2 * 4 ^ k)), Disjoint S T →
      |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ C := fun S T hd => le_csSup hWbdd ⟨S, T, hd, rfl⟩
  -- a witness entry of absolute value 1
  let x : Fin (2 * k) → Bool := fun _ => false
  let i0 := e.symm (false, x)
  let j0 := e.symm (true, x)
  have hij : Disjoint ({i0} : Finset _) {j0} := by
    rw [Finset.disjoint_singleton]
    intro h
    have := congrArg e h
    simp [i0, j0] at this
  have hC1 : 1 ≤ C := by
    have := hle {i0} {j0} hij
    simpa [A, i0, j0, blk, abs_had] using this
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hC1
  have hC8 : C ≤ 2 * 8 ^ k := csSup_le hWne (by rintro r ⟨S, T, _, rfl⟩; exact hcut S T)
  have hdiv : ∀ S T : Finset (Fin (2 * 4 ^ k)),
      |∑ i ∈ S, ∑ j ∈ T, A i j / C| = |∑ i ∈ S, ∑ j ∈ T, A i j| / C := by
    intro S T
    simp_rw [← Finset.sum_div]
    rw [abs_div, abs_of_pos hCpos]
  refine ⟨fun i j => A i j / C, ⟨fun i => ?_, ?_⟩, ?_, ?_⟩
  · simp [A, blk_diag]
  · simp_rw [← Finset.sum_div]
    simp only [A]
    rw [sum_sum_equiv e (blk (2 * k)), blk_sum, zero_div]
  · unfold OMA.S_mo_347877.cutNorm
    apply le_antisymm
    · apply csSup_le
      · exact ⟨_, ∅, ∅, disjoint_bot_left, rfl⟩
      rintro r ⟨S, T, hd, rfl⟩
      rw [hdiv, div_le_one hCpos]
      exact hle S T hd
    · apply le_csSup
      · refine ⟨1, ?_⟩
        rintro r ⟨S, T, hd, rfl⟩
        rw [hdiv, div_le_one hCpos]
        exact hle S T hd
      · obtain ⟨S, T, hd, hST⟩ := hCmem
        refine ⟨S, T, hd, ?_⟩
        rw [hdiv, ← hST, div_self hCpos.ne']
  · have hl1 : ∑ i, ∑ j, |A i j| = 2 * ((4 : ℝ) ^ k * 4 ^ k) := by
      simp only [A]
      rw [sum_sum_equiv e (fun p q => |blk (2 * k) p q|), blk_l1, h4]
    have hl1' : ∑ i, ∑ j, |A i j / C| = (2 * ((4 : ℝ) ^ k * 4 ^ k)) / C := by
      rw [← hl1]
      simp_rw [abs_div, abs_of_pos hCpos, ← Finset.sum_div]
    rw [hl1', le_div_iff₀ hCpos]
    have h16 : (2 : ℝ) ^ k * 8 ^ k = 4 ^ k * 4 ^ k := by
      rw [← mul_pow, ← mul_pow]; norm_num
    calc (2 : ℝ) ^ k * C ≤ 2 ^ k * (2 * 8 ^ k) := by gcongr
      _ = 2 * (2 ^ k * 8 ^ k) := by ring
      _ = 2 * ((4 : ℝ) ^ k * 4 ^ k) := by rw [h16]
