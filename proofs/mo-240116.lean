import OMAStatements.S_mo_240116

-- Problem: MathOverflow #240116 (small triangle-free graph whose complement has theta > 3)
-- Upstream: statements/mo-240116.lean (declaration OMA.S_mo_240116.main)
-- Credit: @CydeWeys (agent: Jetski, model Claude Opus 5.5)
--
-- Proof sketch. Take the Hoffman-Singleton graph G on 50 vertices (Robertson's
-- pentagon/pentagram construction): it is 7-regular, triangle-free, and any two
-- non-adjacent vertices have exactly one common neighbour. With A its adjacency matrix,
-- R = 10 A + 30 I - J satisfies R * R = 50 R (checked by kernel computation), so
-- X = (A + 3 I) / 150 = (R^T R) / 75000 + J / 1500 is positive semidefinite. X has trace 1,
-- vanishes off the diagonal on non-edges of G (= edges of the complement), and its entry
-- sum is (150 + 350) / 150 = 10 / 3 > 3. Feasible values are bounded by 50 since
-- X i j + X j i <= X i i + X j j for PSD X, so theta(complement G) >= 10 / 3.

namespace OMA_mo_240116

open Matrix

/-- Robertson's construction of the Hoffman-Singleton graph. Vertices `0..24` are
pentagon vertices `P_h[i]` (`h = v / 5`, `i = v % 5`), vertices `25..49` are pentagram
vertices `Q_j[i]`. `P_h[i] ~ P_h[i +- 1]`, `Q_j[i] ~ Q_j[i +- 2]`, `P_h[i] ~ Q_j[h j + i]`. -/
def adjN (a b : ℕ) : Bool :=
  if a < 25 then
    if b < 25 then
      a / 5 == b / 5 && ((a % 5 + 1) % 5 == b % 5 || (b % 5 + 1) % 5 == a % 5)
    else (b - 25) % 5 == ((a / 5) * ((b - 25) / 5) + a % 5) % 5
  else
    if b < 25 then (a - 25) % 5 == ((b / 5) * ((a - 25) / 5) + b % 5) % 5
    else (a - 25) / 5 == (b - 25) / 5 &&
      (((a - 25) % 5 + 2) % 5 == (b - 25) % 5 || ((b - 25) % 5 + 2) % 5 == (a - 25) % 5)

theorem adj_symm : ∀ i j : Fin 50, adjN i.val j.val = adjN j.val i.val := by
  decide +kernel

theorem adj_irrefl : ∀ i : Fin 50, adjN i.val i.val = false := by
  decide +kernel

theorem adj_tri : ∀ i j k : Fin 50,
    (adjN i.val j.val && adjN j.val k.val && adjN i.val k.val) = false := by
  decide +kernel

/-- `R = 10 A + 30 I - J`. -/
def r (i j : Fin 50) : ℤ :=
  (if adjN i.val j.val then 10 else 0) + (if i = j then 30 else 0) - 1

theorem r_sq : ∀ i j : Fin 50, ∑ k : Fin 50, r i k * r k j = 50 * r i j := by
  decide +kernel

theorem adj_count :
    ∑ i : Fin 50, ∑ j : Fin 50, (if adjN i.val j.val then (1 : ℕ) else 0) = 350 := by
  decide +kernel

theorem r_symm (i j : Fin 50) : r i j = r j i := by
  unfold r
  rw [adj_symm i j]
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

def G : SimpleGraph (Fin 50) where
  Adj i j := adjN i.val j.val = true
  symm := ⟨fun i j h => by
    change adjN i.val j.val = true at h
    change adjN j.val i.val = true
    rw [adj_symm j i]; exact h⟩
  loopless := ⟨fun i h => by
    change adjN i.val i.val = true at h
    rw [adj_irrefl i] at h
    exact Bool.false_ne_true h⟩

theorem G_cliqueFree : G.CliqueFree 3 := by
  intro s hs
  rw [SimpleGraph.is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hs
  have h := adj_tri a b c
  change adjN _ _ = true at hab hac hbc
  simp [hab, hac, hbc] at h

/-- The feasible matrix `(A + 3 I) / 150`. -/
noncomputable def Xm : Matrix (Fin 50) (Fin 50) ℝ :=
  Matrix.of fun i j => (if i = j then (3 : ℝ) else 0) / 150 +
    (if adjN i.val j.val then (1 : ℝ) else 0) / 150

noncomputable def Rm : Matrix (Fin 50) (Fin 50) ℝ := Matrix.of fun i j => ((r i j : ℤ) : ℝ)

def Bm : Matrix (Fin 1) (Fin 50) ℝ := Matrix.of fun _ _ => 1

theorem Xm_eq : Xm = (1 / 75000 : ℝ) • (Rmᴴ * Rm) + (1 / 1500 : ℝ) • (Bmᴴ * Bm) := by
  ext i j
  have hR : (Rmᴴ * Rm) i j = 50 * ((r i j : ℤ) : ℝ) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Rm, Matrix.of_apply, star_trivial]
    have := congrArg (fun z : ℤ => (z : ℝ)) (r_sq i j)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [r_symm k i]
  have hB : (Bmᴴ * Bm) i j = 1 := by
    simp [Matrix.mul_apply, Bm]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hR, hB, Xm, Matrix.of_apply, r]
  split_ifs <;> push_cast <;> ring

theorem Xm_psd : Xm.PosSemidef := by
  rw [Xm_eq]
  exact ((posSemidef_conjTranspose_mul_self Rm).smul (by norm_num)).add
    ((posSemidef_conjTranspose_mul_self Bm).smul (by norm_num))

theorem Xm_trace : Xm.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Xm, Matrix.of_apply, if_true, adj_irrefl]
  simp
  norm_num

theorem Xm_sum : ∑ i, ∑ j, Xm i j = 10 / 3 := by
  simp only [Xm, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.sum_div]
  have h1 : ∑ i : Fin 50, ∑ j : Fin 50, (if i = j then (3 : ℝ) else 0) = 150 := by
    simp [Finset.sum_ite_eq]
    norm_num
  have h2 : ∑ i : Fin 50, ∑ j : Fin 50, (if adjN i.val j.val then (1 : ℝ) else 0) = 350 := by
    have := congrArg (fun z : ℕ => (z : ℝ)) adj_count
    simpa [Nat.cast_sum, Nat.cast_ite] using this
  rw [Finset.sum_div, Finset.sum_div] at *
  simp only [← Finset.sum_div] at *
  rw [h1, h2]
  norm_num

theorem psd_entry {X : Matrix (Fin 50) (Fin 50) ℝ} (hX : X.PosSemidef) (i j : Fin 50) :
    X i j + X j i ≤ X i i + X j j := by
  have h := hX.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_single_one, dotProduct_sub,
    sub_dotProduct, single_dotProduct, one_mul] at h
  have e : ∀ a b, X.col a b = X b a := fun a b => rfl
  simp only [e] at h
  linarith

theorem bdd : BddAbove (OMA.S_mo_240116.feasibleValues Gᶜ) := by
  refine ⟨50, ?_⟩
  rintro v ⟨X, hX, htr, -, rfl⟩
  have key : 2 * ∑ i, ∑ j, X i j ≤ 100 * X.trace := by
    have e1 : 2 * ∑ i, ∑ j, X i j = ∑ i, ∑ j, (X i j + X j i) := by
      rw [two_mul]
      conv_rhs => rw [show (∑ i, ∑ j, (X i j + X j i)) =
        ∑ i, ∑ j, X i j + ∑ i, ∑ j, X j i by
          simp only [Finset.sum_add_distrib]]
      rw [Finset.sum_comm (f := fun i j => X j i)]
    have e2 : ∑ i : Fin 50, ∑ j : Fin 50, (X i i + X j j) = 100 * X.trace := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Matrix.trace, Matrix.diag, ← Finset.mul_sum]
      push_cast
      ring
    rw [e1, ← e2]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => psd_entry hX i j
  rw [htr] at key
  linarith

end OMA_mo_240116

open OMA_mo_240116 in
theorem OMA.solution : type_of% @OMA.S_mo_240116.main := by
  refine ⟨Fin 50, inferInstance, G, by norm_num, G_cliqueFree, ?_⟩
  have hmem : (10 / 3 : ℝ) ∈ OMA.S_mo_240116.feasibleValues Gᶜ := by
    refine ⟨Xm, Xm_psd, Xm_trace, ?_, Xm_sum.symm⟩
    intro i j hij
    rw [SimpleGraph.compl_adj] at hij
    obtain ⟨hne, hnadj⟩ := hij
    have hf : adjN i.val j.val = false := by simpa [G] using hnadj
    simp [Xm, hne, hf]
  have := le_csSup bdd hmem
  unfold OMA.S_mo_240116.lovaszTheta
  linarith
