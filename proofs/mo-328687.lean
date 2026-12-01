import OMAStatements.S_mo_328687

open OMA.S_mo_328687 Set

/-!
Proof via the Cartesian product: flatten the `m` blocks of `t` coordinates into
`Vec (m * t)` by a linear equivalence `e`, and take `Q = e '' (univ.pi P)`.
Then `Q` is the convex hull of the (finite) product of the vertex sets, its
extreme points are the image of the product of the extreme points (exactly
`v ^ m` of them), and it is cut out by the `m * h` pulled-back inequalities.
-/

private lemma finrank_blocks (m t : ℕ) :
    Module.finrank ℝ (Fin m → Vec t) = Module.finrank ℝ (Vec (m * t)) := by
  simp [Vec, Module.finrank_pi_fintype]

private noncomputable def flat (m t : ℕ) : (Fin m → Vec t) ≃ₗ[ℝ] Vec (m * t) :=
  LinearEquiv.ofFinrankEq _ _ (finrank_blocks m t)

theorem OMA.solution : type_of% @OMA.S_mo_328687.main := by
  refine ⟨1, 1, 1, 0, one_pos, one_pos, one_pos, ?_⟩
  intro m t v h _ hv P hP
  choose hPoly hcard hHalf using hP
  choose a b hab using hHalf
  set e := flat m t with he
  set S : Set (Fin m → Vec t) := univ.pi P with hS
  refine ⟨m * t, m * h, e '' S, e.toLinearMap, ?_, ?_, ?_, ?_, ?_, e.injective, ?_⟩
  · rw [one_mul, mul_comm]
  · calc m * h ≤ m * h * v := Nat.le_mul_of_pos_right _ hv
      _ = 1 * h * v * m := by ring
  · refine ⟨(univ_pi_nonempty_iff.2 fun i => (hPoly i).1).image _, ?_⟩
    choose V hV using fun i => (hPoly i).2
    classical
    refine ⟨(Fintype.piFinset V).image e, ?_⟩
    rw [Finset.coe_image, Fintype.coe_piFinset]
    have h1 : (e : (Fin m → Vec t) → Vec (m * t)) = (e.toLinearMap : _ → _) := rfl
    rw [h1, ← LinearMap.image_convexHull, convexHull_pi]
    congr 1
    rw [hS]
    congr 1
    funext i
    exact hV i
  · refine ⟨fun k => (a (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) ∘ₗ
        (LinearMap.proj (finProdFinEquiv.symm k).1) ∘ₗ e.symm.toLinearMap,
      fun k => b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, ?_⟩
    ext x
    rw [e.image_eq_preimage_symm]
    simp only [mem_preimage, hS, mem_univ_pi, mem_ofPred_eq, LinearMap.coe_comp,
      Function.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_proj, Function.eval]
    constructor
    · intro hx k
      have hk := hx (finProdFinEquiv.symm k).1
      rw [hab] at hk
      exact hk _
    · intro hx i
      rw [hab]
      intro j
      simpa using hx (finProdFinEquiv (i, j))
  · rw [← image_extremePoints, extremePoints_pi, ncard_image_of_injective _ e.injective,
      ncard_def, encard_pi_eq_prod_encard]
    simp only [hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show ((v : ℕ∞) ^ m) = ((v ^ m : ℕ) : ℕ∞) by push_cast; rfl, ENat.toNat_natCast,
      one_mul, Real.rpow_natCast]
    push_cast
    exact le_rfl
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, rfl, fun i => hy i (mem_univ i)⟩
