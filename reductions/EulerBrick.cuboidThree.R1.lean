import FormalConjectures.Wikipedia.EulerBrick

/-!
The third cuboid polynomial is the auxiliary sextic composed with X squared.
The signed sum-of-squares expression and its sign at minus c squared follow
Asiryan, arXiv:2611.10012v1, equations (2) and (10). The negative root allows
Capelli's criterion to lift irreducibility from degree six to degree twelve.
The converse is Polynomial.of_irreducible_expand with expansion factor two.
-/

namespace OMA.R_EulerBrick_cuboidThree_R1

open Polynomial IntermediateField

private theorem sextic_specs (a b c : ℤ) :
    let f : ℤ[X] :=
      ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
      + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
      - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2
    f.Monic ∧ f.natDegree = 6 := by
  dsimp only
  exact ⟨by monicity!, by compute_degree!⟩

private theorem cuboid_eq (a b c : ℤ) :
    let f : ℤ[X] :=
      ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
      + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
      - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2
    EulerBrick.CuboidThreeFor a b c ↔ Irreducible (f.comp (X ^ 2)) := by
  dsimp only
  unfold EulerBrick.CuboidThreeFor
  apply iff_of_eq
  apply congrArg Irreducible
  simp only [add_comp, sub_comp, pow_comp, mul_comp, X_comp, C_comp,
    map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

private theorem sextic_has_negative_root {a b c : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbc : b ≠ c) (hca : c ≠ a) :
    let f : ℤ[X] :=
      ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
      + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
      - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2
    ∃ x : ℝ, x < 0 ∧ aeval x (f.map (algebraMap ℤ ℚ)) = 0 := by
  intro f
  let F : ℝ → ℝ := fun x => aeval x (f.map (algebraMap ℤ ℚ))
  have hF : ∀ x : ℝ, F x =
      ((x - (a : ℝ) ^ 2) * (x + (b : ℝ) ^ 2) * (x + (c : ℝ) ^ 2)) ^ 2
      + ((x - (b : ℝ) ^ 2) * (x + (a : ℝ) ^ 2) * (x + (c : ℝ) ^ 2)) ^ 2
      - ((x - (c : ℝ) ^ 2) * (x + (a : ℝ) ^ 2) * (x + (b : ℝ) ^ 2)) ^ 2 := by
    intro x
    simp [F, f]
  have hA : 0 < (a : ℝ) := by exact_mod_cast ha
  have hB : 0 < (b : ℝ) := by exact_mod_cast hb
  have hC : 0 < (c : ℝ) := by exact_mod_cast hc
  have hAC : (a : ℝ) ≠ c := by exact_mod_cast Ne.symm hca
  have hBC : (b : ℝ) ≠ c := by exact_mod_cast hbc
  have hACsq := mt (pow_left_inj₀ hA.le hC.le (by decide : 2 ≠ 0)).mp hAC
  have hBCsq := mt (pow_left_inj₀ hB.le hC.le (by decide : 2 ≠ 0)).mp hBC
  have hleft : F (-(c : ℝ) ^ 2) < 0 := by
    rw [hF, show -(c : ℝ) ^ 2 + (c : ℝ) ^ 2 = 0 by ring]
    simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, zero_sub]
    apply neg_neg_of_pos
    apply sq_pos_of_ne_zero
    apply mul_ne_zero (mul_ne_zero _ _) _
    · nlinarith
    · rw [add_comm, ← sub_eq_add_neg]
      exact sub_ne_zero.mpr hACsq
    · rw [add_comm, ← sub_eq_add_neg]
      exact sub_ne_zero.mpr hBCsq
  have hright : 0 < F 0 := by
    rw [hF, show
      ((0 - (a : ℝ) ^ 2) * (0 + (b : ℝ) ^ 2) * (0 + (c : ℝ) ^ 2)) ^ 2
        + ((0 - (b : ℝ) ^ 2) * (0 + (a : ℝ) ^ 2) * (0 + (c : ℝ) ^ 2)) ^ 2
        - ((0 - (c : ℝ) ^ 2) * (0 + (a : ℝ) ^ 2) * (0 + (b : ℝ) ^ 2)) ^ 2 =
        ((a : ℝ) * (b : ℝ) * (c : ℝ)) ^ 4 by ring]
    positivity
  have hcont : Continuous F :=
    (f.map (algebraMap ℤ ℚ)).continuous_eval₂ (algebraMap ℚ ℝ)
  obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc (neg_nonpos.mpr (sq_nonneg (c : ℝ)))
    hcont.continuousOn ⟨hleft.le, hright.le⟩
  refine ⟨x, lt_of_le_of_ne hx.2 ?_, hFx⟩
  rintro rfl
  exact hright.ne' hFx

private theorem irreducible_comp_sq_of_negative_root {K : Type*} [Field K] [Algebra K ℝ]
    {f : K[X]} (hm : f.Monic)
    (hf : Irreducible f) {r : ℝ} (hr : r < 0) (hroot : aeval r f = 0) :
    Irreducible (f.comp (X ^ 2)) := by
  apply Polynomial.irreducible_comp hm (monic_X_pow 2) hf
  intro E _ _ x hx
  have hxint : IsIntegral K x := ⟨f, hm, hx ▸ minpoly.aeval K x⟩
  let e : AdjoinRoot (minpoly K x) ≃+* K⟮x⟯ :=
    (adjoinRootEquivAdjoin K hxint).toRingEquiv
  have hr' : (minpoly K x).eval₂ (algebraMap K ℝ) r = 0 := by
    rw [hx]
    exact hroot
  let φ : K⟮x⟯ →+* ℝ :=
    (AdjoinRoot.lift (algebraMap K ℝ) r hr').comp e.symm.toRingHom
  have hgen : e.symm (AdjoinSimple.gen K x) = AdjoinRoot.root (minpoly K x) :=
    adjoinRootEquivAdjoin_symm_apply_gen K hxint
  have hφ : φ (AdjoinSimple.gen K x) = r := by
    change AdjoinRoot.lift (algebraMap K ℝ) r hr' (e.symm (AdjoinSimple.gen K x)) = r
    rw [hgen, AdjoinRoot.lift_root]
  have hquad : Irreducible ((X : ℝ[X]) ^ 2 - C r) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · norm_num [natDegree_X_pow_sub_C]
    · intro y hy
      rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hy
      linarith [sq_nonneg y]
  rw [Polynomial.map_pow, map_X]
  refine Monic.irreducible_of_irreducible_map φ _ (monic_X_pow_sub_C _ (by decide)) ?_
  simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, hφ] using hquad

private theorem irreducible_of_no_small_divisors {f : ℤ[X]} (hm : f.Monic)
    (hd : f.natDegree = 6) (h : ∀ p : ℤ[X], 0 < p.natDegree → p.natDegree ≤ 3 → ¬ p ∣ f) :
    Irreducible f := by
  refine irreducible_iff.mpr ⟨not_isUnit_of_natDegree_pos f (by omega), ?_⟩
  intro p q heq
  by_contra! hu
  have hp : p ∣ f := ⟨q, heq⟩
  have hq : q ∣ f := ⟨p, heq.trans (mul_comm p q)⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hm.ne_zero (heq.trans (zero_mul q))
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hm.ne_zero (heq.trans (mul_zero p))
  have hpdeg := natDegree_pos_of_not_isUnit_of_dvd_monic hm hu.1 hp
  have hqdeg := natDegree_pos_of_not_isUnit_of_dvd_monic hm hu.2 hq
  have hsum : p.natDegree + q.natDegree = 6 := by rw [← natDegree_mul hp0 hq0, ← heq, hd]
  by_cases hs : p.natDegree ≤ 3
  · exact h p hpdeg hs hp
  · exact h q hqdeg (by omega) hq

/-- Exclude linear integral divisors of the auxiliary sextic. -/
def H1 : Prop :=
  ∀ (a b c : ℤ), gcd a (gcd b c) = 1 → 0 < a → 0 < b → 0 < c →
    a ≠ b → b ≠ c → c ≠ a → b * c ≠ a ^ 2 → a * c ≠ b ^ 2 →
    ∀ p : ℤ[X], p.natDegree = 1 → ¬ p ∣ (
      ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
      + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
      - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2)

/-- Exclude quadratic integral divisors of the auxiliary sextic. -/
def H2 : Prop :=
  ∀ (a b c : ℤ), gcd a (gcd b c) = 1 → 0 < a → 0 < b → 0 < c →
    a ≠ b → b ≠ c → c ≠ a → b * c ≠ a ^ 2 → a * c ≠ b ^ 2 →
    ∀ p : ℤ[X], p.natDegree = 2 → ¬ p ∣ (
      ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
      + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
      - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2)

/-- Exclude cubic integral divisors of the auxiliary sextic. -/
def H3 : Prop :=
  ∀ (a b c : ℤ), gcd a (gcd b c) = 1 → 0 < a → 0 < b → 0 < c →
    a ≠ b → b ≠ c → c ≠ a → b * c ≠ a ^ 2 → a * c ≠ b ^ 2 →
    ∀ p : ℤ[X], p.natDegree = 3 → ¬ p ∣ (
      ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
      + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
      - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2)

theorem main : H1 → H2 → H3 → type_of% @EulerBrick.cuboidThree := by
  intro hlinear hquadratic hcubic a b c hcop ha hb hc hab hbc hca hbc_sq_a hac_sq_b
  let f : ℤ[X] :=
    ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
    + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
    - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2
  have ⟨hm, hd⟩ : f.Monic ∧ f.natDegree = 6 := sextic_specs a b c
  have hf : Irreducible f := by
    apply irreducible_of_no_small_divisors hm hd
    intro p hp hp'
    have hd : p.natDegree = 1 ∨ p.natDegree = 2 ∨ p.natDegree = 3 := by omega
    rcases hd with hd | hd | hd
    · exact hlinear a b c hcop ha hb hc hab hbc hca hbc_sq_a hac_sq_b p hd
    · exact hquadratic a b c hcop ha hb hc hab hbc hca hbc_sq_a hac_sq_b p hd
    · exact hcubic a b c hcop ha hb hc hab hbc hca hbc_sq_a hac_sq_b p hd
  obtain ⟨r, hr, hroot⟩ := sextic_has_negative_root ha hb hc hbc hca
  have hfQ := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hf
  have hcompQ := irreducible_comp_sq_of_negative_root (hm.map (algebraMap ℤ ℚ)) hfQ hr hroot
  apply (cuboid_eq a b c).mpr
  have hmcomp : (f.comp (X ^ 2)).Monic := by
    rw [Monic, leadingCoeff_comp (by simp)]
    simpa using (show f.leadingCoeff = 1 from hm)
  refine Monic.irreducible_of_irreducible_map (algebraMap ℤ ℚ) _ hmcomp ?_
  simpa only [map_comp, Polynomial.map_pow, map_X] using hcompQ

end OMA.R_EulerBrick_cuboidThree_R1
