import OMAStatements.S_oeis_a385355
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a385355_Proof

open Finset Filter Matrix
open scoped Topology

noncomputable section

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)

/-! ### Part 1: Cardinality of `GL_m(F_2)` -/

private lemma card_linearIndependent_fin (m : ℕ) :
    ∀ r : ℕ, r ≤ m →
      Nat.card { v : Fin r → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) v } =
        ∏ j ∈ range r, (2 ^ m - 2 ^ j) := by
  intro r
  induction r with
  | zero =>
    intro _
    rw [Finset.prod_range_zero]
    have : Unique { v : Fin 0 → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) v } :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
        uniq := fun ⟨v, _⟩ => Subtype.ext (funext fun i => i.elim0) }
    exact Nat.card_unique
  | succ r ih =>
    intro hrm
    classical
    have hr : r ≤ m := Nat.le_of_succ_le hrm
    let S := { v : Fin r → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) v }
    let T := Σ v : S, { x : Fin m → ZMod 2 // x ∉ Submodule.span (ZMod 2) (Set.range v.1) }
    let e : { v : Fin (r + 1) → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) v } ≃ T :=
      { toFun := fun ⟨v, hv⟩ =>
          ⟨⟨v ∘ Fin.castSucc, hv.comp Fin.castSucc (Fin.castSucc_injective r)⟩,
            ⟨v (Fin.last r), by
              have hnot := hv.notMem_span_image (s := Set.range Fin.castSucc) (x := Fin.last r)
                (by rintro ⟨i, hi⟩; exact absurd hi (Fin.castSucc_lt_last i).ne)
              rwa [← Set.range_comp] at hnot⟩⟩
        invFun := fun ⟨⟨v, hv⟩, ⟨x, hx⟩⟩ =>
          ⟨Fin.snoc v x, by
            rw [Fintype.linearIndependent_iff]
            intro c hc
            rw [Fin.sum_univ_castSucc] at hc
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
            have hcl : c (Fin.last r) = 0 := by
              by_contra hne
              have hmem : x ∈ Submodule.span (ZMod 2) (Set.range v) := by
                have h1 : c (Fin.last r) • x = -(∑ i : Fin r, c i.castSucc • v i) :=
                  eq_neg_of_add_eq_zero_right hc
                have h2 : x = -(c (Fin.last r))⁻¹ • ∑ i : Fin r, c i.castSucc • v i := by
                  calc x = (c (Fin.last r))⁻¹ • (c (Fin.last r) • x) := by
                        rw [inv_smul_smul₀ hne]
                    _ = (c (Fin.last r))⁻¹ • (-(∑ i : Fin r, c i.castSucc • v i)) := by rw [h1]
                    _ = -(c (Fin.last r))⁻¹ • ∑ i : Fin r, c i.castSucc • v i := by
                        rw [smul_neg, neg_smul]
                rw [h2]
                refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
                exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
              exact hx hmem
            rw [hcl, zero_smul, add_zero] at hc
            have hci : ∀ i : Fin r, c i.castSucc = 0 :=
              (Fintype.linearIndependent_iff.mp hv) (c ∘ Fin.castSucc) hc
            intro j
            refine Fin.lastCases hcl hci j⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (Fin.snoc_init_self v)
        right_inv := fun ⟨⟨v, hv⟩, ⟨x, _⟩⟩ => by
          have hfn : Fin.snoc v x ∘ Fin.castSucc = v := by ext i; simp
          refine Sigma.ext (Subtype.ext hfn) ?_
          exact (Subtype.heq_iff_coe_eq (fun y => by simp [hfn])).mpr (by simp) }
    have hcard_fiber : ∀ v : S,
        Nat.card { x : Fin m → ZMod 2 // x ∉ Submodule.span (ZMod 2) (Set.range v.1) } =
          2 ^ m - 2 ^ r := by
      intro ⟨v, hv⟩
      let W := Submodule.span (ZMod 2) (Set.range v)
      have hW_card : Nat.card W = 2 ^ r := by
        let b : Module.Basis (Fin r) (ZMod 2) W := Module.Basis.span hv
        rw [Nat.card_congr b.equivFun.toEquiv]
        simp [Nat.card_eq_fintype_card, ZMod.card]
      have htot : Nat.card (Fin m → ZMod 2) = 2 ^ m := by
        simp [Nat.card_eq_fintype_card, ZMod.card]
      simp only [Nat.card_eq_fintype_card] at hW_card htot ⊢
      rw [Fintype.card_subtype_compl]
      change Fintype.card (Fin m → ZMod 2) - Fintype.card W = 2 ^ m - 2 ^ r
      rw [htot, hW_card]
    rw [Nat.card_congr e]
    simp only [Nat.card_eq_fintype_card] at ih hcard_fiber ⊢
    rw [Fintype.card_sigma]
    simp_rw [hcard_fiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [ih hr, Finset.prod_range_succ]

private lemma card_units_mat (m : ℕ) :
    Nat.card (Mat m)ˣ = ∏ j ∈ range m, (2 ^ m - 2 ^ j) := by
  have h1 : (Mat m)ˣ ≃ { A : Mat m // IsUnit A } :=
    { toFun := fun u => ⟨u.val, u.isUnit⟩
      invFun := fun A => A.2.unit
      left_inv := fun u => Units.ext rfl
      right_inv := fun A => Subtype.ext rfl }
  have hunit_iff : ∀ A : Mat m,
      IsUnit A ↔ LinearIndependent (ZMod 2) (fun j : Fin m => fun i : Fin m => A i j) := by
    intro A
    have hmul : IsUnit A ↔ Function.Bijective (Matrix.toLin' A) := by
      constructor
      · rintro ⟨u, rfl⟩
        exact Function.bijective_iff_has_inverse.mpr ⟨Matrix.toLin' u.inv,
          fun v => by
            change (Matrix.toLin' u.inv ∘ₗ Matrix.toLin' u.val) v = v
            rw [← Matrix.toLin'_mul, u.inv_val, Matrix.toLin'_one]; rfl,
          fun v => by
            change (Matrix.toLin' u.val ∘ₗ Matrix.toLin' u.inv) v = v
            rw [← Matrix.toLin'_mul, u.val_inv, Matrix.toLin'_one]; rfl⟩
      · intro hbij
        let e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
          LinearEquiv.ofBijective (Matrix.toLin' A) hbij
        refine ⟨⟨A, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
        · apply Matrix.toLin'.injective
          rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
          exact LinearMap.ext fun v => e.apply_symm_apply v
        · apply Matrix.toLin'.injective
          rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
          exact LinearMap.ext fun v => e.symm_apply_apply v
    have hbij_iff : Function.Bijective (Matrix.toLin' A) ↔ Function.Injective (Matrix.toLin' A) :=
      ⟨fun h => h.1, fun h => ⟨h, LinearMap.injective_iff_surjective.mp h⟩⟩
    rw [hmul, hbij_iff, injective_iff_map_eq_zero, Fintype.linearIndependent_iff]
    constructor
    · intro hinj c hc
      have h0 : Matrix.toLin' A c = 0 := by
        ext i
        have hci := congr_fun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
        simpa [mul_comm] using hci
      intro j
      exact congr_fun (hinj c h0) j
    · intro hli c hc
      ext j
      apply hli c
      ext i
      have hci := congr_fun hc i
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hci
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simpa [mul_comm] using hci
  have h2 : { A : Mat m // IsUnit A } ≃
      { v : Fin m → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) v } :=
    { toFun := fun ⟨A, hA⟩ => ⟨fun j i => A i j, (hunit_iff A).mp hA⟩
      invFun := fun ⟨v, hv⟩ => ⟨fun i j => v j i, (hunit_iff (fun i j => v j i)).mpr hv⟩
      left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
      right_inv := fun ⟨_, _⟩ => Subtype.ext rfl }
  rw [Nat.card_congr (h1.trans h2)]
  exact card_linearIndependent_fin m m le_rfl

private lemma card_units_mat_pos (m : ℕ) : 0 < Nat.card (Mat m)ˣ := by
  rw [Nat.card_pos_iff]
  exact ⟨⟨1⟩, Finite.of_fintype _⟩

private lemma card_units_mat_eq_qfactorial (m : ℕ) :
    Nat.card (Mat m)ˣ = 2 ^ (m.choose 2) * OMA.S_oeis_a385355.qfactorial m := by
  rw [card_units_mat, OMA.S_oeis_a385355.qfactorial]
  have hfac : ∀ j ∈ range m, 2 ^ m - 2 ^ j = 2 ^ j * (2 ^ (m - j) - 1) := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hjm.le]
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.sum_range_id, ← Nat.choose_two_right]
  congr 1
  rw [← Finset.prod_range_reflect (fun j => 2 ^ (j + 1) - 1) m]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjm : j < m := Finset.mem_range.mp hj
  congr 2
  omega

private lemma card_units_mat_div_pow (m : ℕ) :
    (Nat.card (Mat m)ˣ : ℝ) / (2 : ℝ) ^ (m * m) =
      ∏ j ∈ range m, (1 - 1 / (2 : ℝ) ^ (j + 1)) := by
  rw [card_units_mat, Nat.cast_prod]
  have hpow : (2 : ℝ) ^ (m * m) = ∏ _j ∈ range m, (2 : ℝ) ^ m := by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul]
  rw [hpow, ← Finset.prod_div_distrib]
  rw [← Finset.prod_range_reflect (fun j => (1 : ℝ) - 1 / (2 : ℝ) ^ (j + 1)) m]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjm : j < m := Finset.mem_range.mp hj
  have hle : 2 ^ j ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hjm.le
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hidx : m - 1 - j + 1 = m - j := by omega
  rw [hidx, sub_div, div_self h2m]
  congr 1
  have hadd : (2 : ℝ) ^ m = (2 : ℝ) ^ j * (2 : ℝ) ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjm.le]
  rw [hadd]
  have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [h2j]

/-! ### Part 2: Fitting decomposition & block-diagonal fiber bijection -/

private lemma ker_pow_mono {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (f : Module.End (ZMod 2) V) (m : ℕ) :
    LinearMap.ker (f ^ m) ≤ LinearMap.ker (f ^ (m + 1)) := by
  intro x hx
  simp only [LinearMap.mem_ker] at hx ⊢
  rw [pow_succ', Module.End.mul_apply, hx, map_zero]

private lemma ker_pow_stable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (f : Module.End (ZMod 2) V) {j : ℕ}
    (hj : LinearMap.ker (f ^ j) = LinearMap.ker (f ^ (j + 1))) :
    ∀ d : ℕ, LinearMap.ker (f ^ (j + d)) = LinearMap.ker (f ^ j) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    apply le_antisymm
    · intro x hx
      simp only [LinearMap.mem_ker] at hx
      have h1 : (f ^ (j + 1)) ((f ^ d) x) = 0 := by
        rw [← Module.End.mul_apply, ← pow_add]
        have heq : j + 1 + d = j + (d + 1) := by omega
        rw [heq]; exact hx
      have h2 : (f ^ d) x ∈ LinearMap.ker (f ^ j) := by
        rw [hj]; exact h1
      have h3 : x ∈ LinearMap.ker (f ^ (j + d)) := by
        simp only [LinearMap.mem_ker] at h2 ⊢
        rw [pow_add, Module.End.mul_apply]; exact h2
      rwa [ih] at h3
    · rw [← ih]
      exact ker_pow_mono f (j + d)

private lemma ker_pow_eq_finrank {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    (f : Module.End (ZMod 2) V) {m : ℕ} (hm : Module.finrank (ZMod 2) V ≤ m) :
    LinearMap.ker (f ^ m) = LinearMap.ker (f ^ (Module.finrank (ZMod 2) V)) := by
  set d := Module.finrank (ZMod 2) V
  have hex : ∃ j ≤ d, LinearMap.ker (f ^ j) = LinearMap.ker (f ^ (j + 1)) := by
    by_contra h
    push Not at h
    have hlt : ∀ j ≤ d + 1, j ≤ Module.finrank (ZMod 2) (LinearMap.ker (f ^ j)) := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih =>
        intro hj
        have hjd : j ≤ d := Nat.le_of_succ_le_succ hj
        have hlt_sub : LinearMap.ker (f ^ j) < LinearMap.ker (f ^ (j + 1)) :=
          lt_of_le_of_ne (ker_pow_mono f j) (h j hjd)
        have hlt_rk := Submodule.finrank_lt_finrank_of_lt hlt_sub
        have ih' := ih (Nat.le_of_succ_le hj)
        omega
    have h1 := hlt (d + 1) le_rfl
    have h2 := Submodule.finrank_le (LinearMap.ker (f ^ (d + 1)))
    omega
  rcases hex with ⟨j, hjd, hj⟩
  have h1 := ker_pow_stable f hj (m - j)
  have h2 := ker_pow_stable f hj (d - j)
  rw [Nat.add_sub_of_le (hjd.trans hm)] at h1
  rw [Nat.add_sub_of_le hjd] at h2
  rw [h1, h2]

private lemma reindex_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (A B : Matrix α α (ZMod 2)) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun k => A (e.symm i) k * B k (e.symm j))

private lemma reindex_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) :
    Matrix.reindex e e (1 : Matrix α α (ZMod 2)) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.injective.eq_iff]

private def idxEquiv {n k : ℕ} (hk : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

private def blk {n k : ℕ} (hk : k ≤ n) (g : Mat k) (h : Mat (n - k)) : Mat n :=
  Matrix.reindex (idxEquiv hk) (idxEquiv hk) (Matrix.fromBlocks g 0 0 h)

private lemma blk_mul {n k : ℕ} (hk : k ≤ n) (g₁ g₂ : Mat k) (h₁ h₂ : Mat (n - k)) :
    blk hk g₁ h₁ * blk hk g₂ h₂ = blk hk (g₁ * g₂) (h₁ * h₂) := by
  unfold blk
  rw [reindex_mul, Matrix.fromBlocks_multiply]
  simp

private lemma blk_one {n k : ℕ} (hk : k ≤ n) :
    blk hk (1 : Mat k) (1 : Mat (n - k)) = 1 := by
  unfold blk
  rw [Matrix.fromBlocks_one, reindex_one]

private lemma blk_pow {n k : ℕ} (hk : k ≤ n) (g : Mat k) (h : Mat (n - k)) (m : ℕ) :
    (blk hk g h) ^ m = blk hk (g ^ m) (h ^ m) := by
  induction m with
  | zero => simp [blk_one]
  | succ m ih => rw [pow_succ, pow_succ, pow_succ, ih, blk_mul]

private def blkUnit {n k : ℕ} (hk : k ≤ n) (Q₁ : (Mat k)ˣ) (Q₂ : (Mat (n - k))ˣ) : (Mat n)ˣ :=
  { val := blk hk Q₁.val Q₂.val
    inv := blk hk Q₁.inv Q₂.inv
    val_inv := by rw [blk_mul, Q₁.val_inv, Q₂.val_inv, blk_one]
    inv_val := by rw [blk_mul, Q₁.inv_val, Q₂.inv_val, blk_one] }

private lemma blk_injective {n k : ℕ} (hk : k ≤ n) {g₁ g₂ : Mat k} {h₁ h₂ : Mat (n - k)}
    (heq : blk hk g₁ h₁ = blk hk g₂ h₂) : g₁ = g₂ ∧ h₁ = h₂ := by
  unfold blk at heq
  have h' : Matrix.fromBlocks g₁ 0 0 h₁ = Matrix.fromBlocks g₂ 0 0 h₂ :=
    (Matrix.reindex (idxEquiv hk) (idxEquiv hk)).injective heq
  constructor
  · ext i j
    exact congr_fun (congr_fun h' (Sum.inl i)) (Sum.inl j)
  · ext i j
    exact congr_fun (congr_fun h' (Sum.inr i)) (Sum.inr j)

private abbrev Nilp (k : ℕ) := { g : Mat k // g ^ k = 0 }

private lemma nilp_pow_eq_zero {n k : ℕ} (hk : k ≤ n) (g : Nilp k) : g.1 ^ n = 0 := by
  have : g.1 ^ n = g.1 ^ k * g.1 ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  rw [this, g.2, zero_mul]

private def conjMap {n k : ℕ} (hk : k ≤ n)
    (t : (Mat n)ˣ × Nilp k × (Mat (n - k))ˣ) : Mat n :=
  t.1.val * blk hk t.2.1.1 t.2.2.val * t.1.inv

private lemma finrank_ker_conj {n : ℕ} (P : (Mat n)ˣ) (B : Mat n) :
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (P.val * B * P.inv))) =
      Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' B)) := by
  let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' P.val) (Matrix.toLin' P.inv)
      (by rw [← Matrix.toLin'_mul, P.val_inv, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, P.inv_val, Matrix.toLin'_one])
  have heq : Matrix.toLin' (P.val * B * P.inv) =
      e.toLinearMap ∘ₗ Matrix.toLin' B ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext; intro v
    simp [e, Matrix.toLin'_mul]
  rw [heq]
  have hker : LinearMap.ker (e.toLinearMap ∘ₗ Matrix.toLin' B ∘ₗ e.symm.toLinearMap) ≃ₗ[ZMod 2]
      LinearMap.ker (Matrix.toLin' B) :=
    { toFun := fun ⟨x, hx⟩ => ⟨e.symm x, by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply] at hx ⊢
        exact e.injective (by simpa using hx)⟩
      invFun := fun ⟨y, hy⟩ => ⟨e y, by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply] at hy ⊢
        simp [hy]⟩
      map_add' := fun _ _ => Subtype.ext (map_add e.symm _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul e.symm _ _)
      left_inv := fun ⟨x, _⟩ => Subtype.ext (e.apply_symm_apply x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (e.symm_apply_apply y) }
  exact hker.finrank_eq

private lemma finrank_ker_blk_zero_unit {n k : ℕ} (hk : k ≤ n) (H : (Mat (n - k))ˣ) :
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (blk hk 0 H.val))) = k := by
  let e := idxEquiv hk
  have hker : LinearMap.ker (Matrix.toLin' (blk hk 0 H.val)) ≃ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun ⟨v, _⟩ => fun i => v (e (Sum.inl i))
      invFun := fun u => ⟨fun j => Sum.elim u 0 (e.symm j), by
        rw [LinearMap.mem_ker]
        ext j
        simp only [Matrix.toLin'_apply, blk, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [← Equiv.sum_comp e]
        simp only [e, Equiv.symm_apply_apply]
        rw [Fintype.sum_sum_type]
        cases h : (idxEquiv hk).symm j with
        | inl a => simp
        | inr b => simp⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        ext j
        have hzero : ∀ b : Fin (n - k), v (e (Sum.inr b)) = 0 := by
          have hmul : H.val.mulVec (fun b => v (e (Sum.inr b))) = 0 := by
            ext b
            have hvj := congr_fun hv (e (Sum.inr b))
            simp only [Matrix.toLin'_apply, blk, Matrix.reindex_apply,
              Matrix.submatrix_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hvj ⊢
            rw [← Equiv.sum_comp e] at hvj
            simp only [e, Equiv.symm_apply_apply] at hvj
            rw [Fintype.sum_sum_type] at hvj
            simpa [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] using hvj
          have hinv : H.inv.mulVec (H.val.mulVec (fun b => v (e (Sum.inr b)))) = 0 := by
            rw [hmul, Matrix.mulVec_zero]
          rw [Matrix.mulVec_mulVec, H.inv_val, Matrix.one_mulVec] at hinv
          exact congr_fun hinv
        cases h : e.symm j with
        | inl a =>
          have hj : e (Sum.inl a) = j := by rw [← h, Equiv.apply_symm_apply]
          dsimp only; rw [h]; simp [hj]
        | inr b =>
          have hj : e (Sum.inr b) = j := by rw [← h, Equiv.apply_symm_apply]
          dsimp only; rw [h]; simp [← hj, hzero b]
      right_inv := fun u => by
        ext i
        simp }
  rw [hker.finrank_eq, Module.finrank_pi, Fintype.card_fin]

private lemma conjMap_mem {n k : ℕ} (hk : k ≤ n)
    (t : (Mat n)ˣ × Nilp k × (Mat (n - k))ˣ) :
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' ((conjMap hk t) ^ n))) = k := by
  have hpow : (conjMap hk t) ^ n = t.1.val * blk hk 0 (t.2.2 ^ n).val * t.1.inv := by
    unfold conjMap
    have hconj : ∀ m : ℕ, (t.1.val * blk hk t.2.1.1 t.2.2.val * t.1.inv) ^ m =
        t.1.val * (blk hk t.2.1.1 t.2.2.val) ^ m * t.1.inv := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, pow_succ]
        calc t.1.val * blk hk t.2.1.1 t.2.2.val ^ m * t.1.inv *
              (t.1.val * blk hk t.2.1.1 t.2.2.val * t.1.inv)
            = t.1.val * blk hk t.2.1.1 t.2.2.val ^ m * (t.1.inv * t.1.val) *
              blk hk t.2.1.1 t.2.2.val * t.1.inv := by simp [mul_assoc]
          _ = t.1.val * (blk hk t.2.1.1 t.2.2.val ^ m * blk hk t.2.1.1 t.2.2.val) *
              t.1.inv := by rw [t.1.inv_val]; simp [mul_assoc]
    rw [hconj n, blk_pow, nilp_pow_eq_zero hk t.2.1]
    rfl
  rw [hpow, finrank_ker_conj, finrank_ker_blk_zero_unit hk (t.2.2 ^ n)]

private lemma toLin'_pow {n : ℕ} (A : Mat n) (m : ℕ) :
    Matrix.toLin' (A ^ m) = (Matrix.toLin' A) ^ m := by
  induction m with
  | zero => exact Matrix.toLin'_one
  | succ m ih => rw [pow_succ, pow_succ, Matrix.toLin'_mul, ih]; rfl

private lemma toMatrix'_pow {n : ℕ} (f : Module.End (ZMod 2) (Fin n → ZMod 2)) (m : ℕ) :
    LinearMap.toMatrix' (f ^ m) = (LinearMap.toMatrix' f) ^ m := by
  induction m with
  | zero => exact LinearMap.toMatrix'_id
  | succ m ih => rw [pow_succ, pow_succ, ← ih]; exact LinearMap.toMatrix'_comp (f ^ m) f

private lemma conjMap_surj {n k : ℕ} (hk : k ≤ n) (A : Mat n)
    (hA : Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A ^ n))) = k) :
    ∃ t : (Mat n)ˣ × Nilp k × (Mat (n - k))ˣ, conjMap hk t = A := by
  let f : Module.End (ZMod 2) (Fin n → ZMod 2) := Matrix.toLin' A
  let K := LinearMap.ker (f ^ n)
  let I := LinearMap.range (f ^ n)
  have hK_dim : Module.finrank (ZMod 2) K = k := by
    change Module.finrank (ZMod 2) (LinearMap.ker ((Matrix.toLin' A) ^ n)) = k
    rw [← toLin'_pow A n]
    exact hA
  have hV_dim : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hdisj : Disjoint K I := by
    rw [Submodule.disjoint_def]
    intro y hyK hyI
    rcases hyI with ⟨x, rfl⟩
    have hx2 : x ∈ LinearMap.ker (f ^ (n + n)) := by
      simp only [LinearMap.mem_ker] at hyK ⊢
      rw [pow_add, Module.End.mul_apply]; exact hyK
    have hstab : LinearMap.ker (f ^ (n + n)) = LinearMap.ker (f ^ n) := by
      have h1 := ker_pow_eq_finrank f (m := n + n) (by omega)
      have h2 := ker_pow_eq_finrank f (m := n) (by omega)
      rw [h1, h2]
    rw [hstab] at hx2
    exact hx2
  have hcodisj : K ⊔ I = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq K I
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
    have h2 : Module.finrank (ZMod 2) I + Module.finrank (ZMod 2) K =
        Module.finrank (ZMod 2) (Fin n → ZMod 2) :=
      LinearMap.finrank_range_add_finrank_ker (f ^ n)
    omega
  have hcompl : IsCompl K I := ⟨hdisj, codisjoint_iff.mpr hcodisj⟩
  have hI_dim : Module.finrank (ZMod 2) I = n - k := by
    have h2 : Module.finrank (ZMod 2) I + Module.finrank (ZMod 2) K =
        Module.finrank (ZMod 2) (Fin n → ZMod 2) :=
      LinearMap.finrank_range_add_finrank_ker (f ^ n)
    omega
  -- f restricts to K and I
  have hK_inv : ∀ x ∈ K, f x ∈ K := by
    intro x hx
    simp only [K, LinearMap.mem_ker] at hx ⊢
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hx, map_zero]
  have hI_inv : ∀ y ∈ I, f y ∈ I := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]⟩
  let g_lin : Module.End (ZMod 2) K := f.restrict hK_inv
  let h_lin : Module.End (ZMod 2) I := f.restrict hI_inv
  have hg_pow : ∀ m : ℕ, ∀ x : K, ((g_lin ^ m) x : Fin n → ZMod 2) = (f ^ m) x.1 := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      change f ((g_lin ^ m) x).1 = f ((f ^ m) x.1)
      rw [ih x]
  have hg_nilp : g_lin ^ k = 0 := by
    have hgn : g_lin ^ n = 0 := by
      apply LinearMap.ext; intro x; apply Subtype.ext
      exact (hg_pow n x).trans x.2
    have hstab : LinearMap.ker (g_lin ^ n) = LinearMap.ker (g_lin ^ k) := by
      have h1 := ker_pow_eq_finrank g_lin (m := n) (by omega)
      rw [hK_dim] at h1
      exact h1
    have htop : LinearMap.ker (g_lin ^ k) = ⊤ := by
      rw [← hstab, hgn, LinearMap.ker_zero]
    apply LinearMap.ext; intro x
    have hx : x ∈ LinearMap.ker (g_lin ^ k) := by rw [htop]; trivial
    exact hx
  have hh_inj : Function.Injective h_lin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ m =>
      have hx0 : f x.1 = 0 := congr_arg Subtype.val hx
      have hxk : x.1 ∈ K := by
        simp only [K, LinearMap.mem_ker]
        rw [pow_succ, Module.End.mul_apply, hx0, map_zero]
      exact Submodule.disjoint_def.mp hdisj x.1 hxk x.2
  have hh_bij : Function.Bijective h_lin :=
    ⟨hh_inj, LinearMap.injective_iff_surjective.mp hh_inj⟩
  -- Build bases and transport to matrices
  let bK : Module.Basis (Fin k) (ZMod 2) K := Module.finBasisOfFinrankEq (ZMod 2) K hK_dim
  let bI : Module.Basis (Fin (n - k)) (ZMod 2) I := Module.finBasisOfFinrankEq (ZMod 2) I hI_dim
  let eK : (Fin k → ZMod 2) ≃ₗ[ZMod 2] K := bK.equivFun.symm
  let eI : (Fin (n - k) → ZMod 2) ≃ₗ[ZMod 2] I := bI.equivFun.symm
  let e := idxEquiv hk
  let eSum : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2) × (Fin (n - k) → ZMod 2) :=
    { toFun := fun v => (fun a => v (e (Sum.inl a)), fun b => v (e (Sum.inr b)))
      invFun := fun p j => Sum.elim p.1 p.2 (e.symm j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by
        ext j
        cases h : e.symm j with
        | inl a =>
          have hj : e (Sum.inl a) = j := by rw [← h, Equiv.apply_symm_apply]
          dsimp only; rw [h]; simp [hj]
        | inr b =>
          have hj : e (Sum.inr b) = j := by rw [← h, Equiv.apply_symm_apply]
          dsimp only; rw [h]; simp [hj]
      right_inv := fun ⟨u, w⟩ => by
        ext a <;> simp }
  let eP : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    eSum.trans ((eK.prodCongr eI).trans (Submodule.prodEquivOfIsCompl K I hcompl))
  let P_mat : Mat n := LinearMap.toMatrix' eP.toLinearMap
  let P_inv : Mat n := LinearMap.toMatrix' eP.symm.toLinearMap
  let P : (Mat n)ˣ :=
    { val := P_mat
      inv := P_inv
      val_inv := by
        rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
      inv_val := by
        rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id] }
  let g_end : Module.End (ZMod 2) (Fin k → ZMod 2) :=
    eK.symm.toLinearMap ∘ₗ g_lin ∘ₗ eK.toLinearMap
  let h_eqv : (Fin (n - k) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - k) → ZMod 2) :=
    eI.trans ((LinearEquiv.ofBijective h_lin hh_bij).trans eI.symm)
  let g_mat : Mat k := LinearMap.toMatrix' g_end
  let h_unit : (Mat (n - k))ˣ :=
    { val := LinearMap.toMatrix' h_eqv.toLinearMap
      inv := LinearMap.toMatrix' h_eqv.symm.toLinearMap
      val_inv := by
        rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
      inv_val := by
        rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id] }
  have hg_mat_nilp : g_mat ^ k = 0 := by
    have hpow_g : ∀ m : ℕ, g_end ^ m = eK.symm.toLinearMap ∘ₗ (g_lin ^ m) ∘ₗ eK.toLinearMap := by
      intro m
      induction m with
      | zero =>
        apply LinearMap.ext; intro u
        simp
      | succ m ih =>
        apply LinearMap.ext; intro u
        simp [pow_succ, ih, g_end]
    have hg_end_nilp : g_end ^ k = 0 := by
      rw [hpow_g k, hg_nilp]; simp
    rw [← toMatrix'_pow g_end k, hg_end_nilp, map_zero]
  refine ⟨(P, ⟨g_mat, hg_mat_nilp⟩, h_unit), ?_⟩
  -- Verify P * blk hk g_mat h_unit * P⁻¹ = A
  unfold conjMap
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
  have htoP : Matrix.toLin' P.val = eP.toLinearMap := Matrix.toLin'_toMatrix' _
  have htoPi : Matrix.toLin' P.inv = eP.symm.toLinearMap := Matrix.toLin'_toMatrix' _
  rw [htoP, htoPi]
  suffices hcheck : eP.toLinearMap ∘ₗ Matrix.toLin' (blk hk g_mat h_unit.val) =
      f ∘ₗ eP.toLinearMap by
    apply LinearMap.ext; intro v
    have hv := congr_arg (fun L => L (eP.symm v)) hcheck
    simpa [f] using hv
  apply LinearMap.ext; intro v; ext i
  have hblk_apply : ∀ w : Fin n → ZMod 2,
      eSum (Matrix.toLin' (blk hk g_mat h_unit.val) w) =
        (g_end (eSum w).1, h_eqv (eSum w).2) := by
    intro w
    ext a
    · simp only [eSum, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.toLin'_apply, blk, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp e]
      simp only [e, Equiv.symm_apply_apply]
      rw [Fintype.sum_sum_type]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero]
      change (Matrix.toLin' g_mat (eSum w).1) a = g_end (eSum w).1 a
      rw [Matrix.toLin'_toMatrix']
    · simp only [eSum, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.toLin'_apply, blk, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp e]
      simp only [e, Equiv.symm_apply_apply]
      rw [Fintype.sum_sum_type]
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, zero_add]
      change (Matrix.toLin' h_unit.val (eSum w).2) a = h_eqv (eSum w).2 a
      rw [Matrix.toLin'_toMatrix']
      rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  change (Submodule.prodEquivOfIsCompl K I hcompl)
      ((eK.prodCongr eI) (eSum (Matrix.toLin' (blk hk g_mat h_unit.val) v))) i =
    f ((Submodule.prodEquivOfIsCompl K I hcompl) ((eK.prodCongr eI) (eSum v))) i
  rw [hblk_apply v]
  change (eK (g_end (eSum v).1)).1 i + (eI (h_eqv (eSum v).2)).1 i =
    f ((eK (eSum v).1).1 + (eI (eSum v).2).1) i
  rw [map_add, Pi.add_apply]
  congr 1
  · simp [g_end, g_lin]
  · simp [h_eqv, h_lin]

private lemma card_fiber_conjMap {n k : ℕ} (hk : k ≤ n) (A : Mat n)
    (hA : Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A ^ n))) = k) :
    Nat.card { t : (Mat n)ˣ × Nilp k × (Mat (n - k))ˣ // conjMap hk t = A } =
      Nat.card (Mat k)ˣ * Nat.card (Mat (n - k))ˣ := by
  rcases conjMap_surj hk A hA with ⟨⟨P₀, g₀, h₀⟩, hP₀⟩
  let ψ : (Mat k)ˣ × (Mat (n - k))ˣ →
      { t : (Mat n)ˣ × Nilp k × (Mat (n - k))ˣ // conjMap hk t = A } :=
    fun ⟨Q₁, Q₂⟩ =>
      ⟨(P₀ * blkUnit hk Q₁ Q₂,
        ⟨Q₁.inv * g₀.1 * Q₁.val, by
          have hpow : ∀ m : ℕ, (Q₁.inv * g₀.1 * Q₁.val) ^ m = Q₁.inv * g₀.1 ^ m * Q₁.val := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [pow_succ, ih, pow_succ]
              calc Q₁.inv * g₀.1 ^ m * Q₁.val * (Q₁.inv * g₀.1 * Q₁.val)
                  = Q₁.inv * g₀.1 ^ m * (Q₁.val * Q₁.inv) * g₀.1 * Q₁.val := by simp [mul_assoc]
                _ = Q₁.inv * (g₀.1 ^ m * g₀.1) * Q₁.val := by rw [Q₁.val_inv]; simp [mul_assoc]
          rw [hpow k, g₀.2]; simp⟩,
        Q₂⁻¹ * h₀ * Q₂),
       by
        rw [← hP₀]
        unfold conjMap
        simp only [Units.val_mul, blkUnit]
        calc P₀.val * blk hk Q₁.val Q₂.val *
              blk hk (Q₁.inv * g₀.1 * Q₁.val) (Q₂.inv * h₀.val * Q₂.val) *
              (blk hk Q₁.inv Q₂.inv * P₀.inv)
            = P₀.val * (blk hk Q₁.val Q₂.val *
                blk hk (Q₁.inv * g₀.1 * Q₁.val) (Q₂.inv * h₀.val * Q₂.val) *
                blk hk Q₁.inv Q₂.inv) * P₀.inv := by simp [mul_assoc]
          _ = P₀.val * blk hk g₀.1 h₀.val * P₀.inv := by
              rw [blk_mul, blk_mul]
              congr 2
              congr 1
              · calc Q₁.val * (Q₁.inv * g₀.1 * Q₁.val) * Q₁.inv
                    = (Q₁.val * Q₁.inv) * g₀.1 * (Q₁.val * Q₁.inv) := by simp [mul_assoc]
                  _ = g₀.1 := by rw [Q₁.val_inv]; simp
              · calc Q₂.val * (Q₂.inv * h₀.val * Q₂.val) * Q₂.inv
                    = (Q₂.val * Q₂.inv) * h₀.val * (Q₂.val * Q₂.inv) := by simp [mul_assoc]
                  _ = h₀.val := by rw [Q₂.val_inv]; simp⟩
  have hbij : Function.Bijective ψ := by
    constructor
    · rintro ⟨Q₁, Q₂⟩ ⟨Q₁', Q₂'⟩ heq
      have h1 : P₀ * blkUnit hk Q₁ Q₂ = P₀ * blkUnit hk Q₁' Q₂' :=
        congr_arg (fun z => z.1.1) heq
      have h2 : blkUnit hk Q₁ Q₂ = blkUnit hk Q₁' Q₂' := mul_left_cancel h1
      have h3 : blk hk Q₁.val Q₂.val = blk hk Q₁'.val Q₂'.val := congr_arg Units.val h2
      rcases blk_injective hk h3 with ⟨hq1, hq2⟩
      exact Prod.ext (Units.ext hq1) (Units.ext hq2)
    · rintro ⟨⟨P, g, h⟩, hP⟩
      rw [← hP₀] at hP
      unfold conjMap at hP
      let Q : (Mat n)ˣ := P₀⁻¹ * P
      have hcomm : Q.val * blk hk g.1 h.val = blk hk g₀.1 h₀.val * Q.val := by
        have h1 : P₀.inv * (P.val * blk hk g.1 h.val * P.inv) * P.val =
            P₀.inv * (P₀.val * blk hk g₀.1 h₀.val * P₀.inv) * P.val := by rw [hP]
        have hL : P₀.inv * (P.val * blk hk g.1 h.val * P.inv) * P.val =
            (P₀.inv * P.val) * blk hk g.1 h.val := by
          calc P₀.inv * (P.val * blk hk g.1 h.val * P.inv) * P.val
              = (P₀.inv * P.val) * blk hk g.1 h.val * (P.inv * P.val) := by simp [mul_assoc]
            _ = (P₀.inv * P.val) * blk hk g.1 h.val := by rw [P.inv_val, mul_one]
        have hR : P₀.inv * (P₀.val * blk hk g₀.1 h₀.val * P₀.inv) * P.val =
            blk hk g₀.1 h₀.val * (P₀.inv * P.val) := by
          calc P₀.inv * (P₀.val * blk hk g₀.1 h₀.val * P₀.inv) * P.val
              = (P₀.inv * P₀.val) * blk hk g₀.1 h₀.val * (P₀.inv * P.val) := by simp [mul_assoc]
            _ = blk hk g₀.1 h₀.val * (P₀.inv * P.val) := by rw [P₀.inv_val, one_mul]
        rw [hL, hR] at h1
        exact h1
      have hcomm_pow : ∀ m : ℕ, Q.val * (blk hk g.1 h.val) ^ m =
          (blk hk g₀.1 h₀.val) ^ m * Q.val := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcomm, ← mul_assoc, pow_succ]
      have hcomm_n : Q.val * blk hk 0 (h ^ n).val = blk hk 0 (h₀ ^ n).val * Q.val := by
        have h1 := hcomm_pow n
        rw [blk_pow, blk_pow, nilp_pow_eq_zero hk g, nilp_pow_eq_zero hk g₀] at h1
        exact h1
      let e := idxEquiv hk
      let M := Matrix.reindex e.symm e.symm Q.val
      let M' := Matrix.reindex e.symm e.symm Q.inv
      have hM_mul : M * Matrix.fromBlocks 0 0 0 (h ^ n).val =
          Matrix.fromBlocks 0 0 0 (h₀ ^ n).val * M := by
        have h1 := congr_arg (Matrix.reindex e.symm e.symm) hcomm_n
        rw [← reindex_mul, ← reindex_mul] at h1
        have hblk_inv : ∀ (g' : Mat k) (h' : Mat (n - k)),
            Matrix.reindex e.symm e.symm (blk hk g' h') = Matrix.fromBlocks g' 0 0 h' := by
          intro g' h'
          ext x y
          simp [blk, e, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [hblk_inv, hblk_inv] at h1
        exact h1
      have hM_eq : M = Matrix.fromBlocks (Matrix.toBlocks₁₁ M) (Matrix.toBlocks₁₂ M)
          (Matrix.toBlocks₂₁ M) (Matrix.toBlocks₂₂ M) := (Matrix.fromBlocks_toBlocks M).symm
      rw [hM_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hM_mul
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hM_mul
      have hM12 : Matrix.toBlocks₁₂ M = 0 := by
        have h12 : Matrix.toBlocks₁₂ M * (h ^ n).val = 0 := by
          ext i j
          exact congr_fun (congr_fun hM_mul (Sum.inl i)) (Sum.inr j)
        calc Matrix.toBlocks₁₂ M
            = Matrix.toBlocks₁₂ M * ((h ^ n).val * (h ^ n).inv) := by
                rw [(h ^ n).val_inv, Matrix.mul_one]
          _ = (Matrix.toBlocks₁₂ M * (h ^ n).val) * (h ^ n).inv := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [h12, Matrix.zero_mul]
      have hM21 : Matrix.toBlocks₂₁ M = 0 := by
        have h21 : 0 = (h₀ ^ n).val * Matrix.toBlocks₂₁ M := by
          ext i j
          exact congr_fun (congr_fun hM_mul (Sum.inr i)) (Sum.inl j)
        calc Matrix.toBlocks₂₁ M
            = ((h₀ ^ n).inv * (h₀ ^ n).val) * Matrix.toBlocks₂₁ M := by
                rw [(h₀ ^ n).inv_val, Matrix.one_mul]
          _ = (h₀ ^ n).inv * ((h₀ ^ n).val * Matrix.toBlocks₂₁ M) := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [← h21, Matrix.mul_zero]
      have hM_blk : M = Matrix.fromBlocks (Matrix.toBlocks₁₁ M) 0 0 (Matrix.toBlocks₂₂ M) := by
        conv_lhs => rw [hM_eq]
        rw [hM12, hM21]
      have hMM' : M * M' = 1 := by
        simp only [M, M', reindex_mul, Q.val_inv, reindex_one]
      have hM'M : M' * M = 1 := by
        simp only [M, M', reindex_mul, Q.inv_val, reindex_one]
      have hM'_eq : M' = Matrix.fromBlocks (Matrix.toBlocks₁₁ M') (Matrix.toBlocks₁₂ M')
          (Matrix.toBlocks₂₁ M') (Matrix.toBlocks₂₂ M') := (Matrix.fromBlocks_toBlocks M').symm
      rw [hM_blk, hM'_eq, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hMM' hM'M
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hMM' hM'M
      have h11_r : Matrix.toBlocks₁₁ M * Matrix.toBlocks₁₁ M' = 1 := by
        ext i j
        exact congr_fun (congr_fun hMM' (Sum.inl i)) (Sum.inl j)
      have h11_l : Matrix.toBlocks₁₁ M' * Matrix.toBlocks₁₁ M = 1 := by
        ext i j
        exact congr_fun (congr_fun hM'M (Sum.inl i)) (Sum.inl j)
      have h22_r : Matrix.toBlocks₂₂ M * Matrix.toBlocks₂₂ M' = 1 := by
        ext i j
        exact congr_fun (congr_fun hMM' (Sum.inr i)) (Sum.inr j)
      have h22_l : Matrix.toBlocks₂₂ M' * Matrix.toBlocks₂₂ M = 1 := by
        ext i j
        exact congr_fun (congr_fun hM'M (Sum.inr i)) (Sum.inr j)
      let Q₁ : (Mat k)ˣ := ⟨Matrix.toBlocks₁₁ M, Matrix.toBlocks₁₁ M', h11_r, h11_l⟩
      let Q₂ : (Mat (n - k))ˣ := ⟨Matrix.toBlocks₂₂ M, Matrix.toBlocks₂₂ M', h22_r, h22_l⟩
      have hQ_eq : Q = blkUnit hk Q₁ Q₂ := by
        apply Units.ext
        change Q.val = blk hk Q₁.val Q₂.val
        unfold blk
        have hM_back : Matrix.reindex e e M = Q.val := by
          simp [M, Matrix.reindex_apply, Matrix.submatrix_submatrix]
        rw [← hM_back, hM_blk]
      have hP_eq : P = P₀ * blkUnit hk Q₁ Q₂ := by
        rw [← hQ_eq]; simp [Q]
      have hcomm_blk : blk hk (Q₁.val * g.1) (Q₂.val * h.val) =
          blk hk (g₀.1 * Q₁.val) (h₀.val * Q₂.val) := by
        rw [← blk_mul, ← blk_mul]
        have : Q.val = blk hk Q₁.val Q₂.val := congr_arg Units.val hQ_eq
        rwa [← this]
      rcases blk_injective hk hcomm_blk with ⟨hg_rel, hh_rel⟩
      refine ⟨(Q₁, Q₂), ?_⟩
      apply Subtype.ext
      refine Prod.ext hP_eq.symm (Prod.ext ?_ ?_)
      · apply Subtype.ext
        calc Q₁.inv * g₀.1 * Q₁.val
            = Q₁.inv * (g₀.1 * Q₁.val) := by rw [mul_assoc]
          _ = Q₁.inv * (Q₁.val * g.1) := by rw [← hg_rel]
          _ = (Q₁.inv * Q₁.val) * g.1 := by rw [mul_assoc]
          _ = g.1 := by rw [Q₁.inv_val, one_mul]
      · apply Units.ext
        change Q₂.inv * h₀.val * Q₂.val = h.val
        calc Q₂.inv * h₀.val * Q₂.val
            = Q₂.inv * (h₀.val * Q₂.val) := by rw [mul_assoc]
          _ = Q₂.inv * (Q₂.val * h.val) := by rw [← hh_rel]
          _ = (Q₂.inv * Q₂.val) * h.val := by rw [mul_assoc]
          _ = h.val := by rw [Q₂.inv_val, one_mul]
  rw [← Nat.card_congr (Equiv.ofBijective ψ hbij), Nat.card_prod]

private lemma card_nullity_mul_GL {n k : ℕ} (hk : k ≤ n) :
    Nat.card { A : Mat n // Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A ^ n))) = k } *
        Nat.card (Mat k)ˣ =
      Nat.card (Mat n)ˣ * Nat.card (Nilp k) := by
  classical
  let S := { A : Mat n // Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A ^ n))) = k }
  let D := (Mat n)ˣ × Nilp k × (Mat (n - k))ˣ
  let e : D ≃ Σ A : S, { t : D // conjMap hk t = A.1 } :=
    { toFun := fun t => ⟨⟨conjMap hk t, conjMap_mem hk t⟩, ⟨t, rfl⟩⟩
      invFun := fun z => z.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨A, hA⟩, ⟨t, ht⟩⟩ => by
        refine Sigma.ext (Subtype.ext ht) ?_
        exact (Subtype.heq_iff_coe_eq (fun z => by simp [ht])).mpr rfl }
  have hD : Nat.card D = Nat.card S * (Nat.card (Mat k)ˣ * Nat.card (Mat (n - k))ˣ) := by
    rw [Nat.card_congr e]
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_sigma]
    have hfib : ∀ A : S, Fintype.card { t : D // conjMap hk t = A.1 } =
        Fintype.card (Mat k)ˣ * Fintype.card (Mat (n - k))ˣ := by
      intro A
      simpa only [Nat.card_eq_fintype_card] using card_fiber_conjMap hk A.1 A.2
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hD' : Nat.card D = Nat.card (Mat n)ˣ * (Nat.card (Nilp k) * Nat.card (Mat (n - k))ˣ) := by
    simp only [D, Nat.card_prod]
  have hpos : 0 < Nat.card (Mat (n - k))ˣ := card_units_mat_pos (n - k)
  have heq : Nat.card S * Nat.card (Mat k)ˣ * Nat.card (Mat (n - k))ˣ =
      Nat.card (Mat n)ˣ * Nat.card (Nilp k) * Nat.card (Mat (n - k))ˣ := by
    linarith [hD, hD']
  exact Nat.eq_of_mul_eq_mul_right hpos heq

/-! ### Part 3: Telescoping Fine-Herstein and Conjunct (1) -/

private def nilpRatio (k : ℕ) : ℝ := (Nat.card (Nilp k) : ℝ) / (Nat.card (Mat k)ˣ : ℝ)

private def partialProd (n : ℕ) : ℝ := ∏ j ∈ range n, (1 - 1 / (2 : ℝ) ^ (j + 1))

private lemma partialProd_pos (n : ℕ) : 0 < partialProd n := by
  unfold partialProd
  refine Finset.prod_pos fun j _ => ?_
  have h1 : (1 : ℝ) < (2 : ℝ) ^ (j + 1) := by
    have : (1 : ℝ) < 2 := by norm_num
    exact one_lt_pow₀ this (Nat.succ_ne_zero j)
  have h2 : 1 / (2 : ℝ) ^ (j + 1) < 1 := by
    rw [div_lt_one (by positivity)]; exact h1
  linarith

private lemma probability_eq_nilpRatio_mul {n k : ℕ} (hk : k ≤ n) :
    OMA.S_oeis_a385355.probability n k = nilpRatio k * partialProd n := by
  unfold OMA.S_oeis_a385355.probability nilpRatio partialProd
  rw [← card_units_mat_div_pow n]
  have hGL : (Nat.card (Mat k)ˣ : ℝ) ≠ 0 := by exact_mod_cast (card_units_mat_pos k).ne'
  have h2n : (2 : ℝ) ^ (n * n) ≠ 0 := by positivity
  have hcnt : (Nat.card { A : Mat n //
        Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A ^ n))) = k } : ℝ) *
      (Nat.card (Mat k)ˣ : ℝ) =
      (Nat.card (Mat n)ˣ : ℝ) * (Nat.card (Nilp k) : ℝ) := by
    exact_mod_cast card_nullity_mul_GL hk
  field_simp [hGL, h2n]
  linarith

private lemma sum_probability_eq_one (n : ℕ) :
    ∑ k ∈ range (n + 1), OMA.S_oeis_a385355.probability n k = 1 := by
  classical
  unfold OMA.S_oeis_a385355.probability
  rw [← Finset.sum_div]
  have h2n : (2 : ℝ) ^ (n * n) ≠ 0 := by positivity
  rw [div_eq_one_iff_eq h2n]
  have hsum_nat : ∑ k ∈ range (n + 1),
      Nat.card { A : Mat n //
        Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A ^ n))) = k } = 2 ^ (n * n) := by
    let e : Mat n ≃ Σ k : Fin (n + 1),
        { A : Mat n // Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A ^ n))) = k.1 } :=
      { toFun := fun A =>
          ⟨⟨Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A ^ n))), by
            have hle := Submodule.finrank_le (LinearMap.ker (Matrix.toLin' (A ^ n)))
            rw [Module.finrank_pi, Fintype.card_fin] at hle
            omega⟩, ⟨A, rfl⟩⟩
        invFun := fun z => z.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨k, hk⟩, ⟨A, hA⟩⟩ => by
          refine Sigma.ext (Fin.ext hA) ?_
          exact (Subtype.heq_iff_coe_eq (fun z => by simp [hA])).mpr rfl }
    have hcard : Nat.card (Mat n) = 2 ^ (n * n) := by
      rw [Nat.card_eq_fintype_card]
      change Fintype.card (Fin n → Fin n → ZMod 2) = 2 ^ (n * n)
      simp [ZMod.card, pow_mul]
    rw [← hcard, Nat.card_congr e]
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range
      (fun k => Fintype.card { A : Mat n //
        Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A ^ n))) = k })]
  exact_mod_cast hsum_nat

private lemma sum_nilpRatio (n : ℕ) :
    ∑ k ∈ range (n + 1), nilpRatio k = (partialProd n)⁻¹ := by
  have h1 := sum_probability_eq_one n
  have h2 : ∑ k ∈ range (n + 1), OMA.S_oeis_a385355.probability n k =
      (∑ k ∈ range (n + 1), nilpRatio k) * partialProd n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact probability_eq_nilpRatio_mul (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [h2] at h1
  exact eq_inv_of_mul_eq_one_left h1

private lemma nilpRatio_eq_ratio (k : ℕ) :
    nilpRatio k = OMA.S_oeis_a385355.ratio k := by
  cases k with
  | zero =>
    have h0 := sum_nilpRatio 0
    simp only [zero_add, Finset.sum_range_one, partialProd, Finset.prod_range_zero, inv_one] at h0
    rw [h0]
    norm_num [OMA.S_oeis_a385355.ratio, OMA.S_oeis_a385355.qfactorial]
  | succ m =>
    have h1 := sum_nilpRatio (m + 1)
    have h0 := sum_nilpRatio m
    rw [Finset.sum_range_succ, h0] at h1
    have hnr : nilpRatio (m + 1) = (partialProd (m + 1))⁻¹ - (partialProd m)⁻¹ := by linarith
    rw [hnr]
    have hstep : partialProd (m + 1) = partialProd m * (1 - 1 / (2 : ℝ) ^ (m + 1)) := by
      unfold partialProd
      rw [Finset.prod_range_succ]
    have hp0 : partialProd m ≠ 0 := (partialProd_pos m).ne'
    have hp1 : partialProd (m + 1) ≠ 0 := (partialProd_pos (m + 1)).ne'
    have h2m : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    have hdiff : (partialProd (m + 1))⁻¹ - (partialProd m)⁻¹ =
        (partialProd (m + 1))⁻¹ * (1 / (2 : ℝ) ^ (m + 1)) := by
      apply mul_left_cancel₀ hp1
      rw [mul_sub, mul_inv_cancel₀ hp1, ← mul_assoc, mul_inv_cancel₀ hp1, one_mul, hstep]
      rw [mul_right_comm, mul_inv_cancel₀ hp0, one_mul]
      ring
    rw [hdiff]
    have hP : partialProd (m + 1) =
        (2 : ℝ) ^ ((m + 1).choose 2) * (OMA.S_oeis_a385355.qfactorial (m + 1) : ℝ) /
          (2 : ℝ) ^ ((m + 1) * (m + 1)) := by
      unfold partialProd
      rw [← card_units_mat_div_pow (m + 1), card_units_mat_eq_qfactorial (m + 1)]
      push_cast
      rfl
    have hqpos : (OMA.S_oeis_a385355.qfactorial (m + 1) : ℝ) ≠ 0 := by
      have hpos : 0 < OMA.S_oeis_a385355.qfactorial (m + 1) := by
        unfold OMA.S_oeis_a385355.qfactorial
        refine Finset.prod_pos fun j _ => ?_
        have : 1 < 2 ^ (j + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero j)
        omega
      exact_mod_cast hpos.ne'
    have hexp : (m + 1) * (m + 1) = (m + 1) + (m + 1).choose 2 * 2 := by
      rw [Nat.choose_two_right]
      have hdiv : 2 ∣ (m + 1) * m := Nat.even_mul_pred_self (m + 1) |>.two_dvd
      have h2 : 2 * ((m + 1) * m / 2) = (m + 1) * m := Nat.mul_div_cancel' hdiv
      simp only [Nat.add_sub_cancel]
      linarith
    rw [hP, OMA.S_oeis_a385355.ratio, hexp, pow_add, pow_mul, sq]
    have h2c : (2 : ℝ) ^ ((m + 1).choose 2) ≠ 0 := by positivity
    field_simp [hqpos, h2m, h2c]

private lemma conjunct1 :
    ∀ n k : ℕ, k ≤ n →
      OMA.S_oeis_a385355.probability n k =
        OMA.S_oeis_a385355.ratio k * (∏ j ∈ range n, (1 - 1 / (2 : ℝ) ^ (j + 1))) := by
  intro n k hk
  rw [probability_eq_nilpRatio_mul hk, nilpRatio_eq_ratio k]
  rfl

/-! ### Part 4: Convergence and Conjuncts (2) & (3) -/

private lemma hasProd_productLimit {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    HasProd (fun j : ℕ => 1 - c / (2 : ℝ) ^ (j + 1)) (OMA.S_oeis_a385355.productLimit c) := by
  have hpos : ∀ j : ℕ, 0 < 1 - c / (2 : ℝ) ^ (j + 1) := by
    intro j
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le j))
    have hdiv : c / (2 : ℝ) ^ (j + 1) ≤ 1 / 2 := by
      calc c / (2 : ℝ) ^ (j + 1) ≤ 1 / (2 : ℝ) ^ (j + 1) := by gcongr
        _ ≤ 1 / 2 := by gcongr
    linarith
  have hlog_bound : ∀ j : ℕ, ‖Real.log (1 - c / (2 : ℝ) ^ (j + 1))‖ ≤
      2 * c * ((1 / 2 : ℝ) ^ (j + 1)) := by
    intro j
    set x := c / (2 : ℝ) ^ (j + 1)
    have hx0 : 0 ≤ x := by positivity
    have hx12 : x ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (j + 1) :=
              pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le j))
      calc c / (2 : ℝ) ^ (j + 1) ≤ 1 / (2 : ℝ) ^ (j + 1) := by gcongr
        _ ≤ 1 / 2 := by gcongr
    have h1mx : 1 / 2 ≤ 1 - x := by linarith
    have hlog_le : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have hlog_ge : -(2 * x) ≤ Real.log (1 - x) := by
      have hinv := Real.log_le_sub_one_of_pos (x := (1 - x)⁻¹) (by positivity)
      rw [Real.log_inv] at hinv
      have hbound : (1 - x)⁻¹ - 1 ≤ 2 * x := by
        have hpos1 : (0 : ℝ) < 1 - x := by linarith
        rw [inv_eq_one_div, div_sub_one hpos1.ne', div_le_iff₀ hpos1]
        nlinarith
      linarith
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_le]
    have hxeq : 2 * x = 2 * c * ((1 / 2 : ℝ) ^ (j + 1)) := by
      simp only [x, one_div, inv_pow]; ring
    linarith
  have hsum_maj : Summable (fun j : ℕ => 2 * c * ((1 / 2 : ℝ) ^ (j + 1))) := by
    have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h1 : Summable (fun j : ℕ => (2 * c * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ j) :=
      hgeom.mul_left _
    refine h1.congr fun j => ?_
    rw [pow_succ]; ring
  have hsum_log : Summable (fun j : ℕ => Real.log (1 - c / (2 : ℝ) ^ (j + 1))) :=
    Summable.of_norm_bounded hsum_maj hlog_bound
  have hprod : HasProd (fun j : ℕ => 1 - c / (2 : ℝ) ^ (j + 1))
      (Real.exp (∑' j : ℕ, Real.log (1 - c / (2 : ℝ) ^ (j + 1)))) := by
    rw [HasProd]
    have h1 := (Real.continuous_exp.tendsto _).comp hsum_log.hasSum
    refine h1.congr fun s => ?_
    simp only [Function.comp_apply, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => Real.exp_log (hpos j)
  have hmul : Multipliable (fun j : ℕ => 1 - c / (2 : ℝ) ^ (j + 1)) := ⟨_, hprod⟩
  exact hmul.hasProd

private lemma tendsto_productLimit {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Tendsto (fun n => ∏ j ∈ range n, (1 - c / (2 : ℝ) ^ (j + 1))) atTop
      (𝓝 (OMA.S_oeis_a385355.productLimit c)) :=
  (hasProd_productLimit hc0 hc1).tendsto_prod_nat

private lemma conjunct2 :
    ∀ k : ℕ, Tendsto (fun n => OMA.S_oeis_a385355.probability n k) atTop
      (𝓝 (OMA.S_oeis_a385355.ratio k * OMA.S_oeis_a385355.productLimit 1)) := by
  intro k
  have h1 := (tendsto_productLimit (c := 1) (by norm_num) le_rfl).const_mul
    (OMA.S_oeis_a385355.ratio k)
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  exact (conjunct1 n k hn).symm

private lemma bernoulli_prod_sub {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) :
    ∀ n : ℕ, 1 - ∑ j ∈ range n, a j ≤ ∏ j ∈ range n, (1 - a j) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hsum_nonneg : 0 ≤ ∑ j ∈ range n, a j := Finset.sum_nonneg fun j _ => ha0 j
    have h1 : (1 - ∑ j ∈ range n, a j) * (1 - a n) ≤
        (∏ j ∈ range n, (1 - a j)) * (1 - a n) :=
      mul_le_mul_of_nonneg_right ih (by linarith [ha1 n])
    have h2 : 1 - (∑ j ∈ range n, a j + a n) ≤ (1 - ∑ j ∈ range n, a j) * (1 - a n) := by
      nlinarith [ha0 n]
    exact h2.trans h1

private lemma sum_inv_two_pow_le_one (n : ℕ) :
    ∑ j ∈ range n, (1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ 1 := by
  have h : ∀ m : ℕ, ∑ j ∈ range m, (1 : ℝ) / (2 : ℝ) ^ (j + 1) = 1 - 1 / (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h n]
  have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n := by positivity
  linarith

private lemma conjunct3 :
    ¬ Tendsto (fun n => OMA.S_oeis_a385355.probability n 4) atTop
      (𝓝 (OMA.S_oeis_a385355.productLimit (OMA.S_oeis_a385355.ratio 4))) := by
  intro hbad
  have heq : OMA.S_oeis_a385355.ratio 4 * OMA.S_oeis_a385355.productLimit 1 =
      OMA.S_oeis_a385355.productLimit (OMA.S_oeis_a385355.ratio 4) :=
    tendsto_nhds_unique (conjunct2 4) hbad
  have hr4 : OMA.S_oeis_a385355.ratio 4 = 64 / 315 := by
    have hc4 : Nat.choose 4 2 = 6 := by decide
    norm_num [OMA.S_oeis_a385355.ratio, OMA.S_oeis_a385355.qfactorial, Finset.prod_range_succ, hc4]
  -- Upper bound on productLimit 1: ≤ 3/8
  have hup : OMA.S_oeis_a385355.productLimit 1 ≤ 3 / 8 := by
    refine le_of_tendsto (tendsto_productLimit (c := 1) (by norm_num) le_rfl) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hsplit : ∏ j ∈ range n, (1 - 1 / (2 : ℝ) ^ (j + 1)) =
        (∏ j ∈ range 2, (1 - 1 / (2 : ℝ) ^ (j + 1))) *
        ∏ j ∈ Finset.Ico 2 n, (1 - 1 / (2 : ℝ) ^ (j + 1)) := by
      have hdisj : Disjoint (range 2) (Finset.Ico 2 n) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_range] at hj1
        rw [Finset.mem_Ico] at hj2
        omega
      have hunion : range 2 ∪ Finset.Ico 2 n = range n := by
        ext j
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [← Finset.prod_union hdisj, hunion]
    rw [hsplit]
    have htail : ∏ j ∈ Finset.Ico 2 n, (1 - 1 / (2 : ℝ) ^ (j + 1)) ≤ 1 := by
      refine Finset.prod_le_one (fun j _ => ?_) (fun j _ => ?_)
      · have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
        have : 1 / (2 : ℝ) ^ (j + 1) ≤ 1 := div_le_one_of_le₀ h2 (by positivity)
        linarith
      · have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (j + 1) := by positivity
        linarith
    have hhead : ∏ j ∈ range 2, (1 - 1 / (2 : ℝ) ^ (j + 1)) = 3 / 8 := by
      norm_num [Finset.prod_range_succ]
    rw [hhead]
    nlinarith
  -- Lower bound on productLimit (ratio 4): ≥ 1 - ratio 4 = 251 / 315
  have hlo : 1 - OMA.S_oeis_a385355.ratio 4 ≤
      OMA.S_oeis_a385355.productLimit (OMA.S_oeis_a385355.ratio 4) := by
    refine ge_of_tendsto (tendsto_productLimit (c := OMA.S_oeis_a385355.ratio 4)
      (by rw [hr4]; norm_num) (by rw [hr4]; norm_num)) ?_
    filter_upwards with n
    have hb := bernoulli_prod_sub (a := fun j => OMA.S_oeis_a385355.ratio 4 / (2 : ℝ) ^ (j + 1))
      (fun j => by rw [hr4]; positivity)
      (fun j => by
        rw [hr4]
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
        calc (64 / 315 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ (64 / 315 : ℝ) / 1 := by gcongr
          _ ≤ 1 := by norm_num)
      n
    have hsum : ∑ j ∈ range n, OMA.S_oeis_a385355.ratio 4 / (2 : ℝ) ^ (j + 1) ≤
        OMA.S_oeis_a385355.ratio 4 := by
      calc ∑ j ∈ range n, OMA.S_oeis_a385355.ratio 4 / (2 : ℝ) ^ (j + 1)
          = OMA.S_oeis_a385355.ratio 4 * ∑ j ∈ range n, (1 : ℝ) / (2 : ℝ) ^ (j + 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ OMA.S_oeis_a385355.ratio 4 * 1 :=
              mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_one n) (by rw [hr4]; norm_num)
        _ = OMA.S_oeis_a385355.ratio 4 := mul_one _
    linarith
  rw [hr4] at heq hlo
  linarith

end

end OMA.S_oeis_a385355_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a385355.main :=
  ⟨OMA.S_oeis_a385355_Proof.conjunct1,
   OMA.S_oeis_a385355_Proof.conjunct2,
   OMA.S_oeis_a385355_Proof.conjunct3⟩
