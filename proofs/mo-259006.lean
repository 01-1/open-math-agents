import OMAStatements.S_mo_259006

open OMA.S_mo_259006
open Polynomial Matrix

namespace OMA.P_mo_259006

private lemma roots_prod_X_sub_C {ι R : Type*} [CommRing R] [IsDomain R] [DecidableEq ι]
    (s : Finset ι) (f : ι → R) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).roots = s.val.map f := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hprod_ne : (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (f i)
    rw [Finset.prod_insert ha, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hprod_ne),
      Polynomial.roots_X_sub_C, ih, Finset.insert_val_of_notMem ha, Multiset.map_cons,
      Multiset.singleton_add]

private lemma roots_multiset_prod_X_sub_C {R : Type*} [CommRing R] [IsDomain R] (m : Multiset R) :
    (m.map (fun a => Polynomial.X - Polynomial.C a)).prod.roots = m := by
  induction m using Multiset.induction with
  | empty => simp
  | @cons a m ih =>
    have hne : (m.map (fun b => Polynomial.X - Polynomial.C b)).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro hmem
      obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp hmem
      exact Polynomial.X_sub_C_ne_zero b hb
    rw [Multiset.map_cons, Multiset.prod_cons,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hne),
      Polynomial.roots_X_sub_C, ih, Multiset.singleton_add]

private lemma charpoly_eq_prod {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (α : G → ℂ) (hdet : (groupMat α).det ≠ 0) (B : Matrix G G ℚ)
    (hB : B.map (algebraMap ℚ ℂ) = groupMat α * Matrix.diagonal α * (groupMat α)⁻¹) :
    B.charpoly.map (algebraMap ℚ ℂ) = ∏ g : G, (Polynomial.X - Polynomial.C (α g)) := by
  rw [← Matrix.charpoly_map, hB, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul,
    Matrix.charpoly_diagonal]

private lemma alpha_injective {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (α : G → ℂ) (hdet : (groupMat α).det ≠ 0) (B : Matrix G G ℚ)
    (hB : B.map (algebraMap ℚ ℂ) = groupMat α * Matrix.diagonal α * (groupMat α)⁻¹)
    (hirr : Irreducible B.charpoly) :
    Function.Injective α := by
  have hsep : (B.charpoly.map (algebraMap ℚ ℂ)).Separable := hirr.separable.map
  have hnodup : (B.charpoly.map (algebraMap ℚ ℂ)).roots.Nodup := Polynomial.nodup_roots hsep
  rw [charpoly_eq_prod α hdet B hB, roots_prod_X_sub_C] at hnodup
  intro g₁ g₂ heq
  exact (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp hnodup
    g₁ (Finset.mem_univ g₁) g₂ (Finset.mem_univ g₂) heq

private lemma main_proof {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (α : G → ℂ) (hdet : (groupMat α).det ≠ 0) (B : Matrix G G ℚ)
    (hB : B.map (algebraMap ℚ ℂ) = groupMat α * Matrix.diagonal α * (groupMat α)⁻¹)
    (hirr : Irreducible B.charpoly) :
    Nonempty (B.charpoly.Gal ≃* G) := by
  let p : ℚ[X] := B.charpoly
  let K := p.SplittingField
  have hp_monic : p.Monic := B.charpoly_monic
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have hchar_C : p.map (algebraMap ℚ ℂ) = ∏ g : G, (Polynomial.X - Polynomial.C (α g)) :=
    charpoly_eq_prod α hdet B hB
  have hα_inj : Function.Injective α := alpha_injective α hdet B hB hirr
  have hsplits_C : (p.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let e : K →ₐ[ℚ] ℂ := Polynomial.SplittingField.lift p hsplits_C
  have he_inj : Function.Injective e := e.toRingHom.injective
  have hsplits_K : (p.map (algebraMap ℚ K)).Splits := Polynomial.SplittingField.splits p
  have hpK_prod : p.map (algebraMap ℚ K) =
      ((p.map (algebraMap ℚ K)).roots.map (fun a => Polynomial.X - Polynomial.C a)).prod :=
    hsplits_K.eq_prod_roots_of_monic (hp_monic.map _)
  have hroots_map : ((p.map (algebraMap ℚ K)).roots.map e) = Finset.univ.val.map α := by
    have hmap_eq : p.map (algebraMap ℚ ℂ) =
        (((p.map (algebraMap ℚ K)).roots.map e).map (fun a => Polynomial.X - Polynomial.C a)).prod := by
      have hcomp : p.map (algebraMap ℚ ℂ) = (p.map (algebraMap ℚ K)).map e.toRingHom := by
        rw [Polynomial.map_map]
        congr 1
        exact e.comp_algebraMap.symm
      conv_lhs => rw [hcomp, hpK_prod]
      rw [Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun a _ => ?_
      simp
    have hr := congrArg Polynomial.roots hmap_eq
    rw [hchar_C, roots_prod_X_sub_C, roots_multiset_prod_X_sub_C] at hr
    exact hr.symm
  have hex_r : ∀ g : G, ∃ y : K, y ∈ (p.map (algebraMap ℚ K)).roots ∧ e y = α g := by
    intro g
    have hmem : α g ∈ (p.map (algebraMap ℚ K)).roots.map e := by
      rw [hroots_map]
      exact Multiset.mem_map_of_mem α (Finset.mem_univ g)
    exact Multiset.mem_map.mp hmem
  let r : G → K := fun g => Classical.choose (hex_r g)
  have hr_mem : ∀ g : G, r g ∈ (p.map (algebraMap ℚ K)).roots :=
    fun g => (Classical.choose_spec (hex_r g)).1
  have he_r : ∀ g : G, e (r g) = α g :=
    fun g => (Classical.choose_spec (hex_r g)).2
  have hr_inj : Function.Injective r := by
    intro g₁ g₂ h
    exact hα_inj (by rw [← he_r g₁, ← he_r g₂, h])
  have hr_rootSet : ∀ g : G, r g ∈ p.rootSet K := by
    intro g
    rw [Polynomial.mem_rootSet_of_ne hp_ne, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact (Polynomial.mem_roots (Polynomial.map_ne_zero hp_ne)).mp (hr_mem g)
  have hrootSet_range : ∀ x : K, x ∈ p.rootSet K → ∃ g : G, r g = x := by
    intro x hx
    have haeval : Polynomial.aeval x p = 0 := (Polynomial.mem_rootSet_of_ne hp_ne).mp hx
    have haevalC : Polynomial.eval (e x) (p.map (algebraMap ℚ ℂ)) = 0 := by
      rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply e x p,
        haeval, map_zero]
    rw [hchar_C, Polynomial.eval_prod] at haevalC
    obtain ⟨g, _, hg⟩ := Finset.prod_eq_zero_iff.mp haevalC
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hg
    exact ⟨g, he_inj (by rw [he_r g, hg])⟩
  -- Pull back the matrix equation B * X = X * D to K
  let BK : Matrix G G K := B.map (algebraMap ℚ K)
  let XK : Matrix G G K := Matrix.of fun k i => r (i⁻¹ * k)
  let DK : Matrix G G K := Matrix.diagonal r
  have hXK_map : XK.map e.toRingHom = groupMat α := by
    ext k i
    simp [XK, groupMat, he_r]
  have hDK_map : DK.map e.toRingHom = Matrix.diagonal α := by
    ext k i
    by_cases hki : k = i <;> simp [DK, hki, he_r]
  have hBK_map : BK.map e.toRingHom = B.map (algebraMap ℚ ℂ) := by
    ext k i
    simp [BK]
  have hdetK : XK.det ≠ 0 := by
    intro h0
    apply hdet
    rw [← hXK_map]
    change (e.toRingHom.mapMatrix XK).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  have hBX_eq_XD : BK * XK = XK * DK := by
    have hmap : (BK * XK).map e.toRingHom = (XK * DK).map e.toRingHom := by
      rw [Matrix.map_mul, Matrix.map_mul, hBK_map, hXK_map, hDK_map, hB,
        Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
    ext k i
    exact he_inj (congrFun (congrFun hmap k) i)
  have hsum_ne : ∑ g : G, r g ≠ 0 := by
    intro hsum0
    let ones : G → K := fun _ => 1
    have hmul0 : ones ᵥ* XK = 0 := by
      ext i
      simp only [vecMul, dotProduct, ones, one_mul, Pi.zero_apply, XK, Matrix.of_apply]
      have hreidx := Equiv.sum_comp (Equiv.mulLeft i⁻¹) r
      exact hreidx.trans hsum0
    have hones0 : ones = 0 := by
      have h1 : (ones ᵥ* XK) ᵥ* XK⁻¹ = 0 := by rw [hmul0, Matrix.zero_vecMul]
      rwa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetK),
        Matrix.vecMul_one] at h1
    have h10 : (1 : K) = 0 := congrFun hones0 1
    exact one_ne_zero h10
  -- Induced action π of p.Gal on G via σ (r g) = r (π σ g)
  have hσ_ex : ∀ (σ : p.Gal) (g : G), ∃ h : G, r h = σ (r g) := by
    intro σ g
    apply hrootSet_range
    have h1 := hr_rootSet g
    rw [Polynomial.mem_rootSet_of_ne hp_ne] at h1 ⊢
    let σA : K ≃ₐ[ℚ] K := σ
    change Polynomial.aeval (σA.toAlgHom (r g)) p = 0
    rw [Polynomial.aeval_algHom_apply σA.toAlgHom (r g) p, h1, map_zero]
  let π : p.Gal → G → G := fun σ g => Classical.choose (hσ_ex σ g)
  have hπ_spec : ∀ (σ : p.Gal) (g : G), σ (r g) = r (π σ g) :=
    fun σ g => (Classical.choose_spec (hσ_ex σ g)).symm
  have hπ_bij : ∀ σ : p.Gal, Function.Bijective (π σ) := by
    intro σ
    refine ⟨?_, ?_⟩
    · intro g₁ g₂ h
      exact hr_inj (EquivLike.injective σ (by rw [hπ_spec, hπ_spec, h]))
    · intro h
      refine ⟨π σ⁻¹ h, ?_⟩
      apply hr_inj
      rw [← hπ_spec, ← hπ_spec]
      exact AlgEquiv.apply_symm_apply σ (r h)
  -- Key rigidity lemma: for every σ ∈ Gal and k ∈ G, π σ k = (π σ 1)⁻¹ * k
  have hπ_rigid : ∀ (σ : p.Gal) (k : G), π σ k = (π σ 1)⁻¹ * k := by
    intro σ
    let v : G → K := fun k => r k
    let w : G → K := fun k => σ (r k)
    have hBv : BK *ᵥ v = r 1 • v := by
      ext k
      have hcol := congrFun (congrFun hBX_eq_XD k) 1
      simp only [Matrix.mul_apply, mulVec, dotProduct, XK, DK, Matrix.of_apply,
        Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        inv_one, one_mul, Pi.smul_apply, smul_eq_mul, v] at hcol ⊢
      rw [hcol, mul_comm]
    have hBw : BK *ᵥ w = r (π σ 1) • w := by
      let σA : K ≃ₐ[ℚ] K := σ
      ext k
      have h1 := congrArg σA (congrFun hBv k)
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, BK,
        Matrix.map_apply, AlgEquiv.commutes] at h1 ⊢
      rw [← hπ_spec σ 1]
      exact h1
    let c : G → K := XK⁻¹ *ᵥ w
    have hXc : XK *ᵥ c = w := by
      dsimp only [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetK),
        Matrix.one_mulVec]
    have hDc : DK *ᵥ c = r (π σ 1) • c := by
      have h1 : XK *ᵥ (DK *ᵥ c) = XK *ᵥ (r (π σ 1) • c) := by
        rw [Matrix.mulVec_mulVec, ← hBX_eq_XD, ← Matrix.mulVec_mulVec, hXc, hBw,
          Matrix.mulVec_smul, hXc]
      have h2 := congrArg (fun u => XK⁻¹ *ᵥ u) h1
      rw [Matrix.mulVec_mulVec (v := DK *ᵥ c), Matrix.mulVec_mulVec (v := r (π σ 1) • c),
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetK),
        Matrix.one_mulVec, Matrix.one_mulVec] at h2
      exact h2
    have hc_zero : ∀ j : G, j ≠ π σ 1 → c j = 0 := by
      intro j hj
      have hcoord := congrFun hDc j
      simp only [mulVec, dotProduct, DK, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hcoord
      have hsub : (r j - r (π σ 1)) * c j = 0 := by linear_combination hcoord
      rcases mul_eq_zero.mp hsub with hr_eq | hcj
      · exact absurd (hr_inj (sub_eq_zero.mp hr_eq)) hj
      · exact hcj
    have hw_eq : ∀ k : G, r (π σ k) = c (π σ 1) * r ((π σ 1)⁻¹ * k) := by
      intro k
      have h1 : w k = (XK *ᵥ c) k := (congrFun hXc k).symm
      rw [← hπ_spec σ k]
      change w k = _
      rw [h1]
      simp only [mulVec, dotProduct, XK, Matrix.of_apply]
      rw [Finset.sum_eq_single (π σ 1)]
      · ring
      · intro j _ hj
        rw [hc_zero j hj, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hc1 : c (π σ 1) = 1 := by
      have hsum_eq : ∑ k : G, r (π σ k) = c (π σ 1) * ∑ k : G, r ((π σ 1)⁻¹ * k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => hw_eq k
      have hlhs : ∑ k : G, r (π σ k) = ∑ g : G, r g :=
        Equiv.sum_comp (Equiv.ofBijective (π σ) (hπ_bij σ)) r
      have hrhs : ∑ k : G, r ((π σ 1)⁻¹ * k) = ∑ g : G, r g :=
        Equiv.sum_comp (Equiv.mulLeft (π σ 1)⁻¹) r
      rw [hlhs, hrhs] at hsum_eq
      have hfac : (1 - c (π σ 1)) * ∑ g : G, r g = 0 := by linear_combination hsum_eq
      rcases mul_eq_zero.mp hfac with hc_sub | hsum0
      · exact (sub_eq_zero.mp hc_sub).symm
      · exact absurd hsum0 hsum_ne
    intro k
    apply hr_inj
    simpa [hc1] using hw_eq k
  have hπ_inv : ∀ σ : p.Gal, (π σ 1)⁻¹ = π σ 1 := by
    intro σ
    have h1 := hπ_rigid σ 1
    simpa using h1.symm
  have hπ_mul_left : ∀ (σ : p.Gal) (k : G), π σ k = π σ 1 * k := by
    intro σ k
    rw [hπ_rigid σ k, hπ_inv σ]
  -- Build the group homomorphism φ : p.Gal →* G
  let φ : p.Gal →* G :=
    { toFun := fun σ => π σ 1
      map_one' := by
        apply hr_inj
        rw [← hπ_spec 1 1]
        rfl
      map_mul' := fun σ τ => by
        have hcomp : π (σ * τ) 1 = π σ (π τ 1) := by
          apply hr_inj
          rw [← hπ_spec (σ * τ) 1, ← hπ_spec σ (π τ 1), ← hπ_spec τ 1]
          rfl
        rw [hcomp, hπ_mul_left σ (π τ 1)] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    apply Polynomial.Gal.ext
    intro x hx
    obtain ⟨g, rfl⟩ := hrootSet_range x hx
    have h1 : π σ g = g := by
      rw [hπ_mul_left σ g]
      change φ σ * g = g
      rw [hσ, one_mul]
    rw [hπ_spec σ g, h1]
    rfl
  have hφ_surj : Function.Surjective φ := by
    intro h
    have hmin1 := minpoly.eq_of_irreducible hirr ((Polynomial.mem_rootSet_of_ne hp_ne).mp (hr_rootSet 1))
    have hminh := minpoly.eq_of_irreducible hirr ((Polynomial.mem_rootSet_of_ne hp_ne).mp (hr_rootSet h))
    have : Normal ℚ p.SplittingField := Polynomial.SplittingField.instNormal p
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ) p.SplittingField).mp (hminh.symm.trans hmin1)
    refine ⟨σ, ?_⟩
    change π σ 1 = h
    apply hr_inj
    rw [← hπ_spec σ 1]
    exact hσ
  exact ⟨MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩

end OMA.P_mo_259006

theorem OMA.solution : type_of% @OMA.S_mo_259006.main :=
  fun _ _ _ _ α hdet B hB hirr => OMA.P_mo_259006.main_proof α hdet B hB hirr
