import OMAStatements.S_mo_377254
import Mathlib

open OMA.S_mo_377254

private noncomputable def coordEquiv {m : ℕ} (n : Fin m → ℕ) :
    Blocks n ≃ₗ[ℂ] (Entry n → ℂ) where
  toFun B c := B c.1 c.2.1 c.2.2
  invFun f i r s := f ⟨i, r, s⟩
  left_inv B := by ext i r s; rfl
  right_inv f := by ext ⟨i, r, s⟩; rfl
  map_add' B₁ B₂ := by ext ⟨i, r, s⟩; rfl
  map_smul' a B := by ext ⟨i, r, s⟩; rfl

private lemma coordEquiv_one {m : ℕ} (n : Fin m → ℕ) (c : Entry n) :
    coordEquiv n (1 : Blocks n) c = if c.2.1 = c.2.2 then 1 else 0 := by
  change (1 : Blocks n) c.1 c.2.1 c.2.2 = _
  simp [Matrix.one_apply]

private lemma coordEquiv_mul {m : ℕ} (n : Fin m → ℕ) (B₁ B₂ : Blocks n) (c : Entry n) :
    coordEquiv n (B₁ * B₂) c =
      ∑ k : Fin (n c.1), coordEquiv n B₁ ⟨c.1, c.2.1, k⟩ * coordEquiv n B₂ ⟨c.1, k, c.2.2⟩ := by
  change (B₁ c.1 * B₂ c.1) c.2.1 c.2.2 = ∑ k : Fin (n c.1), B₁ c.1 c.2.1 k * B₂ c.1 k c.2.2
  exact Matrix.mul_apply

private lemma group_of_left_axioms {α : Type*} (e : α) (t : α → α → α)
    (h_assoc : ∀ a b c, t (t a b) c = t a (t b c))
    (h_one_mul : ∀ a, t e a = a)
    (h_left_inv : ∀ a, ∃ b, t b a = e) :
    ∃ _ : Group α, (1 : α) = e ∧ ∀ a b, a * b = t a b := by
  let invFun : α → α := fun a => (h_left_inv a).choose
  have hinv_l : ∀ a, t (invFun a) a = e := fun a => (h_left_inv a).choose_spec
  have hinv_r : ∀ a, t a (invFun a) = e := by
    intro a
    let b := invFun a
    let c := invFun b
    calc
      t a b = t e (t a b) := (h_one_mul _).symm
      _ = t (t c b) (t a b) := by rw [hinv_l b]
      _ = t c (t (t b a) b) := by simp only [h_assoc]
      _ = t c (t e b) := by rw [hinv_l a]
      _ = t c b := by rw [h_one_mul b]
      _ = e := hinv_l b
  have h_mul_one : ∀ a, t a e = a := by
    intro a
    calc
      t a e = t a (t (invFun a) a) := by rw [hinv_l a]
      _ = t (t a (invFun a)) a := (h_assoc _ _ _).symm
      _ = t e a := by rw [hinv_r a]
      _ = a := h_one_mul a
  let grp : Group α :=
    { mul := t
      mul_assoc := h_assoc
      one := e
      one_mul := h_one_mul
      mul_one := h_mul_one
      inv := invFun
      inv_mul_cancel := hinv_l }
  exact ⟨grp, rfl, fun _ _ => rfl⟩

private lemma forward_dir {m : ℕ} (n : Fin m → ℕ)
    (hG : ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nonempty (MonoidAlgebra ℂ G ≃ₐ[ℂ] Blocks n)) :
    ∃ (e : Entry n) (t : Entry n → Entry n → Entry n),
      (∀ a, ∃ b, t b a = e) ∧ Ideal.span (equations n e t) ≠ ⊤ := by
  classical
  rcases hG with ⟨G, _, _, ⟨ψ⟩⟩
  have : Fintype G := Fintype.ofFinite G
  have h_finrank : Module.finrank ℂ (MonoidAlgebra ℂ G) = Module.finrank ℂ (Blocks n) :=
    ψ.toLinearEquiv.finrank_eq
  have h_left : Module.finrank ℂ (MonoidAlgebra ℂ G) = Fintype.card G := by
    let b : Module.Basis G ℂ (MonoidAlgebra ℂ G) := MonoidAlgebra.basis G ℂ
    rw [Module.finrank_eq_card_basis b]
  have h_right : Module.finrank ℂ (Blocks n) = Fintype.card (Entry n) := by
    rw [(coordEquiv n).finrank_eq, Module.finrank_pi]
  have hcard : Fintype.card (Entry n) = Fintype.card G := h_right.symm.trans (h_finrank.symm.trans h_left)
  let σ : Entry n ≃ G := Fintype.equivOfCardEq hcard
  let e : Entry n := σ.symm 1
  let t : Entry n → Entry n → Entry n := fun a b => σ.symm (σ a * σ b)
  refine ⟨e, t, ?_, ?_⟩
  · intro a
    refine ⟨σ.symm ((σ a)⁻¹), ?_⟩
    simp [t, e]
  · let M : Matrix (Entry n) (Entry n) ℂ :=
      fun a c => coordEquiv n (ψ (MonoidAlgebra.single (σ a) 1)) c
    let h_basis : Module.Basis (Entry n) ℂ (Entry n → ℂ) :=
      ((MonoidAlgebra.basis G ℂ).reindex σ.symm).map
        (ψ.toLinearEquiv.trans (coordEquiv n))
    have h_rows_eq : (fun a => M a) = h_basis := by
      ext a c
      simp [M, h_basis]
    have h_li : LinearIndependent ℂ (fun a => M a) := by
      rw [h_rows_eq]
      exact h_basis.linearIndependent
    have hdet : M.det ≠ 0 := by
      intro hd
      obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
      apply hv_ne
      ext a
      have hsum : ∑ i : Entry n, v i • M i = 0 := by
        ext c
        have := congrFun hv_zero c
        simpa [Matrix.vecMul, dotProduct, smul_eq_mul] using this
      rw [Fintype.linearIndependent_iff] at h_li
      exact h_li v hsum a
    let val : Vars n → ℂ
      | none => (M.det)⁻¹
      | some (a, c) => M a c
    have h_eqs : ∀ p ∈ equations n e t, MvPolynomial.aeval val p = 0 := by
      intro p hp
      rcases hp with (hp1 | hp2) | hp3
      · rw [Set.mem_singleton_iff] at hp1
        subst hp1
        have hM : (genericRows n).map (MvPolynomial.aeval val) = M := by
          ext a c
          simp [genericRows, val]
        have hdet_eval : MvPolynomial.aeval val (genericRows n).det = M.det := by
          rw [Matrix.det_apply' (genericRows n), Matrix.det_apply' M]
          simp [genericRows, val]
        rw [map_sub, map_mul, map_one, MvPolynomial.aeval_X, hdet_eval]
        simp [val, inv_mul_cancel₀ hdet]
      · rcases hp2 with ⟨c, rfl⟩
        simp only [map_sub, genericRows, MvPolynomial.aeval_X, val]
        have h_one : ψ (MonoidAlgebra.single (σ e) 1) = 1 := by
          simp [e, ← MonoidAlgebra.one_def]
        change M e c - (MvPolynomial.aeval val) (if c.2.1 = c.2.2 then 1 else 0) = 0
        have hMe : M e c = coordEquiv n (ψ (MonoidAlgebra.single (σ e) 1)) c := rfl
        rw [hMe, h_one, coordEquiv_one]
        split_ifs <;> simp
      · rcases hp3 with ⟨⟨a, b, c⟩, rfl⟩
        simp only [map_sub, map_sum, map_mul, genericRows, MvPolynomial.aeval_X, val]
        have h_mul : ψ (MonoidAlgebra.single (σ (t a b)) 1) =
            ψ (MonoidAlgebra.single (σ a) 1) * ψ (MonoidAlgebra.single (σ b) 1) := by
          simp only [t, Equiv.apply_symm_apply]
          rw [← map_mul ψ]
          congr 1
          simp [MonoidAlgebra.single_mul_single]
        have h_entry := congrArg (fun B => coordEquiv n B c) h_mul
        rw [coordEquiv_mul] at h_entry
        change M (t a b) c -
            ∑ k : Fin (n c.1), M a ⟨c.1, c.2.1, k⟩ * M b ⟨c.1, k, c.2.2⟩ = 0
        change coordEquiv n (ψ (MonoidAlgebra.single (σ (t a b)) 1)) c -
            ∑ k : Fin (n c.1),
              coordEquiv n (ψ (MonoidAlgebra.single (σ a) 1)) ⟨c.1, c.2.1, k⟩ *
                coordEquiv n (ψ (MonoidAlgebra.single (σ b) 1)) ⟨c.1, k, c.2.2⟩ = 0
        rw [h_entry, sub_self]
    intro htop
    have h1 : (1 : MvPolynomial (Vars n) ℚ) ∈ Ideal.span (equations n e t) := by
      rw [htop]
      trivial
    have h_le : Ideal.span (equations n e t) ≤ RingHom.ker (MvPolynomial.aeval val).toRingHom :=
      Ideal.span_le.mpr fun p hp => by simp [h_eqs p hp]
    have h0 := h_le h1
    simp at h0

private lemma backward_dir {m : ℕ} (n : Fin m → ℕ)
    (h_rhs : ∃ (e : Entry n) (t : Entry n → Entry n → Entry n),
      (∀ a, ∃ b, t b a = e) ∧ Ideal.span (equations n e t) ≠ ⊤) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nonempty (MonoidAlgebra ℂ G ≃ₐ[ℂ] Blocks n) := by
  classical
  rcases h_rhs with ⟨e, t, h_inv, hne⟩
  obtain ⟨Imax, hImax_max, h_le_Imax⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨val, hImax_eq⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hImax_max
  have h_eqs : ∀ p ∈ equations n e t, MvPolynomial.aeval val p = 0 := by
    intro p hp
    have hp_mem : p ∈ Imax := h_le_Imax (Ideal.subset_span hp)
    rw [hImax_eq, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hp_mem
    exact hp_mem
  let M : Matrix (Entry n) (Entry n) ℂ := fun a c => val (some (a, c))
  have hdet : M.det ≠ 0 := by
    have h0 := h_eqs (MvPolynomial.X none * (genericRows n).det - 1)
      (Or.inl (Or.inl rfl))
    have hdet_eval : MvPolynomial.aeval val (genericRows n).det = M.det := by
      rw [Matrix.det_apply' (genericRows n), Matrix.det_apply' M]
      simp [genericRows, M]
    rw [map_sub, map_mul, map_one, MvPolynomial.aeval_X, hdet_eval] at h0
    intro hd
    rw [hd, mul_zero, zero_sub, neg_eq_zero] at h0
    exact one_ne_zero h0
  let φ : Entry n → Blocks n := fun a => (coordEquiv n).symm (M a)
  have hφ_one : φ e = 1 := by
    ext i r s
    let c : Entry n := ⟨i, r, s⟩
    have h0 := h_eqs (genericRows n e c - (if c.2.1 = c.2.2 then 1 else 0))
      (Or.inl (Or.inr ⟨c, rfl⟩))
    simp only [map_sub, genericRows, MvPolynomial.aeval_X] at h0
    have h_if : (MvPolynomial.aeval val) (if c.2.1 = c.2.2 then (1 : MvPolynomial (Vars n) ℚ) else 0) =
        if r = s then (1 : ℂ) else 0 := by
      split_ifs <;> simp
    rw [h_if, sub_eq_zero] at h0
    have h_lhs : φ e i r s = val (some (e, c)) := rfl
    rw [h_lhs, h0]
    simp [Matrix.one_apply]
  have hφ_mul : ∀ a b, φ (t a b) = φ a * φ b := by
    intro a b
    ext i r s
    let c : Entry n := ⟨i, r, s⟩
    have h0 := h_eqs (genericRows n (t a b) c -
        ∑ k : Fin (n c.1), genericRows n a ⟨c.1, c.2.1, k⟩ * genericRows n b ⟨c.1, k, c.2.2⟩)
      (Or.inr ⟨(a, b, c), rfl⟩)
    simp only [map_sub, map_sum, map_mul, genericRows, MvPolynomial.aeval_X, sub_eq_zero] at h0
    have h_lhs : φ (t a b) i r s = val (some (t a b, c)) := rfl
    have h_rhs : (φ a * φ b) i r s =
        ∑ k : Fin (n i), val (some (a, ⟨i, r, k⟩)) * val (some (b, ⟨i, k, s⟩)) := by
      change (φ a i * φ b i) r s = _
      rw [Matrix.mul_apply]
      rfl
    rw [h_lhs, h_rhs]
    exact h0
  have hMt_det : M.transpose.det ≠ 0 := by simpa [Matrix.det_transpose] using hdet
  have h_inj_mulVec : Function.Injective M.transpose.mulVec :=
    Matrix.mulVec_injective_of_det_ne_zero hMt_det
  have h_eq_mulVec : ∀ a, M a = M.transpose.mulVec (Pi.single a 1) := by
    intro a
    ext c
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have h1 : M a = M b := (coordEquiv n).symm.injective hab
    rw [h_eq_mulVec a, h_eq_mulVec b] at h1
    have h2 : (Pi.single a (1 : ℂ) : Entry n → ℂ) = Pi.single b 1 := h_inj_mulVec h1
    have h2a := congrFun h2 a
    simp only [Pi.single_apply, ite_true] at h2a
    by_contra hab_ne
    rw [if_neg hab_ne] at h2a
    exact one_ne_zero h2a
  have h_assoc : ∀ a b c, t (t a b) c = t a (t b c) := by
    intro a b c
    apply hφ_inj
    simp only [hφ_mul, mul_assoc]
  have h_one_mul : ∀ a, t e a = a := by
    intro a
    apply hφ_inj
    rw [hφ_mul, hφ_one, one_mul]
  obtain ⟨grp, h_one_eq, h_mul_eq⟩ := group_of_left_axioms e t h_assoc h_one_mul h_inv
  let : Group (Entry n) := grp
  let φHom : Entry n →* Blocks n :=
    { toFun := φ
      map_one' := by rw [h_one_eq]; exact hφ_one
      map_mul' := fun a b => by rw [h_mul_eq]; exact hφ_mul a b }
  let ψ : MonoidAlgebra ℂ (Entry n) →ₐ[ℂ] Blocks n := MonoidAlgebra.lift ℂ (Blocks n) (Entry n) φHom
  have h_lin_bij : Function.Bijective (Matrix.toLin' M.transpose) :=
    ⟨h_inj_mulVec, fun y => ⟨(M.transpose)⁻¹.mulVec y, by
      change M.transpose.mulVec ((M.transpose)⁻¹.mulVec y) = y
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hMt_det),
        Matrix.one_mulVec]⟩⟩
  have hψ_eq : ψ.toLinearMap =
      ((coordEquiv n).symm.toLinearMap.comp (Matrix.toLin' M.transpose)).comp
        ((MonoidAlgebra.coeffLinearEquiv ℂ).trans
          (Finsupp.linearEquivFunOnFinite ℂ ℂ (Entry n))).toLinearMap := by
    apply (MonoidAlgebra.basis (Entry n) ℂ).ext
    intro a
    rw [MonoidAlgebra.basis_apply]
    change ψ (MonoidAlgebra.single a 1) =
      (coordEquiv n).symm (M.transpose.mulVec
        (Finsupp.linearEquivFunOnFinite ℂ ℂ (Entry n)
          ((MonoidAlgebra.coeffLinearEquiv ℂ) (MonoidAlgebra.single a 1))))
    have hcoeff :
        (MonoidAlgebra.coeffLinearEquiv ℂ) (MonoidAlgebra.single a (1 : ℂ)) = Finsupp.single a 1 :=
      rfl
    rw [hcoeff, Finsupp.linearEquivFunOnFinite_single, ← h_eq_mulVec a]
    change MonoidAlgebra.lift ℂ (Blocks n) (Entry n) φHom (MonoidAlgebra.single a 1) = φ a
    simp [φHom, MonoidAlgebra.lift_single]
  have hψ_bij : Function.Bijective ψ := by
    change Function.Bijective ψ.toLinearMap
    rw [hψ_eq]
    exact ((coordEquiv n).symm.bijective.comp h_lin_bij).comp
      ((MonoidAlgebra.coeffLinearEquiv ℂ).trans
        (Finsupp.linearEquivFunOnFinite ℂ ℂ (Entry n))).bijective
  exact ⟨Entry n, grp, inferInstance, ⟨AlgEquiv.ofBijective ψ hψ_bij⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_377254.main := by
  intro m n
  exact ⟨forward_dir n, backward_dir n⟩
