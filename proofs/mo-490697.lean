import OMAStatements.S_mo_490697

open OMA.S_mo_490697

namespace OMA.X_mo_490697

private theorem positivePower {F : Type*} [Field F] (φ : F ≃+* F)
    (hφ : stronglyDifferenceClosed φ) (n : ℕ) :
    stronglyDifferenceClosed (φ ^ (n + 1)) := by
  intro ι _ A B
  let C := A.symm.trans B
  let rotate := finRotate (n + 1)
  let block (j : Fin (n + 1)) : (ι → F) ≃ₗ[F] (ι → F) :=
    if j = 0 then C else LinearEquiv.refl F _
  let R : (Fin (n + 1) × ι → F) ≃ₗ[F] (Fin (n + 1) × ι → F) :=
    { toFun := fun v p => block (rotate p.1) (fun i => v (rotate p.1, i)) p.2
      invFun := fun v p => (block p.1).symm (fun i => v (rotate.symm p.1, i)) p.2
      left_inv := by
        intro v
        funext p
        simp
      right_inv := by
        intro v
        funext p
        simp
      map_add' := by
        intro v w
        funext p
        change block (rotate p.1) ((fun i => v (rotate p.1, i)) +
          (fun i => w (rotate p.1, i))) p.2 = _
        rw [map_add]
        rfl
      map_smul' := by
        intro c v
        funext p
        change block (rotate p.1) (c • (fun i => v (rotate p.1, i))) p.2 = _
        rw [map_smul]
        rfl }
  let P : (Fin (n + 1) × ι → F) →ₗ[F] (ι → F) :=
    { toFun := fun v => A.symm (fun i => v (0, i))
      map_add' := by
        intro v w
        change A.symm ((fun i => v (0, i)) + (fun i => w (0, i))) = _
        exact map_add _ _ _
      map_smul' := by
        intro c v
        change A.symm (c • (fun i => v (0, i))) = _
        exact map_smul _ _ _ }
  have hP : Function.Surjective P := by
    intro v
    refine ⟨fun p => A v p.2, ?_⟩
    exact A.symm_apply_apply v
  have hspan := hφ (Fin (n + 1) × ι) (LinearEquiv.refl F _) R
  have himage : P '' {v | ∀ p, φ (v p) = R v p} ⊆
      {v | ∀ i, (φ ^ (n + 1)) (A v i) = B v i} := by
    rintro _ ⟨v, hv, rfl⟩ i
    change (φ ^ (n + 1)) (A (A.symm (fun i => v (0, i))) i) =
      B (A.symm (fun i => v (0, i))) i
    rw [A.apply_symm_apply]
    have hstep (j : Fin (n + 1)) :
        φ (v (j, i)) = block (rotate j) (fun i => v (rotate j, i)) i :=
      hv (j, i)
    have hiter (k : ℕ) (hk : k ≤ n) :
        (φ ^ k) (v (0, i)) = v (⟨k, by omega⟩, i) := by
      induction k with
      | zero => simp [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl]
      | succ k ih =>
        rw [pow_succ', RingAut.mul_apply, ih (by omega)]
        have hrot : rotate ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ :=
          finRotate_of_lt (by omega)
        have hnz : (⟨k + 1, by omega⟩ : Fin (n + 1)) ≠ 0 := by
          intro h
          have := congrArg Fin.val h
          simp at this
        simpa [hrot, block, hnz] using hstep ⟨k, by omega⟩
    rw [pow_succ', RingAut.mul_apply, hiter n le_rfl]
    have hrot : rotate ⟨n, by omega⟩ = 0 := finRotate_last
    simpa [hrot, block, C] using hstep ⟨n, by omega⟩
  have htop : Submodule.span F (P '' {v | ∀ p, φ (v p) = R v p}) = ⊤ := by
    rw [← Submodule.map_span]
    change Submodule.map P (Submodule.span F
      {v | ∀ p, φ ((LinearEquiv.refl F _) v p) = R v p}) = ⊤
    rw [hspan, Submodule.map_top, LinearMap.range_eq_top.mpr hP]
  exact top_unique (htop ▸ Submodule.span_mono himage)

end OMA.X_mo_490697

theorem OMA.solution : type_of% @OMA.S_mo_490697.main := by
  intro F _ φ hφ d hd
  cases d with
  | ofNat d =>
    cases d with
    | zero => exact False.elim (hd rfl)
    | succ n =>
      change stronglyDifferenceClosed (φ ^ ((n + 1 : ℕ) : ℤ))
      rw [zpow_natCast]
      exact OMA.X_mo_490697.positivePower φ hφ n
  | negSucc n =>
    intro ι _ A B
    have h := OMA.X_mo_490697.positivePower φ hφ n ι B A
    rw [← h]
    congr 1
    ext v
    change (∀ i, (φ ^ (Int.negSucc n)) (A v i) = B v i) ↔
      ∀ i, (φ ^ (n + 1)) (B v i) = A v i
    rw [zpow_negSucc]
    constructor
    · intro hv i
      have e := hv i
      change (φ ^ (n + 1) : F ≃+* F).symm (A v i) = B v i at e
      rw [← e, RingEquiv.apply_symm_apply]
    · intro hv i
      change (φ ^ (n + 1) : F ≃+* F).symm (A v i) = B v i
      rw [← hv i, RingEquiv.symm_apply_apply]
