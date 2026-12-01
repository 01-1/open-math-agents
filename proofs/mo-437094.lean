import OMAStatements.S_mo_437094

namespace OMA.X_mo_437094

abbrev G : Type := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

section
variable (p : ℕ) [Fact p.Prime]

abbrev P : Type := MvPolynomial (G × Fin 2 × Fin 2) ℚ_[p]

noncomputable def Xm (g : G) : Matrix (Fin 2) (Fin 2) (P p) :=
  fun i j => MvPolynomial.X (g, i, j)

noncomputable def rels : Set (P p) :=
  {r | (∃ g h : G, ∃ i j : Fin 2, r = MvPolynomial.X (g * h, i, j) - (Xm p g * Xm p h) i j) ∨
       (∃ i j : Fin 2, r = MvPolynomial.X (1, i, j) - (1 : Matrix (Fin 2) (Fin 2) (P p)) i j)}

noncomputable abbrev I : Ideal (P p) := Ideal.span (rels p)

abbrev R : Type := P p ⧸ I p

noncomputable def M (g : G) : Matrix (Fin 2) (Fin 2) (R p) :=
  (Xm p g).map (Ideal.Quotient.mk (I p))

theorem M_mul (g h : G) : M p (g * h) = M p g * M p h := by
  ext i j
  unfold M
  rw [← Matrix.map_mul, Matrix.map_apply, Matrix.map_apply, Ideal.Quotient.eq]
  apply Ideal.subset_span
  exact Or.inl ⟨g, h, i, j, rfl⟩

theorem M_one : M p 1 = 1 := by
  ext i j
  unfold M
  rw [Matrix.map_apply]
  have : (1 : Matrix (Fin 2) (Fin 2) (R p)) i j =
      Ideal.Quotient.mk (I p) ((1 : Matrix (Fin 2) (Fin 2) (P p)) i j) := by
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [this, Ideal.Quotient.eq]
  apply Ideal.subset_span
  exact Or.inr ⟨i, j, rfl⟩

noncomputable def mhom : G →* Matrix (Fin 2) (Fin 2) (R p) where
  toFun := M p
  map_one' := M_one p
  map_mul' := M_mul p

noncomputable def rho : G →* Matrix.GeneralLinearGroup (Fin 2) (R p) :=
  MonoidHom.toHomUnits (mhom p)

end

end OMA.X_mo_437094

open OMA.X_mo_437094 in
theorem OMA.solution : type_of% @OMA.S_mo_437094.main := by
  intro p _
  refine ⟨R p, inferInstance, inferInstance, rho p, ?_⟩
  intro A _ _ σ
  let φ : P p →ₐ[ℚ_[p]] A :=
    MvPolynomial.aeval (fun x : G × Fin 2 × Fin 2 => (σ x.1 : Matrix (Fin 2) (Fin 2) A) x.2.1 x.2.2)
  have hφX : ∀ g i j, φ (MvPolynomial.X (g, i, j)) = (σ g : Matrix (Fin 2) (Fin 2) A) i j := by
    intro g i j
    simp [φ]
  have hI : ∀ a ∈ I p, φ a = 0 := by
    intro a ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro r (⟨g, h, i, j, rfl⟩ | ⟨i, j, rfl⟩)
      · rw [map_sub, hφX, Matrix.mul_apply, map_sum]
        simp only [Xm, map_mul, hφX]
        simp [Matrix.mul_apply]
      · rw [map_sub, hφX, map_one σ, Units.val_one, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
    · exact map_zero φ
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [smul_eq_mul, map_mul, hx, mul_zero]
  have e : ∀ g i j, Ideal.Quotient.liftₐ (I p) φ hI ((rho p g : Matrix (Fin 2) (Fin 2) (R p)) i j)
      = (σ g : Matrix (Fin 2) (Fin 2) A) i j := fun g i j => hφX g i j
  refine ⟨Ideal.Quotient.liftₐ (I p) φ hI, e, ?_⟩
  intro f hf
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  rintro ⟨g, i, j⟩
  change f ((rho p g : Matrix (Fin 2) (Fin 2) (R p)) i j) =
    Ideal.Quotient.liftₐ (I p) φ hI ((rho p g : Matrix (Fin 2) (Fin 2) (R p)) i j)
  rw [hf g i j, e g i j]
