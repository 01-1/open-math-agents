import OMAStatements.S_mo_463588

namespace OMA.S_mo_463588.Proof

private lemma not_compact_of_abs_det_eq_one {n : ℕ} (hn : 0 < n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (hΓ : ∀ γ ∈ Γ, |((γ : Matrix (Fin n) (Fin n) ℝ).det)| = 1) :
    ¬ CompactSpace (Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ Γ) := by
  intro hcomp
  let f : Matrix.GeneralLinearGroup (Fin n) ℝ → ℝ :=
    fun g => |((g : Matrix (Fin n) (Fin n) ℝ).det)|
  have hf_cont : Continuous f :=
    continuous_abs.comp Units.continuous_val.matrix_det
  have hf_mul : ∀ g h : Matrix.GeneralLinearGroup (Fin n) ℝ, f (g * h) = f g * f h := by
    intro g h
    simp [f, Matrix.det_mul, abs_mul]
  have hf_resp : ∀ a b : Matrix.GeneralLinearGroup (Fin n) ℝ,
      (QuotientGroup.leftRel Γ) a b → f a = f b := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    have hmul : b = a * (a⁻¹ * b) := by group
    have hfab : f (a⁻¹ * b) = 1 := hΓ _ hab
    rw [hmul, hf_mul, hfab, mul_one]
  let q : Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ Γ → ℝ := Quotient.lift f hf_resp
  have hq_cont : Continuous q := hf_cont.quotient_lift hf_resp
  obtain ⟨M, hM⟩ := (isCompact_range hq_cont).bddAbove
  let r : ℝ := max M 0 + 1
  have hr_pos : 0 < r := by positivity
  have hr_ne : r ≠ 0 := hr_pos.ne'
  let i₀ : Fin n := ⟨0, hn⟩
  let d : Fin n → ℝ := Function.update 1 i₀ r
  let dinv : Fin n → ℝ := Function.update 1 i₀ r⁻¹
  have hd_mul : ∀ i, d i * dinv i = 1 := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simp [d, dinv, hr_ne]
    · simp [d, dinv, hi]
  have hdinv_mul : ∀ i, dinv i * d i = 1 := fun i => by rw [mul_comm]; exact hd_mul i
  let D : Matrix.GeneralLinearGroup (Fin n) ℝ :=
    ⟨Matrix.diagonal d, Matrix.diagonal dinv,
      by ext i j; by_cases hij : i = j <;> simp [hd_mul, hij, Matrix.one_apply],
      by ext i j; by_cases hij : i = j <;> simp [hdinv_mul, hij, Matrix.one_apply]⟩
  have hdetD : ((D : Matrix (Fin n) (Fin n) ℝ).det) = r := by
    change (Matrix.diagonal d).det = r
    rw [Matrix.det_diagonal]
    rw [Finset.prod_eq_single i₀]
    · simp [d]
    · intro i _ hi
      simp [d, hi]
    · intro hi
      exact absurd (Finset.mem_univ i₀) hi
  have hfD : f D = r := by
    simp [f, hdetD, abs_of_pos hr_pos]
  have hle : r ≤ M := by
    rw [← hfD]
    exact hM ⟨QuotientGroup.mk D, rfl⟩
  linarith [le_max_left M 0]

private lemma abs_det_eq_one_of_mem_glZ {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) ℝ} (hg : g ∈ glZ n) :
    |((g : Matrix (Fin n) (Fin n) ℝ).det)| = 1 := by
  rcases hg with ⟨A, rfl⟩
  have hcoe : ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) A :
      Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (Int.castRingHom ℝ).mapMatrix (A : Matrix (Fin n) (Fin n) ℤ) := rfl
  rw [hcoe, ← RingHom.map_det]
  have hdet_unit : IsUnit ((A : Matrix (Fin n) (Fin n) ℤ).det) :=
    (Matrix.GeneralLinearGroup.det A).isUnit
  rcases Int.isUnit_iff.mp hdet_unit with h | h <;> simp [h]

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_463588.main) := by
  rintro ⟨n, hn3, hcase⟩
  have hn : 0 < n := by omega
  rcases hcase with ⟨Γ, ⟨_, hcomp⟩, hle, hidx⟩ | ⟨H, ⟨_, hcomp⟩, hle, _⟩
  · have hfin : Finite (Γ ⧸ (glZ n).subgroupOf Γ) :=
      @Subgroup.finite_quotient_of_finiteIndex _ _ ((glZ n).subgroupOf Γ) ⟨hidx⟩
    apply not_compact_of_abs_det_eq_one hn Γ _ hcomp
    intro γ hγ
    let seq : ℕ → Γ ⧸ (glZ n).subgroupOf Γ := fun k => QuotientGroup.mk (⟨γ, hγ⟩ ^ k)
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (by omega)
    have hpow : (⟨γ, hγ⟩ : Γ) ^ (j - i) ∈ (glZ n).subgroupOf Γ := by
      have h1 : (⟨γ, hγ⟩ ^ i : Γ)⁻¹ * (⟨γ, hγ⟩ ^ j : Γ) ∈ (glZ n).subgroupOf Γ :=
        (QuotientGroup.eq).mp heq
      have h2 : (⟨γ, hγ⟩ ^ i : Γ)⁻¹ * (⟨γ, hγ⟩ ^ j : Γ) = (⟨γ, hγ⟩ : Γ) ^ (j - i) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, add_comm, ← sub_eq_add_neg,
          ← Int.ofNat_sub hlt.le, zpow_natCast]
      rwa [h2] at h1
    have hpow_glZ : γ ^ (j - i) ∈ glZ n := by
      simpa [Subgroup.mem_subgroupOf] using hpow
    have hdet_pow : |((γ : Matrix (Fin n) (Fin n) ℝ).det)| ^ (j - i) = 1 := by
      have := abs_det_eq_one_of_mem_glZ hpow_glZ
      simpa [Units.val_pow_eq_pow_val, Matrix.det_pow, abs_pow] using this
    have hpos : 0 ≤ |((γ : Matrix (Fin n) (Fin n) ℝ).det)| := abs_nonneg _
    exact (pow_eq_one_iff_of_nonneg hpos (by omega)).mp hdet_pow
  · apply not_compact_of_abs_det_eq_one hn H _ hcomp
    intro h hh
    exact abs_det_eq_one_of_mem_glZ (hle hh)

end OMA.S_mo_463588.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_463588.main) :=
  OMA.S_mo_463588.Proof.disproof_aux
