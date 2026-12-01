import OMAStatements.S_mo_326237

open OMA.S_mo_326237
open Filter

namespace OMA.P_mo_326237

private lemma exists_div_of_mem_adjoin {K : Type*} [Field K] [Algebra ℂ K]
    (s : Set K) {y : K} (hy : y ∈ IntermediateField.adjoin ℂ s) :
    ∃ a b : K, a ∈ Algebra.adjoin ℂ s ∧ b ∈ Algebra.adjoin ℂ s ∧ b ≠ 0 ∧ y = a / b := by
  let A := Algebra.adjoin ℂ s
  let L : IntermediateField ℂ K :=
    { carrier := {z : K | ∃ a b : K, a ∈ A ∧ b ∈ A ∧ b ≠ 0 ∧ z = a / b}
      add_mem' := by
        rintro x₁ x₂ ⟨a₁, b₁, ha₁, hb₁, hb₁0, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, rfl⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂,
          A.add_mem (A.mul_mem ha₁ hb₂) (A.mul_mem ha₂ hb₁), A.mul_mem hb₁ hb₂,
          mul_ne_zero hb₁0 hb₂0, ?_⟩
        field_simp [hb₁0, hb₂0]
      zero_mem' := ⟨0, 1, A.zero_mem, A.one_mem, one_ne_zero, by simp⟩
      mul_mem' := by
        rintro x₁ x₂ ⟨a₁, b₁, ha₁, hb₁, hb₁0, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, rfl⟩
        exact ⟨a₁ * a₂, b₁ * b₂, A.mul_mem ha₁ ha₂, A.mul_mem hb₁ hb₂,
          mul_ne_zero hb₁0 hb₂0, by rw [div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, A.one_mem, A.one_mem, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro x ⟨a, b, ha, hb, hb0, rfl⟩
        by_cases ha0 : a = 0
        · subst ha0
          exact ⟨0, 1, A.zero_mem, A.one_mem, one_ne_zero, by simp⟩
        · exact ⟨b, a, hb, ha, ha0, by rw [inv_div]⟩
      algebraMap_mem' := fun c =>
        ⟨algebraMap ℂ K c, 1, A.algebraMap_mem c, A.one_mem, one_ne_zero, by simp⟩ }
  have hle : IntermediateField.adjoin ℂ s ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact ⟨x, 1, Algebra.subset_adjoin hx, A.one_mem, one_ne_zero, by simp⟩
  exact hle hy

private lemma mem_adjoin_eq_aeval {K : Type*} [Field K] [Algebra ℂ K]
    (s : Set K) {z : K} (hz : z ∈ Algebra.adjoin ℂ s) :
    ∃ P : MvPolynomial s ℂ, MvPolynomial.aeval (R := ℂ) ((↑) : s → K) P = z := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · intro x hx
    exact ⟨MvPolynomial.X ⟨x, hx⟩, MvPolynomial.aeval_X _ _⟩
  · intro r
    exact ⟨MvPolynomial.C r, MvPolynomial.aeval_C _ _⟩
  · rintro x y _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩
    exact ⟨P + Q, map_add _ P Q⟩
  · rintro x y _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩
    exact ⟨P * Q, map_mul _ P Q⟩

private lemma poly_eq_of_mul_sq {K : Type*} [Field K] [Algebra ℂ K]
    (s : Set K) (hind : AlgebraicIndependent ℂ ((↑) : s → K))
    {x₀ a b : K} (hx₀ : x₀ ∈ s) (hb0 : b ≠ 0) {P Q : MvPolynomial s ℂ}
    (hP : MvPolynomial.aeval (R := ℂ) ((↑) : s → K) P = a)
    (hQ : MvPolynomial.aeval (R := ℂ) ((↑) : s → K) Q = b)
    (hmul : x₀ * (b * b) = a * a) : False := by
  classical
  have hQ0 : Q ≠ 0 := by
    intro h0
    apply hb0
    rw [← hQ, h0]
    exact map_zero _
  let v₀ : s := ⟨x₀, hx₀⟩
  have hpoly_eq : MvPolynomial.X v₀ * (Q * Q) = P * P := by
    apply hind
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, hP, hQ]
    exact hmul
  let ψ : MvPolynomial s ℂ →+* Polynomial (MvPolynomial s ℂ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun v => if v = v₀ then Polynomial.X else Polynomial.C (MvPolynomial.X v))
  have hleft_inv : ∀ f : MvPolynomial s ℂ, Polynomial.eval (MvPolynomial.X v₀) (ψ f) = f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c => simp [ψ]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p v hp =>
      simp only [map_mul, Polynomial.eval_mul, hp]
      by_cases hv : v = v₀
      · subst hv; simp [ψ]
      · simp [ψ, hv]
  have hψQ : ψ Q ≠ 0 := by
    intro h0
    apply hQ0
    rw [← hleft_inv Q, h0, Polynomial.eval_zero]
  have hψeq : Polynomial.X * (ψ Q * ψ Q) = ψ P * ψ P := by
    have h1 := congrArg ψ hpoly_eq
    simp only [map_mul, ψ, MvPolynomial.eval₂Hom_X', ↓reduceIte] at h1
    exact h1
  have hψP : ψ P ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hψeq
    have hX : (Polynomial.X : Polynomial (MvPolynomial s ℂ)) ≠ 0 := Polynomial.X_ne_zero
    exact mul_ne_zero hX (mul_ne_zero hψQ hψQ) hψeq
  have hdeg := congrArg Polynomial.natDegree hψeq
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (mul_ne_zero hψQ hψQ),
    Polynomial.natDegree_X, Polynomial.natDegree_mul hψQ hψQ,
    Polynomial.natDegree_mul hψP hψP] at hdeg
  omega

private lemma not_purelyTranscendental_of_sqrt {K : Type*} [Field K] [Algebra ℂ K]
    (hnsurj : ¬ Function.Surjective (algebraMap ℂ K))
    (hsqrt : ∀ x : K, ∃ y : K, y * y = x) :
    ¬ ∃ s : Set K, AlgebraicIndependent ℂ ((↑) : s → K) ∧ IntermediateField.adjoin ℂ s = ⊤ := by
  rintro ⟨s, hind, hgen⟩
  have hs_ne : s.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    rw [IntermediateField.adjoin_empty] at hgen
    apply hnsurj
    intro y
    have hmem : y ∈ (⊥ : IntermediateField ℂ K) := by rw [hgen]; trivial
    exact IntermediateField.mem_bot.mp hmem
  obtain ⟨x₀, hx₀⟩ := hs_ne
  obtain ⟨y₀, hy₀⟩ := hsqrt x₀
  have hy₀_mem : y₀ ∈ IntermediateField.adjoin ℂ s := by rw [hgen]; trivial
  obtain ⟨a, b, ha, hb, hb0, hy_div⟩ := exists_div_of_mem_adjoin s hy₀_mem
  have hmul_eq : x₀ * (b * b) = a * a := by
    rw [← hy₀, hy_div]
    field_simp [hb0]
  obtain ⟨P, hP⟩ := mem_adjoin_eq_aeval s ha
  obtain ⟨Q, hQ⟩ := mem_adjoin_eq_aeval s hb
  exact poly_eq_of_mul_sq s hind hx₀ hb0 hP hQ hmul_eq

private lemma disproof_core :
    ¬ ∀ (F : Type) [Field F] (I : Type) (U : Ultrafilter I),
      IsPurelyTranscendental F ((U : Filter I).Germ F) (diag F U) := by
  intro hmain
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite
  have hU_le : (U : Filter ℕ) ≤ Filter.cofinite := Ultrafilter.of_le Filter.cofinite
  have hPT := hmain ℂ ℕ U
  have hnsurj : ¬ Function.Surjective (diag ℂ U) := by
    intro hsurj
    let ω : (U : Filter ℕ).Germ ℂ := (fun n : ℕ => (n : ℂ) : (U : Filter ℕ).Germ ℂ)
    obtain ⟨c, hc⟩ := hsurj ω
    have hev : ∀ᶠ n : ℕ in (U : Filter ℕ), c = (n : ℂ) := Filter.Germ.coe_eq.mp hc
    have hfin : {n : ℕ | c = (n : ℂ)}.Finite := by
      refine Set.Subsingleton.finite fun n₁ hn₁ n₂ hn₂ => ?_
      exact Nat.cast_injective (hn₁.symm.trans hn₂)
    have hcompl : {n : ℕ | c = (n : ℂ)}ᶜ ∈ (U : Filter ℕ) :=
      hU_le (Filter.mem_cofinite.mpr (by simpa using hfin))
    have hinter : ({n : ℕ | c = (n : ℂ)} ∩ {n : ℕ | c = (n : ℂ)}ᶜ) ∈ (U : Filter ℕ) :=
      Filter.inter_mem hev hcompl
    rw [Set.inter_compl_self] at hinter
    exact Filter.empty_notMem (U : Filter ℕ) hinter
  have hsqrt : ∀ x : (U : Filter ℕ).Germ ℂ, ∃ y : (U : Filter ℕ).Germ ℂ, y * y = x := by
    intro x
    refine Filter.Germ.inductionOn x fun f => ?_
    have hroot : ∀ n : ℕ, ∃ w : ℂ, w ^ 2 = f n :=
      fun n => IsAlgClosed.exists_pow_nat_eq (f n) (by norm_num : 0 < 2)
    let g : ℕ → ℂ := fun n => Classical.choose (hroot n)
    refine ⟨(g : (U : Filter ℕ).Germ ℂ), ?_⟩
    change ((fun n => g n * g n) : (U : Filter ℕ).Germ ℂ) = (f : (U : Filter ℕ).Germ ℂ)
    rw [Filter.Germ.coe_eq]
    exact Filter.Eventually.of_forall fun n => by
      simpa [sq, g] using Classical.choose_spec (hroot n)
  exact @not_purelyTranscendental_of_sqrt ((U : Filter ℕ).Germ ℂ) _ (diag ℂ U).toAlgebra
    hnsurj hsqrt hPT

end OMA.P_mo_326237

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326237.main) :=
  OMA.P_mo_326237.disproof_core
