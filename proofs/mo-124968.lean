import OMAStatements.S_mo_124968

namespace OMA.S_mo_124968.Proof

open scoped BigOperators

private lemma continuous_linearMap (n d : ℕ) (φ : Poly n d →ₗ[ℚ] ℚ) : Continuous φ := by
  classical
  have hfun : (φ : Poly n d → ℚ) =
      fun q => ∑ a : Exponent n d, q a * φ (Pi.single a (1 : ℚ)) := by
    ext q
    have hq : q = ∑ a : Exponent n d, q a • Pi.single a (1 : ℚ) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hq]
    simp [map_sum, map_smul, smul_eq_mul]
  rw [hfun]
  refine continuous_finsetSum Finset.univ fun a _ => ?_
  exact (continuous_apply a).mul continuous_const

private lemma monomial_mem_nonnegative (n d : ℕ) (a : Exponent n d) :
    Pi.single a (1 : ℚ) ∈ nonnegative n d := by
  intro x
  classical
  simp only [Pi.single_apply]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte, one_mul]
    exact Finset.prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _
  · intro b _ hb
    simp [hb]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private lemma zero_mem_nonnegative (n d : ℕ) : (0 : Poly n d) ∈ nonnegative n d := by
  intro x
  simp

private lemma add_mem_nonnegative {n d : ℕ} {p q : Poly n d}
    (hp : p ∈ nonnegative n d) (hq : q ∈ nonnegative n d) :
    p + q ∈ nonnegative n d := by
  intro x
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  exact add_nonneg (hp x) (hq x)

private lemma smul_mem_nonnegative {n d : ℕ} {c : ℚ} {p : Poly n d}
    (hc : 0 ≤ c) (hp : p ∈ nonnegative n d) :
    c • p ∈ nonnegative n d := by
  intro x
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_nonneg hc (hp x)

private lemma sum_mem_nonnegative {n d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Poly n d} (hf : ∀ i ∈ s, f i ∈ nonnegative n d) :
    (∑ i ∈ s, f i) ∈ nonnegative n d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_nonnegative n d
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_nonnegative (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma exists_nef_of_basis {n d : ℕ} (p : Poly n d) (basis : Exponent n d → Poly n d)
    (hbasis : ∀ a, basis a ∈ nonnegative n d)
    (φ : Exponent n d → (Poly n d →ₗ[ℚ] ℚ))
    (hdual : ∀ q : Poly n d, q = ∑ a : Exponent n d, φ a q • basis a)
    (hp : ∀ a, 0 ≤ φ a p)
    (hq₀ : ∃ q₀ : Poly n d, ∀ a, 0 < φ a q₀) :
    ∃ Φ : Set (Poly n d →ₗ[ℚ] ℚ), Φ.Finite ∧
      (interior (nef n d Φ)).Nonempty ∧ p ∈ nef n d Φ ∧ nef n d Φ ⊆ nonnegative n d := by
  classical
  refine ⟨Set.range φ, Set.finite_range φ, ?_, ?_, ?_⟩
  · obtain ⟨q₀, hq₀⟩ := hq₀
    let U : Set (Poly n d) := ⋂ a : Exponent n d, (φ a) ⁻¹' Set.Ioi 0
    have hUopen : IsOpen U :=
      isOpen_iInter_of_finite fun a => isOpen_Ioi.preimage (continuous_linearMap n d (φ a))
    have hUsub : U ⊆ nef n d (Set.range φ) := by
      intro q hq ψ hψ
      rcases hψ with ⟨a, rfl⟩
      have hmem : q ∈ (φ a) ⁻¹' Set.Ioi 0 := Set.mem_iInter.mp hq a
      exact le_of_lt hmem
    have hq₀U : q₀ ∈ U := Set.mem_iInter.mpr fun a => hq₀ a
    exact ⟨q₀, mem_interior.mpr ⟨U, hUsub, hUopen, hq₀U⟩⟩
  · intro ψ hψ
    rcases hψ with ⟨a, rfl⟩
    exact hp a
  · intro q hq
    rw [hdual q]
    exact sum_mem_nonnegative Finset.univ fun a _ =>
      smul_mem_nonnegative (hq (φ a) ⟨a, rfl⟩) (hbasis a)

lemma solve (n d : ℕ) (p : Poly n d) (hp : p ∈ nonnegative n d) :
    ∃ Φ : Set (Poly n d →ₗ[ℚ] ℚ), Φ.Finite ∧
      (interior (nef n d Φ)).Nonempty ∧ p ∈ nef n d Φ ∧ nef n d Φ ⊆ nonnegative n d := by
  classical
  by_cases hp0 : p = 0
  · subst hp0
    let φ : Exponent n d → (Poly n d →ₗ[ℚ] ℚ) := fun a =>
      { toFun := fun q => q a
        map_add' := fun q₁ q₂ => rfl
        map_smul' := fun c q => rfl }
    refine exists_nef_of_basis 0 (fun a => Pi.single a (1 : ℚ))
      (monomial_mem_nonnegative n d) φ ?_ (fun a => le_refl 0) ⟨fun _ => 1, fun _ => zero_lt_one⟩
    intro q
    ext b
    simp [φ, Finset.sum_apply, Pi.single_apply]
  · have hex : ∃ a₀ : Exponent n d, p a₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hp0 (funext h)
    obtain ⟨a₀, ha₀⟩ := hex
    let basis : Exponent n d → Poly n d := fun a => if a = a₀ then p else Pi.single a (1 : ℚ)
    have hbasis : ∀ a, basis a ∈ nonnegative n d := by
      intro a
      by_cases ha : a = a₀
      · simp [basis, ha, hp]
      · simp [basis, ha, monomial_mem_nonnegative n d a]
    let φ : Exponent n d → (Poly n d →ₗ[ℚ] ℚ) := fun a =>
      { toFun := fun q => if a = a₀ then q a₀ / p a₀ else q a - (q a₀ / p a₀) * p a
        map_add' := fun q₁ q₂ => by
          by_cases ha : a = a₀ <;> simp [ha] <;> ring
        map_smul' := fun c q => by
          by_cases ha : a = a₀ <;> simp [ha, smul_eq_mul] <;> ring }
    have hdual : ∀ q : Poly n d, q = ∑ a : Exponent n d, φ a q • basis a := by
      intro q
      ext b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hb : b = a₀
      · subst hb
        rw [Finset.sum_eq_single b]
        · simp [φ, basis, ha₀]
        · intro a _ ha
          simp [basis, ha]
        · intro hmem
          exact absurd (Finset.mem_univ b) hmem
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
        rw [Finset.sum_eq_single_of_mem b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)]
        · simp [φ, basis, hb]
        · intro a ha hb'
          have ha' : a ≠ a₀ := (Finset.mem_erase.mp ha).1
          simp [basis, ha', hb']
    have hφp : ∀ a, 0 ≤ φ a p := by
      intro a
      by_cases ha : a = a₀
      · simp [φ, ha, div_self ha₀]
      · simp [φ, ha, div_self ha₀]
    refine exists_nef_of_basis p basis hbasis φ hdual hφp ⟨∑ a : Exponent n d, basis a, ?_⟩
    intro a
    have hq₀ : ∀ b : Exponent n d, (∑ c : Exponent n d, basis c) b =
        p b + (if b = a₀ then 0 else 1) := by
      intro b
      simp only [Finset.sum_apply]
      by_cases hb : b = a₀
      · subst hb
        rw [Finset.sum_eq_single b]
        · simp [basis]
        · intro c _ hc
          simp [basis, hc]
        · intro hmem
          exact absurd (Finset.mem_univ b) hmem
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
        rw [Finset.sum_eq_single_of_mem b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)]
        · simp [basis, hb]
        · intro c hc hb'
          have hc' : c ≠ a₀ := (Finset.mem_erase.mp hc).1
          simp [basis, hc', hb']
    by_cases ha : a = a₀
    · simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ha, ↓reduceIte, hq₀ a₀, add_zero,
        div_self ha₀, zero_lt_one]
    · simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ha, ↓reduceIte, hq₀ a, hq₀ a₀,
        add_zero, div_self ha₀, one_mul, add_sub_cancel_left, zero_lt_one]

end OMA.S_mo_124968.Proof

theorem OMA.solution : type_of% @OMA.S_mo_124968.main := by
  intro n d p hp
  exact OMA.S_mo_124968.Proof.solve n d p hp
