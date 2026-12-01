import OMAStatements.S_mo_354728

namespace OMA.S_mo_354728

private def v0 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
private def v1 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
private def v2 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
private def h1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
private def w0 : Equiv.Perm (Fin 4) := Equiv.swap 1 2

private lemma fpf_involution_mem (σ : Equiv.Perm (Fin 4))
    (hsq : σ * σ = 1) (hfpf : ∀ i : Fin 4, σ i ≠ i) :
    σ = v0 ∨ σ = v1 ∨ σ = v2 := by
  have hinv : ∀ i : Fin 4, σ (σ i) = i := fun i => by
    have := congrArg (fun p : Equiv.Perm (Fin 4) => p i) hsq
    simpa [Equiv.Perm.mul_apply] using this
  have h01 : σ 0 ≠ 0 := hfpf 0
  match h0 : σ 0 with
  | 0 => exact absurd h0 h01
  | 1 =>
    left
    have h1' : σ 1 = 0 := by rw [← h0, hinv 0]
    have h20 : σ 2 ≠ 0 := fun h => by
      have := σ.injective (h.trans h1'.symm); exact absurd this (by decide)
    have h21 : σ 2 ≠ 1 := fun h => by
      have := σ.injective (h.trans h0.symm); exact absurd this (by decide)
    have h22 : σ 2 ≠ 2 := hfpf 2
    have h2 : σ 2 = 3 := match h2' : σ 2 with
      | 0 => absurd h2' h20
      | 1 => absurd h2' h21
      | 2 => absurd h2' h22
      | 3 => rfl
    have h3 : σ 3 = 2 := by rw [← h2, hinv 2]
    ext i; fin_cases i <;> simp [v0, h0, h1', h2, h3] <;> decide
  | 2 =>
    right; left
    have h2 : σ 2 = 0 := by rw [← h0, hinv 0]
    have h10 : σ 1 ≠ 0 := fun h => by
      have := σ.injective (h.trans h2.symm); exact absurd this (by decide)
    have h11 : σ 1 ≠ 1 := hfpf 1
    have h12 : σ 1 ≠ 2 := fun h => by
      have := σ.injective (h.trans h0.symm); exact absurd this (by decide)
    have h1' : σ 1 = 3 := match h1'' : σ 1 with
      | 0 => absurd h1'' h10
      | 1 => absurd h1'' h11
      | 2 => absurd h1'' h12
      | 3 => rfl
    have h3 : σ 3 = 1 := by rw [← h1', hinv 1]
    ext i; fin_cases i <;> simp [v1, h0, h1', h2, h3] <;> decide
  | 3 =>
    right; right
    have h3 : σ 3 = 0 := by rw [← h0, hinv 0]
    have h10 : σ 1 ≠ 0 := fun h => by
      have := σ.injective (h.trans h3.symm); exact absurd this (by decide)
    have h11 : σ 1 ≠ 1 := hfpf 1
    have h13 : σ 1 ≠ 3 := fun h => by
      have := σ.injective (h.trans h0.symm); exact absurd this (by decide)
    have h1' : σ 1 = 2 := match h1'' : σ 1 with
      | 0 => absurd h1'' h10
      | 1 => absurd h1'' h11
      | 2 => rfl
      | 3 => absurd h1'' h13
    have h2 : σ 2 = 1 := by rw [← h1', hinv 1]
    ext i; fin_cases i <;> simp [v2, h0, h1', h2, h3] <;> decide

private def K4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | σ = 1 ∨ σ = v0 ∨ σ = v1 ∨ σ = v2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide

private instance : K4.Normal where
  conj_mem := by
    intro n hn g
    rcases hn with rfl | rfl | rfl | rfl
    · simp [K4]
    · right
      refine fpf_involution_mem (g * v0 * g⁻¹) ?_ ?_
      · have hv0 : v0 * v0 = 1 := by decide
        calc
          (g * v0 * g⁻¹) * (g * v0 * g⁻¹) = g * (v0 * (g⁻¹ * g) * v0) * g⁻¹ := by group
          _ = g * (v0 * v0) * g⁻¹ := by simp
          _ = 1 := by rw [hv0]; simp
      · intro i heq
        have hfix : v0 (g⁻¹ i) = g⁻¹ i := by
          apply g.injective
          simpa [Equiv.Perm.mul_apply] using heq
        have hv0fpf : ∀ j : Fin 4, v0 j ≠ j := by decide
        exact hv0fpf (g⁻¹ i) hfix
    · right
      refine fpf_involution_mem (g * v1 * g⁻¹) ?_ ?_
      · have hv1 : v1 * v1 = 1 := by decide
        calc
          (g * v1 * g⁻¹) * (g * v1 * g⁻¹) = g * (v1 * (g⁻¹ * g) * v1) * g⁻¹ := by group
          _ = g * (v1 * v1) * g⁻¹ := by simp
          _ = 1 := by rw [hv1]; simp
      · intro i heq
        have hfix : v1 (g⁻¹ i) = g⁻¹ i := by
          apply g.injective
          simpa [Equiv.Perm.mul_apply] using heq
        have hv1fpf : ∀ j : Fin 4, v1 j ≠ j := by decide
        exact hv1fpf (g⁻¹ i) hfix
    · right
      refine fpf_involution_mem (g * v2 * g⁻¹) ?_ ?_
      · have hv2 : v2 * v2 = 1 := by decide
        calc
          (g * v2 * g⁻¹) * (g * v2 * g⁻¹) = g * (v2 * (g⁻¹ * g) * v2) * g⁻¹ := by group
          _ = g * (v2 * v2) * g⁻¹ := by simp
          _ = 1 := by rw [hv2]; simp
      · intro i heq
        have hfix : v2 (g⁻¹ i) = g⁻¹ i := by
          apply g.injective
          simpa [Equiv.Perm.mul_apply] using heq
        have hv2fpf : ∀ j : Fin 4, v2 j ≠ j := by decide
        exact hv2fpf (g⁻¹ i) hfix

private def dSign (σ : Equiv.Perm (Fin 4)) : ℤ :=
  if σ = 1 ∨ σ = v0 then 1 else -1

private lemma dSign_one : dSign 1 = 1 := by decide

private lemma dSign_mul {a b : Equiv.Perm (Fin 4)} (ha : a ∈ K4) (hb : b ∈ K4) :
    dSign (a * b) = dSign a * dSign b := by
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide

private def D4 : Representation ℂ K4 ℂ where
  toFun k := ((dSign k.1 : ℤ) : ℂ) • LinearMap.id
  map_one' := by
    apply LinearMap.ext
    intro x
    simp [dSign_one]
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    have hm := dSign_mul a.2 b.2
    change ((dSign (a.1 * b.1) : ℤ) : ℂ) * x =
      ((dSign a.1 : ℤ) : ℂ) * (((dSign b.1 : ℤ) : ℂ) * x)
    rw [hm]
    push_cast
    ring

private lemma D4_isIrreducible : D4.IsIrreducible := by
  have hnt : Nontrivial (Subrepresentation D4) := ⟨⟨⊥, ⊤, fun h => by
    have h1mem : (1 : ℂ) ∈ (⊤ : Subrepresentation D4).toSubmodule := trivial
    rw [← h] at h1mem
    exact one_ne_zero (h1mem : (1 : ℂ) = 0)⟩⟩
  refine @IsSimpleOrder.mk (Subrepresentation D4) _ _ hnt (fun W => ?_)
  by_cases h0 : ∀ x : ℂ, x ∈ W.toSubmodule → x = 0
  · left
    apply Subrepresentation.toSubmodule_injective
    refine le_antisymm (fun x hx => (Submodule.mem_bot ℂ).mpr (h0 x hx)) bot_le
  · right
    push Not at h0
    rcases h0 with ⟨x, hxW, hx0⟩
    apply Subrepresentation.toSubmodule_injective
    refine le_antisymm le_top (fun y _ => ?_)
    have hy : y = (y * x⁻¹) • x := by
      rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    rw [hy]
    exact W.toSubmodule.smul_mem _ hxW

private lemma twist_h1_eq : twist K4 D4 h1 = D4 := by
  ext k
  have hd : dSign (h1⁻¹ * k.1 * h1) = dSign k.1 := by
    rcases k.2 with hk | hk | hk | hk <;> simp only [hk] <;> decide
  change ((dSign (h1⁻¹ * k.1 * h1⁻¹⁻¹) : ℤ) : ℂ) * 1 = ((dSign k.1 : ℤ) : ℂ) * 1
  rw [inv_inv, hd]

private lemma twist_one_eq : twist K4 D4 (1 : Equiv.Perm (Fin 4)) = D4 := by
  ext k
  change ((dSign ((1 : Equiv.Perm (Fin 4))⁻¹ * k.1 * (1 : Equiv.Perm (Fin 4))⁻¹⁻¹) : ℤ) : ℂ) * 1 =
    ((dSign k.1 : ℤ) : ℂ) * 1
  simp

lemma solution_proof : ∃ (G : Type) (_ : Group G) (_ : Finite G) (K : Subgroup G) (_ : K.Normal)
    (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (D : Representation ℂ K V), D.IsIrreducible ∧
      ∃ w w' : G, (∃ h₁ ∈ isotropy K D, ∃ h₂ ∈ isotropy K D, w' = h₁ * w * h₂) ∧
        IsEmpty ((twist K D w').Equiv (twist K D w)) := by
  refine ⟨Equiv.Perm (Fin 4), inferInstance, inferInstance, K4, inferInstance,
    ℂ, inferInstance, inferInstance, inferInstance, D4, D4_isIrreducible,
    w0, h1 * w0 * 1, ?_, ?_⟩
  · refine ⟨h1, ⟨?_⟩, 1, ⟨?_⟩, rfl⟩
    · rw [twist_h1_eq]
      exact Representation.Equiv.refl D4
    · rw [twist_one_eq]
      exact Representation.Equiv.refl D4
  · refine ⟨fun e => ?_⟩
    let k : K4 := ⟨v1, Or.inr (Or.inr (Or.inl rfl))⟩
    have hcomm := congrArg (fun f : ℂ →ₗ[ℂ] ℂ => f 1) (e.isIntertwining' k)
    have hd1 : dSign ((h1 * w0 * 1)⁻¹ * v1 * (h1 * w0 * 1)) = -1 := by decide
    have hd2 : dSign (w0⁻¹ * v1 * w0) = 1 := by decide
    have hL : (twist K4 D4 (h1 * w0 * 1)) k 1 = (-1 : ℂ) := by
      change ((dSign ((h1 * w0 * 1)⁻¹ * v1 * (h1 * w0 * 1)⁻¹⁻¹) : ℤ) : ℂ) * 1 = (-1 : ℂ)
      rw [inv_inv, hd1]
      norm_num
    have hR : (twist K4 D4 w0) k (e.toLinearMap 1) = e.toLinearMap 1 := by
      change ((dSign (w0⁻¹ * v1 * w0⁻¹⁻¹) : ℤ) : ℂ) * e.toLinearMap 1 = e.toLinearMap 1
      rw [inv_inv, hd2]
      norm_num
    simp only [LinearMap.comp_apply] at hcomm
    rw [hL, hR] at hcomm
    have hneg : e.toLinearMap (-1 : ℂ) = - e.toLinearMap 1 := map_neg e.toLinearMap 1
    rw [hneg] at hcomm
    have h2 : (2 : ℂ) * e.toLinearMap 1 = 0 := by linear_combination -hcomm
    have he1 : e.toLinearMap 1 = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have he0 : e.toLinearMap (1 : ℂ) = e.toLinearMap 0 := by rw [he1, map_zero]
    exact one_ne_zero (e.toLinearEquiv.injective he0)

end OMA.S_mo_354728

theorem OMA.solution : type_of% @OMA.S_mo_354728.main :=
  OMA.S_mo_354728.solution_proof
