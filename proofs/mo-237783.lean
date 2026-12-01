import OMAStatements.S_mo_237783

namespace Mo237783Proof

open scoped BigOperators TensorProduct
open Module

section TraceHelpers

private lemma trace_of_basis_diag_zero {R F ι : Type*} [CommRing R] [AddCommGroup F]
    [Module R F] [Fintype ι] [DecidableEq ι] (b : Basis ι R F) (T : F →ₗ[R] F)
    (hdiag : ∀ i : ι, b.repr (T (b i)) i = 0) :
    LinearMap.trace R F T = 0 := by
  rw [LinearMap.trace_eq_matrix_trace R b, Matrix.trace]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [LinearMap.toMatrix_apply, hdiag i]

private lemma trace_proj_conj_eq {R F₁ F₂ : Type*} [CommRing R]
    [AddCommGroup F₁] [Module R F₁] [Module.Free R F₁] [Module.Finite R F₁]
    [AddCommGroup F₂] [Module R F₂] [Module.Free R F₂] [Module.Finite R F₂]
    (p₁ : F₁ →ₗ[R] F₁) (p₂ : F₂ →ₗ[R] F₂)
    (s : F₁ →ₗ[R] F₂) (t : F₂ →ₗ[R] F₁)
    (T₁ : F₁ →ₗ[R] F₁) (T₂ : F₂ →ₗ[R] F₂)
    (hts : t ∘ₗ s = p₁) (hst : s ∘ₗ t = p₂) (hcomm : s ∘ₗ T₁ = T₂ ∘ₗ s) :
    LinearMap.trace R F₁ (T₁ ∘ₗ p₁) = LinearMap.trace R F₂ (T₂ ∘ₗ p₂) := by
  calc LinearMap.trace R F₁ (T₁ ∘ₗ p₁)
      = LinearMap.trace R F₁ (T₁ ∘ₗ (t ∘ₗ s)) := by rw [hts]
    _ = LinearMap.trace R F₁ ((T₁ ∘ₗ t) ∘ₗ s) := by rw [LinearMap.comp_assoc]
    _ = LinearMap.trace R F₂ (s ∘ₗ (T₁ ∘ₗ t)) := LinearMap.trace_comp_comm' s (T₁ ∘ₗ t)
    _ = LinearMap.trace R F₂ ((s ∘ₗ T₁) ∘ₗ t) := by rw [LinearMap.comp_assoc]
    _ = LinearMap.trace R F₂ ((T₂ ∘ₗ s) ∘ₗ t) := by rw [hcomm]
    _ = LinearMap.trace R F₂ (T₂ ∘ₗ (s ∘ₗ t)) := by rw [LinearMap.comp_assoc]
    _ = LinearMap.trace R F₂ (T₂ ∘ₗ p₂) := by rw [hst]

private lemma trace_proj_equiv {R F₁ F₂ : Type*} [CommRing R]
    [AddCommGroup F₁] [Module R F₁] [Module.Free R F₁] [Module.Finite R F₁]
    [AddCommGroup F₂] [Module R F₂] [Module.Free R F₂] [Module.Finite R F₂]
    (p₁ : F₁ →ₗ[R] F₁) (p₂ : F₂ →ₗ[R] F₂)
    (hp₁ : p₁ ∘ₗ p₁ = p₁) (hp₂ : p₂ ∘ₗ p₂ = p₂)
    (T₁ : F₁ →ₗ[R] F₁) (T₂ : F₂ →ₗ[R] F₂)
    (_hcomm₁ : T₁ ∘ₗ p₁ = p₁ ∘ₗ T₁) (_hcomm₂ : T₂ ∘ₗ p₂ = p₂ ∘ₗ T₂)
    (φ : LinearMap.range p₁ ≃ₗ[R] LinearMap.range p₂)
    (hconj : ∀ x : F₁, (φ ⟨p₁ (T₁ x), T₁ x, rfl⟩).1 = T₂ (φ ⟨p₁ x, x, rfl⟩).1) :
    LinearMap.trace R F₁ (T₁ ∘ₗ p₁) = LinearMap.trace R F₂ (T₂ ∘ₗ p₂) := by
  let incl₁ : LinearMap.range p₁ →ₗ[R] F₁ := Submodule.subtype _
  let incl₂ : LinearMap.range p₂ →ₗ[R] F₂ := Submodule.subtype _
  let proj₁ : F₁ →ₗ[R] LinearMap.range p₁ :=
    LinearMap.codRestrict _ p₁ (fun x => LinearMap.mem_range.mpr ⟨x, rfl⟩)
  let proj₂ : F₂ →ₗ[R] LinearMap.range p₂ :=
    LinearMap.codRestrict _ p₂ (fun y => LinearMap.mem_range.mpr ⟨y, rfl⟩)
  let s : F₁ →ₗ[R] F₂ := incl₂ ∘ₗ φ.toLinearMap ∘ₗ proj₁
  let t : F₂ →ₗ[R] F₁ := incl₁ ∘ₗ φ.symm.toLinearMap ∘ₗ proj₂
  have hp₁_fix : ∀ x ∈ LinearMap.range p₁, p₁ x = x := by
    rintro _ ⟨w, rfl⟩
    exact LinearMap.congr_fun hp₁ w
  have hp₂_fix : ∀ y ∈ LinearMap.range p₂, p₂ y = y := by
    rintro _ ⟨w, rfl⟩
    exact LinearMap.congr_fun hp₂ w
  have hts : t ∘ₗ s = p₁ := by
    ext x
    change (φ.symm ⟨p₂ (φ ⟨p₁ x, LinearMap.mem_range.mpr ⟨x, rfl⟩⟩).1,
      LinearMap.mem_range.mpr ⟨_, rfl⟩⟩).1 = p₁ x
    have hmem : (φ ⟨p₁ x, LinearMap.mem_range.mpr ⟨x, rfl⟩⟩).1 ∈ LinearMap.range p₂ :=
      (φ ⟨p₁ x, LinearMap.mem_range.mpr ⟨x, rfl⟩⟩).2
    have hsub : (⟨p₂ (φ ⟨p₁ x, LinearMap.mem_range.mpr ⟨x, rfl⟩⟩).1,
        LinearMap.mem_range.mpr ⟨_, rfl⟩⟩ : LinearMap.range p₂) =
        φ ⟨p₁ x, LinearMap.mem_range.mpr ⟨x, rfl⟩⟩ :=
      Subtype.ext (hp₂_fix _ hmem)
    rw [hsub, LinearEquiv.symm_apply_apply]
  have hst : s ∘ₗ t = p₂ := by
    ext y
    change (φ ⟨p₁ (φ.symm ⟨p₂ y, LinearMap.mem_range.mpr ⟨y, rfl⟩⟩).1,
      LinearMap.mem_range.mpr ⟨_, rfl⟩⟩).1 = p₂ y
    have hmem : (φ.symm ⟨p₂ y, LinearMap.mem_range.mpr ⟨y, rfl⟩⟩).1 ∈ LinearMap.range p₁ :=
      (φ.symm ⟨p₂ y, LinearMap.mem_range.mpr ⟨y, rfl⟩⟩).2
    have hsub : (⟨p₁ (φ.symm ⟨p₂ y, LinearMap.mem_range.mpr ⟨y, rfl⟩⟩).1,
        LinearMap.mem_range.mpr ⟨_, rfl⟩⟩ : LinearMap.range p₁) =
        φ.symm ⟨p₂ y, LinearMap.mem_range.mpr ⟨y, rfl⟩⟩ :=
      Subtype.ext (hp₁_fix _ hmem)
    rw [hsub, LinearEquiv.apply_symm_apply]
  have hcomm : s ∘ₗ T₁ = T₂ ∘ₗ s := by
    ext x
    simp only [LinearMap.comp_apply, s, incl₂, proj₁, Submodule.coe_subtype,
      LinearEquiv.coe_coe]
    exact hconj x
  exact trace_proj_conj_eq p₁ p₂ s t T₁ T₂ hts hst hcomm

end TraceHelpers

section IdempotentAndNakayama

private def liftStep {A : Type*} [CommRing A] (y : A) : A :=
  3 * y ^ 2 - 2 * y ^ 3

private lemma liftStep_sq_sub {A : Type*} [CommRing A] (y : A) :
    liftStep y ^ 2 - liftStep y = (y ^ 2 - y) ^ 2 * (4 * y ^ 2 - 4 * y - 3) := by
  unfold liftStep; ring

private lemma liftStep_sub {A : Type*} [CommRing A] (y : A) :
    liftStep y - y = (y ^ 2 - y) * (1 - 2 * y) := by
  unfold liftStep; ring

private lemma lift_idempotent {A : Type*} [CommRing A] (p N : ℕ) (hN : (p : A) ^ N = 0)
    (x : A) (hx : x ^ 2 - x ∈ Ideal.span {(p : A)}) :
    ∃ e : A, e * e = e ∧ e - x ∈ Ideal.span {(p : A)} := by
  have hiter : ∀ k : ℕ,
      ((liftStep^[k] x) ^ 2 - liftStep^[k] x ∈ Ideal.span {(p : A) ^ (2 ^ k)}) ∧
      (liftStep^[k] x - x ∈ Ideal.span {(p : A)}) := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rcases ih with ⟨h1, h2⟩
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · rw [Ideal.mem_span_singleton] at h1 ⊢
        rcases h1 with ⟨r, hr⟩
        refine ⟨r ^ 2 * (4 * (liftStep^[k] x) ^ 2 - 4 * (liftStep^[k] x) - 3), ?_⟩
        rw [liftStep_sq_sub, hr]
        have hpow : ((p : A) ^ (2 ^ k)) ^ 2 = (p : A) ^ (2 ^ (k + 1)) := by
          rw [← pow_mul, pow_succ]
        rw [mul_pow, ← mul_assoc, hpow, mul_assoc]
      · have hstep : liftStep (liftStep^[k] x) - liftStep^[k] x ∈ Ideal.span {(p : A)} := by
          rw [liftStep_sub]
          have hp_pow : (p : A) ^ (2 ^ k) ∈ Ideal.span {(p : A)} := by
            rw [Ideal.mem_span_singleton]
            exact dvd_pow_self _ (by positivity)
          have h1' : (liftStep^[k] x) ^ 2 - liftStep^[k] x ∈ Ideal.span {(p : A)} :=
            (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_pow)) h1
          exact Ideal.mul_mem_right _ _ h1'
        have heq : liftStep (liftStep^[k] x) - x =
            (liftStep (liftStep^[k] x) - liftStep^[k] x) + (liftStep^[k] x - x) := by ring
        rw [heq]
        exact Ideal.add_mem _ hstep h2
  rcases hiter N with ⟨h1, h2⟩
  refine ⟨liftStep^[N] x, ?_, h2⟩
  have hle : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
  have hpow0 : (p : A) ^ (2 ^ N) = 0 := by
    rw [← Nat.sub_add_cancel hle, pow_add, hN, mul_zero]
  rw [hpow0, Ideal.span_singleton_zero, Ideal.mem_bot] at h1
  rw [← sq]
  exact sub_eq_zero.mp h1

private lemma ideal_pow_eq_bot_of_gens_nilpotent {S : Type*} [CommRing S]
    (s : Finset S) (K : ℕ) (hK : ∀ a ∈ s, a ^ K = 0) :
    (Ideal.span (s : Set S)) ^ (s.card * K + 1) = ⊥ := by
  classical
  have hmem : ∀ (n : ℕ) (x : S), x ∈ (Ideal.span (s : Set S)) ^ n →
      x ∈ Submodule.span S {y : S | ∃ f : s → ℕ, (∑ a : s, f a) = n ∧ y = ∏ a : s, a.1 ^ f a} := by
    intro n
    induction n with
    | zero =>
      intro x _
      rw [show x = x • (1 : S) from by simp]
      exact Submodule.smul_mem _ x (Submodule.subset_span ⟨fun _ => 0, by simp, by simp⟩)
    | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        have ha' := ih a ha
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
        · intro b₀ hb₀s
          have hb₀' : b₀ ∈ s := Finset.mem_coe.mp hb₀s
          refine Submodule.span_induction ?_ ?_ ?_ ?_ ha'
          · rintro y ⟨f, hf, rfl⟩
            refine Submodule.subset_span
              ⟨Function.update f ⟨b₀, hb₀'⟩ (f ⟨b₀, hb₀'⟩ + 1), ?_, ?_⟩
            · rw [Finset.sum_update_of_mem (Finset.mem_univ _), ← Finset.erase_eq, add_right_comm,
                Finset.add_sum_erase _ f (Finset.mem_univ ⟨b₀, hb₀'⟩), hf]
            · simp only [mul_comm _ b₀]
              rw [← Finset.mul_prod_erase Finset.univ (fun a : s => a.1 ^ _) (Finset.mem_univ ⟨b₀, hb₀'⟩)]
              rw [← Finset.mul_prod_erase Finset.univ (fun a : s => a.1 ^ _) (Finset.mem_univ ⟨b₀, hb₀'⟩)]
              simp only [Function.update_self, pow_succ']
              rw [mul_assoc]
              refine congrArg (fun p => b₀ * (b₀ ^ f ⟨b₀, hb₀'⟩ * p))
                (Finset.prod_congr rfl fun a ha_er => ?_)
              have hne : a ≠ ⟨b₀, hb₀'⟩ := Finset.ne_of_mem_erase ha_er
              simp [Function.update_of_ne hne]
          · rw [zero_mul]; exact Submodule.zero_mem _
          · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
          · intro r u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
        · intro r u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu
      · intro u v hu hv; exact Submodule.add_mem _ hu hv
  rw [eq_bot_iff]
  intro x hx
  have hx' := hmem _ x hx
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ hu hv => Submodule.add_mem _ hu hv)
    (fun r _ _ hu => Submodule.smul_mem _ r hu) hx'
  rintro y ⟨f, hf, rfl⟩
  have hex : ∃ a : s, K ≤ f a := by
    by_contra hnone
    push Not at hnone
    have hsum_le : ∑ a : s, f a ≤ ∑ _a : s, (K - 1) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have := hnone a
      omega
    rcases K with _ | K'
    · by_cases hs : s.Nonempty
      · rcases hs with ⟨a, ha⟩
        have h1 : (1 : S) = 0 := by simpa using hK a ha
        have h0 : ∀ z : S, z = 0 := fun z => by rw [← mul_one z, h1, mul_zero]
        exact absurd (h0 (∏ a : s, a.1 ^ f a)) (fun _ => by have := hnone ⟨a, ha⟩; omega)
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        simp at hf
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
        Nat.add_sub_cancel] at hsum_le
      rw [mul_add, mul_one] at hf
      omega
  rcases hex with ⟨a, ha⟩
  have hpow0 : a.1 ^ f a = 0 := by
    rw [← Nat.add_sub_of_le ha, pow_add, hK a.1 a.2, zero_mul]
  rw [Submodule.mem_bot, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), hpow0, zero_mul]

private lemma nilpotent_proj_free {S B : Type*} [CommRing S] [Field B]
    (π : S →+* B) (hsurj : Function.Surjective π)
    (L : ℕ) (hnil : (RingHom.ker π) ^ L = ⊥)
    {m : ℕ} (e : (Fin m → S) →ₗ[S] (Fin m → S)) (he : e ∘ₗ e = e) :
    ∃ r : ℕ, Nonempty (LinearMap.range e ≃ₗ[S] (Fin r → S)) := by
  classical
  let J : Ideal S := RingHom.ker π
  let M := LinearMap.range e
  let JM : Submodule S M := J • ⊤
  let M₀ := M ⧸ JM
  let : Module B M₀ :=
    { smul := fun b x => Quotient.liftOn' x
        (fun m₀ => Submodule.Quotient.mk ((Function.surjInv hsurj b) • m₀))
        (fun m₁ m₂ hm => by
          rw [Submodule.Quotient.eq]
          have heq : Function.surjInv hsurj b • m₁ - Function.surjInv hsurj b • m₂ =
              Function.surjInv hsurj b • (m₁ - m₂) := by
            apply Subtype.ext; funext i; simp; ring
          rw [heq]
          exact Submodule.smul_mem _ _ ((Submodule.Quotient.eq JM).mp (Quotient.sound hm)))
      one_smul := fun x => Quotient.inductionOn' x fun m₀ => by
        change Submodule.Quotient.mk (Function.surjInv hsurj 1 • m₀) = Submodule.Quotient.mk m₀
        rw [Submodule.Quotient.eq]
        have h1 : Function.surjInv hsurj 1 - 1 ∈ J := by
          simp [J, RingHom.mem_ker, Function.surjInv_eq hsurj]
        have hmem : Function.surjInv hsurj 1 • m₀ - m₀ = (Function.surjInv hsurj 1 - 1) • m₀ := by
          apply Subtype.ext; funext i; simp; ring
        rw [hmem]
        exact Submodule.smul_mem_smul h1 Submodule.mem_top
      mul_smul := fun b₁ b₂ x => Quotient.inductionOn' x fun m₀ => by
        change Submodule.Quotient.mk (Function.surjInv hsurj (b₁ * b₂) • m₀) =
          Submodule.Quotient.mk (Function.surjInv hsurj b₁ • (Function.surjInv hsurj b₂ • m₀))
        rw [Submodule.Quotient.eq, ← mul_smul]
        have hsub : Function.surjInv hsurj (b₁ * b₂) -
            Function.surjInv hsurj b₁ * Function.surjInv hsurj b₂ ∈ J := by
          simp [J, RingHom.mem_ker, Function.surjInv_eq hsurj]
        have hmem : Function.surjInv hsurj (b₁ * b₂) • m₀ -
            (Function.surjInv hsurj b₁ * Function.surjInv hsurj b₂) • m₀ =
            (Function.surjInv hsurj (b₁ * b₂) -
              Function.surjInv hsurj b₁ * Function.surjInv hsurj b₂) • m₀ := by
          apply Subtype.ext; funext i; simp; ring
        rw [hmem]
        exact Submodule.smul_mem_smul hsub Submodule.mem_top
      smul_zero := fun b => by
        change Submodule.Quotient.mk (Function.surjInv hsurj b • (0 : M)) = 0
        simp
      smul_add := fun b x y => Quotient.inductionOn₂' x y fun m₁ m₂ => by
        change Submodule.Quotient.mk (Function.surjInv hsurj b • (m₁ + m₂)) =
          Submodule.Quotient.mk (Function.surjInv hsurj b • m₁) +
          Submodule.Quotient.mk (Function.surjInv hsurj b • m₂)
        simp [smul_add, Submodule.Quotient.mk_add]
      add_smul := fun b₁ b₂ x => Quotient.inductionOn' x fun m₀ => by
        change Submodule.Quotient.mk (Function.surjInv hsurj (b₁ + b₂) • m₀) =
          Submodule.Quotient.mk (Function.surjInv hsurj b₁ • m₀) +
          Submodule.Quotient.mk (Function.surjInv hsurj b₂ • m₀)
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, ← add_smul]
        have hsub : Function.surjInv hsurj (b₁ + b₂) -
            (Function.surjInv hsurj b₁ + Function.surjInv hsurj b₂) ∈ J := by
          simp [J, RingHom.mem_ker, Function.surjInv_eq hsurj]
        have hmem : Function.surjInv hsurj (b₁ + b₂) • m₀ -
            (Function.surjInv hsurj b₁ + Function.surjInv hsurj b₂) • m₀ =
            (Function.surjInv hsurj (b₁ + b₂) -
              (Function.surjInv hsurj b₁ + Function.surjInv hsurj b₂)) • m₀ := by
          apply Subtype.ext; funext i; simp; ring
        rw [hmem]
        exact Submodule.smul_mem_smul hsub Submodule.mem_top
      zero_smul := fun x => Quotient.inductionOn' x fun m₀ => by
        change Submodule.Quotient.mk (Function.surjInv hsurj 0 • m₀) =
          Submodule.Quotient.mk (0 : M)
        rw [Submodule.Quotient.eq, sub_zero]
        have h0 : Function.surjInv hsurj 0 ∈ J := by
          simp [J, RingHom.mem_ker, Function.surjInv_eq hsurj]
        exact Submodule.smul_mem_smul h0 Submodule.mem_top }
  have hsmul_mk : ∀ (s : S) (x : M),
      π s • Submodule.Quotient.mk (p := JM) x = Submodule.Quotient.mk (p := JM) (s • x) := by
    intro s x
    change Submodule.Quotient.mk (Function.surjInv hsurj (π s) • x) = Submodule.Quotient.mk (s • x)
    rw [Submodule.Quotient.eq]
    have hmem : Function.surjInv hsurj (π s) • x - s • x =
        (Function.surjInv hsurj (π s) - s) • x := by
      apply Subtype.ext; funext i; simp; ring
    rw [hmem]
    have hs : Function.surjInv hsurj (π s) - s ∈ J := by
      simp [J, RingHom.mem_ker, Function.surjInv_eq hsurj]
    exact Submodule.smul_mem_smul hs Submodule.mem_top
  -- Show M₀ is finite-dimensional over B since M is generated by m elements
  have hfg_M : (⊤ : Submodule S M).FG := by
    refine ⟨Finset.univ.image (fun i : Fin m => ⟨e (Pi.single i 1), _, rfl⟩), ?_⟩
    rw [eq_top_iff]
    rintro ⟨y, v, rfl⟩ _
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : S) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hev : (⟨e v, v, rfl⟩ : M) =
        ∑ i : Fin m, v i • (⟨e (Pi.single i 1), _, rfl⟩ : M) := by
      apply Subtype.ext
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, SetLike.val_smul]
    rw [hev]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have : Module.Finite B M₀ := by
    rcases hfg_M with ⟨s₀, hs₀⟩
    rw [Module.finite_def]
    refine ⟨s₀.image (Submodule.Quotient.mk (p := JM)), ?_⟩
    rw [eq_top_iff]
    intro x _
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      have hx : x ∈ Submodule.span S (s₀ : Set M) := by rw [hs₀]; trivial
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv => by rw [Submodule.Quotient.mk_add]; exact Submodule.add_mem _ hu hv)
        (fun r u _ hu => by
          change Submodule.Quotient.mk (r • u) ∈ _
          rw [← hsmul_mk]
          exact Submodule.smul_mem _ _ hu) hx
      intro y hy
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
  let r := Module.finrank B M₀
  let b : Basis (Fin r) B M₀ := (Module.finBasis B M₀).reindex (Fintype.equivFinOfCardEq (by simp [r]))
  choose lift_b hlift_b using fun i : Fin r => Submodule.Quotient.mk_surjective (p := JM) (b i)
  let φ : (Fin r → S) →ₗ[S] M := LinearMap.lsum S (fun _ => S) S (fun i => LinearMap.id.smulRight (lift_b i))
  have hφ_apply : ∀ v : Fin r → S, φ v = ∑ i : Fin r, v i • lift_b i := by
    intro v; simp [φ]
  have hφ_surj : Function.Surjective φ := by
    have hstep : ∀ t : ℕ, (⊤ : Submodule S M) ≤ LinearMap.range φ ⊔ (J ^ t • (⊤ : Submodule S M)) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have h1 : (⊤ : Submodule S M) ≤ LinearMap.range φ ⊔ JM := by
          intro x _
          have hx0 : Submodule.Quotient.mk (p := JM) x = ∑ i : Fin r, b.repr (Submodule.Quotient.mk x) i • b i :=
            (b.sum_repr _).symm
          let v : Fin r → S := fun i => Function.surjInv hsurj (b.repr (Submodule.Quotient.mk x) i)
          have hφv : Submodule.Quotient.mk (p := JM) (φ v) = Submodule.Quotient.mk x := by
            rw [hφ_apply]
            change JM.mkQ (∑ i : Fin r, v i • lift_b i) = _
            rw [map_sum]
            simp only [Submodule.mkQ_apply]
            rw [hx0]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hsmul_mk, Function.surjInv_eq hsurj, hlift_b i]
          have hdiff : x - φ v ∈ JM := by
            rw [← Submodule.Quotient.eq]
            exact hφv.symm
          rw [show x = φ v + (x - φ v) by abel]
          exact Submodule.add_mem_sup (LinearMap.mem_range.mpr ⟨v, rfl⟩) hdiff
        have h2 : J ^ t • (⊤ : Submodule S M) ≤ J ^ t • (LinearMap.range φ ⊔ JM) :=
          Submodule.smul_mono le_rfl h1
        have h3 : J ^ t • (LinearMap.range φ ⊔ JM) ≤ LinearMap.range φ ⊔ (J ^ (t + 1) • (⊤ : Submodule S M)) := by
          rw [Submodule.smul_sup]
          refine sup_le ?_ ?_
          · exact le_sup_of_le_left (Submodule.smul_le_right)
          · dsimp only [JM]
            rw [← mul_smul, ← pow_succ]
            exact le_sup_of_le_right le_rfl
        exact le_trans ih (sup_le le_sup_left (le_trans h2 h3))
    intro x
    have hx : x ∈ LinearMap.range φ ⊔ (J ^ L • (⊤ : Submodule S M)) :=
      hstep L Submodule.mem_top
    rw [hnil, Submodule.bot_smul, sup_bot_eq] at hx
    exact LinearMap.mem_range.mp hx
  -- Since M is a direct summand of Fin m → S, M is projective so φ splits
  have hproj : Module.Projective S M := by
    have hinj : Function.Injective (Submodule.subtype M) := Subtype.val_injective
    let ret : (Fin m → S) →ₗ[S] M := LinearMap.codRestrict M e (fun x => ⟨x, rfl⟩)
    have hret : ret.comp (Submodule.subtype M) = LinearMap.id := by
      apply LinearMap.ext
      rintro ⟨y, w, rfl⟩
      apply Subtype.ext
      exact LinearMap.congr_fun he w
    exact Module.Projective.of_split (Submodule.subtype M) ret hret
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property φ LinearMap.id hφ_surj
  -- Show ker φ = ⊥ by reducing φ and ψ mod J
  have hφψ : ∀ x : M, φ (ψ x) = x := LinearMap.congr_fun hψ
  have hker_sub : ∀ v ∈ LinearMap.ker φ, ∀ i : Fin r, v i ∈ J := by
    intro v hv i
    let q : (Fin r → S) →ₗ[S] M₀ := Submodule.mkQ JM ∘ₗ φ
    have hq_ker : ∀ w : Fin r → S, q w = ∑ j : Fin r, π (w j) • b j := by
      intro w
      simp only [q, LinearMap.comp_apply, hφ_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change Submodule.Quotient.mk (w j • lift_b j) = π (w j) • b j
      rw [← hsmul_mk, hlift_b j]
    have hq0 : q v = 0 := by
      simp [q, LinearMap.mem_ker.mp hv]
    rw [hq_ker] at hq0
    have h0 : b.repr (∑ j : Fin r, π (v j) • b j) i = 0 := by
      rw [hq0, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single i] at h0
    · simpa [J, RingHom.mem_ker] using h0
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hker_le_J : LinearMap.ker φ ≤ J • (⊤ : Submodule S (Fin r → S)) := by
    intro v hv
    have hv_sum : v = ∑ i : Fin r, v i • Pi.single i (1 : S) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem_smul (hker_sub v hv i) Submodule.mem_top
  have hker_eq_bot : LinearMap.ker φ = ⊥ := by
    let P : (Fin r → S) →ₗ[S] (Fin r → S) := LinearMap.id - ψ ∘ₗ φ
    have hiter_ker : ∀ t : ℕ, LinearMap.ker φ ≤ J ^ t • (⊤ : Submodule S (Fin r → S)) := by
      intro t
      induction t with
      | zero => rw [pow_zero, one_smul]; exact le_top
      | succ t ih =>
        intro v hv
        have hproj_ker : P v = v := by
          simp [P, LinearMap.mem_ker.mp hv]
        rw [← hproj_ker]
        have hv_jt := ih hv
        refine Submodule.smul_induction_on hv_jt ?_ ?_
        · intro a ha w _
          rw [map_smul]
          have hmem_ker : P w ∈ LinearMap.ker φ := by
            rw [LinearMap.mem_ker]
            simp [P, hφψ]
          have hmem_j := hker_le_J hmem_ker
          rw [pow_succ, mul_smul]
          exact Submodule.smul_mem_smul ha hmem_j
        · intro u₁ u₂ hu₁ hu₂
          rw [map_add]
          exact Submodule.add_mem _ hu₁ hu₂
    have hL := hiter_ker L
    rw [hnil, Submodule.bot_smul, le_bot_iff] at hL
    exact hL
  refine ⟨r, ⟨(LinearEquiv.ofBijective φ ⟨LinearMap.ker_eq_bot.mp hker_eq_bot, hφ_surj⟩).symm⟩⟩

end IdempotentAndNakayama

section ModPrimePowerVanishing

private lemma nilpotent_proj_free_su
    (p N k : ℕ) [Fact p.Prime] (_hN_pos : 0 < N)
    (Hp : Type*) [CommGroup Hp] [Fintype Hp]
    (hHp_pow : ∀ x : Hp, x ^ (p ^ k) = 1)
    (Au Bu : Type*) [CommRing Au] [Field Bu] [CharP Bu p]
    (qAB : Au →+* Bu) (hqAB_surj : Function.Surjective qAB)
    (hker_qAB : RingHom.ker qAB = Ideal.span {(p : Au)})
    (hp_pow_Au : (p : Au) ^ N = 0)
    (m : ℕ)
    (e_u : (Fin m → MonoidAlgebra Au Hp) →ₗ[MonoidAlgebra Au Hp] (Fin m → MonoidAlgebra Au Hp))
    (he_u : e_u ∘ₗ e_u = e_u) :
    ∃ r : ℕ, Nonempty (LinearMap.range e_u ≃ₗ[MonoidAlgebra Au Hp] (Fin r → MonoidAlgebra Au Hp)) := by
  classical
  have hp_prime : p.Prime := Fact.out
  let Su := MonoidAlgebra Au Hp
  let π : Su →+* Bu :=
    MonoidAlgebra.liftNCRingHom qAB (1 : Hp →* Bu) (fun _ _ => Commute.one_right _)
  have hπ_single : ∀ (x : Hp) (a : Au), π (MonoidAlgebra.single x a) = qAB a := by
    intro x a
    exact (MonoidAlgebra.liftNCRingHom_single qAB (1 : Hp →* Bu) _ x a).trans (mul_one _)
  have hπ_surj : Function.Surjective π := fun b => by
    rcases hqAB_surj b with ⟨a, rfl⟩
    exact ⟨MonoidAlgebra.single 1 a, hπ_single 1 a⟩
  let s_gens : Finset Su :=
    insert (p : Su) (Finset.univ.image (fun x : Hp => MonoidAlgebra.single x (1 : Au) - 1))
  have hker_le_s : RingHom.ker π ≤ Ideal.span (s_gens : Set Su) := by
    intro f hf
    have hf_sum : f = ∑ x ∈ f.coeff.support, MonoidAlgebra.single x (f.coeff x) :=
      (MonoidAlgebra.sum_coeff_single f).symm
    let c₀ : Au := ∑ x ∈ f.coeff.support, f.coeff x
    have hdiff_mem : f - MonoidAlgebra.single 1 c₀ ∈ Ideal.span (s_gens : Set Su) := by
      have heq : f - MonoidAlgebra.single 1 c₀ =
          ∑ x ∈ f.coeff.support,
            MonoidAlgebra.single 1 (f.coeff x) * (MonoidAlgebra.single x (1 : Au) - 1) := by
        conv_lhs => rw [hf_sum]
        have hsing_sum : MonoidAlgebra.single (1 : Hp) c₀ =
            ∑ x ∈ f.coeff.support, MonoidAlgebra.single (1 : Hp) (f.coeff x) :=
          map_sum ({ toFun := MonoidAlgebra.single (1 : Hp)
                     map_zero' := MonoidAlgebra.single_zero _
                     map_add' := MonoidAlgebra.single_add _ } : Au →+ Su) _ _
        rw [hsing_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_sub, MonoidAlgebra.single_mul_single, one_mul, mul_one, mul_one]
      rw [heq]
      refine Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ ?_
      exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ x))))
    have hc₀_ker : qAB c₀ = 0 := by
      have hπf : π f = 0 := hf
      rw [hf_sum, map_sum] at hπf
      simp only [hπ_single, ← map_sum] at hπf
      exact hπf
    have hc₀_span : c₀ ∈ Ideal.span {(p : Au)} := by
      rw [← hker_qAB]; exact hc₀_ker
    rw [Ideal.mem_span_singleton] at hc₀_span
    rcases hc₀_span with ⟨d, hd⟩
    have hc₀_mem : MonoidAlgebra.single (1 : Hp) c₀ ∈ Ideal.span (s_gens : Set Su) := by
      have heq : MonoidAlgebra.single (1 : Hp) c₀ =
          (p : Su) * MonoidAlgebra.single 1 d := by
        rw [hd, MonoidAlgebra.natCast_def, MonoidAlgebra.single_mul_single, one_mul]
      rw [heq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
    have hf_eq : f = (f - MonoidAlgebra.single 1 c₀) + MonoidAlgebra.single 1 c₀ := by ring
    rw [hf_eq]
    exact Ideal.add_mem _ hdiff_mem hc₀_mem
  have hs_nilp : ∀ a ∈ s_gens, a ^ (p ^ k * N) = 0 := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha_img
    · have hp_pow_Su : (p : Su) ^ N = 0 := by
        change (MonoidAlgebra.single (1 : Hp) (p : Au)) ^ N = 0
        ext x; simp [hp_pow_Au]
      have hge : N ≤ p ^ k * N := Nat.le_mul_of_pos_left N (pow_pos hp_prime.pos k)
      rw [← Nat.add_sub_of_le hge, pow_add, hp_pow_Su, zero_mul]
    · rcases Finset.mem_image.mp ha_img with ⟨x, _, rfl⟩
      let redP : Su →+* MonoidAlgebra Bu Hp := MonoidAlgebra.mapRingHom Hp qAB
      have : CharP (MonoidAlgebra Bu Hp) p := by
        refine ⟨fun n => ?_⟩
        change (MonoidAlgebra.single (1 : Hp) (n : Bu) = 0) ↔ p ∣ n
        constructor
        · intro hn
          have := congr_arg (fun f : MonoidAlgebra Bu Hp => f.coeff 1) hn
          simp only [MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
            MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
          exact (CharP.cast_eq_zero_iff Bu p n).mp this
        · intro hd
          have : (n : Bu) = 0 := (CharP.cast_eq_zero_iff Bu p n).mpr hd
          simp [this]
      have hred0 : redP ((MonoidAlgebra.single x (1 : Au) - 1) ^ (p ^ k)) = 0 := by
        rw [map_pow, map_sub, map_one, MonoidAlgebra.mapRingHom_single, map_one,
          sub_pow_char_pow, one_pow]
        have hxpow : (MonoidAlgebra.single x (1 : Bu)) ^ (p ^ k) = 1 := by
          rw [MonoidAlgebra.single_pow, hHp_pow x, one_pow, ← MonoidAlgebra.one_def]
        rw [hxpow, sub_self]
      have hpow_p : ∃ w : Su, (MonoidAlgebra.single x (1 : Au) - 1) ^ (p ^ k) = (p : Su) * w := by
        let z := (MonoidAlgebra.single x (1 : Au) - 1) ^ (p ^ k)
        have hcoeff : ∀ y : Hp, z.coeff y ∈ Ideal.span {(p : Au)} := by
          intro y
          rw [← hker_qAB, RingHom.mem_ker]
          have hred_y := congr_arg (fun f : MonoidAlgebra Bu Hp => f.coeff y) hred0
          rw [show (redP z).coeff y = qAB (z.coeff y) from MonoidAlgebra.coeff_mapRingHom qAB z y] at hred_y
          exact hred_y
        choose c hc using fun y => Ideal.mem_span_singleton.mp (hcoeff y)
        refine ⟨∑ y ∈ z.coeff.support, MonoidAlgebra.single y (c y), ?_⟩
        rw [Finset.mul_sum]
        ext y
        rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        by_cases hy : y ∈ z.coeff.support
        · rw [Finset.sum_eq_single y]
          · change _ = ((MonoidAlgebra.single (1 : Hp) (p : Au)) * MonoidAlgebra.single y (c y)).coeff y
            rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
              Finsupp.single_eq_same, ← hc y]
          · intro y' _ hne
            change ((MonoidAlgebra.single (1 : Hp) (p : Au)) * MonoidAlgebra.single y' (c y')).coeff y = 0
            rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
              Finsupp.single_eq_of_ne hne.symm]
          · intro hy'; exact absurd hy hy'
        · rw [Finsupp.notMem_support_iff.mp hy, Finset.sum_eq_zero]
          intro y' hy'
          have hne : y' ≠ y := fun h => hy (h ▸ hy')
          change ((MonoidAlgebra.single (1 : Hp) (p : Au)) * MonoidAlgebra.single y' (c y')).coeff y = 0
          rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
            Finsupp.single_eq_of_ne hne.symm]
      rcases hpow_p with ⟨w, hw⟩
      have hp_pow_Su : (p : Su) ^ N = 0 := by
        change (MonoidAlgebra.single (1 : Hp) (p : Au)) ^ N = 0
        ext y; simp [hp_pow_Au]
      rw [pow_mul, hw, (Nat.cast_commute p w).mul_pow, hp_pow_Su, zero_mul]
  have hker_nilp : (RingHom.ker π) ^ (s_gens.card * (p ^ k * N) + 1) = ⊥ := by
    rw [← le_bot_iff]
    calc (RingHom.ker π) ^ (s_gens.card * (p ^ k * N) + 1)
        ≤ (Ideal.span (s_gens : Set Su)) ^ (s_gens.card * (p ^ k * N) + 1) :=
          Ideal.pow_right_mono hker_le_s _
      _ = ⊥ := ideal_pow_eq_bot_of_gens_nilpotent s_gens (p ^ k * N) hs_nilp
  exact nilpotent_proj_free π hπ_surj _ hker_nilp e_u he_u

private lemma eProd_single_eq (R : Type*) [Zero R] [One R]
    {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (i₀ : α) (h₀ : β) (j₀ : γ) (h : β) (j : γ) :
    (Pi.single (i₀, h₀, j₀) (1 : R) : α × β × γ → R) (i₀, h, j) =
      (Pi.single h₀ (Pi.single j₀ (1 : R)) : β → γ → R) h j := by
  rw [Pi.single_apply, Pi.single_apply]
  by_cases hh : h = h₀ <;> by_cases hj : j = j₀
  · subst hh; subst hj; simp
  · subst hh; simp [hj]
  · simp [hh]
  · simp [hh]

private lemma mod_prime_power_case_field_trace
    (p N : ℕ) [Fact p.Prime]
    (Hp H' : Type*) [CommGroup Hp] [Fintype Hp] [CommGroup H'] [Fintype H']
    (gp : Hp) (hgp : gp ≠ 1) (g' : H')
    (m : ℕ)
    (u : MonoidAlgebra (ZMod (p ^ N)) H')
    (r du : ℕ)
    (T : (Fin m → MonoidAlgebra (MonoidAlgebra (ZMod (p ^ N)) H') Hp) →ₗ[ZMod (p ^ N)]
      (Fin m → MonoidAlgebra (MonoidAlgebra (ZMod (p ^ N)) H') Hp))
    (hT_apply : ∀ f i, T f i =
      MonoidAlgebra.single gp (MonoidAlgebra.single g' (1 : ZMod (p ^ N))) * f i)
    (Q : (Fin m → MonoidAlgebra (MonoidAlgebra (ZMod (p ^ N)) H') Hp) →ₗ[ZMod (p ^ N)]
      (Fin m → MonoidAlgebra (MonoidAlgebra (ZMod (p ^ N)) H') Hp))
    (hQ_idem : Q ∘ₗ Q = Q)
    (hQ_comm : T ∘ₗ Q = Q ∘ₗ T)
    (e_u : (Fin m → MonoidAlgebra (MonoidAlgebra (ZMod (p ^ N)) H' ⧸ Ideal.span {1 - u}) Hp) →ₗ[
        MonoidAlgebra (MonoidAlgebra (ZMod (p ^ N)) H' ⧸ Ideal.span {1 - u}) Hp]
      (Fin m → MonoidAlgebra (MonoidAlgebra (ZMod (p ^ N)) H' ⧸ Ideal.span {1 - u}) Hp))
    (ψ : LinearMap.range e_u ≃ₗ[MonoidAlgebra (MonoidAlgebra (ZMod (p ^ N)) H' ⧸ Ideal.span {1 - u}) Hp]
      (Fin r → MonoidAlgebra (MonoidAlgebra (ZMod (p ^ N)) H' ⧸ Ideal.span {1 - u}) Hp))
    (φ_A : (MonoidAlgebra (ZMod (p ^ N)) H' ⧸ Ideal.span {1 - u}) ≃ₗ[ZMod (p ^ N)] (Fin du → ZMod (p ^ N)))
    (equiv_ranges : LinearMap.range Q ≃ₗ[ZMod (p ^ N)] LinearMap.range e_u)
    (heq_ranges : ∀ z : LinearMap.range Q, (equiv_ranges z).1 = fun i =>
      MonoidAlgebra.mapRingHom Hp (Ideal.Quotient.mk (Ideal.span {1 - u})) (z.1 i)) :
    LinearMap.trace (ZMod (p ^ N))
      (Fin m → MonoidAlgebra (MonoidAlgebra (ZMod (p ^ N)) H') Hp) (T ∘ₗ Q) = 0 := by
  classical
  let R₀ := ZMod (p ^ N)
  let A₀ := MonoidAlgebra R₀ H'
  let S₀ := MonoidAlgebra A₀ Hp
  let Au := A₀ ⧸ Ideal.span {1 - u}
  let qA : A₀ →+* Au := Ideal.Quotient.mk _
  let Su := MonoidAlgebra Au Hp
  let qS : S₀ →+* Su := MonoidAlgebra.mapRingHom Hp qA
  let φ_S : Su ≃ₗ[R₀] (Hp → Fin du → R₀) :=
    (MonoidAlgebra.coeffLinearEquiv R₀).trans
      ((Finsupp.linearEquivFunOnFinite R₀ Au Hp).trans
        (LinearEquiv.piCongrRight fun _ => φ_A))
  let a_g' : Su := qS (MonoidAlgebra.single gp (MonoidAlgebra.single g' (1 : R₀)))
  let T_Su : Su →ₗ[R₀] Su := LinearMap.mulLeft R₀ a_g'
  let T_fin : (Fin r → Hp → Fin du → R₀) →ₗ[R₀] (Fin r → Hp → Fin du → R₀) :=
    LinearMap.pi (fun i =>
      (φ_S.toLinearMap ∘ₗ T_Su ∘ₗ φ_S.symm.toLinearMap) ∘ₗ LinearMap.proj i)
  let eProd : (Fin r × Hp × Fin du → R₀) ≃ₗ[R₀] (Fin r → Hp → Fin du → R₀) :=
    { toFun := fun f i h j => f (i, h, j)
      invFun := fun f p => f p.1 p.2.1 p.2.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T₂ : (Fin r × Hp × Fin du → R₀) →ₗ[R₀] (Fin r × Hp × Fin du → R₀) :=
    eProd.symm.toLinearMap ∘ₗ T_fin ∘ₗ eProd.toLinearMap
  let Φ' : LinearMap.range Q ≃ₗ[R₀]
      LinearMap.range (LinearMap.id : (Fin r × Hp × Fin du → R₀) →ₗ[R₀] _) :=
    equiv_ranges.trans
      ((ψ.restrictScalars R₀).trans
        ((LinearEquiv.piCongrRight fun _ => φ_S).trans
          (eProd.symm.trans
            (Submodule.topEquiv.symm.trans
              (LinearEquiv.ofEq ⊤
                (LinearMap.range (LinearMap.id : (Fin r × Hp × Fin du → R₀) →ₗ[R₀] _))
                LinearMap.range_id.symm)))))
  have hconj : ∀ x : Fin m → S₀,
      (Φ' ⟨Q (T x), T x, rfl⟩).1 = T₂ (Φ' ⟨Q x, x, rfl⟩).1 := by
    intro x
    let y₀ : LinearMap.range Q := ⟨Q x, x, rfl⟩
    let y₁ : LinearMap.range Q := ⟨Q (T x), T x, rfl⟩
    have hy₁ : y₁.1 = T y₀.1 := by
      have := LinearMap.congr_fun hQ_comm x
      simpa [y₁, y₀] using this.symm
    have hqS_T : (equiv_ranges y₁).1 = fun i => a_g' * (equiv_ranges y₀).1 i := by
      funext i
      rw [heq_ranges y₁, heq_ranges y₀]
      change qS (y₁.1 i) = a_g' * qS (y₀.1 i)
      rw [hy₁, hT_apply]
      exact qS.map_mul _ _
    have hψ_T : ψ (equiv_ranges y₁) = fun i => a_g' * ψ (equiv_ranges y₀) i := by
      have heq : equiv_ranges y₁ = a_g' • equiv_ranges y₀ := by
        apply Subtype.ext; exact hqS_T
      rw [heq, ψ.map_smul]
      rfl
    funext p
    rcases p with ⟨i, h, j⟩
    change (Φ' y₁).1 (i, h, j) = T₂ (Φ' y₀).1 (i, h, j)
    have hofEq : ∀ (A B : Submodule R₀ (Fin r × Hp × Fin du → R₀)) (hAB : A = B) (v : A),
        (LinearEquiv.ofEq A B hAB v).1 = v.1 := fun _ _ _ _ => rfl
    have hΦ'_apply_all : ∀ (v : LinearMap.range Q)
        (i' : Fin r) (h' : Hp) (j' : Fin du),
        (Φ' v).1 (i', h', j') = (φ_S (ψ (equiv_ranges v) i')) h' j' := by
      intro v i' h' j'
      dsimp only [Φ']
      simp only [LinearEquiv.trans_apply, hofEq, Submodule.topEquiv_symm_apply_coe,
        LinearEquiv.restrictScalars_apply]
      rfl
    have hT₂_apply : ∀ g : Fin r × Hp × Fin du → R₀,
        T₂ g (i, h, j) = (φ_S (a_g' * φ_S.symm (fun h' j' => g (i, h', j')))) h j := by
      intro g
      dsimp only [T₂, T_fin, T_Su, eProd]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rfl
    rw [hΦ'_apply_all y₁ i h j, hT₂_apply]
    have hψ_i : ψ (equiv_ranges y₁) i = a_g' * ψ (equiv_ranges y₀) i := congr_fun hψ_T i
    have hRHS : (fun h' j' => (Φ' y₀).1 (i, h', j')) = φ_S (ψ (equiv_ranges y₀) i) := by
      funext h' j'
      exact hΦ'_apply_all y₀ i h' j'
    change (φ_S (ψ (equiv_ranges y₁) i)) h j =
      (φ_S (a_g' * φ_S.symm (fun h' j' => (Φ' y₀).1 (i, h', j')))) h j
    rw [hψ_i, hRHS, φ_S.symm_apply_apply]
  have htrace_eq := trace_proj_equiv
    Q LinearMap.id
    hQ_idem
    rfl
    T T₂
    hQ_comm
    rfl
    Φ'
    hconj
  rw [htrace_eq, LinearMap.comp_id]
  refine trace_of_basis_diag_zero (Pi.basisFun R₀ (Fin r × Hp × Fin du)) T₂ fun ⟨i₀, h₀, j₀⟩ => ?_
  simp only [Pi.basisFun_apply, Pi.basisFun_repr]
  change (T₂ (Pi.single (i₀, h₀, j₀) (1 : R₀))) (i₀, h₀, j₀) = 0
  have heProd_single : eProd (Pi.single (i₀, h₀, j₀) (1 : R₀)) i₀ =
      Pi.single h₀ (Pi.single j₀ (1 : R₀)) :=
    funext fun h => funext fun j => eProd_single_eq R₀ i₀ h₀ j₀ h j
  have hφS_symm_coeff : ∀ (f : Hp → Fin du → R₀) (h : Hp),
      (φ_S.symm f).coeff h = φ_A.symm (f h) := by
    intro f h
    dsimp only [φ_S, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.piCongrRight_symm, LinearEquiv.piCongrRight_apply]
    have happ := DFunLike.congr_fun
      ((MonoidAlgebra.coeffLinearEquiv R₀).apply_symm_apply
        ((Finsupp.linearEquivFunOnFinite R₀ Au Hp).symm fun i => φ_A.symm (f i))) h
    exact happ.trans (congrFun
      (Finsupp.linearEquivFunOnFinite_symm_apply R₀ Au Hp
        (fun i => φ_A.symm (f i))) h)
  have hdiag_Su : (T_Su (φ_S.symm (eProd (Pi.single (i₀, h₀, j₀) (1 : R₀)) i₀))).coeff h₀ = 0 := by
    simp only [T_Su, LinearMap.mulLeft_apply]
    have ha_g' : a_g' = MonoidAlgebra.single gp (qA (MonoidAlgebra.single g' (1 : R₀))) := by
      dsimp only [a_g', qS]
      exact MonoidAlgebra.mapRingHom_single qA gp (MonoidAlgebra.single g' (1 : R₀))
    rw [ha_g', MonoidAlgebra.coeff_single_mul_apply, hφS_symm_coeff, heProd_single]
    have hne : gp⁻¹ * h₀ ≠ h₀ := by
      intro hmul
      apply hgp
      have : gp⁻¹ = 1 := mul_right_cancel (hmul.trans (one_mul h₀).symm)
      exact inv_eq_one.mp this
    rw [Pi.single_eq_of_ne hne, φ_A.symm.map_zero, mul_zero]
  change (φ_S (T_Su (φ_S.symm (eProd (Pi.single (i₀, h₀, j₀) (1 : R₀)) i₀)))) h₀ j₀ = 0
  have hφS_coeff : ∀ (s : Su) (h : Hp), φ_S s h = φ_A (s.coeff h) := by
    intro s h
    dsimp only [φ_S, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply]
    rfl
  rw [hφS_coeff, hdiag_Su, φ_A.map_zero, Pi.zero_apply]

private lemma mod_prime_power_case_field
    (p N : ℕ) [Fact p.Prime] (hN_pos : 0 < N)
    (Hp H' : Type*) [CommGroup Hp] [Fintype Hp] [CommGroup H'] [Fintype H']
    (k : ℕ) (hHp_pow : ∀ x : Hp, x ^ (p ^ k) = 1)
    (gp : Hp) (hgp : gp ≠ 1) (g' : H')
    (m : ℕ)
    (e₀ : (Fin m → MonoidAlgebra (MonoidAlgebra (ZMod (p ^ N)) H') Hp) →ₗ[MonoidAlgebra (MonoidAlgebra (ZMod (p ^ N)) H') Hp]
      (Fin m → MonoidAlgebra (MonoidAlgebra (ZMod (p ^ N)) H') Hp))
    (he₀ : e₀ ∘ₗ e₀ = e₀)
    (u : MonoidAlgebra (ZMod (p ^ N)) H') (hu : u * u = u)
    (hsimple : IsSimpleModule
      (MonoidAlgebra (ZMod (p ^ N)) H' ⧸ Ideal.span {(p : MonoidAlgebra (ZMod (p ^ N)) H'), 1 - u})
      (MonoidAlgebra (ZMod (p ^ N)) H' ⧸ Ideal.span {(p : MonoidAlgebra (ZMod (p ^ N)) H'), 1 - u})) :
    let R₀ := ZMod (p ^ N)
    let A₀ := MonoidAlgebra R₀ H'
    let S₀ := MonoidAlgebra A₀ Hp
    let T : (Fin m → S₀) →ₗ[R₀] (Fin m → S₀) :=
      { toFun := fun f i => MonoidAlgebra.single gp (MonoidAlgebra.single g' (1 : R₀)) * f i
        map_add' := fun f₁ f₂ => by funext i; simp [mul_add]
        map_smul' := fun r f => by
          funext i
          simp only [RingHom.id_apply, Pi.smul_apply, Algebra.mul_smul_comm] }
    let P_u : A₀ → (Fin m → S₀) →ₗ[S₀] (Fin m → S₀) := fun w =>
      { toFun := fun f i => MonoidAlgebra.single (1 : Hp) w * f i
        map_add' := fun f₁ f₂ => by funext i; simp [mul_add]
        map_smul' := fun s f => by funext i; simp [mul_left_comm] }
    LinearMap.trace R₀ (Fin m → S₀) (T ∘ₗ ((P_u u ∘ₗ e₀).restrictScalars R₀)) = 0 := by
  classical
  intro R₀ A₀ S₀ T P_u
  have hp_prime : p.Prime := Fact.out
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp_prime.ne_zero⟩
  have : Finite A₀ :=
    Finite.of_equiv (H' → R₀) (Finsupp.equivFunOnFinite.symm.trans MonoidAlgebra.coeffEquiv.symm)
  let toB₀_base : R₀ →+* ZMod p := ZMod.castHom (dvd_pow_self p hN_pos.ne') (ZMod p)
  have htoB₀_base_surj : Function.Surjective toB₀_base := fun z => by
    refine ⟨(z.val : R₀), ?_⟩
    simp [toB₀_base]
  have hp_pow_A0 : (p : A₀) ^ N = 0 := by
    have hpR : (p : R₀) ^ N = 0 := by
      norm_cast
      exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
    change (MonoidAlgebra.single (1 : H') (p : R₀)) ^ N = 0
    ext h
    simp [hpR]
  let Au := A₀ ⧸ Ideal.span {1 - u}
  let IBu : Ideal A₀ := Ideal.span {(p : A₀), 1 - u}
  let Bu := A₀ ⧸ IBu
  have hunit : Nontrivial Bu ∧ ∀ x : Bu, x ≠ 0 → IsUnit x :=
    isSimpleModule_self_iff_isUnit.mp hsimple
  have : Nontrivial Bu := hunit.1
  have hBu_isField : IsField Bu :=
    ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx => by
      rcases hunit.2 x hx with ⟨u, rfl⟩
      exact ⟨((u⁻¹ : Buˣ) : Bu), Units.mul_inv u⟩⟩
  let : Field Bu := hBu_isField.toField
  have hpBu0 : (p : Bu) = 0 := by
    change Ideal.Quotient.mk IBu (p : A₀) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have : CharP Bu p := by
    rw [← ringChar.eq_iff]
    have hdvd : ringChar Bu ∣ p := ringChar.dvd hpBu0
    rcases hp_prime.eq_one_or_self_of_dvd _ hdvd with h1 | h1
    · exact absurd h1 CharP.ringChar_ne_one
    · exact h1
  let qA : A₀ →+* Au := Ideal.Quotient.mk _
  have hqA_surj : Function.Surjective qA := Ideal.Quotient.mk_surjective
  have hle_IBu : Ideal.span {1 - u} ≤ IBu :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  let qAB : Au →+* Bu := Ideal.Quotient.factor hle_IBu
  have hqAB_surj : Function.Surjective qAB := Ideal.Quotient.factor_surjective hle_IBu
  have hker_qAB : RingHom.ker qAB = Ideal.span {(p : Au)} := by
    ext y
    rcases hqA_surj y with ⟨a, rfl⟩
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_insert, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, b, hb, rfl⟩
      rw [Ideal.mem_span_singleton] at hb
      rcases hb with ⟨d, rfl⟩
      refine ⟨qA c, ?_⟩
      have h1u : qA (1 - u) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [map_add, map_mul, map_mul, h1u]
      simp
      try ring
    · rintro ⟨c, hc⟩
      rcases hqA_surj c with ⟨a₀, rfl⟩
      have hdiff : qA a - qA (a₀ * (p : A₀)) = 0 := by
        rw [hc, map_mul, map_natCast]
        first | exact sub_self _ | (rw [mul_comm (p : Au)]; exact sub_self _)
      have hmem : a - a₀ * (p : A₀) ∈ Ideal.span {1 - u} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
        exact hdiff
      exact ⟨a₀, a - a₀ * (p : A₀), hmem, by rw [add_comm, sub_add_cancel]⟩
  have hp_pow_Au : (p : Au) ^ N = 0 := by
    rw [← map_natCast qA, ← map_pow, hp_pow_A0, map_zero]
  let Su := MonoidAlgebra Au Hp
  let qS : S₀ →+* Su := MonoidAlgebra.mapRingHom Hp qA
  have hqS_surj : Function.Surjective qS :=
    MonoidAlgebra.map_surjective _ hqA_surj
  -- Build e_u : (Fin m → Su) →ₗ[Su] (Fin m → Su)
  let e_u : (Fin m → Su) →ₗ[Su] (Fin m → Su) :=
    { toFun := fun v j => ∑ i : Fin m, v i * qS (e₀ (Pi.single i 1) j)
      map_add' := fun v₁ v₂ => by funext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s v => by
        funext j
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc] }
  have hqS_e0 : ∀ v : Fin m → S₀, (fun j => qS (e₀ v j)) = e_u (fun i => qS (v i)) := by
    intro v
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : S₀) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    ext j
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul,
      e_u, LinearMap.coe_mk, AddHom.coe_mk]
  have he_u : e_u ∘ₗ e_u = e_u := by
    apply LinearMap.ext; intro v
    choose w hw using fun i : Fin m => hqS_surj (v i)
    have hv : v = fun i => qS (w i) := funext fun i => (hw i).symm
    have hew : e₀ (e₀ w) = e₀ w := LinearMap.congr_fun he₀ w
    rw [hv]
    simp only [LinearMap.comp_apply, ← hqS_e0, hew]
  obtain ⟨r, ⟨ψ⟩⟩ := nilpotent_proj_free_su p N k hN_pos Hp hHp_pow
    Au Bu qAB hqAB_surj hker_qAB hp_pow_Au m e_u he_u
  -- Now prove Au is free over R₀ of finite rank d_u via nilpotent_proj_free
  let πR : R₀ →+* ZMod p := toB₀_base
  have hker_πR_nilp : (RingHom.ker πR) ^ N = ⊥ := by
    have hker : RingHom.ker πR = Ideal.span {(p : R₀)} := by
      ext z
      rw [RingHom.mem_ker, Ideal.mem_span_singleton]
      constructor
      · intro hz
        have hdvd : p ∣ z.val := (ZMod.natCast_eq_zero_iff _ _).mp
          (by simpa [πR, toB₀_base, ZMod.castHom] using hz)
        refine ⟨((z.val / p : ℕ) : R₀), ?_⟩
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
      · rintro ⟨c, rfl⟩
        simp only [πR, toB₀_base, map_mul, mul_eq_zero]
        left
        rw [map_natCast, ZMod.natCast_self]
    rw [hker, Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
    norm_cast
    exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
  let bH' : A₀ ≃ₗ[R₀] (Fin (Fintype.card H') → R₀) :=
    (MonoidAlgebra.coeffLinearEquiv R₀).trans
      ((Finsupp.linearEquivFunOnFinite R₀ R₀ H').trans
        (LinearEquiv.piCongrLeft R₀ (fun _ => R₀) (Fintype.equivFin H')))
  let mulU : A₀ →ₗ[R₀] A₀ := LinearMap.mulLeft R₀ u
  let mulU_fin : (Fin (Fintype.card H') → R₀) →ₗ[R₀] (Fin (Fintype.card H') → R₀) :=
    bH'.toLinearMap ∘ₗ mulU ∘ₗ bH'.symm.toLinearMap
  have hmulU_fin : mulU_fin ∘ₗ mulU_fin = mulU_fin := by
    apply LinearMap.ext; intro x
    have hmulU_idem : mulU ∘ₗ mulU = mulU := by
      apply LinearMap.ext; intro a; simp [mulU, ← mul_assoc, hu]
    simp [mulU_fin, LinearMap.comp_assoc]
    exact LinearMap.congr_fun hmulU_idem (bH'.symm x)
  obtain ⟨du, ⟨ψA⟩⟩ := nilpotent_proj_free πR htoB₀_base_surj N hker_πR_nilp mulU_fin hmulU_fin
  -- Show Au ≃ₗ[R₀] LinearMap.range mulU_fin ≃ₗ[R₀] (Fin du → R₀)
  have hu_ker_qA : ∀ a : A₀, qA a = 0 → u * a = 0 := by
    intro a ha
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ha
    rcases ha with ⟨c, rfl⟩
    calc u * ((1 - u) * c) = (u - u * u) * c := by rw [← mul_assoc, mul_sub, mul_one]
      _ = 0 := by rw [hu, sub_self, zero_mul]
  let liftA : Au →ₗ[R₀] A₀ :=
    { toFun := fun x => Quotient.liftOn' x (fun a => u * a) (fun a₁ a₂ h => by
        have hdiff : qA (a₁ - a₂) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact Quotient.sound h
        have h0 := hu_ker_qA _ hdiff
        have heq : u * a₁ - u * a₂ = u * (a₁ - a₂) := (mul_sub u a₁ a₂).symm
        exact sub_eq_zero.mp (heq.symm ▸ h0))
      map_add' := fun x₁ x₂ => Quotient.inductionOn₂' x₁ x₂ fun a₁ a₂ => by
        change u * (a₁ + a₂) = u * a₁ + u * a₂; exact mul_add u a₁ a₂
      map_smul' := fun r x => Quotient.inductionOn' x fun a => by
        change u * (r • a) = r • (u * a)
        rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm] }
  have hliftA_qA : ∀ a : A₀, liftA (qA a) = u * a := fun _ => rfl
  have hqA_liftA : ∀ x : Au, qA (liftA x) = x := fun x =>
    Quotient.inductionOn' x fun a => by
      change qA (u * a) = qA a
      have hdiff : u * a - a = -(a * (1 - u)) := by
        rw [mul_sub, mul_one, neg_sub, mul_comm u a]
      rw [← sub_eq_zero, ← map_sub, hdiff, map_neg, map_mul]
      have h1u : qA (1 - u) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h1u, mul_zero, neg_zero]
  have hliftA_mul : ∀ x y : Au, liftA (x * y) = liftA x * liftA y := fun x y =>
    Quotient.inductionOn₂' x y fun a b => by
      change u * (a * b) = (u * a) * (u * b)
      calc u * (a * b) = (u * u) * (a * b) := by rw [hu]
        _ = (u * a) * (u * b) := mul_mul_mul_comm u u a b
  let mulU_range_equiv : Au ≃ₗ[R₀] LinearMap.range mulU :=
    { toFun := fun x => ⟨liftA x, Quotient.inductionOn' x fun a => ⟨a, rfl⟩⟩
      invFun := fun y => qA y.1
      left_inv := fun x => hqA_liftA x
      right_inv := fun ⟨y, a, ha⟩ => by
        apply Subtype.ext
        change liftA (qA y) = y
        rw [hliftA_qA, ← ha]
        change u * (u * a) = u * a
        rw [← mul_assoc, hu]
      map_add' := fun x₁ x₂ => Subtype.ext (liftA.map_add x₁ x₂)
      map_smul' := fun r x => Subtype.ext (liftA.map_smul r x) }
  have hrange_mulU : LinearMap.range mulU_fin =
      Submodule.map bH'.toLinearMap (LinearMap.range mulU) := by
    ext z
    simp only [LinearMap.mem_range, Submodule.mem_map, mulU_fin, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨mulU (bH'.symm w), ⟨bH'.symm w, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
      exact ⟨bH' a, by simp⟩
  let bH'_range : LinearMap.range mulU ≃ₗ[R₀] LinearMap.range mulU_fin :=
    (bH'.submoduleMap (LinearMap.range mulU)).trans
      (LinearEquiv.ofEq _ _ hrange_mulU.symm)
  let φ_A : Au ≃ₗ[R₀] (Fin du → R₀) :=
    mulU_range_equiv.trans (bH'_range.trans ψA)
  let φ_S : Su ≃ₗ[R₀] (Hp → Fin du → R₀) :=
    (MonoidAlgebra.coeffLinearEquiv R₀).trans
      ((Finsupp.linearEquivFunOnFinite R₀ Au Hp).trans
        (LinearEquiv.piCongrRight fun _ => φ_A))
  let liftS : Su →ₗ[R₀] S₀ :=
    { toFun := MonoidAlgebra.map liftA.toAddMonoidHom
      map_add' := MonoidAlgebra.map_add _
      map_smul' := fun r x => by
        dsimp only [RingHom.id_apply]
        rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
        exact ({ toFun := MonoidAlgebra.map liftA.toAddMonoidHom
                 map_zero' := MonoidAlgebra.map_zero _
                 map_add' := MonoidAlgebra.map_add _ } : Su →+ S₀).map_nsmul r.val x }
  have hliftS_qS : ∀ s : S₀, liftS (qS s) = MonoidAlgebra.single (1 : Hp) u * s := by
    intro s
    refine MonoidAlgebra.ext (Finsupp.ext fun h => ?_)
    change (MonoidAlgebra.map liftA.toAddMonoidHom (qS s)).coeff h =
      (MonoidAlgebra.single (1 : Hp) u * s).coeff h
    rw [MonoidAlgebra.coeff_map, Finsupp.mapRange_apply,
      show (qS s).coeff h = qA (s.coeff h) from MonoidAlgebra.coeff_mapRingHom qA s h,
      MonoidAlgebra.coeff_single_mul_apply, inv_one, one_mul]
    exact hliftA_qA (s.coeff h)
  have hqS_liftS : ∀ y : Su, qS (liftS y) = y := by
    intro y
    refine MonoidAlgebra.ext (Finsupp.ext fun h => ?_)
    change (qS (MonoidAlgebra.map liftA.toAddMonoidHom y)).coeff h = y.coeff h
    rw [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_map, Finsupp.mapRange_apply]
    exact hqA_liftA (y.coeff h)
  have hmem_e_u : ∀ f : Fin m → S₀, (fun j => qS (P_u u (e₀ f) j)) ∈ LinearMap.range e_u := by
    intro f
    refine ⟨fun i => qS (f i), ?_⟩
    funext j
    simp only [P_u, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
    have hqSu : qS (MonoidAlgebra.single (1 : Hp) u) = 1 := by
      have h1u : qA u = 1 := by
        have h1 : liftA 1 = u := by
          change liftA (qA 1) = u
          rw [hliftA_qA, mul_one]
        have hq := hqA_liftA 1
        rw [h1] at hq
        exact hq
      dsimp only [qS]
      rw [MonoidAlgebra.mapRingHom_single, h1u]
      exact MonoidAlgebra.one_def.symm
    rw [hqSu, one_mul]
    exact congr_fun (hqS_e0 f).symm j
  have hmem_P_u : ∀ w : Fin m → Su,
      (fun j => liftS (e_u w j)) ∈ LinearMap.range (P_u u ∘ₗ e₀) := by
    intro w
    choose v hv using fun i : Fin m => hqS_surj (w i)
    refine ⟨v, ?_⟩
    funext j
    simp only [LinearMap.comp_apply, P_u, LinearMap.coe_mk, AddHom.coe_mk]
    have hwv : w = fun i => qS (v i) := funext fun i => (hv i).symm
    rw [hwv, ← hqS_e0, hliftS_qS]
  let equiv_ranges : LinearMap.range ((P_u u ∘ₗ e₀).restrictScalars R₀) ≃ₗ[R₀] LinearMap.range e_u :=
    { toFun := fun ⟨y, hy⟩ =>
        ⟨fun j => qS (y j), by
          rcases hy with ⟨f, rfl⟩
          exact hmem_e_u f⟩
      invFun := fun ⟨z, hz⟩ =>
        ⟨fun j => liftS (z j), by
          rcases hz with ⟨w, rfl⟩
          exact hmem_P_u w⟩
      left_inv := fun ⟨y, f, hf⟩ => by
        apply Subtype.ext
        funext j
        change liftS (qS (y j)) = y j
        have hy : y = P_u u (e₀ f) := hf.symm
        rw [hy, hliftS_qS]
        simp only [P_u, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← mul_assoc, MonoidAlgebra.single_mul_single, one_mul, hu]
      right_inv := fun ⟨z, w, hw⟩ => by
        apply Subtype.ext
        funext j
        change qS (liftS (z j)) = z j
        exact hqS_liftS (z j)
      map_add' := fun ⟨y₁, f₁, hf₁⟩ ⟨y₂, f₂, hf₂⟩ => by
        apply Subtype.ext; funext j; exact qS.map_add (y₁ j) (y₂ j)
      map_smul' := fun r ⟨y, f, hf⟩ => by
        apply Subtype.ext; funext j
        change qS (r • y j) = r • qS (y j)
        simp only [Algebra.smul_def, map_mul]
        congr 1
        rw [← ZMod.natCast_zmod_val r, map_natCast (algebraMap R₀ S₀),
          map_natCast qS, map_natCast (algebraMap R₀ Su)] }
  have hQ_idem : (P_u u ∘ₗ e₀).restrictScalars R₀ ∘ₗ (P_u u ∘ₗ e₀).restrictScalars R₀ =
      (P_u u ∘ₗ e₀).restrictScalars R₀ := by
    apply LinearMap.ext; intro f; funext i
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    have hP_idem : P_u u ∘ₗ P_u u = P_u u := by
      apply LinearMap.ext; intro v; funext j
      simp [P_u, ← mul_assoc, MonoidAlgebra.single_mul_single, hu]
    have he_P : ∀ v : Fin m → S₀, e₀ (P_u u v) = P_u u (e₀ v) :=
      fun v => e₀.map_smul (MonoidAlgebra.single (1 : Hp) u) v
    calc P_u u (e₀ (P_u u (e₀ f))) i
        = P_u u (P_u u (e₀ (e₀ f))) i := by rw [he_P]
      _ = P_u u (P_u u (e₀ f)) i := by
          have h : e₀ (e₀ f) = e₀ f := LinearMap.congr_fun he₀ f
          rw [h]
      _ = (P_u u ∘ₗ P_u u) (e₀ f) i := rfl
      _ = P_u u (e₀ f) i := by rw [hP_idem]
  have hQ_comm : T ∘ₗ (P_u u ∘ₗ e₀).restrictScalars R₀ =
      (P_u u ∘ₗ e₀).restrictScalars R₀ ∘ₗ T := by
    apply LinearMap.ext; intro f; funext i
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, T, P_u,
      LinearMap.coe_mk, AddHom.coe_mk]
    have he_mul : ∀ (s : S₀) (v : Fin m → S₀), e₀ (fun j => s * v j) = fun j => s * e₀ v j :=
      fun s v => e₀.map_smul s v
    have hT_smul : (fun j => MonoidAlgebra.single gp (MonoidAlgebra.single g' (1 : R₀)) *
        (MonoidAlgebra.single (1 : Hp) u * (e₀ f) j)) =
        (fun j => MonoidAlgebra.single (1 : Hp) u *
          (e₀ (fun k => MonoidAlgebra.single gp (MonoidAlgebra.single g' (1 : R₀)) * f k) j)) := by
      rw [he_mul]
      funext j
      simp only [mul_left_comm]
    exact congr_fun hT_smul i
  exact mod_prime_power_case_field_trace p N Hp H' gp hgp g' m u r du
    T (fun _ _ => rfl) ((P_u u ∘ₗ e₀).restrictScalars R₀) hQ_idem hQ_comm
    e_u ψ φ_A equiv_ranges (fun ⟨_, _⟩ => rfl)

private lemma mod_prime_power_trace_zero
    (p N : ℕ) [Fact p.Prime] (hN_pos : 0 < N)
    (Hp H' : Type*) [CommGroup Hp] [Fintype Hp] [CommGroup H'] [Fintype H']
    (k : ℕ) (hHp_pow : ∀ x : Hp, x ^ (p ^ k) = 1)
    (hH'_coprime : ¬ p ∣ Fintype.card H')
    (gp : Hp) (hgp : gp ≠ 1) (g' : H')
    (m : ℕ)
    (e₀ : (Fin m → MonoidAlgebra (MonoidAlgebra (ZMod (p ^ N)) H') Hp) →ₗ[MonoidAlgebra (MonoidAlgebra (ZMod (p ^ N)) H') Hp]
      (Fin m → MonoidAlgebra (MonoidAlgebra (ZMod (p ^ N)) H') Hp))
    (he₀ : e₀ ∘ₗ e₀ = e₀) :
    let R₀ := ZMod (p ^ N)
    let A₀ := MonoidAlgebra R₀ H'
    let S₀ := MonoidAlgebra A₀ Hp
    let T : (Fin m → S₀) →ₗ[R₀] (Fin m → S₀) :=
      { toFun := fun f i => MonoidAlgebra.single gp (MonoidAlgebra.single g' (1 : R₀)) * f i
        map_add' := fun f₁ f₂ => by funext i; simp [mul_add]
        map_smul' := fun r f => by
          funext i
          simp only [RingHom.id_apply, Pi.smul_apply, Algebra.mul_smul_comm] }
    LinearMap.trace R₀ (Fin m → S₀) (T ∘ₗ e₀.restrictScalars R₀) = 0 := by
  classical
  intro R₀ A₀ S₀ T
  have hp_prime : p.Prime := Fact.out
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp_prime.ne_zero⟩
  have : Finite A₀ :=
    Finite.of_equiv (H' → R₀) (Finsupp.equivFunOnFinite.symm.trans MonoidAlgebra.coeffEquiv.symm)
  let B₀ := MonoidAlgebra (ZMod p) H'
  have : NeZero (Nat.card H' : ZMod p) := by
    rw [Nat.card_eq_fintype_card]
    exact ⟨fun h => hH'_coprime ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have : IsSemisimpleRing B₀ := inferInstance
  let toB₀_base : R₀ →+* ZMod p := ZMod.castHom (dvd_pow_self p hN_pos.ne') (ZMod p)
  have htoB₀_base_surj : Function.Surjective toB₀_base := fun z => by
    refine ⟨(z.val : R₀), ?_⟩
    simp [toB₀_base]
  let toB₀ : A₀ →+* B₀ := MonoidAlgebra.mapRingHom H' toB₀_base
  have htoB₀_surj : Function.Surjective toB₀ := by
    refine MonoidAlgebra.map_surjective _ htoB₀_base_surj
  have hker_toB₀ : ∀ a : A₀, toB₀ a = 0 → a ∈ Ideal.span {(p : A₀)} := by
    intro a ha
    rw [Ideal.mem_span_singleton]
    refine ⟨∑ h : H', MonoidAlgebra.single h (((a.coeff h).val / p : ℕ) : R₀), ?_⟩
    ext h
    have hcoeff0 : toB₀_base (a.coeff h) = 0 := by
      have := congr_arg (fun f : B₀ => f.coeff h) ha
      change ((MonoidAlgebra.mapRingHom H' toB₀_base) a).coeff h = 0 at this
      rw [MonoidAlgebra.coeff_mapRingHom] at this
      exact this
    have hdvd : p ∣ (a.coeff h).val := by
      have hcast : ((a.coeff h).val : ZMod p) = 0 := by
        simpa [toB₀_base, ZMod.castHom] using hcoeff0
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have ha_sum : a = ∑ x : H', MonoidAlgebra.single x (a.coeff x) := by
      ext y; simp [MonoidAlgebra.coeff_sum]
    have hmul : (p : A₀) * ∑ x : H', MonoidAlgebra.single x (((a.coeff x).val / p : ℕ) : R₀) =
        ∑ x : H', MonoidAlgebra.single x ((p : R₀) * (((a.coeff x).val / p : ℕ) : R₀)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change MonoidAlgebra.single (1 : H') (p : R₀) * _ = _
      rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [hmul, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finset.sum_eq_single h]
    · simp
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
    · intro y _ hy; exact Finsupp.single_eq_of_ne hy.symm
    · intro hm; exact absurd (Finset.mem_univ h) hm
  have hp_pow_A0 : (p : A₀) ^ N = 0 := by
    have hpR : (p : R₀) ^ N = 0 := by
      norm_cast
      exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
    change (MonoidAlgebra.single (1 : H') (p : R₀)) ^ N = 0
    ext h
    simp [hpR]
  let P_u : A₀ → (Fin m → S₀) →ₗ[S₀] (Fin m → S₀) := fun u =>
    { toFun := fun f i => MonoidAlgebra.single (1 : Hp) u * f i
      map_add' := fun f₁ f₂ => by funext i; simp [mul_add]
      map_smul' := fun s f => by funext i; simp [mul_left_comm] }
  have hP_u_add : ∀ u₁ u₂ : A₀, P_u (u₁ + u₂) = P_u u₁ + P_u u₂ := by
    intro u₁ u₂
    refine LinearMap.ext fun f => funext fun i => ?_
    simp [P_u, MonoidAlgebra.single_add, add_mul]
  have hP_u_one : P_u 1 = LinearMap.id := by
    refine LinearMap.ext fun f => funext fun i => ?_
    simp [P_u, ← MonoidAlgebra.one_def]
  let finQ : ∀ I : Ideal A₀, Fintype (A₀ ⧸ I) := fun I =>
    @Fintype.ofFinite _ (Finite.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective)
  have htrace_ind : ∀ (n : ℕ) (u : A₀) (_hu : u * u = u),
      @Fintype.card (A₀ ⧸ Ideal.span {(p : A₀), 1 - u}) (finQ _) ≤ n →
      LinearMap.trace R₀ (Fin m → S₀) (T ∘ₗ ((P_u u ∘ₗ e₀).restrictScalars R₀)) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hu hcard
      let Au := A₀ ⧸ Ideal.span {1 - u}
      let IBu : Ideal A₀ := Ideal.span {(p : A₀), 1 - u}
      let Bu := A₀ ⧸ IBu
      let : Fintype Bu := finQ IBu
      change Fintype.card Bu ≤ n at hcard
      by_cases hsub : Subsingleton Bu
      · have h1_mem : (1 : A₀) ∈ IBu := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          exact Subsingleton.elim _ _
        rw [Ideal.mem_span_insert] at h1_mem
        rcases h1_mem with ⟨a, z, hz, haz⟩
        rw [Ideal.mem_span_singleton] at hz
        rcases hz with ⟨b, rfl⟩
        have hu_eq : u = a * (p : A₀) * u := by
          have h1 : u * 1 = u * (a * (p : A₀) + (1 - u) * b) :=
            congrArg (u * ·) haz
          calc u = u * 1 := (mul_one u).symm
            _ = u * (a * (p : A₀) + (1 - u) * b) := h1
            _ = u * (a * (p : A₀)) + u * ((1 - u) * b) := mul_add _ _ _
            _ = a * (p : A₀) * u + (u - u * u) * b := by
              rw [mul_comm u (a * (p : A₀)), ← mul_assoc u (1 - u) b, mul_sub, mul_one]
            _ = a * (p : A₀) * u := by rw [hu, sub_self, zero_mul, add_zero]
        have hu_pow : u ^ N = u := by
          have hpow : ∀ m₀ : ℕ, 0 < m₀ → u ^ m₀ = u := by
            intro m₀ hm₀
            induction m₀, hm₀ using Nat.le_induction with
            | base => simp
            | succ k _ ihk => rw [pow_succ, ihk, hu]
          exact hpow N hN_pos
        have hu0 : u = 0 := by
          rw [← hu_pow, hu_eq]
          rw [mul_pow, mul_pow, hp_pow_A0, mul_zero, zero_mul]
        have hP0 : P_u u = 0 := by
          refine LinearMap.ext fun f => funext fun i => ?_
          simp [P_u, hu0]
        simp [hP0]
      · rw [not_subsingleton_iff_nontrivial] at hsub
        have : Nontrivial Bu := hsub
        let toBu : A₀ →+* Bu := Ideal.Quotient.mk IBu
        have htoBu_surj : Function.Surjective toBu := Ideal.Quotient.mk_surjective
        have : IsSemisimpleRing Bu := by
          have hker_le : RingHom.ker toB₀ ≤ RingHom.ker toBu := by
            intro a ha
            have ha' : a ∈ Ideal.span {(p : A₀)} := hker_toB₀ a ha
            rw [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
            exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
              (Ideal.subset_span (Set.mem_insert _ _)))) ha'
          let factor : B₀ →+* Bu :=
            { toFun := fun b => toBu (Function.surjInv htoB₀_surj b)
              map_one' := by
                rw [← sub_eq_zero, ← map_one toBu, ← map_sub, ← RingHom.mem_ker]
                apply hker_le
                simp [RingHom.mem_ker, Function.surjInv_eq htoB₀_surj]
              map_zero' := by
                rw [← RingHom.mem_ker]
                apply hker_le
                simp [RingHom.mem_ker, Function.surjInv_eq htoB₀_surj]
              map_add' := fun b₁ b₂ => by
                rw [← sub_eq_zero, ← map_add, ← map_sub, ← RingHom.mem_ker]
                apply hker_le
                simp [RingHom.mem_ker, Function.surjInv_eq htoB₀_surj]
              map_mul' := fun b₁ b₂ => by
                rw [← sub_eq_zero, ← map_mul, ← map_sub, ← RingHom.mem_ker]
                apply hker_le
                simp [RingHom.mem_ker, Function.surjInv_eq htoB₀_surj] }
          have hfactor_surj : Function.Surjective factor := fun y => by
            rcases htoBu_surj y with ⟨a, rfl⟩
            refine ⟨toB₀ a, ?_⟩
            rw [← sub_eq_zero]
            change toBu (Function.surjInv htoB₀_surj (toB₀ a)) - toBu a = 0
            rw [← map_sub, ← RingHom.mem_ker]
            apply hker_le
            simp [RingHom.mem_ker, Function.surjInv_eq htoB₀_surj]
          exact RingHom.isSemisimpleRing_of_surjective factor hfactor_surj
        by_cases hsimple : IsSimpleModule Bu Bu
        · -- Case 2: Bu is a field; use nilpotent_proj_free on S(u) and A(u)
          exact mod_prime_power_case_field p N hN_pos Hp H' k hHp_pow gp hgp g' m e₀ he₀ u hu hsimple
        · -- Case 3: Bu is semisimple, nontrivial, not simple -> split idempotent
          have hexI : ∃ I : Ideal Bu, I ≠ ⊥ ∧ I ≠ ⊤ := by
            by_contra hnone
            push Not at hnone
            apply hsimple
            rw [isSimpleModule_iff]
            exact { eq_bot_or_eq_top := fun I =>
              if h : I = ⊥ then Or.inl h else Or.inr (hnone I h) }
          rcases hexI with ⟨I, hI_bot, hI_top⟩
          obtain ⟨ē, hē_idem, rfl⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
          have hē_ne0 : ē ≠ 0 := by
            intro h0; apply hI_bot; rw [h0, Ideal.span_singleton_zero]
          have hē_ne1 : ē ≠ 1 := by
            intro h1; apply hI_top; rw [h1, Ideal.span_singleton_one]
          let qA : A₀ →+* Au := Ideal.Quotient.mk _
          have hqA_surj : Function.Surjective qA := Ideal.Quotient.mk_surjective
          have hle_IBu : Ideal.span {1 - u} ≤ IBu :=
            Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
              (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
          let qAB : Au →+* Bu := Ideal.Quotient.factor hle_IBu
          have hqAB_surj : Function.Surjective qAB := Ideal.Quotient.factor_surjective hle_IBu
          have hker_qAB : RingHom.ker qAB = Ideal.span {(p : Au)} := by
            ext y
            rcases hqA_surj y with ⟨a, rfl⟩
            rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
              Ideal.mem_span_insert, Ideal.mem_span_singleton]
            constructor
            · rintro ⟨c, b, hb, rfl⟩
              rw [Ideal.mem_span_singleton] at hb
              rcases hb with ⟨d, rfl⟩
              refine ⟨qA c, ?_⟩
              have h1u : qA (1 - u) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
              rw [map_add, map_mul, map_mul, h1u]
              simp
              try ring
            · rintro ⟨c, hc⟩
              rcases hqA_surj c with ⟨a₀, rfl⟩
              have hdiff : qA a - qA (a₀ * (p : A₀)) = 0 := by
                rw [hc, map_mul, map_natCast]
                first | exact sub_self _ | (rw [mul_comm (p : Au)]; exact sub_self _)
              have hmem : a - a₀ * (p : A₀) ∈ Ideal.span {1 - u} := by
                rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
                exact hdiff
              exact ⟨a₀, a - a₀ * (p : A₀), hmem, by rw [add_comm, sub_add_cancel]⟩
          have hp_pow_Au : (p : Au) ^ N = 0 := by
            rw [← map_natCast qA, ← map_pow, hp_pow_A0, map_zero]
          rcases hqAB_surj ē with ⟨y, hy⟩
          have hy_sq : y ^ 2 - y ∈ Ideal.span {(p : Au)} := by
            rw [← hker_qAB, RingHom.mem_ker, map_sub, map_pow, hy]
            have : ē * ē = ē := hē_idem
            rw [sq, this, sub_self]
          obtain ⟨e, he_idem, he_sub⟩ := lift_idempotent p N hp_pow_Au y hy_sq
          have hqAB_e : qAB e = ē := by
            rw [← hy, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, hker_qAB]
            exact he_sub
          rcases hqA_surj e with ⟨x, hx⟩
          let u₁ : A₀ := u * x
          let u₂ : A₀ := u - u₁
          have hx_sq : x ^ 2 - x ∈ Ideal.span {1 - u} := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hx, sq, he_idem, sub_self]
          rw [Ideal.mem_span_singleton] at hx_sq
          rcases hx_sq with ⟨r, hr⟩
          have hu₁_idem : u₁ * u₁ = u₁ := by
            have hsub : u₁ * u₁ - u₁ = u * (x ^ 2 - x) := by
              change (u * x) * (u * x) - u * x = u * (x ^ 2 - x)
              rw [mul_mul_mul_comm u x u x, hu, ← sq, ← mul_sub]
            rw [← sub_eq_zero, hsub, hr]
            calc u * ((1 - u) * r) = (u - u * u) * r := by rw [← mul_assoc, mul_sub, mul_one]
              _ = 0 := by rw [hu, sub_self, zero_mul]
          have hu₂_idem : u₂ * u₂ = u₂ := by
            have huu₁ : u * u₁ = u₁ := by change u * (u * x) = u * x; rw [← mul_assoc, hu]
            have hu₁u : u₁ * u = u₁ := by rw [mul_comm, huu₁]
            dsimp only [u₂]
            rw [sub_mul, mul_sub, mul_sub, hu, huu₁, hu₁u, hu₁_idem, sub_self, sub_zero]
          have hcard_lt : ∀ (w : A₀) (hw : u * w = w) (hkill : toBu (1 - w) ≠ 0),
              @Fintype.card (A₀ ⧸ Ideal.span {(p : A₀), 1 - w}) (finQ _) <
                Fintype.card Bu := by
            intro w hw hkill
            let IBw : Ideal A₀ := Ideal.span {(p : A₀), 1 - w}
            let Bw := A₀ ⧸ IBw
            let : Fintype Bw := finQ IBw
            have hle : IBu ≤ IBw := by
              rw [Ideal.span_le]
              intro a ha
              rcases Set.mem_insert_iff.mp ha with rfl | ha'
              · exact Ideal.subset_span (Set.mem_insert _ _)
              · rw [Set.mem_singleton_iff.mp ha']
                have h1u : 1 - u = (1 - u) * (1 - w) := by
                  calc 1 - u = 1 - u - w + u * w := by rw [hw]; ring
                    _ = (1 - u) * (1 - w) := by ring
                rw [h1u]
                exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
            let f : Bu →+* Bw := Ideal.Quotient.factor hle
            have hf_surj : Function.Surjective f := Ideal.Quotient.factor_surjective hle
            have hf_kill : f (toBu (1 - w)) = 0 := by
              change Ideal.Quotient.factor hle (Ideal.Quotient.mk IBu (1 - w)) = 0
              rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
            let g : Bw → Bu := Function.surjInv hf_surj
            have hg_inj : Function.Injective g := (Function.rightInverse_surjInv hf_surj).injective
            let z : Bu := if toBu (1 - w) = g 0 then 0 else toBu (1 - w)
            have hz_nmem : z ∉ Finset.univ.image g := by
              intro hz
              rw [Finset.mem_image] at hz
              rcases hz with ⟨y, _, hy⟩
              have hy0 : y = 0 := by
                have := congr_arg f hy
                rw [Function.surjInv_eq hf_surj] at this
                rw [this]
                dsimp only [z]
                split_ifs
                · exact map_zero f
                · exact hf_kill
              subst hy0
              dsimp only [z] at hy
              split_ifs at hy with hgx
              · exact hkill (hgx.trans hy)
              · exact hgx hy.symm
            have hss : Finset.univ.image g ⊂ (Finset.univ : Finset Bu) :=
              Finset.ssubset_univ_iff.mpr (fun heq => hz_nmem (heq ▸ Finset.mem_univ z))
            calc Fintype.card Bw = (Finset.univ : Finset Bw).card := rfl
              _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
              _ < (Finset.univ : Finset Bu).card := Finset.card_lt_card hss
              _ = Fintype.card Bu := rfl
          have htoBu_u : toBu u = 1 := by
            change qAB (qA u) = 1
            have : qA u = 1 := by
              have h1u : qA (1 - u) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
              rw [map_sub, map_one, sub_eq_zero] at h1u
              exact h1u.symm
            rw [this, map_one]
          have htoBu_u₁ : toBu u₁ = ē := by
            change qAB (qA (u * x)) = ē
            rw [map_mul, map_mul, show qAB (qA u) = 1 from htoBu_u, one_mul, hx, hqAB_e]
          have htoBu_u₂ : toBu u₂ = 1 - ē := by
            change toBu (u - u₁) = 1 - ē
            rw [map_sub, htoBu_u, htoBu_u₁]
          have hlt₁ : @Fintype.card (A₀ ⧸ Ideal.span {(p : A₀), 1 - u₁}) (finQ _) < n := by
            refine lt_of_lt_of_le (hcard_lt u₁ ?_ ?_) hcard
            · change u * (u * x) = u * x; rw [← mul_assoc, hu]
            · rw [map_sub, map_one, htoBu_u₁]
              exact sub_ne_zero.mpr hē_ne1.symm
          have hlt₂ : @Fintype.card (A₀ ⧸ Ideal.span {(p : A₀), 1 - u₂}) (finQ _) < n := by
            refine lt_of_lt_of_le (hcard_lt u₂ ?_ ?_) hcard
            · change u * (u - u * x) = u - u * x; rw [mul_sub, hu, ← mul_assoc, hu]
            · rw [map_sub, map_one, htoBu_u₂, sub_sub_cancel]
              exact hē_ne0
          have ih₁ := ih _ hlt₁ u₁ hu₁_idem le_rfl
          have ih₂ := ih _ hlt₂ u₂ hu₂_idem le_rfl
          have hu_split : u = u₁ + u₂ := by ring
          rw [hu_split, hP_u_add, LinearMap.add_comp, LinearMap.restrictScalars_add,
            LinearMap.comp_add, map_add, ih₁, ih₂, add_zero]
  have h1 := htrace_ind (@Fintype.card _ (finQ _)) 1 (mul_one 1) le_rfl
  simpa [hP_u_one] using h1

end ModPrimePowerVanishing

section IntTraceAndSplitting

private lemma int_trace_zero_of_ne_one
    (G : Type*) [Group G] [Fintype G]
    (m : ℕ)
    (e : (Fin m → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] (Fin m → MonoidAlgebra ℤ G))
    (he : e ∘ₗ e = e)
    (g : G) (hg : g ≠ 1) :
    let Tg : (Fin m → MonoidAlgebra ℤ G) →ₗ[ℤ] (Fin m → MonoidAlgebra ℤ G) :=
      { toFun := fun f i => MonoidAlgebra.single g (1 : ℤ) * f i
        map_add' := fun f₁ f₂ => by ext i; simp [mul_add]
        map_smul' := fun r f => by
          ext i
          simp only [RingHom.id_apply, Pi.smul_apply, Algebra.mul_smul_comm] }
    LinearMap.trace ℤ (Fin m → MonoidAlgebra ℤ G) (Tg ∘ₗ e.restrictScalars ℤ) = 0 := by
  classical
  intro Tg
  let t : ℤ := LinearMap.trace ℤ (Fin m → MonoidAlgebra ℤ G) (Tg ∘ₗ e.restrictScalars ℤ)
  let H : Subgroup G := Subgroup.zpowers g
  have : Fintype H := inferInstance
  let n : ℕ := orderOf g
  have hn_pos : 0 < n := orderOf_pos g
  have hn_gt1 : 1 < n :=
    Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hn_pos.ne', mt orderOf_eq_one_iff.mp hg⟩
  let p : ℕ := n.minFac
  have hp_prime : p.Prime := Nat.minFac_prime hn_gt1.ne'
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_dvd_n : p ∣ n := Nat.minFac_dvd n
  let k : ℕ := n.factorization p
  have hk_pos : 0 < k := hp_prime.factorization_pos_of_dvd hn_pos.ne' hp_dvd_n
  have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
  let m' : ℕ := n / p ^ k
  have hn_eq : p ^ k * m' = n := Nat.mul_div_cancel' hpk_dvd
  have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hn_pos hpk_dvd) (pow_pos hp_prime.pos k)
  have hm'_coprime : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp_prime hn_pos.ne'
  let Hp : Subgroup G := Subgroup.zpowers (g ^ m')
  let H' : Subgroup G := Subgroup.zpowers (g ^ (p ^ k))
  have hHp_comm : ∀ x y : Hp, x * y = y * x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [Subgroup.mem_zpowers_iff] at hx hy
    rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
    apply Subtype.ext
    change (g ^ m') ^ a * (g ^ m') ^ b = (g ^ m') ^ b * (g ^ m') ^ a
    rw [← zpow_add, ← zpow_add, add_comm]
  have hH'_comm : ∀ x y : H', x * y = y * x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [Subgroup.mem_zpowers_iff] at hx hy
    rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
    apply Subtype.ext
    change (g ^ (p ^ k)) ^ a * (g ^ (p ^ k)) ^ b = (g ^ (p ^ k)) ^ b * (g ^ (p ^ k)) ^ a
    rw [← zpow_add, ← zpow_add, add_comm]
  let cHp : CommGroup Hp := { (inferInstance : Group Hp) with mul_comm := hHp_comm }
  let cH' : CommGroup H' := { (inferInstance : Group H') with mul_comm := hH'_comm }
  have hHp_pow : ∀ x : Hp, x ^ (p ^ k) = 1 := by
    rintro ⟨x, hx⟩
    rw [Subgroup.mem_zpowers_iff] at hx
    rcases hx with ⟨a, rfl⟩
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow, Subgroup.coe_one]
    rw [← zpow_natCast, ← zpow_mul, mul_comm a ((p ^ k : ℕ) : ℤ), zpow_mul, zpow_natCast, ← pow_mul,
      mul_comm m' (p ^ k), hn_eq, pow_orderOf_eq_one, one_zpow]
  have hH'_card : Fintype.card H' = m' := by
    rw [Fintype.card_zpowers, orderOf_pow g]
    have hgcd : Nat.gcd n (p ^ k) = p ^ k := Nat.gcd_eq_right hpk_dvd
    rw [hgcd]
  have hH'_coprime : ¬ p ∣ Fintype.card H' := by
    rw [hH'_card]; exact hm'_coprime
  have hHp_card : Fintype.card Hp = p ^ k := by
    rw [Fintype.card_zpowers, orderOf_pow g]
    have hgcd : Nat.gcd n m' = m' := Nat.gcd_eq_right ⟨p ^ k, by rw [mul_comm, hn_eq]⟩
    change n / Nat.gcd n m' = p ^ k
    rw [hgcd, ← hn_eq, Nat.mul_div_cancel _ hm'_pos]
  have hcomm_gen : ∀ x ∈ Hp, ∀ y ∈ H', x * y = y * x := by
    intro x hx y hy
    rw [Subgroup.mem_zpowers_iff] at hx hy
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add, add_comm]
  have hHp_le_H : Hp ≤ H := by
    rw [Subgroup.zpowers_le]; exact Subgroup.pow_mem H (Subgroup.mem_zpowers g) m'
  have hH'_le_H : H' ≤ H := by
    rw [Subgroup.zpowers_le]; exact Subgroup.pow_mem H (Subgroup.mem_zpowers g) (p ^ k)
  let φH : Hp × H' →* H :=
    { toFun := fun p₀ => ⟨p₀.1.1 * p₀.2.1, H.mul_mem (hHp_le_H p₀.1.2) (hH'_le_H p₀.2.2)⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by
        apply Subtype.ext
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
        have hc := hcomm_gen b.1.1 b.1.2 a.2.1 a.2.2
        calc (a.1.1 * b.1.1) * (a.2.1 * b.2.1) = a.1.1 * (b.1.1 * a.2.1) * b.2.1 := by group
          _ = a.1.1 * (a.2.1 * b.1.1) * b.2.1 := by rw [hc]
          _ = (a.1.1 * a.2.1) * (b.1.1 * b.2.1) := by group }
  have hφH_surj : Function.Surjective φH := by
    have hcop : Nat.Coprime (p ^ k) m' :=
      Nat.Coprime.pow_left k (hp_prime.coprime_iff_not_dvd.mpr hm'_coprime)
    have hbez := Nat.gcd_eq_gcd_ab (p ^ k) m'
    rw [hcop] at hbez
    let u : ℤ := Nat.gcdA (p ^ k) m'
    let v : ℤ := Nat.gcdB (p ^ k) m'
    rintro ⟨h, hh⟩
    rw [Subgroup.mem_zpowers_iff] at hh
    rcases hh with ⟨c, rfl⟩
    refine ⟨(⟨(g ^ m') ^ (c * v), Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _⟩,
      ⟨(g ^ (p ^ k)) ^ (c * u), Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _⟩), ?_⟩
    apply Subtype.ext
    change (g ^ m') ^ (c * v) * (g ^ (p ^ k)) ^ (c * u) = g ^ c
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 1
    have h1 : (1 : ℤ) = (p ^ k : ℕ) * u + (m' : ℕ) * v := by exact_mod_cast hbez
    calc (m' : ℤ) * (c * v) + ((p ^ k : ℕ) : ℤ) * (c * u)
        = c * ((p ^ k : ℕ) * u + (m' : ℕ) * v) := by ring
      _ = c * 1 := by rw [← h1]
      _ = c := mul_one c
  have hφH_bij : Function.Bijective φH := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨hφH_surj, ?_⟩
    rw [Fintype.card_prod, hHp_card, hH'_card, hn_eq, ← Nat.card_eq_fintype_card,
      Nat.card_zpowers]
  let eH : H ≃* Hp × H' := (MulEquiv.ofBijective φH hφH_bij).symm
  let g_pair := eH ⟨g, Subgroup.mem_zpowers g⟩
  let gp : Hp := g_pair.1
  let g' : H' := g_pair.2
  have hgp_ne1 : gp ≠ 1 := by
    intro h1
    have hg_eq : (⟨g, Subgroup.mem_zpowers g⟩ : H) = φH (1, g') := by
      have hpair : (1, g') = eH ⟨g, Subgroup.mem_zpowers g⟩ := by
        ext <;> simp [g_pair, gp, g', h1]
      calc (⟨g, Subgroup.mem_zpowers g⟩ : H)
          = φH (eH ⟨g, Subgroup.mem_zpowers g⟩) :=
              ((MulEquiv.ofBijective φH hφH_bij).apply_symm_apply _).symm
        _ = φH (1, g') := by rw [← hpair]
    have hg_in_H' : g ∈ H' := by
      have hval := congr_arg Subtype.val hg_eq
      change g = (1 : Hp).1 * g'.1 at hval
      rw [OneMemClass.coe_one, one_mul] at hval
      rw [hval]
      exact g'.2
    have hpow_m' : g ^ m' = 1 := by
      rw [Subgroup.mem_zpowers_iff] at hg_in_H'
      rcases hg_in_H' with ⟨a, ha⟩
      calc g ^ m' = ((g ^ (p ^ k)) ^ a) ^ m' := by rw [ha]
        _ = (g ^ (p ^ k * m')) ^ a := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm a, zpow_mul, zpow_natCast, ← pow_mul]
        _ = (g ^ n) ^ a := by rw [hn_eq]
        _ = 1 := by rw [pow_orderOf_eq_one, one_zpow]
    have hdvd_m' : n ∣ m' := orderOf_dvd_of_pow_eq_one hpow_m'
    have hle : n ≤ m' := Nat.le_of_dvd hm'_pos hdvd_m'
    have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp_prime.one_lt hk_pos.ne'
    have hlt : m' < n := by
      rw [← hn_eq]
      exact lt_mul_of_one_lt_left hm'_pos hpk_gt1
    omega
  -- Right coset equivalence G ≃ (Hp × H') × Q
  let rightRel : Setoid G :=
    ⟨fun a b => a * b⁻¹ ∈ H,
     fun _ => by simp,
     fun h => by simpa using H.inv_mem h,
     fun {a b c} hab hbc => by
       have heq : a * c⁻¹ = (a * b⁻¹) * (b * c⁻¹) := by group
       rw [heq]; exact H.mul_mem hab hbc⟩
  let Q := Quotient rightRel
  have : Fintype Q := Fintype.ofFinite Q
  let rep : Q → G := fun q => Quotient.out q
  let splitG : G ≃ (Hp × H') × Q :=
    { toFun := fun x =>
        (eH ⟨x * (rep ⟦x⟧)⁻¹, Quotient.exact (Quotient.out_eq ⟦x⟧).symm⟩, ⟦x⟧)
      invFun := fun p₀ => (eH.symm p₀.1).1 * rep p₀.2
      left_inv := fun x => by
        change (eH.symm (eH ⟨x * (rep ⟦x⟧)⁻¹, _⟩)).1 * rep ⟦x⟧ = x
        rw [MulEquiv.symm_apply_apply]
        simp
      right_inv := fun ⟨⟨hp, h'⟩, q⟩ => by
        let h0 : H := eH.symm (hp, h')
        have hrel : rightRel (h0.1 * rep q) (rep q) := by
          change (h0.1 * rep q) * (rep q)⁻¹ ∈ H
          simp [h0.2]
        have hq : (⟦h0.1 * rep q⟧ : Q) = q := by
          rw [show (⟦h0.1 * rep q⟧ : Q) = ⟦rep q⟧ from Quotient.sound hrel]
          exact Quotient.out_eq q
        refine Prod.ext ?_ hq
        have hmem : (h0.1 * rep q) * (rep ⟦h0.1 * rep q⟧)⁻¹ = h0.1 := by
          rw [hq]; simp
        have hsub : (⟨(h0.1 * rep q) * (rep ⟦h0.1 * rep q⟧)⁻¹,
            Quotient.exact (Quotient.out_eq ⟦h0.1 * rep q⟧).symm⟩ : H) = h0 :=
          Subtype.ext hmem
        dsimp only
        rw [hsub]
        exact eH.apply_symm_apply (hp, h') }
  have hdvd_t : ∀ N : ℕ, 0 < N → (p ^ N : ℤ) ∣ t := by
    intro N hN_pos
    have : NeZero (p ^ N) := ⟨pow_ne_zero N hp_prime.ne_zero⟩
    let R₀ := ZMod (p ^ N)
    let toR₀ : ℤ →+* R₀ := Int.castRingHom R₀
    let toR₀_G : MonoidAlgebra ℤ G →+* MonoidAlgebra R₀ G := MonoidAlgebra.mapRingHom G toR₀
    let eR₀ : (Fin m → MonoidAlgebra R₀ G) →ₗ[MonoidAlgebra R₀ G] (Fin m → MonoidAlgebra R₀ G) :=
      { toFun := fun v j => ∑ i : Fin m, v i * toR₀_G (e (Pi.single i 1) j)
        map_add' := fun v₁ v₂ => by funext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun s v => by
          funext j
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_assoc] }
    have htoR₀_e : ∀ v : Fin m → MonoidAlgebra ℤ G,
        (fun j => toR₀_G (e v j)) = eR₀ (fun i => toR₀_G (v i)) := by
      intro v
      have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : MonoidAlgebra ℤ G) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      ext j
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, eR₀]
    have heR₀ : eR₀ ∘ₗ eR₀ = eR₀ := by
      apply LinearMap.ext; intro v
      have hsurj_G : Function.Surjective toR₀_G :=
        MonoidAlgebra.map_surjective _ ZMod.intCast_surjective
      choose w hw using fun i : Fin m => hsurj_G (v i)
      have hv : v = fun i => toR₀_G (w i) := funext fun i => (hw i).symm
      have hew : e (e w) = e w := LinearMap.congr_fun he w
      rw [hv]
      simp only [LinearMap.comp_apply, ← htoR₀_e, hew]
    let TgR₀ : (Fin m → MonoidAlgebra R₀ G) →ₗ[R₀] (Fin m → MonoidAlgebra R₀ G) :=
      { toFun := fun f i => MonoidAlgebra.single g (1 : R₀) * f i
        map_add' := fun f₁ f₂ => by funext i; simp [mul_add]
        map_smul' := fun r f => by
          funext i
          simp only [RingHom.id_apply, Pi.smul_apply, Algebra.mul_smul_comm] }
    -- Compare trace_ℤ and trace_R₀ via standard basis (Fin m × G)
    let equivMG : ∀ (R : Type) [CommRing R], (Fin m → MonoidAlgebra R G) ≃ₗ[R] (Fin m × G → R) :=
      fun R _ =>
        { toFun := fun f p₀ => (f p₀.1).coeff p₀.2
          invFun := fun c i =>
            MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun h => c (i, h)))
          left_inv := fun f => by ext i h; simp
          right_inv := fun c => by ext ⟨i, h⟩; simp
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    let bZ : Basis (Fin m × G) ℤ (Fin m → MonoidAlgebra ℤ G) :=
      (Pi.basisFun ℤ (Fin m × G)).map (equivMG ℤ).symm
    let bR₀ : Basis (Fin m × G) R₀ (Fin m → MonoidAlgebra R₀ G) :=
      (Pi.basisFun R₀ (Fin m × G)).map (equivMG R₀).symm
    have htoR₀_trace : toR₀ t = LinearMap.trace R₀ (Fin m → MonoidAlgebra R₀ G) (TgR₀ ∘ₗ eR₀.restrictScalars R₀) := by
      dsimp only [t]
      rw [LinearMap.trace_eq_matrix_trace ℤ bZ, LinearMap.trace_eq_matrix_trace R₀ bR₀,
        Matrix.trace, Matrix.trace, map_sum]
      refine Finset.sum_congr rfl fun ⟨i, h⟩ _ => ?_
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
      have hbZ_val : bZ (i, h) = Pi.single i (MonoidAlgebra.single h (1 : ℤ)) := by
        ext j x
        simp only [bZ, Basis.map_apply, Pi.basisFun_apply, equivMG]
        by_cases hj : j = i
        · subst hj; by_cases hx : x = h <;> simp [hx]
        · simp [hj]
      have hbR₀_val : bR₀ (i, h) = Pi.single i (MonoidAlgebra.single h (1 : R₀)) := by
        ext j x
        simp only [bR₀, Basis.map_apply, Pi.basisFun_apply, equivMG]
        by_cases hj : j = i
        · subst hj; by_cases hx : x = h <;> simp [hx]
        · simp [hj]
      have hcomm_toR₀ : ∀ j : Fin m,
          toR₀_G ((Tg (e (bZ (i, h)))) j) = (TgR₀ (eR₀ (bR₀ (i, h)))) j := by
        intro j
        rw [hbZ_val, hbR₀_val]
        simp only [Tg, TgR₀, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
        have h1 : toR₀_G (MonoidAlgebra.single g (1 : ℤ)) = MonoidAlgebra.single g (1 : R₀) := by
          simp [toR₀_G]
        rw [h1]
        congr 1
        have heq_in : (fun k => toR₀_G ((Pi.single i (MonoidAlgebra.single h (1 : ℤ)) :
            Fin m → MonoidAlgebra ℤ G) k)) =
            Pi.single i (MonoidAlgebra.single h (1 : R₀)) := by
          funext k; by_cases hk : k = i <;> simp [hk, toR₀_G]
        exact congr_fun ((htoR₀_e _).trans (congrArg eR₀ heq_in)) j
      change toR₀ ((Tg (e (bZ (i, h))) i).coeff h) = (TgR₀ (eR₀ (bR₀ (i, h))) i).coeff h
      have hrepr := congr_arg (fun f : MonoidAlgebra R₀ G => f.coeff h) (hcomm_toR₀ i)
      simpa [toR₀_G] using hrepr
    -- Reduce trace_R₀ to mod_prime_power_trace_zero
    let A₀ := MonoidAlgebra R₀ H'
    let S₀ := MonoidAlgebra A₀ Hp
    let ι := Fin m × Q
    let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let inclS : S₀ →+* MonoidAlgebra R₀ G :=
      (MonoidAlgebra.mapDomainRingHom R₀ H.subtype).comp
        ((MonoidAlgebra.mapDomainRingEquiv R₀ eH.symm).toRingHom.comp
          MonoidAlgebra.curryRingEquiv.symm.toRingHom)
    have hsum_hp : ∀ (f' : Hp → A₀) (hp : Hp),
        (∑ hp₁ : Hp, MonoidAlgebra.single hp₁ (f' hp₁)).coeff hp = f' hp := by
      intro f' hp
      rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finset.sum_eq_single hp]
      · simp
      · intro y _ hy; exact Finsupp.single_eq_of_ne hy.symm
      · intro hmem; exact absurd (Finset.mem_univ hp) hmem
    have hsum_h' : ∀ (g'₀ : H' → R₀) (h' : H'),
        (∑ h'₁ : H', MonoidAlgebra.single h'₁ (g'₀ h'₁)).coeff h' = g'₀ h' := by
      intro g'₀ h'
      rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finset.sum_eq_single h']
      · simp
      · intro y _ hy; exact Finsupp.single_eq_of_ne hy.symm
      · intro hmem; exact absurd (Finset.mem_univ h') hmem
    have hsum_G : ∀ (c₀ : G → R₀) (y : G),
        (∑ z : G, MonoidAlgebra.single z (c₀ z)).coeff y = c₀ y := by
      intro c₀ y
      rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finset.sum_eq_single y]
      · simp
      · intro z _ hz; exact Finsupp.single_eq_of_ne hz.symm
      · intro hmem; exact absurd (Finset.mem_univ y) hmem
    let Φ_mod : (Fin m → MonoidAlgebra R₀ G) ≃ₗ[R₀] (Fin (Fintype.card ι) → S₀) :=
      { toFun := fun f k =>
          let iq := eι.symm k
          ∑ hp : Hp, MonoidAlgebra.single hp
            (∑ h' : H', MonoidAlgebra.single h' ((f iq.1).coeff ((eH.symm (hp, h')).1 * rep iq.2)))
        invFun := fun w i =>
          ∑ x : G,
            MonoidAlgebra.single x
              (((w (eι (i, (splitG x).2))).coeff (splitG x).1.1).coeff (splitG x).1.2)
        left_inv := fun f => by
          ext i x
          rw [hsum_G, hsum_hp, hsum_h']
          simp only [eι.symm_apply_apply, Prod.mk.eta]
          have hmul : (eH.symm (splitG x).1).1 * rep (splitG x).2 = x := splitG.left_inv x
          rw [hmul]
        right_inv := fun w => by
          ext k hp h'
          rw [hsum_hp, hsum_h', hsum_G]
          let iq := eι.symm k
          let x₀ : G := (eH.symm (hp, h')).1 * rep iq.2
          have hsp : splitG x₀ = ((hp, h'), iq.2) := splitG.apply_symm_apply ((hp, h'), iq.2)
          change ((w (eι (iq.1, (splitG x₀).2))).coeff (splitG x₀).1.1).coeff (splitG x₀).1.2 = _
          rw [hsp]
          simp [iq]
        map_add' := fun f₁ f₂ => by
          ext k hp h'
          have h2 : ∀ a b : S₀, ((a + b).coeff hp).coeff h' =
              (a.coeff hp).coeff h' + (b.coeff hp).coeff h' := by
            intro a b
            dsimp only [S₀, A₀]
            rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_add,
              Finsupp.add_apply]
          change ((∑ hp₁ : Hp, MonoidAlgebra.single hp₁ (∑ h'₁ : H', MonoidAlgebra.single h'₁
              ((f₁ (eι.symm k).1 + f₂ (eι.symm k).1).coeff ((eH.symm (hp₁, h'₁)).1 * rep (eι.symm k).2)))).coeff hp).coeff h' =
            (((∑ hp₁ : Hp, MonoidAlgebra.single hp₁ (∑ h'₁ : H', MonoidAlgebra.single h'₁
                ((f₁ (eι.symm k).1).coeff ((eH.symm (hp₁, h'₁)).1 * rep (eι.symm k).2)))) +
              (∑ hp₁ : Hp, MonoidAlgebra.single hp₁ (∑ h'₁ : H', MonoidAlgebra.single h'₁
                ((f₂ (eι.symm k).1).coeff ((eH.symm (hp₁, h'₁)).1 * rep (eι.symm k).2))))).coeff hp).coeff h'
          rw [h2, hsum_hp, hsum_hp, hsum_hp, hsum_h', hsum_h', hsum_h']
          rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]
        map_smul' := fun r f => by
          ext k hp h'
          simp only [RingHom.id_apply, Pi.smul_apply, Algebra.smul_def,
            MonoidAlgebra.coe_algebraMap, Function.comp_apply]
          rw [← Algebra.smul_def]
          dsimp only [S₀, A₀]
          simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, Finsupp.single_apply] }
    have hΦ_smul : ∀ (s : S₀) (f : Fin m → MonoidAlgebra R₀ G),
        Φ_mod (fun i => inclS s * f i) = fun k => s * Φ_mod f k := by
      have hsingle : ∀ (hp₁ : Hp) (h'₁ : H') (r : R₀) (f : Fin m → MonoidAlgebra R₀ G),
          Φ_mod (fun i => MonoidAlgebra.single (eH.symm (hp₁, h'₁)).1 r * f i) =
            fun k => MonoidAlgebra.single hp₁ (MonoidAlgebra.single h'₁ r) * Φ_mod f k := by
        intro hp₁ h'₁ r f
        ext k hp h'
        let iq := eι.symm k
        have hlhs : ((Φ_mod (fun i => MonoidAlgebra.single (eH.symm (hp₁, h'₁)).1 r * f i) k).coeff hp).coeff h' =
            r * (f iq.1).coeff ((eH.symm (hp₁⁻¹ * hp, h'₁⁻¹ * h')).1 * rep iq.2) := by
          dsimp only [Φ_mod, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hsum_hp, hsum_h']
          rw [MonoidAlgebra.coeff_single_mul_apply]
          have heH_mul : (eH.symm (hp₁, h'₁))⁻¹ * eH.symm (hp, h') =
              eH.symm (hp₁⁻¹ * hp, h'₁⁻¹ * h') := by
            rw [← map_inv, ← map_mul]
            rfl
          have hval : ((eH.symm (hp₁, h'₁)).1)⁻¹ * ((eH.symm (hp, h')).1 * rep iq.2) =
              (eH.symm (hp₁⁻¹ * hp, h'₁⁻¹ * h')).1 * rep iq.2 := by
            rw [← mul_assoc, ← Subgroup.coe_inv, ← Subgroup.coe_mul, heH_mul]
          rw [hval]
        have hrhs : ((MonoidAlgebra.single hp₁ (MonoidAlgebra.single h'₁ r) * Φ_mod f k).coeff hp).coeff h' =
            r * (f iq.1).coeff ((eH.symm (hp₁⁻¹ * hp, h'₁⁻¹ * h')).1 * rep iq.2) := by
          rw [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_single_mul_apply]
          dsimp only [Φ_mod, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hsum_hp, hsum_h']
        exact hlhs.trans hrhs.symm
      have hsingle_incl : ∀ (hp₁ : Hp) (h'₁ : H') (r : R₀) (f : Fin m → MonoidAlgebra R₀ G),
          Φ_mod (fun i => inclS (MonoidAlgebra.single hp₁ (MonoidAlgebra.single h'₁ r)) * f i) =
            fun k => MonoidAlgebra.single hp₁ (MonoidAlgebra.single h'₁ r) * Φ_mod f k := by
        intro hp₁ h'₁ r f
        have hincl : inclS (MonoidAlgebra.single hp₁ (MonoidAlgebra.single h'₁ r)) =
            MonoidAlgebra.single (eH.symm (hp₁, h'₁)).1 r := by
          dsimp only [inclS, A₀, S₀]
          rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
            RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_coe,
            MonoidAlgebra.curryRingEquiv_symm_single]
          simp
        rw [hincl]
        exact hsingle hp₁ h'₁ r f
      intro s f
      have hs_sum : s = ∑ hp₁ : Hp, ∑ h'₁ : H',
          MonoidAlgebra.single hp₁ (MonoidAlgebra.single h'₁ ((s.coeff hp₁).coeff h'₁)) := by
        dsimp only [S₀, A₀]
        have h1 : s = ∑ hp₁ : Hp, MonoidAlgebra.single hp₁ (s.coeff hp₁) := by
          ext hp; simp [MonoidAlgebra.coeff_sum]
        conv_lhs => rw [h1]
        refine Finset.sum_congr rfl fun hp₁ _ => ?_
        have h2 : s.coeff hp₁ = ∑ h'₁ : H', MonoidAlgebra.single h'₁ ((s.coeff hp₁).coeff h'₁) := by
          ext h'; simp [MonoidAlgebra.coeff_sum]
        conv_lhs => rw [h2]
        ext hp h'
        simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
        by_cases h : hp₁ = hp
        · subst h
          simp
          try exact congr_arg (fun a : A₀ => a.coeff h') h2
        · simp [h]
      conv_lhs => rw [hs_sum]
      conv_rhs => rw [hs_sum]
      simp only [map_sum, Finset.sum_mul]
      have hfn_swap : (fun i : Fin m => ∑ hp₁ : Hp, ∑ h'₁ : H',
          inclS (MonoidAlgebra.single hp₁ (MonoidAlgebra.single h'₁ ((s.coeff hp₁).coeff h'₁))) * f i) =
          ∑ hp₁ : Hp, ∑ h'₁ : H', fun i : Fin m =>
            inclS (MonoidAlgebra.single hp₁ (MonoidAlgebra.single h'₁ ((s.coeff hp₁).coeff h'₁))) * f i := by
        funext i; simp
      rw [hfn_swap]
      simp only [map_sum]
      funext k
      simp only [Finset.sum_apply]
      refine Finset.sum_congr rfl fun hp₁ _ => ?_
      refine Finset.sum_congr rfl fun h'₁ _ => ?_
      exact congr_fun (hsingle_incl hp₁ h'₁ ((s.coeff hp₁).coeff h'₁) f) k
    let e_mod : (Fin (Fintype.card ι) → S₀) →ₗ[S₀] (Fin (Fintype.card ι) → S₀) :=
      { toFun := fun w => Φ_mod (eR₀ (Φ_mod.symm w))
        map_add' := fun w₁ w₂ => by simp [map_add]
        map_smul' := fun s w => by
          have heq : Φ_mod.symm (s • w) = fun i => inclS s * (Φ_mod.symm w) i := by
            apply Φ_mod.injective
            rw [Φ_mod.apply_symm_apply, hΦ_smul, Φ_mod.apply_symm_apply]
            rfl
          change Φ_mod (eR₀ (Φ_mod.symm (s • w))) = s • Φ_mod (eR₀ (Φ_mod.symm w))
          rw [heq]
          have heR₀_smul : eR₀ (fun i => inclS s * (Φ_mod.symm w) i) =
              fun i => inclS s * (eR₀ (Φ_mod.symm w)) i := by
            exact eR₀.map_smul (inclS s) (Φ_mod.symm w)
          rw [heR₀_smul, hΦ_smul]
          rfl }
    have he_mod : e_mod ∘ₗ e_mod = e_mod := by
      apply LinearMap.ext; intro w; funext k
      simp only [LinearMap.comp_apply, e_mod, LinearMap.coe_mk, AddHom.coe_mk,
        LinearEquiv.symm_apply_apply]
      have := LinearMap.congr_fun heR₀ (Φ_mod.symm w)
      simp only [LinearMap.comp_apply] at this
      rw [this]
    let T_mod : (Fin (Fintype.card ι) → S₀) →ₗ[R₀] (Fin (Fintype.card ι) → S₀) :=
      { toFun := fun f i => MonoidAlgebra.single gp (MonoidAlgebra.single g' (1 : R₀)) * f i
        map_add' := fun f₁ f₂ => by funext i; simp [mul_add]
        map_smul' := fun r f => by
          funext i
          simp only [RingHom.id_apply, Pi.smul_apply, Algebra.mul_smul_comm] }
    have hT_conj : Φ_mod.toLinearMap ∘ₗ TgR₀ = T_mod ∘ₗ Φ_mod.toLinearMap := by
      apply LinearMap.ext; intro f; funext k
      have hincl_g : inclS (MonoidAlgebra.single gp (MonoidAlgebra.single g' (1 : R₀))) =
          MonoidAlgebra.single g (1 : R₀) := by
        have hg_eq : (eH.symm (gp, g')).1 = g := by
          have := eH.symm_apply_apply ⟨g, Subgroup.mem_zpowers g⟩
          exact congr_arg Subtype.val this
        dsimp only [inclS, A₀, S₀]
        rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_coe,
          MonoidAlgebra.curryRingEquiv_symm_single]
        simp [hg_eq]
      have hsm := congr_fun (hΦ_smul (MonoidAlgebra.single gp (MonoidAlgebra.single g' (1 : R₀))) f) k
      simpa [T_mod, TgR₀, hincl_g] using hsm
    have htrace_conj : LinearMap.trace R₀ (Fin m → MonoidAlgebra R₀ G) (TgR₀ ∘ₗ eR₀.restrictScalars R₀) =
        LinearMap.trace R₀ (Fin (Fintype.card ι) → S₀) (T_mod ∘ₗ e_mod.restrictScalars R₀) := by
      have he_conj : Φ_mod.toLinearMap ∘ₗ eR₀.restrictScalars R₀ =
          e_mod.restrictScalars R₀ ∘ₗ Φ_mod.toLinearMap := by
        apply LinearMap.ext; intro f; funext k; simp [e_mod]
      calc LinearMap.trace R₀ _ (TgR₀ ∘ₗ eR₀.restrictScalars R₀)
          = LinearMap.trace R₀ _ (Φ_mod.toLinearMap ∘ₗ (TgR₀ ∘ₗ eR₀.restrictScalars R₀) ∘ₗ Φ_mod.symm.toLinearMap) := by
              rw [← LinearMap.trace_conj' (TgR₀ ∘ₗ eR₀.restrictScalars R₀) Φ_mod]
              rfl
        _ = LinearMap.trace R₀ _ (T_mod ∘ₗ e_mod.restrictScalars R₀) := by
              congr 1
              apply LinearMap.ext; intro f; funext k
              have h1 := LinearMap.congr_fun hT_conj (eR₀ (Φ_mod.symm f))
              simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
                LinearEquiv.coe_coe] at h1 ⊢
              exact congr_fun h1 k
    have htrace0 : LinearMap.trace R₀ (Fin (Fintype.card ι) → S₀) (T_mod ∘ₗ e_mod.restrictScalars R₀) = 0 :=
      @mod_prime_power_trace_zero p N inferInstance hN_pos Hp H' cHp inferInstance cH' inferInstance
        k hHp_pow hH'_coprime gp hgp_ne1 g' (Fintype.card ι) e_mod he_mod
    have hcast0 : toR₀ t = 0 := htoR₀_trace.trans (htrace_conj.trans htrace0)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd t (p ^ N)).mp (by simpa [toR₀] using hcast0)
  -- From (p ^ N : ℤ) ∣ t for all N > 0, deduce t = 0
  have ht0 : t = 0 := by
    by_contra ht_ne
    have hlt : t.natAbs < p ^ (t.natAbs + 1) := by
      have h2 : t.natAbs < 2 ^ (t.natAbs + 1) := by
        have := Nat.lt_two_pow_self (n := t.natAbs)
        calc t.natAbs < 2 ^ t.natAbs := this
          _ ≤ 2 ^ (t.natAbs + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_left hp_prime.two_le _)
    have hdvd_nat : p ^ (t.natAbs + 1) ∣ t.natAbs :=
      Int.natCast_dvd.mp (hdvd_t (t.natAbs + 1) (Nat.succ_pos _))
    have hpos : 0 < t.natAbs := Int.natAbs_pos.mpr ht_ne
    exact absurd (Nat.le_of_dvd hpos hdvd_nat) (not_le_of_gt hlt)
  exact ht0

end IntTraceAndSplitting

section FDRepCharUniqueness

private lemma trace_prod_eq {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [Module.Free R M₁] [Module.Finite R M₁]
    [AddCommGroup M₂] [Module R M₂] [Module.Free R M₂] [Module.Finite R M₂]
    (f₁ : M₁ →ₗ[R] M₁) (f₂ : M₂ →ₗ[R] M₂) :
    LinearMap.trace R (M₁ × M₂) (LinearMap.prodMap f₁ f₂) =
      LinearMap.trace R M₁ f₁ + LinearMap.trace R M₂ f₂ := by
  classical
  let b₁ := Module.Free.chooseBasis R M₁
  let b₂ := Module.Free.chooseBasis R M₂
  let b := b₁.prod b₂
  rw [LinearMap.trace_eq_matrix_trace R b, LinearMap.trace_eq_matrix_trace R b₁,
    LinearMap.trace_eq_matrix_trace R b₂, Matrix.trace, Matrix.trace, Matrix.trace,
    Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [b, LinearMap.toMatrix_apply, Basis.prod_apply, Basis.prod_repr_inl]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [b, LinearMap.toMatrix_apply, Basis.prod_apply, Basis.prod_repr_inr]

private noncomputable def modRep {G : Type*} [Group G]
    (V : Type*) [AddCommGroup V] [Module (MonoidAlgebra ℚ G) V]
    [Module ℚ V] [IsScalarTower ℚ (MonoidAlgebra ℚ G) V] : Representation ℚ G V where
  toFun g := MonoidAlgebra.GroupSMul.linearMap ℚ V g
  map_one' := by
    ext v
    simp [MonoidAlgebra.GroupSMul.linearMap, ← MonoidAlgebra.one_def]
  map_mul' g h := by
    ext v
    change MonoidAlgebra.single (g * h) (1 : ℚ) • v =
      MonoidAlgebra.single g (1 : ℚ) • (MonoidAlgebra.single h (1 : ℚ) • v)
    rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]

private lemma modRep_char_eq_of_equiv {G : Type*} [Group G]
    {V W : Type} [AddCommGroup V] [Module (MonoidAlgebra ℚ G) V] [Module ℚ V]
    [IsScalarTower ℚ (MonoidAlgebra ℚ G) V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module (MonoidAlgebra ℚ G) W] [Module ℚ W]
    [IsScalarTower ℚ (MonoidAlgebra ℚ G) W] [FiniteDimensional ℚ W]
    (e : V ≃ₗ[MonoidAlgebra ℚ G] W) (g : G) :
    LinearMap.trace ℚ V (modRep V g) = LinearMap.trace ℚ W (modRep W g) := by
  let eQ : V ≃ₗ[ℚ] W := e.restrictScalars ℚ
  rw [← LinearMap.trace_conj' (modRep V g) eQ]
  congr 1
  ext w
  rw [LinearEquiv.conj_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  change e (MonoidAlgebra.single g (1 : ℚ) • e.symm w) = MonoidAlgebra.single g (1 : ℚ) • w
  rw [e.map_smul, e.apply_symm_apply]

private lemma char_eq_implies_linearEquiv
    (G : Type*) [Group G] [Fintype G] :
    ∀ (d : ℕ) (V W : Type) [AddCommGroup V] [Module (MonoidAlgebra ℚ G) V]
      [Module ℚ V] [IsScalarTower ℚ (MonoidAlgebra ℚ G) V] [FiniteDimensional ℚ V]
      [AddCommGroup W] [Module (MonoidAlgebra ℚ G) W]
      [Module ℚ W] [IsScalarTower ℚ (MonoidAlgebra ℚ G) W] [FiniteDimensional ℚ W],
      Module.finrank ℚ V = d →
      (∀ g : G, LinearMap.trace ℚ V (modRep V g) = LinearMap.trace ℚ W (modRep W g)) →
      Nonempty (V ≃ₗ[MonoidAlgebra ℚ G] W) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V W _ _ _ _ _ _ _ _ _ _ hdim hchar
    have : NeZero (Nat.card G : ℚ) := by
      rw [Nat.card_eq_fintype_card]; exact ⟨Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩
    have : Invertible (Nat.card G : ℚ) := invertibleOfNonzero (NeZero.ne _)
    have hdimW : Module.finrank ℚ W = d := by
      have h1 := hchar 1
      simp only [map_one, LinearMap.trace_one] at h1
      have hfin : (Module.finrank ℚ V : ℚ) = (Module.finrank ℚ W : ℚ) := h1
      exact (Nat.cast_injective hfin).symm.trans hdim
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      have : Subsingleton W := Module.finrank_zero_iff.mp hdimW
      exact ⟨0⟩
    · have : Nontrivial V := Module.finrank_pos_iff.mp (hdim ▸ hd_pos)
      have hex_min : ∃ k : ℕ, ∃ S : Submodule (MonoidAlgebra ℚ G) V, S ≠ ⊥ ∧ Module.finrank ℚ S = k :=
        ⟨Module.finrank ℚ V, ⊤, top_ne_bot, finrank_top ℚ V⟩
      let k₀ := Nat.find hex_min
      obtain ⟨S, hS_ne_bot, hS_dim⟩ := Nat.find_spec hex_min
      have : FiniteDimensional ℚ S :=
        Module.Finite.of_injective (S.restrictScalars ℚ).subtype Subtype.val_injective
      have hS_min : ∀ T : Submodule (MonoidAlgebra ℚ G) V, T ≤ S → T ≠ ⊥ → T = S := by
        intro T hTS hT_ne_bot
        have hle : Module.finrank ℚ (T.restrictScalars ℚ) ≤ Module.finrank ℚ (S.restrictScalars ℚ) :=
          Submodule.finrank_mono (R := ℚ) (M := V) hTS
        have hge : k₀ ≤ Module.finrank ℚ T := Nat.find_min' hex_min ⟨T, hT_ne_bot, rfl⟩
        have heq_dim : Module.finrank ℚ (T.restrictScalars ℚ) = Module.finrank ℚ (S.restrictScalars ℚ) := by
          have hk₀ : Module.finrank ℚ (S.restrictScalars ℚ) = k₀ := hS_dim
          have hT' : Module.finrank ℚ (T.restrictScalars ℚ) = Module.finrank ℚ T := rfl
          omega
        have hT_eq_S : T.restrictScalars ℚ = S.restrictScalars ℚ :=
          Submodule.eq_of_le_of_finrank_eq hTS heq_dim
        ext x; exact SetLike.ext_iff.mp hT_eq_S x
      have hS_pos : 0 < k₀ := by
        change 0 < Nat.find hex_min
        rw [← hS_dim]
        have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS_ne_bot
        exact Module.finrank_pos
      let : Module ℚ S := inferInstance
      have : IsScalarTower ℚ (MonoidAlgebra ℚ G) S :=
        ⟨fun q a ⟨x, hx⟩ => Subtype.ext (smul_assoc q a x)⟩
      let S_rep : FDRep ℚ G := FDRep.of (modRep (S : Type))
      let V_rep : FDRep ℚ G := FDRep.of (modRep V)
      let W_rep : FDRep ℚ G := FDRep.of (modRep W)
      have hchar_VW : V_rep.character = W_rep.character := by
        ext g
        simp only [FDRep.character]
        exact hchar g
      have hfin_hom : Module.finrank ℚ (S_rep ⟶ W_rep) = Module.finrank ℚ (S_rep ⟶ V_rep) := by
        have hW := FDRep.scalar_product_char_eq_finrank_equivariant S_rep W_rep
        have hV := FDRep.scalar_product_char_eq_finrank_equivariant S_rep V_rep
        apply Nat.cast_injective (R := ℚ)
        rw [← hW, ← hV, hchar_VW]
      let incl_hom : S_rep ⟶ V_rep :=
        { hom := FGModuleCat.ofHom (S.restrictScalars ℚ).subtype
          comm := fun g => by
            ext ⟨x, hx⟩
            rfl }
      have hincl_ne0 : incl_hom ≠ 0 := by
        intro h0
        have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS_ne_bot
        obtain ⟨⟨x, hx⟩, hx0⟩ := exists_ne (0 : S)
        have h0' := congr_arg (fun g : S_rep ⟶ V_rep => g.hom.hom.hom ⟨x, hx⟩) h0
        exact hx0 (Subtype.ext h0')
      have hhom_pos : 0 < Module.finrank ℚ (S_rep ⟶ W_rep) := by
        rw [hfin_hom]
        have : Nontrivial (S_rep ⟶ V_rep) := ⟨⟨incl_hom, 0, hincl_ne0⟩⟩
        exact Module.finrank_pos
      have : Nontrivial (S_rep ⟶ W_rep) := Module.finrank_pos_iff.mp hhom_pos
      obtain ⟨f, hf_ne0⟩ := exists_ne (0 : S_rep ⟶ W_rep)
      let f_lin : S →ₗ[MonoidAlgebra ℚ G] W :=
        { toFun := fun x => f.hom.hom.hom x
          map_add' := fun x y => f.hom.hom.hom.map_add x y
          map_smul' := fun r x => by
            induction r using MonoidAlgebra.induction_linear with
            | zero => simp
            | add r₁ r₂ hr₁ hr₂ => simp [add_smul, hr₁, hr₂]
            | single g c =>
              have hsmul_q : MonoidAlgebra.single g c • x =
                  c • (MonoidAlgebra.single g (1 : ℚ) • x) := by
                rw [← smul_assoc]
                congr 1
                ext h; simp [MonoidAlgebra.coeff_single]
              have hsmul_qW : MonoidAlgebra.single g c • (f.hom.hom.hom x : W) =
                  c • (MonoidAlgebra.single g (1 : ℚ) • (f.hom.hom.hom x : W)) := by
                rw [← smul_assoc]
                congr 1
                ext h; simp [MonoidAlgebra.coeff_single]
              rw [hsmul_q, RingHom.id_apply, hsmul_qW, f.hom.hom.hom.map_smul]
              congr 1
              have hcomm := LinearMap.congr_fun
                (congr_arg (fun m => m.hom.hom) (f.comm g)) x
              simp only [FGModuleCat.hom_hom_comp, FDRep.hom_hom_action_ρ,
                LinearMap.comp_apply] at hcomm
              exact hcomm }
      have hf_lin_ne0 : f_lin ≠ 0 := by
        intro h0; apply hf_ne0
        ext ⟨x, hx⟩; exact LinearMap.congr_fun h0 ⟨x, hx⟩
      have hf_inj : Function.Injective f_lin := by
        rw [← LinearMap.ker_eq_bot]
        by_contra hker_ne_bot
        let T : Submodule (MonoidAlgebra ℚ G) V := Submodule.map S.subtype (LinearMap.ker f_lin)
        have hTS : T ≤ S := by
          rintro x ⟨y, _, rfl⟩; exact y.2
        have hT_ne_bot : T ≠ ⊥ := by
          intro hbot
          apply hker_ne_bot
          rw [eq_bot_iff]
          rintro ⟨x, hx⟩ hx_ker
          have : (x : V) ∈ T := ⟨⟨x, hx⟩, hx_ker, rfl⟩
          rw [hbot, Submodule.mem_bot] at this
          exact Subtype.ext this
        have hT_eq_S := hS_min T hTS hT_ne_bot
        apply hf_lin_ne0
        ext ⟨x, hx⟩
        have hxT : x ∈ T := hT_eq_S.symm ▸ hx
        rcases hxT with ⟨⟨y, hy⟩, hy_ker, hyx⟩
        have heq : (⟨x, hx⟩ : S) = ⟨y, hy⟩ := Subtype.ext hyx.symm
        rw [heq]
        exact LinearMap.mem_ker.mp hy_ker
      let S' : Submodule (MonoidAlgebra ℚ G) W := LinearMap.range f_lin
      let eSS' : S ≃ₗ[MonoidAlgebra ℚ G] S' := LinearEquiv.ofInjective f_lin hf_inj
      obtain ⟨V', hSV'⟩ := MonoidAlgebra.Submodule.exists_isCompl (k := ℚ) (G := G) S
      obtain ⟨W', hS'W'⟩ := MonoidAlgebra.Submodule.exists_isCompl (k := ℚ) (G := G) S'
      let : Module ℚ V' := inferInstance
      have : IsScalarTower ℚ (MonoidAlgebra ℚ G) V' :=
        ⟨fun q a ⟨x, hx⟩ => Subtype.ext (smul_assoc q a x)⟩
      let : Module ℚ W' := inferInstance
      have : IsScalarTower ℚ (MonoidAlgebra ℚ G) W' :=
        ⟨fun q a ⟨x, hx⟩ => Subtype.ext (smul_assoc q a x)⟩
      have : FiniteDimensional ℚ S' :=
        Module.Finite.of_injective (S'.restrictScalars ℚ).subtype Subtype.val_injective
      have : FiniteDimensional ℚ V' :=
        Module.Finite.of_injective (V'.restrictScalars ℚ).subtype Subtype.val_injective
      have : FiniteDimensional ℚ W' :=
        Module.Finite.of_injective (W'.restrictScalars ℚ).subtype Subtype.val_injective
      let eV : (S × V') ≃ₗ[MonoidAlgebra ℚ G] V := Submodule.prodEquivOfIsCompl S V' hSV'
      let eW : (S' × W') ≃ₗ[MonoidAlgebra ℚ G] W := Submodule.prodEquivOfIsCompl S' W' hS'W'
      let eVQ : (S × V') ≃ₗ[ℚ] V := eV.restrictScalars ℚ
      let eWQ : (S' × W') ≃ₗ[ℚ] W := eW.restrictScalars ℚ
      have hchar_V'W' : ∀ g : G,
          LinearMap.trace ℚ V' (modRep V' g) = LinearMap.trace ℚ W' (modRep W' g) := by
        intro g
        have hV_split : LinearMap.trace ℚ V (modRep V g) =
            LinearMap.trace ℚ S (modRep S g) + LinearMap.trace ℚ V' (modRep V' g) := by
          rw [← trace_prod_eq (modRep S g) (modRep V' g)]
          rw [← LinearMap.trace_conj' (LinearMap.prodMap (modRep S g) (modRep V' g)) eVQ]
          congr 1
          ext v
          obtain ⟨⟨s, v'⟩, rfl⟩ := eVQ.surjective v
          have hsymm : eVQ.symm (eVQ (s, v')) = (s, v') := eVQ.symm_apply_apply (s, v')
          rw [LinearEquiv.conj_apply]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm, LinearMap.prodMap_apply]
          symm
          change eV (MonoidAlgebra.single g (1 : ℚ) • s, MonoidAlgebra.single g (1 : ℚ) • v') =
            MonoidAlgebra.single g (1 : ℚ) • eV (s, v')
          exact eV.map_smul (MonoidAlgebra.single g (1 : ℚ)) (s, v')
        have hW_split : LinearMap.trace ℚ W (modRep W g) =
            LinearMap.trace ℚ S' (modRep S' g) + LinearMap.trace ℚ W' (modRep W' g) := by
          rw [← trace_prod_eq (modRep S' g) (modRep W' g)]
          rw [← LinearMap.trace_conj' (LinearMap.prodMap (modRep S' g) (modRep W' g)) eWQ]
          congr 1
          ext w
          obtain ⟨⟨s', w'⟩, rfl⟩ := eWQ.surjective w
          have hsymm : eWQ.symm (eWQ (s', w')) = (s', w') := eWQ.symm_apply_apply (s', w')
          rw [LinearEquiv.conj_apply]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm, LinearMap.prodMap_apply]
          symm
          change eW (MonoidAlgebra.single g (1 : ℚ) • s', MonoidAlgebra.single g (1 : ℚ) • w') =
            MonoidAlgebra.single g (1 : ℚ) • eW (s', w')
          exact eW.map_smul (MonoidAlgebra.single g (1 : ℚ)) (s', w')
        have hS_S' := modRep_char_eq_of_equiv eSS' g
        linarith [hchar g]
      have hdimV' : Module.finrank ℚ V' < d := by
        have hsum : Module.finrank ℚ S + Module.finrank ℚ V' = Module.finrank ℚ V := by
          rw [← Module.finrank_prod (R := ℚ), eVQ.finrank_eq]
        have hSk : Module.finrank ℚ S = k₀ := hS_dim
        omega
      obtain ⟨eV'W'⟩ := ih (Module.finrank ℚ V') hdimV' (V' : Type) (W' : Type) rfl hchar_V'W'
      exact ⟨eV.symm.trans ((LinearEquiv.prodCongr eSS' eV'W').trans eW)⟩

end FDRepCharUniqueness

section MainProof

private theorem main_proof :
    ∀ (G : Type*) [Group G] [Fintype G] (P : Type*) [AddCommGroup P]
      [Module (MonoidAlgebra ℤ G) P] [Module.Finite (MonoidAlgebra ℤ G) P]
      [Module.Projective (MonoidAlgebra ℤ G) P],
      Module.Free (MonoidAlgebra ℚ G) (OMA.S_mo_237783.rationalRep G P).asModule := by
  classical
  intro G _ _ P _ _ _ _
  -- Extract finite presentation P ≃ₗ[ℤ[G]] range e for idempotent e on Fin m → ℤ[G]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := MonoidAlgebra ℤ G) (M := P)
  let m := s.card
  let es : Fin m ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let π_P : (Fin m → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] P :=
    { toFun := fun v => ∑ i : Fin m, v i • (es i).1
      map_add' := fun v₁ v₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp [Finset.smul_sum, mul_smul] }
  have hπ_surj : Function.Surjective π_P := by
    intro p
    have hp : p ∈ Submodule.span (MonoidAlgebra ℤ G) (s : Set P) := by rw [hs]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · intro x hx
      refine ⟨Pi.single (es.symm ⟨x, hx⟩) 1, ?_⟩
      simp [π_P]
    · exact ⟨0, map_zero π_P⟩
    · rintro x y _ _ ⟨vx, rfl⟩ ⟨vy, rfl⟩; exact ⟨vx + vy, map_add π_P vx vy⟩
    · rintro r x _ ⟨vx, rfl⟩; exact ⟨r • vx, map_smul π_P r vx⟩
  obtain ⟨σ_P, hσ_P⟩ := Module.projective_lifting_property π_P LinearMap.id hπ_surj
  let e : (Fin m → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] (Fin m → MonoidAlgebra ℤ G) :=
    σ_P ∘ₗ π_P
  have he : e ∘ₗ e = e := by
    refine LinearMap.ext fun v => ?_
    simp only [e, LinearMap.comp_apply]
    have := LinearMap.congr_fun hσ_P (π_P v)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [this]
  -- Base-change to ℚ[G]
  let toQ : ℤ →+* ℚ := Int.castRingHom ℚ
  let toQ_G : MonoidAlgebra ℤ G →+* MonoidAlgebra ℚ G := MonoidAlgebra.mapRingHom G toQ
  let eQ : (Fin m → MonoidAlgebra ℚ G) →ₗ[MonoidAlgebra ℚ G] (Fin m → MonoidAlgebra ℚ G) :=
    { toFun := fun v j => ∑ i : Fin m, v i * toQ_G (e (Pi.single i 1) j)
      map_add' := fun v₁ v₂ => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        funext j
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc] }
  let M_Q := (OMA.S_mo_237783.rationalRep G P).asModule
  let eAs : M_Q ≃ₗ[ℚ] (ℚ ⊗[ℤ] P) := (OMA.S_mo_237783.rationalRep G P).asModuleEquiv
  have hsingle_smul_ten : ∀ (g : G) (q : ℚ) (p : P),
      (MonoidAlgebra.single g (1 : ℚ) : MonoidAlgebra ℚ G) • eAs.symm (q ⊗ₜ[ℤ] p) =
        eAs.symm (q ⊗ₜ[ℤ] ((MonoidAlgebra.single g (1 : ℤ) : MonoidAlgebra ℤ G) • p)) := by
    intro g q p
    rw [Representation.single_smul, one_smul]
    change eAs.symm ((OMA.S_mo_237783.rationalRep G P g) (q ⊗ₜ[ℤ] p)) = _
    congr 1
  have htoQ_smul_ten : ∀ (a : MonoidAlgebra ℤ G) (q : ℚ) (p : P),
      (toQ_G a) • eAs.symm (q ⊗ₜ[ℤ] p) = eAs.symm (q ⊗ₜ[ℤ] (a • p)) := by
    intro a q p
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [ha₁, ha₂, map_add, add_smul, TensorProduct.tmul_add]
    | single g z =>
      have hz : MonoidAlgebra.single g z = (z : ℤ) • MonoidAlgebra.single g (1 : ℤ) := by
        ext h; simp [MonoidAlgebra.coeff_single]
      have hzQ : toQ_G (MonoidAlgebra.single g z) =
          (z : ℚ) • MonoidAlgebra.single g (1 : ℚ) := by
        ext h; simp [toQ_G, MonoidAlgebra.coeff_single]
      rw [hzQ]
      conv_rhs => rw [hz]
      rw [smul_assoc, smul_assoc, hsingle_smul_ten]
      have hz_smul : (z : ℚ) • eAs.symm (q ⊗ₜ[ℤ] ((MonoidAlgebra.single g (1 : ℤ)) • p)) =
          eAs.symm (q ⊗ₜ[ℤ] ((z : ℤ) • (MonoidAlgebra.single g (1 : ℤ) • p))) := by
        rw [← eAs.symm.map_smul]
        congr 1
        rw [TensorProduct.smul_tmul', Int.cast_smul_eq_zsmul ℚ z q, TensorProduct.smul_tmul]
      exact hz_smul
  let π_Q : (Fin m → MonoidAlgebra ℚ G) →ₗ[MonoidAlgebra ℚ G] M_Q :=
    { toFun := fun v => ∑ i : Fin m, v i • eAs.symm (1 ⊗ₜ[ℤ] (es i).1)
      map_add' := fun v₁ v₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.smul_sum, mul_smul] }
  let σ_Z : P →ₗ[ℤ] (Fin m → MonoidAlgebra ℚ G) :=
    { toFun := fun p j => toQ_G ((σ_P p) j)
      map_add' := fun p₁ p₂ => by funext j; simp [map_add]
      map_smul' := fun z p => by
        funext j
        have hσz : σ_P (z • p) = z • σ_P p := map_zsmul σ_P z p
        change toQ_G ((σ_P (z • p)) j) = z • toQ_G ((σ_P p) j)
        rw [hσz]
        exact map_zsmul toQ_G z _ }
  let σ_Q_ten : (ℚ ⊗[ℤ] P) →ₗ[ℚ] (Fin m → MonoidAlgebra ℚ G) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun q => q • σ_Z
        map_add' := fun q₁ q₂ => by ext p j; simp [add_smul]
        map_smul' := fun q₁ q₂ => by ext p j; simp [mul_smul] }
  let σ_Q_lin : M_Q →ₗ[ℚ] (Fin m → MonoidAlgebra ℚ G) := σ_Q_ten.comp eAs.toLinearMap
  let σ_Q : M_Q →ₗ[MonoidAlgebra ℚ G] (Fin m → MonoidAlgebra ℚ G) :=
    { toFun := σ_Q_lin
      map_add' := σ_Q_lin.map_add
      map_smul' := fun r x => by
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add r₁ r₂ hr₁ hr₂ => simp [add_smul, hr₁, hr₂]
        | single g c =>
          have hsplit : MonoidAlgebra.single g c • x =
              c • (MonoidAlgebra.single g (1 : ℚ) • x) := by
            rw [← smul_assoc]
            congr 1
            ext h; simp [MonoidAlgebra.coeff_single]
          have hsplitF : MonoidAlgebra.single g c • σ_Q_lin x =
              c • (MonoidAlgebra.single g (1 : ℚ) • σ_Q_lin x) := by
            rw [← smul_assoc]
            congr 1
            ext h; simp [MonoidAlgebra.coeff_single]
          rw [hsplit, RingHom.id_apply, hsplitF, σ_Q_lin.map_smul]
          congr 1
          clear hsplit hsplitF
          obtain ⟨y, rfl⟩ := eAs.symm.surjective x
          induction y using TensorProduct.induction_on with
          | zero => simp
          | tmul q p =>
            rw [hsingle_smul_ten]
            funext j
            have hσq : ∀ p₀ : P, σ_Q_lin (eAs.symm (q ⊗ₜ[ℤ] p₀)) j = q • toQ_G ((σ_P p₀) j) :=
              fun _ => rfl
            rw [hσq (MonoidAlgebra.single g (1 : ℤ) • p)]
            change q • toQ_G ((σ_P ((MonoidAlgebra.single g (1 : ℤ)) • p)) j) =
              MonoidAlgebra.single g (1 : ℚ) * (σ_Q_lin (eAs.symm (q ⊗ₜ[ℤ] p)) j)
            rw [hσq p]
            have hσg : σ_P ((MonoidAlgebra.single g (1 : ℤ)) • p) =
                MonoidAlgebra.single g (1 : ℤ) • σ_P p := σ_P.map_smul _ p
            rw [hσg]
            have h1 : toQ_G ((MonoidAlgebra.single g (1 : ℤ) • σ_P p) j) =
                MonoidAlgebra.single g (1 : ℚ) * toQ_G (σ_P p j) := by
              change toQ_G (MonoidAlgebra.single g (1 : ℤ) * σ_P p j) = _
              rw [map_mul, MonoidAlgebra.mapRingHom_single, map_one]
            rw [h1, Algebra.smul_def, Algebra.smul_def, MonoidAlgebra.coe_algebraMap,
              Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, ← mul_assoc,
              MonoidAlgebra.single_one_comm, mul_assoc]
          | add y₁ y₂ hy₁ hy₂ =>
            rw [map_add, smul_add, map_add, map_add, smul_add, hy₁, hy₂] }
  have hπσ : π_Q ∘ₗ σ_Q = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := eAs.symm.surjective x
    change π_Q (σ_Q (eAs.symm y)) = eAs.symm y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul q p =>
      have hσ_val : σ_Q (eAs.symm (q ⊗ₜ[ℤ] p)) = fun j => q • toQ_G ((σ_P p) j) := rfl
      simp only [π_Q, LinearMap.coe_mk, AddHom.coe_mk, hσ_val]
      have hq : ∀ i : Fin m, (q • toQ_G ((σ_P p) i)) • eAs.symm (1 ⊗ₜ[ℤ] (es i).1) =
          q • (toQ_G ((σ_P p) i) • eAs.symm (1 ⊗ₜ[ℤ] (es i).1)) := fun i => by
        rw [← smul_assoc]
      simp only [hq, ← Finset.smul_sum]
      have hsum_i : ∑ i : Fin m, toQ_G ((σ_P p) i) • eAs.symm (1 ⊗ₜ[ℤ] (es i).1) =
          eAs.symm (1 ⊗ₜ[ℤ] p) := by
        simp only [htoQ_smul_ten, ← map_sum, ← TensorProduct.tmul_sum]
        have hp_eq : ∑ i : Fin m, (σ_P p) i • (es i).1 = p :=
          LinearMap.congr_fun hσ_P p
        rw [hp_eq]
      rw [hsum_i, ← eAs.symm.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, map_add, map_add, hy₁, hy₂]
  have hσπ : σ_Q ∘ₗ π_Q = eQ := by
    refine LinearMap.ext fun v => funext fun j => ?_
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : MonoidAlgebra ℚ G) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [LinearMap.comp_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hπ1 : π_Q (Pi.single i (1 : MonoidAlgebra ℚ G)) = eAs.symm (1 ⊗ₜ[ℤ] (es i).1) := by
      simp [π_Q]
    have hσ1 : σ_Q (eAs.symm (1 ⊗ₜ[ℤ] (es i).1)) j = toQ_G ((σ_P (es i).1) j) := by
      simp [σ_Q, σ_Q_lin, σ_Q_ten, σ_Z]
    rw [hπ1, hσ1]
    have he1 : e (Pi.single i 1) = σ_P (es i).1 := by
      simp [e, π_P]
    rw [← he1]
    simp [eQ, Pi.single_apply]
  -- Show trace ℚ M_Q (modRep M_Q g) = 0 for all g ≠ 1
  have : FiniteDimensional ℚ M_Q := by
    have : FiniteDimensional ℚ (Fin m → MonoidAlgebra ℚ G) := by
      let bQ : (Fin m → MonoidAlgebra ℚ G) ≃ₗ[ℚ] (Fin m × G → ℚ) :=
        { toFun := fun f p₀ => (f p₀.1).coeff p₀.2
          invFun := fun c i =>
            MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun h => c (i, h)))
          left_inv := fun f => by ext i h; simp
          right_inv := fun c => by ext ⟨i, h⟩; simp
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact Module.Finite.of_basis ((Pi.basisFun ℚ (Fin m × G)).map bQ.symm)
    exact Module.Finite.of_surjective (π_Q.restrictScalars ℚ) (fun x => ⟨σ_Q x, LinearMap.congr_fun hπσ x⟩)
  -- Move M_Q to Type 0 via finrank basis so char_eq_implies_linearEquiv applies cleanly
  let d := Module.finrank ℚ M_Q
  let bM : Basis (Fin d) ℚ M_Q :=
    (Module.finBasis ℚ M_Q).reindex (Fintype.equivFinOfCardEq (by simp [d]))
  let V₀ := Fin d → ℚ
  let eMV₀ : M_Q ≃ₗ[ℚ] V₀ := bM.repr.trans (Finsupp.linearEquivFunOnFinite ℚ ℚ (Fin d))
  let : Module (MonoidAlgebra ℚ G) V₀ :=
    { smul := fun r v => eMV₀ (r • eMV₀.symm v)
      one_smul := fun v => by change eMV₀ ((1 : MonoidAlgebra ℚ G) • eMV₀.symm v) = v; simp
      mul_smul := fun r s v => by
        change eMV₀ ((r * s) • eMV₀.symm v) = eMV₀ (r • eMV₀.symm (eMV₀ (s • eMV₀.symm v)))
        simp [mul_smul]
      smul_zero := fun r => by change eMV₀ (r • eMV₀.symm 0) = 0; simp
      smul_add := fun r v₁ v₂ => by
        change eMV₀ (r • eMV₀.symm (v₁ + v₂)) =
          eMV₀ (r • eMV₀.symm v₁) + eMV₀ (r • eMV₀.symm v₂)
        simp [smul_add]
      add_smul := fun r₁ r₂ v => by
        change eMV₀ ((r₁ + r₂) • eMV₀.symm v) =
          eMV₀ (r₁ • eMV₀.symm v) + eMV₀ (r₂ • eMV₀.symm v)
        simp [add_smul]
      zero_smul := fun v => by change eMV₀ ((0 : MonoidAlgebra ℚ G) • eMV₀.symm v) = 0; simp }
  have : IsScalarTower ℚ (MonoidAlgebra ℚ G) V₀ :=
    ⟨fun q r v => by
      change eMV₀ ((q • r) • eMV₀.symm v) = q • eMV₀ (r • eMV₀.symm v)
      rw [smul_assoc, map_smul]⟩
  let e_MQ_V₀ : M_Q ≃ₗ[MonoidAlgebra ℚ G] V₀ :=
    { __ := eMV₀.toAddEquiv
      map_smul' := fun r x => by
        change eMV₀ (r • x) = eMV₀ (r • eMV₀.symm (eMV₀ x))
        simp }
  have htrace_V₀_zero : ∀ g : G, g ≠ 1 →
      LinearMap.trace ℚ V₀ (modRep V₀ g) = 0 := by
    intro g hg
    let Tg_Z : (Fin m → MonoidAlgebra ℤ G) →ₗ[ℤ] (Fin m → MonoidAlgebra ℤ G) :=
      { toFun := fun f i => MonoidAlgebra.single g (1 : ℤ) * f i
        map_add' := fun f₁ f₂ => by ext i; simp [mul_add]
        map_smul' := fun r f => by
          ext i; simp only [RingHom.id_apply, Pi.smul_apply, Algebra.mul_smul_comm] }
    let Tg_Q : (Fin m → MonoidAlgebra ℚ G) →ₗ[ℚ] (Fin m → MonoidAlgebra ℚ G) :=
      { toFun := fun f i => MonoidAlgebra.single g (1 : ℚ) * f i
        map_add' := fun f₁ f₂ => by ext i; simp [mul_add]
        map_smul' := fun r f => by
          ext i; simp only [RingHom.id_apply, Pi.smul_apply, Algebra.mul_smul_comm] }
    have ht_Z : LinearMap.trace ℤ (Fin m → MonoidAlgebra ℤ G) (Tg_Z ∘ₗ e.restrictScalars ℤ) = 0 :=
      int_trace_zero_of_ne_one G m e he g hg
    -- Show trace ℚ M_Q (modRep M_Q g) = toQ (trace ℤ ... (Tg_Z ∘ₗ e))
    let equivMG : ∀ (R : Type) [CommRing R], (Fin m → MonoidAlgebra R G) ≃ₗ[R] (Fin m × G → R) :=
      fun R _ =>
        { toFun := fun f p₀ => (f p₀.1).coeff p₀.2
          invFun := fun c i =>
            MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun h => c (i, h)))
          left_inv := fun f => by ext i h; simp
          right_inv := fun c => by ext ⟨i, h⟩; simp
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    let bZ : Basis (Fin m × G) ℤ (Fin m → MonoidAlgebra ℤ G) :=
      (Pi.basisFun ℤ (Fin m × G)).map (equivMG ℤ).symm
    let bQ : Basis (Fin m × G) ℚ (Fin m → MonoidAlgebra ℚ G) :=
      (Pi.basisFun ℚ (Fin m × G)).map (equivMG ℚ).symm
    have htoQ_trace : toQ (LinearMap.trace ℤ (Fin m → MonoidAlgebra ℤ G) (Tg_Z ∘ₗ e.restrictScalars ℤ)) =
        LinearMap.trace ℚ (Fin m → MonoidAlgebra ℚ G) (Tg_Q ∘ₗ eQ.restrictScalars ℚ) := by
      rw [LinearMap.trace_eq_matrix_trace ℤ bZ, LinearMap.trace_eq_matrix_trace ℚ bQ,
        Matrix.trace, Matrix.trace, map_sum]
      refine Finset.sum_congr rfl fun ⟨i, h⟩ _ => ?_
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
      have hbZ_val : bZ (i, h) = Pi.single i (MonoidAlgebra.single h (1 : ℤ)) := by
        ext j x
        simp only [bZ, Basis.map_apply, Pi.basisFun_apply, equivMG]
        by_cases hj : j = i
        · subst hj; by_cases hx : x = h <;> simp [hx]
        · simp [hj]
      have hbQ_val : bQ (i, h) = Pi.single i (MonoidAlgebra.single h (1 : ℚ)) := by
        ext j x
        simp only [bQ, Basis.map_apply, Pi.basisFun_apply, equivMG]
        by_cases hj : j = i
        · subst hj; by_cases hx : x = h <;> simp [hx]
        · simp [hj]
      have htoQ_e : ∀ v : Fin m → MonoidAlgebra ℤ G,
          (fun j => toQ_G (e v j)) = eQ (fun k => toQ_G (v k)) := by
        intro v
        have hv : v = ∑ k : Fin m, v k • Pi.single k (1 : MonoidAlgebra ℤ G) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        ext j; conv_lhs => rw [hv]
        simp [map_sum, map_smul, eQ]
      have hcomm : ∀ j : Fin m, toQ_G ((Tg_Z (e (bZ (i, h)))) j) = (Tg_Q (eQ (bQ (i, h)))) j := by
        intro j
        rw [hbZ_val, hbQ_val]
        simp only [Tg_Z, Tg_Q, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
        have h1 : toQ_G (MonoidAlgebra.single g (1 : ℤ)) = MonoidAlgebra.single g (1 : ℚ) := by
          simp [toQ_G]
        rw [h1]
        congr 1
        have heq_in : (fun k => toQ_G ((Pi.single i (MonoidAlgebra.single h (1 : ℤ)) :
            Fin m → MonoidAlgebra ℤ G) k)) =
            Pi.single i (MonoidAlgebra.single h (1 : ℚ)) := by
          ext k; by_cases hk : k = i <;> simp [hk, toQ_G]
        exact congr_fun ((htoQ_e _).trans (congrArg eQ heq_in)) j
      change toQ ((Tg_Z (e (bZ (i, h))) i).coeff h) = (Tg_Q (eQ (bQ (i, h))) i).coeff h
      have hrepr := congr_arg (fun f : MonoidAlgebra ℚ G => f.coeff h) (hcomm i)
      simpa [toQ_G] using hrepr
    have htrace_Q0 : LinearMap.trace ℚ (Fin m → MonoidAlgebra ℚ G) (Tg_Q ∘ₗ eQ.restrictScalars ℚ) = 0 := by
      rw [← htoQ_trace, ht_Z, map_zero]
    -- Relate trace on V₀ to trace on Fin m → ℚ[G] via π_Q and σ_Q
    have htrace_MQ_eq : LinearMap.trace ℚ M_Q (modRep M_Q g) =
        LinearMap.trace ℚ (Fin m → MonoidAlgebra ℚ G) (Tg_Q ∘ₗ eQ.restrictScalars ℚ) := by
      let s_lin : M_Q →ₗ[ℚ] (Fin m → MonoidAlgebra ℚ G) := σ_Q.restrictScalars ℚ
      let t_lin : (Fin m → MonoidAlgebra ℚ G) →ₗ[ℚ] M_Q := π_Q.restrictScalars ℚ
      have hs_t : s_lin ∘ₗ t_lin = eQ.restrictScalars ℚ :=
        LinearMap.ext fun v => LinearMap.congr_fun hσπ v
      calc LinearMap.trace ℚ M_Q (modRep M_Q g)
          = LinearMap.trace ℚ M_Q (t_lin ∘ₗ (Tg_Q ∘ₗ s_lin)) := by
              congr 1; ext x
              have hx : π_Q (σ_Q x) = x := LinearMap.congr_fun hπσ x
              change MonoidAlgebra.single g (1 : ℚ) • x =
                π_Q (MonoidAlgebra.single g (1 : ℚ) • σ_Q x)
              rw [π_Q.map_smul, hx]
        _ = LinearMap.trace ℚ (Fin m → MonoidAlgebra ℚ G) (Tg_Q ∘ₗ (s_lin ∘ₗ t_lin)) := by
              rw [LinearMap.trace_comp_comm' (Tg_Q ∘ₗ s_lin) t_lin, LinearMap.comp_assoc]
        _ = LinearMap.trace ℚ (Fin m → MonoidAlgebra ℚ G) (Tg_Q ∘ₗ eQ.restrictScalars ℚ) := by
              rw [hs_t]
    have htrace_V0_MQ : LinearMap.trace ℚ V₀ (modRep V₀ g) =
        LinearMap.trace ℚ M_Q (modRep M_Q g) := by
      rw [← LinearMap.trace_conj' (modRep M_Q g) eMV₀]
      congr 1
    rw [htrace_V0_MQ, htrace_MQ_eq, htrace_Q0]
  -- Compute r := finrank (invariants V₀) so d = Fintype.card G * r
  let V₀_rep : FDRep ℚ G := FDRep.of (modRep V₀)
  have : NeZero (Nat.card G : ℚ) := by
    rw [Nat.card_eq_fintype_card]; exact ⟨Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩
  have : Invertible (Nat.card G : ℚ) := invertibleOfNonzero (NeZero.ne _)
  have havg := FDRep.average_char_eq_finrank_invariants V₀_rep
  let r : ℕ := Module.finrank ℚ (Representation.invariants V₀_rep.ρ)
  have hd_eq : d = Fintype.card G * r := by
    have hsum : ∑ g : G, V₀_rep.character g = (d : ℚ) := by
      rw [Finset.sum_eq_single (1 : G)]
      · rw [FDRep.char_one]
        dsimp [V₀_rep, V₀]
        rw [Module.finrank_fin_fun]
      · intro g _ hg
        simp only [FDRep.character, V₀_rep, FDRep.of_ρ']
        exact htrace_V₀_zero g hg
      · intro h1; exact absurd (Finset.mem_univ (1 : G)) h1
    rw [hsum, Nat.card_eq_fintype_card] at havg
    have hcard_ne0 : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hq : (d : ℚ) = (Fintype.card G : ℚ) * (r : ℚ) := by
      have := congr_arg (fun z => (Fintype.card G : ℚ) * z) havg
      field_simp [hcard_ne0] at this
      exact this
    exact_mod_cast hq
  -- Construct W₀ := Fin r → MonoidAlgebra ℚ (Fin (Fintype.card G))? Even simpler: Fin r → ℚ[G] transported to Type 0!
  let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let W₀ := Fin r × Fin (Fintype.card G) → ℚ
  let equiv_W₀ : W₀ ≃ₗ[ℚ] (Fin r → MonoidAlgebra ℚ G) :=
    { toFun := fun w i => MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun x => w (i, eG x)))
      invFun := fun f p₀ => (f p₀.1).coeff (eG.symm p₀.2)
      left_inv := fun w => by ext ⟨i, j⟩; simp
      right_inv := fun f => by ext i x; simp
      map_add' := fun w₁ w₂ => by ext i x; simp; rfl
      map_smul' := fun q w => by ext i x; simp; rfl }
  let : Module (MonoidAlgebra ℚ G) W₀ :=
    { smul := fun s w => equiv_W₀.symm (s • equiv_W₀ w)
      one_smul := fun w => by change equiv_W₀.symm (1 • equiv_W₀ w) = w; simp
      mul_smul := fun s₁ s₂ w => by
        change equiv_W₀.symm ((s₁ * s₂) • equiv_W₀ w) =
          equiv_W₀.symm (s₁ • equiv_W₀ (equiv_W₀.symm (s₂ • equiv_W₀ w)))
        simp [mul_smul]
      smul_zero := fun s => by change equiv_W₀.symm (s • equiv_W₀ 0) = 0; simp
      smul_add := fun s w₁ w₂ => by
        change equiv_W₀.symm (s • equiv_W₀ (w₁ + w₂)) =
          equiv_W₀.symm (s • equiv_W₀ w₁) + equiv_W₀.symm (s • equiv_W₀ w₂)
        simp [smul_add]
      add_smul := fun s₁ s₂ w => by
        change equiv_W₀.symm ((s₁ + s₂) • equiv_W₀ w) =
          equiv_W₀.symm (s₁ • equiv_W₀ w) + equiv_W₀.symm (s₂ • equiv_W₀ w)
        simp [add_smul]
      zero_smul := fun w => by change equiv_W₀.symm ((0 : MonoidAlgebra ℚ G) • equiv_W₀ w) = 0; simp }
  have : IsScalarTower ℚ (MonoidAlgebra ℚ G) W₀ :=
    ⟨fun q s w => by
      change equiv_W₀.symm ((q • s) • equiv_W₀ w) = q • equiv_W₀.symm (s • equiv_W₀ w)
      rw [smul_assoc, map_smul]⟩
  let equiv_W₀_G : W₀ ≃ₗ[MonoidAlgebra ℚ G] (Fin r → MonoidAlgebra ℚ G) :=
    { __ := equiv_W₀.toAddEquiv
      map_smul' := fun s w => by
        change equiv_W₀ (equiv_W₀.symm (s • equiv_W₀ w)) = s • equiv_W₀ w
        simp }
  have hchar_V₀_W₀ : ∀ g : G,
      LinearMap.trace ℚ V₀ (modRep V₀ g) = LinearMap.trace ℚ W₀ (modRep W₀ g) := by
    intro g
    by_cases hg : g = 1
    · subst hg
      simp only [map_one, LinearMap.trace_one]
      have hfinW₀ : Module.finrank ℚ W₀ = Fintype.card G * r := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one, mul_comm]
      have hfinV₀ : Module.finrank ℚ V₀ = d := by simp [V₀]
      rw [hfinV₀, hfinW₀, hd_eq]
    · rw [htrace_V₀_zero g hg]
      symm
      refine trace_of_basis_diag_zero (Pi.basisFun ℚ (Fin r × Fin (Fintype.card G))) (modRep W₀ g)
        fun ⟨i₀, j₀⟩ => ?_
      simp only [Pi.basisFun_apply, Pi.basisFun_repr, modRep, MonoidAlgebra.GroupSMul.linearMap]
      change ((equiv_W₀.symm (MonoidAlgebra.single g (1 : ℚ) • equiv_W₀ (Pi.single (i₀, j₀) (1 : ℚ)))) (i₀, j₀)) = 0
      have hval : ∀ (w : W₀) (i : Fin r) (x : G), (equiv_W₀ w i).coeff x = w (i, eG x) := fun _ _ _ => by
        simp [equiv_W₀]
      have hsymm : ∀ (f : Fin r → MonoidAlgebra ℚ G) (i : Fin r) (j : Fin (Fintype.card G)),
          equiv_W₀.symm f (i, j) = (f i).coeff (eG.symm j) := fun _ _ _ => rfl
      rw [hsymm]
      change (MonoidAlgebra.single g (1 : ℚ) * equiv_W₀ (Pi.single (i₀, j₀) (1 : ℚ)) i₀).coeff (eG.symm j₀) = 0
      rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, hval]
      have hne : (i₀, eG (g⁻¹ * eG.symm j₀)) ≠ (i₀, j₀) := by
        intro heq
        have hj := congr_arg Prod.snd heq
        apply hg
        have hx := congr_arg eG.symm hj
        simp only [Equiv.symm_apply_apply] at hx
        exact inv_eq_one.mp (mul_right_cancel (hx.trans (one_mul _).symm))
      simp [Pi.single_eq_of_ne hne]
  obtain ⟨eV₀W₀⟩ := char_eq_implies_linearEquiv G d V₀ W₀ (by simp [V₀]) hchar_V₀_W₀
  let equiv_final : M_Q ≃ₗ[MonoidAlgebra ℚ G] (Fin r → MonoidAlgebra ℚ G) :=
    e_MQ_V₀.trans (eV₀W₀.trans equiv_W₀_G)
  exact Module.Free.of_equiv equiv_final.symm

end MainProof

end Mo237783Proof

theorem OMA.solution : type_of% @OMA.S_mo_237783.main := Mo237783Proof.main_proof
