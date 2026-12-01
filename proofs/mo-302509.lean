import OMAStatements.S_mo_302509

/-!
# Proof of mo-302509: Extensions of modules of type `FP_n`

We prove Bieri's extension theorem for `IsFP R n M` (Proposition 1.4 in *Homological Dimension of
Discrete Groups*), establishing all three parts of `OMA.S_mo_302509.main`:
1. Schanuel's Lemma for finitely generated projective surjections and direct-summand cancellation,
   yielding kernel independence `isFP_ker_of_surjective`.
2. Part 2 (`isFP_mid`) directly by induction via the Horseshoe Lemma.
3. Part 3 (`isFP_quot`) and Part 1 (`isFP_sub`) via the short exact sequence
   `0 → ker p_M → ker (g ∘ p_M) → M' → 0`.
-/

namespace OMA.Proof_mo302509

open OMA.S_mo_302509

private lemma isFP_of_equiv {R : Type} [Ring R] :
    ∀ (n : ℕ) {M₁ M₂ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [Module R M₁] [Module R M₂],
      (M₁ ≃ₗ[R] M₂) → IsFP R n M₁ → IsFP R n M₂
  | 0, _, _, _, _, _, _, e, ⟨P, _, _, _, _, f, hf⟩ =>
      ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
        e.toLinearMap.comp f, e.surjective.comp hf⟩
  | n + 1, _, _, _, _, _, _, e, ⟨P, _, _, _, _, f, hf, hker⟩ => by
      refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
        e.toLinearMap.comp f, e.surjective.comp hf, ?_⟩
      have heker : (LinearMap.ker f) ≃ₗ[R] (LinearMap.ker (e.toLinearMap.comp f)) :=
        { toFun := fun x => ⟨x.1, by simp [x.2]⟩
          invFun := fun x => ⟨x.1, by
            have hx : e (f x.1) = 0 := x.2
            exact e.injective (by simpa using hx)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact isFP_of_equiv n heker hker

private lemma isFP_mono {R : Type} [Ring R] :
    ∀ (n : ℕ) {M : Type} [AddCommGroup M] [Module R M],
      IsFP R (n + 1) M → IsFP R n M
  | 0, _, _, _, ⟨P, _, _, _, _, f, hf, _⟩ =>
      ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, f, hf⟩
  | n + 1, _, _, _, ⟨P, _, _, _, _, f, hf, hker⟩ =>
      ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, f, hf,
        isFP_mono n hker⟩

private lemma isFP_of_le {R : Type} [Ring R] {m n : ℕ} (hmn : m ≤ n)
    {M : Type} [AddCommGroup M] [Module R M] (h : IsFP R n M) :
    IsFP R m M := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih (isFP_mono _ h)

private lemma isFP_of_surjective_zero {R : Type} [Ring R]
    {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    (hA : IsFP R 0 A) (φ : A →ₗ[R] B) (hφ : Function.Surjective φ) :
    IsFP R 0 B := by
  rcases hA with ⟨P, _, _, _, _, f, hf⟩
  exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
    φ.comp f, hφ.comp hf⟩

private lemma isFP_of_subsingleton {R : Type} [Ring R] :
    ∀ (n : ℕ) (Z : Type) [AddCommGroup Z] [Module R Z] [Subsingleton Z],
      IsFP R n Z
  | 0, Z, _, _, _ => by
      have : Module.Finite R (Fin 0 → R) := inferInstance
      have : Module.Projective R (Fin 0 → R) :=
        Module.Projective.of_basis (Pi.basisFun R (Fin 0))
      refine ⟨Fin 0 → R, inferInstance, inferInstance, inferInstance, inferInstance, 0, ?_⟩
      intro z
      exact ⟨0, Subsingleton.elim _ _⟩
  | n + 1, Z, _, _, _ => by
      have : Module.Finite R (Fin 0 → R) := inferInstance
      have : Module.Projective R (Fin 0 → R) :=
        Module.Projective.of_basis (Pi.basisFun R (Fin 0))
      refine ⟨Fin 0 → R, inferInstance, inferInstance, inferInstance, inferInstance, 0, ?_, ?_⟩
      · intro z
        exact ⟨0, Subsingleton.elim _ _⟩
      · exact isFP_of_subsingleton n _

private lemma isFP_of_projective {R : Type} [Ring R]
    (P : Type) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P] :
    ∀ n : ℕ, IsFP R n P
  | 0 => ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
      LinearMap.id, Function.surjective_id⟩
  | n + 1 => by
      refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
        LinearMap.id, Function.surjective_id, ?_⟩
      have : Subsingleton ↥(LinearMap.ker (LinearMap.id : P →ₗ[R] P)) := by
        refine ⟨fun a b => Subtype.ext ?_⟩
        have ha : a.1 = 0 := by simpa [LinearMap.mem_ker] using a.2
        have hb : b.1 = 0 := by simpa [LinearMap.mem_ker] using b.2
        rw [ha, hb]
      exact isFP_of_subsingleton n _

private lemma isFP_prod {R : Type} [Ring R] :
    ∀ (n : ℕ) {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B],
      IsFP R n A → IsFP R n B → IsFP R n (A × B)
  | 0, _, _, _, _, _, _, ⟨P₁, _, _, _, _, f₁, hf₁⟩, ⟨P₂, _, _, _, _, f₂, hf₂⟩ =>
      ⟨P₁ × P₂, inferInstance, inferInstance, inferInstance, inferInstance,
        f₁.prodMap f₂, hf₁.prodMap hf₂⟩
  | n + 1, _, _, _, _, _, _, ⟨P₁, _, _, _, _, f₁, hf₁, hk₁⟩,
      ⟨P₂, _, _, _, _, f₂, hf₂, hk₂⟩ => by
      refine ⟨P₁ × P₂, inferInstance, inferInstance, inferInstance, inferInstance,
        f₁.prodMap f₂, hf₁.prodMap hf₂, ?_⟩
      have he : (↥(LinearMap.ker f₁) × ↥(LinearMap.ker f₂)) ≃ₗ[R]
          ↥(LinearMap.ker (f₁.prodMap f₂)) :=
        { toFun := fun x => ⟨(x.1.1, x.2.1), by
            simp only [LinearMap.mem_ker, LinearMap.prodMap_apply]
            exact Prod.ext x.1.2 x.2.2⟩
          invFun := fun x =>
            (⟨x.1.1, (Prod.ext_iff.1 x.2).1⟩, ⟨x.1.2, (Prod.ext_iff.1 x.2).2⟩)
          left_inv := fun x => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact isFP_of_equiv n he (isFP_prod n hk₁ hk₂)

private noncomputable def schanuel_lemma {R : Type} [Ring R]
    {P₁ P₂ M : Type} [AddCommGroup P₁] [AddCommGroup P₂] [AddCommGroup M]
    [Module R P₁] [Module R P₂] [Module R M]
    [Module.Projective R P₁] [Module.Projective R P₂]
    (p₁ : P₁ →ₗ[R] M) (hp₁ : Function.Surjective p₁)
    (p₂ : P₂ →ₗ[R] M) (hp₂ : Function.Surjective p₂) :
    (↥(LinearMap.ker p₁) × P₂) ≃ₗ[R] (↥(LinearMap.ker p₂) × P₁) :=
  let diff : P₁ × P₂ →ₗ[R] M :=
    p₁.comp (LinearMap.fst R P₁ P₂) - p₂.comp (LinearMap.snd R P₁ P₂)
  let Q := ↥(LinearMap.ker diff)
  let hlift₁ := Module.projective_lifting_property p₂ p₁ hp₂
  let s₁ : P₁ →ₗ[R] P₂ := Classical.choose hlift₁
  have hs₁ : p₂.comp s₁ = p₁ := Classical.choose_spec hlift₁
  let hlift₂ := Module.projective_lifting_property p₁ p₂ hp₁
  let s₂ : P₂ →ₗ[R] P₁ := Classical.choose hlift₂
  have hs₂ : p₁.comp s₂ = p₂ := Classical.choose_spec hlift₂
  let e₂ : (↥(LinearMap.ker p₂) × P₁) ≃ₗ[R] Q :=
    { toFun := fun x => ⟨(x.2, s₁ x.2 + x.1.1), by
        simp only [LinearMap.mem_ker, diff, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.fst_apply, LinearMap.snd_apply, map_add]
        have hx1 : p₂ x.1.1 = 0 := x.1.2
        have hlift : p₂ (s₁ x.2) = p₁ x.2 := LinearMap.congr_fun hs₁ x.2
        rw [hlift, hx1, add_zero, sub_self]⟩
      invFun := fun q => (⟨q.1.2 - s₁ q.1.1, by
        have hq : p₁ q.1.1 - p₂ q.1.2 = 0 := q.2
        have hlift : p₂ (s₁ q.1.1) = p₁ q.1.1 := LinearMap.congr_fun hs₁ q.1.1
        rw [LinearMap.mem_ker, map_sub, hlift]
        exact neg_eq_zero.mp (by rw [neg_sub]; exact hq)⟩, q.1.1)
      left_inv := fun x => Prod.ext (Subtype.ext (add_sub_cancel_left _ _)) rfl
      right_inv := fun q => Subtype.ext (Prod.ext rfl (add_sub_cancel _ _))
      map_add' := fun x y => Subtype.ext (Prod.ext rfl (by
        change s₁ (x.2 + y.2) + (x.1.1 + y.1.1) = (s₁ x.2 + x.1.1) + (s₁ y.2 + y.1.1)
        rw [map_add]
        abel))
      map_smul' := fun c x => Subtype.ext (Prod.ext rfl (by
        change s₁ (c • x.2) + c • x.1.1 = c • (s₁ x.2 + x.1.1)
        rw [map_smul, smul_add])) }
  let e₁ : (↥(LinearMap.ker p₁) × P₂) ≃ₗ[R] Q :=
    { toFun := fun x => ⟨(s₂ x.2 + x.1.1, x.2), by
        simp only [LinearMap.mem_ker, diff, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.fst_apply, LinearMap.snd_apply, map_add]
        have hx1 : p₁ x.1.1 = 0 := x.1.2
        have hlift : p₁ (s₂ x.2) = p₂ x.2 := LinearMap.congr_fun hs₂ x.2
        rw [hlift, hx1, add_zero, sub_self]⟩
      invFun := fun q => (⟨q.1.1 - s₂ q.1.2, by
        have hq : p₁ q.1.1 - p₂ q.1.2 = 0 := q.2
        have hlift : p₁ (s₂ q.1.2) = p₂ q.1.2 := LinearMap.congr_fun hs₂ q.1.2
        rw [LinearMap.mem_ker, map_sub, hlift]
        exact hq⟩, q.1.2)
      left_inv := fun x => Prod.ext (Subtype.ext (add_sub_cancel_left _ _)) rfl
      right_inv := fun q => Subtype.ext (Prod.ext (add_sub_cancel _ _) rfl)
      map_add' := fun x y => Subtype.ext (Prod.ext (by
        change s₂ (x.2 + y.2) + (x.1.1 + y.1.1) = (s₂ x.2 + x.1.1) + (s₂ y.2 + y.1.1)
        rw [map_add]
        abel) rfl)
      map_smul' := fun c x => Subtype.ext (Prod.ext (by
        change s₂ (c • x.2) + c • x.1.1 = c • (s₂ x.2 + x.1.1)
        rw [map_smul, smul_add]) rfl) }
  e₁.trans e₂.symm

private lemma isFP_of_prod_projective {R : Type} [Ring R] :
    ∀ (n : ℕ) {A P : Type} [AddCommGroup A] [AddCommGroup P] [Module R A] [Module R P]
      [Module.Finite R P] [Module.Projective R P],
      IsFP R n (A × P) → IsFP R n A
  | 0, A, P, _, _, _, _, _, _, h =>
      isFP_of_surjective_zero h (LinearMap.fst R A P) Prod.fst_surjective
  | n + 1, A, P, _, _, _, _, _, _, h => by
      have hA0 : IsFP R 0 A :=
        isFP_of_surjective_zero (isFP_mono 0 (isFP_of_le (Nat.le_add_left 1 n) h))
          (LinearMap.fst R A P) Prod.fst_surjective
      rcases hA0 with ⟨Q_A, _, _, _, _, q_A, hq_A⟩
      rcases h with ⟨Q, _, _, _, _, q', hq', hk'⟩
      let q : Q_A × P →ₗ[R] A × P := q_A.prodMap LinearMap.id
      have hq : Function.Surjective q := hq_A.prodMap Function.surjective_id
      have hsch : (↥(LinearMap.ker q) × Q) ≃ₗ[R] (↥(LinearMap.ker q') × (Q_A × P)) :=
        schanuel_lemma q hq q' hq'
      have hker_eq : ↥(LinearMap.ker q_A) ≃ₗ[R] ↥(LinearMap.ker q) :=
        { toFun := fun x => ⟨(x.1, 0), by
            simp only [LinearMap.mem_ker, q, LinearMap.prodMap_apply, LinearMap.id_apply]
            exact Prod.ext x.2 rfl⟩
          invFun := fun x => ⟨x.1.1, (Prod.ext_iff.1 x.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun x => Subtype.ext (Prod.ext rfl (Prod.ext_iff.1 x.2).2.symm)
          map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero (0 : P)).symm)
          map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (smul_zero _).symm) }
      have he_total : (↥(LinearMap.ker q_A) × Q) ≃ₗ[R] (↥(LinearMap.ker q') × (Q_A × P)) :=
        (LinearEquiv.prodCongr hker_eq (LinearEquiv.refl R Q)).trans hsch
      have hprod : IsFP R n (↥(LinearMap.ker q') × (Q_A × P)) :=
        isFP_prod n hk' (isFP_of_projective (Q_A × P) n)
      have hkerQ : IsFP R n (↥(LinearMap.ker q_A) × Q) :=
        isFP_of_equiv n he_total.symm hprod
      refine ⟨Q_A, inferInstance, inferInstance, inferInstance, inferInstance, q_A, hq_A, ?_⟩
      exact isFP_of_prod_projective n hkerQ

private lemma isFP_ker_of_surjective {R : Type} [Ring R] {n : ℕ}
    {M P : Type} [AddCommGroup M] [AddCommGroup P] [Module R M] [Module R P]
    [Module.Finite R P] [Module.Projective R P]
    (hM : IsFP R (n + 1) M) (p : P →ₗ[R] M) (hp : Function.Surjective p) :
    IsFP R n ↥(LinearMap.ker p) := by
  rcases hM with ⟨P₁, _, _, _, _, p₁, hp₁, hker₁⟩
  have hsch : (↥(LinearMap.ker p) × P₁) ≃ₗ[R] (↥(LinearMap.ker p₁) × P) :=
    schanuel_lemma p hp p₁ hp₁
  have hprod : IsFP R n (↥(LinearMap.ker p₁) × P) :=
    isFP_prod n hker₁ (isFP_of_projective P n)
  exact isFP_of_prod_projective n (isFP_of_equiv n hsch.symm hprod)

private lemma isFP_mid_aux {R : Type} [Ring R] :
    ∀ (k : ℕ) {M' M M'' : Type}
      [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
      [Module R M'] [Module R M] [Module R M'']
      (f : M' →ₗ[R] M) (g : M →ₗ[R] M''),
      Function.Injective f →
      Function.Surjective g →
      LinearMap.range f = LinearMap.ker g →
      IsFP R k M' → IsFP R k M'' → IsFP R k M
  | 0, _, M, _, _, _, _, _, _, _, f, g, _, hg, hfg,
      ⟨P', _, _, _, _, p', hp'⟩, ⟨P'', _, _, _, _, p'', hp''⟩ => by
      obtain ⟨s, hs⟩ := Module.projective_lifting_property g p'' hg
      let p : P' × P'' →ₗ[R] M := f.comp p' ∘ₗ LinearMap.fst R P' P'' + s ∘ₗ LinearMap.snd R P' P''
      refine ⟨P' × P'', inferInstance, inferInstance, inferInstance, inferInstance, p, ?_⟩
      intro z
      obtain ⟨y, hy⟩ := hp'' (g z)
      have hsy : g (s y) = p'' y := LinearMap.congr_fun hs y
      have hgz : z - s y ∈ LinearMap.ker g := by
        rw [LinearMap.mem_ker, map_sub, hsy, hy, sub_self]
      rw [← hfg] at hgz
      rcases hgz with ⟨w, hw⟩
      obtain ⟨x, hx⟩ := hp' w
      refine ⟨(x, y), ?_⟩
      simp only [p, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, hx, hw, sub_add_cancel]
  | k + 1, _, M, _, _, _, _, _, _, _, f, g, hf, hg, hfg,
      ⟨P', _, _, _, _, p', hp', hker'⟩, ⟨P'', _, _, _, _, p'', hp'', hker''⟩ => by
      obtain ⟨s, hs⟩ := Module.projective_lifting_property g p'' hg
      let p : P' × P'' →ₗ[R] M := f.comp p' ∘ₗ LinearMap.fst R P' P'' + s ∘ₗ LinearMap.snd R P' P''
      have hp : Function.Surjective p := by
        intro z
        obtain ⟨y, hy⟩ := hp'' (g z)
        have hsy : g (s y) = p'' y := LinearMap.congr_fun hs y
        have hgz : z - s y ∈ LinearMap.ker g := by
          rw [LinearMap.mem_ker, map_sub, hsy, hy, sub_self]
        rw [← hfg] at hgz
        rcases hgz with ⟨w, hw⟩
        obtain ⟨x, hx⟩ := hp' w
        refine ⟨(x, y), ?_⟩
        simp only [p, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, hx, hw, sub_add_cancel]
      refine ⟨P' × P'', inferInstance, inferInstance, inferInstance, inferInstance, p, hp, ?_⟩
      let i_ker : ↥(LinearMap.ker p') →ₗ[R] ↥(LinearMap.ker p) :=
        { toFun := fun x => ⟨(x.1, 0), by
            have hx : p' x.1 = 0 := x.2
            simp [p, LinearMap.mem_ker, hx]⟩
          map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero (0 : P'')).symm)
          map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (smul_zero _).symm) }
      let j_ker : ↥(LinearMap.ker p) →ₗ[R] ↥(LinearMap.ker p'') :=
        { toFun := fun z => ⟨z.1.2, by
            have hz : f (p' z.1.1) + s z.1.2 = 0 := z.2
            have hgz := congrArg g hz
            have hgs : g (s z.1.2) = p'' z.1.2 := LinearMap.congr_fun hs z.1.2
            rw [map_add, hgs, map_zero] at hgz
            have hgf : g (f (p' z.1.1)) = 0 := by
              rw [← LinearMap.mem_ker, ← hfg]
              exact ⟨p' z.1.1, rfl⟩
            rw [hgf, zero_add] at hgz
            exact hgz⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hi_inj : Function.Injective i_ker := fun x₁ x₂ h =>
        Subtype.ext (congrArg Prod.fst (congrArg Subtype.val h))
      have hj_surj : Function.Surjective j_ker := by
        intro y
        have hgs : g (s y.1) = p'' y.1 := LinearMap.congr_fun hs y.1
        have hsy : s y.1 ∈ LinearMap.ker g := by
          rw [LinearMap.mem_ker, hgs]
          exact y.2
        rw [← hfg] at hsy
        rcases hsy with ⟨w, hw⟩
        obtain ⟨x, hx⟩ := hp' (-w)
        refine ⟨⟨(x, y.1), ?_⟩, Subtype.ext rfl⟩
        simp only [p, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.fst_apply, LinearMap.snd_apply, hx, map_neg, hw, neg_add_cancel]
      have hij_exact : LinearMap.range i_ker = LinearMap.ker j_ker := by
        ext ⟨⟨x, y⟩, hxy⟩
        simp only [LinearMap.mem_range, LinearMap.mem_ker, i_ker, j_ker,
          LinearMap.coe_mk, AddHom.coe_mk, Subtype.mk.injEq]
        constructor
        · rintro ⟨a, ha⟩
          have hy0 : y = 0 := congrArg Prod.snd ha.symm
          exact Subtype.ext hy0
        · intro hy0
          have hy0' : y = 0 := congrArg Subtype.val hy0
          subst hy0'
          have hxker : p' x = 0 := by
            have hz : f (p' x) + s 0 = 0 := hxy
            rw [map_zero, add_zero] at hz
            exact hf (by simpa using hz)
          exact ⟨⟨x, hxker⟩, rfl⟩
      exact isFP_mid_aux k i_ker j_ker hi_inj hj_surj hij_exact hker' hker''

private lemma kernel_ses {R : Type} [Ring R]
    {M' M M'' P : Type} [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M''] [AddCommGroup P]
    [Module R M'] [Module R M] [Module R M''] [Module R P]
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'')
    (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
    (pM : P →ₗ[R] M) (hpM : Function.Surjective pM) :
    ∃ (i : ↥(LinearMap.ker pM) →ₗ[R] ↥(LinearMap.ker (g.comp pM)))
      (j : ↥(LinearMap.ker (g.comp pM)) →ₗ[R] M'),
      Function.Injective i ∧ Function.Surjective j ∧ LinearMap.range i = LinearMap.ker j := by
  let ef : M' ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
  let i : ↥(LinearMap.ker pM) →ₗ[R] ↥(LinearMap.ker (g.comp pM)) :=
    { toFun := fun x => ⟨x.1, by
        have hx : pM x.1 = 0 := x.2
        simp [LinearMap.mem_ker, hx]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let k_to_range : ↥(LinearMap.ker (g.comp pM)) →ₗ[R] LinearMap.range f :=
    { toFun := fun z => ⟨pM z.1, by rw [hfg, LinearMap.mem_ker]; exact z.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  let j : ↥(LinearMap.ker (g.comp pM)) →ₗ[R] M' := ef.symm.toLinearMap.comp k_to_range
  refine ⟨i, j, ?_, ?_, ?_⟩
  · intro x₁ x₂ h
    exact Subtype.ext (congrArg (fun z : ↥(LinearMap.ker (g.comp pM)) => z.1) h)
  · intro w
    obtain ⟨z, hz⟩ := hpM (f w)
    have hker : z ∈ LinearMap.ker (g.comp pM) := by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, hz, ← LinearMap.mem_ker, ← hfg]
      exact ⟨w, rfl⟩
    refine ⟨⟨z, hker⟩, ?_⟩
    apply hf
    have h1 : (ef (j ⟨z, hker⟩) : LinearMap.range f) =
        ⟨pM z, by rw [hfg, LinearMap.mem_ker]; exact hker⟩ := by
      simp [j, k_to_range]
    have hval : f (j ⟨z, hker⟩) = pM z := congrArg Subtype.val h1
    rw [hval, hz]
  · ext ⟨z, hz⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨a, ha⟩, hza⟩
      have hza' : a = z := congrArg Subtype.val hza
      subst hza'
      have hp0 : k_to_range ⟨a, hz⟩ = 0 := Subtype.ext (show pM a = 0 from ha)
      simp [j, hp0]
    · intro hj0
      have h1 : (ef (j ⟨z, hz⟩) : LinearMap.range f) =
          ⟨pM z, by rw [hfg, LinearMap.mem_ker]; exact hz⟩ := by
        simp [j, k_to_range]
      have h2 : ef (j ⟨z, hz⟩) = 0 := by rw [hj0, map_zero]
      have hpm0 : pM z = 0 := congrArg Subtype.val (h1.symm.trans h2)
      exact ⟨⟨z, hpm0⟩, rfl⟩

private lemma isFP_quot {R : Type} [Ring R]
    {M' M M'' : Type} [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
    [Module R M'] [Module R M] [Module R M'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'')
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g)
    (n m : ℕ) (hM' : IsFP R n M') (hM : IsFP R m M) :
    IsFP R (min (n + 1) m) M'' := by
  cases hm : min (n + 1) m with
  | zero =>
      have hm0 : m = 0 := by omega
      subst hm0
      exact isFP_of_surjective_zero hM g hg
  | succ r =>
      have hrn : r ≤ n := by omega
      have hrm : r + 1 ≤ m := by omega
      have hM'r : IsFP R r M' := isFP_of_le hrn hM'
      have hMr : IsFP R (r + 1) M := isFP_of_le hrm hM
      rcases hMr with ⟨P_M, _, _, _, _, pM, hpM, hkerM⟩
      obtain ⟨i, j, hi, hj, hij⟩ := kernel_ses f g hf hfg pM hpM
      have hker_gpM : IsFP R r ↥(LinearMap.ker (g.comp pM)) :=
        isFP_mid_aux r i j hi hj hij hkerM hM'r
      exact ⟨P_M, inferInstance, inferInstance, inferInstance, inferInstance,
        g.comp pM, hg.comp hpM, hker_gpM⟩

private lemma isFP_sub {R : Type} [Ring R]
    {M' M M'' : Type} [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
    [Module R M'] [Module R M] [Module R M'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'')
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g)
    (n m : ℕ) (hM : IsFP R n M) (hM'' : IsFP R (m + 1) M'') :
    IsFP R (min n m) M' := by
  have hkM : IsFP R (min n m) M := isFP_of_le (Nat.min_le_left n m) hM
  have hkM'' : IsFP R (min n m + 1) M'' :=
    isFP_of_le (Nat.succ_le_succ (Nat.min_le_right n m)) hM''
  cases hk : min n m with
  | zero =>
      rw [hk] at hkM hkM''
      rcases hkM with ⟨P_M, _, _, _, _, pM, hpM⟩
      have hker_gpM : IsFP R 0 ↥(LinearMap.ker (g.comp pM)) :=
        isFP_ker_of_surjective hkM'' (g.comp pM) (hg.comp hpM)
      obtain ⟨_, j, _, hj, _⟩ := kernel_ses f g hf hfg pM hpM
      exact isFP_of_surjective_zero hker_gpM j hj
  | succ r =>
      rw [hk] at hkM hkM''
      rcases hkM with ⟨P_M, _, _, _, _, pM, hpM, hkerM⟩
      have hker_gpM : IsFP R (r + 1) ↥(LinearMap.ker (g.comp pM)) :=
        isFP_ker_of_surjective hkM'' (g.comp pM) (hg.comp hpM)
      obtain ⟨i, j, hi, hj, hij⟩ := kernel_ses f g hf hfg pM hpM
      have hres := isFP_quot i j hi hj hij r (r + 1) hkerM hker_gpM
      simpa using hres

end OMA.Proof_mo302509

theorem OMA.solution : type_of% @OMA.S_mo_302509.main := by
  intro R _ M' M M'' _ _ _ _ _ _ f g hf hg hfg
  refine ⟨?_, ?_, ?_⟩
  · intro n m hM hM''
    exact OMA.Proof_mo302509.isFP_sub f g hf hg hfg n m hM hM''
  · intro n m hM' hM''
    exact OMA.Proof_mo302509.isFP_mid_aux (min n m) f g hf hg hfg
      (OMA.Proof_mo302509.isFP_of_le (Nat.min_le_left n m) hM')
      (OMA.Proof_mo302509.isFP_of_le (Nat.min_le_right n m) hM'')
  · intro n m hM' hM
    exact OMA.Proof_mo302509.isFP_quot f g hf hg hfg n m hM' hM
