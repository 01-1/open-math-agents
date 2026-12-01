import OMAStatements.S_mo_506981

namespace OMA.S_mo_506981_Proof

open Matrix
open scoped commutatorElement

/- The affine presentation has six linear generators and three last-column generators.
The diagonal symbols and the last-row symbols represent the identity. -/
private abbrev Gen := Fin 4 × Fin 4

private def word (i j : Fin 4) : FreeGroup Gen := FreeGroup.of (i, j)

private def trivialRel (i j : Fin 4) : FreeGroup Gen :=
  if i = 3 ∨ i = j then word i j else 1

private def commuteRel (i j k l : Fin 4) : FreeGroup Gen :=
  if j ≠ k ∧ i ≠ l then ⁅word i j, word k l⁆ else 1

private def chainRel (i j k : Fin 4) : FreeGroup Gen :=
  if i ≠ 3 ∧ j ≠ 3 ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k then
    ⁅word i j, word j k⁆ * (word i k)⁻¹
  else 1

private def relations : Set (FreeGroup Gen) :=
  Set.range (fun p : Gen => trivialRel p.1 p.2) ∪
  Set.range (fun p : Gen × Gen => commuteRel p.1.1 p.1.2 p.2.1 p.2.2) ∪
  Set.range (fun p : Fin 4 × Gen => chainRel p.1 p.2.1 p.2.2)

private abbrev Γ := PresentedGroup relations

private def gen (i j : Fin 4) : Γ := PresentedGroup.of (i, j)

private lemma triv_gen {i j : Fin 4} (h : i = 3 ∨ i = j) : gen i j = 1 := by
  have hr : trivialRel i j ∈ relations := Or.inl (Or.inl ⟨(i, j), rfl⟩)
  simpa [trivialRel, h, word, gen, PresentedGroup.of] using PresentedGroup.one_of_mem hr

private lemma commute_gen {i j k l : Fin 4} (h₁ : j ≠ k) (h₂ : i ≠ l) :
    Commute (gen i j) (gen k l) := by
  have hr : commuteRel i j k l ∈ relations := Or.inl (Or.inr ⟨((i,j), (k,l)), rfl⟩)
  simpa [commuteRel, h₁, h₂, word, gen, PresentedGroup.of, map_commutatorElement,
    commutatorElement_eq_one_iff_commute] using PresentedGroup.one_of_mem hr

private lemma chain_gen {i j k : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : ⁅gen i j, gen j k⁆ = gen i k := by
  have hr : chainRel i j k ∈ relations := Or.inr ⟨(i,j,k), rfl⟩
  simpa [chainRel, hi, hj, hij, hjk, hik, word, gen, PresentedGroup.of, map_commutatorElement,
    mul_inv_eq_one] using PresentedGroup.one_of_mem hr

private def trans (t : ℝ) (i j : Fin 4) : SpecialLinearGroup (Fin 4) ℂ :=
  if h : i = 3 ∨ i = j then 1
  else SpecialLinearGroup.transvection (fun e => h (Or.inr e)) (if j = 3 then (t : ℂ) else 1)

private lemma trans_coeff (t : ℝ) {i j : Fin 4} (hi : i ≠ 3) (hij : i ≠ j) :
    ((trans t i j : SpecialLinearGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) =
      1 + Matrix.single i j (if j = 3 then (t : ℂ) else 1) := by
  simp [trans, hi, hij, SpecialLinearGroup.transvection_coe]

private lemma commute_trans (t : ℝ) {i j k l : Fin 4} (hjk : j ≠ k) (hil : i ≠ l) :
    Commute (trans t i j) (trans t k l) := by
  by_cases h₁ : i = 3 ∨ i = j
  · simp [trans, h₁]
  by_cases h₂ : k = 3 ∨ k = l
  · simp [trans, h₂]
  apply Subtype.ext
  change ((trans t i j : Matrix (Fin 4) (Fin 4) ℂ) * (trans t k l : Matrix (Fin 4) (Fin 4) ℂ)) =
    (trans t k l : Matrix (Fin 4) (Fin 4) ℂ) * (trans t i j : Matrix (Fin 4) (Fin 4) ℂ)
  rw [trans_coeff t (not_or.mp h₁).1 (not_or.mp h₁).2,
    trans_coeff t (not_or.mp h₂).1 (not_or.mp h₂).2]
  simp only [add_mul, mul_add, mul_one, one_mul,
    Matrix.single_mul_single_of_ne _ _ _ _ hjk, Matrix.single_mul_single_of_ne _ _ _ _ hil.symm,
    add_zero]
  abel

private lemma chain_trans (t : ℝ) {i j k : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅trans t i j, trans t j k⁆ = trans t i k := by
  have h : trans t i j * trans t j k = trans t i k * (trans t j k * trans t i j) := by
    apply Subtype.ext
    change (trans t i j : Matrix (Fin 4) (Fin 4) ℂ) * (trans t j k : Matrix (Fin 4) (Fin 4) ℂ) =
      (trans t i k : Matrix (Fin 4) (Fin 4) ℂ) * ((trans t j k : Matrix (Fin 4) (Fin 4) ℂ) * (trans t i j : Matrix (Fin 4) (Fin 4) ℂ))
    rw [trans_coeff t hi hij, trans_coeff t hj hjk, trans_coeff t hi hik]
    simp only [if_neg hj, add_mul, mul_add, mul_one, one_mul,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hik.symm,
      Matrix.single_mul_single_of_ne _ _ _ _ hjk.symm, add_zero]
    abel
  rw [commutatorElement_def, h]
  group

private lemma trans_rel (t : ℝ) :
    ∀ r ∈ relations, FreeGroup.lift (fun p : Gen => trans t p.1 p.2) r = 1 := by
  intro r hr
  rcases hr with (⟨⟨i,j⟩, rfl⟩ | ⟨⟨⟨i,j⟩,⟨k,l⟩⟩, rfl⟩) | ⟨⟨i,j,k⟩, rfl⟩
  · by_cases h : i = 3 ∨ i = j <;> simp [trivialRel, h, word, trans]
  · by_cases h : j ≠ k ∧ i ≠ l
    · simp [commuteRel, h, word, map_commutatorElement, commutatorElement_eq_one_iff_commute,
        commute_trans t h.1 h.2]
    · simp [commuteRel, h]
  · by_cases h : i ≠ 3 ∧ j ≠ 3 ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k
    · simp [chainRel, h, word, map_commutatorElement,
        chain_trans t h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2]
    · simp [chainRel, h]

private noncomputable def ρ (t : ℝ) : Γ →* GL (Fin 4) ℂ :=
  SpecialLinearGroup.toGL.comp (PresentedGroup.toGroup (trans_rel t))

private lemma ρ_gen (t : ℝ) (i j : Fin 4) :
    ρ t (gen i j) = SpecialLinearGroup.toGL (trans t i j) := by
  simp [ρ, gen, PresentedGroup.toGroup.of]

private lemma continuous_trans (i j : Fin 4) (inv : Bool) :
    Continuous (fun t : ℝ =>
      ((if inv then (SpecialLinearGroup.toGL (trans t i j))⁻¹ else
        SpecialLinearGroup.toGL (trans t i j) : GL (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ)) := by
  by_cases h : i = 3 ∨ i = j
  · cases inv <;> simpa [trans, h] using (continuous_const :
      Continuous (fun _ : ℝ => (1 : Matrix (Fin 4) (Fin 4) ℂ)))
  have hc : Continuous (fun t : ℝ => if j = 3 then (t : ℂ) else (1 : ℂ)) := by
    split_ifs
    · exact Complex.continuous_ofReal
    · exact continuous_const
  have hs (f : ℝ → ℂ) (hf : Continuous f) :
      Continuous (fun t => (1 : Matrix (Fin 4) (Fin 4) ℂ) + Matrix.single i j (f t)) := by
    refine continuous_const.add (continuous_matrix fun a b => ?_)
    simp only [Matrix.single_apply]
    split_ifs
    · exact hf
    · exact continuous_const
  cases inv
  · change Continuous (fun t : ℝ => (trans t i j : Matrix (Fin 4) (Fin 4) ℂ))
    simp only [trans_coeff _ (not_or.mp h).1 (not_or.mp h).2]
    exact hs _ hc
  · simp only [← map_inv, trans, dif_neg h, SpecialLinearGroup.transvection_inv]
    exact hs _ hc.neg

private lemma ρ_continuous (g : Γ) :
    Continuous (fun t : ℝ => (ρ t g : Matrix (Fin 4) (Fin 4) ℂ)) := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective relations g
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simpa only [map_one, Units.val_one] using (continuous_const :
      Continuous (fun _ : ℝ => (1 : Matrix (Fin 4) (Fin 4) ℂ)))
  · intro p
    change Continuous (fun t : ℝ => (ρ t (gen p.1 p.2) : Matrix (Fin 4) (Fin 4) ℂ))
    simpa [ρ_gen] using continuous_trans p.1 p.2 false
  · intro p _
    simp only [map_inv]
    change Continuous (fun t : ℝ => ((ρ t (gen p.1 p.2))⁻¹ : GL (Fin 4) ℂ) |>.val)
    simpa [ρ_gen] using continuous_trans p.1 p.2 true
  · intro a b ha hb
    simpa only [map_mul, Units.val_mul] using ha.matrix_mul hb

private lemma ρ_translation (t : ℝ) :
    (ρ t (gen 0 3) : Matrix (Fin 4) (Fin 4) ℂ) 0 3 = (t : ℂ) := by
  rw [ρ_gen]
  change ((trans t 0 3 : SpecialLinearGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) 0 3 = _
  rw [trans_coeff t (by decide) (by decide)]
  simp [show (0 : Fin 4) ≠ 3 by decide]

/- The off-diagonal entry distinguishes each nonzero parameter from the base representation. -/
private lemma nonRigid : OMA.S_mo_506981.NonRigid (ρ 0) := by
  refine ⟨ρ, rfl, ρ_continuous, ?_⟩
  intro ε hε
  refine ⟨ε / 2, by rw [abs_of_pos (by linarith)]; linarith, ?_⟩
  rintro ⟨P, hP⟩
  have hzero : ρ 0 (gen 0 3) = 1 := by
    simp [ρ_gen, trans, show (0 : Fin 4) ≠ 3 by decide]
  have h := hP (gen 0 3)
  rw [hzero, mul_one, mul_inv_cancel] at h
  have he := ρ_translation (ε / 2)
  rw [h] at he
  have hz : ((ε / 2 : ℝ) : ℂ) = 0 := by
    simpa [Matrix.one_apply, show (0 : Fin 4) ≠ 3 by decide] using he.symm
  have hr : ε / 2 = 0 := by exact_mod_cast hz
  linarith

private lemma infinite_Γ : Infinite Γ := by
  refine Infinite.of_injective (fun n : ℕ => gen 0 3 ^ n) ?_
  intro n m h
  have hp (k : ℕ) :
      (ρ 1 (gen 0 3 ^ k) : Matrix (Fin 4) (Fin 4) ℂ) 0 3 = (k : ℂ) := by
    have hc (z : ℂ) (k : ℕ) :
        (SpecialLinearGroup.transvection (show (0 : Fin 4) ≠ 3 by decide) z) ^ k =
        SpecialLinearGroup.transvection (show (0 : Fin 4) ≠ 3 by decide) (k * z) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, ← SpecialLinearGroup.transvection_add, Nat.cast_succ, add_mul, one_mul]
    rw [map_pow, ρ_gen, ← map_pow]
    have ht : trans 1 0 3 =
        SpecialLinearGroup.transvection (show (0 : Fin 4) ≠ 3 by decide) 1 := by
      simp [trans, show (0 : Fin 4) ≠ 3 by decide]
    rw [ht, hc, mul_one]
    change ((SpecialLinearGroup.transvection (show (0 : Fin 4) ≠ 3 by decide) (k : ℂ) :
      SpecialLinearGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) 0 3 = _
    simp [SpecialLinearGroup.transvection_coe, show (0 : Fin 4) ≠ 3 by decide]
  exact_mod_cast (hp n).symm.trans ((congrArg (fun g : Γ =>
    (ρ 1 g : Matrix (Fin 4) (Fin 4) ℂ) 0 3) h).trans (hp m))

section

open scoped Matrix.Norms.L2Operator
open Filter Matrix

private lemma unitary_close_power {n : ℕ} (a : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    ∃ k : ℕ, 0 < k ∧ ‖(↑(a ^ k) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - 1‖ < 1 / 4 := by
  let M := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  let : ProperSpace M := FiniteDimensional.proper ℂ M
  let s : ℕ → M := fun k => ↑(a ^ k)
  have hs : ∀ k, s k ∈ Metric.closedBall (0 : M) 1 := by
    intro k
    simpa [Metric.mem_closedBall, dist_zero_right, s] using (CStarRing.norm_coe_unitary (a ^ k)).le
  obtain ⟨z, _, φ, hφ, hz⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : M)) (r := 1)) hs
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (1 / 4) (by norm_num)
  let k := φ (N + 1) - φ N
  have hk : φ N < φ (N + 1) := hφ (Nat.lt_succ_self _)
  have he : φ (N + 1) = φ N + k := by dsimp [k]; omega
  refine ⟨k, by dsimp [k]; omega, ?_⟩
  have hd := hN (N + 1) (by omega) N le_rfl
  change dist (s (φ (N + 1))) (s (φ N)) < _ at hd
  rw [dist_eq_norm, he] at hd
  simpa only [s, pow_add, Submonoid.coe_mul, ← mul_sub_one,
    CStarRing.norm_coe_unitary_mul] using hd

private lemma eq_one_of_small_powers {n : ℕ}
    (x : Matrix.unitaryGroup (Fin n) ℂ)
    (h : ∀ k : ℕ, ‖(↑(x ^ k) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ 1 / 2) :
    x = 1 := by
  let M := Matrix (Fin n) (Fin n) ℂ
  let f : ℕ → ℝ := fun k => ‖(↑(x ^ k) : M) - 1‖
  let D := sSup (Set.range f)
  have hB : BddAbove (Set.range f) := ⟨1 / 2, by rintro _ ⟨k, rfl⟩; exact h k⟩
  have hD (k : ℕ) : f k ≤ D := le_csSup hB ⟨k, rfl⟩
  have hstep (k : ℕ) : (3 / 2 : ℝ) * f k ≤ f (k + k) := by
    let y : M := (↑(x ^ k) : M) - 1
    have hy : ‖y‖ ≤ 1 / 2 := h k
    have he : y + y = (↑(x ^ (k + k)) : M) - 1 - y * y := by
      simp only [pow_add, Submonoid.coe_mul, y]
      simp only [sub_mul, mul_sub, mul_one, one_mul]
      abel
    have ht := norm_sub_le ((↑(x ^ (k + k)) : M) - 1) (y * y)
    rw [← he, ← two_smul ℝ y, norm_smul] at ht
    rw [show ‖(2 : ℝ)‖ = 2 by norm_num] at ht
    have hm := norm_mul_le y y
    have hnn := norm_nonneg y
    change (3 / 2 : ℝ) * ‖y‖ ≤ ‖(↑(x ^ (k + k)) : M) - 1‖
    have hyy := mul_le_mul_of_nonneg_right hy hnn
    linarith
  have hD' : D ≤ D * (2 / 3) := by
    apply csSup_le (Set.range_nonempty f)
    rintro _ ⟨k, rfl⟩
    linarith [hstep k, hD (k + k)]
  have h1 : f 1 = 0 := by
    have hn : 0 ≤ f 1 := norm_nonneg _
    linarith [hD 1]
  apply Subtype.ext
  change (↑x : M) = 1
  exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa only [f, pow_one] using h1))

private lemma conj_pow_of_central_commutator {G : Type} [Group G] {a b c : G}
    (h : ⁅a, b⁆ = c) (ha : Commute a c) (r : ℕ) :
    MulAut.conj (a ^ r) b = c ^ r * b := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', map_mul, MulAut.mul_apply, ih, map_mul, map_pow,
      conj_eq_commutatorElement_mul (g₁ := a) (g₂ := b), h]
    rw [show MulAut.conj a c = c by simp [MulAut.conj_apply, ha.eq, mul_assoc],
      pow_succ, mul_assoc]

private lemma commutator_pow_of_central {G : Type} [Group G] {a b c : G}
    (h : ⁅a, b⁆ = c) (ha : Commute a c) (hb : Commute c b) (k l : ℕ) :
    ⁅a ^ k, b ^ l⁆ = c ^ (k * l) := by
  have he := congrArg (fun z => z ^ l) (conj_pow_of_central_commutator h ha k)
  rw [← map_pow, (hb.pow_left k).mul_pow, conj_eq_commutatorElement_mul, ← pow_mul] at he
  exact mul_right_cancel he

/- If a power of the first factor is close to the identity, bi-invariance of the operator norm
keeps all powers of the corresponding central commutator close to the identity. -/
private lemma central_commutator_torsion {m : ℕ}
    {a b c : Matrix.unitaryGroup (Fin m) ℂ} (h : ⁅a, b⁆ = c)
    (ha : Commute a c) (hb : Commute c b) : ∃ k : ℕ, 0 < k ∧ c ^ k = 1 := by
  cases m with
  | zero => exact ⟨1, Nat.one_pos, Subsingleton.elim _ _⟩
  | succ n =>
    let M := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
    obtain ⟨k, hk, hsmall⟩ := unitary_close_power a
    refine ⟨k, hk, eq_one_of_small_powers (c ^ k) ?_⟩
    intro l
    have hmul : a ^ k * b ^ l = (c ^ k) ^ l * (b ^ l * a ^ k) := by
      have hh := congrArg (fun z => z ^ l) (conj_pow_of_central_commutator h ha k)
      rw [← map_pow, ((hb.pow_left k)).mul_pow, MulAut.conj_apply] at hh
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (fun z => z * a ^ k) hh
    let u : Matrix.unitaryGroup (Fin (n + 1)) ℂ := a ^ k
    let v : Matrix.unitaryGroup (Fin (n + 1)) ℂ := b ^ l
    have he : ((↑(a ^ k * b ^ l) : M) - ↑(b ^ l * a ^ k)) =
        ((↑((c ^ k) ^ l) : M) - 1) * (↑(v * u) : M) := by
      rw [hmul]
      simp only [sub_mul, one_mul, Submonoid.coe_mul, u, v]
    have he' : ((↑(a ^ k * b ^ l) : M) - ↑(b ^ l * a ^ k)) =
        ((↑u : M) - 1) * (↑v : M) - (↑v : M) * ((↑u : M) - 1) := by
      simp only [Submonoid.coe_mul, u, v]
      simp only [sub_mul, mul_sub, mul_one, one_mul]
      abel
    have ht := norm_sub_le (((↑u : M) - 1) * (↑v : M)) ((↑v : M) * ((↑u : M) - 1))
    rw [← he', he, CStarRing.norm_mul_coe_unitary, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul] at ht
    change ‖(↑((c ^ k) ^ l) : M) - 1‖ ≤ 1 / 2
    exact ht.trans (by change ‖(↑(a ^ k) : M) - 1‖ + _ ≤ _; linarith)

end

open scoped commutatorElement
open Matrix

/- These are the elementary root relations in rank two, with three coordinate indices. -/
private structure Roots (R G : Type) [CommRing R] [Group G] where
  x : Fin 3 → Fin 3 → R → G
  diag : ∀ i r, x i i r = 1
  zero : ∀ i j, x i j 0 = 1
  add : ∀ i j a b, x i j (a + b) = x i j a * x i j b
  comm : ∀ {i j k l}, j ≠ k → i ≠ l → ∀ a b, Commute (x i j a) (x k l b)
  chain : ∀ {i j k}, i ≠ j → j ≠ k → i ≠ k → ∀ a b, ⁅x i j a, x j k b⁆ = x i k (a * b)

namespace Roots

variable {R S G H : Type} [CommRing R] [CommRing S] [Group G] [Group H]

private lemma indices {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (l : Fin 3) : l = i ∨ l = j ∨ l = k := by omega

private lemma third {i j : Fin 3} (hij : i ≠ j) : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

private def elements (X : Roots R G) : Set G := Set.range (fun p : Fin 3 × Fin 3 × R =>
  X.x p.1 p.2.1 p.2.2)

private def Generates (X : Roots R G) : Prop := Subgroup.closure X.elements = ⊤

private lemma mem_elements (X : Roots R G) (i j : Fin 3) (a : R) :
    X.x i j a ∈ X.elements := ⟨(i, j, a), rfl⟩

private lemma top_le (X : Roots R G) (hX : X.Generates) (K : Subgroup G)
    (hK : ∀ i j a, X.x i j a ∈ K) : ⊤ ≤ K := by
  rw [← hX]
  exact (Subgroup.closure_le _).mpr (by rintro _ ⟨⟨i, j, a⟩, rfl⟩; exact hK i j a)

private lemma hom_ext (X : Roots R G) (hX : X.Generates) {f g : G →* H}
    (h : ∀ i j a, f (X.x i j a) = g (X.x i j a)) : f = g := by
  ext u
  exact X.top_le hX (f.eqLocus g) h (Subgroup.mem_top u)

private lemma neg (X : Roots R G) (i j : Fin 3) (a : R) : X.x i j (-a) = (X.x i j a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← X.add, neg_add_cancel, X.zero]

private lemma perfect (X : Roots R G) (hX : X.Generates) : commutator G = ⊤ := by
  refine top_unique (X.top_le hX _ fun i j a => ?_)
  by_cases hij : i = j
  · subst j
    rw [X.diag]
    exact one_mem _
  obtain ⟨k, hik, hjk⟩ := third hij
  rw [← mul_one a, ← X.chain hik hjk.symm hij]
  rw [commutator_eq_closure]
  exact Subgroup.subset_closure ⟨X.x i k a, X.x k j 1, rfl⟩

private def restrict (X : Roots R G) (K : Subgroup G)
    (hK : ∀ i j r, X.x i j r ∈ K) : Roots R K where
  x i j r := ⟨X.x i j r, hK i j r⟩
  diag i r := Subtype.ext (X.diag i r)
  zero i j := Subtype.ext (X.zero i j)
  add i j a b := Subtype.ext (X.add i j a b)
  comm h₁ h₂ a b := Subtype.ext (X.comm h₁ h₂ a b).eq
  chain h₁ h₂ h₃ a b := Subtype.ext (X.chain h₁ h₂ h₃ a b)

private def span (X : Roots R G) : Roots R (Subgroup.closure X.elements) :=
  X.restrict _ (fun i j a => Subgroup.subset_closure (X.mem_elements i j a))

private lemma generates_span (X : Roots R G) : X.span.Generates := by
  refine top_unique fun ⟨g, hg⟩ _ => ?_
  have h : Subgroup.closure X.elements ≤ (Subgroup.closure X.span.elements).map
      (Subgroup.closure X.elements).subtype :=
    (Subgroup.closure_le _).mpr (by
      rintro _ ⟨⟨i, j, a⟩, rfl⟩
      exact ⟨X.span.x i j a, Subgroup.subset_closure (X.span.mem_elements i j a), rfl⟩)
  obtain ⟨z, hz, he⟩ := h hg
  exact (Subtype.ext he : z = ⟨g, hg⟩) ▸ hz

private def baseChange (X : Roots R G) (f : S →ₙ+* R) : Roots S G where
  x i j r := X.x i j (f r)
  diag i r := X.diag i _
  zero i j := by rw [map_zero, X.zero]
  add i j a b := by rw [map_add, X.add]
  comm h₁ h₂ a b := X.comm h₁ h₂ _ _
  chain h₁ h₂ h₃ a b := by rw [map_mul, X.chain h₁ h₂ h₃]

private lemma conj_comm {a b : G} (h : Commute a b) : MulAut.conj a b = b := by
  simp only [MulAut.conj_apply, h.eq, mul_assoc, mul_inv_cancel, mul_one]

private lemma conj_chain (X : Roots R G) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    MulAut.conj (X.x i j a) (X.x j k b) = X.x i k (a * b) * X.x j k b := by
  rw [conj_eq_commutatorElement_mul, X.chain hij hjk hik]

private lemma conj_chain_rev (X : Roots R G) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    MulAut.conj (X.x j k b) (X.x i j a) = X.x i k (-(a * b)) * X.x i j a := by
  rw [conj_eq_commutatorElement_mul, X.neg, ← X.chain hij hjk hik, commutatorElement_inv]

private abbrev PairWord (R : Type) := FreeGroup (Bool × R)

private abbrev SL2 (R : Type) [CommRing R] := SpecialLinearGroup (Fin 2) R

private def upper (a : R) : PairWord R := FreeGroup.of (false, a)
private def lower (a : R) : PairWord R := FreeGroup.of (true, a)

private def pair (X : Roots R G) (i j : Fin 3) : PairWord R →* G :=
  FreeGroup.lift fun p => if p.1 then X.x j i p.2 else X.x i j p.2

private def mat : PairWord R →* SL2 R :=
  FreeGroup.lift fun p => if p.1 then SpecialLinearGroup.transvection
    (one_ne_zero : (1 : Fin 2) ≠ 0) p.2 else SpecialLinearGroup.transvection
    (zero_ne_one : (0 : Fin 2) ≠ 1) p.2

private lemma pair_upper (X : Roots R G) (i j : Fin 3) (a : R) :
    X.pair i j (upper a) = X.x i j a := by simp [pair, upper]

private lemma pair_lower (X : Roots R G) (i j : Fin 3) (a : R) :
    X.pair i j (lower a) = X.x j i a := by simp [pair, lower]

private lemma mat_upper (a : R) : mat (upper a) =
    SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) a := by simp [mat, upper]

private lemma mat_lower (a : R) : mat (lower a) =
    SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) a := by simp [mat, lower]

private def col (X : Roots R G) (i j k : Fin 3) (v : Fin 2 → R) : G :=
  X.x i k (v 0) * X.x j k (v 1)

private def row (X : Roots R G) (i j k : Fin 3) (v : Fin 2 → R) : G :=
  X.x k i (v 0) * X.x k j (v 1)

private lemma column_mulVec (M : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R) (i : Fin 2) :
    (M *ᵥ v) i = M i 0 * v 0 + M i 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma row_vecMul (M : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R) (i : Fin 2) :
    (v ᵥ* M) i = v 0 * M 0 i + v 1 * M 1 i := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma matrix_mul₂ (A B : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma pair_action_upp (X : Roots R G) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a : R) (v : Fin 2 → R) :
    MulAut.conj (X.pair i j (upper a)) (X.col i j k v) =
      X.col i j k ((mat (upper a) : Matrix (Fin 2) (Fin 2) R) *ᵥ v) ∧
    MulAut.conj (X.pair i j (upper a)) (X.row i j k v) =
      X.row i j k (v ᵥ* (↑((mat (upper a))⁻¹) : Matrix (Fin 2) (Fin 2) R)) := by
  rw [X.pair_upper, mat_upper, SpecialLinearGroup.transvection_inv]
  constructor
  · rw [col, map_mul, conj_comm (X.comm hij.symm hik a _), X.conj_chain hij hjk hik]
    simp [col, column_mulVec, SpecialLinearGroup.transvection_coe, X.add, mul_assoc]
  · rw [row, map_mul, X.conj_chain_rev hik.symm hij hjk.symm,
      conj_comm (X.comm hjk hij a _)]
    simp only [row, row_vecMul, SpecialLinearGroup.transvection_coe, Matrix.add_apply]
    have h₀ : (0 : Fin 2) ≠ 1 := zero_ne_one
    have h₁ : (1 : Fin 2) ≠ 0 := one_ne_zero
    simp [h₀, h₁, mul_neg, X.add]
    rw [(X.comm hjk hik.symm _ _ : Commute (X.x k j (-(v 0 * a))) (X.x k i (v 0))).eq]
    ac_rfl

private lemma pair_action_low (X : Roots R G) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a : R) (v : Fin 2 → R) :
    MulAut.conj (X.pair i j (lower a)) (X.col i j k v) =
      X.col i j k ((mat (lower a) : Matrix (Fin 2) (Fin 2) R) *ᵥ v) ∧
    MulAut.conj (X.pair i j (lower a)) (X.row i j k v) =
      X.row i j k (v ᵥ* (↑((mat (lower a))⁻¹) : Matrix (Fin 2) (Fin 2) R)) := by
  rw [X.pair_lower, mat_lower, SpecialLinearGroup.transvection_inv]
  constructor
  · rw [col, map_mul, X.conj_chain hij.symm hik hjk, conj_comm (X.comm hij hjk a _)]
    have he := (X.comm hik.symm hjk _ _ : Commute (X.x j k (a * v 0)) (X.x i k (v 0))).eq
    rw [he]
    simp [col, column_mulVec, SpecialLinearGroup.transvection_coe, X.add, mul_assoc, add_comm]
  · rw [row, map_mul, conj_comm (X.comm hik hij.symm a _), X.conj_chain_rev hjk.symm hij.symm hik.symm]
    simp [row, row_vecMul, SpecialLinearGroup.transvection_coe, mul_neg, X.add, mul_assoc, add_comm]

/- The subgroups linking the two coordinates to the third carry the natural and dual actions
of the two-by-two matrix of a word. -/
private lemma pair_action (X : Roots R G) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (w : PairWord R) (v : Fin 2 → R) :
    MulAut.conj (X.pair i j w) (X.col i j k v) =
      X.col i j k ((mat w : Matrix (Fin 2) (Fin 2) R) *ᵥ v) ∧
    MulAut.conj (X.pair i j w) (X.row i j k v) =
      X.row i j k (v ᵥ* (↑((mat w)⁻¹) : Matrix (Fin 2) (Fin 2) R)) := by
  revert v
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · intro v
    simp
  · rintro ⟨b, a⟩ v
    cases b
    · exact X.pair_action_upp hij hjk hik a v
    · exact X.pair_action_low hij hjk hik a v
  · rintro ⟨b, a⟩ _ v
    cases b
    · have h₁ : X.pair i j ((FreeGroup.of (false, a))⁻¹) = X.pair i j (upper (-a)) := by
        change X.pair i j ((upper a)⁻¹) = _
        rw [map_inv, X.pair_upper, X.pair_upper, X.neg]
      have h₂ : mat ((FreeGroup.of (false, a))⁻¹) = mat (upper (-a)) := by
        change mat ((upper a)⁻¹) = _
        rw [map_inv, mat_upper, mat_upper, SpecialLinearGroup.transvection_inv]
      rw [h₁, h₂]
      exact X.pair_action_upp hij hjk hik (-a) v
    · have h₁ : X.pair i j ((FreeGroup.of (true, a))⁻¹) = X.pair i j (lower (-a)) := by
        change X.pair i j ((lower a)⁻¹) = _
        rw [map_inv, X.pair_lower, X.pair_lower, X.neg]
      have h₂ : mat ((FreeGroup.of (true, a))⁻¹) = mat (lower (-a)) := by
        change mat ((lower a)⁻¹) = _
        rw [map_inv, mat_lower, mat_lower, SpecialLinearGroup.transvection_inv]
      rw [h₁, h₂]
      exact X.pair_action_low hij hjk hik (-a) v
  · intro w z hw hz v
    constructor
    · simp only [map_mul, MulAut.mul_apply, (hz v).1, (hw _).1,
        Matrix.mulVec_mulVec]
      rfl
    · simp only [map_mul, MulAut.mul_apply, (hz v).2, (hw _).2,
        _root_.mul_inv_rev, Matrix.vecMul_vecMul]
      rfl

private lemma hom_ext_of_links (X : Roots R G) (hX : X.Generates)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {f g : G →* H}
    (hi : ∀ a, f (X.x i k a) = g (X.x i k a))
    (hj : ∀ a, f (X.x j k a) = g (X.x j k a))
    (hi' : ∀ a, f (X.x k i a) = g (X.x k i a))
    (hj' : ∀ a, f (X.x k j a) = g (X.x k j a)) : f = g := by
  apply X.hom_ext hX
  intro l m a
  rcases indices hij hjk hik l with rfl | rfl | rfl <;>
    rcases indices hij hjk hik m with rfl | rfl | rfl
  all_goals first
    | simp only [X.diag, map_one]
    | exact hi a
    | exact hj a
    | exact hi' a
    | exact hj' a
    | rw [← mul_one a, ← X.chain hik hjk.symm hij, map_commutatorElement,
        map_commutatorElement, hi, hj']
    | rw [← mul_one a, ← X.chain hjk hik.symm hij.symm, map_commutatorElement,
        map_commutatorElement, hj, hi']

/- The four linking roots determine conjugation on the whole group because their commutators
give the two remaining roots. -/
private lemma pair_conj_eq (X : Roots R G) (hX : X.Generates)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {w z : PairWord R} (h : mat w = mat z) :
    MulAut.conj (X.pair i j w) = MulAut.conj (X.pair i j z) := by
  have hc (v : Fin 2 → R) :
      MulAut.conj (X.pair i j w) (X.col i j k v) =
        MulAut.conj (X.pair i j z) (X.col i j k v) := by
    rw [(X.pair_action hij hjk hik w v).1, (X.pair_action hij hjk hik z v).1, h]
  have hr (v : Fin 2 → R) :
      MulAut.conj (X.pair i j w) (X.row i j k v) =
        MulAut.conj (X.pair i j z) (X.row i j k v) := by
    rw [(X.pair_action hij hjk hik w v).2, (X.pair_action hij hjk hik z v).2, h]
  apply MulEquiv.toMonoidHom_injective
  apply X.hom_ext_of_links hX hij hjk hik
  · intro a
    simpa [col, X.zero] using hc ![a, 0]
  · intro a
    simpa [col, X.zero] using hc ![0, a]
  · intro a
    simpa [row, X.zero] using hr ![a, 0]
  · intro a
    simpa [row, X.zero] using hr ![0, a]

private abbrev Mat2 (R : Type) := Matrix (Fin 2) (Fin 2) R

private lemma mat_upper_val (a : R) : (↑(mat (upper a)) : Mat2 R) = !![1, a; 0, 1] := by
  rw [mat_upper, SpecialLinearGroup.transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma mat_lower_val (a : R) : (↑(mat (lower a)) : Mat2 R) = !![1, 0; a, 1] := by
  rw [mat_lower, SpecialLinearGroup.transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private def swapWord (u : Rˣ) : PairWord R :=
  upper (-(u : R)) * lower (↑u⁻¹ : R) * upper (-(u : R))

private def diagWord (u : Rˣ) : PairWord R := swapWord u * (swapWord (1 : Rˣ))⁻¹

private lemma mat_swap_val (u : Rˣ) :
    (↑(mat (swapWord u)) : Mat2 R) = !![0, -(u : R); ↑u⁻¹, 0] := by
  rw [swapWord, map_mul, map_mul]
  change ((mat (upper (-(u : R)))).1 * (mat (lower (↑u⁻¹ : R))).1 *
      (mat (upper (-(u : R)))).1) = _
  rw [mat_upper_val, mat_lower_val, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp

private lemma mat_swap_inv_val (u : Rˣ) :
    ((mat (swapWord u))⁻¹).1 = !![0, (u : R); -(↑u⁻¹ : R), 0] := by
  rw [SpecialLinearGroup.SL2_inv_expl (mat (swapWord u))]
  change !![(mat (swapWord u)).1 1 1, -(mat (swapWord u)).1 0 1;
    -(mat (swapWord u)).1 1 0, (mat (swapWord u)).1 0 0] = _
  rw [mat_swap_val]
  simp

private lemma mat_diag_val (u : Rˣ) :
    (↑(mat (diagWord u)) : Mat2 R) = !![(u : R), 0; 0, ↑u⁻¹] := by
  rw [diagWord, map_mul, map_inv]
  change (mat (swapWord u)).1 * ((mat (swapWord (1 : Rˣ)))⁻¹).1 = _
  rw [mat_swap_val, mat_swap_inv_val, Matrix.mul_fin_two]
  simp

private lemma mat_diag_inv_val (u : Rˣ) :
    ((mat (diagWord u))⁻¹).1 = !![(↑u⁻¹ : R), 0; 0, (u : R)] := by
  rw [SpecialLinearGroup.SL2_inv_expl (mat (diagWord u))]
  change !![(mat (diagWord u)).1 1 1, -(mat (diagWord u)).1 0 1;
    -(mat (diagWord u)).1 1 0, (mat (diagWord u)).1 0 0] = _
  rw [mat_diag_val]
  simp

private lemma pivot (A : SL2 R) (u : Rˣ) (h : A.1 0 0 = (u : R)) :
    A = mat (diagWord u * lower (A.1 1 0 * ↑u) * upper ((↑u⁻¹ : R) * A.1 0 1)) := by
  have hd := A.2
  rw [Matrix.det_fin_two, h] at hd
  have hd' : A.1 1 1 = (↑u⁻¹ : R) * (1 + A.1 1 0 * A.1 0 1) := by
    calc
      _ = (↑u⁻¹ : R) * (↑u * A.1 1 1) := by simp
      _ = _ := by congr 1; linear_combination hd
  rw [map_mul, map_mul]
  apply Subtype.ext
  change A.1 = (mat (diagWord u)).1 * (mat (lower (A.1 1 0 * ↑u))).1 *
    (mat (upper ((↑u⁻¹ : R) * A.1 0 1))).1
  rw [mat_diag_val, mat_upper_val, mat_lower_val, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using h
  · simp
  · simp [mul_comm (A.1 1 0)]
  · simpa [add_mul, mul_add, add_comm, mul_assoc, mul_comm, mul_left_comm] using hd'

private def Reindexes (X : Roots R G) (g : G) (p : Equiv.Perm (Fin 3)) : Prop :=
  ∀ i j, ∃ f : Equiv.Perm R, ∀ a, MulAut.conj g (X.x i j a) = X.x (p i) (p j) (f a)

private lemma reindexes_one (X : Roots R G) : X.Reindexes 1 1 := by
  intro i j
  exact ⟨1, by simp⟩

private lemma reindexes_mul (X : Roots R G) {g h : G} {p q : Equiv.Perm (Fin 3)}
    (hg : X.Reindexes g p) (hh : X.Reindexes h q) : X.Reindexes (g * h) (p * q) := by
  intro i j
  obtain ⟨f, hf⟩ := hh i j
  obtain ⟨e, he⟩ := hg (q i) (q j)
  exact ⟨e * f, fun a => by simp only [map_mul, MulAut.mul_apply, Equiv.Perm.mul_apply, hf, he]⟩

private lemma reindexes_inv (X : Roots R G) {g : G} {p : Equiv.Perm (Fin 3)}
    (hg : X.Reindexes g p) : X.Reindexes g⁻¹ p⁻¹ := by
  intro i j
  obtain ⟨f, hf⟩ := hg (p⁻¹ i) (p⁻¹ j)
  refine ⟨f⁻¹, fun a => ?_⟩
  have h := hf (f⁻¹ a)
  change MulAut.conj g (X.x (p.symm i) (p.symm j) (f.symm a)) =
    X.x (p (p.symm i)) (p (p.symm j)) (f (f.symm a)) at h
  simp only [Equiv.apply_symm_apply] at h
  change MulAut.conj g⁻¹ (X.x i j a) = X.x (p.symm i) (p.symm j) (f.symm a)
  simpa only [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_apply] using
    (congrArg (MulAut.conj g⁻¹) h).symm

private lemma reindexes_of_links (X : Roots R G) {g : G} {p : Equiv.Perm (Fin 3)}
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (u v u' v' : Rˣ)
    (hi : ∀ a, MulAut.conj g (X.x i k a) = X.x (p i) (p k) ((u : R) * a))
    (hj : ∀ a, MulAut.conj g (X.x j k a) = X.x (p j) (p k) ((v : R) * a))
    (hi' : ∀ a, MulAut.conj g (X.x k i a) = X.x (p k) (p i) ((u' : R) * a))
    (hj' : ∀ a, MulAut.conj g (X.x k j a) = X.x (p k) (p j) ((v' : R) * a)) :
    X.Reindexes g p := by
  intro l m
  rcases indices hij hjk hik l with rfl | rfl | rfl <;>
    rcases indices hij hjk hik m with rfl | rfl | rfl
  · exact ⟨1, by simp [X.diag]⟩
  · refine ⟨(u * v').mulLeft, fun a => ?_⟩
    rw [← mul_one a, ← X.chain hik hjk.symm hij, map_commutatorElement, hi, hj',
      X.chain (p.injective.ne hik) (p.injective.ne hjk.symm) (p.injective.ne hij)]
    simp [Units.mulLeft, mul_right_comm]
  · exact ⟨u.mulLeft, hi⟩
  · refine ⟨(v * u').mulLeft, fun a => ?_⟩
    rw [← mul_one a, ← X.chain hjk hik.symm hij.symm, map_commutatorElement, hj, hi',
      X.chain (p.injective.ne hjk) (p.injective.ne hik.symm) (p.injective.ne hij.symm)]
    simp [Units.mulLeft, mul_right_comm]
  · exact ⟨1, by simp [X.diag]⟩
  · exact ⟨v.mulLeft, hj⟩
  · exact ⟨u'.mulLeft, hi'⟩
  · exact ⟨v'.mulLeft, hj'⟩
  · exact ⟨1, by simp [X.diag]⟩

private lemma reindexes_diag (X : Roots R G) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (u : Rˣ) :
    X.Reindexes (X.pair i j (diagWord u)) 1 := by
  refine X.reindexes_of_links hij hjk hik u u⁻¹ u⁻¹ u ?_ ?_ ?_ ?_
  · intro a
    simpa [col, X.zero, column_mulVec, mat_diag_val] using
      (X.pair_action hij hjk hik (diagWord u) ![a, 0]).1
  · intro a
    simpa [col, X.zero, column_mulVec, mat_diag_val] using
      (X.pair_action hij hjk hik (diagWord u) ![0, a]).1
  · intro a
    have hr := (X.pair_action hij hjk hik (diagWord u) ![a, 0]).2
    rw [mat_diag_inv_val] at hr
    simpa [row, X.zero, row_vecMul, mul_comm] using hr
  · intro a
    have hr := (X.pair_action hij hjk hik (diagWord u) ![0, a]).2
    rw [mat_diag_inv_val] at hr
    simpa [row, X.zero, row_vecMul, mul_comm] using hr

private lemma reindexes_swap (X : Roots R G) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    X.Reindexes (X.pair i j (swapWord (1 : Rˣ))) (Equiv.swap i j) := by
  have hs : Equiv.swap i j k = k := Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm
  refine X.reindexes_of_links hij hjk hik 1 (-1) 1 (-1) ?_ ?_ ?_ ?_
  · intro a
    simpa [col, X.zero, column_mulVec, mat_swap_val, hs] using
      (X.pair_action hij hjk hik (swapWord (1 : Rˣ)) ![a, 0]).1
  · intro a
    simpa [col, X.zero, column_mulVec, mat_swap_val, hs] using
      (X.pair_action hij hjk hik (swapWord (1 : Rˣ)) ![0, a]).1
  · intro a
    have hr := (X.pair_action hij hjk hik (swapWord (1 : Rˣ)) ![a, 0]).2
    rw [mat_swap_inv_val] at hr
    simpa [row, X.zero, row_vecMul, hs] using hr
  · intro a
    have hr := (X.pair_action hij hjk hik (swapWord (1 : Rˣ)) ![0, a]).2
    rw [mat_swap_inv_val] at hr
    simpa [row, X.zero, row_vecMul, hs] using hr

private lemma pair_factor (X : Roots R G) (hX : X.Generates)
    (hR : ∀ a b : R, IsUnit (1 + a * b) ∨ IsUnit b) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    ∃ (m : G) (p : Equiv.Perm (Fin 3)) (c d : R),
      X.Reindexes m p ∧ p k = k ∧
      MulAut.conj (X.x i j a * X.x j i b) =
        MulAut.conj (m * X.x j i c * X.x i j d) := by
  let w := upper a * lower b
  let A := mat w
  have hmA : A.1 = !![1 + a * b, a; b, 1] := by
    change (mat (upper a * lower b)).1 = _
    rw [map_mul]
    change (mat (upper a)).1 * (mat (lower b)).1 = _
    rw [mat_upper_val, mat_lower_val, Matrix.mul_fin_two]
    simp
  have ha : A.1 0 0 = 1 + a * b := by rw [hmA]; rfl
  have hb : A.1 1 0 = b := by rw [hmA]; rfl
  rcases hR a b with ⟨u, hu⟩ | ⟨u, hu⟩
  · let c := A.1 1 0 * (u : R)
    let d := (↑u⁻¹ : R) * A.1 0 1
    refine ⟨X.pair i j (diagWord u), 1, c, d, X.reindexes_diag hij hjk hik u, rfl, ?_⟩
    have hm : mat w = mat (diagWord u * lower c * upper d) :=
      pivot A u (ha.trans hu.symm)
    simpa only [w, map_mul, X.pair_upper, X.pair_lower] using
      X.pair_conj_eq hX hij hjk hik hm
  · let s := swapWord (1 : Rˣ)
    let B := (mat s)⁻¹ * A
    have hB : B.1 0 0 = (u : R) := by
      change ((((mat (swapWord (1 : Rˣ)))⁻¹).1) * A.1) 0 0 = (u : R)
      rw [mat_swap_inv_val, matrix_mul₂, hb]
      simpa using hu.symm
    let c := B.1 1 0 * (u : R)
    let d := (↑u⁻¹ : R) * B.1 0 1
    refine ⟨X.pair i j (s * diagWord u), Equiv.swap i j, c, d, ?_,
      Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm, ?_⟩
    · simpa only [map_mul, mul_one] using
        X.reindexes_mul (X.reindexes_swap hij hjk hik) (X.reindexes_diag hij hjk hik u)
    have hm : mat w = mat ((s * diagWord u) * lower c * upper d) := by
      have hh := pivot B u hB
      simp only [map_mul] at hh ⊢
      calc A = mat s * B := by simp [B]
           _ = _ := by rw [hh]; simp only [c, d, mul_assoc]
    simpa only [w, map_mul, X.pair_upper, X.pair_lower] using
      X.pair_conj_eq hX hij hjk hik hm

open scoped Pointwise

private def rootHom (X : Roots R G) (i j : Fin 3) : Multiplicative R →* G where
  toFun a := X.x i j a.toAdd
  map_one' := X.zero i j
  map_mul' a b := X.add i j a.toAdd b.toAdd

private def pairSubgroup (X : Roots R G) (i j k l : Fin 3) (hj : j ≠ k) (hi : i ≠ l) :
    Subgroup G :=
  ((X.rootHom i j).noncommCoprod (X.rootHom k l) (fun a b => X.comm hj hi a.toAdd b.toAdd)).range

private abbrev colSubgroup (X : Roots R G) : Subgroup G :=
  X.pairSubgroup 1 0 2 0 (by decide) (by decide)

private abbrev rowSubgroup (X : Roots R G) : Subgroup G :=
  X.pairSubgroup 0 1 0 2 (by decide) (by decide)

private abbrev levi (X : Roots R G) : Subgroup G := (X.pair 1 2).range

private lemma col_mem (X : Roots R G) (v : Fin 2 → R) :
    X.col 1 2 0 v ∈ X.colSubgroup :=
  ⟨(Multiplicative.ofAdd (v 0), Multiplicative.ofAdd (v 1)), rfl⟩

private lemma row_mem (X : Roots R G) (v : Fin 2 → R) :
    X.row 1 2 0 v ∈ X.rowSubgroup :=
  ⟨(Multiplicative.ofAdd (v 0), Multiplicative.ofAdd (v 1)), rfl⟩

private lemma col_mem_iff (X : Roots R G) (y : G) :
    y ∈ X.colSubgroup ↔ ∃ v, X.col 1 2 0 v = y := by
  constructor
  · rintro ⟨⟨a,b⟩, rfl⟩
    exact ⟨![a.toAdd,b.toAdd], rfl⟩
  · rintro ⟨v, rfl⟩
    exact X.col_mem v

private lemma row_mem_iff (X : Roots R G) (y : G) :
    y ∈ X.rowSubgroup ↔ ∃ v, X.row 1 2 0 v = y := by
  constructor
  · rintro ⟨⟨a,b⟩, rfl⟩
    exact ⟨![a.toAdd,b.toAdd], rfl⟩
  · rintro ⟨v, rfl⟩
    exact X.row_mem v

private lemma root_mem_col (X : Roots R G) (i : Fin 3) (a : R) :
    X.x i 0 a ∈ X.colSubgroup := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · simpa only [X.diag] using (one_mem X.colSubgroup)
  · simpa [col, X.zero] using X.col_mem ![a, 0]
  · simpa [col, X.zero] using X.col_mem ![0, a]

private lemma root_mem_row (X : Roots R G) (i : Fin 3) (a : R) :
    X.x 0 i a ∈ X.rowSubgroup := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · simpa only [X.diag] using (one_mem X.rowSubgroup)
  · simpa [row, X.zero] using X.row_mem ![a, 0]
  · simpa [row, X.zero] using X.row_mem ![0, a]

private lemma root_mem_levi (X : Roots R G) {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) (a : R) :
    X.x i j a ∈ X.levi := by
  have hi' : i = 1 ∨ i = 2 := by omega
  have hj' : j = 1 ∨ j = 2 := by omega
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
  · rw [X.diag]; exact one_mem _
  · exact ⟨upper a, X.pair_upper 1 2 a⟩
  · exact ⟨lower a, X.pair_lower 1 2 a⟩
  · rw [X.diag]; exact one_mem _

private lemma levi_preserves (X : Roots R G) (w : PairWord R) :
    (∀ y ∈ X.colSubgroup, MulAut.conj (X.pair 1 2 w) y ∈ X.colSubgroup) ∧
    (∀ y ∈ X.rowSubgroup, MulAut.conj (X.pair 1 2 w) y ∈ X.rowSubgroup) := by
  constructor
  · intro y hy
    obtain ⟨v, rfl⟩ := (X.col_mem_iff y).mp hy
    rw [(X.pair_action (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) w v).1]
    exact X.col_mem _
  · intro y hy
    obtain ⟨v, rfl⟩ := (X.row_mem_iff y).mp hy
    rw [(X.pair_action (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) w v).2]
    exact X.row_mem _

private lemma levi_normalizes (X : Roots R G) :
    X.levi ≤ Subgroup.normalizer (X.colSubgroup : Set G) ∧
      X.levi ≤ Subgroup.normalizer (X.rowSubgroup : Set G) := by
  constructor
  · rintro _ ⟨w, rfl⟩
    refine Subgroup.mem_normalizer_iff.mpr (fun y => ⟨(X.levi_preserves w).1 y, ?_⟩)
    intro hy
    simpa [map_inv, MulAut.conj_apply, mul_assoc] using
      (X.levi_preserves w⁻¹).1 _ hy
  · rintro _ ⟨w, rfl⟩
    refine Subgroup.mem_normalizer_iff.mpr (fun y => ⟨(X.levi_preserves w).2 y, ?_⟩)
    intro hy
    simpa [map_inv, MulAut.conj_apply, mul_assoc] using
      (X.levi_preserves w⁻¹).2 _ hy

private def monomialSet (X : Roots R G) : Set G := {g | ∃ p, X.Reindexes g p}

private lemma finite_monomial_conj [Finite R] (X : Roots R G) (hX : X.Generates) :
    (MulAut.conj '' X.monomialSet).Finite := by
  classical
  let : Finite X.elements := Set.finite_coe_iff.mp (Set.finite_range _)
  let f : (MulAut.conj '' X.monomialSet) → (Fin 3 × Fin 3 × R → X.elements) :=
    fun m t => ⟨m.val (X.x t.1 t.2.1 t.2.2), by
      obtain ⟨g, ⟨p, hp⟩, hg⟩ := m.property
      obtain ⟨e, he⟩ := hp t.1 t.2.1
      rw [← hg, he]
      exact X.mem_elements _ _ _⟩
  refine Set.finite_coe_iff.mpr (Finite.of_injective f ?_)
  intro m n h
  apply Subtype.ext
  apply MulEquiv.toMonoidHom_injective
  apply X.hom_ext hX
  intro i j a
  exact congrArg Subtype.val (congrFun h (i,j,a))

private lemma finite_levi_conj [Finite R] (X : Roots R G) (hX : X.Generates) :
    (MulAut.conj '' (X.levi : Set G)).Finite := by
  classical
  let f : PairWord R → MulAut G := fun w => MulAut.conj (X.pair 1 2 w)
  have he : f.FactorsThrough (mat : PairWord R → SL2 R) :=
    fun _ _ h => X.pair_conj_eq hX (k := 0) (by decide) (by decide) (by decide) h
  obtain ⟨e, h⟩ := (Function.factorsThrough_iff f).mp he
  refine (Set.finite_range e).subset ?_
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  exact ⟨mat w, (congrFun h w).symm⟩

private lemma finite_parabolic_conj [Finite R] (X : Roots R G) (hX : X.Generates) :
    (MulAut.conj '' (↑(X.levi ⊔ X.rowSubgroup) : Set G)).Finite := by
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ X.levi_normalizes.2]
  have hv : (X.rowSubgroup : Set G).Finite := Set.finite_range _
  refine ((X.finite_levi_conj hX).mul (hv.image MulAut.conj)).subset ?_
  rintro _ ⟨_, ⟨l, hl, v, hv', rfl⟩, rfl⟩
  exact ⟨MulAut.conj l, ⟨l, hl, rfl⟩, MulAut.conj v, ⟨v, hv', rfl⟩, (map_mul _ _ _).symm⟩

private lemma normal_form_step (X : Roots R G) (hX : X.Generates)
    (hR : ∀ a b : R, IsUnit (1 + a * b) ∨ IsUnit b) (i j : Fin 3) (a : R)
    {u : G} (hu : u ∈ X.colSubgroup) :
    ∃ m ∈ X.monomialSet, ∃ v ∈ X.colSubgroup, ∃ q ∈ X.levi ⊔ X.rowSubgroup,
      MulAut.conj (X.x i j a * u) = MulAut.conj (m * v * q) := by
  let B := X.colSubgroup ⊔ X.levi
  let P := X.levi ⊔ X.rowSubgroup
  have hb (g : G) (hg : g ∈ B) :
      ∃ v ∈ X.colSubgroup, ∃ l ∈ X.levi, v * l = g := by
    change g ∈ (↑(X.colSubgroup ⊔ X.levi) : Set G) at hg
    rwa [Subgroup.coe_mul_of_right_le_normalizer_left _ _ X.levi_normalizes.1] at hg
  have hB (i j : Fin 3) (a : R) (hi : i ≠ 0) : X.x i j a ∈ B := by
    by_cases hj : j = 0
    · subst j
      exact (show X.colSubgroup ≤ B from le_sup_left) (X.root_mem_col i a)
    · exact (show X.levi ≤ B from le_sup_right) (X.root_mem_levi hi hj a)
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      exact ⟨1, ⟨1, X.reindexes_one⟩, u, hu, 1, one_mem _, by simp [X.diag]⟩
    have hj₀ : (0 : Fin 3) ≠ j := Ne.symm hj
    obtain ⟨k, hk, hjk⟩ := third hj₀
    obtain ⟨b, c, rfl⟩ : ∃ b c : R, X.x k 0 b * X.x j 0 c = u := by
      obtain ⟨v, rfl⟩ := (X.col_mem_iff u).mp hu
      have h : (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1) := by omega
      obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
      · exact ⟨v 1, v 0, (X.comm (by decide : (0 : Fin 3) ≠ 1)
          (by decide : (2 : Fin 3) ≠ 0) _ _).eq⟩
      · exact ⟨v 0, v 1, rfl⟩
    obtain ⟨m, p, c', d, hm, hpk, he⟩ := X.pair_factor hX hR hj₀ hjk hk a c
    let z := X.x k j (-(b * a)) * X.x k 0 b
    have hz : MulAut.conj m⁻¹ z ∈ B := by
      obtain ⟨f, hf⟩ := X.reindexes_inv hm k j
      obtain ⟨e, hE⟩ := X.reindexes_inv hm k 0
      have hp : p⁻¹ k = k := by
        change p.symm k = k
        exact (p.symm_apply_eq).mpr hpk.symm
      simpa only [z, map_mul, hf, hE, hp] using
        B.mul_mem (hB k (p⁻¹ j) (f (-(b * a))) hk.symm) (hB k (p⁻¹ 0) (e b) hk.symm)
    obtain ⟨v, hv, l, hl, hvl⟩ := hb
      (MulAut.conj m⁻¹ z * X.x j 0 c') (B.mul_mem hz ((show X.colSubgroup ≤ B from le_sup_left) (X.root_mem_col j c')))
    refine ⟨m, ⟨p, hm⟩, v, hv, l * X.x 0 j d,
      P.mul_mem ((show X.levi ≤ P from le_sup_left) hl)
        ((show X.rowSubgroup ≤ P from le_sup_right) (X.root_mem_row j d)), ?_⟩
    calc
      MulAut.conj (X.x 0 j a * (X.x k 0 b * X.x j 0 c)) =
          MulAut.conj (z * (X.x 0 j a * X.x j 0 c)) := by
        have h := X.conj_chain_rev hk.symm hj₀ hjk.symm b a
        dsimp only [z]
        rw [← h]
        simp [MulAut.conj_apply, mul_assoc]
      _ = MulAut.conj (z * (m * X.x j 0 c' * X.x 0 j d)) := by
        simp only [map_mul] at he ⊢
        rw [he]
      _ = MulAut.conj (m * (v * l) * X.x 0 j d) := by
        rw [hvl, MulAut.conj_apply]
        simp [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  · obtain ⟨v, hv, l, hl, he⟩ :=
      hb (X.x i j a * u) (B.mul_mem (hB i j a hi) ((show X.colSubgroup ≤ B from le_sup_left) hu))
    exact ⟨1, ⟨1, X.reindexes_one⟩, v, hv, l, (show X.levi ≤ P from le_sup_left) hl, by rw [one_mul, he]⟩

/- Modulo the center, every element factors into an element permuting root subgroups, an element
of the first column subgroup, and an element generated by the roots outside that column. -/
private lemma normal_form (X : Roots R G) (hX : X.Generates)
    (hR : ∀ a b : R, IsUnit (1 + a * b) ∨ IsUnit b) (g : G) :
    ∃ m ∈ X.monomialSet, ∃ u ∈ X.colSubgroup, ∃ q ∈ X.levi ⊔ X.rowSubgroup,
      MulAut.conj g = MulAut.conj (m * u * q) := by
  let Good := fun y : G => ∃ m ∈ X.monomialSet, ∃ u ∈ X.colSubgroup,
    ∃ q ∈ X.levi ⊔ X.rowSubgroup, MulAut.conj y = MulAut.conj (m * u * q)
  have step (i j : Fin 3) (a : R) (y : G) (hy : Good y) : Good (X.x i j a * y) := by
    obtain ⟨m, ⟨p, hm⟩, u, hu, q, hq, he⟩ := hy
    obtain ⟨f, hf⟩ := X.reindexes_inv hm i j
    have hmove : X.x i j a * m = m * X.x (p⁻¹ i) (p⁻¹ j) (f a) := by
      rw [← hf, MulAut.conj_apply]
      simp [mul_assoc]
    obtain ⟨m', ⟨p', hp'⟩, v, hv, q', hq', he'⟩ :=
      X.normal_form_step hX hR (p⁻¹ i) (p⁻¹ j) (f a) hu
    refine ⟨m * m', ⟨p * p', X.reindexes_mul hm hp'⟩, v, hv, q' * q, mul_mem hq' hq, ?_⟩
    calc
      MulAut.conj (X.x i j a * y) = MulAut.conj (X.x i j a * (m * u * q)) := by
        simp only [map_mul, he]
      _ = MulAut.conj (m * (X.x (p⁻¹ i) (p⁻¹ j) (f a) * u) * q) := by
        rw [← mul_assoc, ← mul_assoc, hmove]
        simp only [mul_assoc]
      _ = MulAut.conj (m * (m' * v * q') * q) := by
        simpa only [map_mul] using congrArg (fun t => MulAut.conj m * t * MulAut.conj q) he'
      _ = _ := by simp only [mul_assoc]
  have hg : g ∈ Subgroup.closure X.elements := hX ▸ Subgroup.mem_top g
  refine Subgroup.closure_induction_left (p := fun y _ => Good y) ?_ ?_ ?_ hg
  · exact ⟨1, ⟨1, X.reindexes_one⟩, 1, one_mem _, 1, one_mem _, by simp⟩
  · rintro _ ⟨⟨i,j,a⟩,rfl⟩ y _ hy
    exact step i j a y hy
  · rintro _ ⟨⟨i,j,a⟩,rfl⟩ y _ hy
    rw [← X.neg]
    exact step i j (-a) y hy

private lemma finite_conj_range [Finite R] (X : Roots R G) (hX : X.Generates)
    (hR : ∀ a b : R, IsUnit (1 + a * b) ∨ IsUnit b) :
    (Set.range (MulAut.conj : G → MulAut G)).Finite := by
  have hu : (X.colSubgroup : Set G).Finite := Set.finite_range _
  refine (((X.finite_monomial_conj hX).mul (hu.image MulAut.conj)).mul
    (X.finite_parabolic_conj hX)).subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨m,hm,u,hu',q,hq,he⟩ := X.normal_form hX hR g
  refine ⟨MulAut.conj m * MulAut.conj u,
    ⟨MulAut.conj m, ⟨m,hm,rfl⟩, MulAut.conj u, ⟨u,hu',rfl⟩, rfl⟩,
    MulAut.conj q, ⟨q,hq,rfl⟩, ?_⟩
  simpa only [map_mul] using he.symm

/- Finitely many inner automorphisms give finitely many commutators. Schur's theorem applies
because the root elements generate and each is itself a commutator. -/
private lemma finite_local [Finite R] (X : Roots R G) (hX : X.Generates)
    (hR : ∀ a b : R, IsUnit (1 + a * b) ∨ IsUnit b) : Finite G := by
  let Q := Set.range (MulAut.conj : G → MulAut G)
  let : Finite Q := Set.finite_coe_iff.mp (X.finite_conj_range hX hR)
  let f : G × G → G := fun ab => ⁅ab.1, ab.2⁆
  let j : G × G → Q × Q := fun ab => (⟨MulAut.conj ab.1, ⟨ab.1,rfl⟩⟩, ⟨MulAut.conj ab.2, ⟨ab.2,rfl⟩⟩)
  have hswap {a a' b : G} (h : MulAut.conj a = MulAut.conj a') : ⁅a, b⁆ = ⁅a', b⁆ := by
    have he := congrArg (fun t : MulAut G => t b) h
    simp only [conj_eq_commutatorElement_mul, mul_left_inj] at he
    exact he
  have hf : f.FactorsThrough j := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ h
    have ha : MulAut.conj a = MulAut.conj a' := congrArg (fun p : Q × Q => p.1.val) h
    have hb : MulAut.conj b = MulAut.conj b' := congrArg (fun p : Q × Q => p.2.val) h
    have hb' := congrArg (fun x : G => x⁻¹) (hswap (b := a') hb)
    exact (hswap ha).trans (by simpa only [commutatorElement_inv] using hb')
  obtain ⟨e, he⟩ := (Function.factorsThrough_iff f).mp hf
  have hf' : (commutatorSet G).Finite := (Set.finite_range e).subset (by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨j (a,b), (congrFun he (a,b)).symm⟩)
  let : Finite (commutatorSet G) := Set.finite_coe_iff.mp hf'
  have hc : Finite (commutator G) := inferInstance
  rw [X.perfect hX] at hc
  exact Finite.of_injective (fun g => (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup G)))
    (fun _ _ h => congrArg Subtype.val h)

private lemma commute_nonopposite (X : Roots R G) {i j k l : Fin 3} {a b : R}
    (h : a * b = 0) (hne : i ≠ l ∨ j ≠ k) : Commute (X.x i j a) (X.x k l b) := by
  by_cases hij : i = j
  · subst j
    rw [X.diag]
    exact Commute.one_left _
  by_cases hkl : k = l
  · subst l
    rw [X.diag]
    exact Commute.one_right _
  by_cases hjk : j = k
  · subst k
    have hil : i ≠ l := hne.resolve_right (not_not_intro rfl)
    rw [← commutatorElement_eq_one_iff_commute, X.chain hij hkl hil, h, X.zero]
  by_cases hil : i = l
  · subst l
    apply Commute.symm
    rw [← commutatorElement_eq_one_iff_commute, X.chain hkl hij (Ne.symm hjk), mul_comm b a, h, X.zero]
  exact X.comm hjk hil a b

/- Opposite roots from distinct ring factors also commute, by factoring through a third index. -/
private lemma commute_disjoint (X : Roots R G) {i j k l : Fin 3} {a b e : R}
    (hab : a * b = 0) (heb : e * b = 0) (hae : a * e = a) :
    Commute (X.x i j a) (X.x k l b) := by
  by_cases h : i ≠ l ∨ j ≠ k
  · exact X.commute_nonopposite hab h
  have hil : i = l := by by_contra hn; exact h (Or.inl hn)
  have hjk : j = k := by by_contra hn; exact h (Or.inr hn)
  subst k l
  by_cases hij : i = j
  · subst j
    rw [X.diag]
    exact Commute.one_left _
  obtain ⟨d, hid, hjd⟩ := third hij
  have hd₁ := X.commute_nonopposite (i := i) (j := d) (k := j) (l := i) hab (Or.inr hjd.symm)
  have hd₂ := X.commute_nonopposite (i := d) (j := j) (k := j) (l := i) heb (Or.inl hid.symm)
  rw [← hae, ← X.chain hid hjd.symm hij]
  exact (((hd₁.mul_left hd₂).mul_left hd₁.inv_left).mul_left hd₂.inv_left)

private lemma finite_sup_of_commute (K L : Subgroup G) [Finite K] [Finite L]
    (h : K ≤ Subgroup.centralizer (L : Set G)) : (↑(K ⊔ L) : Set G).Finite := by
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _
    (h.trans (Subgroup.centralizer_le_normalizer (L : Set G)))]
  have hk : (K : Set G).Finite := Set.finite_coe_iff.mpr (inferInstance : Finite K)
  have hl : (L : Set G).Finite := Set.finite_coe_iff.mpr (inferInstance : Finite L)
  exact hk.mul hl

private lemma finite_crt {a b : ℕ} (h : a.Coprime b)
    (ih₁ : ∀ (H : Type) [Group H] (X : Roots (ZMod a) H), X.Generates → Finite H)
    (ih₂ : ∀ (H : Type) [Group H] (X : Roots (ZMod b) H), X.Generates → Finite H)
    (X : Roots (ZMod (a * b)) G) (hX : X.Generates) : Finite G := by
  let e := ZMod.chineseRemainder h
  let f : ZMod a →ₙ+* ZMod (a * b) :=
    { toFun := fun x => e.symm (x, 0)
      map_zero' := e.symm.map_zero
      map_add' := fun x y => by simpa using e.symm.map_add (x, 0) (y, 0)
      map_mul' := fun x y => by simpa using e.symm.map_mul (x, 0) (y, 0) }
  let g : ZMod b →ₙ+* ZMod (a * b) :=
    { toFun := fun y => e.symm (0, y)
      map_zero' := e.symm.map_zero
      map_add' := fun x y => by simpa using e.symm.map_add (0, x) (0, y)
      map_mul' := fun x y => by simpa using e.symm.map_mul (0, x) (0, y) }
  have hfg (x : ZMod a) (y : ZMod b) : f x * g y = 0 := by
    change e.symm (x, 0) * e.symm (0, y) = 0
    rw [← map_mul]
    simp
  have hf (x : ZMod a) : f x * f 1 = f x := by
    rw [← map_mul, mul_one]
  let X₁ := X.baseChange f
  let X₂ := X.baseChange g
  let K := Subgroup.closure X₁.elements
  let L := Subgroup.closure X₂.elements
  let : Finite K := ih₁ K X₁.span X₁.generates_span
  let : Finite L := ih₂ L X₂.span X₂.generates_span
  have hKL : K ≤ Subgroup.centralizer (L : Set G) := by
    change Subgroup.closure X₁.elements ≤ Subgroup.centralizer (Subgroup.closure X₂.elements : Set G)
    rw [Subgroup.centralizer_closure]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨i,j,x⟩, rfl⟩
    change X₁.x i j x ∈ Subgroup.centralizer X₂.elements
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨⟨k,l,y⟩, rfl⟩
    exact (X.commute_disjoint (i := i) (j := j) (k := k) (l := l)
      (hfg x y) (hfg 1 y) (hf x)).symm.eq
  have htop : K ⊔ L = ⊤ := by
    apply top_unique (X.top_le hX _ fun i j r => ?_)
    have hr : r = f (e r).1 + g (e r).2 := by
      change r = e.symm ((e r).1, 0) + e.symm (0, (e r).2)
      rw [← map_add]
      simp
    rw [hr, X.add]
    exact mul_mem ((show K ≤ K ⊔ L from le_sup_left) (Subgroup.subset_closure (X₁.mem_elements i j (e r).1)))
      ((show L ≤ K ⊔ L from le_sup_right) (Subgroup.subset_closure (X₂.mem_elements i j (e r).2)))
  have ht := finite_sup_of_commute K L hKL
  rw [htop, Subgroup.coe_top] at ht
  exact Set.finite_univ_iff.mp ht

private lemma prime_pow_pivot {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (a b : ZMod (p ^ k)) :
    IsUnit (1 + a * b) ∨ IsUnit b := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases h : p ∣ b.val
  · left
    have h' : ¬ p ∣ 1 + a.val * b.val := by
      intro hd
      exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h a.val)).mpr hd)
    have he : (↑(1 + a.val * b.val) : ZMod (p ^ k)) = 1 + a * b := by
      push_cast
      simp
    rw [← he]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr h'
  · right
    rw [← ZMod.natCast_zmod_val b]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr h

private lemma finite_zmod : ∀ n : ℕ, n ≠ 0 →
    ∀ (G : Type) [Group G] (X : Roots (ZMod n) G), X.Generates → Finite G := by
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
  · intro p k hp hk _ G _ X hX
    let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    exact X.finite_local hX (prime_pow_pivot hp hk)
  · intro h
    exact (h rfl).elim
  · intro _ G _ X hX
    exact X.finite_local hX (fun _ b => Or.inr (by
      have hb : b = 1 := Subsingleton.elim _ _
      rw [hb]
      exact isUnit_one))
  · intro a b ha hb h ih₁ ih₂ _ G _ X hX
    have h₁ := ih₁ (by omega)
    have h₂ := ih₂ (by omega)
    exact finite_crt h h₁ h₂ X hX

end Roots

open scoped Pointwise

private lemma unitary_gen_torsion {m : ℕ} (σ : Γ →* Matrix.unitaryGroup (Fin m) ℂ)
    (i j : Fin 4) : ∃ k : ℕ, 0 < k ∧ σ (gen i j) ^ k = 1 := by
  by_cases h : i = 3 ∨ i = j
  · exact ⟨1, Nat.one_pos, by simp [triv_gen h]⟩
  have hi := (not_or.mp h).1
  have hij := (not_or.mp h).2
  obtain ⟨k, hk, hik, hkj⟩ : ∃ k : Fin 4, k ≠ 3 ∧ i ≠ k ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  exact central_commutator_torsion
    (by rw [← map_commutatorElement, chain_gen hi hk hik hkj hij])
    ((commute_gen hik.symm hij).map σ) ((commute_gen hkj.symm hij).map σ)

private lemma castSucc_ne_three (i : Fin 3) : i.castSucc ≠ (3 : Fin 4) :=
  Fin.castSucc_ne_last i

private def unitaryRoots {m N : ℕ} [NeZero N] (σ : Γ →* Matrix.unitaryGroup (Fin m) ℂ)
    (hpow : ∀ i j : Fin 4, σ (gen i j) ^ N = 1) :
    Roots (ZMod N) (Matrix.unitaryGroup (Fin m) ℂ) where
  x i j a := σ (gen i.castSucc j.castSucc) ^ a.val
  diag i a := by simp [triv_gen (Or.inr rfl)]
  zero i j := by simp
  add i j a b := by
    rw [ZMod.val_add, ← pow_eq_pow_mod _ (hpow _ _), pow_add]
  comm h₁ h₂ a b :=
    ((commute_gen ((Fin.castSucc_injective 3).ne h₁) ((Fin.castSucc_injective 3).ne h₂)).map σ).pow_pow _ _
  chain {i j k} hij hjk hik a b := by
    have hij' := (Fin.castSucc_injective 3).ne hij
    have hjk' := (Fin.castSucc_injective 3).ne hjk
    have hik' := (Fin.castSucc_injective 3).ne hik
    have h := chain_gen (castSucc_ne_three i) (castSucc_ne_three j) hij' hjk' hik'
    have h' : ⁅σ (gen i.castSucc j.castSucc), σ (gen j.castSucc k.castSucc)⁆ =
        σ (gen i.castSucc k.castSucc) := by
      rw [← map_commutatorElement, h]
    rw [commutator_pow_of_central h' ((commute_gen hij'.symm hik').map σ)
      ((commute_gen hjk'.symm hik').map σ), ZMod.val_mul, ← pow_eq_pow_mod _ (hpow _ _)]

private lemma unitaryRoots_one {m N : ℕ} [NeZero N] (σ : Γ →* Matrix.unitaryGroup (Fin m) ℂ)
    (hpow : ∀ i j : Fin 4, σ (gen i j) ^ N = 1) (i j : Fin 3) :
    (unitaryRoots σ hpow).x i j 1 = σ (gen i.castSucc j.castSucc) := by
  change σ (gen i.castSucc j.castSucc) ^ (1 : ZMod N).val = _
  rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 (hpow _ _), pow_one]

private lemma normalizer_of_preserves_finite {G : Type} [Group G] {K : Subgroup G} [Finite K]
    (g : G) (h : ∀ x ∈ K, MulAut.conj g x ∈ K) : g ∈ Subgroup.normalizer (K : Set G) := by
  let f : K → K := fun x => ⟨MulAut.conj g x, h _ x.property⟩
  have hf : Function.Injective f := fun x y he =>
    Subtype.ext ((MulAut.conj g).injective (congrArg Subtype.val he))
  have hf' := Finite.surjective_of_injective hf
  refine Subgroup.mem_normalizer_iff.mpr (fun x => ⟨h x, fun hx => ?_⟩)
  obtain ⟨y, hy⟩ := hf' ⟨g * x * g⁻¹, hx⟩
  have hxy : (y : G) = x := (MulAut.conj g).injective (congrArg Subtype.val hy)
  exact hxy ▸ y.property

set_option maxHeartbeats 1000000 in
private lemma unitary_finite (m : ℕ) (σ : Γ →* Matrix.unitaryGroup (Fin m) ℂ) :
    (Set.range σ).Finite := by
  classical
  let U := Matrix.unitaryGroup (Fin m) ℂ
  choose n hn hp using unitary_gen_torsion σ
  let N := ∏ p : Gen, n p.1 p.2
  have hN : 0 < N := Finset.prod_pos fun p _ => hn p.1 p.2
  let : NeZero N := ⟨hN.ne'⟩
  have hpow (i j : Fin 4) : σ (gen i j) ^ N = 1 := by
    obtain ⟨d, hd⟩ : n i j ∣ N :=
      Finset.dvd_prod_of_mem (fun p : Gen => n p.1 p.2) (Finset.mem_univ (i, j))
    rw [hd, pow_mul, hp i j, one_pow]
  let X := unitaryRoots σ hpow
  let K := Subgroup.closure X.elements
  let : Finite K := Roots.finite_zmod N hN.ne' K X.span X.generates_span
  -- The last-column generators span a finite abelian normal subgroup of the image.
  let τ : Fin 3 → U := fun i => σ (gen i.castSucc 3)
  let V := Subgroup.closure (Set.range τ)
  have hτ (i : Fin 3) : τ i ∈ V := Subgroup.subset_closure ⟨i, rfl⟩
  let C := fun i => Subgroup.zpowers (τ i)
  have hV : V = ⨆ i, C i := by
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (iSup_le fun i => Subgroup.zpowers_le.mpr (hτ i))
    rintro _ ⟨i, rfl⟩
    exact (le_iSup C i : C i ≤ ⨆ i, C i) (Subgroup.mem_zpowers (τ i))
  have hcomm : Pairwise fun i j : Fin 3 => ∀ x y : U, x ∈ C i → y ∈ C j → Commute x y := by
    rintro i j _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ((commute_gen (Ne.symm (castSucc_ne_three j)) (castSucc_ne_three i)).map σ).zpow_zpow a b
  let : ∀ i, Finite (C i) := fun i =>
    Set.finite_coe_iff.mp ((isOfFinOrder_iff_pow_eq_one.mpr
      ⟨N, hN, hpow i.castSucc 3⟩ : IsOfFinOrder (τ i)).finite_zpowers)
  have hfV : (V : Set U).Finite := by
    rw [hV, ← Subgroup.noncommPiCoprod_range (hcomm := hcomm)]
    exact Set.finite_range _
  let : Finite V := Set.finite_coe_iff.mp hfV
  let B := Subgroup.normalizer (V : Set U)
  have hnormal (i j : Fin 3) : σ (gen i.castSucc j.castSucc) ∈ B := by
    by_cases hij : i = j
    · subst j
      rw [triv_gen (Or.inr rfl), map_one]
      exact one_mem _
    let g := σ (gen i.castSucc j.castSucc)
    apply normalizer_of_preserves_finite (K := V)
    change V ≤ V.comap (MulAut.conj g).toMonoidHom
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨k, rfl⟩
    change MulAut.conj g (τ k) ∈ V
    by_cases h : j = k
    · subst k
      have hh := chain_gen (castSucc_ne_three i) (castSucc_ne_three j)
        ((Fin.castSucc_injective 3).ne hij) (castSucc_ne_three j) (castSucc_ne_three i)
      rw [conj_eq_commutatorElement_mul]
      have h' : ⁅g, τ j⁆ = τ i := by
        simpa only [g, τ, map_commutatorElement] using congrArg σ hh
      rw [h']
      exact mul_mem (hτ i) (hτ j)
    · rw [Roots.conj_comm ((commute_gen ((Fin.castSucc_injective 3).ne h)
        (castSucc_ne_three i)).map σ)]
      exact hτ k
  have hK : K ≤ B := (Subgroup.closure_le _).mpr (by
    rintro _ ⟨⟨i,j,a⟩, rfl⟩
    exact B.pow_mem (hnormal i j) a.val)
  have hfin : (↑(K ⊔ V) : Set U).Finite := by
    rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hK]
    have hfK : (K : Set U).Finite := Set.finite_coe_iff.mpr (inferInstance : Finite K)
    exact hfK.mul hfV
  apply hfin.subset
  rintro _ ⟨g, rfl⟩
  change g ∈ (K ⊔ V).comap σ
  apply PresentedGroup.generated_by relations
  rintro ⟨i,j⟩
  change σ (gen i j) ∈ K ⊔ V
  by_cases hi : i = 3
  · rw [triv_gen (Or.inl hi), map_one]
    exact one_mem _
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (show _ ≠ Fin.last 3 from hi)
  by_cases hj : j = 3
  · subst j
    exact (show V ≤ K ⊔ V from le_sup_right) (hτ i)
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (show _ ≠ Fin.last 3 from hj)
  apply (show K ≤ K ⊔ V from le_sup_left)
  rw [← unitaryRoots_one σ hpow i j]
  exact Subgroup.subset_closure (X.mem_elements i j 1)

end OMA.S_mo_506981_Proof

open OMA.S_mo_506981_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_506981.main := by
  have hrels : relations.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  let : Finite relations := Set.finite_coe_iff.mp hrels
  exact ⟨Γ, inferInstance, infinite_Γ, inferInstance, ⟨4, ρ 0, nonRigid⟩, unitary_finite⟩
