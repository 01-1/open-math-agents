import OMAStatements.S_mo_315653

namespace OMA.P_mo_315653

open OMA.S_mo_315653

section Counterexample

abbrev Γ := Lex (ℕ →₀ ℤ)
abbrev K := HahnSeries Γ ℚ

private def valSubringBase : Subring K where
  carrier := { x : K | (0 : WithTop Γ) ≤ x.orderTop }
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    change (0 : WithTop Γ) ≤ (a + b).orderTop
    exact le_trans (le_min ha hb) HahnSeries.min_orderTop_le_orderTop_add
  neg_mem' {a} ha := by simpa [HahnSeries.orderTop_neg] using ha
  mul_mem' {a b} ha hb := by
    have hmul : (a * b).orderTop = a.orderTop + b.orderTop := by
      simp only [← HahnSeries.addVal_apply]
      exact (HahnSeries.addVal Γ ℚ).map_mul a b
    change (0 : WithTop Γ) ≤ (a * b).orderTop
    rw [hmul]
    exact add_nonneg ha hb

private lemma mem_valSubringBase (x : K) : x ∈ valSubringBase ↔ (0 : WithTop Γ) ≤ x.orderTop :=
  Iff.rfl

private lemma valSubring_mem_or_inv_mem (x : K) :
    x ∈ valSubringBase ∨ x⁻¹ ∈ valSubringBase := by
  by_cases hx : x = 0
  · left; simp [hx, valSubringBase]
  have hinv : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hmul : x.order + x⁻¹.order = 0 := by
    rw [← HahnSeries.order_mul hx hinv, mul_inv_cancel₀ hx, HahnSeries.order_one]
  rcases le_total (0 : Γ) x.order with h | h
  · left
    rw [mem_valSubringBase, ← HahnSeries.order_eq_orderTop_of_ne_zero hx, ← WithTop.coe_zero]
    exact WithTop.coe_le_coe.mpr h
  · right
    have h0 : (0 : Γ) ≤ x⁻¹.order := by
      have : x⁻¹.order = -x.order := eq_neg_of_add_eq_zero_right hmul
      rw [this]
      exact neg_nonneg.mpr h
    rw [mem_valSubringBase, ← HahnSeries.order_eq_orderTop_of_ne_zero hinv, ← WithTop.coe_zero]
    exact WithTop.coe_le_coe.mpr h0

private noncomputable def A : ValuationSubring K :=
  ValuationSubring.ofSubring valSubringBase valSubring_mem_or_inv_mem

private lemma mem_A_iff (x : K) : x ∈ A ↔ (0 : WithTop Γ) ≤ x.orderTop := by
  rw [A, ValuationSubring.mem_ofSubring, mem_valSubringBase]

private lemma mem_A_of_ne {x : K} (hx : x ≠ 0) : x ∈ A ↔ (0 : Γ) ≤ x.order := by
  rw [mem_A_iff, ← HahnSeries.order_eq_orderTop_of_ne_zero hx, ← WithTop.coe_zero,
    WithTop.coe_le_coe]

private noncomputable def e (k : ℕ) : Γ := toLex (Finsupp.single k (1 : ℤ))

private lemma e_pos (k : ℕ) : (0 : Γ) < e k := by
  rw [Finsupp.Lex.lt_iff]
  refine ⟨k, fun j hj => ?_, ?_⟩
  · simp [e, hj.ne']
  · simp [e]

private noncomputable def tVal (k : ℕ) : K := HahnSeries.single (e k) (1 : ℚ)

private lemma tVal_ne_zero (k : ℕ) : tVal k ≠ 0 := by
  simp [tVal]

private lemma tVal_mem_A (k : ℕ) : tVal k ∈ A := by
  rw [mem_A_of_ne (tVal_ne_zero k)]
  simp only [tVal, HahnSeries.order_single one_ne_zero]
  exact (e_pos k).le

private noncomputable def t (k : ℕ) : A := ⟨tVal k, tVal_mem_A k⟩

private lemma single_one_pow (g : Γ) : ∀ n : ℕ, (HahnSeries.single g (1 : ℚ)) ^ n = HahnSeries.single (n • g) 1
  | 0 => by simp [HahnSeries.single_zero_one]
  | n + 1 => by
    rw [pow_succ, single_one_pow g n, HahnSeries.single_mul_single, one_mul, succ_nsmul, add_comm]

private lemma e_sub_pos {k m : ℕ} (hkm : k < m) : (0 : Γ) < e k - e m := by
  rw [Finsupp.Lex.lt_iff]
  refine ⟨k, fun j hj => ?_, ?_⟩
  · simp [e, hj.ne', (hj.trans hkm).ne']
  · simp [e, hkm.ne]

private lemma nsmul_e_lt {k m : ℕ} (hkm : k < m) (n : ℕ) : n • e m < e k := by
  rw [Finsupp.Lex.lt_iff]
  refine ⟨k, fun j hj => ?_, ?_⟩
  · induction n with
    | zero => simp [e, hj.ne']
    | succ n ih =>
      simp only [succ_nsmul, ofLex_add, Finsupp.coe_add, Pi.add_apply] at ih ⊢
      simp [e, hj.ne', (hj.trans hkm).ne'] at ih ⊢
      exact ih
  · induction n with
    | zero => simp [e]
    | succ n ih =>
      simp only [succ_nsmul, ofLex_add, Finsupp.coe_add, Pi.add_apply] at ih ⊢
      simp [e, hkm.ne'] at ih ⊢
      exact ih

private lemma ofLex_nsmul_apply (n : ℕ) (g : Γ) (i : ℕ) :
    ofLex (n • g) i = (n : ℤ) * ofLex g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [succ_nsmul, ih, add_mul, one_mul]

private lemma ofLex_sub_apply (a b : Γ) (i : ℕ) :
    ofLex (a - b) i = ofLex a i - ofLex b i := rfl

private lemma not_wellFoundedGT_A : ¬ WellFoundedGT (RadicalIdeals A) := by
  intro hwf
  let chain : ℕ → RadicalIdeals A := fun k => ⟨Ideal.radical (Ideal.span {t k}), Ideal.radical_isRadical _⟩
  have hstrict : StrictMono chain := by
    intro k m hkm
    refine lt_of_le_of_ne ?_ ?_
    · change Ideal.radical (Ideal.span {t k}) ≤ Ideal.radical (Ideal.span {t m})
      refine Ideal.radical_mono ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      have hd_mem : HahnSeries.single (e k - e m) (1 : ℚ) ∈ A := by
        rw [mem_A_of_ne (by simp), HahnSeries.order_single one_ne_zero]
        exact (e_sub_pos hkm).le
      refine ⟨⟨HahnSeries.single (e k - e m) 1, hd_mem⟩, Subtype.ext ?_⟩
      simp [t, tVal, HahnSeries.single_mul_single]
    · intro heq
      have hmem : t m ∈ Ideal.radical (Ideal.span {t k}) := by
        have hmem_m : t m ∈ (chain m).1 := Ideal.le_radical (Ideal.subset_span rfl)
        rwa [← heq] at hmem_m
      rcases hmem with ⟨n, hn⟩
      rw [Ideal.mem_span_singleton] at hn
      rcases hn with ⟨r, hr⟩
      have hpow_eq : (t m ^ n : A).1 = HahnSeries.single (n • e m) 1 := by
        simp only [SubmonoidClass.coe_pow, t, tVal]
        exact single_one_pow (e m) n
      have hr0 : r.1 ≠ 0 := by
        intro h0
        have : (t m ^ n : A).1 = 0 := by rw [hr]; simp [h0]
        rw [hpow_eq] at this
        exact (by simp : HahnSeries.single (n • e m) (1 : ℚ) ≠ 0) this
      have hord : n • e m = r.1.order + e k := by
        have hk : (t m ^ n : A).1 = (t k).1 * r.1 := congrArg Subtype.val hr
        rw [hpow_eq] at hk
        change HahnSeries.single (n • e m) (1 : ℚ) = tVal k * r.1 at hk
        have h1 : (HahnSeries.single (n • e m) (1 : ℚ)).order = n • e m :=
          HahnSeries.order_single one_ne_zero
        rw [← h1, hk, HahnSeries.order_mul (tVal_ne_zero k) hr0]
        simp [tVal, add_comm]
      have hr_nonneg : (0 : Γ) ≤ r.1.order := (mem_A_of_ne hr0).mp r.2
      have hle : e k ≤ n • e m := by
        rw [hord]
        exact le_add_of_nonneg_left hr_nonneg
      exact absurd (nsmul_e_lt hkm n) (not_lt_of_ge hle)
  have hmin := hwf.wf.has_min (Set.range chain) ⟨chain 0, 0, rfl⟩
  rcases hmin with ⟨y, ⟨k, rfl⟩, hy⟩
  exact hy (chain (k + 1)) ⟨k + 1, rfl⟩ (hstrict (Nat.lt_succ_self k))

private lemma sq_mem_span_t_of_min_idx {x : A} (hx0 : x.1 ≠ 0) {k : ℕ}
    (hzeros : ∀ i < k, ofLex x.1.order i = 0) (hpos : 0 < ofLex x.1.order k) :
    x ^ 2 ∈ Ideal.span {t k} := by
  rw [Ideal.mem_span_singleton]
  have hg_pos : (0 : Γ) < 2 • x.1.order - e k := by
    rw [Finsupp.Lex.lt_iff]
    refine ⟨k, fun i hi => ?_, ?_⟩
    · rw [ofLex_sub_apply, ofLex_nsmul_apply, hzeros i hi]
      simp [e, hi.ne']
    · rw [ofLex_sub_apply, ofLex_nsmul_apply]
      simp [e]
      omega
  have hq0 : x.1 ^ 2 * HahnSeries.single (-e k) (1 : ℚ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hx0) (by simp)
  have hq_ord : (x.1 ^ 2 * HahnSeries.single (-e k) (1 : ℚ)).order = 2 • x.1.order - e k := by
    rw [HahnSeries.order_mul (pow_ne_zero 2 hx0) (by simp), HahnSeries.order_pow,
      HahnSeries.order_single one_ne_zero, sub_eq_add_neg]
  have hq_mem : x.1 ^ 2 * HahnSeries.single (-e k) (1 : ℚ) ∈ A := by
    rw [mem_A_of_ne hq0, hq_ord]
    exact hg_pos.le
  refine ⟨⟨x.1 ^ 2 * HahnSeries.single (-e k) 1, hq_mem⟩, Subtype.ext ?_⟩
  change (x.1 ^ 2 : K) = (tVal k : K) * (x.1 ^ 2 * HahnSeries.single (-e k) 1)
  rw [mul_comm (tVal k), mul_assoc, tVal, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
    HahnSeries.single_zero_one, mul_one]

private lemma t_pow_mem_span_of_zeros {x : A} (hx0 : x.1 ≠ 0) {k : ℕ}
    (hzeros : ∀ i < k, ofLex x.1.order i = 0) :
    t k ^ (Int.natAbs (ofLex x.1.order k) + 1) ∈ Ideal.span {x} := by
  rw [Ideal.mem_span_singleton]
  let m : ℕ := Int.natAbs (ofLex x.1.order k) + 1
  have hm_gt : ofLex x.1.order k < (m : ℤ) := by
    dsimp only [m]
    omega
  have hord_pos : (0 : Γ) < m • e k - x.1.order := by
    rw [Finsupp.Lex.lt_iff]
    refine ⟨k, fun i hi => ?_, ?_⟩
    · rw [ofLex_sub_apply, ofLex_nsmul_apply, hzeros i hi]
      simp [e, hi.ne']
    · rw [ofLex_sub_apply, ofLex_nsmul_apply]
      simp [e]
      omega
  have hq0 : tVal k ^ m * x.1⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero m (tVal_ne_zero k)) (inv_ne_zero hx0)
  have hq_ord : (tVal k ^ m * x.1⁻¹).order = m • e k - x.1.order := by
    have hinv_ord : x.1⁻¹.order = -x.1.order := by
      have hm1 : x.1.order + x.1⁻¹.order = 0 := by
        rw [← HahnSeries.order_mul hx0 (inv_ne_zero hx0), mul_inv_cancel₀ hx0, HahnSeries.order_one]
      exact eq_neg_of_add_eq_zero_right hm1
    have htm : (tVal k ^ m).order = m • e k := by
      rw [HahnSeries.order_pow]
      simp [tVal]
    rw [HahnSeries.order_mul (pow_ne_zero m (tVal_ne_zero k)) (inv_ne_zero hx0), htm, hinv_ord,
      sub_eq_add_neg]
  have hq_mem : tVal k ^ m * x.1⁻¹ ∈ A := by
    rw [mem_A_of_ne hq0, hq_ord]
    exact hord_pos.le
  refine ⟨⟨tVal k ^ m * x.1⁻¹, hq_mem⟩, Subtype.ext ?_⟩
  change (tVal k ^ m : K) = x.1 * (tVal k ^ m * x.1⁻¹)
  rw [mul_comm x.1, mul_assoc, inv_mul_cancel₀ hx0, mul_one]

private lemma order_pos_of_mem_proper_radical {I : RadicalIdeals A} (h1 : (1 : A) ∉ I.1)
    {y : A} (hy : y ∈ I.1) (hy0 : y.1 ≠ 0) : (0 : Γ) < y.1.order := by
  have hle : (0 : Γ) ≤ y.1.order := (mem_A_of_ne hy0).mp y.2
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hinv_mem : y.1⁻¹ ∈ A := by
    rw [mem_A_of_ne (inv_ne_zero hy0)]
    have hm1 : y.1.order + y.1⁻¹.order = 0 := by
      rw [← HahnSeries.order_mul hy0 (inv_ne_zero hy0), mul_inv_cancel₀ hy0, HahnSeries.order_one]
    rw [← heq, zero_add] at hm1
    rw [hm1]
  have hmul : ⟨y.1⁻¹, hinv_mem⟩ * y = (1 : A) := Subtype.ext (inv_mul_cancel₀ hy0)
  exact h1 (hmul ▸ I.1.mul_mem_left _ hy)

private lemma exists_min_nonzero_coord {g : Γ} (hg : (0 : Γ) < g) :
    ∃ k : ℕ, (∀ i < k, ofLex g i = 0) ∧ 0 < ofLex g k := by
  rw [Finsupp.Lex.lt_iff] at hg
  rcases hg with ⟨k, hzeros, hpos⟩
  exact ⟨k, fun i hi => (hzeros i hi).symm, hpos⟩

private lemma wellFoundedLT_A : WellFoundedLT (RadicalIdeals A) := by
  classical
  let φ : RadicalIdeals A → Lex (Fin 2 × ℕ) := fun I =>
    if (1 : A) ∈ I.1 then toLex (1, 1)
    else if h : ∀ k : ℕ, t k ∈ I.1 then toLex (1, 0)
    else toLex (0, Nat.find (not_forall.mp h))
  have hstrict : StrictMono φ := by
    intro I J hIJ
    rcases lt_iff_le_and_ne.mp hIJ with ⟨hle, hne⟩
    have hex : ∃ y ∈ J.1, y ∉ I.1 := by
      by_contra hnone
      push Not at hnone
      exact hne (Subtype.ext (le_antisymm hle hnone))
    rcases hex with ⟨y, hyJ, hyI⟩
    by_cases hJ1 : (1 : A) ∈ J.1
    · have hI1 : (1 : A) ∉ I.1 := fun h => hyI (I.1.eq_top_iff_one.mpr h ▸ trivial)
      simp only [φ, hJ1, ↓reduceIte, hI1]
      split_ifs <;> simp [Prod.Lex.lt_iff]
    · have hI1 : (1 : A) ∉ I.1 := fun h => hJ1 (hle h)
      by_cases hJall : ∀ k : ℕ, t k ∈ J.1
      · have hIall : ¬ ∀ k : ℕ, t k ∈ I.1 := by
          intro hall
          have hy0 : y.1 ≠ 0 := fun h0 => hyI (by
            have : y = 0 := Subtype.ext h0
            rw [this]; exact I.1.zero_mem)
          have hord : (0 : Γ) < y.1.order := order_pos_of_mem_proper_radical hJ1 hyJ hy0
          rcases exists_min_nonzero_coord hord with ⟨k, hzeros, hpos⟩
          have hsq : y ^ 2 ∈ I.1 :=
            (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hall k)))
              (sq_mem_span_t_of_min_idx hy0 hzeros hpos)
          exact hyI (I.2 ⟨2, hsq⟩)
        simp only [φ, hJ1, hI1, hJall, hIall, ↓reduceIte, dite_false]
        simp [Prod.Lex.lt_iff]
      · have hIall : ¬ ∀ k : ℕ, t k ∈ I.1 := fun hall => hJall fun k => hle (hall k)
        simp only [φ, hJ1, hI1, hJall, hIall, ↓reduceIte, dite_false, Prod.Lex.lt_iff, ofLex_toLex]
        right
        refine ⟨trivial, ?_⟩
        set kI := Nat.find (not_forall.mp hIall)
        set kJ := Nat.find (not_forall.mp hJall)
        have hkJ_spec : t kJ ∉ J.1 := Nat.find_spec (not_forall.mp hJall)
        have hkI_min : ∀ i < kI, t i ∈ I.1 := by
          intro i hi
          by_contra hnot
          exact absurd (Nat.find_min' (not_forall.mp hIall) hnot) (not_le_of_gt hi)
        have hle_k : kI ≤ kJ := Nat.find_min' (not_forall.mp hIall) fun hmem => hkJ_spec (hle hmem)
        refine lt_of_le_of_ne hle_k ?_
        intro heq_k
        have hy0 : y.1 ≠ 0 := fun h0 => hyI (by
          have : y = 0 := Subtype.ext h0
          rw [this]; exact I.1.zero_mem)
        have hord : (0 : Γ) < y.1.order := order_pos_of_mem_proper_radical hJ1 hyJ hy0
        rcases exists_min_nonzero_coord hord with ⟨j, hj_zeros, hj_pos⟩
        by_cases hjk : j < kI
        · have hsq : y ^ 2 ∈ I.1 :=
            (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hkI_min j hjk)))
              (sq_mem_span_t_of_min_idx hy0 hj_zeros hj_pos)
          exact hyI (I.2 ⟨2, hsq⟩)
        · have hkJ_le : kJ ≤ j := by rw [← heq_k]; exact not_lt.mp hjk
          have hzeros_kJ : ∀ i < kJ, ofLex y.1.order i = 0 := fun i hi =>
            hj_zeros i (lt_of_lt_of_le hi hkJ_le)
          have hpow : t kJ ^ (Int.natAbs (ofLex y.1.order kJ) + 1) ∈ J.1 :=
            (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hyJ))
              (t_pow_mem_span_of_zeros hy0 hzeros_kJ)
          exact hkJ_spec (J.2 ⟨_, hpow⟩)
  exact ⟨Subrelation.wf (fun h => hstrict h) (InvImage.wf φ wellFounded_lt)⟩

end Counterexample

section FiniteKrull

private lemma ideal_iInf_isRadical {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (g : ι → Ideal R) (hg : ∀ i ∈ s, (g i).IsRadical) :
    (⨅ i ∈ s, g i).IsRadical := by
  intro x ⟨n, hn⟩
  simp only [Ideal.mem_iInf] at hn ⊢
  intro i hi
  exact hg i hi ⟨n, hn i hi⟩

private lemma isPrime_iInf_le {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (g : ι → Ideal R) (P : Ideal R) [P.IsPrime]
    (hle : (⨅ i ∈ s, g i) ≤ P) : ∃ i ∈ s, g i ≤ P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs0 : s.Nonempty
    · have hle' : g a ⊓ ⨅ i ∈ s, g i ≤ P := by
        refine le_trans (le_iInf₂ fun i hi => ?_) hle
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact inf_le_left
        · exact inf_le_of_right_le (iInf₂_le i his)
      have hmul : g a * (⨅ i ∈ s, g i) ≤ P := le_trans Ideal.mul_le_inf hle'
      rcases (Ideal.IsPrime.mul_le inferInstance).mp hmul with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
      · rcases ih hs0 h2 with ⟨i, hi, hip⟩
        exact ⟨i, Finset.mem_insert_of_mem hi, hip⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs0
      subst hs0
      refine ⟨a, Finset.mem_insert_self a ∅, ?_⟩
      simpa using hle

private lemma finite_krull_imp_acc (R : Type*) [CommRing R] (n : ℕ)
    (hdim : Ring.KrullDimLE n R) (hwf : WellFoundedLT (RadicalIdeals R)) :
    WellFoundedGT (RadicalIdeals R) := by
  classical
  let minElts : Set (PrimeSpectrum R) → Set (PrimeSpectrum R) :=
    fun S => { p ∈ S | ∀ q ∈ S, q ≤ p → q = p }
  have hmin_fin : ∀ S : Set (PrimeSpectrum R), (minElts S).Finite := by
    intro S
    by_contra hinf
    let f : ℕ ↪ minElts S := Set.Infinite.natEmbedding (minElts S) hinf
    let I : ℕ → RadicalIdeals R := fun k =>
      ⟨⨅ i ∈ Finset.range (k + 1), (f i).1.asIdeal,
        ideal_iInf_isRadical (Finset.range (k + 1)) (fun i => (f i).1.asIdeal)
          fun i _ => (f i).1.isPrime.isRadical⟩
    have hanti : Antitone I := by
      intro a b hab
      change (⨅ i ∈ Finset.range (b + 1), (f i).1.asIdeal) ≤
        ⨅ i ∈ Finset.range (a + 1), (f i).1.asIdeal
      refine le_iInf₂ fun i hi => ?_
      exact iInf₂_le i (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.add_le_add_right hab 1)))
    have hmin_I : ∃ k : ℕ, ∀ m : ℕ, ¬ I m < I k := by
      obtain ⟨y, ⟨k, rfl⟩, hy⟩ := hwf.wf.has_min (Set.range I) ⟨I 0, 0, rfl⟩
      exact ⟨k, fun m hm => hy (I m) ⟨m, rfl⟩ hm⟩
    rcases hmin_I with ⟨k, hk⟩
    have hk_le : I k ≤ I (k + 1) := by
      have h1 : I (k + 1) ≤ I k := hanti (Nat.le_succ k)
      by_contra hnot
      exact hk (k + 1) (lt_of_le_not_ge h1 hnot)
    have hle_next : (⨅ i ∈ Finset.range (k + 1), (f i).1.asIdeal) ≤ (f (k + 1)).1.asIdeal := by
      have hle_all : (I k).1 ≤ (I (k + 1)).1 := hk_le
      exact le_trans hle_all (iInf₂_le (k + 1) (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1))))
    have : (f (k + 1)).1.asIdeal.IsPrime := (f (k + 1)).1.isPrime
    rcases isPrime_iInf_le (Finset.range (k + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
        (fun i => (f i).1.asIdeal) (f (k + 1)).1.asIdeal hle_next with ⟨i, hi, hle_i⟩
    have hi_lt : i < k + 1 := Finset.mem_range.mp hi
    have hle_spec : (f i).1 ≤ (f (k + 1)).1 := hle_i
    have heq_spec : (f i).1 = (f (k + 1)).1 :=
      (f (k + 1)).2.2 (f i).1 (f i).2.1 hle_spec
    have heq_sub : f i = f (k + 1) := Subtype.ext heq_spec
    exact absurd (f.injective heq_sub) hi_lt.ne
  let S : ℕ → Set (PrimeSpectrum R) := Nat.rec Set.univ (fun _ s => s \ minElts s)
  have hS_chain : ∀ k : ℕ, ∀ p ∈ S k,
      ∃ c : Fin (k + 1) → PrimeSpectrum R, StrictMono c ∧ c (Fin.last k) = p := by
    intro k
    induction k with
    | zero =>
      intro p _
      exact ⟨fun _ => p, fun a b hab => absurd hab (by omega), rfl⟩
    | succ k ih =>
      intro p hp
      have hpS : p ∈ S k := hp.1
      have hp_not_min : p ∉ minElts (S k) := hp.2
      have hex_lt : ∃ q ∈ S k, q < p := by
        by_contra hnone
        push Not at hnone
        refine hp_not_min ⟨hpS, fun q hq hle => ?_⟩
        rcases hle.eq_or_lt with rfl | hlt
        · rfl
        · exact absurd hlt (hnone q hq)
      rcases hex_lt with ⟨q, hqS, hqp⟩
      rcases ih q hqS with ⟨c, hc_mono, hc_last⟩
      let c' : Fin (k + 2) → PrimeSpectrum R := Fin.snoc c p
      refine ⟨c', ?_, by simp [c']⟩
      intro a b hab
      by_cases hb : b = Fin.last (k + 1)
      · subst hb
        have ha_ne : a ≠ Fin.last (k + 1) := hab.ne
        let a' : Fin (k + 1) := a.castPred ha_ne
        have ha_eq : a = Fin.castSucc a' := (Fin.castSucc_castPred a ha_ne).symm
        rw [ha_eq]
        change c' (Fin.castSucc a') < c' (Fin.last (k + 1))
        dsimp only [c']
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        have hle : c a' ≤ q := hc_last ▸ hc_mono.monotone (Fin.le_last a')
        exact lt_of_le_of_lt hle hqp
      · have ha_ne : a ≠ Fin.last (k + 1) := (lt_of_lt_of_le hab (Fin.le_last b)).ne
        let a' : Fin (k + 1) := a.castPred ha_ne
        let b' : Fin (k + 1) := b.castPred hb
        have ha_eq : a = Fin.castSucc a' := (Fin.castSucc_castPred a ha_ne).symm
        have hb_eq : b = Fin.castSucc b' := (Fin.castSucc_castPred b hb).symm
        rw [ha_eq, hb_eq]
        change c' (Fin.castSucc a') < c' (Fin.castSucc b')
        dsimp only [c']
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hc_mono (Fin.castSucc_lt_castSucc_iff.mp (ha_eq ▸ hb_eq ▸ hab))
  have hS_empty : S (n + 1) = ∅ := by
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    rcases hS_chain (n + 1) p hp with ⟨c, hc_mono, _⟩
    let ser : LTSeries (PrimeSpectrum R) := ⟨n + 1, c, fun i => hc_mono (by simp)⟩
    have hlen : (ser.length : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum R) :=
      Order.LTSeries.length_le_krullDim ser
    have hle_n : (ser.length : WithBot ℕ∞) ≤ n := le_trans hlen hdim.krullDim_le
    have hlen_eq : ser.length = n + 1 := rfl
    rw [hlen_eq] at hle_n
    norm_cast at hle_n
    omega
  have hcover : ∀ k : ℕ, ∀ p : PrimeSpectrum R,
      p ∈ (⋃ i ∈ Finset.range k, minElts (S i)) ∨ p ∈ S k := by
    intro k p
    induction k with
    | zero => right; trivial
    | succ k ih =>
      rcases ih with h | hpS
      · left
        rcases Set.mem_iUnion.mp h with ⟨i, hi⟩
        rcases Set.mem_iUnion.mp hi with ⟨hi', hpi⟩
        exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi')), hpi⟩⟩
      · rcases Classical.em (p ∈ minElts (S k)) with hmin | hmin
        · left
          exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), hmin⟩⟩
        · right
          exact ⟨hpS, hmin⟩
  have huniv : (Set.univ : Set (PrimeSpectrum R)) ⊆ ⋃ i ∈ Finset.range (n + 1), minElts (S i) := by
    intro p _
    rcases hcover (n + 1) p with h | hp
    · exact h
    · rw [hS_empty] at hp
      exact False.elim hp
  have hfin_set : (Set.univ : Set (PrimeSpectrum R)).Finite :=
    ((Finset.finite_toSet (Finset.range (n + 1))).biUnion fun i _ => hmin_fin (S i)).subset huniv
  have hfin_spec : Finite (PrimeSpectrum R) := Set.finite_univ_iff.mp hfin_set
  let ψ : RadicalIdeals R → Set (PrimeSpectrum R) := fun I => { p | I.1 ≤ p.asIdeal }
  have hψ_inj : Function.Injective ψ := by
    intro I J hIJ
    apply Subtype.ext
    rw [← I.2.radical, ← J.2.radical, Ideal.radical_eq_sInf, Ideal.radical_eq_sInf]
    congr 1
    ext Q
    constructor
    · rintro ⟨hIQ, hQp⟩
      let p : PrimeSpectrum R := ⟨Q, hQp⟩
      have hpI : p ∈ ψ I := hIQ
      rw [hIJ] at hpI
      exact ⟨hpI, hQp⟩
    · rintro ⟨hJQ, hQp⟩
      let p : PrimeSpectrum R := ⟨Q, hQp⟩
      have hpJ : p ∈ ψ J := hJQ
      rw [← hIJ] at hpJ
      exact ⟨hpJ, hQp⟩
  have hfin_rad : Finite (RadicalIdeals R) := Finite.of_injective ψ hψ_inj
  exact ⟨Finite.wellFounded_of_trans_of_irrefl _⟩

end FiniteKrull

end OMA.P_mo_315653

open OMA.S_mo_315653 OMA.P_mo_315653 in
theorem OMA.solution : type_of% @OMA.S_mo_315653.main := by
  refine ⟨⟨A, inferInstance, wellFoundedLT_A, not_wellFoundedGT_A⟩,
    ⟨A, inferInstance, inferInstance, inferInstance, wellFoundedLT_A, not_wellFoundedGT_A⟩,
    ?_, ?_⟩
  · intro R _ ⟨n, hdim⟩ hwf
    exact finite_krull_imp_acc R n hdim hwf
  · intro R _ _ _ ⟨n, hdim⟩ hwf
    exact finite_krull_imp_acc R n hdim hwf
