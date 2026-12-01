import OMAStatements.S_mo_50576

/-!
A common compression gives an eigenvalue inequality for matched spectral intervals.
The two halves of the spectrum of `M ⊕ (-M)` encode the two orientations of the
singular-value gaps.
-/

open scoped InnerProductSpace BigOperators Matrix
open Module Filter Topology

namespace Mo50576

noncomputable section

private abbrev Coordinates (n : ℕ) := Fin n → ℂ

private def coord {n : ℕ} (i : Fin n) : Coordinates n →ₗ[ℂ] ℂ :=
  LinearMap.proj i

private def quadratic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (x : E) : ℝ :=
  (⟪x, T x⟫_ℂ).re

private lemma quadratic_eq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (T : E →ₗ[ℂ] E) (b : OrthonormalBasis (Fin n) ℂ E) (a : Fin n → ℝ)
    (h : ∀ i, T (b i) = (a i : ℂ) • b i) (x : E) :
    quadratic T x = ∑ i, a i * ‖b.repr x i‖ ^ 2 := by
  rw [quadratic, ← b.sum_inner_mul_inner x (T x), Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hx : ⟪b i, T x⟫_ℂ = (a i : ℂ) * ⟪b i, x⟫_ℂ := by
    have he := congrArg (fun y => ⟪b i, y⟫_ℂ) (congrArg T (b.sum_repr x))
    rw [map_sum, inner_sum] at he
    rw [← he]
    simp only [map_smul, h, inner_smul_right, b.inner_eq_ite, mul_ite, mul_zero, mul_one]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), b.repr_apply_apply, mul_comm]
  rw [hx, mul_left_comm, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, b.repr_apply_apply]
  congr 1
  change RCLike.re (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ) = _
  rw [inner_mul_symm_re_eq_norm, norm_mul, norm_inner_symm x, pow_two]

private lemma norm_sq_eq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E) (x : E) :
    ‖x‖ ^ 2 = ∑ i, ‖b.repr x i‖ ^ 2 := by
  simp_rw [b.repr_apply_apply]
  exact (b.sum_sq_norm_inner_right x).symm

private lemma exists_ne_zero_in_ker {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (f : E →ₗ[ℂ] F) (h : finrank ℂ F < finrank ℂ E) :
    ∃ x, x ≠ 0 ∧ f x = 0 := by
  by_contra! h'
  apply LinearMap.ker_ne_bot_of_finrank_lt (f := f) h
  apply le_bot_iff.mp
  intro x hx
  change x = 0
  by_contra hn
  exact h' x hn hx

private lemma eigenvalue_ge_of_submodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (hn : finrank ℂ E = n) (i : Fin n) (V : Submodule ℂ E) (hV : i.val < finrank ℂ V)
    (a : ℝ) (ha : ∀ x : V, a * ‖(x : E)‖ ^ 2 ≤ quadratic T x) :
    a ≤ hT.eigenvalues hn i := by
  let b := hT.eigenvectorBasis hn
  let f : V →ₗ[ℂ] Coordinates i.val :=
    LinearMap.pi fun j => (b.toBasis.coord (j.castLE i.isLt.le)).comp V.subtype
  obtain ⟨x, hx, hfx⟩ := exists_ne_zero_in_ker f (by simpa [Coordinates] using hV)
  have hz : ∀ j : Fin n, j < i → b.repr (x : E) j = 0 := by
    intro j hj
    simpa [f, b] using congrFun hfx ⟨j.val, hj⟩
  have hb : quadratic T (x : E) ≤ hT.eigenvalues hn i * ‖(x : E)‖ ^ 2 := by
    rw [quadratic_eq_sum T b _ (hT.apply_eigenvectorBasis hn), norm_sq_eq_sum b, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j < i
    · simp [hz j hj]
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn (le_of_not_gt hj))
        (sq_nonneg _)
  have hp : 0 < ‖(x : E)‖ ^ 2 := by
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hx (Subtype.ext h)))
  exact le_of_mul_le_mul_right ((ha x).trans hb) hp

private lemma eigenvalue_le_of_submodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (hn : finrank ℂ E = n) (i : Fin n) (V : Submodule ℂ E)
    (hV : n - (i.val + 1) < finrank ℂ V)
    (a : ℝ) (ha : ∀ x : V, quadratic T x ≤ a * ‖(x : E)‖ ^ 2) :
    hT.eigenvalues hn i ≤ a := by
  let b := hT.eigenvectorBasis hn
  let tail : Fin (n - (i.val + 1)) → Fin n := fun j => ⟨i.val + 1 + j.val, by omega⟩
  let f : V →ₗ[ℂ] Coordinates (n - (i.val + 1)) :=
    LinearMap.pi fun j => (b.toBasis.coord (tail j)).comp V.subtype
  obtain ⟨x, hx, hfx⟩ := exists_ne_zero_in_ker f (by simpa [Coordinates] using hV)
  have hz : ∀ j : Fin n, i < j → b.repr (x : E) j = 0 := by
    intro j hj
    let j' : Fin (n - (i.val + 1)) := ⟨j.val - (i.val + 1), by omega⟩
    have he : tail j' = j := Fin.ext (by dsimp [tail, j']; omega)
    simpa [f, he] using congrFun hfx j'
  have hb : hT.eigenvalues hn i * ‖(x : E)‖ ^ 2 ≤ quadratic T (x : E) := by
    rw [quadratic_eq_sum T b _ (hT.apply_eigenvectorBasis hn), norm_sq_eq_sum b, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : i < j
    · simp [hz j hj]
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn (le_of_not_gt hj))
        (sq_nonneg _)
  have hp : 0 < ‖(x : E)‖ ^ 2 := by
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hx (Subtype.ext h)))
  exact le_of_mul_le_mul_right (hb.trans (ha x)) hp

private def compress {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (V : Submodule ℂ E) :
    (E →ₗ[ℂ] E) →ₗ[ℂ] (V →ₗ[ℂ] V) where
  toFun T := V.subtype.adjoint ∘ₗ T ∘ₗ V.subtype
  map_add' T S := by ext x; simp
  map_smul' c T := by ext x; simp

private lemma compress_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (V : Submodule ℂ E) {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) :
    (compress V T).IsSymmetric :=
  hT.adjoint_conj V.subtype

private lemma compress_quadratic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (V : Submodule ℂ E) (T : E →ₗ[ℂ] E) (x : V) :
    quadratic (compress V T) x = quadratic T (x : E) := by
  simp [compress, quadratic, LinearMap.adjoint_inner_right]

private lemma sum_eigenvalues_eq_trace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {n : ℕ} {T : E →ₗ[ℂ] E}
    (hT : T.IsSymmetric) (hn : finrank ℂ E = n) :
    ∑ i, hT.eigenvalues hn i = (LinearMap.trace ℂ E T).re := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (hT.eigenvectorBasis hn).toBasis,
    hT.toMatrix_eigenvectorBasis]
  simp [Matrix.trace]

private lemma avoiding_subspaces {E ι : Type*} [AddCommGroup E] [Module ℂ E] [Finite ι]
    (V : ι → Submodule ℂ E) (hV : ∀ i, V i ≠ ⊤) :
    ∃ x, ∀ i, x ∉ V i := by
  by_contra! h
  have hc : (⋃ i, (V i : Set E)) = Set.univ := by
    ext x
    simp [h x]
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hc
  exact hV i hi

private lemma separating_rows {E ι : Type*} [AddCommGroup E] [Module ℂ E] [Finite ι]
    [FiniteDimensional ℂ E] (k : ℕ) (U : ι → Submodule ℂ E)
    (hu : ∀ i, finrank ℂ (U i) ≤ k) :
    ∃ g : Fin k → E →ₗ[ℂ] ℂ, ∀ i x, x ∈ U i →
      (∀ j : Fin k, j.val < finrank ℂ (U i) → g j x = 0) → x = 0 := by
  induction k generalizing U with
  | zero =>
    refine ⟨Fin.elim0, fun i x hx _ => ?_⟩
    rwa [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (hu i)), Submodule.mem_bot] at hx
  | succ k ih =>
    let S (i : {i // 0 < finrank ℂ (U i)}) : Submodule ℂ (E →ₗ[ℂ] ℂ) :=
      (U i.val).dualAnnihilator
    have hS (i : {i // 0 < finrank ℂ (U i)}) : S i ≠ ⊤ := by
      obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := U i.val) (fun h => by
          have hi := i.property
          change 0 < finrank ℂ (U i.val) at hi
          rw [h, finrank_bot] at hi
          omega)
      obtain ⟨g, hg, _⟩ :=
        Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule ℂ E)) (v := x) (by simpa)
      intro he
      have hm : g ∈ S i := he ▸ Submodule.mem_top
      exact hg ((Submodule.mem_dualAnnihilator _).mp hm x hx)
    obtain ⟨g, hg⟩ := avoiding_subspaces S hS
    let W (i : ι) := U i ⊓ LinearMap.ker g
    have hdrop (i) (hi : 0 < finrank ℂ (U i)) :
        finrank ℂ (W i) + 1 = finrank ℂ (U i) := by
      let f : U i →ₗ[ℂ] ℂ := g.comp (U i).subtype
      have hf : f ≠ 0 := by
        intro he
        apply hg ⟨i, hi⟩
        apply (Submodule.mem_dualAnnihilator _).mpr
        intro x hx
        exact DFunLike.congr_fun he ⟨x, hx⟩
      have hs : LinearMap.range f = ⊤ :=
        (LinearMap.range_eq_top).mpr (LinearMap.surjective_of_ne_zero hf)
      have hd := f.finrank_range_add_finrank_ker
      rw [hs, finrank_top, Module.finrank_self] at hd
      let e : (W i) ≃ₗ[ℂ] f.ker :=
        { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
          invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [e.finrank_eq, add_comm]
      exact hd
    have hw (i) : finrank ℂ (W i) ≤ k := by
      by_cases hi : 0 < finrank ℂ (U i)
      · have := hdrop i hi
        have := hu i
        omega
      · exact (Submodule.finrank_mono inf_le_left).trans (by omega)
    obtain ⟨gs, hgs⟩ := ih W hw
    refine ⟨Fin.cons g gs, ?_⟩
    intro i x hx hz
    by_cases hi : 0 < finrank ℂ (U i)
    · apply hgs i x ⟨hx, by simpa using hz 0 hi⟩
      intro j hj
      have hj' : j.succ.val < finrank ℂ (U i) := by
        have := hdrop i hi
        rw [Fin.val_succ]
        omega
      simpa using hz j.succ hj'
    · simpa [Submodule.finrank_eq_zero.mp (by omega : finrank ℂ (U i) = 0)] using hx

private lemma lower_triangular_independent {m : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℂ E] (v : Fin m → E) (f : Fin m → E →ₗ[ℂ] ℂ)
    (hz : ∀ s t, s < t → f s (v t) = 0) (hn : ∀ s, f s (v s) ≠ 0) :
    LinearIndependent ℂ v := by
  refine Fintype.linearIndependent_iff.mpr fun c hc s => ?_
  by_contra hs
  let S := Finset.univ.filter fun t => c t ≠ 0
  obtain ⟨t, ht, hmin⟩ := S.exists_min_image id ⟨s, by simp [S, hs]⟩
  have hct : c t ≠ 0 := by simpa [S] using ht
  have he := congrArg (f t) hc
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at he
  rw [Finset.sum_eq_single t] at he
  · exact (mul_ne_zero hct (hn t)) he
  · intro j _ hj
    by_cases h : c j = 0
    · simp [h]
    · have hlt : t < j := lt_of_le_of_ne (hmin j (by simp [S, h])) hj.symm
      simp [hz t j hlt]
  · simp

private def intervalVector {n : ℕ} (p q : Fin n) : Coordinates n :=
  Pi.single p 1 + Pi.single q 1

private lemma intervalVector_apply_ne {n : ℕ} (p q i : Fin n) (hi : i = p ∨ i = q) :
    intervalVector p q i ≠ 0 := by
  rcases hi with rfl | rfl
  · by_cases h : q = i <;> norm_num [intervalVector, h, eq_comm]
  · by_cases h : p = i <;> norm_num [intervalVector, h, eq_comm]

private lemma intervalVector_zero {n : ℕ} (p q i : Fin n) (hi : i ≠ p) (hj : i ≠ q) :
    intervalVector p q i = 0 := by
  simp [intervalVector, hi, hj]

/-- The two endpoints separate an interval from every linear combination of the other intervals. -/
private lemma interval_coefficients {n m : ℕ} (p q : Fin m → Fin n)
    (hpq : ∀ s, p s ≤ q s) (hp : Function.Injective p)
    (horder : ∀ s t, p s < p t ↔ q s < q t)
    (c : Fin m → ℂ) (s : Fin m)
    (h : ∀ i, i < p s ∨ q s < i → (∑ t, c t • intervalVector (p t) (q t)) i = 0) :
    ∀ t, t ≠ s → c t = 0 := by
  classical
  have hq : Function.Injective q := by
    intro i j e
    by_contra! hij
    rcases lt_or_gt_of_ne (fun he => hij (hp he)) with hlt | hlt
    · exact (ne_of_lt ((horder i j).mp hlt)) e
    · exact (ne_of_lt ((horder j i).mp hlt)) e.symm
  let S := Finset.univ.filter fun t => c t ≠ 0
  intro t hts
  by_contra ht
  have htS : t ∈ S := by simp [S, ht]
  rcases lt_or_gt_of_ne (fun he => hts (hp he)) with hlt | hlt
  · obtain ⟨l, hl, hmin⟩ := S.exists_min_image p ⟨t, htS⟩
    have he := h (p l) (Or.inl ((hmin t htS).trans_lt hlt))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
    rw [Finset.sum_eq_single l] at he
    · exact (mul_ne_zero (by simpa [S] using hl) (intervalVector_apply_ne _ _ _ (Or.inl rfl))) he
    · intro j _ hj
      by_cases hc : c j = 0
      · simp [hc]
      · have hlpj := lt_of_le_of_ne (hmin j (by simp [S, hc])) (fun he => hj (hp he.symm))
        simp [intervalVector_zero _ _ _ hlpj.ne (hlpj.trans_le (hpq j)).ne]
    · simp
  · obtain ⟨l, hl, hmax⟩ := S.exists_max_image q ⟨t, htS⟩
    have he := h (q l) (Or.inr (((horder s t).mp hlt).trans_le (hmax t htS)))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
    rw [Finset.sum_eq_single l] at he
    · exact (mul_ne_zero (by simpa [S] using hl) (intervalVector_apply_ne _ _ _ (Or.inr rfl))) he
    · intro j _ hj
      by_cases hc : c j = 0
      · simp [hc]
      · have hqjl := lt_of_le_of_ne (hmax j (by simp [S, hc])) (fun he => hj (hq he))
        simp [intervalVector_zero _ _ _ ((hpq j).trans_lt hqjl).ne.symm hqjl.ne.symm]
    · simp

private def intervalSubmodule {n : ℕ} (p q : Fin n) : Submodule ℂ (Coordinates n) :=
  Submodule.pi Set.univ fun i => if p ≤ i ∧ i ≤ q then ⊤ else ⊥

private lemma mem_intervalSubmodule {n : ℕ} {p q : Fin n} {v : Coordinates n} :
    v ∈ intervalSubmodule p q ↔ ∀ i, i < p ∨ q < i → v i = 0 := by
  classical
  simp only [intervalSubmodule, Submodule.mem_pi, Set.mem_univ, true_implies]
  apply forall_congr'
  intro i
  by_cases hi : p ≤ i ∧ i ≤ q
  · have hn : ¬ (i < p ∨ q < i) := by omega
    simp [hi, hn]
  · have hn : i < p ∨ q < i := by omega
    simp [hi, hn]

private lemma finrank_intervalSubmodule {n : ℕ} (p q : Fin n) (hpq : p ≤ q) :
    finrank ℂ (intervalSubmodule p q) = q.val - p.val + 1 := by
  let d := q.val - p.val + 1
  let index (i : Fin d) : Fin n := ⟨p.val + i.val, by dsimp [d] at i; omega⟩
  let e : (intervalSubmodule p q) ≃ₗ[ℂ] Coordinates d :=
    { toFun := fun x i => x.val (index i)
      invFun := fun x => ⟨fun i => if h : p ≤ i ∧ i ≤ q then
          x ⟨i.val - p.val, by dsimp [d]; omega⟩ else 0,
        mem_intervalSubmodule.mpr fun i hi => by
          exact dif_neg (by omega)⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        by_cases hi : p ≤ i ∧ i ≤ q
        · have hb : index ⟨i.val - p.val, by dsimp [d]; omega⟩ = i := by
            apply Fin.ext
            dsimp [index]
            omega
          simp [hi, hb]
        · simpa [hi] using ((mem_intervalSubmodule.mp x.property) i (by omega)).symm
      right_inv := fun x => by
        funext i
        have hi : p ≤ index i ∧ index i ≤ q := by
          change p.val ≤ p.val + i.val ∧ p.val + i.val ≤ q.val
          dsimp [d] at i
          omega
        have hb : (⟨(index i).val - p.val, by dsimp [d, index]; dsimp [d] at i; omega⟩ : Fin d) = i := by
          apply Fin.ext
          simp [index]
        simp [hi, hb]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq]
  simp [Coordinates, d]

private lemma intervalVector_mem {n : ℕ} {p q : Fin n} (hpq : p ≤ q) :
    intervalVector p q ∈ intervalSubmodule p q := by
  apply mem_intervalSubmodule.mpr
  intro i hi
  exact intervalVector_zero p q i (by omega) (by omega)

private lemma complement_rows {n m : ℕ} (p q : Fin m → Fin n)
    (hpq : ∀ s, p s ≤ q s) (hp : Function.Injective p)
    (horder : ∀ s t, p s < p t ↔ q s < q t) :
    ∃ (g : Fin n → Coordinates n →ₗ[ℂ] ℂ) (r : Fin m → Coordinates n →ₗ[ℂ] ℂ),
      (∀ s l, g l (intervalVector (p s) (q s)) = 0) ∧
      (∀ s t, r s (intervalVector (p t) (q t)) = if s = t then 1 else 0) ∧
      (∀ s x, x ∈ intervalSubmodule (p s) (q s) →
        (∀ l : Fin n, l.val < (q s).val - (p s).val → g l x = 0) →
        ∃ c : ℂ, x = c • intervalVector (p s) (q s)) := by
  classical
  let v (s : Fin m) := intervalVector (p s) (q s)
  let V := Submodule.span ℂ (Set.range v)
  have hvi (s) : v s ≠ 0 := fun h =>
    intervalVector_apply_ne (p s) (q s) (p s) (Or.inl rfl) (congrFun h (p s))
  have hv : LinearIndependent ℂ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc s => ?_
    have he : ∀ t, t ≠ s → c t = 0 :=
      interval_coefficients p q hpq hp horder c s (fun i _ => congrFun hc i)
    rw [Finset.sum_eq_single s (by intro t _ ht; simp [he t ht]) (by simp)] at hc
    exact (smul_eq_zero.mp hc).resolve_right (hvi s)
  have hv' (s) : v s ∈ V := Submodule.subset_span (Set.mem_range_self s)
  obtain ⟨R, hR⟩ := (hv.repr).exists_extend (V' := Fin m →₀ ℂ)
  let r (s : Fin m) : Coordinates n →ₗ[ℂ] ℂ := (Finsupp.lapply s).comp R
  let f (s : Fin m) := V.mkQ.comp (intervalSubmodule (p s) (q s)).subtype
  let U (s : Fin m) := LinearMap.range (f s)
  have hu (s) : finrank ℂ (U s) ≤ (q s).val - (p s).val := by
    have he := (f s).finrank_range_add_finrank_ker
    rw [finrank_intervalSubmodule _ _ (hpq s)] at he
    have hk : 0 < finrank ℂ (f s).ker := by
      apply Submodule.one_le_finrank_iff.mpr
      intro hbot
      have hk : (⟨v s, intervalVector_mem (hpq s)⟩ : intervalSubmodule (p s) (q s)) ∈
          (f s).ker := (Submodule.Quotient.mk_eq_zero V).mpr (hv' s)
      rw [hbot, Submodule.mem_bot] at hk
      exact hvi s (congrArg Subtype.val hk)
    change finrank ℂ (U s) + finrank ℂ (f s).ker = _ at he
    omega
  obtain ⟨g, hg⟩ := separating_rows n U (fun s => (hu s).trans (by omega))
  refine ⟨fun l => (g l).comp V.mkQ, r, ?_, ?_, ?_⟩
  · intro s l
    have : V.mkQ (v s) = 0 := (Submodule.Quotient.mk_eq_zero V).mpr (hv' s)
    simp [this, v]
  · intro s t
    have he := DFunLike.congr_fun hR ⟨v t, hv' t⟩
    change R (v t) = hv.repr ⟨v t, hv' t⟩ at he
    change R (v t) s = _
    rw [he, hv.repr_eq_single t _ rfl, Finsupp.single_apply]
    by_cases h : s = t <;> simp [h, eq_comm]
  · intro s x hx hzero
    have hxV : x ∈ V := by
      apply (Submodule.Quotient.mk_eq_zero V).mp
      apply hg s (V.mkQ x) ⟨⟨x, hx⟩, rfl⟩
      exact fun l hl => hzero l (hl.trans_le (hu s))
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hxV
    have hcoeff : ∀ t, t ≠ s → c t = 0 := by
      apply interval_coefficients p q hpq hp horder c s
      intro i hi
      rw [show (∑ t, c t • v t) i = x i from congrFun hc i]
      exact mem_intervalSubmodule.mp hx i hi
    refine ⟨c s, ?_⟩
    rw [← hc, Finset.sum_eq_single s (by intro t _ ht; simp [hcoeff t ht]) (by simp)]

private lemma image_Iio {n m : ℕ} (j : Fin m → Fin n) (hj : StrictMono j) (s : Fin m) :
    Finset.image j (Finset.Iio s) = (Finset.image j Finset.univ) ∩ Finset.Iio (j s) := by
  ext i
  simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_Iio, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, rfl⟩, hj ht⟩
  · rintro ⟨⟨t, rfl⟩, ht⟩
    exact ⟨t, hj.lt_iff_lt.mp ht, rfl⟩

private lemma card_not_selected_before {n m : ℕ} (j : Fin m → Fin n)
    (hj : StrictMono j) (s : Fin m) :
    ((Finset.image j Finset.univ)ᶜ ∩ Finset.Iio (j s)).card = (j s).val - s.val := by
  have he : (Finset.image j Finset.univ)ᶜ ∩ Finset.Iio (j s) =
      Finset.Iio (j s) \ Finset.image j (Finset.Iio s) := by
    rw [image_Iio j hj]
    ext i
    simp
    tauto
  rw [he, Finset.card_sdiff_of_subset (by rw [image_Iio j hj]; exact Finset.inter_subset_right),
    Finset.card_image_of_injective _ hj.injective, Fin.card_Iio, Fin.card_Iio]

private lemma exists_complement_index {n m : ℕ} (j : Fin m → Fin n)
    (hj : StrictMono j) (s : Fin m) (l : Fin n) (hl : l.val < (j s).val - s.val) :
    let S := (Finset.image j Finset.univ)ᶜ
    ∃ i : S, (i : Fin n) < j s ∧ ((S.orderIsoOfFin rfl).symm i).val = l.val := by
  classical
  let S := (Finset.image j Finset.univ)ᶜ
  let U := S ∩ Finset.Iio (j s)
  change ∃ i : S, (i : Fin n) < j s ∧ ((S.orderIsoOfFin rfl).symm i).val = l.val
  have hlU : l.val < U.card := by rwa [card_not_selected_before j hj s]
  let u := U.orderEmbOfFin rfl ⟨l.val, hlU⟩
  have hu : u ∈ U := U.orderEmbOfFin_mem rfl _
  have hus : u ∈ S := (Finset.mem_inter.mp hu).1
  have hu' : u < j s := Finset.mem_Iio.mp (Finset.mem_inter.mp hu).2
  let s' : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨u, hus⟩
  refine ⟨⟨u, hus⟩, hu', ?_⟩
  have hU : S ∩ Finset.Iio u = U ∩ Finset.Iio u := by
    ext x
    simp only [U, Finset.mem_inter, Finset.mem_Iio]
    exact ⟨fun ⟨hx, hxu⟩ => ⟨⟨hx, hxu.trans hu'⟩, hxu⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have card_prefix (T : Finset (Fin n)) (a : Fin T.card) :
      (T ∩ Finset.Iio (T.orderEmbOfFin rfl a)).card = a.val := by
    let e := T.orderEmbOfFin rfl
    have he : Finset.image e Finset.univ = T := T.image_orderEmbOfFin_univ rfl
    change (T ∩ Finset.Iio (e a)).card = a.val
    calc
      _ = ((Finset.image e Finset.univ) ∩ Finset.Iio (e a)).card :=
        congrArg (fun T' => (T' ∩ Finset.Iio (e a)).card) he.symm
      _ = a.val := by
        rw [← image_Iio _ e.strictMono, Finset.card_image_of_injective _ e.injective,
          Fin.card_Iio]
  have hs : S.orderEmbOfFin rfl s' = u := by
    exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨u, hus⟩)
  have he := card_prefix S s'
  rw [hs, hU] at he
  exact he.symm.trans (card_prefix U ⟨l.val, hlU⟩)

private lemma base_rows {n m : ℕ} (p q j : Fin m → Fin n)
    (hpq : ∀ s, p s ≤ q s) (hp : Function.Injective p)
    (horder : ∀ s t, p s < p t ↔ q s < q t)
    (hj : StrictMono j)
    (hd : ∀ s, (q s).val - (p s).val = (j s).val - s.val) :
    ∃ B : Fin n → Coordinates n →ₗ[ℂ] ℂ,
      (∀ s t, B (j s) (intervalVector (p t) (q t)) = if s = t then 1 else 0) ∧
      (∀ i, (∀ t, j t ≠ i) → ∀ t, B i (intervalVector (p t) (q t)) = 0) ∧
      ∀ s (x : Coordinates n), x ∈ intervalSubmodule (p s) (q s) →
        (∀ i, i < j s → (∀ t, j t ≠ i) → B i x = 0) →
        ∃ c : ℂ, x = c • intervalVector (p s) (q s) := by
  classical
  obtain ⟨g, r, hg, hr, hsep⟩ := complement_rows p q hpq hp horder
  let S := (Finset.image j Finset.univ)ᶜ
  let B (i : Fin n) : Coordinates n →ₗ[ℂ] ℂ :=
    if h : ∃ t, j t = i then r h.choose else
      g (((S.orderIsoOfFin rfl).symm ⟨i, by simpa [S, Finset.mem_image] using h⟩).castLE
        (by simpa using S.card_le_univ))
  refine ⟨B, ?_, ?_, ?_⟩
  · intro s t
    have hex : ∃ a, j a = j s := ⟨s, rfl⟩
    have hs : hex.choose = s := hj.injective hex.choose_spec
    simpa [B, hex, hs] using hr s t
  · intro i hi t
    simp [B, not_exists.mpr hi, hg]
  · intro s x hx hz
    refine hsep s x hx fun l hl => ?_
    rw [hd s] at hl
    obtain ⟨i, hi, hli⟩ := exists_complement_index j hj s l hl
    have hn : ∀ t, j t ≠ (i : Fin n) := by
      intro t ht
      have hm : (i : Fin n) ∈ Finset.image j Finset.univ :=
        Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩
      exact (Finset.mem_compl.mp i.property) hm
    have he := hz i hi hn
    simp only [B, not_exists.mpr hn, dite_false] at he
    have heq : (((S.orderIsoOfFin rfl).symm i).castLE
        (by simpa using S.card_le_univ) : Fin n) = l := Fin.ext hli
    rwa [heq] at he

private abbrev Poly := Polynomial ℂ

private def specialize {ι : Type*} (t : ℂ) (v : ι → Poly) : ι → ℂ :=
  fun i => (v i).eval t

private def rowValue {R : Type*} [CommSemiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i : Fin n) (v : Fin n → R) : R :=
  (M *ᵥ v) i

private def rowAt {n : ℕ} (M : Matrix (Fin n) (Fin n) Poly) (t : ℂ) (i : Fin n) :
    Coordinates n →ₗ[ℂ] ℂ :=
  (coord i).comp (M.map (Polynomial.evalRingHom t)).mulVecLin

private lemma rowAt_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) Poly) (t : ℂ)
    (i : Fin n) (v : Coordinates n) :
    rowAt M t i v = rowValue (M.map (Polynomial.evalRingHom t)) i v := rfl

private lemma eval_rowValue {n : ℕ} (M : Matrix (Fin n) (Fin n) Poly) (t : ℂ)
    (i : Fin n) (v : Fin n → Poly) :
    (rowValue M i v).eval t = rowAt M t i (specialize t v) := by
  change Polynomial.evalRingHom t (rowValue M i v) = _
  simp [rowValue, rowAt_apply, Matrix.mulVec, dotProduct, specialize, map_sum]

private def interpolateRows {n : ℕ} (f g : Fin n → Coordinates n →ₗ[ℂ] ℂ) :
    Matrix (Fin n) (Fin n) Poly :=
  fun i j =>
    Polynomial.C (f i (Pi.single j 1)) +
      Polynomial.X * Polynomial.C (g i (Pi.single j 1) - f i (Pi.single j 1))

private lemma rowAt_interpolate {n : ℕ} (f g : Fin n → Coordinates n →ₗ[ℂ] ℂ)
    (t : ℂ) (i : Fin n) : rowAt (interpolateRows f g) t i = f i + t • (g i - f i) := by
  apply (Pi.basisFun ℂ (Fin n)).ext
  intro j
  simp [rowAt_apply, rowValue, interpolateRows]

private lemma exists_polynomial_solution {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (M : Matrix U V Poly) (hcard : Fintype.card V = Fintype.card U)
    (b : U → Poly)
    (hinj : ∀ x : V → ℂ, (M.map (Polynomial.evalRingHom 1)) *ᵥ x = 0 → x = 0) :
    ∃ (x : V → Poly) (d : Poly), M *ᵥ x = d • b ∧ d.eval 1 ≠ 0 := by
  let e : V ≃ U := Fintype.equivOfCardEq hcard
  let S : Matrix V V Poly := fun i j => M (e i) j
  have he : Function.Injective ((S.map (Polynomial.evalRingHom 1)).mulVec) := by
    intro x y he
    have hz : (M.map (Polynomial.evalRingHom 1)) *ᵥ (x - y) = 0 := by
      funext i
      have hi := congrFun he (e.symm i)
      change ((M.map (Polynomial.evalRingHom 1)) *ᵥ x) (e (e.symm i)) =
        ((M.map (Polynomial.evalRingHom 1)) *ᵥ y) (e (e.symm i)) at hi
      rw [e.apply_symm_apply] at hi
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hi
    exact sub_eq_zero.mp (hinj _ hz)
  have hd : (S.map (Polynomial.evalRingHom 1)).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp he))
  let x := S.cramer (b ∘ e)
  refine ⟨x, S.det, ?_, ?_⟩
  · have h := Matrix.mulVec_cramer S (b ∘ e)
    funext i
    have hi := congrFun h (e.symm i)
    change (M *ᵥ x) (e (e.symm i)) = S.det • b (e (e.symm i)) at hi
    rwa [e.apply_symm_apply] at hi
  · change ((Polynomial.evalRingHom (1 : ℂ)).mapMatrix S).det ≠ 0 at hd
    exact fun hn => hd (((Polynomial.evalRingHom (1 : ℂ)).map_det S).symm.trans hn)

private def tailIndex {n : ℕ} (q : Fin n) (i : Fin (n - (q.val + 1))) : Fin n :=
  ⟨q.val + 1 + i.val, by omega⟩

private abbrev SystemRows {n : ℕ} (p q j : Fin n) :=
  Fin p.val ⊕ Fin (n - (q.val + 1)) ⊕ Fin j.val ⊕ Unit

private def flagMatrix {R : Type*} [CommRing R] {n s : ℕ}
    (p q j : Fin n) (A B C : Matrix (Fin n) (Fin n) R) (v : Fin s → Fin n → R) :
    Matrix (SystemRows p q j) (Fin n ⊕ Fin s) R
  | .inl a, .inl k => A (a.castLE p.isLt.le) k
  | .inr (.inl c), .inl k => C (tailIndex q c) k
  | .inr (.inr (.inl b)), .inl k => B (b.castLE j.isLt.le) k
  | .inr (.inr (.inl b)), .inr t => -rowValue B (b.castLE j.isLt.le) (v t)
  | .inr (.inr (.inr ())), .inl k => if k = p then 1 else 0
  | _, _ => 0

private lemma flagMatrix_mulVec {R : Type*} [CommRing R] {n s : ℕ}
    (p q j : Fin n) (A B C : Matrix (Fin n) (Fin n) R) (v : Fin s → Fin n → R)
    (x : Fin n ⊕ Fin s → R) (d : R) :
    flagMatrix p q j A B C v *ᵥ x = Pi.single (.inr (.inr (.inr ()))) d ↔
      (∀ i : Fin n, i < p → rowValue A i (x ∘ Sum.inl) = 0) ∧
      (∀ i : Fin n, q < i → rowValue C i (x ∘ Sum.inl) = 0) ∧
      (∀ i : Fin n, i < j →
        rowValue B i (x ∘ Sum.inl) = ∑ t, x (.inr t) * rowValue B i (v t)) ∧
      x (.inl p) = d := by
  classical
  have hA (i : Fin p.val) :
      (flagMatrix p q j A B C v *ᵥ x) (.inl i) =
        rowValue A (i.castLE p.isLt.le) (x ∘ Sum.inl) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, flagMatrix, rowValue]
  have hC (i : Fin (n - (q.val + 1))) :
      (flagMatrix p q j A B C v *ᵥ x) (.inr (.inl i)) =
        rowValue C (tailIndex q i) (x ∘ Sum.inl) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, flagMatrix, rowValue]
  have hB (i : Fin j.val) :
      (flagMatrix p q j A B C v *ᵥ x) (.inr (.inr (.inl i))) =
        rowValue B (i.castLE j.isLt.le) (x ∘ Sum.inl) -
          ∑ t, x (.inr t) * rowValue B (i.castLE j.isLt.le) (v t) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, flagMatrix, rowValue,
      neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg, Function.comp_apply]
    rw [add_right_inj]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    exact mul_comm _ _
  have hn : (flagMatrix p q j A B C v *ᵥ x) (.inr (.inr (.inr ()))) = x (.inl p) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, flagMatrix]
  constructor
  · intro hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      simpa [hA] using congrFun hx (.inl ⟨i.val, hi⟩)
    · intro i hi
      let k : Fin (n - (q.val + 1)) := ⟨i.val - (q.val + 1), by omega⟩
      have hk : tailIndex q k = i := Fin.ext (by dsimp [tailIndex, k]; omega)
      simpa [hC, hk] using congrFun hx (.inr (.inl k))
    · intro i hi
      simpa [hB, sub_eq_zero] using congrFun hx (.inr (.inr (.inl ⟨i.val, hi⟩)))
    · simpa [hn] using congrFun hx (.inr (.inr (.inr ())))
  · rintro ⟨ha, hc, hb, hd⟩
    funext i
    rcases i with i | (i | (i | ⟨⟩))
    · rw [hA, ha _ i.isLt]
      simp
    · rw [hC, hc _ (by change q.val < q.val + 1 + i.val; omega)]
      simp
    · rw [hB, hb _ i.isLt, sub_self]
      simp
    · simp [hn, hd]

private lemma map_flagMatrix {n s : ℕ} (p q j : Fin n)
    (A B C : Matrix (Fin n) (Fin n) Poly) (v : Fin s → Fin n → Poly) (t : ℂ) :
    (flagMatrix p q j A B C v).map (Polynomial.evalRingHom t) =
      flagMatrix p q j (A.map (Polynomial.evalRingHom t))
        (B.map (Polynomial.evalRingHom t)) (C.map (Polynomial.evalRingHom t))
        (specialize t ∘ v) := by
  ext i k
  rcases i with i | (i | (i | ⟨⟩)) <;> rcases k with k | k <;>
    simp [flagMatrix, Matrix.map_apply, eval_rowValue, rowAt_apply]
  split <;> simp

private lemma index_le_of_strictMono {n m : ℕ} (j : Fin m → Fin n)
    (hj : StrictMono j) (s : Fin m) : s.val ≤ (j s).val := by
  calc
    s.val = (Finset.image j (Finset.Iio s)).card := by
      rw [Finset.card_image_of_injective _ hj.injective, Fin.card_Iio]
    _ ≤ (Finset.Iio (j s)).card := by
      rw [image_Iio j hj]
      exact Finset.card_le_card Finset.inter_subset_right
    _ = _ := Fin.card_Iio _

/-- Each column is constrained by its two interval endpoints and the earlier rows of the third
flag. A nonsingular system at the coordinate flags gives polynomial solutions by Cramer's rule. -/
private lemma polynomial_flag_column {n m : ℕ} (p q j : Fin m → Fin n)
    (hpq : ∀ s, p s ≤ q s) (hj : StrictMono j)
    (hd : ∀ s, (q s).val - (p s).val = (j s).val - s.val)
    (B₁ : Fin n → Coordinates n →ₗ[ℂ] ℂ)
    (hB₁ : ∀ s t, B₁ (j s) (intervalVector (p t) (q t)) = if s = t then 1 else 0)
    (hB₀ : ∀ i, (∀ t, j t ≠ i) → ∀ t, B₁ i (intervalVector (p t) (q t)) = 0)
    (hBsep : ∀ s (x : Coordinates n), x ∈ intervalSubmodule (p s) (q s) →
      (∀ i, i < j s → (∀ t, j t ≠ i) → B₁ i x = 0) →
      ∃ c : ℂ, x = c • intervalVector (p s) (q s))
    (A B C : Matrix (Fin n) (Fin n) Poly)
    (hA : ∀ i, rowAt A 1 i = coord i) (hB : ∀ i, rowAt B 1 i = B₁ i)
    (hC : ∀ i, rowAt C 1 i = coord i)
    (s : Fin m) (v : Fin m → Fin n → Poly)
    (hv : ∀ r : Fin s.val, ∃ d : ℂ, d ≠ 0 ∧
        specialize 1 (v (r.castLE s.isLt.le)) =
          d • intervalVector (p (r.castLE s.isLt.le)) (q (r.castLE s.isLt.le))) :
    ∃ (x w : Fin n → Poly),
      (∀ i, i < p s → rowValue A i x = 0) ∧
      (∀ i, q s < i → rowValue C i x = 0) ∧
      (∀ i, i < j s → rowValue B i w = 0) ∧
      (rowValue B (j s) w).eval 1 ≠ 0 ∧
      (∃ d : ℂ, d ≠ 0 ∧ specialize 1 x = d • intervalVector (p s) (q s)) ∧
      ∃ a : Fin s.val → Poly, w = x - ∑ r, a r • v (r.castLE s.isLt.le) := by
  classical
  let before (r : Fin s.val) : Fin m := r.castLE s.isLt.le
  let M := flagMatrix (p s) (q s) (j s) A B C (v ∘ before)
  let e : SystemRows (p s) (q s) (j s) → Poly := Pi.single (.inr (.inr (.inr ()))) 1
  have hc : Fintype.card (Fin n ⊕ Fin s.val) =
      Fintype.card (SystemRows (p s) (q s) (j s)) := by
    simp only [SystemRows, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have := (q s).isLt
    have := hpq s
    have := hd s
    have := index_le_of_strictMono j hj s
    omega
  choose d hd0 heq using hv
  have prev (i : Fin n) (r : Fin s.val) :
      rowAt B 1 i (specialize 1 (v (before r))) =
        d r * B₁ i (intervalVector (p (before r)) (q (before r))) := by
    change rowAt B 1 i (specialize 1 (v (r.castLE s.isLt.le))) = _
    rw [hB, heq r, map_smul, smul_eq_mul]
  have specialize_system (y : Fin n ⊕ Fin s.val → ℂ) (z : ℂ)
      (hy : (M.map (Polynomial.evalRingHom 1)) *ᵥ y = Pi.single (.inr (.inr (.inr ()))) z) :
      (∃ a : ℂ, y ∘ Sum.inl = a • intervalVector (p s) (q s)) ∧
        (∀ i, i < j s → B₁ i (y ∘ Sum.inl) =
          ∑ r, y (.inr r) * (d r * B₁ i (intervalVector (p (before r)) (q (before r))))) ∧
        y (.inl (p s)) = z := by
    change (flagMatrix (p s) (q s) (j s) A B C (v ∘ before)).map
      (Polynomial.evalRingHom 1) *ᵥ y = _ at hy
    rw [map_flagMatrix, flagMatrix_mulVec] at hy
    simp only [← rowAt_apply, hA, hB, hC, Function.comp_apply, coord, LinearMap.proj_apply] at hy
    have hb (i : Fin n) (hi : i < j s) : B₁ i (y ∘ Sum.inl) =
        ∑ r, y (.inr r) * (d r * B₁ i (intervalVector (p (before r)) (q (before r)))) := by
      rw [hy.2.2.1 i hi]
      apply Finset.sum_congr rfl
      intro r _
      rw [← (hB i), prev, hB]
    refine ⟨hBsep s (y ∘ Sum.inl) ?_ ?_, hb, hy.2.2.2⟩
    · exact mem_intervalSubmodule.mpr fun i hi => hi.elim (hy.1 i) (hy.2.1 i)
    · intro i hi hnone
      rw [hb i hi]
      simp [hB₀ i hnone]
  have hker (y : Fin n ⊕ Fin s.val → ℂ)
      (hy : (M.map (Polynomial.evalRingHom 1)) *ᵥ y = 0) : y = 0 := by
    rw [← Pi.single_zero (.inr (.inr (.inr ())))] at hy
    obtain ⟨⟨a, ha⟩, hb, hn⟩ := specialize_system y 0 hy
    have hy₀ : (y ∘ Sum.inl : Fin n → ℂ) = 0 := by
      have h := congrFun ha (p s)
      change y (.inl (p s)) = a * intervalVector (p s) (q s) (p s) at h
      rw [hn] at h
      have ha₀ : a = 0 :=
        (mul_eq_zero.mp h.symm).resolve_right (intervalVector_apply_ne _ _ _ (Or.inl rfl))
      simp [ha, ha₀]
    funext k
    rcases k with k | k
    · exact congrFun hy₀ k
    · have hlt : j (before k) < j s := hj (show before k < s from k.isLt)
      have h := hb _ hlt
      rw [hy₀, map_zero, Finset.sum_eq_single k] at h
      · have hk : (B₁ (j (before k)))
            (intervalVector (p (before k)) (q (before k))) = 1 := by simp [hB₁]
        rw [hk, mul_one] at h
        exact (mul_eq_zero.mp h.symm).resolve_right (hd0 k)
      · intro r _ hne
        have hne' : before k ≠ before r := fun eq => hne (Fin.ext (congrArg Fin.val eq).symm)
        simp [hB₁, hne']
      · simp
  obtain ⟨y, det, hy, hdet⟩ := exists_polynomial_solution M hc e hker
  have hy' : M *ᵥ y = Pi.single (.inr (.inr (.inr ()))) det := by
    rw [hy]
    ext i
    by_cases hi : i = .inr (.inr (.inr ())) <;> simp [e, hi]
  have hyeval : (M.map (Polynomial.evalRingHom 1)) *ᵥ specialize 1 y =
      Pi.single (.inr (.inr (.inr ()))) (det.eval 1) := by
    funext i
    change (M.map (Polynomial.evalRingHom 1) *ᵥ (Polynomial.evalRingHom 1 ∘ y)) i = _
    rw [← RingHom.map_mulVec (Polynomial.evalRingHom 1) M y i, hy']
    by_cases hi : i = .inr (.inr (.inr ())) <;> simp [hi]
  obtain ⟨⟨a, ha⟩, _, hn⟩ := specialize_system (specialize 1 y) (det.eval 1) hyeval
  have ha₀ : a ≠ 0 := by
    intro he
    have h := congrFun ha (p s)
    change (y (.inl (p s))).eval 1 = _ at h
    change (y (.inl (p s))).eval 1 = _ at hn
    simp [he, hn] at h
    exact hdet h
  change flagMatrix (p s) (q s) (j s) A B C (v ∘ before) *ᵥ y = _ at hy'
  rw [flagMatrix_mulVec] at hy'
  let x := y ∘ Sum.inl
  let w := x - ∑ r, y (.inr r) • v (before r)
  refine ⟨x, w, hy'.1, hy'.2.1, ?_, ?_, ⟨a, ha₀, ha⟩, ⟨fun r => y (.inr r), rfl⟩⟩
  · intro i hi
    have : rowValue B i w = rowValue B i x - ∑ r, y (.inr r) * rowValue B i (v (before r)) := by
      let f : (Fin n → Poly) →ₗ[Poly] Poly := (LinearMap.proj i).comp B.mulVecLin
      change f w = f x - ∑ r, y (.inr r) * f (v (before r))
      simp only [w, map_sub, map_sum, map_smul, smul_eq_mul]
    rw [this, hy'.2.2.1 i hi]
    simp only [Function.comp_apply, sub_self]
  · have hs : specialize 1 w = specialize 1 x - ∑ r, (y (.inr r)).eval 1 •
        specialize 1 (v (before r)) := by
      ext i
      change Polynomial.evalRingHom 1 (w i) = _
      simp [w, specialize, Polynomial.eval_finsetSum]
    rw [eval_rowValue, hs, map_sub, map_sum, show specialize 1 x =
      a • intervalVector (p s) (q s) from ha, map_smul, hB, hB₁, if_pos rfl]
    have hz (r : Fin s.val) : B₁ (j s) (specialize 1 (v (before r))) = 0 := by
      change B₁ (j s) (specialize 1 (v (r.castLE s.isLt.le))) = 0
      rw [heq r, map_smul, hB₁, if_neg (ne_of_gt (show before r < s from r.isLt)), smul_zero]
    simpa [map_smul, hz] using ha₀

private lemma polynomial_flag_vectors {n m : ℕ} (p q j : Fin m → Fin n)
    (hpq : ∀ s, p s ≤ q s) (hp : Function.Injective p)
    (horder : ∀ s t, p s < p t ↔ q s < q t)
    (hj : StrictMono j)
    (hd : ∀ s, (q s).val - (p s).val = (j s).val - s.val)
    (fA fB fC : Fin n → Coordinates n →ₗ[ℂ] ℂ) :
    ∃ (A B C : Matrix (Fin n) (Fin n) Poly) (v w : Fin m → Fin n → Poly),
      (∀ i, rowAt A 0 i = fA i) ∧ (∀ i, rowAt B 0 i = fB i) ∧
      (∀ i, rowAt C 0 i = fC i) ∧
      ∀ s, (∀ i, i < p s → rowValue A i (v s) = 0) ∧
      (∀ i, q s < i → rowValue C i (v s) = 0) ∧
      (∀ i, i < j s → rowValue B i (w s) = 0) ∧
      (rowValue B (j s) (w s)).eval 1 ≠ 0 ∧
      ∃ a : Fin s.val → Poly, w s = v s - ∑ r, a r • v (r.castLE s.isLt.le) := by
  classical
  obtain ⟨b, hb, hb₀, hsep⟩ := base_rows p q j hpq hp horder hj hd
  let A := interpolateRows fA coord
  let B := interpolateRows fB b
  let C := interpolateRows fC coord
  have h0 (f g : Fin n → Coordinates n →ₗ[ℂ] ℂ) (i : Fin n) :
      rowAt (interpolateRows f g) 0 i = f i := by simp [rowAt_interpolate]
  have h1 (f g : Fin n → Coordinates n →ₗ[ℂ] ℂ) (i : Fin n) :
      rowAt (interpolateRows f g) 1 i = g i := by simp [rowAt_interpolate, add_sub_cancel]
  let P (v w : Fin m → Fin n → Poly) (s : Fin m) : Prop :=
    (∀ i, i < p s → rowValue A i (v s) = 0) ∧
    (∀ i, q s < i → rowValue C i (v s) = 0) ∧
    (∀ i, i < j s → rowValue B i (w s) = 0) ∧
    (rowValue B (j s) (w s)).eval 1 ≠ 0 ∧
    (∃ d : ℂ, d ≠ 0 ∧ specialize 1 (v s) = d • intervalVector (p s) (q s)) ∧
    ∃ a : Fin s.val → Poly, w s = v s - ∑ r, a r • v (r.castLE s.isLt.le)
  have ex (k : ℕ) (hk : k ≤ m) : ∃ v w, ∀ s : Fin m, s.val < k → P v w s := by
    induction k with
    | zero => exact ⟨0, 0, fun s hs => (Nat.not_lt_zero _ hs).elim⟩
    | succ k ih =>
      obtain ⟨v, w, hvw⟩ := ih (Nat.le_of_succ_le hk)
      let s : Fin m := ⟨k, hk⟩
      have hprev (r : Fin s.val) : ∃ d : ℂ, d ≠ 0 ∧
          specialize 1 (v (r.castLE s.isLt.le)) =
            d • intervalVector (p (r.castLE s.isLt.le)) (q (r.castLE s.isLt.le)) :=
        (hvw _ r.isLt).2.2.2.2.1
      obtain ⟨x, y, ha, hc, hb, hy, hx, a, he⟩ :=
        polynomial_flag_column p q j hpq hj hd b hb hb₀ hsep A B C
          (h1 fA coord) (h1 fB b) (h1 fC coord) s v hprev
      refine ⟨Function.update v s x, Function.update w s y, ?_⟩
      intro t ht
      have hearlier (t : Fin m) (ht : t ≤ s) (r : Fin t.val) :
          r.castLE t.isLt.le ≠ s :=
        ne_of_lt ((show r.castLE t.isLt.le < t from r.isLt).trans_le ht)
      by_cases hts : t = s
      · subst t
        exact ⟨by simpa using ha, by simpa using hc, by simpa using hb,
          by simpa using hy, by simpa using hx, a,
          by simpa [Function.update_of_ne (hearlier s le_rfl _)] using he⟩
      · have hlt : t < s := lt_of_le_of_ne (by exact Nat.le_of_lt_succ ht) hts
        have ht' := hvw t hlt
        rcases ht' with ⟨ha', hc', hb', hw', hv', a', he'⟩
        simp only [P, Function.update_of_ne hts]
        refine ⟨ha', hc', hb', hw', hv', a', ?_⟩
        simpa only [Function.update_of_ne (hearlier t hlt.le _)] using he'
  obtain ⟨v, w, h⟩ := ex m le_rfl
  refine ⟨A, B, C, v, w, h0 fA coord, h0 fB b, h0 fC coord, ?_⟩
  intro s
  exact ⟨(h s s.isLt).1, (h s s.isLt).2.1, (h s s.isLt).2.2.1, (h s s.isLt).2.2.2.1,
    (h s s.isLt).2.2.2.2.2⟩

private lemma polynomial_eventually_ne_zero (d : Poly) (hd : d.eval 1 ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), d.eval t ≠ 0 := by
  have hd' : d ≠ 0 := fun h => by simp [h] at hd
  let S : Set ℂ := {t | d.eval t = 0} \ {0}
  have hs : S.Finite := d.roots.finite_toSet.subset fun x hx =>
    (Polynomial.mem_roots hd').mpr hx.1
  have h0 : (0 : ℂ) ∈ Sᶜ := by simp [S]
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ Sᶜ :=
    eventually_nhdsWithin_of_eventually_nhds (hs.isClosed.isOpen_compl.mem_nhds h0)
  filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
  exact fun h => ht ⟨h, ht0⟩

private lemma eventual_rayleigh_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} (e : E ≃ₗ[ℂ] Coordinates n) {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (hn : finrank ℂ E = n) (M : Matrix (Fin n) (Fin n) Poly)
    (hM : ∀ i x, rowAt M 0 i (e x) = (hT.eigenvectorBasis hn).repr x i)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i : Fin n,
      (∀ x : E, (∀ k, k < i → rowAt M t k (e x) = 0) →
        quadratic T x ≤ (hT.eigenvalues hn i + ε) * ‖x‖ ^ 2) ∧
      (∀ x : E, (∀ k, i < k → rowAt M t k (e x) = 0) →
        (hT.eigenvalues hn i - ε) * ‖x‖ ^ 2 ≤ quadratic T x) := by
  let b := hT.eigenvectorBasis hn
  let a := hT.eigenvalues hn
  let F (i : Fin n) (t : ℂ) (x : E) :=
    ∑ k, (a k - a i) * ‖rowAt M t k (e x)‖ ^ 2
  have hzero (i : Fin n) (x : E) : F i 0 x = quadratic T x - a i * ‖x‖ ^ 2 := by
    simp only [F, hM, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [quadratic_eq_sum T b a (hT.apply_eigenvectorBasis hn), norm_sq_eq_sum b]
  have hcont (i : Fin n) : Continuous fun z : ℂ × E => F i z.1 z.2 := by
    have prow (k : Fin n) : Continuous fun z : ℂ × E => rowAt M z.1 k (e z.2) := by
      change Continuous (fun z : ℂ × E => ∑ j : Fin n, (M k j).eval z.1 * (e z.2) j)
      apply continuous_finsetSum
      intro j _
      exact ((M k j).continuous.comp continuous_fst).mul
        ((continuous_apply j).comp
          (e.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd))
    apply continuous_finsetSum
    intro k _
    exact ((prow k).norm.pow 2).const_mul _
  have unif (i : Fin n) :
      ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x ∈ Metric.sphere (0 : E) 1, |F i t x - F i 0 x| < ε := by
    apply (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    intro x _
    have h : Continuous fun z : ℂ × E => |F i z.1 z.2 - F i 0 z.2| := by
      exact ((hcont i).sub ((hcont i).comp (continuous_const.prodMk continuous_snd))).abs
    exact h.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  have extend (t : ℂ) (i : Fin n)
      (ht : ∀ x ∈ Metric.sphere (0 : E) 1, |F i t x - F i 0 x| < ε) (x : E) :
      |F i t x - F i 0 x| ≤ ε * ‖x‖ ^ 2 := by
    by_cases hx : x = 0
    · simp [hx, F]
    have hn' : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : E := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hu : u ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, show u = ((‖x‖⁻¹ : ℝ) : ℂ) • x from rfl, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_mul_cancel₀ hn'.ne'
    have hxu : x = (‖x‖ : ℂ) • u := by
      rw [show (‖x‖ : ℂ) • u = (‖x‖ : ℂ) • (((‖x‖⁻¹ : ℝ) : ℂ) • x) from rfl,
        smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn'.ne', Complex.ofReal_one, one_smul]
    have hom (z : ℂ) : F i z x = ‖x‖ ^ 2 * F i z u := by
      calc
        F i z x = F i z ((‖x‖ : ℂ) • u) := congrArg (F i z) hxu
        _ = _ := by
          simp only [F, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x),
            Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
    rw [hom t, hom 0, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖), mul_comm ε]
    exact mul_le_mul_of_nonneg_left (ht u hu).le (sq_nonneg _)
  filter_upwards [Filter.eventually_all.mpr unif] with t ht i
  constructor
  · intro x hx
    have H : F i t x ≤ 0 := by
      apply Finset.sum_nonpos
      intro k _
      by_cases h : k < i
      · simp [hx k h]
      · exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hT.eigenvalues_antitone hn (le_of_not_gt h))) (sq_nonneg _)
    have h := (abs_le.mp (extend t i (ht i) x)).1
    rw [hzero] at h
    linarith [H]
  · intro x hx
    have H : 0 ≤ F i t x := by
      apply Finset.sum_nonneg
      intro k _
      by_cases h : i < k
      · simp [hx k h]
      · exact mul_nonneg (sub_nonneg.mpr (hT.eigenvalues_antitone hn (le_of_not_gt h)))
          (sq_nonneg _)
    have h := (abs_le.mp (extend t i (ht i) x)).2
    rw [hzero] at h
    linarith [H]

private lemma span_contained {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    (v : ι → E) (f : E →ₗ[ℂ] ℂ) (h : ∀ i, f (v i) = 0)
    (x : Submodule.span ℂ (Set.range v)) : f (x : E) = 0 :=
  have hh : Submodule.span ℂ (Set.range v) ≤ f.ker :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  hh x.property

private lemma upper_compression {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {n m : ℕ} (V : Submodule ℂ E) (hm : finrank ℂ V = m)
    (v : Fin m → V) (hv : LinearIndependent ℂ v)
    (p : Fin m → Fin n) (hp : Monotone p) (L : Fin n → E →ₗ[ℂ] ℂ)
    (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) (bound : Fin n → ℝ)
    (hvL : ∀ s i, i < p s → L i (v s : E) = 0)
    (hbound : ∀ i x, (∀ k, k < i → L k x = 0) → quadratic T x ≤ bound i * ‖x‖ ^ 2) :
    ∀ s, (compress_symm V hT).eigenvalues hm s ≤ bound (p s) := by
  intro s
  let index (i : Fin (m - s.val)) : Fin m := ⟨s.val + i.val, by omega⟩
  let U := Submodule.span ℂ (Set.range (v ∘ index))
  have hs : finrank ℂ U = m - s.val := by
    rw [finrank_span_eq_card (hv.comp index (by
      intro a b hab
      apply Fin.ext
      have := congrArg Fin.val hab
      dsimp [index] at this
      omega)), Fintype.card_fin]
  apply eigenvalue_le_of_submodule (compress_symm V hT) hm s U (by rw [hs]; omega)
  intro x
  rw [compress_quadratic]
  apply hbound
  intro k hk
  exact span_contained (v ∘ index) ((L k).comp V.subtype)
    (fun i => hvL _ _ (hk.trans_le (hp (show s ≤ index i from Nat.le_add_right _ _)))) x

private lemma lower_compression {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {n m : ℕ} (V : Submodule ℂ E) (hm : finrank ℂ V = m)
    (v : Fin m → V) (hv : LinearIndependent ℂ v)
    (q : Fin m → Fin n) (hq : Monotone q) (L : Fin n → E →ₗ[ℂ] ℂ)
    (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) (bound : Fin n → ℝ)
    (hvL : ∀ s i, q s < i → L i (v s : E) = 0)
    (hbound : ∀ i x, (∀ k, i < k → L k x = 0) → bound i * ‖x‖ ^ 2 ≤ quadratic T x) :
    ∀ s, bound (q s) ≤ (compress_symm V hT).eigenvalues hm s := by
  intro s
  let index : Fin (s.val + 1) → Fin m := Fin.castLE s.isLt
  let U := Submodule.span ℂ (Set.range (v ∘ index))
  have hs : finrank ℂ U = s.val + 1 := by
    rw [finrank_span_eq_card (hv.comp index (Fin.strictMono_castLE _).injective), Fintype.card_fin]
  apply eigenvalue_ge_of_submodule (compress_symm V hT) hm s U (by rw [hs]; omega)
  intro x
  rw [compress_quadratic]
  apply hbound
  intro k hk
  exact span_contained (v ∘ index) ((L k).comp V.subtype)
    (fun i => hvL _ _ ((hq (show index i ≤ s from Nat.le_of_lt_succ i.isLt)).trans_lt hk)) x

/-- For matched spectral intervals, the offsets determine the ranks in the third flag. -/
private lemma interval_eigenvalue_inequality {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {n m : ℕ} (hn : finrank ℂ E = n)
    (A B : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (p q j : Fin m → Fin n) (hpq : ∀ s, p s ≤ q s) (hp : Function.Injective p)
    (horder : ∀ s t, p s < p t ↔ q s < q t) (hj : StrictMono j)
    (hd : ∀ s, (q s).val - (p s).val = (j s).val - s.val) :
    ∑ s, (hA.add hB).eigenvalues hn (q s) ≤
      ∑ s, hA.eigenvalues hn (p s) + ∑ s, hB.eigenvalues hn (j s) := by
  classical
  let C := A + B
  let hC : C.IsSymmetric := hA.add hB
  let e := (hA.eigenvectorBasis hn).toBasis.equivFun
  let f (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) (i : Fin n) : Coordinates n →ₗ[ℂ] ℂ :=
    ((hT.eigenvectorBasis hn).toBasis.coord i).comp e.symm.toLinearMap
  have hf (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) (i : Fin n) (x : E) :
      f T hT i (e x) = (hT.eigenvectorBasis hn).repr x i := by simp [f]
  obtain ⟨PA, PB, PC, v, w, hPA, hPB, hPC, hpoly⟩ :=
    polynomial_flag_vectors p q j hpq hp horder hj hd (f A hA) (f B hB) (f C hC)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ : ℝ := ε / (3 * (m : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδ' : 3 * (m : ℝ) * δ ≤ ε := by
    have hh : (3 * (m : ℝ) + 1) * δ = ε := by
      dsimp [δ]
      field_simp
    linarith
  have ra := eventual_rayleigh_bounds e hA hn PA (fun i x => (DFunLike.congr_fun (hPA i) (e x)).trans (hf A hA i x)) δ hδ
  have rb := eventual_rayleigh_bounds e hB hn PB (fun i x => (DFunLike.congr_fun (hPB i) (e x)).trans (hf B hB i x)) δ hδ
  have rc := eventual_rayleigh_bounds e hC hn PC (fun i x => (DFunLike.congr_fun (hPC i) (e x)).trans (hf C hC i x)) δ hδ
  have rd : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ s, (rowValue PB (j s) (w s)).eval t ≠ 0 :=
    Filter.eventually_all.mpr fun s => polynomial_eventually_ne_zero _ (hpoly s).2.2.2.1
  obtain ⟨t, hqa, hqb, hqc, hdiag⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds ra).and
      ((eventually_nhdsWithin_of_eventually_nhds rb).and
        ((eventually_nhdsWithin_of_eventually_nhds rc).and rd))).exists
  let va (s : Fin m) : E := e.symm (specialize t (v s))
  let vb (s : Fin m) : E := e.symm (specialize t (w s))
  let V := Submodule.span ℂ (Set.range va)
  let L (M : Matrix (Fin n) (Fin n) Poly) (i : Fin n) : E →ₗ[ℂ] ℂ :=
    (rowAt M t i).comp e.toLinearMap
  have hvA (s : Fin m) (i : Fin n) (hi : i < p s) : L PA i (va s) = 0 := by
    simpa [L, va, eval_rowValue] using congrArg (Polynomial.eval t) ((hpoly s).1 i hi)
  have hvC (s : Fin m) (i : Fin n) (hi : q s < i) : L PC i (va s) = 0 := by
    simpa [L, va, eval_rowValue] using congrArg (Polynomial.eval t) ((hpoly s).2.1 i hi)
  have hvB (s : Fin m) (i : Fin n) (hi : i < j s) : L PB i (vb s) = 0 := by
    simpa [L, vb, eval_rowValue] using congrArg (Polynomial.eval t) ((hpoly s).2.2.1 i hi)
  have hvbi : LinearIndependent ℂ vb := by
    apply lower_triangular_independent vb (fun s => L PB (j s))
    · exact fun s u hu => hvB u (j s) (hj hu)
    · intro s
      simpa [L, vb, eval_rowValue] using hdiag s
  have hva (s) : va s ∈ V := Submodule.subset_span (Set.mem_range_self s)
  have hvb (s) : vb s ∈ V := by
    obtain ⟨a, ha⟩ := (hpoly s).2.2.2.2
    have spec : specialize t (w s) =
        specialize t (v s) - ∑ r, (a r).eval t • specialize t (v (r.castLE s.isLt.le)) := by
      ext k
      simp [ha, specialize, Polynomial.eval_finsetSum]
    change e.symm (specialize t (w s)) ∈ V
    rw [spec, map_sub, map_sum]
    refine V.sub_mem (hva s) (V.sum_mem fun r _ => ?_)
    rw [map_smul]
    exact V.smul_mem _ (hva _)
  have hm : finrank ℂ V = m := by
    refine le_antisymm ((finrank_range_le_card (R := ℂ) va).trans_eq (Fintype.card_fin m)) ?_
    have hle : Submodule.span ℂ (Set.range vb) ≤ V :=
      Submodule.span_le.mpr fun x ⟨s, hs⟩ => hs ▸ hvb s
    have hh := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hvbi, Fintype.card_fin] at hh
    exact hh
  have hvai : LinearIndependent ℂ va := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    exact (Fintype.card_fin m).trans hm.symm
  let vaV (s : Fin m) : V := ⟨va s, hva s⟩
  let vbV (s : Fin m) : V := ⟨vb s, hvb s⟩
  have haV : LinearIndependent ℂ vaV := LinearIndependent.of_comp V.subtype hvai
  have hbV : LinearIndependent ℂ vbV := LinearIndependent.of_comp V.subtype hvbi
  let σ := Tuple.sort p
  have hps : StrictMono (p ∘ σ) :=
    (Tuple.monotone_sort p).strictMono_of_injective (hp.comp σ.injective)
  have hqs : StrictMono (q ∘ σ) := fun s u hsu => (horder _ _).mp (hps hsu)
  have ha := upper_compression V hm (vaV ∘ σ) (haV.comp σ σ.injective)
    (p ∘ σ) hps.monotone (L PA) A hA (fun i => hA.eigenvalues hn i + δ)
    (fun s => hvA (σ s)) (fun i => (hqa i).1)
  have hb := upper_compression V hm vbV hbV j hj.monotone (L PB) B hB
    (fun i => hB.eigenvalues hn i + δ) hvB (fun i => (hqb i).1)
  have hc := lower_compression V hm (vaV ∘ σ) (haV.comp σ σ.injective)
    (q ∘ σ) hqs.monotone (L PC) C hC (fun i => hC.eigenvalues hn i - δ)
    (fun s => hvC (σ s)) (fun i => (hqc i).2)
  have HA := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => ha s)
  have HB := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hb s)
  have HC := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hc s)
  simp only [Function.comp_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at HA HB HC
  rw [Equiv.sum_comp σ (fun s => hA.eigenvalues hn (p s))] at HA
  rw [Equiv.sum_comp σ (fun s => hC.eigenvalues hn (q s))] at HC
  rw [sum_eigenvalues_eq_trace (compress_symm V hA) hm] at HA
  rw [sum_eigenvalues_eq_trace (compress_symm V hB) hm] at HB
  rw [sum_eigenvalues_eq_trace (compress_symm V hC) hm] at HC
  simp only [C, map_add, Complex.add_re] at HC
  change ∑ s, hC.eigenvalues hn (q s) ≤ _
  linarith

open OMA.S_mo_50576 (sv)

private lemma roots_from_eigenbasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {n : ℕ} (T : E →ₗ[ℂ] E)
    (b : OrthonormalBasis (Fin n) ℂ E) (a : Fin n → ℝ)
    (h : ∀ i, T (b i) = (a i : ℂ) • b i) :
    T.charpoly.roots.map Complex.re = Finset.univ.val.map a := by
  let D := LinearMap.toMatrix b.toBasis b.toBasis T
  have hD : D = Matrix.diagonal (fun i => (a i : ℂ)) := by
    ext i j
    simp only [D, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, h,
      map_smul, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp [← OrthonormalBasis.coe_toBasis]
    · simp [← OrthonormalBasis.coe_toBasis, hij]
  rw [← T.charpoly_toMatrix b.toBasis, show (LinearMap.toMatrix b.toBasis b.toBasis) T = D from rfl,
    hD, Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp [Function.comp_def]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private lemma sort_map_eq_ofFn {n : ℕ} (a : Fin n → ℝ) (ha : Antitone a) :
    ((Finset.univ : Finset (Fin n)).val.map a).sort (· ≥ ·) = List.ofFn a := by
  rw [Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simpa only [decide_eq_true_eq] using ha.sortedGE_ofFn.pairwise

private lemma eigenvalues_from_basis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {n : ℕ} {T : E →ₗ[ℂ] E}
    (hT : T.IsSymmetric) (hn : finrank ℂ E = n) (b : OrthonormalBasis (Fin n) ℂ E)
    (a : Fin n → ℝ) (ha : Antitone a) (h : ∀ i, T (b i) = (a i : ℂ) • b i) :
    hT.eigenvalues hn = a := by
  have hr := hT.sort_roots_charpoly_eq_eigenvalues hn
  change (T.charpoly.roots.map Complex.re).sort (· ≥ ·) = _ at hr
  rw [roots_from_eigenbasis T b a h, sort_map_eq_ofFn a ha] at hr
  exact List.ofFn_injective hr.symm

private lemma eigenbasis_apply {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (i : Fin n) : Matrix.toEuclideanLin M (hM.eigenvectorBasis i) =
      (hM.eigenvalues i : ℂ) • hM.eigenvectorBasis i := by
  apply WithLp.ofLp_injective 2
  change M *ᵥ ⇑(hM.eigenvectorBasis i) = (hM.eigenvalues i : ℂ) • ⇑(hM.eigenvectorBasis i)
  rw [hM.mulVec_eigenvectorBasis i]
  funext j
  change hM.eigenvalues i • (hM.eigenvectorBasis i).ofLp j =
    (hM.eigenvalues i : ℂ) * (hM.eigenvectorBasis i).ofLp j
  exact Complex.real_smul

private def descendingAbsPerm {n : ℕ} (a : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans (Tuple.sort (fun i => |a i|))

private lemma descendingAbs_antitone {n : ℕ} (a : Fin n → ℝ) :
    Antitone (fun i => |a (descendingAbsPerm a i)|) := by
  exact (Tuple.monotone_sort (fun i => |a i|)).comp_antitone Fin.rev_strictAnti.antitone

private lemma gram_sqrt_multiset {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    Finset.univ.val.map (fun k => Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues k)) =
      Finset.univ.val.map (fun k => |hM.eigenvalues k|) := by
  let G := Mᴴ * M
  let hG : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  have hr := hG.roots_charpoly_eq_eigenvalues
  have hrr : G.charpoly.roots.map Complex.re = Finset.univ.val.map hG.eigenvalues := by
    rw [hr, Multiset.map_map]
    rfl
  have hchar : (Matrix.toEuclideanLin G).charpoly = G.charpoly := by
    rw [← LinearMap.charpoly_toMatrix _ (PiLp.basisFun 2 ℂ (Fin n))]
    change (LinearMap.toMatrix _ _ ((Matrix.toLpLin 2 2) G)).charpoly = _
    rw [Matrix.toLpLin_eq_toLin, LinearMap.toMatrix_toLin]
  have hdiag (i : Fin n) : Matrix.toEuclideanLin G (hM.eigenvectorBasis i) =
      ((hM.eigenvalues i ^ 2 : ℝ) : ℂ) • hM.eigenvectorBasis i := by
    change (Matrix.toLpLin 2 2) (Mᴴ * M) _ = _
    rw [hM.eq, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    change Matrix.toEuclideanLin M (Matrix.toEuclideanLin M _) = _
    rw [eigenbasis_apply hM, map_smul, eigenbasis_apply hM, smul_smul, Complex.ofReal_pow, pow_two]
  have hsq := roots_from_eigenbasis (Matrix.toEuclideanLin G) hM.eigenvectorBasis
    (fun i => hM.eigenvalues i ^ 2) hdiag
  rw [hchar, hrr] at hsq
  have hh := congrArg (Multiset.map Real.sqrt) hsq
  simpa only [Multiset.map_map, Function.comp_apply, Real.sqrt_sq_eq_abs] using hh

private lemma sv_eq_abs_ordered {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (i : Fin n) : sv M (i.val + 1) = |hM.eigenvalues (descendingAbsPerm hM.eigenvalues i)| := by
  let a := hM.eigenvalues
  let σ := descendingAbsPerm a
  have hmap : Finset.univ.val.map (fun k => |a k|) =
      Finset.univ.val.map (fun k => |a (σ k)|) := by
    have hu := congrArg Finset.val (Finset.univ_map_equiv_to_embedding σ)
    change Multiset.map σ Finset.univ.val = Finset.univ.val at hu
    calc
      _ = (Finset.univ.val.map σ).map (fun k => |a k|) := congrArg _ hu.symm
      _ = _ := Multiset.map_map (fun k => |a k|) σ _
  rw [sv, gram_sqrt_multiset hM, hmap, sort_map_eq_ofFn _ (descendingAbs_antitone a)]
  simp [i.isLt, a]

private abbrev DoubleSpace (n : ℕ) :=
  WithLp 2 (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n))

private lemma double_finrank (n : ℕ) : finrank ℂ (DoubleSpace n) = n + n := by
  rw [(WithLp.linearEquiv 2 ℂ _).finrank_eq, Module.finrank_prod]
  simp [finrank_euclideanSpace]

private def double {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : DoubleSpace n →ₗ[ℂ] DoubleSpace n :=
  let e := WithLp.linearEquiv 2 ℂ (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n))
  e.symm.toLinearMap ∘ₗ ((Matrix.toEuclideanLin M).prodMap (-Matrix.toEuclideanLin M)) ∘ₗ
    e.toLinearMap

private lemma double_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : DoubleSpace n) :
    double M x = WithLp.toLp 2
      (Matrix.toEuclideanLin M x.ofLp.1, -Matrix.toEuclideanLin M x.ofLp.2) := rfl

private lemma double_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    double (M + N) = double M + double N := by
  ext x : 1
  simp [double_apply, ← WithLp.toLp_add, add_comm]

private lemma double_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    (double M).IsSymmetric := by
  have h := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  intro x y
  simp [double_apply, WithLp.prod_inner_apply]
  rw [h (WithLp.fst x) (WithLp.fst y), h (WithLp.snd x) (WithLp.snd y)]

private def halves (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n + n) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) Fin.revPerm).trans finSumFinEquiv

private lemma halves_inl {n : ℕ} (i : Fin n) : halves n (.inl i) = i.castAdd n := rfl

private lemma halves_inr {n : ℕ} (i : Fin n) : halves n (.inr i) = (i.castAdd n).rev := by
  apply Fin.ext
  change n + i.rev.val = (i.castAdd n).rev.val
  simp only [Fin.val_rev, Fin.val_castAdd]
  omega

private lemma left_lt_right {n : ℕ} (i j : Fin n) :
    i.castAdd n < (j.castAdd n).rev := by
  change i.val < (j.castAdd n).rev.val
  simp only [Fin.val_rev, Fin.val_castAdd]
  omega

private def signExchange {n : ℕ} (a : Fin n → ℝ) : Equiv.Perm (Fin n ⊕ Fin n) :=
  let f : Fin n ⊕ Fin n → Fin n ⊕ Fin n :=
    Sum.elim (fun i => if a i < 0 then .inr i else .inl i)
      (fun i => if a i < 0 then .inl i else .inr i)
  have he : Function.Involutive f := by
    intro i
    rcases i with i | i <;> by_cases hi : a i < 0 <;> simp [f, hi]
  he.toPerm f

private lemma double_spectrum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    (∀ i : Fin n, (double_symm hM).eigenvalues (double_finrank n) (i.castAdd n) = sv M (i.val + 1)) ∧
    (∀ i : Fin n, (double_symm hM).eigenvalues (double_finrank n) (i.castAdd n).rev = -sv M (i.val + 1)) := by
  let a := hM.eigenvalues
  let σ := descendingAbsPerm a
  let absEig (i : Fin n) := |a (σ i)|
  let F := halves n
  let E := (Equiv.sumCongr σ σ).trans (signExchange a)
  let b₀ := hM.eigenvectorBasis
  let b := (b₀.prod b₀).reindex (E.symm.trans F)
  let d : Fin (n + n) → ℝ := Sum.elim absEig (fun i => -absEig i) ∘ F.symm
  have dl (i : Fin n) : d (F (.inl i)) = absEig i := by simp [d]
  have dr (i : Fin n) : d (F (.inr i)) = -absEig i := by simp [d]
  have hd : Antitone d := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := F.surjective x
    obtain ⟨y, rfl⟩ := F.surjective y
    rcases x with x | x <;> rcases y with y | y
    · rw [dl, dl]
      exact descendingAbs_antitone a (show x ≤ y from hxy)
    · rw [dl, dr]
      exact (neg_nonpos.mpr (abs_nonneg _)).trans (abs_nonneg _)
    · exact (not_le_of_gt (left_lt_right y x)) (by simpa [F, halves_inr, halves_inl] using hxy) |>.elim
    · rw [dr, dr]
      apply neg_le_neg
      have hh : (x.castAdd n).rev ≤ (y.castAdd n).rev := by simpa [F, halves_inr] using hxy
      have hyx : y.castAdd n ≤ x.castAdd n := Fin.rev_le_rev.mp hh
      exact descendingAbs_antitone a (show y ≤ x from hyx)
  have diag₀ (i : Fin n ⊕ Fin n) : double M (b₀.prod b₀ i) =
      ((Sum.elim a (fun k => -a k) i : ℝ) : ℂ) • b₀.prod b₀ i := by
    rcases i with i | i
    · simp [b₀, a, double_apply, OrthonormalBasis.prod_apply, eigenbasis_apply hM,
        ← WithLp.toLp_smul]
    · simp [b₀, a, double_apply, OrthonormalBasis.prod_apply, eigenbasis_apply hM,
        ← WithLp.toLp_smul]
      rw [← WithLp.toLp_neg]
      exact congrArg (WithLp.toLp 2) (Prod.ext (by simp) rfl)
  have diag (i : Fin (n + n)) : double M (b i) = (d i : ℂ) • b i := by
    obtain ⟨i, rfl⟩ := F.surjective i
    have hb : b (F i) = b₀.prod b₀ (E i) := by simp [b]
    rw [hb, diag₀]
    congr 2
    rcases i with i | i
    · rw [dl]
      by_cases hi : a (σ i) < 0 <;>
        simp [E, signExchange, Function.Involutive.toPerm, absEig, hi, abs_of_neg,
          abs_of_nonneg, le_of_not_gt]
    · rw [dr]
      by_cases hi : a (σ i) < 0 <;>
        simp [E, signExchange, Function.Involutive.toPerm, absEig, hi, abs_of_neg,
          abs_of_nonneg, le_of_not_gt]
  rw [eigenvalues_from_basis (double_symm hM) (double_finrank n) b d hd diag]
  constructor
  · intro i
    rw [← halves_inl, dl, sv_eq_abs_ordered hM]
  · intro i
    rw [← halves_inr, dr, sv_eq_abs_ordered hM]

private lemma sv_fin_antitone {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    Antitone (fun i : Fin n => sv M (i.val + 1)) := by
  simpa only [sv_eq_abs_ordered hM] using descendingAbs_antitone hM.eigenvalues

private lemma sv_fin_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (i : Fin n) : 0 ≤ sv M (i.val + 1) := by
  rw [sv_eq_abs_ordered hM]
  exact abs_nonneg _

/-- The positive and negative halves of the spectrum of (M oplus (-M)) allow both directions of
the singular-value comparison to be included in the same trace inequality. -/
private lemma signed_singular_inequality {n m : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i k j : Fin m → Fin n) (hi : StrictMono i) (hk : StrictMono k) (hj : StrictMono j)
    (hik : ∀ s, i s ≤ k s) (hd : ∀ s, (k s).val - (i s).val = (j s).val - s.val)
    (up : Fin m → Prop) [DecidablePred up] :
    (∑ s, if up s then sv (A + B) ((k s).val + 1) - sv A ((i s).val + 1)
      else sv A ((k s).val + 1) - sv (A + B) ((i s).val + 1)) ≤
      ∑ s, sv B ((j s).val + 1) := by
  let L (a : Fin n) := a.castAdd n
  let R (a : Fin n) := (L a).rev
  let p (s : Fin m) := if up s then L (i s) else R (k s)
  let q (s : Fin m) := if up s then L (k s) else R (i s)
  let j' := L ∘ j
  have hpq (s : Fin m) : p s ≤ q s := by
    by_cases h : up s
    · simpa only [p, q, if_pos h] using (show L (i s) ≤ L (k s) from hik s)
    · simpa only [p, q, if_neg h] using Fin.rev_le_rev.mpr (show L (i s) ≤ L (k s) from hik s)
  have hp : Function.Injective p := by
    intro s t H
    by_cases hs : up s <;> by_cases ht : up t
    · have h : L (i s) = L (i t) := by simpa only [p, if_pos hs, if_pos ht] using H
      exact hi.injective ((Fin.castAdd_injective n n) h)
    · have h : L (i s) = R (k t) := by simpa only [p, if_pos hs, if_neg ht] using H
      exact ((left_lt_right (i s) (k t)).ne h).elim
    · have h : R (k s) = L (i t) := by simpa only [p, if_neg hs, if_pos ht] using H
      exact ((left_lt_right (i t) (k s)).ne h.symm).elim
    · have h : R (k s) = R (k t) := by simpa only [p, if_neg hs, if_neg ht] using H
      exact hk.injective ((Fin.castAdd_injective n n) (Fin.rev_involutive.injective h))
  have hord (s t : Fin m) : p s < p t ↔ q s < q t := by
    by_cases hs : up s <;> by_cases ht : up t
    · simp only [p, q, if_pos hs, if_pos ht]
      exact hi.lt_iff_lt.trans hk.lt_iff_lt.symm
    · simp only [p, q, if_pos hs, if_neg ht]
      exact iff_of_true (left_lt_right (i s) (k t)) (left_lt_right (k s) (i t))
    · simp only [p, q, if_neg hs, if_pos ht]
      exact iff_of_false (not_lt_of_gt (left_lt_right (i t) (k s)))
        (not_lt_of_gt (left_lt_right (k t) (i s)))
    · simp only [p, q, if_neg hs, if_neg ht, R, Fin.rev_lt_rev]
      exact hk.lt_iff_lt.trans hi.lt_iff_lt.symm
  have hwidth (s : Fin m) : (q s).val - (p s).val = (j' s).val - s.val := by
    by_cases hs : up s
    · simpa [p, q, if_pos hs, j', L] using hd s
    · simp only [p, q, if_neg hs, R, L, j', Function.comp_apply, Fin.val_rev, Fin.val_castAdd]
      have := hd s
      have := hik s
      omega
  let a := double_symm hA
  let b := double_symm hB
  let c := double_symm (hA.add hB)
  have hc : (⟨double A + double B, a.add b⟩ :
      {T : DoubleSpace n →ₗ[ℂ] DoubleSpace n // T.IsSymmetric}) =
        ⟨double (A + B), c⟩ := Subtype.ext (double_add A B).symm
  have he := congrArg (fun T : {T : DoubleSpace n →ₗ[ℂ] DoubleSpace n // T.IsSymmetric} =>
    T.property.eigenvalues (double_finrank n)) hc
  change (a.add b).eigenvalues (double_finrank n) = c.eigenvalues (double_finrank n) at he
  have H := interval_eigenvalue_inequality (double_finrank n) (double A) (double B) a b p q j'
    hpq hp hord ((Fin.strictMono_castAdd n).comp hj) hwidth
  rw [he] at H
  have goal_term (s : Fin m) :
      c.eigenvalues (double_finrank n) (q s) - a.eigenvalues (double_finrank n) (p s) =
        if up s then sv (A + B) ((k s).val + 1) - sv A ((i s).val + 1)
          else sv A ((k s).val + 1) - sv (A + B) ((i s).val + 1) := by
    by_cases hs : up s
    · simp only [p, q, if_pos hs, L, (double_spectrum hA).1,
        (double_spectrum (hA.add hB)).1]
    · simp only [p, q, if_neg hs, L, R, (double_spectrum hA).2,
        (double_spectrum (hA.add hB)).2]
      ring
  simp only [j', Function.comp_apply, L, (double_spectrum hB).1] at H
  simp_rw [← goal_term]
  rw [Finset.sum_sub_distrib]
  linarith

private lemma offset_monotone {n m : ℕ} (j : Fin m → Fin n) (hj : StrictMono j) :
    Monotone (fun s => (j s).val - s.val) := by
  cases m with
  | zero => intro s; exact s.elim0
  | succ m =>
    rw [Fin.monotone_iff_le_succ]
    intro s
    have hlt : j s.castSucc < j s.succ := hj (by
      change s.val < s.val + 1
      omega)
    change (j s.castSucc).val - s.val ≤ (j s.succ).val - (s.val + 1)
    omega

private lemma sv_inequality {n m : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i k j : Fin m → Fin n) (hi : StrictMono i) (hk : StrictMono k) (hj : StrictMono j)
    (hik : ∀ s, i s ≤ k s) (hd : ∀ s, (k s).val - (i s).val = (j s).val - s.val) :
    (∑ s, max (sv (A + B) ((k s).val + 1)) (sv A ((k s).val + 1))) ≤
      (∑ s, min (sv (A + B) ((i s).val + 1)) (sv A ((i s).val + 1))) +
      ∑ s, sv B ((j s).val + 1) := by
  classical
  let a (s : Fin n) := sv A (s.val + 1)
  let c (s : Fin n) := sv (A + B) (s.val + 1)
  let r (s : Fin m) := (j s).val - s.val
  let gap (s : Fin m) := max (c (k s)) (a (k s)) - min (c (i s)) (a (i s))
  let S := Finset.univ.filter fun s => 0 < gap s
  let e := S.orderEmbOfFin rfl
  let g (t : Fin S.card) : Fin m := t.castLE (by simpa using S.card_le_univ)
  have hge (t : Fin S.card) : g t ≤ e t := index_le_of_strictMono e e.strictMono t
  let j₀ (t : Fin S.card) : Fin n :=
    ⟨t.val + r (e t), by
      have h := hge t
      have hh := index_le_of_strictMono j hj (e t)
      have := (j (e t)).isLt
      change t.val ≤ (e t).val at h
      dsimp [r]
      omega⟩
  have hr : Monotone r := offset_monotone j hj
  have hj₀ : StrictMono j₀ := by
    intro s t h
    have h' := hr (e.strictMono.monotone h.le)
    change s.val + r (e s) < t.val + r (e t)
    omega
  have hwidth (t : Fin S.card) :
      (k (e t)).val - (i (e t)).val = (j₀ t).val - t.val := by
    rw [hd]
    change r (e t) = t.val + r (e t) - t.val
    omega
  have hgap (t : Fin S.card) : 0 < gap (e t) := by
    have h := S.orderEmbOfFin_mem rfl t
    exact (Finset.mem_filter.mp h).2
  let up (t : Fin S.card) : Prop := a (i (e t)) ≤ c (i (e t))
  have hsigned := signed_singular_inequality A B hA hB (i ∘ e) (k ∘ e) j₀
    (hi.comp e.strictMono) (hk.comp e.strictMono) hj₀ (fun t => hik (e t)) hwidth up
  have heq (t : Fin S.card) : gap (e t) =
      if up t then c (k (e t)) - a (i (e t)) else a (k (e t)) - c (i (e t)) := by
    have ha := sv_fin_antitone hA (hik (e t))
    have hc := sv_fin_antitone (hA.add hB) (hik (e t))
    change a (k (e t)) ≤ a (i (e t)) at ha
    change c (k (e t)) ≤ c (i (e t)) at hc
    have hg := hgap t
    change 0 < max (c (k (e t))) (a (k (e t))) - min (c (i (e t))) (a (i (e t))) at hg
    by_cases h : up t
    · have h' : a (i (e t)) ≤ c (i (e t)) := h
      have hmax : a (k (e t)) ≤ c (k (e t)) := by
        by_contra! hlt
        rw [min_eq_right h', max_eq_right hlt.le] at hg
        linarith
      simp only [gap, if_pos h, min_eq_right h', max_eq_left hmax]
    · have h' : c (i (e t)) ≤ a (i (e t)) := le_of_lt (lt_of_not_ge h)
      have hmax : c (k (e t)) ≤ a (k (e t)) := by
        by_contra! hlt
        rw [min_eq_left h', max_eq_left hlt.le] at hg
        linarith
      simp only [gap, if_neg h, min_eq_left h', max_eq_right hmax]
  have hsel : ∑ t, gap (e t) ≤ ∑ t, sv B ((j₀ t).val + 1) := by
    simp_rw [heq]
    exact hsigned
  have hj₀_ge (t : Fin S.card) : j (g t) ≤ j₀ t := by
    have h := hr (hge t)
    have h₀ := index_le_of_strictMono j hj (g t)
    change (j (g t)).val ≤ t.val + r (e t)
    change (g t).val ≤ (j (g t)).val at h₀
    have he : (g t).val = t.val := rfl
    change (j (g t)).val - (g t).val ≤ r (e t) at h
    omega
  have hjbound : (∑ t, sv B ((j₀ t).val + 1)) ≤ ∑ s, sv B ((j s).val + 1) := by
    calc
      _ ≤ ∑ t, sv B ((j (g t)).val + 1) :=
        Finset.sum_le_sum fun t _ => sv_fin_antitone hB (hj₀_ge t)
      _ = ∑ s ∈ Finset.univ.map ((⟨g, (Fin.strictMono_castLE _).injective⟩ : Fin S.card ↪ Fin m)),
          sv B ((j s).val + 1) := by rw [Finset.sum_map]; rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun s _ _ => sv_fin_nonneg hB (j s)
  have htotal : ∑ s, gap s ≤ ∑ s, sv B ((j s).val + 1) := by
    calc
      _ ≤ ∑ s, if 0 < gap s then gap s else 0 := by
        apply Finset.sum_le_sum
        intro s _
        split_ifs with h
        · exact le_rfl
        · exact le_of_not_gt h
      _ = ∑ s ∈ S, gap s := (Finset.sum_filter _ _).symm
      _ = ∑ t, gap (e t) := by
        have he : Finset.univ.map e.toEmbedding = S := S.map_orderEmbOfFin_univ rfl
        calc
          _ = ∑ s ∈ Finset.univ.map e.toEmbedding, gap s :=
            congrArg (fun T => ∑ s ∈ T, gap s) he.symm
          _ = _ := Finset.sum_map Finset.univ e.toEmbedding gap
      _ ≤ _ := hsel.trans hjbound
  dsimp only [gap, a, c] at htotal
  rw [Finset.sum_sub_distrib] at htotal
  linarith

end

end Mo50576

theorem OMA.solution : type_of% @OMA.S_mo_50576.main := by
  intro n A B hA hB m I J hI hJ hIr hJr hK
  let i (s : Fin m) : Fin n := ⟨I s - 1, by have := hIr s; omega⟩
  let j (s : Fin m) : Fin n := ⟨J s - 1, by have := hJr s; omega⟩
  have hi : StrictMono i := by
    intro s t hst
    have := hI hst
    have := hIr s
    change I s - 1 < I t - 1
    omega
  have hj : StrictMono j := by
    intro s t hst
    have := hJ hst
    have := hJr s
    change J s - 1 < J t - 1
    omega
  let r (s : Fin m) := (j s).val - s.val
  let k (s : Fin m) : Fin n := ⟨(i s).val + r s, by
    have h := Mo50576.index_le_of_strictMono j hj s
    have := hK s
    have := hIr s
    have := hJr s
    simp only [i, j, r] at h ⊢
    omega⟩
  have hr : Monotone r := Mo50576.offset_monotone j hj
  have hk : StrictMono k := by
    intro s t h
    have hi' : (i s).val < (i t).val := hi h
    have hr' := hr h.le
    change (i s).val + r s < (i t).val + r t
    omega
  have hik (s : Fin m) : i s ≤ k s := Nat.le_add_right _ _
  have hd (s : Fin m) : (k s).val - (i s).val = (j s).val - s.val := by
    simp [k, r]
  have hIeq (s : Fin m) : (i s).val + 1 = I s := by
    have := hIr s
    dsimp [i]
    omega
  have hJeq (s : Fin m) : (j s).val + 1 = J s := by
    have := hJr s
    dsimp [j]
    omega
  have hKeq (s : Fin m) : (k s).val + 1 = I s + J s - (s.val + 1) := by
    have h := Mo50576.index_le_of_strictMono j hj s
    have := hIr s
    have := hJr s
    simp only [k, i, j, r] at h ⊢
    omega
  simpa only [hIeq, hJeq, hKeq] using Mo50576.sv_inequality A B hA hB i k j hi hk hj hik hd
