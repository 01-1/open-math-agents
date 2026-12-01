import OMAStatements.S_mo_402314

open scoped InnerProductSpace ENNReal
open Finset

open OMA.S_mo_402314

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I : Type} {T : E →L[ℝ] E}

private theorem spectral_energy (b : PositiveEigenbasis T I) (v : E) :
    HasSum (fun i ↦ b.eigenvalue i * ‖⟪b.basis i, v⟫_ℝ‖ ^ 2) ⟪T v, v⟫_ℝ := by
  have h := (b.basis.hasSum_repr v).mapL ((innerSL ℝ v).comp T)
  rw [← real_inner_comm (T v) v]
  change HasSum _ ⟪v, T v⟫_ℝ at h
  refine h.congr_fun (fun i ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, map_smul, b.diagonal, innerSL_apply_apply,
    b.basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  rw [real_inner_comm v (b.basis i)]
  ring

private theorem parseval_sq (b : HilbertBasis I ℝ E) (v : E) :
    HasSum (fun i ↦ ‖⟪b i, v⟫_ℝ‖ ^ 2) (‖v‖^2) := by
  rw [← real_inner_self_eq_norm_sq]
  refine (b.hasSum_inner_mul_inner v v).congr_fun fun i ↦ ?_
  rw [real_inner_comm (b i) v, Real.norm_eq_abs, sq_abs, pow_two]

private theorem compression_le (b : PositiveEigenbasis T I) (s : Finset I)
    (htop : IsTop b.eigenvalue s) {F : Type*} [Fintype F] (v : F → E)
    (hv : Orthonormal ℝ v) (hcard : Fintype.card F = s.card) :
    compressionTrace T v ≤ ∑ i ∈ s, b.eigenvalue i := by
  classical
  rcases htop with ⟨t, ht, hlow, hhigh⟩
  let c : I → ℝ := fun i ↦ ∑ j, ‖⟪b.basis i, v j⟫_ℝ‖ ^ 2
  have cpos (i : I) : 0 ≤ c i := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have cone (i : I) : c i ≤ 1 := by
    have H := hv.sum_inner_products_le (b.basis i) (s := Finset.univ)
    simpa [c, real_inner_comm (b.basis i), b.basis.orthonormal.norm_eq_one] using H
  have cs : Summable c := summable_sum (fun j _ ↦ (parseval_sq b.basis (v j)).summable)
  have hc : ∑' i, c i = s.card := by
    rw [show (∑' i, c i) = ∑ j, ∑' i, ‖⟪b.basis i, v j⟫_ℝ‖^2 from
      Summable.tsum_finsetSum (fun j _ ↦ (parseval_sq b.basis (v j)).summable)]
    simp only [(parseval_sq b.basis (v _)).tsum_eq, hv.norm_eq_one, one_pow, sum_const,
      card_univ, hcard, nsmul_eq_mul, mul_one]
  have es : Summable (fun i ↦ b.eigenvalue i * c i) := by
    simp only [c, mul_sum]
    exact summable_sum (fun j _ ↦ (spectral_energy b (v j)).summable)
  have he : compressionTrace T v = ∑' i, b.eigenvalue i * c i := by
    simp only [compressionTrace, c, mul_sum, Summable.tsum_finsetSum
      (fun j _ ↦ (spectral_energy b (v j)).summable), (spectral_energy b (v _)).tsum_eq]
  let r : I → ℝ := fun i ↦ if i ∈ s then b.eigenvalue i - t else 0
  have hrs : r.support.Finite := by
    apply s.finite_toSet.subset
    intro i hi
    by_contra hn
    change i ∉ s at hn
    exact hi (if_neg hn)
  have hrSum : Summable r := summable_of_hasFiniteSupport hrs
  have hrt : ∑' i, r i = ∑ i ∈ s, b.eigenvalue i - (s.card : ℝ) * t := by
    rw [tsum_eq_sum (s := s) (fun i hi ↦ if_neg hi)]
    simp [sum_sub_distrib, nsmul_eq_mul]
  have hpt (i : I) : b.eigenvalue i * c i ≤ r i + t * c i := by
    by_cases h : i ∈ s
    · simp only [r, if_pos h]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hlow i h)) (sub_nonneg.mpr (cone i))]
    · simp only [r, if_neg h, zero_add]
      exact mul_le_mul_of_nonneg_right (hhigh i h) (cpos i)
  calc
    compressionTrace T v = ∑' i, b.eigenvalue i * c i := he
    _ ≤ ∑' i, (r i + t * c i) := es.tsum_le_tsum hpt (hrSum.add (cs.mul_left t))
    _ = ∑ i ∈ s, b.eigenvalue i := by
      rw [hrSum.tsum_add (cs.mul_left t), hrt, tsum_mul_left, hc]
      ring

private theorem top_greatest (b : PositiveEigenbasis T I) (s : Finset I)
    (h : IsTop b.eigenvalue s) :
    IsGreatest {x : ℝ | ∃ v : Fin s.card → E, Orthonormal ℝ v ∧
      x = compressionTrace T v} (∑ i ∈ s, b.eigenvalue i) := by
  classical
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  have he : Function.Injective (fun j ↦ (e j : I)) := Subtype.val_injective.comp e.injective
  refine ⟨⟨fun j ↦ b.basis (e j), b.basis.orthonormal.comp _ he, ?_⟩, ?_⟩
  · simp only [compressionTrace, b.diagonal, real_inner_smul_left,
      real_inner_self_eq_norm_sq, b.basis.orthonormal.norm_eq_one, one_pow, mul_one]
    rw [← sum_attach]
    exact (Fintype.sum_equiv e _ _ (by intro i; rfl)).symm
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact compression_le b s h v hv (Fintype.card_fin _)

private theorem full_trace_diagonal (b : PositiveEigenbasis T I) {J : Type}
    (e : HilbertBasis J ℝ E) :
    (∑' j, ENNReal.ofReal ⟪T (e j), e j⟫_ℝ) = fullTrace b := by
  have energy (j : J) : ENNReal.ofReal ⟪T (e j), e j⟫_ℝ =
      ∑' i, ENNReal.ofReal (b.eigenvalue i) * ENNReal.ofReal (‖⟪b.basis i, e j⟫_ℝ‖^2) := by
    rw [← (spectral_energy b (e j)).tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ mul_nonneg (b.nonnegative i) (sq_nonneg _)) (spectral_energy b (e j)).summable]
    exact tsum_congr (fun i ↦ ENNReal.ofReal_mul (b.nonnegative i))
  simp_rw [energy]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro i
  have h := parseval_sq e (b.basis i)
  rw [ENNReal.tsum_mul_left]
  simp_rw [← real_inner_comm (b.basis i)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h.summable]
  rw [h.tsum_eq, b.basis.orthonormal.norm_eq_one]
  simp

private theorem compact_eigenbasis {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : H →L[ℝ] H)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) :
    ∃ I : Type _, Nonempty (PositiveEigenbasis T I) := by
  classical
  let V := fun a : ℝ => Module.End.eigenspace T.toLinearMap a
  letI (a : ℝ) : CompleteSpace (V a) := (T.isClosed_eigenspace a).completeSpace_coe
  choose S b hb using fun a : ℝ => exists_hilbertBasis ℝ (V a)
  let v : (Σ a : ℝ, S a) → H := fun i => (b i.1 i.2 : V i.1)
  have ho : Orthonormal ℝ v :=
    (hs : T.toLinearMap.IsSymmetric).orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (fun a => (b a).orthonormal)
  let W := (Submodule.span ℝ (Set.range v)).topologicalClosure
  have hVle (a : ℝ) : V a ≤ W := by
    intro x hx
    have hexp := ((b a).hasSum_repr ⟨x, hx⟩).mapL (V a).subtypeL
    apply mem_closure_of_tendsto hexp
    filter_upwards with s
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨⟨a, i⟩, rfl⟩
  have htotal : ⊤ ≤ W := by
    have hsum : (⨆ a, V a).topologicalClosure = ⊤ :=
      Submodule.topologicalClosure_eq_top_iff.mpr (T.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs)
    rw [← hsum]
    exact Submodule.topologicalClosure_minimal _ (iSup_le hVle)
      (Submodule.isClosed_topologicalClosure _)
  let B := HilbertBasis.mk ho htotal
  have hB : ⇑B = v := HilbertBasis.coe_mk _ _
  have heg (i : Σ a : ℝ, S a) : T (B i) = i.1 • B i := by
    simp only [hB, v]
    exact Module.End.mem_eigenspace_iff.mp (b i.1 i.2).property
  refine ⟨_, ⟨⟨B, Sigma.fst, ?_, heg⟩⟩⟩
  intro i
  have h := hp (B i)
  simpa only [heg i, real_inner_smul_left, real_inner_self_eq_norm_sq,
    B.orthonormal.norm_eq_one, one_pow, mul_one] using h

theorem OMA.solution : type_of% @OMA.S_mo_402314.main := by
  classical
  intro E _ _
  refine ⟨fun T I b s h ↦ top_greatest b s h, ?_, fun T hc hs hp ↦ compact_eigenbasis T hc hs hp⟩
  intro A B I J K a b c
  have addTrace {n : ℕ} (v : Fin n → E) :
      compressionTrace (A+B) v = compressionTrace A v + compressionTrace B v := by
    simp [compressionTrace, inner_add_left, Finset.sum_add_distrib]
  refine ⟨?_, ?_⟩
  · intro s t u hs ht ha hb hc
    obtain ⟨v, hv, hV⟩ := (top_greatest c u hc).1
    rw [hV, addTrace]
    apply add_le_add
    · exact compression_le a s ha v hv ((Fintype.card_fin _).trans hs.symm)
    · exact compression_le b t hb v hv ((Fintype.card_fin _).trans ht.symm)
  · have hnA (x : E) : 0 ≤ ⟪A x, x⟫_ℝ := by
      rw [← (spectral_energy a x).tsum_eq]
      exact tsum_nonneg (fun i ↦ mul_nonneg (a.nonnegative i) (sq_nonneg _))
    have hnB (x : E) : 0 ≤ ⟪B x, x⟫_ℝ := by
      rw [← (spectral_energy b x).tsum_eq]
      exact tsum_nonneg (fun i ↦ mul_nonneg (b.nonnegative i) (sq_nonneg _))
    rw [← full_trace_diagonal c c.basis, ← full_trace_diagonal a c.basis,
      ← full_trace_diagonal b c.basis, ← ENNReal.tsum_add]
    apply tsum_congr
    intro i
    simp only [add_apply, inner_add_left,
      ENNReal.ofReal_add (hnA _) (hnB _)]
