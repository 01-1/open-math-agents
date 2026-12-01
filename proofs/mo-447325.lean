import OMAStatements.S_mo_447325

namespace MO447325

open OMA.S_mo_447325

theorem determines_implies_regular {V : Type} [AddCommGroup V] [Module ℝ V] (C : Cone V)
    (hC : Determines C) : Regular C := by
  refine ⟨fun x y hxy => hC x fun f hf => ?_, fun x hx => ?_⟩
  · by_contra! hfx
    have hpos : 0 < -f x := neg_pos.mpr hfx
    obtain ⟨n, hn⟩ := exists_nat_gt (f y / (-f x))
    have h1 : f y < (n : ℝ) * (-f x) := (div_lt_iff₀ hpos).mp hn
    have h2 : 0 ≤ f (y + (n : ℝ) • x) := hf _ (hxy n)
    rw [map_add, map_smul, smul_eq_mul] at h2
    linarith
  · have hx1 : x ∈ C.carrier := hC x fun f hf => le_of_eq (hx f hf).symm
    have hx2 : -x ∈ C.carrier := hC (-x) fun f hf => by
      rw [map_neg, hx f hf, neg_zero]
    exact C.pointed hx1 hx2

private noncomputable def v (S : Finset ℝ) : ℝ →₀ ℝ :=
  ∑ r ∈ S, Finsupp.single r ((1 : ℝ) / (S.card : ℝ) ^ 2)

private lemma v_apply (S : Finset ℝ) (r : ℝ) :
    v S r = if r ∈ S then (1 : ℝ) / (S.card : ℝ) ^ 2 else 0 := by
  simp [v, Finsupp.finsetSum_apply, Finsupp.single_apply]

private lemma v_nonneg (S : Finset ℝ) (r : ℝ) : 0 ≤ v S r := by
  rw [v_apply]
  split_ifs <;> positivity

private def coneCarrier : Set ExampleSpace :=
  {x | ∃ (F : Finset (Finset ℝ)) (c : Finset ℝ → ℝ),
    (∀ S ∈ F, S.Nonempty ∧ 0 ≤ c S) ∧
    x = ∑ S ∈ F, c S • ((1 : ℝ), v S)}

private lemma cone_fst_nonneg {x : ExampleSpace} (hx : x ∈ coneCarrier) : 0 ≤ x.1 := by
  rcases hx with ⟨F, c, hc, rfl⟩
  simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, mul_one]
  exact Finset.sum_nonneg fun S hS => (hc S hS).2

private lemma cone_snd_nonneg {x : ExampleSpace} (hx : x ∈ coneCarrier) (r : ℝ) : 0 ≤ x.2 r := by
  rcases hx with ⟨F, c, hc, rfl⟩
  simp only [Prod.snd_sum, Prod.smul_snd, Finsupp.finsetSum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun S hS => mul_nonneg (hc S hS).2 (v_nonneg S r)

noncomputable def counterCone : Cone ExampleSpace where
  carrier := coneCarrier
  zero_mem := ⟨∅, 0, by simp, by simp⟩
  add_mem := by
    rintro x y ⟨F₁, c₁, h₁, rfl⟩ ⟨F₂, c₂, h₂, rfl⟩
    classical
    refine ⟨F₁ ∪ F₂, fun S => (if S ∈ F₁ then c₁ S else 0) + (if S ∈ F₂ then c₂ S else 0),
      fun S hS => ?_, ?_⟩
    · rcases Finset.mem_union.mp hS with hS1 | hS2
      · refine ⟨(h₁ S hS1).1, add_nonneg ?_ ?_⟩
        · simp [hS1, (h₁ S hS1).2]
        · split_ifs with hS2
          · exact (h₂ S hS2).2
          · exact le_rfl
      · refine ⟨(h₂ S hS2).1, add_nonneg ?_ ?_⟩
        · split_ifs with hS1
          · exact (h₁ S hS1).2
          · exact le_rfl
        · simp [hS2, (h₂ S hS2).2]
    · have hs1 : ∑ S ∈ F₁ ∪ F₂, (if S ∈ F₁ then c₁ S else 0) • ((1 : ℝ), v S) =
          ∑ S ∈ F₁, c₁ S • ((1 : ℝ), v S) := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · refine Finset.sum_congr rfl fun S hS => by simp [hS]
        · intro S _ hS
          simp [hS]
      have hs2 : ∑ S ∈ F₁ ∪ F₂, (if S ∈ F₂ then c₂ S else 0) • ((1 : ℝ), v S) =
          ∑ S ∈ F₂, c₂ S • ((1 : ℝ), v S) := by
        rw [← Finset.sum_subset Finset.subset_union_right]
        · refine Finset.sum_congr rfl fun S hS => by simp [hS]
        · intro S _ hS
          simp [hS]
      rw [← hs1, ← hs2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S _ => (add_smul _ _ _).symm
  smul_mem := by
    rintro a x ha ⟨F, c, hc, rfl⟩
    refine ⟨F, fun S => a * c S, fun S hS => ⟨(hc S hS).1, mul_nonneg ha (hc S hS).2⟩, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [smul_smul]
  pointed := by
    intro x hx hnx
    have h1 : x.1 = 0 := le_antisymm (neg_nonneg.mp (cone_fst_nonneg hnx)) (cone_fst_nonneg hx)
    have h2 : x.2 = 0 := Finsupp.ext fun r =>
      le_antisymm (neg_nonneg.mp (cone_snd_nonneg hnx r)) (cone_snd_nonneg hx r)
    exact Prod.ext h1 h2

lemma counterCone_regular : Regular counterCone := by
  constructor
  · intro x y hxy
    classical
    let T : Finset ℝ := y.2.support ∪ x.2.support
    let F_T : Finset (Finset ℝ) := T.powerset.filter Finset.Nonempty
    have hrepr : ∀ k : ℕ, ∃ d : F_T → ℝ, (∀ S, 0 ≤ d S) ∧
        ((k : ℝ) + 1)⁻¹ • y + x = ∑ S : F_T, d S • ((1 : ℝ), v S.1) := by
      intro k
      obtain ⟨F, c, hc, heq⟩ := hxy (k + 1)
      have hsub : ∀ S ∈ F, 0 < c S → S ∈ F_T := by
        intro S hSF hcS
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨fun r hrS => ?_, (hc S hSF).1⟩
        have hvpos : 0 < v S r := by
          rw [v_apply, if_pos hrS]
          have hcard : 0 < S.card := (hc S hSF).1.card_pos
          positivity
        have hsum_pos : 0 < (y + ((k + 1 : ℕ) : ℝ) • x).2 r := by
          rw [heq]
          simp only [Prod.snd_sum, Prod.smul_snd, Finsupp.finsetSum_apply, Finsupp.coe_smul,
            Pi.smul_apply, smul_eq_mul]
          exact lt_of_lt_of_le (mul_pos hcS hvpos)
            (Finset.single_le_sum (fun S' hS' => mul_nonneg (hc S' hS').2 (v_nonneg S' r)) hSF)
        rw [Prod.snd_add, Prod.smul_snd, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum_pos
        rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
        by_contra hzero
        push Not at hzero
        rw [hzero.1, hzero.2, mul_zero, add_zero] at hsum_pos
        exact lt_irrefl 0 hsum_pos
      have heq_FT : y + ((k + 1 : ℕ) : ℝ) • x =
          ∑ S : F_T, (if S.1 ∈ F then c S.1 else 0) • ((1 : ℝ), v S.1) := by
        rw [heq, Finset.univ_eq_attach, Finset.sum_attach F_T
          (fun S => (if S ∈ F then c S else 0) • ((1 : ℝ), v S))]
        have hU1 : ∑ S ∈ F, c S • ((1 : ℝ), v S) =
            ∑ S ∈ F ∪ F_T, (if S ∈ F then c S else 0) • ((1 : ℝ), v S) := by
          rw [← Finset.sum_subset Finset.subset_union_left]
          · refine Finset.sum_congr rfl fun S hS => by simp [hS]
          · intro S _ hS
            simp [hS]
        have hU2 : ∑ S ∈ F_T, (if S ∈ F then c S else 0) • ((1 : ℝ), v S) =
            ∑ S ∈ F ∪ F_T, (if S ∈ F then c S else 0) • ((1 : ℝ), v S) := by
          rw [← Finset.sum_subset Finset.subset_union_right]
          intro S hSF_U hSF_T
          have hSF : S ∈ F := by
            rcases Finset.mem_union.mp hSF_U with h | h
            · exact h
            · exact False.elim (hSF_T h)
          have hc0 : c S = 0 := by
            by_contra hcne
            exact hSF_T (hsub S hSF (lt_of_le_of_ne (hc S hSF).2 (Ne.symm hcne)))
          simp [hc0]
        rw [hU1, hU2]
      refine ⟨fun S => ((k : ℝ) + 1)⁻¹ * (if S.1 ∈ F then c S.1 else 0), fun S => ?_, ?_⟩
      · refine mul_nonneg (by positivity) ?_
        split_ifs with hSF
        · exact (hc S.1 hSF).2
        · exact le_rfl
      · have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hsmul := congrArg (fun z : ExampleSpace => ((k : ℝ) + 1)⁻¹ • z) heq_FT
        simp only [smul_add, Nat.cast_add, Nat.cast_one, smul_smul, inv_mul_cancel₀ hpos.ne',
          one_smul, Finset.smul_sum] at hsmul
        exact hsmul
    choose d hd_nonneg hd_eq using hrepr
    let M : ℝ := |y.1| + |x.1|
    have hd_mem : ∀ k : ℕ, d k ∈ Set.pi Set.univ (fun _ : F_T => Set.Icc (0 : ℝ) M) := by
      intro k S _
      refine ⟨hd_nonneg k S, ?_⟩
      have hsum_fst : ((k : ℝ) + 1)⁻¹ * y.1 + x.1 = ∑ S' : F_T, d k S' := by
        have := congrArg Prod.fst (hd_eq k)
        simpa [Prod.fst_sum] using this
      have hle_sum : d k S ≤ ∑ S' : F_T, d k S' :=
        Finset.single_le_sum (fun S' _ => hd_nonneg k S') (Finset.mem_univ S)
      have hbound : ((k : ℝ) + 1)⁻¹ * y.1 + x.1 ≤ |y.1| + |x.1| := by
        have h1 : ((k : ℝ) + 1)⁻¹ * y.1 ≤ |y.1| := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hk_inv : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
          calc ((k : ℝ) + 1)⁻¹ * y.1
              ≤ ((k : ℝ) + 1)⁻¹ * |y.1| := mul_le_mul_of_nonneg_left (le_abs_self y.1) (by positivity)
            _ ≤ 1 * |y.1| := mul_le_mul_of_nonneg_right hk_inv (abs_nonneg y.1)
            _ = |y.1| := one_mul _
        linarith [le_abs_self x.1]
      linarith
    have hcomp : IsCompact (Set.pi Set.univ (fun _ : F_T => Set.Icc (0 : ℝ) M)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨d_lim, hd_lim_mem, φ, hφ_mono, hφ_tendsto⟩ := hcomp.tendsto_subseq hd_mem
    have hinv_tendsto : Filter.Tendsto (fun k : ℕ => ((φ k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun k : ℕ => (φ k : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 1
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
      exact tendsto_inv_atTop_zero.comp hnat
    have hx_fst : x.1 = ∑ S : F_T, d_lim S := by
      have ht1 : Filter.Tendsto (fun k : ℕ => ((φ k : ℝ) + 1)⁻¹ * y.1 + x.1) Filter.atTop (nhds x.1) := by
        simpa using (hinv_tendsto.mul_const y.1).add_const x.1
      have ht2 : Filter.Tendsto (fun k : ℕ => ∑ S : F_T, d (φ k) S) Filter.atTop
          (nhds (∑ S : F_T, d_lim S)) :=
        tendsto_finsetSum Finset.univ fun S _ => (tendsto_pi_nhds.mp hφ_tendsto S)
      have heq_seq : (fun k : ℕ => ((φ k : ℝ) + 1)⁻¹ * y.1 + x.1) =
          (fun k : ℕ => ∑ S : F_T, d (φ k) S) := by
        ext k
        have := congrArg Prod.fst (hd_eq (φ k))
        simpa [Prod.fst_sum] using this
      rw [heq_seq] at ht1
      exact tendsto_nhds_unique ht1 ht2
    have hx_snd : ∀ r : ℝ, x.2 r = ∑ S : F_T, d_lim S * v S.1 r := by
      intro r
      have ht1 : Filter.Tendsto (fun k : ℕ => ((φ k : ℝ) + 1)⁻¹ * y.2 r + x.2 r) Filter.atTop
          (nhds (x.2 r)) := by
        simpa using (hinv_tendsto.mul_const (y.2 r)).add_const (x.2 r)
      have ht2 : Filter.Tendsto (fun k : ℕ => ∑ S : F_T, d (φ k) S * v S.1 r) Filter.atTop
          (nhds (∑ S : F_T, d_lim S * v S.1 r)) :=
        tendsto_finsetSum Finset.univ fun S _ =>
          ((tendsto_pi_nhds.mp hφ_tendsto S).mul_const (v S.1 r))
      have heq_seq : (fun k : ℕ => ((φ k : ℝ) + 1)⁻¹ * y.2 r + x.2 r) =
          (fun k : ℕ => ∑ S : F_T, d (φ k) S * v S.1 r) := by
        ext k
        have := congrArg (fun z : ExampleSpace => z.2 r) (hd_eq (φ k))
        simpa [Prod.snd_sum, Finsupp.finsetSum_apply] using this
      rw [heq_seq] at ht1
      exact tendsto_nhds_unique ht1 ht2
    refine ⟨F_T, fun S => if hS : S ∈ F_T then d_lim ⟨S, hS⟩ else 0, fun S hS => ?_, ?_⟩
    · refine ⟨(Finset.mem_filter.mp hS).2, ?_⟩
      dsimp only
      rw [dif_pos hS]
      exact (hd_lim_mem ⟨S, hS⟩ (Set.mem_univ _)).1
    · rw [← Finset.sum_attach F_T (fun S => (if hS : S ∈ F_T then d_lim ⟨S, hS⟩ else 0) • ((1 : ℝ), v S)),
        ← Finset.univ_eq_attach]
      apply Prod.ext
      · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, mul_one]
        rw [hx_fst]
        refine Finset.sum_congr rfl fun S _ => ?_
        simp [S.2]
      · ext r
        simp only [Prod.snd_sum, Prod.smul_snd, Finsupp.finsetSum_apply, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        rw [hx_snd r]
        refine Finset.sum_congr rfl fun S _ => ?_
        simp [S.2]
  · intro x hx
    let fstEval : ExampleSpace →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (ℝ →₀ ℝ)
    let coordEval : ℝ → (ExampleSpace →ₗ[ℝ] ℝ) := fun r =>
      { toFun := fun z => z.2 r
        map_add' := fun z₁ z₂ => by simp
        map_smul' := fun a z => by simp }
    have hfst : x.1 = 0 := hx fstEval fun z hz => cone_fst_nonneg hz
    have hsnd : x.2 = 0 := Finsupp.ext fun r => hx (coordEval r) fun z hz => cone_snd_nonneg hz r
    exact Prod.ext hfst hsnd

lemma counterCone_not_determines : ¬ Determines counterCone := by
  intro hdet
  have hmem : ((1 : ℝ), (0 : ℝ →₀ ℝ)) ∈ counterCone.carrier := by
    apply hdet ((1 : ℝ), (0 : ℝ →₀ ℝ))
    intro f hf
    by_contra! hfneg
    let a : ℝ := -f ((1 : ℝ), (0 : ℝ →₀ ℝ))
    have ha : 0 < a := neg_pos.mpr hfneg
    let g : ℝ → ℝ := fun r => f (0, Finsupp.single r 1)
    let A : ℕ → Set ℝ := fun m => {r | g r ≤ (m : ℝ)}
    have hUnion : (⋃ m : ℕ, A m) = Set.univ := by
      ext r
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, A]
      exact exists_nat_ge (g r)
    have hex : ∃ m : ℕ, ¬ (A m).Countable := by
      by_contra hcount
      push Not at hcount
      have hU : (⋃ m : ℕ, A m).Countable := Set.countable_iUnion hcount
      rw [hUnion] at hU
      exact not_countable (Set.countable_univ_iff.mp hU)
    obtain ⟨m, hm_uncount⟩ := hex
    have hm_inf : (A m).Infinite := fun hfin => hm_uncount hfin.countable
    obtain ⟨n, hn⟩ := exists_nat_gt (max ((m : ℝ) / a) 1)
    have hn_gt1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
    have hn_pos : 0 < n := by
      have : (0 : ℝ) < n := by linarith
      exact_mod_cast this
    have hn_gt_div : (m : ℝ) / a < n := lt_of_le_of_lt (le_max_left _ _) hn
    obtain ⟨S, hSA, hScard⟩ := hm_inf.exists_subset_card_eq n
    have hS_ne : S.Nonempty := Finset.card_pos.mp (hScard ▸ hn_pos)
    have hS_mem : ((1 : ℝ), v S) ∈ counterCone.carrier :=
      ⟨{S}, fun _ => 1, fun S' hS' => by rw [Finset.mem_singleton.mp hS']; exact ⟨hS_ne, zero_le_one⟩,
        by simp⟩
    have hfS : 0 ≤ f ((1 : ℝ), v S) := hf _ hS_mem
    have hdecomp : ((1 : ℝ), v S) = ((1 : ℝ), (0 : ℝ →₀ ℝ)) +
        ∑ r ∈ S, ((1 : ℝ) / (n : ℝ) ^ 2) • ((0 : ℝ), Finsupp.single r 1) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · simp [v, hScard, Prod.snd_sum]
    rw [hdecomp, map_add, map_sum] at hfS
    have hsum_le : ∑ r ∈ S, f (((1 : ℝ) / (n : ℝ) ^ 2) • ((0 : ℝ), Finsupp.single r 1)) ≤
        (m : ℝ) / (n : ℝ) := by
      have hterm : ∀ r ∈ S, f (((1 : ℝ) / (n : ℝ) ^ 2) • ((0 : ℝ), Finsupp.single r 1)) ≤
          ((1 : ℝ) / (n : ℝ) ^ 2) * (m : ℝ) := by
        intro r hr
        rw [map_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hSA hr) (by positivity)
      calc ∑ r ∈ S, f (((1 : ℝ) / (n : ℝ) ^ 2) • ((0 : ℝ), Finsupp.single r 1))
          ≤ ∑ _r ∈ S, ((1 : ℝ) / (n : ℝ) ^ 2) * (m : ℝ) := Finset.sum_le_sum hterm
        _ = (S.card : ℝ) * (((1 : ℝ) / (n : ℝ) ^ 2) * (m : ℝ)) := by simp
        _ = (m : ℝ) / (n : ℝ) := by
          rw [hScard]
          have hn_ne : (n : ℝ) ≠ 0 := by positivity
          field_simp [hn_ne]
    have hlt0 : f ((1 : ℝ), (0 : ℝ →₀ ℝ)) + (m : ℝ) / (n : ℝ) < 0 := by
      have h1 : (m : ℝ) < a * (n : ℝ) := by linarith [(div_lt_iff₀ ha).mp hn_gt_div]
      have h2 : (m : ℝ) / (n : ℝ) < a := (div_lt_iff₀ (by positivity : (0 : ℝ) < n)).mpr (by linarith)
      linarith
    linarith
  rcases hmem with ⟨F, c, hc, heq⟩
  have hfst : (1 : ℝ) = ∑ S ∈ F, c S := by
    have := congrArg Prod.fst heq
    simpa [Prod.fst_sum] using this
  have hex_pos : ∃ S ∈ F, 0 < c S := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ S ∈ F, c S = 0 := Finset.sum_eq_zero fun S hS =>
      le_antisymm (hnone S hS) (hc S hS).2
    linarith
  obtain ⟨S, hSF, hcS⟩ := hex_pos
  obtain ⟨r, hrS⟩ := (hc S hSF).1
  have hvpos : 0 < v S r := by
    rw [v_apply, if_pos hrS]
    have hcard : 0 < S.card := (hc S hSF).1.card_pos
    positivity
  have hsnd : (0 : ℝ) = ∑ S' ∈ F, c S' * v S' r := by
    have := congrArg (fun z : ExampleSpace => z.2 r) heq
    simpa [Prod.snd_sum, Finsupp.finsetSum_apply] using this
  have hpos : 0 < ∑ S' ∈ F, c S' * v S' r :=
    lt_of_lt_of_le (mul_pos hcS hvpos)
      (Finset.single_le_sum (fun S' hS' => mul_nonneg (hc S' hS').2 (v_nonneg S' r)) hSF)
  linarith

end MO447325

theorem OMA.solution : type_of% @OMA.S_mo_447325.main :=
  ⟨fun _ _ _ C hC => MO447325.determines_implies_regular C hC,
    ⟨MO447325.counterCone, MO447325.counterCone_regular, MO447325.counterCone_not_determines⟩⟩
