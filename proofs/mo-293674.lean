import OMAStatements.S_mo_293674

/-!
Proof of `mo-293674`: There is no `L > 0` such that `expected n / Real.log n → L` as `n → ∞`.

For every `n ≥ 1` and `k ≥ 1`, a union bound over the `n` bins and `C(n, k)` subsets of size `k`
gives `#{f : Fin n → Fin n | macc f ≥ k} ≤ n * C(n, k) * n^(n - k) ≤ n * n^n / k!`. Splitting the
sum defining `expected n` at threshold `k` (using `macc f ≤ n`) yields
`expected n ≤ k + n^2 / k!`.

Given `L > 0`, let `c = L / 4` and choose a natural number `m ≥ 1` with `Real.log m ≥ 8 / c`.
For sufficiently large `n`, setting `k = ⌊c * Real.log n⌋₊` satisfies `k ≥ 2 * m` and
`k ≥ (c / 2) * Real.log n`, whence `k! ≥ m^(k - m) ≥ n^2`, so `expected n ≤ k + 1 ≤ (L / 4) * log n + 1`
and `expected n / log n < L / 2`, contradicting convergence to `L`.
-/

open OMA.S_mo_293674

namespace OMA.P_mo_293674

private lemma macc_le {n : ℕ} (f : Fin n → Fin n) : macc f ≤ n := by
  unfold macc
  refine Finset.sup_le fun j _ => ?_
  unfold fiberSize
  calc (Finset.univ.filter (fun i => f i = j)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

private lemma card_maps_const_on {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    (Finset.univ.filter (fun f : Fin n → Fin n => ∀ i ∈ S, f i = j)).card = n ^ (n - S.card) := by
  classical
  let e : {f : Fin n → Fin n // ∀ i ∈ S, f i = j} ≃ ({i : Fin n // i ∉ S} → Fin n) :=
    { toFun := fun f i => f.1 i.1
      invFun := fun g => ⟨fun i => if h : i ∈ S then j else g ⟨i, h⟩, fun i hi => by simp [hi]⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext; funext i
        by_cases h : i ∈ S
        · simp [h, hf i h]
        · simp [h]
      right_inv := fun g => by
        funext ⟨i, hi⟩
        simp [hi] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have hcomp : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hS : Fintype.card {i : Fin n // i ∈ S} = S.card := Fintype.card_coe S
    rw [hS]
  rw [hcomp]

private lemma card_fiberSize_ge_le {n k : ℕ} (j : Fin n) :
    (Finset.univ.filter (fun f : Fin n → Fin n => k ≤ fiberSize f j)).card ≤
      n.choose k * n ^ (n - k) := by
  classical
  have hsub : Finset.univ.filter (fun f : Fin n → Fin n => k ≤ fiberSize f j) ⊆
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).biUnion
        (fun S => Finset.univ.filter (fun f : Fin n → Fin n => ∀ i ∈ S, f i = j)) := by
    intro f hf
    have hcard : k ≤ (Finset.univ.filter (fun i => f i = j)).card :=
      (Finset.mem_filter.mp hf).2
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
    rw [Finset.mem_biUnion]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ f, fun i hi => (Finset.mem_filter.mp (hSsub hi)).2⟩
  calc (Finset.univ.filter (fun f : Fin n → Fin n => k ≤ fiberSize f j)).card
      ≤ ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).biUnion
          (fun S => Finset.univ.filter (fun f : Fin n → Fin n => ∀ i ∈ S, f i = j))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          (Finset.univ.filter (fun f : Fin n → Fin n => ∀ i ∈ S, f i = j)).card :=
        Finset.card_biUnion_le
    _ = ∑ _S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), n ^ (n - k) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [card_maps_const_on, (Finset.mem_powersetCard.mp hS).2]
    _ = (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card * n ^ (n - k) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = n.choose k * n ^ (n - k) := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma choose_mul_pow_mul_fac_le (n k : ℕ) :
    n.choose k * n ^ (n - k) * k.factorial ≤ n ^ n := by
  by_cases hk : k ≤ n
  · have hdesc : k.factorial * n.choose k = n.descFactorial k :=
      (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    have hpow : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
    calc n.choose k * n ^ (n - k) * k.factorial
        = (k.factorial * n.choose k) * n ^ (n - k) := by ring
      _ = n.descFactorial k * n ^ (n - k) := by rw [hdesc]
      _ ≤ n ^ k * n ^ (n - k) := Nat.mul_le_mul_right _ hpow
      _ = n ^ (k + (n - k)) := (Nat.pow_add n k (n - k)).symm
      _ = n ^ n := by rw [Nat.add_sub_of_le hk]
  · have h0 : n.choose k = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)
    simp [h0]

private lemma card_macc_ge_mul_fac_le {n k : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun f : Fin n → Fin n => k ≤ macc f)).card * k.factorial ≤ n * n ^ n := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsub : Finset.univ.filter (fun f : Fin n → Fin n => k ≤ macc f) ⊆
      (Finset.univ : Finset (Fin n)).biUnion
        (fun j => Finset.univ.filter (fun f : Fin n → Fin n => k ≤ fiberSize f j)) := by
    intro f hf
    have hk : k ≤ macc f := (Finset.mem_filter.mp hf).2
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fiberSize f)
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩⟩
    rw [← hj]
    exact hk
  have hcard : (Finset.univ.filter (fun f : Fin n → Fin n => k ≤ macc f)).card ≤
      n * (n.choose k * n ^ (n - k)) := by
    calc (Finset.univ.filter (fun f : Fin n → Fin n => k ≤ macc f)).card
        ≤ ((Finset.univ : Finset (Fin n)).biUnion
            (fun j => Finset.univ.filter (fun f : Fin n → Fin n => k ≤ fiberSize f j))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j : Fin n,
            (Finset.univ.filter (fun f : Fin n → Fin n => k ≤ fiberSize f j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin n, n.choose k * n ^ (n - k) :=
          Finset.sum_le_sum fun j _ => card_fiberSize_ge_le j
      _ = n * (n.choose k * n ^ (n - k)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  calc (Finset.univ.filter (fun f : Fin n → Fin n => k ≤ macc f)).card * k.factorial
      ≤ n * (n.choose k * n ^ (n - k)) * k.factorial := Nat.mul_le_mul_right _ hcard
    _ = n * (n.choose k * n ^ (n - k) * k.factorial) := by ring
    _ ≤ n * n ^ n := Nat.mul_le_mul_left n (choose_mul_pow_mul_fac_le n k)

private lemma expected_le {n k : ℕ} (hn : 1 ≤ n) :
    expected n ≤ (k : ℝ) + (n : ℝ) ^ 2 / (k.factorial : ℝ) := by
  classical
  have hnn : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  set bad := Finset.univ.filter (fun f : Fin n → Fin n => k ≤ macc f)
  set good := Finset.univ.filter (fun f : Fin n → Fin n => ¬ k ≤ macc f)
  have hsplit : ∑ f : Fin n → Fin n, (macc f : ℝ) =
      (∑ f ∈ bad, (macc f : ℝ)) + (∑ f ∈ good, (macc f : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun f => k ≤ macc f)
      (fun f => (macc f : ℝ))).symm
  have hgood : ∑ f ∈ good, (macc f : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ n := by
    calc ∑ f ∈ good, (macc f : ℝ)
        ≤ ∑ _f ∈ good, (k : ℝ) := by
          refine Finset.sum_le_sum fun f hf => ?_
          have hlt : macc f < k := Nat.lt_of_not_ge (Finset.mem_filter.mp hf).2
          exact_mod_cast hlt.le
      _ = (good.card : ℝ) * (k : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.univ : Finset (Fin n → Fin n)).card : ℝ) * (k : ℝ) := by
          gcongr
          exact Finset.subset_univ good
      _ = (k : ℝ) * (n : ℝ) ^ n := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
          push_cast; ring
  have hbad_card : (bad.card : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ n / (k.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos]
    exact_mod_cast card_macc_ge_mul_fac_le (k := k) hn
  have hbad : ∑ f ∈ bad, (macc f : ℝ) ≤ ((n : ℝ) ^ 2 / (k.factorial : ℝ)) * (n : ℝ) ^ n := by
    calc ∑ f ∈ bad, (macc f : ℝ)
        ≤ ∑ _f ∈ bad, (n : ℝ) := by
          refine Finset.sum_le_sum fun f _ => ?_
          exact_mod_cast macc_le f
      _ = (bad.card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) * (n : ℝ) ^ n / (k.factorial : ℝ)) * (n : ℝ) := by gcongr
      _ = ((n : ℝ) ^ 2 / (k.factorial : ℝ)) * (n : ℝ) ^ n := by ring
  unfold expected
  rw [div_le_iff₀ hnn, hsplit]
  linarith

private lemma pow_sub_le_factorial (m k : ℕ) (hmk : m ≤ k) : m ^ (k - m) ≤ k.factorial := by
  induction k, hmk using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero]
    exact Nat.factorial_pos m
  | succ k hmk ih =>
    have hsub : k + 1 - m = (k - m) + 1 := by omega
    rw [hsub, pow_succ, Nat.factorial_succ]
    calc m ^ (k - m) * m ≤ k.factorial * m := Nat.mul_le_mul_right m ih
      _ ≤ k.factorial * (k + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (k + 1) * k.factorial := mul_comm _ _

end OMA.P_mo_293674

open OMA.P_mo_293674 in
theorem OMA.solution : type_of% @OMA.S_mo_293674.main := by
  rintro ⟨L, hL, htend⟩
  set c : ℝ := L / 4
  have hc : 0 < c := by dsimp only [c]; linarith
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (Real.exp (8 / c))
  have hm_pos : 1 ≤ m := by
    have h1 : (1 : ℝ) < (m : ℝ) := lt_trans (Real.one_lt_exp_iff.mpr (by positivity)) hm_gt
    exact_mod_cast h1.le
  have hlogm : 8 / c ≤ Real.log (m : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hm_gt.le
    rwa [Real.log_exp] at this
  have hev_tend : ∀ᶠ n : ℕ in Filter.atTop, L / 2 < expected n / Real.log n := by
    have hmem : Set.Ioi (L / 2) ∈ nhds L := Ioi_mem_nhds (by linarith)
    exact htend.eventually hmem
  have hbound_log : ∀ᶠ n : ℕ in Filter.atTop,
      max (4 / L) (max (2 / c) ((2 * (m : ℝ) + 1) / c)) < Real.log n := by
    set B : ℝ := max (4 / L) (max (2 / c) ((2 * (m : ℝ) + 1) / c))
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil (Real.exp B) + 1, fun n hn => ?_⟩
    have hn_gt : Real.exp B < (n : ℝ) := by
      have hceil : Real.exp B ≤ (Nat.ceil (Real.exp B) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil (Real.exp B) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp B) < n)
      exact lt_of_le_of_lt hceil hlt
    have := Real.log_lt_log (Real.exp_pos B) hn_gt
    rwa [Real.log_exp] at this
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      L / 2 < expected n / Real.log n ∧
      max (4 / L) (max (2 / c) ((2 * (m : ℝ) + 1) / c)) < Real.log n ∧
      2 ≤ n :=
    hev_tend.and (hbound_log.and (Filter.eventually_atTop.mpr ⟨2, fun _ h => h⟩))
  obtain ⟨n, hgt, hlog_big, hn2⟩ := hev.exists
  have hlog_pos : 0 < Real.log n := lt_trans (by positivity : (0 : ℝ) < 4 / L)
    (lt_of_le_of_lt (le_max_left _ _) hlog_big)
  have hlog_4L : 4 / L < Real.log n := lt_of_le_of_lt (le_max_left _ _) hlog_big
  have hlog_2c : 2 / c < Real.log n :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_big
  have hlog_2m : (2 * (m : ℝ) + 1) / c < Real.log n :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hlog_big
  set k : ℕ := Nat.floor (c * Real.log n)
  have hk_le : (k : ℝ) ≤ c * Real.log n := Nat.floor_le (by positivity)
  have hk_gt : c * Real.log n - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one (c * Real.log n)
    linarith
  have hk_ge_2m : 2 * m ≤ k := by
    have h1 : 2 * (m : ℝ) < (k : ℝ) := by
      have hmul : 2 * (m : ℝ) + 1 < Real.log n * c := (div_lt_iff₀ hc).mp hlog_2m
      linarith
    exact_mod_cast h1.le
  have hmk : m ≤ k := by omega
  have hkm_ge : (c / 4) * Real.log n ≤ ((k - m : ℕ) : ℝ) := by
    have h2 : 2 < Real.log n * c := (div_lt_iff₀ hc).mp hlog_2c
    have hkc : (c / 2) * Real.log n ≤ (k : ℝ) := by linarith
    have hhalf : (k : ℝ) / 2 ≤ ((k - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub hmk]
      have h2m_r : 2 * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_2m
      linarith
    linarith
  have hnsq_le_fac : (n : ℝ) ^ 2 ≤ (k.factorial : ℝ) := by
    have hpow_le : ((m : ℝ) ^ (k - m)) ≤ (k.factorial : ℝ) := by
      exact_mod_cast pow_sub_le_factorial m k hmk
    have hlog_le : Real.log ((n : ℝ) ^ 2) ≤ Real.log ((m : ℝ) ^ (k - m)) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      calc 2 * Real.log (n : ℝ)
          = ((c / 4) * Real.log (n : ℝ)) * (8 / c) := by field_simp; ring
        _ ≤ ((k - m : ℕ) : ℝ) * Real.log (m : ℝ) := by gcongr
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hm_pow_pos : (0 : ℝ) < (m : ℝ) ^ (k - m) := by positivity
    have hle1 : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ (k - m) :=
      (Real.log_le_log_iff hn_pos hm_pow_pos).mp hlog_le
    exact hle1.trans hpow_le
  have hdiv_le_one : (n : ℝ) ^ 2 / (k.factorial : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr hnsq_le_fac
  have hexp : expected n ≤ c * Real.log n + 1 := by
    have h1 := expected_le (k := k) (by omega : 1 ≤ n)
    linarith
  have hratio : expected n / Real.log n < L / 2 := by
    have h1L : 1 / Real.log n < L / 4 := by
      rw [div_lt_iff₀ hlog_pos]
      have hmul : 4 < Real.log n * L := (div_lt_iff₀ hL).mp hlog_4L
      linarith
    calc expected n / Real.log n
        ≤ (c * Real.log n + 1) / Real.log n := by gcongr
      _ = c + 1 / Real.log n := by field_simp
      _ < c + L / 4 := by linarith
      _ = L / 2 := by dsimp only [c]; ring
  linarith
