import OMAStatements.S_mo_395349

/-!
Proof of `mo-395349`: There exists a measurable function `f : ℝ → ℝ` on `[0, 1]` such that every
point of `[0, 1]` is either a continuity point or an essentially removable discontinuity of `f`,
and both sets have positive Lebesgue measure in every nonempty open subinterval `(a, b) ⊆ [0, 1]`.

Construction:
1. For any `a < b`, removing tiny open balls around all rationals from `[a, b]` yields a closed
   nowhere-dense subset of `[a, b]` of positive Lebesgue measure.
2. Enumerate all rational subintervals `(p_n, q_n)` with `0 ≤ p_n < q_n ≤ 1`. By strong recursion,
   construct a pairwise-disjoint sequence of closed nowhere-dense subsets `F m ⊆ (p_{m/2}, q_{m/2})`
   of positive Lebesgue measure, avoiding the finite union `⋃ j < m, F j`. Set `K n = F (2 * n)` and
   `L n = F (2 * n + 1)`.
3. Pick a countable dense subset `D n ⊆ K n` for each `n`, and define `f x = 1 / (n + 1)` if
   `x ∈ D n` (for the unique `n`), and `f x = 0` otherwise.
4. Since `⋃ n, D n` is countable, `f =ᵐ 0` on `[0, 1]`, so `f` is a.e. measurable and every
   discontinuity of `f` in `[0, 1]` is essentially removable via the constant `0` function.
5. Every `x ∈ K n` is a discontinuity point of `f` (every neighborhood meets `D n`, where
   `f = 1 / (n + 1)`, and the complement of `⋃ m, D m`, where `f = 0`).
6. Every `x ∈ [0, 1] \ ⋃ n, K n` (in particular every `x ∈ L n`) is a continuity point of `f`,
   because for any `N`, the finite union `⋃ n < N, K n` is closed and misses `x`, so on a
   neighborhood of `x` we have `0 ≤ f y ≤ 1 / (N + 1)`.
7. Every open subinterval `(a, b) ⊆ [0, 1]` contains some rational subinterval `(p_n, q_n)`, hence
   contains both `K n ⊆ removablePoints f` and `L n ⊆ continuityPoints f`, each of positive measure.
-/

open MeasureTheory

namespace OMA.P_mo_395349

noncomputable section

private def I01 : Set ℝ := Set.Icc 0 1

private def μ01 : Measure ℝ := volume.restrict I01

private def contPts (f : ℝ → ℝ) : Set ℝ :=
  {x ∈ I01 | ContinuousWithinAt f I01 x}

private def remPts (f : ℝ → ℝ) : Set ℝ :=
  {x ∈ I01 | ¬ ContinuousWithinAt f I01 x ∧
    ∃ g : ℝ → ℝ, AEMeasurable g μ01 ∧ g =ᵐ[μ01] f ∧ ContinuousWithinAt g I01 x}

private lemma exists_closed_nowhereDense_pos_vol {a b : ℝ} (hab : a < b) :
    ∃ K : Set ℝ, K ⊆ Set.Icc a b ∧ IsClosed K ∧ interior K = ∅ ∧ 0 < volume K := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  set ε : ℝ := (b - a) / 8
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let r : ℕ → ℝ := fun n => ε / (2 : ℝ) ^ (n + 1)
  have hr_pos : ∀ n, 0 < r n := fun n => div_pos hε (by positivity)
  let U : Set ℝ := ⋃ n : ℕ, Metric.ball (q n : ℝ) (r n)
  have hU_open : IsOpen U := isOpen_iUnion fun n => Metric.isOpen_ball
  have htsum : ∑' n : ℕ, 2 * r n = 2 * ε := by
    have hterm : ∀ n : ℕ, 2 * r n = ε * ((1 / 2 : ℝ) ^ n) := by
      intro n
      simp only [r, pow_succ, one_div, inv_pow]
      ring
    simp_rw [hterm, tsum_mul_left]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hsumm : Summable (fun n : ℕ => 2 * r n) := by
    have hterm : (fun n : ℕ => 2 * r n) = fun n => ε * ((1 / 2 : ℝ) ^ n) := by
      funext n; simp only [r, pow_succ, one_div, inv_pow]; ring
    rw [hterm]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ε
  have hU_vol : volume U ≤ ENNReal.ofReal (2 * ε) := by
    calc volume U
        ≤ ∑' n : ℕ, volume (Metric.ball (q n : ℝ) (r n)) := measure_iUnion_le _
      _ = ∑' n : ℕ, ENNReal.ofReal (2 * r n) := by
            congr 1; funext n; exact Real.volume_ball (q n : ℝ) (r n)
      _ = ENNReal.ofReal (∑' n : ℕ, 2 * r n) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun n => by linarith [hr_pos n]) hsumm).symm
      _ = ENNReal.ofReal (2 * ε) := by rw [htsum]
  let K : Set ℝ := Set.Icc a b \ U
  refine ⟨K, Set.sdiff_subset, isClosed_Icc.sdiff hU_open, ?_, ?_⟩
  · ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    obtain ⟨rat, hrat1, hrat2⟩ := exists_rat_btwn (by linarith : x < x + δ)
    have hmem_ball : (rat : ℝ) ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hnotU : (rat : ℝ) ∉ U := (interior_subset (hball hmem_ball)).2
    obtain ⟨n, hn⟩ := hq rat
    apply hnotU
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    rw [hn]
    exact Metric.mem_ball_self (hr_pos n)
  · rw [pos_iff_ne_zero]
    intro hK0
    have hsub : Set.Icc a b ⊆ K ∪ U := fun x hx => by
      by_cases h : x ∈ U
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    have hle : volume (Set.Icc a b) ≤ volume K + volume U :=
      (measure_mono hsub).trans (measure_union_le K U)
    rw [Real.volume_Icc, hK0, zero_add] at hle
    have hle' : ENNReal.ofReal (b - a) ≤ ENNReal.ofReal (2 * ε) := hle.trans hU_vol
    have hreal : b - a ≤ 2 * ε := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hle'
    dsimp only [ε] at hreal
    linarith

private lemma interior_union_eq_empty {A B : Set ℝ}
    (hAc : IsClosed A) (hAi : interior A = ∅) (hBi : interior B = ∅) :
    interior (A ∪ B) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hball_sub : Metric.ball x δ ⊆ A ∪ B := hball.trans interior_subset
  have hnotA : ¬ Metric.ball x δ ⊆ A := by
    intro hA
    have hxA : x ∈ interior A := interior_maximal hA Metric.isOpen_ball (Metric.mem_ball_self hδ)
    rw [hAi] at hxA
    exact hxA
  rw [Set.not_subset] at hnotA
  obtain ⟨y, hy_ball, hy_notA⟩ := hnotA
  have hopen : IsOpen (Metric.ball x δ \ A) := Metric.isOpen_ball.sdiff hAc
  obtain ⟨δ', hδ', hball'⟩ := Metric.isOpen_iff.mp hopen y ⟨hy_ball, hy_notA⟩
  have hball'_B : Metric.ball y δ' ⊆ B := by
    intro z hz
    have ⟨hz1, hz2⟩ := hball' hz
    exact (hball_sub hz1).resolve_left hz2
  have hyB : y ∈ interior B := interior_maximal hball'_B Metric.isOpen_ball (Metric.mem_ball_self hδ')
  rw [hBi] at hyB
  exact hyB

private lemma closed_and_empty_int_finset_iUnion {ι : Type*} (s : Finset ι) (f : ι → Set ℝ)
    (hf : ∀ i ∈ s, IsClosed (f i) ∧ interior (f i) = ∅) :
    IsClosed (⋃ i ∈ s, f i) ∧ interior (⋃ i ∈ s, f i) = ∅ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert a s ha ih =>
    have ha' := hf a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.set_biUnion_insert]
    exact ⟨ha'.1.union ih'.1, interior_union_eq_empty ha'.1 ha'.2 ih'.2⟩

private lemma exists_Icc_in_Ioo_sdiff {u v : ℝ} (huv : u < v) {S : Set ℝ}
    (hSc : IsClosed S) (hSi : interior S = ∅) :
    ∃ c d : ℝ, c < d ∧ Set.Icc c d ⊆ Set.Ioo u v \ S := by
  have hne : (Set.Ioo u v \ S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hm : (u + v) / 2 ∈ interior S :=
      interior_maximal hemp isOpen_Ioo ⟨by linarith, by linarith⟩
    rw [hSi] at hm
    exact hm
  obtain ⟨x, hx⟩ := hne
  have hopen : IsOpen (Set.Ioo u v \ S) := isOpen_Ioo.sdiff hSc
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hx
  refine ⟨x - δ / 2, x + δ / 2, by linarith, fun z hz => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hz.1, hz.2]

private abbrev RatInt : Type := {p : ℚ × ℚ // (0 : ℝ) ≤ p.1 ∧ (p.1 : ℝ) < p.2 ∧ (p.2 : ℝ) ≤ 1}

private instance : Nonempty RatInt :=
  ⟨⟨(0, 1), by norm_num, by norm_num, by norm_num⟩⟩

private def ratSeq : ℕ → RatInt :=
  Classical.choose (exists_surjective_nat RatInt)

private lemma ratSeq_surj : Function.Surjective ratSeq :=
  Classical.choose_spec (exists_surjective_nat RatInt)

private def Irat (n : ℕ) : Set ℝ :=
  Set.Ioo ((ratSeq n).1.1 : ℝ) ((ratSeq n).1.2 : ℝ)

private lemma Irat_lt (n : ℕ) : ((ratSeq n).1.1 : ℝ) < ((ratSeq n).1.2 : ℝ) :=
  (ratSeq n).2.2.1

private lemma Irat_sub_I01 (n : ℕ) : Irat n ⊆ I01 := by
  intro x hx
  exact ⟨(ratSeq n).2.1.trans hx.1.le, hx.2.le.trans (ratSeq n).2.2.2⟩

private lemma exists_next_set (m : ℕ) (prev : Fin m → Set ℝ)
    (hprev : ∀ j : Fin m, IsClosed (prev j) ∧ interior (prev j) = ∅) :
    ∃ K : Set ℝ, IsClosed K ∧ interior K = ∅ ∧ 0 < volume K ∧
      K ⊆ Irat (m / 2) ∧ ∀ j : Fin m, Disjoint K (prev j) := by
  have hU : IsClosed (⋃ j ∈ (Finset.univ : Finset (Fin m)), prev j) ∧
      interior (⋃ j ∈ (Finset.univ : Finset (Fin m)), prev j) = ∅ :=
    closed_and_empty_int_finset_iUnion Finset.univ prev (fun j _ => hprev j)
  obtain ⟨c, d, hcd, hIcc⟩ := exists_Icc_in_Ioo_sdiff (Irat_lt (m / 2)) hU.1 hU.2
  obtain ⟨K, hKsub, hKc, hKi, hKv⟩ := exists_closed_nowhereDense_pos_vol hcd
  refine ⟨K, hKc, hKi, hKv, fun x hx => (hIcc (hKsub hx)).1, fun j => ?_⟩
  rw [Set.disjoint_left]
  intro x hxK hxj
  exact (hIcc (hKsub hxK)).2 (Set.mem_biUnion (Finset.mem_univ j) hxj)

private def nextSet (m : ℕ) (prev : Fin m → Set ℝ) : Set ℝ := by
  classical
  exact if h : ∀ j : Fin m, IsClosed (prev j) ∧ interior (prev j) = ∅ then
    Classical.choose (exists_next_set m prev h)
  else
    ∅

private def F : ℕ → Set ℝ :=
  Nat.strongRec (fun m ih => nextSet m (fun j : Fin m => ih j.1 j.2))

private lemma F_spec (m : ℕ) :
    IsClosed (F m) ∧ interior (F m) = ∅ ∧ 0 < volume (F m) ∧
      F m ⊆ Irat (m / 2) ∧ ∀ j < m, Disjoint (F m) (F j) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hdef : F m = nextSet m (fun j : Fin m => F j.1) := by
      unfold F
      rw [Nat.strongRec]
    have hprev : ∀ j : Fin m, IsClosed (F j.1) ∧ interior (F j.1) = ∅ :=
      fun j => ⟨(ih j.1 j.2).1, (ih j.1 j.2).2.1⟩
    rw [hdef, nextSet, dif_pos hprev]
    have hspec := Classical.choose_spec (exists_next_set m (fun j : Fin m => F j.1) hprev)
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1,
      fun j hj => hspec.2.2.2.2 ⟨j, hj⟩⟩

private lemma F_disjoint {i j : ℕ} (hij : i ≠ j) : Disjoint (F i) (F j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact ((F_spec j).2.2.2.2 i h).symm
  · exact (F_spec i).2.2.2.2 j h

private def K (n : ℕ) : Set ℝ := F (2 * n)
private def L (n : ℕ) : Set ℝ := F (2 * n + 1)

private lemma K_closed (n : ℕ) : IsClosed (K n) := (F_spec (2 * n)).1
private lemma K_pos (n : ℕ) : 0 < volume (K n) := (F_spec (2 * n)).2.2.1
private lemma K_sub_Irat (n : ℕ) : K n ⊆ Irat n := by
  have h := (F_spec (2 * n)).2.2.2.1
  simpa [K] using h
private lemma K_sub_I01 (n : ℕ) : K n ⊆ I01 := (K_sub_Irat n).trans (Irat_sub_I01 n)

private lemma L_pos (n : ℕ) : 0 < volume (L n) := (F_spec (2 * n + 1)).2.2.1
private lemma L_sub_Irat (n : ℕ) : L n ⊆ Irat n := by
  have h := (F_spec (2 * n + 1)).2.2.2.1
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simpa [L, hdiv] using h
private lemma L_sub_I01 (n : ℕ) : L n ⊆ I01 := (L_sub_Irat n).trans (Irat_sub_I01 n)

private lemma K_disjoint_K {n m : ℕ} (h : n ≠ m) : Disjoint (K n) (K m) :=
  F_disjoint (by omega)

private lemma K_disjoint_L (n m : ℕ) : Disjoint (K n) (L m) :=
  F_disjoint (by omega)

private lemma exists_countable_dense_sub (S : Set ℝ) :
    ∃ D : Set ℝ, D ⊆ S ∧ D.Countable ∧ S ⊆ closure D := by
  obtain ⟨D', hDc, hDd⟩ := TopologicalSpace.exists_countable_dense S
  refine ⟨Subtype.val '' D', ?_, hDc.image _, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.2
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hmem : (⟨x, hx⟩ : S) ∈ closure D' := by rw [hDd.closure_eq]; trivial
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨y, hyD', hyd⟩ := hmem ε hε
    exact ⟨y.1, ⟨y, hyD', rfl⟩, hyd⟩

private def D (n : ℕ) : Set ℝ :=
  Classical.choose (exists_countable_dense_sub (K n))

private lemma D_sub_K (n : ℕ) : D n ⊆ K n :=
  (Classical.choose_spec (exists_countable_dense_sub (K n))).1

private lemma D_countable (n : ℕ) : (D n).Countable :=
  (Classical.choose_spec (exists_countable_dense_sub (K n))).2.1

private lemma K_sub_closure_D (n : ℕ) : K n ⊆ closure (D n) :=
  (Classical.choose_spec (exists_countable_dense_sub (K n))).2.2

private def Dall : Set ℝ := ⋃ n : ℕ, D n

private lemma Dall_countable : Dall.Countable := Set.countable_iUnion D_countable

private def fTarget (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, x ∈ D n then 1 / ((Nat.find h : ℝ) + 1) else 0

private lemma fTarget_eq_of_mem_D {n : ℕ} {x : ℝ} (hx : x ∈ D n) :
    fTarget x = 1 / ((n : ℝ) + 1) := by
  classical
  have hex : ∃ m : ℕ, x ∈ D m := ⟨n, hx⟩
  simp only [fTarget, dif_pos hex]
  have hfind : Nat.find hex = n := by
    by_contra hne
    have hm : x ∈ D (Nat.find hex) := Nat.find_spec hex
    exact Set.disjoint_left.mp (K_disjoint_K hne) (D_sub_K _ hm) (D_sub_K _ hx)
  rw [hfind]

private lemma fTarget_eq_zero_of_not_mem_Dall {x : ℝ} (hx : x ∉ Dall) : fTarget x = 0 := by
  classical
  have hnex : ¬ ∃ n : ℕ, x ∈ D n := fun h => hx (Set.mem_iUnion.mpr h)
  simp only [fTarget, dif_neg hnex]

private lemma fTarget_ae_zero : fTarget =ᵐ[μ01] (fun _ => (0 : ℝ)) := by
  have hnull : volume Dall = 0 := Dall_countable.measure_zero volume
  have hnull' : μ01 Dall = 0 := by
    rw [μ01, I01, Measure.restrict_apply_eq_zero' measurableSet_Icc]
    exact measure_mono_null Set.inter_subset_left hnull
  filter_upwards [compl_mem_ae_iff.mpr hnull'] with x hx
  exact fTarget_eq_zero_of_not_mem_Dall hx

private lemma fTarget_aemeasurable : AEMeasurable fTarget μ01 :=
  aemeasurable_const.congr fTarget_ae_zero.symm

private lemma K_sub_remPts (n : ℕ) : K n ⊆ remPts fTarget := by
  intro x hxK
  have hxI : x ∈ I01 := K_sub_I01 n hxK
  refine ⟨hxI, ?_, fun _ => 0, aemeasurable_const, fTarget_ae_zero.symm, continuousWithinAt_const⟩
  intro hcont
  let ε : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have hε : 0 < ε := by positivity
  have hnhds := (Metric.continuousWithinAt_iff.mp hcont) ε hε
  obtain ⟨δ, hδ, hmap⟩ := hnhds
  -- Pick y ∈ D n ∩ ball x δ
  have hx_cl : x ∈ closure (D n) := K_sub_closure_D n hxK
  obtain ⟨y, hyD, hyd⟩ := Metric.mem_closure_iff.mp hx_cl δ hδ
  have hyI : y ∈ I01 := K_sub_I01 n (D_sub_K n hyD)
  have hy_dist : dist (fTarget y) (fTarget x) < ε := hmap hyI (by rwa [dist_comm])
  -- Pick z ∈ (Irat n ∩ ball x δ) \ Dall
  have hx_Irat : x ∈ Irat n := K_sub_Irat n hxK
  have hopen : IsOpen (Irat n ∩ Metric.ball x δ) := isOpen_Ioo.inter Metric.isOpen_ball
  obtain ⟨δ', hδ', hball'⟩ := Metric.isOpen_iff.mp hopen x ⟨hx_Irat, Metric.mem_ball_self hδ⟩
  have hpos_vol : 0 < volume (Metric.ball x δ') := by
    rw [Real.volume_ball]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hne_diff : (Metric.ball x δ' \ Dall).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have h0 : volume (Metric.ball x δ') = 0 :=
      measure_mono_null hemp (Dall_countable.measure_zero volume)
    exact hpos_vol.ne' h0
  obtain ⟨z, hz_ball', hz_notD⟩ := hne_diff
  have ⟨hz_Irat, hz_ball⟩ := hball' hz_ball'
  have hzI : z ∈ I01 := Irat_sub_I01 n hz_Irat
  have hz_dist : dist (fTarget z) (fTarget x) < ε := hmap hzI hz_ball
  have hfy : fTarget y = 1 / ((n : ℝ) + 1) := fTarget_eq_of_mem_D hyD
  have hfz : fTarget z = 0 := fTarget_eq_zero_of_not_mem_Dall hz_notD
  have htri : dist (fTarget y) (fTarget z) < 2 * ε := by
    calc dist (fTarget y) (fTarget z)
        ≤ dist (fTarget y) (fTarget x) + dist (fTarget x) (fTarget z) := dist_triangle _ _ _
      _ = dist (fTarget y) (fTarget x) + dist (fTarget z) (fTarget x) := by rw [dist_comm (fTarget x)]
      _ < ε + ε := add_lt_add hy_dist hz_dist
      _ = 2 * ε := by ring
  rw [hfy, hfz, Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at htri
  have h2ε : 2 * ε = 1 / ((n : ℝ) + 1) := by
    dsimp only [ε]; field_simp
  linarith

private lemma L_sub_contPts (n : ℕ) : L n ⊆ contPts fTarget := by
  intro x hxL
  have hxI : x ∈ I01 := L_sub_I01 n hxL
  refine ⟨hxI, ?_⟩
  have hx_notK : ∀ m : ℕ, x ∉ K m := fun m hm =>
    Set.disjoint_left.mp (K_disjoint_L m n) hm hxL
  have hx_notD : x ∉ Dall := by
    intro h
    rcases Set.mem_iUnion.mp h with ⟨m, hm⟩
    exact hx_notK m (D_sub_K m hm)
  have hfx : fTarget x = 0 := fTarget_eq_zero_of_not_mem_Dall hx_notD
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let S : Set ℝ := ⋃ m ∈ Finset.range N, K m
  have hSc : IsClosed S := isClosed_biUnion_finset fun m _ => K_closed m
  have hx_notS : x ∉ S := by
    intro hxS
    rcases Set.mem_iUnion₂.mp hxS with ⟨m, _, hm⟩
    exact hx_notK m hm
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hSc.isOpen_compl x hx_notS
  refine ⟨δ, hδ, fun y _ hyd => ?_⟩
  have hy_notS : y ∉ S := hball hyd
  rw [hfx, Real.dist_eq, sub_zero]
  by_cases hyD : y ∈ Dall
  · rcases Set.mem_iUnion.mp hyD with ⟨m, hm⟩
    have hmN : N ≤ m := by
      by_contra hlt
      push Not at hlt
      exact hy_notS (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hlt, D_sub_K m hm⟩)
    rw [fTarget_eq_of_mem_D hm, abs_of_pos (by positivity)]
    have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    exact hle.trans_lt hN
  · rw [fTarget_eq_zero_of_not_mem_Dall hyD, abs_zero]
    exact hε

private lemma I01_eq_union : I01 = remPts fTarget ∪ contPts fTarget := by
  ext x
  constructor
  · intro hx
    by_cases hc : ContinuousWithinAt fTarget I01 x
    · exact Or.inr ⟨hx, hc⟩
    · exact Or.inl ⟨hx, hc, fun _ => 0, aemeasurable_const, fTarget_ae_zero.symm,
        continuousWithinAt_const⟩
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

private lemma pos_measures_in_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < volume (Set.Ioo a b ∩ remPts fTarget) ∧
      0 < volume (Set.Ioo a b ∩ contPts fTarget) := by
  obtain ⟨p, hap, hpb⟩ := exists_rat_btwn hab
  obtain ⟨q, hpq, hqb⟩ := exists_rat_btwn hpb
  let ri : RatInt := ⟨(p, q), ha.trans hap.le, hpq, hqb.le.trans hb⟩
  obtain ⟨n, hn⟩ := ratSeq_surj ri
  have hIrat_sub : Irat n ⊆ Set.Ioo a b := by
    intro x hx
    have h1 : ((ratSeq n).1.1 : ℝ) = (p : ℝ) := by rw [hn]
    have h2 : ((ratSeq n).1.2 : ℝ) = (q : ℝ) := by rw [hn]
    rw [Irat, h1, h2] at hx
    exact ⟨hap.trans hx.1, hx.2.trans hqb⟩
  constructor
  · exact (K_pos n).trans_le (measure_mono fun x hx =>
      ⟨hIrat_sub (K_sub_Irat n hx), K_sub_remPts n hx⟩)
  · exact (L_pos n).trans_le (measure_mono fun x hx =>
      ⟨hIrat_sub (L_sub_Irat n hx), L_sub_contPts n hx⟩)

end

end OMA.P_mo_395349

open OMA.P_mo_395349 in
theorem OMA.solution : type_of% @OMA.S_mo_395349.main :=
  ⟨fTarget, fTarget_aemeasurable, I01_eq_union, fun _ _ ha hab hb => pos_measures_in_Ioo ha hab hb⟩
