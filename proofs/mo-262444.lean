import OMAStatements.S_mo_262444

namespace OMA.P_mo_262444

open OMA.S_mo_262444 Filter Set
open scoped Topology

section Helpers

lemma strictCM_differentiableAt {g : ℝ → ℝ} (hg : StrictCM g) (m : ℕ) {x : ℝ}
    (hx : 0 < x) : DifferentiableAt ℝ (iteratedDeriv m g) x := by
  have hpos := hg (m + 1) x hx
  have hne : iteratedDeriv (m + 1) g x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [iteratedDeriv_succ] at hne
  exact differentiableAt_of_deriv_ne_zero hne

private def diffStep (h : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := φ x - φ (x + h)

private def diffIter (h : ℝ) (m : ℕ) (φ : ℝ → ℝ) : ℝ → ℝ := (diffStep h)^[m] φ

private lemma diffIter_congr {h : ℝ} (hh : 0 < h) (m : ℕ) {φ₁ φ₂ : ℝ → ℝ}
    (heq : Set.EqOn φ₁ φ₂ (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    diffIter h m φ₁ x = diffIter h m φ₂ x := by
  induction m generalizing φ₁ φ₂ x with
  | zero => exact heq hx
  | succ m ih =>
    simp only [diffIter, Function.iterate_succ_apply]
    apply ih
    · intro y hy
      simp only [diffStep]
      rw [heq hy, heq (add_pos hy hh)]
    · exact hx

private lemma diffIter_hasDerivAt {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ∀ (φ : ℝ → ℝ), (∀ t : ℝ, 0 < t → DifferentiableAt ℝ φ t) →
      ∀ t : ℝ, 0 < t → HasDerivAt (diffIter h m φ) (diffIter h m (deriv φ) t) t := by
  induction m with
  | zero =>
    intro φ hd t ht
    simpa [diffIter] using (hd t ht).hasDerivAt
  | succ m ih =>
    intro φ hd t ht
    have hstep : ∀ y : ℝ, 0 < y →
        HasDerivAt (diffStep h φ) (diffStep h (deriv φ) y) y := by
      intro y hy
      have h1 : HasDerivAt φ (deriv φ y) y := (hd y hy).hasDerivAt
      have h2 : HasDerivAt (fun s => φ (s + h)) (deriv φ (y + h)) y := by
        rw [hasDerivAt_iff_tendsto_slope]
        have ht := (hasDerivAt_iff_tendsto_slope).mp (hd (y + h) (add_pos hy hh)).hasDerivAt
        have hadd : Tendsto (fun z : ℝ => z + h) (𝓝[≠] y) (𝓝[≠] (y + h)) := by
          refine tendsto_nhdsWithin_iff.mpr
            ⟨(continuousAt_id.add continuousAt_const).continuousWithinAt, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with z hz
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
          exact fun hzy => hz (by linarith)
        refine (ht.comp hadd).congr' ?_
        filter_upwards with z
        simp [slope_def_field]
      exact h1.sub h2
    have hd_step : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ (diffStep h φ) y :=
      fun y hy => (hstep y hy).differentiableAt
    have hderiv_step : Set.EqOn (deriv (diffStep h φ)) (diffStep h (deriv φ)) (Set.Ioi 0) :=
      fun y hy => (hstep y hy).deriv
    have hm := ih (diffStep h φ) hd_step t ht
    rw [diffIter_congr hh m hderiv_step ht] at hm
    simpa [diffIter, Function.iterate_succ_apply] using hm

private lemma diffIter_neg (h : ℝ) (m : ℕ) (φ : ℝ → ℝ) (x : ℝ) :
    diffIter h m (fun t => -φ t) x = -diffIter h m φ x := by
  induction m generalizing φ with
  | zero => rfl
  | succ m ih =>
    simp only [diffIter, Function.iterate_succ_apply]
    have hneg : diffStep h (fun t => -φ t) = fun t => -diffStep h φ t := by
      ext t
      simp [diffStep]
      ring
    rw [hneg]
    exact ih (diffStep h φ)

private lemma iteratedDeriv_neg_eq (k : ℕ) (φ : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv k (fun t => -φ t) x = -iteratedDeriv k φ x := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate]
  induction k generalizing φ with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    have hneg : deriv (fun t => -φ t) = fun t => -deriv φ t := by
      ext t
      exact deriv.fun_neg
    rw [hneg]
    exact ih (deriv φ)

private lemma diffIter_nonneg_of_signs {h : ℝ} (hh : 0 < h) :
    ∀ (m : ℕ) (φ : ℝ → ℝ),
      (∀ k : ℕ, k ≤ m → ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (iteratedDeriv k φ) t) →
      (∀ k : ℕ, k ≤ m → ∀ t : ℝ, 0 < t → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k φ t) →
      ∀ t : ℝ, 0 < t → 0 ≤ diffIter h m φ t := by
  intro m
  induction m with
  | zero =>
    intro φ _ hsign t ht
    simpa [diffIter] using hsign 0 le_rfl t ht
  | succ m ih =>
    intro φ hd hsign t ht
    let ψ : ℝ → ℝ := fun s => -deriv φ s
    have hdψ : ∀ k : ℕ, k ≤ m → ∀ s : ℝ, 0 < s →
        DifferentiableAt ℝ (iteratedDeriv k ψ) s := by
      intro k hk s hs
      have heq : iteratedDeriv k ψ = fun u => -iteratedDeriv (k + 1) φ u := by
        ext u
        rw [iteratedDeriv_succ']
        exact iteratedDeriv_neg_eq k (deriv φ) u
      rw [heq]
      exact (hd (k + 1) (Nat.succ_le_succ hk) s hs).neg
    have hsignψ : ∀ k : ℕ, k ≤ m → ∀ s : ℝ, 0 < s →
        0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k ψ s := by
      intro k hk s hs
      have heq : iteratedDeriv k ψ s = -iteratedDeriv (k + 1) φ s := by
        rw [iteratedDeriv_succ']
        exact iteratedDeriv_neg_eq k (deriv φ) s
      rw [heq]
      have h := hsign (k + 1) (Nat.succ_le_succ hk) s hs
      rw [pow_succ] at h
      linarith
    have hψ_nonneg : ∀ s : ℝ, 0 < s → 0 ≤ diffIter h m ψ s :=
      ih ψ hdψ hsignψ
    let F : ℝ → ℝ := diffIter h m φ
    have hF_deriv : ∀ s : ℝ, 0 < s → HasDerivAt F (diffIter h m (deriv φ) s) s :=
      diffIter_hasDerivAt hh m φ (fun s hs => by simpa using hd 0 (Nat.zero_le _) s hs)
    have hF_anti : AntitoneOn F (Set.Ioi 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
      · intro s hs
        exact (hF_deriv s hs).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ioi] at hs
        exact (hF_deriv s hs).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ioi] at hs
        rw [(hF_deriv s hs).deriv]
        have hneg : diffIter h m (deriv φ) s = -diffIter h m ψ s := by
          have h1 := diffIter_neg h m (deriv φ) s
          have h2 : (fun u => -deriv φ u) = ψ := rfl
          rw [h2] at h1
          linarith
        rw [hneg]
        linarith [hψ_nonneg s hs]
    have hle : F (t + h) ≤ F t := hF_anti ht (add_pos ht hh) (le_of_lt (lt_add_of_pos_right t hh))
    have hsucc : diffIter h (m + 1) φ t = F t - F (t + h) := by
      simp [diffIter, Function.iterate_succ_apply', diffStep, F]
    linarith

private def seqDiff (v : ℕ → ℝ) (k : ℕ) : ℝ := v k - v (k + 1)

private lemma seqDiff_iterate_eq (φ : ℝ → ℝ) (x h : ℝ) (m k : ℕ) :
    (seqDiff^[m] (fun j => φ (x + j * h))) k = diffIter h m φ (x + k * h) := by
  induction m generalizing φ k with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply, diffIter]
    have hstep : seqDiff (fun j : ℕ => φ (x + j * h)) =
        fun j : ℕ => diffStep h φ (x + j * h) := by
      ext j
      simp [seqDiff, diffStep, Nat.cast_add]
      ring_nf
    rw [hstep]
    exact ih (diffStep h φ) k

private lemma seqDiff_binomial : ∀ (N : ℕ) (v : ℕ → ℝ) (k : ℕ),
    v k = ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (seqDiff^[N - j] v) (k + j) := by
  intro N
  induction N with
  | zero =>
    intro v k
    simp
  | succ N ih =>
    intro v k
    have hsplit : v k = seqDiff v k + v (k + 1) := by simp [seqDiff]
    have h1 := ih (seqDiff v) k
    have h2 := ih v (k + 1)
    rw [hsplit, h1, h2]
    have hterm1 : ∀ j ∈ Finset.range (N + 1),
        (N.choose j : ℝ) * (seqDiff^[N - j] (seqDiff v)) (k + j) =
          (N.choose j : ℝ) * (seqDiff^[N + 1 - j] v) (k + j) := by
      intro j hj
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← Function.iterate_succ_apply seqDiff (N - j) v, Nat.sub_add_comm hjN]
    rw [Finset.sum_congr rfl hterm1]
    have hterm2 : ∀ j ∈ Finset.range (N + 1),
        (N.choose j : ℝ) * (seqDiff^[N - j] v) (k + 1 + j) =
          (N.choose j : ℝ) * (seqDiff^[N + 1 - (j + 1)] v) (k + (j + 1)) := by
      intro j _
      rw [← Nat.succ_sub_succ N j, Nat.add_assoc, Nat.add_comm 1 j]
    rw [Finset.sum_congr rfl hterm2]
    rcases eq_or_ne N 0 with rfl | _
    · simp [Finset.sum_range_succ, seqDiff]
    rw [Finset.sum_range_succ' (fun j => (N.choose j : ℝ) * (seqDiff^[N + 1 - j] v) (k + j)) N]
    rw [Finset.sum_range_succ (fun j => (N.choose j : ℝ) * (seqDiff^[N + 1 - (j + 1)] v) (k + (j + 1))) N]
    rw [Finset.sum_range_succ (fun j => ((N + 1).choose j : ℝ) * (seqDiff^[N + 1 - j] v) (k + j)) (N + 1)]
    rw [Finset.sum_range_succ' (fun j => ((N + 1).choose j : ℝ) * (seqDiff^[N + 1 - j] v) (k + j)) N]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero,
      Function.iterate_zero_apply, Nat.cast_one, one_mul]
    have hmid : ∑ i ∈ Finset.range N, (N.choose (i + 1) : ℝ) * (seqDiff^[N + 1 - (i + 1)] v) (k + (i + 1)) +
        ∑ i ∈ Finset.range N, (N.choose i : ℝ) * (seqDiff^[N + 1 - (i + 1)] v) (k + (i + 1)) =
        ∑ i ∈ Finset.range N, ((N + 1).choose (i + 1) : ℝ) * (seqDiff^[N + 1 - (i + 1)] v) (k + (i + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.choose_succ_succ N i, Nat.cast_add, add_comm (N.choose i : ℝ), add_mul]
    linarith

lemma strictCM_sq_le_mul {g : ℝ → ℝ} (hg : StrictCM g) {x h : ℝ} (hx : 0 < x)
    (hh : 0 < h) : g (x + h) ^ 2 ≤ g x * g (x + 2 * h) := by
  let u : ℕ → ℝ := fun k => g (x + k * h)
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k => by
    simpa [u] using hg 0 (x + k * h) (by positivity)
  have hD_nonneg : ∀ m k : ℕ, 0 ≤ (seqDiff^[m] u) k := by
    intro m k
    rw [seqDiff_iterate_eq g x h m k]
    refine diffIter_nonneg_of_signs hh m g ?_ ?_ (x + k * h) (by positivity)
    · intro r _ t ht
      exact strictCM_differentiableAt hg r ht
    · intro r _ t ht
      exact le_of_lt (hg r t ht)
  have hN_bound : ∀ N : ℕ, 2 ≤ N → u 1 ^ 2 ≤ (u 2 + u 0 / ((N : ℝ) - 1)) * u 0 := by
    intro N hN2
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hN1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hN1_pos : 0 < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    let w : ℕ → ℝ := fun j => (N.choose j : ℝ) * (seqDiff^[N - j] u) j
    have hw_nonneg : ∀ j : ℕ, 0 ≤ w j := fun j => mul_nonneg (Nat.cast_nonneg _) (hD_nonneg _ _)
    have hu0 : u 0 = ∑ j ∈ Finset.range (N + 1), w j := by
      simpa [w] using seqDiff_binomial N u 0
    have hu1 : u 1 = ∑ j ∈ Finset.range (N + 1), ((j : ℝ) / (N : ℝ)) * w j := by
      have hb := seqDiff_binomial (N - 1) u 1
      have hN_succ : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
      rw [hN_succ] at hb
      rw [hb, Finset.sum_range_succ' (fun j => ((j : ℝ) / (N : ℝ)) * w j) N]
      simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiN : i < N := Finset.mem_range.mp hi
      have hch : (i + 1) * N.choose (i + 1) = N * (N - 1).choose i := by
        have h := Nat.choose_mul (n := N) (k := i + 1) (s := 1) (by omega)
        simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h
        linarith
      have hchR : ((i + 1 : ℕ) : ℝ) * (N.choose (i + 1) : ℝ) = (N : ℝ) * ((N - 1).choose i : ℝ) := by
        exact_mod_cast hch
      have heq_coef : ((i + 1 : ℕ) : ℝ) / (N : ℝ) * (N.choose (i + 1) : ℝ) = ((N - 1).choose i : ℝ) := by
        field_simp [hN0]
        linarith
      simp only [w]
      rw [← mul_assoc, heq_coef]
      have hsub : N - 1 - i = N - (i + 1) := by omega
      rw [hsub, add_comm 1 i]
    have hu2 : u 2 = ∑ j ∈ Finset.range (N + 1),
        (((j : ℝ) * ((j : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) * w j := by
      have hb := seqDiff_binomial (N - 2) u 2
      have hN_succ : N - 2 + 1 = N - 1 := by omega
      have hN_succ2 : N - 1 + 1 = N := by omega
      rw [hN_succ] at hb
      rw [hb]
      rw [Finset.sum_range_succ' (fun j => (((j : ℝ) * ((j : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) * w j) N]
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
      have hrange : Finset.range N = Finset.range ((N - 1) + 1) := by rw [hN_succ2]
      conv_rhs =>
        rw [hrange, Finset.sum_range_succ']
      have hzero : ((((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) *
          w (0 + 1) = 0 := by norm_num
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiN : i < N - 1 := Finset.mem_range.mp hi
      have hch1 : (i + 2) * N.choose (i + 2) = N * (N - 1).choose (i + 1) := by
        have h := Nat.choose_mul (n := N) (k := i + 2) (s := 1) (by omega)
        simp only [Nat.choose_one_right] at h
        rw [show i + 2 - 1 = i + 1 by omega] at h
        linarith
      have hch2 : (i + 1) * (N - 1).choose (i + 1) = (N - 1) * (N - 2).choose i := by
        have h := Nat.choose_mul (n := N - 1) (k := i + 1) (s := 1) (by omega)
        simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h
        have hN12 : N - 1 - 1 = N - 2 := by omega
        rw [hN12] at h
        linarith
      have hchR : ((i + 2 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) * (N.choose (i + 2) : ℝ) =
          (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((N - 2).choose i : ℝ) := by
        have : (i + 2) * (i + 1) * N.choose (i + 2) = N * (N - 1) * (N - 2).choose i := by
          calc (i + 2) * (i + 1) * N.choose (i + 2)
              = (i + 1) * ((i + 2) * N.choose (i + 2)) := by ring
            _ = (i + 1) * (N * (N - 1).choose (i + 1)) := by rw [hch1]
            _ = N * ((i + 1) * (N - 1).choose (i + 1)) := by ring
            _ = N * ((N - 1) * (N - 2).choose i) := by rw [hch2]
            _ = N * (N - 1) * (N - 2).choose i := by ring
        exact_mod_cast this
      have hN_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [hN_cast] at hchR
      have heq_coef : (((i + 2 : ℕ) : ℝ) * (((i + 2 : ℕ) : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) *
          (N.choose (i + 2) : ℝ) = ((N - 2).choose i : ℝ) := by
        have hi2 : (((i + 2 : ℕ) : ℝ) - 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hi2]
        field_simp [hN0, hN1]
        linarith
      simp only [w]
      rw [← mul_assoc, heq_coef]
      have hsub : N - 2 - i = N - (i + 2) := by omega
      have hadd : 2 + i = i + 2 := by omega
      rw [hsub, hadd]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N + 1))
      (fun j => ((j : ℝ) / (N : ℝ)) * Real.sqrt (w j)) (fun j => Real.sqrt (w j))
    have hlhs : ∑ j ∈ Finset.range (N + 1), (((j : ℝ) / (N : ℝ)) * Real.sqrt (w j)) * Real.sqrt (w j) = u 1 := by
      rw [hu1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, Real.mul_self_sqrt (hw_nonneg j)]
    have hrhs2 : ∑ j ∈ Finset.range (N + 1), Real.sqrt (w j) ^ 2 = u 0 := by
      rw [hu0]
      refine Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hw_nonneg j)
    have hrhs1 : ∑ j ∈ Finset.range (N + 1), (((j : ℝ) / (N : ℝ)) * Real.sqrt (w j)) ^ 2 ≤
        u 2 + u 0 / ((N : ℝ) - 1) := by
      have hsum_eq : ∑ j ∈ Finset.range (N + 1), (((j : ℝ) / (N : ℝ)) * Real.sqrt (w j)) ^ 2 =
          ∑ j ∈ Finset.range (N + 1), ((j : ℝ) / (N : ℝ)) ^ 2 * w j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, Real.sq_sqrt (hw_nonneg j)]
      rw [hsum_eq, hu2, hu0, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hcoef : ((j : ℝ) / (N : ℝ)) ^ 2 ≤
          (((j : ℝ) * ((j : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) + 1 / ((N : ℝ) - 1) := by
        rw [div_pow, div_add_div _ _ (mul_ne_zero hN0 hN1) hN1]
        have hpos_den : 0 < (N : ℝ) ^ 2 * ((N : ℝ) - 1) := by positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpos_rem : (0 : ℝ) ≤ (N : ℝ) * ((N : ℝ) - 1) * (((N : ℝ) - j) * (N : ℝ) + (j : ℝ) ^ 2) := by
          have hNj : 0 ≤ (N : ℝ) - (j : ℝ) := sub_nonneg.mpr hjN
          positivity
        linarith
      calc ((j : ℝ) / (N : ℝ)) ^ 2 * w j
          ≤ ((((j : ℝ) * ((j : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) + 1 / ((N : ℝ) - 1)) * w j :=
            mul_le_mul_of_nonneg_right hcoef (hw_nonneg j)
        _ = (((j : ℝ) * ((j : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) * w j + w j / ((N : ℝ) - 1) := by
            ring
    rw [hlhs, hrhs2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hrhs1 (le_of_lt (hu_pos 0)))
  by_contra hlt
  push Not at hlt
  have hlt' : u 2 * u 0 < u 1 ^ 2 := by simpa [u, mul_comm] using hlt
  have hdiff : 0 < u 1 ^ 2 - u 2 * u 0 := sub_pos.mpr hlt'
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < (u 1 ^ 2 - u 2 * u 0) / (u 0 ^ 2 + 1) by positivity)
  have hN2 : 2 ≤ N + 2 := by omega
  have hb := hN_bound (N + 2) hN2
  have hN_ge : (N : ℝ) + 1 ≤ ((N + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have h1 : u 0 ^ 2 / (((N + 2 : ℕ) : ℝ) - 1) ≤ u 0 ^ 2 / ((N : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hN_ge
  have h2 : u 0 ^ 2 / ((N : ℝ) + 1) < u 1 ^ 2 - u 2 * u 0 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hN
    rw [div_lt_iff₀ (by positivity)]
    have hpos_u0 : 0 ≤ u 0 ^ 2 := sq_nonneg _
    nlinarith
  have hu2_expand : (u 2 + u 0 / (((N + 2 : ℕ) : ℝ) - 1)) * u 0 =
      u 2 * u 0 + u 0 ^ 2 / (((N + 2 : ℕ) : ℝ) - 1) := by ring
  rw [hu2_expand] at hb
  have hfinal : u 1 ^ 2 < u 1 ^ 2 := by linarith
  exact lt_irrefl _ hfinal

lemma antitoneOn_of_midpoint_convex_bddAbove {M : ℝ → ℝ}
    (hmid : ∀ x h : ℝ, 0 < x → 0 < h → 2 * M (x + h) ≤ M x + M (x + 2 * h))
    {B : ℝ} (hbdd : ∀ x : ℝ, 3 ≤ x → M x ≤ B) : AntitoneOn M (Set.Ioi 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact le_rfl
  by_contra hlt
  push Not at hlt
  have hdiff_pos : 0 < M b - M a := sub_pos.mpr hlt
  have hh_pos : 0 < b - a := sub_pos.mpr hab_lt
  have ha_pos : 0 < a := ha
  have hdiff_step : ∀ k : ℕ, M b - M a ≤ M (a + ((k + 1 : ℕ) : ℝ) * (b - a)) - M (a + (k : ℝ) * (b - a)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos_x : 0 < a + (k : ℝ) * (b - a) := by positivity
      have hm := hmid (a + (k : ℝ) * (b - a)) (b - a) hpos_x hh_pos
      have ha1 : a + (k : ℝ) * (b - a) + (b - a) = a + ((k + 1 : ℕ) : ℝ) * (b - a) := by
        push_cast; ring
      have ha2 : a + (k : ℝ) * (b - a) + 2 * (b - a) = a + ((k + 2 : ℕ) : ℝ) * (b - a) := by
        push_cast; ring
      rw [ha1, ha2] at hm
      have hk12 : k + 1 + 1 = k + 2 := rfl
      rw [hk12]
      linarith
  have hstep : ∀ k : ℕ, M a + (k : ℝ) * (M b - M a) ≤ M (a + (k : ℝ) * (b - a)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := hdiff_step k
      push_cast at hd ⊢
      linarith
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt ((3 - a) / (b - a))
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt ((B - M a) / (M b - M a))
  let k := max k₁ k₂
  have hk1_le : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left k₁ k₂
  have hk2_le : (k₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right k₁ k₂
  have hx_ge : 3 ≤ a + (k : ℝ) * (b - a) := by
    have h1 : (3 - a) / (b - a) < (k : ℝ) := lt_of_lt_of_le hk₁ hk1_le
    rw [div_lt_iff₀ hh_pos] at h1
    linarith
  have hm_gt : B < M a + (k : ℝ) * (M b - M a) := by
    have h2 : (B - M a) / (M b - M a) < (k : ℝ) := lt_of_lt_of_le hk₂ hk2_le
    rw [div_lt_iff₀ hdiff_pos] at h2
    linarith
  have hM_le : M (a + (k : ℝ) * (b - a)) ≤ B := hbdd _ hx_ge
  linarith [hstep k]

end Helpers

end OMA.P_mo_262444

section Solution

open OMA.S_mo_262444 OMA.P_mo_262444 Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_262444.main := by
  intro q hq0 hq1 a f θ hf hSf hper hdom hSg
  have ha_ne : ∃ n : ℕ, a n ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum0 : HasSum (fun _ : ℕ => (0 : ℝ)) (f 1) := by
      simpa [hall] using hf 1 zero_lt_one
    have hf1_0 : f 1 = 0 := hsum0.unique hasSum_zero
    have hf1_pos : 0 < f 1 := by simpa using hSf 0 1 zero_lt_one
    linarith
  let N := Nat.find ha_ne
  have haN_ne : a N ≠ 0 := Nat.find_spec ha_ne
  have ha_lt : ∀ n : ℕ, n < N → a n = 0 := fun n hn => by
    by_contra hne
    exact Nat.find_min ha_ne hn hne
  have hsum1 : HasSum (fun n : ℕ => a n * q ^ (n + 1)) (f 1) := by
    simpa using hf 1 zero_lt_one
  obtain ⟨M₀, hM₀_pos, hM₀⟩ : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ n : ℕ, |a n * q ^ (n + 1)| ≤ M₀ := by
    obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp hsum1 (1 / 2) (by norm_num)
    let K : ℕ := s₀.sup id
    let M₀ := max 1 (Finset.sup' (Finset.range (K + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
        (fun n => |a n * q ^ (n + 1)|))
    refine ⟨M₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n => ?_⟩
    by_cases hn : n ∈ s₀
    · have hle : n ≤ K := Finset.le_sup (f := id) hn
      exact le_trans (Finset.le_sup' (fun m => |a m * q ^ (m + 1)|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))) (le_max_right _ _)
    · have h1 := hs₀ s₀ Subset.rfl
      have h2 := hs₀ (insert n s₀) (Finset.subset_insert n s₀)
      rw [Finset.sum_insert hn] at h2
      rw [Real.dist_eq] at h1 h2
      have h3 : |a n * q ^ (n + 1)| < 1 := by
        let S₀ := ∑ x ∈ s₀, a x * q ^ (x + 1)
        have h1' : |S₀ - f 1| < 1 / 2 := h1
        have h2' : |a n * q ^ (n + 1) + S₀ - f 1| < 1 / 2 := h2
        calc |a n * q ^ (n + 1)|
            = |(a n * q ^ (n + 1) + S₀ - f 1) - (S₀ - f 1)| := by ring_nf
          _ ≤ |a n * q ^ (n + 1) + S₀ - f 1| + |S₀ - f 1| := abs_sub _ _
          _ < 1 / 2 + 1 / 2 := add_lt_add h2' h1'
          _ = 1 := by norm_num
      exact le_trans h3.le (le_max_left _ _)
  let C₁ : ℝ := M₀ * (q ^ (-(N : ℤ) - 1)) / (1 - q)
  have hC₁_nonneg : 0 ≤ C₁ := by
    have : 0 < 1 - q := sub_pos.mpr hq1
    have : 0 < q ^ (-(N : ℤ) - 1) := zpow_pos hq0 _
    positivity
  have hf_asymp : ∀ y : ℝ, 2 ≤ y →
      |f y / (q ^ y) ^ (N + 1) - a N| ≤ C₁ * q ^ (y - 1) := by
    intro y hy2
    have hy0 : 0 < y := by linarith
    have hq_y_pos : 0 < q ^ y := Real.rpow_pos_of_pos hq0 y
    have hq_y_lt1 : q ^ y < 1 := Real.rpow_lt_one hq0.le hq1 hy0
    have hq_y1_pos : 0 < q ^ (y - 1) := Real.rpow_pos_of_pos hq0 (y - 1)
    have hq_y1_le : q ^ (y - 1) ≤ q := by
      calc q ^ (y - 1) ≤ q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by linarith)
        _ = q := Real.rpow_one q
    have hden_ne : (q ^ y) ^ (N + 1) ≠ 0 := pow_ne_zero _ hq_y_pos.ne'
    have hsum_y := hf y hy0
    have hsum_div : HasSum (fun n : ℕ => a n * (q ^ y) ^ (n + 1) / (q ^ y) ^ (N + 1))
        (f y / (q ^ y) ^ (N + 1)) := hsum_y.div_const _
    have hsum_shift : HasSum (fun k : ℕ => a (N + k) * (q ^ y) ^ k) (f y / (q ^ y) ^ (N + 1)) := by
      have h_eq : ∀ n : ℕ, n < N → a n * (q ^ y) ^ (n + 1) / (q ^ y) ^ (N + 1) = 0 := fun n hn => by
        simp [ha_lt n hn]
      rw [← hasSum_nat_add_iff' N] at hsum_div
      have h_sub_zero : ∑ x ∈ Finset.range N, a x * (q ^ y) ^ (x + 1) / (q ^ y) ^ (N + 1) = 0 :=
        Finset.sum_eq_zero fun n hn => h_eq n (Finset.mem_range.mp hn)
      rw [h_sub_zero, sub_zero] at hsum_div
      refine hsum_div.congr_fun fun k => ?_
      have hexp : (q ^ y) ^ (k + N + 1) = (q ^ y) ^ k * (q ^ y) ^ (N + 1) := by
        rw [show k + N + 1 = k + (N + 1) from Nat.add_assoc k N 1, pow_add]
      rw [add_comm N k, hexp, ← mul_assoc, mul_div_cancel_right₀ _ hden_ne]
    rw [← hasSum_nat_add_iff' 1] at hsum_shift
    simp only [Finset.sum_range_one, add_zero, pow_zero, mul_one] at hsum_shift
    have hterm_bound : ∀ k : ℕ,
        |a (N + (k + 1)) * (q ^ y) ^ (k + 1)| ≤ (M₀ * q ^ (-(N : ℤ) - 1) * q ^ (y - 1)) * (q ^ (y - 1)) ^ k := by
      intro k
      have h1 : |a (N + (k + 1)) * (q ^ y) ^ (k + 1)| =
          |a (N + (k + 1)) * q ^ (N + (k + 1) + 1)| * (q ^ (-(N : ℤ) - 1) * (q ^ (y - 1)) ^ (k + 1)) := by
        have hq_eq : (q ^ y) ^ (k + 1) =
            q ^ (N + (k + 1) + 1) * (q ^ (-(N : ℤ) - 1) * (q ^ (y - 1)) ^ (k + 1)) := by
          rw [← Real.rpow_natCast (q ^ y) (k + 1), ← Real.rpow_mul hq0.le,
            ← Real.rpow_natCast q (N + (k + 1) + 1), ← Real.rpow_intCast q (-(N : ℤ) - 1),
            ← Real.rpow_natCast (q ^ (y - 1)) (k + 1), ← Real.rpow_mul hq0.le,
            ← Real.rpow_add hq0, ← Real.rpow_add hq0]
          congr 1
          push_cast
          ring
        rw [hq_eq, ← mul_assoc, abs_mul, abs_of_pos (mul_pos (zpow_pos hq0 _) (pow_pos hq_y1_pos _))]
      rw [h1]
      calc |a (N + (k + 1)) * q ^ (N + (k + 1) + 1)| * (q ^ (-(N : ℤ) - 1) * (q ^ (y - 1)) ^ (k + 1))
          ≤ M₀ * (q ^ (-(N : ℤ) - 1) * (q ^ (y - 1)) ^ (k + 1)) := by
            gcongr
            exact hM₀ _
        _ = (M₀ * q ^ (-(N : ℤ) - 1) * q ^ (y - 1)) * (q ^ (y - 1)) ^ k := by
            rw [pow_succ']
            ring
    have hgeom : HasSum (fun k : ℕ => (M₀ * q ^ (-(N : ℤ) - 1) * q ^ (y - 1)) * (q ^ (y - 1)) ^ k)
        ((M₀ * q ^ (-(N : ℤ) - 1) * q ^ (y - 1)) / (1 - q ^ (y - 1))) :=
      (hasSum_geometric_of_lt_one hq_y1_pos.le (lt_of_le_of_lt hq_y1_le hq1)).mul_left _
    have hnorm_le : |f y / (q ^ y) ^ (N + 1) - a N| ≤
        (M₀ * q ^ (-(N : ℤ) - 1) * q ^ (y - 1)) / (1 - q ^ (y - 1)) := by
      have hsummable_tail : Summable (fun k : ℕ => |a (N + (k + 1)) * (q ^ y) ^ (k + 1)|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_bound hgeom.summable
      have hsummable_norm : Summable (fun k : ℕ => ‖a (N + (k + 1)) * (q ^ y) ^ (k + 1)‖) := by
        simpa only [Real.norm_eq_abs] using hsummable_tail
      calc |f y / (q ^ y) ^ (N + 1) - a N|
          ≤ ∑' k : ℕ, |a (N + (k + 1)) * (q ^ y) ^ (k + 1)| := by
            rw [← hsum_shift.tsum_eq]
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsummable_norm
        _ ≤ ∑' k : ℕ, (M₀ * q ^ (-(N : ℤ) - 1) * q ^ (y - 1)) * (q ^ (y - 1)) ^ k := by
            exact hsummable_tail.tsum_le_tsum hterm_bound hgeom.summable
        _ = (M₀ * q ^ (-(N : ℤ) - 1) * q ^ (y - 1)) / (1 - q ^ (y - 1)) := hgeom.tsum_eq
    have hdiv_le : (M₀ * q ^ (-(N : ℤ) - 1) * q ^ (y - 1)) / (1 - q ^ (y - 1)) ≤ C₁ * q ^ (y - 1) := by
      have hnum_nonneg : 0 ≤ M₀ * q ^ (-(N : ℤ) - 1) * q ^ (y - 1) := by
        have := zpow_pos hq0 (-(N : ℤ) - 1)
        positivity
      have hden_le : 1 - q ≤ 1 - q ^ (y - 1) := by linarith
      calc (M₀ * q ^ (-(N : ℤ) - 1) * q ^ (y - 1)) / (1 - q ^ (y - 1))
          ≤ (M₀ * q ^ (-(N : ℤ) - 1) * q ^ (y - 1)) / (1 - q) :=
            div_le_div_of_nonneg_left hnum_nonneg (sub_pos.mpr hq1) hden_le
        _ = C₁ * q ^ (y - 1) := by simp [C₁]; ring
    exact hnorm_le.trans hdiv_le
  have htend_f : Tendsto (fun y : ℝ => f y / (q ^ y) ^ (N + 1)) atTop (𝓝 (a N)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend_pow : Tendsto (fun y : ℝ => C₁ * q ^ (y - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => q ^ (y - 1)) atTop (𝓝 0) :=
        (tendsto_rpow_atTop_of_base_lt_one q (by linarith) hq1).comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
      simpa using h1.const_mul C₁
    rw [Metric.tendsto_atTop] at htend_pow
    obtain ⟨Y, hY⟩ := htend_pow ε hε
    refine ⟨max 2 Y, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have hy2 : 2 ≤ y := le_trans (le_max_left _ _) hy
    have hyY : Y ≤ y := le_trans (le_max_right _ _) hy
    have h1 := hf_asymp y hy2
    have h2 := hY y hyY
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC₁_nonneg (Real.rpow_pos_of_pos hq0 _).le)] at h2
    exact lt_of_le_of_lt h1 h2
  have haN_pos : 0 < a N := by
    have hnonneg : 0 ≤ a N := by
      refine ge_of_tendsto htend_f ?_
      filter_upwards [eventually_gt_atTop 0] with y hy
      have hf_pos : 0 < f y := by simpa using hSf 0 y hy
      have hq_pos : 0 < (q ^ y) ^ (N + 1) := pow_pos (Real.rpow_pos_of_pos hq0 y) _
      exact div_nonneg hf_pos.le hq_pos.le
    exact lt_of_le_of_ne hnonneg haN_ne.symm
  have hθ_lb : ∀ x : ℝ, -1 < θ x := by
    intro x
    let n : ℤ := Int.ceil (-x)
    have hper_n : θ x = θ (x + n) := by
      have h := hper.int_mul n x
      simpa using h.symm
    have hpos_shift : 0 < x + (n : ℝ) ∨ (0 : ℝ) = x + (n : ℝ) := by
      have hceil : -x ≤ (n : ℝ) := Int.le_ceil (-x)
      exact lt_or_eq_of_le (by linarith)
    rcases hpos_shift with hpos | h0
    · have hle1 : x + (n : ℝ) ≤ 1 := by
        have hceil1 : (n : ℝ) < -x + 1 := Int.ceil_lt_add_one (-x)
        linarith
      have hdom' := hdom (x + n) hpos
      rw [← hper_n] at hdom'
      linarith
    · have hper1 : θ (x + n + 1) = θ x := by
        rw [hper (x + n)]
        exact hper_n.symm
      have hpos1 : 0 < x + (n : ℝ) + 1 := by linarith
      have hdom' := hdom (x + n + 1) hpos1
      rw [hper1, ← h0, zero_add] at hdom'
      linarith
  let α : ℝ := -Real.log q
  have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hq0 hq1)
  let β : ℝ := ((N : ℝ) + 1) * α
  have hβ_pos : 0 < β := by positivity
  have hexp_eq : ∀ y : ℝ, Real.exp (-β * y) = (q ^ y) ^ (N + 1) := by
    intro y
    rw [← Real.rpow_natCast (q ^ y) (N + 1), Real.rpow_def_of_pos hq0,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    simp only [β, α]
    push_cast
    ring
  let M : ℝ → ℝ := fun x => Real.log (f (x + θ x)) + β * x
  have hM_mid : ∀ x h : ℝ, 0 < x → 0 < h → 2 * M (x + h) ≤ M x + M (x + 2 * h) := by
    intro x h hx hh
    have hsq := strictCM_sq_le_mul hSg hx hh
    have hg0 : 0 < f (x + θ x) := by simpa using hSg 0 x hx
    have hg1 : 0 < f (x + h + θ (x + h)) := by simpa using hSg 0 (x + h) (by linarith)
    have hg2 : 0 < f (x + 2 * h + θ (x + 2 * h)) := by simpa using hSg 0 (x + 2 * h) (by linarith)
    have hlog := Real.log_le_log (pow_pos hg1 2) hsq
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul hg0.ne' hg2.ne'] at hlog
    simp only [M]
    linarith
  have hM_bdd : ∃ B : ℝ, ∀ y : ℝ, 3 ≤ y → M y ≤ B := by
    refine ⟨Real.log (a N + C₁ + 1) + β, fun y hy3 => ?_⟩
    have hy0 : 0 < y := by linarith
    have hyθ_ge2 : 2 ≤ y + θ y := by linarith [hθ_lb y]
    have hyθ_pos : 0 < y + θ y := hdom y hy0
    have hasymp := hf_asymp (y + θ y) hyθ_ge2
    have hq_pow_le1 : q ^ (y + θ y - 1) ≤ 1 :=
      Real.rpow_le_one hq0.le hq1.le (by linarith)
    have hf_div_le : f (y + θ y) / (q ^ (y + θ y)) ^ (N + 1) ≤ a N + C₁ + 1 := by
      have h1 := (abs_sub_le_iff.mp hasymp).1
      have h2 : C₁ * q ^ (y + θ y - 1) ≤ C₁ := by
        simpa using mul_le_mul_of_nonneg_left hq_pow_le1 hC₁_nonneg
      linarith
    have hpow_eq : (q ^ (y + θ y)) ^ (N + 1) = (q ^ y) ^ (N + 1) * Real.exp (-β * θ y) := by
      rw [← hexp_eq (y + θ y), ← hexp_eq y, ← Real.exp_add]
      congr 1
      ring
    have hexp_θ_le : Real.exp (-β * θ y) ≤ Real.exp β := by
      rw [Real.exp_le_exp]
      nlinarith [hθ_lb y, hβ_pos]
    have hg_pos : 0 < f (y + θ y) := by simpa using hSg 0 y hy0
    have hg_le : f (y + θ y) / Real.exp (-β * y) ≤ (a N + C₁ + 1) * Real.exp β := by
      rw [hexp_eq y]
      have hdiv_pos : 0 < (q ^ y) ^ (N + 1) := pow_pos (Real.rpow_pos_of_pos hq0 y) _
      calc f (y + θ y) / (q ^ y) ^ (N + 1)
          = (f (y + θ y) / (q ^ (y + θ y)) ^ (N + 1)) * Real.exp (-β * θ y) := by
            rw [hpow_eq, div_mul_eq_div_mul_one_div]
            field_simp [hdiv_pos.ne', (Real.exp_pos (-β * θ y)).ne']
        _ ≤ (a N + C₁ + 1) * Real.exp β := by
            apply mul_le_mul hf_div_le hexp_θ_le (Real.exp_pos _).le
            linarith [haN_pos, hC₁_nonneg]
    have hM_eq : M y = Real.log (f (y + θ y) / Real.exp (-β * y)) := by
      rw [Real.log_div hg_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      simp only [M]
      ring
    rw [hM_eq]
    calc Real.log (f (y + θ y) / Real.exp (-β * y))
        ≤ Real.log ((a N + C₁ + 1) * Real.exp β) :=
          Real.log_le_log (div_pos hg_pos (Real.exp_pos _)) hg_le
      _ = Real.log (a N + C₁ + 1) + β := by
          rw [Real.log_mul (by linarith [haN_pos, hC₁_nonneg]) (Real.exp_pos β).ne', Real.log_exp]
  obtain ⟨B, hB⟩ := hM_bdd
  have hM_anti : AntitoneOn M (Set.Ioi 0) := antitoneOn_of_midpoint_convex_bddAbove hM_mid hB
  have hM_lim : ∀ x : ℝ, 0 < x →
      Tendsto (fun k : ℕ => M (x + k)) atTop (𝓝 (Real.log (a N) - β * θ x)) := by
    intro x hx
    have hdiv_tend : Tendsto (fun k : ℕ => f (x + k + θ (x + k)) / Real.exp (-β * (x + k)))
        atTop (𝓝 (a N * Real.exp (-β * θ x))) := by
      have harg_tend : Tendsto (fun k : ℕ => x + (k : ℝ) + θ x) atTop atTop := by
        refine tendsto_atTop_add_const_right _ (θ x) ?_
        exact tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop
      have hf_comp : Tendsto (fun k : ℕ => f (x + (k : ℝ) + θ x) / (q ^ (x + (k : ℝ) + θ x)) ^ (N + 1))
          atTop (𝓝 (a N)) := htend_f.comp harg_tend
      have hmul := hf_comp.mul_const (Real.exp (-β * θ x))
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k _
      have hper_k : θ (x + (k : ℝ)) = θ x := by
        have h := hper.nat_mul k x
        simpa [add_comm] using h
      rw [hper_k, ← hexp_eq (x + k + θ x)]
      have hexp_sum : Real.exp (-β * (x + k + θ x)) =
          Real.exp (-β * (x + k)) * Real.exp (-β * θ x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_sum]
      field_simp [(Real.exp_pos (-β * (x + k))).ne', (Real.exp_pos (-β * θ x)).ne']
    have hlog_tend : Tendsto (fun k : ℕ => Real.log (f (x + k + θ (x + k)) / Real.exp (-β * (x + k))))
        atTop (𝓝 (Real.log (a N * Real.exp (-β * θ x)))) :=
      (Real.continuousAt_log (mul_pos haN_pos (Real.exp_pos _)).ne').tendsto.comp hdiv_tend
    have hlim_eq : Real.log (a N * Real.exp (-β * θ x)) = Real.log (a N) - β * θ x := by
      rw [Real.log_mul haN_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hlim_eq] at hlog_tend
    refine hlog_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    have hk_pos : 0 < x + (k : ℝ) := by positivity
    have hg_pos : 0 < f (x + (k : ℝ) + θ (x + (k : ℝ))) := by simpa using hSg 0 (x + k) hk_pos
    rw [Real.log_div hg_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    simp only [M]
    ring
  have hθ_pos_const : ∀ x y : ℝ, 0 < x → 0 < y → θ x = θ y := by
    suffices hle : ∀ x y : ℝ, 0 < x → x < y → θ x = θ y by
      intro x y hx hy
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact hle x y hx hxy
      · rfl
      · exact (hle y x hy hyx).symm
    intro x y hx hxy
    obtain ⟨m, hm⟩ := exists_nat_gt (y - x)
    have hm_gt : y < x + (m : ℝ) := by linarith
    have hlim_x := hM_lim x hx
    have hlim_y := hM_lim y (lt_trans hx hxy)
    have hlim_xm : Tendsto (fun k : ℕ => M (x + ((k + m : ℕ) : ℝ))) atTop (𝓝 (Real.log (a N) - β * θ x)) := by
      have hshift : Tendsto (fun k : ℕ => k + m) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => le_trans hk (Nat.le_add_right k m)⟩
      exact hlim_x.comp hshift
    have hle1 : Real.log (a N) - β * θ x ≤ Real.log (a N) - β * θ y := by
      refine le_of_tendsto_of_tendsto hlim_xm hlim_y ?_
      filter_upwards [eventually_ge_atTop 1] with k _
      have hyk_pos : 0 < y + (k : ℝ) := by
        have hy : 0 < y := lt_trans hx hxy
        positivity
      have hxmk_le : y + (k : ℝ) ≤ x + ((k + m : ℕ) : ℝ) := by push_cast; linarith
      exact hM_anti hyk_pos (lt_of_lt_of_le hyk_pos hxmk_le) hxmk_le
    have hle2 : Real.log (a N) - β * θ y ≤ Real.log (a N) - β * θ x := by
      refine le_of_tendsto_of_tendsto hlim_y hlim_x ?_
      filter_upwards [eventually_ge_atTop 1] with k _
      have hxk_pos : 0 < x + (k : ℝ) := by positivity
      have hxk_le : x + (k : ℝ) ≤ y + (k : ℝ) := by linarith
      exact hM_anti hxk_pos (lt_of_lt_of_le hxk_pos hxk_le) hxk_le
    have hmul_eq : β * θ x = β * θ y := by linarith
    exact mul_left_cancel₀ hβ_pos.ne' hmul_eq
  refine ⟨θ 1, fun x => ?_⟩
  let n : ℤ := Int.ceil (1 - x)
  have hper_n : θ x = θ (x + n) := by
    have h := hper.int_mul n x
    simpa using h.symm
  have hpos_xn : 0 < x + (n : ℝ) := by
    have := Int.le_ceil (1 - x)
    linarith
  rw [hper_n]
  exact hθ_pos_const (x + n) 1 hpos_xn zero_lt_one

end Solution
