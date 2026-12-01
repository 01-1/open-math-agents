import OMAStatements.S_mo_154739

open OMA.S_mo_154739
open Complex Filter Topology Set

namespace OMA.P_mo_154739

/-- The non-principal Dirichlet character mod 3 with values in `ℂ`. -/
private def chi3 (n : ℕ) : ℂ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

private lemma chi3_zero : chi3 0 = 0 := by simp [chi3]
private lemma chi3_one : chi3 1 = 1 := by simp [chi3]

private lemma chi3_mul (a b : ℕ) : chi3 (a * b) = chi3 a * chi3 b := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  unfold chi3
  rw [Nat.mul_mod]
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp [ha, hb]

private lemma norm_chi3_le (n : ℕ) : ‖chi3 n‖ ≤ 1 := by
  unfold chi3
  split_ifs <;> norm_num

private lemma chi3_sq_of_prime_ge_five {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    chi3 p * chi3 p = 1 := by
  have hndiv : ¬ 3 ∣ p := by
    intro h3
    rcases hp.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h | h <;> simp [chi3, h]

private lemma norm_chi3_of_prime_ge_five {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ‖chi3 p‖ = 1 := by
  have hndiv : ¬ 3 ∣ p := by
    intro h3
    rcases hp.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h | h <;> simp [chi3, h]

private lemma chi3_eq_neg_of_mod_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hne : q % 3 ≠ p % 3) :
    chi3 q = -chi3 p := by
  have hp3 : ¬ 3 ∣ p := fun h => by rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have hq3 : ¬ 3 ∣ q := fun h => by rcases hq.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have hpm : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hqm : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hpm with h1 | h1 <;> rcases hqm with h2 | h2
  · exact absurd (h2.trans h1.symm) hne
  · simp [chi3, h1, h2]
  · simp [chi3, h1, h2]
  · exact absurd (h2.trans h1.symm) hne

private lemma norm_nat_cpow {n : ℕ} (hn : 0 < n) (w : ℂ) :
    ‖(n : ℂ) ^ w‖ = (n : ℝ) ^ w.re := by
  have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := by simp
  rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]

/-- The completely multiplicative function `n ↦ χ₃(n) n^(-s)`. -/
private noncomputable def dirTerm (s : ℂ) : ℕ →*₀ ℂ where
  toFun n := chi3 n * (n : ℂ) ^ (-s)
  map_zero' := by simp [chi3_zero]
  map_one' := by simp [chi3_one]
  map_mul' a b := by
    have ha : (a : ℂ) = ((a : ℝ) : ℂ) := by simp
    have hb : (b : ℂ) = ((b : ℝ) : ℂ) := by simp
    rw [chi3_mul, Nat.cast_mul, ha, hb,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
    ring

/-- Telescoping summability of `a_k^(-σ) - b_k^(-σ)` when `1 ≤ a_0 ≤ b_0 ≤ a_1 ≤ b_1 ≤ ...`. -/
private lemma summable_rpow_sub_interleaved {a b : ℕ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (ha1 : 1 ≤ a 0) (hab : ∀ k, a k ≤ b k) (hba : ∀ k, b k ≤ a (k + 1)) :
    Summable (fun k => (a k) ^ (-σ) - (b k) ^ (-σ)) ∧
      ∑' k, ((a k) ^ (-σ) - (b k) ^ (-σ)) ≤ (a 0) ^ (-σ) := by
  have ha_ge1 : ∀ k, 1 ≤ a k := by
    intro k
    induction k with
    | zero => exact ha1
    | succ k ih => exact ih.trans ((hab k).trans (hba k))
  have hnonneg : ∀ k, 0 ≤ (a k) ^ (-σ) - (b k) ^ (-σ) := by
    intro k
    have ha0 : 0 < a k := lt_of_lt_of_le zero_lt_one (ha_ge1 k)
    have hle : (b k) ^ (-σ) ≤ (a k) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos ha0 (hab k) (neg_nonpos.mpr hσ.le)
    linarith
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, ((a k) ^ (-σ) - (b k) ^ (-σ)) ≤
      (a 0) ^ (-σ) - (a K) ^ (-σ) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hb0 : 0 < b K := lt_of_lt_of_le zero_lt_one ((ha_ge1 K).trans (hab K))
      have hle : (a (K + 1)) ^ (-σ) ≤ (b K) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hb0 (hba K) (neg_nonpos.mpr hσ.le)
      linarith
  have hbound : ∀ K : ℕ, ∑ k ∈ Finset.range K, ((a k) ^ (-σ) - (b k) ^ (-σ)) ≤ (a 0) ^ (-σ) := by
    intro K
    have haK : 0 ≤ (a K) ^ (-σ) := Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one (ha_ge1 K)).le _
    linarith [hpart K]
  have hsumm : Summable (fun k => (a k) ^ (-σ) - (b k) ^ (-σ)) :=
    summable_of_sum_range_le hnonneg hbound
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hbound⟩

/-- Integral bound `‖a^(-w) - b^(-w)‖ ≤ (‖w‖ / σ) * (a^(-σ) - b^(-σ))` for `1 ≤ a ≤ b` and `0 < σ ≤ w.re`. -/
private lemma norm_cpow_neg_sub_le {a b σ : ℝ} {w : ℂ}
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hσ : 0 < σ) (hw : σ ≤ w.re) :
    ‖(a : ℂ) ^ (-w) - (b : ℂ) ^ (-w)‖ ≤ (‖w‖ / σ) * (a ^ (-σ) - b ^ (-σ)) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-w)) ((-w) * (t : ℂ) ^ (-w - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have hslit : (t : ℂ) ∈ slitPlane := Or.inl (by simpa using ht0)
    have h1 : HasDerivAt (fun z : ℂ => z ^ (-w)) ((-w) * (t : ℂ) ^ (-w - 1)) (t : ℂ) :=
      (Complex.hasStrictDerivAt_cpow_const (c := -w) hslit).hasDerivAt
    exact h1.comp_ofReal
  have hcont : ContinuousOn (fun t : ℝ => (-w) * (t : ℂ) ^ (-w - 1)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.mul continuousOn_const ?_
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have hslit : (t : ℂ) ∈ slitPlane := Or.inl (by simpa using ht0)
    have hcp : ContinuousAt (fun z : ℂ => z ^ (-w - 1)) (t : ℂ) :=
      continuousAt_cpow_const hslit
    exact (hcp.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hint_eq : ∫ t in a..b, (-w) * (t : ℂ) ^ (-w - 1) = (b : ℂ) ^ (-w) - (a : ℂ) ^ (-w) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hnorm_eq : ‖(a : ℂ) ^ (-w) - (b : ℂ) ^ (-w)‖ = ‖∫ t in a..b, (-w) * (t : ℂ) ^ (-w - 1)‖ := by
    rw [hint_eq, norm_sub_rev]
  rw [hnorm_eq]
  have h1 : ‖∫ t in a..b, (-w) * (t : ℂ) ^ (-w - 1)‖ ≤
      ∫ t in a..b, ‖(-w) * (t : ℂ) ^ (-w - 1)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  have h2 : ∫ t in a..b, ‖(-w) * (t : ℂ) ^ (-w - 1)‖ ≤
      ∫ t in a..b, ‖w‖ * t ^ (-σ - 1) := by
    refine intervalIntegral.integral_mono_on hab hcont.norm.intervalIntegrable ?_ ?_
    · refine (ContinuousOn.mul continuousOn_const ?_).intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact fun t ht => (Real.continuousAt_rpow_const t (-σ - 1)
        (Or.inl (lt_of_lt_of_le ha0 ht.1).ne')).continuousWithinAt
    · intro t ht
      have ht1 : 1 ≤ t := ha1.trans ht.1
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (-w - 1).re ≤ -σ - 1 := by simp; linarith
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hre) (norm_nonneg _)
  have h3 : ∫ t in a..b, ‖w‖ * t ^ (-σ - 1) = (‖w‖ / σ) * (a ^ (-σ) - b ^ (-σ)) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow]
    · have hexp : -σ - 1 + 1 = -σ := by ring
      rw [hexp]
      field_simp [hσ.ne']
      ring
    · right
      refine ⟨by linarith, fun h0 => ?_⟩
      rw [Set.uIcc_of_le hab] at h0
      linarith [h0.1]
  linarith

/-- Remainder bound `‖-log(1 - z) - z - z^2 / 2‖ ≤ 2 * ‖z‖^3` for `‖z‖ ≤ 1/2`. -/
private lemma norm_neg_log_sub_quad_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖-Complex.log (1 - z) - z - z ^ 2 / 2‖ ≤ 2 * ‖z‖ ^ 3 := by
  let g : ℂ → ℂ := fun w => -Complex.log (1 - w) - w - w ^ 2 / 2
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ w ∈ Metric.closedBall (0 : ℂ) ‖z‖,
      HasDerivWithinAt g (w ^ 2 / (1 - w)) (Metric.closedBall (0 : ℂ) ‖z‖) w := by
    intro w hw
    have hwnorm : ‖w‖ ≤ 1 / 2 := (mem_closedBall_zero_iff.mp hw).trans hz
    have hre : 0 < (1 - w).re := by
      have h1 : w.re ≤ ‖w‖ := Complex.re_le_norm w
      simp only [sub_re, one_re]
      linarith
    have hslit : 1 - w ∈ slitPlane := Or.inl hre
    have hne : 1 - w ≠ 0 := Complex.slitPlane_ne_zero hslit
    have h1 : HasDerivAt (fun u : ℂ => 1 - u) (-1) w :=
      (hasDerivAt_id w).const_sub (1 : ℂ)
    have hlog : HasDerivAt (fun u : ℂ => Complex.log (1 - u)) ((-1) / (1 - w)) w :=
      h1.clog hslit
    have hpow : HasDerivAt (fun u : ℂ => u ^ 2 / 2) ((2 * w ^ (2 - 1)) / 2) w :=
      (hasDerivAt_pow 2 w).div_const 2
    have hfull : HasDerivAt g (-((-1) / (1 - w)) - 1 - (2 * w ^ (2 - 1)) / 2) w :=
      (hlog.neg.sub (hasDerivAt_id w)).sub hpow
    have hval : -((-1) / (1 - w)) - 1 - (2 * w ^ (2 - 1)) / 2 = w ^ 2 / (1 - w) := by
      field_simp [hne]
      ring
    rw [hval] at hfull
    exact hfull.hasDerivWithinAt
  have hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) ‖z‖, ‖w ^ 2 / (1 - w)‖ ≤ 2 * ‖z‖ ^ 2 := by
    intro w hw
    have hwz : ‖w‖ ≤ ‖z‖ := mem_closedBall_zero_iff.mp hw
    have hwnorm : ‖w‖ ≤ 1 / 2 := hwz.trans hz
    have h1w : (1 / 2 : ℝ) ≤ ‖1 - w‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one] at htri
      linarith
    have h1wpos : 0 < ‖1 - w‖ := lt_of_lt_of_le (by norm_num) h1w
    rw [norm_div, norm_pow]
    have hsq : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwz 2
    have hdiv : ‖w‖ ^ 2 / ‖1 - w‖ ≤ ‖z‖ ^ 2 / (1 / 2) := by
      calc ‖w‖ ^ 2 / ‖1 - w‖ ≤ ‖z‖ ^ 2 / ‖1 - w‖ :=
            div_le_div_of_nonneg_right hsq h1wpos.le
        _ ≤ ‖z‖ ^ 2 / (1 / 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) h1w
    linarith
  have hmvt : ‖g z - g 0‖ ≤ (2 * ‖z‖ ^ 2) * ‖z - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (convex_closedBall (0 : ℂ) ‖z‖) (Metric.mem_closedBall_self (norm_nonneg z))
      (mem_closedBall_zero_iff.mpr le_rfl)
  rw [hg0, sub_zero, sub_zero] at hmvt
  have hpow : 2 * ‖z‖ ^ 2 * ‖z‖ = 2 * ‖z‖ ^ 3 := by ring
  simpa [g, hpow] using hmvt

private lemma tsum_eq_tsum_pairs {f : ℕ → ℂ} (hf : Summable f) :
    ∑' n : ℕ, f n = ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) := by
  have he : Summable (fun k : ℕ => f (2 * k)) := hf.comp_injective (fun a b h => by omega)
  have ho : Summable (fun k : ℕ => f (2 * k + 1)) := hf.comp_injective (fun a b h => by omega)
  have hlim : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (2 * K), f n) atTop (𝓝 (∑' n, f n)) :=
    (hf.hasSum.tendsto_sum_nat).comp
      (tendsto_atTop_mono (fun K : ℕ => show K ≤ 2 * K by omega) tendsto_id)
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, (f (2 * k) + f (2 * k + 1)) =
      ∑ n ∈ Finset.range (2 * K), f n := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (K + 1) = 2 * K + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have hsum : Summable (fun k : ℕ => f (2 * k) + f (2 * k + 1)) := he.add ho
  have htend : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, (f (2 * k) + f (2 * k + 1)))
      atTop (𝓝 (∑' n, f n)) := by
    simpa [hpart] using hlim
  exact (tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend).symm

private lemma tsum_eq_tsum_triples {f : ℕ → ℂ} (hf : Summable f) :
    ∑' n : ℕ, f n = ∑' k : ℕ, (f (3 * k) + f (3 * k + 1) + f (3 * k + 2)) := by
  have h0 : Summable (fun k : ℕ => f (3 * k)) := hf.comp_injective (fun a b h => by omega)
  have h1 : Summable (fun k : ℕ => f (3 * k + 1)) := hf.comp_injective (fun a b h => by omega)
  have h2 : Summable (fun k : ℕ => f (3 * k + 2)) := hf.comp_injective (fun a b h => by omega)
  have hlim : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (3 * K), f n) atTop (𝓝 (∑' n, f n)) :=
    (hf.hasSum.tendsto_sum_nat).comp
      (tendsto_atTop_mono (fun K : ℕ => show K ≤ 3 * K by omega) tendsto_id)
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, (f (3 * k) + f (3 * k + 1) + f (3 * k + 2)) =
      ∑ n ∈ Finset.range (3 * K), f n := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, show 3 * (K + 1) = 3 * K + 3 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have hsum : Summable (fun k : ℕ => f (3 * k) + f (3 * k + 1) + f (3 * k + 2)) :=
    (h0.add h1).add h2
  have htend : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, (f (3 * k) + f (3 * k + 1) + f (3 * k + 2)))
      atTop (𝓝 (∑' n, f n)) := by
    simpa [hpart] using hlim
  exact (tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend).symm

private noncomputable def nthPrimeEquiv : ℕ ≃ Nat.Primes :=
  Equiv.ofBijective
    (fun n => ⟨Nat.nth Nat.Prime n, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n⟩)
    ⟨fun _ _ h => Nat.nth_injective Nat.infinite_setOfPred_prime (congrArg Subtype.val h),
     fun p => ⟨Nat.count Nat.Prime p.1, Subtype.ext (Nat.nth_count p.2)⟩⟩

private noncomputable abbrev pn (n : ℕ) : ℕ := Nat.nth Nat.Prime n

private lemma pn_prime (n : ℕ) : (pn n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

private lemma pn_mono : StrictMono pn :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma pn_ge_five {n : ℕ} (hn : 2 ≤ n) : 5 ≤ pn n := by
  have h2 : pn 2 = 5 := Nat.nth_prime_two_eq_five
  simpa [h2] using pn_mono.monotone hn

private lemma pn_ge_add_two (n : ℕ) : n + 2 ≤ pn n := by
  induction n with
  | zero => rw [show pn 0 = 2 from Nat.nth_prime_zero_eq_two]
  | succ k ih =>
    have hlt : pn k < pn (k + 1) := pn_mono (Nat.lt_succ_self k)
    omega

private def Uhalf : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re}

private lemma isOpen_Uhalf : IsOpen Uhalf :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma convex_Uhalf : Convex ℝ Uhalf := by
  intro x hx y hy a b ha hb hab
  change (1 / 2 : ℝ) < (a • x + b • y).re
  simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have hx' : (1 / 2 : ℝ) < x.re := hx
  have hy' : (1 / 2 : ℝ) < y.re := hy
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy'
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    nlinarith

private noncomputable def Lfun (s : ℂ) : ℂ :=
  ∑' k : ℕ, (((3 * k + 1 : ℕ) : ℂ) ^ (-s) - ((3 * k + 2 : ℕ) : ℂ) ^ (-s))

private noncomputable def Hfin (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, -Complex.log (1 - chi3 (pn n) * (pn n : ℂ) ^ (-s))

private noncomputable def Hpair (N : ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, (chi3 (pn (N + 2 * k)) * (pn (N + 2 * k) : ℂ) ^ (-s) +
    chi3 (pn (N + 2 * k + 1)) * (pn (N + 2 * k + 1) : ℂ) ^ (-s))

private noncomputable def Hsq (N : ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, (1 / 2 : ℂ) * ((pn (N + k) : ℂ) ^ (-2 * s))

private noncomputable def Hrem (N : ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, (-Complex.log (1 - chi3 (pn (N + k)) * (pn (N + k) : ℂ) ^ (-s)) -
    chi3 (pn (N + k)) * (pn (N + k) : ℂ) ^ (-s) -
    (1 / 2 : ℂ) * (pn (N + k) : ℂ) ^ (-2 * s))

private noncomputable def Hfun (N : ℕ) (s : ℂ) : ℂ :=
  Hfin N s + Hpair N s + Hsq N s + Hrem N s

private lemma diff_cpow_neg {c : ℕ} (hc : 0 < c) :
    Differentiable ℂ (fun s : ℂ => (c : ℂ) ^ (-s)) :=
  (differentiable_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr hc.ne'))

private lemma diff_cpow_neg2 {c : ℕ} (hc : 0 < c) :
    Differentiable ℂ (fun s : ℂ => (c : ℂ) ^ (-2 * s)) :=
  (differentiable_id.const_mul (-2 : ℂ)).const_cpow (Or.inl (Nat.cast_ne_zero.mpr hc.ne'))

private lemma norm_prime_term_lt_one (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖chi3 (pn n) * (pn n : ℂ) ^ (-s)‖ < 1 := by
  have hpos : (0 : ℝ) < (pn n : ℝ) := Nat.cast_pos.mpr (pn_prime n).pos
  have hge2 : (2 : ℝ) ≤ (pn n : ℝ) := by exact_mod_cast (pn_prime n).two_le
  rw [norm_mul, norm_nat_cpow (pn_prime n).pos, neg_re]
  have h2 : (pn n : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  calc ‖chi3 (pn n)‖ * (pn n : ℝ) ^ (-s.re)
      ≤ 1 * (pn n : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right (norm_chi3_le _) (Real.rpow_nonneg hpos.le _)
    _ < 1 := by linarith

private lemma norm_prime_term_le_half {N : ℕ} (hN2 : 2 ≤ N) (k : ℕ) {s : ℂ} (hs : s ∈ Uhalf) :
    ‖chi3 (pn (N + k)) * (pn (N + k) : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
  have h5 : (5 : ℝ) ≤ (pn (N + k) : ℝ) := by exact_mod_cast pn_ge_five (by omega : 2 ≤ N + k)
  have hpos : (0 : ℝ) < (pn (N + k) : ℝ) := by linarith
  rw [norm_mul, norm_nat_cpow (pn_prime _).pos, neg_re]
  have hre : -s.re ≤ -(1 / 2 : ℝ) := by change (1 / 2 : ℝ) < s.re at hs; linarith
  have h2 : (pn (N + k) : ℝ) ^ (-s.re) ≤ (5 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc (pn (N + k) : ℝ) ^ (-s.re)
        ≤ (pn (N + k) : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hre
      _ ≤ (5 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) h5 (by norm_num)
  have h3 : (5 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    have hsq : ((5 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) (-(1 / 2 : ℝ))]
  calc ‖chi3 (pn (N + k))‖ * (pn (N + k) : ℝ) ^ (-s.re)
      ≤ 1 * (pn (N + k) : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right (norm_chi3_le _) (Real.rpow_nonneg hpos.le _)
    _ ≤ 1 / 2 := by linarith

private lemma diff_log_term (n : ℕ) :
    DifferentiableOn ℂ (fun s => -Complex.log (1 - chi3 (pn n) * (pn n : ℂ) ^ (-s))) Uhalf := by
  intro s hs
  have hs0 : 0 < s.re := by change (1 / 2 : ℝ) < s.re at hs; linarith
  have hlt := norm_prime_term_lt_one n hs0
  have hslit : 1 - chi3 (pn n) * (pn n : ℂ) ^ (-s) ∈ slitPlane := by
    left
    simp only [sub_re, one_re]
    linarith [Complex.re_le_norm (chi3 (pn n) * (pn n : ℂ) ^ (-s))]
  have hsub : DifferentiableAt ℂ (fun w => 1 - chi3 (pn n) * (pn n : ℂ) ^ (-w)) s :=
    (differentiableAt_const 1).sub
      ((differentiableAt_const _).mul ((diff_cpow_neg (pn_prime n).pos) s))
  exact (hsub.clog hslit).neg.differentiableWithinAt

private lemma diff_Lfun : DifferentiableOn ℂ Lfun Uhalf := by
  intro s₀ hs₀
  let r : ℝ := (s₀.re - 1 / 2) / 2
  have hr : 0 < r := by change (1 / 2 : ℝ) < s₀.re at hs₀; dsimp [r]; linarith
  let σ₀ : ℝ := (s₀.re + 1 / 2) / 2
  have hσ₀ : 0 < σ₀ := by change (1 / 2 : ℝ) < s₀.re at hs₀; dsimp [σ₀]; linarith
  let R : ℝ := ‖s₀‖ + r
  let a : ℕ → ℝ := fun k => ((3 * k + 1 : ℕ) : ℝ)
  let b : ℕ → ℝ := fun k => ((3 * k + 2 : ℕ) : ℝ)
  have htel := summable_rpow_sub_interleaved (a := a) (b := b) hσ₀
    (by simp [a]) (fun k => by dsimp [a, b]; push_cast; linarith)
    (fun k => by dsimp [a, b]; push_cast; linarith)
  have hdiffV : DifferentiableOn ℂ Lfun (Metric.ball s₀ r) := by
    refine differentiableOn_tsum_of_summable_norm (htel.1.mul_left (R / σ₀)) ?_ Metric.isOpen_ball ?_
    · intro k
      exact ((diff_cpow_neg (by omega : 0 < 3 * k + 1)).sub
        (diff_cpow_neg (by omega : 0 < 3 * k + 2))).differentiableOn
    · intro k w hw
      have hdist : ‖w - s₀‖ < r := mem_ball_iff_norm.mp hw
      have hwre : σ₀ ≤ w.re := by
        have : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
          rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (w - s₀)
        have := (abs_le.mp (this.trans hdist.le)).1
        dsimp [σ₀, r] at *; linarith
      have hwnorm : ‖w‖ ≤ R := by
        have := norm_sub_norm_le w s₀
        dsimp [R]; linarith
      have hba := norm_cpow_neg_sub_le (a := a k) (b := b k) (σ := σ₀) (w := w)
        (by dsimp [a]; norm_cast; omega) (by dsimp [a, b]; norm_cast; omega) hσ₀ hwre
      have hpos_sub : 0 ≤ (a k) ^ (-σ₀) - (b k) ^ (-σ₀) := by
        have ha0 : 0 < a k := by dsimp [a]; positivity
        have : (b k) ^ (-σ₀) ≤ (a k) ^ (-σ₀) :=
          Real.rpow_le_rpow_of_nonpos ha0 (by dsimp [a, b]; norm_cast; omega) (by linarith)
        linarith
      have hcast : ((3 * k + 1 : ℕ) : ℂ) ^ (-w) - ((3 * k + 2 : ℕ) : ℂ) ^ (-w) =
          ((a k : ℝ) : ℂ) ^ (-w) - ((b k : ℝ) : ℂ) ^ (-w) := by simp [a, b]
      rw [hcast]
      exact hba.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hwnorm hσ₀.le) hpos_sub)
  exact (hdiffV.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

private lemma pair_term_eq {N : ℕ} (hN2 : 2 ≤ N)
    (hNalt : ∀ n, N ≤ n → pn (n + 1) % 3 ≠ pn n % 3) (k : ℕ) (s : ℂ) :
    chi3 (pn (N + 2 * k)) * (pn (N + 2 * k) : ℂ) ^ (-s) +
      chi3 (pn (N + 2 * k + 1)) * (pn (N + 2 * k + 1) : ℂ) ^ (-s) =
    chi3 (pn (N + 2 * k)) * ((pn (N + 2 * k) : ℂ) ^ (-s) - (pn (N + 2 * k + 1) : ℂ) ^ (-s)) := by
  have hneg : chi3 (pn (N + 2 * k + 1)) = -chi3 (pn (N + 2 * k)) :=
    chi3_eq_neg_of_mod_ne (pn_prime _) (pn_prime _)
      (pn_ge_five (by omega)) (pn_ge_five (by omega)) (hNalt (N + 2 * k) (by omega))
  rw [hneg]
  ring

private lemma diff_Hpair {N : ℕ} (hN2 : 2 ≤ N)
    (hNalt : ∀ n, N ≤ n → pn (n + 1) % 3 ≠ pn n % 3) :
    DifferentiableOn ℂ (Hpair N) Uhalf := by
  intro s₀ hs₀
  let r : ℝ := (s₀.re - 1 / 2) / 2
  have hr : 0 < r := by change (1 / 2 : ℝ) < s₀.re at hs₀; dsimp [r]; linarith
  let σ₀ : ℝ := (s₀.re + 1 / 2) / 2
  have hσ₀ : 0 < σ₀ := by change (1 / 2 : ℝ) < s₀.re at hs₀; dsimp [σ₀]; linarith
  let R : ℝ := ‖s₀‖ + r
  let a : ℕ → ℝ := fun k => (pn (N + 2 * k) : ℝ)
  let b : ℕ → ℝ := fun k => (pn (N + 2 * k + 1) : ℝ)
  have htel := summable_rpow_sub_interleaved (a := a) (b := b) hσ₀
    (by dsimp [a]; exact_mod_cast (pn_prime _).one_lt.le)
    (fun k => by dsimp [a, b]; exact_mod_cast (pn_mono (show N + 2 * k < N + 2 * k + 1 by omega)).le)
    (fun k => by dsimp [a, b]; exact_mod_cast (pn_mono (show N + 2 * k + 1 < N + 2 * (k + 1) by omega)).le)
  have hdiffV : DifferentiableOn ℂ (Hpair N) (Metric.ball s₀ r) := by
    refine differentiableOn_tsum_of_summable_norm (htel.1.mul_left (R / σ₀)) ?_ Metric.isOpen_ball ?_
    · intro k
      exact (((differentiable_const _).mul (diff_cpow_neg (pn_prime _).pos)).add
        ((differentiable_const _).mul (diff_cpow_neg (pn_prime _).pos))).differentiableOn
    · intro k w hw
      rw [pair_term_eq hN2 hNalt, norm_mul]
      have hdist : ‖w - s₀‖ < r := mem_ball_iff_norm.mp hw
      have hwre : σ₀ ≤ w.re := by
        have : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
          rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (w - s₀)
        have := (abs_le.mp (this.trans hdist.le)).1
        dsimp [σ₀, r] at *; linarith
      have hwnorm : ‖w‖ ≤ R := by
        have := norm_sub_norm_le w s₀
        dsimp [R]; linarith
      have hba := norm_cpow_neg_sub_le (a := a k) (b := b k) (σ := σ₀) (w := w)
        (by dsimp [a]; exact_mod_cast (pn_prime _).one_lt.le)
        (by dsimp [a, b]; exact_mod_cast (pn_mono (show N + 2 * k < N + 2 * k + 1 by omega)).le)
        hσ₀ hwre
      have hpos_sub : 0 ≤ (a k) ^ (-σ₀) - (b k) ^ (-σ₀) := by
        have ha0 : 0 < a k := Nat.cast_pos.mpr (pn_prime _).pos
        have : (b k) ^ (-σ₀) ≤ (a k) ^ (-σ₀) :=
          Real.rpow_le_rpow_of_nonpos ha0
            (by dsimp [a, b]; exact_mod_cast (pn_mono (show N + 2 * k < N + 2 * k + 1 by omega)).le)
            (by linarith)
        linarith
      have hcast : ((pn (N + 2 * k) : ℂ) ^ (-w) - (pn (N + 2 * k + 1) : ℂ) ^ (-w)) =
          ((a k : ℝ) : ℂ) ^ (-w) - ((b k : ℝ) : ℂ) ^ (-w) := by simp [a, b]
      rw [hcast]
      calc ‖chi3 (pn (N + 2 * k))‖ * ‖((a k : ℝ) : ℂ) ^ (-w) - ((b k : ℝ) : ℂ) ^ (-w)‖
          ≤ 1 * ‖((a k : ℝ) : ℂ) ^ (-w) - ((b k : ℝ) : ℂ) ^ (-w)‖ :=
            mul_le_mul_of_nonneg_right (norm_chi3_le _) (norm_nonneg _)
        _ = ‖((a k : ℝ) : ℂ) ^ (-w) - ((b k : ℝ) : ℂ) ^ (-w)‖ := one_mul _
        _ ≤ (‖w‖ / σ₀) * ((a k) ^ (-σ₀) - (b k) ^ (-σ₀)) := hba
        _ ≤ (R / σ₀) * ((a k) ^ (-σ₀) - (b k) ^ (-σ₀)) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hwnorm hσ₀.le) hpos_sub
  exact (hdiffV.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

private lemma summable_shift_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ (-σ)) := by
  have h := Real.summable_nat_rpow_inv.mpr hσ
  have hcomp : Summable (fun k : ℕ => (((k + 2 : ℕ) : ℝ) ^ σ)⁻¹) :=
    h.comp_injective (fun a b hab => by omega)
  simp_rw [Real.rpow_neg (Nat.cast_nonneg _)]
  exact hcomp

private lemma diff_Hsq (N : ℕ) : DifferentiableOn ℂ (Hsq N) Uhalf := by
  intro s₀ hs₀
  let r : ℝ := (s₀.re - 1 / 2) / 2
  have hr : 0 < r := by change (1 / 2 : ℝ) < s₀.re at hs₀; dsimp [r]; linarith
  let σ₀ : ℝ := (s₀.re + 1 / 2) / 2
  have h2σ₀ : 1 < 2 * σ₀ := by change (1 / 2 : ℝ) < s₀.re at hs₀; dsimp [σ₀]; linarith
  have hdiffV : DifferentiableOn ℂ (Hsq N) (Metric.ball s₀ r) := by
    refine differentiableOn_tsum_of_summable_norm ((summable_shift_rpow h2σ₀).mul_left (1 / 2))
      ?_ Metric.isOpen_ball ?_
    · intro k
      exact ((differentiable_const _).mul (diff_cpow_neg2 (pn_prime _).pos)).differentiableOn
    · intro k w hw
      have hdist : ‖w - s₀‖ < r := mem_ball_iff_norm.mp hw
      have hwre : σ₀ ≤ w.re := by
        have : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
          rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (w - s₀)
        have := (abs_le.mp (this.trans hdist.le)).1
        dsimp [σ₀, r] at *; linarith
      have hge : ((k + 2 : ℕ) : ℝ) ≤ (pn (N + k) : ℝ) := by
        have h1 : k + 2 ≤ N + k + 2 := by omega
        exact_mod_cast h1.trans (pn_ge_add_two (N + k))
      rw [norm_mul, norm_nat_cpow (pn_prime _).pos]
      have hnormhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hnormhalf, show (-2 * w).re = -(2 * w.re) by simp]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc (pn (N + k) : ℝ) ^ (-(2 * w.re))
          ≤ (pn (N + k) : ℝ) ^ (-(2 * σ₀)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (pn_prime _).one_lt.le) (by linarith)
        _ ≤ ((k + 2 : ℕ) : ℝ) ^ (-(2 * σ₀)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
  exact (hdiffV.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

private lemma rem_term_bound {N : ℕ} (hN2 : 2 ≤ N) (k : ℕ) {w : ℂ} (hw : w ∈ Uhalf) :
    ‖-Complex.log (1 - chi3 (pn (N + k)) * (pn (N + k) : ℂ) ^ (-w)) -
      chi3 (pn (N + k)) * (pn (N + k) : ℂ) ^ (-w) -
      (1 / 2 : ℂ) * (pn (N + k) : ℂ) ^ (-2 * w)‖ ≤
    2 * ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  let z : ℂ := chi3 (pn (N + k)) * (pn (N + k) : ℂ) ^ (-w)
  have hsq_eq : z ^ 2 / 2 = (1 / 2 : ℂ) * (pn (N + k) : ℂ) ^ (-2 * w) := by
    dsimp [z]
    have hchi2 : chi3 (pn (N + k)) * chi3 (pn (N + k)) = 1 :=
      chi3_sq_of_prime_ge_five (pn_prime _) (pn_ge_five (by omega))
    have hcpow2 : (pn (N + k) : ℂ) ^ (-w) * (pn (N + k) : ℂ) ^ (-w) = (pn (N + k) : ℂ) ^ (-2 * w) := by
      rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (pn_prime _).pos.ne')]
      congr 1
      ring
    calc (chi3 (pn (N + k)) * (pn (N + k) : ℂ) ^ (-w)) ^ 2 / 2
        = (chi3 (pn (N + k)) * chi3 (pn (N + k))) *
          ((pn (N + k) : ℂ) ^ (-w) * (pn (N + k) : ℂ) ^ (-w)) / 2 := by ring
      _ = (1 / 2 : ℂ) * (pn (N + k) : ℂ) ^ (-2 * w) := by rw [hchi2, hcpow2]; ring
  rw [← hsq_eq]
  have hb1 := norm_neg_log_sub_quad_le (norm_prime_term_le_half hN2 k hw)
  have hznorm : ‖z‖ = (pn (N + k) : ℝ) ^ (-w.re) := by
    dsimp [z]
    rw [norm_mul, norm_chi3_of_prime_ge_five (pn_prime _) (pn_ge_five (by omega)),
      one_mul, norm_nat_cpow (pn_prime _).pos, neg_re]
  have hge : ((k + 2 : ℕ) : ℝ) ≤ (pn (N + k) : ℝ) := by
    have h1 : k + 2 ≤ N + k + 2 := by omega
    exact_mod_cast h1.trans (pn_ge_add_two (N + k))
  have hpow3 : ‖z‖ ^ 3 ≤ ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [hznorm, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hre : -w.re * (3 : ℕ) ≤ -(3 / 2 : ℝ) := by
      change (1 / 2 : ℝ) < w.re at hw; norm_num; linarith
    calc (pn (N + k) : ℝ) ^ (-w.re * (3 : ℕ))
        ≤ (pn (N + k) : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (pn_prime _).one_lt.le) hre
      _ ≤ ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hge (by norm_num)
  exact hb1.trans (mul_le_mul_of_nonneg_left hpow3 (by norm_num))

private lemma diff_Hrem {N : ℕ} (hN2 : 2 ≤ N) : DifferentiableOn ℂ (Hrem N) Uhalf := by
  have hsumm : Summable (fun k : ℕ => (2 : ℝ) * ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_shift_rpow (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2
  refine differentiableOn_tsum_of_summable_norm hsumm ?_ isOpen_Uhalf (fun k _ hw => rem_term_bound hN2 k hw)
  intro k
  exact ((diff_log_term (N + k)).sub
    ((differentiable_const _).mul (diff_cpow_neg (pn_prime _).pos)).differentiableOn).sub
    (((differentiable_const _).mul (diff_cpow_neg2 (pn_prime _).pos)).differentiableOn)

private lemma diff_Hfun {N : ℕ} (hN2 : 2 ≤ N)
    (hNalt : ∀ n, N ≤ n → pn (n + 1) % 3 ≠ pn n % 3) :
    DifferentiableOn ℂ (Hfun N) Uhalf :=
  (((DifferentiableOn.fun_sum fun n _ => diff_log_term n).add (diff_Hpair hN2 hNalt)).add
    (diff_Hsq N)).add (diff_Hrem hN2)

private lemma exp_Hfun_eq_Lfun_gt1 {N : ℕ} (hN2 : 2 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (Hfun N s) = Lfun s := by
  have hsU : s ∈ Uhalf := by change (1 / 2 : ℝ) < s.re; linarith
  let f := dirTerm s
  have hfsumm : Summable (fun n : ℕ => ‖f n‖) := by
    have hpser : Summable (fun n : ℕ => ((n : ℝ) ^ s.re)⁻¹) := Real.summable_nat_rpow_inv.mpr hs
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hpser
    by_cases hn : n = 0
    · subst hn; simp [f, dirTerm, chi3_zero]; positivity
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      dsimp [f, dirTerm]
      rw [norm_mul, norm_nat_cpow hnpos, neg_re, Real.rpow_neg (Nat.cast_nonneg n)]
      calc ‖chi3 n‖ * ((n : ℝ) ^ s.re)⁻¹
          ≤ 1 * ((n : ℝ) ^ s.re)⁻¹ := mul_le_mul_of_nonneg_right (norm_chi3_le n) (by positivity)
        _ = ((n : ℝ) ^ s.re)⁻¹ := one_mul _
  have heuler := EulerProduct.exp_tsum_primes_log_eq_tsum hfsumm
  have hrhs : ∑' n : ℕ, f n = Lfun s := by
    rw [tsum_eq_tsum_triples hfsumm.of_norm]
    refine tsum_congr fun k => ?_
    have h0 : chi3 (3 * k) = 0 := by simp [chi3]
    have h1 : chi3 (3 * k + 1) = 1 := by simp [chi3]
    have h2 : chi3 (3 * k + 2) = -1 := by simp [chi3]
    dsimp [f, dirTerm]
    rw [h0, h1, h2]
    ring
  have hlhs : ∑' q : Nat.Primes, -Complex.log (1 - f q) = Hfun N s := by
    rw [← nthPrimeEquiv.tsum_eq]
    have hcongr : (∑' n : ℕ, -Complex.log (1 - f (nthPrimeEquiv n))) =
        ∑' n : ℕ, -Complex.log (1 - chi3 (pn n) * (pn n : ℂ) ^ (-s)) :=
      tsum_congr fun _ => rfl
    rw [hcongr]
    have hterm_summ : Summable (fun n : ℕ => chi3 (pn n) * (pn n : ℂ) ^ (-s)) :=
      hfsumm.of_norm.comp_injective (Nat.nth_injective Nat.infinite_setOfPred_prime)
    have hlog_summ : Summable (fun n : ℕ =>
        -Complex.log (1 - chi3 (pn n) * (pn n : ℂ) ^ (-s))) :=
      hterm_summ.clog_one_sub.neg
    rw [← hlog_summ.sum_add_tsum_nat_add N]
    have htail_lin : Summable (fun k : ℕ => chi3 (pn (N + k)) * (pn (N + k) : ℂ) ^ (-s)) :=
      hterm_summ.comp_injective (fun a b hab => by omega)
    have htail_sq : Summable (fun k : ℕ => (1 / 2 : ℂ) * (pn (N + k) : ℂ) ^ (-2 * s)) := by
      have hpser := (summable_shift_rpow (show (1 : ℝ) < 2 * s.re by linarith)).mul_left (1 / 2)
      refine Summable.of_norm_bounded hpser fun k => ?_
      have hge : ((k + 2 : ℕ) : ℝ) ≤ (pn (N + k) : ℝ) := by
        have h1 : k + 2 ≤ N + k + 2 := by omega
        exact_mod_cast h1.trans (pn_ge_add_two (N + k))
      rw [norm_mul, norm_nat_cpow (pn_prime _).pos]
      have hnh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hnh, show (-2 * s).re = -(2 * s.re) by simp]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)) (by norm_num)
    have htail_rem : Summable (fun k : ℕ =>
        -Complex.log (1 - chi3 (pn (N + k)) * (pn (N + k) : ℂ) ^ (-s)) -
        chi3 (pn (N + k)) * (pn (N + k) : ℂ) ^ (-s) -
        (1 / 2 : ℂ) * (pn (N + k) : ℂ) ^ (-2 * s)) :=
      Summable.of_norm_bounded ((summable_shift_rpow (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2)
        fun k => rem_term_bound hN2 k hsU
    have htail_eq :
        (∑' k : ℕ, -Complex.log (1 - chi3 (pn (N + k)) * (pn (N + k) : ℂ) ^ (-s))) =
        Hpair N s + Hsq N s + Hrem N s := by
      have hpair_id : ∑' k : ℕ, chi3 (pn (N + k)) * (pn (N + k) : ℂ) ^ (-s) = Hpair N s := by
        rw [tsum_eq_tsum_pairs htail_lin]
        refine tsum_congr fun k => ?_
        have h1 : N + (2 * k + 1) = N + 2 * k + 1 := by omega
        rw [h1]
      rw [← hpair_id]
      dsimp [Hsq, Hrem]
      rw [← Summable.tsum_add htail_lin htail_sq,
        ← Summable.tsum_add (htail_lin.add htail_sq) htail_rem]
      refine tsum_congr fun k => ?_
      ring
    have htail_idx : (∑' k : ℕ, -Complex.log (1 - chi3 (pn (k + N)) * (pn (k + N) : ℂ) ^ (-s))) =
        Hpair N s + Hsq N s + Hrem N s := by
      rw [← htail_eq]
      refine tsum_congr fun k => ?_
      rw [Nat.add_comm k N]
    rw [htail_idx]
    change Hfin N s + (Hpair N s + Hsq N s + Hrem N s) = Hfin N s + Hpair N s + Hsq N s + Hrem N s
    ring
  rw [← hlhs, ← hrhs]
  exact heuler

private lemma Hfun_re_le_zero {N : ℕ} (hN2 : 2 ≤ N)
    (hNalt : ∀ n, N ≤ n → pn (n + 1) % 3 ≠ pn n % 3) {s : ℝ} (hs : 1 / 2 < s) :
    (Hfun N (s : ℂ)).re ≤ 0 := by
  have hAn_expH : AnalyticOnNhd ℂ (fun w => Complex.exp (Hfun N w)) Uhalf :=
    (Complex.differentiable_exp.comp_differentiableOn (diff_Hfun hN2 hNalt)).analyticOnNhd isOpen_Uhalf
  have hAn_L : AnalyticOnNhd ℂ Lfun Uhalf := diff_Lfun.analyticOnNhd isOpen_Uhalf
  have hev : (fun w => Complex.exp (Hfun N w)) =ᶠ[𝓝 (2 : ℂ)] Lfun := by
    have hopen : IsOpen {w : ℂ | (1 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {w : ℂ | (1 : ℝ) < w.re} := by norm_num
    exact Filter.eventually_of_mem (hopen.mem_nhds hmem) (fun _ hw => exp_Hfun_eq_Lfun_gt1 hN2 hw)
  have heqU : Set.EqOn (fun w => Complex.exp (Hfun N w)) Lfun Uhalf :=
    hAn_expH.eqOn_of_preconnected_of_eventuallyEq hAn_L convex_Uhalf.isPreconnected
      (by change (1 / 2 : ℝ) < (2 : ℂ).re; norm_num) hev
  have hsU : (s : ℂ) ∈ Uhalf := by change (1 / 2 : ℝ) < (s : ℂ).re; simpa using hs
  have heq : Complex.exp (Hfun N (s : ℂ)) = Lfun (s : ℂ) := heqU hsU
  have hs0 : 0 < s := by linarith
  let a : ℕ → ℝ := fun k => ((3 * k + 1 : ℕ) : ℝ)
  let b : ℕ → ℝ := fun k => ((3 * k + 2 : ℕ) : ℝ)
  have htel := summable_rpow_sub_interleaved (a := a) (b := b) hs0
    (by simp [a]) (fun k => by dsimp [a, b]; push_cast; linarith)
    (fun k => by dsimp [a, b]; push_cast; linarith)
  have hLreal : Lfun (s : ℂ) = ↑(∑' k : ℕ, ((a k) ^ (-s) - (b k) ^ (-s))) := by
    dsimp [Lfun]
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    have ha0 : (0 : ℝ) ≤ a k := by dsimp [a]; positivity
    have hb0 : (0 : ℝ) ≤ b k := by dsimp [b]; positivity
    have ha : ((3 * k + 1 : ℕ) : ℂ) ^ (-(s : ℂ)) = (((a k) ^ (-s) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, Complex.ofReal_cpow ha0]; simp [a]
    have hb : ((3 * k + 2 : ℕ) : ℂ) ^ (-(s : ℂ)) = (((b k) ^ (-s) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, Complex.ofReal_cpow hb0]; simp [b]
    rw [ha, hb, Complex.ofReal_sub]
  have hL_le : ‖Lfun (s : ℂ)‖ ≤ 1 := by
    rw [hLreal, Complex.norm_real, Real.norm_eq_abs]
    have hnonneg : 0 ≤ ∑' k : ℕ, ((a k) ^ (-s) - (b k) ^ (-s)) := by
      refine tsum_nonneg fun k => ?_
      have ha0 : 0 < a k := by dsimp [a]; positivity
      have hle : (b k) ^ (-s) ≤ (a k) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos ha0 (by dsimp [a, b]; norm_cast; omega) (by linarith)
      linarith
    rw [abs_of_nonneg hnonneg]
    have ha0_1 : a 0 = 1 := by simp [a]
    simpa [ha0_1] using htel.2
  have hnorm : Real.exp (Hfun N (s : ℂ)).re ≤ 1 := by
    rw [← Complex.norm_exp, heq]
    exact hL_le
  rwa [Real.exp_le_one_iff] at hnorm

private lemma Hfin_lower_bound (N : ℕ) :
    ∃ Cfin : ℝ, ∀ s : ℝ, 1 / 2 < s → s ≤ 1 → -Cfin ≤ (Hfin N (s : ℂ)).re := by
  have hcont : ContinuousOn (fun s : ℝ => (Hfin N (s : ℂ)).re) (Set.Icc (1 / 2) 1) := by
    refine ContinuousOn.comp Complex.continuous_re.continuousOn ?_ (Set.mapsTo_univ _ _)
    refine continuousOn_finsetSum _ fun n _ => ?_
    intro s hs
    have hspos : 0 < ((s : ℂ)).re := by simpa using (by linarith [hs.1] : (0 : ℝ) < s)
    have hlt := norm_prime_term_lt_one n hspos
    have hslit : 1 - chi3 (pn n) * (pn n : ℂ) ^ (-(s : ℂ)) ∈ slitPlane := by
      left
      simp only [sub_re, one_re]
      linarith [Complex.re_le_norm (chi3 (pn n) * (pn n : ℂ) ^ (-(s : ℂ)))]
    have hsub : ContinuousAt (fun x : ℝ => 1 - chi3 (pn n) * (pn n : ℂ) ^ (-(x : ℂ))) s :=
      continuousAt_const.sub (continuousAt_const.mul
        (((diff_cpow_neg (pn_prime n).pos).continuous.comp Complex.continuous_ofReal).continuousAt))
    have hlogc : ContinuousAt (fun x : ℝ => Complex.log (1 - chi3 (pn n) * (pn n : ℂ) ^ (-(x : ℂ)))) s :=
      ContinuousAt.comp (g := Complex.log) (Complex.differentiableAt_log hslit).continuousAt hsub
    exact hlogc.neg.continuousWithinAt
  obtain ⟨Mfin, hMfin⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont
  refine ⟨Mfin, fun s hs1 hs2 => ?_⟩
  have hb := hMfin s ⟨hs1.le, hs2⟩
  rw [Real.norm_eq_abs] at hb
  linarith [(abs_le.mp hb).1]

private lemma Hpair_lower_bound {N : ℕ} (hN2 : 2 ≤ N)
    (hNalt : ∀ n, N ≤ n → pn (n + 1) % 3 ≠ pn n % 3) {s : ℝ} (hs : 1 / 2 < s) :
    -1 ≤ (Hpair N (s : ℂ)).re := by
  have hs0 : 0 < s := by linarith
  let a : ℕ → ℝ := fun k => (pn (N + 2 * k) : ℝ)
  let b : ℕ → ℝ := fun k => (pn (N + 2 * k + 1) : ℝ)
  have htel := summable_rpow_sub_interleaved (a := a) (b := b) hs0
    (by dsimp [a]; exact_mod_cast (pn_prime _).one_lt.le)
    (fun k => by dsimp [a, b]; exact_mod_cast (pn_mono (show N + 2 * k < N + 2 * k + 1 by omega)).le)
    (fun k => by dsimp [a, b]; exact_mod_cast (pn_mono (show N + 2 * k + 1 < N + 2 * (k + 1) by omega)).le)
  have hterm_le : ∀ k : ℕ,
      ‖chi3 (pn (N + 2 * k)) * (pn (N + 2 * k) : ℂ) ^ (-(s : ℂ)) +
        chi3 (pn (N + 2 * k + 1)) * (pn (N + 2 * k + 1) : ℂ) ^ (-(s : ℂ))‖ ≤
      (a k) ^ (-s) - (b k) ^ (-s) := by
    intro k
    rw [pair_term_eq hN2 hNalt, norm_mul]
    have ha0 : (0 : ℝ) ≤ a k := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ b k := Nat.cast_nonneg _
    have hdiff_eq : (pn (N + 2 * k) : ℂ) ^ (-(s : ℂ)) - (pn (N + 2 * k + 1) : ℂ) ^ (-(s : ℂ)) =
        (((a k) ^ (-s) - (b k) ^ (-s) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, ← Complex.ofReal_neg, Complex.ofReal_cpow ha0, Complex.ofReal_cpow hb0]
      simp [a, b]
    rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs]
    have hnonneg : 0 ≤ (a k) ^ (-s) - (b k) ^ (-s) := by
      have hle : (b k) ^ (-s) ≤ (a k) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (pn_prime _).pos)
          (by dsimp [a, b]; exact_mod_cast (pn_mono (show N + 2 * k < N + 2 * k + 1 by omega)).le)
          (by linarith)
      linarith
    rw [abs_of_nonneg hnonneg]
    calc ‖chi3 (pn (N + 2 * k))‖ * ((a k) ^ (-s) - (b k) ^ (-s))
        ≤ 1 * ((a k) ^ (-s) - (b k) ^ (-s)) := mul_le_mul_of_nonneg_right (norm_chi3_le _) hnonneg
      _ = (a k) ^ (-s) - (b k) ^ (-s) := one_mul _
  have hsumm_n : Summable (fun k : ℕ =>
      ‖chi3 (pn (N + 2 * k)) * (pn (N + 2 * k) : ℂ) ^ (-(s : ℂ)) +
        chi3 (pn (N + 2 * k + 1)) * (pn (N + 2 * k + 1) : ℂ) ^ (-(s : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le htel.1
  have hnorm_le : ‖Hpair N (s : ℂ)‖ ≤ 1 := by
    have h1 : ‖Hpair N (s : ℂ)‖ ≤ ∑' k : ℕ, ((a k) ^ (-s) - (b k) ^ (-s)) :=
      (norm_tsum_le_tsum_norm hsumm_n).trans (hsumm_n.tsum_le_tsum hterm_le htel.1)
    have ha0_le : (a 0) ^ (-s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by dsimp [a]; exact_mod_cast (pn_prime _).one_lt.le) (by linarith)
    linarith [htel.2]
  have habs : |(Hpair N (s : ℂ)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hnorm_le
  linarith [(abs_le.mp habs).1]

private lemma Hrem_lower_bound {N : ℕ} (hN2 : 2 ≤ N) {s : ℝ} (hs : 1 / 2 < s) :
    -(∑' k : ℕ, (2 : ℝ) * ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤ (Hrem N (s : ℂ)).re := by
  have hsU : (s : ℂ) ∈ Uhalf := by change (1 / 2 : ℝ) < (s : ℂ).re; simpa using hs
  have hrem_summ : Summable (fun k : ℕ => (2 : ℝ) * ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_shift_rpow (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2
  have hsumm_n : Summable (fun k : ℕ =>
      ‖-Complex.log (1 - chi3 (pn (N + k)) * (pn (N + k) : ℂ) ^ (-(s : ℂ))) -
        chi3 (pn (N + k)) * (pn (N + k) : ℂ) ^ (-(s : ℂ)) -
        (1 / 2 : ℂ) * (pn (N + k) : ℂ) ^ (-2 * (s : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => rem_term_bound hN2 k hsU) hrem_summ
  have hnorm_le := (norm_tsum_le_tsum_norm hsumm_n).trans
    (hsumm_n.tsum_le_tsum (fun k => rem_term_bound hN2 k hsU) hrem_summ)
  have habs := (Complex.abs_re_le_norm (Hrem N (s : ℂ))).trans hnorm_le
  linarith [(abs_le.mp habs).1]

private lemma exists_s_Hsq_gt (N : ℕ) (B : ℝ) :
    ∃ s : ℝ, 1 / 2 < s ∧ s ≤ 1 ∧ B < (Hsq N (s : ℂ)).re := by
  have hnot_summ : ¬ Summable (fun k : ℕ => (1 : ℝ) / (pn (N + k) : ℝ)) := by
    intro hs
    have hs_all : Summable (fun n : ℕ => (1 : ℝ) / (pn n : ℝ)) := by
      have hshift : Summable (fun n : ℕ => (1 : ℝ) / (pn (n + N) : ℝ)) := by
        simpa [Nat.add_comm] using hs
      exact (summable_nat_add_iff N).mp hshift
    have hs_primes : Summable (fun q : Nat.Primes => (1 : ℝ) / (q : ℝ)) := by
      rw [← nthPrimeEquiv.summable_iff]
      exact hs_all
    exact Nat.Primes.not_summable_one_div hs_primes
  have hK_ex : ∃ K : ℕ, 2 * B < ∑ k ∈ Finset.range K, (1 : ℝ) / (pn (N + k) : ℝ) := by
    by_contra hno
    push Not at hno
    exact hnot_summ (summable_of_sum_range_le (fun _ => by positivity) hno)
  obtain ⟨K, hK⟩ := hK_ex
  let F : ℝ → ℝ := fun s => ∑ k ∈ Finset.range K, (pn (N + k) : ℝ) ^ (-2 * s)
  have hF_half : F (1 / 2) = ∑ k ∈ Finset.range K, (1 : ℝ) / (pn (N + k) : ℝ) := by
    dsimp [F]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show -2 * (1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  have hF_cont : Continuous F :=
    continuous_finsetSum _ fun k _ =>
      continuous_const.rpow (continuous_const.mul continuous_id)
        (fun _ => Or.inl (Nat.cast_pos.mpr (pn_prime _).pos).ne')
  have hF_gt : 2 * B < F (1 / 2) := by rw [hF_half]; exact hK
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hF_cont.continuousAt (F (1 / 2) - 2 * B)
    (sub_pos.mpr hF_gt)
  let s : ℝ := 1 / 2 + min (δ / 2) (1 / 2)
  have hs1 : 1 / 2 < s := by
    dsimp [s]
    have : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
    linarith
  have hs2 : s ≤ 1 := by
    dsimp [s]
    have : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    linarith
  have hs_dist : dist s (1 / 2) < δ := by
    rw [Real.dist_eq]
    have h1 : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
    have h2 : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
    have hsub : s - 1 / 2 = min (δ / 2) (1 / 2) := by dsimp [s]; ring
    rw [hsub, abs_of_pos h1]
    linarith
  have hFs_gt : 2 * B < F s := by
    have hd := hball hs_dist
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hsumm_sq : Summable (fun k : ℕ => (pn (N + k) : ℝ) ^ (-2 * s)) := by
    have hsh := summable_shift_rpow (show (1 : ℝ) < 2 * s by linarith)
    refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun k => ?_) hsh
    have hge : ((k + 2 : ℕ) : ℝ) ≤ (pn (N + k) : ℝ) := by
      have h1 : k + 2 ≤ N + k + 2 := by omega
      exact_mod_cast h1.trans (pn_ge_add_two (N + k))
    rw [show -2 * s = -(2 * s) by ring]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
  have hHsq_real : Hsq N (s : ℂ) = ↑((1 / 2 : ℝ) * ∑' k : ℕ, (pn (N + k) : ℝ) ^ (-2 * s)) := by
    dsimp [Hsq]
    rw [Complex.ofReal_mul, Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [show (-2 : ℂ) * (s : ℂ) = ((-2 * s : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    rfl
  refine ⟨s, hs1, hs2, ?_⟩
  rw [hHsq_real, Complex.ofReal_re]
  have hsum_le : F s ≤ ∑' k : ℕ, (pn (N + k) : ℝ) ^ (-2 * s) :=
    hsumm_sq.sum_le_tsum (Finset.range K) (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  linarith

end OMA.P_mo_154739

theorem OMA.solution : type_of% @OMA.S_mo_154739.main := by
  rintro ⟨N₀, hN₀⟩
  let N : ℕ := max N₀ 2
  have hN2 : 2 ≤ N := le_max_right _ _
  have hNalt : ∀ n, N ≤ n → OMA.P_mo_154739.pn (n + 1) % 3 ≠ OMA.P_mo_154739.pn n % 3 :=
    fun n hn => hN₀ n ((le_max_left _ _).trans hn)
  obtain ⟨Cfin, hCfin⟩ := OMA.P_mo_154739.Hfin_lower_bound N
  let Crem : ℝ := ∑' k : ℕ, (2 : ℝ) * ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
  let B : ℝ := max (Cfin + 1 + Crem + 1) 1
  obtain ⟨s, hs1, hs2, hsq⟩ := OMA.P_mo_154739.exists_s_Hsq_gt N B
  have hle0 := OMA.P_mo_154739.Hfun_re_le_zero hN2 hNalt hs1
  have h1 := hCfin s hs1 hs2
  have h2 := OMA.P_mo_154739.Hpair_lower_bound hN2 hNalt hs1
  have h3 := OMA.P_mo_154739.Hrem_lower_bound hN2 hs1
  have hH_re : (OMA.P_mo_154739.Hfun N (s : ℂ)).re =
      (OMA.P_mo_154739.Hfin N (s : ℂ)).re + (OMA.P_mo_154739.Hpair N (s : ℂ)).re +
      (OMA.P_mo_154739.Hsq N (s : ℂ)).re + (OMA.P_mo_154739.Hrem N (s : ℂ)).re := by
    simp [OMA.P_mo_154739.Hfun]
  have hB : Cfin + 1 + Crem + 1 ≤ B := le_max_left _ _
  linarith
