import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1

/-! Exhaustive certificate for the seven-threes case of #45425. -/

section -- TernaryData

/-
# Shared interface: H1 of the Erdős #1052 reduction PR 45425 (terminal factor `9^k`)

Step `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1`.
`TernaryStructure.H1_of_finite` reduces the exact `H1` to `Finite k B` for `k = 1, 2, 3, 4`
(one `B` per `k`, chosen by the search half).

This file imports only Mathlib, so the finite search can be built and checked without the
reduction chain.

`X` is the set `T` of the balance `(2^p+1) ∏_T (r+1) = 2^(p-3k) 9^k ∏_T r` with `p > B`.
`Data k B X` records what the balance gives:
* the support is closed and simple: every prime `t ≠ 2, 3` of an `r+1` is in `X`, once,
  and divides exactly one `r+1` (`closed`, `unique`);
* ternary budget: `∑_X v₃(r+1) ≤ 2k-1`, since `3 ∣ 2^p+1` (`budget`);
* reserved prime: a prime `r₀ ≡ 2 (mod 3)` of `(2^p+1)/3` lies in `X` with `r₀ > p > B`, so the
  primes `≤ B` spend at most `2k-2` units (`cap`);
* weight window: `W/(1+1/B) < weight X < W` with `W = (9/8)^k` (`window`, written without division
  so that `B = 0` is harmless).

`Gap k X` is the coarse Graham envelope that the structural half proves for every `Data` set
(`TernaryStructure.gap`): if every prime of `X \ K` exceeds `N`, then
`weight X ≤ weight K · ((N+2)/N)^#(tops K) · ((N+2)/(N-2))^(2k - spent K)`.
-/

open scoped BigOperators

namespace TernarySupport

/-- The six primes removed by the parent reduction. -/
def excluded : Finset ℕ := {7, 17, 67, 83, 331, 661}

/-- The weight target `W = (9/8)^k`. -/
def target (k : ℕ) : ℚ := (9/8 : ℚ)^k

/-- Same body as `SparseCard.weight`. -/
def weight (X : Finset ℕ) : ℚ := ∏ r ∈ X, (1 + 1/(r:ℚ))

/-- Same body as `SparseCard.tops`: elements of `K` that divide no `r+1` with `r ∈ K`. -/
def tops (K : Finset ℕ) : Finset ℕ := K.filter (fun t => ∀ r ∈ K, ¬ t ∣ r+1)

/-- Ternary units spent by the shifts of `K`. -/
def spent (K : Finset ℕ) : ℕ := ∑ r ∈ K, (r+1).factorization 3

structure Data (k B : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ r ∈ X, r.Prime ∧ 3 < r
  excl : ∀ r ∈ X, r ∉ excluded
  closed : ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ X ∧ ¬ t*t ∣ r+1
  unique : ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r+1 → t ∣ u+1 → r = u
  budget : spent X ≤ 2*k - 1
  cap : spent (X.filter (· ≤ B)) ≤ 2*k - 2
  window : (B:ℚ) * target k < ((B:ℚ)+1) * weight X ∧ weight X < target k

/-- Attachment factor per open top times one doubling leaf chain per possible ternary exponent. -/
def envelope (k N : ℕ) (K : Finset ℕ) : ℚ :=
  (((N:ℚ)+2)/N)^(tops K).card * (((N:ℚ)+2)/((N:ℚ)-2))^(2*k - spent K)

/-- What the structural half supplies for every `K ⊆ X` and horizon `N` (no upper limit on `N`). -/
def Gap (k : ℕ) (X : Finset ℕ) : Prop := ∀ K ⊆ X, ∀ N : ℕ, 4 ≤ N →
  (∀ r ∈ X \ K, N < r) → weight X ≤ weight K * envelope k N K

/-- The finite certificate for one `k` (search half). -/
def Finite (k B : ℕ) : Prop := ∀ X : Finset ℕ, Data k B X → Gap k X → False

theorem weight_mono {K X : Finset ℕ} (h : K ⊆ X) : weight K ≤ weight X :=
  Finset.prod_le_prod_of_subset_of_one_le h (fun r _ => by positivity)
    (fun r _ _ => le_add_of_nonneg_right (by positivity))

/-- Every known part stays below the target; with `K ∪ {r}` this bounds the least unseen `r`. -/
theorem Data.weight_lt {k B : ℕ} {X K : Finset ℕ} (c : Data k B X) (hK : K ⊆ X) :
    weight K < target k :=
  (weight_mono hK).trans_lt c.window.2

/-- Primes up to `B` spend at most `2k-2` ternary units (one unit is reserved for `r₀ > B`). -/
theorem Data.spent_le {k B : ℕ} {X K : Finset ℕ} (c : Data k B X) (hK : K ⊆ X)
    (hB : ∀ t ∈ K, t ≤ B) : spent K ≤ 2*k - 2 :=
  (Finset.sum_le_sum_of_subset (fun t ht => Finset.mem_filter.mpr ⟨hK ht, hB t ht⟩)).trans c.cap

theorem two_mul_le_succ {t p : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : t ∣ p+1) : 2*t ≤ p+1 := by
  have h2 : 2 ∣ p+1 := even_iff_two_dvd.mp ((hp.odd_of_ne_two hp2).add_one)
  have hc : Nat.Coprime 2 t := (Nat.coprime_primes Nat.prime_two ht).mpr (Ne.symm ht2)
  exact Nat.le_of_dvd (by omega) (hc.mul_dvd_of_dvd_of_dvd h2 hd)

/-- The least unseen prime `r` of `X` (above the known part `K`) has `r+1 = 2^h 3^j ∏ U` with
`h ≥ 1`, `j = v₃(r+1)` and `U` a set of tops of `K`. -/
theorem Data.least_shift {k B r : ℕ} {X K : Finset ℕ} (c : Data k B X)
    (hK : K ⊆ X) (hr : r ∈ X \ K) (hmin : ∀ t ∈ X \ K, r ≤ t) :
    ∃ h : ℕ, 1 ≤ h ∧ ∃ U ⊆ tops K, r+1 = 2^h * 3^(r+1).factorization 3 * ∏ t ∈ U, t := by
  classical
  let n := r+1
  have hrx := (Finset.mem_sdiff.mp hr).1
  have hro := c.prime r hrx
  have hr2 : r ≠ 2 := by have := hro.2; omega
  have hn : n ≠ 0 := by dsimp [n]; omega
  have h2d : 2 ∣ n := even_iff_two_dvd.mp ((hro.1.odd_of_ne_two hr2).add_one)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn⟩
  let A := n.primeFactors.erase 2
  let U := A.erase 3
  have ht {t} (hm : t ∈ U) : t ∈ tops K ∧ n.factorization t = 1 := by
    obtain ⟨ht3, hA⟩ := Finset.mem_erase.mp hm
    obtain ⟨ht2, hpf⟩ := Finset.mem_erase.mp hA
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hd := Nat.dvd_of_mem_primeFactors hpf
    obtain ⟨htX, hsq⟩ := c.closed r hrx t hpr ht2 ht3 hd
    have hh := two_mul_le_succ hpr ht2 hro.1 hr2 hd
    have htK : t ∈ K := by
      by_contra hnot
      have := hmin t (Finset.mem_sdiff.mpr ⟨htX, hnot⟩)
      have := hpr.two_le
      omega
    refine ⟨Finset.mem_filter.mpr ⟨htK, fun u hu hdu =>
      (Finset.mem_sdiff.mp hr).2 ((c.unique t htX r hrx u (hK hu) hd hdu).symm ▸ hu)⟩, ?_⟩
    have hpos := hpr.factorization_pos_of_dvd hn hd
    have hsq' : ¬ t^2 ∣ n := by simpa only [pow_two] using hsq
    have hlt : ¬ 2 ≤ n.factorization t := fun h => hsq' ((hpr.pow_dvd_iff_le_factorization hn).mpr h)
    omega
  have hprod : (∏ t ∈ U, t^n.factorization t) = ∏ t ∈ U, t :=
    Finset.prod_congr rfl (fun t hm => by rw [(ht hm).2, pow_one])
  have hself : (∏ t ∈ n.primeFactors, t^n.factorization t) = n :=
    Nat.prod_factorization_pow_eq_self hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hself
  change 2^n.factorization 2 * (∏ t ∈ A, t^n.factorization t) = n at hself
  refine ⟨_, Nat.prime_two.factorization_pos_of_dvd hn h2d, U, fun t hm => (ht hm).1, ?_⟩
  by_cases h3A : 3 ∈ A
  · rw [← Finset.mul_prod_erase _ _ h3A] at hself
    change 2^n.factorization 2 * (3^n.factorization 3 * ∏ t ∈ U, t^n.factorization t) = n at hself
    simpa only [← mul_assoc, hprod] using hself.symm
  · have hu : U = A := Finset.erase_eq_of_notMem h3A
    have h30 : n.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h3 =>
      h3A (Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩⟩))
    rw [← hu, hprod] at hself
    change n = 2^n.factorization 2 * 3^n.factorization 3 * ∏ t ∈ U, t
    rw [h30, pow_zero, mul_one]
    exact hself.symm

end TernarySupport

end

section -- TernaryStructure

/-
# Structural half of H1 for the Erdős #1052 reduction PR 45425

`H1_of_finite : (∀ k ∈ [1,4], ∃ B, TernarySupport.Finite k B) → H1` for the exact
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1`.

* `extract`: a solution `(p, k, T)` of the balance with `B < p` gives `Data k B T`. Closure,
  uniqueness and simplicity come from the merged `facts` (applied to the balance with `2^(3k+1)`
  moved to the left). The ternary count is `v₃(2^p+1) + spent T = 2k`. The reserved prime is a prime
  `r₀ ≡ 2 (mod 3)` of `(2^p+1)/3` (merged `exists_quot_mod`, `exists_prime_mod3`); the order of `2`
  modulo `r₀` is a multiple of `p`, so `r₀ > p > B`. The window is
  `(2^p+1) · weight T = (9/8)^k · 2^p` with `B < 2^p`.
* `gap`: `Gap` from Graham's path bound (`partial_weight_of_leaf_bound`, verbatim from the merged
  proof of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1`, credit @i-kacba) with attachment points
  `tops K`, and `budget_leaf_bound`: leaves `2^h 3^j - 1` above `N` with `∑ j ≤ m` give at most one
  doubling chain per exponent, at most `m+1` exponents, so `((N+2)/(N-2))^(m+1)`.
-/

open scoped BigOperators

namespace TernaryStructure

open TernarySupport

section Graham

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti one_add_le_B)

/-- Same body as `SparseCard.chainWeight`. -/
def chainWeight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-- A partial search configuration consists of known primes K, possible attachment points T,
and a lower bound Y on each unknown parent at an attachment point.
(Verbatim `SparseCard.partial_weight_of_leaf_bound` of the merged proof of
`Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1`.) -/
theorem partial_weight_of_leaf_bound {P S K T : Finset ℕ} {Y : ℕ → ℕ} {C : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : K ⊆ P) (hY : ∀ t ∈ T, 2 ≤ Y t)
    (hchild : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ S → r ∣ p+1 → r ∈ P)
    (huniq : ∀ t ∈ P, ∀ p ∈ P, ∀ q ∈ P, t ∣ p+1 → t ∣ q+1 → p=q)
    (hattach : ∀ p ∈ P \ K, ∀ c ∈ K, c ∣ p+1 → c ∈ T ∧ Y c ≤ p)
    (hbound : ∀ F ⊆ P \ K, (∀ p ∈ F, 2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ S) →
      (∏ p ∈ F, chainWeight p) ≤ C) :
    (∏ p ∈ P, (1+1/(p:ℚ))) ≤ (∏ p ∈ K, (1+1/(p:ℚ))) * (∏ t ∈ T, chainWeight (Y t)) * C := by
  classical
  let R := P \ K
  obtain ⟨g,hg⟩ := exists_child S
  have hRP {p} (hp : p ∈ R) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have hdouble {p} (hp : p ∈ R) (hgp : g p ∈ P) : 2 * g p ≤ p+1 :=
    two_mul_le (hP _ hgp).1 (hP _ hgp).2 (hP _ (hRP hp)).1 (hP _ (hRP hp)).2 (hg p).1
  have hinj {p q} (hp : p ∈ R) (hq : q ∈ R) (hgp : g p ∈ P) (he : g p = g q) : p=q :=
    huniq _ hgp _ (hRP hp) _ (hRP hq) (hg p).1 (he ▸ (hg q).1)
  let L := R.filter (fun p => g p ∉ R)
  have hpath : (∏ p ∈ R, (1+1/(p:ℚ))) ≤ ∏ p ∈ L, chainWeight p :=
    path_bound g chainWeight R.card R rfl (fun p hp => (hP _ (hRP hp)).1.pos)
      (fun p hp hgp => by have := hdouble hp (hRP hgp); have := (hP _ (hRP hgp)).1.two_le; omega)
      (fun _ hp _ hq hgp he => hinj hp hq (hRP hgp) he)
      (fun _ hp => one_add_le_B (hP _ (hRP hp)).1.two_le)
      (fun _ hp hgp => B_step (hP _ (hRP hgp)).1.two_le (hdouble hp (hRP hgp)))
  let A := L.filter (fun p => g p ∈ K)
  let F := L.filter (fun p => g p ∉ K)
  have hAL {p} (hp : p ∈ A) : p ∈ R ∧ g p ∈ K := by
    obtain ⟨hl,hc⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_filter.mp hl).1,hc⟩
  have hopen {p} (hp : p ∈ A) : g p ∈ T ∧ Y (g p) ≤ p :=
    hattach _ (hAL hp).1 _ (hAL hp).2 (hg p).1
  have hweight {p} (hp : 2 ≤ p) : 1 ≤ chainWeight p :=
    (show (1:ℚ) ≤ 1+1/(p:ℚ) by linarith [show (0:ℚ) ≤ 1/(p:ℚ) by positivity]).trans (one_add_le_B hp)
  have ha : (∏ p ∈ A, chainWeight p) ≤ ∏ t ∈ T, chainWeight (Y t) := calc
    _ ≤ ∏ p ∈ A, chainWeight (Y (g p)) := Finset.prod_le_prod
      (fun p hp => (hweight (hP _ (hRP (hAL hp).1)).1.two_le).trans' zero_le_one)
      (fun p hp => B_anti (hY _ (hopen hp).1) (hopen hp).2)
    _ = ∏ t ∈ A.image g, chainWeight (Y t) := by
      rw [Finset.prod_image (fun p hp q hq he =>
        hinj (hAL hp).1 (hAL hq).1 (hK (hAL hp).2) he)]
    _ ≤ _ := by
      have ht : A.image g ⊆ T := fun t ht => by
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht; exact (hopen hp).1
      exact Finset.prod_le_prod_of_subset_of_one_le ht (fun t ht' => zero_le_one.trans (hweight (hY _ (ht ht'))))
        (fun t ht' _ => hweight (hY _ ht'))
  have hFR {p} (hp : p ∈ F) : p ∈ R ∧ g p = 1 := by
    obtain ⟨hl,hgK⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr,hnr⟩ := Finset.mem_filter.mp hl
    refine ⟨hr, by_contra (fun h => ?_)⟩
    obtain ⟨hpr,h2,hs⟩ := (hg p).2.2.1 h
    exact hnr (Finset.mem_sdiff.mpr ⟨hchild _ (hRP hr) _ hpr h2 hs (hg p).1,hgK⟩)
  have hf := hbound F (fun p hp => (hFR hp).1) (fun p hp => by
    have hpm := hP _ (hRP (hFR hp).1)
    exact ⟨even_iff_two_dvd.mp ((hpm.1.odd_of_ne_two hpm.2).add_one), (hg p).2.1 (hFR hp).2⟩)
  have hf0 : 0 ≤ ∏ p ∈ F, chainWeight p := Finset.prod_nonneg (fun p hp =>
    zero_le_one.trans (hweight (hP _ (hRP (hFR hp).1)).1.two_le))
  have ht0 : 0 ≤ ∏ t ∈ T, chainWeight (Y t) := Finset.prod_nonneg (fun t ht => zero_le_one.trans (hweight (hY _ ht)))
  have hsplit : (∏ p ∈ A, chainWeight p) * (∏ p ∈ F, chainWeight p) = ∏ p ∈ L, chainWeight p :=
    Finset.prod_filter_mul_prod_filter_not L (fun p => g p ∈ K) chainWeight
  rw [← hsplit] at hpath
  have h := hpath.trans (mul_le_mul ha hf hf0 ht0)
  have hK0 : 0 ≤ ∏ p ∈ K, (1+1/(p:ℚ)) := Finset.prod_nonneg (fun p hp => by positivity)
  have hfull := mul_le_mul_of_nonneg_right h hK0
  rw [Finset.prod_sdiff hK] at hfull
  calc
    _ ≤ ((∏ t ∈ T, chainWeight (Y t)) * C) *
        (∏ p ∈ K, (1+1/(p:ℚ))) := hfull
    _ = _ := by ring

/-- A ternary leaf: `p+1` is even and `3` is its only odd prime factor. -/
abbrev IsLeaf (p : ℕ) : Prop :=
  2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ ({3} : Finset ℕ)

/-- Canonical leaf form `p+1 = 2^v₂(p+1) 3^v₃(p+1)` (after `FixedLeaf.leaf_form` with `q = 3`). -/
theorem leaf_form {p : ℕ} (hp : IsLeaf p) :
    p+1 = 2^(p+1).factorization 2 * 3^(p+1).factorization 3 := by
  have hm : p+1 ≠ 0 := by omega
  set c := ordCompl[2] (p+1) with hc
  have he : 2^(p+1).factorization 2 * c = p+1 := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, mul_zero] at he; omega
  have hcq : c = 3 ^ c.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hc0
    intro d hd hdc
    have hd2 : d ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two hm hdc
    exact Finset.mem_singleton.mp (hp.2 d hd hd2 (hdc.trans (Dvd.intro_left _ he)))
  obtain ⟨n, hn⟩ : ∃ n, c = 3^n := ⟨_, hcq⟩
  have h3 : (p+1).factorization 3 = n := by
    rw [← he, hn, Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
      Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
    simp
  rw [h3, ← hn, he]

/-- Equal ternary exponent and `p < p'` force `2p+1 ≤ p'` (the shifts double). -/
theorem fiber_double {p p' : ℕ} (hp : IsLeaf p) (hp' : IsLeaf p')
    (hv : (p+1).factorization 3 = (p'+1).factorization 3) (hlt : p < p') : 2*p+1 ≤ p' := by
  have e := leaf_form hp
  have e' := leaf_form hp'
  rw [hv] at e
  set Q := 3 ^ (p'+1).factorization 3
  set h := (p+1).factorization 2
  set h' := (p'+1).factorization 2
  have hQ : 0 < Q := pow_pos (by norm_num) _
  have hhh : h < h' := by
    by_contra hge
    rw [not_lt] at hge
    have h1 := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by norm_num : 0 < 2) hge)
    omega
  have h2 := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by norm_num : 0 < 2) hhh)
  have h3 : 2*(p+1) ≤ p'+1 := by
    calc 2*(p+1) = 2^(h+1) * Q := by rw [e, pow_succ]; ring
      _ ≤ 2^h' * Q := h2
      _ = p'+1 := e'.symm
  omega

/-- Leaves above `N` with ternary exponents summing to at most `m`: one doubling chain per
exponent and at most `m+1` exponents. -/
theorem budget_leaf_bound {N m : ℕ} (hN : 4 ≤ N) {F : Finset ℕ}
    (hmin : ∀ p ∈ F, N < p) (hform : ∀ p ∈ F, IsLeaf p)
    (hsum : ∑ p ∈ F, (p+1).factorization 3 ≤ m) :
    ∏ p ∈ F, chainWeight p ≤ (((N:ℚ)+2)/((N:ℚ)-2))^(m+1) := by
  classical
  let v : ℕ → ℕ := fun p => (p+1).factorization 3
  let J := F.image v
  have hN' : (4:ℚ) ≤ N := by exact_mod_cast hN
  have hc : (1:ℚ) ≤ ((N:ℚ)+2)/((N:ℚ)-2) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hfib : ∀ j ∈ J, ∏ p ∈ F.filter (fun p => v p = j), chainWeight p ≤
      ((N:ℚ)+2)/((N:ℚ)-2) := by
    intro j _
    set G := F.filter (fun p => v p = j)
    have hG (p) (hp : p ∈ G) := Finset.mem_filter.mp hp
    have h := tail_bound G.card G (N+1) rfl (by omega)
      (fun p hp => hmin p (hG p hp).1)
      (fun p hp p' hp' hlt => fiber_double (hform p (hG p hp).1) (hform p' (hG p' hp').1)
        ((hG p hp).2.trans (hG p' hp').2.symm) hlt)
    have eq : (((N+1:ℕ):ℚ)+1)/(((N+1:ℕ):ℚ)-3) = ((N:ℚ)+2)/((N:ℚ)-2) := by
      push_cast; ring
    rw [eq] at h
    exact h
  have hJ : J.card ≤ m+1 := by
    have hpos : (J.filter (fun j => j ≠ 0)).card ≤ m := calc
      (J.filter (fun j => j ≠ 0)).card = ∑ j ∈ J.filter (fun j => j ≠ 0), 1 :=
          Finset.card_eq_sum_ones _
      _ ≤ ∑ j ∈ J.filter (fun j => j ≠ 0), j :=
          Finset.sum_le_sum (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
      _ ≤ ∑ j ∈ J, j := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ j ∈ J, ∑ p ∈ F.filter (fun p => v p = j), v p := Finset.sum_le_sum (fun j hj => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨hp, rfl⟩))
      _ = ∑ p ∈ F, v p := Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem v hp) v
      _ ≤ m := hsum
    have hzero : (J.filter (fun j => ¬ j ≠ 0)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun a ha b hb => by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
    have := Finset.card_filter_add_card_filter_not (s := J) (fun j => j ≠ 0)
    omega
  rw [← Finset.prod_fiberwise_of_maps_to (g := v) (t := J) (fun p hp => Finset.mem_image_of_mem v hp)]
  calc _ ≤ ∏ j ∈ J, ((N:ℚ)+2)/((N:ℚ)-2) := Finset.prod_le_prod
        (fun j _ => Finset.prod_nonneg (fun p hp => by
          have : (N:ℚ) < p := by exact_mod_cast hmin p (Finset.mem_filter.mp hp).1
          exact div_nonneg (by linarith) (by linarith))) hfib
    _ = (((N:ℚ)+2)/((N:ℚ)-2))^J.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ hc hJ

end Graham

/-- The coarse Graham envelope for every `Data` set. -/
theorem gap {k B : ℕ} (hk : 1 ≤ k) {X : Finset ℕ} (c : Data k B X) : Gap k X := by
  classical
  intro K hK N hN hmiss
  have hsplit : spent (X \ K) + spent K = spent X := Finset.sum_sdiff hK
  have hbudget := c.budget
  have hleaf : ∀ F ⊆ X \ K, (∀ p ∈ F, IsLeaf p) →
      (∏ p ∈ F, chainWeight p) ≤ (((N:ℚ)+2)/((N:ℚ)-2))^(2*k - spent K) := by
    intro F hF hform
    have h1 : ∑ p ∈ F, (p+1).factorization 3 ≤ spent (X \ K) := Finset.sum_le_sum_of_subset hF
    have h := budget_leaf_bound (m := 2*k - 1 - spent K) hN (fun p hp => hmiss p (hF hp)) hform
      (by omega)
    rwa [show 2*k - 1 - spent K + 1 = 2*k - spent K by omega] at h
  have hbound := partial_weight_of_leaf_bound (P := X) (S := ({3} : Finset ℕ)) (K := K)
    (T := tops K) (Y := fun _ => N+1) (C := (((N:ℚ)+2)/((N:ℚ)-2))^(2*k - spent K))
    (fun r hr => ⟨(c.prime r hr).1, by have := (c.prime r hr).2; omega⟩) hK (fun _ _ => by omega)
    (fun r hr t ht ht2 ht3 hd => (c.closed r hr t ht ht2 (by simpa using ht3) hd).1)
    c.unique
    (fun r hr t ht hd => ⟨Finset.mem_filter.mpr ⟨ht, fun u hu hdu =>
      (Finset.mem_sdiff.mp hr).2
        ((c.unique t (hK ht) r (Finset.mem_sdiff.mp hr).1 u (hK hu) hd hdu).symm ▸ hu)⟩,
      hmiss r hr⟩)
    hleaf
  have chain : chainWeight (N+1) = ((N:ℚ)+2)/N := by simp [chainWeight]; ring
  rw [Finset.prod_const, chain] at hbound
  calc weight X ≤ _ := hbound
    _ = weight K * envelope k N K := by unfold weight envelope; ring

/-- A prime `q ≠ 3` dividing `2^p+1` (`p` prime) exceeds `p`: the order of `2` mod `q` divides
`2p`, it is not `1` or `2` (else `q ∣ 3`), so `p` divides it and it divides `q-1`.
(Order argument as in PR #56545.) -/
theorem lt_of_dvd_two_pow_add_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (hd : q ∣ 2^p+1) : p < q := by
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2^p := dvd_pow_self 2 hp.ne_zero
    omega
  have hz : ((2^p+1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod q)^p = -1 := by linear_combination hz
  have hone : (2 : ZMod q)^(2*p) = 1 := by rw [pow_mul', hneg]; norm_num
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h')
  have ho : orderOf (2 : ZMod q) ∣ 2*p := orderOf_dvd_of_pow_eq_one hone
  have hpo : p ∣ orderOf (2 : ZMod q) := by
    by_contra hpo
    have hcop : Nat.Coprime (orderOf (2 : ZMod q)) p :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpo).symm
    have h4 : (2 : ZMod q)^2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hcop.dvd_of_dvd_mul_right ho)
    have h3 : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination h4
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3)
  have hcard := ZMod.orderOf_dvd_card_sub_one h2ne
  have hle : p ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) (hpo.trans hcard)
  have := hq.two_le
  omega

/-- A solution of the balance with `B < p` is a `Data k B` set. -/
theorem extract {p k B : ℕ} (hp : p.Prime) (h400 : 400 < p) (hp3 : p % 3 = 2) (hk4 : k ≤ 4)
    (hB : B < p) {T : Finset ℕ}
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (E : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r)) : Data k B T := by
  classical
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h9 : (9:ℕ)^k = 3^(2*k) := by rw [pow_mul]; norm_num
  -- `facts` on the balance with the binary factor `2^(3k+1)` moved to the left
  have hpow : 2^(p+1) = 2^(p-3*k) * 2^(3*k+1) := by rw [← pow_add]; congr 1; omega
  have E' : (2^p+1) * 2^(3*k+1) * ∏ r ∈ T, (r+1) = 2^(p+1) * 9^k * ∏ r ∈ T, r := by
    rw [hpow, mul_right_comm, E]; ring
  have hK : ∀ c : ℕ, c.Prime → c ∣ 9^k → c ∈ ({3} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
      (hc.dvd_of_dvd_pow (h9 ▸ hd)))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    (fun r hr => ⟨(hT r hr).1, by have := (hT r hr).2.1; omega⟩) hK E'
  have hn3 {t : ℕ} (ht : t ≠ 3) : t ∉ ({3} : Finset ℕ) := by simpa using ht
  -- the reserved prime `r₀ ≡ 2 (mod 3)` of `(2^p+1)/3`
  obtain ⟨d, s, dm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z := 2) hodd
  change 1+2^p = 3*d at s
  change d%3 = p%3 at dm
  obtain ⟨r, rp, rd, rm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 d (dm.trans hp3)
  have rSeed : r ∣ 2^p+1 := rd.trans ⟨3, by rw [Nat.add_comm, s, Nat.mul_comm]⟩
  have r3 : r ≠ 3 := by omega
  have r2 : r ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2^p := dvd_pow_self 2 hp.ne_zero
    omega
  have rbig : p < r := lt_of_dvd_two_pow_add_one hp rp r3 rSeed
  have rT : r ∈ T := by
    have inRight : r ∣ 2^(p-3*k)*9^k*(∏ q ∈ T, q) := E ▸ dvd_mul_of_dvd_left rSeed _
    have no2 : ¬ r ∣ 2^(p-3*k) := fun h =>
      r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h))
    have no9 : ¬ r ∣ 9^k := fun h => r3 (Finset.mem_singleton.mp (hK r rp h))
    have inProd := (rp.dvd_mul.mp inRight).resolve_left (fun h => (rp.dvd_mul.mp h).elim no2 no9)
    obtain ⟨q, hq, dq⟩ := (rp.prime.dvd_finsetProd_iff _).mp inProd
    exact ((Nat.prime_dvd_prime_iff_eq rp (hT q hq).1).mp dq) ▸ hq
  have r3d : 1 ≤ (r+1).factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp (by omega)
  have hcap : spent (T.filter (· ≤ B)) + (r+1).factorization 3 ≤ spent T := by
    have hnot : r ∉ T.filter (· ≤ B) := fun h => by have := (Finset.mem_filter.mp h).2; omega
    have hsub : insert r (T.filter (· ≤ B)) ⊆ T := Finset.insert_subset rT (Finset.filter_subset _ _)
    have := Finset.sum_le_sum_of_subset (f := fun r => (r+1).factorization 3) hsub
    rw [Finset.sum_insert hnot] at this
    unfold spent
    omega
  -- the ternary count `v₃(2^p+1) + spent T = 2k`
  have hA0 : ∀ r ∈ T, r+1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have hP0 : (∏ r ∈ T, (r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hA0
  have hD0 : (∏ r ∈ T, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r hr => (hT r hr).1.ne_zero)
  have hA3 : (∏ r ∈ T, (r+1)).factorization 3 = spent T := by
    rw [Nat.factorization_prod hA0, Finsupp.finsetSum_apply]; rfl
  have hD3 : (∏ r ∈ T, r).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨q, hq, hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hT q hq).1).mp hd
    have := (hT q hq).2.1
    omega
  have h3seed : 1 ≤ (2^p+1).factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp ⟨d, by rw [Nat.add_comm]; exact s⟩
  have hcount : (2^p+1).factorization 3 + spent T = 2*k := by
    have h := congrArg (fun n => n.factorization 3) E
    rw [Nat.factorization_mul (by positivity) hP0, Nat.factorization_mul (by positivity) hD0,
      Nat.factorization_mul (by positivity) (by positivity), h9] at h
    simp only [Finsupp.coe_add, Pi.add_apply, hA3, hD3, Nat.factorization_pow,
      Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at h
    norm_num at h
    omega
  -- the weight window: `(2^p+1) · weight T = (9/8)^k · 2^p`
  have hEq : ((2:ℚ)^p+1) * ∏ r ∈ T, ((r:ℚ)+1) = 2^(p-3*k) * 9^k * ∏ r ∈ T, (r:ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have hDpos : (0:ℚ) < ∏ r ∈ T, (r:ℚ) :=
    Finset.prod_pos (fun r hr => by exact_mod_cast (hT r hr).1.pos)
  have hw : weight T * ∏ r ∈ T, (r:ℚ) = ∏ r ∈ T, ((r:ℚ)+1) := by
    rw [weight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have : (r:ℚ) ≠ 0 := by exact_mod_cast (hT r hr).1.ne_zero
    field_simp
  have h2p : (2:ℚ)^p = 2^(p-3*k) * 8^k := by
    rw [show (8:ℚ)^k = 2^(3*k) by rw [pow_mul]; norm_num, ← pow_add]
    congr 1
    omega
  have key : ((2:ℚ)^p+1) * weight T = target k * 2^p := by
    apply mul_right_cancel₀ hDpos.ne'
    rw [mul_assoc, hw, hEq, target, h2p, div_pow]
    field_simp
  have ht : 0 < target k := by unfold target; positivity
  have hBp : (B:ℚ) < 2^p := by exact_mod_cast hB.trans Nat.lt_two_pow_self
  have h2pos : (0:ℚ) < 2^p := by positivity
  refine ⟨fun r hr => ⟨(hT r hr).1, (hT r hr).2.1⟩, fun r hr => (hT r hr).2.2,
    fun r hr t ht ht2 ht3 hd => ⟨F1 t ht ht2 (hn3 ht3) r hr hd, F6 t ht ht2 (hn3 ht3) r hr⟩,
    fun t ht r hr u hu hd hd' => F3 t (hT t ht).1 (by have := (hT t ht).2.1; omega)
      (hn3 (by have := (hT t ht).2.1; omega)) r hr u hu hd hd',
    by omega, by omega, ?_, ?_⟩
  · have hpos : 0 < ((2:ℚ)^p+1) * (((B:ℚ)+1) * weight T - B * target k) := by
      have e : ((2:ℚ)^p+1) * (((B:ℚ)+1) * weight T - B * target k) = target k * (2^p - B) := by
        linear_combination ((B:ℚ)+1) * key
      rw [e]
      exact mul_pos ht (by linarith)
    have := pos_of_mul_pos_right hpos (by positivity)
    linarith
  · nlinarith

/-- The exact H1 of PR 45425 from one finite certificate per `k`. -/
theorem H1_of_finite (h : ∀ k, 1 ≤ k → k ≤ 4 → ∃ B, Finite k B) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1.H1 := by
  obtain ⟨B1, f1⟩ := h 1 (by norm_num) (by norm_num)
  obtain ⟨B2, f2⟩ := h 2 (by norm_num) (by norm_num)
  obtain ⟨B3, f3⟩ := h 3 (by norm_num) (by norm_num)
  obtain ⟨B4, f4⟩ := h 4 (by norm_num) (by norm_num)
  refine ⟨max 400 (max (max B1 B2) (max B3 B4)), ?_⟩
  intro p hp h400 hp3 k hk1 hk4 T hT E
  by_contra! hbig
  simp only [max_lt_iff] at hbig
  have run (B : ℕ) (hB : B < p) (fin : Finite k B) : False := by
    have c := extract hp h400 hp3 hk4 hB hT E
    exact fin T c (gap hk1 c)
  interval_cases k
  · exact run B1 (by omega) f1
  · exact run B2 (by omega) f2
  · exact run B3 (by omega) f3
  · exact run B4 (by omega) f4

end TernaryStructure

end

section -- BalanceProfile

/- Finite reduction for a general balance with terminal exponents `s` and `v`.
The seven-threes branch of #45425 uses `(s,v)=(11,7)`. -/

open scoped BigOperators

namespace BalanceProfile

open TernarySupport (weight tops spent excluded)
open TernaryStructure (IsLeaf chainWeight partial_weight_of_leaf_bound budget_leaf_bound lt_of_dvd_two_pow_add_one)

def target (s v : ℕ) : ℚ := (3:ℚ)^v / 2^s

structure Data (s v B : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ r ∈ X, r.Prime ∧ 3 < r
  excl : ∀ r ∈ X, r ∉ excluded
  closed : ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ X ∧ ¬ t*t ∣ r+1
  unique : ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r+1 → t ∣ u+1 → r = u
  budget : spent X ≤ v - 1
  cap : spent (X.filter (· ≤ B)) ≤ v - 2
  window : (B:ℚ) * target s v < ((B:ℚ)+1) * weight X ∧ weight X < target s v

/-- Attachment factor per open top times one doubling leaf chain per possible ternary exponent. -/
def envelope (v N : ℕ) (K : Finset ℕ) : ℚ :=
  (((N:ℚ)+2)/N)^(tops K).card * (((N:ℚ)+2)/((N:ℚ)-2))^(v - spent K)

/-- What the structural half supplies for every `K ⊆ X` and horizon `N` (no upper limit on `N`). -/
def Gap (v : ℕ) (X : Finset ℕ) : Prop := ∀ K ⊆ X, ∀ N : ℕ, 4 ≤ N →
  (∀ r ∈ X \ K, N < r) → weight X ≤ weight K * envelope v N K

/-- The finite certificate for a terminal pair `(s,v)`. -/
def Finite (s v B : ℕ) : Prop := ∀ X : Finset ℕ, Data s v B X → Gap v X → False

/-- The least unseen prime `r` of `X` (above the known part `K`) has `r+1 = 2^h 3^j ∏ U` with
`h ≥ 1`, `j = v₃(r+1)` and `U` a set of tops of `K`. -/
theorem Data.least_shift {s v B r : ℕ} {X K : Finset ℕ} (c : Data s v B X)
    (hK : K ⊆ X) (hr : r ∈ X \ K) (hmin : ∀ t ∈ X \ K, r ≤ t) :
    ∃ h : ℕ, 1 ≤ h ∧ ∃ U ⊆ tops K, r+1 = 2^h * 3^(r+1).factorization 3 * ∏ t ∈ U, t := by
  classical
  let n := r+1
  have hrx := (Finset.mem_sdiff.mp hr).1
  have hro := c.prime r hrx
  have hr2 : r ≠ 2 := by have := hro.2; omega
  have hn : n ≠ 0 := by dsimp [n]; omega
  have h2d : 2 ∣ n := even_iff_two_dvd.mp ((hro.1.odd_of_ne_two hr2).add_one)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn⟩
  let A := n.primeFactors.erase 2
  let U := A.erase 3
  have ht {t} (hm : t ∈ U) : t ∈ tops K ∧ n.factorization t = 1 := by
    obtain ⟨ht3, hA⟩ := Finset.mem_erase.mp hm
    obtain ⟨ht2, hpf⟩ := Finset.mem_erase.mp hA
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hd := Nat.dvd_of_mem_primeFactors hpf
    obtain ⟨htX, hsq⟩ := c.closed r hrx t hpr ht2 ht3 hd
    have hh := TernarySupport.two_mul_le_succ hpr ht2 hro.1 hr2 hd
    have htK : t ∈ K := by
      by_contra hnot
      have := hmin t (Finset.mem_sdiff.mpr ⟨htX, hnot⟩)
      have := hpr.two_le
      omega
    refine ⟨Finset.mem_filter.mpr ⟨htK, fun u hu hdu =>
      (Finset.mem_sdiff.mp hr).2 ((c.unique t htX r hrx u (hK hu) hd hdu).symm ▸ hu)⟩, ?_⟩
    have hpos := hpr.factorization_pos_of_dvd hn hd
    have hsq' : ¬ t^2 ∣ n := by simpa only [pow_two] using hsq
    have hlt : ¬ 2 ≤ n.factorization t := fun h => hsq' ((hpr.pow_dvd_iff_le_factorization hn).mpr h)
    omega
  have hprod : (∏ t ∈ U, t^n.factorization t) = ∏ t ∈ U, t :=
    Finset.prod_congr rfl (fun t hm => by rw [(ht hm).2, pow_one])
  have hself : (∏ t ∈ n.primeFactors, t^n.factorization t) = n :=
    Nat.prod_factorization_pow_eq_self hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hself
  change 2^n.factorization 2 * (∏ t ∈ A, t^n.factorization t) = n at hself
  refine ⟨_, Nat.prime_two.factorization_pos_of_dvd hn h2d, U, fun t hm => (ht hm).1, ?_⟩
  by_cases h3A : 3 ∈ A
  · rw [← Finset.mul_prod_erase _ _ h3A] at hself
    change 2^n.factorization 2 * (3^n.factorization 3 * ∏ t ∈ U, t^n.factorization t) = n at hself
    simpa only [← mul_assoc, hprod] using hself.symm
  · have hu : U = A := Finset.erase_eq_of_notMem h3A
    have h30 : n.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h3 =>
      h3A (Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩⟩))
    rw [← hu, hprod] at hself
    change n = 2^n.factorization 2 * 3^n.factorization 3 * ∏ t ∈ U, t
    rw [h30, pow_zero, mul_one]
    exact hself.symm

/-- The coarse Graham envelope for every `Data` set. -/
theorem gap {s v B : ℕ} (hv : 1 ≤ v) {X : Finset ℕ} (c : Data s v B X) : Gap v X := by
  classical
  intro K hK N hN hmiss
  have hsplit : spent (X \ K) + spent K = spent X := Finset.sum_sdiff hK
  have hbudget := c.budget
  have hleaf : ∀ F ⊆ X \ K, (∀ p ∈ F, IsLeaf p) →
      (∏ p ∈ F, chainWeight p) ≤ (((N:ℚ)+2)/((N:ℚ)-2))^(v - spent K) := by
    intro F hF hform
    have h1 : ∑ p ∈ F, (p+1).factorization 3 ≤ spent (X \ K) := Finset.sum_le_sum_of_subset hF
    have h := budget_leaf_bound (m := v - 1 - spent K) hN (fun p hp => hmiss p (hF hp)) hform
      (by omega)
    rwa [show v - 1 - spent K + 1 = v - spent K by omega] at h
  have hbound := partial_weight_of_leaf_bound (P := X) (S := ({3} : Finset ℕ)) (K := K)
    (T := tops K) (Y := fun _ => N+1) (C := (((N:ℚ)+2)/((N:ℚ)-2))^(v - spent K))
    (fun r hr => ⟨(c.prime r hr).1, by have := (c.prime r hr).2; omega⟩) hK (fun _ _ => by omega)
    (fun r hr t ht ht2 ht3 hd => (c.closed r hr t ht ht2 (by simpa using ht3) hd).1)
    c.unique
    (fun r hr t ht hd => ⟨Finset.mem_filter.mpr ⟨ht, fun u hu hdu =>
      (Finset.mem_sdiff.mp hr).2
        ((c.unique t (hK ht) r (Finset.mem_sdiff.mp hr).1 u (hK hu) hd hdu).symm ▸ hu)⟩,
      hmiss r hr⟩)
    hleaf
  have chain : chainWeight (N+1) = ((N:ℚ)+2)/N := by simp [chainWeight]; ring
  rw [Finset.prod_const, chain] at hbound
  calc weight X ≤ _ := hbound
    _ = weight K * envelope v N K := by unfold weight envelope; ring

/-- A solution of the balance with `B < p` is a `Data s v B` set. -/
theorem extract {p s v B : ℕ} (hp : p.Prime) (h400 : 400 < p) (hp3 : p % 3 = 2) (hs : s ≤ p)
    (hB : B < p) {T : Finset ℕ}
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (E : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-s)*3^v*(∏ r ∈ T, r)) : Data s v B T := by
  classical
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  -- Match the merged balance lemma by moving a binary factor to the left.
  have hpow : 2^(p+1) = 2^(p-s) * 2^(s+1) := by rw [← pow_add]; congr 1; omega
  have E' : (2^p+1) * 2^(s+1) * ∏ r ∈ T, (r+1) = 2^(p+1) * 3^v * ∏ r ∈ T, r := by
    rw [hpow, mul_right_comm, E]; ring
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^v → c ∈ ({3} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
      (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    (fun r hr => ⟨(hT r hr).1, by have := (hT r hr).2.1; omega⟩) hK E'
  have hn3 {t : ℕ} (ht : t ≠ 3) : t ∉ ({3} : Finset ℕ) := by simpa using ht
  -- the reserved prime `r₀ ≡ 2 (mod 3)` of `(2^p+1)/3`
  obtain ⟨d, hsource, dm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z := 2) hodd
  change 1+2^p = 3*d at hsource
  change d%3 = p%3 at dm
  obtain ⟨r, rp, rd, rm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 d (dm.trans hp3)
  have rSeed : r ∣ 2^p+1 := rd.trans ⟨3, by rw [Nat.add_comm, hsource, Nat.mul_comm]⟩
  have r3 : r ≠ 3 := by omega
  have r2 : r ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2^p := dvd_pow_self 2 hp.ne_zero
    omega
  have rbig : p < r := lt_of_dvd_two_pow_add_one hp rp r3 rSeed
  have rT : r ∈ T := by
    have inRight : r ∣ 2^(p-s)*3^v*(∏ q ∈ T, q) := E ▸ dvd_mul_of_dvd_left rSeed _
    have no2 : ¬ r ∣ 2^(p-s) := fun h =>
      r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h))
    have no9 : ¬ r ∣ 3^v := fun h => r3 (Finset.mem_singleton.mp (hK r rp h))
    have inProd := (rp.dvd_mul.mp inRight).resolve_left (fun h => (rp.dvd_mul.mp h).elim no2 no9)
    obtain ⟨q, hq, dq⟩ := (rp.prime.dvd_finsetProd_iff _).mp inProd
    exact ((Nat.prime_dvd_prime_iff_eq rp (hT q hq).1).mp dq) ▸ hq
  have r3d : 1 ≤ (r+1).factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp (by omega)
  have hcap : spent (T.filter (· ≤ B)) + (r+1).factorization 3 ≤ spent T := by
    have hnot : r ∉ T.filter (· ≤ B) := fun h => by have := (Finset.mem_filter.mp h).2; omega
    have hsub : insert r (T.filter (· ≤ B)) ⊆ T := Finset.insert_subset rT (Finset.filter_subset _ _)
    have := Finset.sum_le_sum_of_subset (f := fun r => (r+1).factorization 3) hsub
    rw [Finset.sum_insert hnot] at this
    unfold spent
    omega
  -- the ternary count `v₃(2^p+1) + spent T = v`
  have hA0 : ∀ r ∈ T, r+1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have hP0 : (∏ r ∈ T, (r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hA0
  have hD0 : (∏ r ∈ T, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r hr => (hT r hr).1.ne_zero)
  have hA3 : (∏ r ∈ T, (r+1)).factorization 3 = spent T := by
    rw [Nat.factorization_prod hA0, Finsupp.finsetSum_apply]; rfl
  have hD3 : (∏ r ∈ T, r).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨q, hq, hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hT q hq).1).mp hd
    have := (hT q hq).2.1
    omega
  have h3seed : 1 ≤ (2^p+1).factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp ⟨d, by rw [Nat.add_comm]; exact hsource⟩
  have hcount : (2^p+1).factorization 3 + spent T = v := by
    have h := congrArg (fun n => n.factorization 3) E
    rw [Nat.factorization_mul (by positivity) hP0, Nat.factorization_mul (by positivity) hD0,
      Nat.factorization_mul (by positivity) (by positivity)] at h
    simp only [Finsupp.coe_add, Pi.add_apply, hA3, hD3, Nat.factorization_pow,
      Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at h
    norm_num at h
    omega
  -- the weight window: `(2^p+1) · weight T = (3^v/2^s) · 2^p`
  have hEq : ((2:ℚ)^p+1) * ∏ r ∈ T, ((r:ℚ)+1) = 2^(p-s) * 3^v * ∏ r ∈ T, (r:ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have hDpos : (0:ℚ) < ∏ r ∈ T, (r:ℚ) :=
    Finset.prod_pos (fun r hr => by exact_mod_cast (hT r hr).1.pos)
  have hw : weight T * ∏ r ∈ T, (r:ℚ) = ∏ r ∈ T, ((r:ℚ)+1) := by
    rw [weight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have : (r:ℚ) ≠ 0 := by exact_mod_cast (hT r hr).1.ne_zero
    field_simp
  have h2p : (2:ℚ)^p = 2^(p-s) * 2^s := by rw [← pow_add, Nat.sub_add_cancel hs]
  have key : ((2:ℚ)^p+1) * weight T = target s v * 2^p := by
    apply mul_right_cancel₀ hDpos.ne'
    rw [mul_assoc, hw, hEq, target, h2p]
    field_simp
  have ht : 0 < target s v := by unfold target; positivity
  have hBp : (B:ℚ) < 2^p := by exact_mod_cast hB.trans Nat.lt_two_pow_self
  have h2pos : (0:ℚ) < 2^p := by positivity
  refine ⟨fun r hr => ⟨(hT r hr).1, (hT r hr).2.1⟩, fun r hr => (hT r hr).2.2,
    fun r hr t ht ht2 ht3 hd => ⟨F1 t ht ht2 (hn3 ht3) r hr hd, F6 t ht ht2 (hn3 ht3) r hr⟩,
    fun t ht r hr u hu hd hd' => F3 t (hT t ht).1 (by have := (hT t ht).2.1; omega)
      (hn3 (by have := (hT t ht).2.1; omega)) r hr u hu hd hd',
    by omega, by omega, ?_, ?_⟩
  · have hpos : 0 < ((2:ℚ)^p+1) * (((B:ℚ)+1) * weight T - B * target s v) := by
      have e : ((2:ℚ)^p+1) * (((B:ℚ)+1) * weight T - B * target s v) = target s v * (2^p - B) := by
        linear_combination ((B:ℚ)+1) * key
      rw [e]
      exact mul_pos ht (by linarith)
    have := pos_of_mul_pos_right hpos (by positivity)
    linarith
  · nlinarith

private theorem even_target (k : ℕ) : target (3*k) (2*k) = TernarySupport.target k := by
  unfold target TernarySupport.target
  rw [pow_mul, pow_mul, div_pow]
  norm_num

theorem finite_even {k B : ℕ} (f : Finite (3*k) (2*k) B) : TernarySupport.Finite k B := by
  intro X c g
  have w := c.window
  rw [← even_target] at w
  exact f X ⟨c.prime, c.excl, c.closed, c.unique, c.budget, c.cap, w⟩ g

/-- The exact seven-threes hypothesis from a single finite certificate. -/
theorem H2_of_finite {B : ℕ} (fin : Finite 11 7 B) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1.H2 := by
  refine ⟨B, ?_⟩
  intro p hp h400 hp3 T hT E
  by_contra! hB
  have c : Data 11 7 B T := extract hp h400 hp3 (by omega) hB hT E
  exact fin T c (gap (by decide) c)

end BalanceProfile

end

section -- TernarySearchData

/-
# Least-step interface for the ternary balances of PR #45425 H1

The balance is `(2^p+1) ∏_T (r+1) = 2^(p-s) 3^v ∏_T r`, with `p > 2^bits`, `s = 3k`, `v = 2k`.
`X = T` is the squarefree support. `Steps s v bits X` and `Gap s v bits X` are everything that
`TernarySound.refute` uses about it.

* `Steps.least`: for `K = X ∩ [1, p)` with `p < 2^bits` the least unseen prime, `p + 1` is
  `2^j 3^w ∏ U` with `j ≥ 1`, `U ⊆ tops K` and `spent K + w + 2 ≤ v`. The `+ 2` covers the unit
  of `2^p + 1` and the unit of `r₀ + 1`, where `r₀ ≡ 2 (mod 3)` divides `2^p + 1` and
  `r₀ > 2^bits`.
* `Gap`: Graham's path estimate. If every prime of `X \ K` exceeds `N`, then
  `weight X ≤ weight K · ((N+2)/N)^|tops K| · ((N+2)/(N-2))^(v - spent K)`, which counts one
  leaf fibre `2^i 3^j` for `j = 0` and one for each remaining ternary unit. Combined with
  `weight X = 3^v / (2^s (1 + 2^-p))` and `p > bits`, this gives the strict inequality below.

`Data` collects the raw facts of the balance. `Data.steps` derives `Steps` from them.
-/

namespace TernaryData

/-- The six primes that the reduction removes from `T`. -/
def excl : Finset ℕ := {7, 17, 67, 83, 331, 661}

def weight (X : Finset ℕ) : ℚ := ∏ p ∈ X, (1 + 1/(p:ℚ))

/-- The primes of `K` that divide no shift `r + 1` with `r ∈ K`. -/
def tops (K : Finset ℕ) : Finset ℕ := K.filter (fun t => ∀ p ∈ K, ¬ t ∣ p+1)

/-- The ternary budget spent by the shifts of `K`. -/
def spent (K : Finset ℕ) : ℕ := ∑ p ∈ K, (p+1).factorization 3

/-- The search envelope stays above the floor `3^v / (2^s (1 + 2^-bits))`. -/
def Gap (s v bits : ℕ) (X : Finset ℕ) : Prop :=
  ∀ K ⊆ X, ∀ N : ℕ, 4 ≤ N → N < 2^bits → (∀ p ∈ X \ K, N < p) →
    (3:ℚ)^v * 2^bits < 2^s * (2^bits + 1) *
      (weight K * (((N:ℚ)+2)/N)^(tops K).card * (((N:ℚ)+2)/((N:ℚ)-2))^(v - spent K))

/-- The least-step interface. -/
structure Steps (s v bits : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ p ∈ X, p.Prime ∧ 3 < p ∧ p ∉ excl
  upper : 2^s * weight X < 3^v
  least : ∀ K ⊆ X, ∀ p ∈ X \ K, (∀ t ∈ K, t < p) → (∀ t ∈ X \ K, p ≤ t) → p < 2^bits →
    ∃ j w : ℕ, 1 ≤ j ∧ spent K + w + 2 ≤ v ∧ ∃ U ⊆ tops K, p+1 = 2^j * 3^w * ∏ t ∈ U, t

/-- What the kernel certificate proves for one `(s, v, bits)`. -/
def Finite (s v bits : ℕ) : Prop := ∀ X : Finset ℕ, Steps s v bits X → Gap s v bits X → False

/-- The raw facts of the balance for `p > 2^bits`. -/
structure Data (s v bits : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ p ∈ X, p.Prime ∧ 3 < p ∧ p ∉ excl
  closed : ∀ p ∈ X, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p+1 → r ∈ X ∧ ¬ r*r ∣ p+1
  unique : ∀ t ∈ X, ∀ p ∈ X, ∀ u ∈ X, t ∣ p+1 → t ∣ u+1 → p = u
  /-- `v₃(2^p+1) = 1`, so the shifts of `X` spend `v - 1`. -/
  three : spent X + 1 = v
  /-- `r₀ ≡ 2 (mod 3)` divides `2^p+1`, so `r₀ ≥ 2p+1 > 2^bits`. -/
  seed : ∃ r ∈ X, 2^bits < r ∧ 3 ∣ r+1
  upper : 2^s * weight X < 3^v

theorem Data.least_shift {s v bits : ℕ} {X K : Finset ℕ} (c : Data s v bits X) (hK : K ⊆ X)
    {p : ℕ} (hp : p ∈ X \ K) (hlt : ∀ t ∈ K, t < p) (hmin : ∀ t ∈ X \ K, p ≤ t)
    (hbits : p < 2^bits) :
    ∃ j w : ℕ, 1 ≤ j ∧ spent K + w + 2 ≤ v ∧ ∃ U ⊆ tops K, p+1 = 2^j * 3^w * ∏ t ∈ U, t := by
  classical
  let n := p+1
  obtain ⟨hpX, hpK⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hpp, hp3, -⟩ := c.prime p hpX
  have hn : n ≠ 0 := by omega
  have h2d : 2 ∣ n := even_iff_two_dvd.mp ((hpp.odd_of_ne_two (by omega)).add_one)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn⟩
  let A := n.primeFactors.erase 2
  let U := A.erase 3
  have ht {t} (hm : t ∈ U) : t ∈ tops K ∧ n.factorization t = 1 := by
    obtain ⟨ht3, hA⟩ := Finset.mem_erase.mp hm
    obtain ⟨ht2, hpf⟩ := Finset.mem_erase.mp hA
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hd := Nat.dvd_of_mem_primeFactors hpf
    obtain ⟨htX, hsq⟩ := c.closed p hpX t hpr ht2 ht3 hd
    have hle : t ≤ n := Nat.le_of_dvd (by omega) hd
    have htp : t < p := by
      rcases Nat.lt_or_ge t p with h | h
      · exact h
      · exfalso
        rcases Nat.eq_or_lt_of_le hle with h' | h'
        · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp (h' ▸ h2d); omega
        · have : t = p := by omega
          subst this
          exact hpr.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl t)).mp hd))
    have htK : t ∈ K := by
      by_contra hnot
      have := hmin t (Finset.mem_sdiff.mpr ⟨htX, hnot⟩)
      omega
    refine ⟨Finset.mem_filter.mpr ⟨htK, fun u hu hdu =>
      hpK ((c.unique t htX p hpX u (hK hu) hd hdu).symm ▸ hu)⟩, ?_⟩
    have hpos := hpr.factorization_pos_of_dvd hn hd
    have hsq' : ¬ t^2 ∣ n := by simpa only [pow_two] using hsq
    have hlt2 : ¬ 2 ≤ n.factorization t := fun h => hsq' ((hpr.pow_dvd_iff_le_factorization hn).mpr h)
    omega
  have hprod : (∏ t ∈ U, t^n.factorization t) = ∏ t ∈ U, t :=
    Finset.prod_congr rfl (fun t hm => by rw [(ht hm).2, pow_one])
  have hself := Nat.prod_factorization_pow_eq_self hn
  rw [Nat.prod_factorization_eq_prod_primeFactors, ← Finset.mul_prod_erase _ _ h2mem] at hself
  change 2^n.factorization 2 * (∏ t ∈ A, t^n.factorization t) = n at hself
  have hj : 1 ≤ n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hn h2d
  have hshift : p+1 = 2^n.factorization 2 * 3^n.factorization 3 * ∏ t ∈ U, t := by
    by_cases h3A : 3 ∈ A
    · rw [← Finset.mul_prod_erase _ _ h3A] at hself
      change 2^n.factorization 2 * (3^n.factorization 3 * ∏ t ∈ U, t^n.factorization t) = n at hself
      rw [← hprod, mul_assoc]; exact hself.symm
    · have hUA : U = A := Finset.erase_eq_of_notMem h3A
      have h3 : n.factorization 3 = 0 := by
        by_contra h0
        exact h3A (Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
          ⟨Nat.prime_three, Nat.dvd_of_factorization_pos h0, hn⟩⟩)
      rw [h3, pow_zero, mul_one, ← hprod, hUA]; exact hself.symm
  refine ⟨_, n.factorization 3, hj, ?_, U, fun t hm => (ht hm).1, hshift⟩
  -- the budget: `K`, `p` and `r₀` are disjoint parts of `X`
  obtain ⟨r, hrX, hrbig, hr3⟩ := c.seed
  have hrK : r ∉ K := fun h => by have := hlt r h; omega
  have hrp : r ≠ p := by omega
  have hr1 : 1 ≤ (r+1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (by omega) hr3
  have hsub : insert r (insert p K) ⊆ X :=
    Finset.insert_subset hrX (Finset.insert_subset hpX hK)
  have hle := Finset.sum_le_sum_of_subset (f := fun q => (q+1).factorization 3) hsub
  rw [Finset.sum_insert (by simp [hrp, hrK]), Finset.sum_insert hpK] at hle
  have := c.three
  unfold spent at this ⊢
  change (r+1).factorization 3 + (n.factorization 3 + ∑ x ∈ K, (x+1).factorization 3) ≤
    ∑ x ∈ X, (x+1).factorization 3 at hle
  omega

theorem Data.steps {s v bits : ℕ} {X : Finset ℕ} (c : Data s v bits X) : Steps s v bits X :=
  ⟨c.prime, c.upper, fun _ hK _ hp hlt hmin hbits => c.least_shift hK hp hlt hmin hbits⟩

end TernaryData

end

section -- TernaryCheck

/-
# Kernel-evaluable least-unseen search for the ternary balances of PR #45425 H1 (core Lean only)

The balance is `(2^p+1) ∏_T (r+1) = 2^(p-s) 3^v ∏_T r` with `p > 2^bits`; H1 has `s = 3k`,
`v = 2k`. It transcribes `../e1052_new_leaf_scan/least_budget.py`, which `replay.py` replays
exactly in Lean order.

A node `(num, den, tops, H, sp)` stands for `K = T ∩ [1, H]`: `num/den` is the weight of `K`,
`tops` lists the primes of `K` that divide no shift `r + 1` of `K`, and `sp` is at most the
3-adic budget `∑_K v₃(r+1)` spent by `K`.

The least unseen `p` lies in `(D, N]`. Its shift is `p + 1 = 2^j 3^e ∏ U` with `j ≥ 1`,
`U ⊆ tops` and `e ≤ v - 2 - sp`. Every such `p` that passes `keep` is a candidate. A candidate
is cut when the envelope already fails at `p - 1`, which is `least_budget.py`'s `break`.
Otherwise the search recurses on `(num (p+1), den p, p :: tops \ U, p, sp + e)`.
-/

namespace TernaryCheck

/-- `b^e % m` by base-256 digits of `e`, most significant first. Each step is one
kernel-accelerated `Nat.pow` of a residue, so a 40-bit exponent takes 5 steps rather than 40. -/
def powModAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | f+1, b, e, m =>
    cond (Nat.beq e 0) (1 % m) (powModAux f b (e / 256) m ^ 256 * b ^ (e % 256) % m)

def powMod (b e m : Nat) : Nat := powModAux (e + 1) b e m

/-- The six primes that the reduction removes from `T`. -/
def excl : List Nat := [7, 17, 67, 83, 331, 661]

/-- Fermat test to base `b`, vacuous at `r = b`. Every prime `r` passes it when `b` is prime. -/
def fermat (b r : Nat) : Bool := Nat.beq r b || Nat.beq (powMod b (r - 1) r) 1

/-- A superset of the admissible primes: above 3, not excluded, Fermat to bases 2, 3, 5, 7. -/
def keep (r : Nat) : Bool :=
  Nat.blt 3 r && (Nat.blt 661 r || !excl.contains r) &&
    fermat 2 r && fermat 3 r && fermat 5 r && fermat 7 r

/-- `num/den · ((N+2)/N)^T · ((N+2)/(N-2))^f < 3^v / (2^s (1 + 2^-bits))`, cross-multiplied,
with `4 ≤ N`. -/
def upperLt (s v bits num den T f N : Nat) : Bool :=
  Nat.ble 4 N &&
    Nat.blt (num * (N + 2) ^ T * (N + 2) ^ f * 2 ^ s * (2 ^ bits + 1))
      (3 ^ v * 2 ^ bits * den * N ^ T * (N - 2) ^ f)

/-- A candidate: the prime, its used tops, its exponent of 3. -/
abbrev Cand := Nat × List Nat × Nat

/-- Candidates `w - 1` for `w = 2^i * w0` and `D + 1 < w ≤ N + 1`. -/
def emitW (D N : Nat) (g : List Nat) (e : Nat) : Nat → Nat → List Cand → List Cand
  | 0, _, acc => acc
  | f+1, w, acc =>
    cond (Nat.blt (N + 1) w) acc <|
    cond (Nat.ble w (D + 1)) (emitW D N g e f (2 * w) acc) <|
    emitW D N g e f (2 * w) (cond (keep (w - 1)) ((w - 1, g, e) :: acc) acc)

/-- The largest `w * 2^a ≤ D + 1` (or `w` itself): skips the multiples of `w` below the window
in one kernel-accelerated `Nat.log2`. -/
def jump (D w : Nat) : Nat := w * 2 ^ Nat.log2 ((D + 1) / w)

/-- Odd parts `m, 3m, 9m, …`, with 3-exponents `e, e+1, …`. At most `f` of them, each with
`2m ≤ N + 1`. -/
def emitV (D N : Nat) (g : List Nat) : Nat → Nat → Nat → List Cand → List Cand
  | 0, _, _, acc => acc
  | f+1, e, m, acc =>
    cond (Nat.blt (N + 1) (2 * m)) acc
      (emitV D N g f (e + 1) (3 * m) (emitW D N g e (N + 2) (jump D (2 * m)) acc))

/-- Nonempty sublists of the tops, with odd part `m` times their product. -/
def subsets (D N b : Nat) : List Nat → Nat → List Nat → List Cand → List Cand
  | [], _, _, acc => acc
  | t :: rest, m, g, acc =>
    subsets D N b rest m g <|
      cond (Nat.blt (N + 1) (2 * (m * t))) acc
        (subsets D N b rest (m * t) (t :: g) (emitV D N (t :: g) b 0 (m * t) acc))

/-- All candidates in `(D, N]` that use at most `b` powers of 3, that is `e < b`. -/
def successors (tops : List Nat) (D N b : Nat) : List Cand :=
  subsets D N b tops 1 [] (emitV D N [] b 0 1 [])

def update (tops g : List Nat) (p : Nat) : List Nat :=
  p :: tops.filter (fun t => !g.contains t)

/-- The first doubling `N = D·2^i` with the envelope below the floor, and `N < 2^bits`. -/
def findN (s v bits num den T f : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | k+1, N =>
    cond (upperLt s v bits num den T f N) (cond (Nat.blt N (2 ^ bits)) (some N) none)
      (findN s v bits num den T f k (2 * N))

/-- Each candidate is either cut by the envelope at `p - 1` or its child closes. -/
def all (cut : Nat → Bool) (rec : Nat → Nat → List Nat → Nat → Nat → Bool) (num den sp : Nat)
    (tops : List Nat) : List Cand → Bool
  | [] => true
  | (p, g, e) :: rest =>
    (cut (p - 1) || rec (num * (p + 1)) (den * p) (update tops g p) p (sp + e)) &&
      all cut rec num den sp tops rest

/-- A node `(num, den, tops, H, sp)`. -/
abbrev State := Nat × Nat × List Nat × Nat × Nat

/-- States refuted separately (each by its own kernel check). Use `[]` for a self-contained run. -/
abbrev Frontier := List State

def closed (s v bits : Nat) (fr : Frontier) : Nat → Nat → Nat → List Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => false
  | f+1, num, den, tops, H, sp =>
    cond (fr.contains (num, den, tops, H, sp)) true <|
    cond (Nat.ble (3 ^ v * den) (num * 2 ^ s)) true <|
    cond (Nat.ble (3 ^ v * 2 ^ bits * den) (num * 2 ^ s * (2 ^ bits + 1))) false <|
    let D := Nat.max H (num * 2 ^ s / (3 ^ v * den - num * 2 ^ s))
    match findN s v bits num den tops.length (v - sp) 128 D with
    | none => false
    | some N =>
      all (upperLt s v bits num den tops.length (v - sp)) (closed s v bits fr f) num den sp tops
        (successors tops D N (v - 1 - sp))

/-- The root: `K = ∅` (every prime of `T` exceeds 3), weight 1, no tops, nothing spent. -/
def root (s v bits : Nat) (fr : Frontier) : Bool := closed s v bits fr 64 1 1 [] 3 0

end TernaryCheck

end

section -- TernarySound

/-
# Soundness of the ternary kernel certificate

`TernaryCheck.closed s v bits fr f num den tops H sp = true`, for a state satisfying `Inv`,
refutes every `X` with `TernaryData.Steps s v bits X` and `TernaryData.Gap s v bits X`.
Every state of the frontier `fr` must be refuted separately; `fr = []` gives a self-contained check.
The proof follows `../e1052_fixed_cert/FixedSound.lean`.
-/

namespace TernaryCheck

/- ## Boolean comparisons -/

theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by simp [Nat.ble_eq]
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by simp [Nat.blt_eq]
theorem ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hc : Nat.ble a b
  · rfl
  · exact absurd (ble_iff.mp hc) h
theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hc : Nat.blt a b
  · rfl
  · exact absurd (blt_iff.mp hc) h
theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hc) h

/- ## Modular exponentiation and the prime filter -/

theorem powModAux_eq {b m : ℕ} : ∀ f e, e < f → powModAux f b e m = b ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; omega
  | succ f ih =>
    intro e he
    rw [powModAux]
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0; simp
    · rw [beq_false (by omega), cond_false, ih (e / 256) (by omega)]
      calc (b ^ (e / 256) % m) ^ 256 * b ^ (e % 256) % m
          = ((b ^ (e / 256) % m) ^ 256 % m) * (b ^ (e % 256) % m) % m := Nat.mul_mod _ _ _
        _ = ((b ^ (e / 256)) ^ 256 % m) * (b ^ (e % 256) % m) % m := by rw [← Nat.pow_mod]
        _ = (b ^ (e / 256)) ^ 256 * b ^ (e % 256) % m := (Nat.mul_mod _ _ _).symm
        _ = b ^ e % m := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']

theorem powMod_eq {b e m : ℕ} : powMod b e m = b ^ e % m :=
  powModAux_eq (e + 1) e (by omega)

/-- Every prime passes the Fermat test to a prime base. -/
theorem fermat_ok {b r : ℕ} (hb : b.Prime) (hr : r.Prime) : fermat b r = true := by
  unfold fermat
  by_cases h : r = b
  · subst h; simp
  · have hcop : Nat.Coprime b r := (Nat.coprime_primes hb hr).mpr (Ne.symm h)
    have hf := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hr] at hf
    unfold Nat.ModEq at hf
    rw [powMod_eq, hf, Nat.mod_eq_of_lt hr.one_lt]
    simp

theorem keep_of_prime {r : ℕ} (hr : r.Prime) (h3 : 3 < r) (hx : r ∉ TernaryData.excl) :
    keep r = true := by
  have hex : (Nat.blt 661 r || !excl.contains r) = true := by
    by_cases hb : 661 < r
    · rw [blt_iff.mpr hb]; rfl
    · simp only [TernaryData.excl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hx
      simp [excl, a1, a2, a3, a4, a5, a6]
  unfold keep
  rw [blt_iff.mpr h3, hex, fermat_ok Nat.prime_two hr, fermat_ok Nat.prime_three hr,
    fermat_ok Nat.prime_five hr, fermat_ok (by norm_num : Nat.Prime 7) hr]
  rfl

/- ## Completeness of the candidate enumeration -/

theorem emitW_acc {D N : ℕ} {g : List ℕ} {e : ℕ} {x : Cand} :
    ∀ f w acc, x ∈ acc → x ∈ emitW D N g e f w acc := by
  intro f
  induction f with
  | zero => intro w acc h; simpa [emitW] using h
  | succ f ih =>
    intro w acc h
    rw [emitW]
    cases Nat.blt (N + 1) w <;> cases Nat.ble w (D + 1) <;> simp only [cond_true, cond_false]
    · exact ih _ _ (by cases keep (w - 1) <;> simp [h])
    · exact ih _ _ h
    · exact h
    · exact h

theorem emitW_mem {D N : ℕ} {g : List ℕ} {e : ℕ} :
    ∀ f w acc, 1 ≤ w → N + 1 < f + w → ∀ i, D + 1 < 2 ^ i * w → 2 ^ i * w ≤ N + 1 →
      keep (2 ^ i * w - 1) = true → (2 ^ i * w - 1, g, e) ∈ emitW D N g e f w acc := by
  intro f
  induction f with
  | zero =>
    intro w acc hw hf i _ hle _
    have : w ≤ 2 ^ i * w := Nat.le_mul_of_pos_left w (by positivity)
    omega
  | succ f ih =>
    intro w acc hw hf i hlo hhi hk
    have hwle : w ≤ N + 1 := (Nat.le_mul_of_pos_left w (by positivity)).trans hhi
    rw [emitW]
    rw [blt_false (by omega), cond_false]
    rcases i with _ | i
    · simp only [pow_zero, one_mul] at hlo hhi hk ⊢
      rw [ble_false (by omega), cond_false]
      exact emitW_acc _ _ _ (by simp [hk])
    · have e2 : 2 ^ (i + 1) * w = 2 ^ i * (2 * w) := by ring
      rw [e2] at hlo hhi hk ⊢
      cases Nat.ble w (D + 1) <;> simp only [cond_true, cond_false] <;>
        exact ih _ _ (by omega) (by omega) i hlo hhi hk

theorem emitV_acc {D N : ℕ} {g : List ℕ} {x : Cand} :
    ∀ f e m acc, x ∈ acc → x ∈ emitV D N g f e m acc := by
  intro f
  induction f with
  | zero => intro e m acc h; simpa [emitV] using h
  | succ f ih =>
    intro e m acc h
    rw [emitV]
    cases Nat.blt (N + 1) (2 * m) <;> simp only [cond_true, cond_false]
    · exact ih _ _ _ (emitW_acc _ _ _ h)
    · exact h

theorem jump_spec (D w : ℕ) : ∃ a, jump D w = 2 ^ a * w ∧ (a = 0 ∨ 2 ^ a * w ≤ D + 1) := by
  refine ⟨Nat.log2 ((D + 1) / w), by rw [jump, mul_comm], ?_⟩
  by_cases h : (D + 1) / w = 0
  · left; rw [h]; rfl
  · right
    calc 2 ^ Nat.log2 ((D + 1) / w) * w ≤ (D + 1) / w * w :=
          Nat.mul_le_mul_right _ (Nat.log2_self_le h)
      _ ≤ D + 1 := Nat.div_mul_le_self _ _

/-- Starting the doubling at `jump D w` misses no multiple `2^i w` above `D + 1`. -/
theorem emitJ_mem {D N : ℕ} {g : List ℕ} {e : ℕ} :
    ∀ w acc, 1 ≤ w → ∀ i, D + 1 < 2 ^ i * w → 2 ^ i * w ≤ N + 1 →
      keep (2 ^ i * w - 1) = true →
      (2 ^ i * w - 1, g, e) ∈ emitW D N g e (N + 2) (jump D w) acc := by
  intro w acc hw i hlo hhi hk
  obtain ⟨a, hj, ha⟩ := jump_spec D w
  rw [hj]
  have hai : a ≤ i := by
    rcases ha with rfl | ha
    · exact Nat.zero_le _
    · by_contra hlt
      push Not at hlt
      have : 2 ^ i * w ≤ 2 ^ a * w :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hlt.le)
      omega
  have e2 : 2 ^ i * w = 2 ^ (i - a) * (2 ^ a * w) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hai]
  rw [e2] at hlo hhi hk ⊢
  have hpos : 1 ≤ 2 ^ a * w := Nat.mul_pos (by positivity) hw
  exact emitW_mem _ _ _ hpos (by omega) (i - a) hlo hhi hk

theorem emitV_mem {D N : ℕ} {g : List ℕ} :
    ∀ f e m acc, 1 ≤ m → ∀ k i, k < f → D + 1 < 2 ^ i * (2 * (3 ^ k * m)) →
      2 ^ i * (2 * (3 ^ k * m)) ≤ N + 1 → keep (2 ^ i * (2 * (3 ^ k * m)) - 1) = true →
      (2 ^ i * (2 * (3 ^ k * m)) - 1, g, e + k) ∈ emitV D N g f e m acc := by
  intro f
  induction f with
  | zero => intro e m acc _ k i hk; omega
  | succ f ih =>
    intro e m acc hm k i hk hlo hhi hkp
    rw [emitV]
    have h2m : 2 * m ≤ N + 1 := by
      have a : m ≤ 3 ^ k * m := Nat.le_mul_of_pos_left m (by positivity)
      have b : 2 * (3 ^ k * m) ≤ 2 ^ i * (2 * (3 ^ k * m)) := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    rw [blt_false (by omega), cond_false]
    rcases k with _ | k
    · simp only [pow_zero, one_mul, Nat.add_zero] at hlo hhi hkp ⊢
      exact emitV_acc _ _ _ _ (emitJ_mem _ _ (by omega) i hlo hhi hkp)
    · have e3 : 3 ^ (k + 1) * m = 3 ^ k * (3 * m) := by ring
      rw [e3] at hlo hhi hkp ⊢
      rw [show e + (k + 1) = (e + 1) + k by omega]
      exact ih _ _ _ (by omega) k i (by omega) hlo hhi hkp

theorem subsets_acc {D N b : ℕ} {x : Cand} :
    ∀ (ts : List ℕ) m g acc, x ∈ acc → x ∈ subsets D N b ts m g acc := by
  intro ts
  induction ts with
  | nil => intro m g acc h; simpa [subsets] using h
  | cons t rest ih =>
    intro m g acc h
    rw [subsets]
    apply ih
    cases Nat.blt (N + 1) (2 * (m * t))
    · exact ih _ _ _ (emitV_acc _ _ _ _ h)
    · exact h

theorem subsets_mem {D N b : ℕ} :
    ∀ (ts : List ℕ) m g acc, (∀ t ∈ ts, 1 ≤ t) → 1 ≤ m →
      ∀ s : List ℕ, s.Sublist ts → s ≠ [] → ∀ k i, k < b →
      D + 1 < 2 ^ i * (2 * (3 ^ k * (m * s.prod))) →
      2 ^ i * (2 * (3 ^ k * (m * s.prod))) ≤ N + 1 →
      keep (2 ^ i * (2 * (3 ^ k * (m * s.prod))) - 1) = true →
      (2 ^ i * (2 * (3 ^ k * (m * s.prod))) - 1, s.reverse ++ g, k) ∈ subsets D N b ts m g acc := by
  intro ts
  induction ts with
  | nil => intro m g acc _ _ s hs hne; exact absurd (List.sublist_nil.mp hs) hne
  | cons t rest ih =>
    intro m g acc hpos hm s hs hne k i hk hlo hhi hkp
    have hpos' : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have ht : 1 ≤ t := hpos t (List.mem_cons_self ..)
    rw [subsets]
    cases hs with
    | cons _ hs' => exact ih _ _ _ hpos' hm s hs' hne k i hk hlo hhi hkp
    | cons_cons _ hs' =>
      rename_i s'
      apply subsets_acc
      have hprod : 1 ≤ s'.prod := Nat.one_le_iff_ne_zero.mpr (List.prod_ne_zero (by
        intro h0; have := hpos' 0 (hs'.subset h0); omega))
      have hp : m * (t :: s').prod = m * t * s'.prod := by rw [List.prod_cons]; ring
      rw [hp] at hlo hhi hkp
      have hbig : 2 * (m * t) ≤ N + 1 := by
        have a : m * t ≤ m * t * s'.prod := Nat.le_mul_of_pos_right _ hprod
        have b : m * t * s'.prod ≤ 3 ^ k * (m * t * s'.prod) :=
          Nat.le_mul_of_pos_left _ (by positivity)
        have c : 2 * (3 ^ k * (m * t * s'.prod)) ≤ 2 ^ i * (2 * (3 ^ k * (m * t * s'.prod))) :=
          Nat.le_mul_of_pos_left _ (by positivity)
        omega
      rw [blt_false (by omega), cond_false]
      have hrev : (t :: s').reverse ++ g = s'.reverse ++ (t :: g) := by simp
      have hmt : 1 ≤ m * t := Nat.mul_pos (by omega) (by omega)
      rw [hrev, hp]
      rcases s' with _ | ⟨a, s''⟩
      · simp only [List.prod_nil, mul_one, List.reverse_nil, List.nil_append] at hlo hhi hkp ⊢
        have := emitV_mem (D := D) (N := N) (g := t :: g) b 0 (m * t) acc hmt k i hk hlo hhi hkp
        rw [Nat.zero_add] at this
        exact subsets_acc _ _ _ _ this
      · exact ih (m * t) (t :: g) _ hpos' hmt (a :: s'') hs' (by simp) k i hk hlo hhi hkp

theorem successors_mem {ts : List ℕ} (hnd : ts.Nodup) (hpos : ∀ t ∈ ts, 1 ≤ t)
    {D N b p j w : ℕ} {U : Finset ℕ} (hU : U ⊆ ts.toFinset) (hj : 1 ≤ j)
    (hp : p + 1 = 2 ^ j * 3 ^ w * ∏ t ∈ U, t) (hlo : D < p) (hhi : p ≤ N) (hw : w < b)
    (hk : keep p = true) :
    ∃ g : List ℕ, (p, g, w) ∈ successors ts D N b ∧ ∀ t, t ∈ g ↔ t ∈ U := by
  classical
  let s := ts.filter (· ∈ U)
  have hs : s.Sublist ts := List.filter_sublist
  have hsU : ∀ t, t ∈ s ↔ t ∈ U := by
    intro t
    simp only [s, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hU h), h⟩⟩
  have hsnd : s.Nodup := hnd.filter _
  have hUs : U = s.toFinset := by ext t; simp [hsU]
  have hprod : ∏ t ∈ U, t = s.prod := by rw [hUs, List.prod_toFinset _ hsnd]; simp
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hw' : p + 1 = 2 ^ i * (2 * (3 ^ w * (1 * s.prod))) := by rw [hp, hprod]; ring
  have hk' : keep (2 ^ i * (2 * (3 ^ w * (1 * s.prod))) - 1) = true := by rw [← hw']; simpa using hk
  by_cases hne : s = []
  · refine ⟨[], ?_, ?_⟩
    · apply subsets_acc
      rw [hne, List.prod_nil, mul_one] at hw' hk'
      have := emitV_mem (D := D) (N := N) (g := []) b 0 1 [] le_rfl w i hw
        (by rw [← hw']; omega) (by rw [← hw']; omega) hk'
      rwa [Nat.zero_add, ← hw', Nat.add_sub_cancel] at this
    · intro t; rw [← hsU, hne]
  · refine ⟨s.reverse ++ [], ?_, ?_⟩
    · have := subsets_mem (D := D) (N := N) (b := b) ts 1 [] (emitV D N [] b 0 1 []) hpos le_rfl
        s hs hne w i hw (by rw [← hw']; omega) (by rw [← hw']; omega) hk'
      rw [← hw', Nat.add_sub_cancel] at this
      exact this
    · intro t; simp [hsU]

theorem all_mem {cut : ℕ → Bool} {rec : ℕ → ℕ → List ℕ → ℕ → ℕ → Bool} {num den sp : ℕ}
    {ts : List ℕ} : ∀ L : List Cand, all cut rec num den sp ts L = true → ∀ p g e, (p, g, e) ∈ L →
      cut (p - 1) = true ∨ rec (num * (p + 1)) (den * p) (update ts g p) p (sp + e) = true := by
  intro L
  induction L with
  | nil => intro _ p g e h; simp at h
  | cons x rest ih =>
    intro h p g e hm
    obtain ⟨q, g', e'⟩ := x
    simp only [all, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact h.1
    · exact ih h.2 p g e hm

theorem findN_spec {s v bits num den T f : ℕ} : ∀ k N0 N, findN s v bits num den T f k N0 = some N →
    upperLt s v bits num den T f N = true ∧ N < 2 ^ bits ∧ N0 ≤ N := by
  intro k
  induction k with
  | zero => intro N0 N h; simp [findN] at h
  | succ k ih =>
    intro N0 N h
    rw [findN] at h
    cases hu : upperLt s v bits num den T f N0 <;> rw [hu] at h <;>
      simp only [cond_true, cond_false] at h
    · obtain ⟨a, b, c⟩ := ih _ _ h; exact ⟨a, b, by omega⟩
    · cases hb : Nat.blt N0 (2 ^ bits) <;> rw [hb] at h <;> simp only [cond_true, cond_false] at h
      · simp at h
      · cases h; exact ⟨hu, blt_iff.mp hb, le_rfl⟩

theorem upperLt_spec {s v bits num den T f N : ℕ} (hden : 0 < den)
    (h : upperLt s v bits num den T f N = true) :
    4 ≤ N ∧ (2 : ℚ) ^ s * (2 ^ bits + 1) *
      ((num : ℚ) / den * (((N : ℚ) + 2) / N) ^ T * (((N : ℚ) + 2) / ((N : ℚ) - 2)) ^ f) <
      3 ^ v * 2 ^ bits := by
  simp only [upperLt, Bool.and_eq_true] at h
  obtain ⟨h4, h⟩ := h
  have hN := ble_iff.mp h4
  refine ⟨hN, ?_⟩
  have hc : ((num * (N + 2) ^ T * (N + 2) ^ f * 2 ^ s * (2 ^ bits + 1) : ℕ) : ℚ) <
      ((3 ^ v * 2 ^ bits * den * N ^ T * (N - 2) ^ f : ℕ) : ℚ) := by
    exact_mod_cast blt_iff.mp h
  push_cast [Nat.cast_sub (by omega : 2 ≤ N)] at hc
  have hNq : (4 : ℚ) ≤ N := by exact_mod_cast hN
  have hdq : (0 : ℚ) < den := by exact_mod_cast hden
  have hY : (0 : ℚ) < den * (N : ℚ) ^ T * ((N : ℚ) - 2) ^ f := by
    have : (0 : ℚ) < (N : ℚ) - 2 := by linarith
    have : (0 : ℚ) < N := by linarith
    positivity
  have e : (2 : ℚ) ^ s * (2 ^ bits + 1) *
      ((num : ℚ) / den * (((N : ℚ) + 2) / N) ^ T * (((N : ℚ) + 2) / ((N : ℚ) - 2)) ^ f) =
      (num * ((N : ℚ) + 2) ^ T * ((N : ℚ) + 2) ^ f * 2 ^ s * (2 ^ bits + 1)) /
        (den * (N : ℚ) ^ T * ((N : ℚ) - 2) ^ f) := by
    have : (N : ℚ) - 2 ≠ 0 := by linarith
    have : (N : ℚ) ≠ 0 := by linarith
    rw [div_pow, div_pow]
    field_simp
  rw [e, div_lt_iff₀ hY]
  linarith

end TernaryCheck

namespace TernarySound
open TernaryCheck TernaryData

/-- The known part of a node: all primes of `X` up to `H`. -/
def Kset (X : Finset ℕ) (H : ℕ) : Finset ℕ := X.filter (· ≤ H)

/-- Node invariant. -/
def Inv (X : Finset ℕ) (num den : ℕ) (ts : List ℕ) (H sp : ℕ) : Prop :=
  0 < den ∧ (num : ℚ) / den = weight (Kset X H) ∧ ts.Nodup ∧
    (∀ t, t ∈ ts ↔ t ∈ tops (Kset X H)) ∧ sp ≤ spent (Kset X H)

theorem weight_insert {K : Finset ℕ} {p : ℕ} (hp : p ∉ K) :
    weight (insert p K) = (1 + 1 / (p : ℚ)) * weight K := by
  unfold weight; rw [Finset.prod_insert hp]

theorem weight_mono {K X : Finset ℕ} (h : K ⊆ X) : weight K ≤ weight X := by
  unfold weight
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro i _; positivity
  · intro i _ _
    have : (0 : ℚ) ≤ 1 / (i : ℚ) := by positivity
    linarith

theorem tops_insert {s v bits : ℕ} {X K U : Finset ℕ} (c : Steps s v bits X) (hKX : K ⊆ X)
    {p j w : ℕ} (hpX : p ∈ X) (hpK : p ∉ K) (hlt : ∀ t ∈ K, t < p) (hU : U ⊆ tops K)
    (hshift : p + 1 = 2 ^ j * 3 ^ w * ∏ t ∈ U, t) :
    tops (insert p K) = insert p ((tops K).filter (· ∉ U)) := by
  have hpo := c.prime p hpX
  ext t
  simp only [tops, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨ht, hno⟩
    rcases ht with ht | htK
    · exact Or.inl ht
    · right
      refine ⟨⟨htK, fun r hr => hno r (Or.inr hr)⟩, fun htU => hno p (Or.inl rfl) ?_⟩
      rw [hshift]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ htU) _
  · rintro (ht | ⟨⟨htK, hno⟩, htU⟩)
    · subst ht
      refine ⟨Or.inl rfl, ?_⟩
      rintro r (hr | hr) hdvd
      · subst hr
        have := (Nat.dvd_add_right (dvd_refl r)).mp hdvd
        exact hpo.1.one_lt.ne' (Nat.dvd_one.mp this)
      · have hro := c.prime r (hKX hr)
        have hrp := hlt r hr
        obtain ⟨a, ha⟩ := hro.1.odd_of_ne_two (by omega)
        obtain ⟨b, hb⟩ := hpo.1.odd_of_ne_two (by omega)
        obtain ⟨k, hk⟩ := hdvd
        rcases k with _ | _ | k
        · omega
        · omega
        · nlinarith
    · refine ⟨Or.inr htK, ?_⟩
      have hto := c.prime t (hKX htK)
      rintro r (hr | hr) hdvd
      · subst hr
        rw [hshift] at hdvd
        rcases (Nat.Prime.dvd_mul hto.1).mp hdvd with h23 | hU'
        · rcases (Nat.Prime.dvd_mul hto.1).mp h23 with h2 | h3
          · have := (Nat.prime_dvd_prime_iff_eq hto.1 Nat.prime_two).mp (hto.1.dvd_of_dvd_pow h2)
            omega
          · have := (Nat.prime_dvd_prime_iff_eq hto.1 Nat.prime_three).mp (hto.1.dvd_of_dvd_pow h3)
            omega
        · obtain ⟨u, hu, htu⟩ := (Prime.dvd_finsetProd_iff hto.1.prime _).mp hU'
          have huK := (Finset.mem_filter.mp (hU hu)).1
          have hup := (c.prime u (hKX huK)).1
          have := (Nat.prime_dvd_prime_iff_eq hto.1 hup).mp htu
          exact htU (this ▸ hu)
      · exact hno r hr hdvd

theorem closed_sound {s v bits : ℕ} {X : Finset ℕ} (c : Steps s v bits X) (gap : Gap s v bits X)
    (fr : Frontier)
    (hfr : ∀ st ∈ fr, Inv X st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False) :
    ∀ f num den (ts : List ℕ) H sp, closed s v bits fr f num den ts H sp = true →
      Inv X num den ts H sp → False := by
  intro f
  induction f with
  | zero => intro num den ts H sp h; simp [closed] at h
  | succ f ih =>
    intro num den ts H sp hcl hI
    classical
    obtain ⟨hden, hw, hnd, hts, hsp⟩ := hI
    set K := Kset X H with hKdef
    have hKX : K ⊆ X := Finset.filter_subset _ _
    have hdq : (0 : ℚ) < den := by exact_mod_cast hden
    have h2s : (0 : ℚ) < 2 ^ s := by positivity
    have hWX : (2 : ℚ) ^ s * weight K ≤ 2 ^ s * weight X :=
      mul_le_mul_of_nonneg_left (weight_mono hKX) h2s.le
    rw [closed] at hcl
    by_cases h0 : fr.contains (num, den, ts, H, sp) = true
    · exact hfr _ (List.contains_iff_mem.mp h0) ⟨hden, hw, hnd, hts, hsp⟩
    rw [Bool.not_eq_true] at h0
    rw [h0, cond_false] at hcl
    by_cases h1 : 3 ^ v * den ≤ num * 2 ^ s
    · have h1q : ((3 ^ v * den : ℕ) : ℚ) ≤ ((num * 2 ^ s : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at h1q
      have : (3 : ℚ) ^ v ≤ 2 ^ s * weight K := by
        rw [← hw, ← mul_div_assoc, le_div_iff₀ hdq]; linarith
      linarith [c.upper]
    rw [ble_false h1, cond_false] at hcl
    by_cases h2 : 3 ^ v * 2 ^ bits * den ≤ num * 2 ^ s * (2 ^ bits + 1)
    · rw [ble_iff.mpr h2, cond_true] at hcl; exact absurd hcl (by simp)
    rw [ble_false h2, cond_false] at hcl
    dsimp only at hcl
    generalize hD : Nat.max H (num * 2 ^ s / (3 ^ v * den - num * 2 ^ s)) = D at hcl
    cases hN : findN s v bits num den ts.length (v - sp) 128 D with
    | none => rw [hN] at hcl; simp at hcl
    | some N =>
      rw [hN] at hcl
      obtain ⟨hup, hNb, hDN⟩ := findN_spec _ _ _ hN
      have hcard : (tops K).card = ts.length := by
        rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext t; simp [hts]
      -- the envelope at `M` contradicts `Gap` once every unseen prime exceeds `M`
      have env : ∀ M, upperLt s v bits num den ts.length (v - sp) M = true → M < 2 ^ bits →
          (∀ p ∈ X \ K, M < p) → False := by
        intro M hM hMb hmiss
        obtain ⟨h4, hlt⟩ := upperLt_spec hden hM
        have hg := gap K hKX M h4 hMb hmiss
        rw [hcard, ← hw] at hg
        have hM4 : (4 : ℚ) ≤ M := by exact_mod_cast h4
        have hB : (1 : ℚ) ≤ ((M : ℚ) + 2) / ((M : ℚ) - 2) := by
          rw [le_div_iff₀ (by linarith)]; linarith
        have hpow := pow_le_pow_right₀ hB (show v - spent K ≤ v - sp by omega)
        have hA : (0 : ℚ) ≤ (num : ℚ) / den * (((M : ℚ) + 2) / M) ^ ts.length := by
          have : (0 : ℚ) < M := by linarith
          positivity
        have h3 := mul_le_mul_of_nonneg_left hpow hA
        have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℚ) ≤ 2 ^ s * (2 ^ bits + 1))
        linarith
      by_cases hex : ∃ p ∈ X \ K, p ≤ N
      · have hne : (X \ K).Nonempty := let ⟨p, hp, _⟩ := hex; ⟨p, hp⟩
        obtain ⟨p, hpdef⟩ : ∃ p, p = (X \ K).min' hne := ⟨_, rfl⟩
        have hpmem : p ∈ X \ K := hpdef ▸ Finset.min'_mem _ hne
        have hpmin : ∀ t ∈ X \ K, p ≤ t := fun t ht => hpdef ▸ Finset.min'_le _ _ ht
        have hpN : p ≤ N := let ⟨r, hr, hrN⟩ := hex; (hpmin r hr).trans hrN
        have hpX := (Finset.mem_sdiff.mp hpmem).1
        have hpK := (Finset.mem_sdiff.mp hpmem).2
        have hHp : H < p := by
          by_contra h; exact hpK (Finset.mem_filter.mpr ⟨hpX, by omega⟩)
        have hlt : ∀ t ∈ K, t < p := fun t ht => by
          have := (Finset.mem_filter.mp ht).2; omega
        have hpD : D < p := by
          rw [← hD]
          refine Nat.max_lt.mpr ⟨hHp, ?_⟩
          by_contra hle
          push Not at hle
          have hmul : p * (3 ^ v * den - num * 2 ^ s) ≤ num * 2 ^ s :=
            (Nat.le_div_iff_mul_le (by omega)).mp hle
          have hle2 : num * 2 ^ s ≤ 3 ^ v * den := by omega
          have hmq : (p : ℚ) * (3 ^ v * den - num * 2 ^ s) ≤ num * 2 ^ s := by
            have : ((p * (3 ^ v * den - num * 2 ^ s) : ℕ) : ℚ) ≤ ((num * 2 ^ s : ℕ) : ℚ) := by
              exact_mod_cast hmul
            push_cast [Nat.cast_sub hle2] at this
            linarith
          have hins := weight_mono (Finset.insert_subset hpX hKX)
          rw [weight_insert hpK, ← hw] at hins
          have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
          have : (3 : ℚ) ^ v ≤ 2 ^ s * ((1 + 1 / (p : ℚ)) * (num / den)) := by
            rw [show (2 : ℚ) ^ s * ((1 + 1 / (p : ℚ)) * (num / den)) =
                (2 ^ s * num * (p + 1)) / (den * p) by field_simp]
            rw [le_div_iff₀ (by positivity)]
            nlinarith
          have := mul_le_mul_of_nonneg_left hins h2s.le
          linarith [c.upper]
        obtain ⟨j, w, hj, hbud, U, hU, hshift⟩ :=
          c.least K hKX p hpmem hlt hpmin (by omega)
        have hpo := c.prime p hpX
        have hkeep := keep_of_prime hpo.1 hpo.2.1 hpo.2.2
        have hUts : U ⊆ ts.toFinset := fun u hu => List.mem_toFinset.mpr ((hts u).mpr (hU hu))
        have hpos : ∀ t ∈ ts, 1 ≤ t := fun t ht => by
          have := (Finset.mem_filter.mp ((hts t).mp ht)).1
          exact (c.prime t (hKX this)).1.one_lt.le
        obtain ⟨g, hg, hgU⟩ :=
          successors_mem hnd hpos hUts hj hshift hpD hpN (show w < v - 1 - sp by omega) hkeep
        rcases all_mem _ hcl p g w hg with hcut | hchild
        · exact env (p - 1) hcut (by omega) (fun t ht => by have := hpmin t ht; omega)
        have hK' : Kset X p = insert p K := by
          ext x
          simp only [Kset, Finset.mem_filter, Finset.mem_insert, hKdef]
          constructor
          · rintro ⟨hxX, hxp⟩
            by_cases hxH : x ≤ H
            · exact Or.inr ⟨hxX, hxH⟩
            · left
              have := hpmin x (Finset.mem_sdiff.mpr ⟨hxX, fun h =>
                hxH (Finset.mem_filter.mp h).2⟩)
              omega
          · rintro (rfl | ⟨hxX, hxH⟩)
            · exact ⟨hpX, le_rfl⟩
            · exact ⟨hxX, by omega⟩
        have hw3 : w ≤ (p + 1).factorization 3 := by
          have hd : 3 ^ w ∣ p + 1 := ⟨2 ^ j * ∏ t ∈ U, t, by rw [hshift]; ring⟩
          exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp hd
        refine ih _ _ _ _ _ hchild ⟨Nat.mul_pos hden (by omega), ?_, ?_, ?_, ?_⟩
        · rw [hK', weight_insert hpK, ← hw]
          have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
          push_cast
          field_simp
        · simp only [update]
          refine List.nodup_cons.mpr ⟨?_, hnd.filter _⟩
          intro hm
          have := (Finset.mem_filter.mp ((hts p).mp (List.mem_of_mem_filter hm))).1
          exact hpK this
        · intro t
          rw [hK', tops_insert c hKX hpX hpK hlt hU hshift]
          simp [update, hts, hgU]
        · rw [hK']
          unfold spent at hsp ⊢
          rw [Finset.sum_insert hpK]
          omega
      · push Not at hex
        exact env N hup hNb (fun p hp => hex p hp)

theorem root_inv {s v bits : ℕ} {X : Finset ℕ} (c : Steps s v bits X) : Inv X 1 1 [] 3 0 := by
  have hK : Kset X 3 = ∅ := by
    ext x
    simp only [Kset, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
    intro hx; exact (c.prime x hx).2.1
  refine ⟨one_pos, ?_, List.nodup_nil, ?_, Nat.zero_le _⟩
  · rw [hK]; simp [weight]
  · intro t; rw [hK]; simp [tops]

/-- The certificate for one `(s, v, bits)`: a root check and a refuted frontier. -/
theorem refute {s v bits : ℕ} {X : Finset ℕ} (c : Steps s v bits X) (gap : Gap s v bits X)
    (fr : Frontier) (hroot : root s v bits fr = true)
    (hfr : ∀ st ∈ fr, closed s v bits [] 64 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 = true) :
    False :=
  closed_sound c gap fr
    (fun st hs hI => closed_sound c gap [] (by simp) 64 _ _ _ _ _ (hfr st hs) hI)
    64 _ _ _ _ _ hroot (root_inv c)

/-- No admissible `X` reaches the state `st`. -/
def Refuted (s v bits : ℕ) (st : State) : Prop :=
  ∀ X : Finset ℕ, Steps s v bits X → Gap s v bits X →
    Inv X st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

/-- A kernel check of `st` against a refuted frontier refutes `st`. The frontier states may in
turn be checked against deeper frontiers, so a large search splits into nested chunks. -/
theorem refuted_of_closed {s v bits : ℕ} {fr : Frontier} (hfr : ∀ st ∈ fr, Refuted s v bits st)
    {st : State} (h : closed s v bits fr 64 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 = true) :
    Refuted s v bits st :=
  fun X c gap hI => closed_sound c gap fr (fun st' hs => hfr st' hs X c gap) 64 _ _ _ _ _ h hI

theorem finite_of_refuted {s v bits : ℕ} (h : Refuted s v bits (1, 1, [], 3, 0)) :
    Finite s v bits :=
  fun X c gap => h X c gap (root_inv c)

/-- A self-contained root check proves `Finite`. -/
theorem finite_of_root {s v bits : ℕ} (h : root s v bits [] = true) : Finite s v bits :=
  finite_of_refuted (refuted_of_closed (fr := []) (by simp) h)

end TernarySound

end

section -- TernaryPaths

/-
# Sharp path machinery for the finite search (H1 of PR 45425)

Everything here is a theorem about a `Support X` set (`c.support` for `c : TernarySupport.Data k B X`;
the general `(s,v)` profile data give it by `⟨c.prime, c.closed, c.unique⟩`), so a search certificate can
prove `Finite` (`fun X c _ => …`) with these lemmas and `TernaryStructure.H1_of_finite` stays the
entry point. The coarse interface (`Data`, `Gap`, `Finite`, `H1_of_finite`) is unchanged.

* **Largest child.** `bigChild p` is the largest odd prime factor `≠ 3` of `p+1` (`0` for a leaf
  `p+1 = 2^a 3^b`). Every descent of the path decomposition uses it.
* **Sharp chain mass.** `mass X r = 1 - 1/W(r)`, `W(r)` the product of `1 + 1/s` over the chain
  `r, parent r, parent (parent r), …` in `X` (the parent of `r` is the unique `y ∈ X` with
  `bigChild y = r`). It satisfies `mass r = (1 + r·mass y)/(r+1)` for the parent `y`
  (`mass_parent`), `mass r = 1/(r+1)` without parent (`mass_root`), `mass r ≤ 2/(r+1)`
  (`mass_le_two`, Graham) and the certificate step `mass_le_of_parents`. `parent_shape` gives the
  parent as `y + 1 = 2·r·m` with every odd non-3 prime of `m` in `X` and below `r`, and
  `v₃(y+1) = v₃(m)`.
* **Sharp envelope at an exact prefix `K = X.filter (· ≤ n)`.** The merged `path_bound` with
  `β = 1/(1 - mass)` gives `weight X ≤ weight K · ∏_{q ∈ bottoms X n} 1/(1 - mass q)`
  (`sharp_envelope`). Additive forms: `sharp_additive` (one sum) and `sharp_split` (attachments and
  leaves separately).
* **Bottoms.** A chain bottom `q > n` is a leaf (`bottom_leaf`) or attaches to the prefix
  (`bottom_attach`): all odd non-3 prime factors of `q+1` are open tops of `K`, the largest is
  `bigChild q`, and `q ↦ bigChild q` is injective (`bigChild_inj`), so attachments are classified by
  their largest open top (`attach_sum_le`).
* **Large leaves.** Leaves above `N` with ternary exponents summing to `≤ m` have total mass
  `≤ 4(m+1)/(N+2)` (`leaf_mass_le`).
-/

open scoped BigOperators

namespace TernaryPaths

open TernarySupport

/-- The structural part of a balance support that the path machinery uses. Both
`TernarySupport.Data` (`Data.support`) and the general `(s,v)` profile data provide it. -/
structure Support (X : Finset ℕ) : Prop where
  prime : ∀ r ∈ X, r.Prime ∧ 3 < r
  closed : ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ X ∧ ¬ t*t ∣ r+1
  unique : ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r+1 → t ∣ u+1 → r = u

theorem _root_.TernarySupport.Data.support {k B : ℕ} {X : Finset ℕ} (c : Data k B X) :
    Support X :=
  ⟨c.prime, c.closed, c.unique⟩

/- The largest odd non-3 child. -/

/-- Odd prime factors of `n` other than `3`. -/
def odd3 (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun t => t ≠ 2 ∧ t ≠ 3)

theorem mem_odd3 {n t : ℕ} : t ∈ odd3 n ↔ t.Prime ∧ t ∣ n ∧ n ≠ 0 ∧ t ≠ 2 ∧ t ≠ 3 := by
  simp [odd3, Nat.mem_primeFactors, and_assoc]

/-- The largest odd prime factor `≠ 3` of `p+1`, or `0` if there is none. -/
def bigChild (p : ℕ) : ℕ := (odd3 (p+1)).sup id

theorem le_bigChild {p t : ℕ} (ht : t ∈ odd3 (p+1)) : t ≤ bigChild p :=
  Finset.le_sup (f := id) ht

theorem bigChild_mem {p : ℕ} (h : bigChild p ≠ 0) : bigChild p ∈ odd3 (p+1) := by
  have hne : (odd3 (p+1)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact h (by simp [bigChild, he])
  obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [bigChild, he]
  exact ht

theorem odd3_eq_empty {p : ℕ} (h : bigChild p = 0) : odd3 (p+1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  have h1 := le_bigChild ht
  have h2 := (mem_odd3.mp ht).1.two_le
  omega

/-- `n = 2^v₂(n) · 3^v₃(n) · ∏_{t ∈ odd3 n} t^v_t(n)`. -/
theorem shift_split {n : ℕ} (hn : n ≠ 0) :
    n = 2^n.factorization 2 * 3^n.factorization 3 * ∏ t ∈ odd3 n, t^n.factorization t := by
  classical
  have hself : (∏ t ∈ n.primeFactors, t^n.factorization t) = n :=
    Nat.prod_factorization_pow_eq_self hn
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun t => t ≠ 2 ∧ t ≠ 3)] at hself
  have hsmall : (∏ t ∈ n.primeFactors.filter (fun t => ¬ (t ≠ 2 ∧ t ≠ 3)), t^n.factorization t) =
      ∏ t ∈ ({2, 3} : Finset ℕ), t^n.factorization t := by
    apply Finset.prod_subset
    · intro t ht
      have := (Finset.mem_filter.mp ht).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · intro t ht hnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      have hprime : t.Prime := by rcases ht with rfl | rfl <;> norm_num
      have hnd : ¬ t ∣ n := fun hd => hnot (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hprime, hd, hn⟩, by omega⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
  have hpair : ∏ t ∈ ({2, 3} : Finset ℕ), t^n.factorization t =
      2^n.factorization 2 * 3^n.factorization 3 := by
    rw [Finset.prod_pair (by decide)]
  rw [hsmall, hpair] at hself
  change (∏ t ∈ odd3 n, t^n.factorization t) * (2^n.factorization 2 * 3^n.factorization 3) = n
    at hself
  rw [mul_comm] at hself
  exact hself.symm

section Support

variable {X : Finset ℕ}

/-- The shift of a support prime: `q+1 = 2^v₂ · 3^v₃ · ∏ (odd non-3 primes of q+1)`. -/
theorem shift_eq (c : Support X) {q : ℕ} (hq : q ∈ X) :
    q+1 = 2^(q+1).factorization 2 * 3^(q+1).factorization 3 * ∏ t ∈ odd3 (q+1), t := by
  have h := shift_split (n := q+1) (by omega)
  have hprod : (∏ t ∈ odd3 (q+1), t^(q+1).factorization t) = ∏ t ∈ odd3 (q+1), t := by
    refine Finset.prod_congr rfl (fun t ht => ?_)
    obtain ⟨htp, htd, -, ht2, ht3⟩ := mem_odd3.mp ht
    have hsq := (c.closed q hq t htp ht2 ht3 htd).2
    have hpos := htp.factorization_pos_of_dvd (by omega) htd
    have hlt : ¬ 2 ≤ (q+1).factorization t := fun h2 =>
      hsq (by simpa only [pow_two] using (htp.pow_dvd_iff_le_factorization (by omega)).mpr h2)
    rw [show (q+1).factorization t = 1 by omega, pow_one]
  rw [hprod] at h
  exact h

/-- The largest child of a support prime is a support prime and at most half of the shift. -/
theorem bigChild_closed (c : Support X) {q : ℕ} (hq : q ∈ X) (h : bigChild q ≠ 0) :
    bigChild q ∈ X ∧ 2 * bigChild q ≤ q+1 := by
  obtain ⟨hp, hd, -, h2, h3⟩ := mem_odd3.mp (bigChild_mem h)
  exact ⟨(c.closed q hq _ hp h2 h3 hd).1,
    two_mul_le_succ hp h2 (c.prime q hq).1 (by have := (c.prime q hq).2; omega) hd⟩

/-- A support prime is the largest child of at most one support prime. -/
theorem bigChild_inj (c : Support X) {q q' : ℕ} (hq : q ∈ X) (hq' : q' ∈ X)
    (h0 : bigChild q ≠ 0) (he : bigChild q = bigChild q') : q = q' := by
  have hd := (mem_odd3.mp (bigChild_mem h0)).2.1
  have hd' : bigChild q ∣ q'+1 := by
    rw [he]; exact (mem_odd3.mp (bigChild_mem (he ▸ h0))).2.1
  exact c.unique _ (bigChild_closed c hq h0).1 q hq q' hq' hd hd'

/-- The parent `y` of `r = bigChild y`: `y+1 = 2·r·m`, `v₃(y+1) = v₃(m)`, and every odd non-3 prime
of `m` lies in `X` below `r`. -/
theorem parent_shape (c : Support X) {y : ℕ} (hy : y ∈ X) (h0 : bigChild y ≠ 0) :
    ∃ m : ℕ, y+1 = 2 * bigChild y * m ∧ (y+1).factorization 3 = m.factorization 3 ∧
      ∀ t ∈ odd3 m, t ∈ X ∧ t < bigChild y := by
  set r := bigChild y with hr
  obtain ⟨hrp, hrd, -, hr2, hr3⟩ := mem_odd3.mp (bigChild_mem h0)
  have hyo := c.prime y hy
  have h2 : 2 ∣ y+1 := even_iff_two_dvd.mp ((hyo.1.odd_of_ne_two (by omega)).add_one)
  have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hrp).mpr (Ne.symm hr2)
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd h2 hrd
  have hm0 : m ≠ 0 := by rintro rfl; omega
  refine ⟨m, hm, ?_, ?_⟩
  · rw [hm, Nat.factorization_mul (by positivity) hm0, Nat.factorization_mul (by norm_num) hrp.ne_zero,
      Nat.prime_two.factorization, hrp.factorization]
    simp [Ne.symm hr3]
  · intro t ht
    obtain ⟨htp, htd, -, ht2, ht3⟩ := mem_odd3.mp ht
    have hty : t ∣ y+1 := htd.trans ⟨2 * r, by rw [hm]; ring⟩
    have htX := c.closed y hy t htp ht2 ht3 hty
    have hle : t ≤ r := le_bigChild (mem_odd3.mpr ⟨htp, hty, by omega, ht2, ht3⟩)
    refine ⟨htX.1, lt_of_le_of_ne hle (fun htr => htX.2 ?_)⟩
    rw [htr] at htd ⊢
    obtain ⟨m', hm'⟩ := htd
    exact ⟨2 * m', by rw [hm, hm']; ring⟩

end Support

/- Sharp chain mass `1 - 1/W`. -/

/-- `mass X r = 1 - 1/∏ (1 + 1/s)` over the chain of `r` and its successive parents in `X`
(the parent of `r` is a `y ∈ X` with `bigChild y = r`; it is unique for `Data` sets). -/
noncomputable def mass (X : Finset ℕ) (r : ℕ) : ℚ :=
  if h : ∃ y ∈ X, bigChild y = r ∧ r < y then
    (1 + r * mass X h.choose) / (r + 1)
  else 1 / (r + 1)
termination_by X.sup id + 1 - r
decreasing_by
  obtain ⟨hy, -, _hlt⟩ := h.choose_spec
  have := Finset.le_sup (f := id) hy
  simp only [id] at this
  omega

theorem mass_root {X : Finset ℕ} {r : ℕ} (h : ¬ ∃ y ∈ X, bigChild y = r ∧ r < y) :
    mass X r = 1 / ((r:ℚ) + 1) := by
  rw [mass, dif_neg h]

/-- Certificate step: if every parent of `r` has mass at most `M ≥ 0`, then
`mass r ≤ (1 + r·M)/(r+1)`. -/
theorem mass_le_of_parents {X : Finset ℕ} {r : ℕ} {M : ℚ} (hM : 0 ≤ M)
    (h : ∀ y ∈ X, bigChild y = r → r < y → mass X y ≤ M) :
    mass X r ≤ (1 + r * M) / ((r:ℚ) + 1) := by
  rw [mass]
  split_ifs with hex
  · obtain ⟨hy, hb, hlt⟩ := hex.choose_spec
    gcongr
    exact h _ hy hb hlt
  · gcongr
    linarith [mul_nonneg (Nat.cast_nonneg r) hM]

theorem mass_ge (X : Finset ℕ) (r : ℕ) : 1 / ((r:ℚ) + 1) ≤ mass X r := by
  induction r using mass.induct X with
  | case1 r h ih =>
    rw [mass, dif_pos h]
    have hm : 0 ≤ mass X h.choose := le_trans (by positivity) ih
    gcongr
    linarith [mul_nonneg (Nat.cast_nonneg r) hm]
  | case2 r h => rw [mass, dif_neg h]

section Support

variable {X : Finset ℕ}

/-- Graham: `mass r ≤ 2/(r+1)`, since every parent `y` has `y+1 ≥ 2r`. -/
theorem mass_le_two (c : Support X) (r : ℕ) (hr : 1 ≤ r) : mass X r ≤ 2 / ((r:ℚ) + 1) := by
  induction r using mass.induct X with
  | case1 r h ih =>
    obtain ⟨hy, hb, -⟩ := h.choose_spec
    have h0 : bigChild h.choose ≠ 0 := by omega
    have h2 := (bigChild_closed c hy h0).2
    rw [hb] at h2
    have ihy := ih (by omega)
    rw [mass, dif_pos h]
    have hy1 : (2:ℚ) * r ≤ (h.choose : ℚ) + 1 := by exact_mod_cast h2
    have hm : (r:ℚ) * mass X h.choose ≤ 1 := by
      calc (r:ℚ) * mass X h.choose ≤ r * (2 / ((h.choose : ℚ) + 1)) :=
            mul_le_mul_of_nonneg_left ihy (by positivity)
        _ = 2 * r / ((h.choose : ℚ) + 1) := by ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hy1
    gcongr
    linarith
  | case2 r h =>
    rw [mass, dif_neg h]
    gcongr
    norm_num

theorem mass_lt_one (c : Support X) {r : ℕ} (hr : 2 ≤ r) : mass X r < 1 := by
  have h := mass_le_two c r (by omega)
  have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
  have : 2 / ((r:ℚ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  linarith

/-- The exact recursion at a parent: `mass r = (1 + r·mass y)/(r+1)` for `r = bigChild y`. -/
theorem mass_parent (c : Support X) {y : ℕ} (hy : y ∈ X) (h0 : bigChild y ≠ 0) :
    mass X (bigChild y) = (1 + (bigChild y : ℚ) * mass X y) / ((bigChild y : ℚ) + 1) := by
  have hex : ∃ y' ∈ X, bigChild y' = bigChild y ∧ bigChild y < y' := by
    refine ⟨y, hy, rfl, ?_⟩
    have := (bigChild_closed c hy h0).2
    have := (mem_odd3.mp (bigChild_mem h0)).1.two_le
    omega
  conv_lhs => rw [mass, dif_pos hex]
  obtain ⟨hy', hb', -⟩ := hex.choose_spec
  rw [bigChild_inj c hy' hy (by rw [hb']; exact h0) hb']

/-- Sharp chain bound over any `R ⊆ X`: the merged Graham `path_bound` with the largest-child map
and `β = 1/(1 - mass)`; its step hypothesis is the recursion `mass_parent`. -/
theorem prod_le_bottoms (c : Support X) {R : Finset ℕ} (hR : R ⊆ X) :
    ∏ p ∈ R, (1 + 1/(p:ℚ)) ≤ ∏ q ∈ R.filter (fun q => bigChild q ∉ R), 1/(1 - mass X q) := by
  have hne {p : ℕ} (hg : bigChild p ∈ R) : bigChild p ≠ 0 := fun h => by
    rw [h] at hg; have := (c.prime 0 (hR hg)).2; omega
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1.path_bound bigChild (fun q => 1/(1 - mass X q))
    R.card R rfl
  · intro p hp
    exact (c.prime p (hR hp)).1.pos
  · intro p hp hg
    have := (bigChild_closed c (hR hp) (hne hg)).2
    have := (c.prime _ (hR hg)).2
    omega
  · intro p hp p' hp' hg he
    exact bigChild_inj c (hR hp) (hR hp') (hne hg) he
  · intro p hp
    have hp3 := (c.prime p (hR hp)).2
    have hlo := mass_ge X p
    have hhi := mass_lt_one c (r := p) (by omega)
    have hp0 : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    show 1 + 1/(p:ℚ) ≤ 1/(1 - mass X p)
    rw [le_div_iff₀ (by linarith)]
    calc (1 + 1/(p:ℚ)) * (1 - mass X p) ≤ (1 + 1/(p:ℚ)) * (1 - 1/((p:ℚ)+1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 := by field_simp; ring
  · intro p hp hg
    have h0 := hne hg
    have hhi := mass_lt_one c (r := p) (by have := (c.prime p (hR hp)).2; omega)
    have hc := (mem_odd3.mp (bigChild_mem h0)).1.two_le
    show (1 + 1/((bigChild p : ℕ) : ℚ)) * (1/(1 - mass X p)) ≤ 1/(1 - mass X (bigChild p))
    rw [mass_parent c (hR hp) h0]
    set C : ℚ := (bigChild p : ℚ) with hC
    have hC2 : (2:ℚ) ≤ C := by rw [hC]; exact_mod_cast hc
    have h1 : (0:ℚ) < 1 - mass X p := by linarith
    have e : 1 - (1 + C * mass X p) / (C + 1) = C * (1 - mass X p) / (C + 1) := by
      field_simp; ring
    rw [e]
    apply le_of_eq
    field_simp

/-- The known part `X.filter (· ≤ n)` and the unseen part `above X n`. -/
def above (X : Finset ℕ) (n : ℕ) : Finset ℕ := X.filter (fun r => n < r)

/-- Bottoms of the largest-child chains of the unseen part: leaves and first attaching parents. -/
def bottoms (X : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (above X n).filter (fun q => bigChild q ∉ above X n)

theorem weight_split (X : Finset ℕ) (n : ℕ) :
    weight X = weight (X.filter (· ≤ n)) * ∏ p ∈ above X n, (1 + 1/(p:ℚ)) := by
  rw [weight, weight, above, ← Finset.prod_filter_mul_prod_filter_not X (fun r => r ≤ n)]
  congr 1
  rw [Finset.filter_congr (fun x _ => not_le)]

/-- Sharp envelope at the exact prefix `X.filter (· ≤ n)`. -/
theorem sharp_envelope (c : Support X) (n : ℕ) :
    weight X ≤ weight (X.filter (· ≤ n)) * ∏ q ∈ bottoms X n, 1/(1 - mass X q) := by
  rw [weight_split X n]
  exact mul_le_mul_of_nonneg_left (prod_le_bottoms c (Finset.filter_subset _ _))
    (Finset.prod_nonneg (fun p _ => by positivity))

theorem bottoms_sub (X : Finset ℕ) (n : ℕ) : bottoms X n ⊆ X :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

theorem mem_bottoms {X : Finset ℕ} {n q : ℕ} (h : q ∈ bottoms X n) :
    q ∈ X ∧ n < q ∧ bigChild q ∉ above X n := by
  obtain ⟨ha, hb⟩ := Finset.mem_filter.mp h
  obtain ⟨hx, hn⟩ := Finset.mem_filter.mp ha
  exact ⟨hx, hn, hb⟩

theorem mass_nonneg (X : Finset ℕ) (r : ℕ) : 0 ≤ mass X r :=
  le_trans (by positivity) (mass_ge X r)

/-- A leaf bottom: `q+1 = 2^a 3^b`. -/
theorem bottom_leaf (c : Support X) {n q : ℕ} (hq : q ∈ bottoms X n) (h0 : bigChild q = 0) :
    q+1 = 2^(q+1).factorization 2 * 3^(q+1).factorization 3 := by
  have h := shift_eq c (mem_bottoms hq).1
  rwa [odd3_eq_empty h0, Finset.prod_empty, mul_one] at h

/-- A first attaching parent at the exact prefix `K = X.filter (· ≤ n)`: all odd non-3 prime
factors of `q+1` are open tops of `K` (so they are in the prefix), the largest is `bigChild q`. -/
theorem bottom_attach (c : Support X) {n q : ℕ} (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) :
    bigChild q ∈ odd3 (q+1) ∧ (∀ t ∈ odd3 (q+1), t ≤ bigChild q) ∧
      odd3 (q+1) ⊆ tops (X.filter (· ≤ n)) ∧
      q+1 = 2^(q+1).factorization 2 * 3^(q+1).factorization 3 * ∏ t ∈ odd3 (q+1), t := by
  obtain ⟨hqX, hnq, hb⟩ := mem_bottoms hq
  have hbn : bigChild q ≤ n := by
    by_contra h
    exact hb (Finset.mem_filter.mpr ⟨(bigChild_closed c hqX h0).1, by omega⟩)
  refine ⟨bigChild_mem h0, fun t ht => le_bigChild ht, fun t ht => ?_, shift_eq c hqX⟩
  obtain ⟨htp, htd, -, ht2, ht3⟩ := mem_odd3.mp ht
  have htX := (c.closed q hqX t htp ht2 ht3 htd).1
  have htn : t ≤ n := (le_bigChild ht).trans hbn
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨htX, htn⟩, fun u hu hdu => ?_⟩
  obtain ⟨huX, hun⟩ := Finset.mem_filter.mp hu
  have := c.unique t htX q hqX u huX htd hdu
  omega

/-- Attachments are classified by their largest open top: a per-top bound `M` bounds their sum. -/
theorem attach_sum_le (c : Support X) (n : ℕ) {f M : ℕ → ℚ} (hM : ∀ t, 0 ≤ M t)
    (h : ∀ q ∈ bottoms X n, bigChild q ≠ 0 → f q ≤ M (bigChild q)) :
    ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), f q ≤
      ∑ t ∈ tops (X.filter (· ≤ n)), M t := by
  classical
  set A := (bottoms X n).filter (fun q => bigChild q ≠ 0)
  have hA {q} (hq : q ∈ A) := Finset.mem_filter.mp hq
  calc ∑ q ∈ A, f q ≤ ∑ q ∈ A, M (bigChild q) :=
        Finset.sum_le_sum (fun q hq => h q (hA hq).1 (hA hq).2)
    _ = ∑ t ∈ A.image bigChild, M t := by
        rw [Finset.sum_image (fun q hq q' hq' he => bigChild_inj c
          (mem_bottoms (hA hq).1).1 (mem_bottoms (hA hq').1).1 (hA hq).2 he)]
    _ ≤ ∑ t ∈ tops (X.filter (· ≤ n)), M t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
          have hat := bottom_attach c (hA hq).1 (hA hq).2
          exact hat.2.2.1 hat.1
        · exact fun t _ _ => hM t

end Support

/- Additive forms. -/

/-- `1 - ∑ φ ≤ ∏ (1 - φ)` for `0 ≤ φ ≤ 1`. -/
theorem one_sub_sum_le_prod {S : Finset ℕ} {φ : ℕ → ℚ} (h0 : ∀ s ∈ S, 0 ≤ φ s)
    (h1 : ∀ s ∈ S, φ s ≤ 1) : 1 - ∑ s ∈ S, φ s ≤ ∏ s ∈ S, (1 - φ s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hS := ih (fun s hs => h0 s (Finset.mem_insert_of_mem hs))
      (fun s hs => h1 s (Finset.mem_insert_of_mem hs))
    have ha0 := h0 a (Finset.mem_insert_self a S)
    have ha1 := h1 a (Finset.mem_insert_self a S)
    have hsum : 0 ≤ ∑ s ∈ S, φ s :=
      Finset.sum_nonneg (fun s hs => h0 s (Finset.mem_insert_of_mem hs))
    nlinarith [mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ 1 - φ a), mul_nonneg ha0 hsum]

/-- The weighted additive chain bound: `∏ 1/(1 - φ) · (1 - ∑ φ) ≤ 1` when `0 ≤ φ`, `∑ φ < 1`. -/
theorem prod_inv_mul_le {S : Finset ℕ} {φ : ℕ → ℚ} (h0 : ∀ s ∈ S, 0 ≤ φ s)
    (hlt : ∑ s ∈ S, φ s < 1) : (∏ s ∈ S, 1/(1 - φ s)) * (1 - ∑ s ∈ S, φ s) ≤ 1 := by
  have h1 : ∀ s ∈ S, φ s < 1 := fun s hs =>
    (Finset.single_le_sum h0 hs).trans_lt hlt
  have hP := one_sub_sum_le_prod h0 (fun s hs => (h1 s hs).le)
  have hpos : 0 < ∏ s ∈ S, (1 - φ s) := Finset.prod_pos (fun s hs => by linarith [h1 s hs])
  rw [Finset.prod_div_distrib, Finset.prod_const_one, div_mul_eq_mul_div, one_mul,
    div_le_one hpos]
  exact hP

section Support

variable {X : Finset ℕ}

/-- One additive sum over all bottoms (the attachment/leaf knapsack of the search). -/
theorem sharp_additive (c : Support X) (n : ℕ) (hlt : ∑ q ∈ bottoms X n, mass X q < 1) :
    weight X * (1 - ∑ q ∈ bottoms X n, mass X q) ≤ weight (X.filter (· ≤ n)) := by
  have hK : 0 ≤ weight (X.filter (· ≤ n)) := Finset.prod_nonneg (fun p _ => by positivity)
  calc weight X * (1 - ∑ q ∈ bottoms X n, mass X q)
      ≤ (weight (X.filter (· ≤ n)) * ∏ q ∈ bottoms X n, 1/(1 - mass X q)) *
          (1 - ∑ q ∈ bottoms X n, mass X q) :=
        mul_le_mul_of_nonneg_right (sharp_envelope c n) (by linarith)
    _ = weight (X.filter (· ≤ n)) * ((∏ q ∈ bottoms X n, 1/(1 - mass X q)) *
          (1 - ∑ q ∈ bottoms X n, mass X q)) := by ring
    _ ≤ weight (X.filter (· ≤ n)) * 1 :=
        mul_le_mul_of_nonneg_left (prod_inv_mul_le (fun q _ => mass_nonneg X q) hlt) hK
    _ = _ := mul_one _

/-- Attachments (`bigChild ≠ 0`) and leaves (`bigChild = 0`) as two separate additive sums. -/
theorem sharp_split (c : Support X) (n : ℕ)
    (hA : ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q < 1)
    (hL : ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q < 1) :
    weight X * (1 - ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q) *
      (1 - ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q) ≤
      weight (X.filter (· ≤ n)) := by
  set A := (bottoms X n).filter (fun q => bigChild q ≠ 0)
  set L := (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0)
  have h0 : ∀ q ∈ bottoms X n, 0 ≤ mass X q := fun q _ => mass_nonneg X q
  have hPA := prod_inv_mul_le (S := A) (fun q hq => h0 q (Finset.mem_filter.mp hq).1) hA
  have hPL := prod_inv_mul_le (S := L) (fun q hq => h0 q (Finset.mem_filter.mp hq).1) hL
  have hsplit : (∏ q ∈ A, 1/(1 - mass X q)) * (∏ q ∈ L, 1/(1 - mass X q)) =
      ∏ q ∈ bottoms X n, 1/(1 - mass X q) :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  have hK : 0 ≤ weight (X.filter (· ≤ n)) := Finset.prod_nonneg (fun p _ => by positivity)
  have hA1 : 0 ≤ 1 - ∑ q ∈ A, mass X q := by linarith
  have hL1 : 0 ≤ 1 - ∑ q ∈ L, mass X q := by linarith
  have hPA0 : 0 ≤ ∏ q ∈ A, 1/(1 - mass X q) := Finset.prod_nonneg (fun q hq => by
    have := (Finset.single_le_sum (fun q hq => h0 q (Finset.mem_filter.mp hq).1) hq).trans_lt hA
    exact div_nonneg zero_le_one (by linarith))
  have hPL0 : 0 ≤ ∏ q ∈ L, 1/(1 - mass X q) := Finset.prod_nonneg (fun q hq => by
    have := (Finset.single_le_sum (fun q hq => h0 q (Finset.mem_filter.mp hq).1) hq).trans_lt hL
    exact div_nonneg zero_le_one (by linarith))
  calc weight X * (1 - ∑ q ∈ A, mass X q) * (1 - ∑ q ∈ L, mass X q)
      ≤ weight (X.filter (· ≤ n)) * ((∏ q ∈ A, 1/(1 - mass X q)) * (∏ q ∈ L, 1/(1 - mass X q))) *
          (1 - ∑ q ∈ A, mass X q) * (1 - ∑ q ∈ L, mass X q) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sharp_envelope c n) hA1) hL1
    _ = weight (X.filter (· ≤ n)) * (((∏ q ∈ A, 1/(1 - mass X q)) * (1 - ∑ q ∈ A, mass X q)) *
          ((∏ q ∈ L, 1/(1 - mass X q)) * (1 - ∑ q ∈ L, mass X q))) := by ring
    _ ≤ weight (X.filter (· ≤ n)) * (1 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hPA hPL (mul_nonneg hPL0 hL1) zero_le_one) hK
    _ = _ := by ring

end Support

/- Large leaves. -/

/-- A doubling set of reals `2/(q+1)` above `a` sums to at most `4/(a+1)`. -/
theorem geom_tail : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2*q+1 ≤ q') →
    ∑ q ∈ Q, 2/((q:ℚ)+1) ≤ 4/((a:ℚ)+1) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ _ _
    rw [Finset.card_eq_zero.mp hQ, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro Q a hcard hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have ih' := ih (Q.erase q) (2*q+1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have haq : (a:ℚ) ≤ q := by exact_mod_cast hge q hqQ
    rw [← Finset.add_sum_erase Q _ hqQ]
    have e : 4/(((2*q+1 : ℕ) : ℚ)+1) = 2/((q:ℚ)+1) := by push_cast; field_simp; ring
    rw [e] at ih'
    calc 2/((q:ℚ)+1) + ∑ x ∈ Q.erase q, 2/((x:ℚ)+1) ≤ 2/((q:ℚ)+1) + 2/((q:ℚ)+1) := by linarith
      _ = 4/((q:ℚ)+1) := by ring
      _ ≤ 4/((a:ℚ)+1) := by gcongr

/-- At most `∑ v + 1` distinct values of `v` occur. -/
theorem card_image_le (F : Finset ℕ) (v : ℕ → ℕ) : (F.image v).card ≤ ∑ p ∈ F, v p + 1 := by
  classical
  set J := F.image v
  have hpos : (J.filter (fun j => j ≠ 0)).card ≤ ∑ p ∈ F, v p := calc
    (J.filter (fun j => j ≠ 0)).card = ∑ j ∈ J.filter (fun j => j ≠ 0), 1 :=
        Finset.card_eq_sum_ones _
    _ ≤ ∑ j ∈ J.filter (fun j => j ≠ 0), j :=
        Finset.sum_le_sum (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
    _ ≤ ∑ j ∈ J, j := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ∑ j ∈ J, ∑ p ∈ F.filter (fun p => v p = j), v p := Finset.sum_le_sum (fun j hj => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨hp, rfl⟩))
    _ = ∑ p ∈ F, v p := Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem v hp) v
  have hzero : (J.filter (fun j => ¬ j ≠ 0)).card ≤ 1 :=
    Finset.card_le_one.mpr (fun a ha b hb => by
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
  have := Finset.card_filter_add_card_filter_not (s := J) (fun j => j ≠ 0)
  omega

section Support

variable {X : Finset ℕ}

/-- Leaves above `N` whose ternary exponents sum to at most `m` have total mass `≤ 4(m+1)/(N+2)`:
`mass ≤ 2/(q+1)` and one doubling geometric tail per exponent. -/
theorem leaf_mass_le (c : Support X) {N m : ℕ} {F : Finset ℕ} (hF : F ⊆ X)
    (hleaf : ∀ q ∈ F, bigChild q = 0) (hN : ∀ q ∈ F, N < q)
    (hsum : ∑ q ∈ F, (q+1).factorization 3 ≤ m) :
    ∑ q ∈ F, mass X q ≤ 4 * ((m:ℚ)+1) / ((N:ℚ)+2) := by
  classical
  let v : ℕ → ℕ := fun q => (q+1).factorization 3
  let J := F.image v
  have hform (q) (hq : q ∈ F) : TernaryStructure.IsLeaf q := by
    have hqX := c.prime q (hF hq)
    refine ⟨even_iff_two_dvd.mp ((hqX.1.odd_of_ne_two (by omega)).add_one), fun r hr hr2 hd => ?_⟩
    by_contra h3
    have hmem : r ∈ odd3 (q+1) :=
      mem_odd3.mpr ⟨hr, hd, by omega, hr2, fun h => h3 (Finset.mem_singleton.mpr h)⟩
    rw [odd3_eq_empty (hleaf q hq)] at hmem
    exact absurd hmem (Finset.notMem_empty r)
  have hfib : ∀ j ∈ J, ∑ q ∈ F.filter (fun q => v q = j), 2/((q:ℚ)+1) ≤ 4/((N:ℚ)+2) := by
    intro j _
    set G := F.filter (fun q => v q = j)
    have hG (q) (hq : q ∈ G) := Finset.mem_filter.mp hq
    have h := geom_tail G.card G (N+1) rfl (fun q hq => hN q (hG q hq).1)
      (fun q hq q' hq' hlt => TernaryStructure.fiber_double (hform q (hG q hq).1)
        (hform q' (hG q' hq').1) ((hG q hq).2.trans (hG q' hq').2.symm) hlt)
    have e : 4/(((N+1:ℕ):ℚ)+1) = 4/((N:ℚ)+2) := by push_cast; ring
    rwa [e] at h
  have hJ : (J.card : ℚ) ≤ (m:ℚ)+1 := by
    have h1 : J.card ≤ ∑ p ∈ F, v p + 1 := card_image_le F v
    have h2 : ∑ p ∈ F, v p ≤ m := hsum
    exact_mod_cast (show J.card ≤ m+1 by omega)
  calc ∑ q ∈ F, mass X q ≤ ∑ q ∈ F, 2/((q:ℚ)+1) :=
        Finset.sum_le_sum (fun q hq => mass_le_two c q (by have := (c.prime q (hF hq)).2; omega))
    _ = ∑ j ∈ J, ∑ q ∈ F.filter (fun q => v q = j), 2/((q:ℚ)+1) :=
        (Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem v hq) _).symm
    _ ≤ ∑ j ∈ J, 4/((N:ℚ)+2) := Finset.sum_le_sum hfib
    _ = (J.card : ℚ) * (4/((N:ℚ)+2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m:ℚ)+1) * (4/((N:ℚ)+2)) := mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = 4 * ((m:ℚ)+1) / ((N:ℚ)+2) := by ring

end Support

/- Computable path masses at integer scale `P`, as `path_mass` in `largest_ternary.py`. -/

/-- Ceiling division `⌈a/b⌉` (for `0 < b`). -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem le_cdiv {a b : ℕ} (hb : 0 < b) : (a:ℚ) / b ≤ cdiv a b := by
  have h : a ≤ b * cdiv a b := by
    unfold cdiv
    have e := Nat.div_add_mod (a + b - 1) b
    have hm := Nat.mod_lt (a + b - 1) hb
    set q := (a + b - 1) / b
    set t := b * q
    omega
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have : (a:ℚ) ≤ (b:ℚ) * (cdiv a b : ℚ) := by exact_mod_cast h
  linarith

/-- Parent scan of `path_mass`: multipliers `k = 1, …, L` (parent `y = 2rk - 1`, tested by `keep`,
bounded by `f`); stop once the Graham tail `⌈P/(rk)⌉` is at most the running maximum; after `k = L`
add the Graham fallback `⌈P/((L+1)r)⌉`. The argument `n` counts the multipliers left (`k = L - n`). -/
def scan (P L r : ℕ) (keep : ℕ → Bool) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => max acc (cdiv P ((L+1)*r))
  | n+1, acc =>
    if cdiv P (r*(L-n)) ≤ acc then acc
    else scan P L r keep f n (if keep (2*r*(L-n)-1) then max acc (f (2*r*(L-n)-1)) else acc)

/-- `path_mass` of `largest_ternary.py` (there `L = 4`, depth `3`): an upper bound for
`P · mass X r` (`mass_le_pathMass`). -/
def pathMass (P L : ℕ) (keep : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, r => cdiv (2*P) (r+1)
  | d+1, r => cdiv (P + r * scan P L r keep (pathMass P L keep d) L 0) (r+1)

theorem scan_ge {P L r : ℕ} {keep : ℕ → Bool} {f : ℕ → ℕ} :
    ∀ n acc, acc ≤ scan P L r keep f n acc := by
  intro n
  induction n with
  | zero => intro acc; exact le_max_left _ _
  | succ n ih =>
    intro acc
    unfold scan
    by_cases h1 : cdiv P (r*(L-n)) ≤ acc
    · rw [if_pos h1]
    · rw [if_neg h1]
      refine le_trans ?_ (ih _)
      split
      · exact le_max_left _ _
      · exact le_rfl

section Support

variable {X : Finset ℕ}

/-- The scan bounds the mass of every parent `y = 2rm - 1` of `r` in `X`. -/
theorem scan_spec (c : Support X) {P L r : ℕ} {keep : ℕ → Bool} {f : ℕ → ℕ}
    (hkeep : ∀ y ∈ X, keep y = true) {y m : ℕ} (hy : y ∈ X) (hym : y + 1 = 2 * r * m)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hf : (P:ℚ) * mass X y ≤ f y) :
    ∀ n (acc : ℕ), n ≤ L → (L - n < m ∨ (P:ℚ) * mass X y ≤ acc) →
      (P:ℚ) * mass X y ≤ scan P L r keep f n acc := by
  have hG : ∀ k, 1 ≤ k → k ≤ m → (P:ℚ) * mass X y ≤ cdiv P (r*k) := by
    intro k hk hkm
    have h2 := mass_le_two c y (by have := (c.prime y hy).2; omega)
    have hy1 : (y:ℚ) + 1 = 2 * r * m := by exact_mod_cast hym
    have hrk : (0:ℚ) < r * k := by exact_mod_cast (show 0 < r * k by positivity)
    have hkm' : (r:ℚ) * k ≤ r * m := by exact_mod_cast Nat.mul_le_mul_left r hkm
    calc (P:ℚ) * mass X y ≤ P * (2 / ((y:ℚ) + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = P / (r * m) := by rw [hy1]; field_simp
      _ ≤ P / (r * k) := div_le_div_of_nonneg_left (by positivity) hrk hkm'
      _ = ((P:ℕ):ℚ) / ((r*k : ℕ):ℚ) := by push_cast; ring
      _ ≤ cdiv P (r*k) := le_cdiv (by exact_mod_cast hrk)
  intro n
  induction n with
  | zero =>
    intro acc _ h
    unfold scan
    rcases h with h | h
    · have := hG (L+1) (by omega) (by omega)
      rw [mul_comm r] at this
      exact this.trans (by exact_mod_cast le_max_right _ _)
    · exact h.trans (by exact_mod_cast le_max_left _ _)
  | succ n ih =>
    intro acc hn h
    unfold scan
    by_cases h1 : cdiv P (r*(L-n)) ≤ acc
    · rw [if_pos h1]
      rcases h with h | h
      · exact (hG (L-n) (by omega) (by omega)).trans (by exact_mod_cast h1)
      · exact h
    · rw [if_neg h1]
      have hacc : acc ≤ (if keep (2*r*(L-n)-1) then max acc (f (2*r*(L-n)-1)) else acc) := by
        split
        · exact le_max_left _ _
        · exact le_rfl
      apply ih _ (by omega)
      rcases lt_trichotomy (L-n) m with hlt | heq | hgt
      · exact Or.inl hlt
      · right
        have hyk : 2*r*(L-n)-1 = y := by rw [heq]; omega
        rw [hyk, hkeep y hy, if_pos rfl]
        exact hf.trans (by exact_mod_cast le_max_right _ _)
      · right
        rcases h with h | h
        · omega
        · exact h.trans (by exact_mod_cast hacc)

/-- Soundness of the computable path mass: `P · mass X r ≤ pathMass P L keep d r` whenever `keep`
accepts every support prime. -/
theorem mass_le_pathMass (c : Support X) {P L : ℕ} {keep : ℕ → Bool}
    (hkeep : ∀ y ∈ X, keep y = true) :
    ∀ d r, 1 ≤ r → (P:ℚ) * mass X r ≤ pathMass P L keep d r := by
  intro d
  induction d with
  | zero =>
    intro r hr
    rw [pathMass]
    calc (P:ℚ) * mass X r ≤ P * (2 / ((r:ℚ) + 1)) :=
          mul_le_mul_of_nonneg_left (mass_le_two c r hr) (by positivity)
      _ = ((2*P : ℕ):ℚ) / ((r+1 : ℕ):ℚ) := by push_cast; ring
      _ ≤ cdiv (2*P) (r+1) := le_cdiv (by omega)
  | succ d ih =>
    intro r hr
    rw [pathMass]
    set S := scan P L r keep (pathMass P L keep d) L 0
    have hS : ∀ y ∈ X, bigChild y = r → r < y → (P:ℚ) * mass X y ≤ S := by
      intro y hy hb _
      have h0 : bigChild y ≠ 0 := by omega
      obtain ⟨m, hym, -, -⟩ := parent_shape c hy h0
      rw [hb] at hym
      have hm : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hym)
      exact scan_spec c hkeep hy hym hm hr (ih y (by omega)) L 0 le_rfl (Or.inl (by omega))
    rcases Nat.eq_zero_or_pos P with hP | hP
    · subst hP
      simp
    · have hP' : (0:ℚ) < P := by exact_mod_cast hP
      have hM := mass_le_of_parents (X := X) (r := r) (M := (S:ℚ) / P) (by positivity)
        (fun y hy hb hlt => by
          rw [le_div_iff₀ hP']
          linarith [hS y hy hb hlt])
      calc (P:ℚ) * mass X r ≤ P * ((1 + r * ((S:ℚ) / P)) / ((r:ℚ) + 1)) :=
            mul_le_mul_of_nonneg_left hM (by positivity)
        _ = ((P + r * S : ℕ):ℚ) / ((r+1 : ℕ):ℚ) := by push_cast; field_simp
        _ ≤ cdiv (P + r * S) (r+1) := le_cdiv (by omega)

end Support

/- The final check of the solvers, for any target `W` with `B · W < (B+1) · weight X`. -/

section Support

variable {X : Finset ℕ}

/-- One additive sum (`attachment_bound`): `(B+1) · weight K ≤ B · W · (1 - M)` with
`∑_{bottoms} mass ≤ M < 1` is impossible. -/
theorem refute_additive (c : Support X) {B n : ℕ} {W M : ℚ}
    (hwin : (B:ℚ) * W < ((B:ℚ)+1) * weight X)
    (hM : ∑ q ∈ bottoms X n, mass X q ≤ M) (hM1 : M < 1)
    (hK : ((B:ℚ)+1) * weight (X.filter (· ≤ n)) ≤ (B:ℚ) * W * (1 - M)) : False := by
  have hs := sharp_additive c n (hM.trans_lt hM1)
  have hX : 0 ≤ weight X := Finset.prod_nonneg (fun p _ => by positivity)
  have h1 : weight X * (1 - M) ≤ weight (X.filter (· ≤ n)) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hX) hs
  have hB : (0:ℚ) ≤ (B:ℚ) + 1 := by positivity
  have h2 : ((B:ℚ)+1) * weight X * (1 - M) ≤ (B:ℚ) * W * (1 - M) := by
    calc ((B:ℚ)+1) * weight X * (1 - M) = ((B:ℚ)+1) * (weight X * (1 - M)) := by ring
      _ ≤ ((B:ℚ)+1) * weight (X.filter (· ≤ n)) := mul_le_mul_of_nonneg_left h1 hB
      _ ≤ _ := hK
  have h3 : ((B:ℚ)+1) * weight X ≤ (B:ℚ) * W := le_of_mul_le_mul_right h2 (by linarith)
  linarith

/-- Attachments and leaves separately (`forces_next`):
`(B+1) · weight K ≤ B · W · (1 - M_A)(1 - M_L)` is impossible. -/
theorem refute_split (c : Support X) {B n : ℕ} {W MA ML : ℚ}
    (hwin : (B:ℚ) * W < ((B:ℚ)+1) * weight X)
    (hA : ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q ≤ MA) (hA1 : MA < 1)
    (hL : ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤ ML) (hL1 : ML < 1)
    (hK : ((B:ℚ)+1) * weight (X.filter (· ≤ n)) ≤ (B:ℚ) * W * (1 - MA) * (1 - ML)) : False := by
  have hs := sharp_split c n (hA.trans_lt hA1) (hL.trans_lt hL1)
  have hX : 0 ≤ weight X := Finset.prod_nonneg (fun p _ => by positivity)
  have h1 : weight X * (1 - MA) * (1 - ML) ≤ weight (X.filter (· ≤ n)) := by
    refine le_trans ?_ hs
    apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hX) (by linarith) (by linarith)
    exact mul_nonneg hX (by linarith [Finset.sum_nonneg (fun q (_ : q ∈ (bottoms X n).filter
      (fun q => bigChild q ≠ 0)) => mass_nonneg X q)])
  have hB : (0:ℚ) ≤ (B:ℚ) + 1 := by positivity
  have hpos : (0:ℚ) < (1 - MA) * (1 - ML) := mul_pos (by linarith) (by linarith)
  have h2 : ((B:ℚ)+1) * weight X * ((1 - MA) * (1 - ML)) ≤ (B:ℚ) * W * ((1 - MA) * (1 - ML)) := by
    calc ((B:ℚ)+1) * weight X * ((1 - MA) * (1 - ML)) =
          ((B:ℚ)+1) * (weight X * (1 - MA) * (1 - ML)) := by ring
      _ ≤ ((B:ℚ)+1) * weight (X.filter (· ≤ n)) := mul_le_mul_of_nonneg_left h1 hB
      _ ≤ _ := by linarith [hK]
  have h3 : ((B:ℚ)+1) * weight X ≤ (B:ℚ) * W := le_of_mul_le_mul_right h2 hpos
  linarith

end Support

/-- `refute_additive` for `TernarySupport.Data` (`W = (9/8)^k`). -/
theorem sharp_refute {k B : ℕ} {X : Finset ℕ} (c : Data k B X) (n : ℕ) {M : ℚ}
    (hM : ∑ q ∈ bottoms X n, mass X q ≤ M) (hM1 : M < 1)
    (hK : ((B:ℚ)+1) * weight (X.filter (· ≤ n)) ≤ (B:ℚ) * target k * (1 - M)) : False :=
  refute_additive c.support c.window.1 hM hM1 hK

/-- `refute_split` for `TernarySupport.Data` (`W = (9/8)^k`). -/
theorem sharp_refute_split {k B : ℕ} {X : Finset ℕ} (c : Data k B X) (n : ℕ) {MA ML : ℚ}
    (hA : ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q ≤ MA) (hA1 : MA < 1)
    (hL : ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤ ML) (hL1 : ML < 1)
    (hK : ((B:ℚ)+1) * weight (X.filter (· ≤ n)) ≤ (B:ℚ) * target k * (1 - MA) * (1 - ML)) :
    False :=
  refute_split c.support c.window.1 hA hA1 hL hL1 hK

end TernaryPaths

end

section -- TernaryNode

/-
# Node checks of `largest_ternary.py` at an exact prefix

For the exact prefix `K = X.filter (· ≤ n)` (every unseen prime exceeds `n`) and `n ≤ B`:

* **Small leaves** (`n < q ≤ B`): `knapBest w b items` is the 0/1 knapsack `best[b]` over candidate
  pairs `(r, j)` with value `w r` (e.g. `pathMass`); `sum_le_knapBest` shows it dominates every
  selection with `∑ j ≤ b` (free `j = 0` items count once). The budget is `b = v - 2 - spent K`.
* **Large leaves** (`q > B`): `beyond P B m = ⌈4P(m+1)/(B+2)⌉` with `m = v - 1 - spent K`.
* `leaf_sum_le`: `P · ∑_{leaf bottoms} mass ≤ knapBest + beyond`.
* `node_refute` (`attachment_bound`, per-top maxima `M t`) and `node_refute_split` (`forces_next`,
  attachments `≤ 2/n` each) turn the solver's cross-multiplied check into `False`.

All statements take `Support X` and the balance facts `2 ≤ v`, `spent X ≤ v - 1`,
`spent (X.filter (· ≤ B)) ≤ v - 2` and `B·W < (B+1)·weight X` explicitly, so they serve every terminal
pair `(s, v)` (`TernarySupport.Data` with `v = 2k`, `W = (9/8)^k`, and the general profile data).
-/

open scoped BigOperators

namespace TernaryPaths

open TernarySupport

/- 0/1 knapsack. -/

/-- Best value of a 0/1 selection of items `(r, j)` with `∑ j ≤ b` (specification). -/
def knap (w : ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (r, j) :: rest, b =>
    if j ≤ b then max (knap w rest b) (knap w rest (b - j) + w r) else knap w rest b

/-- The table `[best 0, …, best b]` of `largest_ternary.py`, one pass per item. -/
def knapTable (w : ℕ → ℕ) (b : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => List.replicate (b+1) 0
  | (r, j) :: rest =>
    let t := knapTable w b rest
    (List.range (b+1)).map (fun i =>
      if j ≤ i then max (t.getD i 0) (t.getD (i-j) 0 + w r) else t.getD i 0)

/-- `best[b]` after all items. -/
def knapBest (w : ℕ → ℕ) (b : ℕ) (items : List (ℕ × ℕ)) : ℕ := (knapTable w b items).getD b 0

theorem knapTable_getD (w : ℕ → ℕ) (b : ℕ) :
    ∀ (items : List (ℕ × ℕ)) (i : ℕ), i ≤ b → (knapTable w b items).getD i 0 = knap w items i := by
  intro items
  induction items with
  | nil =>
    intro i hi
    simp [knapTable, knap, List.getD_eq_getElem?_getD, hi]
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    intro i hi
    simp only [knapTable, knap]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [ih i hi, ih (i - j) (by omega)]

/-- The knapsack dominates every selection `F` whose pairs `(q, cost q)` are items and whose
costs sum to at most `b`. -/
theorem sum_le_knap (w : ℕ → ℕ) :
    ∀ (items : List (ℕ × ℕ)) (b : ℕ) (F : Finset ℕ) (cost : ℕ → ℕ),
      (∀ q ∈ F, (q, cost q) ∈ items) → ∑ q ∈ F, cost q ≤ b → ∑ q ∈ F, w q ≤ knap w items b := by
  classical
  intro items
  induction items with
  | nil =>
    intro b F cost hF _
    have : F = ∅ := Finset.eq_empty_of_forall_notMem (fun q hq => by simpa using hF q hq)
    simp [this]
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    intro b F cost hF hb
    by_cases htake : r ∈ F ∧ cost r = j
    · obtain ⟨hrF, hcr⟩ := htake
      have hsplit := Finset.sum_erase_add F cost hrF
      have hjb : j ≤ b := by omega
      have hrest : ∀ q ∈ F.erase r, (q, cost q) ∈ rest := by
        intro q hq
        obtain ⟨hqr, hqF⟩ := Finset.mem_erase.mp hq
        rcases List.mem_cons.mp (hF q hqF) with h | h
        · exact absurd (Prod.mk.inj h).1 hqr
        · exact h
      have hih := ih (b - j) (F.erase r) cost hrest (by omega)
      simp only [knap, if_pos hjb]
      rw [← Finset.sum_erase_add F w hrF]
      exact le_max_of_le_right (by omega)
    · have hrest : ∀ q ∈ F, (q, cost q) ∈ rest := by
        intro q hq
        rcases List.mem_cons.mp (hF q hq) with h | h
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h
          subst h1
          exact absurd ⟨hq, h2⟩ htake
        · exact h
      have hih := ih b F cost hrest hb
      simp only [knap]
      split
      · exact le_max_of_le_left hih
      · exact hih

theorem sum_le_knapBest {w : ℕ → ℕ} {b : ℕ} {items : List (ℕ × ℕ)} {F : Finset ℕ}
    {cost : ℕ → ℕ} (hF : ∀ q ∈ F, (q, cost q) ∈ items) (hb : ∑ q ∈ F, cost q ≤ b) :
    ∑ q ∈ F, w q ≤ knapBest w b items := by
  rw [knapBest, knapTable_getD w b items b le_rfl]
  exact sum_le_knap w items b F cost hF hb

/-- The beyond-`B` leaf term `⌈4P(m+1)/(B+2)⌉` (`beyond` in `largest_ternary.py`, `m+1 = v - spent`). -/
def beyond (P B m : ℕ) : ℕ := cdiv (4 * P * (m+1)) (B+2)

section Support

variable {X : Finset ℕ}

/-- `spent` of a disjoint union with the prefix. -/
theorem spent_union {K F : Finset ℕ} (h : Disjoint K F) :
    spent (K ∪ F) = spent K + ∑ q ∈ F, (q+1).factorization 3 := by
  unfold spent
  rw [Finset.sum_union h]

/-- A bottom up to `B` fits the reserved ternary cap together with the prefix. -/
theorem bottom_cost_le {v B n q : ℕ} (hv : 2 ≤ v) (hcap : spent (X.filter (· ≤ B)) ≤ v - 2)
    (hn : n ≤ B) (hq : q ∈ bottoms X n) (hqB : q ≤ B) :
    spent (X.filter (· ≤ n)) + (q+1).factorization 3 + 2 ≤ v := by
  classical
  obtain ⟨hqX, hnq, -⟩ := mem_bottoms hq
  have hnot : q ∉ X.filter (· ≤ n) := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have hsub : insert q (X.filter (· ≤ n)) ⊆ X.filter (· ≤ B) := by
    refine Finset.insert_subset (Finset.mem_filter.mpr ⟨hqX, hqB⟩) ?_
    intro t ht
    obtain ⟨htX, htn⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨htX, by omega⟩
  have h := Finset.sum_le_sum_of_subset (f := fun r => (r+1).factorization 3) hsub
  rw [Finset.sum_insert hnot] at h
  unfold spent at hcap ⊢
  omega

/-- Free mass of a prime above `E`: `P · mass q ≤ ⌈2P/(E+2)⌉`. -/
theorem mass_le_free (c : Support X) {P E q : ℕ} (hq : q ∈ X) (hE : E < q) :
    (P:ℚ) * mass X q ≤ cdiv (2*P) (E+2) := by
  have h2 := mass_le_two c q (by have := (c.prime q hq).2; omega)
  have hq' : (E:ℚ) + 2 ≤ (q:ℚ) + 1 := by exact_mod_cast (show E + 2 ≤ q + 1 by omega)
  calc (P:ℚ) * mass X q ≤ P * (2 / ((q:ℚ) + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ P * (2 / ((E:ℚ) + 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hq')
          (by positivity)
    _ = ((2*P : ℕ):ℚ) / ((E+2 : ℕ):ℚ) := by push_cast; ring
    _ ≤ cdiv (2*P) (E+2) := le_cdiv (by omega)

/-- Leaf bottoms at the exact prefix: knapsack below `B`, analytic term above `B`. -/
theorem leaf_sum_le (c : Support X) {v B n P : ℕ} (hv : 2 ≤ v)
    (hbudget : spent X ≤ v - 1) (hcap : spent (X.filter (· ≤ B)) ≤ v - 2) (hn : n ≤ B)
    {w : ℕ → ℕ} (hw : ∀ q ∈ X, (P:ℚ) * mass X q ≤ w q) {items : List (ℕ × ℕ)}
    (hcov : ∀ q ∈ X, n < q → q ≤ B → bigChild q = 0 →
      spent (X.filter (· ≤ n)) + (q+1).factorization 3 + 2 ≤ v →
      (q, (q+1).factorization 3) ∈ items) :
    (P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      ((knapBest w (v - 2 - spent (X.filter (· ≤ n))) items +
        beyond P B (v - 1 - spent (X.filter (· ≤ n))) : ℕ) : ℚ) := by
  classical
  set K := X.filter (· ≤ n) with hKdef
  set Lf := (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0)
  set S := Lf.filter (· ≤ B)
  set G := Lf.filter (fun q => ¬ q ≤ B)
  have hLf {q} (hq : q ∈ Lf) : q ∈ bottoms X n ∧ bigChild q = 0 := by
    obtain ⟨hb, h0⟩ := Finset.mem_filter.mp hq
    exact ⟨hb, by simpa using h0⟩
  have hS {q} (hq : q ∈ S) : q ∈ bottoms X n ∧ bigChild q = 0 ∧ q ≤ B := by
    obtain ⟨hl, hB⟩ := Finset.mem_filter.mp hq
    exact ⟨(hLf hl).1, (hLf hl).2, hB⟩
  have hG {q} (hq : q ∈ G) : q ∈ bottoms X n ∧ bigChild q = 0 ∧ B < q := by
    obtain ⟨hl, hB⟩ := Finset.mem_filter.mp hq
    exact ⟨(hLf hl).1, (hLf hl).2, by omega⟩
  have hdisj {F : Finset ℕ} (hF : ∀ q ∈ F, q ∈ bottoms X n) : Disjoint K F :=
    Finset.disjoint_left.mpr (fun q hqK hqF => by
      have := (mem_bottoms (hF q hqF)).2.1
      have := (Finset.mem_filter.mp hqK).2
      omega)
  -- small leaves: the knapsack
  have hSsum : ∑ q ∈ S, (q+1).factorization 3 ≤ v - 2 - spent K := by
    have hsub : K ∪ S ⊆ X.filter (· ≤ B) := by
      intro t ht
      rcases Finset.mem_union.mp ht with h | h
      · obtain ⟨htX, htn⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨htX, by omega⟩
      · exact Finset.mem_filter.mpr ⟨(mem_bottoms (hS h).1).1, (hS h).2.2⟩
    have h1 : spent (K ∪ S) ≤ spent (X.filter (· ≤ B)) := Finset.sum_le_sum_of_subset hsub
    have h2 := spent_union (hdisj (fun q hq => (hS hq).1))
    omega
  have hknap : ∑ q ∈ S, w q ≤ knapBest w (v - 2 - spent K) items :=
    sum_le_knapBest (cost := fun q => (q+1).factorization 3)
      (fun q hq => hcov q (mem_bottoms (hS hq).1).1 (mem_bottoms (hS hq).1).2.1 (hS hq).2.2
        (hS hq).2.1 (bottom_cost_le hv hcap hn (hS hq).1 (hS hq).2.2)) hSsum
  have hSq : (P:ℚ) * ∑ q ∈ S, mass X q ≤ (knapBest w (v - 2 - spent K) items : ℚ) := by
    rw [Finset.mul_sum]
    calc ∑ q ∈ S, (P:ℚ) * mass X q ≤ ∑ q ∈ S, (w q : ℚ) :=
          Finset.sum_le_sum (fun q hq => hw q (mem_bottoms (hS hq).1).1)
      _ = ((∑ q ∈ S, w q : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ _ := by exact_mod_cast hknap
  -- large leaves: the analytic term
  have hGsum : ∑ q ∈ G, (q+1).factorization 3 ≤ v - 1 - spent K := by
    have hsub : K ∪ G ⊆ X := by
      intro t ht
      rcases Finset.mem_union.mp ht with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (mem_bottoms (hG h).1).1
    have h1 : spent (K ∪ G) ≤ spent X := Finset.sum_le_sum_of_subset hsub
    have h2 := spent_union (hdisj (fun q hq => (hG hq).1))
    omega
  have hGm := leaf_mass_le c (N := B) (F := G) (fun q hq => (mem_bottoms (hG hq).1).1)
    (fun q hq => (hG hq).2.1) (fun q hq => (hG hq).2.2) hGsum
  have hGq : (P:ℚ) * ∑ q ∈ G, mass X q ≤ (beyond P B (v - 1 - spent K) : ℚ) := by
    calc (P:ℚ) * ∑ q ∈ G, mass X q ≤ P * (4 * (((v - 1 - spent K : ℕ) : ℚ) + 1) / ((B:ℚ) + 2)) :=
          mul_le_mul_of_nonneg_left hGm (by positivity)
      _ = ((4 * P * (v - 1 - spent K + 1) : ℕ) : ℚ) / ((B + 2 : ℕ) : ℚ) := by push_cast; ring
      _ ≤ _ := le_cdiv (by omega)
  rw [← Finset.sum_filter_add_sum_filter_not Lf (· ≤ B), mul_add]
  push_cast
  linarith

/-- `attachment_bound(n)` of `largest_ternary.py`: per-top maxima `M t ≥ P · mass` of the attaching
bottom with largest top `t`, plus the leaf term, in scale `P`. -/
theorem node_refute (c : Support X) {v B n P : ℕ} {W : ℚ} (hv : 2 ≤ v)
    (hbudget : spent X ≤ v - 1) (hcap : spent (X.filter (· ≤ B)) ≤ v - 2)
    (hwin : (B:ℚ) * W < ((B:ℚ)+1) * weight X) (hn : n ≤ B)
    {w : ℕ → ℕ} (hw : ∀ q ∈ X, (P:ℚ) * mass X q ≤ w q) {items : List (ℕ × ℕ)}
    (hcov : ∀ q ∈ X, n < q → q ≤ B → bigChild q = 0 →
      spent (X.filter (· ≤ n)) + (q+1).factorization 3 + 2 ≤ v →
      (q, (q+1).factorization 3) ∈ items)
    {M : ℕ → ℕ} (hM : ∀ q ∈ bottoms X n, bigChild q ≠ 0 → (P:ℚ) * mass X q ≤ M (bigChild q))
    (hlt : knapBest w (v - 2 - spent (X.filter (· ≤ n))) items +
      beyond P B (v - 1 - spent (X.filter (· ≤ n))) + ∑ t ∈ tops (X.filter (· ≤ n)), M t < P)
    (hK : ((B:ℚ)+1) * weight (X.filter (· ≤ n)) * P ≤ (B:ℚ) * W *
      ((P:ℚ) - ((knapBest w (v - 2 - spent (X.filter (· ≤ n))) items +
        beyond P B (v - 1 - spent (X.filter (· ≤ n))) +
        ∑ t ∈ tops (X.filter (· ≤ n)), M t : ℕ) : ℚ))) : False := by
  classical
  set K := X.filter (· ≤ n)
  set L := knapBest w (v - 2 - spent K) items + beyond P B (v - 1 - spent K)
  set A := ∑ t ∈ tops K, M t
  have hP : 0 < P := by omega
  have hP' : (0:ℚ) < P := by exact_mod_cast hP
  have hleaf := leaf_sum_le c hv hbudget hcap hn hw hcov
  have hatt := attach_sum_le c n (f := mass X) (M := fun t => (M t : ℚ) / P)
    (fun t => by positivity)
    (fun q hq h0 => by rw [le_div_iff₀ hP']; linarith [hM q hq h0])
  rw [← Finset.sum_div] at hatt
  have htot : ∑ q ∈ bottoms X n, mass X q ≤ ((L + A : ℕ) : ℚ) / P := by
    rw [← Finset.sum_filter_add_sum_filter_not (bottoms X n) (fun q => bigChild q ≠ 0)]
    have hl : ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤ (L : ℚ) / P := by
      rw [le_div_iff₀ hP']; linarith [hleaf]
    have ha : ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q ≤ (A : ℚ) / P := by
      simpa [A] using hatt
    calc _ ≤ (A : ℚ) / P + (L : ℚ) / P := add_le_add ha hl
      _ = _ := by push_cast; ring
  have hlt' : ((L + A : ℕ) : ℚ) / P < 1 := by
    rw [div_lt_one hP']; exact_mod_cast hlt
  refine refute_additive c hwin htot hlt' ?_
  have e : (B:ℚ) * W * (1 - ((L + A : ℕ) : ℚ) / P) * P = (B:ℚ) * W * ((P:ℚ) - ((L + A : ℕ) : ℚ)) := by
    field_simp
  have h := hK
  rw [← e] at h
  exact le_of_mul_le_mul_right h hP'

/-- `forces_next(n)` of `largest_ternary.py`: each attachment has mass `≤ 2/n`. -/
theorem node_refute_split (c : Support X) {v B n P : ℕ} {W : ℚ} (hv : 2 ≤ v)
    (hbudget : spent X ≤ v - 1) (hcap : spent (X.filter (· ≤ B)) ≤ v - 2)
    (hwin : (B:ℚ) * W < ((B:ℚ)+1) * weight X) (hn : n ≤ B)
    {w : ℕ → ℕ} (hw : ∀ q ∈ X, (P:ℚ) * mass X q ≤ w q) {items : List (ℕ × ℕ)}
    (hcov : ∀ q ∈ X, n < q → q ≤ B → bigChild q = 0 →
      spent (X.filter (· ≤ n)) + (q+1).factorization 3 + 2 ≤ v →
      (q, (q+1).factorization 3) ∈ items)
    (hT : 2 * (tops (X.filter (· ≤ n))).card < n)
    (hlt : knapBest w (v - 2 - spent (X.filter (· ≤ n))) items +
      beyond P B (v - 1 - spent (X.filter (· ≤ n))) < P)
    (hK : ((B:ℚ)+1) * weight (X.filter (· ≤ n)) * n * P ≤
      (B:ℚ) * W * ((n:ℚ) - 2 * (tops (X.filter (· ≤ n))).card) *
        ((P:ℚ) - ((knapBest w (v - 2 - spent (X.filter (· ≤ n))) items +
          beyond P B (v - 1 - spent (X.filter (· ≤ n))) : ℕ) : ℚ))) : False := by
  classical
  set K := X.filter (· ≤ n)
  set L := knapBest w (v - 2 - spent K) items + beyond P B (v - 1 - spent K)
  set t := (tops K).card
  have hP : 0 < P := by omega
  have hP' : (0:ℚ) < P := by exact_mod_cast hP
  have hn0 : 0 < n := by omega
  have hn' : (0:ℚ) < n := by exact_mod_cast hn0
  have hleaf := leaf_sum_le c hv hbudget hcap hn hw hcov
  have hatt := attach_sum_le c n (f := mass X) (M := fun _ => 2 / (n:ℚ)) (fun _ => by positivity)
    (fun q hq h0 => by
      obtain ⟨hqX, hnq, -⟩ := mem_bottoms hq
      have h2 := mass_le_two c q (by have := (c.prime q hqX).2; omega)
      have hq' : (n:ℚ) ≤ (q:ℚ) + 1 := by exact_mod_cast (show n ≤ q + 1 by omega)
      exact h2.trans (div_le_div_of_nonneg_left (by norm_num) hn' hq'))
  rw [Finset.sum_const, nsmul_eq_mul] at hatt
  have hl : ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤ (L : ℚ) / P := by
    rw [le_div_iff₀ hP']; linarith [hleaf]
  have hA1 : (t:ℚ) * (2 / n) < 1 := by
    rw [mul_div_assoc', div_lt_one hn']; exact_mod_cast (show t * 2 < n by omega)
  have hL1 : (L : ℚ) / P < 1 := by rw [div_lt_one hP']; exact_mod_cast hlt
  refine refute_split c hwin hatt hA1 hl hL1 ?_
  have e : (B:ℚ) * W * (1 - (t:ℚ) * (2 / n)) * (1 - (L:ℚ) / P) * (n * P) =
      (B:ℚ) * W * ((n:ℚ) - 2 * t) * ((P:ℚ) - (L:ℚ)) := by
    field_simp
  have hnP : (0:ℚ) < n * P := mul_pos hn' hP'
  have h : ((B:ℚ)+1) * weight K * (n * P) ≤
      (B:ℚ) * W * (1 - (t:ℚ) * (2 / n)) * (1 - (L:ℚ) / P) * (n * P) := by
    rw [e]
    calc ((B:ℚ)+1) * weight K * (n * P) = ((B:ℚ)+1) * weight K * n * P := by ring
      _ ≤ _ := by simpa [L] using hK
  exact le_of_mul_le_mul_right h hnP

end Support

end TernaryPaths

end

section -- AttachmentCover

/- The least-step enumerator covers the first attaching parents and the small leaves
needed by the sharp path estimate. -/

namespace BalanceProfile

open TernaryPaths
open TernarySupport (tops spent)

private theorem shift_even_cost {q : ℕ} (hq : q.Prime) (h3 : 3 < q) :
    1 ≤ (q+1).factorization 2 :=
  Nat.prime_two.factorization_pos_of_dvd (by omega)
    (even_iff_two_dvd.mp ((hq.odd_of_ne_two (by omega)).add_one))

/-- Every small first parent is enumerated, and the largest factor of its group
is the child whose attachment bound pays for it. -/
theorem attach_cover_of_spent_le {s v B D n E q sp : ℕ} {X : Finset ℕ} (c : Data s v B X)
    (hv : 2 ≤ v) (hn : n ≤ B) (hD : D ≤ n) (hE : E ≤ B)
    (hsp : sp ≤ spent (X.filter (· ≤ n)))
    {ts : List ℕ} (hnd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) (hsmall : q ≤ E) :
    ∃ g : List ℕ, (q, g, (q+1).factorization 3) ∈
      TernaryCheck.successors ts D E (v - 1 - sp) ∧
      g.max? = some (bigChild q) := by
  classical
  let support : Support X := ⟨c.prime, c.closed, c.unique⟩
  obtain ⟨qx, hnq, _⟩ := mem_bottoms hq
  obtain ⟨hb, hmax, hsub, hshift⟩ := bottom_attach support hq h0
  have cost := bottom_cost_le hv c.cap hn hq (hsmall.trans hE)
  have hpos (t : ℕ) (ht : t ∈ ts) : 1 ≤ t := by
    have h := List.mem_toFinset.mpr ht
    rw [hts] at h
    have hxp := (c.prime t (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
    omega
  have keep := TernaryCheck.keep_of_prime (c.prime q qx).1 (c.prime q qx).2 (c.excl q qx)
  obtain ⟨g, hm, hg⟩ := TernaryCheck.successors_mem hnd hpos (hts.symm ▸ hsub)
    (shift_even_cost (c.prime q qx).1 (c.prime q qx).2) hshift (hD.trans_lt hnq) hsmall
    (by omega : (q+1).factorization 3 < v - 1 - sp) keep
  refine ⟨g, hm, List.max?_eq_some_iff.mpr ⟨(hg _).mpr hb, ?_⟩⟩
  exact fun t ht => hmax t ((hg t).mp ht)

theorem attach_cover {s v B D n E q : ℕ} {X : Finset ℕ} (c : Data s v B X)
    (hv : 2 ≤ v) (hn : n ≤ B) (hD : D ≤ n) (hE : E ≤ B)
    {ts : List ℕ} (hnd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) (hsmall : q ≤ E) :
    ∃ g : List ℕ, (q, g, (q+1).factorization 3) ∈
      TernaryCheck.successors ts D E (v - 1 - spent (X.filter (· ≤ n))) ∧
      g.max? = some (bigChild q) :=
  attach_cover_of_spent_le c hv hn hD hE le_rfl hnd hts hq h0 hsmall

/-- Generate small leaves with the same enumerator, starting from no tops. -/
def leafItems (n B b : ℕ) : List (ℕ × ℕ) :=
  (TernaryCheck.successors [] n B b).map (fun cand => (cand.1, cand.2.2))

theorem leaf_cover {s v B n q : ℕ} {X : Finset ℕ} (c : Data s v B X) (hv : 2 ≤ v)
    (hn : n ≤ B) (hq : q ∈ bottoms X n) (h0 : bigChild q = 0) (hsmall : q ≤ B) :
    (q, (q+1).factorization 3) ∈ leafItems n B (v-1-spent (X.filter (· ≤ n))) := by
  let support : Support X := ⟨c.prime, c.closed, c.unique⟩
  obtain ⟨qx, hnq, _⟩ := mem_bottoms hq
  have cost := bottom_cost_le hv c.cap hn hq hsmall
  have shift := bottom_leaf support hq h0
  have hshift : q+1 = 2^(q+1).factorization 2 * 3^(q+1).factorization 3 * ∏ t ∈ (∅ : Finset ℕ), t := by
    simpa using shift
  have hk := TernaryCheck.keep_of_prime (c.prime q qx).1 (c.prime q qx).2 (c.excl q qx)
  obtain ⟨g, hm, _⟩ := TernaryCheck.successors_mem (ts := []) (by simp) (by simp) (Finset.empty_subset _)
    (shift_even_cost (c.prime q qx).1 (c.prime q qx).2) hshift hnq hsmall
    (by omega : (q+1).factorization 3 < v - 1 - spent (X.filter (· ≤ n))) hk
  exact List.mem_map.mpr ⟨_, hm, rfl⟩

/-- Bound the first parent of a particular top by scanning the precomputed candidate list. -/
def firstMax (w : ℕ → ℕ) (n t free : ℕ) : List TernaryCheck.Cand → ℕ
  | [] => free
  | (q, g, _) :: rest =>
    let later := firstMax w n t free rest
    if n < q ∧ g.max? = some t then max (w q) later else later

theorem free_le_firstMax (w : ℕ → ℕ) (n t free : ℕ) (cs : List TernaryCheck.Cand) :
    free ≤ firstMax w n t free cs := by
  induction cs with
  | nil => exact le_rfl
  | cons a cs ih =>
    rcases a with ⟨q, g, e⟩
    simp only [firstMax]
    split <;> first | exact ih.trans (le_max_right ..) | exact ih

theorem weight_le_firstMax {w : ℕ → ℕ} {n t free q e : ℕ} {g : List ℕ}
    {cs : List TernaryCheck.Cand} (hm : (q, g, e) ∈ cs) (hn : n < q) (ht : g.max? = some t) :
    w q ≤ firstMax w n t free cs := by
  induction cs with
  | nil => simp at hm
  | cons a cs ih =>
    rcases a with ⟨r, h, e'⟩
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      simp [firstMax, hn, ht]
    · simp only [firstMax]
      split <;> first | exact (ih hm).trans (le_max_right ..) | exact ih hm

theorem attachment_bound {s v B D n E P q : ℕ} {X : Finset ℕ} (c : Data s v B X)
    (hv : 2 ≤ v) (hn : n ≤ B) (hD : D ≤ n) (hE : E ≤ B)
    {ts : List ℕ} (hnd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    {w : ℕ → ℕ} (hw : ∀ r ∈ X, (P:ℚ) * mass X r ≤ w r)
    (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) :
    (P:ℚ) * mass X q ≤ firstMax w n (bigChild q) (cdiv (2*P) (E+2))
      (TernaryCheck.successors ts D E (v - 1 - spent (X.filter (· ≤ n)))) := by
  by_cases hsmall : q ≤ E
  · obtain ⟨g, hm, hg⟩ := attach_cover c hv hn hD hE hnd hts hq h0 hsmall
    exact (hw q (mem_bottoms hq).1).trans (by exact_mod_cast weight_le_firstMax hm (mem_bottoms hq).2.1 hg)
  · let support : Support X := ⟨c.prime, c.closed, c.unique⟩
    exact (mass_le_free (P := P) support (mem_bottoms hq).1 (by omega : E < q)).trans
      (by exact_mod_cast free_le_firstMax ..)

theorem leaf_item_of_mem {s v B n q : ℕ} {X : Finset ℕ} (c : Data s v B X) (hv : 2 ≤ v)
    (hn : n ≤ B) (hx : q ∈ X) (hnq : n < q) (hq : q ≤ B) (h0 : bigChild q = 0) :
    (q, (q+1).factorization 3) ∈ leafItems n B (v-1-spent (X.filter (· ≤ n))) := by
  apply leaf_cover c hv hn _ h0 hq
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx, hnq⟩, by simp [h0, above]⟩

end BalanceProfile

end

section -- SharpCheck

/-
# Kernel-evaluable sharp least-unseen search (`largest_ternary.py`), generic in `(s, v, bits)`

The balance is `(2^p+1) ∏_T (r+1) = 2^(p-s) 3^v ∏_T r` with `p > 2^bits`. H1 of #45425 uses
`(s, v) = (3k, 2k)`. The seven-threes H2 uses `(11, 7)`. Core Lean only.

A node `(num, den, tops, H, sp)` stands for the exact prefix `K = X ∩ [1, H]`, as in
`TernaryCheck`. Masses are integers at scale `P = 2^(bits+40)`. Two scalar bounds are
parameters of `Cfg`, so explicit witness tables can replace the recursions:

* `pm r ≥ P · mass X r`, the sharp chain mass of `r` (`pathMass P 4 keep 3` reproduces
  `path_mass` of `largest_ternary.py`);
* `leaf sp n ≥ P · ∑ mass` over the leaf bottoms above `n`, when the prefix has spent at least
  `sp` (`leafAt (leafTables …)` reproduces its `suffix` table).

At a node, with `D = start` and `E = end`:

* `forcesNext n` (`forces_next`): `w · n/(n - 2|tops|) · P/(P - leaf) < lower`;
* `attachCut n` (`attachment_bound`): `w · P/(P - leaf - ∑_tops best_t) < lower`, where `best_t`
  bounds the first attaching parent whose largest open child is `t`. Candidates come from the
  successors up to `PE = min(2^bits - 1, 8E)`; the scan stops at the first Graham bound
  `⌈2P/(r+1)⌉ ≤ best`, and parents above `PE` count `⌈2P/(PE+2)⌉`;
* the candidates in `(D, PE]` are sorted by prime. The loop stops at the first candidate above
  `E` or with `attachCut (p-1) || forcesNext (p-1)` (the solver's `break`) and recurses on the
  others.

`run` returns the number of nodes of a closed subtree and `0` on failure (window reached,
horizon reached, out of fuel). `closed := 0 < run`.
-/

namespace SharpCheck

open TernaryCheck (Cand keep successors update)

/-- Ceiling division. -/
def cdiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Parent scan of `path_mass` (same text as `TernaryPaths.scan`). -/
def scan (P L r : Nat) (keep : Nat → Bool) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => max acc (cdiv P ((L+1)*r))
  | n+1, acc =>
    if cdiv P (r*(L-n)) ≤ acc then acc
    else scan P L r keep f n (if keep (2*r*(L-n)-1) then max acc (f (2*r*(L-n)-1)) else acc)

/-- `path_mass` of `largest_ternary.py` (same text as `TernaryPaths.pathMass`). -/
def pathMass (P L : Nat) (keep : Nat → Bool) : Nat → Nat → Nat
  | 0, r => cdiv (2*P) (r+1)
  | d+1, r => cdiv (P + r * scan P L r keep (pathMass P L keep d) L 0) (r+1)

/-- The fixed data of one search. -/
structure Cfg where
  s : Nat
  v : Nat
  bits : Nat
  /-- mass scale -/
  P : Nat
  /-- chain-mass oracle -/
  pm : Nat → Nat
  /-- leaf-mass oracle `(sp, n)` -/
  leaf : Nat → Nat → Nat

namespace Cfg
variable (C : Cfg)
def B : Nat := 2 ^ C.bits
def tnum : Nat := 3 ^ C.v
def tden : Nat := 2 ^ C.s
/-- The floor `3^v·B / (2^s·(B+1))`. -/
def lnum : Nat := 3 ^ C.v * 2 ^ C.bits
def lden : Nat := 2 ^ C.s * (2 ^ C.bits + 1)
end Cfg

/- ## Leaf tables (the `suffix` lists of `largest_ternary.py`) -/

/-- `bisect_right`: the entry of the first leaf above `n`, else `last`. Entries ascend. -/
def leafAt : List (Nat × Nat) → Nat → Nat → Nat
  | [], last, _ => last
  | (r, m) :: rest, last, n => cond (Nat.ble r n) (leafAt rest last n) m

/-- Leaves `w - 1`, `w = 2^i·w0 ≤ B + 1`, kept by `keep`, with exponent `j`, ascending. -/
def leavesW (B j : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | f+1, w => cond (Nat.blt (B + 1) w) [] <|
      cond (keep (w - 1)) ((w - 1, j) :: leavesW B j f (2 * w)) (leavesW B j f (2 * w))

/-- Insert by first component (ascending). -/
def insFst : Nat × Nat → List (Nat × Nat) → List (Nat × Nat)
  | x, [] => [x]
  | x, y :: ys => cond (Nat.ble x.1 y.1) (x :: y :: ys) (y :: insFst x ys)

/-- All leaves `2·3^j·2^i - 1 ≤ B` with `j < f`, ascending. -/
def leaves (B f : Nat) : List (Nat × Nat) :=
  ((List.range f).map (fun j => leavesW B j (B + 2) (2 * 3 ^ j))).flatten.foldr insFst []

/-- `TernaryPaths.knapTable` (same text): `[best 0, …, best b]`, items processed from the last. -/
def knapTable (w : Nat → Nat) (b : Nat) : List (Nat × Nat) → List Nat
  | [] => List.replicate (b+1) 0
  | (r, j) :: rest =>
    let t := knapTable w b rest
    (List.range (b+1)).map (fun i =>
      if j ≤ i then max (t.getD i 0) (t.getD (i-j) 0 + w r) else t.getD i 0)

/-- `TernaryPaths.knapBest`. -/
def knapBest (w : Nat → Nat) (b : Nat) (items : List (Nat × Nat)) : Nat := (knapTable w b items).getD b 0

/-- One pass from the largest leaf: the entries `(r_i, beyond + knapBest w b (ℓ.drop i))` and
`knapTable w b ℓ`. This is the `suffix` list of `largest_ternary.py`. -/
def suffixTab (w : Nat → Nat) (b beyond : Nat) : List (Nat × Nat) → List (Nat × Nat) × List Nat
  | [] => ([], List.replicate (b+1) 0)
  | (r, j) :: rest =>
    match suffixTab w b beyond rest with
    | (es, t) =>
      let t' := (List.range (b+1)).map (fun i =>
        if j ≤ i then max (t.getD i 0) (t.getD (i-j) 0 + w r) else t.getD i 0)
      ((r, beyond + t'.getD b 0) :: es, t')

/-- The table for `sp` spent units: `(entries, beyond)`, budget `v - 2 - sp` below `2^bits`,
`⌈4P(v-sp)/(2^bits+2)⌉` above. -/
def leafTable (v bits P : Nat) (pm : Nat → Nat) (sp : Nat) : List (Nat × Nat) × Nat :=
  let beyond := cdiv (4 * P * (v - 1 - sp + 1)) (2 ^ bits + 2)
  ((suffixTab pm (v - 2 - sp) beyond (leaves (2 ^ bits) (v - 1 - sp))).1, beyond)

/-- Tables for `sp = 0, …, v - 2`. -/
def leafTables (v bits P : Nat) (pm : Nat → Nat) : List (List (Nat × Nat) × Nat) :=
  (List.range (v - 1)).map (leafTable v bits P pm)

/-- The leaf oracle of a table list. -/
def leafOf (tabs : List (List (Nat × Nat) × Nat)) (sp n : Nat) : Nat :=
  let t := tabs.getD sp ([], 0)
  leafAt t.1 t.2 n

/-- The path-mass oracle of `largest_ternary.py`. -/
def pmOf (bits : Nat) : Nat → Nat := pathMass (2 ^ (bits + 40)) 4 keep 3

/-- The leaf tables of `largest_ternary.py s v bits`. -/
def tablesOf (v bits : Nat) : List (List (Nat × Nat) × Nat) :=
  leafTables v bits (2 ^ (bits + 40)) (pmOf bits)

/-- The configuration of `largest_ternary.py s v bits`, from given tables. -/
def cfgOf (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) : Cfg :=
  { s, v, bits, P := 2 ^ (bits + 40), pm := pmOf bits, leaf := leafOf tabs }

/- ## The two cuts -/

/-- `(1+2/n)^t ≤ n/(n-2t)` for the tops, the leaf table for leaves. -/
def forcesNext (C : Cfg) (num den t sp n : Nat) : Bool :=
  Nat.blt (2 * t) n && Nat.blt (C.leaf sp n) C.P &&
    Nat.blt (num * n * C.P * C.lden) (den * C.lnum * (n - 2 * t) * (C.P - C.leaf sp n))

/-- Candidate parents whose largest open child is `t` (`g.max? = some t`), in list order. -/
def parentsOf (t : Nat) (cs : List Cand) : List Nat :=
  cs.filterMap (fun c => cond (c.2.1.max? == some t) (some c.1) none)

/-- Running maximum of `pm` over the candidates above `n`, stopped by the Graham bound. -/
def bestAt (P : Nat) (pm : Nat → Nat) (n : Nat) : List Nat → Nat → Nat
  | [], best => best
  | r :: rs, best =>
    cond (Nat.ble r n) (bestAt P pm n rs best) <|
      cond (Nat.ble (cdiv (2 * P) (r + 1)) best) best (bestAt P pm n rs (max best (pm r)))

/-- `∑_tops best_t`, each starting at the Graham bound of a parent above `PE`. -/
def attachSum (P : Nat) (pm : Nat → Nat) (PE n : Nat) : List (List Nat) → Nat
  | [] => 0
  | ps :: rest => bestAt P pm n ps (cdiv (2 * P) (PE + 2)) + attachSum P pm PE n rest

/-- `w · P/(P - m) < lower`. -/
def massCut (C : Cfg) (num den m : Nat) : Bool :=
  Nat.blt m C.P && Nat.blt (num * C.P * C.lden) (den * C.lnum * (C.P - m))

def attachCut (C : Cfg) (num den sp : Nat) (pars : List (List Nat)) (PE n : Nat) : Bool :=
  massCut C num den (C.leaf sp n + attachSum C.P C.pm PE n pars)

/- ## The search -/

/-- `end`: the first doubling `E ≥ E0` with `forcesNext E`, provided `E < 2^bits`. -/
def findEnd (C : Cfg) (num den t sp : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | k+1, E => cond (Nat.ble C.B E) none <|
      cond (forcesNext C num den t sp E) (some E) (findEnd C num den t sp k (2 * E))

/-- Insertion by prime (candidate primes are distinct). -/
def insCand : Cand → List Cand → List Cand
  | x, [] => [x]
  | x, y :: ys => cond (Nat.ble x.1 y.1) (x :: y :: ys) (y :: insCand x ys)

def sortCands (cs : List Cand) : List Cand := cs.foldr insCand []

/-- Continue with `k c` unless the child count `c` is `0` (failure). -/
def bind0 (c : Nat) (k : Nat → Nat) : Nat :=
  match c with
  | 0 => 0
  | c+1 => k (c+1)

/-- The candidate loop: stop at the first prime above `E` or cut at `p - 1`; otherwise recurse
and add the child count. -/
def loop (E : Nat) (cut : Nat → Bool) (rec : Nat → Nat → List Nat → Nat → Nat → Nat)
    (num den sp : Nat) (tops : List Nat) : List Cand → Nat → Nat
  | [], acc => acc
  | (p, g, e) :: rest, acc =>
    cond (Nat.blt E p || cut (p - 1)) acc <|
      bind0 (rec (num * (p + 1)) (den * p) (update tops g p) p (sp + e))
        (fun c => loop E cut rec num den sp tops rest (acc + c))

/-- A node `(num, den, tops, H, sp)`: start, end and parent cutoff, sorted candidates and the
parent lists of the tops, then the loop. Split out so that the computed values are arguments. -/
def body (C : Cfg) (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den sp : Nat)
    (tops : List Nat) (E : Nat) (cs : List Cand) : Nat :=
  loop E (fun n => attachCut C num den sp (tops.map (fun t => parentsOf t cs)) (Nat.min (C.B - 1) (8 * E)) n ||
      forcesNext C num den tops.length sp n) rec num den sp tops cs 1

/-- States refuted separately (each by its own check). -/
abbrev Frontier := List TernaryCheck.State

def run (C : Cfg) (fr : Frontier) : Nat → Nat → Nat → List Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _ => 0
  | f+1, num, den, tops, H, sp =>
    cond (fr.contains (num, den, tops, H, sp)) 1 <|
    cond (Nat.ble (C.tnum * den) (num * C.tden)) 1 <|
    cond (Nat.ble (C.lnum * den) (num * C.lden)) 0 <|
    let D := Nat.max H (num * C.tden / (C.tnum * den - num * C.tden))
    match findEnd C num den tops.length sp 128 (Nat.max D (2 * tops.length + 1)) with
    | none => 0
    | some E =>
      body C (run C fr f) num den sp tops E
        (sortCands (successors tops D (Nat.min (C.B - 1) (8 * E)) (C.v - 1 - sp)))

def closed (C : Cfg) (fr : Frontier) (f num den : Nat) (tops : List Nat) (H sp : Nat) : Bool :=
  Nat.blt 0 (run C fr f num den tops H sp)

/-- The root: `K = ∅`, weight 1, no tops, nothing spent; fuel 96. -/
def rootCount (C : Cfg) (fr : Frontier) : Nat := run C fr 96 1 1 [] 3 0

def root (C : Cfg) (fr : Frontier) : Bool := closed C fr 96 1 1 [] 3 0

end SharpCheck

end

section -- SharpLemmas

/-
# Pure lemmas about the sharp checker

* `pathMass_eq`: the core copy equals `TernaryPaths.pathMass`, so `pm_le` bounds every chain mass.
* `mem_sortCands`, `sorted_sortCands`; `loop_spec` (the `break` of the solver); `findEnd_spec`;
  `successors_gt` (every candidate exceeds `D`).
-/

namespace SharpCheck

open TernaryCheck (Cand keep successors emitW emitV subsets jump)

/- ## Copies of the `TernaryPaths` recursions -/

theorem cdiv_eq (a b : ℕ) : cdiv a b = TernaryPaths.cdiv a b := rfl

theorem scan_eq (P L r : ℕ) (kp : ℕ → Bool) (f : ℕ → ℕ) :
    ∀ n acc, scan P L r kp f n acc = TernaryPaths.scan P L r kp f n acc := by
  intro n
  induction n with
  | zero => intro acc; rfl
  | succ n ih =>
    intro acc
    rw [scan, TernaryPaths.scan, ← cdiv_eq]
    split <;> simp only [ih]

theorem pathMass_eq (P L : ℕ) (kp : ℕ → Bool) :
    ∀ d r, pathMass P L kp d r = TernaryPaths.pathMass P L kp d r := by
  intro d
  induction d with
  | zero => intro r; rfl
  | succ d ih =>
    intro r
    have hf : pathMass P L kp d = TernaryPaths.pathMass P L kp d := funext ih
    rw [pathMass, TernaryPaths.pathMass, scan_eq, hf, cdiv_eq]

/-- The path-mass oracle of `largest_ternary.py` bounds every chain mass of a support whose
primes all pass `keep`. -/
theorem pm_le {X : Finset ℕ} (c : TernaryPaths.Support X) (hkeep : ∀ y ∈ X, keep y = true)
    (bits : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ((2 ^ (bits + 40) : ℕ) : ℚ) * TernaryPaths.mass X q ≤ pmOf bits q := by
  rw [pmOf, pathMass_eq]
  exact TernaryPaths.mass_le_pathMass c hkeep 3 q hq

/- ## Sorting, the loop, the end search -/

theorem mem_insCand {x y : Cand} : ∀ {l : List Cand}, y ∈ insCand x l ↔ y = x ∨ y ∈ l := by
  intro l
  induction l with
  | nil => simp [insCand]
  | cons z zs ih =>
    unfold insCand
    cases Nat.ble x.1 z.1 <;> simp [ih] <;> tauto

theorem mem_sortCands {y : Cand} : ∀ {l : List Cand}, y ∈ sortCands l ↔ y ∈ l := by
  intro l
  induction l with
  | nil => simp [sortCands]
  | cons z zs ih =>
    simp only [sortCands, List.foldr_cons] at ih ⊢
    rw [mem_insCand, ih, List.mem_cons]

theorem insCand_sorted (x : Cand) :
    ∀ {l : List Cand}, l.Pairwise (fun a b => a.1 ≤ b.1) →
      (insCand x l).Pairwise (fun a b => a.1 ≤ b.1) := by
  intro l
  induction l with
  | nil => intro _; simp [insCand]
  | cons y ys ih =>
    intro h
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
    unfold insCand
    by_cases hxy : x.1 ≤ y.1
    · rw [TernaryCheck.ble_iff.mpr hxy, cond_true]
      refine List.Pairwise.cons ?_ h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact hxy.trans (hy z hz)
    · rw [TernaryCheck.ble_false hxy, cond_false]
      refine List.Pairwise.cons ?_ (ih hys)
      intro z hz
      rcases mem_insCand.mp hz with rfl | hz
      · omega
      · exact hy z hz

theorem sorted_sortCands : ∀ l : List Cand, (sortCands l).Pairwise (fun a b => a.1 ≤ b.1) := by
  intro l
  induction l with
  | nil => simp [sortCands]
  | cons z zs ih =>
    simp only [sortCands, List.foldr_cons] at ih ⊢
    exact insCand_sorted z ih

theorem bind0_ne {c : ℕ} {k : ℕ → ℕ} (h : bind0 c k ≠ 0) : c ≠ 0 ∧ k c ≠ 0 := by
  cases c with
  | zero => exact absurd rfl h
  | succ c => exact ⟨by omega, h⟩

/-- The candidate loop: every candidate is either preceded (or met) by a candidate above `E` or
cut at its predecessor, or its child closes. -/
theorem loop_spec {E : ℕ} {cut : ℕ → Bool} {rec : ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ}
    {num den sp : ℕ} {ts : List ℕ} :
    ∀ (cs : List Cand) (acc : ℕ), cs.Pairwise (fun a b => a.1 ≤ b.1) →
      loop E cut rec num den sp ts cs acc ≠ 0 → ∀ x ∈ cs,
        (∃ y ∈ cs, y.1 ≤ x.1 ∧ (E < y.1 ∨ cut (y.1 - 1) = true)) ∨
          rec (num * (x.1 + 1)) (den * x.1) (TernaryCheck.update ts x.2.1 x.1) x.1 (sp + x.2.2) ≠ 0 := by
  intro cs
  induction cs with
  | nil => intro _ _ _ x hx; simp at hx
  | cons y rest ih =>
    intro acc hs h x hx
    obtain ⟨p, g, e⟩ := y
    obtain ⟨hy, hrest⟩ := List.pairwise_cons.mp hs
    rw [loop] at h
    by_cases hc : (Nat.blt E p || cut (p - 1)) = true
    · left
      refine ⟨(p, g, e), List.mem_cons_self, ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact hy x hx
      · rcases Bool.or_eq_true_iff.mp hc with h1 | h1
        · exact Or.inl (TernaryCheck.blt_iff.mp h1)
        · exact Or.inr h1
    · rw [Bool.not_eq_true] at hc
      rw [hc, cond_false] at h
      obtain ⟨h1, h2⟩ := bind0_ne h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr h1
      · rcases ih _ hrest h2 x hx with ⟨z, hz, hzx, hz'⟩ | h
        · exact Or.inl ⟨z, List.mem_cons_of_mem _ hz, hzx, hz'⟩
        · exact Or.inr h

theorem findEnd_spec {C : Cfg} {num den t sp : ℕ} :
    ∀ k E0 E, findEnd C num den t sp k E0 = some E →
      forcesNext C num den t sp E = true ∧ E < C.B ∧ E0 ≤ E := by
  intro k
  induction k with
  | zero => intro E0 E h; simp [findEnd] at h
  | succ k ih =>
    intro E0 E h
    rw [findEnd] at h
    by_cases hb : C.B ≤ E0
    · rw [TernaryCheck.ble_iff.mpr hb, cond_true] at h; simp at h
    rw [TernaryCheck.ble_false hb, cond_false] at h
    cases hf : forcesNext C num den t sp E0 <;> rw [hf] at h <;>
      simp only [cond_true, cond_false] at h
    · obtain ⟨a, b, c⟩ := ih _ _ h; exact ⟨a, b, by omega⟩
    · cases h; exact ⟨hf, by omega, le_rfl⟩

/- ## Every candidate lies above `D` -/

theorem emitW_gt {D N : ℕ} {g : List ℕ} {e : ℕ} :
    ∀ f w (acc : List Cand), (∀ x ∈ acc, D < x.1) → ∀ x ∈ emitW D N g e f w acc, D < x.1 := by
  intro f
  induction f with
  | zero => intro w acc h x hx; exact h x hx
  | succ f ih =>
    intro w acc h x hx
    rw [emitW] at hx
    by_cases h1 : N + 1 < w
    · rw [TernaryCheck.blt_iff.mpr h1, cond_true] at hx; exact h x hx
    rw [TernaryCheck.blt_false h1, cond_false] at hx
    by_cases h2 : w ≤ D + 1
    · rw [TernaryCheck.ble_iff.mpr h2, cond_true] at hx; exact ih _ _ h x hx
    rw [TernaryCheck.ble_false h2, cond_false] at hx
    refine ih _ _ ?_ x hx
    intro y hy
    cases hk : keep (w - 1) <;> rw [hk] at hy <;> simp only [cond_true, cond_false] at hy
    · exact h y hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · show D < w - 1; omega
      · exact h y hy

theorem emitV_gt {D N : ℕ} {g : List ℕ} :
    ∀ f e m (acc : List Cand), (∀ x ∈ acc, D < x.1) → ∀ x ∈ emitV D N g f e m acc, D < x.1 := by
  intro f
  induction f with
  | zero => intro e m acc h x hx; exact h x hx
  | succ f ih =>
    intro e m acc h x hx
    rw [emitV] at hx
    by_cases h1 : N + 1 < 2 * m
    · rw [TernaryCheck.blt_iff.mpr h1, cond_true] at hx; exact h x hx
    rw [TernaryCheck.blt_false h1, cond_false] at hx
    exact ih _ _ _ (emitW_gt _ _ _ h) x hx

theorem subsets_gt {D N b : ℕ} :
    ∀ (ts : List ℕ) m (g : List ℕ) (acc : List Cand), (∀ x ∈ acc, D < x.1) →
      ∀ x ∈ subsets D N b ts m g acc, D < x.1 := by
  intro ts
  induction ts with
  | nil => intro m g acc h x hx; exact h x hx
  | cons t rest ih =>
    intro m g acc h x hx
    rw [subsets] at hx
    refine ih _ _ _ ?_ x hx
    by_cases h1 : N + 1 < 2 * (m * t)
    · rw [TernaryCheck.blt_iff.mpr h1, cond_true]; exact h
    rw [TernaryCheck.blt_false h1, cond_false]
    exact ih _ _ _ (emitV_gt _ _ _ _ h)

theorem successors_gt {ts : List ℕ} {D N b : ℕ} {x : Cand} (hx : x ∈ successors ts D N b) :
    D < x.1 :=
  subsets_gt ts 1 [] _ (emitV_gt b 0 1 [] (by simp)) x hx

end SharpCheck

end

section -- SharpAttachments

/- Soundness of the sorted, early-terminating attachment scan. -/

namespace BalanceProfile

open TernaryPaths
open TernarySupport (tops spent)
open SharpCheck (parentsOf bestAt sortCands attachSum)
open TernaryCheck (Cand)

private theorem ble_decide (x y : ℕ) : Nat.ble x y = decide (x ≤ y) := by
  by_cases h : x ≤ y
  · simp [h, Nat.ble_eq_true_of_le h]
  · simpa [h] using TernaryCheck.ble_false h

theorem mem_parentsOf {q t j : ℕ} {g : List ℕ} {cs : List Cand}
    (hm : (q,g,j) ∈ cs) (ht : g.max? = some t) : q ∈ parentsOf t cs := by
  exact List.mem_filterMap.mpr ⟨(q,g,j), hm, by simp [ht]⟩

theorem pairwise_parentsOf (t : ℕ) {cs : List Cand}
    (hs : cs.Pairwise (fun a b => a.1 ≤ b.1)) : (parentsOf t cs).Pairwise (· ≤ ·) := by
  induction cs with
  | nil => simp [parentsOf]
  | cons a cs ih =>
    obtain ⟨ha, hcs⟩ := List.pairwise_cons.mp hs
    by_cases h : (a.2.1.max? == some t) = true
    · simp only [parentsOf, List.filterMap_cons, h, cond_true, List.pairwise_cons]
      refine ⟨?_, ih hcs⟩
      intro z hz
      obtain ⟨b, hb, hval⟩ := List.mem_filterMap.mp hz
      cases hbval : (b.2.1.max? == some t) <;>
        simp only [hbval, cond_true, cond_false, reduceCtorEq, Option.some.injEq] at hval
      exact hval ▸ ha b hb
    · simpa [parentsOf, h] using ih hcs

theorem bestAt_ge_start (P : ℕ) (pm : ℕ → ℕ) (n : ℕ) (rs : List ℕ) (b : ℕ) :
    b ≤ bestAt P pm n rs b := by
  induction rs generalizing b with
  | nil => exact le_rfl
  | cons x xs ih =>
    by_cases h : x ≤ n
    · simpa [bestAt,ble_decide,h] using ih b
    · by_cases hc : SharpCheck.cdiv (2*P) (x+1) ≤ b
      · simp [bestAt,ble_decide,h,hc]
      · simpa [bestAt,ble_decide,h,hc] using (le_max_left b (pm x)).trans (ih _)

/-- The early exit accounts for every later parent using the monotone Graham bound. -/
theorem bestAt_covers {X : Finset ℕ} (c : Support X) {P n q : ℕ} {pm : ℕ → ℕ}
    (hq : q ∈ X) (hn : n < q) (hw : (P:ℚ) * mass X q ≤ pm q) (rs : List ℕ)
    (hs : rs.Pairwise (· ≤ ·)) (hm : q ∈ rs) (b : ℕ) :
    (P:ℚ) * mass X q ≤ bestAt P pm n rs b := by
  induction rs generalizing b with
  | nil => simp at hm
  | cons r rs ih =>
    obtain ⟨hr, hsorted⟩ := List.pairwise_cons.mp hs
    by_cases h : r ≤ n
    · have htail : q ∈ rs := (List.mem_cons.mp hm).resolve_left (by omega)
      simpa [bestAt,ble_decide,h] using ih hsorted htail b
    · by_cases hc : SharpCheck.cdiv (2*P) (r+1) ≤ b
      · have hrq : r ≤ q := by
          rcases List.mem_cons.mp hm with rfl | hmem
          · rfl
          · exact hr _ hmem
        have he : r-1 < q := by omega
        have hb := mass_le_free (P := P) c hq he
        have hden : r-1+2 = r+1 := by omega
        rw [hden] at hb
        simpa [bestAt,ble_decide,h,hc] using hb.trans (by exact_mod_cast hc : (TernaryPaths.cdiv (2*P) (r+1) : ℚ) ≤ b)
      · simp only [bestAt, ble_decide, h, hc, decide_false, cond_false]
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hw.trans (by exact_mod_cast (le_max_right b (pm q)).trans (bestAt_ge_start ..))
        · exact ih hsorted hm _

/-- The list sum in the executable equals the sum over distinct tops. -/
theorem attachSum_eq (P : ℕ) (pm : ℕ → ℕ) (E n : ℕ) (cs : List Cand) {ts : List ℕ}
    (hd : ts.Nodup) :
    attachSum P pm E n (ts.map (fun t => parentsOf t cs)) =
    ∑ t ∈ ts.toFinset, bestAt P pm n (parentsOf t cs) (SharpCheck.cdiv (2*P) (E+2)) := by
  induction ts with
  | nil => simp [attachSum]
  | cons t ts ih =>
    obtain ⟨ht, hts⟩ := List.nodup_cons.mp hd
    simpa [attachSum, ht] using congrArg
      (fun a => bestAt P pm n (parentsOf t cs) (SharpCheck.cdiv (2*P) (E+2)) + a) (ih hts)

/-- The actual attachment sum of the executable bounds all attaching bottoms at the prefix. -/
theorem sharp_attach_sum {s v B D n E P sp : ℕ} {X : Finset ℕ} (c : Data s v B X)
    (hv : 2 ≤ v) (hn : n ≤ B) (hD : D ≤ n) (hE : E ≤ B)
    (hsp : sp ≤ spent (X.filter (· ≤ n)))
    {ts : List ℕ} (hd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    {pm : ℕ → ℕ} (hw : ∀ q ∈ X, (P:ℚ) * mass X q ≤ pm q) :
    (P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q ≤
      attachSum P pm E n (ts.map (fun t => parentsOf t
        (sortCands (TernaryCheck.successors ts D E (v - 1 - sp))))) := by
  classical
  let cands := TernaryCheck.successors ts D E (v - 1 - sp)
  let M (t : ℕ) := bestAt P pm n (parentsOf t (sortCands cands)) (SharpCheck.cdiv (2*P) (E+2))
  let support : Support X := ⟨c.prime, c.closed, c.unique⟩
  have hbound (q : ℕ) (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) :
      (P:ℚ) * mass X q ≤ M (bigChild q) := by
    have qx := (mem_bottoms hq).1
    by_cases hsmall : q ≤ E
    · obtain ⟨g, hm, hmax⟩ := attach_cover_of_spent_le c hv hn hD hE hsp hd hts hq h0 hsmall
      apply bestAt_covers support qx (mem_bottoms hq).2.1 (hw q qx) _
        (pairwise_parentsOf _ (SharpCheck.sorted_sortCands cands))
      exact mem_parentsOf (SharpCheck.mem_sortCands.mpr hm) hmax
    · exact (mass_le_free support qx (by omega : E < q)).trans (by
        exact_mod_cast bestAt_ge_start P pm n (parentsOf (bigChild q) (sortCands cands))
          (SharpCheck.cdiv (2*P) (E+2)))
  rw [Finset.mul_sum, attachSum_eq _ _ _ _ _ hd, hts, Nat.cast_sum]
  exact attach_sum_le support n (f := fun q => (P:ℚ) * mass X q) (M := fun t => (M t : ℚ))
    (fun _ => by positivity) hbound

end BalanceProfile

end

section -- SharpCuts

/- The executable's integer cut tests contradict the strict lower weight bound. -/

namespace BalanceProfile

open TernarySupport (weight tops)
open TernaryPaths
open SharpCheck (Cfg)

theorem refute_massCut {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X)
    {num den n m : ℕ} (hd : 0 < den) (hw : (num:ℚ)/den = weight (X.filter (· ≤ n)))
    (hm : (C.P:ℚ) * ∑ q ∈ bottoms X n, mass X q ≤ m)
    (hcut : SharpCheck.massCut C num den m = true) : False := by
  simp only [SharpCheck.massCut, Bool.and_eq_true, Nat.blt_eq] at hcut
  obtain ⟨hmP, hi⟩ := hcut
  have hP : (0:ℚ) < C.P := by exact_mod_cast (show 0 < C.P by omega)
  have hden : (0:ℚ) < den := by exact_mod_cast hd
  have hmlt : (m:ℚ) / C.P < 1 := (div_lt_one hP).mpr (by exact_mod_cast hmP)
  apply refute_additive (n := n) ⟨c.prime,c.closed,c.unique⟩ c.window.1
    ((le_div_iff₀ hP).mpr (by linarith only [hm])) hmlt
  have hiq : (num:ℚ) * C.P * ((2:ℚ)^C.s * ((2:ℚ)^C.bits+1)) <
      (den:ℚ) * ((3:ℚ)^C.v * (2:ℚ)^C.bits) * ((C.P:ℚ)-m) := by
    unfold Cfg.lden Cfg.lnum at hi
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub hmP.le] using
      (Nat.cast_lt (α := ℚ)).mpr hi
  rw [← hw]
  unfold target Cfg.B
  push_cast
  field_simp
  nlinarith only [hiq]

theorem refute_forcesNext {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X)
    {num den n t sp : ℕ} (hd : 0 < den) (hw : (num:ℚ)/den = weight (X.filter (· ≤ n)))
    (ht : t = (tops (X.filter (· ≤ n))).card)
    (hleaf : (C.P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      C.leaf sp n) (hcut : SharpCheck.forcesNext C num den t sp n = true) : False := by
  simp only [SharpCheck.forcesNext, Bool.and_eq_true, Nat.blt_eq] at hcut
  obtain ⟨⟨htn, hlP⟩, hi⟩ := hcut
  have hP : (0:ℚ) < C.P := by exact_mod_cast (show 0 < C.P by omega)
  have hn : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hden : (0:ℚ) < den := by exact_mod_cast hd
  let support : Support X := ⟨c.prime,c.closed,c.unique⟩
  have hatt := attach_sum_le support n (f := mass X) (M := fun _ => 2 / (n:ℚ))
    (fun _ => by positivity) (fun q hq _ => by
      obtain ⟨hqx, hnq, _⟩ := mem_bottoms hq
      apply (mass_le_two support q (by omega)).trans
      apply div_le_div_of_nonneg_left (by norm_num) hn
      exact_mod_cast (show n ≤ q+1 by omega))
  simp only [Finset.sum_const, nsmul_eq_mul, ← ht] at hatt
  have hA : (t:ℚ) * (2/n) < 1 := by
    rw [mul_div_assoc', div_lt_one hn]
    exact_mod_cast (show t * 2 < n by omega)
  have hL : (C.leaf sp n:ℚ) / C.P < 1 := (div_lt_one hP).mpr (by exact_mod_cast hlP)
  apply refute_split support c.window.1 hatt hA
    ((le_div_iff₀ hP).mpr (by linarith only [hleaf])) hL
  unfold Cfg.lden Cfg.lnum at hi
  have hiq := (Nat.cast_lt (α := ℚ)).mpr hi
  push_cast [Nat.cast_sub htn.le, Nat.cast_sub hlP.le] at hiq
  rw [← hw]
  unfold target Cfg.B
  push_cast
  field_simp
  nlinarith only [hiq]

/-- The sorted successors and the leaf bound together discharge the executable attachment cut. -/
theorem refute_attachCut {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X)
    {num den D n E sp : ℕ} (hd : 0 < den) (hw : (num:ℚ)/den = weight (X.filter (· ≤ n)))
    (hv : 2 ≤ C.v) (hn : n ≤ C.B) (hD : D ≤ n) (hE : E ≤ C.B)
    (hsp : sp ≤ TernarySupport.spent (X.filter (· ≤ n)))
    {ts : List ℕ} (hnd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    (hpm : ∀ q ∈ X, (C.P:ℚ) * mass X q ≤ C.pm q)
    (hleaf : (C.P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      C.leaf sp n)
    (hcut : SharpCheck.attachCut C num den sp
      (ts.map (fun t => SharpCheck.parentsOf t (SharpCheck.sortCands
        (TernaryCheck.successors ts D E (C.v - 1 - sp)))))
      E n = true) : False := by
  apply refute_massCut c hd hw _ hcut
  have ha := sharp_attach_sum c hv hn hD hE hsp hnd hts hpm
  rw [← Finset.sum_filter_add_sum_filter_not (bottoms X n) (fun q => bigChild q ≠ 0), mul_add]
  push_cast
  linarith only [ha, hleaf]

end BalanceProfile

end

section -- SearchBridge

/- The structural balance data imply the finite checker’s least-step and gap hypotheses. -/

namespace BalanceProfile

open TernarySupport (weight spent tops)

theorem steps {s v bits : ℕ} (hv : 2 ≤ v) {X : Finset ℕ} (c : Data s v (2^bits) X) :
    TernaryData.Steps s v bits X := by
  classical
  refine ⟨fun p hp => ⟨(c.prime p hp).1, (c.prime p hp).2, c.excl p hp⟩, ?_, ?_⟩
  · change (2:ℚ)^s * weight X < 3^v
    have hu : weight X < (3:ℚ)^v / 2^s := c.window.2
    simpa [mul_comm] using (lt_div_iff₀ (by positivity)).mp hu
  · intro K hK p hp hlt hmin hbits
    obtain ⟨j, hj, U, hU, he⟩ := c.least_shift hK hp hmin
    refine ⟨j, (p+1).factorization 3, hj, ?_, U, hU, he⟩
    have hsub : insert p K ⊆ X.filter (· ≤ 2^bits) := by
      refine Finset.insert_subset (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hbits.le⟩) ?_
      exact fun t ht => Finset.mem_filter.mpr ⟨hK ht, ((hlt t ht).trans hbits).le⟩
    have hsum : spent (insert p K) ≤ v-2 := (Finset.sum_le_sum_of_subset hsub).trans c.cap
    unfold TernarySupport.spent at hsum
    rw [Finset.sum_insert (Finset.mem_sdiff.mp hp).2] at hsum
    change spent K + (p+1).factorization 3 + 2 ≤ v
    unfold TernarySupport.spent
    omega

theorem search_gap {s v bits : ℕ} {X : Finset ℕ} (c : Data s v (2^bits) X) (g : Gap v X) :
    TernaryData.Gap s v bits X := by
  intro K hK N hN _ hmiss
  have w := c.window.1
  change ((2^bits : ℕ):ℚ) * ((3:ℚ)^v / 2^s) < (((2^bits : ℕ):ℚ)+1) * weight X at w
  push_cast at w
  field_simp at w
  have low : (3:ℚ)^v * 2^bits < 2^s * (2^bits+1) * weight X := by linarith only [w]
  have h := mul_le_mul_of_nonneg_left (g K hK N hN hmiss) (by positivity : (0:ℚ) ≤ 2^s * (2^bits+1))
  change (3:ℚ)^v * 2^bits < 2^s * (2^bits+1) *
    (weight K * (((N:ℚ)+2)/N)^(tops K).card * (((N:ℚ)+2)/((N:ℚ)-2))^(v-spent K))
  simpa only [envelope, mul_assoc] using low.trans_le h

theorem finite_of_search {s v bits : ℕ} (hv : 2 ≤ v) (f : TernaryData.Finite s v bits) :
    Finite s v (2^bits) := fun X c g => f X (steps hv c) (search_gap c g)

theorem even_of_search {k bits : ℕ} (hk : 1 ≤ k) (f : TernaryData.Finite (3*k) (2*k) bits) :
    TernarySupport.Finite k (2^bits) := finite_even (finite_of_search (by omega) f)

theorem four_of_search {b1 b2 b3 b4 : ℕ} (f1 : TernaryData.Finite 3 2 b1)
    (f2 : TernaryData.Finite 6 4 b2) (f3 : TernaryData.Finite 9 6 b3)
    (f4 : TernaryData.Finite 12 8 b4) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1.H1 := by
  apply TernaryStructure.H1_of_finite
  intro k hlo hhi
  interval_cases k
  · exact ⟨_, even_of_search (by decide) f1⟩
  · exact ⟨_, even_of_search (by decide) f2⟩
  · exact ⟨_, even_of_search (by decide) f3⟩
  · exact ⟨_, even_of_search (by decide) f4⟩

theorem seven_of_search {bits : ℕ} (f : TernaryData.Finite 11 7 bits) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1.H2 :=
  H2_of_finite (finite_of_search (by decide) f)

end BalanceProfile

end

section -- SharpSound

/-
# Soundness of the sharp search recursion

`run C fr f num den ts H sp ≠ 0`, for a node state satisfying `Inv` (the exact prefix
`K = X ∩ [1, H]`, its weight, its open tops and its exact ternary spending), refutes every
`BalanceProfile.Data C.s C.v (2^C.bits) X` set, given:

* `CutOK C X`: each of the two Boolean cuts (`forcesNext`, `attachCut` with the node's parent
  lists) is contradictory at an exact prefix `X ∩ [1, n]` with `n < 2^bits`. This is where the
  numerical lemmas enter (`TernaryPaths.node_refute_split`, `node_refute`, the leaf table and the
  attachment bound); it is a named hypothesis here.
* every frontier state refuted separately.

The recursion itself (start, end, candidate completeness, the `break` of the solver, the child
invariant) is proved here: `run_sound`, `Refuted`, `refuted_of_run`, `finite_of_refuted`,
`finite_of_root`.
-/

namespace SharpCheck

open TernaryCheck (Cand keep successors update ble_iff blt_iff ble_false blt_false)
open TernarySupport (weight tops spent)

/-- Node invariant at the exact prefix `X ∩ [1, H]`; `sp` is its exact ternary spending. -/
def Inv (X : Finset ℕ) (num den : ℕ) (ts : List ℕ) (H sp : ℕ) : Prop :=
  0 < den ∧ (num : ℚ) / den = weight (X.filter (· ≤ H)) ∧ ts.Nodup ∧
    ts.toFinset = tops (X.filter (· ≤ H)) ∧ sp = spent (X.filter (· ≤ H))

/-- The two cuts are contradictory at every exact prefix `X ∩ [1, n]` with `n < 2^bits`
(`attachCut` with the parent lists of the successors in `(D, E]`, `D ≤ n`, `E < 2^bits`). -/
structure CutOK (C : Cfg) (X : Finset ℕ) : Prop where
  forces : ∀ (num den : ℕ) (ts : List ℕ) (n sp : ℕ), Inv X num den ts n sp → n < C.B →
    forcesNext C num den ts.length sp n = true → False
  attach : ∀ (num den : ℕ) (ts : List ℕ) (n sp D E : ℕ), Inv X num den ts n sp → D ≤ n →
    n < C.B → E < C.B →
    attachCut C num den sp (ts.map (fun t => parentsOf t (sortCands (successors ts D E (C.v - 1 - sp)))))
      E n = true → False

theorem weight_mono' {K X : Finset ℕ} (h : K ⊆ X) : weight K ≤ weight X :=
  TernarySound.weight_mono h

theorem weight_insert' {K : Finset ℕ} {p : ℕ} (hp : p ∉ K) :
    weight (insert p K) = (1 + 1 / (p : ℚ)) * weight K :=
  TernarySound.weight_insert hp

/-- With no prime of `X` in `(H, n]`, the prefix at `n` is the prefix at `H`. -/
theorem filter_shift {X : Finset ℕ} {H n : ℕ} (hHn : H ≤ n) (hmiss : ∀ p ∈ X, H < p → n < p) :
    X.filter (· ≤ n) = X.filter (· ≤ H) := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hxn⟩
    refine ⟨hx, ?_⟩
    by_contra h
    have := hmiss x hx (by omega)
    omega
  · rintro ⟨hx, hxH⟩
    exact ⟨hx, by omega⟩

theorem inv_shift {X : Finset ℕ} {num den : ℕ} {ts : List ℕ} {H sp n : ℕ}
    (hI : Inv X num den ts H sp) (hHn : H ≤ n) (hmiss : ∀ p ∈ X, H < p → n < p) :
    Inv X num den ts n sp := by
  unfold Inv at hI ⊢
  rwa [filter_shift hHn hmiss]

theorem B_pos (C : Cfg) : 0 < C.B := by unfold Cfg.B; positivity

theorem run_sound {C : Cfg} {X : Finset ℕ} (c : BalanceProfile.Data C.s C.v C.B X) (hv : 2 ≤ C.v)
    (cut : CutOK C X) (fr : Frontier)
    (hfr : ∀ st ∈ fr, Inv X st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False) :
    ∀ f num den (ts : List ℕ) H sp, run C fr f num den ts H sp ≠ 0 → Inv X num den ts H sp →
      False := by
  have steps : TernaryData.Steps C.s C.v C.bits X := BalanceProfile.steps (bits := C.bits) hv c
  intro f
  induction f with
  | zero => intro num den ts H sp h; exact absurd rfl h
  | succ f ih =>
    intro num den ts H sp hrun hI
    classical
    obtain ⟨hden, hw, hnd, hts, hsp⟩ := hI
    set K := X.filter (· ≤ H) with hKdef
    have hKX : K ⊆ X := Finset.filter_subset _ _
    have hdq : (0 : ℚ) < den := by exact_mod_cast hden
    have h2s : (0 : ℚ) < 2 ^ C.s := by positivity
    have hupper : weight X < (3 : ℚ) ^ C.v / 2 ^ C.s := c.window.2
    rw [run] at hrun
    by_cases h0 : fr.contains (num, den, ts, H, sp) = true
    · exact hfr _ (List.contains_iff_mem.mp h0) ⟨hden, hw, hnd, hts, hsp⟩
    rw [Bool.not_eq_true] at h0
    rw [h0, cond_false] at hrun
    -- the prefix already reaches the target
    by_cases h1 : C.tnum * den ≤ num * C.tden
    · have h1q : ((3 ^ C.v * den : ℕ) : ℚ) ≤ ((num * 2 ^ C.s : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at h1q
      have hK : (3 : ℚ) ^ C.v / 2 ^ C.s ≤ weight K := by
        rw [← hw, div_le_div_iff₀ h2s hdq]; linarith
      linarith [weight_mono' hKX]
    rw [ble_false h1, cond_false] at hrun
    -- the window
    by_cases h2 : C.lnum * den ≤ num * C.lden
    · rw [ble_iff.mpr h2, cond_true] at hrun; exact hrun rfl
    rw [ble_false h2, cond_false] at hrun
    dsimp only at hrun
    generalize hD : Nat.max H (num * C.tden / (C.tnum * den - num * C.tden)) = D at hrun
    cases hEq : findEnd C num den ts.length sp 128 (Nat.max D (2 * ts.length + 1)) with
    | none => rw [hEq] at hrun; exact hrun rfl
    | some E =>
      rw [hEq] at hrun
      dsimp only at hrun
      obtain ⟨hfE, hEB, hE0⟩ := findEnd_spec _ _ _ hEq
      have hDE : D ≤ E := le_trans (Nat.le_max_left _ _) hE0
      have hHD : H ≤ D := by rw [← hD]; exact Nat.le_max_left _ _
      set PE := Nat.min (C.B - 1) (8 * E) with hPE
      have hPEB : PE < C.B := by
        have := B_pos C; rw [hPE]; exact lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
      have hEPE : E ≤ PE := by rw [hPE]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
      set cs := sortCands (successors ts D PE (C.v - 1 - sp)) with hcs
      rw [body] at hrun
      -- both cuts are contradictory once every unseen prime exceeds `n ≥ D`
      have hcut : ∀ n, D ≤ n → n < C.B → (∀ p ∈ X, H < p → n < p) →
          (attachCut C num den sp (ts.map (fun t => parentsOf t cs)) PE n ||
            forcesNext C num den ts.length sp n) = true → False := by
        intro n hDn hnB hmiss hc
        have hI' := inv_shift ⟨hden, hw, hnd, hts, hsp⟩ (hHD.trans hDn) hmiss
        rcases Bool.or_eq_true_iff.mp hc with ha | hf
        · exact cut.attach num den ts n sp D PE hI' hDn hnB hPEB ha
        · exact cut.forces num den ts n sp hI' hnB hf
      by_cases hex : ∃ p ∈ X, H < p ∧ p ≤ E
      · -- the least unseen prime `p`
        have hne : (X.filter (fun x => H < x)).Nonempty :=
          let ⟨p, hp, hHp, _⟩ := hex; ⟨p, Finset.mem_filter.mpr ⟨hp, hHp⟩⟩
        obtain ⟨p, hpdef⟩ : ∃ p, p = (X.filter (fun x => H < x)).min' hne := ⟨_, rfl⟩
        have hpmem : p ∈ X.filter (fun x => H < x) := hpdef ▸ Finset.min'_mem _ hne
        have hpmin : ∀ x ∈ X, H < x → p ≤ x := fun x hx hHx =>
          hpdef ▸ Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hx, hHx⟩)
        obtain ⟨hpX, hHp⟩ := Finset.mem_filter.mp hpmem
        have hpE : p ≤ E := let ⟨r, hr, hHr, hrE⟩ := hex; (hpmin r hr hHr).trans hrE
        have hpK : p ∉ K := fun h => by have := (Finset.mem_filter.mp h).2; omega
        have hlt : ∀ t ∈ K, t < p := fun t ht => by have := (Finset.mem_filter.mp ht).2; omega
        have hmin' : ∀ t ∈ X \ K, p ≤ t := fun t ht => by
          obtain ⟨htX, htK⟩ := Finset.mem_sdiff.mp ht
          exact hpmin t htX (by
            by_contra h
            exact htK (Finset.mem_filter.mpr ⟨htX, by omega⟩))
        -- `p` exceeds the start `D`
        have hpD : D < p := by
          rw [← hD]
          refine Nat.max_lt.mpr ⟨hHp, ?_⟩
          by_contra hle
          push Not at hle
          have hmul : p * (C.tnum * den - num * C.tden) ≤ num * C.tden :=
            (Nat.le_div_iff_mul_le (by omega)).mp hle
          have hle2 : num * C.tden ≤ C.tnum * den := by omega
          have hmq : (p : ℚ) * (3 ^ C.v * den - num * 2 ^ C.s) ≤ num * 2 ^ C.s := by
            have : ((p * (C.tnum * den - num * C.tden) : ℕ) : ℚ) ≤ ((num * C.tden : ℕ) : ℚ) := by
              exact_mod_cast hmul
            simp only [Cfg.tnum, Cfg.tden] at this hle2
            push_cast [Nat.cast_sub hle2] at this
            linarith
          have hins := weight_mono' (Finset.insert_subset hpX hKX)
          rw [weight_insert' hpK, ← hw] at hins
          have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
          have hge : (3 : ℚ) ^ C.v / 2 ^ C.s ≤ (1 + 1 / (p : ℚ)) * (num / den) := by
            rw [show (1 + 1 / (p : ℚ)) * (num / den) = (num * (p + 1)) / (den * p) by field_simp,
              div_le_div_iff₀ h2s (by positivity)]
            nlinarith
          linarith
        -- its shift and its candidate
        obtain ⟨j, hj, U, hU, hshift⟩ := c.least_shift hKX (Finset.mem_sdiff.mpr ⟨hpX, hpK⟩) hmin'
        set w := (p + 1).factorization 3 with hwdef
        have hpB : p < C.B := lt_of_le_of_lt hpE hEB
        have hcap : sp + w + 2 ≤ C.v := by
          have hsub : insert p K ⊆ X.filter (· ≤ C.B) := by
            refine Finset.insert_subset (Finset.mem_filter.mpr ⟨hpX, hpB.le⟩) ?_
            intro t ht
            obtain ⟨htX, htH⟩ := Finset.mem_filter.mp ht
            exact Finset.mem_filter.mpr ⟨htX, by omega⟩
          have hle := (Finset.sum_le_sum_of_subset (f := fun r => (r+1).factorization 3) hsub).trans
            c.cap
          rw [Finset.sum_insert hpK] at hle
          rw [hsp]
          unfold spent
          omega
        have hpo := c.prime p hpX
        have hkeep := TernaryCheck.keep_of_prime hpo.1 hpo.2 (c.excl p hpX)
        have hUts : U ⊆ ts.toFinset := by rw [hts]; exact hU
        have hpos : ∀ t ∈ ts, 1 ≤ t := fun t ht => by
          have h := List.mem_toFinset.mpr ht
          rw [hts] at h
          exact (c.prime t (hKX (Finset.mem_filter.mp h).1)).1.one_lt.le
        obtain ⟨g, hg, hgU⟩ := TernaryCheck.successors_mem hnd hpos hUts hj hshift hpD
          (hpE.trans hEPE) (show w < C.v - 1 - sp by omega) hkeep
        have hgc : (p, g, w) ∈ cs := mem_sortCands.mpr hg
        rcases loop_spec cs 1 (sorted_sortCands _) hrun (p, g, w) hgc with
          ⟨y, hy, hyp, hyc⟩ | hchild
        · -- an earlier candidate stopped the loop
          have hyD : D < y.1 := successors_gt (mem_sortCands.mp hy)
          rcases hyc with hyE | hyc
          · simp only at hyp; omega
          · exact hcut (y.1 - 1) (by omega) (by simp only at hyp; omega)
              (fun q hq hHq => by have := hpmin q hq hHq; simp only at hyp; omega) hyc
        · -- the child of `p`
          have hK' : X.filter (· ≤ p) = insert p K := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert, hKdef]
            constructor
            · rintro ⟨hxX, hxp⟩
              by_cases hxH : x ≤ H
              · exact Or.inr ⟨hxX, hxH⟩
              · left; have := hpmin x hxX (by omega); omega
            · rintro (rfl | ⟨hxX, hxH⟩)
              · exact ⟨hpX, le_rfl⟩
              · exact ⟨hxX, by omega⟩
          refine ih _ _ _ _ _ hchild ⟨Nat.mul_pos hden (by omega), ?_, ?_, ?_, ?_⟩
          · simp only
            rw [hK', weight_insert' hpK, ← hw]
            have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
            push_cast
            field_simp
          · simp only [update]
            refine List.nodup_cons.mpr ⟨?_, hnd.filter _⟩
            intro hm
            have h := List.mem_toFinset.mpr (List.mem_of_mem_filter hm)
            rw [hts] at h
            exact hpK (Finset.mem_filter.mp h).1
          · simp only
            rw [hK']
            have ht := TernarySound.tops_insert steps hKX hpX hpK hlt hU hshift
            change tops (insert p K) = _ at ht
            rw [ht]
            ext t
            have hm : t ∈ ts ↔ t ∈ TernaryData.tops K := by
              rw [← List.mem_toFinset, hts]; exact Iff.rfl
            simp only [update, List.toFinset_cons, List.toFinset_filter, Finset.mem_insert,
              Finset.mem_filter, List.mem_toFinset, Bool.not_eq_true', List.contains_eq_mem,
              decide_eq_false_iff_not, hgU, hm]
          · simp only
            rw [hK']
            unfold spent at hsp ⊢
            rw [Finset.sum_insert hpK]
            omega
      · -- every unseen prime exceeds `E`: the end cut
        push Not at hex
        exact hcut E hDE hEB (fun q hq hHq => hex q hq hHq) (by rw [hfE, Bool.or_true])

theorem root_inv {s v B : ℕ} {X : Finset ℕ} (c : BalanceProfile.Data s v B X) : Inv X 1 1 [] 3 0 := by
  have hK : X.filter (· ≤ 3) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
    intro hx; exact (c.prime x hx).2
  refine ⟨one_pos, ?_, List.nodup_nil, ?_, ?_⟩
  · rw [hK]; simp [weight]
  · rw [hK]; simp [tops]
  · rw [hK]; simp [spent]

/-- No admissible `X` with sound cuts reaches the state `st`. -/
def Refuted (C : Cfg) (st : TernaryCheck.State) : Prop :=
  ∀ X : Finset ℕ, BalanceProfile.Data C.s C.v C.B X → CutOK C X →
    Inv X st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

/-- A check of `st` against a refuted frontier refutes `st`; frontiers can be nested. -/
theorem refuted_of_run {C : Cfg} (hv : 2 ≤ C.v) {fr : Frontier}
    (hfr : ∀ st ∈ fr, Refuted C st) {st : TernaryCheck.State}
    (h : run C fr 96 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ≠ 0) : Refuted C st :=
  fun X c cut hI => run_sound c hv cut fr (fun st' hs => hfr st' hs X c cut) 96 _ _ _ _ _ h hI

theorem finite_of_refuted {C : Cfg} (hcut : ∀ X, BalanceProfile.Data C.s C.v C.B X → CutOK C X)
    (h : Refuted C (1, 1, [], 3, 0)) : BalanceProfile.Finite C.s C.v C.B :=
  fun X c _ => h X c (hcut X c) (root_inv c)

/-- A self-contained root check proves `Finite`. -/
theorem finite_of_root {C : Cfg} (hv : 2 ≤ C.v)
    (hcut : ∀ X, BalanceProfile.Data C.s C.v C.B X → CutOK C X) (h : rootCount C [] ≠ 0) :
    BalanceProfile.Finite C.s C.v C.B :=
  finite_of_refuted hcut (refuted_of_run hv (fr := []) (by simp) h)

theorem rootCount_ne_of_root {C : Cfg} {fr : Frontier} (h : root C fr = true) :
    rootCount C fr ≠ 0 := by
  unfold root closed at h
  have := Nat.blt_eq.mp h
  unfold rootCount
  omega

end SharpCheck

end

section -- SharpLeafSound

/-
# Soundness of the leaf oracle of `SharpCheck`

`leaf_sound`: for `c : BalanceProfile.Data s v (2^bits) X`, `2 ≤ v`, the exact prefix
`K = X.filter (· ≤ n)` with `n ≤ 2^bits`, and any charge `sp ≤ spent K`,

  `P · ∑_{leaf bottoms above n} mass X q ≤ (cfgOf s v bits (tablesOf v bits)).leaf sp n`

with `P = 2^(bits+40)`. It is `TernaryPaths.leaf_sum_le` with the executable pieces identified:

* `SharpCheck.{cdiv, scan, pathMass}` are the `TernaryPaths` definitions (`pathMass_eq`);
* `suffixTab` lists `(r, beyond + knapBest (suffix from r))` (`suffixTab_eq`);
* `leafAt` returns `beyond + knapBest ℓ'` for a suffix `ℓ'` holding every item above `n`
  (`leafAt_suffix`, no sortedness needed);
* every leaf `q = 2^a 3^j - 1 ≤ B` with `keep q` and `j < f` is in `leaves B f` (`mem_leaves`);
* a smaller charge `sp` only enlarges the budget, `beyond` and the enumeration (`knapBest_mono`,
  `beyond_mono`).
-/

open scoped BigOperators

namespace SharpLeafSound

open TernarySupport TernaryPaths

/- The executable recursions are the `TernaryPaths` ones. -/

theorem cdiv_eq (a b : ℕ) : SharpCheck.cdiv a b = TernaryPaths.cdiv a b := rfl

theorem scan_eq (P L r : ℕ) (keep : ℕ → Bool) (f : ℕ → ℕ) :
    ∀ n acc, SharpCheck.scan P L r keep f n acc = TernaryPaths.scan P L r keep f n acc := by
  intro n
  induction n with
  | zero => intro acc; rfl
  | succ n ih =>
    intro acc
    rw [SharpCheck.scan, TernaryPaths.scan, ← cdiv_eq]
    split <;> simp only [ih]

theorem pathMass_eq (P L : ℕ) (keep : ℕ → Bool) :
    ∀ d r, SharpCheck.pathMass P L keep d r = TernaryPaths.pathMass P L keep d r := by
  intro d
  induction d with
  | zero => intro r; rfl
  | succ d ih =>
    intro r
    have hf : SharpCheck.pathMass P L keep d = TernaryPaths.pathMass P L keep d := funext ih
    rw [SharpCheck.pathMass, TernaryPaths.pathMass, scan_eq, hf]
    rfl

/- Knapsack tables. -/

/-- Ascending entries of the leaf table: `(r, be + knapBest w b (suffix from r))`. -/
def specEntries (w : ℕ → ℕ) (b be : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (r, j) :: L => (r, be + knapBest w b ((r, j) :: L)) :: specEntries w b be L

/-- `suffixTab` builds the entries and the knapsack table of the whole list. -/
theorem suffixTab_eq (w : ℕ → ℕ) (b be : ℕ) :
    ∀ ℓ, SharpCheck.suffixTab w b be ℓ = (specEntries w b be ℓ, knapTable w b ℓ) := by
  intro ℓ
  induction ℓ with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    rw [SharpCheck.suffixTab, ih]
    simp only [specEntries, knapBest, knapTable]

theorem knapBest_nil (w : ℕ → ℕ) (b : ℕ) : knapBest w b [] = 0 := by
  simp [knapBest, knapTable, List.getD_eq_getElem?_getD]

/-- `leafAt` (`bisect_right`) picks the entry of a suffix that contains every item above `n`. -/
theorem leafAt_suffix (w : ℕ → ℕ) (b be n : ℕ) :
    ∀ ℓ : List (ℕ × ℕ), ∃ ℓ' : List (ℕ × ℕ), (∀ x ∈ ℓ, n < x.1 → x ∈ ℓ') ∧
      SharpCheck.leafAt (specEntries w b be ℓ) be n = be + knapBest w b ℓ' := by
  intro ℓ
  induction ℓ with
  | nil => exact ⟨[], by simp, by simp [SharpCheck.leafAt, specEntries, knapBest_nil]⟩
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    by_cases hr : r ≤ n
    · obtain ⟨ℓ', h1, h2⟩ := ih
      refine ⟨ℓ', fun x hx hxn => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with h | h
        · subst h; simp at hxn; omega
        · exact h1 x h hxn
      · rw [specEntries, SharpCheck.leafAt, TernaryCheck.ble_iff.mpr hr, cond_true]
        exact h2
    · refine ⟨(r, j) :: rest, fun x hx _ => hx, ?_⟩
      rw [specEntries, SharpCheck.leafAt, TernaryCheck.ble_false hr, cond_false]

theorem knap_mono (w : ℕ → ℕ) : ∀ (items : List (ℕ × ℕ)) (b b' : ℕ), b ≤ b' →
    knap w items b ≤ knap w items b' := by
  intro items
  induction items with
  | nil => intro b b' _; simp [knap]
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    intro b b' hb
    simp only [knap]
    by_cases hj : j ≤ b
    · rw [if_pos hj, if_pos (by omega)]
      exact max_le_max (ih b b' hb) (Nat.add_le_add_right (ih _ _ (by omega)) _)
    · rw [if_neg hj]
      refine (ih b b' hb).trans ?_
      split
      · exact le_max_left _ _
      · exact le_rfl

theorem knapBest_mono (w : ℕ → ℕ) {b b' : ℕ} (hb : b ≤ b') (items : List (ℕ × ℕ)) :
    knapBest w b items ≤ knapBest w b' items := by
  rw [knapBest, knapBest, knapTable_getD w b items b le_rfl, knapTable_getD w b' items b' le_rfl]
  exact knap_mono w items b b' hb

theorem beyond_mono (P B : ℕ) {m m' : ℕ} (hm : m ≤ m') : beyond P B m ≤ beyond P B m' := by
  unfold beyond cdiv
  apply Nat.div_le_div_right
  have := Nat.mul_le_mul_left (4 * P) (show m + 1 ≤ m' + 1 by omega)
  omega

/- Membership in the enumerated leaves. -/

theorem mem_insFst (x y : ℕ × ℕ) : ∀ ys, y ∈ SharpCheck.insFst x ys ↔ y = x ∨ y ∈ ys := by
  intro ys
  induction ys with
  | nil => simp [SharpCheck.insFst]
  | cons z zs ih =>
    unfold SharpCheck.insFst
    cases Nat.ble x.1 z.1 <;> simp [ih] <;> tauto

theorem mem_foldr_insFst (y : ℕ × ℕ) :
    ∀ L : List (ℕ × ℕ), y ∈ L.foldr SharpCheck.insFst [] ↔ y ∈ L := by
  intro L
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.foldr_cons, mem_insFst, ih, List.mem_cons]

theorem mem_leavesW (B j : ℕ) : ∀ (fuel w i x : ℕ), i < fuel → x + 1 = w * 2^i → x ≤ B →
    TernaryCheck.keep x = true → (x, j) ∈ SharpCheck.leavesW B j fuel w := by
  intro fuel
  induction fuel with
  | zero => intro w i x hi; omega
  | succ f ih =>
    intro w i x hi hx hxB hk
    have hw : w ≤ B + 1 := by
      have : w ≤ w * 2^i := Nat.le_mul_of_pos_right w (by positivity)
      omega
    rw [SharpCheck.leavesW, TernaryCheck.blt_false (by omega), cond_false]
    rcases i with _ | i
    · have hxw : w - 1 = x := by simp at hx; omega
      rw [hxw, hk, cond_true]
      exact List.mem_cons_self
    · have hmem := ih (2 * w) i x (by omega) (by rw [hx, pow_succ]; ring) hxB hk
      cases TernaryCheck.keep (w - 1)
      · exact hmem
      · exact List.mem_cons_of_mem _ hmem

/-- A leaf `q = 2^a 3^j - 1 ≤ B` (`a ≥ 1`) with `keep q` and `j < f` is enumerated. -/
theorem mem_leaves {B f q a j : ℕ} (ha : 1 ≤ a) (hq : q + 1 = 2^a * 3^j) (hB : q ≤ B)
    (hk : TernaryCheck.keep q = true) (hj : j < f) : (q, j) ∈ SharpCheck.leaves B f := by
  unfold SharpCheck.leaves
  rw [mem_foldr_insFst, List.mem_flatten]
  refine ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  have hx : q + 1 = 2 * 3^j * 2^i := by rw [hq, pow_succ]; ring
  have hi : i < B + 2 := by
    have h1 : 2^i ≤ 2 * 3^j * 2^i := Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : i < 2^i := Nat.lt_two_pow_self
    omega
  exact mem_leavesW B j (B + 2) (2 * 3^j) i q hi hx hB hk

/-- The leaf oracle at charge `sp ≤ v - 2`: `beyond + knapBest` over a suffix of the leaves that
holds every leaf above `n`. -/
theorem leafOf_eq {s v bits sp n : ℕ} (hsp : sp ≤ v - 2) (hv : 2 ≤ v) :
    ∃ ℓ' : List (ℕ × ℕ),
      (∀ x ∈ SharpCheck.leaves (2^bits) (v - 1 - sp), n < x.1 → x ∈ ℓ') ∧
      (SharpCheck.cfgOf s v bits (SharpCheck.tablesOf v bits)).leaf sp n =
        beyond (2^(bits+40)) (2^bits) (v - 1 - sp) +
          knapBest (SharpCheck.pmOf bits) (v - 2 - sp) ℓ' := by
  obtain ⟨ℓ', hsub, hval⟩ := leafAt_suffix (SharpCheck.pmOf bits) (v - 2 - sp)
    (beyond (2^(bits+40)) (2^bits) (v - 1 - sp)) n (SharpCheck.leaves (2^bits) (v - 1 - sp))
  refine ⟨ℓ', hsub, ?_⟩
  have htab : (SharpCheck.tablesOf v bits).getD sp ([], 0) =
      SharpCheck.leafTable v bits (2^(bits+40)) (SharpCheck.pmOf bits) sp := by
    unfold SharpCheck.tablesOf SharpCheck.leafTables
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  show SharpCheck.leafOf (SharpCheck.tablesOf v bits) sp n = _
  unfold SharpCheck.leafOf
  rw [htab]
  unfold SharpCheck.leafTable
  simp only []
  rw [suffixTab_eq]
  exact hval

/-- The scaled leaf-bottom mass at the exact prefix `X.filter (· ≤ n)` is at most the `SharpCheck`
leaf oracle at any charge `sp ≤ spent (X.filter (· ≤ n))`. -/
theorem leaf_sound {s v bits n sp : ℕ} {X : Finset ℕ} (c : BalanceProfile.Data s v (2^bits) X)
    (hv : 2 ≤ v) (hn : n ≤ 2^bits) (hsp : sp ≤ spent (X.filter (· ≤ n))) :
    ((2^(bits+40) : ℕ) : ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      ((SharpCheck.cfgOf s v bits (SharpCheck.tablesOf v bits)).leaf sp n : ℚ) := by
  classical
  set spK := spent (X.filter (· ≤ n)) with hspK
  have cs : Support X := ⟨c.prime, c.closed, c.unique⟩
  have hK : spK ≤ v - 2 := by
    refine le_trans ?_ c.cap
    exact Finset.sum_le_sum_of_subset (fun t ht => by
      obtain ⟨htX, htn⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨htX, by omega⟩)
  have hkeep : ∀ y ∈ X, TernaryCheck.keep y = true := fun y hy =>
    TernaryCheck.keep_of_prime (c.prime y hy).1 (c.prime y hy).2 (c.excl y hy)
  have hw : ∀ q ∈ X, ((2^(bits+40) : ℕ) : ℚ) * mass X q ≤ SharpCheck.pmOf bits q := by
    intro q hq
    rw [SharpCheck.pmOf, pathMass_eq]
    exact mass_le_pathMass cs hkeep 3 q (by have := (c.prime q hq).2; omega)
  obtain ⟨ℓ', hsub, hval⟩ := leafOf_eq (s := s) (bits := bits) (n := n) (show sp ≤ v - 2 by omega) hv
  have hcov : ∀ q ∈ X, n < q → q ≤ 2^bits → bigChild q = 0 →
      spK + (q+1).factorization 3 + 2 ≤ v → (q, (q+1).factorization 3) ∈ ℓ' := by
    intro q hq hnq hqB h0 hcost
    refine hsub _ ?_ hnq
    have hsh := shift_eq cs hq
    rw [odd3_eq_empty h0, Finset.prod_empty, mul_one] at hsh
    have hqo := c.prime q hq
    have h2 : 2 ∣ q + 1 := even_iff_two_dvd.mp ((hqo.1.odd_of_ne_two (by omega)).add_one)
    have ha : 1 ≤ (q+1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2
    exact mem_leaves ha hsh hqB (hkeep q hq) (by omega)
  have hnode := leaf_sum_le cs hv c.budget c.cap hn hw hcov
  have hmono : knapBest (SharpCheck.pmOf bits) (v - 2 - spK) ℓ' +
      beyond (2^(bits+40)) (2^bits) (v - 1 - spK) ≤
      beyond (2^(bits+40)) (2^bits) (v - 1 - sp) + knapBest (SharpCheck.pmOf bits) (v - 2 - sp) ℓ' := by
    have h1 := knapBest_mono (SharpCheck.pmOf bits) (show v - 2 - spK ≤ v - 2 - sp by omega) ℓ'
    have h2 := beyond_mono (2^(bits+40)) (2^bits) (show v - 1 - spK ≤ v - 1 - sp by omega)
    omega
  rw [hval]
  refine hnode.trans ?_
  exact_mod_cast hmono

end SharpLeafSound

end

section -- TernaryRoots

/- Kernel evaluations of the whole search for `k = 1` and `k = 2` (no frontier). -/

namespace TernaryCheck

/-- `k = 1`: `s = 3`, `v = 2`, horizon `2^16` (4 nodes). -/
theorem root_k1 : root 3 2 16 [] = true := by decide +kernel

/-- `k = 2`: `s = 6`, `v = 4`, horizon `2^40` (2493 nodes). -/
theorem root_k2 : root 6 4 40 [] = true := by decide +kernel

end TernaryCheck

end

section -- TernaryCert

/- `TernaryData.Finite` for `k = 1` (`p ≤ 2^16`) and `k = 2` (`p ≤ 2^40`) of PR #45425 H1. -/

namespace TernaryCert
open TernaryData

theorem finite_k1 : Finite 3 2 16 := TernarySound.finite_of_root TernaryCheck.root_k1

theorem finite_k2 : Finite 6 4 40 := TernarySound.finite_of_root TernaryCheck.root_k2

end TernaryCert

end

section -- SharpBridge

/- Instantiate the sharp recurrence's two cut obligations from a sound table of leaf masses. -/

namespace BalanceProfile

open TernaryPaths
open TernarySupport (spent)
open SharpCheck (Cfg)

theorem cutOK_of_bounds {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X) (hv : 2 ≤ C.v)
    (hpm : ∀ q ∈ X, (C.P:ℚ) * mass X q ≤ C.pm q)
    (hL : ∀ n < C.B, (C.P:ℚ) *
      ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      C.leaf (spent (X.filter (· ≤ n))) n) : SharpCheck.CutOK C X := by
  constructor
  · intro num den ts n sp hi hn hcut
    obtain ⟨hd, hw, hnd, ht, rfl⟩ := hi
    apply refute_forcesNext c hd hw _ (hL n hn) hcut
    rw [← ht, List.toFinset_card_of_nodup hnd]
  · intro num den ts n sp D E hi hD hn hE hcut
    obtain ⟨hd, hw, hnd, ht, rfl⟩ := hi
    exact refute_attachCut c hd hw hv hn.le hD hE.le le_rfl hnd ht hpm (hL n hn) hcut

theorem cfg_cuts_of_leaf {s v bits : ℕ} {tabs : List (List (ℕ × ℕ) × ℕ)} {X : Finset ℕ}
    (c : Data s v (2^bits) X) (hv : 2 ≤ v)
    (hL : ∀ n < 2^bits, ((2^(bits+40) : ℕ):ℚ) *
      ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      SharpCheck.leafOf tabs (spent (X.filter (· ≤ n))) n) :
    SharpCheck.CutOK (SharpCheck.cfgOf s v bits tabs) X := by
  refine cutOK_of_bounds c hv (fun q hq => ?_) hL
  apply SharpCheck.pm_le (X := X) ⟨c.prime, c.closed, c.unique⟩
  · intro y hy
    exact TernaryCheck.keep_of_prime (c.prime y hy).1 (c.prime y hy).2 (c.excl y hy)
  · have := (c.prime q hq).2
    omega

/-- The large checks need only evaluate the executable at the root. -/
abbrev sharpCfg (s v bits : ℕ) : Cfg :=
  SharpCheck.cfgOf s v bits (SharpCheck.tablesOf v bits)

theorem sharp_cuts {s v bits : ℕ} {X : Finset ℕ} (c : Data s v (2^bits) X) (hv : 2 ≤ v) :
    SharpCheck.CutOK (sharpCfg s v bits) X :=
  cfg_cuts_of_leaf c hv (fun _ hn => SharpLeafSound.leaf_sound c hv hn.le le_rfl)

theorem finite_of_sharp {s v bits : ℕ} (hv : 2 ≤ v)
    (hr : SharpCheck.root (sharpCfg s v bits) [] = true) : Finite s v (2^bits) :=
  SharpCheck.finite_of_root (C := sharpCfg s v bits) hv (fun _ c => sharp_cuts c hv)
    (SharpCheck.rootCount_ne_of_root hr)

theorem finite_of_sharp_frontier {s v bits : ℕ} (hv : 2 ≤ v)
    (hr : SharpCheck.Refuted (sharpCfg s v bits) (1,1,[],3,0)) : Finite s v (2^bits) :=
  SharpCheck.finite_of_refuted (C := sharpCfg s v bits) (fun _ c => sharp_cuts c hv) hr

theorem H2_of_sharp {bits : ℕ} (hr : SharpCheck.root (sharpCfg 11 7 bits) [] = true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1.H2 :=
  H2_of_finite (finite_of_sharp (by decide) hr)

theorem H1_of_remaining {b3 b4 : ℕ} (f3 : Finite 9 6 b3) (f4 : Finite 12 8 b4) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1.H1 := by
  apply TernaryStructure.H1_of_finite
  intro k hlo hhi
  interval_cases k
  · exact ⟨_, even_of_search (by decide) TernaryCert.finite_k1⟩
  · exact ⟨_, even_of_search (by decide) TernaryCert.finite_k2⟩
  · exact ⟨_, finite_even f3⟩
  · exact ⟨_, finite_even f4⟩

-- Exercise the full sharp checker, both pruning inequalities, and the root bridge together.
example : Finite 3 2 (2^16) := finite_of_sharp (bits := 16) (by decide) (by decide +kernel)

end BalanceProfile

end

section -- FastSharp

/-
# `SharpCheck.run`, written for the kernel

The same function as `SharpCheck.run` (`FastSharpEq.run_eq` proves equality), with every
recursion through `Nat.rec`/`List.rec`/`Bool.rec`, every comparison and arithmetic operation a
direct `Nat.*` call, and two caches:

* `keepLit r` is `TernaryCheck.keep r` (Fermat to bases 2, 3, 5, 7, base-256 `powMod`) behind a
  match on `r`, so every repeated value is one whnf-cache hit;
* `pmLit r` is the chain mass `pathMass P 4 keep 3 r` behind a match on `r`.

The leaf oracle is a literal table (`leafF`), equal to `SharpCheck.leafOf` of that table.
Everything is `noncomputable`: the code generator does not support `Bool.rec`/`List.rec`.
-/

namespace FastSharp

open TernaryCheck (Cand State)

universe u

noncomputable section

/-- `sel c t e` is `if c then t else e` as a bare recursor. -/
abbrev sel {α : Sort u} (c : Bool) (t e : α) : α := Bool.rec (motive := fun _ => α) e t c

/- ## `TernaryCheck.keep` -/

/-- `TernaryCheck.powModAux` with the fuel as a `Nat.rec`. -/
def powModAuxF (b m f : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.mod 1 m)
    (fun _ ih e => sel (Nat.beq e 0) (Nat.mod 1 m)
      (Nat.mod (Nat.mul (Nat.pow (ih (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) m))
    f

def powModF (b e m : Nat) : Nat := powModAuxF b m (Nat.succ e) e

def fermatF (b r : Nat) : Bool := sel (Nat.beq r b) true (Nat.beq (powModF b (Nat.sub r 1) r) 1)

def notExcl (r : Nat) : Bool :=
  sel (Nat.beq r 7) false (sel (Nat.beq r 17) false (sel (Nat.beq r 67) false
    (sel (Nat.beq r 83) false (sel (Nat.beq r 331) false (sel (Nat.beq r 661) false true)))))

def keepF (r : Nat) : Bool :=
  sel (Nat.blt 3 r)
    (sel (sel (Nat.blt 661 r) true (notExcl r))
      (sel (fermatF 2 r) (sel (fermatF 3 r) (sel (fermatF 5 r) (fermatF 7 r) false) false) false)
      false)
    false

/-- `keepF` behind a match on its argument: repeated values share one whnf-cache entry. -/
def keepLit (r : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun n _ => sel (keepF (Nat.succ n)) true false) r

/- ## Arithmetic helpers -/

def cdivF (a b : Nat) : Nat := Nat.div (Nat.sub (Nat.add a b) 1) b

def maxF (a b : Nat) : Nat := sel (Nat.ble a b) b a

def minF (a b : Nat) : Nat := sel (Nat.ble a b) a b

/- ## Chain masses (`SharpCheck.scan`, `pathMass`) -/

def scanF (P L r : Nat) (f : Nat → Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun acc => maxF acc (cdivF P (Nat.mul (Nat.add L 1) r)))
    (fun n ih acc =>
      sel (Nat.ble (cdivF P (Nat.mul r (Nat.sub L n))) acc) acc
        (ih (sel (keepLit (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))
          (maxF acc (f (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))) acc)))
    n

def pathMassF (P L d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun r => cdivF (Nat.mul 2 P) (Nat.add r 1))
    (fun _ ih r => cdivF (Nat.add P (Nat.mul r (scanF P L r ih L 0))) (Nat.add r 1))
    d

/-- `pathMass P 4 keep 3 r` behind a match on `r` (cached per value). -/
def pmLit (P r : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (pathMassF P 4 3 0)
    (fun k _ => Nat.add (pathMassF P 4 3 (Nat.succ k)) 0) r

/- ## Leaf table -/

def leafAtF (ents : List (Nat × Nat)) (last n : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) last (fun e _ ih => sel (Nat.ble e.1 n) ih e.2) ents

def getTab (tabs : List (List (Nat × Nat) × Nat)) (sp : Nat) : List (Nat × Nat) × Nat :=
  List.rec (motive := fun _ => Nat → List (Nat × Nat) × Nat) (fun _ => ([], 0))
    (fun x _ ih k => Nat.rec (motive := fun _ => List (Nat × Nat) × Nat) x (fun k' _ => ih k') k)
    tabs sp

def leafF (tabs : List (List (Nat × Nat) × Nat)) (sp n : Nat) : Nat :=
  (fun t => leafAtF t.1 t.2 n) (getTab tabs sp)

/- ## Candidates (`TernaryCheck.successors`, `SharpCheck.sortCands`) -/

def emitW (D N : Nat) (g : List Nat) (e : Nat) (f : Nat) : Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → List Cand → List Cand)
    (fun _ acc => acc)
    (fun _ ih w acc =>
      sel (Nat.blt (Nat.add N 1) w) acc
        (sel (Nat.ble w (Nat.add D 1)) (ih (Nat.mul 2 w) acc)
          (ih (Nat.mul 2 w) (sel (keepLit (Nat.sub w 1)) ((Nat.sub w 1, g, e) :: acc) acc))))
    f

def jump (D w : Nat) : Nat := Nat.mul w (Nat.pow 2 (Nat.log2 (Nat.div (Nat.add D 1) w)))

def emitV (D N : Nat) (g : List Nat) (f : Nat) : Nat → Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun _ ih e m acc =>
      sel (Nat.blt (Nat.add N 1) (Nat.mul 2 m)) acc
        (ih (Nat.add e 1) (Nat.mul 3 m) (emitW D N g e (Nat.add N 2) (jump D (Nat.mul 2 m)) acc)))
    f

def subsets (D N b : Nat) (ts : List Nat) : Nat → List Nat → List Cand → List Cand :=
  List.rec (motive := fun _ => Nat → List Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun t _ ih m g acc =>
      ih m g
        (sel (Nat.blt (Nat.add N 1) (Nat.mul 2 (Nat.mul m t))) acc
          (ih (Nat.mul m t) (t :: g) (emitV D N (t :: g) b 0 (Nat.mul m t) acc))))
    ts

def successors (ts : List Nat) (D N b : Nat) : List Cand :=
  subsets D N b ts 1 [] (emitV D N [] b 0 1 [])

def insCand (x : Cand) (l : List Cand) : List Cand :=
  List.rec (motive := fun _ => List Cand) [x]
    (fun y ys ih => sel (Nat.ble x.1 y.1) (x :: y :: ys) (y :: ih)) l

def sortCands (cs : List Cand) : List Cand :=
  List.rec (motive := fun _ => List Cand) [] (fun x _ ih => insCand x ih) cs

/- ## Attachment and forcing cuts -/

/-- `l.foldl max a`. -/
def foldMax (a : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc) (fun x _ ih acc => ih (maxF acc x)) l a

/-- `g.max? == some t`. -/
def isMax (t : Nat) (g : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a as _ => Nat.beq (foldMax a as) t) g

def parentsOf (t : Nat) (cs : List Cand) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun c _ ih => sel (isMax t c.2.1) (c.1 :: ih) ih) cs

def bestAt (P : Nat) (pm : Nat → Nat) (n : Nat) (rs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun best => best)
    (fun r _ ih best =>
      sel (Nat.ble r n) (ih best)
        (sel (Nat.ble (cdivF (Nat.mul 2 P) (Nat.add r 1)) best) best (ih (maxF best (pm r)))))
    rs

/-- `attachSum P pm PE n (tops.map (parentsOf · cs))`. -/
def attachSum (P : Nat) (pm : Nat → Nat) (PE n : Nat) (cs : List Cand) (tops : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun t _ ih => Nat.add (bestAt P pm n (parentsOf t cs) (cdivF (Nat.mul 2 P) (Nat.add PE 2))) ih)
    tops

/-- The constants of one search: `P`, `B`, `tnum`, `tden`, `lnum`, `lden`. -/
structure K where
  P : Nat
  B : Nat
  tnum : Nat
  tden : Nat
  lnum : Nat
  lden : Nat
  v : Nat

def forcesNext (k : K) (leaf : Nat → Nat → Nat) (num den t sp n : Nat) : Bool :=
  sel (Nat.blt (Nat.mul 2 t) n)
    (sel (Nat.blt (leaf sp n) k.P)
      (Nat.blt (Nat.mul (Nat.mul (Nat.mul num n) k.P) k.lden)
        (Nat.mul (Nat.mul (Nat.mul den k.lnum) (Nat.sub n (Nat.mul 2 t))) (Nat.sub k.P (leaf sp n))))
      false)
    false

def massCut (k : K) (num den m : Nat) : Bool :=
  sel (Nat.blt m k.P)
    (Nat.blt (Nat.mul (Nat.mul num k.P) k.lden) (Nat.mul (Nat.mul den k.lnum) (Nat.sub k.P m)))
    false

def findEnd (k : K) (leaf : Nat → Nat → Nat) (num den t sp f : Nat) : Nat → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun _ ih E => sel (Nat.ble k.B E) none
      (sel (forcesNext k leaf num den t sp E) (some E) (ih (Nat.mul 2 E))))
    f

/- ## The search -/

def memNat (g : List Nat) (t : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => sel (Nat.beq x t) true ih) g

def lenL (ts : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) ts

def update (tops g : List Nat) (p : Nat) : List Nat :=
  p :: List.rec (motive := fun _ => List Nat) [] (fun t _ ih => sel (memNat g t) ih (t :: ih)) tops

def eqList (a b : List Nat) : Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun b => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) b)
    (fun x _ ih b => List.rec (motive := fun _ => Bool) false
      (fun y ys _ => sel (Nat.beq x y) (ih ys) false) b)
    a b

def eqState (a b : State) : Bool :=
  sel (Nat.beq a.1 b.1)
    (sel (Nat.beq a.2.1 b.2.1)
      (sel (Nat.beq a.2.2.2.1 b.2.2.2.1)
        (sel (Nat.beq a.2.2.2.2 b.2.2.2.2) (eqList a.2.2.1 b.2.2.1) false) false) false) false

def memState (fr : List State) (st : State) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => sel (eqState x st) true ih) fr

/-- `SharpCheck.bind0`. -/
def bind0 (c : Nat) (k : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun c' _ => k (Nat.succ c')) c

/-- `SharpCheck.loop`, the cut supplied as a function of the candidate prime. -/
def loop (E : Nat) (cut : Nat → Bool) (rec : Nat → Nat → List Nat → Nat → Nat → Nat)
    (num den sp : Nat) (tops : List Nat) (cs : List Cand) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun c _ ih acc =>
      sel (sel (Nat.blt E c.1) true (cut (Nat.sub c.1 1))) acc
        (bind0 (rec (Nat.mul num (Nat.add c.1 1)) (Nat.mul den c.1) (update tops c.2.1 c.1) c.1
            (Nat.add sp c.2.2))
          (fun n => ih (Nat.add acc n))))
    cs

/-- `SharpCheck.body`. -/
def body (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat)
    (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den sp : Nat) (tops : List Nat) (E : Nat)
    (cs : List Cand) : Nat :=
  (fun PE t => loop E
      (fun n => sel (massCut k num den (Nat.add (leaf sp n) (attachSum k.P pm PE n cs tops))) true
        (forcesNext k leaf num den t sp n))
      rec num den sp tops cs 1)
    (minF (Nat.sub k.B 1) (Nat.mul 8 E)) (lenL tops)

/-- One node of `SharpCheck.run`. -/
def node (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State)
    (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den : Nat) (tops : List Nat) (H sp : Nat) :
    Nat :=
  sel (memState fr (num, den, tops, H, sp)) 1
    (sel (Nat.ble (Nat.mul k.tnum den) (Nat.mul num k.tden)) 1
      (sel (Nat.ble (Nat.mul k.lnum den) (Nat.mul num k.lden)) 0
        ((fun D t => Option.rec (motive := fun _ => Nat) 0
            (fun E => body k pm leaf rec num den sp tops E
              (sortCands (successors tops D (minF (Nat.sub k.B 1) (Nat.mul 8 E))
                (Nat.sub (Nat.sub k.v 1) sp))))
            (findEnd k leaf num den t sp 128 (maxF D (Nat.add (Nat.mul 2 t) 1))))
          (maxF H (Nat.div (Nat.mul num k.tden) (Nat.sub (Nat.mul k.tnum den) (Nat.mul num k.tden))))
          (lenL tops))))

def run (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State) (f : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → Nat)
    (fun _ _ _ _ _ => 0) (fun _ ih => node k pm leaf fr ih) f

/-- The constants of `largest_ternary.py s v bits`. -/
def kOf (s v bits : Nat) : K :=
  { P := Nat.pow 2 (Nat.add bits 40), B := Nat.pow 2 bits, tnum := Nat.pow 3 v,
    tden := Nat.pow 2 s, lnum := Nat.mul (Nat.pow 3 v) (Nat.pow 2 bits),
    lden := Nat.mul (Nat.pow 2 s) (Nat.add (Nat.pow 2 bits) 1), v := v }

/-- The fast search of `largest_ternary.py s v bits` with leaf table `tabs`, fuel 96. -/
def runOf (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) (fr : List State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) : Nat :=
  run (kOf s v bits) (pmLit (Nat.pow 2 (Nat.add bits 40))) (leafF tabs) fr 96 num den tops H sp

end

end FastSharp

end

section -- FastSharpEq

/-
# `FastSharp.run = SharpCheck.run`

Function by function, the fast transliteration equals the reference: same values, same lists,
same order. `run_eq` is the result. `runOf_eq` specializes it to `SharpCheck.cfgOf s v bits tabs`,
so a kernel check of `FastSharp.runOf … ≠ 0` gives `SharpCheck.run (cfgOf s v bits tabs) fr 96 …
≠ 0`, which `SharpCheck.refuted_of_run` consumes.
-/

namespace FastSharp

open TernaryCheck (Cand State ble_iff blt_iff ble_false blt_false)

theorem sel_eq {α : Sort _} (c : Bool) (t e : α) :
    Bool.rec (motive := fun _ => α) e t c = cond c t e := by cases c <;> rfl

theorem sel_cond {α : Sort _} (c : Bool) (t e : α) : sel c t e = cond c t e := by cases c <;> rfl

theorem div_eq' (a b : ℕ) : Nat.div a b = a / b := rfl
theorem mod_eq' (a b : ℕ) : Nat.mod a b = a % b := rfl

/- ## `keep` -/

theorem powModAuxF_eq (b m : ℕ) : ∀ f e, e < f → powModAuxF b m f e = b ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; omega
  | succ f ih =>
    intro e he
    show Bool.rec (motive := fun _ => ℕ)
      ((powModAuxF b m f (e / 256)) ^ 256 * b ^ (e % 256) % m) (1 % m) (Nat.beq e 0) = _
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0; simp
    · rw [TernaryCheck.beq_false (by omega)]
      show (powModAuxF b m f (e / 256)) ^ 256 * b ^ (e % 256) % m = _
      rw [ih (e / 256) (by omega)]
      calc (b ^ (e / 256) % m) ^ 256 * b ^ (e % 256) % m
          = ((b ^ (e / 256) % m) ^ 256 % m) * (b ^ (e % 256) % m) % m := Nat.mul_mod _ _ _
        _ = ((b ^ (e / 256)) ^ 256 % m) * (b ^ (e % 256) % m) % m := by rw [← Nat.pow_mod]
        _ = (b ^ (e / 256)) ^ 256 * b ^ (e % 256) % m := (Nat.mul_mod _ _ _).symm
        _ = b ^ e % m := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']

theorem powModF_eq (b e m : ℕ) : powModF b e m = TernaryCheck.powMod b e m := by
  rw [TernaryCheck.powMod_eq]; exact powModAuxF_eq b m _ _ (Nat.lt_succ_self e)

theorem fermatF_eq (b r : ℕ) : fermatF b r = TernaryCheck.fermat b r := by
  unfold fermatF TernaryCheck.fermat
  rw [powModF_eq]
  cases Nat.beq r b <;> rfl

theorem notExcl_eq (r : ℕ) : notExcl r = !TernaryCheck.excl.contains r := by
  unfold notExcl
  by_cases h7 : r = 7
  · subst h7; rfl
  by_cases h17 : r = 17
  · subst h17; rfl
  by_cases h67 : r = 67
  · subst h67; rfl
  by_cases h83 : r = 83
  · subst h83; rfl
  by_cases h331 : r = 331
  · subst h331; rfl
  by_cases h661 : r = 661
  · subst h661; rfl
  rw [TernaryCheck.beq_false h7, TernaryCheck.beq_false h17, TernaryCheck.beq_false h67, TernaryCheck.beq_false h83, TernaryCheck.beq_false h331, TernaryCheck.beq_false h661]
  simp [TernaryCheck.excl, h7, h17, h67, h83, h331, h661]

theorem keepF_eq (r : ℕ) : keepF r = TernaryCheck.keep r := by
  unfold keepF TernaryCheck.keep
  simp only [fermatF_eq, notExcl_eq]
  cases Nat.blt 3 r <;> cases Nat.blt 661 r <;> cases TernaryCheck.excl.contains r <;>
    cases TernaryCheck.fermat 2 r <;> cases TernaryCheck.fermat 3 r <;>
    cases TernaryCheck.fermat 5 r <;> cases TernaryCheck.fermat 7 r <;> rfl

theorem keepLit_eq (r : ℕ) : keepLit r = TernaryCheck.keep r := by
  cases r with
  | zero => rfl
  | succ n =>
    show Bool.rec (motive := fun _ => Bool) false true (keepF (n + 1)) = _
    rw [keepF_eq]
    cases TernaryCheck.keep (n + 1) <;> rfl

/- ## Arithmetic helpers -/

theorem cdivF_eq (a b : ℕ) : cdivF a b = SharpCheck.cdiv a b := rfl

theorem maxF_eq (a b : ℕ) : maxF a b = max a b := by
  unfold maxF sel
  by_cases h : a ≤ b
  · rw [ble_iff.mpr h]; exact (max_eq_right h).symm
  · rw [ble_false h]; show a = max a b; exact (max_eq_left (by omega)).symm

theorem minF_eq (a b : ℕ) : minF a b = min a b := by
  unfold minF sel
  by_cases h : a ≤ b
  · rw [ble_iff.mpr h]; exact (min_eq_left h).symm
  · rw [ble_false h]; show b = min a b; exact (min_eq_right (by omega)).symm

theorem natMax_eq (a b : ℕ) : Nat.max a b = max a b := rfl
theorem natMin_eq (a b : ℕ) : Nat.min a b = min a b := rfl

/- ## Chain masses -/

theorem scanF_eq (P L r : ℕ) {f f' : ℕ → ℕ} (hf : ∀ x, f x = f' x) :
    ∀ n acc, scanF P L r f n acc = SharpCheck.scan P L r TernaryCheck.keep f' n acc := by
  intro n
  induction n with
  | zero =>
    intro acc
    rw [SharpCheck.scan]
    show maxF acc (cdivF P ((L + 1) * r)) = _
    rw [maxF_eq]; rfl
  | succ n ih =>
    intro acc
    rw [SharpCheck.scan]
    show Bool.rec (motive := fun _ => ℕ)
      (scanF P L r f n (Bool.rec (motive := fun _ => ℕ) acc
        (maxF acc (f (2 * r * (L - n) - 1))) (keepLit (2 * r * (L - n) - 1))))
      acc (Nat.ble (SharpCheck.cdiv P (r * (L - n))) acc) = _
    by_cases h : SharpCheck.cdiv P (r * (L - n)) ≤ acc
    · rw [if_pos h, ble_iff.mpr h]
    · rw [if_neg h, ble_false h]
      show scanF P L r f n _ = _
      rw [ih, keepLit_eq, maxF_eq, hf, sel_eq]
      cases TernaryCheck.keep (2 * r * (L - n) - 1) <;> rfl

theorem pathMassF_eq (P L : ℕ) : ∀ d r, pathMassF P L d r =
    SharpCheck.pathMass P L TernaryCheck.keep d r := by
  intro d
  induction d with
  | zero => intro r; rw [SharpCheck.pathMass]; rfl
  | succ d ih =>
    intro r
    rw [SharpCheck.pathMass]
    show cdivF (P + r * scanF P L r (pathMassF P L d) L 0) (r + 1) = _
    rw [scanF_eq P L r ih]
    rfl

theorem pmLit_eq (P r : ℕ) : pmLit P r = SharpCheck.pathMass P 4 TernaryCheck.keep 3 r := by
  rw [← pathMassF_eq]
  cases r <;> rfl

/- ## Leaf table -/

theorem leafAtF_eq (last n : ℕ) : ∀ ents, leafAtF ents last n = SharpCheck.leafAt ents last n := by
  intro ents
  induction ents with
  | nil => rw [SharpCheck.leafAt]; rfl
  | cons e rest ih =>
    obtain ⟨r, m⟩ := e
    rw [SharpCheck.leafAt]
    show Bool.rec (motive := fun _ => ℕ) m (leafAtF rest last n) (Nat.ble r n) = _
    rw [sel_eq, ih]

theorem getTab_eq : ∀ (tabs : List (List (ℕ × ℕ) × ℕ)) (sp : ℕ),
    getTab tabs sp = tabs.getD sp ([], 0) := by
  intro tabs
  induction tabs with
  | nil => intro sp; simp [getTab]
  | cons x xs ih =>
    intro sp
    cases sp with
    | zero => rfl
    | succ k =>
      show getTab xs k = _
      rw [ih]; simp

theorem leafF_eq (tabs : List (List (ℕ × ℕ) × ℕ)) (sp n : ℕ) :
    leafF tabs sp n = SharpCheck.leafOf tabs sp n := by
  show leafAtF (getTab tabs sp).1 (getTab tabs sp).2 n = _
  rw [getTab_eq, leafAtF_eq]
  rfl

/- ## Candidates -/

theorem emitW_eq (D N : ℕ) (g : List ℕ) (e : ℕ) : ∀ f w acc,
    emitW D N g e f w acc = TernaryCheck.emitW D N g e f w acc := by
  intro f
  induction f with
  | zero => intro w acc; rw [TernaryCheck.emitW]; rfl
  | succ f ih =>
    intro w acc
    rw [TernaryCheck.emitW]
    show Bool.rec (motive := fun _ => List Cand)
      (Bool.rec (motive := fun _ => List Cand)
        (emitW D N g e f (2 * w) (Bool.rec (motive := fun _ => List Cand) acc
          ((w - 1, g, e) :: acc) (keepLit (w - 1))))
        (emitW D N g e f (2 * w) acc) (Nat.ble w (D + 1)))
      acc (Nat.blt (N + 1) w) = _
    simp only [ih, keepLit_eq, sel_eq]

theorem emitV_eq (D N : ℕ) (g : List ℕ) : ∀ f e m acc,
    emitV D N g f e m acc = TernaryCheck.emitV D N g f e m acc := by
  intro f
  induction f with
  | zero => intro e m acc; rw [TernaryCheck.emitV]; rfl
  | succ f ih =>
    intro e m acc
    rw [TernaryCheck.emitV]
    show Bool.rec (motive := fun _ => List Cand)
      (emitV D N g f (e + 1) (3 * m) (emitW D N g e (N + 2) (TernaryCheck.jump D (2 * m)) acc))
      acc (Nat.blt (N + 1) (2 * m)) = _
    simp only [ih, emitW_eq, sel_eq]

theorem subsets_eq (D N b : ℕ) : ∀ (ts : List ℕ) m g acc,
    subsets D N b ts m g acc = TernaryCheck.subsets D N b ts m g acc := by
  intro ts
  induction ts with
  | nil => intro m g acc; rw [TernaryCheck.subsets]; rfl
  | cons t rest ih =>
    intro m g acc
    rw [TernaryCheck.subsets]
    show subsets D N b rest m g (Bool.rec (motive := fun _ => List Cand)
      (subsets D N b rest (m * t) (t :: g) (emitV D N (t :: g) b 0 (m * t) acc))
      acc (Nat.blt (N + 1) (2 * (m * t)))) = _
    simp only [ih, emitV_eq, sel_eq]

theorem successors_eq (ts : List ℕ) (D N b : ℕ) :
    successors ts D N b = TernaryCheck.successors ts D N b := by
  unfold successors TernaryCheck.successors
  rw [subsets_eq, emitV_eq]

theorem insCand_eq (x : Cand) : ∀ l, insCand x l = SharpCheck.insCand x l := by
  intro l
  induction l with
  | nil => rw [SharpCheck.insCand]; rfl
  | cons y ys ih =>
    rw [SharpCheck.insCand]
    show Bool.rec (motive := fun _ => List Cand) (y :: insCand x ys) (x :: y :: ys)
      (Nat.ble x.1 y.1) = _
    rw [sel_eq, ih]

theorem sortCands_eq : ∀ cs, sortCands cs = SharpCheck.sortCands cs := by
  intro cs
  induction cs with
  | nil => rfl
  | cons x cs ih =>
    show insCand x (sortCands cs) = _
    rw [ih, insCand_eq]
    rfl

/- ## Parents and the attachment sum -/

theorem foldMax_eq : ∀ (l : List ℕ) (a : ℕ), foldMax a l = l.foldl max a := by
  intro l
  induction l with
  | nil => intro a; rfl
  | cons x xs ih =>
    intro a
    show foldMax (maxF a x) xs = _
    rw [ih, maxF_eq]
    rfl

theorem isMax_eq (t : ℕ) (g : List ℕ) : isMax t g = (g.max? == some t) := by
  cases g with
  | nil => rfl
  | cons a as =>
    show Nat.beq (foldMax a as) t = (some (as.foldl max a) == some t)
    rw [foldMax_eq]
    cases h : Nat.beq (as.foldl max a) t
    · have hne : as.foldl max a ≠ t := Nat.ne_of_beq_eq_false h
      simp [hne]
    · have := Nat.eq_of_beq_eq_true h
      simp [this]

theorem parentsOf_eq (t : ℕ) : ∀ cs, parentsOf t cs = SharpCheck.parentsOf t cs := by
  intro cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show Bool.rec (motive := fun _ => List ℕ) (parentsOf t cs) (c.1 :: parentsOf t cs)
      (isMax t c.2.1) = _
    rw [isMax_eq, ih]
    unfold SharpCheck.parentsOf
    rw [List.filterMap_cons]
    cases (c.2.1.max? == some t) <;> rfl

theorem bestAt_eq (P : ℕ) {pm pm' : ℕ → ℕ} (hpm : ∀ r, pm r = pm' r) (n : ℕ) :
    ∀ rs best, bestAt P pm n rs best = SharpCheck.bestAt P pm' n rs best := by
  intro rs
  induction rs with
  | nil => intro best; rw [SharpCheck.bestAt]; rfl
  | cons r rs ih =>
    intro best
    rw [SharpCheck.bestAt]
    show Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ) (bestAt P pm n rs (maxF best (pm r))) best
        (Nat.ble (SharpCheck.cdiv (2 * P) (r + 1)) best))
      (bestAt P pm n rs best) (Nat.ble r n) = _
    simp only [ih, maxF_eq, hpm, sel_eq]

theorem attachSum_eq (P : ℕ) {pm pm' : ℕ → ℕ} (hpm : ∀ r, pm r = pm' r) (PE n : ℕ)
    (cs : List Cand) : ∀ tops, attachSum P pm PE n cs tops =
      SharpCheck.attachSum P pm' PE n (tops.map (fun t => SharpCheck.parentsOf t cs)) := by
  intro tops
  induction tops with
  | nil => rw [List.map_nil, SharpCheck.attachSum]; rfl
  | cons t ts ih =>
    rw [List.map_cons, SharpCheck.attachSum]
    show bestAt P pm n (parentsOf t cs) (SharpCheck.cdiv (2 * P) (PE + 2)) +
      attachSum P pm PE n cs ts = _
    rw [ih, parentsOf_eq, bestAt_eq P hpm]

/- ## Cuts -/

/-- The constants of `k` are those of `C`. -/
def Match (k : K) (C : SharpCheck.Cfg) : Prop :=
  k.P = C.P ∧ k.B = C.B ∧ k.tnum = C.tnum ∧ k.tden = C.tden ∧ k.lnum = C.lnum ∧
    k.lden = C.lden ∧ k.v = C.v

theorem forcesNext_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) {leaf : ℕ → ℕ → ℕ}
    (hleaf : ∀ sp n, leaf sp n = C.leaf sp n) (num den t sp n : ℕ) :
    forcesNext k leaf num den t sp n = SharpCheck.forcesNext C num den t sp n := by
  obtain ⟨hP, -, -, -, hln, hld, -⟩ := hk
  show Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (Nat.blt (num * n * k.P * k.lden) (den * k.lnum * (n - 2 * t) * (k.P - leaf sp n)))
      (Nat.blt (leaf sp n) k.P)) (Nat.blt (2 * t) n) = _
  rw [hP, hln, hld, hleaf]
  unfold SharpCheck.forcesNext
  cases Nat.blt (2 * t) n <;> cases Nat.blt (C.leaf sp n) C.P <;> rfl

theorem massCut_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) (num den m : ℕ) :
    massCut k num den m = SharpCheck.massCut C num den m := by
  obtain ⟨hP, -, -, -, hln, hld, -⟩ := hk
  show Bool.rec (motive := fun _ => Bool) false
    (Nat.blt (num * k.P * k.lden) (den * k.lnum * (k.P - m))) (Nat.blt m k.P) = _
  rw [hP, hln, hld]
  unfold SharpCheck.massCut
  cases Nat.blt m C.P <;> rfl

theorem findEnd_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) {leaf : ℕ → ℕ → ℕ}
    (hleaf : ∀ sp n, leaf sp n = C.leaf sp n) (num den t sp : ℕ) :
    ∀ f E, findEnd k leaf num den t sp f E = SharpCheck.findEnd C num den t sp f E := by
  intro f
  induction f with
  | zero => intro E; rw [SharpCheck.findEnd]; rfl
  | succ f ih =>
    intro E
    rw [SharpCheck.findEnd]
    show Bool.rec (motive := fun _ => Option ℕ)
      (Bool.rec (motive := fun _ => Option ℕ) (findEnd k leaf num den t sp f (2 * E)) (some E)
        (forcesNext k leaf num den t sp E)) none (Nat.ble k.B E) = _
    rw [hk.2.1, forcesNext_eq hk hleaf, ih]
    simp only [sel_eq]

/- ## Lists and frontier states -/

theorem memNat_eq (t : ℕ) : ∀ g : List ℕ, memNat g t = g.contains t := by
  intro g
  induction g with
  | nil => rfl
  | cons x g ih =>
    show Bool.rec (motive := fun _ => Bool) (memNat g t) true (Nat.beq x t) = _
    rw [ih, List.contains_cons]
    by_cases h : x = t
    · subst h; rw [Nat.beq_refl]; simp
    · rw [TernaryCheck.beq_false h]; simp [Ne.symm h]

theorem update_eq (tops g : List ℕ) (p : ℕ) : update tops g p = TernaryCheck.update tops g p := by
  unfold update TernaryCheck.update
  congr 1
  induction tops with
  | nil => rfl
  | cons t ts ih =>
    show Bool.rec (motive := fun _ => List ℕ) (t :: _) _ (memNat g t) = _
    rw [ih, memNat_eq, List.filter_cons]
    cases g.contains t <;> rfl

theorem lenL_eq (ts : List ℕ) : lenL ts = ts.length := by
  induction ts with
  | nil => rfl
  | cons x ts ih => show Nat.succ (lenL ts) = _; rw [ih]; rfl

theorem eqList_iff : ∀ a b : List ℕ, eqList a b = true ↔ a = b := by
  intro a
  induction a with
  | nil =>
    intro b
    cases b with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons y b => exact ⟨fun h => absurd h (by change ¬ (false = true); simp), fun h => by simp at h⟩
  | cons x a ih =>
    intro b
    cases b with
    | nil => exact ⟨fun h => absurd h (by change ¬ (false = true); simp), fun h => by simp at h⟩
    | cons y b =>
      show Bool.rec (motive := fun _ => Bool) false (eqList a b) (Nat.beq x y) = true ↔ _
      by_cases h : x = y
      · subst h; rw [Nat.beq_refl]; simp [ih]
      · rw [TernaryCheck.beq_false h]; simp [h]

theorem eqState_iff (a b : State) : eqState a b = true ↔ a = b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  show Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false (eqList a3 b3) (Nat.beq a5 b5))
        (Nat.beq a4 b4)) (Nat.beq a2 b2)) (Nat.beq a1 b1) = true ↔ _
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> by_cases h4 : a4 = b4 <;>
    by_cases h5 : a5 = b5 <;>
    simp [h1, h2, h4, h5, Nat.beq_refl, TernaryCheck.beq_false, eqList_iff]

theorem memState_eq (fr : List State) (st : State) : memState fr st = fr.contains st := by
  induction fr with
  | nil => rfl
  | cons x fr ih =>
    show Bool.rec (motive := fun _ => Bool) (memState fr st) true (eqState x st) = _
    rw [ih, List.contains_cons]
    by_cases h : x = st
    · subst h; rw [(eqState_iff x x).mpr rfl]; simp
    · have : eqState x st = false := by
        cases hc : eqState x st
        · rfl
        · exact absurd ((eqState_iff x st).mp hc) h
      rw [this]; simp [Ne.symm h]

/- ## The loop, the body and the search -/

theorem bind0_eq (c : ℕ) (kf : ℕ → ℕ) : bind0 c kf = SharpCheck.bind0 c kf := by
  cases c <;> rfl

theorem loop_eq (E : ℕ) {cut cut' : ℕ → Bool} (hcut : ∀ n, cut n = cut' n)
    {rec rec' : ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ}
    (hrec : ∀ a b c d e, rec a b c d e = rec' a b c d e) (num den sp : ℕ) (tops : List ℕ) :
    ∀ cs acc, loop E cut rec num den sp tops cs acc =
      SharpCheck.loop E cut' rec' num den sp tops cs acc := by
  intro cs
  induction cs with
  | nil => intro acc; rw [SharpCheck.loop]; rfl
  | cons c cs ih =>
    intro acc
    obtain ⟨p, g, e⟩ := c
    rw [SharpCheck.loop]
    show Bool.rec (motive := fun _ => ℕ)
      (bind0 (rec (num * (p + 1)) (den * p) (update tops g p) p (sp + e))
        (fun n => loop E cut rec num den sp tops cs (acc + n)))
      acc (Bool.rec (motive := fun _ => Bool) (cut (p - 1)) true (Nat.blt E p)) = _
    simp only [ih, hcut, hrec, update_eq, bind0_eq, sel_eq]
    cases Nat.blt E p <;> rfl

theorem body_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) {pm : ℕ → ℕ}
    (hpm : ∀ r, pm r = C.pm r) {leaf : ℕ → ℕ → ℕ} (hleaf : ∀ sp n, leaf sp n = C.leaf sp n)
    {rec rec' : ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ}
    (hrec : ∀ a b c d e, rec a b c d e = rec' a b c d e) (num den sp : ℕ) (tops : List ℕ)
    (E : ℕ) (cs : List Cand) :
    body k pm leaf rec num den sp tops E cs = SharpCheck.body C rec' num den sp tops E cs := by
  unfold body SharpCheck.body
  dsimp only
  rw [minF_eq, lenL_eq]
  apply loop_eq E _ hrec
  intro n
  unfold SharpCheck.attachCut
  rw [massCut_eq hk, attachSum_eq _ hpm, forcesNext_eq hk hleaf, hleaf, sel_cond, hk.1, hk.2.1,
    natMin_eq]
  cases SharpCheck.massCut C num den _ <;> rfl

theorem run_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) {pm : ℕ → ℕ}
    (hpm : ∀ r, pm r = C.pm r) {leaf : ℕ → ℕ → ℕ} (hleaf : ∀ sp n, leaf sp n = C.leaf sp n)
    (fr : List State) : ∀ f num den tops H sp,
      run k pm leaf fr f num den tops H sp = SharpCheck.run C fr f num den tops H sp := by
  intro f
  induction f with
  | zero => intro num den tops H sp; rw [SharpCheck.run]; rfl
  | succ f ih =>
    intro num den tops H sp
    rw [SharpCheck.run]
    obtain ⟨hP, hB, htn, htd, hln, hld, hv⟩ := hk
    show Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ)
        (Bool.rec (motive := fun _ => ℕ)
          (Option.rec (motive := fun _ => ℕ) 0
            (fun E => body k pm leaf (run k pm leaf fr f) num den sp tops E
              (sortCands (successors tops
                (maxF H (num * k.tden / (k.tnum * den - num * k.tden)))
                (minF (k.B - 1) (8 * E)) (k.v - 1 - sp))))
            (findEnd k leaf num den (lenL tops) sp 128
              (maxF (maxF H (num * k.tden / (k.tnum * den - num * k.tden)))
                (2 * lenL tops + 1))))
          0 (Nat.ble (k.lnum * den) (num * k.lden)))
        1 (Nat.ble (k.tnum * den) (num * k.tden)))
      1 (memState fr (num, den, tops, H, sp)) = _
    rw [memState_eq, htn, htd, hln, hld, hB, hv, lenL_eq, maxF_eq, maxF_eq, findEnd_eq
      ⟨hP, hB, htn, htd, hln, hld, hv⟩ hleaf]
    simp only [sel_eq, minF_eq, natMax_eq, natMin_eq, successors_eq, sortCands_eq]
    cases fr.contains (num, den, tops, H, sp) <;> try rfl
    cases Nat.ble (C.tnum * den) (num * C.tden) <;> try rfl
    cases Nat.ble (C.lnum * den) (num * C.lden) <;> try rfl
    cases SharpCheck.findEnd C num den tops.length sp 128
      (max (max H (num * C.tden / (C.tnum * den - num * C.tden))) (2 * tops.length + 1)) with
    | none => rfl
    | some E =>
      exact body_eq ⟨hP, hB, htn, htd, hln, hld, hv⟩ hpm hleaf ih num den sp tops E _

/- ## The configuration of `largest_ternary.py` -/

theorem kOf_match (s v bits : ℕ) (tabs : List (List (ℕ × ℕ) × ℕ)) :
    Match (kOf s v bits) (SharpCheck.cfgOf s v bits tabs) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem runOf_eq (s v bits : ℕ) (tabs : List (List (ℕ × ℕ) × ℕ)) (fr : List State)
    (num den : ℕ) (tops : List ℕ) (H sp : ℕ) :
    runOf s v bits tabs fr num den tops H sp =
      SharpCheck.run (SharpCheck.cfgOf s v bits tabs) fr 96 num den tops H sp :=
  run_eq (kOf_match s v bits tabs) (fun r => pmLit_eq _ r) (fun sp n => leafF_eq tabs sp n) fr
    96 num den tops H sp

end FastSharp

end

section -- SharpTab_11_7_66

/- Literal leaf tables for `largest_ternary.py 11 7 66` and their kernel check. -/

namespace SharpCheck

def tab_11_7_66 : List (List (Nat × Nat) × Nat) :=
  [([(5, 40703725294972095752037127476340), (11, 21385356147790288675400949245276), (23, 13228572285580990353671545410187), (31, 9510130524911517442614549341084), (47, 5453648604181183357825099083879), (53, 4351888082501339532326729878219), (71, 3149967513396055359055781653862), (107, 2502839706983249362118884400253), (127, 1845539395753797079861334590059), (191, 1084949035616859438963312666832), (383, 595054897403658284843232573921), (431, 352919939003582522234815229407), (647, 221459876757692065783305267367), (863, 221459876757692065783305267367), (971, 127266394657400019977647459746), (1151, 127266394657400019977647459746), (2591, 71562149531630217188112546513), (6143, 48210932420221173706404251430), (6911, 32241505913439768160205548938), (8191, 23096032833089502030580413929), (15551, 7250400330236634511871623860), (27647, 6418993686568428500087520680), (62207, 2764778089122324503440846582), (73727, 2764778089122324503440846582), (131071, 1749972921115543636116132403), (165887, 1007208897544315471176657868), (294911, 797828915591109177767793647), (442367, 591507464656805613142691757), (497663, 443258435203197790389279053), (524287, 380597272720851381412903631), (786431, 133009264863775326433078785), (995327, 97857881032215145787795009), (10616831, 9217149881830446801251841), (18874367, 5646691015856338008941095), (63700991, 1573655754463346628974236), (169869311, 668104085839587649749402), (2147483647, 71204735847634650532815), (4076863487, 25870017612086056481332), (7247757311, 15439514935056384352442), (10871635967, 10843952737374905538002), (32614907903, 3482502434037368060850), (51539607551, 2033241197576447106895), (824633720831, 147983953243330931739), (3710851743743, 29925691891515275496), (7421703487487, 16808007216877372123), (16698832846847, 5830155085188930271), (26388279066623, 5022589151225985257), (66795331387391, 1457593526976295813), (79164837199871, 1333240336484074933), (4274901208793087, 22846765687775132), (108086391056891903, 975486716162870), (2305843009213693951, 78567571624291), (17509995351216488447, 36346325117692), (55340232221128654847, 32545544182171), (70039981404865953791, 32176325462720)], 30786325577728),
  ([(5, 40196665054880803987040399683084), (11, 20421315691320425323691829679218), (23, 12596311986207898153959093843563), (31, 9003070284820225677617821547828), (47, 4946588364089891592828371290623), (53, 3387847626031476180617610312161), (71, 3072499976715441335677381057986), (107, 2185927056926192007346662087804), (127, 1693343073689358422011986366952), (191, 932752713552420781113964443725), (383, 577888795525567673966584873576), (431, 278142247346600930071010261472), (647, 167076101007159997555616242202), (863, 146682185100710473619500299432), (1151, 126069719286090814647198461893), (2591, 54396047653539606311464846168), (6143, 48087138416292631280867827902), (6911, 31044830542130562829756551085), (8191, 21067950818112090688347312896), (27647, 5222318315259223169638522827), (73727, 2640984085193782077904423054), (131071, 1626178917187001210579708875), (165887, 883414893615773045640234340), (294911, 701546579259946128420547250), (442367, 591505575710208067238095173), (524287, 377017159238952341077200449), (786431, 129429151381876286097375603), (10616831, 9215260935232900896655257), (18874367, 5635265512500330348593522), (169869311, 666215139242041745152818), (2147483647, 60656174004135190762478), (7247757311, 15321455768586596710995), (10871635967, 8955006139829000941418), (51539607551, 2010696073363792173470), (824633720831, 144294600030542510311), (3710851743743, 29924786773543290292), (7421703487487, 16807102098905386919), (26388279066623, 5022582993960869710), (79164837199871, 1333235938437563829), (108086391056891903, 971088669651766), (2305843009213693951, 70368744177666), (55340232221128654847, 28147497671067)], 26388279066624),
  ([(5, 38130864076731096809832910911366), (11, 19914255451229133558695101885962), (23, 11632271529738034802249974277505), (31, 8370809985447133477905369981204), (47, 4314328064716799393115919723999), (53, 2880787385940184415620882518905), (71, 2755587326658383980905158745537), (107, 1678866816834900242349934294548), (127, 1618565382032376829848181399017), (191, 857975021895439188950159475790), (383, 425692473461129016117236650469), (431, 260976145468510319194362561127), (863, 129516083222619862742852599087), (1151, 125945925282162272221662038365), (6143, 35322601122327816937194791466), (6911, 30921036538202020404220127557), (8191, 20944156814183548262810889368), (27647, 5098524311330680744102099299), (73727, 2434660745312880967374724580), (131071, 1444308713884576747455425201), (294911, 701544690313348582515950666), (442367, 467711571781665641701671645), (524287, 377015270292354795172603865), (786431, 129427262435278740192779019), (18874367, 5635147453333860560952075), (2147483647, 58767227406589286165894), (7247757311, 13432509171040692114411), (51539607551, 2010695168245820188266), (824633720831, 121749475817887576886), (3710851743743, 26235433560754868864), (7421703487487, 13117748886116965491), (26388279066623, 5021677875988884506), (79164837199871, 1333229781172448282), (108086391056891903, 966690623140662), (2305843009213693951, 65970697666562), (55340232221128654847, 23749451159963)], 21990232555520),
  ([(5, 33905362075970332133779187049007), (11, 17848454473079426381487613114244), (23, 11125211289646743037253246484249), (31, 7406769528977270126196250415146), (47, 3350287608246936041406800157941), (71, 2248527086567092215908430952281), (127, 1601399280154286218971533698672), (191, 840808920017348578073511775445), (383, 350914781804147423953431682534), (1151, 108779823404071661345014338020), (6143, 34125925751018611606745793613), (8191, 18156499244237206060547091121), (73727, 2310866741384338541838301052), (131071, 1320514709956034321919001673), (294911, 577750686384806156979527138), (524287, 371429235450502592354425248), (786431, 123841227593426537374600402), (18874367, 5633258506736314656355491), (2147483647, 47341724050581625818321), (51539607551, 2007005815033031766838), (824633720831, 121748570699915591682), (26388279066623, 3690309348099935439), (79164837199871, 1332324663200463078), (108086391056891903, 962292576629558), (2305843009213693951, 61572651155458), (55340232221128654847, 19351404648859)], 17592186044416),
  ([(5, 25116317914387941612337331647294), (11, 13622952472318661705433889251885), (23, 9059410311497035860045757712531), (31, 6899709288885978361199522621890), (47, 2843227368155644276410072364685), (127, 1284486630097228864199311386223), (191, 523896269960291223301289462996), (383, 333748679926056813076783982189), (6143, 34002131747090069181209370085), (8191, 16959823872928000730098093268), (131071, 1114191370075133211389303199), (524287, 371427346503905046449828664), (786431, 123839338646828991470003818), (2147483647, 47223664884111838176874), (51539607551, 1888946648563244125391), (824633720831, 118059217487127170254), (26388279066623, 3689404230127950235), (108086391056891903, 956135311514011), (2305843009213693951, 57174604644354), (55340232221128654847, 14953358137755)], 13194139533312),
  ([(31, 4833908310736271183992033850172), (127, 777426390005937099202583592967), (8191, 16836029868999458304561669740), (131071, 990397366146590785852879671), (524287, 247633342575362620913405136), (2147483647, 45334718286565933580290), (2305843009213693951, 51017339528807)], 8796093022208)]

theorem tab_11_7_66_ok : tablesOf 7 66 = tab_11_7_66 := by decide +kernel

end SharpCheck

end

section -- SharpBranch

/- Store each certified state once, including the proof needed by its parent. -/

namespace SharpCheck

abbrev ProvedState (C : Cfg) := {st : TernaryCheck.State // Refuted C st}

def proveBranch {C : Cfg} (hv : 2 ≤ C.v) (st : TernaryCheck.State) (children : List (ProvedState C))
    (check : run C (children.map Subtype.val) 96 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ≠ 0) :
    ProvedState C := by
  refine ⟨st, refuted_of_run hv (fr := children.map Subtype.val) ?_ check⟩
  intro t ht
  obtain ⟨child, _, rfl⟩ := List.mem_map.mp ht
  exact child.property

end SharpCheck

end

section -- SevenFast

/- Assemble the seven-threes certificate while keeping its numerical checks independent. -/

namespace SharpCheck.SevenFast

abbrev config := cfgOf 11 7 66 tab_11_7_66

abbrev Branch := ProvedState config

def prove (st : TernaryCheck.State) (children : List Branch)
    (check : FastSharp.runOf 11 7 66 tab_11_7_66 (children.map Subtype.val)
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ≠ 0) : Branch := by
  apply proveBranch (by decide) st children
  rwa [← FastSharp.runOf_eq 11 7 66 tab_11_7_66]

end SharpCheck.SevenFast

end

namespace SharpCheck.SevenCertificate

abbrev config := cfgOf 11 7 66 tab_11_7_66
abbrev Branch := SevenFast.Branch
abbrev prove := SevenFast.prove

def branch0 : Branch :=
  prove (866304, 811831, [751, 23], 751, 2) [] (by decide +kernel)

def branch1 : Branch :=
  prove (1728, 1633, [71, 23], 71, 3) [] (by decide +kernel)

def branch2 : Branch :=
  prove (3072, 2921, [127, 23], 127, 1) [] (by decide +kernel)

def branch3 : Branch :=
  prove (1296, 1219, [53, 23], 53, 4) [] (by decide +kernel)

def branch4 : Branch :=
  prove (18672512431237890048, 17486008059456484159, [53951, 8191, 761, 31], 53951, 4) [] (by decide +kernel)

def branch5 : Branch :=
  prove (21972873465940672512, 20576712084497299583, [63487, 8191, 761, 281], 63487, 3) [] (by decide +kernel)

def branch6 : Branch :=
  prove (74107828272067837454256820728958550016, 69397763204853090808799347151050570613, [1048447, 131071, 24571, 7927, 281, 127], 1048447, 3) [] (by decide +kernel)

def branch7 : Branch :=
  prove (74098499207382098934069479133941858304, 69389225551157230419466256002176107519, [524221, 24571, 7927, 281, 127], 524221, 3) [] (by decide +kernel)

def branch8 : Branch :=
  prove (70683360807658403138979539976192, 66191007466140959732632500403979, [131071, 24571, 8191, 7927, 281, 127], 131071, 3) [branch6] (by decide +kernel)

def branch9 : Branch :=
  prove (141349464935432124050630227525632, 132366359896221689744337323384939, [262111, 24571, 7927, 281, 127], 262111, 3) [branch7] (by decide +kernel)

def branch10 : Branch :=
  prove (539271246396319604026638336, 505001163233216804118626549, [24571, 8191, 7927, 281, 127], 24571, 3) [branch8, branch9] (by decide +kernel)

def branch11 : Branch :=
  prove (2679025295859646464, 2509184641698857009, [7927, 6143, 281, 127], 7927, 3) [branch10] (by decide +kernel)

def branch12 : Branch :=
  prove (444286827552683745928544256, 416053808278951390107796777, [36857, 7933, 1123, 127], 36857, 4) [] (by decide +kernel)

def branch13 : Branch :=
  prove (587850127681623553134821376, 550497763473414071720078287, [48767, 7933, 6143, 1123], 48767, 4) [] (by decide +kernel)

def branch14 : Branch :=
  prove (20437462561395781606646088449908929706326062043802632192, 19138551111971132215204600952219412890151083334750969703, [1048573, 1048447, 589711, 131071, 3967, 1123, 127], 1048573, 4) [] (by decide +kernel)

def branch15 : Branch :=
  prove (31523978935780916521831891182035140608, 29520565687078559311649288600116874083, [524287, 131071, 36857, 8191, 3967, 1123, 127], 524287, 4) [branch14] (by decide +kernel)

def branch16 : Branch :=
  prove (15760065396910491163960267375003041792, 14758452894704328468445158251616450499, [262111, 131071, 36857, 3967, 1123, 127], 262111, 4) [] (by decide +kernel)

def branch17 : Branch :=
  prove (34571707368048798099626185349048303616, 32374626527284703337385109530304947939, [524287, 143743, 36857, 8191, 3967, 127], 524287, 4) [] (by decide +kernel)

def branch18 : Branch :=
  prove (65940298782441707801105852792832, 61749817423061611936563579738397, [143743, 36857, 8191, 3967, 127], 143743, 4) [branch17] (by decide +kernel)

def branch19 : Branch :=
  prove (58233563060985363946346152722432, 54532791670799344692007196891197, [126943, 36857, 8191, 1123, 127], 126943, 4) [] (by decide +kernel)

def branch20 : Branch :=
  prove (10099188293367989843589504354886877184, 9457370452856805656092039893013805797, [131071, 126943, 48767, 8191, 6143, 1123], 131071, 4) [] (by decide +kernel)

def branch21 : Branch :=
  prove (2997442914354703132856599769922547595870208, 2806943011290267743605438688998184840256667, [262111, 143743, 131071, 48767, 6143, 3967], 262111, 4) [] (by decide +kernel)

def branch22 : Branch :=
  prove (79556247584509625059786239246336, 74500921302134073214687220981179, [131071, 48767, 8191, 6143, 3967, 1123], 131071, 4) [branch21] (by decide +kernel)

def branch23 : Branch :=
  prove (458734269134306181830934528, 429584866206087335985498979, [36857, 8191, 3967, 1123, 127], 36857, 4) [branch15, branch16, branch18, branch19] (by decide +kernel)

def branch24 : Branch :=
  prove (606966000248028755644121088, 568401258113038530374279749, [48767, 8191, 6143, 3967, 1123], 48767, 4) [branch20, branch22] (by decide +kernel)

def branch25 : Branch :=
  prove (305822846089537454553956352, 286386025654550612705854937, [24571, 8191, 3967, 1123, 127], 24571, 3) [] (by decide +kernel)

def branch26 : Branch :=
  prove (335444300333925340840722432, 314125993138895183876744797, [26951, 8191, 6143, 3967, 127], 26951, 4) [] (by decide +kernel)

def branch27 : Branch :=
  prove (12054013444915181125632, 11288325373170670160561, [7933, 6143, 1123, 127], 7933, 3) [branch12, branch13] (by decide +kernel)

def branch28 : Branch :=
  prove (3208690142190354886221218990532462246887424, 3004760799632746116815245669655227739619041, [524287, 131071, 126943, 26947, 8191, 127], 524287, 3) [] (by decide +kernel)

def branch29 : Branch :=
  prove (367820353409774580280590336, 344449409856738324449831231, [26947, 8191, 3967, 127], 26947, 3) [branch28] (by decide +kernel)

def branch30 : Branch :=
  prove (2990773963143824081635625682638466847319808540672, 2800690127861711961001568190933777225571217091541, [1149943, 524287, 131071, 16381, 7933, 127], 1149943, 2) [] (by decide +kernel)

def branch31 : Branch :=
  prove (2045352077477793579660286393814598588862946082816, 1915355402784671935219766783192072439488911909997, [786431, 524287, 143743, 131071, 16381, 7933, 127], 786431, 3) [] (by decide +kernel)

def branch32 : Branch :=
  prove (2640914393006402419831551426128126726147420454912, 2473066205632560174353072610679441391200435128301, [1015423, 524287, 143743, 131071, 16381, 127], 1015423, 2) [] (by decide +kernel)

def branch33 : Branch :=
  prove (2600799659064984104996091707629647050047488, 2435503436137018931374483944798809354525587, [524287, 143743, 131071, 16381, 7933, 127], 524287, 2) [branch30, branch31, branch32] (by decide +kernel)

def branch34 : Branch :=
  prove (4960631673936813554756339469203275776, 4645363009452873962876218454393889901, [143743, 131071, 16381, 7933, 127], 143743, 2) [branch33] (by decide +kernel)

def branch35 : Branch :=
  prove (34510182504569328492015941320704, 32317142465740063605714493605907, [131071, 16381, 7933, 1123, 127], 131071, 2) [branch34] (by decide +kernel)

def branch36 : Branch :=
  prove (293925063840811776567410688, 275250676144932154069287359, [18287, 8191, 7933, 1123], 18287, 4) [] (by decide +kernel)

def branch37 : Branch :=
  prove (263291797672800662933471232, 246562111113366523530868717, [16381, 7933, 1123, 127], 16381, 2) [branch35] (by decide +kernel)

def branch38 : Branch :=
  prove (1666169863611088896, 1560551468603493803, [6737, 3967, 127], 6737, 3) [branch29] (by decide +kernel)

def branch39 : Branch :=
  prove (1519285788368437248, 1422957944430942917, [6143, 3967, 1123, 127], 6143, 3) [branch23, branch24, branch25, branch26, branch27] (by decide +kernel)

def branch40 : Branch :=
  prove (21134343519022513913856, 19793989588689606901717, [8191, 6737, 6143, 127, 31], 8191, 4) [] (by decide +kernel)

def branch41 : Branch :=
  prove (247279587950592, 231638929583419, [3967, 1123, 127], 3967, 2) [branch36, branch37, branch38, branch39] (by decide +kernel)

def branch42 : Branch :=
  prove (382884523278336, 358698750801851, [6143, 1123, 127, 31], 6143, 3) [branch40] (by decide +kernel)

def branch43 : Branch :=
  prove (1166835815666417664, 1092818633834569709, [4603, 3967, 281, 127], 4603, 4) [] (by decide +kernel)

def branch44 : Branch :=
  prove (12549257358235366588416, 11754409355834794343047, [6143, 6091, 3967, 281], 6143, 4) [] (by decide +kernel)

def branch45 : Branch :=
  prove (284919928455168, 266948969372647, [3371, 1523, 31], 3371, 4) [] (by decide +kernel)

def branch46 : Branch :=
  prove (42247913472, 39568924799, [761, 281, 31], 761, 3) [branch4, branch5] (by decide +kernel)

def branch47 : Branch :=
  prove (63870861312, 59847348809, [1151, 281, 127, 31], 1151, 4) [branch43] (by decide +kernel)

def branch48 : Branch :=
  prove (54999908352, 51527995369, [991, 281, 127], 991, 2) [branch11] (by decide +kernel)

def branch49 : Branch :=
  prove (62318444544, 58391461957, [1123, 127, 31], 1123, 2) [branch41, branch42] (by decide +kernel)

def branch50 : Branch :=
  prove (440539595610180021971926366804036439406280704, 412540598159888888643009247966234322057183113, [1048573, 144061, 131071, 6143, 383, 127, 31], 1048573, 4) [] (by decide +kernel)

def branch51 : Branch :=
  prove (420132099031808934774204173290617962496, 393430498553642797061348373423914521981, [524287, 144061, 131071, 6143, 383, 127, 31], 524287, 4) [branch50] (by decide +kernel)

def branch52 : Branch :=
  prove (801338384688966626690300318318592, 750410554817576627040816143493763, [144061, 131071, 6143, 383, 127, 31], 144061, 4) [branch51] (by decide +kernel)

def branch53 : Branch :=
  prove (42438163359017025404928, 39741650155794211764673, [72031, 6143, 383, 127, 31], 72031, 4) [branch52] (by decide +kernel)

def branch54 : Branch :=
  prove (27980248420791267360768, 26202200546276227053853, [47491, 6143, 2251, 127], 47491, 4) [] (by decide +kernel)

def branch55 : Branch :=
  prove (671981088305952535039107405888375226368, 629271782971387403761523710534651456157, [1568767, 253951, 131071, 16381, 2251, 127], 1568767, 3) [] (by decide +kernel)

def branch56 : Branch :=
  prove (1469463458573663865091905810468987469824, 1376068800997441194590524663021636812433, [3430523, 253951, 131071, 16381, 383], 3430523, 4) [] (by decide +kernel)

def branch57 : Branch :=
  prove (729250726758732951509667316336418862862958592, 682901819944928475791031771308621023215964201, [1048573, 786431, 131071, 16381, 2251, 383, 127, 31], 1048573, 4) [] (by decide +kernel)

def branch58 : Branch :=
  prove (690035663153893144714629621207030300672, 646179753524628261476446662486100603549, [780287, 524287, 131071, 16381, 2251, 383, 31], 780287, 4) [] (by decide +kernel)

def branch59 : Branch :=
  prove (695469014832270256090335366255904555008, 651267789600655820616239185358216379037, [786431, 524287, 131071, 16381, 2251, 383, 127, 31], 786431, 4) [branch57] (by decide +kernel)

def branch60 : Branch :=
  prove (884334583069191304639606941548544, 828130871749277203742272602883427, [524287, 131071, 16381, 2251, 383, 127, 31], 524287, 3) [branch58, branch59] (by decide +kernel)

def branch61 : Branch :=
  prove (428349563674139538184809612312576, 401125076554636478050292816291171, [253951, 131071, 16381, 2251, 383, 127], 253951, 3) [branch55, branch56] (by decide +kernel)

def branch62 : Branch :=
  prove (1261756365431473663736020992, 1181564903986804622161565597, [98047, 16381, 2251, 127, 31], 98047, 3) [] (by decide +kernel)

def branch63 : Branch :=
  prove (1034812175346271147473764352, 969057540600204203311248227, [48767, 27011, 8191, 383, 31], 48767, 5) [] (by decide +kernel)

def branch64 : Branch :=
  prove (38309350486682627997696, 35876403709607352682657, [48767, 8191, 2251, 383, 31], 48767, 4) [] (by decide +kernel)

def branch65 : Branch :=
  prove (21219081679508512702464, 19871173961904652804381, [27011, 8191, 383, 127, 31], 27011, 4) [branch63] (by decide +kernel)

def branch66 : Branch :=
  prove (12868761886336015663104, 12051005170854841271651, [16381, 2251, 383, 127, 31], 16381, 3) [branch60, branch61, branch62] (by decide +kernel)

def branch67 : Branch :=
  prove (37306997894388356481024, 34937689186805888946461, [47491, 8191, 2251, 127], 47491, 3) [] (by decide +kernel)

def branch68 : Branch :=
  prove (28882837079526469533696, 27048367445016784630657, [36767, 8191, 2251, 127, 31], 36767, 4) [] (by decide +kernel)

def branch69 : Branch :=
  prove (589157087947259904, 551729812938793183, [6143, 2251, 383, 127, 31], 6143, 4) [branch53, branch54] (by decide +kernel)

def branch70 : Branch :=
  prove (673027703782654426930687574733225984, 630256145514808289312855518266839807, [131071, 36857, 16381, 3967, 563, 383, 127], 131071, 5) [] (by decide +kernel)

def branch71 : Branch :=
  prove (139312873260055581513744384, 130463941066643552714020681, [16381, 6143, 3967, 563, 383, 127], 16381, 4) [branch70] (by decide +kernel)

def branch72 : Branch :=
  prove (42980195995756432176979439030968894631525867348557824, 40248490421025679369728611523611604029725551494292673, [1048573, 144103, 131071, 24571, 3967, 383, 127], 1048573, 4) [] (by decide +kernel)

def branch73 : Branch :=
  prove (40989187215929855381670191165305352442007781376, 38384061406335733773164683358823471546306791701, [524287, 144103, 131071, 24571, 3967, 383, 127], 524287, 4) [branch72] (by decide +kernel)

def branch74 : Branch :=
  prove (525442993775865093301509797210750976, 492051951588636957351300232243469053, [126943, 24571, 18013, 383, 127], 126943, 4) [] (by decide +kernel)

def branch75 : Branch :=
  prove (9351101299898909196288, 8757765658164917974477, [9007, 6143, 3967, 383, 127], 9007, 4) [branch73, branch74] (by decide +kernel)

def branch76 : Branch :=
  prove (328510916647470984365434117944989173661420224512, 307632053982014908439478060756095760293445427879, [1048447, 380777, 131071, 9007, 383, 127], 1048447, 4) [] (by decide +kernel)

def branch77 : Branch :=
  prove (1560206773777816995349856194586639428593233980677382492436368982016, 1461044192371192783011629317586221488605219135822322148081167796487, [2096893, 1568767, 1048573, 131071, 63463, 9007, 127], 2096893, 3) [] (by decide +kernel)

def branch78 : Branch :=
  prove (474293267688680556251014645688157537705999000139726848, 444148947485985400515471066847099964231000476779400877, [1048573, 1048447, 131071, 63463, 9007, 383, 127], 1048573, 3) [branch77] (by decide +kernel)

def branch79 : Branch :=
  prove (339283044318617880841179150572730641083759853568, 317719674988634348437020069194028866449782740977, [786431, 524287, 131071, 63463, 9007, 8191, 383, 127], 786431, 4) [] (by decide +kernel)

def branch80 : Branch :=
  prove (431420700478385773774692726863518576410624, 404001972186541919681472461276359739697167, [524287, 131071, 63463, 9007, 8191, 383, 127], 524287, 3) [branch78, branch79] (by decide +kernel)

def branch81 : Branch :=
  prove (822869683224460170316110089995419648, 770574079056970551780746921583712241, [131071, 63463, 9007, 8191, 383, 127], 131071, 3) [branch76, branch80] (by decide +kernel)

def branch82 : Branch :=
  prove (333218622163714213312517384894898065375232, 312042217165801105979464029140529991592519, [262111, 131071, 98047, 9007, 7933, 127], 262111, 3) [] (by decide +kernel)

def branch83 : Branch :=
  prove (9699122259364322355460322623488, 9082836464513244178625210711399, [98047, 9007, 8191, 7933, 127], 98047, 3) [branch82] (by decide +kernel)

def branch84 : Branch :=
  prove (6277997461124116289643173904384, 5879058518337164985242707552271, [63463, 9007, 8191, 383, 127], 63463, 3) [branch81] (by decide +kernel)

def branch85 : Branch :=
  prove (98922183617863927417798656, 92637576514459842510481817, [9007, 8191, 7933, 383, 127], 9007, 3) [branch83, branch84] (by decide +kernel)

def branch86 : Branch :=
  prove (3609122017791228452369848943469553975809341936784245784576, 3379736966766244376756298450996564639547596814989238968307, [2031103, 524287, 144103, 131071, 48767, 16381, 383], 2031103, 4) [] (by decide +kernel)

def branch87 : Branch :=
  prove (179437629653923755686529668927717376, 168035959408823464125275235859928299, [48767, 18013, 16381, 3967, 383], 48767, 4) [branch86] (by decide +kernel)

def branch88 : Branch :=
  prove (1384118013602562048, 1296491183978631107, [8191, 3967, 563, 383, 127], 8191, 3) [branch87] (by decide +kernel)

def branch89 : Branch :=
  prove (666320227382155729084430627583203809297278494048256, 623973150307032359788319737111213717026983862457429, [524287, 144103, 131071, 24571, 8191, 7873, 383], 524287, 4) [] (by decide +kernel)

def branch90 : Branch :=
  prove (8819359453676989228808033780469835235328, 8258930106626881043623196511058071186589, [131071, 24571, 18013, 8191, 7873, 383], 131071, 4) [branch89] (by decide +kernel)

def branch91 : Branch :=
  prove (67286372785011209326233167880781824, 63011116926145989910988674161775459, [24571, 18013, 8191, 7873, 383], 24571, 4) [branch90] (by decide +kernel)

def branch92 : Branch :=
  prove (2059956887431938048, 1929706271553584509, [7873, 6143, 563, 383], 7873, 4) [branch91] (by decide +kernel)

def branch93 : Branch :=
  prove (168959718457344, 158282405564477, [3967, 563, 383, 127], 3967, 3) [branch71, branch75, branch85, branch88] (by decide +kernel)

def branch94 : Branch :=
  prove (97850159529984, 91649782097707, [2297, 563, 127, 31], 2297, 4) [] (by decide +kernel)

def branch95 : Branch :=
  prove (95891453116416, 89814392469281, [2251, 383, 127, 31], 2251, 3) [branch64, branch65, branch66, branch67, branch68, branch69] (by decide +kernel)

def branch96 : Branch :=
  prove (521495069740498944, 488471650183088263, [6091, 743, 383, 47], 6091, 4) [] (by decide +kernel)

def branch97 : Branch :=
  prove (381619340266438656, 357431972560503101, [4457, 1523, 383, 47], 4457, 5) [] (by decide +kernel)

def branch98 : Branch :=
  prove (525946439344324608, 492641823522362699, [6143, 1523, 743, 383, 47], 6143, 5) [] (by decide +kernel)

def branch99 : Branch :=
  prove (7421727472446444974535455441204281344, 6950048758759260818185821312744463157, [195967, 131071, 47533, 127, 47], 195967, 3) [] (by decide +kernel)

def branch100 : Branch :=
  prove (288941495502892269897252864, 270581621095218593718392501, [47533, 1531, 127, 47], 47533, 3) [branch99] (by decide +kernel)

def branch101 : Branch :=
  prove (297804134886138302831788032, 278881286665597671614620727, [48991, 23767, 127, 47], 48991, 3) [] (by decide +kernel)

def branch102 : Branch :=
  prove (4698609499423673155584, 4400089396510061126461, [18371, 2971, 127, 47], 18371, 4) [] (by decide +kernel)

def branch103 : Branch :=
  prove (4615747019682040774656, 4322487253759570690177, [18047, 2971, 1531, 127], 18047, 4) [] (by decide +kernel)

def branch104 : Branch :=
  prove (2196366598231394377767242093937922022572032, 2056776299793548478687359439644223547390879, [570463, 524287, 131071, 8191, 1531, 127, 47], 570463, 4) [] (by decide +kernel)

def branch105 : Branch :=
  prove (1924835298173402449153879389096640512, 1802501919486507177655297505402804449, [262111, 131071, 17827, 1531, 127, 47], 262111, 4) [] (by decide +kernel)

def branch106 : Branch :=
  prove (7343560379430939633263182872576, 6876864837746249404470997040959, [131071, 17827, 8191, 1531, 127, 47], 131071, 4) [branch104, branch105] (by decide +kernel)

def branch107 : Branch :=
  prove (56026919398734585825067008, 52466715274517241834356929, [17827, 8191, 1531, 127, 47], 17827, 4) [branch106] (by decide +kernel)

def branch108 : Branch :=
  prove (51482667354165917937303552, 48210986868899250490189087, [16381, 4457, 1531, 127, 47], 16381, 4) [] (by decide +kernel)

def branch109 : Branch :=
  prove (494201467686956298495841611344546862465024, 462792239787281348617173069793455706169047, [770047, 524287, 23773, 8191, 6143, 1531, 127], 770047, 4) [] (by decide +kernel)

def branch110 : Branch :=
  prove (672873042191465931013869454541752551604224, 630108467961378679630761828181577559247447, [1048447, 524287, 23773, 6143, 1531, 127, 47], 1048447, 4) [] (by decide +kernel)

def branch111 : Branch :=
  prove (481256718331349108710560871326154752, 450671076332671823369222609721668143, [380383, 24571, 8191, 1531, 127, 47], 380383, 4) [] (by decide +kernel)

def branch112 : Branch :=
  prove (48746216156723551712147815997314519007232, 45648372137197299982331444175033020937899, [195967, 131071, 36857, 11887, 8191, 127, 47], 195967, 5) [] (by decide +kernel)

def branch113 : Branch :=
  prove (1265186543943354895869860118528, 1184782380739075677328436364721, [24571, 11887, 8191, 1531, 127, 47], 24571, 4) [branch111] (by decide +kernel)

def branch114 : Branch :=
  prove (1224098359747245616734903730176, 1146303835306257216927634923223, [23773, 8191, 6143, 1531, 127, 47], 23773, 4) [branch109, branch110] (by decide +kernel)

def branch115 : Branch :=
  prove (1897779815915032343804790177792, 1777197680472919793223482116907, [36857, 11887, 8191, 1531, 127, 47], 36857, 5) [branch112] (by decide +kernel)

def branch116 : Branch :=
  prove (8621157553496532020595437628272277802539024384, 8073221815614109765333956622978612363569732541, [770047, 131071, 48991, 24571, 16381, 743, 127], 770047, 4) [] (by decide +kernel)

def branch117 : Branch :=
  prove (85415730307319895271166660013195264, 79987668670298910882266832202357693, [48991, 24571, 16381, 743, 127, 47], 48991, 4) [branch116] (by decide +kernel)

def branch118 : Branch :=
  prove (1303552778172104864345087803392, 1220721798586087315959072249323, [18371, 16381, 6143, 743, 127, 47], 18371, 5) [] (by decide +kernel)

def branch119 : Branch :=
  prove (1743462816527594204587823726592, 1632701285344224671516540429923, [24571, 16381, 1531, 743, 127, 47], 24571, 4) [branch117] (by decide +kernel)

def branch120 : Branch :=
  prove (51488952626703357311975424, 48218728612554461655139651, [11887, 8191, 6143, 1531, 127, 47], 11887, 4) [branch113, branch114, branch115] (by decide +kernel)

def branch121 : Branch :=
  prove (70953231992820861329473536, 66448304315828605735075513, [16381, 6143, 1531, 743, 127, 47], 16381, 4) [branch118, branch119] (by decide +kernel)

def branch122 : Branch :=
  prove (528707313041670144, 495229567835021203, [6143, 1531, 743, 127, 47], 6143, 4) [branch120, branch121] (by decide +kernel)

def branch123 : Branch :=
  prove (255748394264297472, 239512786266945791, [2971, 1531, 127, 47], 2971, 3) [branch100, branch101, branch102, branch103] (by decide +kernel)

def branch124 : Branch :=
  prove (383622591396446208, 359309487846441397, [4457, 1531, 127, 47], 4457, 4) [branch107, branch108] (by decide +kernel)

def branch125 : Branch :=
  prove (2530784999507723418598216040448, 2369946605711268567022314222491, [131071, 8191, 6143, 2971, 2297, 127, 47], 131071, 5) [] (by decide +kernel)

def branch126 : Branch :=
  prove (686290115135332508781640679424, 642687000981435025166490073063, [23767, 9187, 8191, 127, 47], 23767, 4) [] (by decide +kernel)

def branch127 : Branch :=
  prove (3142636268719687335936, 2943414556905247669147, [8191, 2971, 2297, 127, 47], 8191, 4) [branch126] (by decide +kernel)

def branch128 : Branch :=
  prove (129078933848064, 120951666249727, [2297, 743, 127, 47], 2297, 4) [branch125, branch127] (by decide +kernel)

def branch129 : Branch :=
  prove (86052622565376, 80616892045421, [1531, 743, 127, 47], 1531, 3) [branch122, branch123, branch124] (by decide +kernel)

def branch130 : Branch :=
  prove (85603261612032, 80195641139893, [1523, 743, 383, 47], 1523, 4) [branch96, branch97, branch98] (by decide +kernel)

def branch131 : Branch :=
  prove (1029978443715969024, 964535247859374479, [18287, 991, 751, 383], 18287, 4) [] (by decide +kernel)

def branch132 : Branch :=
  prove (711497489279521698735005025204726398976, 666277315812038595970488433597044210481, [1048573, 131071, 24571, 1151, 751, 383, 127, 31], 1048573, 5) [] (by decide +kernel)

def branch133 : Branch :=
  prove (28645730229738651582484152293642993664, 26825119181281137553582595887612153289, [524287, 131071, 47491, 16381, 1151, 751, 127], 524287, 4) [] (by decide +kernel)

def branch134 : Branch :=
  prove (428050038000654649651101696, 400848888316770544108914109, [48767, 16381, 1151, 751, 383, 31], 48767, 5) [] (by decide +kernel)

def branch135 : Branch :=
  prove (557251493040222326054977536, 521842503589862233351295549, [63487, 16381, 1151, 751, 383, 127], 63487, 4) [] (by decide +kernel)

def branch136 : Branch :=
  prove (8777272760840195407872, 8219674950617641932227, [16381, 1151, 751, 383, 127, 31], 16381, 4) [branch133, branch134, branch135] (by decide +kernel)

def branch137 : Branch :=
  prove (401840713626550272, 376320452827443391, [6143, 1151, 751, 383, 127, 31], 6143, 5) [branch132] (by decide +kernel)

def branch138 : Branch :=
  prove (5022563561181948195693064617984, 4703379219515862302789658421757, [131071, 9011, 8191, 6143, 1487, 383, 127], 131071, 5) [] (by decide +kernel)

def branch139 : Branch :=
  prove (3976969099668760688746962868001331562576516736876544, 3724203463384616435386933115435447114229280956735799, [6291437, 4194271, 6091, 3967, 751, 383], 6291437, 4) [] (by decide +kernel)

def branch140 : Branch :=
  prove (632124023103900998268911315346560128634585088, 591947986347891020030389419052506941455391027, [4194271, 1048573, 6091, 3967, 751, 383], 4194271, 3) [branch139] (by decide +kernel)

def branch141 : Branch :=
  prove (47270092370821637585948281170621018200632131629306804699136, 44265730296882469892656605967666598984305188513832363050257, [16777183, 6152191, 2031103, 1568767, 131071, 6091], 16777183, 3) [] (by decide +kernel)

def branch142 : Branch :=
  prove (225478606062193453291648037308782870528, 211147932961373768922064384617385073423, [1568767, 524287, 131071, 6091, 3967, 751], 1568767, 3) [branch141] (by decide +kernel)

def branch143 : Branch :=
  prove (150711261240067644222623452972663701504, 141132508211293695622049557373023093037, [1048573, 131071, 6091, 3967, 751, 383], 1048573, 3) [branch140] (by decide +kernel)

def branch144 : Branch :=
  prove (291930035981958690994767546998675472384, 273375969842331682256773464631474702607, [2031103, 524287, 131071, 6091, 751, 383], 2031103, 3) [] (by decide +kernel)

def branch145 : Branch :=
  prove (274142710076437661579476992, 256719761066004112225839887, [131071, 6091, 3967, 751, 383], 131071, 3) [branch142, branch143, branch144] (by decide +kernel)

def branch146 : Branch :=
  prove (178837187107335317121150419231251898849820672, 167470907806603431953979685215999102748246349, [1568767, 786431, 524287, 131071, 6143, 3967, 1523, 751], 1568767, 5) [] (by decide +kernel)

def branch147 : Branch :=
  prove (177323252904793828568877411804764767260770304, 166053210377290359991420006402039762611164017, [1166617, 1048573, 131071, 6143, 3967, 751], 1166617, 4) [] (by decide +kernel)

def branch148 : Branch :=
  prove (238449128003294655882508824278501801280405504, 223294188824567674028974367065891129884296167, [1568767, 1048573, 131071, 6143, 3967, 1523, 751], 1568767, 4) [] (by decide +kernel)

def branch149 : Branch :=
  prove (151997700108170651034766660384774422528, 142337382686254666262723761441878322201, [1048573, 131071, 6143, 3967, 1523, 751, 383], 1048573, 4) [branch147, branch148] (by decide +kernel)

def branch150 : Branch :=
  prove (113998492515996831348644553707910856704, 106753206694559123154668402137474272947, [786431, 524287, 131071, 6143, 3967, 1523, 751, 383], 786431, 5) [branch146] (by decide +kernel)

def branch151 : Branch :=
  prove (267775147128995782210879488, 250757170365618057729348883, [126943, 6143, 1523, 751, 383], 126943, 4) [] (by decide +kernel)

def branch152 : Branch :=
  prove (9762228331041712545352868954112, 9141871552931395165068484608367, [98047, 36551, 7933, 751], 98047, 4) [] (by decide +kernel)

def branch153 : Branch :=
  prove (20229893943135365828009768376069023632992031997952, 18944139754082190263569923975542704546178073851653, [4194271, 1048447, 524287, 23801, 1523, 751, 383], 4194271, 4) [] (by decide +kernel)

def branch154 : Branch :=
  prove (4823799010632903781239354733971201073348608, 4517213222070592223716596422533956283488337, [1048573, 131071, 23801, 8191, 1523, 751, 383], 1048573, 4) [] (by decide +kernel)

def branch155 : Branch :=
  prove (4600341998402500711670663905428897792, 4307962556799185391686221581648541669, [524287, 131071, 23801, 8191, 1523, 751, 383], 524287, 4) [branch153, branch154] (by decide +kernel)

def branch156 : Branch :=
  prove (346292861672892482983479201299295092342784, 324284691063122869396319929160056027461829, [262111, 131071, 98047, 36551, 3967, 751], 262111, 4) [] (by decide +kernel)

def branch157 : Branch :=
  prove (576653487547287342781486877272806682963501824883574572056576, 540003008152323299309181640566086308592307951779129243660533, [4194271, 1048573, 146203, 126943, 8191, 751, 383], 4194271, 4) [] (by decide +kernel)

def branch158 : Branch :=
  prove (137469433318328975528207828963607620116590971653718016, 128732292120542257591342423548062183051967134468640697, [1048447, 524287, 146203, 131071, 126943, 751, 383], 1048447, 4) [] (by decide +kernel)

def branch159 : Branch :=
  prove (235034828009789784736351526154236344066526674944, 220097601141552956297895194020304992762639954321, [524221, 131071, 126943, 36551, 751, 383], 524221, 4) [] (by decide +kernel)

def branch160 : Branch :=
  prove (1710527554581789205047466095695364096, 1601827138413294289860192124590636091, [131071, 126943, 36551, 8191, 751, 383], 131071, 4) [branch157, branch158, branch159] (by decide +kernel)

def branch161 : Branch :=
  prove (10079679164090459940954210041856, 9439186926769325324224878031909, [98047, 36551, 8191, 3967, 751], 98047, 4) [branch156] (by decide +kernel)

def branch162 : Branch :=
  prove (66943786782248945552719872, 62689703788212068765415397, [23801, 8191, 1523, 751, 383], 23801, 4) [branch155] (by decide +kernel)

def branch163 : Branch :=
  prove (2062703496615180632064, 1931620115721508348469, [6007, 3967, 1523, 383], 6007, 3) [] (by decide +kernel)

def branch164 : Branch :=
  prove (2091542893039227764736, 1958631284311587706097, [6091, 3967, 751, 383], 6091, 3) [branch145] (by decide +kernel)

def branch165 : Branch :=
  prove (2109395852730304561152, 1975352483914970165581, [6143, 3967, 1523, 751, 383], 6143, 4) [branch149, branch150, branch151] (by decide +kernel)

def branch166 : Branch :=
  prove (2812527803640406081536, 2633910499063571646797, [8191, 3967, 1523, 751, 383], 8191, 3) [branch160, branch161, branch162] (by decide +kernel)

def branch167 : Branch :=
  prove (2723949657480832745472, 2550947624108327905511, [7933, 1523, 751, 383], 7933, 3) [branch152] (by decide +kernel)

def branch168 : Branch :=
  prove (84877917466169143185572088830212341497856, 79483454765451825156949803814562589814843, [262111, 131071, 63487, 9137, 6007, 383], 262111, 4) [] (by decide +kernel)

def branch169 : Branch :=
  prove (323823088855791200653049417158361088, 303243491366069433014828846612933413, [131071, 63487, 9137, 8191, 6007, 383], 131071, 4) [branch168] (by decide +kernel)

def branch170 : Branch :=
  prove (127000824864530462566520757014171951824896, 118929863346335911005736752963405652490203, [253951, 131071, 98047, 9137, 8191, 6007], 253951, 4) [] (by decide +kernel)

def branch171 : Branch :=
  prove (73110290876210612176808225607263679676416, 68463899147726109233039687390375449370923, [146191, 131071, 98047, 8191, 6007, 31], 146191, 4) [] (by decide +kernel)

def branch172 : Branch :=
  prove (500097754160354959073056156337307648, 468318153290736839019089324174370853, [131071, 98047, 9137, 8191, 6007, 31], 131071, 4) [branch170, branch171] (by decide +kernel)

def branch173 : Branch :=
  prove (107500045029388988416959940736659495059456, 100668403402758166897504590777976454246003, [146191, 144167, 131071, 8191, 383, 31], 146191, 5) [] (by decide +kernel)

def branch174 : Branch :=
  prove (189361380024023308823482401572860496707584, 177327971814172724977201359067317059606059, [253951, 146191, 131071, 8191, 6007, 383], 253951, 4) [] (by decide +kernel)

def branch175 : Branch :=
  prove (5100540084044090232060380184576, 4776465912172089294104759188699, [131071, 9137, 8191, 6007, 383, 31], 131071, 4) [branch173, branch174] (by decide +kernel)

def branch176 : Branch :=
  prove (3815443070681419060310792208384, 3573011217513689824744522618843, [98047, 9137, 8191, 6007, 31], 98047, 4) [branch172] (by decide +kernel)

def branch177 : Branch :=
  prove (1848105237361312357338039975936, 1730658518169272323140352317679, [47491, 9137, 8191, 6007], 47491, 4) [] (by decide +kernel)

def branch178 : Branch :=
  prove (38914032623627397400363008, 36441820938057154474328869, [9137, 8191, 6007, 383, 31], 9137, 4) [branch169, branch175, branch176, branch177] (by decide +kernel)

def branch179 : Branch :=
  prove (541447987522389160010710716809769874407278247936, 507035255469315675880856103504878231669496594509, [1048573, 194911, 131071, 11903, 6143, 751, 383], 1048573, 5) [] (by decide +kernel)

def branch180 : Branch :=
  prove (323823088855791200653049417158361088, 303243723414973550275787821982418307, [131071, 63487, 9011, 8191, 6091, 383], 131071, 4) [] (by decide +kernel)

def branch181 : Branch :=
  prove (24753984775995361519765693791146283474094129152, 23180756333132766990047998985544646640823743587, [253951, 194911, 131071, 98047, 9011, 8191], 253951, 4) [] (by decide +kernel)

def branch182 : Branch :=
  prove (33288440206891808604235888662498638636727140352, 31172849265735452019272750445588462814684405987, [262111, 253951, 131071, 98047, 9011, 6091], 262111, 4) [] (by decide +kernel)

def branch183 : Branch :=
  prove (97475053458903105782847521544017308286976, 91280429425884391044130556625272775617437, [194911, 131071, 98047, 9011, 8191, 31], 194911, 4) [branch181] (by decide +kernel)

def branch184 : Branch :=
  prove (500097754160354959073056156337307648, 468318511658574380328101321245454467, [131071, 98047, 9011, 8191, 6091, 31], 131071, 4) [branch182, branch183] (by decide +kernel)

def branch185 : Branch :=
  prove (551531600367855564973153030118572032, 516484430774560224374615480000328791, [131071, 108131, 8191, 6091, 383, 31], 131071, 5) [] (by decide +kernel)

def branch186 : Branch :=
  prove (2844304472526173730787332980736, 2663571172407986210310254780681, [73091, 9011, 8191, 383, 31], 73091, 5) [] (by decide +kernel)

def branch187 : Branch :=
  prove (5100540084044090232060380184576, 4776469567233820314013700788861, [131071, 9011, 8191, 6091, 383, 31], 131071, 4) [] (by decide +kernel)

def branch188 : Branch :=
  prove (1848105237361312357338039975936, 1730659842509032207985173411081, [47491, 9011, 8191, 6091], 47491, 4) [] (by decide +kernel)

def branch189 : Branch :=
  prove (3815443070681419060310792208384, 3573013951664169651014345822077, [98047, 9011, 8191, 6091, 31], 98047, 4) [branch184] (by decide +kernel)

def branch190 : Branch :=
  prove (4318024037242276675584, 4044151462010641517681, [8191, 6091, 751, 383, 31], 8191, 3) [branch180, branch185, branch186, branch187, branch188, branch189] (by decide +kernel)

def branch191 : Branch :=
  prove (86799255145163651087242828524105297297408, 81282980293685793564032403001974028505507, [262111, 131071, 63487, 9137, 6143, 751, 383], 262111, 5) [] (by decide +kernel)

def branch192 : Branch :=
  prove (18986784985407850746400863285261457195140120576, 17780109860677133114325460551214098080647332077, [253951, 146191, 131071, 98047, 8191, 6143, 751], 253951, 5) [] (by decide +kernel)

def branch193 : Branch :=
  prove (3901811289325339331982274854912, 3653905095586248808624205501507, [98047, 9137, 8191, 6143, 751, 31], 98047, 5) [branch192] (by decide +kernel)

def branch194 : Branch :=
  prove (1889939843266961238928914382848, 1769841064943206239562374610871, [47491, 9137, 8191, 6143, 751], 47491, 5) [] (by decide +kernel)

def branch195 : Branch :=
  prove (2132831297426961234515730782494315365191909376, 1997277336704424972358984479104429632715442773, [253951, 131071, 36551, 24571, 16381, 751, 383], 253951, 5) [] (by decide +kernel)

def branch196 : Branch :=
  prove (64075933391617708224074097365090304, 60004225412663253571082993446333013, [36551, 24571, 16381, 751, 383, 31], 36551, 5) [branch195] (by decide +kernel)

def branch197 : Branch :=
  prove (39246194425404912939565056, 36752959666216513325776343, [9011, 8191, 6143, 1523, 383, 31], 9011, 5) [] (by decide +kernel)

def branch198 : Branch :=
  prove (39794909527224821842182144, 37266872985264707830165181, [9137, 8191, 6143, 751, 383, 31], 9137, 5) [branch191, branch193, branch194] (by decide +kernel)

def branch199 : Branch :=
  prove (531601777401790464, 497946176938485043, [6143, 1523, 751, 383, 31], 6143, 4) [branch196, branch197, branch198] (by decide +kernel)

def branch200 : Branch :=
  prove (527102543608676352, 493731102674965391, [6091, 751, 383, 31], 6091, 3) [branch179, branch190] (by decide +kernel)

def branch201 : Branch :=
  prove (519834550558261248, 486922136556972107, [6007, 1523, 383, 31], 6007, 3) [branch178] (by decide +kernel)

def branch202 : Branch :=
  prove (343326147905323008, 321561530834278067, [3967, 1523, 751, 383], 3967, 3) [branch163, branch164, branch165, branch166, branch167] (by decide +kernel)

def branch203 : Branch :=
  prove (108531017882751516338580058325970321408, 101633171510004935293440869318900582003, [786431, 524287, 126943, 6007, 1531, 127], 786431, 3) [] (by decide +kernel)

def branch204 : Branch :=
  prove (116585478600569196984221436870543523933323264, 109175641160697106371516319997373826046471111, [1048573, 780287, 131071, 6007, 3967, 1531], 1048573, 3) [] (by decide +kernel)

def branch205 : Branch :=
  prove (873771328741854759882509357802686162243801933131861059447439157167417982976, 818236709485775677208042594071911015463586261079268366782511687827305841599, [1073733343, 49209343, 1048573, 786431, 3967, 1531, 127], 1073733343, 3) [] (by decide +kernel)

def branch206 : Branch :=
  prove (423129667535575219665898256194640045721423531471809274904766722268354052096, 396236652678031720870844879695009249818034078967350454081186941151778236639, [519962623, 49209343, 33554167, 1048573, 786431, 1531, 127], 519962623, 3) [] (by decide +kernel)

def branch207 : Branch :=
  prove (813769390346747730209735721686488076730345009320918564532759035904, 762048337997617418879058312033727181613271611962289939600498824993, [49209343, 33554167, 1048573, 786431, 3967, 1531, 127], 49209343, 3) [branch205, branch206] (by decide +kernel)

def branch208 : Branch :=
  prove (12012148907957181859831327443725993060296685968919233560576, 11248688268362132125970113072650654921409108980451888538791, [24373247, 4194271, 1048573, 786431, 6007, 1531, 127], 24373247, 4) [] (by decide +kernel)

def branch209 : Branch :=
  prove (492841532977352130492880039776643353413409897971712, 461517838323393355262436435845033487799516780856153, [4194271, 1048573, 786431, 6007, 3967, 1531, 127], 4194271, 3) [branch207, branch208] (by decide +kernel)

def branch210 : Branch :=
  prove (48637075563801233160019060407141630031456988550748877699546087424, 45545836317900518829422933882235074541540698247945367211561551883, [16248823, 4194271, 3135487, 786431, 524287, 6007, 127], 16248823, 3) [] (by decide +kernel)

def branch211 : Branch :=
  prove (227606041214848107992485846478425311481430016, 213140156839801368015884505622487729026401773, [2031103, 786431, 524287, 131071, 6007, 1531, 127], 2031103, 3) [branch210] (by decide +kernel)

def branch212 : Branch :=
  prove (129244027877891913099716014601326649174654976, 121029661179214953250300099683845115121437613, [1153343, 786431, 524287, 131071, 3967, 1531, 127], 1153343, 4) [] (by decide +kernel)

def branch213 : Branch :=
  prove (540323100723900947946400262164033726386142200201216, 505981768083781944015729172626735697641742578074873, [3135487, 1153343, 1048573, 131071, 3967, 127], 3135487, 3) [] (by decide +kernel)

def branch214 : Branch :=
  prove (111184788675447986488527692724160167936, 104118302836995713575989768950157810707, [780287, 524287, 131071, 6007, 3967, 1531], 780287, 3) [branch204] (by decide +kernel)

def branch215 : Branch :=
  prove (112060259452420017878201139123563003904, 104938133043868955939646835055872463891, [786431, 524287, 131071, 6007, 3967, 1531, 127], 786431, 3) [branch209, branch211, branch212] (by decide +kernel)

def branch216 : Branch :=
  prove (149413394285916478254466859506417532928, 139917288331981830238766402615158045753, [1048573, 131071, 6007, 3967, 1531, 127], 1048573, 2) [branch213] (by decide +kernel)

def branch217 : Branch :=
  prove (142491988439458233996329166569472, 133435906066608457626475603143661, [524287, 131071, 6007, 3967, 1531, 127], 524287, 2) [branch214, branch215, branch216] (by decide +kernel)

def branch218 : Branch :=
  prove (263222361979694484855717888, 246493666282274622378346099, [126943, 6007, 1531, 127], 126943, 2) [branch203] (by decide +kernel)

def branch219 : Branch :=
  prove (298936865719440024677646336, 279938652678105019452975131, [144167, 3967, 1531, 127], 144167, 3) [] (by decide +kernel)

def branch220 : Branch :=
  prove (1444145853648647820733513353372213885167908253628207139506880512, 1352359721861908350203824971698400707810893851408332466738493829, [2079833983, 196870111, 131071, 6143, 1531, 127], 2079833983, 3) [] (by decide +kernel)

def branch221 : Branch :=
  prove (3526976768791072189073502296082854530686910464, 3302811372221232493236385131470663806897285733, [16248703, 6152191, 131071, 6143, 1531, 127], 16248703, 3) [branch220] (by decide +kernel)

def branch222 : Branch :=
  prove (10580930306373216567220506888248563592060731392, 9908434523196006208748327719290491750307557221, [48746111, 6152191, 131071, 6143, 1531, 127], 48746111, 4) [] (by decide +kernel)

def branch223 : Branch :=
  prove (10683256823025646944873043001800154842134478848, 10004257440621910573978680180846184807728342797, [49217527, 131071, 126943, 6143, 1531, 127], 49217527, 3) [] (by decide +kernel)

def branch224 : Branch :=
  prove (5461655903057859091397814667644401126681346048, 5114527484459900313172274066731600129433728997, [25161727, 6152191, 131071, 126943, 1531, 127], 25161727, 3) [] (by decide +kernel)

def branch225 : Branch :=
  prove (217062035765503032677160116651940642816, 203266154364519586162439250164807850011, [6152191, 131071, 126943, 6143, 1531, 127], 6152191, 3) [branch221, branch222, branch223, branch224] (by decide +kernel)

def branch226 : Branch :=
  prove (52750821240095124427032873664512, 49398253217409600899580719318117, [195967, 126943, 6143, 751, 127], 195967, 3) [] (by decide +kernel)

def branch227 : Branch :=
  prove (51347312596102962549774599847936, 48083937581228133310188557012603, [190753, 126943, 6143, 1531], 190753, 3) [] (by decide +kernel)

def branch228 : Branch :=
  prove (56456967254464276787198637700703153433870336, 52868734727483667840454367573308405227041051, [2031103, 524287, 190753, 131071, 6143, 1531], 2031103, 3) [] (by decide +kernel)

def branch229 : Branch :=
  prove (27796197168861996622131923181040041984, 26029568528766718300575779550967334117, [524287, 190753, 131071, 6143, 3967, 1531], 524287, 3) [branch228] (by decide +kernel)

def branch230 : Branch :=
  prove (242156103203093193591100203850178931652741149229056, 226765372614463251207617183585922556104440337080347, [4194271, 2031103, 524287, 195071, 6143, 1531, 751], 4194271, 4) [] (by decide +kernel)

def branch231 : Branch :=
  prove (57734954529199153891569312588735049050882048, 54065503305452425751129858701529432910853957, [2031103, 524287, 195071, 131071, 6143, 1531, 751], 2031103, 4) [branch230] (by decide +kernel)

def branch232 : Branch :=
  prove (29806141000411831985313603034812725160050688, 27911744011755271114827504724397936518055887, [1048573, 195071, 131071, 6143, 3967, 1531, 751], 1048573, 4) [] (by decide +kernel)

def branch233 : Branch :=
  prove (28425405360434105733418531295657459712, 26618789547084724778177108054849721019, [524287, 195071, 131071, 6143, 3967, 1531, 751], 524287, 4) [branch231, branch232] (by decide +kernel)

def branch234 : Branch :=
  prove (38882154126464015781528023354646505636435702937214709102981152768, 36410907249466580341369549674706364836407697394315820344256190067, [33554167, 6152191, 1572607, 524287, 195967, 3967, 127], 33554167, 3) [] (by decide +kernel)

def branch235 : Branch :=
  prove (188353616000489676186835918431495111094152229552128, 176382392269844043414725765715411128904887397459611, [4194271, 1572607, 524287, 195967, 3967, 751, 127], 4194271, 3) [branch234] (by decide +kernel)

def branch236 : Branch :=
  prove (1122481707049305822181978458474841597321404504026998898688, 1051139837272373103571938473044397723037970032871174113379, [6152191, 3145721, 2031103, 195967, 131071, 6143, 127], 6152191, 4) [] (by decide +kernel)

def branch237 : Branch :=
  prove (24318537781900616580009530203570815015728494275374438849773043712, 22772918386583817906064466583514664879084421916189210516242161267, [16248823, 6152191, 4194271, 524287, 195967, 6143, 127], 16248823, 3) [] (by decide +kernel)

def branch238 : Branch :=
  prove (243268368768986666265075073552902850630148752932864, 227806951187713806508415482648791904240603982840219, [4194271, 2031103, 524287, 195967, 6143, 751, 127], 4194271, 3) [branch237] (by decide +kernel)

def branch239 : Branch :=
  prove (182452320579283907618939470431813831122533969035264, 170856177461391088731142851879013139065085923514269, [3145721, 2031103, 195967, 131071, 6143, 751, 127], 3145721, 4) [branch236] (by decide +kernel)

def branch240 : Branch :=
  prove (58000141328217785175848174260730551244685312, 54313836942752103168444643335824486362613189, [2031103, 524287, 195967, 131071, 6143, 751, 127], 2031103, 3) [branch238, branch239] (by decide +kernel)

def branch241 : Branch :=
  prove (44907344111323651920246450023149455041101824, 42053170209994548138335783671444007529529541, [1572607, 524287, 195967, 131071, 3967, 751, 127], 1572607, 3) [branch235] (by decide +kernel)

def branch242 : Branch :=
  prove (29943045847526584494432497536941130065641472, 28039948217580497432008866609214544579326799, [1048573, 195967, 131071, 6143, 3967, 751, 127], 1048573, 3) [] (by decide +kernel)

def branch243 : Branch :=
  prove (28555968245947910681012973368537776128, 26741054955239642287193039120036987963, [524287, 195967, 131071, 6143, 3967, 751, 127], 524287, 3) [branch240, branch241, branch242] (by decide +kernel)

def branch244 : Branch :=
  prove (50829006727964139944164884100592810929078772170752, 47598491448993925679618795292574892418235020888181, [1153531, 1048573, 131071, 6143, 3967, 1531, 127], 1153531, 4) [] (by decide +kernel)

def branch245 : Branch :=
  prove (44063802935648200434981330470756607470862336, 41263296304125269004143621014584690327555151, [1048573, 288383, 131071, 6143, 3967, 1531, 127], 1048573, 4) [branch244] (by decide +kernel)

def branch246 : Branch :=
  prove (80151743497195256622935156195328, 75057856635917769553113766997701, [288383, 131071, 6143, 3967, 1531, 127], 288383, 4) [branch245] (by decide +kernel)

def branch247 : Branch :=
  prove (277934086139297799541358592, 260271432906647651051253947, [131071, 6143, 3967, 1531, 751, 127], 131071, 3) [branch229, branch233, branch243, branch246] (by decide +kernel)

def branch248 : Branch :=
  prove (269180790945945891303849984, 252074345259199767815911451, [126943, 6143, 1531, 751, 127], 126943, 3) [branch225, branch226, branch227] (by decide +kernel)

def branch249 : Branch :=
  prove (456520471772714567223441038547794404719212888064, 427505662744653226593841530566644437287933867729, [1015423, 524287, 131071, 48991, 48767, 751], 1015423, 3) [] (by decide +kernel)

def branch250 : Branch :=
  prove (449586056438211591634077034369676514164736, 421012388674132087409721397453715778831023, [524287, 131071, 48991, 48767, 7933, 751], 524287, 3) [branch249] (by decide +kernel)

def branch251 : Branch :=
  prove (1110823830531776397212086780846669824, 1040231689661225875524655576067962697, [131071, 63463, 48767, 1531, 751], 131071, 3) [] (by decide +kernel)

def branch252 : Branch :=
  prove (217685924421651157008858222268960192069632, 203851097862036612884207641956396982182551, [195071, 131071, 63463, 48991, 751], 195071, 3) [] (by decide +kernel)

def branch253 : Branch :=
  prove (8513840024773653606763748917248, 7972852535764109767572912937111, [63463, 48991, 751, 127], 63463, 2) [branch252] (by decide +kernel)

def branch254 : Branch :=
  prove (27233093496272955590260480278528, 25502231702047191252388738855793, [524287, 18371, 8191, 3967, 751, 127], 524287, 3) [] (by decide +kernel)

def branch255 : Branch :=
  prove (2389938088544016588371725763123181774998603297854064277359065464569856, 2238039956243620384156223732231984688728427516255676685835986929088069, [16777183, 6152191, 3135487, 2096893, 95203, 127], 16777183, 3) [] (by decide +kernel)

def branch256 : Branch :=
  prove (7384694940634749523829205184163489582207314427904, 6915347039140762481399244180587622382387344844379, [2096893, 524287, 95203, 1531, 751, 127], 2096893, 3) [branch255] (by decide +kernel)

def branch257 : Branch :=
  prove (3521730206979823264232338489291060769980416, 3297901723712541594348993573152098071950903, [1048447, 524287, 95203, 1531, 751, 127], 1048447, 3) [branch256] (by decide +kernel)

def branch258 : Branch :=
  prove (3358993681117063759225386942691540992, 3145511145258216766654865313317791049, [524287, 95203, 8191, 1531, 751, 127], 524287, 3) [branch257] (by decide +kernel)

def branch259 : Branch :=
  prove (3800165691899265248008911604371010478672122478592, 3558638012466559745703307859360035415969970216023, [2096893, 195967, 131071, 23801, 751, 127], 2096893, 3) [] (by decide +kernel)

def branch260 : Branch :=
  prove (3800633260955455027002979162957151561961739124736, 3559077615674820158077363275381606224721646176701, [3135487, 524287, 262111, 131071, 23801, 751, 127], 3135487, 3) [] (by decide +kernel)

def branch261 : Branch :=
  prove (1212134526094647795495622742921405395894272, 1135095637671219864115961340417487371091523, [524287, 262111, 131071, 23801, 1531, 751, 127], 524287, 3) [branch260] (by decide +kernel)

def branch262 : Branch :=
  prove (1384800665067778184668383211405073751728619257856, 1296786911277264535988377668632975622761009333281, [1048447, 524287, 285611, 131071, 1531, 751, 127], 1048447, 4) [] (by decide +kernel)

def branch263 : Branch :=
  prove (2769601330135556369336766422810147503457238515712, 2593578362950071531001568766642511087319508122533, [1048447, 571223, 524287, 131071, 1531, 751, 127], 1048447, 4) [] (by decide +kernel)

def branch264 : Branch :=
  prove (1728538910395437037225013204238729216, 1618680229176747636474114459280262813, [195967, 131071, 23801, 8191, 751, 127], 195967, 3) [branch259] (by decide +kernel)

def branch265 : Branch :=
  prove (2519245260837797819419040207018655744, 2359136379775166580092608984316212129, [285611, 131071, 8191, 1531, 751, 127], 285611, 4) [branch262] (by decide +kernel)

def branch266 : Branch :=
  prove (4624490775297002027742425920680493056, 4330591381785655177066057282668363293, [524287, 131071, 23801, 8191, 1531, 751, 127], 524287, 3) [branch263] (by decide +kernel)

def branch267 : Branch :=
  prove (2543695731626988664185470117014929408, 2382032998059254944196290957715431837, [288383, 131071, 23801, 8191, 1531, 127], 288383, 4) [] (by decide +kernel)

def branch268 : Branch :=
  prove (2311963131131454077712293134539423744, 2165027242085384272575824577793245629, [262111, 131071, 23801, 1531, 751, 127], 262111, 3) [branch261] (by decide +kernel)

def branch269 : Branch :=
  prove (1682548739149101876831014087817166848, 1575612780499533808755284080743635267, [190753, 131071, 23801, 8191, 1531], 190753, 3) [] (by decide +kernel)

def branch270 : Branch :=
  prove (13187705310023781106758218416128, 12349644308632326269534179637603, [195967, 23801, 8191, 751, 127], 195967, 3) [] (by decide +kernel)

def branch271 : Branch :=
  prove (8820516157716754966244556275712, 8259963305948183298586570490339, [131071, 23801, 8191, 1531, 751, 127], 131071, 3) [branch264, branch265, branch266, branch267, branch268, branch269] (by decide +kernel)

def branch272 : Branch :=
  prove (12836828149025740637443649961984, 12021063244344926099253718066877, [190753, 23801, 8191, 1531], 190753, 3) [] (by decide +kernel)

def branch273 : Branch :=
  prove (6406772005304458158922933469184, 5999597825729451172077250271927, [95203, 8191, 1531, 751, 127], 95203, 3) [branch258] (by decide +kernel)

def branch274 : Branch :=
  prove (8644549139429812046909933617152, 8095215044735611436370790336601, [110587, 8191, 3967, 1531, 751, 127], 110587, 5) [] (by decide +kernel)

def branch275 : Branch :=
  prove (224765587663903268254072570100220967256064, 210480879611494035782425356844586276661029, [262111, 126943, 48991, 48767, 751], 262111, 3) [] (by decide +kernel)

def branch276 : Branch :=
  prove (168574190747927451190554427575165725442048, 157860458953139441062055861541786891907837, [196583, 126943, 48991, 48767, 751], 196583, 4) [] (by decide +kernel)

def branch277 : Branch :=
  prove (185349282870275630756881287819094367373750093635125248, 173569036734016726610090062560708278163305973489070429, [2031103, 524287, 196583, 131071, 48991, 48767, 751], 2031103, 4) [] (by decide +kernel)

def branch278 : Branch :=
  prove (284816248983322778079179158150799565594771578532397056, 266714225794094176024212540224406796586819157314563741, [3121087, 524287, 196583, 131071, 48991, 3967, 751], 3121087, 4) [] (by decide +kernel)

def branch279 : Branch :=
  prove (392412297429156113465057393737206980939443304385339388329984, 367471632834934435669019549208319914750202674029277114395441, [6152191, 524287, 524221, 131071, 48991, 48767, 3967], 6152191, 3) [] (by decide +kernel)

def branch280 : Branch :=
  prove (808788086580242648916811856894747354558455109165679863086310227968, 757383932679614521056530105509412225962339995579186821409200452943, [3121087, 2031103, 1048573, 262111, 131071, 48991, 751], 3121087, 3) [] (by decide +kernel)

def branch281 : Branch :=
  prove (95688260982688301434356661823419527194716458725670912, 89606645399836943058116212079396263479520787759728261, [786431, 524287, 262111, 131071, 48991, 48767, 3967, 751], 786431, 4) [] (by decide +kernel)

def branch282 : Branch :=
  prove (127584104629086053197516253553810510392090627024093184, 119475337298304902646612469305926111999033037842584463, [1048573, 262111, 131071, 48991, 48767, 3967, 751], 1048573, 3) [branch280] (by decide +kernel)

def branch283 : Branch :=
  prove (121658598918940277155394913217355088236384354304, 113926543135876550610422851254170046624512199473, [524221, 131071, 48991, 48767, 3967, 751], 524221, 3) [branch279] (by decide +kernel)

def branch284 : Branch :=
  prove (133869531138970773603433235790447942390264102912, 125361448791069356707001856053911668827092018843, [524287, 288383, 131071, 48991, 48767, 8191, 3967], 524287, 4) [] (by decide +kernel)

def branch285 : Branch :=
  prove (259070494245363286439914860904485614518272, 242605735529975628955028032460325777609283, [292601, 131071, 48991, 8191, 3967, 751], 292601, 4) [] (by decide +kernel)

def branch286 : Branch :=
  prove (174055932771240443679483472484970711220224, 162993849329596272968534884382309774538589, [196583, 131071, 48991, 48767, 3967, 751], 196583, 4) [branch277, branch278] (by decide +kernel)

def branch287 : Branch :=
  prove (885402335750826332150548734815502336, 829135018437994500890386678310483483, [131071, 48991, 48767, 8191, 3967, 751], 131071, 3) [branch281, branch282, branch283, branch284, branch285, branch286] (by decide +kernel)

def branch288 : Branch :=
  prove (6755083738333330781177892569088, 6325846437716920607078504614373, [48991, 48767, 8191, 3967, 751], 48991, 3) [branch275, branch276, branch287] (by decide +kernel)

def branch289 : Branch :=
  prove (71316320895721337315573590871754129922432934391639592860030720929661322147135488, 66783643396912872038294448213064200906088472017828459956377539544180986690886639, [25083391, 18874111, 6152191, 1048573, 262111, 131071, 126943, 127], 25083391, 4) [] (by decide +kernel)

def branch290 : Branch :=
  prove (150638553701431115603846521706371932547639284408076664490449436672, 141064377129301507960048652996716893968807829533459074258622861039, [6152191, 1048573, 262111, 131071, 126943, 73727, 48991, 127], 6152191, 4) [branch289] (by decide +kernel)

def branch291 : Branch :=
  prove (24485346637658758960033516786597676494433087330186812194816, 22929128359197805783345909286092856019718475829742456672529, [1048573, 262111, 131071, 126943, 73727, 48991, 751, 127], 1048573, 4) [branch290] (by decide +kernel)

def branch292 : Branch :=
  prove (10212410061102358346347680104448, 9563550768215297344476324352613, [73727, 48991, 8191, 3967, 751, 127], 73727, 4) [branch291] (by decide +kernel)

def branch293 : Branch :=
  prove (78168961726677506121007104, 73202230323054350297691323, [27647, 8191, 3967, 1531, 751, 127], 27647, 5) [branch274] (by decide +kernel)

def branch294 : Branch :=
  prove (77558266713187838104436736, 72630317213140806706549379, [27431, 8191, 3967, 1531, 751], 27431, 5) [] (by decide +kernel)

def branch295 : Branch :=
  prove (137881363045667267741220864, 129122623292378612542681403, [48767, 8191, 3967, 1531, 751], 48767, 3) [branch288] (by decide +kernel)

def branch296 : Branch :=
  prove (67295197736486472825962496, 63018999671538199133191709, [23801, 8191, 1531, 751, 127], 23801, 3) [branch270, branch271, branch272, branch273] (by decide +kernel)

def branch297 : Branch :=
  prove (57142376571058266744815616, 53511258095583580114047619, [18371, 9011, 3967, 127], 18371, 4) [] (by decide +kernel)

def branch298 : Branch :=
  prove (2827291729118833410048, 2647745879229368477509, [8191, 3967, 1531, 751, 127], 8191, 2) [branch254, branch292, branch293, branch294, branch295, branch296] (by decide +kernel)

def branch299 : Branch :=
  prove (2738248605814065463296, 2564347217668975721167, [7933, 1531, 751, 127], 7933, 2) [branch250, branch251, branch253] (by decide +kernel)

def branch300 : Branch :=
  prove (3110297004738638512128, 2912811392715888090689, [9011, 3967, 1531, 127], 9011, 3) [branch297] (by decide +kernel)

def branch301 : Branch :=
  prove (2073531336492425674752, 1941766511601857702893, [6007, 3967, 1531, 127], 6007, 2) [branch217, branch218, branch219] (by decide +kernel)

def branch302 : Branch :=
  prove (2552790857253705359342463614976, 2390549285096845826662766064671, [48991, 16381, 4463, 751, 127], 48991, 4) [] (by decide +kernel)

def branch303 : Branch :=
  prove (58435879103292608335577088, 54723489689866734662041471, [18371, 8191, 4463, 751, 127], 18371, 5) [] (by decide +kernel)

def branch304 : Branch :=
  prove (56781913441758090790699008, 53174514966730775703668951, [17851, 8191, 1531, 751, 127], 17851, 4) [] (by decide +kernel)

def branch305 : Branch :=
  prove (1449396105397722560468241874944, 1357284691322004480432010221277, [24571, 18371, 6007, 127, 31], 24571, 4) [] (by decide +kernel)

def branch306 : Branch :=
  prove (78891579871419690859364352, 73881916679658400763813087, [24571, 6007, 1531, 127, 31], 24571, 3) [] (by decide +kernel)

def branch307 : Branch :=
  prove (38219329594228390037028864, 35790828791582513706876691, [11903, 6143, 6007, 1531, 127], 11903, 4) [] (by decide +kernel)

def branch308 : Branch :=
  prove (1903907694869361791121484119823112224070562742272, 1782900544823537235959014435532311347554539840333, [4194271, 524287, 195967, 8191, 7873, 6007], 4194271, 2) [] (by decide +kernel)

def branch309 : Branch :=
  prove (1427767356197017716908491711405675906404496441344, 1337022293605272190601471062537482942985785147749, [3135487, 524287, 196583, 131071, 7873, 6007], 3135487, 3) [] (by decide +kernel)

def branch310 : Branch :=
  prove (1909892381859276097862027648449270765924474945536, 1788504890124589448511897078488971927091367962117, [4194271, 524287, 196583, 7873, 6007, 1531], 4194271, 3) [] (by decide +kernel)

def branch311 : Branch :=
  prove (18177935398131227696850733537444117514530402639691549935211909336466066505728, 17022593389470539756417699888699293060445239880457338448184397785477720129397, [33554167, 16777183, 16123903, 786431, 262111, 6007, 1531], 33554167, 3) [] (by decide +kernel)

def branch312 : Branch :=
  prove (32290815518106252016533571160183187124804864203531424937017344, 30238498480991715555781850172474942575155319525908982618887277, [16123903, 4194271, 786431, 524287, 262111, 6007, 1531], 16123903, 3) [branch311] (by decide +kernel)

def branch313 : Branch :=
  prove (1497122583291644049525038604778918019234001260478726144, 1401969488763885184622359637787051999188138145570313523, [3135487, 786431, 524287, 262111, 131071, 7873, 6007], 3135487, 3) [] (by decide +kernel)

def branch314 : Branch :=
  prove (636634436811508194998505192937748003025233903616, 596172039788635476212108988638307497471057455207, [1048573, 262111, 131071, 7873, 6007, 1531], 1048573, 2) [] (by decide +kernel)

def branch315 : Branch :=
  prove (607143069360396304885020220735730623709184, 568555589156535096948051293174922010647859, [524287, 262111, 131071, 7873, 6007, 1531], 524287, 2) [branch312, branch313, branch314] (by decide +kernel)

def branch316 : Branch :=
  prove (865803586131341895110757942508388352, 810777225118883286914934260222848429, [195967, 131071, 8191, 7873, 6007], 195967, 2) [branch308] (by decide +kernel)

def branch317 : Branch :=
  prove (868525127449602563216715174773784576, 813325811210792802826999044111448421, [196583, 131071, 7873, 6007, 1531], 196583, 3) [branch309, branch310] (by decide +kernel)

def branch318 : Branch :=
  prove (1158033503266136750955620233031712768, 1084435794052751826667552873092260557, [262111, 131071, 7873, 6007, 1531], 262111, 2) [branch315] (by decide +kernel)

def branch319 : Branch :=
  prove (636946702550331168018899774736433152, 596464303753764903400395615045121829, [144167, 131071, 8191, 7873, 1531], 144167, 3) [] (by decide +kernel)

def branch320 : Branch :=
  prove (1273737900534610009092482435270049792, 1192787535924827556020638394878286789, [262111, 144167, 7873, 1531], 262111, 3) [] (by decide +kernel)

def branch321 : Branch :=
  prove (4418086555617967704476026404864, 4137315084268694662442830987987, [131071, 8191, 7873, 6007, 1531], 131071, 2) [branch316, branch317, branch318, branch319] (by decide +kernel)

def branch322 : Branch :=
  prove (4859517689135217041159818838016, 4550696216201638069446297159899, [144167, 8191, 7873, 1531], 144167, 3) [branch320] (by decide +kernel)

def branch323 : Branch :=
  prove (5602655990024580328342422787147187151865961787169348468207117784408400581722374144, 5246565838040017062013453609332247731525945887785762709054648963815568119048064527, [201325001, 33548287, 1048573, 63487, 18371, 6007, 127], 201325001, 4) [] (by decide +kernel)

def branch324 : Branch :=
  prove (5427530365137944030272109049515611488843794864071412001226119749320938213089476608, 5082570738734373105303910025475993056155878844482031335866711194769906405091604201, [195032063, 33554167, 33548287, 1048573, 18371, 6007, 127], 195032063, 4) [] (by decide +kernel)

def branch325 : Branch :=
  prove (829372765922787429369795273444781081618047553768762941304737890304, 776660030480899232182211868769590426163992745753070381839195706081, [33548287, 4194271, 1048573, 63487, 18371, 6007, 127], 33548287, 3) [branch323, branch324] (by decide +kernel)

def branch326 : Branch :=
  prove (6609011426946875584838022357224232334250583716265984, 6188962470768987528737875839710262980973598236926123, [1175743, 524287, 131071, 63487, 16381, 6007, 127], 1175743, 3) [] (by decide +kernel)

def branch327 : Branch :=
  prove (5894172156523352974368522786596437826307828549156864, 5519555672337959537051260932765501971730581278466753, [1048573, 131071, 63487, 18371, 16381, 6007, 127], 1048573, 3) [branch325] (by decide +kernel)

def branch328 : Branch :=
  prove (10721457144947635597382881220161827766272, 10040061154951678672868995094987252359403, [131071, 63487, 18371, 16381, 6007, 127], 131071, 3) [branch326, branch327] (by decide +kernel)

def branch329 : Branch :=
  prove (12615936873035626196472622637106639538713347995476171036492300288, 11814103166594686145431333333361361717716299537848532026399195487, [4194271, 786431, 587863, 524287, 16381, 6007, 127, 31], 4194271, 4) [] (by decide +kernel)

def branch330 : Branch :=
  prove (3007896691734733988752427748392722155051782048345021743104, 2816723851795624590168668961390754607348046785209761607297, [786431, 587863, 524287, 131071, 16381, 6007, 127, 31], 786431, 4) [branch329] (by decide +kernel)

def branch331 : Branch :=
  prove (4010521272836121823021047177433204957340580380199855587328, 3755625832970589235911264585007950768587153178991870053251, [1048573, 587863, 131071, 16381, 6007, 127, 31], 1048573, 3) [] (by decide +kernel)

def branch332 : Branch :=
  prove (3824738428414324428243545212291364231175463420035072, 3581654146130588176418107833224726145520772687253887, [587863, 524287, 131071, 16381, 6007, 127, 31], 587863, 3) [branch330, branch331] (by decide +kernel)

def branch333 : Branch :=
  prove (3151422227357328216952334574329487006306926592, 2951130117990252987214544992227309163718801177, [253951, 131071, 73483, 16381, 6007, 127], 253951, 3) [] (by decide +kernel)

def branch334 : Branch :=
  prove (12409519229450164664788363841708224413696, 11620864332057180271841989172034404919527, [131071, 73483, 16381, 6007, 127, 31], 131071, 3) [branch332, branch333] (by decide +kernel)

def branch335 : Branch :=
  prove (13649410768671961512704535204554682138624, 12781966629992046358467121277511303446479, [144167, 73483, 16381, 127, 31], 144167, 4) [] (by decide +kernel)

def branch336 : Branch :=
  prove (94677118144608800237948332532563968, 88660835211886536852865921310086937, [73483, 16381, 6007, 127, 31], 73483, 3) [branch334, branch335] (by decide +kernel)

def branch337 : Branch :=
  prove (168873757953434280452729353896198144, 158143575140606402458282720793032469, [131071, 18371, 16381, 6007, 127, 31], 131071, 3) [] (by decide +kernel)

def branch338 : Branch :=
  prove (1282513714377523946282243063808, 1201032079357088515114770915383, [18287, 16381, 6007, 1531, 31], 18287, 4) [] (by decide +kernel)

def branch339 : Branch :=
  prove (1288404525401567691442332106752, 1206548932567893755737598101739, [18371, 16381, 6007, 127, 31], 18371, 3) [branch328, branch336, branch337] (by decide +kernel)

def branch340 : Branch :=
  prove (50959106125637853382705152, 47723047148274844501550867, [11903, 8191, 6007, 1531, 127], 11903, 3) [] (by decide +kernel)

def branch341 : Branch :=
  prove (70128702667187442382012416, 65676823938157626462228409, [16381, 6007, 1531, 127, 31], 16381, 2) [branch338, branch339] (by decide +kernel)

def branch342 : Branch :=
  prove (3210629166181820399616, 3006874635939050130797, [6143, 6007, 1531, 127, 31], 6143, 3) [branch305, branch306, branch307] (by decide +kernel)

def branch343 : Branch :=
  prove (4114663745852157198336, 3853674753174042272467, [7873, 6007, 1531], 7873, 2) [branch321, branch322] (by decide +kernel)

def branch344 : Branch :=
  prove (12069730404613236328356484029874607682999594929918987194073088, 11302610135872878070631876434815381581151816030217223585590181, [16123903, 6152191, 524287, 262111, 195967, 131071, 6143], 16123903, 3) [] (by decide +kernel)

def branch345 : Branch :=
  prove (748561291645822024762519302389459009617000630239363072, 700984751388846613045977542460741768364137146584001627, [6152191, 524287, 262111, 195967, 131071, 7873, 6143], 6152191, 3) [branch344] (by decide +kernel)

def branch346 : Branch :=
  prove (121658598918940277155394913217355088236384354304, 113926324418123736186362084671227853647341896751, [524221, 195967, 131071, 7873, 6143, 751], 524221, 3) [] (by decide +kernel)

def branch347 : Branch :=
  prove (365066311281773827349975055790728876185433931776, 341864604582638965999207173748009689786876760837, [786431, 524287, 195967, 131071, 8191, 7873, 6143, 751], 786431, 4) [] (by decide +kernel)

def branch348 : Branch :=
  prove (232074577028320591572644629979960948293632, 217324991593476293750845701853279158307931, [262111, 195967, 131071, 7873, 6143, 751], 262111, 3) [branch345, branch346] (by decide +kernel)

def branch349 : Branch :=
  prove (341517976515222921497823874163848475836416, 319813198399227798663806334931668104886619, [288383, 262111, 131071, 7873, 6143, 1531], 288383, 4) [] (by decide +kernel)

def branch350 : Branch :=
  prove (885402335750826332150548734815502336, 829133426653121363662134369993167621, [195967, 131071, 8191, 7873, 6143, 751], 195967, 3) [branch347, branch348] (by decide +kernel)

def branch351 : Branch :=
  prove (2171079942517076797853263724544, 2033097517913681312293919931299, [62983, 8191, 6143, 1531, 751], 62983, 3) [] (by decide +kernel)

def branch352 : Branch :=
  prove (4518096504280425029344325271552, 4230984944674977744529101175163, [131071, 8191, 7873, 6143, 1531, 751], 131071, 3) [branch349, branch350] (by decide +kernel)

def branch353 : Branch :=
  prove (34470340761416816935305216, 32280099676320297735800453, [8191, 7873, 6143, 1531, 751], 8191, 3) [branch351, branch352] (by decide +kernel)

def branch354 : Branch :=
  prove (252183240443304404837890432086048768, 236156692752883064656852286362208447, [131071, 48767, 9011, 8191, 6143, 1531, 31], 131071, 5) [] (by decide +kernel)

def branch355 : Branch :=
  prove (53045491811123036304868770789277419284779452057255936, 49674069841128572634605166263871336178942721604824929, [1572607, 524287, 253951, 131071, 48991, 9011, 8191, 127], 1572607, 4) [] (by decide +kernel)

def branch356 : Branch :=
  prove (37103172523784007164755686752821309328207118336, 34745027557220307937070282111992117325107086943, [576703, 253951, 131071, 48991, 8191, 6143, 127], 576703, 4) [] (by decide +kernel)

def branch357 : Branch :=
  prove (33730905483835155553620972797593182334554734592, 31587084275428363624608796898316830701467513247, [524287, 253951, 131071, 48991, 9011, 8191, 6143, 127], 524287, 4) [branch355] (by decide +kernel)

def branch358 : Branch :=
  prove (3674200111589921854490056062797830962072001888401002726424576, 3440677601092814167363311776843061585221759882385574883250301, [100646911, 1048573, 262111, 131071, 48991, 9011, 127, 31], 100646911, 4) [] (by decide +kernel)

def branch359 : Branch :=
  prove (1774149968610727437725419314205569549610886114007514670432256, 1661389637915656977385977318647485423944753349350266727280861, [48599071, 1048573, 262111, 131071, 9011, 6143, 127], 48599071, 4) [] (by decide +kernel)

def branch360 : Branch :=
  prove (2449846791196293786575503307662046750517557379917221982109696, 2294140951151243546075545937448769279920357168486272535497341, [67108351, 1048573, 262111, 48991, 9011, 6143, 127, 31], 67108351, 4) [] (by decide +kernel)

def branch361 : Branch :=
  prove (96637496642512871007342313377373748547333984100270703079216691951599353856, 90495470209803283808706126273016845703017735344949147572425566537238634047, [25083391, 16777183, 4194271, 1572607, 262111, 9011, 127, 31], 25083391, 4) [] (by decide +kernel)

def branch362 : Branch :=
  prove (3852648662609621179118929105655796016237914876116862626841564807168, 3607784537975877496336365616316264643126510898982882640246909460417, [16777183, 4194271, 1572607, 262111, 48991, 9011, 127, 31], 16777183, 4) [branch361] (by decide +kernel)

def branch363 : Branch :=
  prove (54749952548501611690168863600676832328834235357986816, 51270206142634017199495157469707068675448632620317569, [1572607, 524287, 262111, 131071, 48991, 9011, 127, 31], 1572607, 4) [branch362] (by decide +kernel)

def branch364 : Branch :=
  prove (34814748843005766020628703148322297946363133952, 32602046247176832609479137171402053199209104767, [524287, 262111, 131071, 48991, 9011, 6143, 127, 31], 524287, 4) [branch358, branch359, branch360, branch363] (by decide +kernel)

def branch365 : Branch :=
  prove (176584176117600452211638970035748878197181466815878169139496353792, 165361058809264314112495125516879717105637750086435634249469107753, [2096893, 1048573, 576703, 131071, 48991, 6143, 127, 31], 2096893, 4) [] (by decide +kernel)

def branch366 : Branch :=
  prove (80311219667027189148642622481800250059437619210616832, 75207006702988804636019030641285765007467378043513377, [1048447, 576703, 524287, 131071, 48991, 6143, 127, 31], 1048447, 4) [branch365] (by decide +kernel)

def branch367 : Branch :=
  prove (58348745936282919939352111032980813620013139952140288, 54640347507193368042637741563872324557085988461470621, [761731, 576703, 524287, 131071, 48991, 8191, 127], 761731, 4) [] (by decide +kernel)

def branch368 : Branch :=
  prove (132823941074829714094084601805038677917696, 124382594577018257949796602093777266880097, [524287, 131071, 48991, 9011, 8191, 6143, 127, 31], 524287, 4) [branch366, branch367] (by decide +kernel)

def branch369 : Branch :=
  prove (64336596458120642764322228999315609616384, 60247696920633858220037492629641457258081, [253951, 131071, 48991, 9011, 8191, 6143, 127], 253951, 4) [branch356, branch357] (by decide +kernel)

def branch370 : Branch :=
  prove (66403863607417614022500425621647449391104, 62183586942222165740289454385483624807041, [262111, 131071, 48991, 9011, 6143, 127, 31], 262111, 4) [branch364] (by decide +kernel)

def branch371 : Branch :=
  prove (65345394321998328182183521649791591753740976128, 61192493760312928365477048932970111393558327421, [507901, 262111, 48991, 9011, 6143, 127], 507901, 4) [] (by decide +kernel)

def branch372 : Branch :=
  prove (490849277176823751558854896540188672, 459656956310960153047107999707345311, [253951, 48991, 9011, 8191, 6143, 127], 253951, 4) [branch371] (by decide +kernel)

def branch373 : Branch :=
  prove (253341562413844516933602527246548992, 237241424214253372579897274000265631, [131071, 48991, 9011, 8191, 6143, 127, 31], 131071, 4) [branch368, branch369, branch370] (by decide +kernel)

def branch374 : Branch :=
  prove (33730905483835155553620972797593182334554734592, 31587194686529850946157687934520048724895940543, [524287, 195967, 131071, 63487, 9011, 8191, 6143, 127], 524287, 4) [] (by decide +kernel)

def branch375 : Branch :=
  prove (64336596458120642764322228999315609616384, 60247907513499001398389980935098617217089, [195967, 131071, 63487, 9011, 8191, 6143, 127], 195967, 4) [branch374] (by decide +kernel)

def branch376 : Branch :=
  prove (86051773610134909353782393490103552966656, 80583155767403372789976864946034963322337, [262111, 131071, 63487, 9011, 6143, 1531, 127], 262111, 4) [] (by decide +kernel)

def branch377 : Branch :=
  prove (2504741984287351769466723631104, 2345591671144998945172202544577, [63487, 9011, 8191, 6143, 1531, 127], 63487, 4) [branch375, branch376] (by decide +kernel)

def branch378 : Branch :=
  prove (1932842730818515906781025140736, 1810022233859918460833420619361, [48991, 9011, 8191, 6143, 127, 31], 48991, 4) [branch372, branch373] (by decide +kernel)

def branch379 : Branch :=
  prove (1454129600190007741919803736064, 1361719284631361162477544523847, [36857, 9011, 8191, 1531, 127, 31], 36857, 5) [] (by decide +kernel)

def branch380 : Branch :=
  prove (8621157553496532020595437628272277802539024384, 8073255285352555757867446970410273711689064711, [262111, 195967, 131071, 24571, 11903, 751, 127], 262111, 4) [] (by decide +kernel)

def branch381 : Branch :=
  prove (32016007351559858484329325768961683357696, 29981397397352302661903649432459870375559, [190753, 131071, 24571, 11903, 8191, 1531], 190753, 4) [] (by decide +kernel)

def branch382 : Branch :=
  prove (167839245056773952233396551416807424, 157173923332017334783220444409576103, [131071, 24571, 11903, 8191, 1531, 751, 127], 131071, 4) [branch380, branch381] (by decide +kernel)

def branch383 : Branch :=
  prove (6466657552030605876515488803333521525918662656, 6055681682269937020479640659660111072958944317, [524287, 131071, 48991, 36857, 11903, 8191, 751, 127], 524287, 5) [] (by decide +kernel)

def branch384 : Branch :=
  prove (853709287337620603516225585152, 799450281116759392251032943823, [16381, 11903, 6143, 1531, 751, 127], 16381, 4) [] (by decide +kernel)

def branch385 : Branch :=
  prove (185727856114732773033053754570088861404308680087857885851944560276996435738624, 173923485139546494664393879289799566473098472457567416381784937087482438162791, [33548287, 6152191, 1048573, 507901, 131071, 73483, 6143, 127], 33548287, 4) [] (by decide +kernel)

def branch386 : Branch :=
  prove (139298726587241734294859802737812816751928236588695561051034177862351395487744, 130445266906469048704407334155716820245232092121255860696964955608833566564711, [25161727, 6152191, 1048573, 507901, 131071, 73483, 16381, 127], 25161727, 4) [] (by decide +kernel)

def branch387 : Branch :=
  prove (899863843801818443038908126087766098984555398781881216762118144, 842671041617167729703662335616313874708438213693591308553458023, [1048573, 507901, 131071, 73483, 16381, 6143, 751, 127], 1048573, 4) [branch385, branch386] (by decide +kernel)

def branch388 : Branch :=
  prove (858178672942318275142153177637215970436569473191096877056, 803636028790716268398730785187406002928206442177694169651, [524287, 507901, 131071, 73483, 16381, 6143, 751, 127], 524287, 4) [branch387] (by decide +kernel)

def branch389 : Branch :=
  prove (689354990936343488360358973560654426117262443762948803882913568956976569544838479872, 645541398844499117733628975907124062704290530657286034039323163142421681423783173179, [33554167, 4702903, 1048573, 253951, 16381, 6143, 751, 127], 33554167, 4) [] (by decide +kernel)

def branch390 : Branch :=
  prove (873615062967462009770748748080832797393576167824599531040354590065097155002578763776, 818090424993543225855331248916468530956827555865996144923232424913837381658047237003, [32505727, 6152191, 4194271, 1048573, 587863, 16381, 6143, 127], 32505727, 4) [] (by decide +kernel)

def branch391 : Branch :=
  prove (576979110028241581823463532966402068608706991838927344240215503002612527244335120384, 540307864942568233570758899345766218057130703653221979080876562893791447362145145089, [16252861, 4194271, 1048573, 587863, 16381, 6143, 751, 127], 16252861, 4) [] (by decide +kernel)

def branch392 : Branch :=
  prove (26875726732453492805044967707870834253999054192067303677688885788532321288192, 25167578162258706776665270366556285018846911372448188742963122311149582399989, [6152191, 4194271, 1048573, 587863, 253951, 16381, 6143, 127], 6152191, 4) [branch390] (by decide +kernel)

def branch393 : Branch :=
  prove (20544541320063232930119410904798903853532069213069112721940045390396107259904, 19238784823491494148361035930563380181790551696821620815063689798719237507037, [4702903, 4194271, 1048573, 253951, 16381, 6143, 751, 127], 4702903, 4) [branch389] (by decide +kernel)

def branch394 : Branch :=
  prove (367333810321248445105511758388375344355954883287878721825367527699280024398475558912, 343987046560559452477240690607255402592134280574133217451262469188215236294155867219, [12189647, 6152191, 4702903, 1048573, 131071, 16381, 6143, 127], 12189647, 5) [] (by decide +kernel)

def branch395 : Branch :=
  prove (30134898917610126650540832548107652030309233153236149380635726946280977465344, 28219606897604126885482466441173842244335236334090168275690220495164071305277, [6152191, 4702903, 1048573, 253951, 131071, 16381, 6143, 127], 6152191, 4) [branch394] (by decide +kernel)

def branch396 : Branch :=
  prove (40313782330324246464317645957646873096764182558506346969236045785211881914368, 37751550257583840287588145496358192913647963029651950300889398263462707880783, [6291437, 6152191, 587863, 253951, 131071, 16381, 6143, 127], 6291437, 5) [] (by decide +kernel)

def branch397 : Branch :=
  prove (6407721466908558339813194687390525520042346846381756757236747113332736, 6000465435413855417703164713619192708064622284170047367698253715878059, [6152191, 1048573, 587863, 253951, 131071, 16381, 6143, 127], 6152191, 4) [branch396] (by decide +kernel)

def branch398 : Branch :=
  prove (4368479841405062261555713428298537213077721597776419149091719794917376, 4090831731696676318512424332494924981823046679215289112929543687955979, [4194271, 1048573, 587863, 253951, 16381, 6143, 751, 127], 4194271, 4) [branch391, branch392, branch393] (by decide +kernel)

def branch399 : Branch :=
  prove (6551665735019495193491930357847615914168889946189757675867255227809792, 6135262511134956798646225005080091220057922499492851872036368388739161, [4194271, 1572607, 587863, 524287, 253951, 16381, 751, 127], 4194271, 4) [] (by decide +kernel)

def branch400 : Branch :=
  prove (1041534702900780460007294097354329240706783345900413504200900608, 975337962591515025736874019941707386533451624660230374463057749, [1048573, 587863, 253951, 131071, 16381, 6143, 751, 127], 1048573, 4) [branch395, branch397, branch398] (by decide +kernel)

def branch401 : Branch :=
  prove (993286790346490052211187858324094666381946668428182945792, 930157425941269731088702474640971478889358799683217453113, [587863, 524287, 253951, 131071, 16381, 6143, 751, 127], 587863, 4) [branch399, branch400] (by decide +kernel)

def branch402 : Branch :=
  prove (1689654053227430242728229417559324378396953493372928, 1582269042176952335984238631519540231124188458336751, [524287, 253951, 131071, 73483, 16381, 6143, 751, 127], 524287, 4) [branch401] (by decide +kernel)

def branch403 : Branch :=
  prove (3222759348349438176590403399580620533746630656, 3017944450609975711746121173173357781375827473, [253951, 131071, 73483, 16381, 6143, 751, 127], 253951, 4) [branch388, branch402] (by decide +kernel)

def branch404 : Branch :=
  prove (2363566670517996162714250930747115254730194944, 2213352576255876710017207375202375130272783881, [186247, 131071, 73483, 16381, 6143, 127], 186247, 4) [] (by decide +kernel)

def branch405 : Branch :=
  prove (2420749735127302521489595711329706752828506112, 2266901716422477946307389426095339324794087119, [190753, 131071, 73483, 16381, 6143, 31], 190753, 4) [] (by decide +kernel)

def branch406 : Branch :=
  prove (12690427121461686368252281531866732822528, 11883963641056643650728373478243274416623, [131071, 73483, 16381, 6143, 751, 127, 31], 131071, 4) [branch403, branch404, branch405] (by decide +kernel)

def branch407 : Branch :=
  prove (83649850810489417214933847735533568, 78334419360636647370993954965638957, [63487, 18371, 16381, 6143, 751, 127], 63487, 4) [] (by decide +kernel)

def branch408 : Branch :=
  prove (11264254809356419434093961057238312288256, 10548495226422692455194506783879658070027, [131071, 48767, 24571, 16381, 1531, 751, 31], 131071, 4) [] (by decide +kernel)

def branch409 : Branch :=
  prove (4419918044280078027070923884429640109879847125254144, 4138999659220088156188302836616407593063390196006507, [6152191, 131071, 63487, 48991, 24571, 16381, 127], 6152191, 3) [] (by decide +kernel)

def branch410 : Branch :=
  prove (718429796124711001716286469022689816878252032, 672768394092460418765981556264493022577385877, [131071, 63487, 48991, 24571, 16381, 751, 127], 131071, 3) [branch409] (by decide +kernel)

def branch411 : Branch :=
  prove (2691069667663951217795179983700467662626860336315767980032, 2520033052225929764716754349097967741772855392715465079189, [6152191, 524287, 131071, 73727, 48991, 24571, 16381, 127, 31], 6152191, 5) [] (by decide +kernel)

def branch412 : Branch :=
  prove (2207433486479958803660525360464877582504951808, 2067157109392637017800475501473859505208833941, [195071, 131071, 48991, 24571, 16381, 751, 31], 195071, 4) [] (by decide +kernel)

def branch413 : Branch :=
  prove (2158571026492772215558664773058753990183878656, 2021399490892924571343224279019655008674281163, [190753, 131071, 48991, 24571, 16381, 31], 190753, 3) [] (by decide +kernel)

def branch414 : Branch :=
  prove (6365246350808813294881097826758805159936, 5960747492448722718392034912618038290027, [73727, 48991, 24571, 16381, 751, 127, 31], 73727, 5) [branch411] (by decide +kernel)

def branch415 : Branch :=
  prove (5481184357640922559480945350820082221056, 5132854667260190421725488904978927623787, [63487, 48991, 24571, 16381, 751, 127], 63487, 3) [branch410] (by decide +kernel)

def branch416 : Branch :=
  prove (86334179020301829628921140228390912, 80848908709817607096342383558506901, [48991, 24571, 16381, 751, 127, 31], 48991, 3) [branch412, branch413, branch414, branch415] (by decide +kernel)

def branch417 : Branch :=
  prove (85939444041110377762557686288744448, 80479245801303815910418832418152437, [48767, 24571, 16381, 1531, 751, 31], 48767, 4) [branch408] (by decide +kernel)

def branch418 : Branch :=
  prove (76656615224898647199820996864818740785518709148385554583468682248192, 71784564077978652147050966764277493731418868750306493756438116607093, [1179421, 524287, 253951, 131071, 48991, 48767, 16381, 751], 1179421, 5) [] (by decide +kernel)

def branch419 : Branch :=
  prove (1317569474711589862886432833536, 1233865505704107098634270873811, [18371, 16381, 6143, 751, 127, 31], 18371, 4) [branch406, branch407] (by decide +kernel)

def branch420 : Branch :=
  prove (2643314592799900890826700488704, 2475454844251062834596011191337, [36857, 16381, 1531, 751, 127, 31], 36857, 4) [branch418] (by decide +kernel)

def branch421 : Branch :=
  prove (235741697934702985793721682661985870968543319687168, 220759653253744854421200236564096099658770903709881, [253951, 131071, 73483, 48767, 24571, 8191, 751], 253951, 5) [] (by decide +kernel)

def branch422 : Branch :=
  prove (125469670010703574643227597763248128, 117499238026384412584866153925933387, [63487, 24571, 18371, 8191, 751, 127], 63487, 4) [] (by decide +kernel)

def branch423 : Branch :=
  prove (39452211194042209070481408, 36946015265251137164651071, [9011, 8191, 6143, 1531, 127, 31], 9011, 4) [branch354, branch377, branch378, branch379] (by decide +kernel)

def branch424 : Branch :=
  prove (52112641151118337414004736, 48803509011462022602468283, [11903, 8191, 6143, 1531, 751, 127], 11903, 4) [branch382, branch383, branch384] (by decide +kernel)

def branch425 : Branch :=
  prove (71716169971238289945919488, 67163763850857715891038641, [16381, 6143, 1531, 751, 127, 31], 16381, 3) [branch416, branch417, branch419, branch420] (by decide +kernel)

def branch426 : Branch :=
  prove (4377742032184000118784, 4100101571995465227461, [8191, 6143, 1531, 751, 127, 31], 8191, 3) [branch421, branch422, branch423, branch424, branch425] (by decide +kernel)

def branch427 : Branch :=
  prove (828290107202150881973948645376, 775653491554777959573601921661, [16381, 9011, 7873, 1531], 16381, 3) [] (by decide +kernel)

def branch428 : Branch :=
  prove (388269433014976512, 363667140091836011, [4463, 1531, 751, 127], 4463, 4) [branch302, branch303, branch304] (by decide +kernel)

def branch429 : Branch :=
  prove (534392337913085952, 500561783908614971, [6143, 1531, 751, 127, 31], 6143, 3) [branch353, branch426] (by decide +kernel)

def branch430 : Branch :=
  prove (345128384902201344, 323250626203072699, [3967, 1531, 751, 127], 3967, 2) [branch247, branch248, branch298, branch299, branch300, branch301] (by decide +kernel)

def branch431 : Branch :=
  prove (684864138790305792, 641530673077083781, [7873, 1531, 751], 7873, 2) [branch427] (by decide +kernel)

def branch432 : Branch :=
  prove (291202074761232384, 272729983842118559, [3347, 1531, 751, 127], 3347, 5) [] (by decide +kernel)

def branch433 : Branch :=
  prove (811513973509535841449689673751795426853131169378823156269056, 759936272092241552942697807602871303105005914398539882529079, [67108351, 16777183, 24571, 16381, 3967, 2297, 751, 127], 67108351, 4) [] (by decide +kernel)

def branch434 : Branch :=
  prove (12092592789486707130726286852518676465980436673200128, 11324019451651278883945424431645940802583659288521929, [16777183, 131071, 24571, 16381, 3967, 2297, 751, 127], 16777183, 4) [branch433] (by decide +kernel)

def branch435 : Branch :=
  prove (720776072402061462205235804323221135679291392, 674965484470860148807187978556706498497611863, [524287, 131071, 24571, 16381, 3967, 2297, 751, 127], 524287, 4) [branch434] (by decide +kernel)

def branch436 : Branch :=
  prove (1374771256260035442743751152655069609984, 1287396949515933351021841049952996161449, [131071, 24571, 16381, 3967, 2297, 751, 127], 131071, 4) [branch435] (by decide +kernel)

def branch437 : Branch :=
  prove (239405473448237642079937757184, 224190051631738468922686078603, [9187, 8191, 6143, 3967, 751, 127], 9187, 4) [] (by decide +kernel)

def branch438 : Branch :=
  prove (26056320575559168707002368, 24402966325431421456698169, [8191, 6143, 3967, 2297, 751, 127], 8191, 4) [branch436, branch437] (by decide +kernel)

def branch439 : Branch :=
  prove (79836309405454430086477116561329683054067785091216572416, 74762270589933310286068673443076966900241709052964249631, [524287, 293983, 262111, 131071, 48767, 7933, 751], 524287, 4) [] (by decide +kernel)

def branch440 : Branch :=
  prove (517972663795612148809845074622494327175118848, 485055212647473567812544776225665855942757311, [262111, 131071, 48767, 9187, 7933, 751], 262111, 4) [branch439] (by decide +kernel)

def branch441 : Branch :=
  prove (490553168995161415342468778250036541409722368, 459379767683786139524752913911191160260640217, [190753, 131071, 63463, 9187, 8191], 190753, 3) [] (by decide +kernel)

def branch442 : Branch :=
  prove (674061210940057607694964071026943487119458304, 631227243017750016078239980593627498425066279, [262111, 131071, 63463, 9187, 751, 127], 262111, 3) [] (by decide +kernel)

def branch443 : Branch :=
  prove (2571653380768746214194558322499326574592, 2408243999747244549363590160632813954489, [131071, 63463, 9187, 8191, 751, 127], 131071, 3) [branch441, branch442] (by decide +kernel)

def branch444 : Branch :=
  prove (15076829021560394777331420188639232, 14118849727297565519678696014680031, [48767, 9187, 8191, 7933, 751], 48767, 4) [branch440] (by decide +kernel)

def branch445 : Branch :=
  prove (463731207602128284243707559936, 434290462926550827719145529159, [13781, 8191, 7933, 751, 127], 13781, 4) [] (by decide +kernel)

def branch446 : Branch :=
  prove (4107372908721098194944, 3847358301101004070229, [7933, 2297, 751, 127], 7933, 3) [branch443, branch444, branch445] (by decide +kernel)

def branch447 : Branch :=
  prove (3110297004738638512128, 2913283917145308388991, [6007, 3967, 2297, 127], 6007, 3) [] (by decide +kernel)

def branch448 : Branch :=
  prove (377008293118438504763866725629363748864, 353050624707662522847301113030033134761, [63487, 16381, 9187, 6143, 6007, 127], 63487, 4) [] (by decide +kernel)

def branch449 : Branch :=
  prove (362486916450859816939583176704, 339478104399257116919227444963, [9187, 8191, 6143, 6007, 127, 31], 9187, 4) [branch448] (by decide +kernel)

def branch450 : Branch :=
  prove (37920741081773480739864576, 35517417275045383042730047, [7873, 6143, 6007, 2297], 7873, 4) [] (by decide +kernel)

def branch451 : Branch :=
  prove (517692577353302016, 484981507765158713, [3967, 2297, 751, 127], 3967, 3) [branch438, branch446, branch447] (by decide +kernel)

def branch452 : Branch :=
  prove (130466879373312, 122253972212039, [2297, 751, 127, 31], 2297, 3) [branch449, branch450, branch451] (by decide +kernel)

def branch453 : Branch :=
  prove (86977919582208, 81484907033797, [1531, 751, 127, 31], 1531, 2) [branch340, branch341, branch342, branch343, branch428, branch429, branch430, branch431, branch432] (by decide +kernel)

def branch454 : Branch :=
  prove (65403761983488, 61260044412737, [1151, 751, 383, 127, 31], 1151, 4) [branch136, branch137] (by decide +kernel)

def branch455 : Branch :=
  prove (84479859228672, 79143080835569, [1487, 751, 383, 127], 1487, 3) [branch138] (by decide +kernel)

def branch456 : Branch :=
  prove (2604182409966648701778173039553611005717068644352, 2438670007392532453903829263690830869181887721653, [1048573, 770047, 131071, 16381, 3967, 1531, 761], 1048573, 3) [] (by decide +kernel)

def branch457 : Branch :=
  prove (1884952435413481844760746122024656618651648, 1765152640673833791681424898581780105499161, [584447, 524287, 131071, 16381, 3967, 1531, 47], 584447, 4) [] (by decide +kernel)

def branch458 : Branch :=
  prove (3225184165936887190581105799018315776, 3020209943200724431268232874121657063, [524287, 131071, 16381, 3967, 1531, 761, 47], 524287, 3) [branch456, branch457] (by decide +kernel)

def branch459 : Branch :=
  prove (5957812809511847554256788783104, 5579177627572795462884024105017, [126943, 16381, 1531, 761, 47], 126943, 3) [] (by decide +kernel)

def branch460 : Branch :=
  prove (6151550609468244916116916273152, 5760604293451343312476244641049, [131071, 16381, 3967, 1531, 761, 47], 131071, 3) [branch458] (by decide +kernel)

def branch461 : Branch :=
  prove (860317863959061412387629040907845632, 805640720907966463962244747136275309, [131071, 126943, 18047, 8191, 1531, 761], 131071, 4) [] (by decide +kernel)

def branch462 : Branch :=
  prove (1328103503626239498225823102223253504, 1243699890141019702096919218563091021, [195967, 131071, 18047, 8191, 3967, 761], 195967, 4) [] (by decide +kernel)

def branch463 : Branch :=
  prove (6777144756420637544016487907328, 6346476142110762026754092365363, [131071, 18047, 8191, 3967, 1531, 761], 131071, 4) [branch462] (by decide +kernel)

def branch464 : Branch :=
  prove (875762400080666903168523977147547648, 820104487382958492239729497957583737, [131071, 126943, 18371, 8191, 761, 47], 131071, 4) [] (by decide +kernel)

def branch465 : Branch :=
  prove (6898808924255316542479549857792, 6460415205115354861943781838759, [131071, 18371, 8191, 3967, 761, 47], 131071, 4) [] (by decide +kernel)

def branch466 : Branch :=
  prove (6491968441545208932312866095104, 6079485945912266766911834163697, [95203, 8191, 1531, 761, 47], 95203, 4) [] (by decide +kernel)

def branch467 : Branch :=
  prove (68190080685109963156094976, 63858134154514739734166299, [23801, 8191, 1531, 761, 47], 23801, 4) [branch466] (by decide +kernel)

def branch468 : Branch :=
  prove (52633735078852207507931136, 49289432484038077545328729, [18371, 8191, 3967, 761, 47], 18371, 4) [branch464, branch465] (by decide +kernel)

def branch469 : Branch :=
  prove (46932606578584632233558016, 43950258207012560463231719, [16381, 3967, 1531, 761, 47], 16381, 3) [branch459, branch460] (by decide +kernel)

def branch470 : Branch :=
  prove (2864888693601796620288, 2683002149259053810099, [8191, 3967, 1531, 761, 47], 8191, 3) [branch461, branch463, branch467, branch468, branch469] (by decide +kernel)

def branch471 : Branch :=
  prove (2148666520201347465216, 2012169723220408687027, [6143, 3967, 1531, 761, 47], 6143, 4) [] (by decide +kernel)

def branch472 : Branch :=
  prove (1694079367060590885102510145536, 1586502095653673698693072356361, [23311, 16381, 6143, 1531, 761], 23311, 4) [] (by decide +kernel)

def branch473 : Branch :=
  prove (72669842444260075716476928, 68058088269644103585992551, [16381, 6143, 1531, 761, 47, 31], 16381, 4) [branch472] (by decide +kernel)

def branch474 : Branch :=
  prove (349717858105688064, 327554895526682189, [3967, 1531, 761, 47], 3967, 3) [branch470, branch471] (by decide +kernel)

def branch475 : Branch :=
  prove (3222999780302021197824, 3018911727130815646049, [6143, 3967, 2297, 761, 47], 6143, 5) [] (by decide +kernel)

def branch476 : Branch :=
  prove (88134540853248, 82569925769267, [1531, 761, 47, 31], 1531, 3) [branch473, branch474] (by decide +kernel)

def branch477 : Branch :=
  prove (45560758794864788543195257599082479178022387712, 42665058100433818279125486908113564313637326153, [1568767, 524287, 131071, 16381, 7927, 4603, 127, 47], 1568767, 4) [] (by decide +kernel)

def branch478 : Branch :=
  prove (30453086174989897028682650361111592996297506816, 28517573334692908592797687090371842646513874907, [1048573, 131071, 16381, 7927, 4603, 383, 127, 47], 1048573, 4) [] (by decide +kernel)

def branch479 : Branch :=
  prove (29042381534340825758299033126046986665984, 27196555065496544916565357958265035096759, [524287, 131071, 16381, 7927, 4603, 383, 127, 47], 524287, 4) [branch477, branch478] (by decide +kernel)

def branch480 : Branch :=
  prove (422622274117614517429305606144, 395765738127155319539428688567, [16381, 7927, 4603, 383, 127, 47], 16381, 4) [branch479] (by decide +kernel)

def branch481 : Branch :=
  prove (13089676441066608758095872, 12258070792362579992034937, [8191, 6091, 2297, 991, 47], 8191, 4) [] (by decide +kernel)

def branch482 : Branch :=
  prove (262288393579266048, 245695159096970677, [2297, 1523, 991, 47], 2297, 4) [branch481] (by decide +kernel)

def branch483 : Branch :=
  prove (2076451311172277601603319891158091431936, 1944478193898834849812554093509252926327, [131071, 97927, 6143, 991, 127, 47], 131071, 3) [] (by decide +kernel)

def branch484 : Branch :=
  prove (1683072945899177984149138957901071762441240886378496, 1576102465805044733756950011171112755790843040896333, [1048573, 144383, 131071, 12241, 6143, 991, 127], 1048573, 4) [] (by decide +kernel)

def branch485 : Branch :=
  prove (1605106502639945282020285604927331559280738304, 1503092742045660849322793941071449251307103121, [524287, 144383, 131071, 12241, 6143, 991, 127], 524287, 4) [branch484] (by decide +kernel)

def branch486 : Branch :=
  prove (1712308504882965234704921042525516908580720552706048, 1603480100181938496819515760795494786857682172557041, [1048573, 146891, 131071, 6143, 991, 127, 47], 1048573, 4) [] (by decide +kernel)

def branch487 : Branch :=
  prove (1257478956724196492621460229754589799497953125072896, 1177557538392464037945262421455910436503131001781499, [770047, 524287, 146891, 131071, 6143, 991, 127], 770047, 4) [] (by decide +kernel)

def branch488 : Branch :=
  prove (1216954732532889379089713952819139151662569870065664, 1139608857503184049106075161131735583030210908670027, [745231, 524287, 146891, 131071, 6143, 127], 745231, 4) [] (by decide +kernel)

def branch489 : Branch :=
  prove (1632987757547836618784102068643240161000292352, 1529202163494519214989815454713686874311738117, [524287, 146891, 131071, 6143, 991, 127, 47], 524287, 4) [branch486, branch487, branch488] (by decide +kernel)

def branch490 : Branch :=
  prove (1580362175517486415249067529321729491749306368, 1479922576019533199764666601819030403058808881, [391711, 190271, 131071, 6143, 127, 47], 391711, 4) [] (by decide +kernel)

def branch491 : Branch :=
  prove (849467167574324226398539623291664385831064079171584, 795478038589923833851036254611079718373026897186447, [524287, 391711, 195071, 131071, 6143, 991, 47], 524287, 4) [] (by decide +kernel)

def branch492 : Branch :=
  prove (2168601338673117561878470976869905404560146432, 2030777891327850976487860322051409632032357777, [524287, 195071, 131071, 12241, 6143, 991, 47], 524287, 4) [] (by decide +kernel)

def branch493 : Branch :=
  prove (985136679234783464642489616114800249902285433150858330112, 922525232798138859788834216896849646294676267993500244499, [783421, 524287, 288767, 131071, 6143, 991, 127], 783421, 4) [] (by decide +kernel)

def branch494 : Branch :=
  prove (3406794706794969011569981032217485447794190569611490579420236322787513335808, 3190269894951910188594853870288803412488327771568936882868371582445506744519, [1572607, 1048573, 786431, 783421, 770047, 131071, 991, 127], 1572607, 4) [] (by decide +kernel)

def branch495 : Branch :=
  prove (3353277217931190646990560612678906131994541666861056, 3140166796612797794062105155325487150288839669134479, [770047, 524287, 391711, 131071, 6143, 991, 127], 770047, 3) [branch494] (by decide +kernel)

def branch496 : Branch :=
  prove (4354634020127564316757605516381973762667446272, 4077889786743923155420519988163692800944409457, [524287, 391711, 131071, 6143, 991, 127, 47], 524287, 3) [branch495] (by decide +kernel)

def branch497 : Branch :=
  prove (4136278798433528064495984987010775384064, 3873408822511050200534936632133563548271, [195071, 131071, 12241, 6143, 991, 47], 195071, 4) [branch491, branch492] (by decide +kernel)

def branch498 : Branch :=
  prove (3114676966758416402404979836737137147904, 2916727219050861865714418733849374244091, [146891, 131071, 6143, 991, 127, 47], 146891, 4) [branch489] (by decide +kernel)

def branch499 : Branch :=
  prove (4034500284692545582594016852487872446464, 3778098077458976642894038211382959383471, [190271, 131071, 12241, 6143, 127, 47], 190271, 4) [branch490] (by decide +kernel)

def branch500 : Branch :=
  prove (3061497693328753055611201486448920363008, 2866927354761153431847049309007183567983, [144383, 131071, 12241, 6143, 991, 127], 144383, 4) [branch485] (by decide +kernel)

def branch501 : Branch :=
  prove (15842066277864666760279235009445888, 14835304483057540186712194867737737, [97927, 6143, 991, 127, 47], 97927, 3) [branch483] (by decide +kernel)

def branch502 : Branch :=
  prove (21203857029371350396243361358938112, 19856405219181991175187170989709201, [131071, 12241, 6143, 991, 127, 47], 131071, 3) [branch493, branch496, branch497, branch498, branch499, branch500] (by decide +kernel)

def branch503 : Branch :=
  prove (23357373758916878170861827746955264, 21873086760314283341448904097833873, [144383, 12241, 6143, 991, 127], 144383, 4) [] (by decide +kernel)

def branch504 : Branch :=
  prove (161772590861292651338526621696, 151493505193231082201151826031, [12241, 6143, 991, 127, 47], 12241, 3) [branch501, branch502, branch503] (by decide +kernel)

def branch505 : Branch :=
  prove (2771601802209197349711143407312372120323883008, 2595447148227100634370190624726710207890041439, [770047, 196583, 131071, 7927, 6121, 127], 770047, 3) [] (by decide +kernel)

def branch506 : Branch :=
  prove (33072963287116074645731814168402112930558906434386487410688, 30970933984595542735589340651394514826796869320046656656453, [12535807, 1048573, 262111, 131071, 7927, 127, 47], 12535807, 2) [] (by decide +kernel)

def branch507 : Branch :=
  prove (201344931708581702550468713277824644389494920107960872483344613376, 188547996047027768761383402529055832876394717345294137253429206473, [12535807, 4194271, 1521983, 524287, 262111, 127, 47], 12535807, 3) [] (by decide +kernel)

def branch508 : Branch :=
  prove (16061583881037560765964883418589742630829613863578707689472, 15040754539937298712510762372861662027533984636592932330039, [4194271, 1521983, 524287, 262111, 6121, 127, 47], 4194271, 3) [branch507] (by decide +kernel)

def branch509 : Branch :=
  prove (15936193944774080160779238264948517438270578481634438283264, 14923335244669904555602015185077937064524442615606654308431, [3145721, 2013457, 262111, 131071, 6121, 47], 3145721, 3) [] (by decide +kernel)

def branch510 : Branch :=
  prove (3829409223111319620178396493739495824502944459390976, 3586023540190249679267448949498413914488115964989609, [1521983, 524287, 262111, 131071, 6121, 127, 47], 1521983, 3) [branch508] (by decide +kernel)

def branch511 : Branch :=
  prove (2906235131353311320170711909465977908440735948996608, 2721523037110855960468107413516499500074378357574633, [1155071, 524287, 262111, 131071, 7927, 6121, 127], 1155071, 3) [] (by decide +kernel)

def branch512 : Branch :=
  prove (3695469069612263132948191209749829493765177344, 3460600598571359549785103670397454201534551063, [770047, 262111, 131071, 7927, 6121, 127], 770047, 2) [] (by decide +kernel)

def branch513 : Branch :=
  prove (2515747312648406078686480183517748396048777216, 2355855559964101768525683278032930248390869509, [524221, 131071, 7927, 6121, 127, 47], 524221, 2) [] (by decide +kernel)

def branch514 : Branch :=
  prove (2516064047395583409666853589616905187244376064, 2356152164768101666882907988787268921195648023, [524287, 262111, 131071, 7927, 6121, 127, 47], 524287, 2) [branch506, branch509, branch510, branch511] (by decide +kernel)

def branch515 : Branch :=
  prove (12189540636851515777475052181939686093991542450269901029376, 11414808165410235444217857531749903767478122892607674058647, [4194271, 1048447, 524287, 288767, 7927, 6121, 127], 4194271, 3) [] (by decide +kernel)

def branch516 : Branch :=
  prove (2906584395815211688359064130749811454040006044155904, 2721850822552096215809253855884339888818752000950363, [1048573, 288767, 131071, 8191, 7927, 6121, 127], 1048573, 3) [] (by decide +kernel)

def branch517 : Branch :=
  prove (2906235131353311320170711909465977908440735948996608, 2721523755954308971503714836678389109210664473661257, [1048447, 524287, 288767, 131071, 7927, 6121, 127], 1048447, 3) [branch515] (by decide +kernel)

def branch518 : Branch :=
  prove (2771940173812445939303343522488457137064247296, 2595766649105113536023961951990314349901010231, [524287, 288767, 131071, 8191, 7927, 6121, 127], 524287, 3) [branch516, branch517] (by decide +kernel)

def branch519 : Branch :=
  prove (6223728009726608055215024454830044882051331302504129363968, 5828164621186783302976762309238051845729612946840505815333, [2096893, 524287, 294911, 131071, 7927, 6121, 127, 47], 2096893, 4) [] (by decide +kernel)

def branch520 : Branch :=
  prove (4423243370157638176318700794816666921000265062597653430272, 4142117319860366056081330659372634265397683901515116023791, [1048447, 770047, 570743, 524287, 131071, 6121, 127], 1048447, 4) [] (by decide +kernel)

def branch521 : Branch :=
  prove (4218848593499761720484659987731071947297591356555264, 3950716936440626999821002548886719371983213172926353, [770047, 570743, 524287, 131071, 8191, 6121, 127], 770047, 4) [branch520] (by decide +kernel)

def branch522 : Branch :=
  prove (5744113834666979430267594740609243736754416689086464, 5379044811369132086848375046422665454703003714727953, [1048447, 570743, 524287, 131071, 6121, 127, 47], 1048447, 4) [] (by decide +kernel)

def branch523 : Branch :=
  prove (6047201061795766889048971878435703920590413259121774034944, 5662864541767284835383935074472914557067476216898893787319, [1048447, 780287, 770047, 524287, 131071, 7927, 6121], 1048447, 3) [] (by decide +kernel)

def branch524 : Branch :=
  prove (19378421306379675741060807142944700448709118073450670511115837714202624, 18146783926901516295063165236256060459991320484981682677203648843125861, [2096893, 1521983, 783487, 770047, 524287, 131071, 127], 2096893, 3) [] (by decide +kernel)

def branch525 : Branch :=
  prove (6366942308329289762199123009187427564487756195496611464406368256, 5962278626537918345523370259978566498288674776406298313351248987, [1048573, 1048447, 783487, 770047, 131071, 7927, 127], 1048573, 2) [] (by decide +kernel)

def branch526 : Branch :=
  prove (4554556677344388750440709246937855542751014127819183620096, 4265085481205788684914014931942336926763199091506703132087, [786431, 783487, 770047, 524287, 131071, 8191, 7927, 127], 786431, 3) [] (by decide +kernel)

def branch527 : Branch :=
  prove (17936201632144359320044928231818090385450008607333690418371171433858664501346304, 16796223583876058651818265418833147905070923243050156550751207298752882959051759, [1194035203, 1048573, 1048447, 786431, 770047, 131071, 7927], 1194035203, 4) [] (by decide +kernel)

def branch528 : Branch :=
  prove (168642198226482070754119989144007199610017532476716021123526333487984226074624, 157923745902043743074937892022242789149285056877956463775930692283160787613537, [6291437, 4194271, 1048447, 786431, 770047, 7927, 6121, 127], 6291437, 4) [] (by decide +kernel)

def branch529 : Branch :=
  prove (26805032208293568299349050112868822614165081572244059485848280391221248, 25101379208286396744485861023839671151326009761832863267315669263343301, [4194271, 1048573, 1048447, 786431, 770047, 7927, 6121, 127], 4194271, 3) [branch528] (by decide +kernel)

def branch530 : Branch :=
  prove (19451236808756204501401339501103126867647250685064682179430764077121536, 18214971569939368951166796768694426178879080521214301819323029946059493, [2096893, 1521983, 786431, 770047, 524287, 131071, 6121, 127], 2096893, 4) [] (by decide +kernel)

def branch531 : Branch :=
  prove (6390866450314516631098090470257728305213653662004767331696246784, 5984682250690619834647275062541183235734174010652354906803987931, [1048573, 1048447, 786431, 770047, 131071, 7927, 6121, 127], 1048573, 3) [branch527, branch529] (by decide +kernel)

def branch532 : Branch :=
  prove (12271657681114891297149747220572115194501172711694925510400278528, 11491713376587784866107937650119718106676047162158532170472477479, [2013457, 1048447, 786431, 770047, 524287, 131071, 6121], 2013457, 3) [] (by decide +kernel)

def branch533 : Branch :=
  prove (108778163071504323459658365508206385878419672857430076202765115572456305721344, 101864540785704495235373950879747200900667761059195183517985182520262876334449, [4194271, 2096893, 1521983, 1048573, 770047, 6121, 127], 4194271, 3) [] (by decide +kernel)

def branch534 : Branch :=
  prove (8126406924329778837964490852683675518307563351955117965312, 7609926682303494946978533479149707012737511632492049406501, [1048573, 1048447, 770047, 131071, 7927, 6121, 127], 1048573, 2) [branch533] (by decide +kernel)

def branch535 : Branch :=
  prove (5813179879391118626501885474873712861908560345300992, 5443722079888739296138946698467666887597623306457801, [786431, 770047, 524287, 131071, 8191, 7927, 6121, 127], 786431, 3) [branch530, branch531, branch532] (by decide +kernel)

def branch536 : Branch :=
  prove (5767764411583375512232339494601261980174899717603328, 5401192947061019617952967650699476995086519601752777, [780287, 770047, 524287, 131071, 8191, 7927, 6121], 780287, 3) [branch523] (by decide +kernel)

def branch537 : Branch :=
  prove (5868431842304162485102086111445200229496436364935168, 5495462560744989692072193990423417184209992355295817, [783487, 780287, 524287, 131071, 8191, 7927, 47], 783487, 3) [] (by decide +kernel)

def branch538 : Branch :=
  prove (9438115680947928836051298718854320293040083535971432281264881664, 8838260328009372676770862879755777601109319671090820187131939721, [1521983, 1048447, 786431, 783487, 524287, 131071, 127, 47], 1521983, 4) [] (by decide +kernel)

def branch539 : Branch :=
  prove (5914639967046714945614700962716422278547589407178752, 5538733974946709337110611341830221956274356099701321, [786431, 783487, 524287, 131071, 8191, 7927, 127, 47], 786431, 3) [branch538] (by decide +kernel)

def branch540 : Branch :=
  prove (9586299675471774946647135705386592457820480493007150997544370176, 8977027261956042868845489500984364670315848394524264407960798683, [1155071, 1048573, 1048447, 786431, 131071, 7927, 6121, 127], 1155071, 4) [] (by decide +kernel)

def branch541 : Branch :=
  prove (7520853636483147869891740115758797046086107136, 7042873405227806809638240788867964203184203191, [783487, 524287, 131071, 8191, 7927, 127, 47], 783487, 2) [branch539] (by decide +kernel)

def branch542 : Branch :=
  prove (7391840463499855838142249393302552365504659456, 6922059379511666371415860639353823650895785271, [770047, 524287, 131071, 8191, 7927, 6121, 127], 770047, 2) [branch524, branch525, branch526, branch534, branch535, branch536] (by decide +kernel)

def branch543 : Branch :=
  prove (7549113664850916600655914274011117309451567104, 7069337429908485191344095488285347371780713783, [786431, 524287, 131071, 8191, 7927, 6121, 127, 47], 786431, 3) [branch540] (by decide +kernel)

def branch544 : Branch :=
  prove (5478682619135121083990426554878490623048941568, 5130488056496067122943148338850381044252121199, [570743, 524287, 131071, 8191, 6121, 127, 47], 570743, 4) [branch521, branch522] (by decide +kernel)

def branch545 : Branch :=
  prove (7490136214344268814713289943745405455471476736, 7014108161009678133871007419936025976448865591, [780287, 524287, 131071, 8191, 7927, 6121, 47], 780287, 3) [branch537] (by decide +kernel)

def branch546 : Branch :=
  prove (5399546860349833918086944299228990537728, 5056383084081658697425360576057838064329, [294911, 131071, 8191, 7927, 6121, 127, 47], 294911, 4) [branch519] (by decide +kernel)

def branch547 : Branch :=
  prove (8069000569385091165188033704975744892928, 7556190326467008304881907032409865590529, [440711, 131071, 8191, 7927, 127, 47], 440711, 4) [] (by decide +kernel)

def branch548 : Branch :=
  prove (4799011320868651217778880290254412054528, 4494012181816641776131981126343527345129, [262111, 131071, 7927, 6121, 127, 47], 262111, 2) [branch512, branch513, branch514] (by decide +kernel)

def branch549 : Branch :=
  prove (3571575267002233893734593364594176032768, 3344580923040826702854293373025009338569, [195071, 131071, 8191, 7927, 6121, 47], 195071, 3) [] (by decide +kernel)

def branch550 : Branch :=
  prove (3599258490651488413334160217690809040896, 3370504849998896995079768669609400735137, [196583, 131071, 7927, 6121, 127, 47], 196583, 3) [branch505] (by decide +kernel)

def branch551 : Branch :=
  prove (9599194418399704743265678754184872067072, 8989138818165211177260427791230695854793, [524287, 131071, 8191, 7927, 6121, 127, 47], 524287, 2) [branch541, branch542, branch543, branch544, branch545] (by decide +kernel)

def branch552 : Branch :=
  prove (7930584451138818567190199439492579852288, 7426570691676656843754530549487908607689, [433151, 131071, 8191, 7927, 6121, 127], 433151, 4) [] (by decide +kernel)

def branch553 : Branch :=
  prove (5287056300759212378126799626328386568192, 4951041412632992113144064132794279373513, [288767, 131071, 8191, 7927, 6121, 127], 288767, 3) [branch518] (by decide +kernel)

def branch554 : Branch :=
  prove (2771601802209197349711143407312372120323883008, 2595450694705257631127823119874512658398816279, [524287, 262111, 144383, 7927, 6121, 127], 524287, 3) [] (by decide +kernel)

def branch555 : Branch :=
  prove (4802652457386748584653215773689410881848966608060416, 4497420145217559786828118218956539581485912369474029, [786431, 577531, 524287, 8191, 7927, 6121, 127], 786431, 4) [] (by decide +kernel)

def branch556 : Branch :=
  prove (6106888398980138886328653683585371503002124288, 5718772715238285096630369630592562578898736659, [577531, 524287, 8191, 7927, 6121, 127], 577531, 3) [branch555] (by decide +kernel)

def branch557 : Branch :=
  prove (5286410908144373607084547819733375778816, 4950438776290958255932005027541237258217, [262111, 144383, 7927, 6121, 127], 262111, 3) [branch554] (by decide +kernel)

def branch558 : Branch :=
  prove (7142278567386547320209974181980199190528, 6688370809097009467478249882101748081129, [262111, 195071, 7927, 6121, 47], 262111, 3) [] (by decide +kernel)

def branch559 : Branch :=
  prove (20168519213711595070368956094087168, 18886802828919649522271118066549047, [144383, 8191, 7927, 6121, 127], 144383, 3) [branch556, branch557] (by decide +kernel)

def branch560 : Branch :=
  prove (36613550726842126600485842058215424, 34286853551255745177285449308722199, [262111, 7927, 6121, 127, 47], 262111, 2) [] (by decide +kernel)

def branch561 : Branch :=
  prove (18309010350036057936221463688249344, 17145454337348076868700592979094839, [131071, 8191, 7927, 6121, 127, 47], 131071, 2) [branch546, branch547, branch548, branch549, branch550, branch551, branch552, branch553] (by decide +kernel)

def branch562 : Branch :=
  prove (27248956810014601850392100254777344, 25517322085288330010866578976470839, [195071, 8191, 7927, 6121, 47], 195071, 3) [branch558] (by decide +kernel)

def branch563 : Branch :=
  prove (270434385007308750908825322848697589258348860014592, 253247079908964607915186234606696194867436618601401, [770047, 524287, 131071, 24481, 7927, 127], 770047, 2) [] (by decide +kernel)

def branch564 : Branch :=
  prove (351191594559441425610903895404828775944290304, 328872237550389272232975694479293075445312583, [524287, 131071, 24481, 7927, 127, 47], 524287, 2) [branch563] (by decide +kernel)

def branch565 : Branch :=
  prove (193429745440942347699755661140940849250566144, 181136380304515006046115376440197875432952903, [288767, 131071, 24481, 7927, 127], 288767, 3) [] (by decide +kernel)

def branch566 : Branch :=
  prove (5110510312943972903462474574987264, 4785766562353496696715844991249479, [24481, 7927, 127, 47], 24481, 2) [branch564, branch565] (by decide +kernel)

def branch567 : Branch :=
  prove (139686663437164748658916196352, 130810433561566455346343531209, [8191, 7927, 6121, 127, 47], 8191, 2) [branch559, branch560, branch561, branch562] (by decide +kernel)

def branch568 : Branch :=
  prove (2040998462219168703740800990965946908672, 1911280955678671536114609199015897849583, [524287, 18047, 12241, 8191, 991, 127], 524287, 3) [] (by decide +kernel)

def branch569 : Branch :=
  prove (2068139399216764032247992493505387692032, 1936698334155032214823951815947455198943, [524287, 18287, 12241, 8191, 991, 47], 524287, 4) [] (by decide +kernel)

def branch570 : Branch :=
  prove (1397459085680845842875898583494427429714230098309327724904953447186432, 1308640318764527706428992039452559407468993036943597246032048088505423, [12534271, 2029567, 1048447, 524287, 144383, 131071, 127], 12534271, 3) [] (by decide +kernel)

def branch571 : Branch :=
  prove (115189490405497240811252692285052114994272658121279696376168448, 107868364375191168952218763287274583756764227616003580067179027, [2096893, 524287, 144383, 131071, 24481, 991, 127], 2096893, 3) [] (by decide +kernel)

def branch572 : Branch :=
  prove (111504443896491055320453849054216280850687812255458574391574528, 104417527609845116529833716215114421830635312145892005219403667, [2029567, 1048573, 144383, 131071, 24481, 8191, 127], 2029567, 3) [] (by decide +kernel)

def branch573 : Branch :=
  prove (39877172675637719174011746805977551721679089502311677952, 37342694021856030005169337309944441278958832224196487119, [761087, 524287, 144383, 131071, 24481, 8191, 127], 761087, 4) [] (by decide +kernel)

def branch574 : Branch :=
  prove (54933387384148765178999363956905840254334581586517819392, 51441997457758297134006724848275321514623887635660751439, [1048447, 524287, 144383, 131071, 24481, 991, 127], 1048447, 3) [branch570, branch571] (by decide +kernel)

def branch575 : Branch :=
  prove (60512140431866082480159493760604369609387129922532671488, 56666192817629670585194822317450737305449588584326503307, [1048447, 577531, 131071, 24481, 991, 127], 1048447, 3) [] (by decide +kernel)

def branch576 : Branch :=
  prove (52394956530174853859227509573107908312414713544704, 49064947925606441845898481132832962958188528018737, [524287, 144383, 131071, 24481, 8191, 991, 127], 524287, 3) [branch572, branch573, branch574] (by decide +kernel)

def branch577 : Branch :=
  prove (57715919560975921056799663655807793623896588025856, 54047741867380678837551943319453188673771386235381, [577531, 131071, 24481, 8191, 991, 127], 577531, 3) [branch575] (by decide +kernel)

def branch578 : Branch :=
  prove (55745522583236020523405690553644736196654664040692898833891328, 52202535353425047932436466235452363782674047850585903675985521, [1048447, 770047, 524287, 190271, 131071, 24481, 127], 1048447, 3) [] (by decide +kernel)

def branch579 : Branch :=
  prove (72392269810759875388814321384699052781975492489679732736, 67791362544656427377077589076319190624304812369356550543, [1048447, 524287, 190271, 131071, 24481, 127, 47], 1048447, 3) [] (by decide +kernel)

def branch580 : Branch :=
  prove (69047077023142659806508593067752575980855028088832, 64658835920801363709446056001227711676703555229169, [524287, 190271, 131071, 24481, 8191, 127, 47], 524287, 3) [branch578, branch579] (by decide +kernel)

def branch581 : Branch :=
  prove (243226073212843101822395908344215623003638892258360955973451820836036018176, 227767297322311805741587781587509336443259668527355784905430685800344031251, [2096893, 2029567, 770047, 524287, 195071, 131071, 24481], 2096893, 3) [] (by decide +kernel)

def branch582 : Branch :=
  prove (115993499534474847952445811921926250446440731986624481720798390779904, 108621325609991451991869771889891060937901775878576439000669412221007, [2029567, 1048447, 770047, 524287, 195071, 131071, 24481], 2029567, 3) [branch581] (by decide +kernel)

def branch583 : Branch :=
  prove (57151817300270228911988074270941525707165629329307755010326528, 53519457899143734595541695292587562242538322646444507129190321, [1048447, 770047, 524287, 195071, 131071, 24481, 991], 1048447, 3) [branch582] (by decide +kernel)

def branch584 : Branch :=
  prove (77823602780363763052639553625979470600359318650719890061656064, 72877445828214178116466841709706573629070870469400252418328339, [1048573, 1048447, 195071, 131071, 24481, 991, 47], 1048573, 3) [] (by decide +kernel)

def branch585 : Branch :=
  prove (53876605636233939735100977067650522006949408157378543616, 50452453997613830084832617402243838296252179001726193103, [761087, 524287, 195071, 131071, 24481, 8191, 47], 761087, 4) [] (by decide +kernel)

def branch586 : Branch :=
  prove (52754176352145732657286373378741136131804628820766490624, 49401359824955297105258526685243050869814236230070166239, [745231, 524287, 195071, 131071, 24481, 8191], 745231, 3) [] (by decide +kernel)

def branch587 : Branch :=
  prove (55670680294150912501254692752042517189824615492588929024, 52132507649976207723223494996319768955664592069640569039, [786431, 524287, 195071, 131071, 24481, 8191, 991, 47], 786431, 4) [] (by decide +kernel)

def branch588 : Branch :=
  prove (54510874454689435157478553319708298081703269336493326336, 51046412359560125209516260996109066307155557359069659343, [770047, 524287, 195071, 131071, 24481, 8191, 991], 770047, 3) [branch583] (by decide +kernel)

def branch589 : Branch :=
  prove (35390144702154997448885284700429397503368356691968, 33140888629314618469335349814453958756873834603857, [262111, 195071, 131071, 24481, 991, 47], 262111, 3) [] (by decide +kernel)

def branch590 : Branch :=
  prove (70788930631193685533211635274305365485922006597632, 66289995752934723737013793958172769074037763096369, [524287, 195071, 131071, 24481, 8191, 991, 47], 524287, 3) [branch584, branch585, branch586, branch587, branch588] (by decide +kernel)

def branch591 : Branch :=
  prove (41809141937427015392554267915233552147490998030519674125418496, 39151894022678235453171514275288178490097183339887029319790793, [770047, 761087, 524287, 196583, 131071, 24481, 127], 770047, 4) [] (by decide +kernel)

def branch592 : Branch :=
  prove (43201373707290881697250827795357373762896853666248381740089344, 40455641954400571006564462594984748784495882850673702684440009, [786431, 770047, 524287, 196583, 131071, 24481, 991, 127], 786431, 4) [] (by decide +kernel)

def branch593 : Branch :=
  prove (57601721742946407298804079061748584538848629552501335951147008, 53940770202410217733108585796606368501756926378003253235097947, [1048573, 770047, 196583, 131071, 24481, 991, 127], 1048573, 3) [] (by decide +kernel)

def branch594 : Branch :=
  prove (54933387384148765178999363956905840254334581586517819392, 51442074326165386418598023977926542550453737010206493239, [770047, 524287, 196583, 131071, 24481, 991, 127], 770047, 3) [branch592, branch593] (by decide +kernel)

def branch595 : Branch :=
  prove (53163073142276783488660517266888366886763252297108553728, 49784270949906378553670391556741569321635158484940783047, [745231, 524287, 196583, 131071, 24481, 127], 745231, 3) [] (by decide +kernel)

def branch596 : Branch :=
  prove (71337614517729758637123093569369494180018104827904, 66803811100056732145697631414610462154198038574537, [524287, 196583, 131071, 24481, 991, 127, 47], 524287, 3) [branch591, branch594, branch595] (by decide +kernel)

def branch597 : Branch :=
  prove (482539106526356557960654373201734980052379102379118762941525934809758145667739062907292352512, 451870183302346000274423685076856794480690574534596211928875687727199746934407763933077166699, [1182789631, 100650623, 33554167, 1048573, 24481, 991, 127], 1182789631, 4) [] (by decide +kernel)

def branch598 : Branch :=
  prove (407966973560989548782800264858709025319203256576329849788137079992393901595967881216, 382037660340586804040408167119666603232752362989387934471058689664146833338622465429, [100650623, 33554167, 1048573, 288767, 24481, 991, 127], 100650623, 4) [branch597] (by decide +kernel)

def branch599 : Branch :=
  prove (28800860871473203649402039530874292269424314776250667975573504, 26970361026216466242364852462075027873521202986712893392881139, [1048573, 288767, 262111, 131071, 24481, 991, 127], 1048573, 3) [branch598] (by decide +kernel)

def branch600 : Branch :=
  prove (28051091430203624772254994360973195023489999108009099264, 26268271719811861681297215711733402215796576535169286319, [524287, 294911, 262111, 131071, 24481, 991, 127, 47], 524287, 4) [] (by decide +kernel)

def branch601 : Branch :=
  prove (366289398406892184722044653618307868029826565297956199302562252995482877952, 343009035047667781280566211462242751471477310793582811525267109857300888579, [12534271, 786431, 745231, 524287, 524221, 131071, 127], 12534271, 3) [] (by decide +kernel)

def branch602 : Branch :=
  prove (1028181190583422327494929498924248359845257329387373415824588738153174633631711232, 962832775607241492096540048463968243906259301686013422693525916462626955526584309, [6291437, 4194271, 745231, 524221, 24481, 127], 6291437, 3) [] (by decide +kernel)

def branch603 : Branch :=
  prove (38963964801498794092774386570967180710634358756171761897092899930112, 36487535105290783216557031154695550998887039003916597177632411122167, [1048573, 745231, 524221, 131071, 24481, 127], 1048573, 2) [branch602] (by decide +kernel)

def branch604 : Branch :=
  prove (29223029339629153150820777913412750898482701292740112812500179746816, 27365694825623905951974886410405738911459414815076426185876076068349, [786431, 745231, 524287, 524221, 131071, 24481, 127], 786431, 3) [branch601] (by decide +kernel)

def branch605 : Branch :=
  prove (39792985329190257796875969263966482427881898304175416405541685035008, 37263866681177307876268890009183424767743075441539430319099338169959, [1048573, 761087, 524221, 131071, 24481, 127, 47], 1048573, 3) [] (by decide +kernel)

def branch606 : Branch :=
  prove (29223029339629153150820777913412750898482701292740112812500179746816, 27365694850277989608923012460650492328265415964869507129147410871501, [770047, 761087, 524287, 524221, 131071, 24481, 127], 770047, 3) [] (by decide +kernel)

def branch607 : Branch :=
  prove (43834544009443729726231166870119126347724051939110169218750269620224, 41048560044264113405504226269222560212690734830416567390265047487693, [1155071, 761087, 524287, 524221, 131071, 24481, 127], 1155071, 4) [] (by decide +kernel)

def branch608 : Branch :=
  prove (356141838459159091247257666034171471988141472059471774975204669121245097329200872934080512, 333506399180609799148988168137887944373052912149320473877900000759660218294259534434206649, [67108351, 64946143, 1048573, 770047, 524221, 24481, 127], 67108351, 2) [] (by decide +kernel)

def branch609 : Branch :=
  prove (4080636907623632919611866653898220981504653344864863491075687906473835997448634368, 3821282389328668724350269678426797562882878607245431444712054719195145054713626983, [49938431, 2029567, 1048573, 770047, 524221, 131071, 24481], 49938431, 3) [] (by decide +kernel)

def branch610 : Branch :=
  prove (3048647220933049240265445176821360713141339676990866794586911487987853364671021056, 2854883225678556912802073387007724824712504922741764019865064886335828056703424699, [37309043, 2029567, 1048573, 770047, 524221, 131071], 37309043, 3) [] (by decide +kernel)

def branch611 : Branch :=
  prove (793736621512740048171401202895255269933632084037578167351242035886076913403297792, 743288861263977042992199980096402584523097504271915841854636350875540477754833159, [4700351, 4194271, 1048573, 770047, 524221, 991, 127], 4700351, 3) [] (by decide +kernel)

def branch612 : Branch :=
  prove (81713356711392799029249990346076964961668266734223122806012169274234241024, 76519872827575794769168251970647567259028995269103097065906109849449315993, [2029567, 1048573, 770047, 524221, 131071, 24481, 127], 2029567, 2) [branch608, branch609, branch610] (by decide +kernel)

def branch613 : Branch :=
  prove (30196147370111254113461631264717110918311085896837412230070821453824, 28276965401851522422712427899099350445100362169723423683603224702413, [786431, 770047, 524287, 524221, 131071, 24481, 991, 127], 786431, 3) [] (by decide +kernel)

def branch614 : Branch :=
  prove (1575100599794590374128609749571270489016994396826026000948002333005747133616226304, 1474991351630320350605072104202245847508463963485418910643619329381820600619475727, [18874343, 2029567, 1048573, 524221, 131071, 24481, 127, 47], 18874343, 4) [] (by decide +kernel)

def branch615 : Branch :=
  prove (41118079694339882930374361782342762871999055361731207264656594829312, 38504743791373327110359288016760409681837890494208015279829522270567, [1048573, 786431, 524221, 131071, 24481, 991, 127, 47], 1048573, 3) [branch614] (by decide +kernel)

def branch616 : Branch :=
  prove (52284342059249729067960563382902479644774189455326343872905216, 48961375875789900335006234516137346673564356560471313160124057, [1048573, 524221, 131071, 24481, 991, 127, 47], 1048573, 2) [] (by decide +kernel)

def branch617 : Branch :=
  prove (38396386935057645306220539429622791186410377371263392423084032, 35956066586708207614797010671119717362489985986975874149929523, [770047, 524287, 524221, 131071, 24481, 991, 127], 770047, 2) [branch611, branch612, branch613] (by decide +kernel)

def branch618 : Branch :=
  prove (38906977186853624632101131709272030430910515368221682215944192, 36434206390964171271529030131324439809031427556784772764293683, [780287, 524287, 524221, 131071, 24481, 991, 47], 780287, 3) [] (by decide +kernel)

def branch619 : Branch :=
  prove (37159003371720826658656791576910337954817074194259787003199488, 34797324654831645690435507260529835308449711182642121414181379, [745231, 524287, 524221, 131071, 24481, 127], 745231, 2) [branch603, branch604] (by decide +kernel)

def branch620 : Branch :=
  prove (49862329276951106043026589809496019970716601265457987584, 46693340259371450852736275410617426420062653301650255309, [524287, 524221, 131071, 24481, 991, 127, 47], 524287, 2) [branch605, branch606, branch607, branch615, branch616, branch617, branch618, branch619] (by decide +kernel)

def branch621 : Branch :=
  prove (73244516512198353571999151942541120339112775448690425856, 68589519661952130141289667279868065877730930250745151663, [770047, 524287, 262111, 131071, 24481, 991, 127], 770047, 2) [] (by decide +kernel)

def branch622 : Branch :=
  prove (95116819356973011516164124759159325573357473103872, 89071861408397318788709867423505404056805532974929, [524287, 262111, 131071, 24481, 991, 127, 47], 524287, 2) [branch621] (by decide +kernel)

def branch623 : Branch :=
  prove (53503210888297318977842320177027120635013578620928, 50102847714728501147839285947836589913151721357137, [294911, 262111, 131071, 24481, 991, 127, 47], 294911, 4) [branch600] (by decide +kernel)

def branch624 : Branch :=
  prove (99935448704099376409964579721656624436215808, 93584139842503136346883445770795314318662351, [144383, 131071, 24481, 8191, 991, 127], 144383, 3) [branch576, branch577] (by decide +kernel)

def branch625 : Branch :=
  prove (181420935357996008903816461103743220469202944, 169891417121533280033092309028271546036437167, [262111, 131071, 24481, 991, 127, 47], 262111, 2) [branch599, branch620, branch622, branch623] (by decide +kernel)

def branch626 : Branch :=
  prove (131696847959790534604088960776810790979108864, 123327177520711678354500599864630844702812687, [190271, 131071, 24481, 8191, 127, 47], 190271, 3) [branch580] (by decide +kernel)

def branch627 : Branch :=
  prove (135019170057666178766654272602663737270206464, 126438373930566128355297373305408619847598287, [195071, 131071, 24481, 8191, 991, 47], 195071, 3) [branch589, branch590] (by decide +kernel)

def branch628 : Branch :=
  prove (136065701518497006677862345827807415351902208, 127418400799670280105548356939253619018205751, [196583, 131071, 24481, 991, 127, 47], 196583, 3) [branch596] (by decide +kernel)

def branch629 : Branch :=
  prove (204123469693479577348012758580405020125036544, 191151259255538688371870260873586342859138767, [294911, 131071, 24481, 8191, 991, 127, 47], 294911, 4) [] (by decide +kernel)

def branch630 : Branch :=
  prove (199846499105292478558110320434592141298106368, 187146145816071744100662746560481957346620591, [262111, 144383, 24481, 991, 127], 262111, 3) [] (by decide +kernel)

def branch631 : Branch :=
  prove (148732054516647900047642597163871773086711808, 139279869255723457594150503543536043514246351, [195071, 144383, 24481, 8191, 991], 195071, 4) [] (by decide +kernel)

def branch632 : Branch :=
  prove (389334620844802050300622479592142143488, 364591165776149051545764820002490743089, [73727, 24481, 8191, 991, 127, 47], 73727, 4) [] (by decide +kernel)

def branch633 : Branch :=
  prove (762446965821070681838719022534611697664, 713995772081567519488547777699073893681, [144383, 24481, 8191, 991, 127], 144383, 3) [branch630, branch631] (by decide +kernel)

def branch634 : Branch :=
  prove (692150437057425867201106630386030477312, 648165918719677083499327800162036488497, [131071, 24481, 8191, 991, 127, 47], 131071, 2) [branch624, branch625, branch626, branch627, branch628, branch629] (by decide +kernel)

def branch635 : Branch :=
  prove (571835224365803011379039266900958773248, 535495592773364606517778223223645545009, [108287, 24481, 8191, 991, 127], 108287, 4) [] (by decide +kernel)

def branch636 : Branch :=
  prove (5963584789510692298943445382201344, 5584681853132156022347137877304209, [27647, 12241, 8191, 991, 127, 47], 27647, 5) [] (by decide +kernel)

def branch637 : Branch :=
  prove (5280688759288222253426411669815296, 4945151244132394530440202639501007, [24481, 8191, 991, 127, 47], 24481, 2) [branch632, branch633, branch634, branch635] (by decide +kernel)

def branch638 : Branch :=
  prove (10519100948164693360636355049160704, 9850912573939156246312542874904849, [48767, 12241, 8191, 991, 47], 48767, 3) [] (by decide +kernel)

def branch639 : Branch :=
  prove (3944662855561760010238633143435264, 3693965965501780923089742480640289, [18287, 12241, 8191, 991, 47], 18287, 4) [branch569] (by decide +kernel)

def branch640 : Branch :=
  prove (5916994283342640015357949715152896, 5541049948032993520056582598919657, [27431, 12241, 8191, 991, 47], 27431, 5) [] (by decide +kernel)

def branch641 : Branch :=
  prove (5209395209369061403298187416961024, 4878417394672441886646713540343869, [18047, 16381, 6121, 991, 127], 18047, 3) [] (by decide +kernel)

def branch642 : Branch :=
  prove (215696787815056868451368828928, 201999560644270843937755918447, [12241, 8191, 991, 127, 47], 12241, 2) [branch568, branch636, branch637, branch638, branch639, branch640] (by decide +kernel)

def branch643 : Branch :=
  prove (13214555698520883134988288, 12375909255226785573168191, [6143, 6121, 991, 127, 47], 6143, 3) [branch504] (by decide +kernel)

def branch644 : Branch :=
  prove (7882140962041099888408790444266739512919963725725696, 7381173621609914420179835151029816818691535147015679, [4194271, 524287, 195071, 8191, 7927, 6143, 3061, 47], 4194271, 4) [] (by decide +kernel)

def branch645 : Branch :=
  prove (674998603524409473626376643376540088905687015492597536398973488978940919808, 632097458106186034171702717316690738120473059589368735408442080706484270377, [100646911, 67108351, 16777183, 3145327, 7927, 3061, 127, 47], 100646911, 4) [] (by decide +kernel)

def branch646 : Branch :=
  prove (5956714404555888416938412484779869620986798866956288, 5578121691018104089819598585628437604162534492364279, [3145327, 524287, 131071, 7927, 6143, 3061, 127, 47], 3145327, 4) [branch645] (by decide +kernel)

def branch647 : Branch :=
  prove (1893829325449011491627713384670810046197661696, 1773463201447132234524295434347028974781488377, [524287, 196583, 131071, 7927, 6143, 3061, 127, 47], 524287, 4) [branch646] (by decide +kernel)

def branch648 : Branch :=
  prove (8155563287903268315017610868543769069093328630562808659968, 7637218067332317068850143478258498328983721705150933376033, [4194271, 770047, 524287, 262111, 7927, 6143, 3061, 127], 4194271, 3) [] (by decide +kernel)

def branch649 : Branch :=
  prove (98133780486466726373816371376671853279389409015409065762482028544, 91896656171690848324622232873843692043349709392745354000178532237, [24351727, 1048573, 262111, 131071, 6143, 3061, 127, 47], 24351727, 4) [] (by decide +kernel)

def branch650 : Branch :=
  prove (6224481899486639109930248312693879120405793205752856313856, 5828871833215124061581572892740559115673917340316704274179, [2350847, 1048573, 262111, 131071, 7927, 6143, 127, 47], 2350847, 4) [] (by decide +kernel)

def branch651 : Branch :=
  prove (4029848743648365585136971445175137192703097251061980725248, 3773722338940923915770829431269646380453826104109386328131, [1521983, 1048573, 262111, 131071, 6143, 3061, 127, 47], 1521983, 4) [branch649] (by decide +kernel)

def branch652 : Branch :=
  prove (6245833438181382563263886864566889813239592888425317924864, 5848866338371370623111350799940415111708025246714829674627, [2358911, 1048573, 262111, 131071, 7927, 3061, 127, 47], 2358911, 4) [] (by decide +kernel)

def branch653 : Branch :=
  prove (2647760254804495701096050579490413297842222553628672, 2479477325923432729387141269823412206610603471989757, [1048573, 262111, 131071, 7927, 6143, 3061, 127, 47], 1048573, 3) [branch650, branch651, branch652] (by decide +kernel)

def branch654 : Branch :=
  prove (1985823978762022673845021190044579315001759310544896, 1859610950218335895359368299554247424887903368750079, [786431, 524287, 262111, 131071, 7927, 6143, 3061, 127, 47], 786431, 4) [] (by decide +kernel)

def branch655 : Branch :=
  prove (3843170576085584408098018304073090876469469251633152, 3598912368467358892295366589898506237003838649392447, [1521983, 524287, 262111, 131071, 6143, 3061, 127, 47], 1521983, 4) [] (by decide +kernel)

def branch656 : Branch :=
  prove (1944452645871147201473249915251983912605889324908544, 1820869006159191208400731254193755799037239535821823, [770047, 524287, 262111, 131071, 7927, 6143, 3061, 127], 770047, 3) [branch648] (by decide +kernel)

def branch657 : Branch :=
  prove (2525105767265348655503617846227746728263548928, 2364620609078655209877749350615943960611806209, [524287, 262111, 131071, 7927, 6143, 3061, 127, 47], 524287, 3) [branch653, branch654, branch655, branch656] (by decide +kernel)

def branch658 : Branch :=
  prove (2524787894301177221079669102831271830337093632, 2364322938222427244576584279849091735968814147, [524221, 131071, 7927, 6143, 3061, 127, 47], 524221, 3) [] (by decide +kernel)

def branch659 : Branch :=
  prove (2916678968806720802209874872877975868908833987362816, 2731305412976199969277457971200023574233150116272031, [1048447, 524287, 288767, 131071, 7927, 6143, 3061, 127], 1048447, 4) [] (by decide +kernel)

def branch660 : Branch :=
  prove (4359884909543338969876414106155284646431420258975744, 4082792192921412776573292101947138481055640872902623, [770047, 587711, 524287, 131071, 8191, 7927, 6143, 127], 770047, 4) [] (by decide +kernel)

def branch661 : Branch :=
  prove (5834070104374229474228615543551795462849754126352384, 5463287818453933261914972973155836904184316283543583, [786431, 770047, 524287, 131071, 8191, 7927, 6143, 3061, 127], 786431, 4) [] (by decide +kernel)

def branch662 : Branch :=
  prove (7418403758206977175685393706705469084230746112, 6946938534282007273257250760913337475486490593, [770047, 524287, 131071, 8191, 7927, 6143, 3061, 127], 770047, 3) [branch661] (by decide +kernel)

def branch663 : Branch :=
  prove (5661835248638187450491935705508337982088675328, 5302003894465419353069737434139914162454552609, [587711, 524287, 131071, 8191, 7927, 6143, 127, 47], 587711, 4) [branch660] (by decide +kernel)

def branch664 : Branch :=
  prove (3584410068680451656828706571719473627136, 3356601962136872804383911810242220612127, [195071, 131071, 8191, 7927, 6143, 3061, 47], 195071, 4) [branch644] (by decide +kernel)

def branch665 : Branch :=
  prove (4816257032900521574980960552649968582656, 4510164488302504563107132831094312772607, [262111, 131071, 7927, 6143, 3061, 127, 47], 262111, 3) [branch657, branch658] (by decide +kernel)

def branch666 : Branch :=
  prove (9633690053356384505492376717692233580544, 9021447436691536066314459715982709465119, [524287, 131071, 8191, 7927, 6143, 3061, 127, 47], 524287, 3) [branch662, branch663] (by decide +kernel)

def branch667 : Branch :=
  prove (3612192774675391181235720414487476436992, 3382619064457314857176118107729218872071, [196583, 131071, 7927, 6143, 3061, 127, 47], 196583, 4) [branch647] (by decide +kernel)

def branch668 : Branch :=
  prove (5306055849700196153415723114041425526784, 4968836366248075567888251260865096910879, [288767, 131071, 8191, 7927, 6143, 3061, 127], 288767, 4) [branch659] (by decide +kernel)

def branch669 : Branch :=
  prove (18374805552208680163368943629631488, 17207078254260616926062366062829537, [131071, 8191, 7927, 6143, 3061, 127, 47], 131071, 3) [branch664, branch665, branch666, branch667, branch668] (by decide +kernel)

def branch670 : Branch :=
  prove (20240996741104874242461101967015936, 18954685472643915539178480359877601, [144383, 8191, 7927, 6143, 3061, 127], 144383, 4) [] (by decide +kernel)

def branch671 : Branch :=
  prove (17112871214941777441062912, 16027419158010574945026017, [7927, 6143, 3061, 127, 47], 7927, 3) [branch669, branch670] (by decide +kernel)

def branch672 : Branch :=
  prove (2150806591556133322752, 2014636050012499686337, [6121, 991, 127, 47], 6121, 2) [branch566, branch567, branch641, branch642, branch643] (by decide +kernel)

def branch673 : Branch :=
  prove (114137682149376, 106963499824541, [1523, 991, 383, 47], 1523, 3) [branch482] (by decide +kernel)

def branch674 : Branch :=
  prove (1115113641912820700566145507138513928192, 1044252003879766251245329015892895149471, [126943, 108193, 8191, 6121, 127], 126943, 4) [] (by decide +kernel)

def branch675 : Branch :=
  prove (195049547540414033668144696375593988798808064, 182653849008817375507214152547839383910801471, [144383, 131071, 126943, 8191, 6121, 1151, 127], 144383, 5) [] (by decide +kernel)

def branch676 : Branch :=
  prove (354089282780037976457396544329009388796772352, 331587396144630123432616088725589084284466207, [262111, 131071, 126943, 6121, 1151, 127, 47], 262111, 4) [] (by decide +kernel)

def branch677 : Branch :=
  prove (10306612583995606970498784656621568, 9651751997631697533531088110070847, [126943, 8191, 6121, 1151, 127, 47], 126943, 4) [branch675, branch676] (by decide +kernel)

def branch678 : Branch :=
  prove (2189753789898457328518296351277056, 2050606770075832047068182434550513, [18047, 12241, 3967, 1151, 127], 18047, 5) [] (by decide +kernel)

def branch679 : Branch :=
  prove (78633213684048515094747807744, 73637311645809288949742227427, [7933, 6121, 1151, 127, 47], 7933, 4) [] (by decide +kernel)

def branch680 : Branch :=
  prove (121329443145969488503894966272, 113625908465442015130945998479, [12241, 3967, 1151, 127, 47], 12241, 4) [branch678] (by decide +kernel)

def branch681 : Branch :=
  prove (12844366821961534644682752, 12030274733835858348266987, [7933, 3061, 1151, 127, 47], 7933, 4) [] (by decide +kernel)

def branch682 : Branch :=
  prove (1543243107236733787370336406208512, 1445162159166331680915588924052241, [16381, 6121, 4603, 127, 47, 31], 16381, 4) [] (by decide +kernel)

def branch683 : Branch :=
  prove (94203583642823451798946185216, 88221852094886251200512113061, [8191, 6121, 4603, 127, 47, 31], 8191, 4) [branch682] (by decide +kernel)

def branch684 : Branch :=
  prove (12806700818935733633140576635058496483622912, 11992894898292680533085353173755728712964337, [131071, 63487, 12241, 8191, 6143, 1151, 127, 47], 131071, 5) [] (by decide +kernel)

def branch685 : Branch :=
  prove (713081399472328316818405908837818415358924863796685310731564875776, 667760133113676545431166463730191279410720667079328013049308188467, [1048573, 770047, 253951, 131071, 24571, 16381, 6121, 1151, 127], 1048573, 5) [] (by decide +kernel)

def branch686 : Branch :=
  prove (74173087745769957318556892235751441556655105149045071826411542536558694140739584, 69458840577823731542355264910575407534833042451418836341381672903837134218326897, [16777183, 8126431, 786271, 783487, 131071, 16381, 1151, 127, 47], 16777183, 5) [] (by decide +kernel)

def branch687 : Branch :=
  prove (680048713273768295626637613404317115777164857984925537665024, 636827510448654071229343559037083044681410514174337898314479, [770047, 524287, 253951, 131071, 24571, 16381, 6121, 1151, 127], 770047, 5) [branch685] (by decide +kernel)

def branch688 : Branch :=
  prove (691917914552648892541663702069119857990695827082069351071744, 647942366737205173587150780457929299676908395875718595016559, [783487, 524287, 253951, 131071, 24571, 16381, 1151, 127, 47], 783487, 5) [branch686] (by decide +kernel)

def branch689 : Branch :=
  prove (883125095154806318082298263750204033744863772108914688, 826998235755290354003513498574870163355497150400349457, [524287, 253951, 131071, 24571, 16381, 6121, 1151, 127, 47], 524287, 5) [branch687, branch688] (by decide +kernel)

def branch690 : Branch :=
  prove (2517182709389631391028756123229395081546302488576, 2357211173820242851481862115460062485031594406461, [379501, 131071, 24571, 16381, 1151, 127, 47], 379501, 5) [] (by decide +kernel)

def branch691 : Branch :=
  prove (2059445189153451865682742588997632, 1928661990823110040378983871486621, [16381, 6143, 6121, 1151, 127, 47, 31], 16381, 5) [branch689, branch690] (by decide +kernel)

def branch692 : Branch :=
  prove (125713904843941635067924709376, 117737744388200356533727115041, [8191, 6143, 6121, 1151, 127, 47, 31], 8191, 5) [branch684, branch691] (by decide +kernel)

def branch693 : Branch :=
  prove (32310733449906376243864644077878247424, 30257480059540611656143526222927172371, [16381, 12241, 7873, 1151, 47], 16381, 4) [] (by decide +kernel)

def branch694 : Branch :=
  prove (48286618014931504285331108308791066624, 45219056793700855500521925734905079471, [24481, 8191, 7873, 1151, 47], 24481, 4) [] (by decide +kernel)

def branch695 : Branch :=
  prove (1878383027425571241984, 1759611799229641516451, [4603, 3061, 127, 47, 31], 4603, 4) [branch683] (by decide +kernel)

def branch696 : Branch :=
  prove (1618901792533593980928, 1516484902790351487239, [3967, 3061, 1151, 127, 47], 3967, 4) [branch674, branch677, branch679, branch680, branch681] (by decide +kernel)

def branch697 : Branch :=
  prove (2497710880516799987712, 2339905240730965831457, [6121, 1151, 127, 47, 31], 6121, 4) [branch692, branch693, branch694] (by decide +kernel)

def branch698 : Branch :=
  prove (67828349167201213679691407800655409863970571419648, 63517490353343050103752689007557181905610176133723, [1015423, 524287, 131071, 8191, 6143, 4603, 1531, 127, 47], 1015423, 5) [] (by decide +kernel)

def branch699 : Branch :=
  prove (66798055952194564713549618485140601230589952, 62552739452763085043132457121374227199512101, [524287, 131071, 8191, 7933, 6143, 4603, 1531, 127, 47], 524287, 5) [branch698] (by decide +kernel)

def branch700 : Branch :=
  prove (407989363037700096, 382274994401399417, [3061, 1151, 127, 47, 31], 3061, 4) [branch695, branch696, branch697] (by decide +kernel)

def branch701 : Branch :=
  prove (132546985721856, 124233086072701, [1523, 1151, 383, 47, 31], 1523, 5) [] (by decide +kernel)

def branch702 : Branch :=
  prove (178354956157806576678036710939222200495990898688, 167019183622741970395256723123141408092640105171, [131071, 126943, 16381, 6121, 6091, 47], 131071, 3) [] (by decide +kernel)

def branch703 : Branch :=
  prove (265224618641894496715312892170606060356709122048, 248368259180842903401285434311591541933338233011, [194911, 126943, 16381, 6121, 47], 194911, 3) [] (by decide +kernel)

def branch704 : Branch :=
  prove (688429832103981959024994533777544089203745443806906993153687971748372264467300352, 644675052793907605345914270680213446515819350889155175318636174626795746033902317, [33548287, 16777183, 4194271, 2031103, 194911, 6121, 47], 33548287, 3) [] (by decide +kernel)

def branch705 : Branch :=
  prove (15332839272484346116473154402617882444708348914650361030035891655905640448, 14358324700367226819526730416066011635333925040231455611812096600194639539, [12535807, 4194271, 2031103, 524287, 194911, 16381, 47], 12535807, 3) [] (by decide +kernel)

def branch706 : Branch :=
  prove (1223123333771891378399633625739791359656142541003368991455189139456, 1145384952110959176343950606136965225719726304037024151042856403277, [4194271, 2031103, 524287, 194911, 16381, 6121, 47], 4194271, 3) [branch704, branch705] (by decide +kernel)

def branch707 : Branch :=
  prove (291617552169218252511909963335661435323255749985544330805248, 273083201374198085041226617482982197793067330183725408072787, [2031103, 524287, 194911, 131071, 16381, 6121, 47], 2031103, 3) [branch706] (by decide +kernel)

def branch708 : Branch :=
  prove (143575883937611393858665023226610471607192812374720512, 134450690769595675375018705345313456675051600132403629, [524287, 194911, 131071, 16381, 6121, 3967, 47], 524287, 3) [branch707] (by decide +kernel)

def branch709 : Branch :=
  prove (410773898899873906684870786361533560582712590336, 384667903375768665137502834889229686235719256899, [292367, 131071, 16381, 6121, 3967, 47], 292367, 4) [] (by decide +kernel)

def branch710 : Branch :=
  prove (552363096197573014727045505778056251510869721088, 517259107686092549152788368785999878699611706571, [393143, 131071, 6121, 6091, 3967, 47], 393143, 4) [] (by decide +kernel)

def branch711 : Branch :=
  prove (273849265933249271123247190907689040388475060224, 256444830349781084358411910547683724134017437267, [194911, 131071, 16381, 6121, 3967, 47], 194911, 3) [branch708] (by decide +kernel)

def branch712 : Branch :=
  prove (405715937577022069055357519414051206774847963136, 379931375477090745965725547419709436445392067699, [288767, 131071, 16381, 6121, 6091, 3967], 288767, 4) [] (by decide +kernel)

def branch713 : Branch :=
  prove (1404989256347732674864796374300653835517952, 1315702194077199769938135408200069386201997, [131071, 16381, 6121, 6091, 3967, 47], 131071, 3) [branch709, branch710, branch711, branch712] (by decide +kernel)

def branch714 : Branch :=
  prove (1360740327131703008102697074426438907592704, 1274264968015365491949071290545898086477101, [126943, 16381, 6121, 6091, 47], 126943, 3) [branch702, branch703] (by decide +kernel)

def branch715 : Branch :=
  prove (103018983519066583875928651960767187373955084416188416, 96471727147813083828853937667061769385077062016281999, [524287, 131071, 126943, 18047, 8191, 6121, 6091], 524287, 4) [] (by decide +kernel)

def branch716 : Branch :=
  prove (196493117368825118781907371446165442226324242432, 184005567843210081174726700580143641526639153777, [131071, 126943, 18047, 8191, 6121, 6091], 131071, 4) [branch715] (by decide +kernel)

def branch717 : Branch :=
  prove (79078904825012525523717844824031548814899166190764032, 74053195544485293664704551568376303018241932658708719, [262111, 194911, 131071, 18047, 6121, 3967], 262111, 4) [] (by decide +kernel)

def branch718 : Branch :=
  prove (301698910484878698891000201532289818149871681536, 282526088353732936293038260768820473075307532529, [194911, 131071, 18047, 8191, 6121, 3967], 194911, 4) [branch717] (by decide +kernel)

def branch719 : Branch :=
  prove (37880290948728087657064798172061181992555153463443456, 35473119058139964243569546116968002597239683069970021, [194911, 131071, 95203, 8191, 6121, 47], 194911, 4) [] (by decide +kernel)

def branch720 : Branch :=
  prove (15574338379757924186256604898971877376, 14584978057299166587663054407884440247, [23801, 8191, 6121, 6091, 47], 23801, 4) [branch719] (by decide +kernel)

def branch721 : Branch :=
  prove (11809329429370263663287085338065895424, 11058993277596658098716656564812003409, [18047, 8191, 6121, 6091, 3967], 18047, 4) [branch716, branch718] (by decide +kernel)

def branch722 : Branch :=
  prove (654328979907483580634257831231488, 612788456674054308124156733241647, [8191, 6121, 6091, 3967, 47], 8191, 3) [branch713, branch714, branch720, branch721] (by decide +kernel)

def branch723 : Branch :=
  prove (633721450999264493255883988402176, 593486854693599417207781145746061, [7933, 6121, 6091, 47], 7933, 3) [] (by decide +kernel)

def branch724 : Branch :=
  prove (977819259280690184829661177970688, 915778720320729921346331653230497, [12241, 6091, 3967, 47], 12241, 3) [] (by decide +kernel)

def branch725 : Branch :=
  prove (355191868703630260262824145737057209652442658081889760142686158848, 332616821656060651830442069402271969636632210483824334631887190417, [2350847, 1048573, 194911, 131071, 16381, 6143, 3967, 47], 2350847, 5) [] (by decide +kernel)

def branch726 : Branch :=
  prove (633716560803298511419315904468880343111664374897247260585620406272, 593439338750751182962362114112035643476503157414412922593780079281, [4194271, 1048573, 194911, 16381, 6143, 3967, 3061, 47], 4194271, 4) [] (by decide +kernel)

def branch727 : Branch :=
  prove (226599976833573145213570451959489633883739435020362073505792, 212198044876860120683338209251317091541966178897863117414949, [1572607, 524287, 194911, 131071, 16381, 3967, 3061, 47], 1572607, 4) [] (by decide +kernel)

def branch728 : Branch :=
  prove (110957631501772427283480371071812602754727042249918462820352, 103905468984489771031060231843905675347125143256873967861029, [770047, 524287, 194911, 131071, 16381, 6143, 3967, 3061], 770047, 4) [] (by decide +kernel)

def branch729 : Branch :=
  prove (144091837783842601089127393450554514464977562762215424, 134933931285349817648871084289537749445326250549478107, [524287, 194911, 131071, 16381, 6143, 3967, 3061, 47], 524287, 4) [branch725, branch726, branch727, branch728] (by decide +kernel)

def branch730 : Branch :=
  prove (1365630279303688873208587197856262765150208, 1278844910720207517896282460026703470875483, [126943, 16381, 6143, 6091, 3061, 47], 126943, 4) [] (by decide +kernel)

def branch731 : Branch :=
  prove (16135950161662430924912051321120489472, 15110942168401779345109507961625185971, [24571, 8191, 6091, 3967, 3061, 47], 24571, 4) [] (by decide +kernel)

def branch732 : Branch :=
  prove (10757737894691272318570292395515052032, 10074166442578224225804356758755531781, [16381, 6143, 6091, 3967, 3061, 47], 16381, 4) [branch729, branch730] (by decide +kernel)

def branch733 : Branch :=
  prove (656680374477552943387272152088576, 614990931113987194054353016223401, [8191, 6143, 6091, 3967, 3061, 47], 8191, 4) [branch731, branch732] (by decide +kernel)

def branch734 : Branch :=
  prove (80161178525091912034579120128, 75081300343546232945226836311, [6143, 6091, 3967, 3061, 47], 6143, 4) [branch733] (by decide +kernel)

def branch735 : Branch :=
  prove (56160745168272296982806963684493903961132593568564165791937204322304, 52591315156664501019056965725394195884637222702328043980639530992793, [24952831, 16248703, 770047, 131071, 16381, 6143, 6121], 24952831, 4) [] (by decide +kernel)

def branch736 : Branch :=
  prove (138514197965310963317093169437072231086681893705351168, 129710611162614145997495036533961458273446692335282201, [770047, 131071, 126943, 16381, 6143, 6121, 1523], 770047, 4) [branch735] (by decide +kernel)

def branch737 : Branch :=
  prove (140931749625277328202115573491409429268879632874078208, 131974512734888999509301891558416383750976146440013721, [783487, 131071, 126943, 16381, 6143, 1523, 47], 783487, 4) [] (by decide +kernel)

def branch738 : Branch :=
  prove (179877355652259292040357444519136769508760354816, 168445057460926600580867189319562907554274858983, [131071, 126943, 16381, 6143, 6121, 1523, 47], 131071, 4) [branch736, branch737] (by decide +kernel)

def branch739 : Branch :=
  prove (10810714279596186660257276763844902912, 10123784730753785993457308770373109511, [16381, 6143, 6121, 3967, 1523, 47], 16381, 4) [branch738] (by decide +kernel)

def branch740 : Branch :=
  prove (16215411505203119192762898586326269952, 15185368086157821600954736206387746401, [24571, 8191, 6121, 3967, 1523, 47], 24571, 4) [] (by decide +kernel)

def branch741 : Branch :=
  prove (659914191160797623016559441084416, 618019945714778462453898343835731, [8191, 6143, 6121, 3967, 1523, 47], 8191, 4) [branch739, branch740] (by decide +kernel)

def branch742 : Branch :=
  prove (986165713890440002559658285858816, 923596893602075834317930610046781, [12241, 6143, 3967, 1523, 47], 12241, 4) [] (by decide +kernel)

def branch743 : Branch :=
  prove (3143889877901201900510517943138647075621187878912, 2944078447311096569453187625356377051852415928873, [770047, 524287, 9137, 8191, 7933, 6121], 770047, 4) [] (by decide +kernel)

def branch744 : Branch :=
  prove (4082719360223261277882051434636083822854144, 3823245136090519889634253007097459053606359, [524287, 9137, 8191, 7933, 6121, 47], 524287, 4) [branch743] (by decide +kernel)

def branch745 : Branch :=
  prove (153949999541066054664199042639613269999018328054562816, 144165689795554629548224980278905754343225998703880639, [770047, 524287, 36551, 12241, 8191, 7933], 770047, 4) [] (by decide +kernel)

def branch746 : Branch :=
  prove (199922601631412658255328294651259752637521723392, 187216741050292552984720387559338266811280348737, [524287, 36551, 12241, 8191, 7933, 47], 524287, 4) [branch745] (by decide +kernel)

def branch747 : Branch :=
  prove (24688062416172988685820188159334943634699587883630592, 23119055336529603186353806423879230226451773874659777, [380777, 97927, 8191, 1523, 47], 380777, 4) [] (by decide +kernel)

def branch748 : Branch :=
  prove (3597159498945908921757130253580401965332853133882207068222566030114816, 3368533546754356707403275533655374513621119110388923919571521479048737, [770047, 524287, 391711, 262111, 131071, 63463, 1523], 770047, 3) [] (by decide +kernel)

def branch749 : Branch :=
  prove (4671344512219899177398201480401743742380803708187291010719547392, 4374451879890911473459770031771274368475065951024968501366178271, [524287, 391711, 262111, 131071, 63463, 1523, 47], 524287, 3) [branch748] (by decide +kernel)

def branch750 : Branch :=
  prove (11923955508052752472832354522976329695127404373566034018304, 11166143409102515305364686558778006751438252290531014856963, [524221, 131071, 63463, 12241, 1523, 47], 524221, 3) [] (by decide +kernel)

def branch751 : Branch :=
  prove (8909882568778799395367052994540679440271003166555959721984, 8343620726607586061565077966402513067222849223850617126433, [391711, 262111, 131071, 63463, 1523, 47], 391711, 3) [branch749] (by decide +kernel)

def branch752 : Branch :=
  prove (5316460666703242518942509853515564141114989501551905381473464254201856, 4978566505281049073210518429031595714707922484847918764963993025541637, [783421, 524287, 380777, 131071, 8191, 1523, 47], 783421, 4) [] (by decide +kernel)

def branch753 : Branch :=
  prove (12943654868050503892111294809681398928349377532332915818496, 12121043639585735805687535787558895728137754077128264123031, [391711, 380777, 131071, 8191, 1523, 47], 391711, 4) [branch752] (by decide +kernel)

def branch754 : Branch :=
  prove (11272375555932807437203257990081862673939977871409065703204236497778437521408, 10555949883458128713659644138708343515162597719771922897106887149747847485629, [1048447, 783421, 770047, 524287, 131071, 63463, 1523], 1048447, 3) [] (by decide +kernel)

def branch755 : Branch :=
  prove (13962100401554823332604588115688312195334261699866865684134756352, 13074756367325361230354035115124063992068645125225312361208773181, [783421, 524287, 131071, 63463, 8191, 1523, 47], 783421, 3) [] (by decide +kernel)

def branch756 : Branch :=
  prove (22746003616888937268623511647691874234823041332805632, 21300450399931546628930711586865094590713176867258303, [262111, 131071, 63463, 12241, 1523, 47], 262111, 3) [branch750, branch751] (by decide +kernel)

def branch757 : Branch :=
  prove (17059502712666702951467633735768905676117280999604224, 15975317483698674343904246963617325827325707231273159, [196583, 131071, 63463, 12241, 1523, 47], 196583, 4) [] (by decide +kernel)

def branch758 : Branch :=
  prove (33992654166077094506802637782858775791535691485151232, 31832394392480994927969745513933078227250474889839103, [391711, 131071, 63463, 8191, 1523, 47], 391711, 3) [branch754, branch755] (by decide +kernel)

def branch759 : Branch :=
  prove (33043804805700371426229716755374864513595135028625408, 30943842883109577738913473932462697570754342045866121, [380777, 131071, 12241, 8191, 1523, 47], 380777, 4) [branch753] (by decide +kernel)

def branch760 : Branch :=
  prove (12747245312278910440050989168572040921825884306931712, 11937097106555409028504187751396166545945989535763243, [146891, 131071, 63463, 8191, 1523, 47], 146891, 4) [] (by decide +kernel)

def branch761 : Branch :=
  prove (86779711027686398442740170796040907073400078336, 81264999942511175146906125980462836701676682273, [131071, 63463, 12241, 8191, 1523, 47], 131071, 3) [branch756, branch757, branch758, branch759, branch760] (by decide +kernel)

def branch762 : Branch :=
  prove (95593275428935798284580969392513811698042273792, 89518539468681790794575056171366402571874666529, [144383, 63463, 12241, 8191, 1523], 144383, 4) [] (by decide +kernel)

def branch763 : Branch :=
  prove (64835842449335278524022365155904342253753073664, 60715472143878446403941956640971566629422927001, [97927, 63463, 8191, 1523, 47], 97927, 3) [branch747] (by decide +kernel)

def branch764 : Branch :=
  prove (10136467451332171372018004110278882116724228255837610573824, 9492280035583596681434040456693097126427610354199095805057, [524287, 144383, 131071, 97927, 8191, 7933, 1523], 524287, 4) [] (by decide +kernel)

def branch765 : Branch :=
  prove (19333777334846823448215492458875431283424812804866048, 18105121880923228463482864264597629020798933321251711, [144383, 131071, 97927, 8191, 7933, 1523], 144383, 4) [branch764] (by decide +kernel)

def branch766 : Branch :=
  prove (662076652738085925619050375336005455577088, 620007476425076295648206895350327965008863, [63463, 12241, 8191, 1523, 47], 63463, 3) [branch761, branch762, branch763] (by decide +kernel)

def branch767 : Branch :=
  prove (381322100889993015776306714346427445673984, 357088276173722699560966393519843648252351, [36551, 12241, 8191, 7933, 47], 36551, 4) [branch746] (by decide +kernel)

def branch768 : Branch :=
  prove (769153968439959648368229958287738091339776, 720282545962081843739743626577590562630327, [73727, 12241, 8191, 7933, 1523, 47], 73727, 5) [] (by decide +kernel)

def branch769 : Branch :=
  prove (10432318365342334640411105120005128192, 9769589783418311388497343260645225801, [12241, 8191, 7933, 1523, 47], 12241, 3) [branch765, branch766, branch767, branch768] (by decide +kernel)

def branch770 : Branch :=
  prove (13960320165090518385820513321019768832, 13073739910315771493748466624673592341, [16381, 7933, 6121, 1523, 47], 16381, 3) [] (by decide +kernel)

def branch771 : Branch :=
  prove (852174347765261774253480241790976, 798103895385859928804619170055161, [8191, 7933, 6121, 1523, 47], 8191, 3) [branch744, branch769, branch770] (by decide +kernel)

def branch772 : Branch :=
  prove (77103410312722293540934021852618177982754717696, 72203275590994002617917548181822437479534503699, [262111, 24481, 9137, 3967, 47], 262111, 4) [] (by decide +kernel)

def branch773 : Branch :=
  prove (294162076946962724106237111817155177873408, 275468315297694498200829221901493784997709, [24481, 9137, 8191, 3967, 47], 24481, 4) [branch772] (by decide +kernel)

def branch774 : Branch :=
  prove (512706718383114378237644172227772030124032, 480147297543680286916331715347602847974657, [23801, 16381, 12241, 1523, 47], 23801, 4) [] (by decide +kernel)

def branch775 : Branch :=
  prove (981493469861225370951386746847232, 919232987790319194439405692272029, [9137, 8191, 6121, 3967, 47], 9137, 4) [branch773] (by decide +kernel)

def branch776 : Branch :=
  prove (104025188936189181427426787328, 97436686043933576950875249671, [7933, 6121, 1523, 47], 7933, 3) [branch771] (by decide +kernel)

def branch777 : Branch :=
  prove (107407908717577738121184804864, 100605558475464506341184819117, [8191, 6121, 3967, 1523, 47], 8191, 3) [branch774, branch775] (by decide +kernel)

def branch778 : Branch :=
  prove (18601433803349898750531774564898424591521516251331990388736, 17419222582989567770898362868965425249196516038450890075871, [786271, 524287, 131071, 16381, 7933, 3061, 1523, 47], 786271, 4) [] (by decide +kernel)

def branch779 : Branch :=
  prove (23657759405587250659481419362381497231901321999679488, 22154222377513055639720100154991631701024857890537601, [524287, 131071, 24571, 16381, 7933, 3061, 1523, 47], 524287, 4) [branch778] (by decide +kernel)

def branch780 : Branch :=
  prove (14010487927853012898151132610967896064, 13120729336557716759695610272074804403, [16381, 7933, 6143, 3061, 1523, 47], 16381, 4) [branch779] (by decide +kernel)

def branch781 : Branch :=
  prove (13158433769713051876982784, 12326596674363197002992421, [6143, 3967, 3061, 1523, 47], 6143, 4) [branch780] (by decide +kernel)

def branch782 : Branch :=
  prove (13047066817235011724378112, 12222253026785973131243177, [6091, 3967, 3061, 47], 6091, 3) [branch722, branch723, branch724, branch734] (by decide +kernel)

def branch783 : Branch :=
  prove (309597812571760981302507069855394876579393830912, 289923901449095626540201323641880692174973610543, [262111, 131071, 12241, 6091, 4463, 47], 262111, 5) [] (by decide +kernel)

def branch784 : Branch :=
  prove (1181166114377674357917634712853264545611776, 1106111156910986668015464149317963352072113, [131071, 12241, 8191, 6091, 4463, 47], 131071, 5) [branch783] (by decide +kernel)

def branch785 : Branch :=
  prove (239069319116327536197391540330000563178026703937835463803811140934060113758250860544, 223874713306521845557832708149705474160536852304746860808026318005057120330520287491, [6267367, 4194271, 2237567, 524287, 16381, 6091], 6267367, 4) [] (by decide +kernel)

def branch786 : Branch :=
  prove (9895554484081862782768193609927487119877384142061568, 9266656869077751769083820531848492200876483432129207, [391711, 131071, 16381, 6091, 5827], 391711, 3) [branch785] (by decide +kernel)

def branch787 : Branch :=
  prove (192736217589812359826006257311550235738112, 180488984568848301511165518307092762954647, [16381, 12241, 6091, 5827], 16381, 3) [branch786] (by decide +kernel)

def branch788 : Branch :=
  prove (11865545869529774110797808495453274112, 11112255210503416336501042202144335351, [12241, 8191, 6143, 5827, 1523], 12241, 4) [] (by decide +kernel)

def branch789 : Branch :=
  prove (5053049098254568229498652056133184912277813178925056, 4731913225643984919207053248697471105909717005681411, [391711, 63487, 16381, 6143, 6091, 47], 391711, 4) [] (by decide +kernel)

def branch790 : Branch :=
  prove (8260426423064866463444819986813326510891126393291889806025949184, 7735415871063626430966819620629651117401446533571661387037447051, [16249951, 194911, 131071, 97927, 6143, 47], 16249951, 4) [] (by decide +kernel)

def branch791 : Branch :=
  prove (12682261507103990951409034530167895406474458697766811148102926336, 11876211229727959660986289297424851205714992666598913823326123307, [24948607, 131071, 97927, 16381, 6143, 47, 31], 24948607, 4) [] (by decide +kernel)

def branch792 : Branch :=
  prove (778300197245721147620900732772214739678731034174570824590163968, 728833817792227808997344716833734850367684969226832870751812143, [1175123, 253951, 131071, 16381, 6143, 6091, 47], 1175123, 5) [] (by decide +kernel)

def branch793 : Branch :=
  prove (1041559117667751694729925913829899718954501698706862829213843456, 975361016418521293535984984640543382975377008535193303487715787, [1572607, 253951, 131071, 97927, 16381, 6091, 47], 1572607, 4) [] (by decide +kernel)

def branch794 : Branch :=
  prove (1052930053406994660882554481225531576435644195183899728395894784, 986010601100856484075245618000608613836075721266922857373380299, [770047, 524287, 131071, 97927, 16381, 6143, 6091, 31], 770047, 4) [] (by decide +kernel)

def branch795 : Branch :=
  prove (508335435271739046579634203646467787159686772815814459392, 476027027470029074608706181368156194280305616525961302101, [194911, 131071, 97927, 16381, 6143, 47, 31], 194911, 4) [branch790, branch791] (by decide +kernel)

def branch796 : Branch :=
  prove (662313251406422766976847322301488812822077528988064940032, 620219175177600820507593432205594521056676594047459602741, [253951, 131071, 97927, 16381, 6143, 6091, 47], 253951, 4) [branch792, branch793] (by decide +kernel)

def branch797 : Branch :=
  prove (3878291589902794239651750210925810143735403234983936, 3631825708738234045736327497067667098597749437525931, [194911, 97927, 16381, 6143, 47, 31], 194911, 4) [] (by decide +kernel)

def branch798 : Branch :=
  prove (2608025341034615860386401061230030922465968092348416, 2442278924586242308585488665945771117485958291353291, [131071, 97927, 16381, 6143, 6091, 47, 31], 131071, 4) [branch794, branch795, branch796] (by decide +kernel)

def branch799 : Branch :=
  prove (382509745964259779148740495132712643002011367781651073206321152, 358199164021318344010866242981099391397587986198033888921874179, [391711, 253951, 144383, 131071, 16381, 6143, 6091], 391711, 5) [] (by decide +kernel)

def branch800 : Branch :=
  prove (976507602433062502932615021068317138617176312652282986496, 914447549395647158264297512658820894479828205483210552989, [253951, 144383, 131071, 16381, 12241, 6143, 6091], 253951, 5) [branch799] (by decide +kernel)

def branch801 : Branch :=
  prove (1506228523359767905544120523298547138837305348182534782976, 1410505034519723663269159180239886400910364543545935589629, [391711, 144383, 131071, 16381, 6143, 6091, 31], 391711, 5) [] (by decide +kernel)

def branch802 : Branch :=
  prove (520864334930055869479135993372204450045292075277141886919245824, 487760936326405412947652048053393468307254071489522606265533311, [524287, 253951, 146891, 131071, 16381, 6143, 6091, 47], 524287, 5) [] (by decide +kernel)

def branch803 : Branch :=
  prove (762503152907608569869451305469701680739530159223721689088, 714042971724856687107206997940811334300329554843046163233, [194911, 146891, 131071, 16381, 6143, 47, 31], 194911, 5) [] (by decide +kernel)

def branch804 : Branch :=
  prove (209273002253806138745305272350017080265282090958038260584794015704073371648, 195972173657352522943509336628983229110537826237723792635112562036758910921, [1048573, 288767, 253951, 194911, 131071, 16381, 12241, 6143], 1048573, 5) [] (by decide +kernel)

def branch805 : Branch :=
  prove (829960406530636569041592496121224683717903329282325185522000839519395218807263092645336970932051247104, 777210310895703378146434209721515077234151748212769102386542842759458240469202738054172082895701914133, [24948607, 8126431, 6267367, 3079627, 524287, 131071, 6143], 24948607, 4) [] (by decide +kernel)

def branch806 : Branch :=
  prove (33980763724642902947778304015739209033889607760794350442125431322632080974432360964268398477312, 31821037449328039821797372693055699227815099413423652356521360378720198798375859534762478750937, [8126431, 6267367, 3145721, 194911, 131071, 16381, 6143, 47], 8126431, 5) [] (by decide +kernel)

def branch807 : Branch :=
  prove (616441727528713840713488697845747067786029588407969031794372261983199386335970654692141498712217395602787195301134336, 577262313381465730400490644245132384533733330820850394286437488363962093161558053782337103333058199899281855754443483, [33554167, 24948607, 16252861, 6267367, 524287, 16381, 6143, 47], 33554167, 4) [] (by decide +kernel)

def branch808 : Branch :=
  prove (18371539640879006170365741086047702562198221943931646041540122883785984094016893957619259065288622134895050752, 17203893435395542091701774156549092234467728876143770587016434899545027988969538531006807688984149119222117949, [24948607, 16252861, 6267367, 4194271, 524287, 16381, 6143, 47], 24948607, 4) [branch807] (by decide +kernel)

def branch809 : Branch :=
  prove (636328314854768187227387469707089260568796500835653653659031474197488480074811777296239965486117724621592903970455552, 595884962690827132968016820440935468195341962524687024676191850797380389953160125680648579367572722695458557270126249, [33554167, 24948607, 16777183, 8126431, 6267367, 16381, 6143, 47], 33554167, 4) [] (by decide +kernel)

def branch810 : Branch :=
  prove (25501094301346172732872660843402013809024838374704551028479453955797706370478948721114835956955701114625327104, 23880312852026048479639985078467011610976036987587137734228092185472498823764388988466810780425256609762754527, [33548287, 16777183, 8126431, 6267367, 4194271, 194911, 6143, 47], 33548287, 4) [] (by decide +kernel)

def branch811 : Branch :=
  prove (18964210790586975282098708861059802185194891461342556717813163306492608610495476368129287708344242796352241664, 17758896017023075940702590543849157936042398624429777221892942560528484880973505486834126425119500737284241247, [24948607, 16777183, 8126431, 6267367, 4194271, 16381, 6143, 47], 24948607, 4) [branch809] (by decide +kernel)

def branch812 : Branch :=
  prove (736375337689341472292391667144223139110535623628045542322045497840439999458763148533948630131533676544, 689573307054599965909991453893561762164425808468736173807877726381478051619055866766701952096329431107, [16252861, 6267367, 4194271, 524287, 194911, 16381, 6143, 47], 16252861, 4) [branch808] (by decide +kernel)

def branch813 : Branch :=
  prove (760131017754055668440448014617080126682614575584439689693836357783673085508236626593727702497239236608, 711819141526541980508274090968251571562388177601650353540497974918138110114665138892689536739245631521, [16777183, 8126431, 6267367, 4194271, 194911, 16381, 6143, 47], 16777183, 4) [branch810, branch811] (by decide +kernel)

def branch814 : Branch :=
  prove (45307425713043122638486173520960378492756268011630538813536071237203638316670820716618933338112, 42427810528534020312484765229553231407345808745225605129329397844568907075440801885077461260287, [8126431, 6267367, 4194271, 524287, 194911, 16381, 6143, 47], 8126431, 4) [branch812, branch813] (by decide +kernel)

def branch815 : Branch :=
  prove (653169585668991409550425505360615290169215564263570965073974353538455579800895488, 611656045959210763507739783183634400248388653302749337134744489514709300296100547, [3079627, 783421, 524287, 253951, 194911, 131071, 6143], 3079627, 4) [branch805] (by decide +kernel)

def branch816 : Branch :=
  prove (889578515464546996363808318803400480294573274160027223685051752927446159601958912, 833039590684646188732717062213510090528563792068577059823635104115319579826461431, [4194271, 783421, 524287, 253951, 194911, 16381, 6143, 47], 4194271, 4) [branch814] (by decide +kernel)

def branch817 : Branch :=
  prove (667187704284358693593441682428528852128141815584976167054732828562962008204378112, 624783218406272721401757647434642438575763039762990111322197646111266349735454881, [3145721, 783421, 253951, 194911, 131071, 16381, 6143, 47], 3145721, 5) [branch806] (by decide +kernel)

def branch818 : Branch :=
  prove (2808674542315484354342669128325820953343300487274499657334154684998442744927270498992128, 2630163053371741481227601352458317694110154647576013022804348206905593499138637127240587, [6291437, 1572607, 391711, 253951, 194911, 131071, 16381, 47], 6291437, 5) [] (by decide +kernel)

def branch819 : Branch :=
  prove (283877528877309501815301622211498124947619467577276855919599240495740485632, 265835279361891123690466659141368818660435169023486148129435069755134311593, [1048573, 391711, 253951, 194911, 131071, 16381, 6143, 47], 1048573, 4) [branch818] (by decide +kernel)

def branch820 : Branch :=
  prove (212093663802573365857962554360661511769998053097182830222992632077139050496, 198613678201681815202860535767362216349054172243180533595381677558583977961, [783421, 524287, 253951, 194911, 131071, 16381, 6143, 47], 783421, 4) [branch815, branch816, branch817] (by decide +kernel)

def branch821 : Branch :=
  prove (270727224666365465685112945973768303379274583937115411901877445459968, 253521003651525572077925579946621569180624686143440798236684589203741, [524287, 391711, 253951, 194911, 131071, 16381, 6143, 47], 524287, 4) [branch819, branch820] (by decide +kernel)

def branch822 : Branch :=
  prove (262265966153137879853058310481965768476372374974877914306235043151872, 245597490068633190569192980143450136296357641362344908161389352665943, [507901, 391711, 194911, 131071, 16381, 6143, 47], 507901, 4) [] (by decide +kernel)

def branch823 : Branch :=
  prove (368081561636720985292754177876767422639964624064195300821206124515632873472, 344687803567384790351845382551320653151056985334079558963338280935951433563, [1048573, 507901, 194911, 131071, 16381, 12241, 6143, 47], 1048573, 4) [] (by decide +kernel)

def branch824 : Branch :=
  prove (516371201832514697427965061137711149939107101320486854366068736, 483553862009787715655596228681278706473028486579756504045846243, [391711, 253951, 194911, 131071, 16381, 6143, 47], 391711, 4) [branch821, branch822] (by decide +kernel)

def branch825 : Branch :=
  prove (669537737299694366915127212038349012734795908664727948866093056, 626986451921526815864739514957328582287343580758122463146016713, [507901, 194911, 131071, 16381, 12241, 6143, 47], 507901, 4) [branch823] (by decide +kernel)

def branch826 : Branch :=
  prove (1318241978373179012713332910755124045061440806818496380928, 1234465874100517258018274260057232772306696739636508814013, [253951, 194911, 131071, 16381, 12241, 6143, 47], 253951, 4) [branch804, branch824, branch825] (by decide +kernel)

def branch827 : Branch :=
  prove (1498968701214663232198225325939294277045670594850064433152, 1403707829724569176912723333453882583493224667020865209021, [288767, 194911, 131071, 16381, 12241, 6143, 31], 288767, 5) [] (by decide +kernel)

def branch828 : Branch :=
  prove (1977362967559768519069999366132686067592161210227744571392, 1851701977893222697410760760501731425835340261336236397261, [292367, 253951, 131071, 16381, 12241, 6143, 47], 292367, 5) [] (by decide +kernel)

def branch829 : Branch :=
  prove (6763267414900975890213701110014386210502384700882944, 6333484893620766698740831764534750590303762946352483, [253951, 131071, 16381, 12241, 6143, 6091, 47], 253951, 4) [branch828] (by decide +kernel)

def branch830 : Branch :=
  prove (3845244780246119356936015550451727643874339688808448, 3600881860656769054913339631105295488026541362243939, [144383, 131071, 16381, 12241, 6143, 6091, 31], 144383, 5) [branch800, branch801] (by decide +kernel)

def branch831 : Branch :=
  prove (5190910008084909796785742623626213005061747128664064, 4861039626150388295451777154085759742260108208420163, [194911, 131071, 16381, 12241, 6143, 47, 31], 194911, 4) [branch826, branch827] (by decide +kernel)

def branch832 : Branch :=
  prove (14851312660460214033467510100248946204362145792, 13907533111343838866816237349236274991130343593, [73091, 16381, 12241, 6143, 47, 31], 73091, 5) [] (by decide +kernel)

def branch833 : Branch :=
  prove (19897654274250914462176521768417594318130249728, 18633251631453504654618402743137468375811264821, [97927, 16381, 6143, 6091, 47, 31], 97927, 4) [branch797, branch798] (by decide +kernel)

def branch834 : Branch :=
  prove (26632069898646105918495231815517838845539254272, 24939791115690691112619488659366376152500927133, [131071, 16381, 12241, 6143, 6091, 47, 31], 131071, 4) [branch802, branch803, branch829, branch830, branch831] (by decide +kernel)

def branch835 : Branch :=
  prove (29336889497727351050842403796781369353289334784, 27472757975881537906274764296490417316008433309, [144383, 16381, 12241, 6143, 6091, 31], 144383, 5) [] (by decide +kernel)

def branch836 : Branch :=
  prove (729668511865652429398006377298087540826080774214173851648, 683297445481360234888012860693142318631942036064617755367, [253951, 131071, 97927, 18047, 8191, 6143, 6091], 253951, 5) [] (by decide +kernel)

def branch837 : Branch :=
  prove (149111479210771604146878614774614573345616079434114347961580936757248, 139635135755554670281470440323015803113659483316017070676747246236351, [391711, 262111, 253951, 194911, 131071, 18047, 6143], 391711, 5) [] (by decide +kernel)

def branch838 : Branch :=
  prove (1452303212408688488673558318478114928901775343759017377792, 1360014994804470725563506231075812211819727492840490480831, [253951, 194911, 131071, 18047, 12241, 8191, 6143], 253951, 5) [branch837] (by decide +kernel)

def branch839 : Branch :=
  prove (21921185712469814687667065369088068749457620992, 20528312813188535406989702356718264561276228327, [97927, 18047, 8191, 6143, 6091, 31], 97927, 5) [branch836] (by decide +kernel)

def branch840 : Branch :=
  prove (1396848483161032778925414039264081481210173761519616, 1308076936420928888608561155021324155067023468385911, [131071, 36857, 23311, 12241, 8191, 6091], 131071, 5) [] (by decide +kernel)

def branch841 : Branch :=
  prove (149908119116912951018623400375815766041056939287971490961555456, 140380562034061170284330926758409800705858885779292627295293017, [524287, 194911, 131071, 36857, 24481, 8191, 47, 31], 524287, 5) [] (by decide +kernel)

def branch842 : Branch :=
  prove (115180293294037217415499178645166550631968398782646052112162107686912, 107859842886078615062522143323482682365039324413681529224010761095767, [589711, 524287, 253951, 131071, 24481, 8191, 6091, 47], 589711, 5) [] (by decide +kernel)

def branch843 : Branch :=
  prove (195316176869450201819700427742977166196327018583047406381694976, 182902884440138669725547163480896036134715690251125600885875897, [524287, 253951, 131071, 36857, 24481, 8191, 6091, 47], 524287, 5) [branch842] (by decide +kernel)

def branch844 : Branch :=
  prove (384506392079415485528487881259265918961002607791111667712, 360069872780694820314203832665170441027770654828764029991, [262111, 131071, 36857, 24481, 6091, 47, 31], 262111, 5) [] (by decide +kernel)

def branch845 : Branch :=
  prove (372536042918110278739357810483888943092969929853529751552, 348860231972447666498591732163673781983371112102961929031, [253951, 131071, 36857, 24481, 8191, 6091, 47], 253951, 5) [branch843] (by decide +kernel)

def branch846 : Branch :=
  prove (1466954554081520439844371418551099983827534060978176, 1373730491206759046030894669301061157401904745809081, [131071, 36857, 24481, 8191, 6091, 47, 31], 131071, 5) [branch841, branch844, branch845] (by decide +kernel)

def branch847 : Branch :=
  prove (2181450241433237548606461501561218262083376456400896, 2042825520302741357134131202845321476530755513503321, [194911, 36857, 24481, 8191, 47, 31], 194911, 5) [] (by decide +kernel)

def branch848 : Branch :=
  prove (7461316701667889606955827934525044676857167872, 6987113118110387993359905951677163911434900933, [24571, 24481, 8191, 6091, 47, 31], 24571, 4) [] (by decide +kernel)

def branch849 : Branch :=
  prove (19955303796261381595260337116878688714182118467189634522486363895130750976, 18687025821936337031036846853283231137621781448964342677726033956035253309, [786271, 524287, 194911, 131071, 97927, 63487, 8191, 47], 786271, 4) [] (by decide +kernel)

def branch850 : Branch :=
  prove (34125512736376508057169451399983605654360424343719315378508715261952, 31956716565817723621017338774654131339024765698482025576093889812457, [524221, 131071, 97927, 63487, 24571, 6091, 47], 524221, 4) [] (by decide +kernel)

def branch851 : Branch :=
  prove (48407830131503140433097139704690507784091303311740793956335616, 45331369382739197839464578275296756663051866352568464693068317, [194911, 131071, 97927, 63487, 24571, 8191, 47], 194911, 4) [branch849] (by decide +kernel)

def branch852 : Branch :=
  prove (366175448769765776798623737908843375810359790539798216704, 342906802154872286998576237051090600903753585502785718363, [144383, 131071, 63487, 24571, 12241, 8191, 6091], 144383, 5) [] (by decide +kernel)

def branch853 : Branch :=
  prove (1894816299021963901465646415628504145777231495430144, 1774417761521172347191296927070638575317728683906557, [97927, 63487, 24571, 8191, 6091, 47], 97927, 4) [branch850, branch851] (by decide +kernel)

def branch854 : Branch :=
  prove (1414262651418525707519065311362619731059037297442816, 1324394381604092926655152140844915540234543151892881, [73091, 63487, 24571, 12241, 8191, 47], 73091, 5) [] (by decide +kernel)

def branch855 : Branch :=
  prove (2181450241433237548606461501561218262083376456400896, 2042842922288720651921796331477626035385954718846601, [97927, 73091, 24571, 8191, 47, 31], 97927, 5) [] (by decide +kernel)

def branch856 : Branch :=
  prove (19349075841658809548501413442820277609848373248, 18119801091845684511843484708718112219487257691, [63487, 24571, 12241, 8191, 6091, 47], 63487, 4) [branch852, branch853, branch854] (by decide +kernel)

def branch857 : Branch :=
  prove (223850029740930221056971094774610619531264, 209628731740873665148423849977210213335201, [18047, 12241, 8191, 6143, 6091, 31], 18047, 5) [branch838, branch839] (by decide +kernel)

def branch858 : Branch :=
  prove (303651176203316360367728631553192441675776, 284364214647771274810138209746333641749823, [24481, 8191, 6143, 6091, 47, 31], 24481, 4) [branch846, branch847, branch848] (by decide +kernel)

def branch859 : Branch :=
  prove (203186568440598342273675779842512808574976, 190276957646547986302229239567611265287523, [16381, 12241, 6143, 6091, 47, 31], 16381, 4) [branch789, branch832, branch833, branch834, branch835] (by decide +kernel)

def branch860 : Branch :=
  prove (304767449622902116124329218794422215376896, 285409628614451533571337198303875001488293, [24571, 12241, 8191, 6091, 47, 31], 24571, 4) [branch855, branch856] (by decide +kernel)

def branch861 : Branch :=
  prove (289139621748701535531920997417205383561216, 270773833080927910914551358498295965149713, [23311, 12241, 8191, 6143, 6091], 23311, 4) [branch840] (by decide +kernel)

def branch862 : Branch :=
  prove (12403037995397286184450969346997485568, 11615710740891764013322095083792885983, [12241, 8191, 6143, 6091, 47, 31], 12241, 4) [branch857, branch858, branch859, branch860, branch861] (by decide +kernel)

def branch863 : Branch :=
  prove (1013154549534168124853044383842304, 948918449545932849711796020242863, [8191, 6143, 6121, 6091, 47, 31], 8191, 4) [branch862] (by decide +kernel)

def branch864 : Branch :=
  prove (304779852660897513410513669763769212862464, 285431055986949425520188567054550013287161, [16381, 12241, 9137, 6143, 47, 31], 16381, 5) [] (by decide +kernel)

def branch865 : Branch :=
  prove (3145580989463874502656, 2947443497471851916207, [5827, 3061, 1523], 5827, 3) [branch787, branch788] (by decide +kernel)

def branch866 : Branch :=
  prove (2409381183419137916928, 2257497911312317676683, [4463, 3061, 1523, 47], 4463, 5) [branch784] (by decide +kernel)

def branch867 : Branch :=
  prove (2141672163039233703936, 2006608607254305225947, [3967, 3061, 1523, 47], 3967, 3) [branch741, branch742, branch776, branch777, branch781, branch782] (by decide +kernel)

def branch868 : Branch :=
  prove (74893492224, 70232107567, [991, 383, 127, 47], 991, 2) [branch480, branch671, branch672, branch673] (by decide +kernel)

def branch869 : Branch :=
  prove (56774098944, 53223322687, [751, 383, 127, 31], 751, 2) [branch131, branch199, branch200, branch201, branch202, branch452, branch453, branch454, branch455] (by decide +kernel)

def branch870 : Branch :=
  prove (115058147328, 107934914051, [1523, 383, 47, 31], 1523, 3) [branch863, branch864, branch865, branch866, branch867] (by decide +kernel)

def branch871 : Branch :=
  prove (57529073664, 53932022057, [761, 383, 47, 31], 761, 3) [branch475, branch476] (by decide +kernel)

def branch872 : Branch :=
  prove (86973087744, 81571297487, [1151, 383, 127, 47, 31], 1151, 4) [branch699, branch700, branch701] (by decide +kernel)

def branch873 : Branch :=
  prove (56170119168, 52656363191, [743, 383, 127, 47], 743, 3) [branch128, branch129, branch130] (by decide +kernel)

def branch874 : Branch :=
  prove (65229815808, 61160755631, [863, 383, 127, 47, 31], 863, 5) [] (by decide +kernel)

def branch875 : Branch :=
  prove (386241916393488384, 361861670468861219, [3967, 1523, 751, 431], 3967, 5) [] (by decide +kernel)

def branch876 : Branch :=
  prove (63359894421504, 59354566081969, [991, 751, 431, 127], 991, 4) [] (by decide +kernel)

def branch877 : Branch :=
  prove (186834468672110592, 175003925294256481, [2971, 761, 563], 2971, 4) [] (by decide +kernel)

def branch878 : Branch :=
  prove (141571744094748672, 132593011052632561, [2251, 761, 743], 2251, 4) [] (by decide +kernel)

def branch879 : Branch :=
  prove (62864895246336, 58904047557811, [761, 743, 563], 761, 4) [branch877, branch878] (by decide +kernel)

def branch880 : Branch :=
  prove (84495826944, 79278664277, [761, 563, 31], 761, 3) [] (by decide +kernel)

def branch881 : Branch :=
  prove (55443456, 51995959, [281, 127, 31], 281, 2) [branch44, branch45, branch46, branch47, branch48, branch49] (by decide +kernel)

def branch882 : Branch :=
  prove (84934656, 79751809, [431, 127, 47, 31], 431, 4) [branch875, branch876] (by decide +kernel)

def branch883 : Branch :=
  prove (110886912, 104176957, [563, 127, 31], 563, 2) [branch879, branch880] (by decide +kernel)

def branch884 : Branch :=
  prove (75497472, 70869937, [383, 127, 47, 31], 383, 2) [branch92, branch93, branch94, branch95, branch868, branch869, branch870, branch871, branch872, branch873, branch874] (by decide +kernel)

def branch885 : Branch :=
  prove (875108614100219854848, 819634980385486355963, [6143, 3967, 1123, 383, 191], 6143, 5) [] (by decide +kernel)

def branch886 : Branch :=
  prove (5634835746445900772278272, 5277635933140602497258873, [6143, 6121, 281, 191, 31], 6143, 5) [] (by decide +kernel)

def branch887 : Branch :=
  prove (917128213939762495488, 859130055858799039111, [6121, 281, 191, 31], 6121, 4) [branch886] (by decide +kernel)

def branch888 : Branch :=
  prove (48925079764992, 45853575237331, [1531, 281, 191, 31], 1531, 4) [branch887] (by decide +kernel)

def branch889 : Branch :=
  prove (35895424057344, 33633941862523, [1123, 383, 191, 31], 1123, 4) [branch885] (by decide +kernel)

def branch890 : Branch :=
  prove (163946768090573832192, 153652484598211788509, [2251, 1531, 743, 191], 2251, 5) [] (by decide +kernel)

def branch891 : Branch :=
  prove (113246208, 106583921, [383, 191, 47, 31], 383, 3) [branch890] (by decide +kernel)

def branch892 : Branch :=
  prove (196608, 185039, [127, 47, 31], 127, 1) [branch881, branch882, branch883, branch884] (by decide +kernel)

def branch893 : Branch :=
  prove (294912, 278287, [191, 47, 31], 191, 2) [branch888, branch889, branch891] (by decide +kernel)

def branch894 : Branch :=
  prove (60294663479869575266304, 56463178304439663597481, [47237, 8191, 421], 47237, 4) [] (by decide +kernel)

def branch895 : Branch :=
  prove (80392884639826100355072, 75284636178176500039379, [62983, 8191, 421], 62983, 3) [] (by decide +kernel)

def branch896 : Branch :=
  prove (78518805331968, 73530587509397, [3967, 421, 127], 3967, 3) [] (by decide +kernel)

def branch897 : Branch :=
  prove (19788005376, 18535565291, [421, 127, 31], 421, 3) [branch894, branch895, branch896] (by decide +kernel)

def branch898 : Branch :=
  prove (42467328, 39854251, [191, 127, 53, 31], 191, 4) [] (by decide +kernel)

def branch899 : Branch :=
  prove (221184, 208661, [127, 53, 31], 127, 3) [branch897, branch898] (by decide +kernel)

def branch900 : Branch :=
  prove (43560451669229568, 40792455824205143, [131071, 8191, 283, 61], 131071, 2) [] (by decide +kernel)

def branch901 : Branch :=
  prove (1273000759933696156586999808, 1192104949073204866105822639, [18371, 16381, 6143, 71, 61], 18371, 5) [] (by decide +kernel)

def branch902 : Branch :=
  prove (69290265617989122392064, 64890585655283047526309, [16381, 6143, 1531, 71, 61], 16381, 4) [branch901] (by decide +kernel)

def branch903 : Branch :=
  prove (364909179174912, 341804719112891, [3407, 1951, 383], 3407, 4) [] (by decide +kernel)

def branch904 : Branch :=
  prove (84035764224, 78727025353, [1531, 71, 61], 1531, 3) [branch902] (by decide +kernel)

def branch905 : Branch :=
  prove (54853632, 51421963, [383, 71, 61], 383, 3) [branch903, branch904] (by decide +kernel)

def branch906 : Branch :=
  prove (40568832, 37995863, [283, 61], 283, 2) [branch900] (by decide +kernel)

def branch907 : Branch :=
  prove (280551562919716206060835027550208, 262721554482576101363006068282697, [499711, 195967, 131071, 761, 191], 499711, 3) [] (by decide +kernel)

def branch908 : Branch :=
  prove (561426507507756880084598784, 525746990725791710334585527, [195967, 131071, 761, 191, 61], 195967, 3) [branch907] (by decide +kernel)

def branch909 : Branch :=
  prove (1096612876465985890024666693632, 1026917628264188814969156058261, [131071, 36671, 8191, 1951, 761, 383], 131071, 4) [] (by decide +kernel)

def branch910 : Branch :=
  prove (8366492282607924575993856, 7834819512052161156694891, [36671, 8191, 1951, 761, 383], 36671, 4) [branch909] (by decide +kernel)

def branch911 : Branch :=
  prove (16820591814248392864825344, 15751894907830975037485867, [73727, 8191, 1951, 761, 383, 191], 73727, 5) [] (by decide +kernel)

def branch912 : Branch :=
  prove (8388394094866060504203264, 7855330070072313524261707, [36767, 8191, 1951, 761, 191], 36767, 4) [] (by decide +kernel)

def branch913 : Branch :=
  prove (2467743498451247563800576, 2310913476700133064886969, [9187, 8191, 761, 191, 61], 9187, 4) [] (by decide +kernel)

def branch914 : Branch :=
  prove (27849594444447744, 26083707244933931, [1951, 761, 383, 191], 1951, 3) [branch910, branch911, branch912] (by decide +kernel)

def branch915 : Branch :=
  prove (41774391666671616, 39132245569411387, [2927, 761, 383, 191], 2927, 4) [] (by decide +kernel)

def branch916 : Branch :=
  prove (25968882909372435246587314176, 24320195451485920698291663691, [16381, 6143, 1531, 1097, 191, 127], 16381, 5) [] (by decide +kernel)

def branch917 : Branch :=
  prove (144374271193324191744, 135225646530667897201, [4583, 1531, 1097, 127], 4583, 5) [] (by decide +kernel)

def branch918 : Branch :=
  prove (15655116289601505548546590680324561470276763648, 14660128637596298908405187445289398083183691281, [1048573, 262111, 131071, 3061, 1151, 191, 127, 61], 1048573, 4) [] (by decide +kernel)

def branch919 : Branch :=
  prove (14929910802291021471585782863512314314752, 13981028156929750154166841455281986168997, [524287, 262111, 131071, 3061, 1151, 191, 127, 61], 524287, 4) [branch918] (by decide +kernel)

def branch920 : Branch :=
  prove (14928031350323875156169209030678086156288, 13979268151706738018618611170083137807151, [524221, 131071, 3061, 1151, 191, 127, 61], 524221, 4) [] (by decide +kernel)

def branch921 : Branch :=
  prove (24303753973559278085830057608488504805408221171810304, 22759093864966004909766507314948394062998979882152607, [1048573, 1048447, 388111, 131071, 3061, 1151, 61], 1048573, 4) [] (by decide +kernel)

def branch922 : Branch :=
  prove (17159843677748504905095505115641656580918738944, 16069235032966918768143976427282449344300862337, [776221, 524287, 131071, 8191, 3061, 1151, 61], 776221, 4) [] (by decide +kernel)

def branch923 : Branch :=
  prove (23177910165195091701520405434893965333308112896, 21704825381700658809416709485127305455127091659, [1048447, 524287, 388111, 131071, 3061, 1151, 61], 1048447, 4) [branch921] (by decide +kernel)

def branch924 : Branch :=
  prove (21070616402722473387341705482897874485248, 19731478798038555033300817580169431100341, [499711, 388111, 131071, 8191, 3061, 1151], 499711, 4) [] (by decide +kernel)

def branch925 : Branch :=
  prove (29842622347337803686436298905165862443413405696, 27945974209221119510429834025633004311361992059, [1048447, 524287, 499711, 131071, 3061, 1151, 191, 127], 1048447, 4) [] (by decide +kernel)

def branch926 : Branch :=
  prove (42165520145048494707635008730824704, 39485780377135094151020925255136331, [388111, 131071, 8191, 3061, 1151, 61], 388111, 4) [branch922, branch923, branch924] (by decide +kernel)

def branch927 : Branch :=
  prove (54290041026101932914575445961211904, 50839782428322193994246021319079931, [499711, 131071, 8191, 3061, 1151, 191, 127], 499711, 4) [branch925] (by decide +kernel)

def branch928 : Branch :=
  prove (28476544956762354796573224761032704, 26666745803214174973186139376490331, [262111, 131071, 3061, 1151, 191, 127, 61], 262111, 4) [branch919, branch920] (by decide +kernel)

def branch929 : Branch :=
  prove (40717530769576449685931584470908928, 38129811386649236922432179015528443, [374783, 131071, 8191, 3061, 1151, 191, 127], 374783, 5) [] (by decide +kernel)

def branch930 : Branch :=
  prove (21193141015312332418497177163137024, 19846205502931171626503250128042491, [195071, 131071, 8191, 3061, 1151, 191, 61], 195071, 5) [] (by decide +kernel)

def branch931 : Branch :=
  prove (108642660224493173897315745792, 101738369634293009347895126021, [131071, 8191, 3061, 1151, 191, 127, 61], 131071, 4) [branch926, branch927, branch928, branch929, branch930] (by decide +kernel)

def branch932 : Branch :=
  prove (637657263545337023334869303820288, 597148171519439973516545506922303, [31231, 16381, 4603, 1531, 191, 127], 31231, 4) [] (by decide +kernel)

def branch933 : Branch :=
  prove (101181362033349623808, 94763531058951161861, [3061, 1151, 191, 127, 61], 3061, 4) [branch931] (by decide +kernel)

def branch934 : Branch :=
  prove (152135529327740583936, 142501317694986017003, [4603, 1531, 191, 127, 61], 4603, 4) [branch932] (by decide +kernel)

def branch935 : Branch :=
  prove (877820169632913957030927164197847433216, 822030258392796243054787189252818524683, [262111, 131071, 36551, 1951, 1531, 191], 262111, 4) [] (by decide +kernel)

def branch936 : Branch :=
  prove (836345819047156698897491831204981243904, 783191664362265709525135688355462425131, [249727, 131071, 36551, 8191, 1531, 191], 249727, 4) [] (by decide +kernel)

def branch937 : Branch :=
  prove (3349027017583757924211509447098368, 3136191378434313108014494581504853, [131071, 36551, 8191, 1951, 1531, 191], 131071, 4) [branch935, branch936] (by decide +kernel)

def branch938 : Branch :=
  prove (1447784980558746208043770605085216650579757963935744, 1355768026115771826756238469680976504017364808002467, [3135487, 524287, 262111, 131071, 36671, 1951, 1523], 3135487, 4) [] (by decide +kernel)

def branch939 : Branch :=
  prove (3760234417401034317259573618016256, 3521269112086480924709652733968049, [146683, 8191, 1951, 1531, 1523], 146683, 4) [] (by decide +kernel)

def branch940 : Branch :=
  prove (1120985291277038219314563356160933494784, 1049748100702354501254300087773862812771, [249727, 131071, 48991, 8191, 1523, 191], 249727, 3) [] (by decide +kernel)

def branch941 : Branch :=
  prove (25634932353910680900845174784, 24005979643765677854350216003, [36671, 8191, 1951, 1531, 1523], 36671, 4) [branch938, branch939] (by decide +kernel)

def branch942 : Branch :=
  prove (25551048412962020295803142144, 23927423903337222635170972843, [36551, 8191, 1951, 1531, 191], 36551, 4) [branch937] (by decide +kernel)

def branch943 : Branch :=
  prove (699032841238838375350272, 654631170237126826493693, [8191, 1951, 1531, 1523, 191], 8191, 3) [branch940, branch941, branch942] (by decide +kernel)

def branch944 : Branch :=
  prove (779756116118225717035008, 730321030696783171401361, [6091, 2927, 1531, 191], 6091, 4) [] (by decide +kernel)

def branch945 : Branch :=
  prove (208632827307972549721997923319808, 195378706668023935285720659151883, [31231, 8191, 6091, 3061, 191], 31231, 3) [] (by decide +kernel)

def branch946 : Branch :=
  prove (6680098210424326002881593344, 6255922214082928349579605493, [8191, 6091, 3061, 191, 61], 8191, 3) [branch945] (by decide +kernel)

def branch947 : Branch :=
  prove (109972272538209906618828092080128, 102982997932984843561223311625723, [16381, 6121, 1523, 191, 61], 16381, 3) [] (by decide +kernel)

def branch948 : Branch :=
  prove (6712994294848608632574050304, 6286734505401675328809188183, [8191, 6121, 1523, 191, 61], 8191, 3) [branch947] (by decide +kernel)

def branch949 : Branch :=
  prove (822402110607065742311424, 770275935258465362012479, [6143, 3061, 1523, 191, 61], 6143, 4) [] (by decide +kernel)

def branch950 : Branch :=
  prove (613589074710740456177664, 574666223553564504981799, [4583, 3061, 1523, 61], 4583, 4) [] (by decide +kernel)

def branch951 : Branch :=
  prove (815441676077188232773632, 763755611534968666778123, [6091, 3061, 191, 61], 6091, 3) [branch946] (by decide +kernel)

def branch952 : Branch :=
  prove (11976007379334866427132510467442868224, 11214882627419745846371711529322615367, [194911, 8191, 6143, 4583, 1531, 61], 194911, 5) [] (by decide +kernel)

def branch953 : Branch :=
  prove (200388332694559260672, 187738067152422249259, [4583, 1531, 1523, 61], 4583, 4) [branch952] (by decide +kernel)

def branch954 : Branch :=
  prove (85331157377787887616, 79920787478589528323, [1951, 1531, 1523, 191], 1951, 3) [branch943] (by decide +kernel)

def branch955 : Branch :=
  prove (127996736066681831424, 119907282062913224401, [2297, 1951, 1523, 191], 2297, 4) [] (by decide +kernel)

def branch956 : Branch :=
  prove (43714732263211008, 40964012034130973, [1531, 1523, 191, 61], 1531, 3) [branch944, branch948, branch949, branch950, branch951, branch953, branch954] (by decide +kernel)

def branch957 : Branch :=
  prove (221750601919807579278345046955558874724775755776, 207657974238976225056714340949925487262098775141, [391711, 131071, 73327, 1951, 127], 391711, 3) [] (by decide +kernel)

def branch958 : Branch :=
  prove (566106225798054640343785860416731871182848, 530130566256694923187539642618985648251131, [131071, 73327, 12241, 1951, 127], 131071, 3) [branch957] (by decide +kernel)

def branch959 : Branch :=
  prove (5767997318856288513250417721720438784, 5401504788782323060798093442050267661, [97927, 4583, 1951, 127], 97927, 3) [] (by decide +kernel)

def branch960 : Branch :=
  prove (4319047743210255739927565463384489984, 4044606100942961625283545884436569861, [73327, 12241, 1951, 127], 73327, 3) [branch958] (by decide +kernel)

def branch961 : Branch :=
  prove (58900389253903771273286677168128, 55158483245502497378640144618443, [12241, 4583, 1951, 127], 12241, 3) [branch959, branch960] (by decide +kernel)

def branch962 : Branch :=
  prove (100486949970362834052345696878592, 94108617670311281255349916611131, [15607, 8191, 4583, 3061, 127], 15607, 3) [] (by decide +kernel)

def branch963 : Branch :=
  prove (528210225708841829781021502442595962056454701056, 494638898762593243448076663855532429388648428271, [1048447, 388111, 24571, 6121, 1951], 1048447, 3) [] (by decide +kernel)

def branch964 : Branch :=
  prove (2398491941756946037326895619458324353025035293082548750878296722374656, 2246050075122024585538806330980402845748017143292452588826715239135937, [255721471, 16777183, 1048447, 783487, 24571, 191, 127], 255721471, 3) [] (by decide +kernel)

def branch965 : Branch :=
  prove (9379313840947020816957035267880533524478676914086231878402048, 8783189250158914444609957413315532060849193000663024454550847, [16777183, 1048447, 783487, 24571, 1951, 191, 127], 16777183, 3) [branch964] (by decide +kernel)

def branch966 : Branch :=
  prove (947505678010152773247943225609907322526130074964855478123936010469376, 887284697113793777488146338972474608393367007040730356922902027292647, [100663097, 1048447, 786271, 6121, 1951, 191, 127], 100663097, 4) [] (by decide +kernel)

def branch967 : Branch :=
  prove (935208758111064312380752177342540776905424838878081789886529078820864, 875769337143182251900485062576036556097549872728439198254563428452321, [99356671, 16777183, 1048447, 786271, 6121, 1951], 99356671, 3) [] (by decide +kernel)

def branch968 : Branch :=
  prove (9412641740969990544578145465083017040923279303055579296038912, 8814398956092060007731992777576420169085072030326370317445151, [16777183, 1048447, 786271, 6121, 1951, 191, 127], 16777183, 3) [branch966, branch967] (by decide +kernel)

def branch969 : Branch :=
  prove (7941259975319226480388634810308498850927047606084817809047552, 7436534269250690875121281340437457568918474388458131740956871, [14152877, 1048573, 8191, 6121, 1951, 191, 127], 14152877, 5) [] (by decide +kernel)

def branch970 : Branch :=
  prove (561105661712001366816603295125450728178893904553181184, 525443291088496768192169079151712939278598576703389123, [1048573, 786271, 8191, 6121, 1951, 191, 127], 1048573, 3) [branch969] (by decide +kernel)

def branch971 : Branch :=
  prove (748201778532905163907825907024145035124874033974214656, 700648303462624427354913375323998946988797554467783011, [1048573, 1048447, 24571, 6121, 1951, 191, 127], 1048573, 3) [] (by decide +kernel)

def branch972 : Branch :=
  prove (535113079012069121317716532286181736509673046016, 501103205106842125624223663160993978748831580351, [786271, 524287, 8191, 6121, 1951, 191, 127], 786271, 3) [branch968, branch970] (by decide +kernel)

def branch973 : Branch :=
  prove (509872101494874537800267773142488576580703485952, 477466423804972209583633068799361736578082989023, [749183, 524287, 24571, 8191, 6121, 191, 127], 749183, 4) [] (by decide +kernel)

def branch974 : Branch :=
  prove (535221970200667890012787493283350386897632362496, 501205175690543031215425520772562711458800297311, [786431, 524287, 24571, 8191, 6121, 1951, 191, 127], 786431, 4) [] (by decide +kernel)

def branch975 : Branch :=
  prove (713542180650011505060993222246732262219809030144, 668192203559146027367587545477519397303571191007, [1048447, 524287, 24571, 6121, 1951, 191, 127], 1048447, 3) [branch971] (by decide +kernel)

def branch976 : Branch :=
  prove (533218372330450546023481810935447219759180939264, 499328916950446368337311340719698029595375905247, [783487, 524287, 24571, 8191, 1951, 191, 127], 783487, 3) [branch965] (by decide +kernel)

def branch977 : Branch :=
  prove (503802025192324111239681417144766323228672, 471782454203782588388422747030162163074193, [388111, 24571, 8191, 6121, 1951], 388111, 3) [branch963] (by decide +kernel)

def branch978 : Branch :=
  prove (1017033333454991428420032140608686866300928, 952396143620662668228110444698605972674081, [783487, 24571, 8191, 1951, 191, 127], 783487, 3) [] (by decide +kernel)

def branch979 : Branch :=
  prove (680569928742304344193506232304064924745728, 637316148130659945011610072304579437304481, [524287, 24571, 8191, 6121, 1951, 191, 127], 524287, 3) [branch972, branch973, branch974, branch975, branch976] (by decide +kernel)

def branch980 : Branch :=
  prove (340243425679212334185120211718908434972672, 318618567507253486824846177116399263936193, [262111, 24571, 6121, 1951, 191, 127], 262111, 3) [] (by decide +kernel)

def branch981 : Branch :=
  prove (1020647199653757326732094826290477250117632, 955780336164814549329324707957652924350273, [786271, 8191, 6121, 1951, 191, 127], 786271, 3) [] (by decide +kernel)

def branch982 : Branch :=
  prove (12321176244474375568423234025667940966953823992831718792065296891904, 11538074522195751528799254813753920021928398238142315556998680824801, [805304831, 783487, 146683, 131071, 8191, 6143, 1951, 127], 805304831, 5) [] (by decide +kernel)

def branch983 : Branch :=
  prove (24378119545061097455554703964775265341416874039876048212157531888651588438965317686788096, 22828710057116199633811663311632287608800923626187790690942959124437027336101275048394911, [450610151, 33554167, 1048447, 524287, 6143, 6121, 1951, 127], 450610151, 5) [] (by decide +kernel)

def branch984 : Branch :=
  prove (1440728243816375506086697683587588210828126320040012954004588490156670976, 1349159361243609472411897613990198591941376674946649083807412042986219743, [16777183, 4194271, 1048447, 146683, 6143, 6121, 1951, 127], 16777183, 4) [] (by decide +kernel)

def branch985 : Branch :=
  prove (1076503222749376212373046246348538407518503257028602339279008469574746112, 1008083500358383664857644635141765422732103077819019331870942967025570047, [12535807, 4194271, 1048447, 524287, 146683, 6143, 1951, 127], 12535807, 4) [] (by decide +kernel)

def branch986 : Branch :=
  prove (81807596444793972310190927175784777410259815387813189421866418176, 76608125306492171378303258776866192987264923323184284255892726497, [3995647, 1048447, 524287, 146683, 131071, 6143, 6121, 127], 3995647, 4) [] (by decide +kernel)

def branch987 : Branch :=
  prove (85874258982697901273938325024484932085630480063877999669347876864, 80416322647467663219260206793369220085480183112185703869798168321, [4194271, 1048447, 524287, 146683, 6143, 6121, 1951, 127], 4194271, 4) [branch983, branch984, branch985] (by decide +kernel)

def branch988 : Branch :=
  prove (64406062772173670994932092070488702099023068844248162464394379264, 60312582304508846712516772753654739137389264332192155576739167271, [3145721, 1048447, 146683, 131071, 6143, 6121, 1951, 127], 3145721, 5) [] (by decide +kernel)

def branch989 : Branch :=
  prove (24381049249789112291082455357976989874663175741180284933554045448711763192642476334645248, 22831453560094601633296482543865548487260882895828411210270172434074690532661853466432349, [450610151, 33554167, 1048573, 8191, 6143, 6121, 1951, 127], 450610151, 5) [] (by decide +kernel)

def branch990 : Branch :=
  prove (1612519388564563303925917747540579611226514261097769046302764112300474368, 1510031924241370017455661295234448678795471063371461447854597145790239997, [18775423, 4194271, 1048573, 8191, 6143, 6121, 1951, 127], 18775423, 4) [branch989] (by decide +kernel)

def branch991 : Branch :=
  prove (1076632594359667253419201137985548460319736443042964142529860352612499456, 1008204649563870595853462319034253896105830357297910679202582753122382973, [12535807, 4194271, 1048573, 146683, 8191, 6143, 1951, 127], 12535807, 4) [] (by decide +kernel)

def branch992 : Branch :=
  prove (85884579147962959660773452974514962284021615762060502404779999232, 80425986900075168344045366926457458710542556797333484729190769539, [4194271, 1048573, 146683, 8191, 6143, 6121, 1951, 127], 4194271, 4) [branch990, branch991] (by decide +kernel)

def branch993 : Branch :=
  prove (63900289874051020603250030370992217472271314568578178636593496064, 59838954859571847781573190187634748284706366391609211180144552087, [3120643, 1048573, 146683, 131071, 8191, 6121, 1951], 3120643, 4) [] (by decide +kernel)

def branch994 : Branch :=
  prove (96113828671400594040449085349518704165521118508193570881905098752, 90005102044133224172764803604156838742604854718812465122380976809, [4194271, 1173463, 524287, 8191, 6143, 6121, 1951, 127], 4194271, 4) [] (by decide +kernel)

def branch995 : Branch :=
  prove (20476635551524307355549056659776705536508270270039831085056, 19175200386449795052357219389604882162011600298915707814109, [1048573, 146683, 131071, 8191, 6143, 6121, 1951, 127], 1048573, 4) [branch992, branch993] (by decide +kernel)

def branch996 : Branch :=
  prove (15300015292189846898153510676647648585019075103266881667072, 14327586372315890811785350898700767910739626791264481507871, [783487, 524287, 146683, 131071, 8191, 6143, 1951, 127], 783487, 4) [branch982] (by decide +kernel)

def branch997 : Branch :=
  prove (20474175013613304352683451389057488900488685536817354637312, 19172896230946370231980767764736522767718200162122500875551, [1048447, 524287, 146683, 131071, 6143, 6121, 1951, 127], 1048447, 4) [branch986, branch987, branch988] (by decide +kernel)

def branch998 : Branch :=
  prove (22915497295216093291147804755990718810206185604603986313216, 21459057377106349154063913276981110362827021601325347151479, [1173463, 524287, 131071, 8191, 6143, 6121, 1951, 127], 1173463, 4) [branch994] (by decide +kernel)

def branch999 : Branch :=
  prove (30710012723385796273601377580998694741961175742319377252352, 28758183125193622998019527217111603028262769221863365276831, [1572607, 524287, 146683, 131071, 8191, 6121, 1951, 127], 1572607, 4) [] (by decide +kernel)

def branch1000 : Branch :=
  prove (39051389720179184632651236322512605477311488221773824, 36569467163874691212982141011958188487828613263579873, [1048447, 146683, 131071, 6143, 6121, 1951, 127], 1048447, 4) [] (by decide +kernel)

def branch1001 : Branch :=
  prove (19528078658753990996867227930290762060196295416479744, 18286948439879526797235118002852335661905847565134433, [524287, 146683, 131071, 8191, 6143, 6121, 1951, 127], 524287, 4) [branch995, branch996, branch997, branch998, branch999] (by decide +kernel)

def branch1002 : Branch :=
  prove (29182463249568647190386792519851014299429083067449344, 27327754402294717991835294216146438707691830602827233, [783487, 146683, 131071, 8191, 6143, 1951, 127], 783487, 4) [] (by decide +kernel)

def branch1003 : Branch :=
  prove (156808442557094911491029565764052755826827904703794431901538410386881365361557504, 146842108168938566510924389811593681139710267177193974137747471428637667804770517, [127860223, 33554167, 524287, 262111, 36671, 6143, 6121, 127], 127860223, 4) [] (by decide +kernel)

def branch1004 : Branch :=
  prove (13022469415492873238792383681351853491782708565763923378176, 12194806388338440870131929962797768500558447998221822836147, [783487, 262111, 249727, 131071, 36671, 6143, 127], 783487, 4) [] (by decide +kernel)

def branch1005 : Branch :=
  prove (8713171052943382661873852513638538613443109594227219103744, 8159386945413473116186267873018708671785556324579529959001, [524221, 249727, 131071, 36671, 6143, 6121, 127], 524221, 4) [] (by decide +kernel)

def branch1006 : Branch :=
  prove (8364509186764264935291652589119909380001257201132490102937134434647241263208012250328974573332873949755613049694191616, 7832882866564947813504719099665258679692176829224957694742520078696708619988139452994443781156158849078486300739459457, [2045763583, 1073733343, 600817663, 1572607, 1048573, 1048447, 783487, 127], 2045763583, 4) [] (by decide +kernel)

def branch1007 : Branch :=
  prove (3807926690793181587892450506528229670416756468822757749905282160241937092118783764262152617586589696, 3565904837907927654716907697644907011038813861094260801221732642195487950921693416697240419971705953, [600817663, 33554167, 1572607, 1048573, 1048447, 783487, 249727, 127], 600817663, 4) [branch1006] (by decide +kernel)

def branch1008 : Branch :=
  prove (26048118532955101348354830208188104945594908697530963329024, 24392636924519749833005326615080456958511039314045289321299, [783487, 524287, 249727, 131071, 36671, 8191, 6143, 127], 783487, 4) [branch1007] (by decide +kernel)

def branch1009 : Branch :=
  prove (16621147248576714944954337119843384317031924631601152, 15564784595453965247836824303144491868478287448575181, [262111, 249727, 131071, 36671, 6143, 6121, 127], 262111, 4) [branch1003, branch1004, branch1005] (by decide +kernel)

def branch1010 : Branch :=
  prove (66557003013585640957178758969131952832809795584, 62327199683870647738677933515977414810886638003, [262111, 131071, 36671, 6143, 6121, 1951, 127], 262111, 4) [] (by decide +kernel)

def branch1011 : Branch :=
  prove (37246854131229383462652641163426899071114149888, 34879652632774657386574753909313669158124934559, [146683, 131071, 8191, 6143, 6121, 1951, 127], 146683, 4) [branch1000, branch1001, branch1002] (by decide +kernel)

def branch1012 : Branch :=
  prove (63412385730438571850790261872189691113081143296, 59382416592413005359701898444340343856146012371, [249727, 131071, 36671, 8191, 6143, 6121, 127], 249727, 4) [branch1008, branch1009] (by decide +kernel)

def branch1013 : Branch :=
  prove (18600893882829489555249648941704612618709646855634944, 17418721905036003268827192126848376076660745991251713, [262111, 249727, 146683, 6143, 6121, 127], 262111, 4) [] (by decide +kernel)

def branch1014 : Branch :=
  prove (74484614792211884751608345646882258371947266048, 69751055773048181689713936125642706141749774719, [262111, 146683, 6143, 6121, 1951, 127], 262111, 4) [] (by decide +kernel)

def branch1015 : Branch :=
  prove (284170945215067928029271249110617821282304, 266112661326873659211990096278457241938529, [146683, 8191, 6143, 6121, 1951, 127], 146683, 4) [branch1013, branch1014] (by decide +kernel)

def branch1016 : Branch :=
  prove (10066632135132328850540776120869864952533284084630439356434219008, 9426826762514669272267968208147731067003737928829209818340230529, [776221, 524287, 249727, 131071, 36857, 8191, 6121], 776221, 4) [] (by decide +kernel)

def branch1017 : Branch :=
  prove (13597064150224059507063411810504943392165664760806334891789647872, 12732879216973281390868753182312594214800769394627559092590073803, [1048447, 524287, 388111, 249727, 131071, 36857, 6121], 1048447, 4) [] (by decide +kernel)

def branch1018 : Branch :=
  prove (12968753958445301538143438501961893572371414472445304766464, 12144513949654375844338105008944271112226721421900734221749, [524287, 388111, 249727, 131071, 36857, 8191, 6121], 524287, 4) [branch1016, branch1017] (by decide +kernel)

def branch1019 : Branch :=
  prove (14587077778516188927958761989343551983547766821622210625536, 13659986735823378480756662367996030917917728489225374420197, [589711, 388111, 249727, 131071, 8191, 6121], 589711, 4) [] (by decide +kernel)

def branch1020 : Branch :=
  prove (57477268034767155104381816454491940587203868192010765731229926142856478588928, 53824179792549010418712392839213116633188881442560797084517058066660859379783, [2358841, 1048447, 524287, 249727, 131071, 6121, 191, 127], 2358841, 4) [] (by decide +kernel)

def branch1021 : Branch :=
  prove (20659891717228353104334261000939139160038335576907246778525417472, 19346833601522581793071062937908851454878569585698968851824310603, [1048447, 589711, 524287, 249727, 131071, 6121, 191, 127], 1048447, 4) [branch1020] (by decide +kernel)

def branch1022 : Branch :=
  prove (15438798339782047289907216650805575729287590290104902640868524032, 14457566875536982833951423284184505559011038086799359441926271563, [783487, 589711, 524287, 249727, 131071, 8191, 191, 127], 783487, 4) [] (by decide +kernel)

def branch1023 : Branch :=
  prove (33414978043568097709278348780666131354792983655350272, 31291341780197870826485477115939180059897094959691259, [524287, 249727, 131071, 36857, 8191, 6121, 191, 127], 524287, 4) [branch1021, branch1022] (by decide +kernel)

def branch1024 : Branch :=
  prove (16705449533378069356487973319240495723090169013731328, 15643731172715409918996532228218388830315623803336027, [262111, 249727, 131071, 36857, 6121, 191, 127], 262111, 4) [] (by decide +kernel)

def branch1025 : Branch :=
  prove (24735935131922343326842190746234690804236248917475328, 23163866259614249150442610648259962791804338886718027, [388111, 249727, 131071, 36857, 8191, 6121], 388111, 4) [branch1018, branch1019] (by decide +kernel)

def branch1026 : Branch :=
  prove (10664739833869998493430951267568011084501029472180365949851926528, 9986922513246808213082371315240152321746534911279819911898252459, [783487, 524287, 388111, 262111, 131071, 36857, 1951], 783487, 4) [] (by decide +kernel)

def branch1027 : Branch :=
  prove (14273057030306015918879250600441691072383472979499437190486687744, 13365910730468719236460108894130103295231100645607922791927480961, [1048573, 388111, 262111, 131071, 36857, 6121, 1951], 1048573, 4) [] (by decide +kernel)

def branch1028 : Branch :=
  prove (13611873868993524461677717166782402646244779080445859987456, 12746762247806036619729965290094350412638033446987403635157, [524287, 388111, 262111, 131071, 36857, 6121, 1951], 524287, 4) [branch1026, branch1027] (by decide +kernel)

def branch1029 : Branch :=
  prove (82064950995849488629570440201926248484773564654435693716940523611737048768394681973933504028368437248, 76849117524611830900768783381230610694268692518457546570124295615333292490950745013168505577958361749, [255721471, 150966271, 33554167, 1048573, 783487, 524221, 191, 127], 255721471, 4) [] (by decide +kernel)

def branch1030 : Branch :=
  prove (320915370750914059455947603030871996876248094858595580573462847936903197430345942846494736384, 300518830992536527762929939430978053048461826337834364209973966618287177344411353762189587819, [150966271, 33554167, 1048573, 783487, 524221, 1951, 191, 127], 150966271, 4) [branch1029] (by decide +kernel)

def branch1031 : Branch :=
  prove (60352427649202068747819834020336722031591522467695353821580278291040972046336, 56516586936837052149531488544567647047010570308766961514819774900951540456819, [3995647, 1048573, 783487, 524221, 131071, 36857, 191, 127], 3995647, 4) [] (by decide +kernel)

def branch1032 : Branch :=
  prove (14404839956484206492515975119004405704382494413894277422401978368, 13489322659797725517365531441382769079614569743516721953346372049, [783487, 524287, 524221, 131071, 36857, 1951, 191, 127], 783487, 4) [branch1030, branch1031] (by decide +kernel)

def branch1033 : Branch :=
  prove (14346006269355942293477762510284407314804065666900753989047943168, 13434228149599914039120749204265337825420477661351665595996845649, [780287, 524287, 524221, 131071, 36857, 6121, 1951, 191], 780287, 5) [] (by decide +kernel)

def branch1034 : Branch :=
  prove (19111834864349094924371882563514358652770387202624273682232789870575616, 17897147341685603534450493786121872896337573318653573123566840248604639, [1179421, 783487, 524287, 262111, 131071, 1951, 191, 127], 1179421, 4) [] (by decide +kernel)

def branch1035 : Branch :=
  prove (39767218556927319662124952237009721077596829856355894286145981352033084506112, 37239728514142734839575366230520401763920110133165856046367343330922803227673, [1554733, 1179421, 1048573, 262111, 131071, 1951, 191], 1554733, 4) [] (by decide +kernel)

def branch1036 : Branch :=
  prove (16204407637257143689342646282258901947539037937756183691870076928, 15174519820899919142062498281887360744244483792177325249903842859, [783487, 589711, 524287, 262111, 131071, 1951, 191, 127], 783487, 4) [branch1034] (by decide +kernel)

def branch1037 : Branch :=
  prove (35067610221066593550570373964308732496755568381263872, 32838949729472763870731963789293396432972352311959121, [524221, 131071, 36857, 6121, 1951, 191, 127], 524221, 4) [branch1032, branch1033] (by decide +kernel)

def branch1038 : Branch :=
  prove (25962589014040993617396768888058476726998861466304512, 24312565918678198428971088907591358192436649100564011, [388111, 262111, 131071, 36857, 6121, 1951], 388111, 4) [branch1028] (by decide +kernel)

def branch1039 : Branch :=
  prove (35072025263309365496757938859871384152628053449637888, 32843084189332527600943970385004162243889076699674587, [524287, 262111, 131071, 36857, 6121, 1951, 191, 127], 524287, 4) [branch1035, branch1036] (by decide +kernel)

def branch1040 : Branch :=
  prove (29394971591822252501346033544354222706678282217526162217153090239592600174592, 27526728069879787874390061108777710689858405597939275006695554567430082882739, [1179421, 1048447, 776221, 524287, 131071, 6121, 1951], 1179421, 4) [] (by decide +kernel)

def branch1041 : Branch :=
  prove (24923201018653418794414580654213862982612061007447853454618525209460736, 23339187677580599187559032023999666522690714849014283285354046237458959, [1048447, 776221, 589711, 524287, 131071, 6121, 1951], 1048447, 4) [branch1040] (by decide +kernel)

def branch1042 : Branch :=
  prove (25156500227644578206232612535600267810653084368393711860076317186719744, 23557659656134774652660857311754547641539432848260551786658935566607973, [1048447, 783487, 589711, 524287, 388111, 131071, 1951], 1048447, 4) [] (by decide +kernel)

def branch1043 : Branch :=
  prove (196409057296263696655473108234222396495064435863019244104576148127099110278854084522934272, 183925867474118974899813839328045509065336142289257214241417279524453286621809679280075791, [2358841, 2096893, 1048573, 388111, 131071, 6121, 1951], 2358841, 4) [] (by decide +kernel)

def branch1044 : Branch :=
  prove (83265033137558046132582474042018243059545504049452758643680309290363284305966268416, 77972982271428627406346523283275773596158512714191933344136921278057014704174498951, [2096893, 1179421, 1048573, 388111, 131071, 6121, 1951], 2096893, 4) [branch1043] (by decide +kernel)

def branch1045 : Branch :=
  prove (23771518490810625605098756117817824997150131439468484325992824832, 22260722456719890645458503886223782911955220291549580746908566897, [776221, 589711, 524287, 131071, 8191, 6121, 1951], 776221, 4) [branch1041] (by decide +kernel)

def branch1046 : Branch :=
  prove (32108341452127637189379559783430336917289204644351555939690610688, 30067709682655582865651704893322477133046793180053468387680887579, [1048447, 589711, 524287, 388111, 131071, 6121, 1951], 1048447, 4) [branch1044] (by decide +kernel)

def branch1047 : Branch :=
  prove (22943489503028086981984930217606856547050874714123996693323055104, 21485317753955095048235667827838711337785692223843453800800546331, [749183, 589711, 524287, 388111, 131071, 8191, 6121], 749183, 5) [] (by decide +kernel)

def branch1048 : Branch :=
  prove (30624638944542444822613577195464474077197156792088454496256, 28678330600073807131549525053076099347937275971082437536357, [589711, 524287, 388111, 131071, 8191, 6121, 1951], 589711, 4) [branch1042, branch1045, branch1046, branch1047] (by decide +kernel)

def branch1049 : Branch :=
  prove (99051508569012458862611284061998217277342744576, 92756755415370581276524407245752212583358382901, [388111, 131071, 36857, 8191, 6121, 1951], 388111, 4) [branch1048] (by decide +kernel)

def branch1050 : Branch :=
  prove (50170934576953933949601085939223362187330322432, 46982438657548471903870278218323384821028883453, [196583, 131071, 36857, 6121, 1951, 191, 127], 196583, 5) [] (by decide +kernel)

def branch1051 : Branch :=
  prove (63734012686859317225033471642811072072587935744, 59683611800784438344810146190806142551497738757, [249727, 131071, 36857, 8191, 6121, 191, 127], 249727, 4) [branch1023, branch1024, branch1025] (by decide +kernel)

def branch1052 : Branch :=
  prove (49785051427357047386443367905506957374999494656, 46621077567066521330735002733331778436705744261, [195071, 131071, 36857, 8191, 6121, 1951, 191], 195071, 5) [] (by decide +kernel)

def branch1053 : Branch :=
  prove (127452465312027506687072550348209348473283149824, 119353107649406885726030412739800480886814198437, [262111, 249727, 36857, 6121, 191, 127], 262111, 4) [] (by decide +kernel)

def branch1054 : Branch :=
  prove (255213723278364129072564837114024346779648, 238995430212930273237616061502385174816891, [131071, 36857, 8191, 6121, 1951, 191, 127], 131071, 4) [branch1037, branch1038, branch1039, branch1049, branch1050, branch1051, branch1052] (by decide +kernel)

def branch1055 : Branch :=
  prove (1298084123119934738528263535125856256, 1215586402353405567964893412013991263, [24571, 8191, 6121, 1951, 191, 127], 24571, 3) [branch977, branch978, branch979, branch980, branch981] (by decide +kernel)

def branch1056 : Branch :=
  prove (1937300218258759837673306216837677056, 1814202472862388001417956384028532563, [36671, 8191, 6143, 6121, 1951, 127], 36671, 4) [branch1010, branch1011, branch1012, branch1015] (by decide +kernel)

def branch1057 : Branch :=
  prove (8694764692250733890025273949525516493102939037785577750528, 8142152396357302640438007432190802256220095438294500945207, [1048573, 131071, 97927, 15607, 6143, 191, 127], 1048573, 3) [] (by decide +kernel)

def branch1058 : Branch :=
  prove (8291989589910424910426230241762161271501047172431872, 7764983836468517347326325808685520470410830183777859, [524287, 131071, 97927, 15607, 6143, 191, 127], 524287, 3) [branch1057] (by decide +kernel)

def branch1059 : Branch :=
  prove (15815715007611131497242413028263399641992658944, 14810559553199902624566937209363422076860250557, [131071, 97927, 15607, 6143, 191, 127], 131071, 3) [branch1058] (by decide +kernel)

def branch1060 : Branch :=
  prove (9207403174550957201486621107838046842779582272110592, 8622240967240446909008800941965603261606207663143591, [388111, 146891, 131071, 15607, 6143], 388111, 4) [] (by decide +kernel)

def branch1061 : Branch :=
  prove (4990351844388270734014443582240844156894466300073770771604255925075968, 4673193376896581635880287436044417491027880603490274650776122341987231, [776221, 524287, 499423, 391711, 131071, 6143], 776221, 3) [] (by decide +kernel)

def branch1062 : Branch :=
  prove (62681447420900778813595165889483748895648382976, 58698224991595447706182141465206195489214503701, [388111, 131071, 15607, 12241, 6143], 388111, 3) [branch1061] (by decide +kernel)

def branch1063 : Branch :=
  prove (23723572511416697245863619542395099462988988416, 22215914950208695216081999587658178360330440681, [146891, 131071, 15607, 6143, 191, 127], 146891, 4) [branch1060] (by decide +kernel)

def branch1064 : Branch :=
  prove (161503502651040882048468395436069353422848, 151240817682558463187547226090490080129691, [131071, 15607, 12241, 6143, 191, 127], 131071, 3) [branch1062, branch1063] (by decide +kernel)

def branch1065 : Branch :=
  prove (136246401230897479947108034949859105570816, 127588489701105026665217015438226302005633, [110573, 15607, 12241, 191, 127], 110573, 5) [] (by decide +kernel)

def branch1066 : Branch :=
  prove (141134830408138490281880314325602184440245487545086781157885174800700960982838607028944896, 132164670845676832597455050820171438366551694014629839659070485610261274464412612088503507, [37741471, 4194271, 1048573, 249727, 24481, 191, 127], 37741471, 4) [] (by decide +kernel)

def branch1067 : Branch :=
  prove (720925638112152255538002925958675584801518984760948613078581248, 675106890940693244610235800230320439724207362937991463957022619, [589711, 524287, 249727, 131071, 24481, 191, 127], 589711, 4) [branch1066] (by decide +kernel)

def branch1068 : Branch :=
  prove (3623851723556287166115601836586950394361543688978432, 3393553300091717130756037275390170264296835457867931, [388111, 131071, 36857, 24481, 1951], 388111, 4) [] (by decide +kernel)

def branch1069 : Branch :=
  prove (2331742495002124338901443437582929536018261693431808, 2183555438964637034024577815808779059578460358987467, [249727, 131071, 36857, 24481, 191, 127], 249727, 4) [branch1067] (by decide +kernel)

def branch1070 : Branch :=
  prove (47491092814722252179296926243556731912192, 44472849753964591312920970496700920603153, [24571, 24481, 1951, 191, 127], 24571, 3) [] (by decide +kernel)

def branch1071 : Branch :=
  prove (70877151054106073250821132964500751777792, 66373524615507530342115701806378228783453, [36671, 24481, 6143, 1951, 127], 36671, 4) [] (by decide +kernel)

def branch1072 : Branch :=
  prove (108359745980849126404164036045131353157536005646138224272358312281679202848079872, 101472684003067834701966061574740481083968655014551572485250858366332786856748833, [2147483647, 67108351, 1048573, 146683, 24571, 12241, 1951, 127], 2147483647, 4) [] (by decide +kernel)

def branch1073 : Branch :=
  prove (80958963046360727314048581862088189331140029609031860554073370400392768680624128, 75813423137560347904269201550666395873162398497372683222443021718912609312499489, [1604452351, 67108351, 1048573, 146683, 24571, 1951, 127], 1604452351, 4) [] (by decide +kernel)

def branch1074 : Branch :=
  prove (50458938805781829359086247182046693357422950512793950863349396866596864, 47251900681443389218025585074334436169966632120552568047215894988527839, [67108351, 1048573, 146683, 24571, 12241, 1951, 127], 67108351, 4) [branch1072, branch1073] (by decide +kernel)

def branch1075 : Branch :=
  prove (1123542025213464854738930892496718623887098862594755123440779264, 1052132981422182246955374335631658986973442912158933185949055371, [1566847, 524287, 146683, 131071, 24571, 1951, 127], 1566847, 4) [] (by decide +kernel)

def branch1076 : Branch :=
  prove (717071486968400798762184265797779123365571429133365280768, 671496949875885933314085124860090989722316800656945563893, [524287, 146683, 131071, 24571, 12241, 1951, 127], 524287, 4) [branch1074, branch1075] (by decide +kernel)

def branch1077 : Branch :=
  prove (2328504228323336975633628345806202977557979817050112, 2180522996997481971114625061489381972237175031629391, [249727, 131071, 36671, 24571, 12241, 127], 249727, 4) [] (by decide +kernel)

def branch1078 : Branch :=
  prove (1367705320298005673908585101695593115550177438990336, 1280781232179867006647285026827083238230810225424139, [146683, 131071, 24571, 12241, 1951, 127], 146683, 4) [branch1076] (by decide +kernel)

def branch1079 : Branch :=
  prove (10434763491043134108799629987301583218003673088, 9771659880369166380414317635686637305207179509, [146683, 24571, 12241, 1951, 127], 146683, 4) [] (by decide +kernel)

def branch1080 : Branch :=
  prove (71137707528040782285727345772555856248832, 66617534958851171440550831627977593212623, [36671, 24571, 12241, 1951, 127], 36671, 4) [branch1077, branch1078, branch1079] (by decide +kernel)

def branch1081 : Branch :=
  prove (1939837138090117318000854760377286656, 1816627170212188689715329050966092913, [24571, 12241, 1951, 191, 127], 24571, 3) [branch1080] (by decide +kernel)

def branch1082 : Branch :=
  prove (1232173939903571182620761073578409984, 1153884670770486707109484371756453221, [15607, 12241, 6143, 191, 127], 15607, 3) [branch1059, branch1064, branch1065] (by decide +kernel)

def branch1083 : Branch :=
  prove (52827776457754140425210138984448, 49472402521403506896947353059053, [8191, 6143, 6121, 1951, 191, 127], 8191, 3) [branch1053, branch1054, branch1055, branch1056] (by decide +kernel)

def branch1084 : Branch :=
  prove (134622863952874422764508357097582810789987346377657572422320128, 126066901268918021925921286003131679024105446654247994770216901, [499423, 262111, 195071, 131071, 24481, 191], 499423, 3) [] (by decide +kernel)

def branch1085 : Branch :=
  prove (269556256713482777688914343518899393681495775889139433472, 252425101104510649140951229725366430909480433729019277787, [262111, 195071, 131071, 24481, 15607, 191], 262111, 3) [branch1084] (by decide +kernel)

def branch1086 : Branch :=
  prove (257136678249551452030326410307270286135525851496150093886615773237594913954070528, 240793805814743148099277433795287353176927636253617862625347090446350438995679817, [3145327, 776221, 524287, 499423, 131071, 24481], 3145327, 3) [] (by decide +kernel)

def branch1087 : Branch :=
  prove (110436141771921722943043473132466145132905826805578666258128584812204654592, 103417203685413968572661782720492738667158070204020954207863987266389074023, [1048573, 499423, 388111, 196583, 131071, 24481], 1048573, 3) [] (by decide +kernel)

def branch1088 : Branch :=
  prove (81751943914768651164624614764269508978245146927808512780420920564594507776, 76556048326531120007324336641400831511931076245369038775728911635054300871, [776221, 524287, 499423, 196583, 131071, 24481], 776221, 3) [branch1086] (by decide +kernel)

def branch1089 : Branch :=
  prove (200882554804679802718914814106549350475684243422910908848930816, 188115694652617479089291580959519441324889664608797242725780173, [499423, 388111, 196583, 131071, 24481], 499423, 3) [branch1087, branch1088] (by decide +kernel)

def branch1090 : Branch :=
  prove (2178649508930807334888458944332416784763905740904341257118602588326934751450771925830088358714769670144, 2040180248840008961750665824047231453556736484538238456833025435844288913905185441346167546906328965477, [200548351, 33554167, 1048573, 524221, 499423, 388111], 200548351, 2) [] (by decide +kernel)

def branch1091 : Branch :=
  prove (10863462537606927504886497119320216526954585699633878103962692190693916803917550645492655849472, 10173009344963444559814235640597371222248227234430057501859117434699270670668269126511878160027, [33554167, 1048573, 524221, 499423, 388111, 24481], 33554167, 2) [branch1090] (by decide +kernel)

def branch1092 : Branch :=
  prove (77190740149280465926197514096596890045149544452898746110891577316564731252703232, 72284718503906684616523343547358803827138215180359180764350674770888406121208611, [1048573, 524221, 499423, 388111, 131071, 24481], 1048573, 2) [branch1091] (by decide +kernel)

def branch1093 : Branch :=
  prove (73614966754163717511780297906105711227962494256865749208822245560699322368, 68936276734101187629781945126718696578243207845671384600166774054728098207, [524287, 524221, 499423, 388111, 131071, 24481], 524287, 2) [branch1092] (by decide +kernel)

def branch1094 : Branch :=
  prove (85723126342372453163597420051058664646372383184973739097242647201940250585726976, 80274834942892008343311749548319952477143247255997917305246386540346974910833217, [786431, 776221, 524287, 499423, 262111, 131071, 24481], 786431, 3) [] (by decide +kernel)

def branch1095 : Branch :=
  prove (110436352412547509814972288921286261721997551196659897680357741988683972608, 103417499581809830374740891509402544477852631217137796201399326403623420277, [786431, 524287, 499423, 388111, 262111, 131071, 24481], 786431, 3) [] (by decide +kernel)

def branch1096 : Branch :=
  prove (536304635752866776443569162626143585345475970779433664512, 502222054609720217504107338968589338582922938904313818667, [388111, 262111, 131071, 24481, 15607], 388111, 2) [branch1093, branch1094, branch1095] (by decide +kernel)

def branch1097 : Branch :=
  prove (407518120385737742647807511461643177849190464336336781312, 381619712780640587523553311919954988214269595129254498267, [294911, 262111, 131071, 24481, 15607, 191, 127], 294911, 4) [] (by decide +kernel)

def branch1098 : Branch :=
  prove (1028401052654906214476690664749799298320930655174656, 963046576086126294359836976415970451104610007702917, [195071, 131071, 24481, 15607, 8191, 191], 195071, 3) [branch1085] (by decide +kernel)

def branch1099 : Branch :=
  prove (1036372173018742224751300840916044051740494955282432, 970511173197138300024810619388739070335916405535741, [196583, 131071, 24481, 15607, 191, 127], 196583, 3) [branch1089] (by decide +kernel)

def branch1100 : Branch :=
  prove (1381829564024989633001734454554725402320659940376576, 1294016543230468132838562521981055261466237594152997, [262111, 131071, 24481, 15607, 191, 127], 262111, 2) [branch1096, branch1097] (by decide +kernel)

def branch1101 : Branch :=
  prove (2965446563927087155732952442799387432873623552, 2776991374982304623044240125748882204774424699, [73727, 24481, 15607, 8191, 191, 127], 73727, 4) [] (by decide +kernel)

def branch1102 : Branch :=
  prove (658403918481652865334412108719539564162798516699136, 616563081518920209057265761598648698704639847629063, [131071, 110587, 15607, 12241, 8191, 191, 127], 131071, 5) [] (by decide +kernel)

def branch1103 : Branch :=
  prove (150854093611842882789156800230818559472100675946259939328, 141266761076704394348250165088309274006168303426575983109, [391711, 131071, 48767, 36671, 15607, 8191], 391711, 4) [] (by decide +kernel)

def branch1104 : Branch :=
  prove (168822340906979075767857941322764507885785030750283759616, 158093188539144667212307672678536588864407727502807218457, [391711, 146683, 48767, 15607, 8191], 391711, 4) [] (by decide +kernel)

def branch1105 : Branch :=
  prove (430985879694722336226252811562485979203560347271168, 403596499815283888408310393832536203640969305183687, [146683, 48767, 15607, 12241, 8191], 146683, 4) [branch1104] (by decide +kernel)

def branch1106 : Branch :=
  prove (385114812954014385030728699224988153214863665004544, 360640270701370128355471674495506314620136537974619, [131071, 48767, 36671, 15607, 12241, 8191], 131071, 4) [branch1103] (by decide +kernel)

def branch1107 : Branch :=
  prove (287185190088729743999809944300598537543237233328432687508502434742694144939592079333836980224, 268932465765910313080935663875443708656550195442387290964503262930973421203602166035068145171, [16777183, 4194271, 524221, 499423, 146683, 97927, 127], 16777183, 3) [] (by decide +kernel)

def branch1108 : Branch :=
  prove (12838276378269417672474356588309538768433945449670676796317503136242750154537787457536, 12022309552008678587179147687825548970667774180800381512571763732354868445283318284987, [3145721, 524221, 499423, 146683, 131071, 97927, 127], 3145721, 4) [] (by decide +kernel)

def branch1109 : Branch :=
  prove (6122549638027887469492684810631793643248940648717175596099122529461966552956928, 5733422076472535188460569968542381715408311575528680995594802919944550230365617, [786431, 524287, 499423, 262111, 146683, 131071, 97927, 127], 786431, 4) [] (by decide +kernel)

def branch1110 : Branch :=
  prove (8163383946921608067113014834878822819615827804295811568583223097747869003677696, 7644550617909308814339293890531261893886227137138332056587074113526827997249811, [1048573, 499423, 262111, 146683, 131071, 97927, 127], 1048573, 3) [] (by decide +kernel)

def branch1111 : Branch :=
  prove (7784244411222984066098177128391447397616493410779646426425398411422334976, 7289514684952415252276006255206445113604406556719376377819546762123268781, [524221, 499423, 146683, 131071, 97927, 127], 524221, 3) [branch1107, branch1108] (by decide +kernel)

def branch1112 : Branch :=
  prove (22299394731242884791264141463177297985995029155284851301023744, 20882205852216475342505866238432699741564612051518645919207671, [196583, 146683, 131071, 97927, 15607, 127], 196583, 4) [] (by decide +kernel)

def branch1113 : Branch :=
  prove (29732526308323846388352188617569730647993372207046468401364992, 27842976544921547481214322223294147316712238746156095901117807, [262111, 146683, 131071, 97927, 15607, 127], 262111, 3) [branch1109, branch1110, branch1111] (by decide +kernel)

def branch1114 : Branch :=
  prove (4441992336914228419861074748073651496542011392, 4159758617375764586073090545783965496968380709, [73727, 36671, 15607, 12241, 8191, 127], 73727, 5) [] (by decide +kernel)

def branch1115 : Branch :=
  prove (7896875265625294968641910663242047104963575808, 7395170313969900308722531107008967429206974757, [131071, 36671, 15607, 12241, 8191, 127], 131071, 3) [] (by decide +kernel)

def branch1116 : Branch :=
  prove (5900003059479933820260353297652947913321480192, 5525149295695694909875344688879059085838602109, [97927, 36671, 15607, 8191, 127], 97927, 3) [branch1112, branch1113] (by decide +kernel)

def branch1117 : Branch :=
  prove (45422860120605248076131736216394505650176, 42536997036538559712846393466215509374619, [27647, 15607, 12241, 8191, 191, 127], 27647, 5) [branch1102] (by decide +kernel)

def branch1118 : Branch :=
  prove (40221443195625639590561963471128844304384, 37665866982005298235981935054306864578437, [24481, 15607, 8191, 191, 127], 24481, 2) [branch1098, branch1099, branch1100, branch1101] (by decide +kernel)

def branch1119 : Branch :=
  prove (30045329350608679717024638018135949049856, 28135930292877369749658986411425580349899, [18287, 15607, 12241, 8191, 191], 18287, 4) [] (by decide +kernel)

def branch1120 : Branch :=
  prove (60248376965525016545424733453689934577664, 56421102409914476190175791036987338383067, [36671, 15607, 12241, 8191, 127], 36671, 3) [branch1105, branch1106, branch1114, branch1115, branch1116] (by decide +kernel)

def branch1121 : Branch :=
  prove (4133391675832221461906966789489841862845923328, 3870694293110900923599998450883159703138568807, [131071, 18287, 16381, 12241, 1951, 191], 131071, 4) [] (by decide +kernel)

def branch1122 : Branch :=
  prove (664099810308593578235003849342377023374999871843099002498187264, 621891417355007305529938998352618382230814815009468403868765767, [4194271, 388111, 73727, 24481, 16381, 1951], 4194271, 4) [] (by decide +kernel)

def branch1123 : Branch :=
  prove (7524177968299270881584710167844914201689368198122777591785352704557056, 7045960974017915870455789156970021388350225974874947036807334718062459, [33548287, 1048573, 131071, 73727, 24481, 1951, 191, 127], 33548287, 4) [] (by decide +kernel)

def branch1124 : Branch :=
  prove (224279044233174309269811626985106190864027642725696691043827712, 210024463365831938615995182018385063545874219296947919779252357, [1048573, 131071, 73727, 24481, 16381, 1951, 191, 127], 1048573, 4) [branch1123] (by decide +kernel)

def branch1125 : Branch :=
  prove (2058790995437102169401171080328171966271848448, 1927946544528782047902437390267341879276722857, [48767, 24481, 16381, 1951, 191], 48767, 3) [] (by decide +kernel)

def branch1126 : Branch :=
  prove (404212638762984601202806096277790615451428534091776, 378525550993729997603061542891708139923909568050377, [131071, 48767, 36671, 16381, 12241, 1951], 131071, 4) [] (by decide +kernel)

def branch1127 : Branch :=
  prove (3083897695640446481344651003095936702357700608, 2887942801944976368556443018606008498629823287, [48767, 36671, 16381, 12241, 1951], 48767, 4) [branch1126] (by decide +kernel)

def branch1128 : Branch :=
  prove (42216022708273912594348160275758119387136, 39533835268291714641098230161120058221271, [24481, 16381, 1951, 191, 127], 24481, 2) [branch1122, branch1124, branch1125] (by decide +kernel)

def branch1129 : Branch :=
  prove (63236091199976346812349306986055132512256, 59219201549100341799914758312096468895561, [36671, 16381, 12241, 1951, 127], 36671, 3) [branch1127] (by decide +kernel)

def branch1130 : Branch :=
  prove (31535275847108623214011892620009169485824, 29531279177780751833738954085061987038617, [18287, 16381, 12241, 1951, 191], 18287, 4) [branch1121] (by decide +kernel)

def branch1131 : Branch :=
  prove (1447535966303939082812293378083913728, 1355606573590451572408269262329802661, [13751, 12241, 8191, 1951, 127], 13751, 4) [] (by decide +kernel)

def branch1132 : Branch :=
  prove (1642898586538094910161014764771213312, 1538575506801409184101218702434821477, [15607, 12241, 8191, 191, 127], 15607, 2) [branch1117, branch1118, branch1119, branch1120] (by decide +kernel)

def branch1133 : Branch :=
  prove (105260032453747751804267988516864, 98582399359352161472494310401411, [12241, 8191, 1951, 191, 127], 12241, 2) [branch1128, branch1129, branch1130, branch1131, branch1132] (by decide +kernel)

def branch1134 : Branch :=
  prove (6448703180878190969874284544, 6039848922158894749963051283, [6143, 6121, 1951, 191, 127], 6143, 3) [branch1068, branch1069, branch1070, branch1071, branch1081, branch1082, branch1083] (by decide +kernel)

def branch1135 : Branch :=
  prove (1049593616679393061502976, 983208354575760174175981, [6121, 1951, 191, 127], 6121, 2) [branch1133, branch1134] (by decide +kernel)

def branch1136 : Branch :=
  prove (785909366033704311324672, 736161393403154530019363, [4583, 3061, 1951, 127], 4583, 3) [branch961, branch962] (by decide +kernel)

def branch1137 : Branch :=
  prove (17719287763526518312705283241125187944448, 16593723464055564143124534856526424627781, [24481, 8191, 4583, 2927, 127], 24481, 4) [] (by decide +kernel)

def branch1138 : Branch :=
  prove (184743160302310757030335667349817689170420400205723696174860309863695796171440128, 173001376402341662119787962680165623580929930997047706595671707606288680991858587, [33548287, 4194271, 1048573, 46831, 24481, 6143, 191, 127], 33548287, 4) [] (by decide +kernel)

def branch1139 : Branch :=
  prove (5506783544433348045370770256587092884454205240092242446912948579185197056, 5156787182676172471035196601250180779153639975628195460342631133633996901, [4194271, 1048573, 46831, 24481, 16381, 6143, 191, 127], 4194271, 4) [branch1138] (by decide +kernel)

def branch1140 : Branch :=
  prove (1252109555397141648052953119542170262964767217684425161572352, 1172530235061904293155542420709025978327767393134249125444247, [524287, 131071, 46831, 24481, 16381, 6143, 191, 127], 524287, 4) [branch1139] (by decide +kernel)

def branch1141 : Branch :=
  prove (1256712523291339129807906382378490633999275388977276981870592, 1176840831898453918840114081093152947734633904526025704068077, [524287, 131071, 46831, 24571, 16381, 12241, 191, 127], 524287, 4) [] (by decide +kernel)

def branch1142 : Branch :=
  prove (18287574105362569823161267884693961736037095964672, 17125451343848852735833413086117356615713626117101, [46831, 24571, 16381, 12241, 191, 127], 46831, 4) [branch1141] (by decide +kernel)

def branch1143 : Branch :=
  prove (15891792552873636895250087619532179898368, 14882838283618154630756961143876010732601, [16381, 12241, 6143, 2927, 191, 127], 16381, 4) [branch1140, branch1142] (by decide +kernel)

def branch1144 : Branch :=
  prove (1178864049050556466987008, 1104430752686331783376051, [4583, 3061, 2927, 127], 4583, 4) [branch1137] (by decide +kernel)

def branch1145 : Branch :=
  prove (28684207521792, 26896921887151, [1531, 191, 127, 61], 1531, 2) [branch1135, branch1136, branch1143, branch1144] (by decide +kernel)

def branch1146 : Branch :=
  prove (20558263615488, 19272320908037, [1097, 383, 191, 127], 1097, 4) [branch916, branch917] (by decide +kernel)

def branch1147 : Branch :=
  prove (14267210268672, 13369404020981, [761, 383, 191, 61], 761, 3) [branch908, branch913, branch914, branch915] (by decide +kernel)

def branch1148 : Branch :=
  prove (21569325760512, 20221003979171, [1151, 383, 191, 127, 61], 1151, 4) [branch933, branch934] (by decide +kernel)

def branch1149 : Branch :=
  prove (128330931200015204352, 120198230428605990637, [6143, 1151, 761, 487, 191], 6143, 5) [] (by decide +kernel)

def branch1150 : Branch :=
  prove (18723373056, 17568205021, [383, 191, 127, 61], 383, 2) [branch955, branch956, branch1145, branch1146, branch1147, branch1148] (by decide +kernel)

def branch1151 : Branch :=
  prove (21063794688, 19769964397, [431, 191, 127, 61], 431, 4) [] (by decide +kernel)

def branch1152 : Branch :=
  prove (48758784, 45869987, [191, 127, 61], 191, 1) [branch1149, branch1150, branch1151] (by decide +kernel)

def branch1153 : Branch :=
  prove (253952, 240157, [127, 61], 127, 0) [branch1152] (by decide +kernel)

def branch1154 : Branch :=
  prove (1109658902334836055540196866105802752, 1039138894458327069905802849597902701, [388111, 253951, 131071, 8191, 1697, 383], 388111, 5) [] (by decide +kernel)

def branch1155 : Branch :=
  prove (2859120311494713009492612612096, 2677427061995993594373266538691, [253951, 131071, 8191, 1697, 383, 191, 127], 253951, 5) [branch1154] (by decide +kernel)

def branch1156 : Branch :=
  prove (85895589988279517184, 80437971232909336771, [8191, 1697, 383, 191, 127, 31], 8191, 5) [branch1155] (by decide +kernel)

def branch1157 : Branch :=
  prove (501673884459062319190209736075225595904, 469790770432800939379099093705897862143, [524287, 131071, 8191, 7933, 4583, 383, 283, 127], 524287, 5) [] (by decide +kernel)

def branch1158 : Branch :=
  prove (1999982161225181060691184682288719671066624, 1872877960898962042767000625159452124677637, [131071, 63463, 24571, 8191, 383, 283, 191, 127], 131071, 5) [] (by decide +kernel)

def branch1159 : Branch :=
  prove (668062684121112794010898102923360406727993327616, 625606102408875750533018514457150594684568204983, [216211, 131071, 98047, 24571, 8191, 7933, 127], 216211, 5) [] (by decide +kernel)

def branch1160 : Branch :=
  prove (23573685959918108908345298777794412544, 22075806465816288503964008177583265843, [98047, 24571, 8191, 7933, 283, 191, 127], 98047, 5) [branch1159] (by decide +kernel)

def branch1161 : Branch :=
  prove (160293225983213514576680995258368, 150106620230730447095050043086459, [16381, 7933, 6143, 383, 283, 191, 127], 16381, 5) [] (by decide +kernel)

def branch1162 : Branch :=
  prove (112320624629108441088, 105209364656193428053, [4583, 3967, 383, 283, 127], 4583, 5) [branch1157] (by decide +kernel)

def branch1163 : Branch :=
  prove (24502754063941632, 22956440029717091, [3967, 383, 283, 191, 127], 3967, 4) [branch1158, branch1160, branch1161, branch1162] (by decide +kernel)

def branch1164 : Branch :=
  prove (6175089229824, 5786851532573, [383, 283, 191, 127, 31], 383, 4) [branch1156, branch1163] (by decide +kernel)

def branch1165 : Branch :=
  prove (1984, 1891, [61], 61, 0) [branch905, branch906, branch1153] (by decide +kernel)

def branch1166 : Branch :=
  prove (32, 31, [31], 31, 0) [branch892, branch893, branch899, branch1164, branch1165] (by decide +kernel)

def branch1167 : Branch :=
  prove (1, 1, [], 3, 0) [branch0, branch1, branch2, branch3, branch1166] (by decide +kernel)

theorem root_refuted : Refuted (BalanceProfile.sharpCfg 11 7 66) (1, 1, [], 3, 0) := by
  have h : Refuted config (1, 1, [], 3, 0) := branch1167.property
  unfold BalanceProfile.sharpCfg
  rw [tab_11_7_66_ok]
  exact h

end SharpCheck.SevenCertificate

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1.H2 :=
  BalanceProfile.H2_of_finite (BalanceProfile.finite_of_sharp_frontier (by decide)
    SharpCheck.SevenCertificate.root_refuted)
