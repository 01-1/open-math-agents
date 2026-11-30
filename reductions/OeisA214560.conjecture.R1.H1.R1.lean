import OMAReductions.R_OeisA214560_conjecture_R1
import Mathlib

/-!
# Binary zeros in squares of numbers congruent to one modulo four

Split each dyadic interval at its midpoint. In each half the square has
the same low block as the square of its distance to the nearer endpoint.
After accounting for its leading padding, the low block determines exactly
how many more zeros the high block needs. The two assertions below together
are equivalent to the parent step.

An exceptional root also stays away from multiples of every admissible
power of two. A weighted count of binary words shows that the roots whose
squares have at most floor(11 * floor(log base 2 of n) / 50) zeros have
natural density zero.

The parent reduction is due to @BetAdmin237. @SantaDemolisher observed in
desk note #487623 that fixed offsets from a power of two force zeros in the
low block. The congruence estimate here also applies to growing offsets.
-/

-- Credit: @csjune
-- uses note #487623

namespace OMA.R_OeisA214560_conjecture_R1_H1_R1

theorem digits_with_low_block {b h : ℕ} (hb : 1 < b) (hh : 0 < h) (L : List ℕ)
    (hL : ∀ d ∈ L, d < b) :
    Nat.digits b (Nat.ofDigits b L + b ^ L.length * h) = L ++ Nat.digits b h := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have htail : 0 < Nat.ofDigits b L + b ^ L.length * h := by positivity
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ',
      show d + b * Nat.ofDigits b L + b * b ^ L.length * h =
        d + b * (Nat.ofDigits b L + b ^ L.length * h) by ring,
      Nat.digits_add b hb _ _ (hL d (by simp)) (Or.inr htail.ne'),
      ih (fun e he => hL e (List.mem_cons_of_mem _ he))]
    rfl

theorem binary_count_split {N k : ℕ} (hN : 2 ^ k ≤ N) :
    (Nat.digits 2 N).count 0 =
      (Nat.digits 2 (N % 2 ^ k)).count 0 + (k - (Nat.digits 2 (N % 2 ^ k)).length) +
        (Nat.digits 2 (N / 2 ^ k)).count 0 := by
  let v := N % 2 ^ k
  let h := N / 2 ^ k
  have hv : v < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hh : 0 < h := (Nat.div_pos hN (by positivity))
  have hr := digits_with_low_block (b := 2) (by decide) hh (Nat.digitsAppend 2 k v)
    (fun d hd => Nat.lt_of_mem_digitsAppend (by decide) _ _ hd)
  rw [Nat.length_digitsAppend (by decide) k hv, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero,
    Nat.ofDigits_digits] at hr
  have hvh : v + 2 ^ k * h = N := Nat.mod_add_div _ _
  rw [hvh] at hr
  rw [hr]
  simp only [List.count_append, List.count_replicate_self]
  rfl

theorem binary_zero_block {N k l : ℕ} (hN : 2 ^ k ≤ N) (hl : N % 2 ^ k < 2 ^ l) :
    k - l ≤ (Nat.digits 2 N).count 0 := by
  rw [binary_count_split hN]
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 2) (N % 2 ^ k)).2 hl
  omega

theorem square_zero_block {n d k l : ℕ} (hn : 2 ^ k ≤ n ^ 2)
    (hc : n ^ 2 ≡ d ^ 2 [MOD 2 ^ k]) (hd : d ^ 2 < 2 ^ l) :
    k - l ≤ OeisA214560.a n := by
  have hpos : n ≠ 0 := by
    rintro rfl
    have : 0 < (2 : ℕ) ^ k := by positivity
    simp at hn
  rw [OeisA214560.a, if_neg hpos]
  apply binary_zero_block hn
  exact hc.trans_lt ((Nat.mod_le _ _).trans_lt hd)

theorem square_modEq_of_near {n d M : ℕ} (hc : n ≡ d [MOD M] ∨ M ∣ n + d) :
    n ^ 2 ≡ d ^ 2 [MOD M] := by
  rcases hc with hc | ⟨t, ht⟩
  · exact hc.pow 2
  · apply Nat.modEq_iff_dvd.mpr
    refine ⟨(t : ℤ) * (d - n), ?_⟩
    have he : (n : ℤ) + d = (M : ℤ) * t := by exact_mod_cast ht
    push_cast
    linear_combination ((d : ℤ) - n) * he

theorem count_square_from_expansion {n d k c : ℕ} (hn : 2 ^ k ≤ n ^ 2)
    (he : n ^ 2 = d ^ 2 + 2 ^ k * c) :
    OeisA214560.a n = (Nat.digits 2 (d ^ 2 % 2 ^ k)).count 0 +
      (k - (Nat.digits 2 (d ^ 2 % 2 ^ k)).length) +
      (Nat.digits 2 (c + d ^ 2 / 2 ^ k)).count 0 := by
  have hp : 0 < (2 : ℕ) ^ k := by positivity
  have hpos : n ≠ 0 := by rintro rfl; simp at hn
  have hm : n ^ 2 % 2 ^ k = d ^ 2 % 2 ^ k := by rw [he, Nat.add_mul_mod_self_left]
  have hq : n ^ 2 / 2 ^ k = c + d ^ 2 / 2 ^ k := by
    rw [he, Nat.add_mul_div_left _ _ hp, Nat.add_comm]
  rw [OeisA214560.a, if_neg hpos, binary_count_split hn, hm, hq]

theorem count_square_above (k d : ℕ) :
    OeisA214560.a (2 ^ k + d) = (Nat.digits 2 (d ^ 2 % 2 ^ k)).count 0 +
      (k - (Nat.digits 2 (d ^ 2 % 2 ^ k)).length) +
      (Nat.digits 2 (2 ^ k + 2 * d + d ^ 2 / 2 ^ k)).count 0 := by
  apply count_square_from_expansion
  · have hp : 0 < (2 : ℕ) ^ k := by positivity
    nlinarith [Nat.le_self_pow (n := 2) (by decide : 2 ≠ 0) (2 ^ k + d)]
  · ring

theorem count_square_below {k d : ℕ} (hd : d ≤ 2 ^ k) :
    OeisA214560.a (2 * 2 ^ k - d) = (Nat.digits 2 (d ^ 2 % 2 ^ k)).count 0 +
      (k - (Nat.digits 2 (d ^ 2 % 2 ^ k)).length) +
      (Nat.digits 2 (4 * (2 ^ k - d) + d ^ 2 / 2 ^ k)).count 0 := by
  apply count_square_from_expansion
  · have hl : 2 ^ k ≤ 2 * 2 ^ k - d := by omega
    exact hl.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  · generalize 2 ^ k = b at *
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [show 2 * (d + u) - d = d + 2 * u by omega, Nat.add_sub_cancel_left]
    ring

theorem exceptional_roots_avoid_dyadic_multiples {x n d k : ℕ}
    (hx : OeisA214560.a n ≤ x) (hk : x < k) (hn : 2 ^ k ≤ n ^ 2)
    (hc : n ≡ d [MOD 2 ^ k] ∨ 2 ^ k ∣ n + d) :
    2 ^ (k - (x + 1)) ≤ d ^ 2 := by
  by_contra! hs
  have hb := square_zero_block hn (square_modEq_of_near hc) hs
  omega

theorem fixed_offsets {x d k : ℕ} (hk : x + 1 + (Nat.digits 2 (d ^ 2)).length ≤ k) :
    x < OeisA214560.a (2 ^ k + d) ∧ x < OeisA214560.a (2 * 2 ^ k - d) := by
  have hlt := Nat.lt_base_pow_length_digits (b := 2) (m := d ^ 2) (by decide)
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (Nat.digits 2 (d ^ 2)).length ≤ k by omega)
  have hd : d ^ 2 < 2 ^ k := hlt.trans_le hpow
  have hdb : d ≤ 2 ^ k := (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans hd.le
  rw [count_square_above, count_square_below hdb, Nat.mod_eq_of_lt hd]
  omega

open Finset

theorem binary_counts (L : List ℕ) (hL : ∀ d ∈ L, d < 2) :
    L.count 0 + L.count 1 = L.length := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have h := ih (fun e he => hL e (List.mem_cons_of_mem _ he))
    have hd := hL d (by simp)
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;>
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] <;>
      simp_all <;> omega

theorem fixed_binary_weight (t l : ℕ) :
    ∑ L ∈ List.fixedLengthDigits (by decide : 1 < 2) l, t ^ L.count 1 = (1 + t) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.fixedLengthDigits_succ_eq_disjiUnion, Finset.sum_disjiUnion]
    simp only [List.consFixedLengthDigits, List.cons.injEq, true_and, implies_true,
      Set.injOn_of_eq_iff_eq, Finset.sum_image]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [zero_add, List.count_cons]
    simp [pow_succ, ← Finset.sum_mul, ih, Nat.mul_add]

theorem few_zero_words (l x t : ℕ) (ht : 0 < t) :
    ((List.fixedLengthDigits (by decide : 1 < 2) l).filter
      (fun L => L.count 0 ≤ x)).card * t ^ (l - x) ≤ (1 + t) ^ l := by
  classical
  let W := List.fixedLengthDigits (by decide : 1 < 2) l
  let S := W.filter (fun L => L.count 0 ≤ x)
  change S.card * t ^ (l - x) ≤ _
  calc
    S.card * t ^ (l - x) = ∑ _L ∈ S, t ^ (l - x) := by simp
    _ ≤ ∑ L ∈ S, t ^ L.count 1 := by
      apply Finset.sum_le_sum
      intro L hL
      obtain ⟨hw, hx⟩ := Finset.mem_filter.mp hL
      obtain ⟨hlen, hd⟩ := (List.mem_fixedLengthDigits_iff (by decide : 1 < 2)).mp hw
      have hc := binary_counts L hd
      apply Nat.pow_le_pow_right ht
      omega
    _ ≤ ∑ L ∈ W, t ^ L.count 1 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      exact fun _ _ _ => Nat.zero_le _
    _ = (1 + t) ^ l := fixed_binary_weight t l

theorem strip_pad (k : ℕ) (L : List ℕ) :
    (List.replicate k 1 ++ 0 :: L).dropWhile (fun d => d == 1) = 0 :: L := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

theorem square_word_card (m x : ℕ) :
    ((Finset.range (2 ^ m)).filter (fun n => OeisA214560.a n ≤ x)).card ≤
      ((List.fixedLengthDigits (by decide : 1 < 2) (2 * m + 1)).filter
        (fun L => L.count 0 ≤ x + 1)).card := by
  classical
  let F (n : ℕ) := List.replicate (2 * m - (Nat.digits 2 (n ^ 2)).length) 1 ++
    0 :: Nat.digits 2 (n ^ 2)
  apply Finset.card_le_card_of_injOn F
  · intro n hn
    obtain ⟨hr, hx⟩ := Finset.mem_filter.mp hn
    have hpow : n ^ 2 < 2 ^ (2 * m) := by
      calc
        n ^ 2 < (2 ^ m) ^ 2 := Nat.pow_lt_pow_left (Finset.mem_range.mp hr) (by decide)
        _ = _ := by rw [← pow_mul, Nat.mul_comm m 2]
    have hlen := (Nat.digits_length_le_iff (by decide : 1 < 2) (n ^ 2)).2 hpow
    apply Finset.mem_filter.mpr
    constructor
    · apply (List.mem_fixedLengthDigits_iff (by decide : 1 < 2)).2
      constructor
      · simp only [F, List.length_append, List.length_replicate, List.length_cons]
        omega
      · intro d hd
        rcases List.mem_append.mp hd with h | h
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
          decide
        · rcases List.mem_cons.mp h with rfl | h
          · decide
          · exact Nat.digits_lt_base (by decide) h
    · have hz : (Nat.digits 2 (n ^ 2)).count 0 ≤ x := by
        by_cases hn0 : n = 0
        · simp [hn0]
        · simpa [OeisA214560.a, hn0] using hx
      simpa [F, List.count_replicate] using hz
  · intro n _ n' _ he
    have h := congrArg (fun L : List ℕ => L.dropWhile (fun d => d == 1)) he
    simp only [F, strip_pad, List.cons.injEq, true_and] at h
    have e := congrArg (Nat.ofDigits 2) h
    simp only [Nat.ofDigits_digits] at e
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) e

theorem root_weight_bound (m x t : ℕ) (ht : 0 < t) :
    ((Finset.range (2 ^ m)).filter (fun n => OeisA214560.a n ≤ x)).card *
      t ^ (2 * m - x) ≤ (1 + t) ^ (2 * m + 1) := by
  have h := Nat.mul_le_mul_right (t ^ ((2 * m + 1) - (x + 1))) (square_word_card m x)
  simpa using h.trans (few_zero_words (2 * m + 1) (x + 1) t ht)

theorem weighted_block_bound {a b t c : ℕ} (ht : 0 < t)
    (hbase : (1 + t) ^ (2*b) ≤ c * t ^ (2*b-a)) (r : ℕ) :
    ((Finset.range ((2^b)^r)).filter (fun n => OeisA214560.a n ≤ a*r)).card ≤ (1+t)*c^r := by
  have h := root_weight_bound (b*r) (a*r) t ht
  rw [show 2*(b*r)-a*r = (2*b-a)*r by rw [Nat.sub_mul, Nat.mul_assoc],
    show 2*(b*r)+1 = (2*b)*r+1 by ring, pow_mul 2 b r] at h
  refine Nat.le_of_mul_le_mul_right (c := t ^ ((2*b-a)*r)) ?_ (pow_pos ht _)
  calc
    _ ≤ (1+t)^((2*b)*r+1) := h
    _ = (1+t) * ((1+t)^(2*b))^r := by rw [pow_succ, pow_mul, Nat.mul_comm]
    _ ≤ (1+t) * (c * t^(2*b-a))^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ = (1+t)*c^r * t^((2*b-a)*r) := by rw [mul_pow, pow_mul]; ring

theorem weighted_proportion {a b t c N : ℕ} (hb : 0 < b) (ht : 0 < t)
    (hbase : (1+t)^(2*b) ≤ c * t^(2*b-a)) (hN : 0 < N) :
    (((Finset.range N).filter (fun n => OeisA214560.a n ≤ a * Nat.log 2 n / b)).card : ℝ) / N ≤
      ((1+(t:ℝ))*c) * ((c:ℝ) / 2^b) ^ Nat.log (2^b) N := by
  let k := Nat.log (2^b) N
  have hb' : 1 < (2:ℕ)^b := Nat.one_lt_two_pow hb.ne'
  have hlo : (2^b)^k ≤ N := Nat.pow_log_le_self _ hN.ne'
  have hhi : N < (2^b)^(k+1) := Nat.lt_pow_succ_log_self hb' N
  have hsub : (Finset.range N).filter (fun n => OeisA214560.a n ≤ a * Nat.log 2 n / b) ⊆
      (Finset.range ((2^b)^(k+1))).filter (fun n => OeisA214560.a n ≤ a*(k+1)) := by
    intro n hn
    obtain ⟨hr, hx⟩ := Finset.mem_filter.mp hn
    have hn := (Finset.mem_range.mp hr).trans hhi
    have hlog := Nat.log_mono_right (b := 2) hn.le
    rw [← pow_mul, Nat.log_pow (by decide)] at hlog
    have hp : a * Nat.log 2 n ≤ a*(k+1)*b := by
      calc
        _ ≤ a*(b*(k+1)) := Nat.mul_le_mul_left _ hlog
        _ = _ := by ring
    have hdiv : a * Nat.log 2 n / b ≤ a*(k+1)*b / b := Nat.div_le_div_right hp
    rw [Nat.mul_div_cancel _ hb] at hdiv
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hx.trans hdiv⟩
  have hcard := (Finset.card_le_card hsub).trans (weighted_block_bound ht hbase (k+1))
  have hcast : (((Finset.range N).filter (fun n => OeisA214560.a n ≤ a * Nat.log 2 n / b)).card : ℝ)
      ≤ (1+(t:ℝ)) * (c:ℝ) ^ (k+1) := by exact_mod_cast hcard
  have hden : ((2:ℝ)^b)^k ≤ (N:ℝ) := by exact_mod_cast hlo
  calc
    _ ≤ ((1+(t:ℝ)) * (c:ℝ)^(k+1)) / ((2:ℝ)^b)^k :=
      div_le_div₀ (by positivity) hcast (by positivity) hden
    _ = _ := by change _ = ((1+(t:ℝ))*c)*((c:ℝ)/2^b)^k; rw [pow_succ, div_pow]; ring

open Filter Topology in
theorem weighted_density_zero {a b t c : ℕ} (hb : 0 < b) (ht : 0 < t)
    (hc : c < 2^b) (hbase : (1+t)^(2*b) ≤ c*t^(2*b-a)) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun n => OeisA214560.a n ≤ a * Nat.log 2 n / b)).card : ℝ) / N)
      atTop (𝓝 0) := by
  have hl : Tendsto (Nat.log (2^b)) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop ((2^b)^k)] with n hn
    exact Nat.le_log_of_pow_le (Nat.one_lt_two_pow hb.ne') hn
  have hr : (c:ℝ) / 2^b < 1 := by
    apply (div_lt_one (by positivity)).2
    exact_mod_cast hc
  have hT := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (c:ℝ)/2^b) hr).comp hl
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_
    (by simpa using hT.const_mul ((1+(t:ℝ))*c))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simpa only [Nat.log_pow_left] using weighted_proportion hb ht hbase hn

theorem block_exception_bound (r : ℕ) :
    ((Finset.range (256 ^ r)).filter (fun n => OeisA214560.a n ≤ r)).card ≤ 5 * 144 ^ r := by
  simpa only [one_mul, show (2:ℕ)^8 = 256 by decide, show (1:ℕ)+4 = 5 by decide] using
    weighted_block_bound (a := 1) (b := 8) (t := 4) (c := 144)
    (by decide) (by decide) r

open Filter Topology in
theorem natural_density_zero :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun n => OeisA214560.a n ≤ Nat.log 256 n)).card : ℝ) / N)
      atTop (𝓝 0) := by
  have h := weighted_density_zero (a := 1) (b := 8) (t := 4) (c := 144)
    (by decide) (by decide) (by decide) (by decide)
  simpa only [one_mul, ← Nat.log_pow_left] using h

open Filter Topology in
theorem density_zero_eleven_fiftieths :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun n => OeisA214560.a n ≤ 11 * Nat.log 2 n / 50)).card : ℝ) / N)
      atTop (𝓝 0) := by
  exact weighted_density_zero (t := 8) (c := 255 * 2^42) (by decide) (by decide)
    (by decide) (by decide)

/-- Lower half of each dyadic interval. An offset with an inexpensive low block
must have more than the remaining zero budget in the explicit high block. -/
def H1 : Prop :=
  ∀ x : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ d ≤ 2 ^ k / 2, d % 4 = 1 →
    let v := d ^ 2 % 2 ^ k
    let w := (Nat.digits 2 v).count 0 + (k - (Nat.digits 2 v).length)
    w ≤ x → x - w < (Nat.digits 2 (2 ^ k + 2 * d + d ^ 2 / 2 ^ k)).count 0

/-- Upper half, with the offset measured downward from the next power of two. -/
def H2 : Prop :=
  ∀ x : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ d ≤ 2 ^ k / 2, d % 4 = 3 →
    let v := d ^ 2 % 2 ^ k
    let w := (Nat.digits 2 v).count 0 + (k - (Nat.digits 2 v).length)
    w ≤ x → x - w < (Nat.digits 2 (4 * (2 ^ k - d) + d ^ 2 / 2 ^ k)).count 0

theorem four_dvd_base {k : ℕ} (hk : 2 ≤ k) : 4 ∣ 2 ^ k :=
  pow_dvd_pow 2 hk

theorem above_of_target (h : OMA.R_OeisA214560_conjecture_R1.H1) : H1 := by
  intro x
  obtain ⟨i, hi⟩ := h x
  refine ⟨max 2 i, ?_⟩
  intro k hk d _ hr
  have h4 := four_dvd_base ((le_max_left 2 i).trans hk)
  have hk' := (le_max_right 2 i).trans hk
  have hpow : k < 2 ^ k := Nat.lt_two_pow_self
  have hv := hi (2^k+d) (by omega) (by omega)
  rw [count_square_above] at hv
  dsimp only
  omega

theorem below_of_target (h : OMA.R_OeisA214560_conjecture_R1.H1) : H2 := by
  intro x
  obtain ⟨i, hi⟩ := h x
  refine ⟨max 2 i, ?_⟩
  intro k hk d hd hr
  have h4 := four_dvd_base ((le_max_left 2 i).trans hk)
  have hk' := (le_max_right 2 i).trans hk
  have hpow : k < 2 ^ k := Nat.lt_two_pow_self
  have hb : d ≤ 2 ^ k := hd.trans (Nat.div_le_self _ _)
  have hv := hi (2 * 2^k-d) (by omega) (by omega)
  rw [count_square_below hb] at hv
  dsimp only
  omega

theorem main : H1 → H2 → OMA.R_OeisA214560_conjecture_R1.H1 := by
  intro h1 h2 x
  obtain ⟨K1, h1⟩ := h1 x
  obtain ⟨K2, h2⟩ := h2 x
  let K := max 2 (max K1 K2)
  refine ⟨2 ^ K, ?_⟩
  intro n hn hr
  let k := Nat.log 2 n
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) hn.le
  have h4 := four_dvd_base ((le_max_left 2 (max K1 K2)).trans hk)
  have h1k := ((le_max_left K1 K2).trans (le_max_right 2 (max K1 K2))).trans hk
  have h2k := ((le_max_right K1 K2).trans (le_max_right 2 (max K1 K2))).trans hk
  have hlow : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hhigh : n < 2 * 2 ^ k := by
    simpa only [k, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  by_cases half : n - 2 ^ k ≤ 2 ^ k / 2
  · let d := n - 2^k
    have e : n = 2^k+d := by dsimp [d]; omega
    have h := h1 k h1k d half (by omega)
    dsimp only at h
    rw [e, count_square_above]
    omega
  · let d := 2*2^k-n
    have hd : d ≤ 2^k/2 := by dsimp [d]; omega
    have hb := hd.trans (Nat.div_le_self _ _)
    have e : n = 2*2^k-d := by dsimp [d]; omega
    have h := h2 k h2k d hd (by omega)
    dsimp only at h
    rw [e, count_square_below hb]
    omega

end OMA.R_OeisA214560_conjecture_R1_H1_R1
