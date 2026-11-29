import OMAReductions.R_oeis_a245615_R1

-- Step oeis-a245615.R1.H1: hypothesis H1 of reduction oeis-a245615.R1
-- Credit: @Williamnowak

/-!
The rarefied sum `a n` is nonnegative for `5 ≤ n ≤ 2000`.

The terms of `rareSum (11 * M)` are the `j = 11 * m` with `1 < m ≤ M` and `m` prime to `210`, so
the sum is a walk over `m` with steps `±1`. `blocks` follows it in blocks of 128 steps up to `M = 17408` and
fails if the running value would drop below zero; the kernel evaluates it. So `rareSum (11 * M) ≥ 0` for
every `M ≤ 17389`, prime or not.

It remains to see that the 2000-th prime is below `17390`. A sieve stored in the binary digits of
one natural number marks every composite below `17390`, and counting the zero digits shows there
are at least `2000` primes below `17390`.
-/

namespace OMA.A245615

open OMA.S_oeis_a245615

/-- OR of `g i`, `i < k`. -/
def orAll (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => orAll g k ||| g k

lemma testBit_orAll (g : ℕ → ℕ) (k m : ℕ) :
    (orAll g k).testBit m = true ↔ ∃ i < k, (g i).testBit m = true := by
  induction k with
  | zero => simp [orAll]
  | succ k ih =>
    rw [orAll, Nat.testBit_lor, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, e⟩ | e)
      · exact ⟨i, by omega, e⟩
      · exact ⟨k, by omega, e⟩
    · rintro ⟨i, hi, e⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact Or.inl ⟨i, h, e⟩
      · exact Or.inr e


/-- The multiples `d * j` with `j < 2 ^ t`, by repeated doubling. -/
def dbl (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl d t ||| (dbl d t <<< (d * 2 ^ t))

lemma dbl_testBit (d t j : ℕ) (hj : j < 2 ^ t) : (dbl d t).testBit (d * j) = true := by
  induction t generalizing j with
  | zero =>
    have h0 : j = 0 := by simpa using hj
    subst h0
    simp [dbl]
  | succ t ih =>
    rw [dbl, Nat.testBit_lor, Bool.or_eq_true]
    by_cases h : j < 2 ^ t
    · exact Or.inl (ih j h)
    · right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      have hj' : j - 2 ^ t < 2 ^ t := by
        rw [pow_succ] at hj
        omega
      refine ⟨Nat.mul_le_mul_left d (by omega), ?_⟩
      rw [← mul_tsub]
      exact ih _ hj'

/-- Every composite below `17390`. -/
def comp : ℕ :=
  orAll (fun d => if 2 ≤ d then dbl d ((17390 / d).log2 + 1) <<< (2 * d) else 0) 132

lemma comp_spec {m : ℕ} (h2 : 2 ≤ m) (hm : m < 17390) (hp : ¬ m.Prime) :
    comp.testBit m = true := by
  obtain ⟨d, hd, hsq, j, hj⟩ : ∃ d, d.Prime ∧ d ^ 2 ≤ m ∧ ∃ j, m = d * j :=
    ⟨m.minFac, Nat.minFac_prime (by omega), Nat.minFac_sq_le_self (by omega) hp,
      Nat.minFac_dvd m⟩
  subst hj
  have hd2 : 2 ≤ d := hd.two_le
  have hd132 : d < 132 := by
    by_contra hc
    have h : 132 * 132 ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
    rw [sq] at hsq
    omega
  have hjd : d ≤ j := by
    rw [sq] at hsq
    exact Nat.le_of_mul_le_mul_left hsq (by omega)
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
  refine (testBit_orAll _ _ _).2 ⟨d, hd132, ?_⟩
  have h2d : 2 * d ≤ d * (2 + j') := by
    rw [Nat.mul_add, Nat.mul_comm d 2]
    omega
  have e : d * (2 + j') - 2 * d = d * j' := by
    rw [Nat.mul_add, Nat.mul_comm d 2, Nat.add_sub_cancel_left]
  rw [if_pos hd2, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, e]
  refine ⟨h2d, dbl_testBit d _ j' ?_⟩
  have h3 : j' ≤ 17390 / d := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h4 : j' * d ≤ d * (2 + j') := by
      rw [Nat.mul_add, Nat.mul_comm d j']
      omega
    omega
  exact lt_of_le_of_lt h3 Nat.lt_log2_self

/-- Everything below `2 ^ 15` that is not a prime below `17390`. -/
def W : ℕ := comp ||| 3 ||| ((2 ^ 15378 - 1) <<< 17390)

lemma W_spec {m : ℕ} (hm : m < 32768) (h : W.testBit m = false) :
    m.Prime ∧ m < 17390 := by
  unfold W at h
  rw [Nat.testBit_lor, Nat.testBit_lor, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h
  obtain ⟨⟨hc, h3⟩, hhi⟩ := h
  have hlt : m < 17390 := by
    by_contra hge
    generalize hK : (15378 : ℕ) = K at hhi
    rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, decide_eq_false_iff_not] at hhi
    omega
  have h2 : 2 ≤ m := by
    by_contra hlt2
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl <;> exact absurd h3 (by decide)
  refine ⟨?_, hlt⟩
  by_contra hp
  rw [comp_spec h2 hlt hp] at hc
  exact absurd hc (by decide)

/-- The number of ones among the lowest `2 ^ L` binary digits. -/
def pop : ℕ → ℕ → ℕ
  | 0, x => x % 2
  | L + 1, x => pop L (x % 2 ^ 2 ^ L) + pop L (x >>> 2 ^ L)

lemma pop_eq (L x : ℕ) :
    pop L x = ∑ i ∈ Finset.range (2 ^ L), if x.testBit i = true then 1 else 0 := by
  induction L generalizing x with
  | zero =>
    simp only [pop, pow_zero, Finset.sum_range_one, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  | succ L ih =>
    rw [pop, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.1 hi), Bool.true_and]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_shiftRight]

lemma pop_mod (x : ℕ) : pop 3 (x % 256) = pop 3 x := by
  rw [pop_eq, pop_eq]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < 8 := by simpa using hi
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow, decide_eq_true hi',
    Bool.true_and]

/-- The number of ones of `v < 256` is the `v`-th hexadecimal digit. -/
def tbl : ℕ := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

lemma tbl_spec : ∀ v < 256, (tbl >>> (4 * v)) % 16 = pop 3 v := by
  decide +kernel

/-- `pop`, reading eight binary digits at a time from the table. -/
def popT : ℕ → ℕ → ℕ
  | 0, x => (tbl >>> (4 * (x % 256))) % 16
  | L + 1, x => popT L (x % 2 ^ 2 ^ (L + 3)) + popT L (x >>> 2 ^ (L + 3))

lemma popT_eq (L x : ℕ) : popT L x = pop (L + 3) x := by
  induction L generalizing x with
  | zero => rw [popT, tbl_spec _ (Nat.mod_lt x (by norm_num)), pop_mod]
  | succ L ih =>
    rw [popT, ih, ih]
    rfl

lemma hpop : popT 12 W ≤ 30768 := by
  decide +kernel

lemma count_ge : 1999 < Nat.count Nat.Prime 17390 := by
  rw [Nat.count_eq_card_filter_range]
  have h3 : ((Finset.range 32768).filter (fun m => W.testBit m = true)).card = popT 12 W := by
    rw [popT_eq, show (32768 : ℕ) = 2 ^ 15 by norm_num, pop_eq, Finset.card_filter]
  have h4 := Finset.card_filter_add_card_filter_not (s := Finset.range 32768)
    (fun m => W.testBit m = true)
  simp only [Bool.not_eq_true, Finset.card_range] at h4
  have h5 := hpop
  refine lt_of_lt_of_le (b := ((Finset.range 32768).filter (fun m => W.testBit m = false)).card)
    (by omega) (Finset.card_le_card ?_)
  intro m hm
  obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
  obtain ⟨hp, hlt⟩ := W_spec (Finset.mem_range.1 hm1) hm2
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hp⟩

/-- Binary digit sum of a number below `2 ^ f`. -/
def s2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => n % 2 + s2 f (n / 2)

lemma s2_zero (f : ℕ) : s2 f 0 = 0 := by
  induction f with
  | zero => rfl
  | succ f ih => simp [s2, ih]

lemma s2_eq (f n : ℕ) (h : n < 2 ^ f) : (Nat.digits 2 n).sum = s2 f n := by
  induction f generalizing n with
  | zero =>
    have h0 : n = 0 := by simpa using h
    subst h0
    simp [s2]
  | succ f ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [s2_zero]
      simp
    · rw [Nat.digits_def' (by norm_num) hn, List.sum_cons, s2,
        ih (n / 2) (by rw [pow_succ] at h; omega)]

lemma minFac_iff (m : ℕ) :
    (11 * m).minFac = 11 ↔ (m % 2 ≠ 0 ∧ m % 3 ≠ 0 ∧ m % 5 ≠ 0 ∧ m % 7 ≠ 0) := by
  constructor
  · intro h
    have key : ∀ q, 2 ≤ q → q < 11 → ¬ q ∣ m := by
      intro q hq hq11 hdvd
      have h1 := Nat.minFac_le_of_dvd hq (Dvd.dvd.mul_left hdvd 11)
      omega
    exact ⟨fun h2 => key 2 (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero h2),
      fun h3 => key 3 (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero h3),
      fun h5 => key 5 (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero h5),
      fun h7 => key 7 (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero h7)⟩
  · rintro ⟨h2, h3, h5, h7⟩
    have hp : (11 * m).minFac.Prime := Nat.minFac_prime (by omega)
    have hle : (11 * m).minFac ≤ 11 := Nat.minFac_le_of_dvd (by norm_num) (Dvd.intro m rfl)
    have hdvd : (11 * m).minFac ∣ 11 * m := Nat.minFac_dvd _
    generalize (11 * m).minFac = p at hp hle hdvd ⊢
    have h2p := hp.two_le
    interval_cases p <;> first | rfl | omega

/-- One term of the sum. -/
def g (j : ℕ) : ℤ := if j.minFac = 11 then (-1 : ℤ) ^ ((Nat.digits 2 j).sum + 1) else 0

lemma rareSum_eq (N : ℕ) : rareSum N = ∑ j ∈ Finset.Ioc 11 N, g j := by
  unfold rareSum g
  rw [Finset.sum_filter]

lemma rareSum_step (M : ℕ) (hM : 11 * (M + 1) < 262144) :
    rareSum (11 * (M + 1)) = rareSum (11 * M) +
      (if 1 ≤ M ∧ (M + 1) % 2 ≠ 0 ∧ (M + 1) % 3 ≠ 0 ∧ (M + 1) % 5 ≠ 0 ∧ (M + 1) % 7 ≠ 0 then
        (if s2 18 (11 * (M + 1)) % 2 = 1 then (1 : ℤ) else -1) else 0) := by
  rcases Nat.eq_zero_or_pos M with rfl | hpos
  · have h1 : Finset.Ioc 11 (11 * (0 + 1)) = (∅ : Finset ℕ) := Finset.Ioc_eq_empty (by norm_num)
    have h2 : Finset.Ioc 11 (11 * 0) = (∅ : Finset ℕ) := Finset.Ioc_eq_empty (by norm_num)
    rw [rareSum_eq, rareSum_eq, h1, h2]
    simp
  · rw [rareSum_eq, rareSum_eq, ← Finset.sum_Ioc_consecutive g (show 11 ≤ 11 * M by omega)
      (show 11 * M ≤ 11 * (M + 1) by omega)]
    congr 1
    rw [Finset.sum_eq_single (11 * (M + 1))]
    · unfold g
      by_cases hc : (M + 1) % 2 ≠ 0 ∧ (M + 1) % 3 ≠ 0 ∧ (M + 1) % 5 ≠ 0 ∧ (M + 1) % 7 ≠ 0
      · rw [if_pos ((minFac_iff (M + 1)).2 hc), if_pos ⟨hpos, hc⟩,
          s2_eq 18 _ (by norm_num; omega)]
        by_cases hs : s2 18 (11 * (M + 1)) % 2 = 1
        · rw [if_pos hs]
          exact Even.neg_one_pow (by rw [Nat.even_add_one, Nat.not_even_iff]; exact hs)
        · rw [if_neg hs]
          exact Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)
      · rw [if_neg (fun h => hc ((minFac_iff (M + 1)).1 h)), if_neg (fun h => hc h.2)]
    · intro j hj hne
      unfold g
      rw [if_neg]
      intro h
      have hd : 11 ∣ j := h ▸ Nat.minFac_dvd j
      rw [Finset.mem_Ioc] at hj
      omega
    · intro h
      exact absurd (Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩) h

/-- One step of the walk: from the value at `11 * M` to the value at `11 * (M + 1)`, or `none`
if that would be negative. -/
def step (M b : ℕ) : Option ℕ :=
  if 1 ≤ M ∧ (M + 1) % 2 ≠ 0 ∧ (M + 1) % 3 ≠ 0 ∧ (M + 1) % 5 ≠ 0 ∧ (M + 1) % 7 ≠ 0 then
    if s2 18 (11 * (M + 1)) % 2 = 1 then some (b + 1)
    else if b = 0 then none else some (b - 1)
  else some b

lemma step_spec (M b c : ℕ) (hM : 11 * (M + 1) < 262144) (hb : rareSum (11 * M) = (b : ℤ))
    (h : step M b = some c) : rareSum (11 * (M + 1)) = (c : ℤ) := by
  rw [rareSum_step M hM, hb]
  unfold step at h
  by_cases h1 : 1 ≤ M ∧ (M + 1) % 2 ≠ 0 ∧ (M + 1) % 3 ≠ 0 ∧ (M + 1) % 5 ≠ 0 ∧ (M + 1) % 7 ≠ 0
  · rw [if_pos h1] at h ⊢
    by_cases h2 : s2 18 (11 * (M + 1)) % 2 = 1
    · rw [if_pos h2] at h ⊢
      have hc := Option.some.inj h
      subst hc
      push_cast
      ring
    · rw [if_neg h2] at h ⊢
      by_cases h3 : b = 0
      · rw [if_pos h3] at h
        exact absurd h (by simp)
      · rw [if_neg h3] at h
        have hc := Option.some.inj h
        subst hc
        have hb1 : 1 ≤ b := by omega
        push_cast [Nat.cast_sub hb1]
        ring
  · rw [if_neg h1] at h ⊢
    have hc := Option.some.inj h
    subst hc
    simp

/-- `f` steps of the walk starting from the value `b` at `11 * M`. -/
def run : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, b => some b
  | f + 1, M, b =>
    match step M b with
    | none => none
    | some c => run f (M + 1) c

lemma run_spec (f : ℕ) : ∀ M b c : ℕ, 11 * (M + f) < 262144 → rareSum (11 * M) = (b : ℤ) →
    run f M b = some c →
    rareSum (11 * (M + f)) = (c : ℤ) ∧ ∀ k ≤ f, 0 ≤ rareSum (11 * (M + k)) := by
  induction f with
  | zero =>
    intro M b c _ hb h
    rw [run] at h
    have hc := Option.some.inj h
    subst hc
    refine ⟨hb, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    rw [Nat.add_zero, hb]
    exact Int.natCast_nonneg b
  | succ f ih =>
    intro M b c hM hb h
    rw [run] at h
    cases hs : step M b with
    | none =>
      rw [hs] at h
      exact absurd h (by simp)
    | some d =>
      rw [hs] at h
      dsimp only at h
      have hd := step_spec M b d (by omega) hb hs
      obtain ⟨e1, e2⟩ := ih (M + 1) d c (by omega) hd h
      refine ⟨?_, fun k hk => ?_⟩
      · rw [show M + (f + 1) = M + 1 + f by omega]
        exact e1
      · rcases k with _ | k
        · rw [Nat.add_zero, hb]
          exact Int.natCast_nonneg b
        · rw [show M + (k + 1) = M + 1 + k by omega]
          exact e2 k (by omega)

/-- The walk in blocks of `128` steps. -/
def blocks : ℕ → Option ℕ
  | 0 => some 0
  | i + 1 =>
    match blocks i with
    | none => none
    | some b => run 128 (128 * i) b

lemma blocks_spec (i : ℕ) : ∀ c : ℕ, 11 * (128 * i) < 262144 → blocks i = some c →
    rareSum (11 * (128 * i)) = (c : ℤ) ∧ ∀ M ≤ 128 * i, 0 ≤ rareSum (11 * M) := by
  induction i with
  | zero =>
    intro c _ h
    rw [blocks] at h
    have hc := Option.some.inj h
    subst hc
    have h0 : rareSum (11 * (128 * 0)) = ((0 : ℕ) : ℤ) := by
      rw [rareSum_eq, Finset.Ioc_eq_empty (by norm_num)]
      simp
    refine ⟨h0, fun M hM => ?_⟩
    have hM0 : M = 0 := by omega
    subst hM0
    have h1 : rareSum (11 * 0) = 0 := by
      rw [rareSum_eq, Finset.Ioc_eq_empty (by norm_num)]
      simp
    rw [h1]
  | succ i ih =>
    intro c hi h
    rw [blocks] at h
    cases hb : blocks i with
    | none =>
      rw [hb] at h
      exact absurd h (by simp)
    | some b =>
      rw [hb] at h
      dsimp only at h
      obtain ⟨e1, e2⟩ := ih b (by omega) hb
      obtain ⟨r1, r2⟩ := run_spec 128 (128 * i) b c (by omega) e1 h
      refine ⟨?_, fun M hM => ?_⟩
      · rw [show 128 * (i + 1) = 128 * i + 128 by omega]
        exact r1
      · by_cases hle : M ≤ 128 * i
        · exact e2 M hle
        · have hk := r2 (M - 128 * i) (by omega)
          rw [show 128 * i + (M - 128 * i) = M by omega] at hk
          exact hk

lemma hwalk : (blocks 136).isSome = true := by
  decide +kernel

lemma nonneg (M : ℕ) (hM : M ≤ 17389) : 0 ≤ rareSum (11 * M) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hwalk
  exact (blocks_spec 136 b (by norm_num) hb).2 M (by omega)

theorem main (n : ℕ) (h5 : 5 ≤ n) (hn : n ≤ 2000) : 0 ≤ a n := by
  unfold a
  have hinf := Nat.infinite_setOfPred_prime
  have hlt : Nat.nth Nat.Prime (n - 1) < 17390 :=
    lt_of_le_of_lt ((Nat.nth_le_nth hinf).2 (show n - 1 ≤ 1999 by omega))
      (Nat.nth_lt_of_lt_count count_ge)
  exact nonneg _ (by omega)

end OMA.A245615

theorem OMA.solution : OMA.R_oeis_a245615_R1.H1 := fun n h5 hn => OMA.A245615.main n h5 hn
