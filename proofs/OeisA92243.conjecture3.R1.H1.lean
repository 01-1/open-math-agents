import OMAReductions.R_OeisA92243_conjecture3_R1

-- Step OeisA92243.conjecture3.R1.H1. Credit: @vadimloginov
-- A kernel-checked scan of all primes up to the 10^6-th one, in blocks. Primality in the scan range is
-- decided by one gcd with the product of the primes up to 3936 (3936^2 exceeds the range); candidates run
-- over the residues coprime to 30. Each block certifies the prime index, last prime, last gap and the
-- numbers of gap increases and decreases; the score is their difference.
-- The block structure follows the merged proof of OeisA92243.conjecture1.

open OeisA92243
namespace OMA.TugScan

def C (z : ℤ) : Prop := z ≤ 877
def exc (up dn : ℕ) : ℕ := up - (dn + 877)
lemma exc_C {up dn : ℕ} (h : exc up dn = 0) : C ((up : ℤ) - dn) := by
  unfold exc at h; unfold C; omega

/-- Scan invariant at position `b`: `i` is the index of the last prime below `b`, `last` that prime,
`gap` its gap, `up`/`dn` the numbers of gap increases/decreases so far. -/
def V (b i last gap up dn bad : ℕ) : Prop :=
  2 ≤ i ∧ Nat.count Nat.Prime b = i + 1 ∧ Nat.nth Nat.Prime i = last ∧
  OeisA92243.primeGap i = gap ∧ a i = (up : ℤ) - dn ∧ (bad = 0 → ∀ m ≤ i, C (a m))

lemma score_succ {i : ℕ} (hi : 2 ≤ i) :
    a (i + 1) = a i + ((OeisA92243.primeGap (i + 1) : ℤ) - OeisA92243.primeGap i).sign := by
  simp only [a, if_neg (show ¬ i + 1 ≤ 1 by omega), if_neg (show ¬ i ≤ 1 by omega)]
  exact Finset.sum_Icc_succ_top (by omega : 2 ≤ i + 1) _

lemma sgn (x y : ℕ) : ((x : ℤ) - y).sign =
    ((1 - (1 - (x - y)) : ℕ) : ℤ) - ((1 - (1 - (y - x)) : ℕ) : ℤ) := by
  rcases lt_trichotomy x y with h | h | h
  · have e1 : 1 - (1 - (x - y)) = 0 := by omega
    have e2 : 1 - (1 - (y - x)) = 1 := by omega
    rw [e1, e2, Int.sign_eq_neg_one_of_neg (by omega)]; simp
  · subst h; simp
  · have e1 : 1 - (1 - (x - y)) = 1 := by omega
    have e2 : 1 - (1 - (y - x)) = 0 := by omega
    rw [e1, e2, Int.sign_eq_one_of_pos (by omega)]; simp

lemma V_next {b i last gap up dn bad : ℕ} (hs : V b i last gap up dn bad) (hp : b.Prime) :
    V (b + 1) (i + 1) b (b - last) (up + (1 - (1 - (b - last - gap))))
      (dn + (1 - (1 - (gap - (b - last)))))
      (bad + exc (up + (1 - (1 - (b - last - gap)))) (dn + (1 - (1 - (gap - (b - last)))))) := by
  obtain ⟨hi, hc, hl, hg, ha, hok⟩ := hs
  have hn : Nat.nth Nat.Prime (i + 1) = b := hc ▸ Nat.nth_count hp
  have hgap : OeisA92243.primeGap (i + 1) = b - last := by simp [OeisA92243.primeGap, hn, hl]
  have hnew : a (i + 1) = ((up + (1 - (1 - (b - last - gap))) : ℕ) : ℤ)
      - ((dn + (1 - (1 - (gap - (b - last)))) : ℕ) : ℤ) := by
    rw [score_succ hi, hgap, hg, ha, sgn]; push_cast; ring
  refine ⟨by omega, by simp [Nat.count_succ, hc, hp], hn, hgap, hnew, ?_⟩
  intro h m hm
  have hb0 : bad = 0 := by omega
  have he0 : exc (up + (1 - (1 - (b - last - gap)))) (dn + (1 - (1 - (gap - (b - last))))) = 0 := by omega
  rcases Nat.lt_or_ge m (i + 1) with h1 | h1
  · exact hok hb0 m (by omega)
  · have hm' : m = i + 1 := by omega
    subst hm'; rw [hnew]; exact exc_C he0

lemma V_skip {b i last gap up dn bad : ℕ} (hs : V b i last gap up dn bad) (hp : ¬ b.Prime) :
    V (b + 1) i last gap up dn bad :=
  ⟨hs.1, by simpa only [Nat.count_succ, if_neg hp, add_zero] using hs.2.1, hs.2.2⟩

lemma V_skips {i last gap up dn bad : ℕ} : ∀ (m b : ℕ), V b i last gap up dn bad →
    (∀ y, b ≤ y → y < b + m → ¬ y.Prime) → V (b + m) i last gap up dn bad := by
  intro m
  induction m with
  | zero => intro b hs _; simpa using hs
  | succ m ih =>
    intro b hs h
    have h1 := V_skip hs (h b (le_refl _) (by omega))
    have := ih (b + 1) h1 (fun y hy1 hy2 => h y (by omega) (by omega))
    have e : b + (m + 1) = b + 1 + m := by omega
    rw [e]; exact this

lemma np {y : ℕ} (h : y % 2 = 0 ∨ y % 3 = 0 ∨ y % 5 = 0) (hy : 5 < y) : ¬ y.Prime := by
  intro hp
  rcases h with h | h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.dvd_of_mod_eq_zero h); omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h); omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1 (Nat.dvd_of_mod_eq_zero h); omega

-- Product of all primes up to 3936.
def sieveProduct : ℕ := 15755958170339251237682269501456785567251733471024542192281898999266848843532920047474709153803917497719979339903503937661041243560808576256186281835388304088065670253823514601981653941623529426491993687627265295046851393746468252086561529803037955511820278753433791909642274876478636634065954061830706537456027721589133618426199766700326185499374855757000227901413343346083764570026039403244243782217275248156388289438419163186465171774269138711030977042446021471960583824648203097026507821064029643217959059006838130355130925970012192366926776308774753788344150636183666203541366690508329289675938371095450608365809243379167507970852915029373197567126452639991216756444304923455882253106100512035927956851586695775610857937084012094844324576651792820946837901044835557391299955813666909771913420730504053218043048547763299854849164382806186548075447588353160033552333909755257908044537182626525979732429939912218295308527679452335466921433784311738094238940465666102821387860609581261440202489535614205962695822741692465459139037311273075064163462465494071248842000397473209448808522216128160965311907703254473010554962866739555320018567185450536960949076888184721350068779648100563100030627618363632830720430456265041782576087514091548013441020562256224935839887141620815858072028696203398786255413270364100254260576038187145805256164500133198373637180041794313241272273998386411306305511154972588676060466214754763105245549784223274066209059719317019335485492471303437903175767115145622373106437540929681723024614265592960928269585043716673716715989713447044476511127316962524817775121836575535276220100412049395927767976252573839687454224607704278689099394752000295168838795484790

lemma product_dvd_fact : sieveProduct ∣ Nat.factorial 3936 :=
  Nat.dvd_of_mod_eq_zero (by decide +kernel)

lemma small_divisors : ((List.range 3936).all fun i => sieveProduct ^ 11 % (i + 1) == 0) = true := by
  decide +kernel

lemma divides_sieve {q : ℕ} (hq : q.Prime) (hle : q ≤ 3936) : q ∣ sieveProduct := by
  have hem : q - 1 ∈ List.range 3936 := List.mem_range.mpr (by have := hq.two_le; omega)
  have h := List.all_eq_true.mp small_divisors (q - 1) hem
  apply hq.dvd_of_dvd_pow (n := 11)
  apply Nat.dvd_of_mod_eq_zero
  simpa [Nat.sub_add_cancel hq.one_le] using h

def fact67 : ℕ := 36471110918188685288249859096605464427167635314049524593701628500267962436943872000000000000000

lemma fact67_eq : Nat.factorial 67 = fact67 := by decide +kernel

def smallTest (n : ℕ) : Bool :=
  if n ≤ 67 then decide n.Prime else Nat.gcd n fact67 == 1

lemma small_spec (n : ℕ) (hle : n ≤ 3936) : smallTest n = true ↔ n.Prime := by
  unfold smallTest
  split_ifs with h
  · simp
  rw [← fact67_eq, beq_iff_eq]
  change n.Coprime (Nat.factorial 67) ↔ n.Prime
  constructor
  · intro hc
    by_contra hnp
    have hm := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hmin := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
    nlinarith
  · intro hp
    exact hp.coprime_factorial_of_lt (by omega)

def test (n : ℕ) : Bool :=
  if n ≤ 3936 then smallTest n else Nat.gcd n sieveProduct == 1

lemma test_spec (n : ℕ) (hn : n < 15492096) : test n = true ↔ n.Prime := by
  unfold test
  split_ifs with hsmall
  · exact small_spec n hsmall
  rw [beq_iff_eq]
  constructor
  · intro h
    by_contra hnp
    have hfac := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hbound : n.minFac ≤ 3936 := by nlinarith
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd n) (divides_sieve hp hbound) h
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr fun hd => hsmall (hp.dvd_factorial.mp (hd.trans product_dvd_fact))

/-- Primality test for the main range: one gcd with the product of the primes up to 3936. -/
def tL (n : ℕ) : Bool := Nat.beq (Nat.gcd n sieveProduct) 1

lemma tL_spec (n : ℕ) (hlo : 3936 < n) (hn : n < 15492096) : tL n = true ↔ n.Prime := by
  have h := test_spec n hn
  unfold test at h
  rw [if_neg (by omega), beq_iff_eq] at h
  unfold tL
  constructor
  · intro h1; exact h.mp (Nat.eq_of_beq_eq_true h1)
  · intro hp; rw [h.mpr hp]; rfl

/-- Distances to the next residue coprime to 30, packed in base 8 and indexed by the residue. -/
def stpT : ℕ := 309488552177173789100998704

def stp (r : ℕ) : ℕ := stpT / 8 ^ r % 8

def W (b : ℕ) : Prop :=
  b % 30 = 1 ∨ b % 30 = 7 ∨ b % 30 = 11 ∨ b % 30 = 13 ∨ b % 30 = 17 ∨ b % 30 = 19 ∨ b % 30 = 23 ∨ b % 30 = 29

instance (b : ℕ) : Decidable (W b) := by unfold W; infer_instance

lemma stp_cases (b : ℕ) (hw : W b) :
    (b % 30 = 1 ∧ stp (b % 30) = 6) ∨ (b % 30 = 7 ∧ stp (b % 30) = 4) ∨ (b % 30 = 11 ∧ stp (b % 30) = 2) ∨
    (b % 30 = 13 ∧ stp (b % 30) = 4) ∨ (b % 30 = 17 ∧ stp (b % 30) = 2) ∨ (b % 30 = 19 ∧ stp (b % 30) = 4) ∨
    (b % 30 = 23 ∧ stp (b % 30) = 6) ∨ (b % 30 = 29 ∧ stp (b % 30) = 2) := by
  rcases hw with h | h | h | h | h | h | h | h <;> rw [h] <;> decide +kernel

structure St where
  b : ℕ
  i : ℕ
  last : ℕ
  gap : ℕ
  up : ℕ
  dn : ℕ
  bad : ℕ
  deriving DecidableEq

/-- The scan: `k` candidates from `b`, with primality test `t`. All updates are plain arithmetic. -/
def scanG (t : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → St
  | 0, b, i, last, gap, up, dn, bad => ⟨b, i, last, gap, up, dn, bad⟩
  | k + 1, b, i, last, gap, up, dn, bad =>
    bif t b then
      scanG t k (b + stp (b % 30)) (i + 1) b (b - last) (up + (1 - (1 - (b - last - gap))))
        (dn + (1 - (1 - (gap - (b - last)))))
        (bad + exc (up + (1 - (1 - (b - last - gap)))) (dn + (1 - (1 - (gap - (b - last))))))
    else scanG t k (b + stp (b % 30)) i last gap up dn bad

lemma scan_valid (t : ℕ → Bool) (lo : ℕ) (ht : ∀ x, lo ≤ x → x < 15492096 → (t x = true ↔ x.Prime)) :
    ∀ (k b i last gap up dn bad : ℕ), V b i last gap up dn bad → W b → 5 < b → lo ≤ b →
    b + 6 * k ≤ 15492096 →
    V (scanG t k b i last gap up dn bad).b (scanG t k b i last gap up dn bad).i
      (scanG t k b i last gap up dn bad).last (scanG t k b i last gap up dn bad).gap
      (scanG t k b i last gap up dn bad).up (scanG t k b i last gap up dn bad).dn
      (scanG t k b i last gap up dn bad).bad := by
  intro k
  induction k with
  | zero => intro b i last gap up dn bad hs _ _ _ _; simpa [scanG] using hs
  | succ k ih =>
    intro b i last gap up dn bad hs hw h5 hlo hb
    have hlt : b < 15492096 := by omega
    have hc := stp_cases b hw
    have hnp : ∀ y, b + 1 ≤ y → y < b + 1 + (stp (b % 30) - 1) → ¬ y.Prime := by
      intro y h1 h2
      refine np ?_ (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, y = b + 1 + j := ⟨y - (b + 1), by omega⟩
      have hj : j < 5 := by omega
      rcases hc with ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩ <;>
        rw [hs] at h2 <;> interval_cases j <;> omega
    have hW : W (b + stp (b % 30)) := by unfold W; omega
    have he : b + stp (b % 30) = b + 1 + (stp (b % 30) - 1) := by omega
    have h6 : stp (b % 30) ≤ 6 := by omega
    by_cases htb : t b = true
    · have hp := (ht b hlo hlt).mp htb
      have hv := V_skips (stp (b % 30) - 1) (b + 1) (V_next hs hp) hnp
      rw [← he] at hv
      simp only [scanG, htb, cond_true]
      exact ih _ _ _ _ _ _ _ hv hW (by omega) (by omega) (by omega)
    · have hp : ¬ b.Prime := fun h => htb ((ht b hlo hlt).mpr h)
      have hf : t b = false := by simpa using htb
      have hv := V_skips (stp (b % 30) - 1) (b + 1) (V_skip hs hp) hnp
      rw [← he] at hv
      simp only [scanG, hf, cond_false]
      exact ih _ _ _ _ _ _ _ hv hW (by omega) (by omega) (by omega)

lemma advanceS {k b i last gap up dn bad b' i' last' gap' up' dn' bad' : ℕ}
    (hs : V b i last gap up dn bad) (hw : W b) (h5 : 5 < b) (hb : b + 6 * k ≤ 15492096)
    (h : scanG test k b i last gap up dn bad = ⟨b', i', last', gap', up', dn', bad'⟩) :
    V b' i' last' gap' up' dn' bad' := by
  have := scan_valid test 0 (fun x _ hx => test_spec x hx) k b i last gap up dn bad hs hw h5 (Nat.zero_le _) hb
  rw [h] at this
  exact this

lemma advanceL {k b i last gap up dn bad b' i' last' gap' up' dn' bad' : ℕ}
    (hs : V b i last gap up dn bad) (hw : W b) (hlo : 3937 ≤ b) (hb : b + 6 * k ≤ 15492096)
    (h : scanG tL k b i last gap up dn bad = ⟨b', i', last', gap', up', dn', bad'⟩) :
    V b' i' last' gap' up' dn' bad' := by
  have := scan_valid tL 3937 (fun x hx1 hx2 => tL_spec x (by omega) hx2) k b i last gap up dn bad hs hw
    (by omega) hlo hb
  rw [h] at this
  exact this

lemma initial : V 6 2 5 2 1 0 0 := by
  refine ⟨by decide, by decide +kernel, Nat.nth_prime_two_eq_five, ?_, ?_, ?_⟩
  · simp [OeisA92243.primeGap, Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three]
  · rw [OeisA92243.a_2]; norm_num
  · intro _ m hm
    interval_cases m
    · rw [OeisA92243.a_0]; unfold C; norm_num
    · rw [OeisA92243.a_1]; unfold C; norm_num
    · rw [OeisA92243.a_2]; unfold C; norm_num


lemma blk0 : V 7 2 5 2 1 0 0 := V_skip initial (by decide)
lemma blk1 : V 3937 545 3931 2 262 249 0 :=
  advanceS (k := 1048) blk0 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk2 : V 34657 3700 34651 2 1773 1735 0 :=
  advanceL (k := 8192) blk1 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk3 : V 65377 6528 65371 14 3130 3090 0 :=
  advanceL (k := 8192) blk2 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk4 : V 96097 9258 96079 20 4448 4383 0 :=
  advanceL (k := 8192) blk3 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk5 : V 126817 11887 126781 20 5703 5657 0 :=
  advanceL (k := 8192) blk4 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk6 : V 157537 14484 157523 4 6965 6885 0 :=
  advanceL (k := 8192) blk5 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk7 : V 188257 17015 188249 52 8166 8114 0 :=
  advanceL (k := 8192) blk6 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk8 : V 218977 19523 218971 2 9371 9322 0 :=
  advanceL (k := 8192) blk7 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk9 : V 249697 22018 249677 6 10559 10541 0 :=
  advanceL (k := 8192) blk8 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk10 : V 280417 24465 280411 2 11737 11711 0 :=
  advanceL (k := 8192) blk9 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk11 : V 311137 26886 311123 12 12900 12865 0 :=
  advanceL (k := 8192) blk10 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk12 : V 341857 29331 341851 12 14081 14041 0 :=
  advanceL (k := 8192) blk11 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk13 : V 372577 31710 372539 16 15219 15180 0 :=
  advanceL (k := 8192) blk12 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk14 : V 403297 34099 403289 22 16365 16341 0 :=
  advanceL (k := 8192) blk13 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk15 : V 434017 36482 434011 2 17507 17490 0 :=
  advanceL (k := 8192) blk14 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk16 : V 464737 38810 464699 12 18635 18611 0 :=
  advanceL (k := 8192) blk15 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk17 : V 495457 41187 495449 12 19769 19766 0 :=
  advanceL (k := 8192) blk16 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk18 : V 526177 43534 526159 2 20904 20893 0 :=
  advanceL (k := 8192) blk17 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk19 : V 556897 45844 556891 8 22027 21996 0 :=
  advanceL (k := 8192) blk18 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk20 : V 587617 48174 587603 4 23158 23102 0 :=
  advanceL (k := 8192) blk19 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk21 : V 618337 50493 618329 6 24285 24206 0 :=
  advanceL (k := 8192) blk20 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk22 : V 649057 52749 649039 32 25366 25308 0 :=
  advanceL (k := 8192) blk21 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk23 : V 679777 55038 679753 2 26472 26418 0 :=
  advanceL (k := 8192) blk22 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk24 : V 710497 57339 710491 8 27580 27531 0 :=
  advanceL (k := 8192) blk23 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk25 : V 741217 59616 741193 6 28678 28632 0 :=
  advanceL (k := 8192) blk24 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk26 : V 771937 61878 771917 18 29746 29725 0 :=
  advanceL (k := 8192) blk25 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk27 : V 802657 64147 802651 2 30861 30800 0 :=
  advanceL (k := 8192) blk26 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk28 : V 833377 66421 833363 10 31941 31903 0 :=
  advanceL (k := 8192) blk27 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk29 : V 864097 68646 864091 12 33009 32966 0 :=
  advanceL (k := 8192) blk28 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk30 : V 894817 70909 894811 18 34119 34058 0 :=
  advanceL (k := 8192) blk29 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk31 : V 925537 73153 925523 6 35210 35132 0 :=
  advanceL (k := 8192) blk30 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk32 : V 956257 75356 956237 6 36268 36202 0 :=
  advanceL (k := 8192) blk31 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk33 : V 986977 77567 986963 4 37339 37268 0 :=
  advanceL (k := 8192) blk32 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk34 : V 1017697 79805 1017683 10 38419 38344 0 :=
  advanceL (k := 8192) blk33 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk35 : V 1048417 82015 1048391 4 39489 39398 0 :=
  advanceL (k := 8192) blk34 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk36 : V 1079137 84202 1079123 16 40559 40440 0 :=
  advanceL (k := 8192) blk35 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk37 : V 1109857 86438 1109851 12 41658 41500 0 :=
  advanceL (k := 8192) blk36 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk38 : V 1140577 88640 1140571 2 42711 42566 0 :=
  advanceL (k := 8192) blk37 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk39 : V 1171297 90861 1171267 8 43780 43627 0 :=
  advanceL (k := 8192) blk38 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk40 : V 1202017 93070 1202009 10 44833 44713 0 :=
  advanceL (k := 8192) blk39 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk41 : V 1232737 95244 1232719 6 45883 45767 0 :=
  advanceL (k := 8192) blk40 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk42 : V 1263457 97426 1263403 12 46950 46802 0 :=
  advanceL (k := 8192) blk41 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk43 : V 1294177 99616 1294169 40 48004 47866 0 :=
  advanceL (k := 8192) blk42 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk44 : V 1324897 101794 1324871 4 49057 48918 0 :=
  advanceL (k := 8192) blk43 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk45 : V 1355617 103946 1355609 18 50092 49961 0 :=
  advanceL (k := 8192) blk44 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk46 : V 1386337 106133 1386317 4 51134 51021 0 :=
  advanceL (k := 8192) blk45 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk47 : V 1417057 108285 1417051 18 52176 52065 0 :=
  advanceL (k := 8192) blk46 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk48 : V 1447777 110476 1447759 32 53239 53117 0 :=
  advanceL (k := 8192) blk47 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk49 : V 1478497 112639 1478471 4 54272 54143 0 :=
  advanceL (k := 8192) blk48 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk50 : V 1509217 114834 1509203 6 55324 55222 0 :=
  advanceL (k := 8192) blk49 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk51 : V 1539937 116957 1539917 4 56334 56257 0 :=
  advanceL (k := 8192) blk50 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk52 : V 1570657 119103 1570649 12 57358 57304 0 :=
  advanceL (k := 8192) blk51 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk53 : V 1601377 121224 1601371 12 58355 58350 0 :=
  advanceL (k := 8192) blk52 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk54 : V 1632097 123393 1632079 32 59401 59402 0 :=
  advanceL (k := 8192) blk53 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk55 : V 1662817 125531 1662803 22 60422 60431 0 :=
  advanceL (k := 8192) blk54 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk56 : V 1693537 127674 1693529 18 61458 61466 0 :=
  advanceL (k := 8192) blk55 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk57 : V 1724257 129800 1724227 6 62477 62510 0 :=
  advanceL (k := 8192) blk56 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk58 : V 1754977 131964 1754971 14 63527 63569 0 :=
  advanceL (k := 8192) blk57 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk59 : V 1785697 134071 1785691 2 64541 64590 0 :=
  advanceL (k := 8192) blk58 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk60 : V 1816417 136219 1816411 8 65576 65640 0 :=
  advanceL (k := 8192) blk59 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk61 : V 1847137 138339 1847129 12 66589 66674 0 :=
  advanceL (k := 8192) blk60 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk62 : V 1877857 140495 1877839 6 67634 67723 0 :=
  advanceL (k := 8192) blk61 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk63 : V 1908577 142613 1908527 4 68674 68722 0 :=
  advanceL (k := 8192) blk62 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk64 : V 1939297 144752 1939283 4 69694 69775 0 :=
  advanceL (k := 8192) blk63 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk65 : V 1970017 146858 1969997 4 70699 70791 0 :=
  advanceL (k := 8192) blk64 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk66 : V 2000737 148987 2000731 14 71733 71819 0 :=
  advanceL (k := 8192) blk65 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk67 : V 2031457 151113 2031443 12 72767 72844 0 :=
  advanceL (k := 8192) blk66 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk68 : V 2062177 153220 2062169 16 73768 73874 0 :=
  advanceL (k := 8192) blk67 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk69 : V 2092897 155330 2092891 30 74779 74897 0 :=
  advanceL (k := 8192) blk68 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk70 : V 2123617 157427 2123603 22 75788 75914 0 :=
  advanceL (k := 8192) blk69 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk71 : V 2154337 159551 2154331 2 76829 76943 0 :=
  advanceL (k := 8192) blk70 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk72 : V 2185057 161660 2185037 4 77848 77966 0 :=
  advanceL (k := 8192) blk71 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk73 : V 2215777 163742 2215699 6 78864 78961 0 :=
  advanceL (k := 8192) blk72 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk74 : V 2246497 165842 2246483 12 79860 79996 0 :=
  advanceL (k := 8192) blk73 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk75 : V 2277217 167976 2277211 32 80879 81046 0 :=
  advanceL (k := 8192) blk74 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk76 : V 2307937 170046 2307923 10 81880 82057 0 :=
  advanceL (k := 8192) blk75 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk77 : V 2338657 172118 2338643 12 82910 83026 0 :=
  advanceL (k := 8192) blk76 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk78 : V 2369377 174210 2369371 8 83908 84050 0 :=
  advanceL (k := 8192) blk77 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk79 : V 2400097 176308 2400089 22 84926 85062 0 :=
  advanceL (k := 8192) blk78 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk80 : V 2430817 178379 2430811 24 85918 86065 0 :=
  advanceL (k := 8192) blk79 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk81 : V 2461537 180478 2461519 30 86921 87078 0 :=
  advanceL (k := 8192) blk80 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk82 : V 2492257 182544 2492239 12 87904 88095 0 :=
  advanceL (k := 8192) blk81 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk83 : V 2522977 184620 2522963 6 88880 89119 0 :=
  advanceL (k := 8192) blk82 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk84 : V 2553697 186711 2553671 12 89904 90112 0 :=
  advanceL (k := 8192) blk83 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk85 : V 2584417 188827 2584411 8 90905 91157 0 :=
  advanceL (k := 8192) blk84 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk86 : V 2615137 190886 2615117 4 91900 92157 0 :=
  advanceL (k := 8192) blk85 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk87 : V 2645857 192975 2645849 6 92897 93188 0 :=
  advanceL (k := 8192) blk86 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk88 : V 2676577 195048 2676563 16 93915 94180 0 :=
  advanceL (k := 8192) blk87 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk89 : V 2707297 197135 2707283 10 94948 95176 0 :=
  advanceL (k := 8192) blk88 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk90 : V 2738017 199178 2737997 6 95946 96153 0 :=
  advanceL (k := 8192) blk89 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk91 : V 2768737 201267 2768683 2 96934 97186 0 :=
  advanceL (k := 8192) blk90 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk92 : V 2799457 203318 2799451 2 97938 98142 0 :=
  advanceL (k := 8192) blk91 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk93 : V 2830177 205427 2830153 2 98942 99166 0 :=
  advanceL (k := 8192) blk92 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk94 : V 2860897 207505 2860883 30 99930 100186 0 :=
  advanceL (k := 8192) blk93 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk95 : V 2891617 209558 2891599 2 100935 101165 0 :=
  advanceL (k := 8192) blk94 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk96 : V 2922337 211611 2922331 18 101925 102171 0 :=
  advanceL (k := 8192) blk95 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk97 : V 2953057 213665 2953021 18 102927 103156 0 :=
  advanceL (k := 8192) blk96 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk98 : V 2983777 215725 2983769 6 103920 104156 0 :=
  advanceL (k := 8192) blk97 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk99 : V 3014497 217790 3014461 62 104931 105149 0 :=
  advanceL (k := 8192) blk98 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk100 : V 3045217 219826 3045209 18 105933 106123 0 :=
  advanceL (k := 8192) blk99 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk101 : V 3075937 221874 3075911 10 106939 107105 0 :=
  advanceL (k := 8192) blk100 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk102 : V 3106657 223936 3106651 8 107930 108108 0 :=
  advanceL (k := 8192) blk101 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk103 : V 3137377 225996 3137371 14 108919 109114 0 :=
  advanceL (k := 8192) blk102 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk104 : V 3168097 228061 3168037 6 109920 110110 0 :=
  advanceL (k := 8192) blk103 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk105 : V 3198817 230125 3198809 10 110940 111092 0 :=
  advanceL (k := 8192) blk104 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk106 : V 3229537 232213 3229531 14 111946 112117 0 :=
  advanceL (k := 8192) blk105 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk107 : V 3260257 234262 3260237 18 112922 113120 0 :=
  advanceL (k := 8192) blk106 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk108 : V 3290977 236320 3290927 40 113930 114108 0 :=
  advanceL (k := 8192) blk107 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk109 : V 3321697 238341 3321679 2 114914 115078 0 :=
  advanceL (k := 8192) blk108 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk110 : V 3352417 240383 3352403 6 115909 116059 0 :=
  advanceL (k := 8192) blk109 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk111 : V 3383137 242408 3383131 14 116882 117052 0 :=
  advanceL (k := 8192) blk110 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk112 : V 3413857 244485 3413849 18 117882 118072 0 :=
  advanceL (k := 8192) blk111 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk113 : V 3444577 246549 3444569 6 118890 119050 0 :=
  advanceL (k := 8192) blk112 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk114 : V 3475297 248553 3475267 6 119874 120017 0 :=
  advanceL (k := 8192) blk113 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk115 : V 3506017 250549 3505991 10 120848 120977 0 :=
  advanceL (k := 8192) blk114 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk116 : V 3536737 252552 3536699 6 121819 121947 0 :=
  advanceL (k := 8192) blk115 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk117 : V 3567457 254574 3567439 20 122811 122915 0 :=
  advanceL (k := 8192) blk116 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk118 : V 3598177 256605 3598157 16 123826 123867 0 :=
  advanceL (k := 8192) blk117 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk119 : V 3628897 258694 3628883 30 124850 124858 0 :=
  advanceL (k := 8192) blk118 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk120 : V 3659617 260692 3659611 24 125814 125829 0 :=
  advanceL (k := 8192) blk119 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk121 : V 3690337 262736 3690329 22 126794 126810 0 :=
  advanceL (k := 8192) blk120 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk122 : V 3721057 264790 3721051 2 127786 127809 0 :=
  advanceL (k := 8192) blk121 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk123 : V 3751777 266842 3751753 14 128782 128799 0 :=
  advanceL (k := 8192) blk122 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk124 : V 3782497 268838 3782491 12 129758 129754 0 :=
  advanceL (k := 8192) blk123 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk125 : V 3813217 270859 3813211 42 130751 130706 0 :=
  advanceL (k := 8192) blk124 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk126 : V 3843937 272913 3843923 4 131753 131697 0 :=
  advanceL (k := 8192) blk125 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk127 : V 3874657 274919 3874639 56 132710 132673 0 :=
  advanceL (k := 8192) blk126 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk128 : V 3905377 276942 3905357 6 133681 133660 0 :=
  advanceL (k := 8192) blk127 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk129 : V 3936097 278982 3936043 24 134673 134649 0 :=
  advanceL (k := 8192) blk128 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk130 : V 3966817 280986 3966803 4 135649 135619 0 :=
  advanceL (k := 8192) blk129 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk131 : V 3997537 282981 3997507 14 136622 136567 0 :=
  advanceL (k := 8192) blk130 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk132 : V 4028257 285014 4028251 20 137608 137556 0 :=
  advanceL (k := 8192) blk131 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk133 : V 4058977 287073 4058969 6 138638 138518 0 :=
  advanceL (k := 8192) blk132 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk134 : V 4089697 289091 4089677 34 139617 139475 0 :=
  advanceL (k := 8192) blk133 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk135 : V 4120417 291090 4120411 18 140576 140463 0 :=
  advanceL (k := 8192) blk134 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk136 : V 4151137 293090 4151131 2 141536 141449 0 :=
  advanceL (k := 8192) blk135 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk137 : V 4181857 295108 4181839 20 142535 142396 0 :=
  advanceL (k := 8192) blk136 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk138 : V 4212577 297155 4212557 28 143514 143388 0 :=
  advanceL (k := 8192) blk137 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk139 : V 4243297 299146 4243279 36 144481 144352 0 :=
  advanceL (k := 8192) blk138 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk140 : V 4274017 301156 4274009 6 145470 145311 0 :=
  advanceL (k := 8192) blk139 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk141 : V 4304737 303148 4304719 26 146433 146280 0 :=
  advanceL (k := 8192) blk140 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk142 : V 4335457 305137 4335437 4 147409 147231 0 :=
  advanceL (k := 8192) blk141 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk143 : V 4366177 307123 4366171 8 148380 148176 0 :=
  advanceL (k := 8192) blk142 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk144 : V 4396897 309142 4396877 6 149346 149163 0 :=
  advanceL (k := 8192) blk143 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk145 : V 4427617 311166 4427611 2 150342 150137 0 :=
  advanceL (k := 8192) blk144 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk146 : V 4458337 313212 4458319 2 151337 151127 0 :=
  advanceL (k := 8192) blk145 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk147 : V 4489057 315249 4489033 2 152338 152093 0 :=
  advanceL (k := 8192) blk146 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk148 : V 4519777 317222 4519747 14 153285 153044 0 :=
  advanceL (k := 8192) blk147 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk149 : V 4550497 319200 4550489 16 154245 154000 0 :=
  advanceL (k := 8192) blk148 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk150 : V 4581217 321219 4581193 2 155211 154976 0 :=
  advanceL (k := 8192) blk149 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk151 : V 4611937 323232 4611931 8 156181 155943 0 :=
  advanceL (k := 8192) blk150 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk152 : V 4642657 325219 4642643 22 157154 156889 0 :=
  advanceL (k := 8192) blk151 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk153 : V 4673377 327201 4673353 24 158148 157828 0 :=
  advanceL (k := 8192) blk152 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk154 : V 4704097 329235 4704031 8 159104 158841 0 :=
  advanceL (k := 8192) blk153 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk155 : V 4734817 331246 4734811 12 160078 159807 0 :=
  advanceL (k := 8192) blk154 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk156 : V 4765537 333220 4765529 18 161048 160759 0 :=
  advanceL (k := 8192) blk155 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk157 : V 4796257 335192 4796249 12 161987 161729 0 :=
  advanceL (k := 8192) blk156 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk158 : V 4826977 337185 4826953 2 162954 162683 0 :=
  advanceL (k := 8192) blk157 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk159 : V 4857697 339191 4857691 8 163904 163674 0 :=
  advanceL (k := 8192) blk158 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk160 : V 4888417 341205 4888409 10 164861 164666 0 :=
  advanceL (k := 8192) blk159 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk161 : V 4919137 343218 4919107 30 165830 165652 0 :=
  advanceL (k := 8192) blk160 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk162 : V 4949857 345226 4949843 6 166783 166659 0 :=
  advanceL (k := 8192) blk161 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk163 : V 4980577 347247 4980551 12 167736 167652 0 :=
  advanceL (k := 8192) blk162 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk164 : V 5011297 349232 5011273 2 168705 168612 0 :=
  advanceL (k := 8192) blk163 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk165 : V 5042017 351218 5041999 62 169674 169564 0 :=
  advanceL (k := 8192) blk164 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk166 : V 5072737 353200 5072731 2 170613 170529 0 :=
  advanceL (k := 8192) blk165 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk167 : V 5103457 355189 5103433 2 171597 171467 0 :=
  advanceL (k := 8192) blk166 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk168 : V 5134177 357182 5134169 10 172584 172408 0 :=
  advanceL (k := 8192) blk167 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk169 : V 5164897 359156 5164853 4 173540 173367 0 :=
  advanceL (k := 8192) blk168 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk170 : V 5195617 361115 5195609 22 174495 174312 0 :=
  advanceL (k := 8192) blk169 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk171 : V 5226337 363128 5226317 10 175461 175269 0 :=
  advanceL (k := 8192) blk170 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk172 : V 5257057 365134 5257037 24 176422 176249 0 :=
  advanceL (k := 8192) blk171 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk173 : V 5287777 367094 5287741 2 177362 177209 0 :=
  advanceL (k := 8192) blk172 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk174 : V 5318497 369091 5318483 12 178312 178183 0 :=
  advanceL (k := 8192) blk173 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk175 : V 5349217 371080 5349209 10 179293 179123 0 :=
  advanceL (k := 8192) blk174 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk176 : V 5379937 373065 5379931 2 180257 180084 0 :=
  advanceL (k := 8192) blk175 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk177 : V 5410657 375033 5410627 8 181203 181052 0 :=
  advanceL (k := 8192) blk176 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk178 : V 5441377 377025 5441341 12 182154 182020 0 :=
  advanceL (k := 8192) blk177 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk179 : V 5472097 379002 5472059 6 183132 182962 0 :=
  advanceL (k := 8192) blk178 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk180 : V 5502817 380974 5502811 18 184082 183914 0 :=
  advanceL (k := 8192) blk179 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk181 : V 5533537 382917 5533529 6 185009 184871 0 :=
  advanceL (k := 8192) blk180 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk182 : V 5564257 384884 5564249 70 185972 185803 0 :=
  advanceL (k := 8192) blk181 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk183 : V 5594977 386875 5594959 26 186946 186762 0 :=
  advanceL (k := 8192) blk182 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk184 : V 5625697 388825 5625673 6 187892 187708 0 :=
  advanceL (k := 8192) blk183 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk185 : V 5656417 390792 5656411 14 188828 188673 0 :=
  advanceL (k := 8192) blk184 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk186 : V 5687137 392752 5687119 8 189767 189629 0 :=
  advanceL (k := 8192) blk185 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk187 : V 5717857 394759 5717851 2 190760 190584 0 :=
  advanceL (k := 8192) blk186 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk188 : V 5748577 396728 5748571 8 191715 191525 0 :=
  advanceL (k := 8192) blk187 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk189 : V 5779297 398672 5779271 18 192669 192454 0 :=
  advanceL (k := 8192) blk188 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk190 : V 5810017 400647 5810011 62 193615 193420 0 :=
  advanceL (k := 8192) blk189 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk191 : V 5840737 402595 5840719 6 194567 194354 0 :=
  advanceL (k := 8192) blk190 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk192 : V 5871457 404558 5871451 30 195526 195305 0 :=
  advanceL (k := 8192) blk191 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk193 : V 5902177 406570 5902157 6 196492 196274 0 :=
  advanceL (k := 8192) blk192 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk194 : V 5932897 408582 5932891 2 197426 197273 0 :=
  advanceL (k := 8192) blk193 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk195 : V 5963617 410543 5963611 2 198375 198221 0 :=
  advanceL (k := 8192) blk194 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk196 : V 5994337 412490 5994301 32 199306 199171 0 :=
  advanceL (k := 8192) blk195 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk197 : V 6025057 414480 6025037 24 200285 200103 0 :=
  advanceL (k := 8192) blk196 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk198 : V 6055777 416425 6055771 12 201238 201031 0 :=
  advanceL (k := 8192) blk197 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk199 : V 6086497 418361 6086471 10 202206 201936 0 :=
  advanceL (k := 8192) blk198 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk200 : V 6117217 420359 6117203 6 203192 202884 0 :=
  advanceL (k := 8192) blk199 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk201 : V 6147937 422302 6147917 36 204148 203818 0 :=
  advanceL (k := 8192) blk200 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk202 : V 6178657 424294 6178643 4 205115 204779 0 :=
  advanceL (k := 8192) blk201 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk203 : V 6209377 426243 6209353 2 206067 205708 0 :=
  advanceL (k := 8192) blk202 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk204 : V 6240097 428186 6240089 10 207006 206637 0 :=
  advanceL (k := 8192) blk203 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk205 : V 6270817 430166 6270809 10 207964 207603 0 :=
  advanceL (k := 8192) blk204 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk206 : V 6301537 432176 6301531 8 208903 208599 0 :=
  advanceL (k := 8192) blk205 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk207 : V 6332257 434152 6332243 24 209867 209532 0 :=
  advanceL (k := 8192) blk206 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk208 : V 6362977 436076 6362957 4 210791 210461 0 :=
  advanceL (k := 8192) blk207 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk209 : V 6393697 437991 6393691 30 211713 211394 0 :=
  advanceL (k := 8192) blk208 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk210 : V 6424417 439959 6424381 8 212665 212346 0 :=
  advanceL (k := 8192) blk209 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk211 : V 6455137 441909 6455129 28 213626 213266 0 :=
  advanceL (k := 8192) blk210 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk212 : V 6485857 443857 6485849 12 214574 214210 0 :=
  advanceL (k := 8192) blk211 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk213 : V 6516577 445819 6516571 18 215513 215171 0 :=
  advanceL (k := 8192) blk212 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk214 : V 6547297 447786 6547291 12 216459 216134 0 :=
  advanceL (k := 8192) blk213 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk215 : V 6578017 449745 6578003 52 217403 217082 0 :=
  advanceL (k := 8192) blk214 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk216 : V 6608737 451718 6608689 6 218359 218041 0 :=
  advanceL (k := 8192) blk215 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk217 : V 6639457 453661 6639449 10 219318 218956 0 :=
  advanceL (k := 8192) blk216 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk218 : V 6670177 455604 6670109 36 220271 219870 0 :=
  advanceL (k := 8192) blk217 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk219 : V 6700897 457550 6700891 12 221213 220824 0 :=
  advanceL (k := 8192) blk218 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk220 : V 6731617 459536 6731611 14 222158 221799 0 :=
  advanceL (k := 8192) blk219 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk221 : V 6762337 461508 6762319 2 223115 222765 0 :=
  advanceL (k := 8192) blk220 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk222 : V 6793057 463422 6793049 30 224055 223692 0 :=
  advanceL (k := 8192) blk221 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk223 : V 6823777 465395 6823771 12 225022 224621 0 :=
  advanceL (k := 8192) blk222 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk224 : V 6854497 467352 6854489 10 225964 225577 0 :=
  advanceL (k := 8192) blk223 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk225 : V 6885217 469350 6885199 26 226919 226535 0 :=
  advanceL (k := 8192) blk224 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk226 : V 6915937 471282 6915913 2 227865 227469 0 :=
  advanceL (k := 8192) blk225 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk227 : V 6946657 473236 6946651 14 228810 228418 0 :=
  advanceL (k := 8192) blk226 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk228 : V 6977377 475220 6977329 12 229745 229398 0 :=
  advanceL (k := 8192) blk227 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk229 : V 7008097 477155 7008091 44 230688 230336 0 :=
  advanceL (k := 8192) blk228 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk230 : V 7038817 479132 7038803 40 231660 231274 0 :=
  advanceL (k := 8192) blk229 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk231 : V 7069537 481061 7069529 6 232584 232228 0 :=
  advanceL (k := 8192) blk230 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk232 : V 7100257 483035 7100239 8 233559 233167 0 :=
  advanceL (k := 8192) blk231 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk233 : V 7130977 484959 7130957 6 234498 234085 0 :=
  advanceL (k := 8192) blk232 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk234 : V 7161697 486906 7161673 6 235455 235008 0 :=
  advanceL (k := 8192) blk233 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk235 : V 7192417 488842 7192373 24 236420 235928 0 :=
  advanceL (k := 8192) blk234 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk236 : V 7223137 490781 7223123 4 237368 236856 0 :=
  advanceL (k := 8192) blk235 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk237 : V 7253857 492732 7253837 4 238309 237797 0 :=
  advanceL (k := 8192) blk236 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk238 : V 7284577 494684 7284569 36 239269 238745 0 :=
  advanceL (k := 8192) blk237 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk239 : V 7315297 496611 7315271 22 240199 239680 0 :=
  advanceL (k := 8192) blk238 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk240 : V 7346017 498542 7345979 12 241117 240624 0 :=
  advanceL (k := 8192) blk239 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk241 : V 7376737 500513 7376713 24 242088 241570 0 :=
  advanceL (k := 8192) blk240 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk242 : V 7407457 502425 7407443 12 243008 242499 0 :=
  advanceL (k := 8192) blk241 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk243 : V 7438177 504368 7438169 16 243934 243458 0 :=
  advanceL (k := 8192) blk242 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk244 : V 7468897 506300 7468891 20 244878 244377 0 :=
  advanceL (k := 8192) blk243 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk245 : V 7499617 508241 7499579 18 245826 245310 0 :=
  advanceL (k := 8192) blk244 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk246 : V 7530337 510150 7530329 6 246747 246238 0 :=
  advanceL (k := 8192) blk245 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk247 : V 7561057 512127 7561019 6 247719 247186 0 :=
  advanceL (k := 8192) blk246 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk248 : V 7591777 514032 7591751 22 248645 248121 0 :=
  advanceL (k := 8192) blk247 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk249 : V 7622497 515978 7622491 42 249581 249071 0 :=
  advanceL (k := 8192) blk248 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk250 : V 7653217 517937 7653211 18 250534 250013 0 :=
  advanceL (k := 8192) blk249 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk251 : V 7683937 519875 7683931 32 251508 250931 0 :=
  advanceL (k := 8192) blk250 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk252 : V 7714657 521824 7714649 6 252456 251875 0 :=
  advanceL (k := 8192) blk251 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk253 : V 7745377 523738 7745363 22 253389 252797 0 :=
  advanceL (k := 8192) blk252 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk254 : V 7776097 525669 7776079 18 254319 253739 0 :=
  advanceL (k := 8192) blk253 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk255 : V 7806817 527590 7806811 2 255266 254664 0 :=
  advanceL (k := 8192) blk254 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk256 : V 7837537 529517 7837517 34 256234 255573 0 :=
  advanceL (k := 8192) blk255 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk257 : V 7868257 531480 7868233 14 257199 256507 0 :=
  advanceL (k := 8192) blk256 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk258 : V 7898977 533439 7898939 10 258156 257437 0 :=
  advanceL (k := 8192) blk257 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk259 : V 7929697 535362 7929683 40 259080 258386 0 :=
  advanceL (k := 8192) blk258 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk260 : V 7960417 537293 7960399 36 260039 259309 0 :=
  advanceL (k := 8192) blk259 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk261 : V 7991137 539229 7991129 10 260955 260278 0 :=
  advanceL (k := 8192) blk260 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk262 : V 8021857 541142 8021851 18 261871 261203 0 :=
  advanceL (k := 8192) blk261 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk263 : V 8052577 543054 8052521 10 262796 262141 0 :=
  advanceL (k := 8192) blk262 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk264 : V 8083297 544989 8083291 2 263745 263072 0 :=
  advanceL (k := 8192) blk263 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk265 : V 8114017 546895 8113999 6 264667 263997 0 :=
  advanceL (k := 8192) blk264 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk266 : V 8144737 548823 8144693 6 265618 264918 0 :=
  advanceL (k := 8192) blk265 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk267 : V 8175457 550762 8175449 10 266544 265873 0 :=
  advanceL (k := 8192) blk266 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk268 : V 8206177 552710 8206171 2 267510 266794 0 :=
  advanceL (k := 8192) blk267 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk269 : V 8236897 554653 8236883 10 268466 267723 0 :=
  advanceL (k := 8192) blk268 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk270 : V 8267617 556557 8267591 12 269376 268660 0 :=
  advanceL (k := 8192) blk269 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk271 : V 8298337 558497 8298313 24 270327 269594 0 :=
  advanceL (k := 8192) blk270 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk272 : V 8329057 560431 8329043 6 271260 270530 0 :=
  advanceL (k := 8192) blk271 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk273 : V 8359777 562373 8359763 40 272200 271470 0 :=
  advanceL (k := 8192) blk272 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk274 : V 8390497 564285 8390479 8 273139 272392 0 :=
  advanceL (k := 8192) blk273 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk275 : V 8421217 566209 8421209 18 274064 273338 0 :=
  advanceL (k := 8192) blk274 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk276 : V 8451937 568089 8451931 2 274997 274223 0 :=
  advanceL (k := 8192) blk275 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk277 : V 8482657 570022 8482651 14 275927 275162 0 :=
  advanceL (k := 8192) blk276 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk278 : V 8513377 571975 8513359 2 276863 276112 0 :=
  advanceL (k := 8192) blk277 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk279 : V 8544097 573925 8544079 6 277824 277037 0 :=
  advanceL (k := 8192) blk278 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk280 : V 8574817 575856 8574809 42 278778 277970 0 :=
  advanceL (k := 8192) blk279 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk281 : V 8605537 577790 8605529 18 279735 278882 0 :=
  advanceL (k := 8192) blk280 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk282 : V 8636257 579715 8636239 2 280663 279823 0 :=
  advanceL (k := 8192) blk281 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk283 : V 8666977 581650 8666953 14 281595 280781 0 :=
  advanceL (k := 8192) blk282 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk284 : V 8697697 583566 8697691 8 282528 281714 0 :=
  advanceL (k := 8192) blk283 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk285 : V 8728417 585512 8728397 10 283467 282662 0 :=
  advanceL (k := 8192) blk284 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk286 : V 8759137 587430 8759123 34 284377 283607 0 :=
  advanceL (k := 8192) blk285 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk287 : V 8789857 589385 8789843 16 285317 284564 0 :=
  advanceL (k := 8192) blk286 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk288 : V 8820577 591269 8820563 34 286242 285460 0 :=
  advanceL (k := 8192) blk287 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk289 : V 8851297 593181 8851267 14 287167 286392 0 :=
  advanceL (k := 8192) blk288 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk290 : V 8882017 595091 8882009 12 288081 287324 0 :=
  advanceL (k := 8192) blk289 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk291 : V 8912737 597008 8912731 8 289018 288251 0 :=
  advanceL (k := 8192) blk290 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk292 : V 8943457 598948 8943439 2 289943 289210 0 :=
  advanceL (k := 8192) blk291 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk293 : V 8974177 600847 8974169 18 290845 290143 0 :=
  advanceL (k := 8192) blk292 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk294 : V 9004897 602760 9004889 46 291753 291081 0 :=
  advanceL (k := 8192) blk293 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk295 : V 9035617 604650 9035603 12 292680 292000 0 :=
  advanceL (k := 8192) blk294 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk296 : V 9066337 606552 9066319 6 293585 292936 0 :=
  advanceL (k := 8192) blk295 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk297 : V 9097057 608489 9097021 12 294529 293863 0 :=
  advanceL (k := 8192) blk296 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk298 : V 9127777 610381 9127753 36 295443 294791 0 :=
  advanceL (k := 8192) blk297 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk299 : V 9158497 612304 9158491 2 296384 295708 0 :=
  advanceL (k := 8192) blk298 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk300 : V 9189217 614239 9189211 12 297305 296644 0 :=
  advanceL (k := 8192) blk299 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk301 : V 9219937 616158 9219929 6 298229 297581 0 :=
  advanceL (k := 8192) blk300 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk302 : V 9250657 618101 9250649 6 299149 298527 0 :=
  advanceL (k := 8192) blk301 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk303 : V 9281377 620013 9281323 24 300083 299453 0 :=
  advanceL (k := 8192) blk302 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk304 : V 9312097 621928 9312089 22 301002 300374 0 :=
  advanceL (k := 8192) blk303 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk305 : V 9342817 623829 9342799 8 301937 301287 0 :=
  advanceL (k := 8192) blk304 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk306 : V 9373537 625767 9373531 8 302873 302225 0 :=
  advanceL (k := 8192) blk305 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk307 : V 9404257 627659 9404243 6 303822 303111 0 :=
  advanceL (k := 8192) blk306 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk308 : V 9434977 629547 9434969 18 304735 304022 0 :=
  advanceL (k := 8192) blk307 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk309 : V 9465697 631448 9465683 4 305663 304949 0 :=
  advanceL (k := 8192) blk308 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk310 : V 9496417 633363 9496411 38 306586 305874 0 :=
  advanceL (k := 8192) blk309 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk311 : V 9527137 635277 9527101 20 307522 306784 0 :=
  advanceL (k := 8192) blk310 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk312 : V 9557857 637192 9557851 8 308443 307720 0 :=
  advanceL (k := 8192) blk311 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk313 : V 9588577 639138 9588569 36 309387 308669 0 :=
  advanceL (k := 8192) blk312 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk314 : V 9619297 641033 9619289 52 310288 309602 0 :=
  advanceL (k := 8192) blk313 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk315 : V 9650017 642961 9649987 8 311229 310529 0 :=
  advanceL (k := 8192) blk314 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk316 : V 9680737 644878 9680689 26 312155 311458 0 :=
  advanceL (k := 8192) blk315 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk317 : V 9711457 646770 9711431 12 313078 312372 0 :=
  advanceL (k := 8192) blk316 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk318 : V 9742177 648681 9742171 8 314021 313287 0 :=
  advanceL (k := 8192) blk317 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk319 : V 9772897 650568 9772891 12 314932 314191 0 :=
  advanceL (k := 8192) blk318 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk320 : V 9803617 652491 9803603 6 315865 315130 0 :=
  advanceL (k := 8192) blk319 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk321 : V 9834337 654407 9834299 10 316797 316062 0 :=
  advanceL (k := 8192) blk320 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk322 : V 9865057 656282 9865033 12 317710 316951 0 :=
  advanceL (k := 8192) blk321 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk323 : V 9895777 658189 9895763 4 318631 317882 0 :=
  advanceL (k := 8192) blk322 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk324 : V 9926497 660059 9926491 2 319550 318789 0 :=
  advanceL (k := 8192) blk323 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk325 : V 9957217 661970 9957203 10 320472 319723 0 :=
  advanceL (k := 8192) blk324 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk326 : V 9987937 663841 9987931 38 321376 320647 0 :=
  advanceL (k := 8192) blk325 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk327 : V 10018657 665732 10018651 18 322304 321555 0 :=
  advanceL (k := 8192) blk326 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk328 : V 10049377 667664 10049359 2 323216 322509 0 :=
  advanceL (k := 8192) blk327 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk329 : V 10080097 669579 10080073 12 324136 323450 0 :=
  advanceL (k := 8192) blk328 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk330 : V 10110817 671484 10110797 6 325060 324374 0 :=
  advanceL (k := 8192) blk329 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk331 : V 10141537 673393 10141517 18 325973 325310 0 :=
  advanceL (k := 8192) blk330 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk332 : V 10172257 675282 10172221 2 326895 326220 0 :=
  advanceL (k := 8192) blk331 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk333 : V 10202977 677165 10202971 8 327797 327155 0 :=
  advanceL (k := 8192) blk332 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk334 : V 10233697 679068 10233667 6 328738 328067 0 :=
  advanceL (k := 8192) blk333 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk335 : V 10264417 680978 10264381 12 329676 328978 0 :=
  advanceL (k := 8192) blk334 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk336 : V 10295137 682883 10295123 10 330620 329888 0 :=
  advanceL (k := 8192) blk335 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk337 : V 10325857 684768 10325801 22 331522 330807 0 :=
  advanceL (k := 8192) blk336 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk338 : V 10356577 686667 10356551 24 332435 331740 0 :=
  advanceL (k := 8192) blk337 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk339 : V 10387297 688579 10387291 30 333362 332674 0 :=
  advanceL (k := 8192) blk338 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk340 : V 10418017 690503 10418003 10 334305 333598 0 :=
  advanceL (k := 8192) blk339 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk341 : V 10448737 692406 10448731 24 335234 334513 0 :=
  advanceL (k := 8192) blk340 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk342 : V 10479457 694327 10479437 18 336176 335444 0 :=
  advanceL (k := 8192) blk341 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk343 : V 10510177 696248 10510163 22 337128 336363 0 :=
  advanceL (k := 8192) blk342 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk344 : V 10540897 698121 10540889 6 338045 337265 0 :=
  advanceL (k := 8192) blk343 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk345 : V 10571617 700052 10571599 2 338978 338212 0 :=
  advanceL (k := 8192) blk344 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk346 : V 10602337 701927 10602283 26 339882 339119 0 :=
  advanceL (k := 8192) blk345 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk347 : V 10633057 703828 10633037 4 340800 340050 0 :=
  advanceL (k := 8192) blk346 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk348 : V 10663777 705735 10663753 6 341728 340965 0 :=
  advanceL (k := 8192) blk347 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk349 : V 10694497 707677 10694491 14 342657 341918 0 :=
  advanceL (k := 8192) blk348 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk350 : V 10725217 709590 10725191 12 343587 342843 0 :=
  advanceL (k := 8192) blk349 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk351 : V 10755937 711469 10755923 16 344490 343766 0 :=
  advanceL (k := 8192) blk350 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk352 : V 10786657 713336 10786627 24 345394 344674 0 :=
  advanceL (k := 8192) blk351 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk353 : V 10817377 715237 10817371 38 346297 345616 0 :=
  advanceL (k := 8192) blk352 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk354 : V 10848097 717138 10848077 28 347232 346521 0 :=
  advanceL (k := 8192) blk353 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk355 : V 10878817 719025 10878809 28 348146 347422 0 :=
  advanceL (k := 8192) blk354 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk356 : V 10909537 720926 10909523 4 349058 348359 0 :=
  advanceL (k := 8192) blk355 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk357 : V 10940257 722834 10940243 4 349984 349275 0 :=
  advanceL (k := 8192) blk356 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk358 : V 10970977 724740 10970969 12 350904 350206 0 :=
  advanceL (k := 8192) blk357 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk359 : V 11001697 726628 11001677 4 351806 351128 0 :=
  advanceL (k := 8192) blk358 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk360 : V 11032417 728494 11032409 12 352702 352042 0 :=
  advanceL (k := 8192) blk359 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk361 : V 11063137 730412 11063119 6 353648 352956 0 :=
  advanceL (k := 8192) blk360 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk362 : V 11093857 732329 11093851 12 354568 353898 0 :=
  advanceL (k := 8192) blk361 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk363 : V 11124577 734206 11124569 30 355507 354781 0 :=
  advanceL (k := 8192) blk362 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk364 : V 11155297 736086 11155289 10 356428 355693 0 :=
  advanceL (k := 8192) blk363 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk365 : V 11186017 738024 11185973 4 357364 356638 0 :=
  advanceL (k := 8192) blk364 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk366 : V 11216737 739898 11216731 2 358262 357541 0 :=
  advanceL (k := 8192) blk365 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk367 : V 11247457 741776 11247427 8 359170 358448 0 :=
  advanceL (k := 8192) blk366 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk368 : V 11278177 743648 11278159 12 360092 359345 0 :=
  advanceL (k := 8192) blk367 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk369 : V 11308897 745534 11308889 6 361014 360261 0 :=
  advanceL (k := 8192) blk368 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk370 : V 11339617 747432 11339593 24 361936 361159 0 :=
  advanceL (k := 8192) blk369 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk371 : V 11370337 749306 11370329 16 362861 362069 0 :=
  advanceL (k := 8192) blk370 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk372 : V 11401057 751196 11401051 14 363756 363002 0 :=
  advanceL (k := 8192) blk371 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk373 : V 11431777 753073 11431751 18 364680 363915 0 :=
  advanceL (k := 8192) blk372 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk374 : V 11462497 754983 11462447 4 365591 364849 0 :=
  advanceL (k := 8192) blk373 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk375 : V 11493217 756859 11493211 8 366520 365735 0 :=
  advanceL (k := 8192) blk374 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk376 : V 11523937 758743 11523931 14 367438 366645 0 :=
  advanceL (k := 8192) blk375 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk377 : V 11554657 760684 11554651 2 368381 367592 0 :=
  advanceL (k := 8192) blk376 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk378 : V 11585377 762572 11585369 28 369307 368504 0 :=
  advanceL (k := 8192) blk377 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk379 : V 11616097 764490 11616089 22 370237 369437 0 :=
  advanceL (k := 8192) blk378 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk380 : V 11646817 766347 11646799 26 371126 370349 0 :=
  advanceL (k := 8192) blk379 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk381 : V 11677537 768244 11677531 18 372041 371271 0 :=
  advanceL (k := 8192) blk380 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk382 : V 11708257 770137 11708239 6 372957 372178 0 :=
  advanceL (k := 8192) blk381 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk383 : V 11738977 772017 11738971 38 373858 373098 0 :=
  advanceL (k := 8192) blk382 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk384 : V 11769697 773898 11769691 48 374792 374001 0 :=
  advanceL (k := 8192) blk383 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk385 : V 11800417 775798 11800409 18 375699 374923 0 :=
  advanceL (k := 8192) blk384 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk386 : V 11831137 777682 11831123 6 376615 375825 0 :=
  advanceL (k := 8192) blk385 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk387 : V 11861857 779552 11861849 22 377528 376720 0 :=
  advanceL (k := 8192) blk386 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk388 : V 11892577 781445 11892563 6 378444 377638 0 :=
  advanceL (k := 8192) blk387 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk389 : V 11923297 783334 11923283 6 379369 378552 0 :=
  advanceL (k := 8192) blk388 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk390 : V 11954017 785255 11954011 12 380290 379490 0 :=
  advanceL (k := 8192) blk389 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk391 : V 11984737 787135 11984723 6 381201 380391 0 :=
  advanceL (k := 8192) blk390 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk392 : V 12015457 789003 12015439 6 382070 381321 0 :=
  advanceL (k := 8192) blk391 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk393 : V 12046177 790867 12046129 6 382961 382243 0 :=
  advanceL (k := 8192) blk392 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk394 : V 12076897 792773 12076891 20 383873 383177 0 :=
  advanceL (k := 8192) blk393 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk395 : V 12107617 794628 12107603 6 384793 384053 0 :=
  advanceL (k := 8192) blk394 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk396 : V 12138337 796515 12138317 6 385701 384964 0 :=
  advanceL (k := 8192) blk395 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk397 : V 12169057 798401 12169051 12 386610 385887 0 :=
  advanceL (k := 8192) blk396 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk398 : V 12199777 800267 12199757 18 387529 386776 0 :=
  advanceL (k := 8192) blk397 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk399 : V 12230497 802172 12230467 8 388437 387711 0 :=
  advanceL (k := 8192) blk398 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk400 : V 12261217 804044 12261211 24 389342 388629 0 :=
  advanceL (k := 8192) blk399 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk401 : V 12291937 805927 12291899 6 390262 389535 0 :=
  advanceL (k := 8192) blk400 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk402 : V 12322657 807853 12322649 6 391188 390479 0 :=
  advanceL (k := 8192) blk401 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk403 : V 12353377 809694 12353371 12 392082 391373 0 :=
  advanceL (k := 8192) blk402 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk404 : V 12384097 811633 12384061 12 392997 392326 0 :=
  advanceL (k := 8192) blk403 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk405 : V 12414817 813522 12414799 2 393926 393235 0 :=
  advanceL (k := 8192) blk404 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk406 : V 12445537 815400 12445529 28 394827 394138 0 :=
  advanceL (k := 8192) blk405 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk407 : V 12476257 817266 12476251 12 395714 395060 0 :=
  advanceL (k := 8192) blk406 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk408 : V 12506977 819105 12506969 22 396610 395955 0 :=
  advanceL (k := 8192) blk407 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk409 : V 12537697 820996 12537683 36 397537 396855 0 :=
  advanceL (k := 8192) blk408 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk410 : V 12568417 822859 12568399 6 398443 397757 0 :=
  advanceL (k := 8192) blk409 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk411 : V 12599137 824744 12599131 44 399354 398675 0 :=
  advanceL (k := 8192) blk410 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk412 : V 12629857 826645 12629843 10 400281 399592 0 :=
  advanceL (k := 8192) blk411 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk413 : V 12660577 828508 12660569 16 401195 400495 0 :=
  advanceL (k := 8192) blk412 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk414 : V 12691297 830398 12691291 44 402107 401408 0 :=
  advanceL (k := 8192) blk413 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk415 : V 12722017 832285 12722011 2 403024 402330 0 :=
  advanceL (k := 8192) blk414 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk416 : V 12752737 834188 12752723 12 403921 403279 0 :=
  advanceL (k := 8192) blk415 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk417 : V 12783457 836085 12783451 50 404827 404211 0 :=
  advanceL (k := 8192) blk416 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk418 : V 12814177 837956 12814171 2 405709 405138 0 :=
  advanceL (k := 8192) blk417 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk419 : V 12844897 839835 12844873 14 406630 406039 0 :=
  advanceL (k := 8192) blk418 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk420 : V 12875617 841731 12875557 8 407562 406949 0 :=
  advanceL (k := 8192) blk419 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk421 : V 12906337 843569 12906331 2 408466 407825 0 :=
  advanceL (k := 8192) blk420 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk422 : V 12937057 845421 12937033 6 409364 408711 0 :=
  advanceL (k := 8192) blk421 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk423 : V 12967777 847289 12967769 6 410282 409593 0 :=
  advanceL (k := 8192) blk422 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk424 : V 12998497 849152 12998483 12 411174 410508 0 :=
  advanceL (k := 8192) blk423 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk425 : V 13029217 851034 13029197 18 412102 411414 0 :=
  advanceL (k := 8192) blk424 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk426 : V 13059937 852882 13059931 8 412998 412319 0 :=
  advanceL (k := 8192) blk425 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk427 : V 13090657 854725 13090633 2 413892 413216 0 :=
  advanceL (k := 8192) blk426 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk428 : V 13121377 856579 13121371 30 414776 414127 0 :=
  advanceL (k := 8192) blk427 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk429 : V 13152097 858472 13152089 12 415666 415053 0 :=
  advanceL (k := 8192) blk428 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk430 : V 13182817 860334 13182739 68 416577 415949 0 :=
  advanceL (k := 8192) blk429 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk431 : V 13213537 862221 13213507 26 417496 416853 0 :=
  advanceL (k := 8192) blk430 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk432 : V 13244257 864086 13244243 10 418390 417781 0 :=
  advanceL (k := 8192) blk431 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk433 : V 13274977 865955 13274969 12 419309 418675 0 :=
  advanceL (k := 8192) blk432 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk434 : V 13305697 867829 13305673 2 420208 419582 0 :=
  advanceL (k := 8192) blk433 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk435 : V 13336417 869710 13336399 36 421116 420503 0 :=
  advanceL (k := 8192) blk434 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk436 : V 13367137 871595 13367119 26 422036 421427 0 :=
  advanceL (k := 8192) blk435 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk437 : V 13397857 873466 13397851 14 422938 422344 0 :=
  advanceL (k := 8192) blk436 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk438 : V 13428577 875314 13428563 4 423849 423229 0 :=
  advanceL (k := 8192) blk437 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk439 : V 13459297 877169 13459289 6 424750 424131 0 :=
  advanceL (k := 8192) blk438 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk440 : V 13490017 879021 13489963 42 425661 425021 0 :=
  advanceL (k := 8192) blk439 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk441 : V 13520737 880891 13520719 42 426586 425914 0 :=
  advanceL (k := 8192) blk440 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk442 : V 13551457 882751 13551451 2 427468 426828 0 :=
  advanceL (k := 8192) blk441 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk443 : V 13582177 884611 13582171 12 428359 427741 0 :=
  advanceL (k := 8192) blk442 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk444 : V 13612897 886520 13612889 22 429270 428685 0 :=
  advanceL (k := 8192) blk443 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk445 : V 13643617 888388 13643569 18 430171 429590 0 :=
  advanceL (k := 8192) blk444 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk446 : V 13674337 890292 13674313 14 431108 430506 0 :=
  advanceL (k := 8192) blk445 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk447 : V 13705057 892148 13705031 34 432010 431423 0 :=
  advanceL (k := 8192) blk446 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk448 : V 13735777 894004 13735751 4 432912 432306 0 :=
  advanceL (k := 8192) blk447 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk449 : V 13766497 895875 13766483 6 433836 433203 0 :=
  advanceL (k := 8192) blk448 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk450 : V 13797217 897777 13797193 12 434753 434121 0 :=
  advanceL (k := 8192) blk449 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk451 : V 13827937 899626 13827911 78 435654 435013 0 :=
  advanceL (k := 8192) blk450 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk452 : V 13858657 901517 13858633 2 436575 435932 0 :=
  advanceL (k := 8192) blk451 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk453 : V 13889377 903397 13889371 18 437493 436840 0 :=
  advanceL (k := 8192) blk452 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk454 : V 13920097 905299 13920061 18 438408 437779 0 :=
  advanceL (k := 8192) blk453 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk455 : V 13950817 907150 13950803 16 439323 438663 0 :=
  advanceL (k := 8192) blk454 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk456 : V 13981537 908967 13981519 18 440197 439550 0 :=
  advanceL (k := 8192) blk455 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk457 : V 14012257 910820 14012239 12 441097 440448 0 :=
  advanceL (k := 8192) blk456 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk458 : V 14042977 912686 14042971 24 441975 441372 0 :=
  advanceL (k := 8192) blk457 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk459 : V 14073697 914539 14073679 30 442859 442284 0 :=
  advanceL (k := 8192) blk458 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk460 : V 14104417 916410 14104399 2 443762 443200 0 :=
  advanceL (k := 8192) blk459 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk461 : V 14135137 918299 14135129 6 444659 444126 0 :=
  advanceL (k := 8192) blk460 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk462 : V 14165857 920154 14165843 4 445556 445034 0 :=
  advanceL (k := 8192) blk461 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk463 : V 14196577 921987 14196551 52 446452 445925 0 :=
  advanceL (k := 8192) blk462 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk464 : V 14227297 923853 14227261 8 447360 446833 0 :=
  advanceL (k := 8192) blk463 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk465 : V 14258017 925730 14258011 2 448260 447736 0 :=
  advanceL (k := 8192) blk464 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk466 : V 14288737 927619 14288723 4 449180 448637 0 :=
  advanceL (k := 8192) blk465 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk467 : V 14319457 929492 14319451 2 450079 449550 0 :=
  advanceL (k := 8192) blk466 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk468 : V 14350177 931341 14350169 6 450985 450445 0 :=
  advanceL (k := 8192) blk467 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk469 : V 14380897 933238 14380879 20 451910 451351 0 :=
  advanceL (k := 8192) blk468 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk470 : V 14411617 935134 14411609 40 452841 452255 0 :=
  advanceL (k := 8192) blk469 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk471 : V 14442337 936977 14442331 48 453713 453175 0 :=
  advanceL (k := 8192) blk470 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk472 : V 14473057 938833 14473051 18 454586 454094 0 :=
  advanceL (k := 8192) blk471 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk473 : V 14503777 940691 14503763 4 455491 454987 0 :=
  advanceL (k := 8192) blk472 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk474 : V 14534497 942548 14534491 2 456376 455897 0 :=
  advanceL (k := 8192) blk473 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk475 : V 14565217 944411 14565193 12 457282 456790 0 :=
  advanceL (k := 8192) blk474 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk476 : V 14595937 946288 14595929 6 458199 457694 0 :=
  advanceL (k := 8192) blk475 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk477 : V 14626657 948111 14626621 12 459103 458566 0 :=
  advanceL (k := 8192) blk476 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk478 : V 14657377 949971 14657369 16 460015 459464 0 :=
  advanceL (k := 8192) blk477 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk479 : V 14688097 951853 14688073 14 460917 460398 0 :=
  advanceL (k := 8192) blk478 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk480 : V 14718817 953703 14718811 12 461798 461306 0 :=
  advanceL (k := 8192) blk479 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk481 : V 14749537 955565 14749531 12 462695 462215 0 :=
  advanceL (k := 8192) blk480 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk482 : V 14780257 957468 14780251 8 463607 463141 0 :=
  advanceL (k := 8192) blk481 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk483 : V 14810977 959319 14810951 28 464511 464041 0 :=
  advanceL (k := 8192) blk482 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk484 : V 14841697 961195 14841691 2 465433 464941 0 :=
  advanceL (k := 8192) blk483 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk485 : V 14872417 963048 14872391 12 466303 465857 0 :=
  advanceL (k := 8192) blk484 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk486 : V 14903137 964885 14903117 6 467167 466776 0 :=
  advanceL (k := 8192) blk485 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk487 : V 14933857 966717 14933843 24 468022 467686 0 :=
  advanceL (k := 8192) blk486 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk488 : V 14964577 968571 14964563 6 468949 468572 0 :=
  advanceL (k := 8192) blk487 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk489 : V 14995297 970431 14995283 10 469850 469485 0 :=
  advanceL (k := 8192) blk488 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk490 : V 15026017 972281 15025993 2 470742 470399 0 :=
  advanceL (k := 8192) blk489 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk491 : V 15056737 974148 15056707 26 471634 471315 0 :=
  advanceL (k := 8192) blk490 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk492 : V 15087457 975990 15087451 18 472521 472215 0 :=
  advanceL (k := 8192) blk491 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk493 : V 15118177 977843 15118141 8 473423 473112 0 :=
  advanceL (k := 8192) blk492 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk494 : V 15148897 979692 15148891 8 474311 474028 0 :=
  advanceL (k := 8192) blk493 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk495 : V 15179617 981571 15179603 22 475187 474963 0 :=
  advanceL (k := 8192) blk494 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk496 : V 15210337 983393 15210277 8 476074 475841 0 :=
  advanceL (k := 8192) blk495 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk497 : V 15241057 985260 15240997 20 476995 476727 0 :=
  advanceL (k := 8192) blk496 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk498 : V 15271777 987140 15271771 2 477886 477657 0 :=
  advanceL (k := 8192) blk497 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk499 : V 15302497 989002 15302447 36 478824 478536 0 :=
  advanceL (k := 8192) blk498 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk500 : V 15333217 990852 15333211 18 479728 479419 0 :=
  advanceL (k := 8192) blk499 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk501 : V 15363937 992731 15363923 24 480653 480322 0 :=
  advanceL (k := 8192) blk500 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk502 : V 15394657 994524 15394619 12 481530 481187 0 :=
  advanceL (k := 8192) blk501 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk503 : V 15425377 996364 15425357 18 482445 482056 0 :=
  advanceL (k := 8192) blk502 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk504 : V 15456097 998202 15456083 4 483323 482952 0 :=
  advanceL (k := 8192) blk503 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk505 : V 15478591 999567 15478583 12 483967 483630 0 :=
  advanceL (k := 5999) blk504 (by decide) (by decide) (by decide) (by decide +kernel)
lemma blk506 : V 15487031 1000074 15487019 12 484222 483872 0 :=
  advanceL (k := 2250) blk505 (by decide) (by decide) (by decide) (by decide +kernel)

end OMA.TugScan

theorem OMA.solution : OMA.R_OeisA92243_conjecture3_R1.H1 := by
  intro n hn
  exact OMA.TugScan.blk506.2.2.2.2.2 rfl n (by omega)
