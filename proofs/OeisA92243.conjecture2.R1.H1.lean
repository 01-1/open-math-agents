import OMAReductions.R_OeisA92243_conjecture2_R1

/-! Kernel certificate for the finite prime-gap score lower bound. The prime
test, counting invariant, and blocked scan are adapted from open-math-agents
PR 1002 (OeisA92243.conjecture1). Each transition additionally certifies a
lower bound for all earlier scores. Block equalities are checked by Lean. -/

open OeisA92243

namespace OMA.PrimeGapBound

structure State where
  index : ℕ
  last : ℕ
  gap : ℕ
  score : ℤ
  low : ℤ
  deriving DecidableEq

def next (s : State) (p : ℕ) : State :=
  let gap := p - s.last
  let score := s.score + ((gap : ℤ) - s.gap).sign
  ⟨s.index + 1, p, gap, score, min s.low score⟩

def Valid (b : ℕ) (s : State) : Prop :=
  2 ≤ s.index ∧ Nat.count Nat.Prime b = s.index + 1 ∧
  Nat.nth Nat.Prime s.index = s.last ∧ OeisA92243.primeGap s.index = s.gap ∧
  a s.index = s.score ∧ ∀ i ≤ s.index, s.low ≤ a i

lemma score_succ {i : ℕ} (hi : 2 ≤ i) :
    a (i + 1) = a i + ((OeisA92243.primeGap (i + 1) : ℤ) - OeisA92243.primeGap i).sign := by
  simp only [a, if_neg (show ¬ i + 1 ≤ 1 by omega), if_neg (show ¬ i ≤ 1 by omega)]
  exact Finset.sum_Icc_succ_top (by omega : 2 ≤ i + 1) _

lemma valid_next {b : ℕ} {s : State} (hs : Valid b s) (hp : b.Prime) :
    Valid (b+1) (next s b) := by
  obtain ⟨hi, hc, hl, hg, ha, hlow⟩ := hs
  have hn : Nat.nth Nat.Prime (s.index + 1) = b := hc ▸ Nat.nth_count hp
  have hgap : OeisA92243.primeGap (s.index + 1) = b - s.last := by
    simp [OeisA92243.primeGap, hn, hl]
  have hscore : a (s.index + 1) = (next s b).score := by
    simp [next, score_succ hi, hgap, hg, ha]
  refine ⟨by dsimp [next]; omega, by simp [next, Nat.count_succ, hc, hp],
    hn, hgap, hscore, ?_⟩
  intro i hit
  change i ≤ s.index + 1 at hit
  by_cases hprev : i ≤ s.index
  · exact (min_le_left _ _).trans (hlow i hprev)
  · have heq : i = s.index + 1 := by omega
    rw [heq, hscore]
    exact min_le_right _ _

lemma valid_skip {b : ℕ} {s : State} (hs : Valid b s) (hp : ¬ b.Prime) :
    Valid (b+1) s :=
  ⟨hs.1, by simpa only [Nat.count_succ, if_neg hp, add_zero] using hs.2.1,
    hs.2.2⟩


def sieveProduct : ℕ := 15755958170339251237682269501456785567251733471024542192281898999266848843532920047474709153803917497719979339903503937661041243560808576256186281835388304088065670253823514601981653941623529426491993687627265295046851393746468252086561529803037955511820278753433791909642274876478636634065954061830706537456027721589133618426199766700326185499374855757000227901413343346083764570026039403244243782217275248156388289438419163186465171774269138711030977042446021471960583824648203097026507821064029643217959059006838130355130925970012192366926776308774753788344150636183666203541366690508329289675938371095450608365809243379167507970852915029373197567126452639991216756444304923455882253106100512035927956851586695775610857937084012094844324576651792820946837901044835557391299955813666909771913420730504053218043048547763299854849164382806186548075447588353160033552333909755257908044537182626525979732429939912218295308527679452335466921433784311738094238940465666102821387860609581261440202489535614205962695822741692465459139037311273075064163462465494071248842000397473209448808522216128160965311907703254473010554962866739555320018567185450536960949076888184721350068779648100563100030627618363632830720430456265041782576087514091548013441020562256224935839887141620815858072028696203398786255413270364100254260576038187145805256164500133198373637180041794313241272273998386411306305511154972588676060466214754763105245549784223274066209059719317019335485492471303437903175767115145622373106437540929681723024614265592960928269585043716673716715989713447044476511127316962524817775121836575535276220100412049395927767976252573839687454224607704278689099394752000295168838795484790

set_option maxRecDepth 16384 in
lemma product_dvd_fact : sieveProduct ∣ Nat.factorial 3940 :=
  Nat.dvd_of_mod_eq_zero (by rfl)

set_option maxRecDepth 16384 in
lemma small_divisors : ((List.range 3940).all fun i => sieveProduct ^ 12 % (i+1) == 0) = true := by
  decide +kernel

lemma divides_sieve {q : ℕ} (hq : q.Prime) (hle : q ≤ 3940) : q ∣ sieveProduct := by
  have hem : q-1 ∈ List.range 3940 := List.mem_range.mpr (by have := hq.two_le; omega)
  have h := List.all_eq_true.mp small_divisors (q-1) hem
  apply hq.dvd_of_dvd_pow (n := 12)
  apply Nat.dvd_of_mod_eq_zero
  simpa [Nat.sub_add_cancel hq.one_le] using h

def smallTest (n : ℕ) : Bool :=
  if n ≤ 63 then decide n.Prime else Nat.gcd n 1982608315404440064116146708361898137544773690227268628106279599612729753600000000000000 == 1

lemma small_spec (n : ℕ) (hle : n ≤ 3940) : smallTest n = true ↔ n.Prime := by
  unfold smallTest
  split_ifs with h
  · simp
  have hf : Nat.factorial 63 = 1982608315404440064116146708361898137544773690227268628106279599612729753600000000000000 := by rfl
  rw [← hf, beq_iff_eq]
  change n.Coprime (Nat.factorial 63) ↔ n.Prime
  constructor
  · intro hc
    by_contra hnp
    have hm := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hmin := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
    nlinarith
  · intro hp
    exact hp.coprime_factorial_of_lt (by omega)

def test (n : ℕ) : Bool :=
  if n ≤ 3940 then smallTest n else
    n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && Nat.gcd n sieveProduct == 1

lemma test_spec (n : ℕ) (hn : n < 15485868) : test n = true ↔ n.Prime := by
  unfold test
  split_ifs with hsmall
  · exact small_spec n hsmall
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · intro h
    by_contra hnp
    have hfac := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hbound : n.minFac ≤ 3940 := by nlinarith
    have bad := Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd n)
      (divides_sieve hp hbound)
    exact bad h.2
  · intro hp
    have hm (q : ℕ) (hq : q.Prime) (hle : q ≤ 3940) : n % q ≠ 0 := by
      intro h
      exact (hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h)).elim
        hq.ne_one (by omega)
    exact ⟨⟨⟨hm 2 (by decide) (by decide), hm 3 (by decide) (by decide)⟩,
      hm 5 (by decide) (by decide)⟩, by
      exact hp.coprime_iff_not_dvd.mpr fun hd => hsmall (hp.dvd_factorial.mp (hd.trans product_dvd_fact))⟩

lemma initial : Valid 6 ⟨2,5,2,1,0⟩ := by
  refine ⟨by decide, by decide +kernel, Nat.nth_prime_two_eq_five, ?_, OeisA92243.a_2, ?_⟩
  · simp [OeisA92243.primeGap, Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three]
  · intro i hi
    change i ≤ 2 at hi
    change (0 : ℤ) ≤ a i
    interval_cases i <;> norm_num [OeisA92243.a_0, OeisA92243.a_1, OeisA92243.a_2]

def scanOdd : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℤ → State
  | 0, _, i, last, gap, score, low => ⟨i, last, gap, score, low⟩
  | k+1, b, i, last, gap, score, low =>
    if test b then
      let newGap := b-last
      let newScore := score + ((newGap : ℤ) - gap).sign
      scanOdd k (b+2) (i+1) b newGap newScore (min low newScore)
    else scanOdd k (b+2) i last gap score low

lemma odd_valid (k b : ℕ) (s : State) (hs : Valid b s) (hodd : Odd b)
    (hlo : 5 ≤ b) (hbound : b+2*k ≤ 15485869) :
    Valid (b+2*k) (scanOdd k b s.index s.last s.gap s.score s.low) := by
  induction k generalizing b s with
  | zero => simpa [scanOdd] using hs
  | succ k ih =>
    obtain ⟨j, hj⟩ := hodd
    have heven : ¬ (b+1).Prime := by
      intro hp
      obtain ⟨z, hz⟩ := hp.odd_of_ne_two (by omega)
      omega
    have hn : Odd (b+2) := ⟨j+1, by omega⟩
    have he : b+2*(k+1) = b+2+2*k := by omega
    have hlt : b < 15485868 := by omega
    rw [he]
    by_cases hp : b.Prime
    · simpa only [scanOdd, (test_spec b hlt).mpr hp, if_true, next] using
        ih (b+2) (next s b) (valid_skip (valid_next hs hp) heven) hn (by omega) (by omega)
    · have hno : test b = false := Bool.eq_false_iff.mpr (mt (test_spec b hlt).mp hp)
      simpa only [scanOdd, hno, Bool.false_eq_true, if_false] using
        ih (b+2) s (valid_skip (valid_skip hs hp) heven) hn (by omega) (by omega)

lemma odd_advance {b k : ℕ} {s t : State} (hs : Valid b s)
    (ho : Odd b) (hl : 5 ≤ b) (hb : b + 2*k ≤ 15485869)
    (hscan : scanOdd k b s.index s.last s.gap s.score s.low = t) : Valid (b+2*k) t :=
  hscan ▸ odd_valid k b s hs ho hl hb


lemma block0 : Valid 7 ⟨2, 5, 2, 1, 0⟩ := valid_skip initial (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block1 : Valid 16391 ⟨1899, 16381, 12, 35, 0⟩ :=
  odd_advance (k := 8192) block0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block2 : Valid 32775 ⟨3512, 32771, 22, 37, 0⟩ :=
  odd_advance (k := 8192) block1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block3 : Valid 49159 ⟨5051, 49157, 18, 32, 0⟩ :=
  odd_advance (k := 8192) block2 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block4 : Valid 65543 ⟨6543, 65539, 2, 38, 0⟩ :=
  odd_advance (k := 8192) block3 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block5 : Valid 81927 ⟨8008, 81919, 18, 53, 0⟩ :=
  odd_advance (k := 8192) block4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block6 : Valid 98311 ⟨9438, 98299, 2, 66, 0⟩ :=
  odd_advance (k := 8192) block5 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block7 : Valid 114695 ⟨10847, 114691, 2, 51, 0⟩ :=
  odd_advance (k := 8192) block6 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block8 : Valid 131079 ⟨12250, 131071, 8, 68, 0⟩ :=
  odd_advance (k := 8192) block7 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block9 : Valid 147463 ⟨13631, 147457, 6, 69, 0⟩ :=
  odd_advance (k := 8192) block8 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block10 : Valid 163847 ⟨14999, 163841, 22, 83, 0⟩ :=
  odd_advance (k := 8192) block9 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block11 : Valid 180231 ⟨16356, 180221, 10, 54, 0⟩ :=
  odd_advance (k := 8192) block10 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block12 : Valid 196615 ⟨17704, 196613, 16, 61, 0⟩ :=
  odd_advance (k := 8192) block11 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block13 : Valid 212999 ⟨19044, 212987, 6, 47, 0⟩ :=
  odd_advance (k := 8192) block12 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block14 : Valid 229383 ⟨20378, 229373, 22, 49, 0⟩ :=
  odd_advance (k := 8192) block13 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block15 : Valid 245767 ⟨21694, 245759, 6, 39, 0⟩ :=
  odd_advance (k := 8192) block14 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block16 : Valid 262151 ⟨23000, 262147, 8, 54, 0⟩ :=
  odd_advance (k := 8192) block15 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block17 : Valid 278535 ⟨24317, 278503, 2, 13, 0⟩ :=
  odd_advance (k := 8192) block16 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block18 : Valid 294919 ⟨25606, 294911, 18, 37, 0⟩ :=
  odd_advance (k := 8192) block17 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block19 : Valid 311303 ⟨26899, 311299, 6, 39, 0⟩ :=
  odd_advance (k := 8192) block18 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block20 : Valid 327687 ⟨28222, 327673, 6, 42, 0⟩ :=
  odd_advance (k := 8192) block19 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block21 : Valid 344071 ⟨29503, 344053, 14, 33, 0⟩ :=
  odd_advance (k := 8192) block20 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block22 : Valid 360455 ⟨30788, 360439, 18, 27, 0⟩ :=
  odd_advance (k := 8192) block21 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block23 : Valid 376839 ⟨32055, 376837, 14, 57, 0⟩ :=
  odd_advance (k := 8192) block22 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block24 : Valid 393223 ⟨33334, 393209, 6, 26, 0⟩ :=
  odd_advance (k := 8192) block23 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block25 : Valid 409607 ⟨34578, 409597, 8, 28, 0⟩ :=
  odd_advance (k := 8192) block24 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block26 : Valid 425991 ⟨35852, 425989, 2, 25, 0⟩ :=
  odd_advance (k := 8192) block25 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block27 : Valid 442375 ⟨37125, 442367, 4, 29, 0⟩ :=
  odd_advance (k := 8192) block26 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block28 : Valid 458759 ⟨38367, 458747, 18, 33, 0⟩ :=
  odd_advance (k := 8192) block27 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block29 : Valid 475143 ⟨39627, 475141, 32, 18, 0⟩ :=
  odd_advance (k := 8192) block28 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block30 : Valid 491527 ⟨40882, 491503, 2, 17, 0⟩ :=
  odd_advance (k := 8192) block29 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block31 : Valid 507911 ⟨42132, 507907, 6, -1, -15⟩ :=
  odd_advance (k := 8192) block30 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block32 : Valid 524295 ⟨43389, 524287, 18, 5, -15⟩ :=
  odd_advance (k := 8192) block31 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block33 : Valid 540679 ⟨44622, 540677, 48, 21, -15⟩ :=
  odd_advance (k := 8192) block32 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block34 : Valid 557063 ⟨45859, 557059, 2, 33, -15⟩ :=
  odd_advance (k := 8192) block33 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block35 : Valid 573447 ⟨47087, 573437, 28, 29, -15⟩ :=
  odd_advance (k := 8192) block34 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block36 : Valid 589831 ⟨48340, 589829, 18, 58, -15⟩ :=
  odd_advance (k := 8192) block35 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block37 : Valid 606215 ⟨49568, 606181, 8, 51, -15⟩ :=
  odd_advance (k := 8192) block36 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block38 : Valid 622599 ⟨50804, 622577, 6, 71, -15⟩ :=
  odd_advance (k := 8192) block37 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block39 : Valid 638983 ⟨51999, 638977, 6, 40, -15⟩ :=
  odd_advance (k := 8192) block38 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block40 : Valid 655367 ⟨53227, 655357, 6, 38, -15⟩ :=
  odd_advance (k := 8192) block39 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block41 : Valid 671751 ⟨54438, 671743, 14, 49, -15⟩ :=
  odd_advance (k := 8192) block40 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block42 : Valid 688135 ⟨55672, 688133, 22, 41, -15⟩ :=
  odd_advance (k := 8192) block41 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block43 : Valid 704519 ⟨56883, 704507, 30, 58, -15⟩ :=
  odd_advance (k := 8192) block42 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block44 : Valid 720903 ⟨58097, 720901, 2, 66, -15⟩ :=
  odd_advance (k := 8192) block43 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block45 : Valid 737287 ⟨59323, 737281, 2, 53, -15⟩ :=
  odd_advance (k := 8192) block44 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block46 : Valid 753671 ⟨60508, 753659, 12, 12, -15⟩ :=
  odd_advance (k := 8192) block45 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block47 : Valid 770055 ⟨61737, 770053, 6, 20, -15⟩ :=
  odd_advance (k := 8192) block46 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block48 : Valid 786439 ⟨62946, 786433, 2, 42, -15⟩ :=
  odd_advance (k := 8192) block47 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block49 : Valid 802823 ⟨64161, 802811, 12, 60, -15⟩ :=
  odd_advance (k := 8192) block48 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block50 : Valid 819207 ⟨65347, 819187, 14, 53, -15⟩ :=
  odd_advance (k := 8192) block49 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block51 : Valid 835591 ⟨66569, 835559, 6, 44, -15⟩ :=
  odd_advance (k := 8192) block50 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block52 : Valid 851975 ⟨67763, 851971, 14, 46, -15⟩ :=
  odd_advance (k := 8192) block51 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block53 : Valid 868359 ⟨68969, 868349, 12, 66, -15⟩ :=
  odd_advance (k := 8192) block52 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block54 : Valid 884743 ⟨70168, 884717, 18, 71, -15⟩ :=
  odd_advance (k := 8192) block53 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block55 : Valid 901127 ⟨71356, 901111, 14, 82, -15⟩ :=
  odd_advance (k := 8192) block54 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block56 : Valid 917511 ⟨72546, 917503, 32, 86, -15⟩ :=
  odd_advance (k := 8192) block55 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block57 : Valid 933895 ⟨73747, 933893, 10, 64, -15⟩ :=
  odd_advance (k := 8192) block56 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block58 : Valid 950279 ⟨74927, 950269, 18, 66, -15⟩ :=
  odd_advance (k := 8192) block57 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block59 : Valid 966663 ⟨76115, 966661, 2, 47, -15⟩ :=
  odd_advance (k := 8192) block58 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block60 : Valid 983047 ⟨77278, 982981, 8, 73, -15⟩ :=
  odd_advance (k := 8192) block59 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block61 : Valid 999431 ⟨78459, 999389, 12, 55, -15⟩ :=
  odd_advance (k := 8192) block60 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block62 : Valid 1015815 ⟨79667, 1015813, 44, 69, -15⟩ :=
  odd_advance (k := 8192) block61 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block63 : Valid 1032199 ⟨80844, 1032193, 2, 87, -15⟩ :=
  odd_advance (k := 8192) block62 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block64 : Valid 1048583 ⟨82024, 1048573, 2, 92, -15⟩ :=
  odd_advance (k := 8192) block63 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block65 : Valid 1064967 ⟨83183, 1064957, 4, 81, -15⟩ :=
  odd_advance (k := 8192) block64 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block66 : Valid 1081351 ⟨84378, 1081337, 6, 118, -15⟩ :=
  odd_advance (k := 8192) block65 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block67 : Valid 1097735 ⟨85557, 1097729, 12, 122, -15⟩ :=
  odd_advance (k := 8192) block66 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block68 : Valid 1114119 ⟨86756, 1114117, 6, 165, -15⟩ :=
  odd_advance (k := 8192) block67 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block69 : Valid 1130503 ⟨87918, 1130501, 4, 144, -15⟩ :=
  odd_advance (k := 8192) block68 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block70 : Valid 1146887 ⟨89082, 1146881, 4, 145, -15⟩ :=
  odd_advance (k := 8192) block69 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block71 : Valid 1163271 ⟨90287, 1163263, 6, 134, -15⟩ :=
  odd_advance (k := 8192) block70 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block72 : Valid 1179655 ⟨91465, 1179649, 8, 152, -15⟩ :=
  odd_advance (k := 8192) block71 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block73 : Valid 1196039 ⟨92654, 1196033, 4, 118, -15⟩ :=
  odd_advance (k := 8192) block72 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block74 : Valid 1212423 ⟨93793, 1212401, 4, 101, -15⟩ :=
  odd_advance (k := 8192) block73 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block75 : Valid 1228807 ⟨94963, 1228789, 6, 103, -15⟩ :=
  odd_advance (k := 8192) block74 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block76 : Valid 1245191 ⟨96113, 1245187, 18, 126, -15⟩ :=
  odd_advance (k := 8192) block75 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block77 : Valid 1261575 ⟨97291, 1261571, 4, 152, -15⟩ :=
  odd_advance (k := 8192) block76 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block78 : Valid 1277959 ⟨98460, 1277957, 46, 126, -15⟩ :=
  odd_advance (k := 8192) block77 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block79 : Valid 1294343 ⟨99627, 1294339, 30, 137, -15⟩ :=
  odd_advance (k := 8192) block78 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block80 : Valid 1310727 ⟨100786, 1310723, 4, 134, -15⟩ :=
  odd_advance (k := 8192) block79 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block81 : Valid 1327111 ⟨101952, 1327099, 8, 146, -15⟩ :=
  odd_advance (k := 8192) block80 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block82 : Valid 1343495 ⟨103109, 1343491, 12, 99, -15⟩ :=
  odd_advance (k := 8192) block81 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block83 : Valid 1359879 ⟨104247, 1359871, 12, 130, -15⟩ :=
  odd_advance (k := 8192) block82 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block84 : Valid 1376263 ⟨105407, 1376257, 20, 115, -15⟩ :=
  odd_advance (k := 8192) block83 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block85 : Valid 1392647 ⟨106564, 1392631, 12, 117, -15⟩ :=
  odd_advance (k := 8192) block84 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block86 : Valid 1409031 ⟨107738, 1409027, 10, 128, -15⟩ :=
  odd_advance (k := 8192) block85 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block87 : Valid 1425415 ⟨108869, 1425371, 4, 121, -15⟩ :=
  odd_advance (k := 8192) block86 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block88 : Valid 1441799 ⟨110055, 1441771, 14, 127, -15⟩ :=
  odd_advance (k := 8192) block87 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block89 : Valid 1458183 ⟨111213, 1458179, 10, 123, -15⟩ :=
  odd_advance (k := 8192) block88 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block90 : Valid 1474567 ⟨112362, 1474559, 10, 118, -15⟩ :=
  odd_advance (k := 8192) block89 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block91 : Valid 1490951 ⟨113527, 1490941, 8, 107, -15⟩ :=
  odd_advance (k := 8192) block90 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block92 : Valid 1507335 ⟨114699, 1507321, 20, 96, -15⟩ :=
  odd_advance (k := 8192) block91 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block93 : Valid 1523719 ⟨115841, 1523707, 6, 82, -15⟩ :=
  odd_advance (k := 8192) block92 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block94 : Valid 1540103 ⟨116972, 1540087, 8, 76, -15⟩ :=
  odd_advance (k := 8192) block93 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block95 : Valid 1556487 ⟨118119, 1556473, 20, 65, -15⟩ :=
  odd_advance (k := 8192) block94 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block96 : Valid 1572871 ⟨119268, 1572869, 16, 58, -15⟩ :=
  odd_advance (k := 8192) block95 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block97 : Valid 1589255 ⟨120391, 1589251, 2, 35, -15⟩ :=
  odd_advance (k := 8192) block96 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block98 : Valid 1605639 ⟨121549, 1605631, 2, -7, -15⟩ :=
  odd_advance (k := 8192) block97 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block99 : Valid 1622023 ⟨122681, 1622009, 16, -18, -36⟩ :=
  odd_advance (k := 8192) block98 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block100 : Valid 1638407 ⟨123840, 1638353, 4, -20, -36⟩ :=
  odd_advance (k := 8192) block99 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block101 : Valid 1654791 ⟨124973, 1654789, 2, -14, -36⟩ :=
  odd_advance (k := 8192) block100 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block102 : Valid 1671175 ⟨126128, 1671161, 22, -14, -36⟩ :=
  odd_advance (k := 8192) block101 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block103 : Valid 1687559 ⟨127264, 1687549, 18, -1, -36⟩ :=
  odd_advance (k := 8192) block102 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block104 : Valid 1703943 ⟨128413, 1703941, 38, 2, -36⟩ :=
  odd_advance (k := 8192) block103 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block105 : Valid 1720327 ⟨129549, 1720321, 14, -31, -36⟩ :=
  odd_advance (k := 8192) block104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block106 : Valid 1736711 ⟨130665, 1736701, 12, -32, -43⟩ :=
  odd_advance (k := 8192) block105 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block107 : Valid 1753095 ⟨131836, 1753093, 24, -33, -44⟩ :=
  odd_advance (k := 8192) block106 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block108 : Valid 1769479 ⟨132937, 1769473, 32, -61, -63⟩ :=
  odd_advance (k := 8192) block107 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block109 : Valid 1785863 ⟨134085, 1785857, 4, -47, -70⟩ :=
  odd_advance (k := 8192) block108 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block110 : Valid 1802247 ⟨135226, 1802239, 8, -67, -70⟩ :=
  odd_advance (k := 8192) block109 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block111 : Valid 1818631 ⟨136360, 1818617, 6, -71, -77⟩ :=
  odd_advance (k := 8192) block110 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block112 : Valid 1835015 ⟨137523, 1835003, 4, -62, -77⟩ :=
  odd_advance (k := 8192) block111 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block113 : Valid 1851399 ⟨138629, 1851391, 18, -72, -89⟩ :=
  odd_advance (k := 8192) block112 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block114 : Valid 1867783 ⟨139801, 1867771, 2, -93, -96⟩ :=
  odd_advance (k := 8192) block113 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block115 : Valid 1884167 ⟨140929, 1884133, 12, -91, -99⟩ :=
  odd_advance (k := 8192) block114 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block116 : Valid 1900551 ⟨142070, 1900543, 2, -57, -99⟩ :=
  odd_advance (k := 8192) block115 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block117 : Valid 1916935 ⟨143209, 1916921, 4, -59, -99⟩ :=
  odd_advance (k := 8192) block116 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block118 : Valid 1933319 ⟨144347, 1933301, 12, -64, -99⟩ :=
  odd_advance (k := 8192) block117 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block119 : Valid 1949703 ⟨145480, 1949657, 18, -104, -110⟩ :=
  odd_advance (k := 8192) block118 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block120 : Valid 1966087 ⟨146604, 1966079, 30, -92, -110⟩ :=
  odd_advance (k := 8192) block119 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block121 : Valid 1982471 ⟨147705, 1982467, 20, -66, -110⟩ :=
  odd_advance (k := 8192) block120 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block122 : Valid 1998855 ⟨148857, 1998839, 12, -80, -110⟩ :=
  odd_advance (k := 8192) block121 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block123 : Valid 2015239 ⟨150004, 2015213, 10, -81, -110⟩ :=
  odd_advance (k := 8192) block122 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block124 : Valid 2031623 ⟨151127, 2031611, 12, -78, -110⟩ :=
  odd_advance (k := 8192) block123 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block125 : Valid 2048007 ⟨152252, 2048003, 10, -105, -110⟩ :=
  odd_advance (k := 8192) block124 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block126 : Valid 2064391 ⟨153384, 2064389, 10, -113, -116⟩ :=
  odd_advance (k := 8192) block125 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block127 : Valid 2080775 ⟨154498, 2080763, 4, -90, -117⟩ :=
  odd_advance (k := 8192) block126 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block128 : Valid 2097159 ⟨155610, 2097143, 10, -121, -128⟩ :=
  odd_advance (k := 8192) block127 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block129 : Valid 2113543 ⟨156741, 2113523, 10, -140, -155⟩ :=
  odd_advance (k := 8192) block128 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block130 : Valid 2129927 ⟨157879, 2129903, 12, -132, -155⟩ :=
  odd_advance (k := 8192) block129 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block131 : Valid 2146311 ⟨159005, 2146307, 4, -111, -155⟩ :=
  odd_advance (k := 8192) block130 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block132 : Valid 2162695 ⟨160143, 2162681, 18, -143, -155⟩ :=
  odd_advance (k := 8192) block131 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block133 : Valid 2179079 ⟨161260, 2179063, 14, -141, -164⟩ :=
  odd_advance (k := 8192) block132 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block134 : Valid 2195463 ⟨162373, 2195461, 18, -117, -164⟩ :=
  odd_advance (k := 8192) block133 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block135 : Valid 2211847 ⟨163487, 2211821, 4, -102, -164⟩ :=
  odd_advance (k := 8192) block134 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block136 : Valid 2228231 ⟨164597, 2228221, 12, -121, -164⟩ :=
  odd_advance (k := 8192) block135 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block137 : Valid 2244615 ⟨165704, 2244611, 22, -141, -164⟩ :=
  odd_advance (k := 8192) block136 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block138 : Valid 2260999 ⟨166848, 2260967, 6, -155, -164⟩ :=
  odd_advance (k := 8192) block137 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block139 : Valid 2277383 ⟨167986, 2277377, 10, -171, -183⟩ :=
  odd_advance (k := 8192) block138 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block140 : Valid 2293767 ⟨169083, 2293757, 6, -169, -183⟩ :=
  odd_advance (k := 8192) block139 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block141 : Valid 2310151 ⟨170207, 2310137, 30, -164, -183⟩ :=
  odd_advance (k := 8192) block140 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block142 : Valid 2326535 ⟨171291, 2326517, 10, -133, -183⟩ :=
  odd_advance (k := 8192) block141 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block143 : Valid 2342919 ⟨172409, 2342869, 30, -113, -183⟩ :=
  odd_advance (k := 8192) block142 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block144 : Valid 2359303 ⟨173513, 2359267, 6, -143, -183⟩ :=
  odd_advance (k := 8192) block143 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block145 : Valid 2375687 ⟨174620, 2375671, 30, -145, -183⟩ :=
  odd_advance (k := 8192) block144 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block146 : Valid 2392071 ⟨175761, 2392067, 10, -134, -183⟩ :=
  odd_advance (k := 8192) block145 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block147 : Valid 2408455 ⟨176860, 2408437, 6, -137, -183⟩ :=
  odd_advance (k := 8192) block146 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block148 : Valid 2424839 ⟨177974, 2424833, 6, -129, -183⟩ :=
  odd_advance (k := 8192) block147 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block149 : Valid 2441223 ⟨179082, 2441221, 12, -150, -183⟩ :=
  odd_advance (k := 8192) block148 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block150 : Valid 2457607 ⟨180196, 2457569, 6, -137, -183⟩ :=
  odd_advance (k := 8192) block149 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block151 : Valid 2473991 ⟨181310, 2473979, 12, -157, -183⟩ :=
  odd_advance (k := 8192) block150 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block152 : Valid 2490375 ⟨182419, 2490337, 8, -191, -193⟩ :=
  odd_advance (k := 8192) block151 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block153 : Valid 2506759 ⟨183535, 2506729, 6, -232, -234⟩ :=
  odd_advance (k := 8192) block152 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block154 : Valid 2523143 ⟨184634, 2523139, 6, -239, -251⟩ :=
  odd_advance (k := 8192) block153 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block155 : Valid 2539527 ⟨185765, 2539519, 6, -242, -251⟩ :=
  odd_advance (k := 8192) block154 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block156 : Valid 2555911 ⟨186865, 2555897, 4, -212, -251⟩ :=
  odd_advance (k := 8192) block155 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block157 : Valid 2572295 ⟨187974, 2572289, 10, -242, -251⟩ :=
  odd_advance (k := 8192) block156 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block158 : Valid 2588679 ⟨189110, 2588671, 2, -253, -267⟩ :=
  odd_advance (k := 8192) block157 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block159 : Valid 2605063 ⟨190209, 2605039, 18, -243, -267⟩ :=
  odd_advance (k := 8192) block158 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block160 : Valid 2621447 ⟨191307, 2621431, 44, -277, -283⟩ :=
  odd_advance (k := 8192) block159 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block161 : Valid 2637831 ⟨192425, 2637799, 2, -295, -303⟩ :=
  odd_advance (k := 8192) block160 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block162 : Valid 2654215 ⟨193541, 2654213, 4, -291, -303⟩ :=
  odd_advance (k := 8192) block161 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block163 : Valid 2670599 ⟨194641, 2670589, 18, -274, -303⟩ :=
  odd_advance (k := 8192) block162 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block164 : Valid 2686983 ⟨195746, 2686979, 6, -245, -303⟩ :=
  odd_advance (k := 8192) block163 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block165 : Valid 2703367 ⟨196860, 2703347, 6, -231, -303⟩ :=
  odd_advance (k := 8192) block164 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block166 : Valid 2719751 ⟨198007, 2719747, 6, -235, -303⟩ :=
  odd_advance (k := 8192) block165 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block167 : Valid 2736135 ⟨199062, 2736131, 42, -211, -303⟩ :=
  odd_advance (k := 8192) block166 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block168 : Valid 2752519 ⟨200168, 2752517, 4, -235, -303⟩ :=
  odd_advance (k := 8192) block167 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block169 : Valid 2768903 ⟨201277, 2768897, 4, -252, -303⟩ :=
  odd_advance (k := 8192) block168 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block170 : Valid 2785287 ⟨202375, 2785273, 12, -244, -303⟩ :=
  odd_advance (k := 8192) block169 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block171 : Valid 2801671 ⟨203469, 2801641, 20, -208, -303⟩ :=
  odd_advance (k := 8192) block170 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block172 : Valid 2818055 ⟨204612, 2818043, 10, -217, -303⟩ :=
  odd_advance (k := 8192) block171 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block173 : Valid 2834439 ⟨205730, 2834417, 4, -228, -303⟩ :=
  odd_advance (k := 8192) block172 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block174 : Valid 2850823 ⟨206842, 2850811, 14, -232, -303⟩ :=
  odd_advance (k := 8192) block173 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block175 : Valid 2867207 ⟨207936, 2867107, 8, -253, -303⟩ :=
  odd_advance (k := 8192) block174 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block176 : Valid 2883591 ⟨209013, 2883577, 14, -250, -303⟩ :=
  odd_advance (k := 8192) block175 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block177 : Valid 2899975 ⟨210105, 2899943, 12, -238, -303⟩ :=
  odd_advance (k := 8192) block176 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block178 : Valid 2916359 ⟨211204, 2916343, 6, -249, -303⟩ :=
  odd_advance (k := 8192) block177 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block179 : Valid 2932743 ⟨212304, 2932711, 8, -234, -303⟩ :=
  odd_advance (k := 8192) block178 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block180 : Valid 2949127 ⟨213389, 2949119, 6, -232, -303⟩ :=
  odd_advance (k := 8192) block179 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block181 : Valid 2965511 ⟨214491, 2965499, 16, -237, -303⟩ :=
  odd_advance (k := 8192) block180 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block182 : Valid 2981895 ⟨215593, 2981887, 14, -237, -303⟩ :=
  odd_advance (k := 8192) block181 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block183 : Valid 2998279 ⟨216702, 2998253, 10, -222, -303⟩ :=
  odd_advance (k := 8192) block182 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block184 : Valid 3014663 ⟨217807, 3014659, 6, -220, -303⟩ :=
  odd_advance (k := 8192) block183 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block185 : Valid 3031047 ⟨218882, 3031043, 12, -218, -303⟩ :=
  odd_advance (k := 8192) block184 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block186 : Valid 3047431 ⟨219972, 3047423, 4, -196, -303⟩ :=
  odd_advance (k := 8192) block185 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block187 : Valid 3063815 ⟨221050, 3063803, 4, -185, -303⟩ :=
  odd_advance (k := 8192) block186 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block188 : Valid 3080199 ⟨222164, 3080167, 8, -180, -303⟩ :=
  odd_advance (k := 8192) block187 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block189 : Valid 3096583 ⟨223283, 3096571, 18, -205, -303⟩ :=
  odd_advance (k := 8192) block188 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block190 : Valid 3112967 ⟨224357, 3112943, 10, -200, -303⟩ :=
  odd_advance (k := 8192) block189 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block191 : Valid 3129351 ⟨225463, 3129323, 34, -188, -303⟩ :=
  odd_advance (k := 8192) block190 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block192 : Valid 3145735 ⟨226548, 3145721, 10, -194, -303⟩ :=
  odd_advance (k := 8192) block191 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block193 : Valid 3162119 ⟨227640, 3162101, 34, -189, -303⟩ :=
  odd_advance (k := 8192) block192 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block194 : Valid 3178503 ⟨228754, 3178499, 10, -164, -303⟩ :=
  odd_advance (k := 8192) block193 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block195 : Valid 3194887 ⟨229861, 3194881, 2, -165, -303⟩ :=
  odd_advance (k := 8192) block194 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block196 : Valid 3211271 ⟨230983, 3211213, 6, -144, -303⟩ :=
  odd_advance (k := 8192) block195 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block197 : Valid 3227655 ⟨232076, 3227641, 2, -166, -303⟩ :=
  odd_advance (k := 8192) block196 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block198 : Valid 3244039 ⟨233181, 3244013, 4, -198, -303⟩ :=
  odd_advance (k := 8192) block197 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block199 : Valid 3260423 ⟨234274, 3260417, 10, -196, -303⟩ :=
  odd_advance (k := 8192) block198 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block200 : Valid 3276807 ⟨235370, 3276803, 4, -203, -303⟩ :=
  odd_advance (k := 8192) block199 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block201 : Valid 3293191 ⟨236465, 3293183, 6, -180, -303⟩ :=
  odd_advance (k := 8192) block200 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block202 : Valid 3309575 ⟨237544, 3309571, 8, -168, -303⟩ :=
  odd_advance (k := 8192) block201 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block203 : Valid 3325959 ⟨238636, 3325957, 14, -182, -303⟩ :=
  odd_advance (k := 8192) block202 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block204 : Valid 3342343 ⟨239725, 3342341, 10, -150, -303⟩ :=
  odd_advance (k := 8192) block203 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block205 : Valid 3358727 ⟨240777, 3358723, 20, -157, -303⟩ :=
  odd_advance (k := 8192) block204 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block206 : Valid 3375111 ⟨241873, 3375109, 26, -141, -303⟩ :=
  odd_advance (k := 8192) block205 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block207 : Valid 3391495 ⟨242977, 3391489, 12, -177, -303⟩ :=
  odd_advance (k := 8192) block206 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block208 : Valid 3407879 ⟨244068, 3407857, 6, -186, -303⟩ :=
  odd_advance (k := 8192) block207 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block209 : Valid 3424263 ⟨245167, 3424261, 12, -185, -303⟩ :=
  odd_advance (k := 8192) block208 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block210 : Valid 3440647 ⟨246281, 3440627, 6, -165, -303⟩ :=
  odd_advance (k := 8192) block209 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block211 : Valid 3457031 ⟨247364, 3457019, 12, -141, -303⟩ :=
  odd_advance (k := 8192) block210 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block212 : Valid 3473415 ⟨248428, 3473399, 16, -144, -303⟩ :=
  odd_advance (k := 8192) block211 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block213 : Valid 3489799 ⟨249467, 3489793, 12, -132, -303⟩ :=
  odd_advance (k := 8192) block212 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block214 : Valid 3506183 ⟨250562, 3506179, 8, -132, -303⟩ :=
  odd_advance (k := 8192) block213 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block215 : Valid 3522567 ⟨251627, 3522559, 8, -147, -303⟩ :=
  odd_advance (k := 8192) block214 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block216 : Valid 3538951 ⟨252687, 3538949, 16, -125, -303⟩ :=
  odd_advance (k := 8192) block215 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block217 : Valid 3555335 ⟨253763, 3555311, 42, -113, -303⟩ :=
  odd_advance (k := 8192) block216 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block218 : Valid 3571719 ⟨254866, 3571699, 18, -94, -303⟩ :=
  odd_advance (k := 8192) block217 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block219 : Valid 3588103 ⟨255943, 3588097, 20, -70, -303⟩ :=
  odd_advance (k := 8192) block218 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block220 : Valid 3604487 ⟨257024, 3604481, 30, -25, -303⟩ :=
  odd_advance (k := 8192) block219 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block221 : Valid 3620871 ⟨258141, 3620843, 4, -14, -303⟩ :=
  odd_advance (k := 8192) block220 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block222 : Valid 3637255 ⟨259243, 3637223, 6, -10, -303⟩ :=
  odd_advance (k := 8192) block221 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block223 : Valid 3653639 ⟨260284, 3653603, 4, -24, -303⟩ :=
  odd_advance (k := 8192) block222 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block224 : Valid 3670023 ⟨261377, 3670013, 12, -3, -303⟩ :=
  odd_advance (k := 8192) block223 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block225 : Valid 3686407 ⟨262479, 3686401, 14, -13, -303⟩ :=
  odd_advance (k := 8192) block224 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block226 : Valid 3702791 ⟨263581, 3702757, 60, 2, -303⟩ :=
  odd_advance (k := 8192) block225 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block227 : Valid 3719175 ⟨264660, 3719167, 6, -20, -303⟩ :=
  odd_advance (k := 8192) block226 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block228 : Valid 3735559 ⟨265772, 3735553, 6, -17, -303⟩ :=
  odd_advance (k := 8192) block227 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block229 : Valid 3751943 ⟨266855, 3751919, 12, -13, -303⟩ :=
  odd_advance (k := 8192) block228 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block230 : Valid 3768327 ⟨267907, 3768311, 4, -22, -303⟩ :=
  odd_advance (k := 8192) block229 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block231 : Valid 3784711 ⟨268983, 3784691, 4, 4, -303⟩ :=
  odd_advance (k := 8192) block230 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block232 : Valid 3801095 ⟨270054, 3801073, 6, 48, -303⟩ :=
  odd_advance (k := 8192) block231 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block233 : Valid 3817479 ⟨271157, 3817447, 50, 38, -303⟩ :=
  odd_advance (k := 8192) block232 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block234 : Valid 3833863 ⟨272243, 3833833, 56, 53, -303⟩ :=
  odd_advance (k := 8192) block233 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block235 : Valid 3850247 ⟨273336, 3850241, 4, 61, -303⟩ :=
  odd_advance (k := 8192) block234 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block236 : Valid 3866631 ⟨274394, 3866627, 4, 44, -303⟩ :=
  odd_advance (k := 8192) block235 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block237 : Valid 3883015 ⟨275466, 3883001, 42, 34, -303⟩ :=
  odd_advance (k := 8192) block236 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block238 : Valid 3899399 ⟨276569, 3899383, 2, 27, -303⟩ :=
  odd_advance (k := 8192) block237 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block239 : Valid 3915783 ⟨277639, 3915781, 20, 42, -303⟩ :=
  odd_advance (k := 8192) block238 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block240 : Valid 3932167 ⟨278736, 3932153, 6, 18, -303⟩ :=
  odd_advance (k := 8192) block239 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block241 : Valid 3948551 ⟨279821, 3948547, 6, 23, -303⟩ :=
  odd_advance (k := 8192) block240 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block242 : Valid 3964935 ⟨280881, 3964913, 6, 36, -303⟩ :=
  odd_advance (k := 8192) block241 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block243 : Valid 3981319 ⟨281954, 3981301, 48, 59, -303⟩ :=
  odd_advance (k := 8192) block242 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block244 : Valid 3997703 ⟨282991, 3997673, 24, 57, -303⟩ :=
  odd_advance (k := 8192) block243 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block245 : Valid 4014087 ⟨284072, 4014071, 18, 59, -303⟩ :=
  odd_advance (k := 8192) block244 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block246 : Valid 4030471 ⟨285162, 4030469, 6, 65, -303⟩ :=
  odd_advance (k := 8192) block245 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block247 : Valid 4046855 ⟨286284, 4046851, 2, 77, -303⟩ :=
  odd_advance (k := 8192) block246 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block248 : Valid 4063239 ⟨287346, 4063237, 20, 127, -303⟩ :=
  odd_advance (k := 8192) block247 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block249 : Valid 4079623 ⟨288429, 4079617, 44, 139, -303⟩ :=
  odd_advance (k := 8192) block248 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block250 : Valid 4096007 ⟨289510, 4095991, 12, 134, -303⟩ :=
  odd_advance (k := 8192) block249 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block251 : Valid 4112391 ⟨290593, 4112371, 8, 130, -303⟩ :=
  odd_advance (k := 8192) block250 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block252 : Valid 4128775 ⟨291639, 4128767, 4, 93, -303⟩ :=
  odd_advance (k := 8192) block251 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block253 : Valid 4145159 ⟨292689, 4145117, 6, 93, -303⟩ :=
  odd_advance (k := 8192) block252 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block254 : Valid 4161543 ⟨293777, 4161539, 12, 103, -303⟩ :=
  odd_advance (k := 8192) block253 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block255 : Valid 4177927 ⟨294846, 4177913, 4, 122, -303⟩ :=
  odd_advance (k := 8192) block254 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block256 : Valid 4194311 ⟨295946, 4194301, 14, 122, -303⟩ :=
  odd_advance (k := 8192) block255 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block257 : Valid 4210695 ⟨297032, 4210693, 26, 130, -303⟩ :=
  odd_advance (k := 8192) block256 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block258 : Valid 4227079 ⟨298101, 4227077, 16, 103, -303⟩ :=
  odd_advance (k := 8192) block257 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block259 : Valid 4243463 ⟨299160, 4243453, 14, 131, -303⟩ :=
  odd_advance (k := 8192) block258 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block260 : Valid 4259847 ⟨300235, 4259837, 4, 138, -303⟩ :=
  odd_advance (k := 8192) block259 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block261 : Valid 4276231 ⟨301297, 4276213, 2, 160, -303⟩ :=
  odd_advance (k := 8192) block260 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block262 : Valid 4292615 ⟨302351, 4292611, 14, 174, -303⟩ :=
  odd_advance (k := 8192) block261 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block263 : Valid 4308999 ⟨303420, 4308989, 28, 160, -303⟩ :=
  odd_advance (k := 8192) block262 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block264 : Valid 4325383 ⟨304472, 4325359, 8, 167, -303⟩ :=
  odd_advance (k := 8192) block263 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block265 : Valid 4341767 ⟨305562, 4341763, 66, 176, -303⟩ :=
  odd_advance (k := 8192) block264 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block266 : Valid 4358151 ⟨306606, 4358143, 2, 199, -303⟩ :=
  odd_advance (k := 8192) block265 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block267 : Valid 4374535 ⟨307696, 4374527, 6, 196, -303⟩ :=
  odd_advance (k := 8192) block266 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block268 : Valid 4390919 ⟨308757, 4390909, 20, 184, -303⟩ :=
  odd_advance (k := 8192) block267 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block269 : Valid 4407303 ⟨309806, 4407289, 2, 186, -303⟩ :=
  odd_advance (k := 8192) block268 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block270 : Valid 4423687 ⟨310902, 4423681, 8, 211, -303⟩ :=
  odd_advance (k := 8192) block269 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block271 : Valid 4440071 ⟨312001, 4440067, 18, 180, -303⟩ :=
  odd_advance (k := 8192) block270 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block272 : Valid 4456455 ⟨313086, 4456453, 2, 211, -303⟩ :=
  odd_advance (k := 8192) block271 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block273 : Valid 4472839 ⟨314160, 4472827, 6, 231, -303⟩ :=
  odd_advance (k := 8192) block272 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block274 : Valid 4489223 ⟨315259, 4489193, 4, 247, -303⟩ :=
  odd_advance (k := 8192) block273 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block275 : Valid 4505607 ⟨316323, 4505597, 4, 269, -303⟩ :=
  odd_advance (k := 8192) block274 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block276 : Valid 4521991 ⟨317367, 4521977, 4, 254, -303⟩ :=
  odd_advance (k := 8192) block275 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block277 : Valid 4538375 ⟨318407, 4538333, 4, 234, -303⟩ :=
  odd_advance (k := 8192) block276 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block278 : Valid 4554759 ⟨319492, 4554751, 2, 239, -303⟩ :=
  odd_advance (k := 8192) block277 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block279 : Valid 4571143 ⟨320568, 4571107, 6, 218, -303⟩ :=
  odd_advance (k := 8192) block278 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block280 : Valid 4587527 ⟨321633, 4587503, 6, 242, -303⟩ :=
  odd_advance (k := 8192) block279 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block281 : Valid 4603911 ⟨322698, 4603901, 4, 246, -303⟩ :=
  odd_advance (k := 8192) block280 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block282 : Valid 4620295 ⟨323777, 4620289, 6, 230, -303⟩ :=
  odd_advance (k := 8192) block281 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block283 : Valid 4636679 ⟨324835, 4636669, 6, 266, -303⟩ :=
  odd_advance (k := 8192) block282 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block284 : Valid 4653063 ⟨325892, 4653059, 18, 272, -303⟩ :=
  odd_advance (k := 8192) block283 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block285 : Valid 4669447 ⟨326951, 4669429, 18, 308, -303⟩ :=
  odd_advance (k := 8192) block284 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block286 : Valid 4685831 ⟨328041, 4685827, 18, 315, -303⟩ :=
  odd_advance (k := 8192) block285 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block287 : Valid 4702215 ⟨329116, 4702211, 4, 263, -303⟩ :=
  odd_advance (k := 8192) block286 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block288 : Valid 4718599 ⟨330176, 4718579, 10, 273, -303⟩ :=
  odd_advance (k := 8192) block287 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block289 : Valid 4734983 ⟨331257, 4734979, 30, 269, -303⟩ :=
  odd_advance (k := 8192) block288 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block290 : Valid 4751367 ⟨332308, 4751359, 26, 276, -303⟩ :=
  odd_advance (k := 8192) block289 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block291 : Valid 4767751 ⟨333367, 4767673, 12, 286, -303⟩ :=
  odd_advance (k := 8192) block290 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block292 : Valid 4784135 ⟨334420, 4784107, 14, 271, -303⟩ :=
  odd_advance (k := 8192) block291 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block293 : Valid 4800519 ⟨335470, 4800487, 36, 249, -303⟩ :=
  odd_advance (k := 8192) block292 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block294 : Valid 4816903 ⟨336537, 4816901, 4, 252, -303⟩ :=
  odd_advance (k := 8192) block293 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block295 : Valid 4833287 ⟨337599, 4833271, 24, 267, -303⟩ :=
  odd_advance (k := 8192) block294 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block296 : Valid 4849671 ⟨338676, 4849651, 12, 237, -303⟩ :=
  odd_advance (k := 8192) block295 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block297 : Valid 4866055 ⟨339741, 4866049, 2, 235, -303⟩ :=
  odd_advance (k := 8192) block296 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block298 : Valid 4882439 ⟨340814, 4882433, 4, 206, -303⟩ :=
  odd_advance (k := 8192) block297 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block299 : Valid 4898823 ⟨341912, 4898821, 2, 180, -303⟩ :=
  odd_advance (k := 8192) block298 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block300 : Valid 4915207 ⟨342977, 4915171, 18, 177, -303⟩ :=
  odd_advance (k := 8192) block299 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block301 : Valid 4931591 ⟨344032, 4931587, 26, 161, -303⟩ :=
  odd_advance (k := 8192) block300 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block302 : Valid 4947975 ⟨345105, 4947959, 10, 133, -303⟩ :=
  odd_advance (k := 8192) block301 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block303 : Valid 4964359 ⟨346173, 4964341, 24, 117, -303⟩ :=
  odd_advance (k := 8192) block302 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block304 : Valid 4980743 ⟨347258, 4980727, 36, 83, -303⟩ :=
  odd_advance (k := 8192) block303 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block305 : Valid 4997127 ⟨348325, 4997119, 18, 75, -303⟩ :=
  odd_advance (k := 8192) block304 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block306 : Valid 5013511 ⟨349372, 5013479, 22, 102, -303⟩ :=
  odd_advance (k := 8192) block305 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block307 : Valid 5029895 ⟨350443, 5029837, 6, 108, -303⟩ :=
  odd_advance (k := 8192) block306 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block308 : Valid 5046279 ⟨351487, 5046277, 18, 108, -303⟩ :=
  odd_advance (k := 8192) block307 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block309 : Valid 5062663 ⟨352552, 5062661, 12, 101, -303⟩ :=
  odd_advance (k := 8192) block308 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block310 : Valid 5079047 ⟨353609, 5079037, 44, 94, -303⟩ :=
  odd_advance (k := 8192) block309 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block311 : Valid 5095431 ⟨354678, 5095429, 26, 110, -303⟩ :=
  odd_advance (k := 8192) block310 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block312 : Valid 5111815 ⟨355719, 5111791, 30, 139, -303⟩ :=
  odd_advance (k := 8192) block311 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block313 : Valid 5128199 ⟨356780, 5128153, 90, 177, -303⟩ :=
  odd_advance (k := 8192) block312 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block314 : Valid 5144583 ⟨357853, 5144569, 2, 173, -303⟩ :=
  odd_advance (k := 8192) block313 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block315 : Valid 5160967 ⟨358906, 5160959, 18, 165, -303⟩ :=
  odd_advance (k := 8192) block314 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block316 : Valid 5177351 ⟨359951, 5177339, 12, 180, -303⟩ :=
  odd_advance (k := 8192) block315 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block317 : Valid 5193735 ⟨360995, 5193733, 14, 182, -303⟩ :=
  odd_advance (k := 8192) block316 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block318 : Valid 5210119 ⟨362074, 5210099, 12, 194, -303⟩ :=
  odd_advance (k := 8192) block317 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block319 : Valid 5226503 ⟨363139, 5226491, 12, 189, -303⟩ :=
  odd_advance (k := 8192) block318 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block320 : Valid 5242887 ⟨364195, 5242883, 6, 182, -303⟩ :=
  odd_advance (k := 8192) block319 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block321 : Valid 5259271 ⟨365268, 5259269, 6, 167, -303⟩ :=
  odd_advance (k := 8192) block320 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block322 : Valid 5275655 ⟨366337, 5275639, 56, 149, -303⟩ :=
  odd_advance (k := 8192) block321 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block323 : Valid 5292039 ⟨367389, 5292031, 14, 159, -303⟩ :=
  odd_advance (k := 8192) block322 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block324 : Valid 5308423 ⟨368456, 5308417, 38, 145, -303⟩ :=
  odd_advance (k := 8192) block323 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block325 : Valid 5324807 ⟨369492, 5324801, 12, 144, -303⟩ :=
  odd_advance (k := 8192) block324 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block326 : Valid 5341191 ⟨370564, 5341187, 10, 140, -303⟩ :=
  odd_advance (k := 8192) block325 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block327 : Valid 5357575 ⟨371616, 5357557, 20, 176, -303⟩ :=
  odd_advance (k := 8192) block326 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block328 : Valid 5373959 ⟨372662, 5373931, 8, 174, -303⟩ :=
  odd_advance (k := 8192) block327 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block329 : Valid 5390343 ⟨373744, 5390327, 4, 156, -303⟩ :=
  odd_advance (k := 8192) block328 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block330 : Valid 5406727 ⟨374777, 5406719, 12, 157, -303⟩ :=
  odd_advance (k := 8192) block329 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block331 : Valid 5423111 ⟨375839, 5423071, 14, 127, -303⟩ :=
  odd_advance (k := 8192) block330 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block332 : Valid 5439495 ⟨376902, 5439479, 16, 132, -303⟩ :=
  odd_advance (k := 8192) block331 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block333 : Valid 5455879 ⟨377956, 5455867, 8, 151, -303⟩ :=
  odd_advance (k := 8192) block332 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block334 : Valid 5472263 ⟨379013, 5472239, 12, 169, -303⟩ :=
  odd_advance (k := 8192) block333 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block335 : Valid 5488647 ⟨380060, 5488607, 6, 173, -303⟩ :=
  odd_advance (k := 8192) block334 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block336 : Valid 5505031 ⟨381112, 5505023, 22, 159, -303⟩ :=
  odd_advance (k := 8192) block335 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block337 : Valid 5521415 ⟨382157, 5521393, 2, 149, -303⟩ :=
  odd_advance (k := 8192) block336 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block338 : Valid 5537799 ⟨383217, 5537789, 6, 134, -303⟩ :=
  odd_advance (k := 8192) block337 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block339 : Valid 5554183 ⟨384249, 5554169, 6, 165, -303⟩ :=
  odd_advance (k := 8192) block338 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block340 : Valid 5570567 ⟨385310, 5570533, 14, 173, -303⟩ :=
  odd_advance (k := 8192) block339 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block341 : Valid 5586951 ⟨386359, 5586943, 60, 167, -303⟩ :=
  odd_advance (k := 8192) block340 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block342 : Valid 5603335 ⟨387407, 5603291, 24, 197, -303⟩ :=
  odd_advance (k := 8192) block341 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block343 : Valid 5619719 ⟨388459, 5619709, 6, 172, -303⟩ :=
  odd_advance (k := 8192) block342 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block344 : Valid 5636103 ⟨389512, 5636077, 8, 183, -303⟩ :=
  odd_advance (k := 8192) block343 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block345 : Valid 5652487 ⟨390543, 5652469, 38, 161, -303⟩ :=
  odd_advance (k := 8192) block344 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block346 : Valid 5668871 ⟨391581, 5668867, 38, 153, -303⟩ :=
  odd_advance (k := 8192) block345 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block347 : Valid 5685255 ⟨392625, 5685241, 14, 131, -303⟩ :=
  odd_advance (k := 8192) block346 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block348 : Valid 5701639 ⟨393710, 5701637, 10, 183, -303⟩ :=
  odd_advance (k := 8192) block347 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block349 : Valid 5718023 ⟨394771, 5717977, 14, 178, -303⟩ :=
  odd_advance (k := 8192) block348 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block350 : Valid 5734407 ⟨395816, 5734357, 14, 210, -303⟩ :=
  odd_advance (k := 8192) block349 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block351 : Valid 5750791 ⟨396867, 5750747, 10, 190, -303⟩ :=
  odd_advance (k := 8192) block350 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block352 : Valid 5767175 ⟨397907, 5767171, 2, 189, -303⟩ :=
  odd_advance (k := 8192) block351 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block353 : Valid 5783559 ⟨398948, 5783551, 2, 214, -303⟩ :=
  odd_advance (k := 8192) block352 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block354 : Valid 5799943 ⟨399987, 5799931, 2, 200, -303⟩ :=
  odd_advance (k := 8192) block353 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block355 : Valid 5816327 ⟨401051, 5816303, 36, 192, -303⟩ :=
  odd_advance (k := 8192) block354 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block356 : Valid 5832711 ⟨402094, 5832709, 30, 197, -303⟩ :=
  odd_advance (k := 8192) block355 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block357 : Valid 5849095 ⟨403146, 5849089, 2, 201, -303⟩ :=
  odd_advance (k := 8192) block356 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block358 : Valid 5865479 ⟨404178, 5865473, 6, 192, -303⟩ :=
  odd_advance (k := 8192) block357 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block359 : Valid 5881863 ⟨405237, 5881831, 8, 222, -303⟩ :=
  odd_advance (k := 8192) block358 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block360 : Valid 5898247 ⟨406314, 5898209, 10, 228, -303⟩ :=
  odd_advance (k := 8192) block359 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block361 : Valid 5914631 ⟨407392, 5914627, 18, 199, -303⟩ :=
  odd_advance (k := 8192) block360 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block362 : Valid 5931015 ⟨408458, 5930963, 6, 165, -303⟩ :=
  odd_advance (k := 8192) block361 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block363 : Valid 5947399 ⟨409507, 5947397, 6, 164, -303⟩ :=
  odd_advance (k := 8192) block362 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block364 : Valid 5963783 ⟨410553, 5963773, 12, 154, -303⟩ :=
  odd_advance (k := 8192) block363 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block365 : Valid 5980167 ⟨411588, 5980151, 22, 153, -303⟩ :=
  odd_advance (k := 8192) block364 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block366 : Valid 5996551 ⟨412628, 5996539, 12, 135, -303⟩ :=
  odd_advance (k := 8192) block365 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block367 : Valid 6012935 ⟨413694, 6012899, 6, 171, -303⟩ :=
  odd_advance (k := 8192) block366 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block368 : Valid 6029319 ⟨414770, 6029299, 18, 203, -303⟩ :=
  odd_advance (k := 8192) block367 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block369 : Valid 6045703 ⟨415781, 6045701, 22, 190, -303⟩ :=
  odd_advance (k := 8192) block368 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block370 : Valid 6062087 ⟨416824, 6062053, 14, 227, -303⟩ :=
  odd_advance (k := 8192) block369 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block371 : Valid 6078471 ⟨417872, 6078451, 12, 248, -303⟩ :=
  odd_advance (k := 8192) block370 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block372 : Valid 6094855 ⟨418898, 6094807, 20, 273, -303⟩ :=
  odd_advance (k := 8192) block371 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block373 : Valid 6111239 ⟨419976, 6111233, 4, 278, -303⟩ :=
  odd_advance (k := 8192) block372 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block374 : Valid 6127623 ⟨421015, 6127609, 6, 311, -303⟩ :=
  odd_advance (k := 8192) block373 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block375 : Valid 6144007 ⟨422062, 6144001, 2, 328, -303⟩ :=
  odd_advance (k := 8192) block374 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block376 : Valid 6160391 ⟨423118, 6160381, 2, 339, -303⟩ :=
  odd_advance (k := 8192) block375 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block377 : Valid 6176775 ⟨424171, 6176747, 6, 341, -303⟩ :=
  odd_advance (k := 8192) block376 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block378 : Valid 6193159 ⟨425185, 6193157, 24, 371, -303⟩ :=
  odd_advance (k := 8192) block377 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block379 : Valid 6209543 ⟨426258, 6209537, 10, 357, -303⟩ :=
  odd_advance (k := 8192) block378 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block380 : Valid 6225927 ⟨427275, 6225917, 18, 361, -303⟩ :=
  odd_advance (k := 8192) block379 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block381 : Valid 6242311 ⟨428334, 6242263, 2, 378, -303⟩ :=
  odd_advance (k := 8192) block380 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block382 : Valid 6258695 ⟨429386, 6258689, 12, 379, -303⟩ :=
  odd_advance (k := 8192) block381 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block383 : Valid 6275079 ⟨430437, 6275077, 24, 343, -303⟩ :=
  odd_advance (k := 8192) block382 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block384 : Valid 6291463 ⟨431501, 6291449, 12, 332, -303⟩ :=
  odd_advance (k := 8192) block383 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block385 : Valid 6307847 ⟨432589, 6307841, 10, 308, -303⟩ :=
  odd_advance (k := 8192) block384 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block386 : Valid 6324231 ⟨433627, 6324223, 20, 334, -303⟩ :=
  odd_advance (k := 8192) block385 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block387 : Valid 6340615 ⟨434668, 6340597, 24, 335, -303⟩ :=
  odd_advance (k := 8192) block386 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block388 : Valid 6356999 ⟨435710, 6356983, 2, 346, -303⟩ :=
  odd_advance (k := 8192) block387 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block389 : Valid 6373383 ⟨436729, 6373363, 26, 329, -303⟩ :=
  odd_advance (k := 8192) block388 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block390 : Valid 6389767 ⟨437743, 6389749, 8, 298, -303⟩ :=
  odd_advance (k := 8192) block389 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block391 : Valid 6406151 ⟨438799, 6406123, 12, 308, -303⟩ :=
  odd_advance (k := 8192) block390 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block392 : Valid 6422535 ⟨439839, 6422531, 12, 309, -303⟩ :=
  odd_advance (k := 8192) block391 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block393 : Valid 6438919 ⟨440861, 6438911, 18, 350, -303⟩ :=
  odd_advance (k := 8192) block392 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block394 : Valid 6455303 ⟨441921, 6455297, 34, 358, -303⟩ :=
  odd_advance (k := 8192) block393 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block395 : Valid 6471687 ⟨442962, 6471677, 10, 369, -303⟩ :=
  odd_advance (k := 8192) block394 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block396 : Valid 6488071 ⟨443986, 6488023, 20, 354, -303⟩ :=
  odd_advance (k := 8192) block395 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block397 : Valid 6504455 ⟨445060, 6504419, 18, 374, -303⟩ :=
  odd_advance (k := 8192) block396 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block398 : Valid 6520839 ⟨446095, 6520837, 6, 335, -303⟩ :=
  odd_advance (k := 8192) block397 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block399 : Valid 6537223 ⟨447139, 6537217, 6, 340, -303⟩ :=
  odd_advance (k := 8192) block398 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block400 : Valid 6553607 ⟨448181, 6553577, 6, 317, -303⟩ :=
  odd_advance (k := 8192) block399 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block401 : Valid 6569991 ⟨449226, 6569987, 16, 312, -303⟩ :=
  odd_advance (k := 8192) block400 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block402 : Valid 6586375 ⟨450297, 6586373, 16, 307, -303⟩ :=
  odd_advance (k := 8192) block401 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block403 : Valid 6602759 ⟨451338, 6602753, 16, 312, -303⟩ :=
  odd_advance (k := 8192) block402 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block404 : Valid 6619143 ⟨452413, 6619141, 2, 326, -303⟩ :=
  odd_advance (k := 8192) block403 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block405 : Valid 6635527 ⟨453415, 6635521, 8, 357, -303⟩ :=
  odd_advance (k := 8192) block404 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block406 : Valid 6651911 ⟨454451, 6651907, 50, 387, -303⟩ :=
  odd_advance (k := 8192) block405 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block407 : Valid 6668295 ⟨455485, 6668273, 4, 401, -303⟩ :=
  odd_advance (k := 8192) block406 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block408 : Valid 6684679 ⟨456518, 6684677, 4, 389, -303⟩ :=
  odd_advance (k := 8192) block407 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block409 : Valid 6701063 ⟨457563, 6701039, 10, 390, -303⟩ :=
  odd_advance (k := 8192) block408 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block410 : Valid 6717447 ⟨458635, 6717433, 6, 370, -303⟩ :=
  odd_advance (k := 8192) block409 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block411 : Valid 6733831 ⟨459678, 6733823, 6, 363, -303⟩ :=
  odd_advance (k := 8192) block410 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block412 : Valid 6750215 ⟨460717, 6750209, 6, 348, -303⟩ :=
  odd_advance (k := 8192) block411 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block413 : Valid 6766599 ⟨461773, 6766583, 4, 350, -303⟩ :=
  odd_advance (k := 8192) block412 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block414 : Valid 6782983 ⟨462805, 6782977, 8, 370, -303⟩ :=
  odd_advance (k := 8192) block413 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block415 : Valid 6799367 ⟨463830, 6799363, 20, 381, -303⟩ :=
  odd_advance (k := 8192) block414 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block416 : Valid 6815751 ⟨464881, 6815749, 8, 396, -303⟩ :=
  odd_advance (k := 8192) block415 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block417 : Valid 6832135 ⟨465924, 6832103, 4, 379, -303⟩ :=
  odd_advance (k := 8192) block416 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block418 : Valid 6848519 ⟨466968, 6848509, 26, 391, -303⟩ :=
  odd_advance (k := 8192) block417 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block419 : Valid 6864903 ⟨468043, 6864881, 28, 389, -303⟩ :=
  odd_advance (k := 8192) block418 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block420 : Valid 6881287 ⟨469088, 6881269, 6, 370, -303⟩ :=
  odd_advance (k := 8192) block419 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block421 : Valid 6897671 ⟨470141, 6897659, 16, 392, -303⟩ :=
  odd_advance (k := 8192) block420 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block422 : Valid 6914055 ⟨471171, 6914021, 18, 409, -303⟩ :=
  odd_advance (k := 8192) block421 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block423 : Valid 6930439 ⟨472202, 6930431, 22, 395, -303⟩ :=
  odd_advance (k := 8192) block422 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block424 : Valid 6946823 ⟨473247, 6946817, 4, 390, -303⟩ :=
  odd_advance (k := 8192) block423 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block425 : Valid 6963207 ⟨474315, 6963199, 20, 365, -303⟩ :=
  odd_advance (k := 8192) block424 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block426 : Valid 6979591 ⟨475355, 6979579, 6, 345, -303⟩ :=
  odd_advance (k := 8192) block425 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block427 : Valid 6995975 ⟨476387, 6995957, 6, 368, -303⟩ :=
  odd_advance (k := 8192) block426 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block428 : Valid 7012359 ⟨477414, 7012337, 4, 351, -303⟩ :=
  odd_advance (k := 8192) block427 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block429 : Valid 7028743 ⟨478480, 7028741, 22, 371, -303⟩ :=
  odd_advance (k := 8192) block428 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block430 : Valid 7045127 ⟨479542, 7045111, 2, 364, -303⟩ :=
  odd_advance (k := 8192) block429 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block431 : Valid 7061511 ⟨480584, 7061501, 12, 350, -303⟩ :=
  odd_advance (k := 8192) block430 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block432 : Valid 7077895 ⟨481615, 7077893, 10, 382, -303⟩ :=
  odd_advance (k := 8192) block431 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block433 : Valid 7094279 ⟨482658, 7094251, 18, 394, -303⟩ :=
  odd_advance (k := 8192) block432 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block434 : Valid 7110663 ⟨483716, 7110661, 2, 404, -303⟩ :=
  odd_advance (k := 8192) block433 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block435 : Valid 7127047 ⟨484730, 7127039, 12, 411, -303⟩ :=
  odd_advance (k := 8192) block434 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block436 : Valid 7143431 ⟨485754, 7143421, 2, 444, -303⟩ :=
  odd_advance (k := 8192) block435 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block437 : Valid 7159815 ⟨486795, 7159813, 2, 462, -303⟩ :=
  odd_advance (k := 8192) block436 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block438 : Valid 7176199 ⟨487819, 7176181, 2, 468, -303⟩ :=
  odd_advance (k := 8192) block437 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block439 : Valid 7192583 ⟨488857, 7192579, 6, 491, -303⟩ :=
  odd_advance (k := 8192) block438 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block440 : Valid 7208967 ⟨489886, 7208951, 10, 519, -303⟩ :=
  odd_advance (k := 8192) block439 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block441 : Valid 7225351 ⟨490926, 7225349, 22, 509, -303⟩ :=
  odd_advance (k := 8192) block440 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block442 : Valid 7241735 ⟨491959, 7241723, 22, 502, -303⟩ :=
  odd_advance (k := 8192) block441 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block443 : Valid 7258119 ⟨493001, 7258109, 16, 514, -303⟩ :=
  odd_advance (k := 8192) block442 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block444 : Valid 7274503 ⟨494050, 7274489, 10, 529, -303⟩ :=
  odd_advance (k := 8192) block443 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block445 : Valid 7290887 ⟨495089, 7290883, 20, 535, -303⟩ :=
  odd_advance (k := 8192) block444 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block446 : Valid 7307271 ⟨496117, 7307239, 20, 521, -303⟩ :=
  odd_advance (k := 8192) block445 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block447 : Valid 7323655 ⟨497155, 7323647, 24, 499, -303⟩ :=
  odd_advance (k := 8192) block446 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block448 : Valid 7340039 ⟨498177, 7340033, 24, 479, -303⟩ :=
  odd_advance (k := 8192) block447 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block449 : Valid 7356423 ⟨499213, 7356421, 12, 520, -303⟩ :=
  odd_advance (k := 8192) block448 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block450 : Valid 7372807 ⟨500241, 7372753, 32, 523, -303⟩ :=
  odd_advance (k := 8192) block449 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block451 : Valid 7389191 ⟨501293, 7389181, 32, 496, -303⟩ :=
  odd_advance (k := 8192) block450 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block452 : Valid 7405575 ⟨502304, 7405571, 24, 499, -303⟩ :=
  odd_advance (k := 8192) block451 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block453 : Valid 7421959 ⟨503345, 7421923, 32, 497, -303⟩ :=
  odd_advance (k := 8192) block452 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block454 : Valid 7438343 ⟨504379, 7438339, 2, 475, -303⟩ :=
  odd_advance (k := 8192) block453 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block455 : Valid 7454727 ⟨505432, 7454701, 50, 510, -303⟩ :=
  odd_advance (k := 8192) block454 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block456 : Valid 7471111 ⟨506438, 7471099, 18, 506, -303⟩ :=
  odd_advance (k := 8192) block455 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block457 : Valid 7487495 ⟨507492, 7487453, 4, 497, -303⟩ :=
  odd_advance (k := 8192) block456 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block458 : Valid 7503879 ⟨508496, 7503877, 8, 511, -303⟩ :=
  odd_advance (k := 8192) block457 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block459 : Valid 7520263 ⟨509526, 7520221, 12, 497, -303⟩ :=
  odd_advance (k := 8192) block458 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block460 : Valid 7536647 ⟨510552, 7536637, 48, 519, -303⟩ :=
  odd_advance (k := 8192) block459 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block461 : Valid 7553031 ⟨511619, 7553027, 10, 533, -303⟩ :=
  odd_advance (k := 8192) block460 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block462 : Valid 7569415 ⟨512631, 7569409, 20, 526, -303⟩ :=
  odd_advance (k := 8192) block461 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block463 : Valid 7585799 ⟨513644, 7585789, 18, 541, -303⟩ :=
  odd_advance (k := 8192) block462 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block464 : Valid 7602183 ⟨514704, 7602151, 8, 548, -303⟩ :=
  odd_advance (k := 8192) block463 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block465 : Valid 7618567 ⟨515748, 7618549, 2, 509, -303⟩ :=
  odd_advance (k := 8192) block464 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block466 : Valid 7634951 ⟨516786, 7634933, 4, 518, -303⟩ :=
  odd_advance (k := 8192) block465 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block467 : Valid 7651335 ⟨517817, 7651289, 12, 520, -303⟩ :=
  odd_advance (k := 8192) block466 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block468 : Valid 7667719 ⟨518854, 7667713, 2, 545, -303⟩ :=
  odd_advance (k := 8192) block467 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block469 : Valid 7684103 ⟨519883, 7684091, 4, 575, -303⟩ :=
  odd_advance (k := 8192) block468 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block470 : Valid 7700487 ⟨520938, 7700479, 8, 589, -303⟩ :=
  odd_advance (k := 8192) block469 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block471 : Valid 7716871 ⟨521963, 7716847, 14, 589, -303⟩ :=
  odd_advance (k := 8192) block470 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block472 : Valid 7733255 ⟨522988, 7733251, 18, 572, -303⟩ :=
  odd_advance (k := 8192) block471 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block473 : Valid 7749639 ⟨524006, 7749611, 18, 584, -303⟩ :=
  odd_advance (k := 8192) block472 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block474 : Valid 7766023 ⟨525034, 7766021, 12, 569, -303⟩ :=
  odd_advance (k := 8192) block473 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block475 : Valid 7782407 ⟨526068, 7782403, 26, 587, -303⟩ :=
  odd_advance (k := 8192) block474 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block476 : Valid 7798791 ⟨527071, 7798783, 30, 596, -303⟩ :=
  odd_advance (k := 8192) block475 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block477 : Valid 7815175 ⟨528136, 7815169, 6, 611, -303⟩ :=
  odd_advance (k := 8192) block476 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block478 : Valid 7831559 ⟨529147, 7831517, 6, 637, -303⟩ :=
  odd_advance (k := 8192) block477 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block479 : Valid 7847943 ⟨530217, 7847941, 14, 677, -303⟩ :=
  odd_advance (k := 8192) block478 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block480 : Valid 7864327 ⟨531251, 7864301, 10, 696, -303⟩ :=
  odd_advance (k := 8192) block479 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block481 : Valid 7880711 ⟨532285, 7880693, 22, 720, -303⟩ :=
  odd_advance (k := 8192) block480 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block482 : Valid 7897095 ⟨533327, 7897063, 14, 712, -303⟩ :=
  odd_advance (k := 8192) block481 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block483 : Valid 7913479 ⟨534348, 7913473, 6, 699, -303⟩ :=
  odd_advance (k := 8192) block482 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block484 : Valid 7929863 ⟨535374, 7929833, 4, 694, -303⟩ :=
  odd_advance (k := 8192) block483 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block485 : Valid 7946247 ⟨536416, 7946233, 44, 724, -303⟩ :=
  odd_advance (k := 8192) block484 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block486 : Valid 7962631 ⟨537430, 7962607, 14, 721, -303⟩ :=
  odd_advance (k := 8192) block485 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block487 : Valid 7979015 ⟨538473, 7979009, 28, 704, -303⟩ :=
  odd_advance (k := 8192) block486 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block488 : Valid 7995399 ⟨539493, 7995397, 6, 688, -303⟩ :=
  odd_advance (k := 8192) block487 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block489 : Valid 8011783 ⟨540516, 8011781, 18, 687, -303⟩ :=
  odd_advance (k := 8192) block488 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block490 : Valid 8028167 ⟨541541, 8028151, 30, 670, -303⟩ :=
  odd_advance (k := 8192) block489 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block491 : Valid 8044551 ⟨542557, 8044529, 22, 650, -303⟩ :=
  odd_advance (k := 8192) block490 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block492 : Valid 8060935 ⟨543604, 8060891, 10, 661, -303⟩ :=
  odd_advance (k := 8192) block491 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block493 : Valid 8077319 ⟨544629, 8077271, 12, 672, -303⟩ :=
  odd_advance (k := 8192) block492 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block494 : Valid 8093703 ⟨545637, 8093699, 10, 667, -303⟩ :=
  odd_advance (k := 8192) block493 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block495 : Valid 8110087 ⟨546645, 8110043, 10, 670, -303⟩ :=
  odd_advance (k := 8192) block494 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block496 : Valid 8126471 ⟨547711, 8126453, 4, 666, -303⟩ :=
  odd_advance (k := 8192) block495 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block497 : Valid 8142855 ⟨548711, 8142853, 14, 700, -303⟩ :=
  odd_advance (k := 8192) block496 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block498 : Valid 8159239 ⟨549752, 8159233, 14, 694, -303⟩ :=
  odd_advance (k := 8192) block497 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block499 : Valid 8175623 ⟨550772, 8175619, 42, 670, -303⟩ :=
  odd_advance (k := 8192) block498 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block500 : Valid 8192007 ⟨551814, 8192003, 12, 698, -303⟩ :=
  odd_advance (k := 8192) block499 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block501 : Valid 8208391 ⟨552857, 8208383, 6, 715, -303⟩ :=
  odd_advance (k := 8192) block500 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block502 : Valid 8224775 ⟨553882, 8224763, 12, 739, -303⟩ :=
  odd_advance (k := 8192) block501 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block503 : Valid 8241159 ⟨554924, 8241143, 4, 730, -303⟩ :=
  odd_advance (k := 8192) block502 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block504 : Valid 8257543 ⟨555941, 8257537, 6, 716, -303⟩ :=
  odd_advance (k := 8192) block503 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block505 : Valid 8273927 ⟨556957, 8273921, 22, 704, -303⟩ :=
  odd_advance (k := 8192) block504 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block506 : Valid 8290311 ⟨557991, 8290309, 12, 715, -303⟩ :=
  odd_advance (k := 8192) block505 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block507 : Valid 8306695 ⟨559034, 8306687, 6, 724, -303⟩ :=
  odd_advance (k := 8192) block506 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block508 : Valid 8323079 ⟨560058, 8323069, 26, 725, -303⟩ :=
  odd_advance (k := 8192) block507 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block509 : Valid 8339463 ⟨561069, 8339453, 4, 733, -303⟩ :=
  odd_advance (k := 8192) block508 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block510 : Valid 8355847 ⟨562128, 8355827, 10, 723, -303⟩ :=
  odd_advance (k := 8192) block509 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block511 : Valid 8372231 ⟨563125, 8372227, 8, 726, -303⟩ :=
  odd_advance (k := 8192) block510 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block512 : Valid 8388615 ⟨564162, 8388593, 6, 744, -303⟩ :=
  odd_advance (k := 8192) block511 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block513 : Valid 8404999 ⟨565184, 8404997, 4, 745, -303⟩ :=
  odd_advance (k := 8192) block512 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block514 : Valid 8421383 ⟨566213, 8421251, 10, 725, -303⟩ :=
  odd_advance (k := 8192) block513 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block515 : Valid 8437767 ⟨567227, 8437733, 6, 736, -303⟩ :=
  odd_advance (k := 8192) block514 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block516 : Valid 8454151 ⟨568233, 8454143, 4, 772, -303⟩ :=
  odd_advance (k := 8192) block515 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block517 : Valid 8470535 ⟨569251, 8470531, 24, 773, -303⟩ :=
  odd_advance (k := 8192) block516 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block518 : Valid 8486919 ⟨570304, 8486917, 14, 766, -303⟩ :=
  odd_advance (k := 8192) block517 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block519 : Valid 8503303 ⟨571333, 8503289, 6, 750, -303⟩ :=
  odd_advance (k := 8192) block518 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block520 : Valid 8519687 ⟨572365, 8519681, 34, 774, -303⟩ :=
  odd_advance (k := 8192) block519 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block521 : Valid 8536071 ⟨573414, 8536069, 26, 790, -303⟩ :=
  odd_advance (k := 8192) block520 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block522 : Valid 8552455 ⟨574441, 8552443, 6, 787, -303⟩ :=
  odd_advance (k := 8192) block521 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block523 : Valid 8568839 ⟨575459, 8568823, 36, 792, -303⟩ :=
  odd_advance (k := 8192) block522 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block524 : Valid 8585223 ⟨576519, 8585209, 18, 827, -303⟩ :=
  odd_advance (k := 8192) block523 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block525 : Valid 8601607 ⟨577540, 8601587, 6, 847, -303⟩ :=
  odd_advance (k := 8192) block524 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block526 : Valid 8617991 ⟨578579, 8617949, 6, 870, -303⟩ :=
  odd_advance (k := 8192) block525 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block527 : Valid 8634375 ⟨579591, 8634371, 12, 845, -303⟩ :=
  odd_advance (k := 8192) block526 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block528 : Valid 8650759 ⟨580619, 8650753, 26, 814, -303⟩ :=
  odd_advance (k := 8192) block527 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block529 : Valid 8667143 ⟨581656, 8667137, 16, 812, -303⟩ :=
  odd_advance (k := 8192) block528 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block530 : Valid 8683527 ⟨582667, 8683523, 6, 801, -303⟩ :=
  odd_advance (k := 8192) block529 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block531 : Valid 8699911 ⟨583705, 8699893, 14, 812, -303⟩ :=
  odd_advance (k := 8192) block530 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block532 : Valid 8716295 ⟨584751, 8716289, 6, 819, -303⟩ :=
  odd_advance (k := 8192) block531 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block533 : Valid 8732679 ⟨585791, 8732677, 24, 803, -303⟩ :=
  odd_advance (k := 8192) block532 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block534 : Valid 8749063 ⟨586798, 8749049, 30, 775, -303⟩ :=
  odd_advance (k := 8192) block533 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block535 : Valid 8765447 ⟨587844, 8765437, 8, 745, -303⟩ :=
  odd_advance (k := 8192) block534 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block536 : Valid 8781831 ⟨588866, 8781797, 4, 739, -303⟩ :=
  odd_advance (k := 8192) block535 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block537 : Valid 8798215 ⟨589895, 8798201, 28, 766, -303⟩ :=
  odd_advance (k := 8192) block536 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block538 : Valid 8814599 ⟨590909, 8814593, 16, 773, -303⟩ :=
  odd_advance (k := 8192) block537 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block539 : Valid 8830983 ⟨591932, 8830961, 4, 779, -303⟩ :=
  odd_advance (k := 8192) block538 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block540 : Valid 8847367 ⟨592936, 8847359, 6, 780, -303⟩ :=
  odd_advance (k := 8192) block539 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block541 : Valid 8863751 ⟨593957, 8863703, 6, 756, -303⟩ :=
  odd_advance (k := 8192) block540 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block542 : Valid 8880135 ⟨594979, 8880107, 6, 748, -303⟩ :=
  odd_advance (k := 8192) block541 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block543 : Valid 8896519 ⟨596001, 8896507, 20, 771, -303⟩ :=
  odd_advance (k := 8192) block542 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block544 : Valid 8912903 ⟨597015, 8912887, 24, 766, -303⟩ :=
  odd_advance (k := 8192) block543 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block545 : Valid 8929287 ⟨598070, 8929253, 22, 728, -303⟩ :=
  odd_advance (k := 8192) block544 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block546 : Valid 8945671 ⟨599086, 8945669, 6, 734, -303⟩ :=
  odd_advance (k := 8192) block545 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block547 : Valid 8962055 ⟨600099, 8962039, 12, 726, -303⟩ :=
  odd_advance (k := 8192) block546 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block548 : Valid 8978439 ⟨601107, 8978381, 4, 701, -303⟩ :=
  odd_advance (k := 8192) block547 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block549 : Valid 8994823 ⟨602154, 8994781, 2, 673, -303⟩ :=
  odd_advance (k := 8192) block548 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block550 : Valid 9011207 ⟨603142, 9011201, 18, 665, -303⟩ :=
  odd_advance (k := 8192) block549 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block551 : Valid 9027591 ⟨604155, 9027587, 28, 665, -303⟩ :=
  odd_advance (k := 8192) block550 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block552 : Valid 9043975 ⟨605169, 9043967, 4, 658, -303⟩ :=
  odd_advance (k := 8192) block551 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block553 : Valid 9060359 ⟨606181, 9060349, 26, 659, -303⟩ :=
  odd_advance (k := 8192) block552 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block554 : Valid 9076743 ⟨607197, 9076733, 10, 654, -303⟩ :=
  odd_advance (k := 8192) block553 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block555 : Valid 9093127 ⟨608243, 9093121, 12, 651, -303⟩ :=
  odd_advance (k := 8192) block554 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block556 : Valid 9109511 ⟨609267, 9109483, 14, 652, -303⟩ :=
  odd_advance (k := 8192) block555 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block557 : Valid 9125895 ⟨610262, 9125891, 4, 645, -303⟩ :=
  odd_advance (k := 8192) block556 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block558 : Valid 9142279 ⟨611305, 9142229, 22, 648, -303⟩ :=
  odd_advance (k := 8192) block557 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block559 : Valid 9158663 ⟨612311, 9158651, 52, 680, -303⟩ :=
  odd_advance (k := 8192) block558 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block560 : Valid 9175047 ⟨613333, 9175037, 24, 687, -303⟩ :=
  odd_advance (k := 8192) block559 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block561 : Valid 9191431 ⟨614373, 9191423, 6, 655, -303⟩ :=
  odd_advance (k := 8192) block560 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block562 : Valid 9207815 ⟨615392, 9207787, 14, 655, -303⟩ :=
  odd_advance (k := 8192) block561 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block563 : Valid 9224199 ⟨616438, 9224197, 6, 646, -303⟩ :=
  odd_advance (k := 8192) block562 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block564 : Valid 9240583 ⟨617463, 9240523, 14, 609, -303⟩ :=
  odd_advance (k := 8192) block563 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block565 : Valid 9256967 ⟨618492, 9256963, 6, 618, -303⟩ :=
  odd_advance (k := 8192) block564 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block566 : Valid 9273351 ⟨619510, 9273323, 6, 606, -303⟩ :=
  odd_advance (k := 8192) block565 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block567 : Valid 9289735 ⟨620525, 9289733, 70, 630, -303⟩ :=
  odd_advance (k := 8192) block566 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block568 : Valid 9306119 ⟨621558, 9306097, 18, 630, -303⟩ :=
  odd_advance (k := 8192) block567 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block569 : Valid 9322503 ⟨622560, 9322501, 8, 620, -303⟩ :=
  odd_advance (k := 8192) block568 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block570 : Valid 9338887 ⟨623600, 9338881, 18, 651, -303⟩ :=
  odd_advance (k := 8192) block569 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block571 : Valid 9355271 ⟨624624, 9355267, 18, 661, -303⟩ :=
  odd_advance (k := 8192) block570 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block572 : Valid 9371655 ⟨625656, 9371651, 22, 644, -303⟩ :=
  odd_advance (k := 8192) block571 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block573 : Valid 9388039 ⟨626658, 9388031, 24, 665, -303⟩ :=
  odd_advance (k := 8192) block572 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block574 : Valid 9404423 ⟨627669, 9404399, 6, 713, -303⟩ :=
  odd_advance (k := 8192) block573 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block575 : Valid 9420807 ⟨628687, 9420793, 36, 735, -303⟩ :=
  odd_advance (k := 8192) block574 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block576 : Valid 9437191 ⟨629686, 9437189, 10, 726, -303⟩ :=
  odd_advance (k := 8192) block575 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block577 : Valid 9453575 ⟨630704, 9453569, 10, 736, -303⟩ :=
  odd_advance (k := 8192) block576 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block578 : Valid 9469959 ⟨631719, 9469939, 2, 714, -303⟩ :=
  odd_advance (k := 8192) block577 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block579 : Valid 9486343 ⟨632731, 9486331, 14, 726, -303⟩ :=
  odd_advance (k := 8192) block578 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block580 : Valid 9502727 ⟨633755, 9502723, 2, 721, -303⟩ :=
  odd_advance (k := 8192) block579 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block581 : Valid 9519111 ⟨634771, 9519109, 36, 726, -303⟩ :=
  odd_advance (k := 8192) block580 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block582 : Valid 9535495 ⟨635803, 9535469, 18, 748, -303⟩ :=
  odd_advance (k := 8192) block581 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block583 : Valid 9551879 ⟨636803, 9551837, 4, 726, -303⟩ :=
  odd_advance (k := 8192) block582 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block584 : Valid 9568263 ⟨637820, 9568259, 40, 741, -303⟩ :=
  odd_advance (k := 8192) block583 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block585 : Valid 9584647 ⟨638885, 9584639, 6, 715, -303⟩ :=
  odd_advance (k := 8192) block584 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block586 : Valid 9601031 ⟨639915, 9601027, 14, 692, -303⟩ :=
  odd_advance (k := 8192) block585 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block587 : Valid 9617415 ⟨640926, 9617371, 2, 681, -303⟩ :=
  odd_advance (k := 8192) block586 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block588 : Valid 9633799 ⟨641939, 9633797, 10, 702, -303⟩ :=
  odd_advance (k := 8192) block587 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block589 : Valid 9650183 ⟨642972, 9650171, 4, 695, -303⟩ :=
  odd_advance (k := 8192) block588 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block590 : Valid 9666567 ⟨643991, 9666563, 12, 695, -303⟩ :=
  odd_advance (k := 8192) block589 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block591 : Valid 9682951 ⟨645019, 9682919, 18, 693, -303⟩ :=
  odd_advance (k := 8192) block590 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block592 : Valid 9699335 ⟨646005, 9699331, 8, 712, -303⟩ :=
  odd_advance (k := 8192) block591 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block593 : Valid 9715719 ⟨647024, 9715709, 12, 708, -303⟩ :=
  odd_advance (k := 8192) block592 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block594 : Valid 9732103 ⟨648052, 9732097, 6, 720, -303⟩ :=
  odd_advance (k := 8192) block593 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block595 : Valid 9748487 ⟨649083, 9748469, 12, 735, -303⟩ :=
  odd_advance (k := 8192) block594 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block596 : Valid 9764871 ⟨650081, 9764863, 14, 738, -303⟩ :=
  odd_advance (k := 8192) block595 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block597 : Valid 9781255 ⟨651087, 9781249, 12, 738, -303⟩ :=
  odd_advance (k := 8192) block596 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block598 : Valid 9797639 ⟨652113, 9797603, 52, 735, -303⟩ :=
  odd_advance (k := 8192) block597 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block599 : Valid 9814023 ⟨653128, 9813997, 26, 723, -303⟩ :=
  odd_advance (k := 8192) block598 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block600 : Valid 9830407 ⟨654169, 9830393, 16, 729, -303⟩ :=
  odd_advance (k := 8192) block599 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block601 : Valid 9846791 ⟨655159, 9846779, 36, 749, -303⟩ :=
  odd_advance (k := 8192) block600 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block602 : Valid 9863175 ⟨656180, 9863171, 22, 763, -303⟩ :=
  odd_advance (k := 8192) block601 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block603 : Valid 9879559 ⟨657175, 9879557, 36, 753, -303⟩ :=
  odd_advance (k := 8192) block602 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block604 : Valid 9895943 ⟨658197, 9895939, 50, 749, -303⟩ :=
  odd_advance (k := 8192) block603 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block605 : Valid 9912327 ⟨659196, 9912313, 2, 763, -303⟩ :=
  odd_advance (k := 8192) block604 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block606 : Valid 9928711 ⟨660195, 9928693, 14, 763, -303⟩ :=
  odd_advance (k := 8192) block605 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block607 : Valid 9945095 ⟨661226, 9945077, 6, 749, -303⟩ :=
  odd_advance (k := 8192) block606 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block608 : Valid 9961479 ⟨662225, 9961463, 4, 745, -303⟩ :=
  odd_advance (k := 8192) block607 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block609 : Valid 9977863 ⟨663238, 9977839, 20, 742, -303⟩ :=
  odd_advance (k := 8192) block608 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block610 : Valid 9994247 ⟨664227, 9994223, 4, 736, -303⟩ :=
  odd_advance (k := 8192) block609 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block611 : Valid 10010631 ⟨665236, 10010629, 36, 757, -303⟩ :=
  odd_advance (k := 8192) block610 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block612 : Valid 10027015 ⟨666269, 10027009, 30, 723, -303⟩ :=
  odd_advance (k := 8192) block611 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block613 : Valid 10043399 ⟨667291, 10043351, 4, 686, -303⟩ :=
  odd_advance (k := 8192) block612 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block614 : Valid 10059783 ⟨668322, 10059761, 4, 705, -303⟩ :=
  odd_advance (k := 8192) block613 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block615 : Valid 10076167 ⟨669331, 10076161, 2, 698, -303⟩ :=
  odd_advance (k := 8192) block614 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block616 : Valid 10092551 ⟨670352, 10092547, 8, 686, -303⟩ :=
  odd_advance (k := 8192) block615 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block617 : Valid 10108935 ⟨671367, 10108933, 6, 682, -303⟩ :=
  odd_advance (k := 8192) block616 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block618 : Valid 10125319 ⟨672389, 10125317, 10, 682, -303⟩ :=
  odd_advance (k := 8192) block617 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block619 : Valid 10141703 ⟨673401, 10141667, 36, 665, -303⟩ :=
  odd_advance (k := 8192) block618 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block620 : Valid 10158087 ⟨674424, 10158079, 2, 669, -303⟩ :=
  odd_advance (k := 8192) block619 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block621 : Valid 10174471 ⟨675423, 10174457, 4, 660, -303⟩ :=
  odd_advance (k := 8192) block620 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block622 : Valid 10190855 ⟨676426, 10190827, 8, 664, -303⟩ :=
  odd_advance (k := 8192) block621 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block623 : Valid 10207239 ⟨677425, 10207229, 28, 648, -303⟩ :=
  odd_advance (k := 8192) block622 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block624 : Valid 10223623 ⟨678427, 10223621, 4, 681, -303⟩ :=
  odd_advance (k := 8192) block623 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block625 : Valid 10240007 ⟨679460, 10239989, 16, 680, -303⟩ :=
  odd_advance (k := 8192) block624 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block626 : Valid 10256391 ⟨680469, 10256369, 16, 701, -303⟩ :=
  odd_advance (k := 8192) block625 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block627 : Valid 10272775 ⟨681497, 10272767, 4, 690, -303⟩ :=
  odd_advance (k := 8192) block626 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block628 : Valid 10289159 ⟨682512, 10289141, 12, 724, -303⟩ :=
  odd_advance (k := 8192) block627 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block629 : Valid 10305543 ⟨683511, 10305539, 18, 716, -303⟩ :=
  odd_advance (k := 8192) block628 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block630 : Valid 10321927 ⟨684517, 10321919, 18, 709, -303⟩ :=
  odd_advance (k := 8192) block629 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block631 : Valid 10338311 ⟨685552, 10338287, 18, 708, -303⟩ :=
  odd_advance (k := 8192) block630 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block632 : Valid 10354695 ⟨686546, 10354667, 10, 694, -303⟩ :=
  odd_advance (k := 8192) block631 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block633 : Valid 10371079 ⟨687583, 10371077, 18, 680, -303⟩ :=
  odd_advance (k := 8192) block632 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block634 : Valid 10387463 ⟨688587, 10387427, 30, 688, -303⟩ :=
  odd_advance (k := 8192) block633 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block635 : Valid 10403847 ⟨689631, 10403839, 8, 698, -303⟩ :=
  odd_advance (k := 8192) block634 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block636 : Valid 10420231 ⟨690645, 10420217, 34, 716, -303⟩ :=
  odd_advance (k := 8192) block635 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block637 : Valid 10436615 ⟨691663, 10436609, 6, 700, -303⟩ :=
  odd_advance (k := 8192) block636 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block638 : Valid 10452999 ⟨692668, 10452997, 24, 729, -303⟩ :=
  odd_advance (k := 8192) block637 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block639 : Valid 10469383 ⟨693706, 10469363, 42, 733, -303⟩ :=
  odd_advance (k := 8192) block638 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block640 : Valid 10485767 ⟨694715, 10485751, 20, 725, -303⟩ :=
  odd_advance (k := 8192) block639 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block641 : Valid 10502151 ⟨695741, 10502143, 12, 757, -303⟩ :=
  odd_advance (k := 8192) block640 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block642 : Valid 10518535 ⟨696755, 10518527, 4, 764, -303⟩ :=
  odd_advance (k := 8192) block641 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block643 : Valid 10534919 ⟨697748, 10534913, 10, 782, -303⟩ :=
  odd_advance (k := 8192) block642 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block644 : Valid 10551303 ⟨698782, 10551301, 38, 780, -303⟩ :=
  odd_advance (k := 8192) block643 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block645 : Valid 10567687 ⟨699809, 10567679, 6, 769, -303⟩ :=
  odd_advance (k := 8192) block644 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block646 : Valid 10584071 ⟨700801, 10584061, 32, 774, -303⟩ :=
  odd_advance (k := 8192) block645 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block647 : Valid 10600455 ⟨701814, 10600439, 28, 758, -303⟩ :=
  odd_advance (k := 8192) block646 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block648 : Valid 10616839 ⟨702825, 10616831, 40, 763, -303⟩ :=
  odd_advance (k := 8192) block647 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block649 : Valid 10633223 ⟨703836, 10633219, 26, 750, -303⟩ :=
  odd_advance (k := 8192) block648 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block650 : Valid 10649607 ⟨704868, 10649593, 12, 764, -303⟩ :=
  odd_advance (k := 8192) block649 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block651 : Valid 10665991 ⟨705867, 10665983, 4, 760, -303⟩ :=
  odd_advance (k := 8192) block650 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block652 : Valid 10682375 ⟨706918, 10682339, 22, 745, -303⟩ :=
  odd_advance (k := 8192) block651 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block653 : Valid 10698759 ⟨707937, 10698757, 26, 748, -303⟩ :=
  odd_advance (k := 8192) block652 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block654 : Valid 10715143 ⟨708965, 10715141, 4, 746, -303⟩ :=
  odd_advance (k := 8192) block653 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block655 : Valid 10731527 ⟨709966, 10731509, 10, 748, -303⟩ :=
  odd_advance (k := 8192) block654 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block656 : Valid 10747911 ⟨710975, 10747903, 14, 734, -303⟩ :=
  odd_advance (k := 8192) block655 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block657 : Valid 10764295 ⟨711975, 10764293, 82, 713, -303⟩ :=
  odd_advance (k := 8192) block656 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block658 : Valid 10780679 ⟨712974, 10780673, 12, 716, -303⟩ :=
  odd_advance (k := 8192) block657 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block659 : Valid 10797063 ⟨713970, 10797053, 10, 714, -303⟩ :=
  odd_advance (k := 8192) block658 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block660 : Valid 10813447 ⟨714997, 10813423, 20, 693, -303⟩ :=
  odd_advance (k := 8192) block659 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block661 : Valid 10829831 ⟨715980, 10829801, 30, 696, -303⟩ :=
  odd_advance (k := 8192) block660 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block662 : Valid 10846215 ⟨717018, 10846193, 34, 706, -303⟩ :=
  odd_advance (k := 8192) block661 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block663 : Valid 10862599 ⟨718038, 10862597, 6, 729, -303⟩ :=
  odd_advance (k := 8192) block662 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block664 : Valid 10878983 ⟨719035, 10878979, 18, 722, -303⟩ :=
  odd_advance (k := 8192) block663 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block665 : Valid 10895367 ⟨720039, 10895363, 4, 702, -303⟩ :=
  odd_advance (k := 8192) block664 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block666 : Valid 10911751 ⟨721069, 10911731, 34, 703, -303⟩ :=
  odd_advance (k := 8192) block665 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block667 : Valid 10928135 ⟨722087, 10928131, 30, 708, -303⟩ :=
  odd_advance (k := 8192) block666 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block668 : Valid 10944519 ⟨723103, 10944511, 2, 700, -303⟩ :=
  odd_advance (k := 8192) block667 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block669 : Valid 10960903 ⟨724116, 10960889, 18, 672, -303⟩ :=
  odd_advance (k := 8192) block668 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block670 : Valid 10977287 ⟨725123, 10977259, 8, 700, -303⟩ :=
  odd_advance (k := 8192) block669 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block671 : Valid 10993671 ⟨726127, 10993669, 32, 695, -303⟩ :=
  odd_advance (k := 8192) block670 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block672 : Valid 11010055 ⟨727127, 11010037, 8, 666, -303⟩ :=
  odd_advance (k := 8192) block671 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block673 : Valid 11026439 ⟨728125, 11026423, 26, 657, -303⟩ :=
  odd_advance (k := 8192) block672 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block674 : Valid 11042823 ⟨729130, 11042813, 6, 689, -303⟩ :=
  odd_advance (k := 8192) block673 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block675 : Valid 11059207 ⟨730170, 11059201, 14, 683, -303⟩ :=
  odd_advance (k := 8192) block674 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block676 : Valid 11075591 ⟨731185, 11075573, 6, 694, -303⟩ :=
  odd_advance (k := 8192) block675 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block677 : Valid 11091975 ⟨732204, 11091959, 12, 675, -303⟩ :=
  odd_advance (k := 8192) block676 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block678 : Valid 11108359 ⟨733216, 11108347, 6, 677, -303⟩ :=
  odd_advance (k := 8192) block677 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block679 : Valid 11124743 ⟨734213, 11124731, 4, 725, -303⟩ :=
  odd_advance (k := 8192) block678 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block680 : Valid 11141127 ⟨735202, 11141113, 2, 747, -303⟩ :=
  odd_advance (k := 8192) block679 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block681 : Valid 11157511 ⟨736234, 11157499, 6, 736, -303⟩ :=
  odd_advance (k := 8192) block680 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block682 : Valid 11173895 ⟨737254, 11173873, 14, 726, -303⟩ :=
  odd_advance (k := 8192) block681 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block683 : Valid 11190279 ⟨738274, 11190269, 18, 733, -303⟩ :=
  odd_advance (k := 8192) block682 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block684 : Valid 11206663 ⟨739283, 11206649, 22, 734, -303⟩ :=
  odd_advance (k := 8192) block683 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block685 : Valid 11223047 ⟨740276, 11223031, 24, 746, -303⟩ :=
  odd_advance (k := 8192) block684 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block686 : Valid 11239431 ⟨741276, 11239429, 2, 722, -303⟩ :=
  odd_advance (k := 8192) block685 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block687 : Valid 11255815 ⟨742309, 11255813, 22, 718, -303⟩ :=
  odd_advance (k := 8192) block686 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block688 : Valid 11272199 ⟨743287, 11272193, 12, 748, -303⟩ :=
  odd_advance (k := 8192) block687 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block689 : Valid 11288583 ⟨744299, 11288579, 12, 752, -303⟩ :=
  odd_advance (k := 8192) block688 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block690 : Valid 11304967 ⟨745299, 11304961, 2, 742, -303⟩ :=
  odd_advance (k := 8192) block689 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block691 : Valid 11321351 ⟨746316, 11321347, 18, 756, -303⟩ :=
  odd_advance (k := 8192) block690 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block692 : Valid 11337735 ⟨747322, 11337727, 26, 780, -303⟩ :=
  odd_advance (k := 8192) block691 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block693 : Valid 11354119 ⟨748328, 11354099, 18, 772, -303⟩ :=
  odd_advance (k := 8192) block692 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block694 : Valid 11370503 ⟨749316, 11370497, 48, 792, -303⟩ :=
  odd_advance (k := 8192) block693 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block695 : Valid 11386887 ⟨750331, 11386883, 6, 759, -303⟩ :=
  odd_advance (k := 8192) block694 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block696 : Valid 11403271 ⟨751332, 11403247, 26, 757, -303⟩ :=
  odd_advance (k := 8192) block695 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block697 : Valid 11419655 ⟨752342, 11419651, 18, 766, -303⟩ :=
  odd_advance (k := 8192) block696 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block698 : Valid 11436039 ⟨753326, 11436023, 10, 760, -303⟩ :=
  odd_advance (k := 8192) block697 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block699 : Valid 11452423 ⟨754334, 11452403, 16, 772, -303⟩ :=
  odd_advance (k := 8192) block698 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block700 : Valid 11468807 ⟨755375, 11468801, 4, 769, -303⟩ :=
  odd_advance (k := 8192) block699 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block701 : Valid 11485191 ⟨756374, 11485157, 6, 772, -303⟩ :=
  odd_advance (k := 8192) block700 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block702 : Valid 11501575 ⟨757391, 11501569, 12, 780, -303⟩ :=
  odd_advance (k := 8192) block701 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block703 : Valid 11517959 ⟨758371, 11517953, 4, 785, -303⟩ :=
  odd_advance (k := 8192) block702 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block704 : Valid 11534343 ⟨759400, 11534329, 20, 798, -303⟩ :=
  odd_advance (k := 8192) block703 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block705 : Valid 11550727 ⟨760434, 11550719, 6, 795, -303⟩ :=
  odd_advance (k := 8192) block704 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block706 : Valid 11567111 ⟨761444, 11567099, 22, 797, -303⟩ :=
  odd_advance (k := 8192) block705 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block707 : Valid 11583495 ⟨762447, 11583493, 30, 794, -303⟩ :=
  odd_advance (k := 8192) block706 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block708 : Valid 11599879 ⟨763448, 11599873, 6, 787, -303⟩ :=
  odd_advance (k := 8192) block707 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block709 : Valid 11616263 ⟨764502, 11616251, 4, 797, -303⟩ :=
  odd_advance (k := 8192) block708 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block710 : Valid 11632647 ⟨765517, 11632637, 4, 770, -303⟩ :=
  odd_advance (k := 8192) block709 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block711 : Valid 11649031 ⟨766490, 11649023, 10, 783, -303⟩ :=
  odd_advance (k := 8192) block710 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block712 : Valid 11665415 ⟨767513, 11665403, 12, 765, -303⟩ :=
  odd_advance (k := 8192) block711 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block713 : Valid 11681799 ⟨768488, 11681779, 2, 775, -303⟩ :=
  odd_advance (k := 8192) block712 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block714 : Valid 11698183 ⟨769516, 11698171, 54, 785, -303⟩ :=
  odd_advance (k := 8192) block713 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block715 : Valid 11714567 ⟨770518, 11714539, 8, 788, -303⟩ :=
  odd_advance (k := 8192) block714 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block716 : Valid 11730951 ⟨771517, 11730949, 18, 775, -303⟩ :=
  odd_advance (k := 8192) block715 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block717 : Valid 11747335 ⟨772529, 11747317, 20, 787, -303⟩ :=
  odd_advance (k := 8192) block716 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block718 : Valid 11763719 ⟨773527, 11763707, 16, 791, -303⟩ :=
  odd_advance (k := 8192) block717 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block719 : Valid 11780103 ⟨774522, 11780101, 20, 763, -303⟩ :=
  odd_advance (k := 8192) block718 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block720 : Valid 11796487 ⟨775548, 11796469, 2, 765, -303⟩ :=
  odd_advance (k := 8192) block719 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block721 : Valid 11812871 ⟨776558, 11812849, 30, 776, -303⟩ :=
  odd_advance (k := 8192) block720 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block722 : Valid 11829255 ⟨777578, 11829253, 26, 792, -303⟩ :=
  odd_advance (k := 8192) block721 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block723 : Valid 11845639 ⟨778538, 11845619, 10, 805, -303⟩ :=
  odd_advance (k := 8192) block722 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block724 : Valid 11862023 ⟨779562, 11862013, 6, 808, -303⟩ :=
  odd_advance (k := 8192) block723 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block725 : Valid 11878407 ⟨780581, 11878403, 16, 808, -303⟩ :=
  odd_advance (k := 8192) block724 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block726 : Valid 11894791 ⟨781574, 11894767, 8, 803, -303⟩ :=
  odd_advance (k := 8192) block725 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block727 : Valid 11911175 ⟨782591, 11911127, 6, 828, -303⟩ :=
  odd_advance (k := 8192) block726 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block728 : Valid 11927559 ⟨783617, 11927551, 18, 812, -303⟩ :=
  odd_advance (k := 8192) block727 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block729 : Valid 11943943 ⟨784612, 11943941, 12, 818, -303⟩ :=
  odd_advance (k := 8192) block728 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block730 : Valid 11960327 ⟨785646, 11960309, 12, 802, -303⟩ :=
  odd_advance (k := 8192) block729 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block731 : Valid 11976711 ⟨786639, 11976703, 6, 796, -303⟩ :=
  odd_advance (k := 8192) block730 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block732 : Valid 11993095 ⟨787642, 11993083, 6, 822, -303⟩ :=
  odd_advance (k := 8192) block731 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block733 : Valid 12009479 ⟨788621, 12009469, 26, 764, -303⟩ :=
  odd_advance (k := 8192) block732 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block734 : Valid 12025863 ⟨789634, 12025823, 10, 760, -303⟩ :=
  odd_advance (k := 8192) block733 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block735 : Valid 12042247 ⟨790634, 12042241, 44, 723, -303⟩ :=
  odd_advance (k := 8192) block734 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block736 : Valid 12058631 ⟨791651, 12058621, 12, 713, -303⟩ :=
  odd_advance (k := 8192) block735 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block737 : Valid 12075015 ⟨792660, 12075001, 12, 691, -303⟩ :=
  odd_advance (k := 8192) block736 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block738 : Valid 12091399 ⟨793649, 12091381, 2, 713, -303⟩ :=
  odd_advance (k := 8192) block737 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block739 : Valid 12107783 ⟨794639, 12107759, 10, 741, -303⟩ :=
  odd_advance (k := 8192) block738 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block740 : Valid 12124167 ⟨795652, 12124163, 6, 761, -303⟩ :=
  odd_advance (k := 8192) block739 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block741 : Valid 12140551 ⟨796654, 12140549, 6, 733, -303⟩ :=
  odd_advance (k := 8192) block740 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block742 : Valid 12156935 ⟨797671, 12156899, 52, 726, -303⟩ :=
  odd_advance (k := 8192) block741 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block743 : Valid 12173319 ⟨798663, 12173303, 4, 721, -303⟩ :=
  odd_advance (k := 8192) block742 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block744 : Valid 12189703 ⟨799657, 12189677, 30, 744, -303⟩ :=
  odd_advance (k := 8192) block743 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block745 : Valid 12206087 ⟨800645, 12206081, 24, 747, -303⟩ :=
  odd_advance (k := 8192) block744 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block746 : Valid 12222471 ⟨801663, 12222461, 28, 726, -303⟩ :=
  odd_advance (k := 8192) block745 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block747 : Valid 12238855 ⟨802684, 12238843, 44, 720, -303⟩ :=
  odd_advance (k := 8192) block746 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block748 : Valid 12255239 ⟨803670, 12255227, 48, 711, -303⟩ :=
  odd_advance (k := 8192) block747 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block749 : Valid 12271623 ⟨804683, 12271621, 8, 721, -303⟩ :=
  odd_advance (k := 8192) block748 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block750 : Valid 12288007 ⟨805679, 12287999, 6, 726, -303⟩ :=
  odd_advance (k := 8192) block749 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block751 : Valid 12304391 ⟨806701, 12304373, 10, 735, -303⟩ :=
  odd_advance (k := 8192) block750 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block752 : Valid 12320775 ⟨807738, 12320773, 20, 706, -303⟩ :=
  odd_advance (k := 8192) block751 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block753 : Valid 12337159 ⟨808715, 12337133, 24, 723, -303⟩ :=
  odd_advance (k := 8192) block752 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block754 : Valid 12353543 ⟨809704, 12353533, 12, 707, -303⟩ :=
  odd_advance (k := 8192) block753 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block755 : Valid 12369927 ⟨810772, 12369919, 32, 686, -303⟩ :=
  odd_advance (k := 8192) block754 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block756 : Valid 12386311 ⟨811761, 12386299, 6, 666, -303⟩ :=
  odd_advance (k := 8192) block755 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block757 : Valid 12402695 ⟨812762, 12402679, 12, 674, -303⟩ :=
  odd_advance (k := 8192) block756 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block758 : Valid 12419079 ⟨813782, 12419063, 42, 711, -303⟩ :=
  odd_advance (k := 8192) block757 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block759 : Valid 12435463 ⟨814785, 12435431, 10, 679, -303⟩ :=
  odd_advance (k := 8192) block758 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block760 : Valid 12451847 ⟨815781, 12451843, 2, 680, -303⟩ :=
  odd_advance (k := 8192) block759 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block761 : Valid 12468231 ⟨816778, 12468229, 2, 643, -303⟩ :=
  odd_advance (k := 8192) block760 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block762 : Valid 12484615 ⟨817804, 12484609, 6, 636, -303⟩ :=
  odd_advance (k := 8192) block761 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block763 : Valid 12500999 ⟨818755, 12500989, 12, 631, -303⟩ :=
  odd_advance (k := 8192) block762 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block764 : Valid 12517383 ⟨819767, 12517339, 20, 661, -303⟩ :=
  odd_advance (k := 8192) block763 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block765 : Valid 12533767 ⟨820782, 12533753, 16, 689, -303⟩ :=
  odd_advance (k := 8192) block764 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block766 : Valid 12550151 ⟨821758, 12550147, 24, 703, -303⟩ :=
  odd_advance (k := 8192) block765 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block767 : Valid 12566535 ⟨822737, 12566509, 36, 685, -303⟩ :=
  odd_advance (k := 8192) block766 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block768 : Valid 12582919 ⟨823749, 12582917, 24, 685, -303⟩ :=
  odd_advance (k := 8192) block767 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block769 : Valid 12599303 ⟨824752, 12599297, 66, 677, -303⟩ :=
  odd_advance (k := 8192) block768 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block770 : Valid 12615687 ⟨825768, 12615653, 30, 689, -303⟩ :=
  odd_advance (k := 8192) block769 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block771 : Valid 12632071 ⟨826787, 12632057, 6, 689, -303⟩ :=
  odd_advance (k := 8192) block770 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block772 : Valid 12648455 ⟨827785, 12648451, 12, 682, -303⟩ :=
  odd_advance (k := 8192) block771 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block773 : Valid 12664839 ⟨828769, 12664829, 22, 695, -303⟩ :=
  odd_advance (k := 8192) block772 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block774 : Valid 12681223 ⟨829785, 12681217, 8, 693, -303⟩ :=
  odd_advance (k := 8192) block773 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block775 : Valid 12697607 ⟨830773, 12697579, 36, 699, -303⟩ :=
  odd_advance (k := 8192) block774 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block776 : Valid 12713991 ⟨831786, 12713989, 30, 686, -303⟩ :=
  odd_advance (k := 8192) block775 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block777 : Valid 12730375 ⟨832798, 12730363, 14, 697, -303⟩ :=
  odd_advance (k := 8192) block776 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block778 : Valid 12746759 ⟨833831, 12746737, 26, 646, -303⟩ :=
  odd_advance (k := 8192) block777 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block779 : Valid 12763143 ⟨834839, 12763133, 10, 636, -303⟩ :=
  odd_advance (k := 8192) block778 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block780 : Valid 12779527 ⟨835854, 12779483, 34, 616, -303⟩ :=
  odd_advance (k := 8192) block779 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block781 : Valid 12795911 ⟨836832, 12795907, 30, 597, -303⟩ :=
  odd_advance (k := 8192) block780 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block782 : Valid 12812295 ⟨837842, 12812291, 48, 575, -303⟩ :=
  odd_advance (k := 8192) block781 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block783 : Valid 12828679 ⟨838844, 12828661, 12, 581, -303⟩ :=
  odd_advance (k := 8192) block782 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block784 : Valid 12845063 ⟨839844, 12845033, 46, 592, -303⟩ :=
  odd_advance (k := 8192) block783 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block785 : Valid 12861447 ⟨840866, 12861427, 6, 614, -303⟩ :=
  odd_advance (k := 8192) block784 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block786 : Valid 12877831 ⟨841863, 12877807, 50, 624, -303⟩ :=
  odd_advance (k := 8192) block785 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block787 : Valid 12894215 ⟨842860, 12894197, 10, 628, -303⟩ :=
  odd_advance (k := 8192) block786 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block788 : Valid 12910599 ⟨843827, 12910591, 14, 634, -303⟩ :=
  odd_advance (k := 8192) block787 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block789 : Valid 12926983 ⟨844809, 12926981, 24, 646, -303⟩ :=
  odd_advance (k := 8192) block788 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block790 : Valid 12943367 ⟨845799, 12943327, 30, 671, -303⟩ :=
  odd_advance (k := 8192) block789 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block791 : Valid 12959751 ⟨846797, 12959677, 8, 672, -303⟩ :=
  odd_advance (k := 8192) block790 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block792 : Valid 12976135 ⟨847798, 12976121, 12, 686, -303⟩ :=
  odd_advance (k := 8192) block791 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block793 : Valid 12992519 ⟨848776, 12992501, 12, 670, -303⟩ :=
  odd_advance (k := 8192) block792 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block794 : Valid 13008903 ⟨849801, 13008883, 2, 667, -303⟩ :=
  odd_advance (k := 8192) block793 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block795 : Valid 13025287 ⟨850803, 13025267, 36, 700, -303⟩ :=
  odd_advance (k := 8192) block794 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block796 : Valid 13041671 ⟨851787, 13041661, 14, 684, -303⟩ :=
  odd_advance (k := 8192) block795 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block797 : Valid 13058055 ⟨852776, 13058029, 18, 688, -303⟩ :=
  odd_advance (k := 8192) block796 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block798 : Valid 13074439 ⟨853752, 13074433, 6, 671, -303⟩ :=
  odd_advance (k := 8192) block797 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block799 : Valid 13090823 ⟨854734, 13090793, 22, 676, -303⟩ :=
  odd_advance (k := 8192) block798 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block800 : Valid 13107207 ⟨855731, 13107197, 6, 648, -303⟩ :=
  odd_advance (k := 8192) block799 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block801 : Valid 13123591 ⟨856716, 13123589, 12, 630, -303⟩ :=
  odd_advance (k := 8192) block800 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block802 : Valid 13139975 ⟨857729, 13139947, 6, 621, -303⟩ :=
  odd_advance (k := 8192) block801 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block803 : Valid 13156359 ⟨858720, 13156357, 20, 607, -303⟩ :=
  odd_advance (k := 8192) block802 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block804 : Valid 13172743 ⟨859708, 13172729, 12, 628, -303⟩ :=
  odd_advance (k := 8192) block803 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block805 : Valid 13189127 ⟨860729, 13189091, 4, 627, -303⟩ :=
  odd_advance (k := 8192) block804 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block806 : Valid 13205511 ⟨861740, 13205509, 32, 648, -303⟩ :=
  odd_advance (k := 8192) block805 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block807 : Valid 13221895 ⟨862737, 13221881, 4, 653, -303⟩ :=
  odd_advance (k := 8192) block806 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block808 : Valid 13238279 ⟨863735, 13238273, 10, 600, -303⟩ :=
  odd_advance (k := 8192) block807 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block809 : Valid 13254663 ⟨864738, 13254649, 8, 610, -303⟩ :=
  odd_advance (k := 8192) block808 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block810 : Valid 13271047 ⟨865711, 13271039, 10, 631, -303⟩ :=
  odd_advance (k := 8192) block809 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block811 : Valid 13287431 ⟨866727, 13287397, 8, 632, -303⟩ :=
  odd_advance (k := 8192) block810 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block812 : Valid 13303815 ⟨867718, 13303811, 12, 636, -303⟩ :=
  odd_advance (k := 8192) block811 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block813 : Valid 13320199 ⟨868735, 13320191, 22, 599, -303⟩ :=
  odd_advance (k := 8192) block812 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block814 : Valid 13336583 ⟨869725, 13336577, 6, 610, -303⟩ :=
  odd_advance (k := 8192) block813 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block815 : Valid 13352967 ⟨870711, 13352959, 30, 610, -303⟩ :=
  odd_advance (k := 8192) block814 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block816 : Valid 13369351 ⟨871734, 13369333, 44, 602, -303⟩ :=
  odd_advance (k := 8192) block815 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block817 : Valid 13385735 ⟨872717, 13385731, 32, 599, -303⟩ :=
  odd_advance (k := 8192) block816 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block818 : Valid 13402119 ⟨873727, 13402099, 36, 592, -303⟩ :=
  odd_advance (k := 8192) block817 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block819 : Valid 13418503 ⟨874707, 13418501, 22, 602, -303⟩ :=
  odd_advance (k := 8192) block818 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block820 : Valid 13434887 ⟨875702, 13434853, 2, 618, -303⟩ :=
  odd_advance (k := 8192) block819 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block821 : Valid 13451271 ⟨876691, 13451257, 20, 624, -303⟩ :=
  odd_advance (k := 8192) block820 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block822 : Valid 13467655 ⟨877667, 13467653, 6, 625, -303⟩ :=
  odd_advance (k := 8192) block821 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block823 : Valid 13484039 ⟨878664, 13484017, 6, 617, -303⟩ :=
  odd_advance (k := 8192) block822 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block824 : Valid 13500423 ⟨879662, 13500419, 46, 652, -303⟩ :=
  odd_advance (k := 8192) block823 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block825 : Valid 13516807 ⟨880641, 13516787, 28, 662, -303⟩ :=
  odd_advance (k := 8192) block824 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block826 : Valid 13533191 ⟨881638, 13533161, 10, 667, -303⟩ :=
  odd_advance (k := 8192) block825 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block827 : Valid 13549575 ⟨882624, 13549559, 18, 641, -303⟩ :=
  odd_advance (k := 8192) block826 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block828 : Valid 13565959 ⟨883619, 13565953, 56, 611, -303⟩ :=
  odd_advance (k := 8192) block827 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block829 : Valid 13582343 ⟨884621, 13582297, 6, 617, -303⟩ :=
  odd_advance (k := 8192) block828 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block830 : Valid 13598727 ⟨885625, 13598719, 26, 574, -303⟩ :=
  odd_advance (k := 8192) block829 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block831 : Valid 13615111 ⟨886658, 13615109, 10, 582, -303⟩ :=
  odd_advance (k := 8192) block830 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block832 : Valid 13631495 ⟨887643, 13631491, 2, 583, -303⟩ :=
  odd_advance (k := 8192) block831 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block833 : Valid 13647879 ⟨888639, 13647869, 6, 581, -303⟩ :=
  odd_advance (k := 8192) block832 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block834 : Valid 13664263 ⟨889642, 13664257, 6, 587, -303⟩ :=
  odd_advance (k := 8192) block833 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block835 : Valid 13680647 ⟨890670, 13680643, 6, 592, -303⟩ :=
  odd_advance (k := 8192) block834 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block836 : Valid 13697031 ⟨891662, 13697023, 20, 591, -303⟩ :=
  odd_advance (k := 8192) block835 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block837 : Valid 13713415 ⟨892650, 13713397, 6, 596, -303⟩ :=
  odd_advance (k := 8192) block836 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block838 : Valid 13729799 ⟨893651, 13729783, 24, 608, -303⟩ :=
  odd_advance (k := 8192) block837 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block839 : Valid 13746183 ⟨894633, 13746181, 2, 632, -303⟩ :=
  odd_advance (k := 8192) block838 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block840 : Valid 13762567 ⟨895637, 13762549, 2, 633, -303⟩ :=
  odd_advance (k := 8192) block839 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block841 : Valid 13778951 ⟨896614, 13778929, 2, 601, -303⟩ :=
  odd_advance (k := 8192) block840 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block842 : Valid 13795335 ⟨897664, 13795307, 16, 629, -303⟩ :=
  odd_advance (k := 8192) block841 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block843 : Valid 13811719 ⟨898651, 13811713, 26, 641, -303⟩ :=
  odd_advance (k := 8192) block842 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block844 : Valid 13828103 ⟨899637, 13828093, 2, 640, -303⟩ :=
  odd_advance (k := 8192) block843 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block845 : Valid 13844487 ⟨900645, 13844471, 22, 651, -303⟩ :=
  odd_advance (k := 8192) block844 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block846 : Valid 13860871 ⟨901651, 13860859, 2, 645, -303⟩ :=
  odd_advance (k := 8192) block845 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block847 : Valid 13877255 ⟨902655, 13877251, 2, 639, -303⟩ :=
  odd_advance (k := 8192) block846 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block848 : Valid 13893639 ⟨903648, 13893637, 24, 649, -303⟩ :=
  odd_advance (k := 8192) block847 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block849 : Valid 13910023 ⟨904678, 13910003, 4, 646, -303⟩ :=
  odd_advance (k := 8192) block848 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block850 : Valid 13926407 ⟨905678, 13926403, 12, 646, -303⟩ :=
  odd_advance (k := 8192) block849 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block851 : Valid 13942791 ⟨906668, 13942783, 14, 666, -303⟩ :=
  odd_advance (k := 8192) block850 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block852 : Valid 13959175 ⟨907633, 13959163, 12, 645, -303⟩ :=
  odd_advance (k := 8192) block851 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block853 : Valid 13975559 ⟨908608, 13975541, 4, 636, -303⟩ :=
  odd_advance (k := 8192) block852 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block854 : Valid 13991943 ⟨909581, 13991933, 22, 650, -303⟩ :=
  odd_advance (k := 8192) block853 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block855 : Valid 14008327 ⟨910567, 14008307, 34, 658, -303⟩ :=
  odd_advance (k := 8192) block854 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block856 : Valid 14024711 ⟨911572, 14024707, 36, 635, -303⟩ :=
  odd_advance (k := 8192) block855 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block857 : Valid 14041095 ⟨912578, 14041087, 6, 610, -303⟩ :=
  odd_advance (k := 8192) block856 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block858 : Valid 14057479 ⟨913537, 14057467, 26, 571, -303⟩ :=
  odd_advance (k := 8192) block857 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block859 : Valid 14073863 ⟨914550, 14073853, 6, 576, -303⟩ :=
  odd_advance (k := 8192) block858 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block860 : Valid 14090247 ⟨915555, 14090239, 6, 589, -303⟩ :=
  odd_advance (k := 8192) block859 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block861 : Valid 14106631 ⟨916543, 14106619, 8, 554, -303⟩ :=
  odd_advance (k := 8192) block860 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block862 : Valid 14123015 ⟨917563, 14123009, 6, 554, -303⟩ :=
  odd_advance (k := 8192) block861 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block863 : Valid 14139399 ⟨918562, 14139397, 36, 536, -303⟩ :=
  odd_advance (k := 8192) block862 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block864 : Valid 14155783 ⟨919552, 14155777, 14, 533, -303⟩ :=
  odd_advance (k := 8192) block863 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block865 : Valid 14172167 ⟨920541, 14172161, 30, 534, -303⟩ :=
  odd_advance (k := 8192) block864 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block866 : Valid 14188551 ⟨921520, 14188549, 20, 524, -303⟩ :=
  odd_advance (k := 8192) block865 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block867 : Valid 14204935 ⟨922480, 14204923, 6, 514, -303⟩ :=
  odd_advance (k := 8192) block866 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block868 : Valid 14221319 ⟨923485, 14221309, 12, 535, -303⟩ :=
  odd_advance (k := 8192) block867 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block869 : Valid 14237703 ⟨924489, 14237681, 4, 533, -303⟩ :=
  odd_advance (k := 8192) block868 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block870 : Valid 14254087 ⟨925476, 14254073, 114, 529, -303⟩ :=
  odd_advance (k := 8192) block869 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block871 : Valid 14270471 ⟨926478, 14270467, 6, 541, -303⟩ :=
  odd_advance (k := 8192) block870 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block872 : Valid 14286855 ⟨927495, 14286809, 10, 529, -303⟩ :=
  odd_advance (k := 8192) block871 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block873 : Valid 14303239 ⟨928481, 14303221, 8, 553, -303⟩ :=
  odd_advance (k := 8192) block872 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block874 : Valid 14319623 ⟨929499, 14319601, 18, 532, -303⟩ :=
  odd_advance (k := 8192) block873 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block875 : Valid 14336007 ⟨930476, 14335963, 2, 533, -303⟩ :=
  odd_advance (k := 8192) block874 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block876 : Valid 14352391 ⟨931494, 14352389, 22, 538, -303⟩ :=
  odd_advance (k := 8192) block875 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block877 : Valid 14368775 ⟨932504, 14368763, 16, 555, -303⟩ :=
  odd_advance (k := 8192) block876 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block878 : Valid 14385159 ⟨933519, 14385139, 18, 569, -303⟩ :=
  odd_advance (k := 8192) block877 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block879 : Valid 14401543 ⟨934528, 14401529, 6, 568, -303⟩ :=
  odd_advance (k := 8192) block878 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block880 : Valid 14417927 ⟨935511, 14417881, 12, 568, -303⟩ :=
  odd_advance (k := 8192) block879 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block881 : Valid 14434311 ⟨936493, 14434307, 10, 554, -303⟩ :=
  odd_advance (k := 8192) block880 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block882 : Valid 14450695 ⟨937485, 14450669, 28, 515, -303⟩ :=
  odd_advance (k := 8192) block881 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block883 : Valid 14467079 ⟨938464, 14467021, 12, 503, -303⟩ :=
  odd_advance (k := 8192) block882 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block884 : Valid 14483463 ⟨939485, 14483437, 6, 493, -303⟩ :=
  odd_advance (k := 8192) block883 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block885 : Valid 14499847 ⟨940447, 14499841, 2, 494, -303⟩ :=
  odd_advance (k := 8192) block884 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block886 : Valid 14516231 ⟨941433, 14516219, 6, 489, -303⟩ :=
  odd_advance (k := 8192) block885 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block887 : Valid 14532615 ⟨942432, 14532613, 2, 484, -303⟩ :=
  odd_advance (k := 8192) block886 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block888 : Valid 14548999 ⟨943417, 14548997, 18, 499, -303⟩ :=
  odd_advance (k := 8192) block887 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block889 : Valid 14565383 ⟨944424, 14565367, 8, 495, -303⟩ :=
  odd_advance (k := 8192) block888 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block890 : Valid 14581767 ⟨945437, 14581757, 18, 503, -303⟩ :=
  odd_advance (k := 8192) block889 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block891 : Valid 14598151 ⟨946444, 14598127, 18, 514, -303⟩ :=
  odd_advance (k := 8192) block890 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block892 : Valid 14614535 ⟨947404, 14614507, 18, 515, -303⟩ :=
  odd_advance (k := 8192) block891 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block893 : Valid 14630919 ⟨948378, 14630909, 22, 546, -303⟩ :=
  odd_advance (k := 8192) block892 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block894 : Valid 14647303 ⟨949354, 14647273, 6, 543, -303⟩ :=
  odd_advance (k := 8192) block893 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block895 : Valid 14663687 ⟨950348, 14663681, 22, 529, -303⟩ :=
  odd_advance (k := 8192) block894 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block896 : Valid 14680071 ⟨951351, 14680067, 4, 516, -303⟩ :=
  odd_advance (k := 8192) block895 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block897 : Valid 14696455 ⟨952364, 14696447, 16, 511, -303⟩ :=
  odd_advance (k := 8192) block896 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block898 : Valid 14712839 ⟨953341, 14712811, 12, 483, -303⟩ :=
  odd_advance (k := 8192) block897 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block899 : Valid 14729223 ⟨954338, 14729207, 4, 490, -303⟩ :=
  odd_advance (k := 8192) block898 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block900 : Valid 14745607 ⟨955331, 14745559, 12, 486, -303⟩ :=
  odd_advance (k := 8192) block899 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block901 : Valid 14761991 ⟨956332, 14761961, 24, 483, -303⟩ :=
  odd_advance (k := 8192) block900 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block902 : Valid 14778375 ⟨957356, 14778373, 6, 476, -303⟩ :=
  odd_advance (k := 8192) block901 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block903 : Valid 14794759 ⟨958331, 14794729, 8, 458, -303⟩ :=
  odd_advance (k := 8192) block902 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block904 : Valid 14811143 ⟨959332, 14811133, 26, 471, -303⟩ :=
  odd_advance (k := 8192) block903 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block905 : Valid 14827527 ⟨960315, 14827523, 12, 476, -303⟩ :=
  odd_advance (k := 8192) block904 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block906 : Valid 14843911 ⟨961332, 14843903, 6, 494, -303⟩ :=
  odd_advance (k := 8192) block905 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block907 : Valid 14860295 ⟨962306, 14860283, 34, 470, -303⟩ :=
  odd_advance (k := 8192) block906 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block908 : Valid 14876679 ⟨963300, 14876657, 6, 425, -303⟩ :=
  odd_advance (k := 8192) block907 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block909 : Valid 14893063 ⟨964274, 14893057, 8, 411, -303⟩ :=
  odd_advance (k := 8192) block908 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block910 : Valid 14909447 ⟨965250, 14909441, 12, 361, -303⟩ :=
  odd_advance (k := 8192) block909 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block911 : Valid 14925831 ⟨966233, 14925829, 8, 347, -303⟩ :=
  odd_advance (k := 8192) block910 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block912 : Valid 14942215 ⟨967230, 14942209, 12, 349, -303⟩ :=
  odd_advance (k := 8192) block911 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block913 : Valid 14958599 ⟨968237, 14958569, 42, 369, -303⟩ :=
  odd_advance (k := 8192) block912 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block914 : Valid 14974983 ⟨969196, 14974979, 48, 382, -303⟩ :=
  odd_advance (k := 8192) block913 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block915 : Valid 14991367 ⟨970174, 14991349, 36, 371, -303⟩ :=
  odd_advance (k := 8192) block914 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block916 : Valid 15007751 ⟨971172, 15007723, 2, 366, -303⟩ :=
  odd_advance (k := 8192) block915 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block917 : Valid 15024135 ⟨972165, 15024133, 2, 345, -303⟩ :=
  odd_advance (k := 8192) block916 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block918 : Valid 15040519 ⟨973167, 15040489, 20, 352, -303⟩ :=
  odd_advance (k := 8192) block917 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block919 : Valid 15056903 ⟨974158, 15056869, 8, 317, -303⟩ :=
  odd_advance (k := 8192) block918 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block920 : Valid 15073287 ⟨975128, 15073277, 60, 320, -303⟩ :=
  odd_advance (k := 8192) block919 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block921 : Valid 15089671 ⟨976130, 15089651, 12, 308, -303⟩ :=
  odd_advance (k := 8192) block920 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block922 : Valid 15106055 ⟨977117, 15106051, 8, 313, -303⟩ :=
  odd_advance (k := 8192) block921 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block923 : Valid 15122439 ⟨978098, 15122413, 6, 301, -303⟩ :=
  odd_advance (k := 8192) block922 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block924 : Valid 15138823 ⟨979097, 15138821, 28, 291, -303⟩ :=
  odd_advance (k := 8192) block923 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block925 : Valid 15155207 ⟨980073, 15155167, 36, 269, -303⟩ :=
  odd_advance (k := 8192) block924 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block926 : Valid 15171591 ⟨981099, 15171539, 16, 230, -303⟩ :=
  odd_advance (k := 8192) block925 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block927 : Valid 15187975 ⟨982055, 15187943, 10, 224, -303⟩ :=
  odd_advance (k := 8192) block926 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block928 : Valid 15204359 ⟨983028, 15204349, 12, 229, -303⟩ :=
  odd_advance (k := 8192) block927 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block929 : Valid 15220743 ⟨984024, 15220741, 2, 262, -303⟩ :=
  odd_advance (k := 8192) block928 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block930 : Valid 15237127 ⟨985021, 15237113, 54, 271, -303⟩ :=
  odd_advance (k := 8192) block929 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block931 : Valid 15253511 ⟨986023, 15253501, 2, 263, -303⟩ :=
  odd_advance (k := 8192) block930 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block932 : Valid 15269895 ⟨987025, 15269869, 18, 236, -303⟩ :=
  odd_advance (k := 8192) block931 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block933 : Valid 15286279 ⟨988020, 15286267, 6, 252, -303⟩ :=
  odd_advance (k := 8192) block932 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block934 : Valid 15302663 ⟨989014, 15302647, 6, 288, -303⟩ :=
  odd_advance (k := 8192) block933 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block935 : Valid 15319047 ⟨990007, 15319043, 6, 319, -303⟩ :=
  odd_advance (k := 8192) block934 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block936 : Valid 15335431 ⟨990983, 15335407, 14, 315, -303⟩ :=
  odd_advance (k := 8192) block935 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block937 : Valid 15351815 ⟨991987, 15351797, 4, 303, -303⟩ :=
  odd_advance (k := 8192) block936 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block938 : Valid 15368199 ⟨992984, 15368189, 28, 313, -303⟩ :=
  odd_advance (k := 8192) block937 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block939 : Valid 15384583 ⟨993929, 15384581, 10, 326, -303⟩ :=
  odd_advance (k := 8192) block938 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block940 : Valid 15400967 ⟨994888, 15400951, 2, 349, -303⟩ :=
  odd_advance (k := 8192) block939 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block941 : Valid 15417351 ⟨995872, 15417343, 24, 369, -303⟩ :=
  odd_advance (k := 8192) block940 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block942 : Valid 15433735 ⟨996861, 15433727, 54, 394, -303⟩ :=
  odd_advance (k := 8192) block941 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block943 : Valid 15450119 ⟨997826, 15450107, 6, 380, -303⟩ :=
  odd_advance (k := 8192) block942 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block944 : Valid 15466503 ⟨998841, 15466501, 2, 351, -303⟩ :=
  odd_advance (k := 8192) block943 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block945 : Valid 15482887 ⟨999821, 15482861, 10, 338, -303⟩ :=
  odd_advance (k := 8192) block944 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma block946 : Valid 15485869 ⟨1000000, 15485867, 4, 343, -303⟩ :=
  odd_advance (k := 1491) block945 (by decide) (by decide) (by decide) (by decide +kernel)

end OMA.PrimeGapBound

theorem OMA.solution : OMA.R_OeisA92243_conjecture2_R1.H1 := by
  intro n hn
  exact OMA.PrimeGapBound.block946.2.2.2.2.2 n hn
