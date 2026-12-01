import OMAReductions.R_oeis_a340230_R1_H2_R1

/-!
For each square root, a certificate selects an offset and a smooth part d of its value.
The residual q has no prime factor below b and satisfies q < b^(h+1). Therefore it has
at most h prime factors with multiplicity and at most 2^h divisors. Exact small divisor
counts and gcd tests give strictly fewer than 3·2^i divisors at the selected offset.
For r ≥ 2 the starting square already has at least three divisors.

The 210 residue classes only compress the witness list. An arbitrary decoded choice is sound
whenever its arithmetic tests pass. All 462099 nontrivial square roots are kernel checked.
The root 1 is excluded at offset 2.

Prior work: A340230 board note 648581 by i-kacba proves the odd-square case in Lean and
reports a computational sieve for the even-square case.
-/

namespace A340230

/-- A run of seven divisor counts, starting at `m`. -/
def Run (m : ℕ) : Prop :=
  ∀ i : ℕ, i < 7 → (m + i).divisors.card = 2 ^ i * m.divisors.card

theorem tau_le_two_pow_length {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ n.primeFactorsList.length := by
  have hf := ArithmeticFunction.cardFactors_eq_sum_factorization (n := n)
  simp only [ArithmeticFunction.cardFactors_apply, Finsupp.sum, Nat.support_factorization] at hf
  rw [Nat.card_divisors hn, hf]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, 2 ^ n.factorization p :=
      Finset.prod_le_prod' fun _ _ => Nat.lt_two_pow_self
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

def Covers (b mask : ℕ) : Prop :=
  ∀ p : Fin b, p.val.Prime → p.val ∣ mask

instance (b mask : ℕ) : Decidable (Covers b mask) := inferInstanceAs
  (Decidable (∀ p : Fin b, p.val.Prime → p.val ∣ mask))

theorem rough_tau {q b mask h : ℕ} (hq : q ≠ 0) (hb : 0 < b) (hc : Covers b mask)
    (hg : q.Coprime mask) (hu : q < b ^ (h + 1)) : q.divisors.card ≤ 2 ^ h := by
  have hmin (p : ℕ) (hp : p ∈ q.primeFactorsList) : b ≤ p := by
    by_contra! hh
    have hd := hc ⟨p, hh⟩ (Nat.prime_of_mem_primeFactorsList hp)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, Nat.prime_of_mem_primeFactorsList hp, Nat.dvd_of_mem_primeFactorsList hp, hd⟩) hg
  have hprod := q.primeFactorsList.pow_card_le_prod b hmin
  rw [Nat.prod_primeFactorsList hq] at hprod
  have hlength : q.primeFactorsList.length ≤ h := by
    by_contra! hh
    exact (not_lt_of_ge ((Nat.pow_le_pow_right hb hh).trans hprod)) hu
  exact (tau_le_two_pow_length hq).trans (Nat.pow_le_pow_right (by decide) hlength)

/-- Counts divisors from the list of prime factors. Used only for small smooth parts. -/
def smallTau (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactorsList.toFinset, (d.primeFactorsList.count p + 1)

theorem smallTau_eq {d : ℕ} (hd : d ≠ 0) : smallTau d = d.divisors.card := by
  rw [Nat.card_divisors hd]
  simp only [smallTau, Nat.primeFactorsList_count_eq, Nat.primeFactors]

/-- A rule selects one offset and bounds the divisor count there. -/
structure Rule where
  offset : ℕ
  smooth : ℕ
  cap : ℕ
  mask : ℕ
  offset_lt : offset < 7
  excludes : ∀ q : ℕ, q ≠ 0 → q.Coprime mask → q < cap →
    (smooth * q).divisors.card < 3 * 2 ^ offset

def mkRule (i d b mask h td : ℕ)
    (hi : i < 7) (hd : d ≠ 0) (hb : 0 < b) (hc : Covers b mask)
    (ht : smallTau d = td) (hu : td * 2 ^ h < 3 * 2 ^ i) : Rule where
  offset := i
  smooth := d
  cap := b ^ (h + 1)
  mask := d * mask
  offset_lt := hi
  excludes := by
    intro q hq hg hcap
    obtain ⟨hqd, hqm⟩ := Nat.coprime_mul_iff_right.mp hg
    rw [hqd.symm.card_divisors_mul, ← smallTau_eq hd, ht]
    exact (Nat.mul_le_mul_left td (rough_tau hq hb hc hqm hcap)).trans_lt hu

theorem square_three_divisors {r : ℕ} (hr : 2 ≤ r) : 3 ≤ (r*r).divisors.card := by
  have h1 : 1 < r := by omega
  have hr2 : r < r*r := by nlinarith
  have hn : r*r ≠ 0 := by positivity
  have hs : ({1,r,r*r} : Finset ℕ) ⊆ (r*r).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h | h <;> subst d <;> simp [Nat.mem_divisors, hn]
  have hz := Finset.card_le_card hs
  simpa [ne_of_lt h1, ne_of_lt hr2, ne_of_lt (h1.trans hr2)] using hz

def Rule.accepts (w : Rule) (r : ℕ) : Bool :=
  let n := r*r + w.offset
  let q := n / w.smooth
  w.smooth * q == n && q < w.cap && q.gcd w.mask == 1

theorem Rule.sound (w : Rule) {r : ℕ} (hr : 2 ≤ r) (hw : w.accepts r = true) :
    ¬Run (r*r) := by
  let q := (r*r + w.offset) / w.smooth
  change (w.smooth*q == r*r+w.offset && q < w.cap && q.gcd w.mask == 1) = true at hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  obtain ⟨⟨heq,hcap⟩,hg⟩ := hw
  have hq : q ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at heq
    have : 0 < r*r := by positivity
    omega
  have ht := w.excludes q hq hg hcap
  rw [heq] at ht
  intro hrun
  rw [hrun w.offset w.offset_lt] at ht
  have hs := Nat.mul_le_mul_left (2 ^ w.offset) (square_three_divisors hr)
  omega

/-- The interval is half-open so adjacent checked blocks compose directly. -/
def NoSquares (start stop : ℕ) : Prop :=
  ∀ r : ℕ, start ≤ r → r < stop → ¬Run (r*r)

theorem NoSquares.join {a b c : ℕ} (hl : NoSquares a b) (hr : NoSquares b c) :
    NoSquares a c := by
  intro r ha hc
  by_cases h : r < b
  · exact hl r ha h
  · exact hr r (by omega) hc

structure Cutoff where
  base : ℕ
  mask : ℕ
  pos : 0 < base
  cover : Covers base mask

structure Family where
  offset : ℕ
  smooth : ℕ
  height : ℕ
  count : ℕ
  offset_lt : offset < 7
  smooth_ne : smooth ≠ 0
  count_eq : smallTau smooth = count
  limit : count * 2 ^ height < 3 * 2 ^ offset

def Family.rule (f : Family) (c : Cutoff) : Rule :=
  mkRule f.offset f.smooth c.base c.mask f.height f.count
    f.offset_lt f.smooth_ne c.pos c.cover f.count_eq f.limit

/-- Read a unary index from the low bits. The fuel bounds work even on invalid data. -/
def popChoice : ℕ → ℕ → ℕ × ℕ
  | 0, bits => (0, bits)
  | fuel+1, bits =>
    if bits % 2 = 0 then (0, bits / 2)
    else
      match popChoice fuel (bits/2) with
      | (n, rest) => (n+1, rest)

def pickRule (families : ℕ → ℕ → Family) (cut : ℕ → ℕ → Cutoff)
    (r bits : ℕ) : Rule × ℕ :=
  match popChoice 64 bits with
  | (n, rest) =>
    let f := families (r % 210) n
    let q := (r*r + f.offset) / f.smooth
    (f.rule (cut f.height q), rest)

def checkEncoded (choose : ℕ → ℕ → Rule × ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len+1, r, bits =>
    match choose r bits with
    | (w, rest) => w.accepts r && checkEncoded choose len (r+1) rest

theorem checkEncoded_sound (choose : ℕ → ℕ → Rule × ℕ) (len start bits : ℕ)
    (hstart : 2 ≤ start) (hc : checkEncoded choose len start bits = true) :
    NoSquares start (start + len) := by
  induction len generalizing start bits with
  | zero => intro r h₁ h₂; omega
  | succ len ih =>
    obtain ⟨w,z,hchoose⟩ : ∃ w z, choose start bits = (w,z) := ⟨_,_,rfl⟩
    simp only [checkEncoded, hchoose, Bool.and_eq_true] at hc
    obtain ⟨hw,hrest⟩ := hc
    intro r hlo hhi
    by_cases heq : r = start
    · subst r
      exact w.sound hstart hw
    · exact ih (start+1) z (by omega) hrest r (by omega) (by omega)

end A340230

namespace A340230.SquareCertificate
private def f0 : Family := ⟨4,1,5,1,by decide,by decide,by decide +kernel,by decide⟩
private def f1 : Family := ⟨6,1,7,1,by decide,by decide,by decide +kernel,by decide⟩
private def f2 : Family := ⟨3,1,4,1,by decide,by decide,by decide +kernel,by decide⟩
private def f3 : Family := ⟨6,2,6,2,by decide,by decide,by decide +kernel,by decide⟩
private def f4 : Family := ⟨5,1,6,1,by decide,by decide,by decide +kernel,by decide⟩
private def f5 : Family := ⟨5,3,5,2,by decide,by decide,by decide +kernel,by decide⟩
private def f6 : Family := ⟨6,3,6,2,by decide,by decide,by decide +kernel,by decide⟩
private def f7 : Family := ⟨5,2,5,2,by decide,by decide,by decide +kernel,by decide⟩
private def f8 : Family := ⟨6,6,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f9 : Family := ⟨6,7,6,2,by decide,by decide,by decide +kernel,by decide⟩
private def f10 : Family := ⟨6,5,6,2,by decide,by decide,by decide +kernel,by decide⟩
private def f11 : Family := ⟨6,10,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f12 : Family := ⟨5,6,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f13 : Family := ⟨5,7,5,2,by decide,by decide,by decide +kernel,by decide⟩
private def f14 : Family := ⟨4,5,4,2,by decide,by decide,by decide +kernel,by decide⟩
private def f15 : Family := ⟨6,14,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f16 : Family := ⟨5,5,5,2,by decide,by decide,by decide +kernel,by decide⟩
private def f17 : Family := ⟨6,11,6,2,by decide,by decide,by decide +kernel,by decide⟩
private def f18 : Family := ⟨5,9,4,3,by decide,by decide,by decide +kernel,by decide⟩
private def f19 : Family := ⟨6,22,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f20 : Family := ⟨4,13,4,2,by decide,by decide,by decide +kernel,by decide⟩
private def f21 : Family := ⟨6,15,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f22 : Family := ⟨5,23,5,2,by decide,by decide,by decide +kernel,by decide⟩
private def f23 : Family := ⟨4,17,4,2,by decide,by decide,by decide +kernel,by decide⟩
private def f24 : Family := ⟨3,3,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f25 : Family := ⟨5,15,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f26 : Family := ⟨4,4,3,3,by decide,by decide,by decide +kernel,by decide⟩
private def f27 : Family := ⟨5,21,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f28 : Family := ⟨2,1,3,1,by decide,by decide,by decide +kernel,by decide⟩
private def f29 : Family := ⟨5,10,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f30 : Family := ⟨5,29,5,2,by decide,by decide,by decide +kernel,by decide⟩
private def f31 : Family := ⟨5,14,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f32 : Family := ⟨6,30,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f33 : Family := ⟨4,8,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f34 : Family := ⟨3,7,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f35 : Family := ⟨6,25,5,3,by decide,by decide,by decide +kernel,by decide⟩
private def f36 : Family := ⟨4,29,4,2,by decide,by decide,by decide +kernel,by decide⟩
private def f37 : Family := ⟨5,27,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f38 : Family := ⟨6,21,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f39 : Family := ⟨6,35,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f40 : Family := ⟨6,50,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f41 : Family := ⟨3,13,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f42 : Family := ⟨6,110,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f43 : Family := ⟨6,55,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f44 : Family := ⟨6,33,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f45 : Family := ⟨6,49,5,3,by decide,by decide,by decide +kernel,by decide⟩
private def f46 : Family := ⟨6,70,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f47 : Family := ⟨6,58,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f48 : Family := ⟨6,77,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f49 : Family := ⟨6,66,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f50 : Family := ⟨5,35,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f51 : Family := ⟨6,62,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f52 : Family := ⟨6,42,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f53 : Family := ⟨5,18,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f54 : Family := ⟨5,49,4,3,by decide,by decide,by decide +kernel,by decide⟩
private def f55 : Family := ⟨3,19,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f56 : Family := ⟨4,37,4,2,by decide,by decide,by decide +kernel,by decide⟩
private def f57 : Family := ⟨5,69,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f58 : Family := ⟨4,41,4,2,by decide,by decide,by decide +kernel,by decide⟩
private def f59 : Family := ⟨3,31,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f60 : Family := ⟨5,46,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f61 : Family := ⟨4,53,4,2,by decide,by decide,by decide +kernel,by decide⟩
private def f62 : Family := ⟨6,98,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f63 : Family := ⟨6,121,5,3,by decide,by decide,by decide +kernel,by decide⟩
private def f64 : Family := ⟨4,25,3,3,by decide,by decide,by decide +kernel,by decide⟩
private def f65 : Family := ⟨5,161,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f66 : Family := ⟨5,87,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f67 : Family := ⟨5,58,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f68 : Family := ⟨5,123,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f69 : Family := ⟨6,154,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f70 : Family := ⟨6,186,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f71 : Family := ⟨4,61,4,2,by decide,by decide,by decide +kernel,by decide⟩
private def f72 : Family := ⟨3,37,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f73 : Family := ⟨5,45,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f74 : Family := ⟨5,30,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f75 : Family := ⟨5,63,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f76 : Family := ⟨5,115,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f77 : Family := ⟨3,43,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f78 : Family := ⟨6,174,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f79 : Family := ⟨6,310,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f80 : Family := ⟨6,242,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f81 : Family := ⟨3,61,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f82 : Family := ⟨5,203,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f83 : Family := ⟨5,81,4,5,by decide,by decide,by decide +kernel,by decide⟩
private def f84 : Family := ⟨6,290,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f85 : Family := ⟨5,141,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f86 : Family := ⟨6,250,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f87 : Family := ⟨5,54,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f88 : Family := ⟨5,129,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f89 : Family := ⟨6,87,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f90 : Family := ⟨6,150,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f91 : Family := ⟨5,287,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f92 : Family := ⟨5,42,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f93 : Family := ⟨6,93,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f94 : Family := ⟨5,86,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f95 : Family := ⟨5,94,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f96 : Family := ⟨6,175,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f97 : Family := ⟨6,125,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f98 : Family := ⟨5,82,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f99 : Family := ⟨3,67,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f100 : Family := ⟨5,145,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f101 : Family := ⟨5,301,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f102 : Family := ⟨6,330,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f103 : Family := ⟨6,105,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f104 : Family := ⟨6,203,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f105 : Family := ⟨6,245,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f106 : Family := ⟨3,79,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f107 : Family := ⟨6,75,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f108 : Family := ⟨5,215,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f109 : Family := ⟨4,221,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f110 : Family := ⟨6,385,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f111 : Family := ⟨3,73,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f112 : Family := ⟨5,41,5,2,by decide,by decide,by decide +kernel,by decide⟩
private def f113 : Family := ⟨6,682,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f114 : Family := ⟨5,205,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f115 : Family := ⟨6,210,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f116 : Family := ⟨5,138,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f117 : Family := ⟨6,231,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f118 : Family := ⟨6,165,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f119 : Family := ⟨6,275,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f120 : Family := ⟨6,638,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f121 : Family := ⟨5,329,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f122 : Family := ⟨5,207,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f123 : Family := ⟨6,550,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f124 : Family := ⟨3,97,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f125 : Family := ⟨5,235,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f126 : Family := ⟨6,406,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f127 : Family := ⟨4,65,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f128 : Family := ⟨3,103,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f129 : Family := ⟨6,434,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f130 : Family := ⟨4,85,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f131 : Family := ⟨6,343,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f132 : Family := ⟨3,109,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f133 : Family := ⟨5,343,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f134 : Family := ⟨4,73,4,2,by decide,by decide,by decide +kernel,by decide⟩
private def f135 : Family := ⟨5,387,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f136 : Family := ⟨6,145,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f137 : Family := ⟨5,261,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f138 : Family := ⟨3,127,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f139 : Family := ⟨2,3,2,2,by decide,by decide,by decide +kernel,by decide⟩
private def f140 : Family := ⟨5,147,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f141 : Family := ⟨5,667,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f142 : Family := ⟨4,169,3,3,by decide,by decide,by decide +kernel,by decide⟩
private def f143 : Family := ⟨6,462,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f144 : Family := ⟨2,2,2,2,by decide,by decide,by decide +kernel,by decide⟩
private def f145 : Family := ⟨5,369,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f146 : Family := ⟨6,350,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f147 : Family := ⟨6,539,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f148 : Family := ⟨5,98,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f149 : Family := ⟨5,246,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f150 : Family := ⟨6,490,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f151 : Family := ⟨5,105,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f152 : Family := ⟨6,318,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f153 : Family := ⟨6,847,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f154 : Family := ⟨6,770,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f155 : Family := ⟨5,122,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f156 : Family := ⟨5,243,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f157 : Family := ⟨6,147,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f158 : Family := ⟨5,529,4,3,by decide,by decide,by decide +kernel,by decide⟩
private def f159 : Family := ⟨6,363,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f160 : Family := ⟨4,481,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f161 : Family := ⟨5,183,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f162 : Family := ⟨5,621,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f163 : Family := ⟨5,345,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f164 : Family := ⟨6,155,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f165 : Family := ⟨6,294,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f166 : Family := ⟨3,151,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f167 : Family := ⟨5,189,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f168 : Family := ⟨6,605,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f169 : Family := ⟨6,930,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f170 : Family := ⟨5,423,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f171 : Family := ⟨5,258,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f172 : Family := ⟨6,726,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f173 : Family := ⟨5,174,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f174 : Family := ⟨6,870,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f175 : Family := ⟨5,162,3,10,by decide,by decide,by decide +kernel,by decide⟩
private def f176 : Family := ⟨4,205,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f177 : Family := ⟨6,1590,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f178 : Family := ⟨5,841,4,3,by decide,by decide,by decide +kernel,by decide⟩
private def f179 : Family := ⟨6,217,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f180 : Family := ⟨4,493,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f181 : Family := ⟨6,1210,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f182 : Family := ⟨5,1127,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f183 : Family := ⟨5,498,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f184 : Family := ⟨6,750,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f185 : Family := ⟨6,1015,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f186 : Family := ⟨4,145,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f187 : Family := ⟨6,2046,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f188 : Family := ⟨6,3410,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f189 : Family := ⟨4,377,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f190 : Family := ⟨6,465,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f191 : Family := ⟨5,245,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f192 : Family := ⟨5,483,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f193 : Family := ⟨6,1450,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f194 : Family := ⟨5,943,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f195 : Family := ⟨6,319,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f196 : Family := ⟨5,282,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f197 : Family := ⟨5,135,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f198 : Family := ⟨6,1914,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f199 : Family := ⟨5,366,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f200 : Family := ⟨6,651,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f201 : Family := ⟨4,289,3,3,by decide,by decide,by decide +kernel,by decide⟩
private def f202 : Family := ⟨5,603,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f203 : Family := ⟨6,1250,4,10,by decide,by decide,by decide +kernel,by decide⟩
private def f204 : Family := ⟨5,801,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f205 : Family := ⟨3,139,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f206 : Family := ⟨3,157,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f207 : Family := ⟨5,927,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f208 : Family := ⟨5,405,3,10,by decide,by decide,by decide +kernel,by decide⟩
private def f209 : Family := ⟨5,549,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f210 : Family := ⟨5,805,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f211 : Family := ⟨6,686,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f212 : Family := ⟨4,185,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f213 : Family := ⟨6,775,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f214 : Family := ⟨3,163,3,2,by decide,by decide,by decide +kernel,by decide⟩
private def f215 : Family := ⟨3,4,2,3,by decide,by decide,by decide +kernel,by decide⟩
private def f216 : Family := ⟨5,2001,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f217 : Family := ⟨5,441,3,9,by decide,by decide,by decide +kernel,by decide⟩
private def f218 : Family := ⟨6,375,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f219 : Family := ⟨4,629,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f220 : Family := ⟨4,689,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f221 : Family := ⟨4,533,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f222 : Family := ⟨6,875,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f223 : Family := ⟨4,125,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f224 : Family := ⟨6,1078,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f225 : Family := ⟨6,1694,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f226 : Family := ⟨6,1023,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f227 : Family := ⟨6,1922,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f228 : Family := ⟨6,2233,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f229 : Family := ⟨6,3190,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f230 : Family := ⟨6,6490,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f231 : Family := ⟨5,989,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f232 : Family := ⟨6,625,5,5,by decide,by decide,by decide +kernel,by decide⟩
private def f233 : Family := ⟨6,1375,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f234 : Family := ⟨5,861,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f235 : Family := ⟨5,783,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f236 : Family := ⟨4,1517,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f237 : Family := ⟨5,402,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f238 : Family := ⟨4,697,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f239 : Family := ⟨6,2170,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f240 : Family := ⟨5,322,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f241 : Family := ⟨4,901,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f242 : Family := ⟨6,2226,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f243 : Family := ⟨6,1682,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f244 : Family := ⟨5,1161,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f245 : Family := ⟨6,1519,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f246 : Family := ⟨6,2387,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f247 : Family := ⟨5,609,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f248 : Family := ⟨5,290,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f249 : Family := ⟨4,365,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f250 : Family := ⟨6,2842,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f251 : Family := ⟨6,1225,4,9,by decide,by decide,by decide +kernel,by decide⟩
private def f252 : Family := ⟨5,1421,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f253 : Family := ⟨6,3038,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f254 : Family := ⟨6,2662,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f255 : Family := ⟨5,2107,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f256 : Family := ⟨6,3498,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f257 : Family := ⟨5,70,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f258 : Family := ⟨6,2030,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f259 : Family := ⟨6,1331,5,4,by decide,by decide,by decide +kernel,by decide⟩
private def f260 : Family := ⟨6,2478,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f261 : Family := ⟨5,1435,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f262 : Family := ⟨4,793,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f263 : Family := ⟨6,725,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f264 : Family := ⟨6,1085,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f265 : Family := ⟨5,747,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f266 : Family := ⟨6,1798,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f267 : Family := ⟨6,1770,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f268 : Family := ⟨6,435,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f269 : Family := ⟨5,654,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f270 : Family := ⟨5,642,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f271 : Family := ⟨5,903,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f272 : Family := ⟨5,610,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f273 : Family := ⟨6,1155,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f274 : Family := ⟨5,2303,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f275 : Family := ⟨4,1037,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f276 : Family := ⟨4,949,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f277 : Family := ⟨5,2009,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f278 : Family := ⟨5,705,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f279 : Family := ⟨5,534,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f280 : Family := ⟨5,3807,3,10,by decide,by decide,by decide +kernel,by decide⟩
private def f281 : Family := ⟨5,406,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f282 : Family := ⟨5,2967,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f283 : Family := ⟨5,2401,4,5,by decide,by decide,by decide +kernel,by decide⟩
private def f284 : Family := ⟨6,1925,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f285 : Family := ⟨6,5830,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f286 : Family := ⟨5,1647,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f287 : Family := ⟨6,957,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f288 : Family := ⟨6,3710,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f289 : Family := ⟨6,3773,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f290 : Family := ⟨6,1705,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f291 : Family := ⟨5,987,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f292 : Family := ⟨5,963,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f293 : Family := ⟨5,1247,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f294 : Family := ⟨5,430,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f295 : Family := ⟨6,4774,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f296 : Family := ⟨5,2829,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f297 : Family := ⟨6,3430,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f298 : Family := ⟨5,3483,3,10,by decide,by decide,by decide +kernel,by decide⟩
private def f299 : Family := ⟨4,445,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f300 : Family := ⟨6,609,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f301 : Family := ⟨6,6250,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f302 : Family := ⟨6,1302,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f303 : Family := ⟨5,3243,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f304 : Family := ⟨5,8729,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f305 : Family := ⟨5,5887,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f306 : Family := ⟨6,1421,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f307 : Family := ⟨6,1550,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f308 : Family := ⟨6,2950,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f309 : Family := ⟨5,435,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f310 : Family := ⟨5,2989,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f311 : Family := ⟨5,938,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f312 : Family := ⟨6,53350,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f313 : Family := ⟨5,6815,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f314 : Family := ⟨5,1645,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f315 : Family := ⟨5,915,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f316 : Family := ⟨6,3894,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f317 : Family := ⟨5,4715,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f318 : Family := ⟨6,3509,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f319 : Family := ⟨5,615,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f320 : Family := ⟨4,565,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f321 : Family := ⟨5,3283,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f322 : Family := ⟨6,7018,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f323 : Family := ⟨6,2370,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f324 : Family := ⟨5,1189,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f325 : Family := ⟨6,2490,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f326 : Family := ⟨5,9541,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f327 : Family := ⟨4,296,2,8,by decide,by decide,by decide +kernel,by decide⟩
private def f328 : Family := ⟨6,2541,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f329 : Family := ⟨4,305,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f330 : Family := ⟨6,2401,5,5,by decide,by decide,by decide +kernel,by decide⟩
private def f331 : Family := ⟨5,602,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f332 : Family := ⟨6,5929,4,9,by decide,by decide,by decide +kernel,by decide⟩
private def f333 : Family := ⟨5,410,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f334 : Family := ⟨5,2645,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f335 : Family := ⟨5,3703,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f336 : Family := ⟨6,12586,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f337 : Family := ⟨5,6923,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f338 : Family := ⟨6,8990,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f339 : Family := ⟨4,2501,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f340 : Family := ⟨5,1005,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f341 : Family := ⟨6,14641,5,5,by decide,by decide,by decide +kernel,by decide⟩
private def f342 : Family := ⟨5,8323,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f343 : Family := ⟨6,1750,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f344 : Family := ⟨5,19343,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f345 : Family := ⟨6,735,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f346 : Family := ⟨4,505,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f347 : Family := ⟨5,3321,3,10,by decide,by decide,by decide +kernel,by decide⟩
private def f348 : Family := ⟨5,4669,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f349 : Family := ⟨5,6601,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f350 : Family := ⟨6,1595,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f351 : Family := ⟨6,17050,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f352 : Family := ⟨5,17181,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f353 : Family := ⟨5,2349,3,10,by decide,by decide,by decide +kernel,by decide⟩
private def f354 : Family := ⟨5,567,3,10,by decide,by decide,by decide +kernel,by decide⟩
private def f355 : Family := ⟨6,2190,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f356 : Family := ⟨5,5945,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f357 : Family := ⟨6,2650,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f358 : Family := ⟨5,1245,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f359 : Family := ⟨4,1681,3,3,by decide,by decide,by decide +kernel,by decide⟩
private def f360 : Family := ⟨5,1269,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f361 : Family := ⟨5,16121,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f362 : Family := ⟨5,7567,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f363 : Family := ⟨5,909,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f364 : Family := ⟨6,2058,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f365 : Family := ⟨5,686,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f366 : Family := ⟨5,3741,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f367 : Family := ⟨5,4623,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f368 : Family := ⟨5,5289,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f369 : Family := ⟨5,2187,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f370 : Family := ⟨5,13489,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f371 : Family := ⟨4,1157,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f372 : Family := ⟨5,1107,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f373 : Family := ⟨5,645,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f374 : Family := ⟨5,4945,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f375 : Family := ⟨6,5394,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f376 : Family := ⟨6,7250,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f377 : Family := ⟨5,1505,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f378 : Family := ⟨6,4130,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f379 : Family := ⟨6,4818,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f380 : Family := ⟨4,1261,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f381 : Family := ⟨5,1281,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f382 : Family := ⟨6,3255,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f383 : Family := ⟨6,12826,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f384 : Family := ⟨3,361,2,3,by decide,by decide,by decide +kernel,by decide⟩
private def f385 : Family := ⟨4,488,2,8,by decide,by decide,by decide +kernel,by decide⟩
private def f386 : Family := ⟨4,20,2,6,by decide,by decide,by decide +kernel,by decide⟩
private def f387 : Family := ⟨2,19,2,2,by decide,by decide,by decide +kernel,by decide⟩
private def f388 : Family := ⟨4,136,2,8,by decide,by decide,by decide +kernel,by decide⟩
private def f389 : Family := ⟨4,212,2,6,by decide,by decide,by decide +kernel,by decide⟩
private def f390 : Family := ⟨5,126,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f391 : Family := ⟨3,169,2,3,by decide,by decide,by decide +kernel,by decide⟩
private def f392 : Family := ⟨4,325,2,6,by decide,by decide,by decide +kernel,by decide⟩
private def f393 : Family := ⟨6,3125,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f394 : Family := ⟨3,1261,2,4,by decide,by decide,by decide +kernel,by decide⟩
private def f395 : Family := ⟨3,871,2,4,by decide,by decide,by decide +kernel,by decide⟩
private def f396 : Family := ⟨5,1449,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f397 : Family := ⟨5,4205,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f398 : Family := ⟨5,12267,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f399 : Family := ⟨4,265,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f400 : Family := ⟨6,5766,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f401 : Family := ⟨5,26187,2,16,by decide,by decide,by decide +kernel,by decide⟩
private def f402 : Family := ⟨6,10950,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f403 : Family := ⟨3,3379,2,4,by decide,by decide,by decide +kernel,by decide⟩
private def f404 : Family := ⟨5,8487,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f405 : Family := ⟨6,37758,2,32,by decide,by decide,by decide +kernel,by decide⟩
private def f406 : Family := ⟨6,1715,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f407 : Family := ⟨6,30282,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f408 : Family := ⟨5,4305,2,16,by decide,by decide,by decide +kernel,by decide⟩
private def f409 : Family := ⟨5,4014,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f410 : Family := ⟨5,3567,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f411 : Family := ⟨5,2135,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f412 : Family := ⟨6,1029,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f413 : Family := ⟨5,5229,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f414 : Family := ⟨5,2494,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f415 : Family := ⟨5,5043,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f416 : Family := ⟨5,14145,2,16,by decide,by decide,by decide +kernel,by decide⟩
private def f417 : Family := ⟨5,9849,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f418 : Family := ⟨5,2523,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f419 : Family := ⟨4,1189,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f420 : Family := ⟨4,485,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f421 : Family := ⟨6,4802,4,10,by decide,by decide,by decide +kernel,by decide⟩
private def f422 : Family := ⟨3,2587,2,4,by decide,by decide,by decide +kernel,by decide⟩
private def f423 : Family := ⟨5,729,3,7,by decide,by decide,by decide +kernel,by decide⟩
private def f424 : Family := ⟨5,12943,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f425 : Family := ⟨5,670,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f426 : Family := ⟨6,57354,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f427 : Family := ⟨5,5547,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f428 : Family := ⟨5,854,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f429 : Family := ⟨5,28449,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f430 : Family := ⟨5,9245,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f431 : Family := ⟨6,9222,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f432 : Family := ⟨6,3234,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f433 : Family := ⟨6,50470,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f434 : Family := ⟨5,1809,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f435 : Family := ⟨5,177215,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f436 : Family := ⟨4,2809,3,3,by decide,by decide,by decide +kernel,by decide⟩
private def f437 : Family := ⟨6,5194,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f438 : Family := ⟨6,6050,3,18,by decide,by decide,by decide +kernel,by decide⟩
private def f439 : Family := ⟨6,2325,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f440 : Family := ⟨5,3698,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f441 : Family := ⟨6,3750,3,20,by decide,by decide,by decide +kernel,by decide⟩
private def f442 : Family := ⟨5,28905,2,16,by decide,by decide,by decide +kernel,by decide⟩
private def f443 : Family := ⟨6,5390,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f444 : Family := ⟨5,1407,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f445 : Family := ⟨6,129514,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f446 : Family := ⟨6,20650,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f447 : Family := ⟨5,200767,2,16,by decide,by decide,by decide +kernel,by decide⟩
private def f448 : Family := ⟨5,606,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f449 : Family := ⟨6,4466,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f450 : Family := ⟨6,115010,2,32,by decide,by decide,by decide +kernel,by decide⟩
private def f451 : Family := ⟨5,12201,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f452 : Family := ⟨6,112035,2,32,by decide,by decide,by decide +kernel,by decide⟩
private def f453 : Family := ⟨5,5145,2,16,by decide,by decide,by decide +kernel,by decide⟩
private def f454 : Family := ⟨6,1218,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f455 : Family := ⟨5,3854,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f456 : Family := ⟨5,5589,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f457 : Family := ⟨5,10105,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f458 : Family := ⟨5,28681,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f459 : Family := ⟨5,5635,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f460 : Family := ⟨5,206763,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f461 : Family := ⟨6,13750,3,20,by decide,by decide,by decide +kernel,by decide⟩
private def f462 : Family := ⟨6,55550,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f463 : Family := ⟨5,4042,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f464 : Family := ⟨5,11045,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f465 : Family := ⟨6,15950,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f466 : Family := ⟨4,2117,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f467 : Family := ⟨4,1513,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f468 : Family := ⟨5,19881,3,9,by decide,by decide,by decide +kernel,by decide⟩
private def f469 : Family := ⟨4,6409,2,8,by decide,by decide,by decide +kernel,by decide⟩
private def f470 : Family := ⟨6,3650,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f471 : Family := ⟨5,3335,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f472 : Family := ⟨5,9947,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f473 : Family := ⟨6,55738,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f474 : Family := ⟨5,12167,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f475 : Family := ⟨5,5405,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f476 : Family := ⟨6,8575,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f477 : Family := ⟨5,1334,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f478 : Family := ⟨6,2750,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f479 : Family := ⟨6,29150,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f480 : Family := ⟨4,6565,2,8,by decide,by decide,by decide +kernel,by decide⟩
private def f481 : Family := ⟨5,80649,2,16,by decide,by decide,by decide +kernel,by decide⟩
private def f482 : Family := ⟨5,830,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f483 : Family := ⟨6,6655,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f484 : Family := ⟨6,84270,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f485 : Family := ⟨6,70422,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f486 : Family := ⟨5,4209,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f487 : Family := ⟨6,3066,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f488 : Family := ⟨5,284809,2,16,by decide,by decide,by decide +kernel,by decide⟩
private def f489 : Family := ⟨6,17292310,1,64,by decide,by decide,by decide +kernel,by decide⟩
private def f490 : Family := ⟨6,47530,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f491 : Family := ⟨6,206045,3,18,by decide,by decide,by decide +kernel,by decide⟩
private def f492 : Family := ⟨6,1617,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f493 : Family := ⟨6,26970,2,32,by decide,by decide,by decide +kernel,by decide⟩
private def f494 : Family := ⟨5,21689,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f495 : Family := ⟨6,48050,3,18,by decide,by decide,by decide +kernel,by decide⟩
private def f496 : Family := ⟨6,4785,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f497 : Family := ⟨6,4495,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f498 : Family := ⟨6,10150,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f499 : Family := ⟨5,12627,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f500 : Family := ⟨5,1587,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f501 : Family := ⟨6,92510,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f502 : Family := ⟨6,18750,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f503 : Family := ⟨5,36801,2,16,by decide,by decide,by decide +kernel,by decide⟩
private def f504 : Family := ⟨6,9610,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f505 : Family := ⟨6,5425,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f506 : Family := ⟨6,217558,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f507 : Family := ⟨6,15370,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f508 : Family := ⟨5,15341,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f509 : Family := ⟨5,230,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f510 : Family := ⟨5,1743,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f511 : Family := ⟨5,50049,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f512 : Family := ⟨6,3950,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f513 : Family := ⟨6,4235,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f514 : Family := ⟨6,7502,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f515 : Family := ⟨5,42723,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f516 : Family := ⟨6,4805,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f517 : Family := ⟨5,6063,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f518 : Family := ⟨6,26257,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f519 : Family := ⟨5,2905,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f520 : Family := ⟨5,28122,2,16,by decide,by decide,by decide +kernel,by decide⟩
private def f521 : Family := ⟨6,573562,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f522 : Family := ⟨5,6561,3,9,by decide,by decide,by decide +kernel,by decide⟩
private def f523 : Family := ⟨6,15631,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f524 : Family := ⟨6,4401650,1,48,by decide,by decide,by decide +kernel,by decide⟩
private def f525 : Family := ⟨6,117370,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f526 : Family := ⟨5,4089,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f527 : Family := ⟨5,65727,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f528 : Family := ⟨6,59675,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f529 : Family := ⟨4,625,3,5,by decide,by decide,by decide +kernel,by decide⟩
private def f530 : Family := ⟨5,1863,3,10,by decide,by decide,by decide +kernel,by decide⟩
private def f531 : Family := ⟨6,4285750,1,64,by decide,by decide,by decide +kernel,by decide⟩
private def f532 : Family := ⟨4,2993,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f533 : Family := ⟨6,9317,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f534 : Family := ⟨6,4375,4,10,by decide,by decide,by decide +kernel,by decide⟩
private def f535 : Family := ⟨5,4761,3,9,by decide,by decide,by decide +kernel,by decide⟩
private def f536 : Family := ⟨4,1073,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f537 : Family := ⟨6,59334,2,32,by decide,by decide,by decide +kernel,by decide⟩
private def f538 : Family := ⟨4,2173,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f539 : Family := ⟨6,3751,4,6,by decide,by decide,by decide +kernel,by decide⟩
private def f540 : Family := ⟨5,7889,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f541 : Family := ⟨6,425590,2,32,by decide,by decide,by decide +kernel,by decide⟩
private def f542 : Family := ⟨6,40810,2,32,by decide,by decide,by decide +kernel,by decide⟩
private def f543 : Family := ⟨6,48778,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f544 : Family := ⟨6,7929614,1,48,by decide,by decide,by decide +kernel,by decide⟩
private def f545 : Family := ⟨5,1335,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f546 : Family := ⟨5,470,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f547 : Family := ⟨5,6235,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f548 : Family := ⟨5,1058,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f549 : Family := ⟨5,981,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f550 : Family := ⟨5,11767,3,6,by decide,by decide,by decide +kernel,by decide⟩
private def f551 : Family := ⟨5,134,4,4,by decide,by decide,by decide +kernel,by decide⟩
private def f552 : Family := ⟨6,3277010,2,32,by decide,by decide,by decide +kernel,by decide⟩
private def f553 : Family := ⟨5,68241,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f554 : Family := ⟨6,9086,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f555 : Family := ⟨6,1815,3,12,by decide,by decide,by decide +kernel,by decide⟩
private def f556 : Family := ⟨5,18423,2,12,by decide,by decide,by decide +kernel,by decide⟩
private def f557 : Family := ⟨6,19778,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f558 : Family := ⟨4,1313,3,4,by decide,by decide,by decide +kernel,by decide⟩
private def f559 : Family := ⟨5,1869,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f560 : Family := ⟨5,5307,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f561 : Family := ⟨5,1978,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f562 : Family := ⟨5,27347,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f563 : Family := ⟨6,100430,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f564 : Family := ⟨5,1681,4,3,by decide,by decide,by decide +kernel,by decide⟩
private def f565 : Family := ⟨5,762,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f566 : Family := ⟨5,5427,3,10,by decide,by decide,by decide +kernel,by decide⟩
private def f567 : Family := ⟨5,1015,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f568 : Family := ⟨6,17110,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f569 : Family := ⟨6,9947,4,8,by decide,by decide,by decide +kernel,by decide⟩
private def f570 : Family := ⟨6,128650,2,24,by decide,by decide,by decide +kernel,by decide⟩
private def f571 : Family := ⟨5,1715,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f572 : Family := ⟨5,5781,3,8,by decide,by decide,by decide +kernel,by decide⟩
private def f573 : Family := ⟨6,14750,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def f574 : Family := ⟨6,69223,3,16,by decide,by decide,by decide +kernel,by decide⟩
private def c2 : Cutoff := ⟨2,1,by decide,by decide +kernel⟩
private def c3 : Cutoff := ⟨3,2,by decide,by decide +kernel⟩
private def c5 : Cutoff := ⟨5,6,by decide,by decide +kernel⟩
private def c7 : Cutoff := ⟨7,30,by decide,by decide +kernel⟩
private def c11 : Cutoff := ⟨11,210,by decide,by decide +kernel⟩
private def c13 : Cutoff := ⟨13,2310,by decide,by decide +kernel⟩
private def c17 : Cutoff := ⟨17,30030,by decide,by decide +kernel⟩
private def c19 : Cutoff := ⟨19,510510,by decide,by decide +kernel⟩
private def c23 : Cutoff := ⟨23,9699690,by decide,by decide +kernel⟩
private def c29 : Cutoff := ⟨29,223092870,by decide,by decide +kernel⟩
private def c31 : Cutoff := ⟨31,6469693230,by decide,by decide +kernel⟩
private def c37 : Cutoff := ⟨37,200560490130,by decide,by decide +kernel⟩
private def c41 : Cutoff := ⟨41,7420738134810,by decide,by decide +kernel⟩
private def c43 : Cutoff := ⟨43,304250263527210,by decide,by decide +kernel⟩
private def c47 : Cutoff := ⟨47,13082761331670030,by decide,by decide +kernel⟩
private def c53 : Cutoff := ⟨53,614889782588491410,by decide,by decide +kernel⟩
private def c59 : Cutoff := ⟨59,32589158477190044730,by decide,by decide +kernel⟩
private def c61 : Cutoff := ⟨61,1922760350154212639070,by decide,by decide +kernel⟩
private def c67 : Cutoff := ⟨67,117288381359406970983270,by decide,by decide +kernel⟩
private def c71 : Cutoff := ⟨71,7858321551080267055879090,by decide,by decide +kernel⟩
private def c73 : Cutoff := ⟨73,557940830126698960967415390,by decide,by decide +kernel⟩
private def c79 : Cutoff := ⟨79,40729680599249024150621323470,by decide,by decide +kernel⟩
private def c83 : Cutoff := ⟨83,3217644767340672907899084554130,by decide,by decide +kernel⟩
private def c89 : Cutoff := ⟨89,267064515689275851355624017992790,by decide,by decide +kernel⟩
private def c97 : Cutoff := ⟨97,23768741896345550770650537601358310,by decide,by decide +kernel⟩
private def c101 : Cutoff := ⟨101,2305567963945518424753102147331756070,by decide,by decide +kernel⟩
private def c103 : Cutoff := ⟨103,232862364358497360900063316880507363070,by decide,by decide +kernel⟩
private def c107 : Cutoff := ⟨107,23984823528925228172706521638692258396210,by decide,by decide +kernel⟩
private def c109 : Cutoff := ⟨109,2566376117594999414479597815340071648394470,by decide,by decide +kernel⟩
private def c113 : Cutoff := ⟨113,279734996817854936178276161872067809674997230,by decide,by decide +kernel⟩
private def c127 : Cutoff := ⟨127,31610054640417607788145206291543662493274686990,by decide,by decide +kernel⟩
private def c131 : Cutoff := ⟨131,4014476939333036189094441199026045136645885247730,by decide,by decide +kernel⟩
private def c137 : Cutoff := ⟨137,525896479052627740771371797072411912900610967452630,by decide,by decide +kernel⟩
private def c139 : Cutoff := ⟨139,72047817630210000485677936198920432067383702541010310,by decide,by decide +kernel⟩
private def c149 : Cutoff := ⟨149,10014646650599190067509233131649940057366334653200433090,by decide,by decide +kernel⟩
private def c151 : Cutoff := ⟨151,1492182350939279320058875736615841068547583863326864530410,by decide,by decide +kernel⟩
private def c157 : Cutoff := ⟨157,225319534991831177328890236228992001350685163362356544091910,by decide,by decide +kernel⟩
private def c163 : Cutoff := ⟨163,35375166993717494840635767087951744212057570647889977422429870,by decide,by decide +kernel⟩
private def c167 : Cutoff := ⟨167,5766152219975951659023630035336134306565384015606066319856068810,by decide,by decide +kernel⟩
private def c173 : Cutoff := ⟨173,962947420735983927056946215901134429196419130606213075415963491270,by decide,by decide +kernel⟩
private def c179 : Cutoff := ⟨179,166589903787325219380851695350896256250980509594874862046961683989710,by decide,by decide +kernel⟩
private def c181 : Cutoff := ⟨181,29819592777931214269172453467810429868925511217482600306406141434158090,by decide,by decide +kernel⟩
private def c191 : Cutoff := ⟨191,5397346292805549782720214077673687806275517530364350655459511599582614290,by decide,by decide +kernel⟩
private def c193 : Cutoff := ⟨193,1030893141925860008499560888835674370998623848299590975192766715520279329390,by decide,by decide +kernel⟩
private def c197 : Cutoff := ⟨197,198962376391690981640415251545285153602734402721821058212203976095413910572270,by decide,by decide +kernel⟩
private def c199 : Cutoff := ⟨199,39195588149163123383161804554421175259738677336198748467804183290796540382737190,by decide,by decide +kernel⟩
private def c211 : Cutoff := ⟨211,7799922041683461553249199106329813876687996789903550945093032474868511536164700810,by decide,by decide +kernel⟩
private def c223 : Cutoff := ⟨223,1645783550795210387735581011435590727981167322669649249414629852197255934130751870910,by decide,by decide +kernel⟩
private def c227 : Cutoff := ⟨227,367009731827331916465034565550136732339800312955331782619462457039988073311157667212930,by decide,by decide +kernel⟩
private def c229 : Cutoff := ⟨229,83311209124804345037562846379881038241134671040860314654617977748077292641632790457335110,by decide,by decide +kernel⟩
private def c233 : Cutoff := ⟨233,19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740190,by decide,by decide +kernel⟩
private def c239 : Cutoff := ⟨239,4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029464270,by decide,by decide +kernel⟩
private def c241 : Cutoff := ⟨241,1062411448280052319722448549835623701226301211611796930357321893850294264731624591303255041960530,by decide,by decide +kernel⟩
private def c251 : Cutoff := ⟨251,256041159035492609053110100510385311995538591998443060216114576417920917800321526504084465112487730,by decide,by decide +kernel⟩
private def c257 : Cutoff := ⟨257,64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230,by decide,by decide +kernel⟩
private def c263 : Cutoff := ⟨263,16516447045902521732188973253623425320896207954043566485360902980990824644545340710198976591011245999110,by decide,by decide +kernel⟩
private def c269 : Cutoff := ⟨269,4343825573072363215565699965702960859395702691913457985649917484000586881515424606782330843435957697765930,by decide,by decide +kernel⟩
private def c271 : Cutoff := ⟨271,1168489079156465704987173290774096471177444024124720198139827803196157871127649219224446996884272620699035170,by decide,by decide +kernel⟩
private def c277 : Cutoff := ⟨277,316660540451402206051523961799780143689087330537799173695893334666158783075592938409825136155637880209438531070,by decide,by decide +kernel⟩
private def c281 : Cutoff := ⟨281,87714969705038411076272137418539099801877190558970371113762453702525982911939243939521562715111692818014473106390,by decide,by decide +kernel⟩
private def c283 : Cutoff := ⟨283,24647906487115793512432470614609487044327490547070674282967249490409801198254927547005559122946385681862066942895590,by decide,by decide +kernel⟩
private def c293 : Cutoff := ⟨293,6975357535853769564018389183934484833544679824821000822079731605785973739106144495802573231793827147966964944839451970,by decide,by decide +kernel⟩
private def fL1 (k : ℕ) := (if k < 1 then f0 else f1)
private def fL2 (k : ℕ) := (if k < 3 then f2 else f3)
private def fL3 (k : ℕ) := (if k < 5 then f4 else f5)
private def fL4 (k : ℕ) := (if k < 7 then f6 else f7)
private def fL5 (k : ℕ) := (if k < 9 then f8 else f9)
private def fL6 (k : ℕ) := (if k < 11 then f10 else f11)
private def fL7 (k : ℕ) := (if k < 13 then f12 else f13)
private def fL8 (k : ℕ) := (if k < 15 then f14 else (if k < 16 then f15 else f16))
private def fL9 (k : ℕ) := (if k < 18 then f17 else f18)
private def fL10 (k : ℕ) := (if k < 20 then f19 else f20)
private def fL11 (k : ℕ) := (if k < 22 then f21 else f22)
private def fL12 (k : ℕ) := (if k < 24 then f23 else (if k < 25 then f24 else f25))
private def fL13 (k : ℕ) := (if k < 27 then f26 else f27)
private def fL14 (k : ℕ) := (if k < 29 then f28 else f29)
private def fL15 (k : ℕ) := (if k < 31 then f30 else f31)
private def fL16 (k : ℕ) := (if k < 33 then f32 else (if k < 34 then f33 else f34))
private def fL17 (k : ℕ) := (if k < 17 then (if k < 8 then (if k < 4 then (if k < 2 then fL1 k else fL2 k) else (if k < 6 then fL3 k else fL4 k)) else (if k < 12 then (if k < 10 then fL5 k else fL6 k) else (if k < 14 then fL7 k else fL8 k))) else (if k < 26 then (if k < 21 then (if k < 19 then fL9 k else fL10 k) else (if k < 23 then fL11 k else fL12 k)) else (if k < 30 then (if k < 28 then fL13 k else fL14 k) else (if k < 32 then fL15 k else fL16 k))))
private def fL18 (k : ℕ) := (if k < 36 then f35 else f36)
private def fL19 (k : ℕ) := (if k < 38 then f37 else f38)
private def fL20 (k : ℕ) := (if k < 40 then f39 else f40)
private def fL21 (k : ℕ) := (if k < 42 then f41 else (if k < 43 then f42 else f43))
private def fL22 (k : ℕ) := (if k < 45 then f44 else f45)
private def fL23 (k : ℕ) := (if k < 47 then f46 else f47)
private def fL24 (k : ℕ) := (if k < 49 then f48 else f49)
private def fL25 (k : ℕ) := (if k < 51 then f50 else (if k < 52 then f51 else f52))
private def fL26 (k : ℕ) := (if k < 54 then f53 else f54)
private def fL27 (k : ℕ) := (if k < 56 then f55 else f56)
private def fL28 (k : ℕ) := (if k < 58 then f57 else f58)
private def fL29 (k : ℕ) := (if k < 60 then f59 else (if k < 61 then f60 else f61))
private def fL30 (k : ℕ) := (if k < 63 then f62 else f63)
private def fL31 (k : ℕ) := (if k < 65 then f64 else f65)
private def fL32 (k : ℕ) := (if k < 67 then f66 else f67)
private def fL33 (k : ℕ) := (if k < 69 then f68 else (if k < 70 then f69 else f70))
private def fL34 (k : ℕ) := (if k < 53 then (if k < 44 then (if k < 39 then (if k < 37 then fL18 k else fL19 k) else (if k < 41 then fL20 k else fL21 k)) else (if k < 48 then (if k < 46 then fL22 k else fL23 k) else (if k < 50 then fL24 k else fL25 k))) else (if k < 62 then (if k < 57 then (if k < 55 then fL26 k else fL27 k) else (if k < 59 then fL28 k else fL29 k)) else (if k < 66 then (if k < 64 then fL30 k else fL31 k) else (if k < 68 then fL32 k else fL33 k))))
private def fL35 (k : ℕ) := (if k < 72 then f71 else f72)
private def fL36 (k : ℕ) := (if k < 74 then f73 else f74)
private def fL37 (k : ℕ) := (if k < 76 then f75 else f76)
private def fL38 (k : ℕ) := (if k < 78 then f77 else (if k < 79 then f78 else f79))
private def fL39 (k : ℕ) := (if k < 81 then f80 else f81)
private def fL40 (k : ℕ) := (if k < 83 then f82 else f83)
private def fL41 (k : ℕ) := (if k < 85 then f84 else f85)
private def fL42 (k : ℕ) := (if k < 87 then f86 else (if k < 88 then f87 else f88))
private def fL43 (k : ℕ) := (if k < 90 then f89 else f90)
private def fL44 (k : ℕ) := (if k < 92 then f91 else f92)
private def fL45 (k : ℕ) := (if k < 94 then f93 else f94)
private def fL46 (k : ℕ) := (if k < 96 then f95 else (if k < 97 then f96 else f97))
private def fL47 (k : ℕ) := (if k < 99 then f98 else f99)
private def fL48 (k : ℕ) := (if k < 101 then f100 else f101)
private def fL49 (k : ℕ) := (if k < 103 then f102 else f103)
private def fL50 (k : ℕ) := (if k < 105 then f104 else (if k < 106 then f105 else f106))
private def fL51 (k : ℕ) := (if k < 89 then (if k < 80 then (if k < 75 then (if k < 73 then fL35 k else fL36 k) else (if k < 77 then fL37 k else fL38 k)) else (if k < 84 then (if k < 82 then fL39 k else fL40 k) else (if k < 86 then fL41 k else fL42 k))) else (if k < 98 then (if k < 93 then (if k < 91 then fL43 k else fL44 k) else (if k < 95 then fL45 k else fL46 k)) else (if k < 102 then (if k < 100 then fL47 k else fL48 k) else (if k < 104 then fL49 k else fL50 k))))
private def fL52 (k : ℕ) := (if k < 108 then f107 else f108)
private def fL53 (k : ℕ) := (if k < 110 then f109 else f110)
private def fL54 (k : ℕ) := (if k < 112 then f111 else f112)
private def fL55 (k : ℕ) := (if k < 114 then f113 else (if k < 115 then f114 else f115))
private def fL56 (k : ℕ) := (if k < 117 then f116 else f117)
private def fL57 (k : ℕ) := (if k < 119 then f118 else f119)
private def fL58 (k : ℕ) := (if k < 121 then f120 else f121)
private def fL59 (k : ℕ) := (if k < 123 then f122 else (if k < 124 then f123 else f124))
private def fL60 (k : ℕ) := (if k < 126 then f125 else f126)
private def fL61 (k : ℕ) := (if k < 128 then f127 else f128)
private def fL62 (k : ℕ) := (if k < 130 then f129 else f130)
private def fL63 (k : ℕ) := (if k < 132 then f131 else (if k < 133 then f132 else f133))
private def fL64 (k : ℕ) := (if k < 135 then f134 else f135)
private def fL65 (k : ℕ) := (if k < 137 then f136 else f137)
private def fL66 (k : ℕ) := (if k < 139 then f138 else f139)
private def fL67 (k : ℕ) := (if k < 141 then f140 else (if k < 142 then f141 else f142))
private def fL68 (k : ℕ) := (if k < 125 then (if k < 116 then (if k < 111 then (if k < 109 then fL52 k else fL53 k) else (if k < 113 then fL54 k else fL55 k)) else (if k < 120 then (if k < 118 then fL56 k else fL57 k) else (if k < 122 then fL58 k else fL59 k))) else (if k < 134 then (if k < 129 then (if k < 127 then fL60 k else fL61 k) else (if k < 131 then fL62 k else fL63 k)) else (if k < 138 then (if k < 136 then fL64 k else fL65 k) else (if k < 140 then fL66 k else fL67 k))))
private def fL69 (k : ℕ) := (if k < 144 then f143 else f144)
private def fL70 (k : ℕ) := (if k < 146 then f145 else f146)
private def fL71 (k : ℕ) := (if k < 148 then f147 else f148)
private def fL72 (k : ℕ) := (if k < 150 then f149 else (if k < 151 then f150 else f151))
private def fL73 (k : ℕ) := (if k < 153 then f152 else f153)
private def fL74 (k : ℕ) := (if k < 155 then f154 else f155)
private def fL75 (k : ℕ) := (if k < 157 then f156 else f157)
private def fL76 (k : ℕ) := (if k < 159 then f158 else (if k < 160 then f159 else f160))
private def fL77 (k : ℕ) := (if k < 162 then f161 else f162)
private def fL78 (k : ℕ) := (if k < 164 then f163 else f164)
private def fL79 (k : ℕ) := (if k < 166 then f165 else f166)
private def fL80 (k : ℕ) := (if k < 168 then f167 else (if k < 169 then f168 else f169))
private def fL81 (k : ℕ) := (if k < 171 then f170 else f171)
private def fL82 (k : ℕ) := (if k < 173 then f172 else f173)
private def fL83 (k : ℕ) := (if k < 175 then f174 else f175)
private def fL84 (k : ℕ) := (if k < 177 then f176 else (if k < 178 then f177 else f178))
private def fL85 (k : ℕ) := (if k < 161 then (if k < 152 then (if k < 147 then (if k < 145 then fL69 k else fL70 k) else (if k < 149 then fL71 k else fL72 k)) else (if k < 156 then (if k < 154 then fL73 k else fL74 k) else (if k < 158 then fL75 k else fL76 k))) else (if k < 170 then (if k < 165 then (if k < 163 then fL77 k else fL78 k) else (if k < 167 then fL79 k else fL80 k)) else (if k < 174 then (if k < 172 then fL81 k else fL82 k) else (if k < 176 then fL83 k else fL84 k))))
private def fL86 (k : ℕ) := (if k < 180 then f179 else f180)
private def fL87 (k : ℕ) := (if k < 182 then f181 else f182)
private def fL88 (k : ℕ) := (if k < 184 then f183 else f184)
private def fL89 (k : ℕ) := (if k < 186 then f185 else (if k < 187 then f186 else f187))
private def fL90 (k : ℕ) := (if k < 189 then f188 else f189)
private def fL91 (k : ℕ) := (if k < 191 then f190 else f191)
private def fL92 (k : ℕ) := (if k < 193 then f192 else f193)
private def fL93 (k : ℕ) := (if k < 195 then f194 else (if k < 196 then f195 else f196))
private def fL94 (k : ℕ) := (if k < 198 then f197 else f198)
private def fL95 (k : ℕ) := (if k < 200 then f199 else f200)
private def fL96 (k : ℕ) := (if k < 202 then f201 else f202)
private def fL97 (k : ℕ) := (if k < 204 then f203 else (if k < 205 then f204 else f205))
private def fL98 (k : ℕ) := (if k < 207 then f206 else f207)
private def fL99 (k : ℕ) := (if k < 209 then f208 else f209)
private def fL100 (k : ℕ) := (if k < 211 then f210 else f211)
private def fL101 (k : ℕ) := (if k < 213 then f212 else (if k < 214 then f213 else f214))
private def fL102 (k : ℕ) := (if k < 197 then (if k < 188 then (if k < 183 then (if k < 181 then fL86 k else fL87 k) else (if k < 185 then fL88 k else fL89 k)) else (if k < 192 then (if k < 190 then fL90 k else fL91 k) else (if k < 194 then fL92 k else fL93 k))) else (if k < 206 then (if k < 201 then (if k < 199 then fL94 k else fL95 k) else (if k < 203 then fL96 k else fL97 k)) else (if k < 210 then (if k < 208 then fL98 k else fL99 k) else (if k < 212 then fL100 k else fL101 k))))
private def fL103 (k : ℕ) := (if k < 216 then f215 else f216)
private def fL104 (k : ℕ) := (if k < 218 then f217 else f218)
private def fL105 (k : ℕ) := (if k < 220 then f219 else f220)
private def fL106 (k : ℕ) := (if k < 222 then f221 else (if k < 223 then f222 else f223))
private def fL107 (k : ℕ) := (if k < 225 then f224 else f225)
private def fL108 (k : ℕ) := (if k < 227 then f226 else f227)
private def fL109 (k : ℕ) := (if k < 229 then f228 else f229)
private def fL110 (k : ℕ) := (if k < 231 then f230 else (if k < 232 then f231 else f232))
private def fL111 (k : ℕ) := (if k < 234 then f233 else f234)
private def fL112 (k : ℕ) := (if k < 236 then f235 else f236)
private def fL113 (k : ℕ) := (if k < 238 then f237 else f238)
private def fL114 (k : ℕ) := (if k < 240 then f239 else (if k < 241 then f240 else f241))
private def fL115 (k : ℕ) := (if k < 243 then f242 else f243)
private def fL116 (k : ℕ) := (if k < 245 then f244 else f245)
private def fL117 (k : ℕ) := (if k < 247 then f246 else f247)
private def fL118 (k : ℕ) := (if k < 249 then f248 else (if k < 250 then f249 else f250))
private def fL119 (k : ℕ) := (if k < 233 then (if k < 224 then (if k < 219 then (if k < 217 then fL103 k else fL104 k) else (if k < 221 then fL105 k else fL106 k)) else (if k < 228 then (if k < 226 then fL107 k else fL108 k) else (if k < 230 then fL109 k else fL110 k))) else (if k < 242 then (if k < 237 then (if k < 235 then fL111 k else fL112 k) else (if k < 239 then fL113 k else fL114 k)) else (if k < 246 then (if k < 244 then fL115 k else fL116 k) else (if k < 248 then fL117 k else fL118 k))))
private def fL120 (k : ℕ) := (if k < 252 then f251 else f252)
private def fL121 (k : ℕ) := (if k < 254 then f253 else f254)
private def fL122 (k : ℕ) := (if k < 256 then f255 else f256)
private def fL123 (k : ℕ) := (if k < 258 then f257 else (if k < 259 then f258 else f259))
private def fL124 (k : ℕ) := (if k < 261 then f260 else f261)
private def fL125 (k : ℕ) := (if k < 263 then f262 else f263)
private def fL126 (k : ℕ) := (if k < 265 then f264 else f265)
private def fL127 (k : ℕ) := (if k < 267 then f266 else (if k < 268 then f267 else f268))
private def fL128 (k : ℕ) := (if k < 270 then f269 else f270)
private def fL129 (k : ℕ) := (if k < 272 then f271 else f272)
private def fL130 (k : ℕ) := (if k < 274 then f273 else f274)
private def fL131 (k : ℕ) := (if k < 276 then f275 else (if k < 277 then f276 else f277))
private def fL132 (k : ℕ) := (if k < 279 then f278 else f279)
private def fL133 (k : ℕ) := (if k < 281 then f280 else f281)
private def fL134 (k : ℕ) := (if k < 283 then f282 else f283)
private def fL135 (k : ℕ) := (if k < 285 then f284 else (if k < 286 then f285 else f286))
private def fL136 (k : ℕ) := (if k < 269 then (if k < 260 then (if k < 255 then (if k < 253 then fL120 k else fL121 k) else (if k < 257 then fL122 k else fL123 k)) else (if k < 264 then (if k < 262 then fL124 k else fL125 k) else (if k < 266 then fL126 k else fL127 k))) else (if k < 278 then (if k < 273 then (if k < 271 then fL128 k else fL129 k) else (if k < 275 then fL130 k else fL131 k)) else (if k < 282 then (if k < 280 then fL132 k else fL133 k) else (if k < 284 then fL134 k else fL135 k))))
private def fL137 (k : ℕ) := (if k < 288 then f287 else f288)
private def fL138 (k : ℕ) := (if k < 290 then f289 else f290)
private def fL139 (k : ℕ) := (if k < 292 then f291 else f292)
private def fL140 (k : ℕ) := (if k < 294 then f293 else (if k < 295 then f294 else f295))
private def fL141 (k : ℕ) := (if k < 297 then f296 else f297)
private def fL142 (k : ℕ) := (if k < 299 then f298 else f299)
private def fL143 (k : ℕ) := (if k < 301 then f300 else f301)
private def fL144 (k : ℕ) := (if k < 303 then f302 else (if k < 304 then f303 else f304))
private def fL145 (k : ℕ) := (if k < 306 then f305 else f306)
private def fL146 (k : ℕ) := (if k < 308 then f307 else f308)
private def fL147 (k : ℕ) := (if k < 310 then f309 else f310)
private def fL148 (k : ℕ) := (if k < 312 then f311 else (if k < 313 then f312 else f313))
private def fL149 (k : ℕ) := (if k < 315 then f314 else f315)
private def fL150 (k : ℕ) := (if k < 317 then f316 else f317)
private def fL151 (k : ℕ) := (if k < 319 then f318 else f319)
private def fL152 (k : ℕ) := (if k < 321 then f320 else (if k < 322 then f321 else f322))
private def fL153 (k : ℕ) := (if k < 305 then (if k < 296 then (if k < 291 then (if k < 289 then fL137 k else fL138 k) else (if k < 293 then fL139 k else fL140 k)) else (if k < 300 then (if k < 298 then fL141 k else fL142 k) else (if k < 302 then fL143 k else fL144 k))) else (if k < 314 then (if k < 309 then (if k < 307 then fL145 k else fL146 k) else (if k < 311 then fL147 k else fL148 k)) else (if k < 318 then (if k < 316 then fL149 k else fL150 k) else (if k < 320 then fL151 k else fL152 k))))
private def fL154 (k : ℕ) := (if k < 324 then f323 else f324)
private def fL155 (k : ℕ) := (if k < 326 then f325 else f326)
private def fL156 (k : ℕ) := (if k < 328 then f327 else f328)
private def fL157 (k : ℕ) := (if k < 330 then f329 else (if k < 331 then f330 else f331))
private def fL158 (k : ℕ) := (if k < 333 then f332 else f333)
private def fL159 (k : ℕ) := (if k < 335 then f334 else f335)
private def fL160 (k : ℕ) := (if k < 337 then f336 else f337)
private def fL161 (k : ℕ) := (if k < 339 then f338 else (if k < 340 then f339 else f340))
private def fL162 (k : ℕ) := (if k < 342 then f341 else f342)
private def fL163 (k : ℕ) := (if k < 344 then f343 else f344)
private def fL164 (k : ℕ) := (if k < 346 then f345 else f346)
private def fL165 (k : ℕ) := (if k < 348 then f347 else (if k < 349 then f348 else f349))
private def fL166 (k : ℕ) := (if k < 351 then f350 else f351)
private def fL167 (k : ℕ) := (if k < 353 then f352 else f353)
private def fL168 (k : ℕ) := (if k < 355 then f354 else f355)
private def fL169 (k : ℕ) := (if k < 357 then f356 else (if k < 358 then f357 else f358))
private def fL170 (k : ℕ) := (if k < 341 then (if k < 332 then (if k < 327 then (if k < 325 then fL154 k else fL155 k) else (if k < 329 then fL156 k else fL157 k)) else (if k < 336 then (if k < 334 then fL158 k else fL159 k) else (if k < 338 then fL160 k else fL161 k))) else (if k < 350 then (if k < 345 then (if k < 343 then fL162 k else fL163 k) else (if k < 347 then fL164 k else fL165 k)) else (if k < 354 then (if k < 352 then fL166 k else fL167 k) else (if k < 356 then fL168 k else fL169 k))))
private def fL171 (k : ℕ) := (if k < 360 then f359 else f360)
private def fL172 (k : ℕ) := (if k < 362 then f361 else f362)
private def fL173 (k : ℕ) := (if k < 364 then f363 else f364)
private def fL174 (k : ℕ) := (if k < 366 then f365 else (if k < 367 then f366 else f367))
private def fL175 (k : ℕ) := (if k < 369 then f368 else f369)
private def fL176 (k : ℕ) := (if k < 371 then f370 else f371)
private def fL177 (k : ℕ) := (if k < 373 then f372 else f373)
private def fL178 (k : ℕ) := (if k < 375 then f374 else (if k < 376 then f375 else f376))
private def fL179 (k : ℕ) := (if k < 378 then f377 else f378)
private def fL180 (k : ℕ) := (if k < 380 then f379 else f380)
private def fL181 (k : ℕ) := (if k < 382 then f381 else f382)
private def fL182 (k : ℕ) := (if k < 384 then f383 else (if k < 385 then f384 else f385))
private def fL183 (k : ℕ) := (if k < 387 then f386 else f387)
private def fL184 (k : ℕ) := (if k < 389 then f388 else f389)
private def fL185 (k : ℕ) := (if k < 391 then f390 else f391)
private def fL186 (k : ℕ) := (if k < 393 then f392 else (if k < 394 then f393 else f394))
private def fL187 (k : ℕ) := (if k < 377 then (if k < 368 then (if k < 363 then (if k < 361 then fL171 k else fL172 k) else (if k < 365 then fL173 k else fL174 k)) else (if k < 372 then (if k < 370 then fL175 k else fL176 k) else (if k < 374 then fL177 k else fL178 k))) else (if k < 386 then (if k < 381 then (if k < 379 then fL179 k else fL180 k) else (if k < 383 then fL181 k else fL182 k)) else (if k < 390 then (if k < 388 then fL183 k else fL184 k) else (if k < 392 then fL185 k else fL186 k))))
private def fL188 (k : ℕ) := (if k < 396 then f395 else f396)
private def fL189 (k : ℕ) := (if k < 398 then f397 else f398)
private def fL190 (k : ℕ) := (if k < 400 then f399 else f400)
private def fL191 (k : ℕ) := (if k < 402 then f401 else (if k < 403 then f402 else f403))
private def fL192 (k : ℕ) := (if k < 405 then f404 else f405)
private def fL193 (k : ℕ) := (if k < 407 then f406 else f407)
private def fL194 (k : ℕ) := (if k < 409 then f408 else f409)
private def fL195 (k : ℕ) := (if k < 411 then f410 else (if k < 412 then f411 else f412))
private def fL196 (k : ℕ) := (if k < 414 then f413 else f414)
private def fL197 (k : ℕ) := (if k < 416 then f415 else f416)
private def fL198 (k : ℕ) := (if k < 418 then f417 else f418)
private def fL199 (k : ℕ) := (if k < 420 then f419 else (if k < 421 then f420 else f421))
private def fL200 (k : ℕ) := (if k < 423 then f422 else f423)
private def fL201 (k : ℕ) := (if k < 425 then f424 else f425)
private def fL202 (k : ℕ) := (if k < 427 then f426 else f427)
private def fL203 (k : ℕ) := (if k < 429 then f428 else (if k < 430 then f429 else f430))
private def fL204 (k : ℕ) := (if k < 413 then (if k < 404 then (if k < 399 then (if k < 397 then fL188 k else fL189 k) else (if k < 401 then fL190 k else fL191 k)) else (if k < 408 then (if k < 406 then fL192 k else fL193 k) else (if k < 410 then fL194 k else fL195 k))) else (if k < 422 then (if k < 417 then (if k < 415 then fL196 k else fL197 k) else (if k < 419 then fL198 k else fL199 k)) else (if k < 426 then (if k < 424 then fL200 k else fL201 k) else (if k < 428 then fL202 k else fL203 k))))
private def fL205 (k : ℕ) := (if k < 432 then f431 else f432)
private def fL206 (k : ℕ) := (if k < 434 then f433 else f434)
private def fL207 (k : ℕ) := (if k < 436 then f435 else f436)
private def fL208 (k : ℕ) := (if k < 438 then f437 else (if k < 439 then f438 else f439))
private def fL209 (k : ℕ) := (if k < 441 then f440 else f441)
private def fL210 (k : ℕ) := (if k < 443 then f442 else f443)
private def fL211 (k : ℕ) := (if k < 445 then f444 else f445)
private def fL212 (k : ℕ) := (if k < 447 then f446 else (if k < 448 then f447 else f448))
private def fL213 (k : ℕ) := (if k < 450 then f449 else f450)
private def fL214 (k : ℕ) := (if k < 452 then f451 else f452)
private def fL215 (k : ℕ) := (if k < 454 then f453 else f454)
private def fL216 (k : ℕ) := (if k < 456 then f455 else (if k < 457 then f456 else f457))
private def fL217 (k : ℕ) := (if k < 459 then f458 else f459)
private def fL218 (k : ℕ) := (if k < 461 then f460 else f461)
private def fL219 (k : ℕ) := (if k < 463 then f462 else f463)
private def fL220 (k : ℕ) := (if k < 465 then f464 else (if k < 466 then f465 else f466))
private def fL221 (k : ℕ) := (if k < 449 then (if k < 440 then (if k < 435 then (if k < 433 then fL205 k else fL206 k) else (if k < 437 then fL207 k else fL208 k)) else (if k < 444 then (if k < 442 then fL209 k else fL210 k) else (if k < 446 then fL211 k else fL212 k))) else (if k < 458 then (if k < 453 then (if k < 451 then fL213 k else fL214 k) else (if k < 455 then fL215 k else fL216 k)) else (if k < 462 then (if k < 460 then fL217 k else fL218 k) else (if k < 464 then fL219 k else fL220 k))))
private def fL222 (k : ℕ) := (if k < 468 then f467 else f468)
private def fL223 (k : ℕ) := (if k < 470 then f469 else f470)
private def fL224 (k : ℕ) := (if k < 472 then f471 else f472)
private def fL225 (k : ℕ) := (if k < 474 then f473 else (if k < 475 then f474 else f475))
private def fL226 (k : ℕ) := (if k < 477 then f476 else f477)
private def fL227 (k : ℕ) := (if k < 479 then f478 else f479)
private def fL228 (k : ℕ) := (if k < 481 then f480 else f481)
private def fL229 (k : ℕ) := (if k < 483 then f482 else (if k < 484 then f483 else f484))
private def fL230 (k : ℕ) := (if k < 486 then f485 else f486)
private def fL231 (k : ℕ) := (if k < 488 then f487 else f488)
private def fL232 (k : ℕ) := (if k < 490 then f489 else f490)
private def fL233 (k : ℕ) := (if k < 492 then f491 else (if k < 493 then f492 else f493))
private def fL234 (k : ℕ) := (if k < 495 then f494 else f495)
private def fL235 (k : ℕ) := (if k < 497 then f496 else f497)
private def fL236 (k : ℕ) := (if k < 499 then f498 else f499)
private def fL237 (k : ℕ) := (if k < 501 then f500 else (if k < 502 then f501 else f502))
private def fL238 (k : ℕ) := (if k < 485 then (if k < 476 then (if k < 471 then (if k < 469 then fL222 k else fL223 k) else (if k < 473 then fL224 k else fL225 k)) else (if k < 480 then (if k < 478 then fL226 k else fL227 k) else (if k < 482 then fL228 k else fL229 k))) else (if k < 494 then (if k < 489 then (if k < 487 then fL230 k else fL231 k) else (if k < 491 then fL232 k else fL233 k)) else (if k < 498 then (if k < 496 then fL234 k else fL235 k) else (if k < 500 then fL236 k else fL237 k))))
private def fL239 (k : ℕ) := (if k < 504 then f503 else f504)
private def fL240 (k : ℕ) := (if k < 506 then f505 else f506)
private def fL241 (k : ℕ) := (if k < 508 then f507 else f508)
private def fL242 (k : ℕ) := (if k < 510 then f509 else (if k < 511 then f510 else f511))
private def fL243 (k : ℕ) := (if k < 513 then f512 else f513)
private def fL244 (k : ℕ) := (if k < 515 then f514 else f515)
private def fL245 (k : ℕ) := (if k < 517 then f516 else f517)
private def fL246 (k : ℕ) := (if k < 519 then f518 else (if k < 520 then f519 else f520))
private def fL247 (k : ℕ) := (if k < 522 then f521 else f522)
private def fL248 (k : ℕ) := (if k < 524 then f523 else f524)
private def fL249 (k : ℕ) := (if k < 526 then f525 else f526)
private def fL250 (k : ℕ) := (if k < 528 then f527 else (if k < 529 then f528 else f529))
private def fL251 (k : ℕ) := (if k < 531 then f530 else f531)
private def fL252 (k : ℕ) := (if k < 533 then f532 else f533)
private def fL253 (k : ℕ) := (if k < 535 then f534 else f535)
private def fL254 (k : ℕ) := (if k < 537 then f536 else (if k < 538 then f537 else f538))
private def fL255 (k : ℕ) := (if k < 521 then (if k < 512 then (if k < 507 then (if k < 505 then fL239 k else fL240 k) else (if k < 509 then fL241 k else fL242 k)) else (if k < 516 then (if k < 514 then fL243 k else fL244 k) else (if k < 518 then fL245 k else fL246 k))) else (if k < 530 then (if k < 525 then (if k < 523 then fL247 k else fL248 k) else (if k < 527 then fL249 k else fL250 k)) else (if k < 534 then (if k < 532 then fL251 k else fL252 k) else (if k < 536 then fL253 k else fL254 k))))
private def fL256 (k : ℕ) := (if k < 540 then f539 else f540)
private def fL257 (k : ℕ) := (if k < 542 then f541 else f542)
private def fL258 (k : ℕ) := (if k < 544 then f543 else f544)
private def fL259 (k : ℕ) := (if k < 546 then f545 else (if k < 547 then f546 else f547))
private def fL260 (k : ℕ) := (if k < 549 then f548 else f549)
private def fL261 (k : ℕ) := (if k < 551 then f550 else f551)
private def fL262 (k : ℕ) := (if k < 553 then f552 else f553)
private def fL263 (k : ℕ) := (if k < 555 then f554 else (if k < 556 then f555 else f556))
private def fL264 (k : ℕ) := (if k < 558 then f557 else f558)
private def fL265 (k : ℕ) := (if k < 560 then f559 else f560)
private def fL266 (k : ℕ) := (if k < 562 then f561 else f562)
private def fL267 (k : ℕ) := (if k < 564 then f563 else (if k < 565 then f564 else f565))
private def fL268 (k : ℕ) := (if k < 567 then f566 else f567)
private def fL269 (k : ℕ) := (if k < 569 then f568 else f569)
private def fL270 (k : ℕ) := (if k < 571 then f570 else f571)
private def fL271 (k : ℕ) := (if k < 573 then f572 else (if k < 574 then f573 else f574))
private def fL272 (k : ℕ) := (if k < 557 then (if k < 548 then (if k < 543 then (if k < 541 then fL256 k else fL257 k) else (if k < 545 then fL258 k else fL259 k)) else (if k < 552 then (if k < 550 then fL260 k else fL261 k) else (if k < 554 then fL262 k else fL263 k))) else (if k < 566 then (if k < 561 then (if k < 559 then fL264 k else fL265 k) else (if k < 563 then fL266 k else fL267 k)) else (if k < 570 then (if k < 568 then fL268 k else fL269 k) else (if k < 572 then fL270 k else fL271 k))))
private def fL273 (k : ℕ) := (if k < 287 then (if k < 143 then (if k < 71 then (if k < 35 then fL17 k else fL34 k) else (if k < 107 then fL51 k else fL68 k)) else (if k < 215 then (if k < 179 then fL85 k else fL102 k) else (if k < 251 then fL119 k else fL136 k))) else (if k < 431 then (if k < 359 then (if k < 323 then fL153 k else fL170 k) else (if k < 395 then fL187 k else fL204 k)) else (if k < 503 then (if k < 467 then fL221 k else fL238 k) else (if k < 539 then fL255 k else fL272 k))))
private def cL274 (k : ℕ) := (if k < 2 then c2 else (if k < 3 then c3 else c5))
private def cL275 (k : ℕ) := (if k < 11 then (if k < 7 then c7 else c11) else (if k < 13 then c13 else c17))
private def cL276 (k : ℕ) := (if k < 23 then (if k < 19 then c19 else c23) else (if k < 29 then c29 else c31))
private def cL277 (k : ℕ) := (if k < 41 then (if k < 37 then c37 else c41) else (if k < 43 then c43 else c47))
private def cL278 (k : ℕ) := (if k < 59 then (if k < 53 then c53 else c59) else (if k < 61 then c61 else c67))
private def cL279 (k : ℕ) := (if k < 73 then (if k < 71 then c71 else c73) else (if k < 79 then c79 else c83))
private def cL280 (k : ℕ) := (if k < 97 then (if k < 89 then c89 else c97) else (if k < 101 then c101 else c103))
private def cL281 (k : ℕ) := (if k < 109 then (if k < 107 then c107 else c109) else (if k < 113 then c113 else c127))
private def cL282 (k : ℕ) := (if k < 131 then c131 else (if k < 137 then c137 else c139))
private def cL283 (k : ℕ) := (if k < 151 then (if k < 149 then c149 else c151) else (if k < 157 then c157 else c163))
private def cL284 (k : ℕ) := (if k < 173 then (if k < 167 then c167 else c173) else (if k < 179 then c179 else c181))
private def cL285 (k : ℕ) := (if k < 193 then (if k < 191 then c191 else c193) else (if k < 197 then c197 else c199))
private def cL286 (k : ℕ) := (if k < 223 then (if k < 211 then c211 else c223) else (if k < 227 then c227 else c229))
private def cL287 (k : ℕ) := (if k < 239 then (if k < 233 then c233 else c239) else (if k < 241 then c241 else c251))
private def cL288 (k : ℕ) := (if k < 263 then (if k < 257 then c257 else c263) else (if k < 269 then c269 else c271))
private def cL289 (k : ℕ) := (if k < 281 then (if k < 277 then c277 else c281) else (if k < 283 then c283 else c293))
private def cL290 (k : ℕ) := (if k < 127 then (if k < 47 then (if k < 17 then (if k < 5 then cL274 k else cL275 k) else (if k < 31 then cL276 k else cL277 k)) else (if k < 83 then (if k < 67 then cL278 k else cL279 k) else (if k < 103 then cL280 k else cL281 k))) else (if k < 199 then (if k < 163 then (if k < 139 then cL282 k else cL283 k) else (if k < 181 then cL284 k else cL285 k)) else (if k < 251 then (if k < 229 then cL286 k else cL287 k) else (if k < 271 then cL288 k else cL289 k))))
private def cL291 (k : ℕ) := (if k < 4 then c2 else (if k < 9 then c3 else c5))
private def cL292 (k : ℕ) := (if k < 121 then (if k < 49 then c7 else c11) else (if k < 169 then c13 else c17))
private def cL293 (k : ℕ) := (if k < 529 then (if k < 361 then c19 else c23) else (if k < 841 then c29 else c31))
private def cL294 (k : ℕ) := (if k < 1681 then (if k < 1369 then c37 else c41) else (if k < 1849 then c43 else c47))
private def cL295 (k : ℕ) := (if k < 3481 then (if k < 2809 then c53 else c59) else (if k < 3721 then c61 else c67))
private def cL296 (k : ℕ) := (if k < 5329 then (if k < 5041 then c71 else c73) else (if k < 6241 then c79 else c83))
private def cL297 (k : ℕ) := (if k < 9409 then (if k < 7921 then c89 else c97) else (if k < 10201 then c101 else c103))
private def cL298 (k : ℕ) := (if k < 11881 then (if k < 11449 then c107 else c109) else (if k < 12769 then c113 else c127))
private def cL299 (k : ℕ) := (if k < 17161 then c131 else (if k < 18769 then c137 else c139))
private def cL300 (k : ℕ) := (if k < 22801 then (if k < 22201 then c149 else c151) else (if k < 24649 then c157 else c163))
private def cL301 (k : ℕ) := (if k < 29929 then (if k < 27889 then c167 else c173) else (if k < 32041 then c179 else c181))
private def cL302 (k : ℕ) := (if k < 37249 then (if k < 36481 then c191 else c193) else (if k < 38809 then c197 else c199))
private def cL303 (k : ℕ) := (if k < 49729 then (if k < 44521 then c211 else c223) else (if k < 51529 then c227 else c229))
private def cL304 (k : ℕ) := (if k < 57121 then (if k < 54289 then c233 else c239) else (if k < 58081 then c241 else c251))
private def cL305 (k : ℕ) := (if k < 69169 then (if k < 66049 then c257 else c263) else (if k < 72361 then c269 else c271))
private def cL306 (k : ℕ) := (if k < 78961 then (if k < 76729 then c277 else c281) else (if k < 80089 then c283 else c293))
private def cL307 (k : ℕ) := (if k < 16129 then (if k < 2209 then (if k < 289 then (if k < 25 then cL291 k else cL292 k) else (if k < 961 then cL293 k else cL294 k)) else (if k < 6889 then (if k < 4489 then cL295 k else cL296 k) else (if k < 10609 then cL297 k else cL298 k))) else (if k < 39601 then (if k < 26569 then (if k < 19321 then cL299 k else cL300 k) else (if k < 32761 then cL301 k else cL302 k)) else (if k < 63001 then (if k < 52441 then cL303 k else cL304 k) else (if k < 73441 then cL305 k else cL306 k))))
private def cL308 (k : ℕ) := (if k < 8 then c2 else (if k < 27 then c3 else c5))
private def cL309 (k : ℕ) := (if k < 1331 then (if k < 343 then c7 else c11) else (if k < 2197 then c13 else c17))
private def cL310 (k : ℕ) := (if k < 12167 then (if k < 6859 then c19 else c23) else (if k < 24389 then c29 else c31))
private def cL311 (k : ℕ) := (if k < 68921 then (if k < 50653 then c37 else c41) else (if k < 79507 then c43 else c47))
private def cL312 (k : ℕ) := (if k < 205379 then (if k < 148877 then c53 else c59) else (if k < 226981 then c61 else c67))
private def cL313 (k : ℕ) := (if k < 389017 then (if k < 357911 then c71 else c73) else (if k < 493039 then c79 else c83))
private def cL314 (k : ℕ) := (if k < 912673 then (if k < 704969 then c89 else c97) else (if k < 1030301 then c101 else c103))
private def cL315 (k : ℕ) := (if k < 1295029 then (if k < 1225043 then c107 else c109) else (if k < 1442897 then c113 else c127))
private def cL316 (k : ℕ) := (if k < 2248091 then c131 else (if k < 2571353 then c137 else c139))
private def cL317 (k : ℕ) := (if k < 3442951 then (if k < 3307949 then c149 else c151) else (if k < 3869893 then c157 else c163))
private def cL318 (k : ℕ) := (if k < 5177717 then (if k < 4657463 then c167 else c173) else (if k < 5735339 then c179 else c181))
private def cL319 (k : ℕ) := (if k < 7189057 then (if k < 6967871 then c191 else c193) else (if k < 7645373 then c197 else c199))
private def cL320 (k : ℕ) := (if k < 11089567 then (if k < 9393931 then c211 else c223) else (if k < 11697083 then c227 else c229))
private def cL321 (k : ℕ) := (if k < 13651919 then (if k < 12649337 then c233 else c239) else (if k < 13997521 then c241 else c251))
private def cL322 (k : ℕ) := (if k < 18191447 then (if k < 16974593 then c257 else c263) else (if k < 19465109 then c269 else c271))
private def cL323 (k : ℕ) := (if k < 22188041 then (if k < 21253933 then c277 else c281) else (if k < 22665187 then c283 else c293))
private def cL324 (k : ℕ) := (if k < 2048383 then (if k < 103823 then (if k < 4913 then (if k < 125 then cL308 k else cL309 k) else (if k < 29791 then cL310 k else cL311 k)) else (if k < 571787 then (if k < 300763 then cL312 k else cL313 k) else (if k < 1092727 then cL314 k else cL315 k))) else (if k < 7880599 then (if k < 4330747 then (if k < 2685619 then cL316 k else cL317 k) else (if k < 5929741 then cL318 k else cL319 k)) else (if k < 15813251 then (if k < 12008989 then cL320 k else cL321 k) else (if k < 19902511 then cL322 k else cL323 k))))
private def cL325 (k : ℕ) := (if k < 16 then c2 else (if k < 81 then c3 else c5))
private def cL326 (k : ℕ) := (if k < 14641 then (if k < 2401 then c7 else c11) else (if k < 28561 then c13 else c17))
private def cL327 (k : ℕ) := (if k < 279841 then (if k < 130321 then c19 else c23) else (if k < 707281 then c29 else c31))
private def cL328 (k : ℕ) := (if k < 2825761 then (if k < 1874161 then c37 else c41) else (if k < 3418801 then c43 else c47))
private def cL329 (k : ℕ) := (if k < 12117361 then (if k < 7890481 then c53 else c59) else (if k < 13845841 then c61 else c67))
private def cL330 (k : ℕ) := (if k < 28398241 then (if k < 25411681 then c71 else c73) else (if k < 38950081 then c79 else c83))
private def cL331 (k : ℕ) := (if k < 88529281 then (if k < 62742241 then c89 else c97) else (if k < 104060401 then c101 else c103))
private def cL332 (k : ℕ) := (if k < 141158161 then (if k < 131079601 then c107 else c109) else (if k < 163047361 then c113 else c127))
private def cL333 (k : ℕ) := (if k < 294499921 then c131 else (if k < 352275361 then c137 else c139))
private def cL334 (k : ℕ) := (if k < 519885601 then (if k < 492884401 then c149 else c151) else (if k < 607573201 then c157 else c163))
private def cL335 (k : ℕ) := (if k < 895745041 then (if k < 777796321 then c167 else c173) else (if k < 1026625681 then c179 else c181))
private def cL336 (k : ℕ) := (if k < 1387488001 then (if k < 1330863361 then c191 else c193) else (if k < 1506138481 then c197 else c199))
private def cL337 (k : ℕ) := (if k < 2472973441 then (if k < 1982119441 then c211 else c223) else (if k < 2655237841 then c227 else c229))
private def cL338 (k : ℕ) := (if k < 3262808641 then (if k < 2947295521 then c233 else c239) else (if k < 3373402561 then c241 else c251))
private def cL339 (k : ℕ) := (if k < 4784350561 then (if k < 4362470401 then c257 else c263) else (if k < 5236114321 then c269 else c271))
private def cL340 (k : ℕ) := (if k < 6234839521 then (if k < 5887339441 then c277 else c281) else (if k < 6414247921 then c283 else c293))
private def cL341 (k : ℕ) := (if k < 260144641 then (if k < 4879681 then (if k < 83521 then (if k < 625 then cL325 k else cL326 k) else (if k < 923521 then cL327 k else cL328 k)) else (if k < 47458321 then (if k < 20151121 then cL329 k else cL330 k) else (if k < 112550881 then cL331 k else cL332 k))) else (if k < 1568239201 then (if k < 705911761 then (if k < 373301041 then cL333 k else cL334 k) else (if k < 1073283121 then cL335 k else cL336 k)) else (if k < 3969126001 then (if k < 2750058481 then cL337 k else cL338 k) else (if k < 5393580481 then cL339 k else cL340 k))))
private def cL342 (k : ℕ) := (if k < 32 then c2 else (if k < 243 then c3 else c5))
private def cL343 (k : ℕ) := (if k < 161051 then (if k < 16807 then c7 else c11) else (if k < 371293 then c13 else c17))
private def cL344 (k : ℕ) := (if k < 6436343 then (if k < 2476099 then c19 else c23) else (if k < 20511149 then c29 else c31))
private def cL345 (k : ℕ) := (if k < 115856201 then (if k < 69343957 then c37 else c41) else (if k < 147008443 then c43 else c47))
private def cL346 (k : ℕ) := (if k < 714924299 then (if k < 418195493 then c53 else c59) else (if k < 844596301 then c61 else c67))
private def cL347 (k : ℕ) := (if k < 2073071593 then (if k < 1804229351 then c71 else c73) else (if k < 3077056399 then c79 else c83))
private def cL348 (k : ℕ) := (if k < 8587340257 then (if k < 5584059449 then c89 else c97) else (if k < 10510100501 then c101 else c103))
private def cL349 (k : ℕ) := (if k < 15386239549 then (if k < 14025517307 then c107 else c109) else (if k < 18424351793 then c113 else c127))
private def cL350 (k : ℕ) := (if k < 38579489651 then c131 else (if k < 48261724457 then c137 else c139))
private def cL351 (k : ℕ) := (if k < 78502725751 then (if k < 73439775749 then c149 else c151) else (if k < 95388992557 then c157 else c163))
private def cL352 (k : ℕ) := (if k < 154963892093 then (if k < 129891985607 then c167 else c173) else (if k < 183765996899 then c179 else c181))
private def cL353 (k : ℕ) := (if k < 267785184193 then (if k < 254194901951 then c191 else c193) else (if k < 296709280757 then c197 else c199))
private def cL354 (k : ℕ) := (if k < 551473077343 then (if k < 418227202051 then c211 else c223) else (if k < 602738989907 then c227 else c229))
private def cL355 (k : ℕ) := (if k < 779811265199 then (if k < 686719856393 then c233 else c239) else (if k < 812990017201 then c241 else c251))
private def cL356 (k : ℕ) := (if k < 1258284197543 then (if k < 1121154893057 then c257 else c263) else (if k < 1408514752349 then c269 else c271))
private def cL357 (k : ℕ) := (if k < 1751989905401 then (if k < 1630793025157 then c277 else c281) else (if k < 1815232161643 then c283 else c293))
private def cL358 (k : ℕ) := (if k < 33038369407 then (if k < 229345007 then (if k < 1419857 then (if k < 3125 then cL342 k else cL343 k) else (if k < 28629151 then cL344 k else cL345 k)) else (if k < 3939040643 then (if k < 1350125107 then cL346 k else cL347 k) else (if k < 11592740743 then cL348 k else cL349 k))) else (if k < 312079600999 then (if k < 115063617043 then (if k < 51888844699 then cL350 k else cL351 k) else (if k < 194264244901 then cL352 k else cL353 k)) else (if k < 996250626251 then (if k < 629763392149 then cL354 k else cL355 k) else (if k < 1461660310351 then cL356 k else cL357 k))))
private def cL359 (k : ℕ) := (if k < 64 then c2 else (if k < 729 then c3 else c5))
private def cL360 (k : ℕ) := (if k < 1771561 then (if k < 117649 then c7 else c11) else (if k < 4826809 then c13 else c17))
private def cL361 (k : ℕ) := (if k < 148035889 then (if k < 47045881 then c19 else c23) else (if k < 594823321 then c29 else c31))
private def cL362 (k : ℕ) := (if k < 4750104241 then (if k < 2565726409 then c37 else c41) else (if k < 6321363049 then c43 else c47))
private def cL363 (k : ℕ) := (if k < 42180533641 then (if k < 22164361129 then c53 else c59) else (if k < 51520374361 then c61 else c67))
private def cL364 (k : ℕ) := (if k < 151334226289 then (if k < 128100283921 then c71 else c73) else (if k < 243087455521 then c79 else c83))
private def cL365 (k : ℕ) := (if k < 832972004929 then (if k < 496981290961 then c89 else c97) else (if k < 1061520150601 then c101 else c103))
private def cL366 (k : ℕ) := (if k < 1677100110841 then (if k < 1500730351849 then c107 else c109) else (if k < 2081951752609 then c113 else c127))
private def cL367 (k : ℕ) := (if k < 5053913144281 then c131 else (if k < 6611856250609 then c137 else c139))
private def cL368 (k : ℕ) := (if k < 11853911588401 then (if k < 10942526586601 then c149 else c151) else (if k < 14976071831449 then c157 else c163))
private def cL369 (k : ℕ) := (if k < 26808753332089 then (if k < 21691961596369 then c167 else c173) else (if k < 32894113444921 then c179 else c181))
private def cL370 (k : ℕ) := (if k < 51682540549249 then (if k < 48551226272641 then c191 else c193) else (if k < 58451728309129 then c197 else c199))
private def cL371 (k : ℕ) := (if k < 122978496247489 then (if k < 88245939632761 then c211 else c223) else (if k < 136821750708889 then c227 else c229))
private def cL372 (k : ℕ) := (if k < 186374892382561 then (if k < 160005726539569 then c233 else c239) else (if k < 195930594145441 then c241 else c251))
private def cL373 (k : ℕ) := (if k < 330928743953809 then (if k < 288136807515649 then c257 else c263) else (if k < 378890468381881 then c269 else c271))
private def cL374 (k : ℕ) := (if k < 492309163417681 then (if k < 451729667968489 then c277 else c281) else (if k < 513710701744969 then c283 else c293))
private def cL375 (k : ℕ) := (if k < 4195872914689 then (if k < 10779215329 then (if k < 24137569 then (if k < 15625 then cL359 k else cL360 k) else (if k < 887503681 then cL361 k else cL362 k)) else (if k < 326940373369 then (if k < 90458382169 then cL363 k else cL364 k) else (if k < 1194052296529 then cL365 k else cL366 k))) else (if k < 62103840598801 then (if k < 18755369578009 then (if k < 7212549413161 then cL367 k else cL368 k) else (if k < 35161828327081 then cL369 k else cL370 k)) else (if k < 250058907189001 then (if k < 144215816802121 then cL371 k else cL372 k) else (if k < 396109944105121 then cL373 k else cL374 k))))
private def cL376 (k : ℕ) := (if k < 128 then c2 else (if k < 2187 then c3 else c5))
private def cL377 (k : ℕ) := (if k < 19487171 then (if k < 823543 then c7 else c11) else (if k < 62748517 then c13 else c17))
private def cL378 (k : ℕ) := (if k < 3404825447 then (if k < 893871739 then c19 else c23) else (if k < 17249876309 then c29 else c31))
private def cL379 (k : ℕ) := (if k < 194754273881 then (if k < 94931877133 then c37 else c41) else (if k < 271818611107 then c43 else c47))
private def cL380 (k : ℕ) := (if k < 2488651484819 then (if k < 1174711139837 then c53 else c59) else (if k < 3142742836021 then c61 else c67))
private def cL381 (k : ℕ) := (if k < 11047398519097 then (if k < 9095120158391 then c71 else c73) else (if k < 19203908986159 then c79 else c83))
private def cL382 (k : ℕ) := (if k < 80798284478113 then (if k < 44231334895529 then c89 else c97) else (if k < 107213535210701 then c101 else c103))
private def cL383 (k : ℕ) := (if k < 182803912081669 then (if k < 160578147647843 then c107 else c109) else (if k < 235260548044817 then c113 else c127))
private def cL384 (k : ℕ) := (if k < 662062621900811 then c131 else (if k < 905824306333433 then c137 else c139))
private def cL385 (k : ℕ) := (if k < 1789940649848551 then (if k < 1630436461403549 then c149 else c151) else (if k < 2351243277537493 then c157 else c163))
private def cL386 (k : ℕ) := (if k < 4637914326451397 then (if k < 3622557586593623 then c167 else c173) else (if k < 5888046306640859 then c179 else c181))
private def cL387 (k : ℕ) := (if k < 9974730326005057 then (if k < 9273284218074431 then c191 else c193) else (if k < 11514990476898413 then c197 else c199))
private def cL388 (k : ℕ) := (if k < 27424204663190047 then (if k < 18619893262512571 then c211 else c223) else (if k < 31058537410917803 then c227 else c229))
private def cL389 (k : ℕ) := (if k < 44543599279432079 then (if k < 37281334283719577 then c233 else c239) else (if k < 47219273189051281 then c241 else c251))
private def cL390 (k : ℕ) := (if k < 87034259659851767 then (if k < 74051159531521793 then c257 else c263) else (if k < 101921535994725989 then c269 else c271))
private def cL391 (k : ℕ) := (if k < 138338874920368361 then (if k < 125129118027271453 then c277 else c281) else (if k < 145380128593826227 then c283 else c293))
private def cL392 (k : ℕ) := (if k < 532875860165503 then (if k < 506623120463 then (if k < 410338673 then (if k < 78125 then cL376 k else cL377 k) else (if k < 27512614111 then cL378 k else cL379 k)) else (if k < 27136050989627 then (if k < 6060711605323 then cL380 k else cL381 k) else (if k < 122987386542487 then cL382 k else cL383 k))) else (if k < 12358664279161399 then (if k < 3057125241215467 then (if k < 1002544368429379 then cL384 k else cL385 k) else (if k < 6364290927201661 then cL386 k else cL387 k)) else (if k < 62764785704439251 then (if k < 33025422047685709 then cL388 k else cL389 k) else (if k < 107345794852487791 then cL390 k else cL391 k))))
private def cL393 (k : ℕ) := (if k < 256 then c2 else (if k < 6561 then c3 else c5))
private def cL394 (k : ℕ) := (if k < 214358881 then (if k < 5764801 then c7 else c11) else (if k < 815730721 then c13 else c17))
private def cL395 (k : ℕ) := (if k < 78310985281 then (if k < 16983563041 then c19 else c23) else (if k < 500246412961 then c29 else c31))
private def cL396 (k : ℕ) := (if k < 7984925229121 then (if k < 3512479453921 then c37 else c41) else (if k < 11688200277601 then c43 else c47))
private def cL397 (k : ℕ) := (if k < 146830437604321 then (if k < 62259690411361 then c53 else c59) else (if k < 191707312997281 then c61 else c67))
private def cL398 (k : ℕ) := (if k < 806460091894081 then (if k < 645753531245761 then c71 else c73) else (if k < 1517108809906561 then c79 else c83))
private def cL399 (k : ℕ) := (if k < 7837433594376961 then (if k < 3936588805702081 then c89 else c97) else (if k < 10828567056280801 then c101 else c103))
private def cL400 (k : ℕ) := (if k < 19925626416901921 then (if k < 17181861798319201 then c107 else c109) else (if k < 26584441929064321 then c113 else c127))
private def cL401 (k : ℕ) := (if k < 86730203469006241 then c131 else (if k < 124097929967680321 then c137 else c139))
private def cL402 (k : ℕ) := (if k < 270281038127131201 then (if k < 242935032749128801 then c149 else c151) else (if k < 369145194573386401 then c157 else c163))
private def cL403 (k : ℕ) := (if k < 802359178476091681 then (if k < 604967116961135041 then c167 else c173) else (if k < 1053960288888713761 then c179 else c181))
private def cL404 (k : ℕ) := (if k < 1925122952918976001 then (if k < 1771197285652216321 then c191 else c193) else (if k < 2268453123948987361 then c197 else c199))
private def cL405 (k : ℕ) := (if k < 6115597639891380481 then (if k < 3928797478390152481 then c211 else c223) else (if k < 7050287992278341281 then c227 else c229))
private def cL406 (k : ℕ) := (if k < 10645920227784266881 then (if k < 8686550888106661441 then c233 else c239) else (if k < 11379844838561358721 then c241 else c251))
private def cL407 (k : ℕ) := (if k < 22890010290541014721 then (if k < 19031147999601100801 then c257 else c263) else (if k < 27416893182581291041 then c269 else c271))
private def cL408 (k : ℕ) := (if k < 38873223852623509441 then (if k < 34660765693554192481 then c277 else c281) else (if k < 41142576392052822241 then c283 else c293))
private def cL409 (k : ℕ) := (if k < 67675234241018881 then (if k < 23811286661761 then (if k < 6975757441 then (if k < 390625 then cL393 k else cL394 k) else (if k < 852891037441 then cL395 k else cL396 k)) else (if k < 2252292232139041 then (if k < 406067677556641 then cL397 k else cL398 k) else (if k < 12667700813876161 then cL399 k else cL400 k))) else (if k < 2459374191553118401 then (if k < 498311414318121121 then (if k < 139353667211683681 then cL401 k else cL402 k) else (if k < 1151936657823500641 then cL403 k else cL404 k)) else (if k < 15753961211814252001 then (if k < 7562821648920027361 then cL405 k else cL406 k) else (if k < 29090710405024191361 then cL407 k else cL408 k))))
private def cutoff (h q : ℕ) : Cutoff := match h with
| 0 => cL290 q
| 1 => cL307 q
| 2 => cL324 q
| 3 => cL341 q
| 4 => cL358 q
| 5 => cL375 q
| 6 => cL392 q
| _ => cL409 q
private def gL410 (k : ℕ) := (if k < 6 then (if k < 3 then (if k < 1 then 0x740c606890010981f472084641386c1184c0c41804008 else (if k < 2 then 0x530b3438c42c10d39099780f5524951d0af3e48b24c831fc821a057004400d42d0c00e03009 else 0x2721d83ca1828e64e0b5304bc3951e4cd2800c01360892887a21c7b15853110541605513c420e4210941a0a02a0881202c05)) else (if k < 4 then 0x17c6dc01430f01b4be218da0f4471d8941ac380903a05c140701f05400 else (if k < 5 then 0x71298780ec37230011404b120290bc3306c1300803 else 0x30c3a0f4240e03f128170501100001))) else (if k < 9 then (if k < 7 then 0x308b2410012947023c340601e05804 else (if k < 8 then 0x1b49531c740f4351840111c770e8380902b05c230500c02800 else 0xd8224582846a1f0cf4bc7a750ef708ce6ed203d1b16b48a668aa21c0118c6f244532689215448258511084d110390ec370a41a084250b81201402)) else (if k < 11 then (if k < 10 then 0x188e22080117c431645d0f02c0700e01c06 else 0x22d18c51334371bc6a004480ec71134781402125c29068330bc1300803) else (if k < 12 then 0x1031005c0fc0e04401 else 0xc2234662c8212a4011c05a2781a0801e05804))))
private def gL411 (k : ℕ) := (if k < 19 then (if k < 16 then (if k < 14 then 0xed2acdb3110d754c7254de238d7218571b4b90f4011d06911c601b83a0e035090170502703000 else (if k < 15 then 0x481c4441e001140290942f0cc1204c0500803 else 0x222219e23c52c11c01238c83e09d4403d0e8240e07505c1c0502607400)) else (if k < 17 then 0x428cc21d42270391e8423600414c5516050094330bc220481301403 else (if k < 18 then 0x2d08e354f13b0ee1dca03a586290862206d004470f43a1845c0e02405c2b0502302800 else 0x5190b7a1157611b5a536448903fd412a4b12e0b6010ae214791946616c5a08452068410d8180800d))) else (if k < 22 then (if k < 20 then 0x1003515c3f0381103001 else (if k < 21 then 0x2291688166340804fc4849db53f55000c04210e034c6f18ca31f07e134512043b0a437084450f81a1241903c02 else 0x10c9b0045e17c400f05d1642c0700e01c06)) else (if k < 24 then (if k < 23 then 0x335023be1e21d6e328911bc80228aa4bc9a1f0a2010962988918c7a2106a16092154531344211048144390ec370a41a084250b81201402 else 0xd51dca41b48e15c740e03d1843511c3a00488090170ac230500c02800) else (if k < 25 then 0x177794c616cb6241002b0982ec65148041044e118360c41803408 else 0x380503f05c1100001))))
private def gL412 (k : ℕ) := (if k < 32 then (if k < 29 then (if k < 27 then 0x17187c780107a14c39140421c4440942f0cc220481301403 else (if k < 28 then 0x2197e444c90044726c5f1883a178380f467090430703c05c1401c00 else 0x6a1ec7a160eb14c91228bc1089c1bc4d010541f048144440ec4f154560e4370a4210a81a094280480b01402)) else (if k < 30 then 0x8f8b33d521310ba2c0c7350ab254f624c742bc822dc991fc831a057004400d42d0c00e03009 else (if k < 31 then 0x1f4041906c068901c84e084461303104008 else 0xc31005c0fc0e04401))) else (if k < 35 then (if k < 33 then 0x10f304cd211333dd234b5d129962300e52007c0105118c8c13c56120541343b0dc4b0a42a0841a0a01b02c02 else (if k < 34 then 0x8ad142189b17c621b4762f86b0043a11c3d10c380903c070170501501c00 else 0xcf1f0a11e855160e1211bd380aa628801346f21c0418c7e1a881120440ec3914c510a442114370f8250480f01402)) else (if k < 37 then (if k < 36 then 0xdd0e84a0fc240e01405c1100001 else 0x8d2947023c340601e05804) else (if k < 38 then 0x488a82dcdc2b46122c3d0e88815c77004470d4380902b05c1408c0c02800 else 0xf78bccd1f11d365ef7588448dbc18ce54e06f4d004228c11eca7144cb1a84d1508c1583b13c480dc4b0a4210a81a0a01b02c02))))
private def gL413 (k : ℕ) := (if k < 45 then (if k < 42 then (if k < 40 then 0x37d371fc0127c941005d1642c0701f03806 else (if k < 41 then 0x13b5d4d0458e34d404314a31e0211c4491401a0cc2f0881306403 else 0x500c48547439121254b0264af22cb32acf94c8ba37cc72087f24c8315c68004400d42d0c00e03009)) else (if k < 43 then 0x4949e2345a1c066068180801e05804 else (if k < 44 then 0x22e218ec435dc438b9374ab2dd993788e1b4bd11c742540115c6e0f469180380e8350901709c1403000 else 0xfe14cf3154041c4581084414039094330bc220481301403))) else (if k < 48 then (if k < 46 then 0x47c0111d010e05d1643d0e824070170502c01800 else (if k < 47 then 0x4b1e03b38cea2108c134371f004140330a42f06c1300803 else 0x218dc220a815d071dd13290470e0610043d0d43a0902b05c1408c0c02800)) else (if k < 50 then (if k < 49 then 0x494e7308212788d2c870068730601e05804 else 0x86c400d43f0381103001) else (if k < 51 then 0x8a4d4d65d4a3705663847c201a000c8118cfa34cd01204d1bc511f83b0dc290843e114490681903c02 else 0x6217c0117843174590f02c0381c01c06))))
private def gL414 (k : ℕ) := (if k < 58 then (if k < 55 then (if k < 53 then 0x5f4d97e11d2986f210bc228a72d4511a88018c7b1347c230561203b1504f0dc4b0a42a068210a01b02c02 else (if k < 54 then 0x86488c9291132810722114578e83c48e36cd711c6d1dc010e8610f45c0e02405c2b08c1402800 else 0x1188d13831278700781602004)) else (if k < 56 then 0x218dd3d90659cdc11cb420c6d2cc931a0990f43a0e0010c0241282d05c1402400 else (if k < 57 then 0x1c451140390dc250cc2f0a41204c0500803 else 0x17e445c42f4f1005591883d17c5e0e84719c380901c10c3c05c1401c00))) else (if k < 61 then (if k < 59 then 0xa121d652889c2f1cd720e56d87b00c02224aa2447a1545814c5613c44108540e421068250a8280881202c05 else (if k < 60 then 0xd42c07f170400fc0e04401 else 0x8de195ed004f1cb5e4c64e9052b0042ecd2260bf1181a138210c4180c808)) else (if k < 63 then (if k < 62 then 0x37caf0d43f0381103001 else 0x8f2303d11a5c0a23388a33d2a5bca6425b22109c244871a86f1549a18c58258481e8921345314442110390ec3706829084250b81201402) else (if k < 64 then 0x9b188760043d1ac3a11c241783810c3c05c1c0501501c00 else 0x6a3f4e1160d31f063339cc380ca210802240333c7e144482044d1084414c370ec450e4290f8250480f01402))))
private def gL415 (k : ℕ) := (if k < 71 then (if k < 68 then (if k < 66 then 0xf42412838050170fc1100001 else (if k < 67 then 0x5c94f318b63f0902605b2b052214651e4041044e118360c41803408 else 0x488e841df178c881b4a83a58935c8b1dc8e004471843a0f4381702405c2b0502302800)) else (if k < 69 then 0x174490aa329f321d092d4a23316b5851d244f43acc100c02284d12707a14c4415442158541604f0e4210941a0a8280881202c05 else (if k < 70 then 0x8c627209ec775b85699e0180126cc81009d1d45e17c6210c3c0702603807 else 0xe31c4fe1f0a31bc3b0dc49084500a4330682f04c1900803))) else (if k < 74 then (if k < 72 then 0x2bd0d390b0818f537d5a311a42e88b254d41fc8315c822647424c68004400d4300b40e03009 else (if k < 73 then 0xa91689e1c08d1981a0801e05804 else 0x10721888184c92d0a03a4ee3706d22ca42a0473a0011dc3d0e8381702405c2b0502302800)) else (if k < 76 then (if k < 75 then 0x511206f1358c0ec8c1403712c290cc2f06c1300803 else 0x11c010e85d0e059090170501c0b01d01800) else (if k < 77 then 0x2291e8a2154a120051211283acfd3e86a134031bc89120811f84418c530ec420e437114290943e0480f01402 else 0x6d2b44735495324612a077238570e8880043d0d438090170ac230500c02800))))
private def gL416 (k : ℕ) := (if k < 84 then (if k < 81 then (if k < 79 then 0x308e70849e234701cc1a0601e05804 else (if k < 80 then 0xc34f8400d43f0381103001 else 0x17f229c566071120f31443725c500a421068330bc1300803)) else (if k < 82 then 0x844ba250e263c002089f174401642c0701f03806 else (if k < 83 then 0x23a474cf24534360874695b289521e8d132c03008cc1ecbc39842110aa14c551605613c540e421068250a02a0881202c05 else 0x280de2d17336cab3ecee3248e3b0d74187422cb91b4ad004470f4571a46e1803a0e035090170502703000))) else (if k < 87 then (if k < 85 then 0x2604e118700c4180781602004 else (if k < 86 then 0x8688620ca02386d2d0d722c47264680f4380e8010c0241282d05c1402400 else 0x1e07115458245a70083914c50094330bc220481301403)) else (if k < 89 then (if k < 88 then 0xc93696d431ac1b519250a03c0470f43a1ac241d83805c140701f05400 else 0x1383057d39480210a63dd5f228ea1f0cb1a9851444d2307b1bc4f18ca7120541583b12c370a42a084280681b02c02) else (if k < 90 then 0x45d030d43f0440e03001 else 0x2235d9d7719646b8044f504241393c92e2948f1c87d1b01a19021130180d010))))
private def gL417 (k : ℕ) := (if k < 98 then (if k < 94 then (if k < 92 then 0x3515c3f0381103001 else (if k < 93 then 0x6321e1384a0e480893307a461297a8ef580845a0eb3280b2489a154962007c408911bc481a85111058134531083b0dc390a421068250b81201402 else 0x9b1785f430471d8db0e83d0e0621ac2410c3c05c1c0501501c00)) else (if k < 96 then (if k < 95 then 0x2306a1c4a6364371f08a12c781203b140330a42f06c1300803 else 0xe8c30fc3805c140901100001) else (if k < 97 then 0x260461c0310781602004 else 0xfb8051c7acde255c02b46d280ab3c517658af2d08e218b92dc8b2f4741b80115c3d180471a4380e8350901709c1403000))) else (if k < 101 then (if k < 99 then 0xcf160847d08718c541ec4d1a88a35853120550ec421bc5613c51110370a4210682a094280480b01402 else (if k < 100 then 0x320824b1cf274ba4ad480009b1d4061005f1786210c3c0702603807 else 0xa3315164fce3428021c4211e0501241a0cc2f0881306403)) else (if k < 103 then (if k < 102 then 0x1551005c0fc0e04401 else 0x51915545122e0fc4c56a5591b53d925150b570ff2d8a94c0042c4ae21479198651685b0841a148410d8180800d) else (if k < 104 then 0x218a4221171d08e370771b46111c3d0d4010e03a090170ac230500c02800 else 0x34c6a3307a2987c4905821c03134552008118c5114c6f1103b10848114390dc290f8250480f01402))))
private def gL418 (k : ℕ) := (if k < 111 then (if k < 108 then (if k < 106 then 0x5d11c380f459090170501c0b01d01800 else (if k < 107 then 0xa121c515a0d1205275b95013491608551a86f1f853108480ec440dc3e0e4450a4250480f01402 else 0x238e911cb41dc742bc3d254c422c571b4010e8610d438090170ac230500c02800)) else (if k < 109 then 0x3f11b5c963515157d8ff2d90b6a0b8558ae2c5432a404214791946616c5a08452068410d8180800d else (if k < 110 then 0x30c7f170400fc0e04401 else 0x2215514238cd0008a31e071084501241a0cc2f0881306403))) else (if k < 114 then (if k < 112 then 0x521401fd9c000822740626c751005f178431883c0702603807 else (if k < 113 then 0x532245121c63330ce120581ec7a1506f13c3710856154440e43b08429068250a8280480b01402 else 0x36d0874cc9238c72acad218b71d06d3108b0044715c6e0f43a1a4600e035090170502703000)) else (if k < 116 then (if k < 115 then 0x260b20c4460781602004 else 0xf43a0e024050170fc1100001) else (if k < 117 then 0x511346a1bca7120711407812c290bc3306c1300803 else 0x761789b280470e86b0f43817c430903c0701405c1501c00))))
private def gL419 (k : ℕ) := (if k < 124 then (if k < 121 then (if k < 119 then 0x8d8eb5e9241a892228a63bcd66f87a479572592a4a4803287c33451288872705814c842244d26844154420e4480ec290dc1a084250b81201402 else (if k < 120 then 0x950d43f0381103001 else 0x1645d9db7253d6cdb065d9563547010f24116c538902948f0687d1b07219021130180d010)) else (if k < 122 then 0x821fc400d43f0381103001 else (if k < 123 then 0x2388cc7b30123830e539a007ec6f3a99d4b4d9200b5210481f0511a84d2305618c4f1503b0dc4b0a829084280681b02c02 else 0x369534dd6d324db1b4bd52cbe11c940f43a1d86b0e02405c140701f05400))) else (if k < 127 then (if k < 125 then 0xaa21c7a154a20084414039094330bc220481301403 else (if k < 126 then 0x4844724cb435c861b4830f43a0e0010c0240b44a05c1402400 else 0x234460c4180781602004)) else (if k < 129 then (if k < 128 then 0x86862162e4bd450ed4211c54cad311173790e238ab2546d3ec74004601b85711c690e83d0e0350901709c1403000 else 0x5ad344787a2d4cf245743991857ccb580eb00c022707b1545315858110541084f0e421068250a02a0881202c05) else (if k < 130 then 0x119388f047c941fc9f1005d1642c0701f03806 else 0x7c508a61343b3cc6a1c45118c781203725c2114029068330bc1300803))))
private def gL420 (k : ℕ) := (if k < 137 then (if k < 134 then (if k < 132 then 0x40c400d43f0381103001 else (if k < 133 then 0xe7510c276958728212c89e1c08d1cc1a0601e05804 else 0x578af2917c374862388811cc70f4ee22c9515c610e8010e0350902b05c230500c02800)) else (if k < 135 then 0x425bc6a3848a4788434c7a3444815453160811103b1444d0e4450dc290f8250480f01402 else (if k < 136 then 0x8e1645d27da90e8380f4f8090170502c0701d01800 else 0x22a02120ce144c029c783f8801403712c290cc2f06c1300803))) else (if k < 140 then (if k < 138 then 0xdb3b0e91b48b220a02a077004470e03d0e8611702405c2b0502302800 else (if k < 139 then 0x702e0e7278c22345a1981a0801e05804 else 0xf9264b7484742b4e42bc95528b02ccf520cba1fc5720868004400d42d0c00e03009)) else (if k < 142 then (if k < 141 then 0x428c518cfe08471140a30dc331241a0a42f04c1900803 else 0x2087f4acc80189b274751005f1885e10c3c0702603807) else (if k < 143 then 0x5e0a1834f41ed09585ce56cca460d1288d86107a00c911545413c4416053108560e421068250a8280881202c05 else 0x218b42806d22c88290d511c612a0010f477170380e82405c2b08c1402800))))
private def gL421 (k : ℕ) := (if k < 150 then (if k < 147 then (if k < 145 then 0x260795a48546c5b400522b090194041044e118360c41803408 else (if k < 146 then 0xc3090470e03f05c4a0501100001 else 0x3e88a2047c344e149c6a14c4d18c7e1e86f1543b120510e444114420f8370a4250480f01402)) else (if k < 148 then 0x8626c760e8471885f0f4380906b10c3c05c1c0501501c00 else (if k < 149 then 0x224ef8b0ce269ff4a1e9784cf2287a2989c244cc65180284842a8872484818c532006a1609615451134440e4420ec290dc21068250b81201402 else 0x30c400d43f0381103001))) else (if k < 153 then (if k < 151 then 0x8ed3a5dd3c81d7b6bdaa66c0431890414d22fcbb260ac0684e118210c4180c808 else (if k < 152 then 0x1fd551005c0fc0e04401 else 0xca7987a594d8468f4304872a89128803158cb2d4891ec5516053150441084f0e4210941a0a8280881202c05)) else (if k < 155 then (if k < 154 then 0x224188bd3705f0e85e11c3d0e06710c1c0903c05c1401c00 else 0x1104d0a43b14042094330bc1204c0500803) else (if k < 156 then 0x3d8f52646d24d142383d22cb420c6811c380e801090300b44a05c1402400 else 0x9839c310781602004))))
private def gL422 (k : ℕ) := (if k < 163 then (if k < 160 then (if k < 158 then 0x2908e1dcd53b1223a1061b488004470f45c0e0610e82405c2b08c1402800 else (if k < 159 then 0x1450f33933589231f0f7364802f0631bcea1a8a72304d1ec481584f150370ec4b084290a8280681b02c02 else 0x47c9f188e217c5e174431003c1642c0381c01c06)) else (if k < 161 then 0x22a4ecd64fc8a4d4d0384801bca3380631a8c51f848204511343b0dc291143e0841a1241903c02 else (if k < 162 then 0x744f8400d43f0381103001 else 0x511fc7b8c22c89e1c08d068730601e05804))) else (if k < 166 then (if k < 164 then 0x220a4439670e8572ac742bc8b2a06d0e077004610f435090170ac1408c0c02800 else (if k < 165 then 0xd6200841a8481c43b12c37140290cc2f06c1300803 else 0x388ec404a027c5d0e838164470f424070170502c01800)) else (if k < 168 then (if k < 167 then 0x14c712890a21c44224780e450094330bc220481301403 else 0x218b9840de1d11c434b73b4dc2ad082806d22cad0044715c6e0f4690e83818035090170502703000) else (if k < 169 then 0x708c85a308b22786623421068180801e05804 else 0x8e4e41fcb0529403b4ab24caf37cd435cb32647420c571a082004400d42d0c00e03009))))
private def gL423 (k : ℕ) := (if k < 176 then (if k < 173 then (if k < 171 then 0x428f3764fe28d16314d01c478084501241a0cc2f0881306403 else (if k < 172 then 0xe24dd4b464f0350942084027c5d1642c0701f03806 else 0xc18a0a6211527d4b577c631f0e51a8f76988a61d0f2f0a7300801447b158481344f150370ec4b0a42a084280681b02c02)) else (if k < 174 then 0x21888255a315ca40f4471dc3a184010d438090170ac230500c02800 else (if k < 175 then 0x1253c8c2234b21c08f294340601e05804 else 0x38090170fc4a0501100001))) else (if k < 179 then (if k < 177 then 0xe120455224843f4533e8801e87c1f86a1604222848144441343e0e43b0dc29114250480f01402 else (if k < 178 then 0x1f026c621d85e71cdd0f43a17c6b0903810c3c070170501501c00 else 0x23d2d52d43dfe5e0a71bdde304e670cce2f08c684846447b1585113480300631205413c370ec4b0a4210a8280681b02c02)) else (if k < 181 then (if k < 180 then 0xf9171031007f0fc0e04401 else 0x190010721f4642406c0684e084461303104008) else (if k < 182 then 0x2354ca0b820df4ace42554c620b331c8220cb01d08b24c681fc57004400d42d0c00e03009 else 0x1506a1bca22847b154582284f1f04d18c512244211056120530dc3b0a41a0842a0a0250480b01402))))
private def gL424 (k : ℕ) := (if k < 189 then (if k < 186 then (if k < 184 then 0x17326c6d2386211d1117c3d1783a0e02410c1c19c3c05c1401c00 else (if k < 185 then 0xf32845338c581c45010878110390cc250bc220481301403 else 0xe8c311c380f4240fc170501100001)) else (if k < 187 then 0xb61e512260ac4f0bb2149016cc6148041044e118360c41803408 else (if k < 188 then 0xe98103a290d52dc951dc3d324ab22c880e061004240d4170ac230500c02800 else 0x1298947a3590925a03285204092a335574bd8e3bd8b51d8124880298872249c2107c26863228511605313455120441083b0e43708429068250b81201402))) else (if k < 192 then (if k < 190 then 0x5f1005d164430f02c0700e01c06 else (if k < 191 then 0x298d6380c528cfd34dba4eda555193228cd1f0842006a14448134810ec7e0a437124450843e0681903c02 else 0x1fcb00d44015c3f0381103001)) else (if k < 194 then (if k < 193 then 0x2268714642d127b5e45056a2d8ae6fdb958d51454903f15d4d9312c4a9010b821479198651685b06852084410d8180800d else 0x2908641d06749133546d22ca02a0471dc011843d0e05c0e82405c2b08c1402800) else (if k < 195 then 0x284cc110427e89c1c4531607a0e450094330bc220481301403 else 0x1fd4408e3e06d4b0860f54d3212611c380903a2747505c1c0502607400))))
private def gL425 (k : ℕ) := (if k < 203 then (if k < 199 then (if k < 197 then 0x531c47c1103713442140290cc250bc1204c0500803 else (if k < 198 then 0x470a0851f94208e2f4b92bcdd3c4ed2b4ee1d06d00447180691b8570f43a0e0350901709c1403000 else 0x8d0e7308b21c0662788d1681a0801e05804)) else (if k < 201 then (if k < 200 then 0x30d03170400fc0e04401 else 0xe35fc6f824710dc4d120780a49708450068330bc1300803) else (if k < 202 then 0x1fce22c0401885910c3c1742c0381c01c06 else 0x91338aa814805e9f77c90249170424a2480d12286a27063224a132896268871606f1f092144551105313448108390ec370a41a084250b81201402))) else (if k < 206 then (if k < 204 then 0x1d0ed221131dcb72386d1845711c380d43a0043d090170ac1408c0c02800 else (if k < 205 then 0x494e7511e72948f2c9582349e1c0340601e05804 else 0x3805c240fc141281100001)) else (if k < 208 then (if k < 207 then 0x1a87129c37298d9134510ec5012c631e0290bc3306c1300803 else 0x280863750c465b42d1833689411cbe0f46b0e8381d82405c140701f05400) else (if k < 209 then 0x85ca25c49c469ab1e9a267d1821c032845322491154581587b150421104f0e421068250a02a0881202c05 else 0x95390b32c1492acad3d8d42e8932088b20c681d07f26457004400d4300b40e03009))))
private def gL426 (k : ℕ) := (if k < 105 then (if k < 52 then (if k < 26 then (if k < 13 then gL410 k else gL411 k) else (if k < 39 then gL412 k else gL413 k)) else (if k < 78 then (if k < 65 then gL414 k else gL415 k) else (if k < 91 then gL416 k else gL417 k))) else (if k < 157 then (if k < 131 then (if k < 118 then gL418 k else gL419 k) else (if k < 144 then gL420 k else gL421 k)) else (if k < 183 then (if k < 170 then gL422 k else gL423 k) else (if k < 196 then gL424 k else gL425 k))))
private def families (r rank : ℕ) : Family := fL273 ((gL426 r >>> (10*rank)) % 1024)
private def choose := pickRule families cutoff
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b2 : NoSquares 2 2050 := checkEncoded_sound choose 2048 2 0x8ff4303ff3bafe205d1fe0240330c0267fff07f87011fd71fffe0617f8b041fce00ff7f430300b827efedfdc834218e3ffc1fc40e3f821ec3fd0c931cfe2420ff07ff841c0000183fc7f9023faefccc307f86083f8083f831c610b807f6fe018218660fe0073f82161fe9ccc31d7f00387f8e6100c0c704307f87408fe71819fcbfc0107f3809fefe0c7010b823fb7f10b42190c1fdff080fe0007fa1fff8197ffd7f10271fe0c2171818e84307f87408feb8002ff0c00fe0307f063bfffff9842e84ff7f6fe90210fffffc7183fbfe701cfe0830ff43031fff3f88170ff061071818ffc10cf8ff1fdd007f5fffdcc2617f86083f800ff7f065c7ffffe10023fb7f00d08638c1fc00e7f04187f8fcc0ffc75fc40b87f8300718038200ff043ffffc8feb8ff3ffffc3397f83ffffe107f3a01fefe0ff03fff842047f3f883403fff8e3fc3fdfdff0073f8200ff4303fcfeebf880ee3fc1920fff1fff87ffffe7fff8ffc13ffffffcc1fe1d023fae3fc0c2ff16083f9c01fefe0ff1c7fff00813f7f3fbf91ff11fffd1ffefffe39ff7f83fbfe03ff0fe7fff17ff0cfff9fe8607fbffcebf9fff47fe2e7fff3fc1ffe11fffcfff1fffbffc3ff7fff8ffcfffc4307f9fffd747ff17ff9fd77efffbfc0c2ff3ffcc3ffa3fff3f87ff00fe0ff7fce3fffbffe2fffc5cfff11fdbf88ff9a3fffa3ffdfffc1ff7f83fbfe03ff0fe7fff17ff0cfff9fe9fffff981fefff7ffff75fcfffa3ff177ffffdfffcff0611fffce3fff7ff87feffff1cfffc4307f9fffdfffffee8ffe2fff3faefffffefffbfc0fff3fffff97f9ffe07ff47ffe7f39ffc07ffbf83fdff38fffefff8bfff173ffc4ffffffbfbffefefffffc8ff88fffe8fff7fff1cffbfc1fdfff01ff9cfe7fff17ff0cfff9fe9fffff9fffe07fbffdffffdd7f3ffe8ffc4fffff7fff3fdffc3fffe11fffcfffefff9fffbffc3ff7fff9ffefff9fff887fffe1ffdfe7fff7fffff7fe8ffe7ffafff3fafffdfffffbffeff1fffc7ff9fffffbfffebfcfff3ff0ffeff7ffefffdfff9fdfffbff7fffffbff8fffff7ffdffffcfff7f7ffffdffff7fff3fdff7ffffff7ff7ffffe7fff7ffdffeffff7fefffdfe7fff7feffffff7ffbfcffdffffeffffff (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b2050 : NoSquares 2050 4098 := checkEncoded_sound choose 2048 2050 0xc3843007010b8c41fc800204400c74d10bb01600d0bc0e30090008010c0d7704077f040a01818e7fffe2664074008610200503802010c28704e6704d1004c1840e020d0003084082000800382f001fdd0889feffff661841a280ef004038c50b82184080638c21f82701060bf7e63c00407203240309fc70130020a102040fb04438000a0404083281086430002e021f6e3430cce4205dc1d020e338b1cc0000290b8c0c20c0f80ff8010c0c217427e1fc880860081f07720878886431d09083fff8f9841c0b3008601740bfffe4efc030130d01c007e8c77810b8030860407660040020c0b8063ac0c4406001b803f8430020f420067f28001fffff007f004e810705c6fffca0d08647ffd86fff101c0003fffa1807741c177f00c217198b1d08603ffff9d10171802801000c00cb8c2174275bfff70242038c7e7ff801c03fffc32000c70ffffd0200664031e0704323fc7f7048fe9c0985fe7fff9b841fc021fcf80308081fdbf8834218e30bf8203f87d061fe9cc2617f11fffc03fc180ffff387fff131c10fffe0ff0408fe0c999cbfc7d820fe77e079fefe00308408fefffdfc4080638c1fdff001fc10 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b4098 : NoSquares 4098 6146 := checkEncoded_sound choose 2048 4098 0x11e04438093079c680b8211d068f06060043b9050dfc47e63d31d081010110645820800088ffffd71819c858281c00500601021844040728fc1df00042c8bf190cfe22a17711cc01c0f0382183821281ffff6430130a09c1a07c63860201f99fc0b422c2001f838087b050063804399130838d063a12601c82a2ee6063f586001d03c03479842e859fffa3a04219ddb012000801483c610b82006117718502218088808083fa830503820433f718427c2000c10058fc80002864200c8281201840312000221d090b8c26026840010c8fffe38441c89fe6641a1167f8041f0381f41820022118708301fffe71b4cfc020383f9090ba6618510201e000606108170886406c72c080770806fe13f300742b0801920e32180499c1380840465fa04203900431de60170430810bc0e00008fffe0a2c01866bf91485dc007c000600182081138c0c00080e07d20638c2888333f906143098000e07d0020431d401701023fffc0063a140c1c8103ac0087d820f9c0780640782043087ed08b3b880118100c139fff9fbc0e840b8032430 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b6146 : NoSquares 6146 8194 := checkEncoded_sound choose 2048 6146 0x1dcced0210cb9783ffc7e0380fc01432011505c04cc8430438218e1770809f9803f4404074208328c212018028500081f41c0502339847ffff38501cf10c20731e3f1c17a1f10437a1718667c89b84f070207c1f8610110b1068063a63f6401c2a81fc204324220e0002b844ce04040e8017190c28fb080740020e30a2e0bb85d0202c73601c14fd3fffe20714300705c10033f2005038098e177011c70de31f84c1007fffc0186010242e308341e3300003b80a3d827e6134eb29c2227c14000c03460fffe08b2171819c00049d07de0038c2e0ff4004014984c0807dc27d06ff843219fdd0fcbc4e04cbe883098e0bc621ffffc4087c40600040b833f8498e83d0813b6750811ffff10c90311c7fffc03200461081703800b8c78c74218070084e63c7e143008110803b1d2042e30068fd40e30a380014013fcc04e002e0718fa0e324c77f443241d180b8c3f872005200048cfcc0b802180a452661802000c180303374282efe202f81c6787f00bc1c1fffff9c128b910c204503f3f0400063d0b80e6a41a0038c9038ce020228c7a04200c38cc802331c120077415824261 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b8194 : NoSquares 8194 10242 := checkEncoded_sound choose 2048 8194 0x3f0864fc3ba8b80e18640770c3009f301c7c601c47a62830179390785f00618409272220f18e009c0b82513806136745ba17000fa001ff9980404aa04376fb098610203810131c63c8ba8fc6c20d8d0c77c00c0383e8244ccf863800b81d301068070298808143910c943420012018e0bd0b821805a28b3802089c218ec003c67f7040770e732450c0c7426600efff8108080001f3f0f763fe0cf8c2688484fcce4442bc0ac09000000bf1e069c14101c0a17186472219c45c004a098418283f703e0c990450e0868fc4c3458eccf0103bf020c073030840420c01c6fc41c0f04021945cb219df81b8a01e010107ca0021841a1e0430e0093e1f400a041dd081f9fd00488332639e27cc90217a2b81e3087d82f9874000d06e028087742d09e02c000fc0306e2a3098ea5217038085c11b04011fffe3b8710ba661841b85f0dc03fc3863a221704308808a383a0507010b23399f2220614226007078c00300741687181942f829800791f1a74085c81610810c262020e0a8582fc019dd011280c20e3419cbffff100810bd0862028b0e000201b4fe03ffffc5c1 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b10242 : NoSquares 10242 12290 := checkEncoded_sound choose 2048 10242 0xfd9f9840e21a190863d87f90b00873100f3374405df845b10b429c380d1fd01f81060810dd81027138cbe80018e621901c142b8c263f400a03c30035719ca1c8333f83ca2860081f60e61f0001818420386861f83800117a00721295dd66a6103fc7e80e80005c63d45c1008004c3c090139041b1573f9fbc05f3401004877185fb1c120c0e83c10219fc8a8225ffb8003106807040502178e3a640be0ee8105140335cc205efe860201988730f19c004a10c8600c17c00048638390889599130605c0fc0fb070f10c62190c74258b844085c7f181c10c3c3f74250ee6000f1c402f003fd180143a003a190261f30608b00c1a2bf7e401d0345c82041c2530e10181d041000949800fc44f1434a610b82e314182f0773b27f87f00002c2c00cee85c16e80009983610bc6039d18fc218028012f0e0c206402040f9afe03420062801c1fa5e1901811c386201f31f41c141dd08673d29090bbf020462100040f82ecc7a0e443143f210c461006721f61113984c2110e071904e357a63820581c0474320728b7080500067fd184202020a211b9d8010708a (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b12290 : NoSquares 12290 14338 := checkEncoded_sound choose 2048 12290 0x216fe1100001a82810061d06806060042e1106e221931d088815c141c7f22c723e003c7e220e327f3390010380840718a170063a3004c20fca3e1773043cfe8864325c484fe3281001e002000a05c700304df6140e300f9f4c700121fb73390b4418e84626177e05c20bf04038143980c20e3608e80601fc128aee66182001e670491f09d09002e34f088408b0080e003c8d3303085c1fee03fe65f43fb8c10049844e880b9601df800010540330c50bbf08600d09074c7eff00060a0701219fc4a03bfc1010b8dba8010c88023e40130a4dc207017c6be07010f8e2717f3007a181920000ea00863c05021c0003f1c6331c00382e810bbf9993063e0547ffffe2011197781002880cd0c59c5840005e4085fb3090850400241c64338126149c1908f841fd41b080ef45f043034057c041090a4388001dc06c7b421862e47483a20142e2830801c43a050181881a100fc1f0434bfcc288838dc04201d307c1fe0e07d003c32a6100204e603f3bf00c117a620fe4081588084e17d070110003a1021843e04598b02489c960017efc3ef18e8b02e0000fee (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b14338 : NoSquares 14338 16386 := checkEncoded_sound choose 2048 14338 0x2e9975004f76dc404e03900814300723fd041e0c021a1b1d1000dfd443e53980ca16081dc122c9a9300ba10c3f0da100c3d23f01dc150907eb3ffffffd186ce817f0064a418f03912671803235c0b33831717c2028881cb240d20c01a10ce3db1fe041c0f800a3407f23447ddc0363f138450e09f8350e020e325b0b16080de022003e21705dd1c4340f58eac01201c63cd087808a2e1d0406422c9980a4015c082efc5de31f81040880586f2300b98868c085e32e0f48e05c0fa8b04a09b3b14c2e01c281f800200f8c3a042e25e33f8008e27051418e7059a6c06106650cff268c00705f43da3a190cee1013f81f188ae01677050ce83a120380c23e20010f2c431c0f42e84e9b909079674600fb4a0e3f00203cb4408eb9e030845866885001ca104e27808781f102503fc254d10944344182f06e310d004885a19f87c379c11102ae103a600ed88b3f8043e0fa187cce4186bef070002cf861bfffe4e086384d4d0dc01fe4e87862420e0c33cfeebfe302e8c6600e0de864281c0e84623b201111e823d8008431e0b82eacfe42d0631c05f008800c140a042407e033e42187e6382a640c128aefc09c (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b16386 : NoSquares 16386 18434 := checkEncoded_sound choose 2048 16386 0x3708d807f30a45dc03258719907427f08380235c0a63f41a941390168023c620c7e1da1685e31d10062a02f8f050749a745210012c1c0c601f0c5d174081f99ff2b01f0101c87de80030a2e43e34500cf4ceecc0046028cd039fcc31d7fe01441c010d81809e0fb03a2005a0cfe42c111c03e300e3ff105d84188480881024739900c11178ceefc0a2ee036284ff9990742180f1022b8cbd02040b27230803bd69e89d09ccec0d62803404101216ee2181e840180bfcd3e8231e337224d4f0ee80177309850dc1f0c222032014285cc0223f43f8ef9083e40051e01f80d8420ae11003b9b08cee1400392e223943241b14411017c4718f43022d81f900606188138085828107f21741dfe8e7595077309801ac07883c1728001e04b003e0168fe258ce09f92a051057185e80711207e9a1848420381010b8d46ce301ae0742945df981b1a00be07600b2643008118236dfc7a0207e420f9808b2243790e84e0e11f84a40236704080ea32e7e7190cfe09bb3da03fffc403e31d090820df88aa100ac044101001f871ccee839c4fe8c30c1c370084fac10e85e80b23b0a0001c0bc05a779bc424 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b18434 : NoSquares 18434 20482 := checkEncoded_sound choose 2048 18434 0x4187f086102050e3123f940024f512c0619b8857c2182089481807f1800a404311aee4114c1c62893670c2cc07000020c4087fd0506018e4657808c09d6b9888a1831010004087a590085058438fffff807e7f000283e38fe04a2759f86004447c7f0a9001da70a00600518b03450460320057e0e21081890290044cfc09362006d60030a87c088023206040304430100c69800c405038a02f4721229c1c0451195b0ff800019010d518400a00404254c21027e6bf9120867ff18435070087962e324c0521052b081c29000d82240a0e4c00506900004b03b11800843f2889dcfffffffcc08a023c840ac09a21f8e04e3308068339fc20c03a1d4686035fa80003c084f3626109a2e43a042194f091f909040c20c164a1427f000b10c298789f301c5ca0a0238a1f294102c0849e679448e999c06008021b80c020641b000a0409cc300c64011c5c8fe4242702b088e101c0f83fdf21c61c1c88f614642a69c6123e072146024c043e3181018083749862bc0e0683d08105ca3e8207e4011ccf7184231fd010b406cee45f9005df88 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b20482 : NoSquares 20482 22530 := checkEncoded_sound choose 2048 20482 0xa144403e20d51b846041287c84303303f0200047a758408a0381cc482993781019fee006201819c8e215c4004803423400c22114611302c07c484443266bf90909d31c7100142056688107a910903e3c0a0005841fffc021483f59fc0f9002a6203403c40820282813a307c080c8344204088509c600a20df06053c0372983c405e69fffe82843318068200038a4cc300b0408f8219f98907f0884223010c81fd44709e02206367e1846985cb3f80587860c4421c7128f10181382c02833080620fc85fbcd710e8a04309a38a4078010280040ff44eec903f8405fe616003f1e50a0811648440019ffa4d0d1cd108170b94414c3261462201e302e1805e082b81d040360c0302708817c4e6bc0217040a848066c620cac071f0020246900406fff7fffe0f08b003002c31411547700c807f1c09df021862e52c84e002801ffffc301830428a42184d01411e39e0f87ca6498511c7e7e191fa0d0c2647061ca102088861050b809893800c0283a17f90223f581840a01ff00bf9002e2a1220c21f908c41004570801071ca0588101c68c3 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b22530 : NoSquares 22530 24578 := checkEncoded_sound choose 2048 22530 0x57eb3b0165022d01f8103c7e01802421410016043e0ecfc00d738b91e807e620ea3f011004f42321842a11d8088008c48100160e8380b01cb8a0062871b2847081f1228fc844a7f0e4521800962479e8c783e221be2080300318001d02f8864324041fc3dcb208ff8898008407c06219805f1f0240860083cc2280dcaff00b2168ac3fc860274a3384e6510850007f87e460cf867fe424d03b70109c14d2801601e00d40300908d90620f18be810427414542b814c47570804151fc0040060828061b03f38038800904309be8e2241802147d87f3017fe03810010d4f3388027173984586b000d21010281646c41e04138080b501e840999fca2426ae86043109c87fa042230a2000408f400c7534003a8642d3343104091f9fbfe20e2079a21218c1021780f59e58e07fe702081580d363e985c0e31501fc28112647040fc7c01f99203142021219f9a52e0c50c05068f8042281e0200068350204fe20d8c00000d010e05ea22c8d8a06280a06981431e82789332c481e670c50e240288e146300806180cfc01b26614d260120a13c48 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b24578 : NoSquares 24578 26626 := checkEncoded_sound choose 2048 24578 0x18145182391214e04c9016632213e0270c1141204004013607e1971a0204cd48aa14b002320803c40861f378bf3ad082947ea07e01800d9f67c4c7f284981880e123ffe0100b401484060026868fcc4421c4750f0270c9381f984077cc220084e8a36703a006385f352fc03a000781e041faf11116342404518208a7e3fffc057148259fc8fa048005886624a101c05c11404784511f1c09da0087f35e0488e120d0a0f803e6a07010020df0dc0a00fc502c0300114c70390413f332ec200503a106e36430a04401311a4466227510914e8073002c620ff18e60018a7e02a8016865c45931aa1eb880e78023c0315e261072800184cf3441f10208752104c203bfa0322218a6015f31c3e2158ac01845f288c86024342febc082a85a102c6090141f73040883789882047870885c11608d4c3f87f0445202000290a031c300284146148093211a0900f2c778ca7e67c02c4fd902262809ea8094004439704d8ccc12141640191881420033a1210c264023f400045310dfbf902877425840fc64610867e3f04142190c1fffe0c0884122115b034 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b26626 : NoSquares 26626 28674 := checkEncoded_sound choose 2048 26626 0x19c098684b3fd01188432b0c8103408821d99e688a6109c816286e004e047fe520000735023fc4838c400064621af83cd041f008c40e1700040990d3d41467ecfffff770f11a1880610c40824060e24008263047c310885001ca25c8fd6610a529a3e0d203090cbc1057000a3c8002222720a00ae6ed01100221920184c704fd6007e2fffffa1af00b3f909844382025a0dc6100072404cd831108bf8e08bcfc50c30eea280fe3f38140338d859199c1e42908ffec26ca0810bf018698063c1024ce47800c2156101c08551110c21216e25028832600a300f21348e01c1cc2543184223062420c3d84323f4326cc048201802bf89e98008880d1107fe881861840834204ffffac88010380f42359e05f160b815281267160f1c6005ff148a8fe43328a14e07820b9216028609c45022d01fd05001c8743e028d10f909f8b9f810882160020140c77cd84df8fc52170858409bf2cfe0019c7c6425048414442461089fa1176118b10d8808c00d881003d4003988c21371f8008183521c7806740814433fa0e5101f01e05886198f4105dfa08101632c301032 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b28674 : NoSquares 28674 30722 := checkEncoded_sound choose 2048 28674 0x621f211980a051c080023e107e40588c28027e04145398504008260280d45b1a03001c84ffe863c79d446e2801408561921068b08a820602f19076041cbc435467212122f3f09883e3d30bc45902605c062bb0118f5038004b0020013318909e91427e9cf0104701442052d3119f8e610063608a1823ee8943ed41fe228400403e3ff8889a020518a0407662cf11407001452d84df3fe8561610052d192b00900444b1a181f9547c7142021035f18813f4d0df3048bc004fc1ff90702b020350cfe0a067f81cdc600300f10250048132aec231c403834c210614241fccfe30427303080c0851791060614fa270f8263e1c368d60290707204626b0c295001cfe00831184242a2204120d8e0507c1141c2bb00f8bc5039e07d903385661fc14c0402c21119d0034f10824c02b014443084451fc04800e0a58810c32b8297ffc4e00ea80019f8008a7c40a21801e00a000bdc0600d61383b67503f8a1953082481f2c0143230401d0098470b286028c7f07f1100dda00880807a63f00881e87c0a111bea179667cc1222820014fc101030888d84 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b30722 : NoSquares 30722 32770 := checkEncoded_sound choose 2048 30722 0x4d77177054207fc7086e05c3018fcd0780742ea20402100d6011c7c148809010a071a038200c4987a2420392025280880c20a7091f984c1f2a03f80601fc0a0050ca45d1723ec0337705f50818f851cb000018d1840850064ff4103828208c064a070a87191286c4c2140e0229143210a3c711e4780486459811e4bf0ee801fe3614c018387f10201b402148801ad41c1000930f1fffee0109f874b3a84088722a8fc3031e0403c24017a604039a5fc029d113309a1f29884204034461c44c1007c849b1fff99fc468206210e01660e230e3621ff0418423107f00fae08462193f002d028914ff3118057cc70118c059862802979c7e04b230428884e648a5c447060398c0ef00080880507c00f4a10c09c82347148103becf5030006045318618942a119dc0217056a01fa60030c713f0c5a020a03a654079e0d8440e0171c4436999f9401d01100134617e3fcff0a18128a18180c823e1a80580bc3c84848de2011f9a203e298f8042528ef201023ca078605f2098a2804cfe47080616120288903f82f311e845581ffe033020199fb42443e3ba0a13be0 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b32770 : NoSquares 32770 34818 := checkEncoded_sound choose 2048 32770 0x888fd20fe185d4504c1c1fe05c6be00f94fc187380be2050950a1027608fa78000013f09022bc0425ffc1c39c0a28230a268e28b81c0a9e0201ff8003190ae29f807e01f88a18045b41f194a2240117e0d807e90003020c0ae2ff0004100e348800c3f850550064040c7f23f18443817d1001f20b80e38b1217aff10804b2047e2021e2c3ffffe5941d3889ff08465c0234f80040be0128750b00c728cc604bcdc4240e290208f9c0a0e0fe8f0fa0708858c7ffc2030fc90a3c40c0a207c0fe40fc53af1414302a3001008c0901080bffcb3401901400790f0170f860f9a0410200088fc0a1c5c10ca238fe0730227c3c61f8c001a7a141100110b3a50c1277c02102b8525c8411d2308020880398017080100a1031ffe0160059c211283a5fdd07a00104340e03e879fc500810210290a139b4d020b8039fc7013f23d0200f94081ff87e30014c042110c02013ffe880464274eae185dfc8a6107f1c24004fc7008c90a051800a6238a00c419ef0008018821217835034281c0820413ffd290113fa08144161a6857fff80031aa540a61408f807e23c028f0f7a1 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b34818 : NoSquares 34818 36866 := checkEncoded_sound choose 2048 34818 0xc7fd8201a243e3f043a8d011e480e4247b109405ca5e262800485e004040dc00028341712909fc1be39400c40c703a810027e0ae08f18509c05803e781708243fc6446b67c86104800c4380c511601a39000089c012003f90ab83a59020bc502781f10153e284625910f203803ac01811002ac7d01048490d900e42061278003f942340381f223d200202c4c3cd3084b40b10c04201409038fc04c921027f821d2281a638c1f89401c40000a7c03e028fc67a00042be0edf8fe853e2be07fc441ad0010f11023e390918791000628d9c0a00448a0e22008162012f06297810800c435000c011007881c2b800008888c5432201dc2230788208403f8f800e0010131317140bc4740b106941c904311039a80240a84fe0b0210134fc0040e70a0a0412e8050063804201021751c023d03a8260020514800604e9090381400bffc6020465fca5129c324223a31e7c789f41120540a5008c82199f0227c17094084e20085da0080bf17f0d100222844085c888ff2c7c080e820883c1e800e41480298b80c006 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b36866 : NoSquares 36866 38914 := checkEncoded_sound choose 2048 36866 0x244a20443f9c465fe08c73c14081d460f49fcc2006c70453148987c0b10403be000f88bf8260000442080904091f800d408086003e2202200aff0500087c631103982854450a070ffa0213c3ee1f88c50e50005e0a460344412be28d00e4908c402301301100457008406230be2c1f41607210a98702f529c00282000058074c00a4263a87e47a057a807f28807e822982a13142800417f881c808107166001185400a488ab0473f50219841e04a0f1fc1fc2c6900060b1a038706b80a3882070500223fffff10424058408a7f8480081f20118844ea402813d204907862a802042012e01e001c14b0ec13f1383b4062ee1c1968834021008fd302102e60020212040131285bf03f0fffffaa1d0a00087cb202161e2a1043047d011f9d4071a013028601027e34020a0f0140320b0147c0a11f1b229090c050b80ac30f8811200401800e101de082201f16043bf17f28053a44023e0e21447fc7f439045c60038811c1a00be481c168506500cfc0a102048e220fe280c4021f8111c0efd411c7e920a094211088b8009 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b38914 : NoSquares 38914 40962 := checkEncoded_sound choose 2048 38914 0x190ba2ee8808647ffe24200004153001f8a82e03d8213844144827f2e0e9f84900503f848c421008e40d3f01e8072c440241410318183e015d0a6c7c12c690c3882048d28036840987ee8c420105f43e18c4416c441021011fff1681002800703460448e000212224f10180b8200aa052828f8231f8fa19405102b1720d0481c02001c408a074044c0044601c23610971a14fc084e47a087601010071100f14085802c5e1c02221447978cf84e1f2511d309d3f0150000e021c228350c7e01dd600400282780617ffffc4d18800ff8c02824102c9414204639028381f80c91989882fc1c05c11244ff30809d400c40201aa014e1dd0a10c7e500c6243803c506606a008103fe4281e0218e1c1f9002707900a7ffe02672200911c74485f01410b4fa3024802146024cc1862611e10540100e490404202709fc501053c7fe0031c3f00b83c220c788a040885038f10a048052022d8883e4061002807e7884a6110840a408fd01280f71e8245385c043fc0822c02a000450e404087c61c6bc8017b00240f0e41a890 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b40962 : NoSquares 40962 43010 := checkEncoded_sound choose 2048 40962 0x1481080654855fe33a01d200721c0bd8e3d3813400ffff6050023c0828a09e50178258c8185e044004479f8a2780052fe452cc00080418c000259411a63200503001200881eb8f8c0240874030220403a03c670d40bc0102ae088c281d82fb08081073a01f97042621120230146985c61094fff45ba02272219441c20225d0a84e3f01f81003fe480280e18847e10c40c07e06390bbc088848677e391fa41e04031f98100104029014120f4354f83e090881c1ee5008d04fc10228012804815700a02128fff80004cf81c007cbe08bf0084082f6e07e01a018290018658889fffd1ca26340741084d80f60000582223881ff320b8c14a051941c6201dc01512033f8469800fd041020bfe05c14c40c19440808122eb1fa4204447c409028fa8d7982042818140a205204108e382914f6030878921f8422607ff1b690910047808f89890282401889f8ec0213083e2230c13d002011101301fff88e863140700c5083f8a140702c40204805500f9440511072812360308f09102f20c008505c250116042e01fc7f813a04 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b43010 : NoSquares 43010 45058 := checkEncoded_sound choose 2048 43010 0x21c6c0de3810105c7ff96224c10207c7fff0257c0116250ff3f083e2082918077e68104407e20034080717a43018d80588c7c0e4222187e08005021c184a40dcc04938294a3f30011f044504001100a841e03e0f0607ffe7e6842a0a8a5176fe3431022be02001020a10232204007e417008c0040b86a851f4010d0fc49e0979012020a10c04cce51c62201880505401280a0a11e080320b9821ffc8a0a7c5d40848ef4043c0c41b1c6003f890a425850814f86041197c81844487290158e2088c1f10a28884ffc0294847cc70c840403ca040b80b8ce1a1b8251d07b810728005121c8187f20187878fc11fc702842ab0408f8d873010b183920c241c04146384ccff5646c81181e40451200a9ff87010ef1f27f480a0b80022820772082500f484304014123f115e08038503080e0c4010085744e18802602c563f48078d3a203200ca26800106610110111c84848d90065101c042fa071e08c71709604206066107e80fa1052c00422101601c47fda98224fc7010c84240965e40c47ffdc420050453e174b48147a4448c00c (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b45058 : NoSquares 45058 47106 := checkEncoded_sound choose 2048 45058 0x102100b0408633811fe34a2e23a22c0380521089ef2071e9c09c2c4fec483808012e2208c83b844300fe2f21057c20009c3f205e008870c7c21ca048611801490111dc1289c4d0101f10c04070161520030109600900892364049dfde390a85e02044617010f81438810111ffff88041c7f50085e70073f1e404063f94fc00850203ca604241e056320a28e0a90389030293100fcd5a200150ff0070620383ff90809006ea0a1039c24470f80fa06180bf0e420014823fffe3028aa060f0e7c780a89c12c008fc213c2304247841312458831ffffd1a910459e404ab8bf900581063f800815fe0f006008463fc00a31cfc31a00a3caf0ff044270ff10220521d011fb803f802820ff1223e2df0500881ffe44621267980fff1428007fa011200a7e008023a32bc1d41040ca342825079f10247f8c085e08100080fc8888831b94a41dfc150a138ffff6410180c1034420038008c0220020b9a5064e4232c3e110000157ff8017c2a51021807103f4038770509de8e0005c006005e01c1634003d0a08c1167c2229400a60470014123e4285000 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b47106 : NoSquares 47106 49154 := checkEncoded_sound choose 2048 47106 0x40bba3609840f482f8e0100139012910a6203a0220d15802025f8924c700f120440050113f82902341ffc028e81f01450101416089e0046103c031017d030c44410c840afffd1c88c103a0a090184044e059a40c61064031f084228c411c6a838064102300530b90e02344414477a1039043881110817b872000bc18a6003fe380501898178a0a101fe3107e8004870582291d0a62808063ff7824c10c408340e4085c6188003fb8158c84e328888c20025100507d1f00a081081ff671c7e205030698030c1c57d021d601484a80080162014f20729031fc0848ff85fe08515196400404a001410381af181309e08071730908e24230b8c0e0204610f884067c84682700084801c8542647a0a040a7c2215822cc45280840a3407f8907e400eac10580570008087543028fe4441a400020561218270082c01805841138118a02201f480087fe0e380c7f0682910000c7133410387c38ff94592800a4500e3001148f0409c520a0f07f9f023c8613e2102810f38001c4fa3e408198055c0121515dcf (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b49154 : NoSquares 49154 51202 := checkEncoded_sound choose 2048 49154 0x1c250fe70bf0c040b8243c84801803c4dc41c7f09448270af00fc03a83e11003da242512c10ae2804807e39f0944a126314a420107fff403e1b0088522a1213f60f8812088c0b0b206614463204606be41862140fc142e034608820b3c1304e01001463808cb192219282e20809280f18a0128102078dfcc12e04570802104824044821c45030c210390200404c14410ffc331880278e2f0bfa245ba8907703ffe4026e600c40f43f845dc891d01e0f50c6100940b0400246c8115a14f8884301fa30a3e0211f888cf018701a03040c3282044614987001001e0a0008df9a617261c8114f4884ff9f20085118421028f0018c01028c48570479888f8f941c6a801a9f9207e231e01a07001420a3200403039828251d010862210fc6500814a04a00074fe0e864045321c280289c4262c02e00a0134ffe1f84502101f3e4090f4018426080588c4879002600a5c10773f950303fee3e048c508807040c74000246017ca7f831845ffcbc41c40db87e038a083fa802543f4e0a00ea14221cbe20c0fce8208f806280000147d9e3483d (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b51202 : NoSquares 51202 53250 := checkEncoded_sound choose 2048 51202 0x430140c69001d0c0ec085942018e31055e04fa213e1404604e01118812f05084300dcf8185d0504940007e00b8011f8802600229f9f8008822fe754114841c4581063fc103808007fc700ea2a882425f80180068fc31e91ff5a89471043cff141e682b1ffff400fcf4122e0f2c64098642032e01d98a14f101713108704019103fc690c021f57c41808e55844604102513c1006674015e0033003f805122c42c26202ea1c882ce4c40c0000310260044054406497c0201d02a4c10c402927c50a0484628210828411f18801587684e23a320215e0058d050082f4904f101403e0864071afe401580080150fc43ffa0242407e41cca568fe08008e151046154887d0034f8052801010d7028fa07c7c02fcfe003003406090b80e1c7045380e0789f403f4c60211e82021500302328517ca4272402c02961f897ec0455e0e841080d0240e0a10d263a022fe22e8417c81fc4452100f0a8280200a23e0030884051f407fc14142a0243c4402004e423f180029f828d0fa226652231823f4f40458178112b808aa036621c230 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b53250 : NoSquares 53250 55298 := checkEncoded_sound choose 2048 53250 0x74601fc45263c0f9010e5020a41a1f030224200b8087fc8ab188eff824880e8d2181103180500b7a100d1027ffe081d019afe031ffff885bf0805302941220f546018e889cca17e51229c4e81010a7e30a040015e01204390a04007ea1281097c18a6102010a03e003d011e984041229f810018e3214000405024de02c0223fe1c1260a5d85202e23014fe88892841847008f4c02024123f3088604a33841ae8a440e8fc015c7c040023803f00857f01c7f02428148819001a060012c65069401051624c4282cc0c542847e0244342124144a028fc783f8ae828fa1f00518f881e7010f008300821100e514fc1c03082410193205883e9810a80fc8029a42f3e8a1f18121010109d9098e9fc03f84540200a00cd04c247384e0c848215477c0007e009e1ffe603f130b904085828047fe427e03ff150a09be507ffe9094883200420107882c9468109004a3c1ffee5d0c1807281238404280504680e1e50c091a4088a009f33a8fff803300ab0852058285f47f9000060203101e81082751fc84afa9fe011621903b1f127f3a02ff89841ff38 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b55298 : NoSquares 55298 57346 := checkEncoded_sound choose 2048 55298 0x541d0eeb890bde13ea0111c03f1028481fffff8ffff14347800862534115002910fc4c5a040823cfdf8142c0a0419083c7e1e04500f50020844466800c511601de3408207b003e33c4321443f0836615c403a7fc4021e8c223d8e8a58e220c60440540440e12a1571f9043be0a1d6a6408268fc45028201448403b86600008207518131e10cb07c711f071a080030417f1d20e0c8f87e26301210512027c65054108f02506d18a004441344a14001180805137fc7204674576c40c71404f90c302c09ff1f02028060109e8017fc04105734fdc05f0119218807c007c540401fe64c8b025f0b848ea10121453810147c7ffe01a5122804081093e3c10251509144503f5c18a5384504fc2a82111000f2cf40af11080062088fc11f8a05cbe90268089ff22902200128500c0348301002a2043f16e005034000045518e44001068e003219814065f86f8ee009012222ae2844a0e30447c02184a2018fe0ff902e110055e4117423ffff1ff1106506fe3d02401b2300a890aa3e40807804bfc41f1050a1530c070809803f13c1bfa7028200641531 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b57346 : NoSquares 57346 59394 := checkEncoded_sound choose 2048 57346 0x11090a60f0e6150ba022433862801f01ce80419f72a08009115c5240198100e9507f162e448803081eaf191fd00944ea6104717ea01ffa0310713b44865175fe380b020010a601f83451540f8223e3405f2101110a102a1fe98407f4a03f4089cc11842876010a7b09904a00d1c31e9e184513c1344180a088e3f06348e0700434082594090e31449f8141fc0dd83821212a202200bf211901044444849822c5954024a011200407a502c007381f420507e589140ed394190c895e21f2f800008fd00b818cb00d98d01812108fc7f90281018020020ca6384061e282008ca68c519509728ff07f10184fc0bd7804000c01840e91ff1380802612ff848a01a3c0907035e00ad082414002e08ee0530e0e478481c6111385d4027dc43012b0fffffe27e223e2861114480f0e801023bf0a4800b8550900710a0410016441e0f818911fe36000077e45018906c9f4a300c0d174460ac03f903be10f2010373f010e508b3418f84220149781203fd82423c1180224c01f054282901c7cb046200cf4084f0ad041f4500b813e0103907f4211ff0 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b59394 : NoSquares 59394 61442 := checkEncoded_sound choose 2048 59394 0x101820268a8e3080e84041300040b918c218e20b5c94102140aa3f07180440000d2c109d307028fe8d844389e1105b8820dff5fcc200b40080a2508a3f207ffff1509080fc80c9080200b8001098028801a0b0015c7fec1212895350e088d270dc0248014f4038840a1e1620901b11ca043f4110860083849ac093f205470470b509005309088204263889fc10313f383fcf8442824109101ebf36861a2415e244c0d401c4860083c3903d101f842572801605f1099de848abfc2e89040088642b90519780748109006f53331f00c8211a0121291c040903c8150489101ee101c15632389460484060aba05679805ffe3113ffa08480280ec68003d1e50840695774026e4144b8be4008160518843238888040051444c270a0bafb0855881880f2003023f8a224f1f8044101a900fc71fed0918a201240048160ff1f07f8c42fc68104063f0e11807d6c870642744863e240a253d3fc601909080c00488050478ff81985e04602a63849100ffc46a003e02c4e240680e1101f80503f94542839004810943fffcc2e189d10181f102a7 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b61442 : NoSquares 61442 63490 := checkEncoded_sound choose 2048 61442 0xfd96001051025408a47f7208483ca1a8000217022002f29c08409840d310331470681020fe77713a1941c704e2fe00048c6414404fc84427a0e8088807cbcb13fe8028c97e32123198440682380403a111fc241a7c409f08fc39051f004843f2e247d3017ff1506e0c3ff204282fc03041511c00500a71e3c004a624855a326169118009430b88a420ae61c08747c67d00a030001a2390017042aa062c3bc200c40222110046f5004070600cb33081b10120392300b5080e1538413161ee4b413f0204780fd017943221424380a2227429f11fe10faa1f8040b8924c24578044b00c411ca8523e011e95e33e1c189c0c76c00929c7e018a430928fe500c7f00800ca4244ff844e10c788cc4145422c103fc4452141040e90ff8178024834403d020bd8a80201e60b882083f85e800a2414022c253dc7de2d3a421262c5d48a7f00100c00cf24027c02121a800a1f4090d78ff0080447047ffffd9082805fe2050407d00518e18ee90170147fff239a028050383f90921534008023e027f201187a9a05100f88a6c82095940fef4123d3f0637c04c32f23 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b63490 : NoSquares 63490 65538 := checkEncoded_sound choose 2048 63490 0x7fb1a22e92e028053fa15f4e804fa8217e00210a8007fffff8010231889102b0e037410ca01400104424f0a25177efc03108bf1d82400702e1c9101903ffff80804c947f0caab0f8879dc82c60d00cc91171400ca1a2132009034820bc6601c641b814804102a01051df80fc40bc810dee870182801187ca4080a080603efc4043a1f944034a214c004c453f08604946ac07806400801692416e09148213f44a2a44bc60b210044080a1e4f282063a11fa7e7822922c7ea317cf4f0b800a403e408085ccc40c7a7f80720b2e208451ff00289711240420af1244bc3c15c0a0002f98480727488c6200ffcc2140bc08f48082c287c08f0a0580803c141346ea9213a21003540fc7e2110e2010538f00143fdcd0411aa18290909191e10a82639ef720c057fc48321057401f5e018f289fff18000472c60f19c81703bd8fa8666201103f0003f0710f84b8c1ab1147e1507bf882fcc029c708b28044fc0a005580032725d08ff1f220640f0c12e0ac520452b91c4810228f78404501c142e0972c88820a9081a500c08502a710a1c3007fa923062112113d2841 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b65538 : NoSquares 65538 67586 := checkEncoded_sound choose 2048 65538 0x444a0ab50044a140d78e0fcb105a7917c1841c3e0100a63f53ff08830901ff0926781066fc2414e91800281702b8c091c440e944080a1000031bc1122a848637c00ffff08f0f020fd220f144a062240d234c02280852e8152640b8e8e403828b083e01581c270607c430d22a00390a88e180a13080672044408fc48fa4720af7118412121507016307e204c00021294422140e06423996812970246909102d3f0090404785f8011b2183c41fff82513ec60031c8813091605b60b0507040e80c3827fffc0428417f1311fa6114304800c7b01dcf3ffe41d610a08042c447f7871504410e5de44a612851523f21b6501d1a41020f28a47c2242610ee8c000531412101a9c312063298e0987f81015343c9057fc7f206cc738880a520527092e808800c018706a023407d30a00c7c3094783e623f108470851020bfc0840b2600b1800107423fc02cc0256a205440289d954328e453fc5044006424c00020a0a011fff0fe0a0a1e098c1110839f181310a847c10055ff0044086d083fec0289658ec9219a00853c05f10544ff9202600200642323c (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b67586 : NoSquares 67586 69634 := checkEncoded_sound choose 2048 67586 0x9160070d4ffe20410d040a719001212302fe608e21385c30c49cba38bc192807dc22fcc2a6028fcd00c1d05003fffcb0eb3187643a03f1014620810400fb1e10d3d4109098f1108908c20f9fa7c41503c188843943e399f88807f3f00a003215b9fa5799c8a05303e300ff983c5c55025003a031f8125ff0874e05002df8b502cabe19608a4405e808c8543913d0b8168e041472620805838784002b0424ff9086031804748a186196a98c62404434f2b0647e0c00bfc0b86805f92c106401a811f8047f129eba3d0100f8a0410044471107cbf0985cf22823fb53e2c00a870202ae12000d914aef804441f370f46940421e58d01e33f22401b9020b026118d88807040442601fb88113d02102500803029e43bf302f14448509081ff55807f13fec034114808e021100242212b1080e1c5a803f1804287dd004b002503c1215e2e028580042000119d8e0400502388b300820029c625fcfc7fd212421fc8884b80281301f09d861c400b10fe8fa092b01f96a0048610846000284e352181239c55e803ffffa04f1a6a40804240e003d7c40a43a04045506a2 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b69634 : NoSquares 69634 71682 := checkEncoded_sound choose 2048 69634 0x1207f8c477a14625f0088889040b3f458107827f86a84139d0e1a2963204911670e81470c88484000231f5004902e29e4007c80220027011017880c98a1e70887c4a0bf30b8268f97fc8e39403f9be20fff8cc2a3c407402380607503804f50c1f105010df58f909e1fe48a135d7ffc023a3847802a43cd3fb0a1f21899187f8a4223fc85424600a280095c3fc702511096970ca00f408c74102008069434862ac18070064928110c044becd1098157fe401eff9f884928595c06984203a31404647f001f12c4400890541300720b8106401d29e21234be0848ff7c843c21d2101c1112268fc818a2148fd01900bff0110120409c09c017465318840624a0a27d364151020f1c60309fe8087c850f10fb478587d806900420bd243fe8085820462479b8441c2a8e0a7c140268cea0672b80802f901863a0153822caf0e8808628e3c4471406548aa041c4500fe1080168874143e3e2447801000581181140f19448f8f8876280c0047fca45086460810911054e820650bc0e47f94148fdc06224a3004c441a02f201f9001fa08c73f908b22709010ac6d0a00109 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b71682 : NoSquares 71682 73730 := checkEncoded_sound choose 2048 71682 0x59c7c02bfff7e17a221412c824c29e106090d20110400447e87d3c81100d29102aa3ff10d08101c1547e120f88551203004a0fe47e02c0229a20930d3994fa409bfe041992038ad08f045ffeafbfc823f9e544a01eb904550c84067b107c4000c21380003002c610480e141580a9c6c80f13070109849281597cc2a220792008221ee5d5240631c0900003f4814503d2e22a62002f201c88c022ae943c0260a0b084b00888c08300c05f0408522f1e2a122014409fcfcf9a40aba5041ff1f404a623ffffb800414dd42260283030089083a40aef2201a428516648870101f0408107a408487970447e19583fe291fef10810163c03f491f5400241120d4a7fc24b543ff29094008630ce802b80a940a4248001043f67ed02242ba007244231002078ffa811fc4a20423e0813ca05e023407410bfb8280c80022182a807b231b08fc805087c019e604b8a03c50027e04706c80b84f44000bff1903c22b83c214e1e588a11702b0036002ed00fc61288e238ff2063f02751802082a2010b9b8417370048621052825cfe209440180cd4301700b4850fae057e (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b73730 : NoSquares 73730 75778 := checkEncoded_sound choose 2048 73730 0x350088d214602fca10e3f41090167c006ae027e0a410a5fe0a250811806a050023e2e8a4083c042a103e0f1448a312348a68a01850b7e108001f189037ffc4914200349dc02910470d5da5014e80cd00ca214205d4073c6184000c41f9ff44dc02440433a610282e93e198ffff800041a003f23c1414d017f209c51801487e4b086014c7f21422f040846018fe0b070c5ca473094084931fff052c008a7b109c27148542f100317ebff8419800f400c227f440b9621f481b60c0de60a40024205f807fabc62043c4498d4c2025c2c6687d04088431a9f0410cc8c1020c8207fffe020c0b0e0183288f1069ba18a20d8407004a0053423e2260406823b980841409891f802ef0094066444caf3200c9450212fd44471c1f8807c5a78b020d30ee8aa720102ffffe60571e0838a462042d08141a801bda158c7107b316425188503fe3521c15ffc5c6007a100029013c6c052280823a6893cf921626720ca040127ff602a082740bc63131a248407f008cb0c020060c49079e0288e1484450a148449028bbfd0024b4580214007f21514406147942720849429 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b75778 : NoSquares 75778 77826 := checkEncoded_sound choose 2048 75778 0x737fc6879000e100189c3a228bfffffc321f0874862f120149e7f9e98121028a39130150059010042a00120c7b28412f846263ae81018a0909ee203e011e300d005102a3047c7fffa194a10d694034410098020f81100785f10c22a0e272c7fea89d2f861308b40450114f18e0ffff9fe00c45fa8e03360a4080210ca82070ac81a5d624338480128482082344190813a0821625f86c6cd1108e80ba89d8067f008f880634fc0e4810263c82002c7fffdfc8c06a03865440c8cb8e02e7c01d048c010027f4aa3d30a0abc2be9f5810539a440aa01ffffe924110ffff29f80af10f1200651298ff0df8c04254831104703e484100a734100fd08446dc80082880911a04fa0100420f925c441051c2223f541fc070e020f2b88f884d16075040a74404a80dc131c4186295e542638802a01842a007efee120e881e94550a14866311407a05ff890981107f0453fff0010542a04106e3905c0016005c8510231c8a675307f4fc22cfee507e0362214b3ff4604aaf82004006204e5e0563e45335f804511f3e00eac707f45e1d840508042056889f7f02029230018f285c7180410540ec18 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b77826 : NoSquares 77826 79874 := checkEncoded_sound choose 2048 77826 0x243fff20b0872f907e11a03e8684521d66404203bc8b21b3d80b029e90f28228900ee7fffe101944c3ff826021cb8009612823501101847f883c604fc7fdfc8903c6107e1900c139365c09ffff1fa0a5e08dca084c120088483e149061307d40fd20400a44111a7ffe0725d0962c23f044ac044002828dde23188fd0020080c98a30168284f0d08d2800f0048471021114c281394bf94848c0e73d01494f04821480080c7f805e4f22420e29d830079ca01cb00c5002bf811f89e344381d01e004302a02c0f20a3fffc20eba7245812018f4fc0311fdf208aa11058046101cc6d0be41fe04045d08ba02b8830da1ce0c288ffa031014441de00f06c14d8292041744aff1219108a0a78939f2511e0081ffe140fd1b07c20465001fc402e128009c4c5400ab0190c7607e03f9004644479ea18f806108905946c106b867048bffbc0460015c3fe18ffff110fb9636f4530943a37d60e07a00604a002a401c083008c84c007fe6142a1d0fca014f09200b40c2a4051921fcb84340204b0c50035038247888a44c904288e20f8fdd0207221018c5fc8e110380a302024250f40bf1408 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b79874 : NoSquares 79874 81922 := checkEncoded_sound choose 2048 79874 0x298a102b4ae129e01ff1a029c780025f2a803f10bfc005fef4109224011d12748ffff80927015fc60180881a6201ff148589c019e8280948112e2e1b043f84829b79000a800a1f8168ddc87e1651c0b62e4521100514b3e00f40d88e03bf48405fc0f63fe0112852500fffa3fffff90a410263e48129a1fa183878b8910d908222300f19a0100ef4252afc507540782a0230a3d8817c03810474207a0c8414c1c8d7f70e14f8f08ba090900407200fc4045c27ff8430b00f2f2800807e207341498a26b9d3080e828ffff8142030021e0276c00548408301f097909f0703180a303444a2680860a0a09882aa1028181481b20050271c84884430808a7cffe3f229002cbd424a24c8485e7b20fc4262b8700050e7880a423e44775086d00843270e4e1448271fd01ff010f229008c7883a0305190bd70640232fc054e804c5187fe0c501021ed344039fa04021c03c65854145479903140d01773020f8c605023f111d7f8402811bf22048806d210127e3e182141f1d7e21344ffa9000ffffff22a8e208bf01fe24f0d0272401188f1910a101e4212828a20063902f80fc619390911e102d (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b81922 : NoSquares 81922 83970 := checkEncoded_sound choose 2048 81922 0x1203ef55031ff4851205048064140c859e2788190bcb2e02365002f807e3815001e081aa9c0985e0481fe3f5848f95178101484f49c00054002d8c080f965c115b027e00220c69ae0c2415eb88c9c04e90c3ef87fffffff00b22381064522f0710025fca4245ffffc3f2407c5210a6240383fa35141fa031080964f8a111720a3ff805348227e443243808794165c889fffe0820619ffe01799000d041782bffffe30084388c678f881e2282fe330902178204b1609021428c052e3e029fc282a1c020a1fc4fb839099d1fc098a2184bdff18497809625044002236f00304a0dc0a00189088a611ffffc811f9300a87fff0a02006fd712a44540c680e80881f31e505eb90717800c038b824bffe0f11c608c6c3f881e47480811068234c00278804c02854a8c4860e0aa3423024576042f0109007e8f0d09144102005c097fcf91942905840e08388a7ede6124405471404c08cc4ed028906fc67d460920f5801e04a2fdfc30f0bc1c224717f220106050d2407b280804d5ffff8884802843180f8a03f410fe610c538605882500ca21a390294a8c14032c13a103c1e2e55013102c1fc38fc02cc215 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b83970 : NoSquares 83970 86018 := checkEncoded_sound choose 2048 83970 0xc058ffa2219be0020f1c17f9e605fcf2443e31025220ef6451f138a8005120002a608140c505ff3c541704bc7a0fa84183f83f15f440220f002c10809e1c87ec9ffff8d201a0091a24474c4007cacebfe278100190708941e320400000ae012a855e33b8c3620a28127286500fb3c127202c08000728063410a457eb18084c1c9f3a12809500082027fc51ff4047e4a77c6072104905897ffc60fc6703011e80447e00b602c14a09611f8812243a42e0cd03f1804013c100620014efa706514001252243f94a01eb091e824004528864029547d047c1f48314044031a8297ffff05240090d024109f83e81ac7f8c0ffe7b987e0013333e0400206fa5fadf0038271724980466ffa506100021aa21c032f9138bc62064046ea2300a4742594089088103188340ac99154240362340cacb827ca91c440422914085e021ff4990fe9fe310a8147f83a421128806002b82101fb00aa30f91040211d0121112c481a4a04dc420025f0e8e2101f10088280818231001f31e0f6a042404054b807ffffe2250324a3bc060510903fdfac41a781b003e4b0c6c405c7fff084504e101 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b86018 : NoSquares 86018 88066 := checkEncoded_sound choose 2048 86018 0x507a020440a6640025741c709080ffd4b2127f51447f206208e3fb954cd44ac504041fc043df1c09c0093f083c8805c041473f18ac558608840c418d0238096d1502042911141cc0828884a8165000fff0ff8040d238291084a0fc061108475093be24bfd090c78230f07043e405143ac0014460288f4100512078a1c609224141fce20502e41a3021781b82b220a8cffda01c40063093a6003e7d43a00610e20d70fe220ff240ba0b0a0503c2039c2080fd08927c20ff2c52117f2050200451ff118c42fa629a2d13f7a088e088040e3e806a108415fa881e221a2218a8463f42937e8728ec00ca0044d50848011425c610103b0630c7fff00aba3f900521fa03448841048c1f1fcc11414d0819c4c56a206a0110223f0e20be4bff8a20081c4626024c7cf3847c08241514082131e108f00fc6041a41e0a300317a8a015c819c2b97a444e4d1e214270d0170c81042a89240400fe900164194034d107efd24912831f6110013d400408490d3e003fc3c8e0c418443bb257fc0433f7008848a01f81023ff1e0ebc40c614323f4456810a31f9e80a1105503900 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b88066 : NoSquares 88066 90114 := checkEncoded_sound choose 2048 88066 0x6222121a8bfbd1f10a0888ee560400d0d562444298b3c1214504408a082e44b4881f3f3aa0701df013c804bb28e4bcd08001807f13d05824fe2c141c5ff070288800aa402e011025421c8d6ec4fec48d3147f860a420019848a054c424c0e18794bfe028e26a120b11138fe04010da501f202fe020420b00a77d120d28c1f0163ff08605be34c004a0c42000c42429820d054270abcfd43c8d000a9983a0fcb092206879ff81e987809805f204511a48146e30f18021c1796e48f56065111be20039430f8a1c00d8a4430201c265f808f80291000571481868189817f30ff50a409511c014cbf8222923efc144210c48b0602c007fa50040100a631a18a0e87c05c7a054a18f90511f107b8402904042047294109861c509600fcf8fd909fb440a0415051012847114a21447621c90013828e38004c094056722160a0823fbf2228682a8011f07e6d2042c04182787e4c7d7006221d88e809e838ffffa3ae58209001b107ffe80466010081882f801cb88908862a0a5807f3a500a03dd7c41a79302a3c3c701fd103302a3011b202bd005881fa8f05183427ee0090 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b90114 : NoSquares 90114 92162 := checkEncoded_sound choose 2048 90114 0x1050901f841c124142441b5411980427023ffdc0202131d041404848fd0404bc50a8650417305c1a0c7c054a2419318a523805c3fa8c32007c900bcfe017c4c6202c428102be2c3ca06a33ec118c01d00c3804203a8324e8fa8fc404310b8916604c02d0e9f823280a19f97800ac710c928054e8a058b114a9e225ff98c08a0a3ffe0857c1124107c803010046421a280008f8505e3f00307bc7ffffd3001fcfa50a84a3c03e1721100f8c08248887892003dd1ce6f86a0329a6180204b947ca7e9f6410885002030dea817fc6050829c352301464003d081933d04bc5fc1052c411f84014a71f008d888b9467f20465888184400e8a601240a11d850c8851fa48017f0513c3ac81d0048c0162a07f18428942c0462fca05f98003923e2301032ffc540c5117807c2c241028802928409f13ffc030193b7fd241003c6794ea7f9031065c500260ff0a0520528045a081fffc0566a22041962a2c0206052a82ff87037c8378886090ca004a7040d01fd901ff923e01bc4f3800f89091c402101f0928247f0089622680240349bf08c05031e2844034a4a380963238ffc (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b92162 : NoSquares 92162 94210 := checkEncoded_sound choose 2048 92162 0xe383950c4f405dcd0c8002bcc0a8340e80c7115fff1027a2213f602fab002e3e4250484078e10a60c7fefe6c5057124281c0817007f1f001804a804ff0557f210488f92c090124bfe1e2cfff610ff8804004848e0289220214860003de384a1cbc242505c7a023ee7f144101a00020aa23e0813c60a210ffd520f440a2a1a5405087019202c2260a8780210054fffe12281881ca610a4202201909fa2880126fc1ee0f01ff2280784859421bfde82130c58307d080f8f8851c00111ff280047a3008d34fc249fb4e8621a2088b286204ffffece810843309197e00fb01666048c83fb404643511a50400fd00d421f4588c69c943cfc2817e051911810d054068c7044400203e81182f80025d46b0233112c62015488a27f3c0048c50a850620ff170133c00205c0a8af913f479050a0cb8023b10fc468aa0271fd40087c50c04c406a084fc291213c501e202e20731fd2261013a420ff900601400a0631414ff8902254aa28347fc21943e4080ee501023d0f8232881982a1e028fc811e886002240e3ff80140862564780a325e336e0f23d048804481f15504521c604c7f (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b94210 : NoSquares 94210 96258 := checkEncoded_sound choose 2048 94210 0x1604981c87c157fa61072f021c90c0072fe8088e0c400281c9c298f864800480b3d000a964fe8074c7c09a8807f0ffd5102e01166207f80c0bc29ae25a7c4211113f540228f110231fe42469888487fe23a1f1fe48000cc908d000c454f00b01e229c0301fdc505508672008e02b102f2a0804f1b40c447a093402be27ee1929042bd5e640bf880400a809131a3e21638a02014fa092404de04d348071ac6bb101808608bb27f841d1e728b4d204c6b50041808061fc1109a37e43fc047a1f14123b4840a13fc0097e41c3c4ff021294042303cc89fbfe58914264f011b14f80a4088432ff03aa7e88250a0f8825981020c0439a00ac8033e063a1a9c00e30913e4903b1c41441805f8201107c5890b02a081e9c2c559c1624463f03980162b403fffc42410ab0052009017c4421541403cc608a668807204218017ff80788802413c500e17148e9050012ab02583fe17c3ffe34ff2044411807e254201103423882918d200a01494207d8140250d00880807ffe3dff98e026821a05a24240a078207240582b00f4cbe75140404647fa518601564272c60248a21882 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b96258 : NoSquares 96258 98306 := checkEncoded_sound choose 2048 96258 0x1f4fc4d050aa3a8484329403a4405848a812bf88516800647a96a2f451020a3200fe260413fe140450032c051f2099e08a000c297c7f3c01a8196bf0200809f08e081293f0222311cf8640593c323109e048a09a0223089c808a04c40d7cbc0315098518155247e08e01083590c083df643c150a0c36544000f007aa3f1101115fa240c047d2158c0f23950a10221e0a08007d38609ffff2c224016224bd3f468c510cd1782690c201e3c418102504000281fd80a3e3f3a44a2229808905300640196120810909fd1fc48040d04111f842e26d002806b5f9a4164510fc9453fff00f20eca3407f4fc42ffd140200abc1029486e300887d1ca7e38046900100f8c848408892531ff31f118042885029e88bc01833e809e081f801812290dc7910249308c2012f28a1f4a03f83e47eb8fe41284c4c2200a7e2040d30904250fe05889fffff8d06d3c2181093625ebe0281bf629882c02e17e148197e0cd0088898f806225062c3ffca2469faa38201b0022a080452e226f907fa0e8f0f1200f80fd7f98e847e245fc81208213fef00c0c507f0f54547bfc846130234120b0024f01ee4 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b98306 : NoSquares 98306 100354 := checkEncoded_sound choose 2048 98306 0x30204fd023b867ffe7e1fb418245e23f407e2ea78f82b421c61538fc4a051109011e422030c405f49203143a2813c2444a20501340bfc81ff78035180cdfe39821447fa8fc452084b0ff80207e8c1fa8401c45cc7e00ffff98d01602003f1282090ffffff189783a2088553b86090150de10ef04c211c902c41034928807a8418041504d9880623ff984207806a0e40021b66115037c084fb8806004517dc72e200de3c8c80823967242d78e52825e91009c01052f9fffc21028454202046ffd0c8069a0519fda2815022010523f8014a1f98080280c6234300e51a09814230a00382042507240121f040088b2986309105aa0e3052c00bf9684d2906810e06447f8024043fffc4509785f42433a14ba410b26209f98ffd0235a8805c09fde00ffc341300b9fc701506fcb7f5402acc0801b1c02ee88c19d605cd29d1f0f011e189a04c18ffc104048fc049f2a08201f96d029fc210208880803f1a821be20a223547e0482d14b63b0010481fd80638205cf8ac3f85fc2c1a62011180a4a31804212b9c41f1c78100f2a102b9e07a882e2523fffe3880366157e1088f883e4400151300407ffffe744 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b100354 : NoSquares 100354 102402 := checkEncoded_sound choose 2048 100354 0x1ff8e047b46504d1074050272110d30227978310178d9fc7007f44411fa41c148798fc02003d0affe025fe0284fe0f19550004310227c31129f41f980ee51400fbd87839f22f5702e8c9055147c00465830f886003ad0216082f00c1850fc34558024f250a8ca14473b406f021fc481e5080d10c80258024838614718fe53101628070649106180fffffe620908104221a42e0a460111c626839020340107c2888813b041715cc56158fa5e1a080a00c40c003fa0254a05184822863fffe184ff41296427de52104063e02c81b040431541dfe1ee28a861e88de40060024f0f090b20c061c3c084f24163f4287805501063f277ea9864590a402c7025fe4405909a21010c6440ffbc89f80104f044825842032898a14f40bc67c2c9aa00408e2b091fc03101460091aa78d1080264c40003fe188c6114010802218c903220bf9102487251410f4ac21be055f020092a85023c1ffffc7641f829184434d290b408121c691afc04299300041223e9fc87c8fa025140630ef2c0fffff090101d4f640000bf89c4a6e1417f008fffffc850d60ca24500fc6002b502ffffc40ae328540632f8 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b102402 : NoSquares 102402 104450 := checkEncoded_sound choose 2048 102402 0x45453861e48a7447ffffbc06030a23a1ff24402194180fffe80482860088cd89fa188111503231f25c0c69c71e93194081b1d400a130108c102f888b014bffff812b74044580c945154241446513f1e381005d017ca602180b8e007f60547482003ed490f83c486a8d42420108f8af1bfff2041e1531047010983ccc406ffff90109227e38151e900c54840384549a1c6ca50090760c859ec890f150401cc11fe200820f880443004016811c44000bfa3a97e81487822603c018afe100620187cfa882201148a0250719094c803823252054089884083130128408087f98540c18e245ac248223150f0608e8089d6181c121e12700e232c10008247f10953203f8f0246289f3fe028df01a05ff12d02cec446a08009631283f0e100a6900c748808a4c27c773102ff23407616a083f20de3ff65280c00afc0614e8c7fffc82fd3800b980510009b2fe5251d207050ff8c134c000cf460845fb40008e8313a410bf9e835c4418bbff410d08410c0407407c7020138311f2aa10e26c0009c68390287aa1f02e0094109e023fff0144047b1a1f94f3334f0270884b8802a0a4ed0cc (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b104450 : NoSquares 104450 106498 := checkEncoded_sound choose 2048 104450 0x132205f7007a1d53f013cd7fc41268070847f8af1802a3413fbf80350828d8a2201b54701282252e5081c0a172120fa07f08230ff210213d5120609855158f046380631055807e50000c7f00669803338979620e1844403bebc81a600805e800e3f8283cc2be3ff02b897fffe49088cbfe01c63411410878a0425920ab02205028169410105054389103d02807fffe240cb3e8efc51801628b0e09e64044c01108e5fc002553020a0a1eca2f0b01840484113a214ec03c0c1a008fffe42feb191bcc558584385023f0018434c11fd9458c9f0a7c007880a202ffff181ca2050012f0844b00039412102b249e80cc171947fd0e61f9d3c57e25021904f080a083ce00fe5b8004742a89f46a2901157b1583a507180141f4868d07004087f185aa210044b8870c6d40a00c41bcd61619f51109085104091c006b1c0602433f9887814c252bcc281c03042530241042187d040af4042026c03721486e042513a417238431541b9ff881924201180810f9e83b3c5080692a89715f12f09100438040315e25e25123ff480080b06294ff00ea5409388fa7fc0600ca101ff480a850bfffc (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b106498 : NoSquares 106498 108546 := checkEncoded_sound choose 2048 106498 0x137087d2214a8240298542dc404620698213c20e01451153f2887fd2823e8c241147004d3788121b002400502bc601fe31148ffff486109ee5c7fe87002a641bd3e9094151200050181a80260ff50a8083f80b5427e7821203e96388a733c817c81d047e10423f886ff1541808941928105400700c406a0830287e31485f298fa40a8e04041463f6e3d2284542448a7f9f84c2f8a0400cb0847e0200164230801750297825421714009426720f4800006cf8258c897c5f504007ec891abc241fc0702040fe2600f042243fbf17ff85447086c8c02d403b92105122380d0393a741880371b108e0c7e3008fc4ea4b020e22883d23e011028407c310a8200867f50500801a04149a20a318e42d8101c2d001194f24900090977a0007fe64096290bfd2542510ba03fc406f89e889c6804d108f807e6e0a6011c73fa0102e852197e306581c1c04206480284923fff868c7c202c1210b9c0856e243122070893e84a11dff2a602800ff2baca7ff80867f890eeb402602c61848412ff84850a0650247e080a004284c0112c618600b008444022400163e5100784047bfffff (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b108546 : NoSquares 108546 110594 := checkEncoded_sound choose 2048 108546 0x172002ac3f7c100c360310042032fc91ffc08615110019bc817fff0015421680f4585590f0452886057c4091c10541967a02d503f8120081940a1050460ffe340bc228f80a298b915001e495fe01f1f9105c40057241e10c7fffc038fe01fff915f0e0707ecb8553a003ffc8d29f100c45e1c2180261108c2033fa12203c007fd5c14a50ad8f8805ffd001264091c5221b5707c19e64204400f684360982ff00c284800a4006e40205280b470247483ffc1006d6261c18011c8a20a80a50280fff5d18429001093fc523c8740013d5b83ffff01911e205a005a105fe5c03d3f3f88080e04a4e4a0933803706a8144892081140080b1384b37847f0808f50817fa79afff22869819f96041e1199cc247093d16a88f10694110780281e311121f8539d4061115507fc7f30c80087d00448504c4015504530083fe17172191c24f15033fea012c242f7f0cc84f8d3f0fec0840008b0248481a03e400a427ff0a023d01f1fc6469f111cc246a9e2a108f9f102041ffffd32242038902c10914d064004218e15ff98017fe5881f0110ec17fcbe0c50fc4e1a181020faa8bc00b9620e380316261a0909017ff0a (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b110594 : NoSquares 110594 112642 := checkEncoded_sound choose 2048 110594 0xa7c18882868223300409084642dc4a7300030e3c51c80c12296c6908185e82708471fd485a00ff03f8364218824082c60815033ffa07f94442021103caa40fffd00690887f827f2a1d484e231e003e2520508a08170c001f181d00a396280116140b97e424042a802d00181fffe3e4052fb40668c88104990884003942ae4e2505440c3c053e40aa9882314240a038f9f61c348479f3c03f290f07f883e0811df24990481118046303a73ff883a811970021e465fc02f299c080c5289c022108c4409c043ff919501fe001004ac4c262a61a7690ec044ff4712418050500003e89ffffe89091258f40be101c142a01e09103ffd03c34833f411f9b008183f2c214e19325ffff111a0319402064214a9850501b388434061ff80f97891b0182c882984c02a01c3280bff1fc00814e3a241f0848a08800de20046a3ffe42d1d00fa922fe3ffe04a150c314a5909d7bff10400750060f12182420645e0a80712f843100f0a25fff8d70ac03aa021e300d382a1c82d900e0a84f040b3805e60153343644447fb018845289f007c9812c542250521814c418022a104fff00fc72810a (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b112642 : NoSquares 112642 114690 := checkEncoded_sound choose 2048 112642 0x1045c2a5217b92d018c08c80e1d011fe247901325e2825c02fc0bfe0ad181073ee29140680168f027f0c3a44013020a729800823f8b22809802810431804718407fc2034a18f8504485d7e300c7c391661a4026f044de050c445788540000e321413800c09e1221e0b8f28a12e6c6800f47fa1e3001124397ca424e100050fe0fb9da41a4a11606d0879a4fffff884fed427f4fe80484540020c303e507e208a8aa0033c1465410803f045900d8090d3043fe479c08f8a87f82701174cae1fab243a7e880c16a3e00ffb70040414f28c004818e9107fe2a0440d471131cb0243a3c10069060400417d1203f0487931639fc1c021b2f1e1e3090118c11011f0c1ea028179420108ca4175a90243186707d4451101650007dc08411c1a3d2102815f3a43b0c545011c78911022027c2011b23d704ff0fd5106381427128d1f536205e348132c03fe02c81000d63d10799dfd01c5240612e27c44b8040020f50c1202818a0005ff101ff90a091034c28190f07f581448622311d83c18903415e2041f3a082bb1e58823d114206c81f8888518c0504f61901f508da9980d5f011 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b114690 : NoSquares 114690 116738 := checkEncoded_sound choose 2048 114690 0x74302941c6c7ffffc80091c850a41a10a1186c05600c32903fc481ffe081407b30144fd001ffc393f1fffffa4541700f806a0e008c0a025889fa103d90c17ee40080f8e9125f409503f0027c202280413474d10fe9087fc66894c090c511ea00fe219300c0839730168780b3e28640f41537c7107bfbb0210084ffff03960149025004846cb00bcfcfc4448104049dca78448011940062f0033f42c28d0369f84911a7ffffc8fd2c04491bc44fe34c24142c4e500ee03c040928682611442a835ffc001e0446222614121aa08ec0a0783004437cae001f03f20ed34b3ec04a8710461048a21cd3007f1007f061034ad27014357888ac6a05140e600a7ff100ffe847c40ff2040410ad491c414e285288530a9c5d2025e20d901f898400558a28f8f08796746407fe1bcffc30cbc40290fed210c0fff8a8fe130b017c1e27f0c43822180a388c0f4d414c05e1fffc100438813e02818314fc0014282095207d68438a0980846fc454cc8e6bee4c69d220a03846371208045feae18a0209080e410a84a7c213fdf086309080428084678a00a401a814374142818c4c2060000a750f0018ffffe08880c9 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b116738 : NoSquares 116738 118786 := checkEncoded_sound choose 2048 116738 0x184096099c81418470c4204248fefe191403d83de30292fffffff222fca784a883e2286002500f8a81abf0432a047e250f0300680b58ac506504c40223813e5c0400a84e428289470788a818f1dffdf84047883c241191018820f062060c428fc11c44a53fd1842059601e90591e40fffd51040543401802888a811cc15a241fe42204409001a60128d08f82a0048ff26a6110a80912073613f06195041a3800843e32511a68618754481d4479000f8e07520fff8330d21c21fe2010a9e2011fa44180109848f838220531a03aef01aa25100855178621b5002e0c140cf9ef22f2928070162506021880b141040343f030c3c621233c04045717e807fffc0b9fc4308c40afc43a280f001f5fe28268a418024896018cf842df4503ff280f13f9143c22e0069ef041ff903aa28470204310500c61c4eff2202088285e01ffe21cdfc35075021212aa6222a090d04000a0471080e75414f87f2104ccad0043319484d17bbffff4399223fc08ff88293406c288a030808d003160880d58113ffff008f4298ff010813ff0943800e5000a85e20568c143c289e94000820bc8008923a (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b118786 : NoSquares 118786 120834 := checkEncoded_sound choose 2048 118786 0x1515425e30464fe4040101470508023a30fb9081482803f9a0a14d28651028218c0ea3814908210425fe47c233cc94467680d2410bde19684ff8a01151e40ffff88435434203fcdff891d02513e122d4cae00cc043fd9d907c40a008e04a63d1c983304c882e00124624539d8f9022c04f854091140632b91803c1e0481630005a0a1db8030c5020fc0512888108c53452d91d0f911e38e427f100b8abdf04520b0b00031ff0c2e0d6502720631aff203ca87970080a24262a813e300ff8390f1e244ba0047830240e817c5d112251d2009a082073d006d42097c3e8c611c3c1d7b32103f104821fe904268e1081a00588843f9ffffa2bfa444c08006129982527e5e0c0249c5a814a81224017fffff01604230844007fc89df1840907103f8558603f120bd03ffee3fff219c7fbff106120397c0302441a1109c428b24015028d02109629c112fff0bd14789626100cbffffdc12848f8c67a0f8f00e00228271f843f880bc7a058004c058fffe3143d41472062815220ffffc400a111025b041ff8d008039990c8a282fe17f96202e9232002d1dff1197903284972420a4343e8b31806e7e2c1000a41d023e (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b120834 : NoSquares 120834 122882 := checkEncoded_sound choose 2048 120834 0x347f17a09f15b86a1f508f8ff9d03cd786ef0004506228268435008403404d300a44827e021e44080a1ff05f79e7a4084a1804079231a11143e371270c12120f940000018c446d29088fef432102bf8b12a8a0641097800ac1effff1a8c40840215a801050ef0f847d8323e2b8ae00f8941bfe542e20202222810e14bf11071f80409166420aa10e40d3c448047293803ff841d5100913bc03bf2004002d09d280c2904b101ff080970fa3a00780b2002801501112d470459a224cc88bf5c74e9d00543f8df04308fff80c10504597fffc2094505c05e201603ff18c032881ffffc1842003f00fffd029462b0ea00281fa3ff912fc1001408082fe414008bfe6127a28c900fff8c90c42ad3914a29104ff42b881ffa040479638050479022790e08e61423464440bf1d0100070513fffe803e622152531c021408ffc1e31807ffffca100814e02240341fa21889cfe44fc3e245dc0237da612809a005fffffc28335195c67f857190cf4500802f420002f8d01c24201fffff8bd540261ffd67f1f4291f8042205207cbe08f181fd1bf83ff1280daed02dca90120a084884312e00b02210c01c01a80061c023b0f (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b122882 : NoSquares 122882 124930 := checkEncoded_sound choose 2048 122882 0x3fe80800e4447e04cbfb0b2291383fff83ea1a0e031a3e0866097ff10186a0400a3c64ba4680904243be801467f90cbe0c7e9cf1229c46c911ceeab15040a806a0500131fc8644a1c307031063fe846600e258973278030760194048af026082f9af83f3c06880a2238303046a1d50444f0ee0448184424161fe030505e10394d212886082a81c7e31008b8bf962847002823040fee680c3d025f8124007a018c5e75ff2fc0289589387e3d2042800909c607c4222300f1c00a0577fc6812c10a243810e2d1243f01c60547c043008c0900140bf29fa20100e0032c00fefe7f34451561040a09e14c3808650059714e2b09848d78f8423141998afe95ffe0300a4032f287f034878206178123a0a18a7cc1452464d013e0285c7ffd453a62428818c03200a45018f071eea0a03e3f97c0340805125403fffff83247ffc01521fa3fb314d02063f0263844c8c0a01caa78820c641f08c04908f08a340227ee80c6a8c41c3fffd1014c227f19923c02871e09b00d011b0571a6360ac0000bf80042062242601e55fc0c722902df28140448f844a0c07e41ad2442602071429c0315412d01fe31f (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b124930 : NoSquares 124930 126978 := checkEncoded_sound choose 2048 124930 0x205523e098c1f061c0003c866fe7e80b9f9502c2647eb924062e5207ffffc683884850494070281303fe10ba143c909043563c1bcd01f8c091fffffc40040bf71e018903c848813f90b85093e632834c050c2903c2c403a600d481a0c18026268064025023ddd3fb967c0051424802088650c0852810107fe1e410c0f884a35d1a1fff16043cc862484240c14011050b4981a87f229dcfffc00405fe2408fae5fc47a288b1fc82580103d011f803248409043a043311c7fffff842ed00e80a050509fce980e031813cc2f16028ea2fcfe003c441d6800844a04a14529a09fbf39e43ff17f1698080c110ae0c6217c23ff1e800c7c344420e7c403f10fa8230c0a4dff0008185a017880c0ffc4b0408e941a2ce9f84208050c3f1aa0c6800e2191031862f1143f187f0d8844803e5e042d0289c155f1243091a00efcc802139850277fe3ff233d022000fe10843c1e24259501250503e6014808ffbc9c704883a0022059a07f422893291ca7a529d1938a3ff7cb8fe01a4a08a0920527c101c1407f02201308e00444085ffb5c114062ec228036432262068135f39440a43780118cfe0420582370114e (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b126978 : NoSquares 126978 129026 := checkEncoded_sound choose 2048 126978 0x120f82d4142841a211e44707ff8c7f878a20c35207e909ff900197e011c71299e40b8068080862ca41fd920b0f83a210503c4a8107108501800f9850f11027c11fe2b4208042222213f2130b5e45150b67cd00141c0834a068041114bfebf10f45e405817680a4b477ff2c60723043083d400f5803840b1191ffff8bf524123397c48d3cafc06024e014101040a02efcc1a082ddf9940c2053610f890230f3fad8fc0a5c824813030710930160c48a480107e5510910329e089d1a21fcf457fc7c028a01c162203e0a232c03841342433af081820202fcf8823f48ea31408bc81bc008122018c2249fc116214012187ffc7351c8e242b3d0ffe2ac007fe1fd0c87186058542ff78084be9822aa420f10a0c8112081d300101d94848207e201529cc36390a0269f425805063248021229a3f0bf9e5ebc0e201a5fffffe04260d022618907a749e090ffffe202c7851e427e25e291103f8780a287c184188104300067c083040f43538907ff814441929903a622c0f481f1c28c09c67e008d12702047ffc08228943ec8b40bc72a64640800c068b53e813824201278023031893b8e380d0a58404 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b129026 : NoSquares 129026 131074 := checkEncoded_sound choose 2048 129026 0xf1c0dffd79fc21245c7bfdb0220258a09fffff80c08828bf8d02150b0f8b8ffff23d202003f00770ee98e93005008a31867c885182910920218e3812600206af8285ffffcc460cabf8640f9aa8815614107d2f103203e0c2631841e214e341f3191e36888206117fffca2187f8c00b010f804be42247100086444a101fca0cf2a20a055b3c08053008aa021f02da504a023e5822020e7ae0bd21142418024a323c73260a89fdc7053054491fff41e002a03c61311f33171484211657943a20500f897113a2a065114c22025800c7e39c0368842c84903fa9f1184001853c0117111a71ff231884280850389488204fde5208e1110190193fff602e0482e4864893140a20031e10fe80f501f2ae293f2f00ff7ce02196261fffff901006e8390308fe2a063ec017c2f4cb1024084e0ac14a0f86122071126e3dffe25101300578e0026805c51814fe798266ea040408001f849a7c2c0a1fffffc1fffd6099ae476f42918142387c10c18430c7a45403c443f80e00502402bda7e015220220697e30579f8001aaef089248797204786120a23a094c4204861852524cb30c9fc015c6404268ff2c02cc203be078640f (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b131074 : NoSquares 131074 133122 := checkEncoded_sound choose 2048 131074 0x2984000e8072e80898749ffc4a01d7f420651c7e27f128e004487f40bc7c1c8020fa687b1fc8ff828251e01f041f7a4012e7f80510280a777fc2a8e8f01ff14070b2c3f8460a4a14263607ff0245004abc023415194029078743e6705178009c7cfc84ffffc3a2f101102aec22514002ce3ec221940a0192783e381384060cf8af34f804509409d0025ff45194032ea0a2486a12400841284cc83bd81409ebb038622203031ffffff2120444242d620fe27bfac7c5018fe637ce780509425926001e1b824040664505072e408e04e10945260620121928050013c343000650784519e04418a03482b05600078616421fffe21a444623924c6015013f88f07e5b11810adc9023e00cce1d0f82944519fd138e240ff42848611401a66016050fbf003095053ffff12dcc1888f8e021cd42b091ea0031ff438d20214510a04ef00f3f717c0a18c8e0b07c10707ffe23d5f87ff5cc20213dd800af4118cb1040020303cc79050901399d138d80a35610444b0f7fc0c7e01804403941068a4c083e3c09a2200a0801fff1624240a8f07f963fffc02228470c389091d0c04b264507f8900102af822a3042041c0 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b133122 : NoSquares 133122 135170 := checkEncoded_sound choose 2048 133122 0x310508001f11431fc084114b909c5a0fffefe022d3ffff985ac0a229442600f112223f9801681009c81207ff8d817e84e1ea87ffa1311f02c52cfc18f861c8d082818fcbc08208c4054884a907a5bd090824411c64e4ffa00084324832e0051a38702d1015088ab8e0cffea322b01081ff9030540167e09c3e3c05017ffffa02305629250fb2242780ffc1f0f89e045235243c1fc508680197d0f8c5300984e340a0029fe084a10041e340d8840fc54238a4f191387b703081958d698e041890250bbc200502050a624788439316ff52815ffa402220100ec710e7c8351ff96f01fc43f8303566029082fb017b9946872128a1ce7e00bf5e287f0801902190a032650487eb141215850ed80854002583e20688103875f51f015fe6440c908f38480bf2c4842a88d300f1f88920fc07800224680895226243492183004c0b9c1da0088e107fc00483888483e02f427f0e38216f50220a4005e4209c8213a0c09401f3229092387d912150916429f92e2a3c9e1af966120098fc0f258647d0219ef400f018204b001844281b10ace6e323e44827fe8432124be08c7f2318c41101bffffc416ea614400b8e2 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b135170 : NoSquares 135170 137218 := checkEncoded_sound choose 2048 135170 0x11f2150240c02705401aff012311e31085540b5f4731a09107179903f194097c426107f20f90c0f97c568060184836006a840b9061fe04f1b27f0be2227fec218c20207da1425850ff4887f3ff9a2049fe4e3e20ac4129a67a000160a6117e380c251c02e0221172b824612554207e7fffffff9088c960200a8702299e5c9fdfff100802c4108e367e242a1202c2967f3019bf7f70824881e110c0a8fc82951049783e3701a0a480a3bcd60200a868838055fe187aa8b4fc5210aa25844604969e191284d88833be02048520811147ffa703130ffff58fffe9be2d00c1863e68009ff8460849d04af9825f2e50f47e0ffbcca08e5e5039485a2023f00c7fd8c121fe502541d204123001965d04fd818502f08290b7874a14fa0442a067907f80023883f947c82accfae0051838c6914e6640708744209108a98094010587fc41a82d423911f9441fa811f80460ff8cb090b800f3210830f1f83fe8831ea9ee94280a20380002c3e33c40a21087fc2012f90c2930058aaa2092d012d108c006c314053ff01f3211108f87dfe311d0107014f4b2a401171e0556000082c0003a15fa13e087f23d11440394a09680c90d326 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b137218 : NoSquares 137218 139266 := checkEncoded_sound choose 2048 137218 0x75f0234816c81aa2a0423f8a40e3009ef00a940950394897c8048861e99a00417fff8e486bd8793f2822cc0050309f30a81f8c030e5003fc42a586901463c2ff110a10102a047f60367e013a228434480da3f94c6300f50e1eff48fc02068be02948e91be01c8498ccac8093204a32838f0602044c3fc7d3ffc3de4d610fc4ffff09f18a2823c4fce03afffa041fe804a9523f002047fc6180c628fbd20808428280f0d3304807f0901ff2c3c99aaa118a1f9403e10a4c08ecf400ea022f21dc6022082903c78e531c45223080a39b063efd0168f80a804534011c44fe108d04e106183794c2028ffe0a604802d1f0169001fcac3fb50271c1421430011a82f180283773100e3d821601f1907fd0cd447f04698fdf02292c403c6070109e9c7d4842a179fc08c84e08084307123fc40fea6a04707c298454808ba88a4cbfdde840b1a40f209c0818040c34503408748f4a01aa0c62177f20062081fc2a102c7860500de60385f08e3823e3ffffc18a78ff23f49e014f000ca7180452fe40410c0987860e016e4b889541fd3523d4045d78f07fff8a0a1813f8b01c7a006088100d09c3d02082803a4a3f24503581158 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b139266 : NoSquares 139266 141314 := checkEncoded_sound choose 2048 139266 0x1fe3100c099e423fe427e283b246025f642402b601c4fa20e3e0257bc17d8e801f80796604640184ff09094015c74fe0b300fe21575011144d653f08007ea3d611ffff81490479f5421ccc10805c28fb40a173ffc001c46300c03b43f87ef1c4340c141c1563fd4fc51f185e021555fb1910210338ff2053c5487207fffc601004808a557c1ffffcaa410fc08f104722c73093e01413fd8a42b091039a146b00be30268272d090fff4c3a10e0c37a3180bd38e216a0872891578131cf13b1ff80b4e810f108625987fc23100f000ea0223209e2a334cff80e890400482a22b99321462fc8c1f00e02ff8c01005941fc0c5465391600202fc02a08807fff9a074a09288ab9ee3fa249086f0e8d3fe10b0053bb00230f420f207e29408a91019f510e800109058e204c6840fe0147ffe04700147e0e8680a41a3539270422201889e2045264d00ffa9381f9832418cd2101c6089023fd3002016807281846028903caa1380008b194600246521bfff80789ce02cfd8222148381ff4203e0ae03870c7e40f2e211fe489be7c811a0311f8e4b3e4b71ff0390c06240e140b248b1fe250702183892a443507f7a2410fca117800780 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b141314 : NoSquares 141314 143362 := checkEncoded_sound choose 2048 141314 0x17c4d1000939a30bf838d4005e900b02f96a821247e31059c0c71789fc205408f9065118e0fc60050a2014c006ff0582a1069efc1ff0050103140932870e28e8f4040518c5c29371b04454ff8fe4601030287900f604a103fcbc88964042189407324528947ff18213f893c37e031c008e9e3ffa001600500c2129d8cf11c48a6210c4d761007ee1632207c6901220a3a2630a87a3918ff10854329a410247cd840a4109fc20fa1c213fbe58c1f0978817fd04a031c3ea8183cffe0406940447f0b802b1080980308602a4e4d44a1904a0801f4bf488813ffff90021f04b9a0016b864208f1a4420c87f032c0a20833083fc021403ff806f21116f9027e50018138de031fe41251a3ff0541368897fc902c21320a48c22087c004bf8056b0413f061e40a790ccb81348040079484e1ffed0b2243a4114fc58be203430ffe23080920afe084c0e1f230c7f0fc38a5124a029e43be02240f11283fd00223e3ac6900023dbf8289f88834450484811c4a919e410607fa0020111febf7fb1dfb304090ae98787ffc1410561f8903f5760ffa08097ffff83c44221f2f23f94118590f3f944b88079dabe0103550055f800e82 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b143362 : NoSquares 143362 145410 := checkEncoded_sound choose 2048 143362 0x1c92b4c7e4c9851fcae44ffe02a4c10ce87929a41e007a180c028580b1f22319a04f107fff1fffe14f4a2033efffc0c67fc2401c00074723ffef0e204023ffa030272be8105202485e8816b00565117a79f09fe5f8a8a622042cdf1408d038bcff023c09010d54502308b5050809c08a43f0222423c2e1e0004cab00101156a3a9f909f8c6820003e80ac1220731e011c4c2503ffe977d28c4288c195c81891ffc28017a00bd3fffff8290850403103d818b26886c471170f29e161fac00bc043fe21060885ec127705210f94a201100ff504f904d8c14fe7520010144987c1ffe164163f2882901221800da251cb4dff01944fc52714220022d0443a00b8047d68441fc75210e314c092308242a98acfc0737300b8289ff01222234fd0f1088a04e1c230017ad40fc0981e17bcd784002400a0ad07f3f70260c0a0d0d5a522890fff0427ffc300780e44103e17ffc6203500c8922a281f5a543fffa424e1f0ea8005b0082930f04bd3f00c0519d1dc06d80201c702468c0435010515653029f305074ffc440817e52047063ff60055c20fe6734050585006808e1f01a00a12d2008c9c3d94c1287fffff171c818c248e8e (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b145410 : NoSquares 145410 147458 := checkEncoded_sound choose 2048 145410 0x416011ff3045028bd3380387fca861cd2ff0634be47d3fcfe01c4a8742138422130c28719291c80959051dde1408790405a601f217e14c32147f00ffd0540645b8233418f8c7fffa0240c01e4280c183b3f910fd66d4795f8428c271008883c417e4211080b20456582802f50900032511fe3e4a38d048fe88490194242d081fe0147f07022020000a142aa6f80905fc4a04d250f7281fc440a08aa34003fc184daf195f04187fd88ff9031206880802406114044857b3483c140300a07f00a27ffffc39023ff114d72251c5e03928c08fa810464109f09fc0027a0074132062fcc2e040e466062b0da120e554400212071f727f03e16101a0ff2170e43d4121c70863c7e021c0e11e23407e801352a123a23fa018317c9dfff00bfd101202484060cb1fe1e514607e1818ba056c110a0b8c40e5408922f2044ffff0831e8ffffd4fc1e08521d80a009347f89058015b0fb48f0103a231024410467d180052e3c0a0e4618ae0081f648888e840941f1fe08a601c0c946827fa78851f500b062a0f83cf452e52882295454e24116303f82084ea158110004b10630209098b073a00564832c41a73fff8824 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b147458 : NoSquares 147458 149506 := checkEncoded_sound choose 2048 147458 0x244b881c00714146bfd107adc281efc062a4b7e4cb00564074188425c7c50f22ade451925ffff80700a04c9614a5403fcf2627f87025ffff4c1fffe00ca0756d300ff8e50800601f1c6940212f004c240003fd9903fa60faffc550582431ffa817f38063002a222a7f318fe4011437e142ff8ca4fd994a85e028f8f849048806a0232c30b7a0464083e2143c23fe4886220a1005410fd0e430d18891e9c00503b0208641e22ffe007c315828c0482518881324458a14a0926216408140ffc5bfb0a820205002131122fe29508aa7be3518a007010690f1f41950046036cffe3442c1214e4e3e0120fc3e6c7ffcb3d5ffffc27c41ff040204c0823c728ca61484aa3e5ca08fe75002885421d8fffe044a21fa105ff102a05027184de102c058f50fcc41081b89e8f6025243e04c1098530f01f089038c27c25156003d684070c3f88047e2a32a052d6101fffe023eb1936852022284432406945ffd0a27e3f00b210d041880d8f03a200ecfc50d38015dfe27479134c3fffc2a250950040c1021005a620733ffffa286427015f2908448464120bf90bfe0232ffc09c40a1e2942e072211941188416185e27cc5020d080d71280e806 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b149506 : NoSquares 149506 151554 := checkEncoded_sound choose 2048 149506 0x22033802a8600f7cd6151c5007ff23a3de2c2a18020452e0318831b09fa081f048a900fe98008114034b8f643d149a0a2b214f61803c02e1044c41501f3423f10015fd008c44f142aa351c01c375fffffe7b03f3d401e80fffc7a04848a300ffc4100f09c049ffc7d2e275cd438238d2054031120af3408dc00b80500920847811cfd50dc46950043ff6490c3fc2fc403fc661345aa2f002d4500413210e3be0904fdfe22f14085385ffffffff01ff0c12220e9d4ff034fffded09ff02f0c0508329930f8100e4a74dfe0892058e887c40d0f08642532fe1239007f007a2414310ff2c9168004d00a40c814e3868c71fffffd048650a0210c0fd01814120214043fc64c7ffffff2129a6048443851f663aa730138c446142401501a680c0d3cd4320628a91107189f167164fa7fc118bff42a121411134402f0229218ffc2a4282d701c8883081fc5f7c906047ff8a012544511c8f86a40238e8926c61f8042880c893043c5e0602e588486210e39420f3ee0040fe6d5908043960ab4ff087dff902e841306826202a0819fc84502900a6e3fffea54f001f1120a4009fccabf042907860c027ffd961f97f5e55801f9418a111fc030133c409fa (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b151554 : NoSquares 151554 153602 := checkEncoded_sound choose 2048 151554 0x1f804a7942fff7f8c420ee062017fffc1e0f578482041343de85fc1840682822c48b21f208220a9571f50214bf83023823e3e53c92506840fe5c033023044a2983fc5c851026016452f0c43e7c4013392120467d81003a0e057ffff890fa806cf81423d207801a105213e10927eae3fff9093405503f1b606c1450a806800c470008b1f63a440011cba925381c85211f10623fff0fd1d48794415028bfe8206284fb4c28100291600c300130ffa868420d1880444223038ec0610fa64500d3f83f9a43e12410012d10d9fc7fbfe218494ffffa1e202896513050264174c075022d9829f1ca09f45ccb0812fc21fe7ff4844407ec9d130ff050084ff7c01ffe609c2246103fa12b1e003c4ffffde163c000378590234a3e8f0a5fcaaa3b1804406efaf020d5022218c624bfa083c7d10285c5ac84282403fea6004002a7929068808fff48aa0180542a5ff001f014007fcac2155091701f1fc115f5021fffc9fc5bf5c94531017fa489821f898041155f14980467fd407f8c0e87d82a0111c11a440d00f927fff81c0060023141e7e003c42e3e4620902cbbff82081341ddcdf41ebf8f8151f01926046ff1d14008c1f8bdf6222603510ab8c4857f87b1 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b153602 : NoSquares 153602 155650 := checkEncoded_sound choose 2048 153602 0x23508a8888d01b394036a2a8e0995c431001a012305003907fff87e5ff8476302a207545179204fd94205f880481e3f4c0448531c0f23e017f4351f4060a854107c8074080015aff85218f78ae1482c60f2e17d9e488b1a03d260a2c04bfe0d51f810428020f56827fc0800a3da0414bc10c06c40cd43131879048a17f825811324050ffe0f0ca0f89e40b425120bbff97f950220fc4e234f851fc91c52d1907126400fa7d01a412541509fc343541c60197e01b5140149620ca191d4bc81a4013fe7c546a0683e291c617840260020b401ffa6841534047e420e5063e0bc900a9b5f81300180bc0cbf90480cc9438a81d30c1884c84fb18a0140140fffa821230bc7fbfb047c7080c0d6200440f0486d4a12ba210c16cc0e388927e4422851d1e400111ff00ffff4d5ce5fe1a4482d168082013df8882e82f44427f60177fd0c83fff1231effff420021481cb1ffffc1a611a5095c546201f0fa2060007084387e5f071569001207e37c6b30c0d18a2940c1805140800e0264ff7c6504c463001f143fc25ff0eb4245103be4812f110f828eac3c07fe0a148aa9fe4244811c5783ad421a085705609ea870ffff82181662626857f (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b155650 : NoSquares 155650 157698 := checkEncoded_sound choose 2048 155650 0x210f3848f8047fffe2c284036241225c012c3c1f3ff2cf827c01c38915114fcb4225441920c2a13c5e41a6140a140401a0dfd9051fe3c81a45c35288fff180a5ffc0360c196296a408e218e011e7f10322c41001712860100d511f0081ac42a6991f4f3e04be58027ff13fe03b0280c650a38c221fe20179438a13df97f13f8c61878a13fffffe1fe7fc142406f9214c48e2201c12a20fc8f145411158804081f9f80c40d34047078f340cfc2cc9300a6ea045552d0817ff8fe0241fd09e1f121527e350808180ffff85f5843e9804702709086543940a02a07911805012182c1c488ffd2a4fffff3c7fd424006e68227f183f97c4c50d0100528057d5064417f2f026810145119e00fff9c0f1f13f1020f8ffe2ff241004c01dc20022aa5fee150aa150c8b41b0ca8ffaff130ff07886ac0a40927cc25900b301e29214a24bb6146204100610201fb9ffff004842a48087000d17e6202a7a305750b00f0a7e8172003be3fe019f08518304a31ffd40b22912824689410d2088e2259b0237c610c7c001128298fc461050546051e17ffc4de0027421f11d50807efc2111022601d04f095e3226cb888067ac02e27e81e0cc504a00ac78046 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b157698 : NoSquares 157698 159746 := checkEncoded_sound choose 2048 157698 0x48cf047c5f12a2fec540309538062e50514c7280043310050c713c3f0006444a5c00f49fc7870523849fc7ffc28888323fc0840283598f08628809091954a1d410c319420140121fcfc7df0401f523f0808c4cbdfe45440385051a50d228023050273ec84d7a9a324ff033dca3fce3f822005aae80305004f31fff07a47fc284800ffe0fabfc4a5c008f89029047e9bffe00648a101f2204450408864080fa0ee1f0917f07f5410909204fcd8c64a5d22878d8b9626bd4fe8587c8a32e5c0e4fc000348e915a007d4107e40fc7de1f940a1213fc7a7280023fff8b02f080044a910f7a5314508a00682d0579031ffff1fc054139923fc22298c0226f01fec9451604218f11498c028787ce04058051286f224c3018221fbdc21ee2041a160b056f3f1831801441fffe3fe20174321e81840d28b87ca3e18b01f920e91a042900008efef62b1788107fffff877a080907f5082800b7f802503ff5e2427161970470026508008965e890f8c2b224518f7ffd2482d0612c7e91cc7f409b4204442a0114f67e4403d985024028be1610c8f4223d2044e19f9404d8106084145fdf902c321349a0c0cff14a3f817e020a438004222c9ca04 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b159746 : NoSquares 159746 161794 := checkEncoded_sound choose 2048 159746 0x1f3c0378c42ca1467f42e10c4c0f12944490040a813c0f861c7421fcfc609515506059fd385e07b02a6822061fe060f059d9e806492bfe33ff5080097ffff00c408241fc8815887d26e141ffd0263f8c81d05c090caa231081b0132b9e1020d4011c0302a05fa311617c057c57ff7c14718924fe04e380d8ff85e54a054800813e3fdc10ffffffea09a80695210691284c6f80a928844a0f8812c07b2410ca0001ff3ede78a7f06018015f68ea3f342b3cb0160864357780487ecfc88ecc2100abff9c4fa9c4224faa0c608c617c40918a00481103258280027f07012e01c43fe0252030efffca922c440503c788a3c04ffe9a501f8282a0a5930f840a210f8c03f2862201a4d244e003ffff8c385f538c42be0c3d28905fcb60247f2100a780088a5090ae3f30b40231c1fffe328a32033beabfa00342d801eae3f21a855004a3fd0e31897c8ffff883ffffd5c109c8500447e40c502f8800ca8fd8008047c55101019db294fc2411ff28d018fa400430a221cfdfc023a20a3c8068287fc3f7f140a6517e1ffc62a3e29f063fff00fc141e0a08c29ef200087b260011820b0d95e118d01e0f4f14d3e01aa013fc85048c7fffffef421a853180462690802f83ffe2fa (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b161794 : NoSquares 161794 163842 := checkEncoded_sound choose 2048 161794 0x8704fef029478ffc41542d02281e7ffd203f837d807e80a0d502144c830bf2101ca342018a0860a82140010a1ab843fffe98132a00e1510207d47ff40b0014e1827ff00e3b4b10802a02100510c4887202630e44e99038858d6131c50c620fffe3004010d61fffe1be1e8e4146f9c40fe4f22141220d31941e003fe8846f34ac72823f8fe6291146a7fc80208c054ff92129620a621f800d2fc109f8238ffc8a0807f2bfc8f010f3f0089fb1406af243a05ff001e1858fff51d00098b00fd10bffffffc851f29a104aa0f96c61c590a40d5f888882010440002251feab2930102063f832ab009a88b89a893ca2a1453200cc1c075105020488c245e7e807195901f148404830288fc41025f800844d3c8ed30824c87e2225007b0fc427501c007ffc7ff8c14fe01ff2007b40072804077fa08320a2e5500f2f83c41fffb2122242c47040850320a3311c0820740ab03c8241e0554c12a8ff449e453ca01f4ffbfe17e7e48a38e907e30109f234b80d4181bf42a7c0015ffffd030003d01c8505213e5781300390035a201ff855128fd3a2819783e2800920fbff3b0941c318903c618590c4213b69fc48e280fc4019f89ff3fc8fe02603cd (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b163842 : NoSquares 163842 165890 := checkEncoded_sound choose 2048 163842 0xda9140256f0223482e7f3ffe61895146f80fc901c7140699f97ff27010013429e1050620f8d01440484afae4841c881a83c5a0089fdc72c48f1fc442a508404ec800007cfeff016127004ffc60a47c1e226143f039a3c121109b00ffffffffc4988007f46109c344ffdfe3c0201f88883c30e90bf194440319c570fff90828004b2000578a08841264469401690230890094de8a2460400fecd06e881f0be1bff9609e586404710e341360071bc451fe7e0fec520a148204b5000fd03fde7f7008f01212f14c2924460914c7f0330a02421f2047ea818018d3f0f85214922109fa08f83f8fe28625901043e14431fff8831f0000984237c610f15d39d1e30acc24ffb4020056044af0193a3ed1f4c105e03fd1c111ff10a1204bc94430b01e4a00d7e395c4c29e07151e9f044f05128df63fe91902a0b0906af0a0a853ff7f3e028bfffc0ffe8df802fca0d5f021211e2a19002204698a527cd4a0fc070187fc290a007e3040801660ad80948052201223a2864eb018ad10bf8838e04a013fe8112518bc691fcfe3419080c811362fc3c4c40c0a8424027e4428fd2041e43589c241517b4304a7f81ca8201e0f9fff70163d003f0a3f108 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b165890 : NoSquares 165890 167938 := checkEncoded_sound choose 2048 165890 0x103400b24ffcc01be8f8c8fde141a027b13fe45282a1f80748a21027e57fffff4853f8421116cf400c04923cf4801410ea00ffff12086a9102447ffc21563dffffff00148490a006009f8803f8098443b1d0888055091b480202008c144a702687ffffffa08d12628aff8012bc944efeacfe0504513c7f4b0029035180bff17f51ca3c1330220403f5042bf3c43c00076258a86f44bf04a14007ffe3208481cbe3e04d4020525f04d9ed023ffd1a218830432408e50271af80ca81461820b4d056389617e57c5790884be20c787865ce07f1d4350fcf83e8089441f1ff081fd4130c04f84296aa128813f004df0280486288013288cf19110485f6c0310523c24b42531c099fa8f403f00710a1141bf15c737f8940d8888468f60e99f8614efc804142106328010304fe1ffd2590210186b3fc802ef68a04fe40702b197ffce3c30e5c501fc08504171842bffc0939e880b318329100181a8f8843b103f7e24930228bff8055f06074142a04029c780b3f6e5029f30d47e1ffcc2118e43fffffcd27e813c7531450c03118a96f9e40ffa601fa192741062122d110109c4a09ec3a3100a7ff881142d181da00108148d549824cf7f06b000042811131f9 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b167938 : NoSquares 167938 169986 := checkEncoded_sound choose 2048 167938 0x7f3f5fe7440bebfe85f0c051217e5f0435a60e820100c3ff4331f4431c1197c405098a40a009c691307c904fd17f4c8200872107e51e1a002804abfe351e90132120f112003fffc7c2c6a001a8ff2c605837fd3521297ab87f0fffffecfc11f83ffe26c031fe79280880143ff7ea80041fe47e0cb1403950258829404ccc18c4014790905a6060384012d8fd4284297a3da8486469402007e2417fe3894a7805ff38407f845f2f3038e827607ffc50a404882403e3ffcf0a3fc0898fffff0a80514ba4fffa803ce886e3003501ff15816bf13e98200f4201ffc10c83b0923c680c052500bfa702a101a81e39e88c1143102b0f447f8ffff41906c14c0785e0a2d0fcb2fc24fff2803fe43010a38ffff113f920528e00080e47edfcec0913f107f680128c8865400481fff11107e10214f12002622394501889fe540b00e6e0b5e52104658731060fa00c06a3461d92d2871046809807a68069a409242801398028498ff020bf39505289c4472c401009f324a08c42017107e3e28f87fa093d00ff1e18aac30d58057fdc0f902525f87c58fd048f2d02eb03a117ff007447fe9442a07fff04100a91022410c9fbe0f1602120814230fe0244c3d0118131804b1ff (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b169986 : NoSquares 169986 172034 := checkEncoded_sound choose 2048 169986 0x3e80cbe0165024c45b2f6c0a2b07cb0e1a180f000a0202c9ac0f888c924268344bbe057238449303b45069180ae032ffc03a74843883ffe33fc1d40520288e502b8864bff8150420100041008d484190e703f15629ffff2a016cfd02e0678008df508089037c0d060414c78402624250693f882743e8fc402ff9ff887c598ad4092147cd11c1f1b81e120642456fe15053c1bc2c0cd5c2f0c1083ff0e0920c89140fd42c49fffc00e5c0298006090a49ffe3f0879fff085c4105e888b02403f5d1800907bffff8e12744a484fa8e558423ffff0207f84887df500214321810512a8507e3e1147200388c7ea3880540909d0012247d612c4c5209e2fff40814af80831cb813f1c8b51080ffc221039c7a33f9c402faea8268c2452118918818a9e70181065002abc9007942019084098a41c31be3b5c11f80162d1b58eff8263ffff942d0805a7815e184038d30c23141fe4f51332823fe0c08312004a05824c1f106584a1e042ffc20520e80b1f020dfccd1145fc81eb0ff68402e08b8a21e99105a210147fc9804283fff800d54252000625e23b1e1f1f8510e8884dee48a518055184180c007afe3e548ffd1561f1c02fffffff91f91c3470 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b172034 : NoSquares 172034 174082 := checkEncoded_sound choose 2048 172034 0x605610890432a30df0022a42a13fffc7907c841ec270263d0b98c288fd144aa106018024800007ff29d204d5ce100e17f098146a64054c0e210c0155e7e144c41404788078fe04f1e011400da838e19fffe63889012368b878f9d07fe2019e1432f15c58041827ffc24391d8002c2cbc4820a3841f47c4661408140481f2ef8813e1c4a04a760192443245a2025611f8849c7107f04100a5a00328278e29709d138066c63a1c44444c21c84cbff88238123898791942914c28a7f026206f82a7b033c07ff64847c60189414e10162184423f823c650454c3fc20740354020bf8e880e4bf8bf21254630408c30e14305702afee4311791fadc7206201405c8183e40828f0b600b7073c3b092044421110eda88237fe41ff9fe4223c908c7ff800029028041428c640183d21c232f8915a3f88447817d87fd13f80fffa04a88204122f704e00211b83fe004107fd21539a00089463fe4267023059824288bc628835207040e3fe3fc4e98724063fff0c12fc5041e2527441ded02428000ad3d221c180c50c6402c81d1426140d5102a060ffc00605a5f5304a5c010124b1c42c11038a1029c3fe5700c (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b174082 : NoSquares 174082 176130 := checkEncoded_sound choose 2048 174082 0x6ffe802310008cba0298d17ee180208c70b1ccbf4372fa604b320708ad789ffff88628145701c10ac0c0002a96077fe08024e81610857c5748c7f40440042c114040f410094f83fedd804844e255b8e803d34028a200e79045b9203fffe63e1a005f9830a8f00b06ae25187f441eff3503909110e09407c6018f880803d504da63c5850ab0a1211464109601f29182437ff1c20a9f409e7928c6424310904251e20d067f4843c0223f8297b602047cbe3185ff820483c5cbffe181df9058cc1a9f4163f1103823e985384bfcc6200450a052652017ffc0220b3027c53469090050fc68f3e3f0402f28013002c8a5db34587f04aa28f1c09ffffe2414004821e22c087ffe4df1c023021122d51c07b60fa29c170a0b2e00df141fa110d4967fd0c25fc602f57fff103f90116fc518ffffffc2897f0163c24a7f04fe0a04089fa019ca855fc4d08704c0d7f710208c711cfe0909ff06ba18580a388ff039c40554b68fc0314053f880d283fc6ffc4401ff1ab8348d003f3ffff00688482c79fc446a9098bffffea05292440241d11010ffc587f888ba83000aad2182608290f4044c8093ffffdfbffe50e314ff0384a3e844105fea903ffff57c409cc20b1e1180a5a21a421 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b176130 : NoSquares 176130 178178 := checkEncoded_sound choose 2048 176130 0x4b17e1feffffffc82090640a41fa2150804be1fffbc7a2587c44abfc8f345002066204e9fffffc5321877eb28113fe6081ff812e05b22404243b001a41454f18106bbc0000c3008c04011af63f51fc72145d44e8984abca17bf3a20acd40a0f05fff003c40d25d0a4437fffe24083167cf4038ea104d84840c21f8c018202665143bf08f40a2326110821421a81fe2ffe42fabe4e0215e2000c12d108fe005055fffe1209bffffe211421a50034c089347e0c214f033f01697fffc4806001d04044a7fff0a828507248320fef03faf89fc887c717ff21403f14a0003f51365d22613150281ff71ffe4467b240f8987f1ffff80b4c2287004408804591e44818b8525a1cb14e08c42040abe00810bf7909b182040d42339c920e5d122b2261f87cad10021014d0fc0c897f8ca64067ffc0425003441287e4270df200ae6a21824a7f23fc11f41015c2620715050e028c120211100cc1fe188941065f83180c7b0bc47e953e57c691fe9090f48b41bfe1887e7021ff931320c1e01fe004207e0a02028a420939323ca25287ffd9107c4680ff80499d08ffeac0e7f1fe4c9dc0463011da82ffe12865e08d5c47fc20f01fff2191f883a11118f90fe422ffe5117ffe8c88e244afe04 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b178178 : NoSquares 178178 180226 := checkEncoded_sound choose 2048 178178 0x8cc0dfbf8f9447c0b102a17ffa421411157fc42c403284ac1023e506880d31807ffe828811cee1a3136fc61ca01ca3f9f049283d7f19a048d01ff07ffff9323e013e83c0f0160418e050a02088bff2463c6bdfc30a0944877e8510fd7cb86cc29082cc3f0b3001220ef2823e908f458080145f021cb61faa1691fe821fc1fe7997ffff901ca7e0c000f482be02950a127f0cc702a38511f8516600081be403f87899fa0452de00448147c31a32d1a21f1c279fa7ca048a4f1410bffe0118a21303ffffcb20dd081ff840b3fb4067e805081cbc4c160d9e8bffe53993a1627a18005fe0518bc047e40160cc03c8228484431170f7fffec2a0818d0e3e9107ca034a00408c7fbfe049481380e891f18041ff62171281cd50800a0098c9bffc45055204e951978429f9202f3e283ff011f9404004081553fffffff2124404238fd19212892200b881e82890e98311653ff0be2110c32400a60446005e90c280ac07a2050fc02f888a977fffffbfe0421160314800e40ffffe014e7cc90bff070fe508632a1f3681fff47d87f889038080c408822604cc01280b8e03171ab9444382253d00fe964027ffffffc2768094c77dffff42f400ffe01fc46240a41ff8b0d4453410628323ffb02d81 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b180226 : NoSquares 180226 182274 := checkEncoded_sound choose 2048 180226 0x87a7ffc4547e12461fc07ca2081fecb2509ffe831a440621615fc08fd04e83033a550053c92829020014421d59d225909c0047e0f1d28943845f295531ffc086a11a1f3f8f847089425424b0081efe111010b82606ac960792881841f87008fc0ff9804658ff51e2608abe15ef1a269fff101c2a0cff82040a93097c618b946c123fe01c3a540442113dffe220847fcfcdd828c10be0448043207ffc7424120900454229020a4ae12387023d33203fe202f4151c8b98521e3807ffffd300184f3243f1202a3407a78d01014220417e2044e9b38100ff9a02b57830aa22a3027940b51a060059002031e998700080396d740088002aa03187ff8b2f9a4f865c11e302080478715f9a785fc4918a4174a0c9e087fff8c501fa8289818069ffc048a88a1cbe262415043fffd0322267f02f30020fff51f07e80813efc547ee6101305c013020a95014527fea44318fe0802bd21a10c73624a29a02049ffd1430241850290128044e2fc9f73014fffd98363f0863045fe108361053c0c305b03c18a006197ffc041c7708c7fffd10d0409300b819821ac48abc71c11087fe30847fc2c788354b2fffa1ea00441dbfff085ca040604120c22850 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b182274 : NoSquares 182274 184322 := checkEncoded_sound choose 2048 182274 0x4d7f1cfaec5c7400093194917e3424410027fd9907e4e5e808e22d8c0751884fe40bfffc420240103fbff19000ffc1f691ccb4e202da4ce180ff18bc16027f00926808fffd0a1c495100480a75072213fce41172804402109b57f002e1445003fffc2c7f3d90f0141978a17cc242538b8ea150915e039830043fe912a12c790f201fffe528412700ab085e87f7fb416504200fa87c706901684750c29808c24c814c88d300bda101fc0079e0532283fc032fe101907e5409cbe800155d904173f310983401cc6a825083ffff4202b80027fc644a2f9a3c5aa48bff8a02208ff16288a84fe9fd50bff8fff84242398fc00c2907110b40ff6808dfee08634889fc00405e430113fe19dc487f30016051fffc88c0910967c1903c752202550143c8c802416351a230f227ffff0c638069151d791481f357814aa85f07c785c540800ff97941705235f192f1e4243fc0d97ffff8195a01c62a0814c24800c6ffb8c80c4fff8184a245180263dfffe03ffa4987c6efc53b3e9f07100d5344003a800b06150445e3e642a0440aa344720a3b5027ffc281c406cc0220c3aa20c74204256f160a14c21f801503aa402020ff22e4bfe1109ca5fc72831fd0ffc7c0328901fe4824 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b184322 : NoSquares 184322 186370 := checkEncoded_sound choose 2048 184322 0x5413e920a16e42150c0f2dbfffff84040459c3210347f00c40833ffec01417932658fe048780f8ff0487100e4789a018f106ce08fc01500ab800944261078a09f4345ccc9f079fffef13c7d9200c252811191a7f88889ff9272cc24c428e7b0460a04b4405e45a019f81b7e397f014405952143ea27f2c111f0009087fe80fc08088e53ec03ff3441c216ffec0123f540a9902d002f00101bef10298ff83d3a687ffff2c30ecfffffa1ffe24013dd018ffffd27e1248a98920086c1fdfe5ffff8b640604f080e03fe16d080001ffe60786111930884124814448fc117a8a1214269dc1e9327fff8f982510109fffd03088197a8a049fff2245d9004b604700c80956480f4780107fc5e02312300fffff1c055e25402a198fff308cf1a12e11263f14486d4728e009e68127fa5005090b015e802a8d809620917fcc7e892005f1483c03e5d0fffc09f00520c2a101b2fcb86d020031a30ab8008205307ff8fe814890f3401f2051fe948c19525d54283e05405803dfc014c0237c9ffa01e0811047c11008c6ffea04c43800bffe12445e015e057e3fff020ea8a800c7e145f2350422450570c8b0f85020a7f8fe144509fd2e80234298bfc092c84b1e28014be0e31c515 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b186370 : NoSquares 186370 188418 := checkEncoded_sound choose 2048 186370 0xfe082b1063f38d048ab1ffffd43e42c16ea019b110602d003f82151d3918391f44879013ff0c144fffe1298b01a9ffd917fd0116103fffe548427f441e41a2e1060869000b03190504f3ac8908e20ffffe6823e3ec22e6cc4864090cf39110ac6382824811cd1a21cff914e8b1fff610640071521f04013fc334e850608702c84bf1054868108f8bf08f621bffd2041048dfe0808157fffc70be2188484fd30c3fff1c21efc282588082080cb01da86143f08ab3a3294c14f3a809401340dffe280800df3c2020a0cf40ffff3485e22a3f8223bd46254c00845101209c67fd889f1028bff82bfd18005077fa634499106b8880f0b00c631d01143fe33e5119d227f8154b509f810e45007effffff01744a4300f73b20180ff41038c18f8c089d081bfb14c7f7c8e17e7c87ab4b65a4720dffa3fa30857ee130ae240588400d04187fbc895227cd1101409c6e90c052ea902bd402042ffff820c824191d43206204816880d8eb41fc7f300e88131fe24ff61c41744901903d4463fc0f0ffbf161ef400322228849c1996018e820f0cfccb29fc7e9e25001907f4115b9e34087e5fc44b03fc17fa8a3ebd200d0141490c914c2023fffff9ffffc0c910c01003de6287c45013a1ffd1e12703f0 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b188418 : NoSquares 188418 190466 := checkEncoded_sound choose 2048 188418 0xc8040e1240033d02181385a65f04c9aa2b81c3805e8bfa3f138c00922069ce0fa5c147d0fffe880474806fe4902d2871fff0240c95697883f4ff02528d908f8014016b69d43e1f5be45a0427fe19ff14c404001064203ff5111a722198fc82d80c28c62484121fffffff19103922e184b2fc053fb014141fe3851f9ba212fe02cd801b1921092afc448024a80c6050ca5533433f82825e1211e24327f170c0c410a700fb9849b00ae1003e1c2533e030478b12f130aa24c77b90824b0870471ff883c87b852420207a0888048ff3f9fd7850016c33f1115050f47c1188a00838680c781a8e08e2f9a09c142a2347f016102dfffd203fe24f0fa80d0ffc0011fb2ad113397c06c85718548145c542253a014171e08c781121e21fcc284852128cb046a903842dbf4e6069e01d090fff8d08404c30270840f20b4f930d208a709385e067ef80462978490110dd01bfffffe0044ab416600142809120295128c885f8b01ec08642a26881e81fffff987a0a00c288e25c6808185846d081cff7fffeac8020009bf1fff4043cfe798814e90011ffc022163ffffc0966352ca3bc919fec0c2048710c7ff027209f8ca40f9d24f1741c84ca26d22b423fff800a84 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b190466 : NoSquares 190466 192514 := checkEncoded_sound choose 2048 190466 0x2c11ead794008b060c0a0d64838050c8482f1a746078da2c4038c4a7f42785942122a3ff8a091fc8a48365001194c93f8149829800ffe35313f0f00bb5ff04c83f38a23714f07f8d808921883e25e88274d4f90006ae1fffffef014000dffc820f7e08fca7f82e4448bc034e0148468fd47e54207f8d40b068080142040f8f191f110bc2a228411c38b4e38239601fefffff0839007bffffe5f0631ffc2076057c403ffff179a55048c218ffff1c5910f884927502280047123ffd38242c51bcb7c323d4168292febf905b144ffffffb878400a22002141450e03ffffff24a20cfefffea64888a0ffff01c02a941608087f8843a088ab598222c8541b78027fc0f44844651ff28e263cd422a2984065f15180f878c7f20513c8f01b02c51885a444e5c1e944e0149e32207140c3e104f32a64154200300fe502fffebfe26840432cd7202238810304f00aa987ffb0fcffa2a17a1c5e11e9c040fc01f0748c6109ae09ff1e48a3fffc07932468a029093fe704588b9125fc0c00ff978c74700404825c1f3ffffd28cff0246b00f55a3f22b82dde087ff91a7e07a087fff48400882ff623ffe3fc11863bfff1e3841220292224057103fa7027e083fffffc2e9658e10180e8ffffffa80340aac90c0e46090ebffd67e0110865 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b192514 : NoSquares 192514 194562 := checkEncoded_sound choose 2048 192514 0x844801e5e7f5463fa1f1143114ffc0a80f8511408282e8343a80dfa0222bc00119d1b500b40035031ffff7fc24408f881062217907ffd1f280281ec0246097c40f8482a40953806fe728060f14443c82ab8e613c7ffdfcc3ff913075234530607a2575dc3f08c84a3c1230a36bc6805647c643212001fc2ebe0c690409c558823ac184e107a680c01a2040e0aa221be9e1415a23e113e4222e3ca21481e8604391203265e01fc60abe221c890404221a06420fff02b2894000b7143e0a80913fffa2060161b0940820a18711151f00a450bfce18b8e5291bc83c3e114408482c9f10abf10a3f0e46ffbd140e19b0f902044c7e272a40843c1ffc558a0066849388981c610ff00e01fff11f181a2031240cca93405a645518fc217ff005c325028961147141220463c77ff2125fffa601402c3ff0a314870fe5127448e5100424105a3c4040811a0c22c2b0a4ff1c091ffff835500288128ff00856cbfda22f34ef0d051be26ffff918047910392085c4038063c1120d11a52447ffc18d01e1402106004f3a490a0ff2420280650a38c500839fbffc5f1e91f111ffff779800881401209880b8dc32ff118994525086422897107d1 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b194562 : NoSquares 194562 196610 := checkEncoded_sound choose 2048 194562 0xa51404a4bc4052dde2a8215e28c12401cffe047c50e4835d9a03de0021fe126c035003a8ff54120bff1291e808e61a2887f04424384ac3214061e918667124241bc0063d3453e005430200273c8c8865ff9f015f39045885008b50171521e940fb7c087a0063850a815837239470a84b8fc910e32a0e748067ffff0520050423c2a20a02accd083804142ffffa3b547c8f1b8173e826c03a57a25e87801424e8043e41fff221fe11aff480a087b27fffff894122883c7fc4416828ffff00ffc09111831f8063983fe1a3c351213a392c45583016e541a4007013e7d9403fff1d170e1070298845101621334437240194211224c00a904fe8790ffe5fd780320b1b9102218f8bf7fc737bcc04a078909ea0207802c07e1c8e820971f90910a5720077981c689ff8a0525c089a10023d18837fe54b008947ffe9838b47f800369052cf83c5ea880930644489520fc0280140015006416300a610667082d098c4100294ac3ffffd0a0fd5cc01062331172021011670e6c80a280fd950ff9a0044fc84211fcbfe005086902b100f1928b7fb88250913fc040188fdc0ea04328c9e1f80850571995209082894821503fec8262b103b7f (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b196610 : NoSquares 196610 198658 := checkEncoded_sound choose 2048 196610 0x2300905e33528337910504c36123f541e9c02cc019000c8398248d2847140691da3fde352402971fe08d210503fff4f01640b1efefe02f667f803488f4a42447cafac01583f90d04ec7fe4c2c4a388a4000cc09017a7ffc0a89010a037fffff490d4508804b18fffc249fffffe80be398a0107fe94c8a41d2b0319c11012a3cc994148c03107d7a060c089a43e457fff312f89c0fc703800aa436191185a42c7f213ff39aa0840ff1c00a1393ee02040b3f08c2411ff5efffc522824c816ab91ffc11b1ae00d41027fc84a02433e242f500406b528fffaaf0c06e821e41d0217000acb83f40f958c81c78223fffff0088812202fe431280c8843ea08840fffff9602c22c7820a3f28895f82a193580764828e3c0e78888329100800e291ec30803a82bfffc7a08c0a5c44866428093d08b182621fca02290ab821841382971a0127effc61d8b0e2808b146efbc84fdcd00cafffd1200f3d7bfe7ff0803463b685ff1c06f0bd0aaf798250019c00ff8f33c00025e23046e611ffc37f048509c44372e487e31ffb315e80440b1c053d800101642b3004822e55c462028e012f112fc050a087fff9fff905e2fc94c043f97fcade29fff848320fa3a098f909f8fe1ff0fe6e10fd2320015c0f38 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b198658 : NoSquares 198658 200706 := checkEncoded_sound choose 2048 198658 0x329088504488a4aede12061a02009fa1642ffa2061121fe78965fe0665ca0b448796242a1922c233fe044400720bf11123a18e3c308e2832879fff804503fe0e9f02870ea0900b682f40a31fffc545fed8bfc8a1f084821f403a9f07de2002290514500c9fcae47ff5c5a1a0f909a2aa600ffd5f914f1c50880a5a34da0510814760c1f9480a3f1e430160a4eff1a986280d41804212a310917da307804a7a4c9dfffc005838c0e0102a1a049011107ffffe36428a2455c2b4728129831e280cb4c9ac2c02f1fb3ffff7fc0a18090f05422966109ffff408204fe2be13c28a00d190a0108f121ffd010248fe5553c8105ffffd7fffffc20300a6128243e0391fc69878fb202624145019effc0989ea48fe0114832f540a5bfff024218c1ffb83000287c6dff0f3fff1e816891947c31a68203c04215c63f8884f8521fffd1880bf2a811fb010016e480d892504800a887f9890f88087e2c9092022844403ff1758f079f09ea1234c2712081fff08a34043fea40f00e9fffc1ffc210050186c27d9fff183188890aa93d8ca0547f8047a0819047f8808bf1629bc8f48a78793001324dff016711f83e33400481ac113f83ffcd24aa4d0ff219c30689fbfa048c8039fffb270e0133cbfe0 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b200706 : NoSquares 200706 202754 := checkEncoded_sound choose 2048 200706 0x1018863ca7e2ffd40a6fffffc028a019a60bf102a9ffa6097f104bffe04bf070e1c03ffc300094a5bcffffdffa16993d1781bec4811fb287fc80e000c5809032e802f480a9280a0b318453fc8a32a0065e0e98784bf49b07f8744912c9293ff63a84f8fff882d0994b000a0003cf1a0af008f1140010405c672a4402ffae1633f4803400a023fc82a746e3f8080ca847e4019111509ffffff6402411600697f883d7d47c4205e1e41a8446763c17f00270c053cf990246d11fe51c48b2237712291a118d8b2b90e1f50cc0e0224065fc82b34fe80ee805d80d1fe164510c6981003ecaa1d2123ff8004fc7e7ff448e20bf94542a4e054a223f85800ed05e0112046ae321c800a82d02142051202948f44106013811e999127fca47ffffff2822987a3c288c4032d81849147f13e52e043ea03ffff18806b410881828b04316620b02601effd027c93a07e719350a0d29d42041244e14c81f9603d804400a7d842cf903f1f0a9d03470c6da94cc3fc0c109817c0791ff010f4242023fa82a107f93ffffc147c421ff0692e328fc841a01c23800e71509288b01c7c61611055ba1276085d0466187f8c5010c7c38071f81fc9d01f63fee84101fed33f81a7a464ff2f144843ffff01 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b202754 : NoSquares 202754 204802 := checkEncoded_sound choose 2048 202754 0x40be40292f08a08ee2c52ad08a6c8892240094183ffffabe088454108088403a3fd9e014ff8e821850682e00d6308591a27cfff21785096002102bc8a052fff182b23910e507c417a0fc40013d5ab7fe043fe593f8b671344a70ea290a0299fffbffffe1444007e3107825e98a19031ac480fffe081003df7f978f7a82e31c05cb88a00a47e86e410439242c4855ffc8a800c1fffffe0634a1b2540b2150844004d407e8f80fec8c4a62001c0c240dfe09f8e056021a8309439f8801e087a8fe241004ffdfe101060403045382b14224cd928e3f09020d4762a8659107b2041e5f4ffe1f09828ca10fd92009e07fe3b22481410a884f1ee900f0287c0a1a1fd40161a3fe7e1251e040ffff869c2418a43faa23e143fffffe183c24725bfa6601610f8431102ba5e4090c42d8e2002382388c0e083f4200d0a690c3ade217e24145fe828a112f139478889f824244a61fc101874883e3110544b198fffc7c2050a8f2f5181481c108ffc790cc7a343ffff9e440c50e10d30e18bfffe4ba02a00748aff3f4047f0fdc0cc16090fffe2a0824198cffe18c40600ff1a05203d292a23010c45e1a05442079d0ae1387e597036c908404bfe0114328970728a1c37e286a3fc313 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b204802 : NoSquares 204802 206850 := checkEncoded_sound choose 2048 204802 0x1184045e51009eff85284a2104724a8e227dff0843fea686609fffff083872fe0524a0920300a4042ffc8404857f8be0aa241fc7de0f54080511ffc77fc04668a6103c70ffa3e905af001a7c4647c49e4fff001fc105401f7e2b49103dcc301145e33a08fc09810475098f1870e10d612130420025050c857a181c7ffff4a148011049fd4263603f18122741a7f1fe88a81a088c7fff80ffd2282c8ed3009d0ff8158857fa1184000b48940a3c28f16b2c096809392b0246985828541f001bf0f89e7e4ffc10a190a04083ea87d63cc4bf804598f093ff00527851c84fe3528ce087d2240a8438092234c74d012b010538f89dff9084b1a083f821f9882801280edf3432fe39467ffffe36a0a3d12ff3ff99688e1ff04fc13bf12420405c87c9d0a388883de4a436290a82b203e500c40c2b00082adac01c5797fffffe6f419c0613042f5811fff9aaa5e8b90c3f2080815040447f8d580141014a23c8fe4d03fff8c9170822061ffa70878f85030463fe103f7fe215440e7d9be01505c48dffc803e4b44579e609594d238940018a7804422005700c821feda120e23fff312051109dfc031090883ffffffff9205a1008115580bebfd808aad171216c7c484c84ffffff9020bfe139142f32 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b206850 : NoSquares 206850 208898 := checkEncoded_sound choose 2048 206850 0xe417ffc0946005b6ffe48fff7e6427fffc7fdfe888404067ebc78c1c7c00bd1e5181104a2234438fd01170c50ffdcf9403e3ffc84ffffff0a00f54b5cff848ff902e080623078a3c304240223d420fff3ea0103ff61fc108027ff520f18fff277ffca43d61b30e050f0044cf88fd023e44056813880a3cc1622a91ffffb8c9ca81fb94031018572150154f6087fa80f18851662b024015e26810987e3fffffd303ffe4025d0378944092ca1285d79a0ccb4423004918e378983fdc1304253a047ffffd00c71f1b4690787094fa01c1100039b0ac981f0fa85533ff800d04f0504e047d9080fe920484c7d0cbffff8f8229858100354088510216723f3cffc451fc44215ff81c9e44ae441fff8815e26f07001107ffc711f1124222f8100c7224c10c80fe5fcb1b804078c680be600f4037c61e1e80360901bf9940201a19a028c83c5782824492422861548792c504480ec4248e8008623f4a428c8c9c449e5044f1448009460e4168fc424cae3d3020b810a22001ff9428f1001d943f1e7810048500160c6247ffff4c24e3ff7c147102b7c608882391662884242c4267f1885061bdea022ffb8689ff0231806390bfe08a39901fb68f130801026f13f080603880059fe1026 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b208898 : NoSquares 208898 210946 := checkEncoded_sound choose 2048 208898 0x161d81a7aae8a9282619c5fe6281103e0188e04070ca7c76811d41e805c0270215e2906b423f4623b8dff0943057ffea8dff082806594f4ff084f2038e97fc3fe23ffe10a0908630388a8280078485420cffffe310503c85a89172174940da2ce31e057898507b18c214c7a02003ffeca7c9fc6840214c7fe1a9e9a403fcce2182214444228fff1118401cd0a982e54082f413ceac03d846f11047c1173c4678ff80e1bfffeff85401d023c7344c3ff980c5c2cb04f45f0be0f004f94707d283087ff07ff222cc7c0072a058891bfc61342c447c4fffff8c4382917080cc00ff98134e2114050aa120fec754017607cfd27ffffe129ff8090882e09ff63001412101fff0fa98c82f1fffffca084e0287fc0d8fc051a3e14f08bfda81b608a1a1c576300b40647205f1ae2e43fca35300941fe27f07fd67f0a20211025e181f19782307e8a084b1affc3cc282f0162fffa3c7f87f01e0bffdfff805c02a02682a1e4162110ea806184042136965441241f81052c4a2839fcae0aa49a3c2cd0009ff20032d046209f4b01c00b001dfffc83f0822c57fd07fbf2c28c7ff245480637a80a19390f92c1051c5c88038640c7e0a0c1292a174805081ffa8058fc02988833e1c1887d4229f3fd80523624f01 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b210946 : NoSquares 210946 212994 := checkEncoded_sound choose 2048 210946 0x97a6847e910a2e21fc81fe95786f4d3fa11e9ff28429820407fc547ee0441820a1e125fd03fa008e04b2200a328ffb001409141fe3123e24901e23004f7dfffffec645900fc7ff854d104e1ffc199400720058527f0623ff862d2865f100c54a94541c823f4b8b0feffe203140b0ffc144604e8204142ffe2442c26110dfe6720240de4f89e105001fe7f14268f251fc4a863e0c5e0457fffe769809b090939c7a7c6602058700515c748136ac23e016b005b2e01a9e67a7ffffa000fd054281ff327c1e78547fc87cc7c22820ee2085d40403fffb2cc02aec829c22e5c8cb810083115403002e10400c7fffe140e1c0622ec60794e17118fc3efcffd202807e15e000c34071944c24078a8177ffffc2230105ecac187fc4252171010ff9148a1872048a24d2127e4088a62080ac417f6012e02a79e2a8100160d0047f6c3825c20132fff77fe1011f0219ff8ffd128c031c42a857086cc2c4447fd0feac1c08114c065fe8225cfa183fed171487f474542c0599120c78403f0a007c6013de2171ffe222b1f894641f9fc10c880f4030c002a0208bd5803fff33f801b8a47c098d48148010c7e903f90017d025bc8a97ffd2504a0110abd90611200ea87fee9008030dffff0f20f8a (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b212994 : NoSquares 212994 215042 := checkEncoded_sound choose 2048 212994 0x70805eaae101968632518c21ffc828c6826f08f391f01c90ffe26fe701cdf82840a1321f4009610d9027fe8097fe242a122a3c9c298ac2779e14a0ab063fe69ba51780ff82b1fffc08820406321231804e10484f8d0880be31289fe9fc48fe006b04fe3001ab7050047f1b812f23863fffffea231883ff1a0128f8a04083206247c00fe490588063ca1585f02a508d5248014828d900a441f28829aa0008840a35787800bfe0489027fc5621f89fbd9a1f00a23f0cfefc4a7fffd3002e003c84007a4c81c700cdc4aa503fcc2027f3321ffa1060a42664d427844055cc049ff80464937e5108c57ffffffc6da0090f0a501807b8380402824485011f882c168e90e06512e20653d22e015227ffff019f895f1409040c41ff110c869412d04540dfbf1f992271401ffea037a250f8afc20172506137021211fffff805983fc52187fc604e35472800408808040fe3e8123f28590055c283d0a638a0e3f13d3fff8e524a9a9f390fffc0520083e980fe9b8a2c9fe4910c48806c95089b9089e90fc3fa026641961c980906050ec05013642869d29143008158c001098803e47805014303fe608bff2540fc8960fffe8341814a0b0a2133c0396f95ecf42422a (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b215042 : NoSquares 215042 217090 := checkEncoded_sound choose 2048 215042 0x3d84a1108f5020209f187081849147bffe40c688473222c2484512079a557e27ffff9a8121214fe2447693fc280be85104b1b04124a47f658411018813c241913fff03b848814ffec783e27a0402e180862bc08d02883d69006b5101149f3d941d3fc4003f0c19ced2c8807ffffff9329c4a5a0a428a82402e788bf820c8411113084632183042022ff508092b0548b1247fdc3ffff34205c07f121a85940922fe02f48c28c7e11aa04043968a27de2048c207c65e3053f607e655e84848e7b1c46058a4601d28045aa7f81ff05090700818834fe0c8a0aa3fffffc88c20238d05b407fca119079540823488821e1323fd32800f1f2c8e83120040b43058ff91110499844221ef4039f9ed089a100a205401f888d608c70409420c22041220f0e4e18c7fc36380850bf92c8cb6698594509604e880cfd046c9f841f83e42a45584fdfce02434418c81941721922021547016201fc9f87fe3f7cf82af851b6ffffc430840bcc3e60fe071f2b85401100e40421e63402861121f167e23053e4d7ff9e023d2c41fffe2b44a7a025025008bea03f0683f8c8360502548c81fa26d03ffffff18062c1357f00c42031605f07e7b194a127c142024de487002f7 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b217090 : NoSquares 217090 219138 := checkEncoded_sound choose 2048 217090 0x706a240e1f931bc5202143c0884020141d414f881ffd2c02bdc044118fe028f88a4f398fe18450250242c4507fffffe404004406abf04042a1efe420e82504f18107d25800924bff811208844b113fff1e91485b88b12238da61fe00ff89f12154787ffc203f381288ff9e122088229ffffffc0fea5f82595049f620f70815002814a242c65c7fe08807fea64d51423848350a4f00a0000056307c6018914de281fe10297891a601e34609404298bfd2880107fa414c01089148230f015086ecf901a08f3cffffd485e3309ffe3e604281fffc8371bfe1ac01032d02fffff0820243ab1d10fe1a3f8607fffde3f4a7f909449087f97ff223f881fa16148f80462e969dd2128b1ff47f3e13e18845200900805303ffc1fff267c7029939ffc2f856158a11bffb7fc60e34a49644bf67fe064038a103568011c219050a29a403bfae4c0a082f447ffffff0d39560082024010c726cb857f92a058a034887fc2605120d7f028903884018c5b40bc72f941c7c5134f8487478a011fa05f188f66840840a6059001330822090d110d094023cb4829263c26fa4e09479ffff0fff12588847ef86470000350507fa894328c117a50e8f1033fc6500fe9423197831fb241103f5f7e08c6241 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b219138 : NoSquares 219138 221186 := checkEncoded_sound choose 2048 219138 0x21088643f31f02a9ff1047f8ea2d628187fffe7fcb8909e341f8089796383fcffa0b0605403e90a50a17fc0148e390f38413ffff008c7e9442604b7e02284558067b87f869281201c7ffe04f1c09fc4680cff81fc52181584fffe0a34ff441bfff8082786b2dffe40701291ffa0e1fff802505ff014c122a430f9587fdfe160000697f832a62f802851a8a4a1d1e3fffc3fffffe1a4109425224280fe36c109408320b8b21ff4211fe585181fdf07082f8909010c1c25f2f3c0a8a9040b1f053fc7d8c15143a700c4bc565fe0c4403ca3e0100ffffff89e4ae03924088ffc590082940b30000a3404080a3a2be60464ffbc4c5e607fffe0c00560b8101c4632c031ff34ce2a834281c10258a1369ffff80a040844a8a222082a9bc7289e18ff93800a4006d421c87beff48225e103e8078f80356fffbf150e418206b41a0401510c208ffc0be25a44647a2082b870600c3c882ffff8bf525c78484e1563fff20a7afffffe007c818e1161124f428e3fe688082f0bb004f4a886ffc92041622ca925428381072f0fe08b80cfff0631a0affd0888851ff1021d434881fe63ee2c53e8011802032b04e009b9eb22ffd21114fff4347e19240175a841887dfe09271f0465042fb2fe01fcffdc2f8ea1108c7e33816610 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b221186 : NoSquares 221186 223234 := checkEncoded_sound choose 2048 221186 0x1a78ff83ffffe23fe370a5f00802a09003ff44effc082440df42bc7fcca26f06548e021005051f8079ff411ffcaf902001530a34120c0aa1269100a2410552e088e1fa8ffe1a259a479f8020222201f1b900710ffe2c235004588712a03008617fe67e0a9aa2018c8190e478f060059700fffff10c080a86027f3407fff52786ff844870309145faf04b1c7412028b0a7641114778cbd000a14720540819e4397fe0cdf725ffffffc21017820702a5a44473f3ff058e13213f885084e97026263c540f8c0fffff20837bffff1de00c81e2041e87d2009fffd3140144c4411a1a70cd08a006002a15107fc4bff0048660c0233419080914ffffb88e00c0abe815860a41b27fa630087aa61fff8d238898c02810a630f2ecc10046217fffff88c48b2110cf038ff897fc958a31958680282b828031e723f0c14f1ff288301fdecd0e51fc60faa2821043fe6151f4047c219706349848a21890902460402207d750a09189e0a5221dffa783c87087c389260462801930ffe3fa3869e01285a0c2419419edfe0700c312997ad00e34025414408701f911069f18709118b781fffe0020006500f449e08ff280a51c6531261f4e8af23fd83ffffe1707fc4dd41bfe23f064ffffffc09021a4f0 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b223234 : NoSquares 223234 225282 := checkEncoded_sound choose 2048 223234 0x27187f54020441ffc103bfffcc50cdc085fc02c50055f09880c504a07ffc26a7f68fe9304306dfffef02413e3fd8efe0878023c6127ff8d01a0779fbaa18f27f0302e17ffffb1f0847fffa84572400fffff20af007908c7f20d4c40c905ffe240e27e04b8226c084024f04d2fc0300e1f409b1905ffc4fcf9ea088ff971bfa31d04a7e1ffff1804dff4908fc83ffe1561018f83ff96fe07fd183663fe20ea14354203814ac4a4709529ff013ff040843e090f2388c44095402c0a18093c760bd104ca8715428050fe2047fffff861a205f1fd05450e65058c4006280fe0ab010315e1a06157c803400491281311fffc15a233e204a21f1243d91501faf1043015806c421dffd5f84719b0450551011fc219ecf2412063f0087c20068e58207208a42f4103010f24a7c3e981f29c5f0200f8054c04fffff9cfc47ffff8c0378649f208bc580c662cc105023c80a8210fc05812240449068d23d01aa2c27e1f31c0a18c12c20808183117f850fffbc028287e2a83fc6495140d4ff2f0521244901ffff921bfffe780181ff8d5581ffd2216440fc114d9004a0070942d83ef1fa50cb008ff87070803c81003b8204a006de83c249388239effffea80070400cb431270dcd5807110a202ca43218 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b225282 : NoSquares 225282 227330 := checkEncoded_sound choose 2048 225282 0xfffeab000b7fff88523fa81fffece10f8120bffd811209941c7947084430c6954f41530238e018f3d81900a00104160a5df388230a571d811f01ed350138390a1fa780500231c21be60217fffc131ffa818014b10445ffc61fa09a24aa012946000031120324714251f07e32c28a0fe60118ca8171107f900a333da09180bfe37febff004207e27828f41005ffc4ba4090a020bfee3e2278c814243ffff89e921ff020ffe0ffb7d800974d0a648b102bd04e9e7ffffffe43fffe32ac914210302afffe010112785e0eb420b7fff0212470c82ce1e4460786019200e00a6147d38458f2047e87734e2854808803405fec4119f015ad013f3885e7ff42100d92f0a31e072910801cc27ca652212220001a4814a8ce01463a8ffffea782a302f7440c0527ea81e33ff1407fd02c013010a0fffcf1c6383f8d07ffdd1482012c6911fe71a26bf321008fe7fffffff00552a0910d8400f40541649400cd8cc5ff0ad0013023c42020217fed15ffff3cfe00881fe3158f48950a8184138109e718f07f102a010900fffff804428a5ea09643915e193811973d044a0081ea09e102d201f96c9fff897fffffe206bfc7f264c8289787ff84805d3fffffa031fa44187ffe15f401304f0fa03320f901ffffc6884329068c (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b227330 : NoSquares 227330 229378 := checkEncoded_sound choose 2048 227330 0xfaba80010e7ff811bed180116a28260c7caa25c7fffff78263ffe08a203f9af43c280f0024408c883fff4f87c6c4ea18c327895d94527962801c9081cfeb600040ff887ffffffff8294a2421e3fe32237fffa841fe1012649002d41925c620860144d18f23fffff1b863c08964006f07fa045221fc58d20b211eff8d48d1a4490528942fc7e020a14b0b4481031981c448c92a8012f807ff4921ffc00857ff0c84317d12897e2011c02fe21780485489e08635ac114505005fe0a4620ffff4fffc41f8c273089cac09b8ffc02f30109a1da7fc6262064d086321ac591fffff02346410dff580193806014a0b606088980240dff269105e0261741193104409c30f2fe580b4e1079e40c508c7fffe0a143a9a9414a4160024124052141fe08858fd02f4e7d1920fbffffff8ab8410887e481f184e1c607a6951ff340d7fc7ffc0200b43321020cf8a1fa65bc9e3a080315587192202e408a024108d04c6212306670107c353ffea3c33101854405027bffffffc11b25003f05f15926880e10156903e02708823fffffe1a9104a9c5c3eac30f881fff700465fffffe011117da790226c8c5c20007a441feaa7ff80e4654022c0925ff090640f657f857fc21c10311f140105e9d8147fe01a818cae60f1 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b229378 : NoSquares 229378 231426 := checkEncoded_sound choose 2048 229378 0x644835f81318804436370a7cbf00ac101e9ff86181fffa840c9c213d00ffff8ccaf0116b85e3800121422f903ac0a0c77e2ff005a47f829207ffffc40e59f413fff93144d581ee7e50de39efbfe2804a20ffe450a3c4a0884bffa00207fea3b210fe87058d0487fc1fff209e4c4540fed1210163d40c803dfff03fff0a648250f02fc13ff800d9f6a8bf8f2207e1080272804ae03ffffffc41ff3ec2828dff92900a2438f0fe021905ff90d0ca3e462103fff95143025cfc0420a5ae01e00667a8f7e45153f1fe0c5021e22416ee2a8426d5f60510209230b08e3dc9434112380c884081fc7ffff83fb3643fffd03bf317c24906d45fffa8fe1c6483c8fc781b020606fd3203c822eb43492201843883da92affbf821498424ca053f4103512e22892007ffa10e03e1c0223805e4b7822028202ff04483e032ffff01690bc1cd1ff903f88d3ffc0af903c507fce120348d83341d0488a05d342f9010887f05b1fc1f9604e9ff05fffa92023813c1ffffc27c445611c842a254637fffe2209123680140c2f7fff53fff009421ffc090040144d03c183e9fffebfb219ff92ff0184165c587ffe33f9507f685420218814587e082fc68213929064379004845f180ffb100ff1407fffc7fc418e508736165f8285f390012b1208f481e042b048d (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b231426 : NoSquares 231426 233474 := checkEncoded_sound choose 2048 231426 0x38ffce1fe710862887ffe3f8081812786310a430c83685c350680fe8cbf1053888803ec59065a0efa3f0869d24be22414031056c006890533e0fffb120e1078ff8ff2198f015208fd324284c2408a71ff829285f8505008ff16181e003e081bfe411f4430478c700f2c8216e0d8408e1a8e202f8ff1842a299700c130a01e0c00b03c842cb59ff02300d9e289e64b18401fe07fffa44a80fefffb4f207c0440530fffffa0a014c08341684313608ca10071fff2f8ffee211fd078428d96261e4451defc89c424c9d6818018018c0ff2541fc1f91288302417ffffffe2e1a62424be1e88c0897d434218864a70132006107c7e2c08158641a7aae9425cb7ff8ffffbc1031fff8280544b087d4007fbd06fb805fffff937f981eda10ffffff54403082502de2798e90e09c826553ff11fb850cf8a393002a08821ffe240ab0ffff874d01f7fe4f0432043fc132f80b40079808b813fffe120da0ffc59b082b16505f06e02c47004901f1002e00d413e920d8c7f02a6c02028a1a7c0422207fa012502cbf845ff97f007e87f341fcc8d1523ec14121f3f3d1a520207c2f82c214fe02d95fff7c3012e21478fff6c1030721e090cbc7f813ac0442270222104e201c8180ace44b1c63fffffb0c682a3c03012 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b233474 : NoSquares 233474 235522 := checkEncoded_sound choose 2048 233474 0x1f4f3c207e106c0aca204f027fff1813a616ff2782abaa80a4030018062e43695640c148fe2e67f00032843aa2fd82fd408c9084103803fffd889f8c1219bc8c40000ad7c409f9412925711f8d4601a528097fd8b2c8a63751f8408de28031ffff80342a3851a00251ef4fda903f194283f032045f98bfffc04490a84e3ffff004c3fffffe1d2240ff82dc2724a682a3a7c3c8100586540a981fe983fffff894b486f7f2054b922c4134601b764224f42080c0898c090153f10167b4268fea51014fee25d05b7d07843cae801f8084440fe03ff02c047fffffe8144c14b8902300a395e7ff3cf9647e84447c0007a31a88b803fffc40c4004427e9895d00243f51d54823541fe3d82a003ff961fd8d3c403001d114007ea084773ff43fffffe914d71485d1e4484f05533ffffc83f880607fffffc2f00805268a18affa0102a9afc240065c2660a08a03fd180e30f8045fff219fe82384a8062050d7fffb213001f890ae3785007ffffe1180260c8409c7c84bd8bd1fff4e00ae941e68130852681d466bd0c3e283149015278128a03e247e42486905e63f84355ca1fff828069858be405e146afc0488015f90c742086a34de27121a41ffffed0fafe007f0079824151ffc1f2e040013b00d5d603228848 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b235522 : NoSquares 235522 237570 := checkEncoded_sound choose 2048 235522 0x1c9fb803bfe301620a7f001a0f7c34c506bfc3ff2ef0bc4e80c588a412a03f0a9e0207a37eff1110244014353bfff0a9282c2f03fe7f88107fff907d8204fe425e33403fc818df42400102356fcfcff09c48184317ffe2b21550f024f97f08b64053308ff9121880a32c4c640c20977ff8118889ff963fffe0801683f30021500b8fe6e4b3ba863fe37f9a920bfe2ffa8fc09820487fd5101f9c140a034fc8117ffde151ea122c6ff96ae3a1881e72811109a8030c5c5ff8302915965ffee142ffc56388233d28519058027fabf0c2a8059100805c1c08088858611fe159811e1ed1e81546960cc0783048d30400098183b261c7887fffd04fd011ffff6e4202011abf476903ff914c18a601ff9428a8365f8942c20e035625c229e2370a0ebfdc48bffa850803bf8f21308240512c4f09808a82b063791ffff82504855500aa001f32cfffd080c50420bffffc4467e3f87fffd880167691e2d49039315ffe41104623c08300bffe6d4542007ffa8c445006085a795ff803d69ff86a47a50100c413f46847c1707a858af31fc02fc00c112833ebbf62012d0cbafffffe06a123c9c32d3026990504289fc7af9902042c71d9c48e02a24fff890c1d2127f3fac0864538000484df1ffffc1c63d2091efff23f50502879860fffe98 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b237570 : NoSquares 237570 239618 := checkEncoded_sound choose 2048 237570 0x30f9a28050bfff7fffc4c01f810c7fffc95bff31036de14144510a986a00183fe2e3c62153950a17e444438c240ffc49fc203a9c802344220261f029e2187c24a04b0c787e17b0fa042643ebf14e89100a0a137e1c4644857d8401042a158ffec1cc601b2042883ca83110cb8461ffec80272a3be2e488fc14f187840817da07ebf9c90c4035fd822303ffc1810b505026f9ff202693444125e580c1822051df2204c11fe10e2fff0023e881a543ff8fff6802c08e0d1293ffb8c47c1ffd3938464e17cfffffffff819304229143ff8f0fff254090845f041028e6affa11a0a87a048119fd1d82720bf67ffafff83a100b8211c81896017f0f88d427f27466ea080c9817f80910a4007ff49b0500612fc5b0a4ce411ffdf280db9ac108a4da105e0017180141fc4a39e61071f2425fff92012147609851593c90ad0be121ecf9c016044f8ff470dffffc0013a0fffff1a083fa1b280f1ca242444f88491f89497d03d1903fc2801ec1fd182994207ffffffde140da044f84a24364942d4900021924c6cf00e446d4301820a42a323897fe5a10887f1184a479ae1fe13f7f1fe02a7ffff99ffc07f942372423e1625105fdbfffcc0f34201ffefe04be08c07fc820000d0a61783a593644b8c2df3a1e3ed0cc2400b2822ae (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b239618 : NoSquares 239618 241666 := checkEncoded_sound choose 2048 239618 0x1f800cf3fffffffafe74fa0b63010e82f0ffe49330238d4018078affff099260f20789b1ae0b147e17f4098111381aa4c3fb58008131c0956028e2631fe5008222c07c940c4604c40140a7c585a084a9423f2787f160be8a482f85ff96afffc040007bffa150b0bed00efa200919000ad3f0331f7ed4c579ea0808f79fe61440c4a028c402401381f8d0a42212d2fcfff982914f0d88454fcbfe105a0ac2208d808c41fe7fbf161ab080f244009cfdf11c0184611e49bfc4ffe57fa2382120fe051209a20fa40c18234ffff60cbce1a2048ff19a24049fe0023407fffffe9b410e41620a47ffff47f82a10f82f0a32c48838c620d2209f200a40842581a18c60482fa140ffe8fac40c030683a6500a1a82098f00c5fe707ffed4219f421b0149fffff209cb341e9ff80401ff5246ea88207835c90285114371190914c6c8a360140ffd0ff0087fffff952224be9001ef12620a47cb31bffc40445786aa18014fceffb0ab14413c42ffff9583f214ccc412c6017fd7116040d3fff07ffa4a17b078c2f1fffff880748fbfc13ffa11e088c6bf8f1b02150cd7212c83ffffff0ebe807f8fe003d0afffed1043f881a8005bbfffffff38121914f9e58d7de658e123fffffce600e16903ef87c8249181c4418200307b5bfe134ed0a13289f1d5c3d087a4 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b241666 : NoSquares 241666 243714 := checkEncoded_sound choose 2048 241666 0x2329d23f027f36e111486f8941fe35029618d401fd56202bffc07920fff40c83ff00651bfffffe1804bf2c86be3e806054bcc40cffc9287fba8af1f8919b2804819800ffb80181183ffe13108087343489d20945146ac08e09f9cc90557c14fe3fffff24393cff7f942d706283ffffff984238fc4e38e90200821ad840112197ff1412002afc5b1f311002bff1301601fc541821ffff89f4157aa2083418e28530c9048b1a80912615214009bc488f0f9062147ec9101c3ff9798fe25001f689f440e43025ef883540291ffffe003f223fffa0fff301e1128232c21986001d13f8969aa0880699e19be68fc3944c5fba506f8214109fa81104fe26ffe8507fffac13f10274d109fff045f540fff0405c485a10348215701b790485426205a83e8506ffc0f4d61abfe0d0208990aca2193911fd3312c6884c09620115002fffc1ed9ef87a44083ff870c1fbf83e3107ec161ffc047a9fc80403fffff44fcff2d102dc83fc2dd8d04c43c7fecb22285ff30a0590504a03a01c582a3f83fffffc7fd3a130e7fcc6fc49447801ffbf00e9c81ff8bcc04f04863effff6690011107fff01168140f91970a291d060fc21963413c67024a22a040458154c8e92fa1fe170a1fe9f2805054e423f820470125e051d14a20dfff210f89ec53191058817 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b243714 : NoSquares 243714 245762 := checkEncoded_sound choose 2048 243714 0x3e08fc5e0e06154a4e2c441e92c544097ffa4193ffcc3fc45005809240a800c0c1809c6101ac350a0b57be1194240810a81082483ffe11807d9f861f8f035c1099042dc2ffc0b035fc7fe0030524f87aaa90014c146267fffc13ce7ffe2557182f054145787e401fff300fff05083ffff840e34850523ff200bfb70d8c282180bfc4c23ffe7842218261083196069fc04fff850d829040c083d5233a4174effffce8260785ce053f123ffe1012fea83fef824f07e84a3fe1bf94904a87a04a9f51a9080097a21fbc84c4bfc0b4e048c02418658234c64c540ffd822238c28e80a63c2fd508e143c60266988425065c848328b416235702600082807ff2a01060fa30102af14003ffff21f98d22b09885e35fffffc951f010c115620008880a2057e089d214afffff18930d114216d90318807a714a6488c00184a5fbffffd1053281ffeb3e0402241e0907c44a20b87c69fff45f1208621fe0e4f881cc941887e0256ac791ff9fdff81821cb71ffefc07ff8fea87c410ffffffc0fff80b1cffe3c585ff0122e38092057f2bfc1cc20901a25fffd2094e050034f800099ea207f17f7e2e16a0822fff12f471d17e00b2071fa90e044c221ff9610412458c353d04837d4a908094037405e82900de4d87e0868 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b245762 : NoSquares 245762 247810 := checkEncoded_sound choose 2048 245762 0x61571390808541bffe3e8863a028904d2b0ffeea8227efffe1fe320323340c01de38ab3f01523e24d10055eb1ed1dea1700a71860509c1ffffc87d460281233c416fe4a0a200a835087933ff851fcffffda1d1f98242fe098040c21ffc8bbfff05448f1446c064c60ca29a3f93840424e3e389cff5067cb4010c01904bf062504920099ee27f9682ac21fe6312230271001fff008407c890dfe47a8f8d9c8c581ee3ffe85684a1b79f808d3000f3047f9060dabfc628a9107ffffff1c86708c3f9442ab105537f0810cd7022509c2be3c3ffe0006821128c0426918220a350ce108010ffcbd009f2bf43304470217921e81ff0fff49687fffffc4914ea14cfc018e82c9fe10f8e010e47fce7ff803140fe1207c00b8ffe29287f2bf15d8c066831b06409f4ac153f10809421381ffc7406002cd28260415c0d284677f650fa72bf87e180fd5fffc1fe24e089fc02e7103250a7fa5c3ffb0f04960e23009fb17a2091e804b2092ef00bec8fea45904f0c4650463fa5428137fe0818f067ee01025a099e20680c218c8ff435c8b0548314220f0e51ffc03c409a10611fffd4ffa3813810f4711fc4a82262280250944de890660dfffc6865d1202078942851a0fc68207fff805428e2905317282118ffffc03ff1a8024 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b247810 : NoSquares 247810 249858 := checkEncoded_sound choose 2048 247810 0xc010c8ca7c188b0a205a180e81ff0ca23cbfe61800591823fe02d3ca40898ff8e587ac841f31fffe81658a0fffc922c76021c04bf628e201f8285043ffffcea05c98203c7c9fbc7027fe2f2e160e8631e71a4521f1042d4666ffffa087e0e14f86c0808a885f901bff8f20b0801a5a49ff001407fe3f429a47fffd8e49fff03290ae30a31c1378d1088091bfffffff83b0267b1ff460affc007f037fff7fffffc5a9f00418c30aa5604bc184fe04bc06c8b513b888c124287e9bff5040f3037fff800900f8879380163f80452a824e189ff9a38f17d424566af951ac8c3fe0028f8256404222fdfc4fff61b1a0a8f032408ab14e20ffcb42c1433008ff111150fffc98a167c9bd443ffffff482c081260409b83210041b2ff4c0426a1ff2e9042027c1631843f4c01323cb2d00d7f0d8e404c443ffe1bfff001ca19811caa1c1861f103cd5e51307c45efebca18ff886131f4e10480e2bfea187fffffcb2807e0088463ffffc61522683e48592ca6690fff841a39520140784041e9359805546412067f502881cfffff0144ffdc216640d39fffffff25478f88fffe07c23807a41f70791e5c69121f8629c501ffffce3f05010a0d4a4529c50cf404202a304840f46b82c7f281281a6ef9f89ff1841054dfbc8f83fff8e643020c0bf0d3a2001fffe61215861ffffa30 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b249858 : NoSquares 249858 251906 := checkEncoded_sound choose 2048 249858 0x6054c80c400b429ffc72404914022048c7f8f0200bf4c1cf630021075ffb84130fd235962c34471e40c08227b0ff2506824401447ff32289e91ff1d171010905fe372002f90053fe10ff8524150bcffc01fffffc490ab0fc1184ffc653b7f2282df287fffe100a0e0241e462933f080b434c7f413ff3fdf19151e434c403af09082d2008a0312b1258538641fe101281f3f1880641ea029fc412fdff3d049e815fc5f05ff500230c7f4f4007fca4da6a1261e0c12ab3ffe8fffffc84e3206a91c01cc7c5091247ff840cb00882c008e98c34481e283c8fe037f87e2953c0224123c0462ea7e3fffffff0848221240740871689039d550058085a0b8f11fc01316c5fe200415051ffffffd852082b9c978ffae8fffff07ea9f91c2094802f5878200e95fffff698df2ffc37064fffffff6228c3ffffff8b20227fff1603ec69ff88388009610a13467fbff30345194209fc1219009e03ee8023c40d4a93ff810a0a530003941fa006ac0a204410365018b201843a41f11628fa523fc1fff8033aa9597e0c004104a1a7c032fd0831141227de3e00703e3a024841051befa204c640a058405e102ffe007fab2780a13c1049dffed09cb79747fff4364639517fffc7d192081cb100d208a82a413401e1e832dff9f8851496d8 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b251906 : NoSquares 251906 253954 := checkEncoded_sound choose 2048 251906 0x27f91909c08f81248dfffffffca99a08ca8fda1fe0e81295ffe84120a7c1fff281d20815e202fffffe2c87f87ffcb2084857f8ef82bf80817462f8f200918803fa2f00bfffec34123fffe0281e79d21fd40053087fd3848329a420390318aa07f27c49402ea07fff88c209e808d42bfe2ffec0c083f1b01a708094219908f88f31086210fe988a1fffbfffc8228531b271febf83ff043c04d0548034ffffc0e66c402408e4863ff07b2af8518cfd13ffff6550a103a1ff0fd0824a9e0a17c521d8105587fc9097674bff0c812fc7748ffffed000038fff11848740204c0193effca08840b1fc7a1440502c814e200f3f944664a9983ea11344bfffe0fffc2687c80069046d7fffe17e39fffff403fe33d07ff8fbffc15c2105f015047c1800fff41c0a43f48432e10a7f829e104bf8c3c4200a4817c1091ffe01ec22508b7c94093ffe151c1dbafe40926509fd483e80959008041020c14f0d48ffe8e02d0947ffcc3511b8803fffc0fd2432123a18423e0023c8ff2b22a32130fc4544bf87fffea9043fcc12782923c9afffff1088110c9ffb07abe15c9031daa034a02260638127ff80150c01783ae94578d1fe002141503ffd81a5c818580810aebfcff14214a0a57ff60f098f223dfc1a5a2247ca821211b0e069790240664f90e9f49117e032c80ce9fe4c (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b253954 : NoSquares 253954 256002 := checkEncoded_sound choose 2048 253954 0x3cb1e0fffffff12fff04505400a0793ffbfa63f2613ffdb0c4bd4d4c8041447c02e65e17e1f80830250785408cc467fff8d415cffc4c5408a454441fcb100e1fe18c8945d62a7b7b59283d108780c310fe80707cd86540da103e1f8231f008fe013ffff6ffb47314227ffc33c4ffffffd8a1fa4a1fffc801d10819f9eb2024482314f2b229080d1cb0436219e1f82a1988e0425883f1ffe081e01fff1e12442ff28801640960200ae8f9022f3f10105ffc6e2a45e8b8003102fc27f412206981e6cfc8f12df17e04fe063d4143e40760b340087410f41230510216f421faa135ffff1ff5031fc44c007a4208005840bfa7427f489ab6201e7d845984e404cd42f99b818040948c8027ffc13fffd7e0017dfff901472061694c7ffff882d70269b810982fffc60101ec5260087a0a82d0a7a9048fd023e523ff205050423340ea23783f87fc53fe5c50862a488ab2c60ffaac84f950ff77f4fff8254f0a1fea04040880bc83e1911e348a0880fc7fa3e791fbfffff0937828cb87c3ff4cbd127fa038071fffffe082a648718905e0418832014430a62c313e068a1fff3ffff3224ffffe27ffff80f33420307feff0037a801784bbb3a0050484158122ae00041ffff1a031a0fffc1ffc3f0bb6160440213d690240455c31234a2eca8fd7c20440144a1 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b256002 : NoSquares 256002 258050 := checkEncoded_sound choose 2048 256002 0x8037e52841ff22184497a583684a0cc208002054ae1f82206e423feffb3538659188c3c3f014554fdff14461fd402400bff8ff84f3bb01432f086a0819394fffffff842a802d81f04fc0f0913a002620d3f01c3c8f94bd87a4584691417f403ca00005800570ff2b07068a43ffffe8828089d8fe20d3642214588f234fc384a2391280a478a006018a4a88008ba828518014fa312042fd80828684824e0ffffc8185403706d2a02affffff22311a18882218600c92665880631fffc3f99e4554050d8013e4cb12fc7a3e8784281de8414ffe280e791fe1f909091005154671e98fec39522b84223f08a6087fff6a1817ec70eafe87fd3161a86204ff01efffffffc622a3e0a710a32c206a02243ffaafe1221ef8834001c3f222241c307c2888780c828d04c98756c1b0ab044608c3fe148c4000247ffe42352c7fe2c4e46048869a34a07b3fa886048c412122280c142fc16f90b06300475161e38151903d2478c0e47fffd50803070b7ffffc2b8fdc0fe0790ab4008278490893e1f1ca08022620d442f821bf33604d3141fffffce4114031ff7144448e2ca7e522380c0c203109fff1bff604189f1f160a01a34ffe1f78a62c1493c3924aa806cc01fff36914981fc1a88c501f97e0 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b258050 : NoSquares 258050 260098 := checkEncoded_sound choose 2048 258050 0xffe1f958654235778f82df40810309067ffff3c0446f0e9fffe51e0af030a2301fdff110866ca7cafe61911054e638ba601ff05033129242ff007a392067cd810e40a402ac309a8ff90441e9e06a03f464285ff7400023cb03afffff92c0507c5d7ffa3ff813294f1fa0287c08529fc2127d39dc1f8be1f400a47ffff046372b0c9f82ffff19e491057fa4e411fe3810828e81b2e0b40307a0a833082f02c17f82408c6881f7ff8c324fe3ca3880049a610f8808ffa42a991ecffe20c76250292c103e10118e1ea2a9e0404e17f583e3e89c950188025417fff8b60b00c64380bc617820862084239b04503f0500bfcb8124bfffe19f2ff0859111f211150974ffffff423fc111ffe4682c970e190bc3f6112b8473ff52824ac3fe2285110e7ffbe8089403c006d04702f37028d5e0829e1be8c68a8209fc18591002142a04001188ca9ea06241523b532059e5c1effe0a166307f4bf08e101ce0323c11725605a818ffa21900baa361fe34f83f82053e85ea02a14031ca10a62c1cab33105d684f0dd02199c29fca0c10258406600cc698ffd0a7f8242a0b1e201972151404072a5400903e3813007e1fffff07fd1a503526831c811f82934033fffea380c84fe7eb43d4091800fcff6664708ff81d50467fe (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b260098 : NoSquares 260098 262146 := checkEncoded_sound choose 2048 260098 0xd9209018017192fe2adffc483262fe2a0a03b8ff97045b040001f40a8ff827b4c052a1e12488283fda03a47503d917fe08401ff98619019438a33501e01bfc804029cd602d6902178294b1604401c13c2abff88825d10f19c968158a63ffffc44100a0ac3211e0fff462032404283db040c14292dfff126889f2411011aa78b29803c3dffff0332047d12412fe51a17fffcffffffe313c8708b804a5840a04d3f2bf01907fb0c2320fe1f113034078dfff06fd1f409d0057f700a64a0c83213f13c890a809c6210f03fe83feffffe1900f9d1c7829243f89e54d009ff9eb11be5360f09220c3908c22021e00229ff83bffff10e101815ff8c7fc40a370630171a7107ffff8fe84610fd7d05f47513fe6207fffffc9841a82149d014005fffffff0a3009899c490546b14511e4b1018dc07f8ca103ff037cc7fca440cd50e1fc6288754503e427fffdffffffec226843ff96cffffffc21521c938f4f8142440424848c63fffffc032f00a1042411402012c811188f94ffc043f3fe123c11ff95f014501239306007e01a7e1884083ff9cc98a7c3da719c67805ab141013fff87ffeb051f86410a9d22054448a33ffff91413fc3680160000abb4979241fc7ffcc7fffe2e7142240884310526c547e5843fe27fe80290c7c3fbc7e4169e44be7f0fff183f8eff (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b262146 : NoSquares 262146 264194 := checkEncoded_sound choose 2048 262146 0x3047940c9d0330a04214f9403f41084d8357c10fff09704264920b150fff22b02110d502200b00484e090432df2c3fa412ff1506c029048d2e012c81cbf00183a4582840282e8c67a84b41252044ae1a57441e012e874bb001a1d09981140604fc0046ff200c001509944257ff27c34e1ff1088028a63f495008f6090a47ffffe48edf8100e497fffff0253a4f8884763e7038c81cac2cb2a063df84bbe180582fcc7fff803c85416428823c41c463434c3fff27fffa41e4324fcc20209447ffffe267f93ff4c03cf818ffcc471fffc413ffffffe18e24d07ffffd3ff0562493f87fffffff815fa450a73ff88fc4218c2102462208c427e20768f0fffffffffc44144f027ffff7f8a07c4b0f183c3ffe144fea62cf85a430ba0401620f7111a21890ffca608bfff000b04001d9a07f248a4c3d2404ad00896c9f10a23f6c50a1441f812cb844f81a8c1290783fafffc062c1a1d054241207d2a843fc112c482084027e294490e041e7e4a802d97ef885401bff7c683eca09390a7ff043d47fffff8c21cfa14607c88310108c004aa2ff1fffd81d3e227f187fbe9c206d3ff823fff881e0559277ffff0ffff47561fff80381ff160ce3ffffe833c000cf68f3ffffcc10202e0926006ab8702a00611c7e822ac117f92a008026355e5fd0011fffffffc72a03ffffffc (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b264194 : NoSquares 264194 266242 := checkEncoded_sound choose 2048 264194 0x1ffa7009220d60011c1f07f918e15298d0410869ffc4d815fffff250174c409484289fba7e078c78287ff40fffcf041fffdc5fc8307d0000ac2a41418b52547b0300b888a030a002ac7c203f2726800228bc6e8507c299411ca18a9ff8c1f9700a03886489f5500c43f81017b0fe89a4cfaca08e268c8894bf1445bf84894209c11b31e08c03f5130fff2bfc51de60029158d4463f2055fd011844903dfffffffc1fc20bc8347bf21ff325c2c668db80248362f500480fb0a13c0292448a828c311ff14c24085f44874840c44bfffffff1c24a03500455c209890247cdcfbfe1e4fc78787a043c650c3fff02469291f804a94892a032f2581100948a50a4fdfffc2f82047833eb690f8ae890604fc4fc2a00321fa1ffffa64fe87203b1d435f8000647dadf047dff304864170028e80662ff80ffc11ff9680e012c7ffc03101925ffe1177ffff07fffe4b43df23c1195065c9d8480d7a820fc128908af89043eb041654b481463f0277a4c120a1ff820071e2302071ec6ffe051a0fff9fe023ffffef48a069805409202ff24929b007fe1c0f946b2c4085ffff9e6a623ff4d7f5f44011320c2560d17ffaa04311d08043f913fc03fff89a50637082cffc08500c178ab10718ffd21f015c257fbe46c404d0631063a0c947f231fffe11b (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b266242 : NoSquares 266242 268290 := checkEncoded_sound choose 2048 266242 0x32102d87bf132c4448501fc32a7ff888584284893293dfffff4e82637fc126c02200c845891c71f4a64cf80f899803494330a9fffee2d9312810c8242c341dde8259fe31257fcffe060810587d235023ff990a614326827e93e11584810549427a2028107d80ff80d4ffff488490f9a1c8790049608a7ff107fd25ffc3ffe19038fc1f8ca060ccc0008b4c520a88fd7e3fffc7349228a126a1ffffffcd3d7c2b08a3ff971119f040c051fc8e9ff0b028287ffbfff980842287c292087ff1a6f9139fc80ff84c8050fff83effff8e15086001dffe0808281fa450217f9461d40d00c4fffffffbfc21f2c3ffffe087fdc215c1a001408c63fff07fecf8a11e87c44166088fa0787f18069009200bf305bce01f8ca147f02d8a0de90ba58e02a62064a0a0ffffc80492062b19f7c1fc4c3b7f1d2c328232c50300be3905a30c20494c11f1ff8205067c01e47ffec52bdb9fca32d80e2e250a1fff947c221c03040156a2381fcff3c28e8e90c2b894842a01941a1e900103e8602848320634860088f190ae35e14c0873d45c4d8b27005b1f898c33ed0240ffff0082924f8ffff053101b48a0976c28c811ffd012b094fa8022093806bfffe001f861ba05b0cfff854548fd8219abffffe0ffe23081000ae19027480b4a610fefe60d77e507e51f22 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b268290 : NoSquares 268290 270338 := checkEncoded_sound choose 2048 268290 0x4308403f3d8fc12fab2a4f1607fc2a15327283ffe4a27ffffbe3c0fffd4610e497a2808283cfc7c904f48c31f204943bf074c4481c601c21ff01262847140461f882c0c7fff09a9f7ff0214034c51fd88821cb923f97e0aa01cb40d121eda0160244fd107a607060a62c1fe65f01fb22882903cd49cf0dfffc0c602d200240f8909c6260a16cd5c909a09681c07ffffc036a09150024398ffe0f794fd012fe1fffe8f6fd0802ff0b1905c02e7907ffc222bf07d3f8a0ae047f91e3ff1a6a2783f803fec020a4d418ac054f8a2bfe7300b842201fffee3c38c68269881353c34c6417f027ffecff847ec4418c83f025481e4b4a00c50081384830016b1401d87e2bfffd02087fff318457ffe403ff7ff550c2a160bff8465a1114f97ff89f88517fc57900c161a31423e94824114813db9fffff842aa0b0950c7a05008ff9ffc2a29c40efb190242d013fe21e38ca0093c8050afc0299218fed441ffff1ff8831667f3c4019288bca4090f10b1c54ff429ca80e3020ed414a0580386042d127fbf13a146a87fffe830204c69bc80ee2010930fe609a08d2018c490d03d4ff5818204202fe652040a460ba90ef14c5f08027fffc71491f449c00a52e0f8b030807700f31fffff841201fc7e41dfb38121e00ff7a21aa39a051fb58d4 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b270338 : NoSquares 270338 272386 := checkEncoded_sound choose 2048 270338 0x3c1890e074271a4a65ffe4ff30b4a0147c7fc55841209f803a421f9feeb0af898363a06000afc2fe9f0101ea0440843fc140c33e8ff04bff41ff90824bf11379a4027fc89271570f08fffffc40226a1128622428529b201d2ff8019c18482ffa21fffff897e018c98320987fee81260bf7008cb1fe4f78be04281fb10442400b4fffcd4206405c020b231df24a4fffe481e5099a1848f8511d94c88e42205001f80448510cca0682c3c50c803ad0057fc0d25011f4c3c6fc11c4409ff100a1546048204450f8e500cc3ff820fe599be2072727fc1fffffd05fff9406f2850bf067ad043665c1002a508a803ffff2804640103dbf8d887e0164a00f7f02433c0802b201538a3c584bf87ec15c2148690549c9f7fe0232c0841e8801acc6409415481b2f064821f100d1a0bfffdfff241ffd57e0ffd0b27f8280b2481fffffff8e7fe078941097fa31e8841ff83fffef80263111a1a154bf412203fbd02e303c8246a307ffff2ac4028226224417f897daffff427ffff00c4a478fa324805173c0281fffbffe24251c2203e09004ff14512ff8278118c9f45e0807ecc3ffc690b44786d01c4a054fd8bc4dfc44630a0d806a1053041b03ffff00831fc811880490ffc7fffec510a2380effc63941ea2081044088ffcff84e3c2a7f1c (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b272386 : NoSquares 272386 274434 := checkEncoded_sound choose 2048 272386 0x2fc28d384193ba21a2d260207862a215cb00240f2078489072808c450bd02c404dfb018c501df0213448419fc00654fff98d5875314151fffffe82d86485c01ffffffe0f409a82e54011053601e969f0897e9c9409cb0a9360022088193be0a0f85ff4e3fc058c8986c0828733c14471432582e3a85683c780927ffc4010aa0520c83323c9088a0d6500e8fc053f1b63e0571864042b95e48e603f84066a5064a83c47ff22a41140bf148a02003d42a000be886228f00116e3e4ffffff8fffec0641869c412c33416060418d12f7f9fdc90f8fc882c80292bec48c658024a1d1924a43fb48804484ffffd3cf049e08903ff8f7cfc3c3e41567ffffff3fb5c13ffb42582239212cb1b040ffc3ffe28147c0061ffc31c01fc8fc1c7fdf824642b0408d287f5fffd019f103802c9e0593ff4ff682024235180d1c8c1b79afe033484e51260025e8b05040ca01bf933de8ffe48ffffff227f8541426810e7fce4861cdfd417f8e7a82bf114600963e82f87fdc048c87f19a17c604243e2201fd5c42af4a10c2553ffffffb82482195401c133e102b0226fffc225b069f8fffc81ffe522aa2410cb86d4520807fe24843c1c1fe1fff0ea8a818921e9c363d43cc0ffd08c680cb0749059fffa82000ad9828fffe5e46321ffc8f81900c4d (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b274434 : NoSquares 274434 276482 := checkEncoded_sound choose 2048 274434 0x6300c936081c31fd202d269cd00ff9dfc0298084051d4c379063c78c288a41fc41e850b8134c60674f3c0105453fc1de095310a38bfe016c41e902b080e54709627e5800121f980531ff0a348f02a3ff0161fe2e01ffe31f80a22233fc84afb25187830b00ca386f8a807fc8c748020289ffea022139a7ec850689ffc811cbf007f803c5d8249043031a430fb276c5f082b8d07e489048407f2a9e1a204e0253fffffe429bcb0d220c613ff29a0bd2a02300fffffe3f10277319a01e025fffa180ce260a3cc39e1244082ffd64903a085a2ce3ee0043d11d009823c54247fffdfd984421200fe25078fffa27d0423c4053a217feffffff3e457ffe1883c0493ff86dca50016a1ffe8a8188131ffffffe3570438020463130271a2fa47490011c24818e82b6061561ff0fffb21008650ffff250601edd9a2089ffff90f0287fe01017e54e3fd1c211e12f86c60484432a010612181fcc0129019e106ec457fffffc540817ef1abc50a70dfe3ff8838181f7fd8431c0513a2a123c294022d9fa9fffb38be97a2029163fd8a1fd000fbffff9ff7fffe04880c910144723e1a24088e982e4a17f13ffc163fee4fc4fff4fc04fe050ca5074879e04209bff8dfffffffe46056e054a8561ff82c0371d5038013f8bd44b4090181742b023f83c510840a (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b276482 : NoSquares 276482 278530 := checkEncoded_sound choose 2048 276482 0x827fe051c01e08167a869ff3fe00f41b47a1480a7fd5ffffa10c448f7e6e10808c205fd3a010d0ff5949fd584487ff7f851cbff00c6214006101a0612d23493fa012fc480200d9ed07e03881e3204108d023660267f85404171fc508fb40a49f866ea3ff82e022bffc3484518c68bff10019e06213e648a3ff148320067ffe7ff81cb829e020e83b21a819f4a0f450681823d28533850f02ffe843c41266a883f7f904c5a83687fffe223bf02e8015409e501dc09a6215388829c83fffefc65063ffffffec29124510de12a0c210a7ff0464101e8ff9c4014591500bcc7c18b3fe2223061542a182b0781944419820527a34f4c00182a117e1037023f3fffef02034d1a7fc11107e30e646012b0a47206e8403ab1397ffff10b2078282071127d8150209fe191d7fa29c10109fffe168fd45f0895f2589f8c4b90545562fe81c141fe09e03160c068009f1e011146e9c3028138d1fe8eb07a5ca21444f8010d3d30442a08106385fcb110013225154307ffffe2bfff8da9909ffa01374109a3fff400381a13a2158136c7b023855062127ff00aa8028efff108e743f6209b1fffffc4420b3fb0612e65fffe47ff935829c465684074fe93fffe33ffa863ea0477f383204523a060169980345b1090a454273a20cc4 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b278530 : NoSquares 278530 280578 := checkEncoded_sound choose 2048 278530 0x541fff01bfffff8f0140942e018841103ff8703fffe0fd01a85172a414c59fe1243fa04e30a40a23e7d040584630349488ea8987ffed2044fe5fca902441fc71791020565414b600fe043fe84986500c294297f890511d500f187fff0a0210070dffa38c7c0eb1805d05f83ffc3ff998813b149fffffffed640f9780634919005300a1fe903688c2026605c4034fef98a7ce89540620032e2fe1fff1ffffff28bfdffff8cb158700012adf8ffff7e0340a5d04cbffabc3271a18a206c5403f1577f3e80018547ff211948e205045ff88825889f8b27f00708f403ff8ff24438fff950fffc790687d7f826c1480d0582b87fff20d184742418fc057fff21fff27040180b2f03803ffff865fffffc28c7ffa0b0a228fe4263e10a3ffd411004a8ddd8a1b001ea98afc8482cb97071fc2890432bffe30120bffe0e70ea0a37f3854731002087a858be886507fff8eeb087ffa20d7f15c15e00dc160ab402661f72403123bffc1cffffc85410de440cc93fc8a18ed7e0f14e9e24422fa416604838113d4bc29bf240e67f151c2310f010904a20d8140233ff847ffff9288000d8ea4b7cb4f80112d51903118288b7ca8b27fff7d540048c3e80687f12bfe1ff98814c5e579094026420888ffe088b427ff1843fe80281088213405c4ffffff7fffc8ff8d410f4d0cc2bc44096b19 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b280578 : NoSquares 280578 282626 := checkEncoded_sound choose 2048 280578 0x1636b38602875240c60819c81fe7c5213025c11e0c458286fffac20841d8ffa2187252783fffffff0cb153243d2f2a023e47b7d7ff20949011eac1e2043bc7c64416a31600a01c41fffff078bf381518a012c0a9fff27f871c7e09787c15099f8fe80ffff12060007fd40d2110d01eac82c20d0ffc33f2d7085f31442a32800ffffff8c7fe9e505fffffe1fffde6241d0020460264fffffb0049221d40c0948a03188fc420a101ff3e47b8c4906504f13fff84c6c7e2b011ffff8fffe24558b27ee7c03f8885080010cd047e9fe082a9620c9530a8dffffd0fff4250136b78583ffff24181a44049053fffcbc27210c4802380466c90a83db011931b7f3fe2827e3f88077f9121fe212f911c43fffff817c042a4f38a0a21a05883023f787b74966429fffe440a002b2c02064502cd80539414e1ff816893a2805c02aaa8712ff00503fa05fffa47ffffe148a180c32b1d077fffbd0fd6180c3e6840448e2048013f338e6c4505b058344ca0158c2ffc37f841fff07fc0e9fd71890138044afb435c80aad01dc812408dbd81299f41611e31fe2200a9fc0443017f9febff3cb5f8fca47f80453ffe881047ffc3c82c621ef001751d003ff87c2a89f00c60036b849fff88014013bf91a8f9785d201fff1f80bf1965e4200de703410250223090446afffffe1ffffff39ffae8 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b282626 : NoSquares 282626 284674 := checkEncoded_sound choose 2048 282626 0x3e0ffffffff8c58fffa3fe901c9c0310969f6be13934a588c1b940c2a628ff046a0a13c3c100135437bc128af23fff1280064e0b609107e4a0465080fe2c01118fc08081ff4245ffffffa603f78d830602a8023d9d0b91d01c4147f929205f315bc18ca1003ffcf52128f08860d38ffff11510a908090433454200bf8c8e98480e0a3fcb06125ffc0204824391684c882441fff5028049f0f03fffea936d09124521fffffe7cd849c052dfe4bff8936a061c0ed04489f990484008ffffff8bffffa85090420231605d779f4f19031030588522c8028c416a20b0005fc001883fc605fa202ab063768d08903e6988cbc5c850461227e241fff8f1ff0cfc064a7ff042ffde80fca1186a2761018e84bd5093ff0ea10906f001c00b88bf47887942108c2ea96aea10505c217d5024c3e27ffff8cf05a710a261f7a38231ffff4269f7fc093ee20d2742600ba0984ffffffc325405860817f80a726110b8f4880000b787ac7810a0837107f00344ff828ffff0243d07febffcfffc1031016894824d3b04a310fc87fd1232132900650713c0ff8d20840401321a1ce8ffe7f164a0f2d0109209f845ffa001c0155e123d01e983c4b80757ff0338febff0ae35d158507f2a6401ffb0ff1404483f9d214a3141ff3b018813a60bffffe61 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b284674 : NoSquares 284674 286722 := checkEncoded_sound choose 2048 284674 0x27fd0ab0201f206e190ffffffe2affffe40a0837ff0a62018a504ffca1bfffe20160821884aaa3ff383c01a04df4f2513fc4f950a82418fb249410d90825091004c807fe401f4e447ffd5f852d3010f3194112c7b998a904880ff95030508fff97fc0d4602bf3ff9f8ffc8dc0682519419fffa980bffd98780283c3fe7fe532e044c693050854185446408d38ffa8ffd100202806483dffd89d8289f100f4044081f485050fd2c82350af1583b2fc8c46220940cff8438107f9fe12a8fd011106150fffffa88533810ed042444177e0a80120ffffdf1543c05479fffe4ef040803121963a8d238c120dc517dcff0950c1063f8836424e5fdfffffffc91f820b4ffffff80524010ce4281d9f823ca208c048f60aa1f880272402f8ca3e635850092d0a128f0558074909c7f040082fffe883fa118c7a8546c2fe7fe022fa7fff090d92a72c33ff700550180c5f0c7fffff10478d0c40003e22923f8cd0f34433e50259fff024ffea20920868243b53ccc145ffebff98084017d0c1bff8c002298a0dfd0aa060b18f423f013c93fffffff0fa290cbbcf0890b91e40dcc07df8e03ffff090bfffffee2011423e6a0861fffff099206a0658c95c2013fe4856344c82223c6718bc188093182a10a4042dfd4812401eff0368b111f00fff2e2ff835001018 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b286722 : NoSquares 286722 288770 := checkEncoded_sound choose 2048 286722 0x278680841fff242ff45200268a17ff8141c2f41f41a0c1ffc6207ffffea42061ff1fd6053fb520a9280b05e420250147f602311d87fd4e1a0231032587c3c6383ffc72c4094242a7dcd0be0887fff9fe320ba5ffe0441a9e23ffc0800312ffffba08a113ffe15d007fffeb2062e2b38605810a3bff14926483849c386803b1aa67ffe1f8941920ae3e66728111407f0c81fca80b041fc0f831841d14909811d0422062282507d0f60ac48d6c03e170bc3f1f040d049508fc282ffed694619704ba98a28325f8518a3859884c282000e0994bfcd94202ff12e4f0ffe40d504acd5a0403ff7c720643c1c81fe2ac607317ec8501a0231f921e5c20d6d8f03ffc03330ffa64081c5f27f0401aa531c2a7ffff8008e3025fc0a092d81f228485bffff44414078ffffe21700040ffbc88a03c8bf61d42828087e573fe2923ffd31e501e16b880c28092a0820fe5b02cf07865046c881ffc941120f611590c51c43c3e99127c8feff14800810409b4ca1ff442542a327f023190ffe0e05090c851ff681c08e40d998fffe42ff42a350988a3541862a83c7e01a68523a2508210a878c327c0225c31ffecbffe83e0d8163afff091f8127fdfff003fa20f4c82e7ea609a27044a28130e5053ec0e610a20b719dc7b0182a (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b288770 : NoSquares 288770 290818 := checkEncoded_sound choose 2048 288770 0x28cc37e07fe14b16a0ffc20208cb10d8250787fff00a001ff7e3052283061a24462817fc7805d090253c1d53fc90e1560818a841262f8858d31285105fe120ffff904bfc007fa787fa5a410207fe09403a0bb7fffffe7e8d19ffdf4ea34e2060242af87040b001e3820dc0a14498f008fa61fff94287ffff07fa12a83773507c4cff288f8fe85ffff2bfff02facc9e628240311c41fffff9f5cc0880d041cdfff875221018c42f4002b7bffffccc0ffffff965100c03c0123ffec13214063ff8322869d8c15f7fffd04822548644c4021ffe53ffe02b4b06222a3d85ffc112f298b0bc096197ffec07c44032457187fffe2d61094430cffa0c7a85fe802107d1a8613c191a40903c0a117a7e8fe04ffc2b0fff904e303ff337d1c957841ff088c40021a5f90852201183c6e6471e4084431dfe08ffff9ca04fffe0f1fff8c0c4087643b57ff19829d90fefb020c03ffffff3ff5ae9483f245f13031d98011e29a50ce898e55023f8040257fe2c09b1e0290a020880522e1f01f8ef1ca087fe24e345128fc1ffffffe2ffff021ffd40c43fa31ec689fff4080ffc1fd179821e48180b4841141ffc21fc58fc4abec1aa4b112909e051fffffe5c031fe0020fd0322054c286f82f401a8d0f0a90428fff0d10a42553ffffd31600a105c8bffea0932ff9fcffec8610141434468d019b107ffffab88 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b290818 : NoSquares 290818 292866 := checkEncoded_sound choose 2048 290818 0x7fc3fc0bccab43532801fa1202227f20a805204ff1fffff05ea9fffffe824811e7fec00026ffffe320044f3018a5047884d87ff027144cc2d44d7080fda065fe3e278130082e211097f0bfffffe24c31fffffffcc08c2ffffa65c84890288840ff14d043cc7fc72655c9634081aa300c718016401fd40e9e93d4378ffd091a08780282a302ff63ffff1f93fda4986680c54142f0ab0014e191ffe7008ca088139022dea84d2cffe7f0de00c428abfc3d1d5a281906797ffffffd1adc02f3f1c28d0200405a90007fe6c01538b13f27ffffe4401f947fffe256c7c00a40fd3fe9903fee0c28231994b88e809414807f078fb508f171102009e482a8197982ffc3e825bf8bfe9017f108231ffcbc488a521df9c01ffffffd4bd6848201128fd87d328fe0dffe0ae0c24e2a1fff010b50035821004df072e5ca04ff2832c60ab264e0944502fe35023a914583c90817bb80c2e823485ffe1ffffdf804145fc8063fc41fffffff8815041f69e015444a6000c391a14f98742a2dffff857ec13fdfffff8c00005207d53670084f98ffffe04a84893144a607fffffc7014182ea7fe11c602e5ee03e50f9515782880c6887e98a44382fc73e131fff4107ff921fe5c181190281ffd15117a104ff04994fd0900708185e42693d42ffffffff200210fff79bb249f4118d80a41e40c0c6fff91221 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b292866 : NoSquares 292866 294914 := checkEncoded_sound choose 2048 292866 0x622921ff1f1ffe18a308d48869ffffdc82c4149bd08c63e9293ff5e27fff00ccfdf106813ff9ff209a1047f10107a68c811bffd72fffffbf07ffa208750ffff5a88070045583f40642ffc0b018400d110143e12a256107ff900810aa4f9fff9e26454e8fd0422047ffb005fcbf08910d702260ae4478067fa018191042be0c5fff3ffc2c0e009bbc2b8489fda3f30c7107ffa622c009d3fe9123407fc72a033b807f81003c4495fd4602ffdf3900462b8b049580ce9fff21f47e049d015908ffff9fbffe1e0fafe247df35022055fc10b90dfa3ab42003ffc7ffff884d47e8401518c22c411ff8bfffa15821e6098a4882a566dc7000c2ac80c11ea1fffc060421f80b13fff8723347c81a8213fc853fe0d2080a84887e00c4c694807ff92ffff3ebfc0bfd9440a3909ff140287a1fe94ff483100f512c7fffffc11ffffff8ffc0303ff70bff5103bb020ffea251016cd2012b17ffe27ffc7e92ff81228f99ca438f441ffffffff810947fffe11942228289bfbc144810923fe3d93ffc47ff81ff1ca0af8df80800fffff001d51bffd218fffff70cba07fffffff41118521be850a78021ff0d0a105e0d9cdf013241fdff1927ff27c492f40d2231c2981f0a1b402f23c2d15e000882ac480517e881a60c7fe6dffe42140fbfff08488111813c7f8a03dfd8ca2a13ff2390d051631c05c25499c5a700a2c1f239762f94030e (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b294914 : NoSquares 294914 296962 := checkEncoded_sound choose 2048 294914 0x30583c8a53fff609017897ff107d22089267009a3f185791021022ffe60df0267f2c3872871f0d683ffe308fb042630873fe8044ffc1635ffe15031fffff0ff211029e3f08a1409f1bff0468e49184124afe0542c6913fc101fff2640160fc40a1062563f1bfa628669207b5cf863052101a7ffd0403c3fffffe4e9066c085f84107fffe64290a7fb97e861bfffd238f13c532003c109fc0e45897c0ffa22009ffe022a1347fda38c430f0804aa0150801d31fff3e2c952ff01ff87c7872c480dd2210c6387f7fde5da343d495ffff413f9a3f8512837f1090950b7b03fc03e10d51027bf8127fedfe1eb0057e3ff831962224201028113fe14ffffb1e5200c48171f90694240e3fc756088d163ffffc0b700a71415a7fff01f0fe44a00ff261e0c81418d63fffff1a4417e87fca2119098eac81ff8e0308047e8610213a08e2f022909141ef43a05401fe94b7c0a0b87fbc01ef02a743e327fff80bf184d421120a76774044616f0fffffa1d8494c40c5fd00f8297f0693e3f3c108ff843bf9320b18118130c1d10a0d41a102198318fffffff04008f521f012078911c682b204afcfe9ffe8527fffb407e0c47bfe442fe17665507fffc763fe0fc010b8229ffffffc2097fffca7fdc3f8c7fe0a81e08fecc029a45fc047fe4bf49fff091fff780c0434883f4c4ab2bf706bfffffca09fcb004001f0f82b (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b296962 : NoSquares 296962 299010 := checkEncoded_sound choose 2048 296962 0x47fff88f89887be5a8340804415b00667ffbd5387ffdff0518221880e5831c4873b02200bf0888fc6c12c12325f8d1fc43242395200028bbd825fc3410508021fffcb47f0d1330507fe064b1e009818085e843fd8704f268ffd0fffd223855058d01504545ebc060254c06202204e26874023c47fffffe265fdfc68943f652c30c54010c5a054ff00021c3d3014a916be6003f0a2ea3fccfffc1c06503fc80293c30ab0049ad547e09ff46ffbffc205ffcc9e081ff89723a7010026c80aac411093ffffff18423e20958622a078fcc7f21de9e2e5bffc3fff7ffcc0016f1504454483ffffffd020d13ffff61d2122003f92c7c8f7ff8020a95f716c26102987389023e20844827d0ff2904387f3ff4e30934b2808243243ffff001fff10472c03ffc403f060fba7ffff8fffcc62b8a080f0486f8b07ffe00d13ff6505316850f8b0909480d8069115a260110552a16601c48f50489050ffaa8e0f36102c44410f0ffffc58a31a08515105b85f9800d88f4022afffff040f1a211198fa43fa0119031ffad880c03ffd8a806c0471957dd312138ff14212a3fffff0260ba0810dff354e3e902a1082fffea511c38a9105340451538014680ffff18c2b011a0bf01f0fe4a00d8c43ff67ff71f8ed0a42c0a59a280cce0f903ff344180f264600 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b299010 : NoSquares 299010 301058 := checkEncoded_sound choose 2048 299010 0x383ff0d4240fffffefa620884b6130486d1117f0d1417f17ee1a8e8508214c2218e0fff10170497ffd9870a888794791f01e41e847012525b0a089e2709f015ff2414b1a00b54909817f80c6011b57fc1010497bf410f8f87f1e20e82fff0a207e972498b08fac10d38008521ff127700e0787150f0f7abf7120b82418599403a4fe838c30ff89e4208ff1ca85234819e2042c236e1a441fe0b0a89a81184288a99fff09118a4420ffffffff6284a0061f91194547e7ec0070f2b7c204160d07e0ffffff15607faa80104238b31f109e4a495806f34649387f2a7fc03d5907fff60814044dc0859e17de0dfe0fff140be34a19403a4186da0435c251f7e2a0ffc225c05e320e2835ffd14071e01ffeb827f3c4a0960484059ffff23f28e208e101294e3df0c73dc3a32bfec08a1f2fe1409031bd4222e821e90cff8e028644c8212fe0025ffff0d8c803e8210a8cf5f00305a2c44e280855e0ffc0fe01701982a9414e9988ffa4564257c3283100cf4b084ae4414050811b217fc04ca83884980ea0bfc735848213ffa9f50a2c03fffffe4874180f0f83fa420be208aa0a3f0533f4057ebc185d00ff28111096fd01fa8e00fcfe21d4d03fffb8829ff8df4f4713b07d3100204414df5fc6e1cbc0918085f05fdffc0233c09 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b301058 : NoSquares 301058 303106 := checkEncoded_sound choose 2048 301058 0x4a8f84ff3891fffff8c7022d1842aa57407fffc4b3f282a3c3fbff3fe741151293e1f8250354007ffd0218042008309617f148a1b3ed8284000f09481d354056091ffc02600ab80593c88f70275247900195227ffc00a03e4a8592214c91341889f8a0ca00dfcc2d15601f8fb6063008fbfffffc08724f93448185c14818816c7ff0850ea14930c7e040fff83002aa602ff4e47a7f1c051fe06403ab9629e533548282c62a94801ec3ff27e3ffcfff03e3290058608f1d997a1c981092575502c07ff82b087e3e090d44a3ee2fffdff9801d4c7e80c80681affff0a92c7f0453a1149b44325885007847d13fffffc80880800029dfd060a890cc850a07a3ff7c38c6147c70828f8c856143f807180631cfe4ffcfffe041445483a63f613dfd7fe1ff64ffd07ffe1f2503724103f80c406488a884ff379025d022ccfa954ff882e2075e7d0ffff00288079080bfc7785b434d8ca1a2984000829f093906b02231c099490bf83ffffe7e3c058f98134219b020810d40a6f8303a118180655486c0ff3f881c84e06987e612140631ff078ad093f1ac178c7e2a28417c03f94308fc890ff24fffe1efa20fff8117114198941ffd2331ffffe010d5c0b92082a3fe23c403c89e87ff9d76d8a093e044ff0512299ffcc42282020ffee94043f0 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b303106 : NoSquares 303106 305154 := checkEncoded_sound choose 2048 303106 0xb7c00ffffc1ffd31ff00b9a50293ff01f392469224fffffc766caa83c00ff0c82fffcb0394fffffffe027e41027fc2a260a8012c7e0d93cffc19012485617c091fc84b79a09fffc0450244888f1430883221ffda739e4e120f8c2547fe2048be03abf07c7c2a4421ca20ff5a3fe27f801a40f13ffe811303fe00358bcc01bf359009522e0ffe980f1506810031fffff8a620fc0918c128ffe00713d100031fd02d79922034eff8da98849e25fe0fb393447818505982c1ff7e6e058c0c9102d40f3e9470fc4467fffc741ea9ff5c0ce047ec9803f23fc854f2820085e4e34a1fff1d85ffeffff84f5246c4afff0a028687f1ff8fd87f560542040828ffffffc40e63f0468245e2120bfffffc6b63bfe19481420b8c103fffffffc14e006c448141f07ff99463fc23b7f903c311671026fc1f898087f953fffc1f1fe09e10147b0e9f8f807a70e05203f2482415a580d2e3e8fe420468a7d28183207c50054fffe107dfe05303fff26c21d5b883920dfc544ea2605fff01e40a800d452150ffb1b101f955d1012620a8ac0131f47f827f087c7ffffc437ffe7febc01059fb1fe40f110b1c05fffff8f1838c148e982ac4442fe19242ab601fc7e1418152580ff1a179701c6820d34a860062ffc1587fffffff809830fffca73ffff82470152270446003db85048b0f1705fffff1dff4f851437a9440e00f871 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b305154 : NoSquares 305154 307202 := checkEncoded_sound choose 2048 305154 0x60c63f8e3e141fbeb1a1c59e0c7901234c828182847e884634ff86b39103b425f1184a0fff2ced81fb110000f442301fcc5468812028280513e0873f70805e0b1a27f25e811090ae10ffb844e1e01402112140fffff7e3d2d48c60480524fffc3e22120ffcac0ff411c78a8ffcc08a52089a4fffffff81023c156e03ff90f4404df13ff110bd85065843d2207852839b047022a6556d63ffffa1fe20b0660f6fc8221283fffff8341021f6a0d5ffe5042601d2f908550dffffffff2c819fbffff87c23c288fdfe2031f02105807e3f2039207d61262c72140ca9fe5a1fffffffe511e3ffc47c078907fbd084e09048813fc8c0af07ff4bd0f4c89c291a09885fff943104f929dfffb1847909f40f8c24d89a040089083ffff8880ba06a402a07fa453fffffe01ffff900a03fbc3c899f87e44fefcc9e811035834010a08b3883dccac9e18795007f637ffffff4307909f4fe005d005fa1497f903100f1c52a30274bc049287c47f143f2851ea22a1c911207ff7fc0feb8b401dece750a7e12f88355044c3c7f9fce82610460439440ac05cbdd1f57c18790f8b1e4012c58b8a1f8400887aa1805ff8525888da6fffff039c429fffe880fb1f9411790607298780346e2023915428101bff87ff45a94807fffe00806247fbb202328a87cc37ffc490ad4fffe22051151022 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b307202 : NoSquares 307202 309250 := checkEncoded_sound choose 2048 307202 0x1fffffffc82bffffe70b4ff9327c8640eaa0ae41b07ffd809007fffffc57ff32d610a63fff3020457fffa47fc0ca0210d58fc116712f1fce643e3804157a1004a5c1ffffd97c83ff80187b186c0b81027f181ac5048ffff10461fc5f1882045ffe158540b0c17da5945b09058754c51ff83d32281707235f00fbca41e5401025bf20384a3e45088a1a490fe23027ffe98818010802fff0938fffe79f2b48c3f080dffa29a320455b9a0581a1c81abd001e027ffb183ab100a8670f790c314a5390fed6680600887fffffffcb57c042290103e22521427c917ffc4ba0492c3fff42418f87c2c0857f6ffe203f9b60cff01408340b2d201ff1903c60507e1440939fff748132753ff15e063f8830c07bc9500447de7fff3083829107f1bcc504e408c03107d7a2f1445180f20245165c7ef87e001d0537ffffbffffffcfe408a83fffb1bd14cfefc6a254fb2001083cb3c90000bce0f0ccc547fff4c085218fff3ff054590cafa0280bc10a68c12ac60bf9ff3c17fffffffc469308af2502714035a4f21fff3c1403ab034150f901421186fe1e48ff03e847c6822821982842106867444fff13e46008e0fa20f8fc1efff4682268437fffff0d410d9104637f207ffce2c4c8491fffff883ffc906a3027b821e87687ab0529410beff048ee6822f7ffe1210a47c4fe2210ff94708680c6c07cffe2139 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b309250 : NoSquares 309250 311298 := checkEncoded_sound choose 2048 309250 0x59e01484ff6c41fff81033f1d0568089df0acab1ffc01c27fec5499f1fffa0fcfc02511ff21ff3f82a1e2080325a382b17fc016475619279060c11199192784fff8effffe098a0f9c610ebffffffb00c4d608a16fe3069c7c095070fe2f810a07e0287fd8923bffffbea00dfc043ffe67c91e2000e299aff060807b58900482f9ffe291679f28c13b0a8607ff18f812be8d00414665563fffffc105fff9032002ac07f4a438f61fffd30109403f8d70f58bf7ff12ff8047f9608c8a0d80ff9efc405001f58212bfce80c20102e10be7fccae04e282c240815207ffe98872bdfe44023ffc67ff8c39cc0291fa288e222093ccbbc2b6c01f905e3848a130075210b83b67e2b8a7460003150986a030234e20ffffe9fff8e03ffd541040c1214008c59e003ffffff11013581322fff083fffe8619bffffffd15e2f9241038bf3d40c4945493ac0e2efff6142a1f0d3f2c114c48638000d5083301081b4bfa05b9f3eb0c60148402a6a8027ffff18433c50097239a6120c44647f9448f84c90ffffffec8070824221b2b01f3fefdfe0bf005103d25080883e37fffe09fff8affc87a7f8b8642855fffe1ffffa0183864863d22f80517ff9ffc29840450245b09020f444e466808082c090e29a4233fc9e03a93c23fa165b47d446b2117217fc3f40d1e091082400641ef8ea00143 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b311298 : NoSquares 311298 313346 := checkEncoded_sound choose 2048 311298 0x42ffff946c7fffffffc11c0911c4454010a674097fe1128a90533f9bfc21d04fef165fff12431c532089542a0ba3fe180086a2fe81f87e02a0fefc6048f2254861f110e1712082acbe9fae230203d0ff460cfff65000694810d8dbff400028683fea388947fc48a41fff1234b8c10df82220f84e44bffff1a87fffffffe020ec803ffedb4ec38849e1f06b093181c82ff9ffe7fff0f80606005e84fffd009d88c1fff340510caea80612a33ff447ff08128fe40a82b9fc82043bd90afff803907d851f17fe0a89d0226b05e9cc3234e2407ffc9fffca280c347e5e855fe3046081c005a980103fe1812684a3ec5c1081b753047ffffffe1b7208a45041a0b0f21f98829008790c83ffffff3d045a8ac0000b1e208d4fffffc0149f95fc3624defff868aa220c3fff9414447fffffe28630fa2854225ffffe47cb2007cfec98b81abff717f0fffd91b3596018078e2144d20bf4e03ffe1900811b993c5882839091a91508c60034889d005f1215000e043ffab883fbca122e94ac540e042f1c783ffff19a057fffa0bff8200782ffe5fe7fec86a4a0c6b219193ffc983d1a4fe829100583b1e20bf4140c1f0cc6462d4067cbffffe1044a90c0b20dffe3fea715e5f01cb0fffe13d183fff4103284d083df6005001e9e28d35dffffff85408d41035450a4a2ec60723d0820597e8828cf88510 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b313346 : NoSquares 313346 315394 := checkEncoded_sound choose 2048 313346 0x2bc7fffffe550396002f0d51f004c7fc09f3f90f8c4bc8e8213f1ffd198402a0dffc8058c78bd4fc5478a24ff8cf00be03a0419ff81fff1ad004c125408342c4086cbf2c13fff3c2b8313fffffffec7fdff010863fe527fe008057fe0e1811890291069d4e2896c5d204c41e5180bff1fc0494830397980e0fd7fffe2506508aa0ffe834e92f1911a4a3c10bf0018fffdffe645094658f9030416c1d46447fffa7ffbe02c14168b00fff050c14d5ff81221c280024ffc31f099cfc24de53f41fffffff8d030a428f03de804140067ff87ce231fa800ff91031e79ffffffb2087916a12105b506c62f8a07f950005700a113e4a8411880612b1f42767a02ca20a4d61ff8981a2279ffe5ff4a196407acfffdffce0160afe0fd13fffe850687a3c72045067c28b2042ef5098ffe08431e0c3c00f27fff87563318c419426a00209092215ec70ba07981062831f4611094b060e23ffc0930a3ee2ffffe0132830064fbc4a47a2479fe000540d31487547ffff2a30d3251ff9b505fc5011fffff41403fffc0ba320040a8f89aff83ffff84e90a0bfff0fffc628a387fffe544023ffffffc03fd218f2720fe1223e000fe8226470a64488f82804441625011ff3ffffffe0bfffffe590ac091ff5608bffe62e00e00c81080c4fc84afc23f9a24a34062bc447d20b3848840101a4f08c7e03ffb8fc42a64 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b315394 : NoSquares 315394 317442 := checkEncoded_sound choose 2048 315394 0x3eca98e05645c104b8ce130bfc0484073b83794c549ff04941c77cc54622019e0e8ffffdffc290088e9c2f8f10270856002c80bbe2a5d26ffff82380ffffa280ff090531ffd30641c00ddc8090012807d3002a0ffff91ffa810115ffd004d9602ffa1a23c2914443a48009e3d953908fa9fffca1167a3a02d428938b442697ffffffc30280ef040bc8ffffff850447f3ffef8b0ea801e5d831502641fff4f0213b884f90a410570247c031e09c5d24b06f05060a64a3c6366824901fb04d4a893a80c500821058137407c4013c68ef1080d68911e0c7fe2455c32793030a8ffc66d0044a3feb47902021d4f92fc98a63ca0df1124693c3fff53fcf900fff23f8f43d348a2480dfffff97204214c6096ae0093ffd840818fa4963f060661101038001518fe77e1fd18ff414d043fe723628113487284af7fe0206ffffdc1680ab01ffc3c08891fe47c6c0b801a3ffff825c6907fe9143ecf86f18f2408211246544fe4880002a82f05473c3d8f1a1d0b6a7fe8cc9803fe21391115f102a1be208e786fff5c4c6fccd183d7c145827fe19450201fc004050801fe1a51c7fe1ace48bfff2e4245c1520466c77f84a20b300dffe7f123ff90725de02920a7f3fd60e87fe51320a259242c0fdfdfc015ff854420a2ffeb00fd06705511be05bfffffffc808bff1c (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b317442 : NoSquares 317442 319490 := checkEncoded_sound choose 2048 317442 0x15e8978a8e3a3983c121ffffffe408dfe43863497fda7504c00ab7e17c6018fc02bffcca12903ea9800189fa4056204312fffecaa7c7a7f02441fff1798039a02249580465fffffff840de1fc3e3f3051ca0f3d850304fa7fa282010eb79fff920c16c00ca314237d33805ee3ffff423e00305117d3c48b6874002c9032d215cc58699211b80903fffc46ae0c3e120bffc1dc835e60118c141c257ff94294243d2c18ff4840180350cc7f7ffc1fc3b8a89b1ac631f90294312071f550f18a1e3e30fff2c800821608effc9bc3538cf21047e1184c146f201ffffffff8dc7801134489807ff42df01f1ffffff00ffff8bfff224230bf214551f07374f806d22a086c0008a47ffa0fc0f6a2ac41190616803d220881ffff7b95b12cb0794a009206cec2ae303ffc27c5e38fc901378300141fb26927fffc5c70f87c6fe0eb1a02827890257fea48248f0240e6fff88c002e98ffd427ff11067c08c0ffe42b213248820540ae2082c81b3145ffeffe4025e424411d3fe87a4504112488f938f85b83e04a08611ea42b061ff2a4ad843480260509ffffc35802fdc80c8881842e100842911f82ffd481fea81e5330101ff363ffffffb0ffe2911f10fe861832c4161131ee22eace6a8013147f0d18fc2128107ffff28315051800c117afe5a0df803e282dff3f0434 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b319490 : NoSquares 319490 321538 := checkEncoded_sound choose 2048 319490 0x13ffffe12002fb3ffc1041fa632e0110a10fffff82611d3f2407c051c92d08566042db8f7ff93ff18a2082ff61ff05641e2cd8d08c422c24092250175fee7f806c5ffc3fffc4c3ffffce9ff90248872940ff808ffff058200ffe6f2412b0432a19102bd05f86058590904e0b1b07fda30307ffffff33fffffffffa328918ffc112fe7f9163fffffe01c00a4284483f7fca410e850fe00c7c22ffe398bf99610845fec9038a560090c70ffffffff82f18831c2448518e060ea3e7be1ff1a3ff247e9690c3feb9024ac2600b6002ac45100fff8546347057ffffff3bfc02a08693a14dc924a0cd81e84420f21287254e0143fffd42306092249c683ff7ffc79c7ffa63fffff809cf415ffe2d0affe2ffc0a8323ff261f118819f800d48d07e0004650a05e609eff149a01f91fa480286080da83fff5ff9308f82299bff8c2120631420023fc489ef14912c0cfdffc04bf601b05fe24817fc6fae46341019f0ff903ffffffff1ab0ffc32e607e2414203cc4938d28ba1ffd00a058fde1498dfd0aa106ffffffd880607bf920947c2aa3107a04965fe449508223ffc4a816904f008a801b41875589048028243e1c0ff0a997fff820025e327ce41b030052c7ffffffff0351520c0781221a50240d7e20639002357d2026f930127fffc1a2018a0211466a84c11f9472065c1f600a35059395bfe80c21ffe (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b321538 : NoSquares 321538 323586 := checkEncoded_sound choose 2048 321538 0xa4b461fe40c7fc8b22919f1a00804177e255f0631028af0e0ec421a050718cdffe3429864f7fff0ffc18540c03f89004d48061417845882b6820a26c3fffa4d06282ffff80e400537f3c224e5c021080c268b5fccb882310fbff8522c202215fc18111021d7d1005a6c25118f4003f952d09a3f0564354ff6af83c1e27815111fffffff7f018fcbf83d339fff606a00ffe13a84252008e21affc8a1ff19434324142d9a4a9f63620c803fa01fe54105403fffd9810682ebfff8ff80afffd8433d1d402327cc78f50ffe1c00a588ac7d3214362fd38816c35b87ae00fd006e50472417fbe089d1c006f417ffd31fc18a0f9e61a3d188ff2240801a82501f9ffc220563047f89fe248567ffffe6cffffffff0a2385f0a285f8f505c6ffe4420e11862405428272f032002c80654c02047cd0cb204748ffa0c2097d95529ffffff4303044209f1408901a00b67e485948827fff510f305c2f44fcbbe02b40647802e041fff4068147ffe2204cf6ffffaafffffff8fa09a7ffffffe0e3fcb5085e4fff820806043411940336f3ffbc1240942128298027e7a20ffffe9e412705ac607c1fe082f0b4c6408a7f78bc2813022ac44d12f0141a9f38034288e1ffffe0ff218bffe5781fffffa0346091513d814a80400052b88aa2302144fffcefc03e3e10e7ffc676b72d20fa681 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b323586 : NoSquares 323586 325634 := checkEncoded_sound choose 2048 323586 0x57ffb40691069c18f143fc0c0a88822019409c02288a5e50c2900c1e1303cebf5d424362c0112f888810b2031fea44432a3c8c09458406057fafe4033640f22514183c3c20077ff64a01812205641845f9b3e0e7387c7ffffc5affffeb1f889fc8110d3c22387ffb1c025e10ad0054203280bea0a3ffffc6090514cf2fa080b190af92a9f0812f66201c0a15c4af80fc46cc84149f8107eaa47f3ffff9803fffff190fffe5e70ffa49ffc514b0998fff04478618945937f03ffffff9007ba0c2c61c9e868bb19f0315061e4b8981ff19440d81a09ffffff256001c491fc450798205ffffffffc2ce3fffe8261e11e91014a02fee0a1ffc023438ff1883fe007dfffec8d4b10fc0f13163ff080d3ffffc0795d8a12772414551183285fd2a0a100409401f073f103c0808c281c4f63ff3e5f89d4c005618247ffe4049f206fea83fd28215048ffffff8071c5462308617ebfd4d05fa1327b96227ffffff81fff8724055809ffc0581fe090ffff02a5c24f79fe6059f1a17ffeb00802b15c6cc004004a0f84c103e80e3e8530fc452084f4de0e212ee3fe25310ffe97fab10fc3f91038898fffc2494914b003d3004e46e6a14f36281ffffd0e08709280782963801abf00081fff8490c7ffd0fff51fe0855862a42186a658321ffffffc1028482628ef3439ff84012ffffffffc31a94f6 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b325634 : NoSquares 325634 327682 := checkEncoded_sound choose 2048 325634 0x70be048962279dff8889bb8eac414fc12107da1fa4403392a2fffffe15b010c689139221451a03fc7cc86253e87affcc7fff809a0bfe3fffff87b1602714004593f1605e048901ef47ffe00f011f1d414010c46acd1fd11b100f00e3f83d99dfffffd6916890fc600fffe57112ffee182505c602fd928468043844828c58fc29f1a090868287f2099cfc04e3fe40fffffc69c50ffd2847fff063aa880207c4814411024567fe834fffffff3f6307a4546408847aa8406287481002d43e8ffca9d04c1d83e2f533a00fffc01d14a41fc65c1ffffe38785009507ffffffe1542fc0ca0fff1ffff80439c007c8ff4f8407ac60643b4fd81cd80e238427a1004168529001137c1ffff82016a7d98a9223fff84377d76581104490d28080f6314101c15920b2ff04effcfec24dd0831907fffec7a94a083b970463801e3b0810aff007fff38084fe8d83ff2022bfffe0ff5f0b15a38311812aca53c410820e204fe5bc810418eca1ff8fa35388074c4f1a59ff864a92bfe90591e003c63a73383bf1a44c0f4320467ffe8ffff01ec00513feb22028371aa902d0d0015d7cfc118c83ec8803cb806c2d0223350896283220ffffc602d059e720472ea06980fff0489e582260a0b065c47168c4bba8809fffc01d2287ffa48413fffff0fcc203e3ffcfe04bfff0b8e2081509a28a40 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b327682 : NoSquares 327682 329730 := checkEncoded_sound choose 2048 327682 0xb42ff40047c21f1c24c105f1a0b47ff813c851f4621f924506ffdc1a20564f205e0e1ff23a04822502023ebfa21049fffffffc0950dfffffe451d4e7c10c6e4111386288a789fe3c7fff093a51186007eba0bc7fda68ffff9411968c085881034f806208ae8090042b05f0079f8cc0de47fe82a501426043cb3fffff0f23fffd27c9484361298bcfc8fe83cfc08e80ffb209497fe0b040d58513fffa3ffb208bc5fffcfb01502a7e410bc88180978c0b70816ac3e188e05bf8107f40d040c90026a00e0be7ff5dc1180293fff11b2681f52829849dfff9026410ecc09fe9e02a7603fe4005ff2209fffcaa0fe5823b61a8ccf09051ab140700f8b408408a1fe14c06dff236978b3e2b1a0310090f49ffffffffc60040528114e492330280464b4e7844f242167441f14161ec05c1e0827d8480047e1ffff11130f20e3ffffa9a3a82ff01783698151f40cd70867fffffb8ff91fffffff1850402e044c130d0ffff5922a0f72c0022a4a14b8d207ff2417ffffc4fc523e989c907fc8903c280090feb74564491161ffe816fff93237fffdfff91424897c50b2227ffffc0c21a0a8f7fffe71efe0561aa142b667f94fffe907f46a4fff930ea33e7c42c8014ff180853fe01ee5cc04244dbfd6d1fffee461095c0ff6204c4c01502c0ff7fc6014cbc030021dcc221519403561ec2690bf64f0f25e (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b329730 : NoSquares 329730 331778 := checkEncoded_sound choose 2048 329730 0x9fd0bf6303fffffed0083f91df900e0650fffff0bffe830fffffe9afffff8b7c847100a2005709a7f407ffcc089440317c31ec13801479029e1dfffc7faff6082a00508cb403da7ec18282dfd00cbff60ffc2c8fbf32a08348788ffe4ca7a09706a3ca10a7fc818d0570c7f7fe0848a82184243bfe091fffde03500a31a256117ff083ac68a984467b4da4008c414344100378c402e0cff9d0161049ea2a4fba0162c17f9008fc08a240c1108e24b84204897fa1fe34d1c20c10813ffe30520027df8b0d51087d01d084b030e9d3f83fffad9405020d3913dfff03298701cffec30ca87fff304925023af802034484eff801a6105706721437ffc6a198053f8c21a0861be00afdfff828fa0af8f8d0cbbfe0e27fff8638fca32f02a43c27bd0507d310fdf1c0400fffccfff7ffffe015ffffffea7fffffffff81210fc47074ffff8290859b33ffb02b884860f5a0654844307d3fffffc4082dcf4b804641629c5c8007fb14d1421106515a926fa7fe5fe40a27ffdff420dfd1f941ed01fe527ffffa8850af1d120e05988f254ffca87e509ff2030c813fd7f98046e42708184292bc027861f1aa4effe38c3fffe08c9ff080cb081b9ef08484ff448580814218f880465924107882a001400a8139055305fffab6d20484438348f7202084abff90fc4a0f0fa027fec614c2e468106dcf0c (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b331778 : NoSquares 331778 333826 := checkEncoded_sound choose 2048 331778 0x462c1e1c1e88ac45ffffffff0402654a6718942054b690528447756203213c7e783a000d82221000316a040640015749033ffde8bfc1c177fcdf9c8c7080941ffffffc020bf8bcac9c31e304bbf5807ff1014427dfffffff680b23fffb04e5a09f500fff32ec848791e304105b43028416414b3b048cef2a0f0031fffffff2151a07007c6a883fbffff220fcafffd098cc082854d5bfffc25ff0878ffd1c6c0067f07fffd5711410a1ffffb1843187d4911c4b0262c9e054c93d0d130282220c707e9b3ffe17f070011178087cda07ff2a848787ff0a00aafffff9ef8718903fe0ffc46c740fc03c105fd31d87e381d0052203eab8a28c683fce05510102a6fffffca487a0f08280a4226c9fffebe84141419121280f8da0a32848741cff7ecc8fd9240407fc35743023ca0bffe022a151f8b08e018ceffe0d3a030827c7ec298c4392247fff1286d3e1399bc11dc8f0a240f840630332ffc2454a86c3118901928343f07ebffffc80164568cff051ff833ce3ffccffe29143e000488884ffff3f060781008862ff84a861e51f805371010c5a4a473fb401ffd16b31cb78466c0620d08269203ba8279486c3f4f8570112e1fefffffffe290a1ffe449624027fe0f3820444848143417fb843f4927ffffc0041b0f587d3817427f0c0ff811f0424045c33e7290be8f8313fec467fffff (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b333826 : NoSquares 333826 335874 := checkEncoded_sound choose 2048 333826 0xf8c1181080c8cbffe20bfd047a3354845c8349b0a363e17951ff128063fc03ffff18092015b03cf4fe4037e3f29a641ffa58e2fff78581b40896007880270fffff31f5a41f0434d7fe804723fffffff2815df804c49454fe20683c7081c182667ff0aa31b8213f4bffe2383fffff00672169650015418feb0ff3581fffd23c10508001fdc5ff2266100f8074f1406a1b2fba3fffffe4c53e2dfa7fe4931c24185080cfffb47fe470006ffe8d42fe441f8dffc131b0a442b3fa717424301d70e63e124a8447f5301ffa830213f80ae6200ea163c486a321280eda3ffc48dac504054288b19c0e3ffff8bc39410ccc115ffa0a14691cb221017fc8c1f13c00e13f7ffff9061c7c226727e1f8c09016243e1629c09080ffc83fffe8fc1c48249ffec080f720bbb61014244a37ffe4a3f9d9d021a050fbf0a2044ec09e00063c5a2040730aff821e5107b3624ffc1e0f481cff69a0139520a28e00821facd26823f80ffc0ffe040f6f130092048ca3e7f96d057ff1809c012c760e40cf8fc8646807801ad047960d837c29d3ffa0d424ff8f9043f4e00320a5784020bffe5c02920bcb21da002e053b28851805830400008730c21290358abfc2218ffc2e534008fe0ffdc7fa828f49e881dfe0b151b9c890aa147fffe4530f81538405b0c2a245effff05faa7c0 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b335874 : NoSquares 335874 337922 := checkEncoded_sound choose 2048 335874 0x158c107c20ab00fd3215c545fdf7e3fea12240f7ffc4a49a20f28100298836a27d219c138719e34454ffffc4f89a238493c10922fe187fffff798ffffffff47fe05e04f82a28c6143f0a7f010ea8e0457ff0140feb09283ffc21dfaf1115844798794203e600d4507fffe93f40283a001a6862fe4701e99fc0fac5e34f897ffffce6a11ffc6000420c0480a943ffffd8e5e01f8c4563560f0506424fd4c00406c604992228f2f19d891cd28054262c2c97ffe20d0e12310051a000e0828bf625c481ff1099ccfffff8c32452bffac02222b0a069e1440683de08f82b80dfc8af03431fe4c2684143c6f440ad1056228728410141a17e6383dfff0fff838488025e0d953fffe114f2abe879ff28ea027080e0c63fe3e5082c44907994047c87fffe39957b5079fd0ffa241fff24a1d011f8e78cffffda7a8ca100090cc01c0ff802974c583f6ad107a84c7ffce19fcbe2a1030fd9ff3492b008700aff00bf2034482ffe530220a4bc118a203286fe32784091e009409823fff0dfc7605057fedff328f6947083ac04084c00620118f8158251581f8f5f167f808ff447d05a408b14821940074b851084ffffff1a54638100b0c7c41f2d02844500e6a7ff0a27ff7b037e20783c83a07fe03be3e6911fb021815a038402828c458262d04825fe7e8 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b337922 : NoSquares 337922 339970 := checkEncoded_sound choose 2048 337922 0x44a6a8a1183e7d16a290363c4484860302c2d451089200b7a3ffffffc15630e1918118ff93ba40f7c5fe01101631044901f3f88a06a7ffce63638950f078f97fdc207ff93c2e46107cf047e5cf09ffe3008483ffc3096908090a192565e0600ffe12c3fffc5a47c81c5089117801efbfff203cf4605f9ff068e810bc095a5479203b2990f8d486012c50119ff041606c4044089bc13fe1097cad444861ffe208e9063ff5206f8d723600b606844504fffe03ffffff0f04b13882f7e60b8085f4007f909007fac7fff83d2348912ffec34cfff09183fc1ff707fff4dd7e50591e10790a880d202fc408e48663ec0a120fffff57f047bf6c5000216ffde18601827bff148ea7e37090425708968590604f87f0c03a0fff50878e408a67c885bffffd01750349ff1101713da03c60fc90038f810b231dc08dc5f94057e1029399c08ecc02980fffc3ffffff026884e2c11285fc71800f815390c4025ae9587f9480359ff34f8f09a3f2084df7fc8ce504538cac00033f9b680c9492fffe0ffff30d3f047f6b0fff094462481ffffffff160af187200a2051e7ffe1c0f1ef04ffe0c3a407148c25a3f5b41056316484a44ffe67ff20fea91f9400bffff06c8990884072024ffc0d1048631f4dd20c9907d3c8fffca77e1f88110c1ff521605ff8e40f00141834a242c98fffe1fffffff9 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b339970 : NoSquares 339970 342018 := checkEncoded_sound choose 2048 339970 0x15019e41a087fffff93068f2ff21c5f78119bdfd1c880a10c53fff8a1129097c390a058060023f34546cc102a458323fff7040d04021a5fa54f9a0828ff7823578621c88c72e87e3fffffffa24d40f17f918079401bff83d00965f9114c0fcc7120560ac084fffe2fe63b91416fa70df14130ff81b900161ff87ffffee6240c4c611f9000f521f2d8ca01c957e8fe81ffffd800c6011c910995393007ffffffff811aa0793a683f7442a81525ffffffff22420033857e2d1553a1fc498f0fffe5000a26e321203c8091658c810acc787ff86206dff8fd3400401c0cb6713ca0fffbfe1640ce8c2ffe241b1c0596048782478194cf0400cbffcc0e00acffff29910c807ee86a1ffc5625e03fd4b40d4f4178a811aa0f080e91400703deb828fffffffc33ff306771ab8a09801510c4410095381100b7fe7b29d22042fff9164a01b2c8278cffc997fffc11a06fc4a3fd80906f794040c83da025004224330f23eb0304165dc83ffffb5392f06075304636821cb069ffe7fff602c0a30fcf1201fd88e8095089f22e80bffd4051c57b49840995069021f7fefe1417f0126b706210c3ffd0397a508f29d10007a2f547f401608d58813ff107fe7fae05803fff682424884b1ff0df101f6379354ea17fffff1766914107e2208ffffe8692087ec903e310cfc8050118f101a39a63 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b342018 : NoSquares 342018 344066 := checkEncoded_sound choose 2048 342018 0xa8ff982738ea3fca01c7f82ffff2414a310af250d82851ff8ffca4e9c815040241690790bfa2408961428e1549ffff85b8a0a721fff05dc2c0f8a1790523e04c22c7a00263ffffffff83fff292646814005317ffe4b27fff910c8340884265a2bc0310be42f0fa0c8a7fffffffe1072cd08d5158fc810019ed07994403f0485ff60a10cbbdc01189c7d2050a90883a65882b8a0ffd8b4255012a031f842e470c2408e108a1497ffc64a3a4092b4383e1bfc0ba80210056302177ffffffffc0818197f823a74e8100910563c460078fffffffe2591fffd3fff80f7ff8d478c30882511101a500a33fe747fe07f6484b8800281f22a7ffd8053f97f29f3d2e021a61e1a219f0135042210e27ffb1f430085f63f082c52102e0ffc998141e01817a6a88298793e170bffd0808c21fce9a80fc7fffa03ffbc40211929fecec62824a09ea24ff7ff900998866c0bf01ff052319abfff001ff828603ff8ff9900a13d4142c9e6b8c64c0103c541408940e11f4a0239915fffffe051ffffffe4d1fc0252460a90f3f07c10fffffa1d300546f8c49f37ff008c4f80992206342365028e60470624072a84133fe43f128f7b008ffe84450203d0e4ae04c00da7f8ff494bfe08228c144b080fffffff1ffffc3c2ac30b9150580054fffe329e231c07c9017ffc7ffffd28dc7f822280d (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b344066 : NoSquares 344066 346114 := checkEncoded_sound choose 2048 344066 0x154fe065e7c0f81033281f2e0a8602d60e348a11ca0fffffff7ff9c211f8209e164ba228c610ed38403c6a85228412230740bc0c732158a4209f9043207c2fc308fca27af847888837dffc153fffffebe42140a0a41fd507ead0a403ffc0ffffc02e6865d22f87fe34b2610101719b00ffffff8c41404baf81578c324064100fe3584059130a1dbd1e7f07ffff636678ff3c2606403e615440ffffffffcfff3fff102615085202962181671e230724056cb113ffff1d20f8e408d59547fffef8471fe781c160f8aa0200c6612cc3097a7e8c2417fff8be7042442046800d143c50f95ffc6405e182aa7a1f884f3fc2e0bc623214048707c480a004ffe1afb1511e90c33404270e511c9ff97fffd011802143f92ff7815806c7ffffff84104908a38b4a106231fffc7ccba623ffffc4cf850fff413803398e198c0124485037fffd3fd45240281bc29107e9035d37fc220111281e000c37d337c24e20fffc471b0f890f43a91dc7f823361417e01e3f9614718abe32333ff8819a04091ff4550c8f415b5ffcf28d7fec01ff99a00a1f58410281e0038d500810051dffd06ff88a23a92a41806c429cf203e5fffe683c63ffffff921cd0ff55f4389a025418e3fffe042a24a320d48856fe367ffe7400181ffe42e1c9128cf45ec0bff80105220ffa721786b3801fe21ed9418700 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b346114 : NoSquares 346114 348162 := checkEncoded_sound choose 2048 346114 0x4e4e408e077de32432851fcd8204e3f1a4164300dfffe1401f03eccc097fd85000b64a8922054e4d5304bfffe011b2e22a407a0818f801dfffe10ffa82219f890d4147fe8b19602a548003f824279085c003221ff7ff73ffffc7cfe4206d2c1110853c1e9b7fe8fffffffc61421a412c88c470fea60e04fa5318a143c0ffc4a907f4bffff20fffff87f1140311f883d54a70650bff188227f0301d888d80f002a86a5f903dfffa12231404327ff3cef42e9f8823680388f98151f1a00a85277852effff34302fbfec1104754022847c5fe50ffffffc7ffffb026482e3fdffe142c2820737c658048185020344711075d87fff0e054273ffffff07fff0a19710bd5f823fc78158d61fffffff2b122900569f78043c7310f4c01433ffff1141063d95d26fffffffe0487e2972bf801483120dffff80520099ffffff7807e0c144a278b0190d7947f9f068fe40940926452f0da2220346d024447e273f86425093c89fe30360060a4007fcba5d027ff221843410700b27fdd40d04847fa1ff15a1100c390a1222ffe8c9e4b0509df192c610401df8ab158fa0f9f04855809eff60514854481fffe3c43debca7fc0443ffed447c0a118ffffe0ffa47e33ff09048b03cffffc6794443d188615621fffe010e8286544850f2801317b4030d8fe21ffd12c41ee3030905104c7ffe0446311330ee3ea1 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b348162 : NoSquares 348162 350210 := checkEncoded_sound choose 2048 348162 0x218e115ffff02056180bff96584f0644c3fc034fa084247f88c1f4cee10a0ac7fd018fc89a3840b11e3a9088c86c00c31f7878ff280552e7269fb42009e51c85028dc06e40940f0e7fffff410cc00790a87f0011659440862affc6f820f441587ffff2bab8a09fc35412081e794223ff0920f7889bc443802f3120b1f10f24a0fffffffff140b48124c7ffff0dc9e07fffffd3cbff0927ff60cb0586ffffe4c0824c7f7bc08ed12f782625e1463783fe000fffffc7fffffff93f3e63ffff48241469878c23c829051f2258bf117b7250360062010912ec72558c0ffffe00e1cb431ffd49fe4f4032c78057fec2b93a1403c71e10aa827ffffdff141f337ff925008ead01d03ff04f40ffc3215100e801c6293d31407cdf2d6014c1fe83c4e87a9120fb60448462066bf6f00933018438fffffffa02480a568079438342bff33fffffff3e44020b47b4f8a867fe34468047ff3ff841dd424fc00bf8b09fb007840ffd39b89031c31a81635069bff92182a1fffcb27fc12080830e039978044ffd88384a8628bfed02772018c1017214129841336be063f808631412d194f81ea9201801ce45fffd0041144b88100078158a27ffffffff07c6e15d143f28e0c682b8426c805a4809fe4887ff059a14401aabfda83e5c94183091f052c8204503d164ffffffc6055050c811487811bfff (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b350210 : NoSquares 350210 352258 := checkEncoded_sound choose 2048 350210 0x1862801480fff80cd7df82230aff29ef870320bc561d78303f2c1bfff9dfffffff3ffffcc80dd42f2e820407a405118122ad8506ba0aaa3a20a843ffa05ffffc7f147ca2a3c3104465443fc0f3c40900a4a84471810439241bfffeb0238210f05b490847b124194409fffe2d622007865c2b7f1882034475c8260020342812f903cb87ff9f16884543f40089508a66fff7e2704378c7fff0d305104a58a03e3109249d700897860ae066fcffe512302bd6701af121dc83c260909fffe1cc7e87e4d785197092fdfb00b8a355fc7ff8507e01a803f8885e3ff810017d003ae460a447fe62389a209323999ffff4e83c720a0024108018a05c2050ae23ffc00f612876fff7128c381a604c2864708523fff309ffc64087ff847fe649020fec1423287fff0ffffe05ffffe1fd92a012531fffd0b9c07eff3ffd2a7c901250871b91c9a3fffd28103aef122fea72627fc3f0044ffc3a801862487f8de616393fffea10923744088bffe87ab7f20f8178df8fffb7111c09fffffff1c117ffffffff80023fe0360678f517fffe66c429b0048a25b0093c9ef0a26226112fd421a0ce9fe7ffc534ffffffffe1485041944c50fdbfffff47ff83fffc63e01e313f8d1f0cbe288a07c4ffe4426220f570f4f0d11404581508300ffcff7c0cd02992287e4aeaffe7100c813a892207ffe558292cfcff8523082ff03008ea0b10 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b352258 : NoSquares 352258 354306 := checkEncoded_sound choose 2048 352258 0xffffe04508fe23183120d1c24e3ff44e450c650c34200f511521a00813e199e482ffffffc506414723c5a2541802660848dd400944d125f4cdff6e3fffffff9561f5c2248fff878a1012a81c58200330c7e4188019f47ffff8e5047d04e014e51c1fffff2aa01c811ffffff1e524cc848641ae04a07999200445ffffe41486004c0c5a2ae9fe1d1a4520898123fffcec627d303f079121fc530160034044054d202c516324298073ac56463c57ef007f416021259b0a47d854f57035280a80e92f1f06584884133309fffc007ffffdf0ffffffe70962b098f01428893ec709588189a518944360847ff3dfffc098ffe3fffffffc352024846e3fffc327f3038c69855606619ff86c01220e898d0050627fd1fe00c209469ff801680ffc6a123ffe0fe67408889a39947054444104a0607df01b20f140f4584a5fa60df9413ffd3ffcac3ebfd085e6cfc4e424f64b0231fffff0f01f0a842550a0ffee01ffe303836e1a85f8497f823562824a124003c03848a23fe7ff1e2c283c0f7b087d21107a0ffe015074b16ae003f420b1a06ffffe2600c30cdfe0347e10cfd093fc4a1a840ce11fffd0f864e006126ab154307aa4df604710f83620220fdfedcc0800168a182063dfffffffff010827fe5ffc38a900f9610ffe28fffe0292c8c9c291483f943ffffffa2a22201c (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b354306 : NoSquares 354306 356354 := checkEncoded_sound choose 2048 354306 0x47ffffffa4150c46210835fc190f02e00ff804cdf820ffffe9b03ff803de301787d18e4ff81631812d811d64aa7c2d2f3ff1c854083fc783ff8d0881305f08fd8fffff17fff602043fffa828817fc04e911e227fc27a002fe0400e06ffffffff9381110ffffe75bb0af842250462084c61eff1113a7f83e3fc7c211330180d0f1200466088bffe2bc729460c03d3643fd2fe08942fd04005018fc403fc3d1aa08e99851582b0a13786ffe09c108861fffa7f81829fe0e802a7994a27ffe07e587f35015901165ac80d10f1923fe8fb92200158407ffe523fff8f4c3f0084bffe5d169202da8963024c0420f3f277087a0206ffffffff02c545cfffffffcfff0050563c4e0175ffe29fc40920163b140968092c605f93f307a34a604883fc107a38519404dbc528604ff120a3ff0081f3fe52ffff16431437e3485000090eac1091fe10909dfffc83e23a545ffffff81235c1058049fffe11fffffcbf7c062f1892b0f5fffff2a8c47a1496088e2f32920a8014423015fcaa3142440e3e19f02b9ffc818c5302b020905248fffc3e00ea9a0dffff8201742b5dfff8290d90b915f1b2c20f507b0ff8151ff04a30fa40ff8110b4c54f27c897c44031b50f04450089c0f12ffc411ffe580fa3e0883f8d3044443f4645f3cb21900423924b10445aaffc407fffd0a061fe863fff6f270fa6507f1813 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b356354 : NoSquares 356354 358402 := checkEncoded_sound choose 2048 356354 0x46be207fffffff9487583067d81c5ac409855fe843fff88418617ffffff7140875fa4472f4140f0c8032500e264cfc427f318948423f1583023f1181fffe7eaf81310171bffc404a1f0a05090630474ff81f01e02481181209c298b01fe00524517e0b47c41a27f7fff21d901a4100187c886cfc2273ff9fffe087af02f0c0b218a3b01113ff9fffffffc081407ff18ffffff7e1ffffd83c3e033dffe8bfffc74140fa631fff01446068430b018609be62808f107800a83ffffffa3f82ff3008affffc21265fe87e27fc8a209a47fffc4719f0f89cf006125612081c5f82048858d020018c28ca8b81810406c7ffffff0bc4fffffffffc01e5c00210283c8fc3ca222ae7a0c2b8e10f7e448036c11ff1001fa7c015ff17e4e6490b8c147242ff91026f433086cfcffc08dffcd108d307f63fd028081f00f040c63c03b0741187f02c7ffffe9b841380fff0ff00a7e9013cdc3fff18000415313fcbfe07ffffffffdf41289409f107c467fe1021ffffffffe9204bfdffffea0805008a19fe7f042c21800ffffffff8d6f0a801c304a0439e81fff9ff10067bec4a05f87ffe77f0be2828ff8164fffdf18138f7fff2220a2d5c5019fe2447436041310ff45c809c1030642e02802a45c3e9282368f8c503d2708fd2e41f05092e0afe0007f00ed7e1ffd3d8d05154142d06db853ec4007e4013fc5ba0608009ffec41b58f8 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b358402 : NoSquares 358402 360450 := checkEncoded_sound choose 2048 358402 0x41e78107f9411afe4e4244862fff1d2239ff8a4f1ff1bdf0a800057ff788e20d34432ff278a0038ffcb07814052c3e4820830af0466ff8fff008923ffa14667144c0ffd3940e466003ffc37a3dffe44942b0de04f8ca87f10783241ffffe401186c7fe5f01e10fe4b1058003747e0d3e4a4ca0984017fe1f090a3ffc74bff804e421fff90463e1628e50963e650af31ffffffc03ffffff10e13102f904b0fc04012a018bb0024117225bfc104054ffffe90006f0b8fff21fff001c10ff4b8c18fdffb4150c0a8cf025bffff30f1dc203f340b52322913b401ff8f8a0934119f8106046019eba13ffff8c200a0e3113d982953179bf64f901984007f99984b4a7f00200584c7ec83c61a1395c3ee07e30902012cb207afee187f880fe28446a1d763f010e2e0841d1961d302fff83ce61be101280401604ffdcdace42545d05f80f17ffd1970247e021bff9e3783980843f1032197ffc053ffff46d267ff3ffa33c2058fffe0d68fe1ffffff0547e820062c08bf009f89ffffffe888804f8410863fc87c908c8e80ffc09f1ffe2962981ff040f0b023f8cd086c17fde007406f1668826104ffce43fe3effffffc14700442188e0ff19091ffb408107a08071b2be7fc05cbf908844e2fb30201fffff0fffce224ce984406941ef9fe3680281b631463f840501f4fe808909800c821ca2 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b360450 : NoSquares 360450 362498 := checkEncoded_sound choose 2048 360450 0x427ff04250878cc1010b8d23c8effff142786a0e5178730407c1204bb9c503142f19c0beb808005fcc2ff20081efffffd829e824021742863820ee02e0098fffffffe02a5714884424463ff90ffc3d00c8dfa34b002204815fffff6d000a0040436054f52b231e0fc4417e1064ebe14009c181bfdffb198f17f80c784580767fff87ff41408e7e9fc306a18a01e9f1fffffff0d18ffffffe106650ff63b89f987c04811c47f8954b0228f6abc800089e004c87067fe081fffd04bf008c807890ff0c040133f051c68ffff0fab8e6428169f87ba41052e01fffffff9b0c3e34090025ff12070163e7f78070b790a10b7f08c0067ffffb6707ffe7fcffdc85cffe78bfe600954051903ffc605fffbc3f25cd0036a01fec012720a3e08d80f2c77f101002f0243011fda70ffffe5c9863e27e31d060a0304144745970089fefc3f7122c80efffe39e807c7fe41fffff59ca08f828efc1ffc1238a4806501682270018e950fff0c406818c1422512d360200280ffe3e7ffe54c7f805fffffffb901292314089a19407fcbfc90840dc3ffffe25047c3247fe2871a40aa86c3ff8423ff8253e221681fc060cc9a6378018c8c5c87823012c810e4974e0155fff801284011c7ffffd08c61ffffffe1048532e4081ec0316204a74fff03308872139f02f381511a4736843a0de12c088c (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b362498 : NoSquares 362498 364546 := checkEncoded_sound choose 2048 362498 0x152b27e02b2438dac4449a01fffffd8087c8c1ff0718ffea838c06cf0c08012f243578c3e9b18829c3a880ff9c10f7fff9002fc7fffffff83e207ff930010429838d3140551e6286306f80d883f0fec718fe0c4a8404395e42026046826212b9f0792b6044c42b112f401c1f087201629f90537087330d814471ffffec0c417fffff1ffce04245609304ff90407ff03fe01a20e607e0979ca3fea9411b02e2fff8240239430dffe7e410a34a3ffffff8484018ffe8cb0c122242987e48143d6a390404322d43c1004209202145c03c208473e1d3801b2637ffc1f8e2104c6011fc403e380af0487fc298242201fef95224c02011ffc7e09f7347f8c4014711357f00cbf8200f2b2640ff1d83d4091abe0ff8c6aa7ff8a0182050a94fffff01463e207ffffffffe40a17a3e20c0d08290a1fffffffff4bf4c02043e0e21e2888e01f0879ee5d35f606122518c5185210b10810d90fcf021278fc41ffe5ad0a0fc41efe48541127d024e04950328413fee20fffffffc44ffe02058fff40051a50cc131c8181210890233fec7fb0a461081697fe85200decb504e7e2181814c7820223ff47ca1b6f6991faaf3fffff9efc80404259391801897ffffc28ffc1850065183fffa627fc85034640e1c4308246b917ffd3fde0c1413ffe3c81a6547c2527658423 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b364546 : NoSquares 364546 366594 := checkEncoded_sound choose 2048 364546 0xb804ffb3418fffe0ff482c83fc10c083e581ffa980fe0c12b3064ff3ff1c22e47e2204a694228225f7fc043fffff03a33235604901060363d0482227ffea28e5a40b0c3ffbe204820738504a4045015e057e3ff84660a2ea2f826234211c017fe53e10888f9a0412fdefff5133802d0ffffffffc6427ffe4280844520447ffc28ffffeaf404602fe281ffd0004028ffffffe1486005ea0d06ffffa1911c57fa3fffffffff07aa2878fd41613c7ffffe61a21ffffffff9143e310147fe2043154848883d221d8cfe0a9fff6ffff86664823380357f0d1fd02d30fbe0c103051fffc4d42324d4324d21b73ed503003e13fff245c38201b3f91004c1a84f090d09fe03148f9034a0ea5847109d013430e0e7f9ff1034a4c7c17fe44228860cb4162a0681a98c2021fc000ac8e3cff18832fc07d9ff47f1034017f02c7684603ffffffff1a70824c3810d58f9441823d023c5884af7a00f00d80ff8aacffff43c48027118c4487f14654027e021f08f47dc4224a34fc2c0ca1d8b42dc007fc7e2714c080c20c1a400410fc9a2c3e9011fa91fff2271df9c7482fd012f27c0f8a0820180147bc0fe7ffffffff9040a21ffffffe03712015fe71c091ffdff16083b1ff822406164ca1ff0116817f08a37ef849d34600cf8c153ffe2e1004e2bcea800f88040a82299ff1962801e9190 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b366594 : NoSquares 366594 368642 := checkEncoded_sound choose 2048 366594 0xe7d840be008fc7c2cf807e000b1063fffffff88828568f47ff8b1f20aa8834bc00c0140967c028c5e1ffde007d2934df20dc01472407c5f682801002b03fff45ea10f8aa1795ffc04020cf8ffffc9a041e7e40cb9203c1d0f04230809ef207c43fd1f8821943c43fffffffff0c111f3ffbfe002c4ff2107daf6c304f107ffff96073de4866028fc6801f9005def223ffffec300012f2b53fff92067fd550c114fff020cba5fe18145840b200583fe154a0fffa413fffc3c818c0fff337ff9787ea001fffffb17fff81a03c01e9a4f8479df01430b627e123e1a3880a29e0d224e1092c04b0ff8467fd70b8333e1fffc602933ff9e31e08ecff121c7403eff0f96c0110031813ff120323c3ffffffffe8f810bf00d85a074045b89a1a46640c5334027ffc1ffd8e10bffffff3ffffd40e4c2234060d9c04816078fcdffff050784075411a22e1c7c58f823b2480941f8b43f7fb1fe82f8bff9211c18c470879c0c50101ff0c08319f4f867fffffc850a10ace2233f4371ffffc4fd35e81379f44220975403fffffffffb3fe2c378fc07fec10602410018431b93ecf8c4184515430fff820624263c00031ffffffcd1ffbc470c90d06640b878f9c7a04449e0a5053c5a1fcd8408e9a47fffffffc9c0fc64247fffe931f8044bfffffc618547ffc0008f0250221447e121e87fffd01e04180629004800c84ff1801d2e0ab08 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b368642 : NoSquares 368642 370690 := checkEncoded_sound choose 2048 368642 0x18cd8514d20ff64043025c047ffd5c035a46bce00bc6003df863c0d46314230ca003501a600e179506143240a88253105d90424c08c6ee344427fc3222913fffffffb841c9ea2520385ff3f8c01ec830010d3ed2622402ef342881e7ebf84063e27ffa105e38fffffc0198ffff071681c209892141436b001fe00890a5d057f480fdc7f1e10813c380e7fe047144f336b63fea288510e30a03a870dffe620ebffdcb15448023848209907c37ff4272439806118142018fa8affb050071854680473e3c40837f0890277574817a402805452272211ac383911e00a805203dfe0a80f890cfffffffffe3242220dfb0423ff8a1fffffff17e802417fffc6ff0603c473420cc3fffa0780a105f602109b27f49e0ff81078a9c8006afe7e11448436649c7c21103e72a60481df6141784294e78473004ffe810bfff59208867fe9035b080d410cf21400c013ffe5c157e980e106744142f01de7b245e9801b701c0898ffffffff13fc5291071a3bfe324382e5fffff0411d3ff10cea47f009e261c788838541e9640c1b824006300ad1bc20078750f51853bc644a7ffffa3cc0de1be0ffefa45c0250417b4101fff8ffc30a614a0a1fffffe047188431fffc4490f23407009eb27c991802205fe050e600aa1bcba67ffffffb231823f0d8bccc17 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b370690 : NoSquares 370690 372738 := checkEncoded_sound choose 2048 370690 0x9402d14619dc45010474c181c571fffc0998150cf02390303ff04822d58039ba0bd931e31f888c0d4c401fffcfc102ff0af47c8ab0a3c78006eaa7f8fffff809069f8cc43fe67f2c3ffffffff84143e1d03790548242bea0618e109d43ffff88e447fffffffe2824680fc43ff0cb0602191df834202001427fff985105ffe01a617090b20fee348f891f1bc0b4090407175103fa30c00a54d0a4fffa163fffff0861ffc9b277f622cb803ffff0073c6c1480997ffe01883e86c04286680465f88232c0803be27fe0a1fe03ff9102e4015100b286958a68287fe9a504c0188b370c3fc7e3c12a48020053e4300495f0955fc41347ffe17ffe104cfbfa1497e087bfffb017c7f297af8d2083c99231e2ff98c03783f0612b8fffd40cc106441e060cbc8ab460010204f1ff196e0581ffffff9c20580c25fd1ffffe149a80cbe3a8413f800bb821f130400d2ffc108c3f28ba0ff23f9031217faf87c0c05ffe32cf500711c5fe7fc4082100a2fff903ca490d108fffb899fc0a09883ffffe3fe7ff30d303dfbf8020205ff20386f109430c41497c03103ff857fff5879882d1e25fffc07fc520743f18fe10b07c053fff7fcd01ffffffffc59a287b03502429fff1e0fc3fc21373a3ffc0004867fffff39011ffc03dfe7fc209002b1f9021fffffffffa61839e9884005c65329000f00e6390f9fbf40889088 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b372738 : NoSquares 372738 374786 := checkEncoded_sound choose 2048 372738 0x18188818b134bca05d220a015e24878ffffc3440329b49e3e3100ee42b00209f7fe051f0f4fc421a0b4200fffbeac888401e00a030d05f90b47f3b8a818ba003347ffff37011ff81200a6ac217c2c1ac098128dff80c4a01c24a20240f11283c6247f01f29616758c940853de3800813d10f13ffb1ffff91945c3ff9f0c21c84c7ffffa043c93ffff2ff9a2f09017ff10270629d8558dffff7ffffcbf0348231fc15000f97ef82a294044b0580c23ea57bf87f8b8d04ffc4c4b0607034c809078c381a46390a0304221c61ffffff61450d640fffffffe4a06c40148bc89fff100c1fffe540af010370138593944091b809e628a4209fe216248630f87c053e97fd41a3048803fe00aa7ff82154104061fed42a70467ffee08b2283a22ac4f87fffffff0043807ff4bfac762104d102478394633c30034fe307f17f935732031a811883dfff930432053ffe1d1210463bf1fbffffffa600901601ffe3cbf813c7f3c20c897f1a87d8284c0238ff14e0207ffbf958550a07e2f1428c183fc01902101123fffffffe22005283ff96c48911697d1d1fff1a60c0dc434227f3c011033fffff40432e01ce0ffda7c0321ff42280ff8883ffff5ef4850c89fcbf03fcd398419c40a0ffc2218c071280736410615747fc8c8423ffffd5381f01fc0aa0ff12410097a40070f87ffe2 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b374786 : NoSquares 374786 376834 := checkEncoded_sound choose 2048 374786 0x2405fff10a63ffff091bf894803fc306a0931033007a2fd91ff2062abffffe0240ffffa4c8586f838bffe0966807d14343ffe81fff4eff126e4905b087fc486f84c0ff4c5097e30590fffc3ff003ffb100c11300e8e94261fd3fc90ea1feb1ffffff91feffe63c68780011b02a007ffff123fac4398cde067245ab2e08fa2a4b014d004be0400773f7d08cbf2285022023ff8e82fdfcf0299f88971fe204400c06c7fe23591023091fe6205ea60cff811ffff3fe20486f93140175c8fffff457fe16c7f835444e0482f887c3004381e2201faaa860e81fffa31a32850219066f00b0100ffc602644580fca186100f3c822a2aa08c728c2806107ffff32ff1a1ffddf0c1b3001b0fffff893c2ffb11038882300350dc8478708719de904610fffff001413003ff99d6807f19785fc6e0b0052410ab4106217801f4901800fff9ffffffe9807dc4e04f051ec1fffc80c7a27d40ed7ffff81ffffffa744a00eabf00138807e0166515c7e04fffc3e947001ffffffffdada005ff82c7fffe12aa0097ffa387893c04814110ef80af04000e8e9e1b0f020026b628448a030234064fffffff80549ffff0fc1c05d98510046487ffb9847bef91086645c03fc6544310c1004ce4c26fc2bcf0107fe7830202f1c0c8d789a3c48aa1221effc3ffffffff0009209c4032e201317f05ffe47b63e7fff188f00a0c0e (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b376834 : NoSquares 376834 378882 := checkEncoded_sound choose 2048 376834 0x1fe401c71b214f0069e3fffb400107fd18fc03e911f4578a51ff30904155f008c439a01d87821c08c442b91e109037cfac32410c660a3342042a801a58c0a3ff91ecc03e3a4607108f0465fff8d0580c1a034fa0830c3a40000f0ff02a4056023aa00137ffe1bff9ffd867a80243f09468079393f0b836fb84104399a0f7ffff04981ef8a071e04f67fffe10720e0641bf17ffcfe0d0a7c660c32c9c011210ffe1f2fa326f814fe8c304c0828923ffd07ff32ca05f0100ffa0201c501c1ffffe05ce8d30984fffffe550250525ff0095c00885f80463f002085424bf8b5cf9872087fe847f2d18534a09b89a1fff9cf840073ffffffe08084131087960ff0088ffe20bfff9087d9003ff607864830cc74690c020ec8d447ffffff82007847c507fffff9506088a1d189613e73ac482bd807815c08e7ffffffc84c7020ffc0078a820c1301469e3ffffc3162cb001b1ff02b3150fef243f9ffff2fffca7ffffffc0b001089037f588215ff9a3064240293308c444f8c11fbfc823fa03ffe3f20fffffffffec77a491fffe328224145e90e5e14620119007ffe43ba0080027fffdc41f2c00bcde24284fe007ffd58743180170611244ff7fffe1ffc5febffd007fe020409b1f17f1c89472a1025291e7228404228543e2fbc27fc82983c31fff817930d02008297fff982c0107ff1afff1 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b378882 : NoSquares 378882 380930 := checkEncoded_sound choose 2048 378882 0x6e97ffffe27fffe2509ffffffe24f30c007c5a082ac2021d32f6a1289936021f03839fe0a53f100261913ff43833fffc7302c0fffe1e2542ba028b08e3084690d1c6c6fffffffc7ffa2a461d43fffffffffd00c009c8ffffffe16710006fffbe620782042c42cec8561ff08fff5027d7ffff9ff8f030a370c8687c03f001c51037001be22a7fffe824639fffffffc7d38887e102ba854c0419f888e21fffc270a1c7d1d00fff3dc03c4620f2880501d00fe1608e87f99199ffe80741138429e08e7ea2837040ac3ffe61ffc98f24342c50dc2e1ff84410a23ffc2052e1bc0c61840a4e03a9fffffff040c5fe4f003ffa379c643070fff141d6fe9f804c082fe0a02305a1fff88483fff2834f61aae0289f086a0a1808fffff881cff1f03ff8c014af80feb41670018fc47e419054d07fd088c7ff900036a440e5861f8a058e072ac1f13fffcc227fda0fffff0bff9a048075b119ff23fc0f80a4ff334119296120dbfe086ca2447020a0b189d878029450ffffcc3c3f2f20dc7fffffffa0360454d600a50f901834fe094116ffa20021c767bff83001193baa9020d84090ffffcd9fe0a63ffff0a0b81000bf1bfff58204f18f00d04cb7102f19272003001ab7fffff366262b010280ea7c0fd3cd8686fe98e017fffffe0a18910034ffff510aa133fff7ef6792b803f9c302e511e7a007ff090aafff078a7fffffc881830204c51b543e0 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b380930 : NoSquares 380930 382978 := checkEncoded_sound choose 2048 380930 0xc024598f6207ffff005ffe1a8a31060fff01013f4408af0531247f081288320025810505c320c140014aac647c4e0864271419262e085fe1831e3b5c3f6f2408f82697fffc48113380c21e101dd07a31600483fffffffe8fc83d1fffc7e217fffc2154237e26231c050208fe3f06921c23a01213c642621471080e44850e6ffffff1e826007ffab47fd21a4208544a12900a9e1827cc9224b11fffffff00ffc6147149cbffffffffcf600a44311376d3f1ff0529107ffce4a2c83d0fffc83182958304012ab27fffff7e87ffc61bd03c63006622bffc7fcff14e3071ffcb231100fa085fff1bc80814d6c81c6383480a202e01ffffdf3081ffffb2ffff114cfe4109429be2402507fffffe1f8837ffaf80549e78303a022ff911f80043ffa0583114838e515f0ffff900f3fffd40dc608c290a80127ff301ffd003fe824e0eeae32a004a788491fc9f08291100fa7fe3ffc02afb1a404affffe003fffffffffa1e1a08fc4b064384121ffffffff8e2401e01ffffec9090021ff9032be4a46300819e361d98242402ffff723c9e184301ffe8c82e51de48ffe248b1c0cd00917144ff6a07abdfd0504008082789e403c7283ff88041d190368ff107e1ffe4e0bf192e903c4010ab0631b08fc5ffd031008f22309bcfc1982fd41e41dff82fc30c367fffff1461fff123f2c03841268fffff07557c08c004c (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b382978 : NoSquares 382978 385026 := checkEncoded_sound choose 2048 382978 0x70f80ff7c1b580b8a1e3f8fffffffc02e614cfffffff910c5a02245fffe7f97a28c61fff9130104fc14fe287e3ff9211fdfe0b084064187a48cc018e287fe803dfc79c15e781fffc00657ffb8210ff3f5e0f407fffffc0060ffe0ae4e80601fefe564a0fe0201c7fffff8807d3fcb07ecdd2100a11248fe2c063844d98b1fe9f61a81134013ff5d00ff8046f042ff0692ff800e7e017017ffffc9411c10e202ad95b4004e3ffffedf2fffd303e0a4a82620540fff8707bfffd208148a1b3b4108158a02180ff35067cbf9fe207478541383fc3800b3698851c25a002d7f1ffffb0cfb085801e183242500432ce0083917839f47c098246f0f8814ffff81e3fffffb0a23ffffc8900f44d08fee7221fce3498404f4038a03e27068ac9567036c07fe050caffbc200a42cf0ff94020a877e072610e42440082f177ffd140607c61ffffff09a22fc609ffd88087f107ffe0e83f80846281b4bff1010c5ffffffff2b70210bce29e46501fc4200d046fc12c407146fff8e190433da3a0fc4f4bc6a2204500840266117ebffe01fffe91609fe402905a0237f840f09032a6ffff8602d007ff010b58f441ffffffe7ff2858e10980301b8a47fe04863ffc1417810a4083de0405fff83e2ffe7140099ffe27ffffe1a62a3a147ffff5e28163ffc046222f9c4418e42546cd00013c2e051fffb3443e38070bfffffdfe4ea8f8c711fffe244 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b385026 : NoSquares 385026 387074 := checkEncoded_sound choose 2048 385026 0x517ff90101305113ae044d170d5fc01580461f9ffe0044fb03a11101094e38a805834746aa402affe7fffc401e7405320bf1ff4c7009fffa1ffbffffe35021380b08483ffffffff10f2242011908803d977105a4981bc0c7fffc7c484113cda1ff30062803402402aec907c8a03343d7fe60490063fbffc1071261e479f680a7fe30e87021f8d11876c53c23871d262aca4027ff802138607dcffec9fffa34803ff20cb94a1b1fea3c4405c7882e65108c35860313c3ffc1105e110f9c585e211c046b32cff1f4bfffffffe42fe3b12b00a47a3e03c4707e410ab0bc6f10008c0a0358f1fc502c18ffffff9fcd0318d3ffc27ffffffff30106854029e3e40c013f88e63cac0058af5a38e220f12884f9c9174fa5927841c421fff1a4800080c4e041fffa1638ff1d2c7fda0aa2032c7d8f53f803fffff901fffffffffe1a032fe0121066e3fd0e2240e23f9082a081bf7ffe084f4607fffffcffb70cc7dffffffffe08019a260bffd201fe20bff23ffffffff8618f0d12e01fff1a7c75e0810fc07881858bc83ffff23e06204ff0d1010ed47cff8228f319c37ffb14e210bff414085f0416088fe8217ac090024c019ff90888acc20bfe744aa4fffffe413b0e303378720218ffffc3a4120003faffffff029e1a5d3861f1fe21bfffcb2040050297e3083c82427d1fff93c9e0c830d31c0948b87ae0b85031fffffe00c (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b387074 : NoSquares 387074 389122 := checkEncoded_sound choose 2048 387074 0x43ff0fffffe330065ffe282e7813241000208530e0cca27c7d85230530c7f80883e3e2486818d0448cf73ece8f0271014e726640d3c8938c0efda00e1586540fffffffa111040414c1fffff950105070938a5c131df018e47fef21c01005f7f7107c45479e806167bfc4074aa10463ff800027f40400bfeac03bfff8613ca5491a32484752c41fffbf9482380501c50ff67ff0dd0fffffff0f0702206617e06028fce080c029095fffc30240f925c327fffffff104fc1408fc0fffffffe7c071ecb361466d1fff736fe007e23307908d807510b1a8675fefffeea3fe4308c4030680086fc6ff19970910f0bfe9f6a8f08f0840e0c0c1b2040f810a848fa083f249571431ff808a4847fffffffff5029e3e4bd11013c12bffffff27c7002160653c60fc4058921ffc601104b7e4b03ff9007cb7fffffffff81093ab00a4a0f8041ffff6201f02d19f4bf431fc03ffd103081344070081c47a180088b6016bf1e184867a2410289fffffbdcfac231f80631182193f65ff6438fc443ffffc145654026e423810f84240fff0900f8be0cfc6855010ffe4f08a60093fff05f1a7b900079111ca1417118228403cd05c3e5e087e3107d323fa45082fffffe42a7700a56ff0f7fffc7008b8080633b40359fe80288ee7d802c30e18871a14c50ac3ffba6fd2005d5a031c317e207ffefed100 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b389122 : NoSquares 389122 391170 := checkEncoded_sound choose 2048 389122 0xea5fdff8297ffffe075c060c08c3489280a0494ffffe046bb8406440fff0097ffff07bfe40cc6585f0c9ffee02bffffffc0dc114ff0487ebfe4786a90c40e1d3d04cf7ffffff05b390e09ffff20c26ce3cbe15e7280b96841a410e012ffffe0e30104e0087ff7e286b05821ffe72f08fa8107c4f8a96a04209f7d0059c09ffa442c00b0081e01b800ac3e8ffffff10e41fff5e94d21874a744c9580c023e84425f598c60678041ffd153fff212940e2b030643c29c85fffc3c080a3fffff11e3e7fc4f818d0bfffdec004111bff94806a24508b0012fff560c07ffffffc3ffd98c1fcff909c0482059c7907fffd1cf60fc6408c2737b0f32e2983188302087f9827dc085e80c090243b784515421bfffffeffe860357ffff27ff927fe1540163ecc05d01e985020663fa039fefc81ab0c5fa400bfff8152434abf01d180f8701089adc7fdfff8030613180920bc103fa0b45a3f8277512336c80ffffc0ac700ffa68f08c3fe8050635006c5a00a25868fffffe3192100efc8232503ffd8480ffca1f3c8e0e20abff008e3fffc7ffb1090311f1e42023f8d5fc8ee4412380f791b1e20e0fc59ea24be1fc898bac7f1ef0d1ff92fffffffff00ad610fe181f8909fff4f8858a285601801448571ffffc098972348ffc0680161000ab1ffff013cc3c880584091040fe53f2940d7d36407e27e149ff21e3fc81141c13fffffffffe099e41ffffffffff (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b391170 : NoSquares 391170 393218 := checkEncoded_sound choose 2048 391170 0x458003b48431923f9119600223d78f447fffffd8804b0a8e78e6727ffffffe201609100c8978e87c02c004032503f6dc414c50effe6380501be7d27da040f22406201d120c3a30e1f2c64c2c930190f308c9ce0ffe1ce841ffffc01d07094fa025ffc31ffe185811fe278abf1540ee31fffe3fda2d710707c26240cb000013b0499679050150c93011ed4367e2481b57f87c70c13e7bc03ff8844208ff18063ffffffffc8120f447ff4611286fa1034c1fffaa02090c067be55ffffc60fa7f94464130bd47fe93cdfb0215fe137e5b040aa3ffffffd7fee3fffe91a3073fffe542ee9d042008140403ca70c80146187fff4e8224237fffffff667f188050ffffffffffa8ccc2043002e030fd1999610101fd4c858a41d0c9c63f027fc66c7101384e07ff83fff87fe609447e263d9050b61d5a31464c3fe182f043c0d903fea1ff00081b9c41e9ffc917fc4743043241446ffff2284307141d38157a7ff858802b180dfc780bff0a06b0077b610a1f0d0ea154f12147c788dfff79018843ee8e58008f5ca379c03ffffffff2c60140043d7fff4801300c7178c310b33fffc10bff0147ffff0018c222f8283c88c113ffffffffd1074cd00ff7d87ffffc841e0fc025ff0b001f81b8f87fc2b31af045c60f8663dcc0b84c0a10882a5a08923c5f0416314bfff0fffd7ed8c01240ffc43fffff3ff9005a068a27c27fc88 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b393218 : NoSquares 393218 395266 := checkEncoded_sound choose 2048 393218 0x4fe7ffe7a0482300e005a848046ff5d1079001ae5e98f804fffe83fff8a6d03ffff1fdc841e09ffffff93e218fffffffffcff2266f002a44240849c631a1faa2e0060fc66898fa4481fcf12c1fffffff0bec23ff1ba098fffcc4a6e7ffe827c1049fdfff84c3c20407c7e02ca2827ffff8843b0a700d21f82755204900078d8f7ff9ffff9c45e03f1e04c3fe82f8dfffffd1fcbf0209ff11fffffff88c7687e7f418340a4910c0a1fffb149e70c03d5259e4318f282f2503ffe4402c610e12960e5a7181ffc8dc310463c03ff2454ef3849799804f820fc11a801204c45983fff80a89825ffc12a60023ff23f48c50f81f018a5c807fde7f1009c5eb1ffa050340881f8e20ff4cc6c9bffd08220a5f8a091053dd87ffa882920ecb34527fffe278104f63fc0a1f8fe1fffffffffe1d403083e318283f3218f85194807fffee4c5c4c2a0440102c517c7e53a0b40821cc00538b0faa405424d2048d3c098a1a103fff9f61554783ffffffffe7fc0070900ca01d42a331fffffd92c88a52ff08c7f078d42ffa08a124c603c07fff8247a01202000b2981908fffffc16068bf8d31f0067ffe00853f05fe86440ffffffff189111bffffe4c1ffeaf82f1845206254063a2461ff43ffffd1485580ac610347f94f8c07c3a7e260d91fe420b3288a3b0b06159f020c0c63802403ff2dc123fc88bff3c8ca044b68f30286ad0030be23ffc779 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b395266 : NoSquares 395266 397314 := checkEncoded_sound choose 2048 395266 0x7feffffc048818833d8fe201271ffffffd7c507ffa5e30640031c24fffbf074784d0805a660bbfffe4838702422487f116ac03100440760857f41513cf218503e207fd40b0fffff97ffd163941837f00c683ca1098a50568913123f1e306204fc0d090fd0c481181ffc9f782900fffff7c9a1013fffea027ffa2604fe008301fffff87ffffc4a11e502beffec3ffd360015e303fea841b0141227221e7d838c0831affffff828d3e0c1fff05ab0d21040ce0b1ffffe06d3f15001050f87c7fa80fffc030584e74c221904270cc782b59806775f81ffffffffff1425628fc69891fffff00d9cc810cbc22c061d668b5fffffffff086300502043f97d001cf0c031843ffc051e02c60e98044de3f98731079422008900533f8441868dffc42f09c9fcb2d447ffe9231ec912db05805302efffc7a4267f187809077ff8087fffffff37ffffe094447c002f6540003c5854a600fcc751c30280521a01ff4d61f37f2039987ffec64064642240d2d414afff8ffff1d9419ffe40c7758fc09885ffff64d0aa0400e04018801d50ea9a9e1ff814334083ffe7860e81424e7c410ca3fffffffc37e31fe1140afc20944517fb2086819ccf7ffe03c033420bffffffa4040897ffffdf254235e3f7209144004bfffffff0d8e01403901447000287e5a0584813e1fd3feef23bc7ffc8f402d01fc7ffb0ffa283267ff47fff6020227fff3e591944ffc6 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b397314 : NoSquares 397314 399362 := checkEncoded_sound choose 2048 397314 0x1d611041b320ac843ff461e43213461fdf9f08a0fffbc20cffc15080b1d15070ffe1e8009906100f17fff44b1f8046227ffe9fe721f4fc74280a17fffc4667fbf10772400a0b802413ffe82811318ac5048ff889800f4ffffc542105f1605fffffff86008888884903068cdb0c618fc8840ffffffffff00804b0afff47f40f7243cb1018443dff881f33012fffb03ff13dc27ffe4600c2053e33dd791f95200389707fe26f1e83c06d9c4238bffc1378287ffffffc81d011fffd0215d1a1d327c31e0571e8447fc059444c4921600940b38d846a203ffffff807282a8e01c124903a329c28032922cb6044f7a37e04e078f503ff027d3f01ffffe1020c2a478c0b04643fe0f8b2a0067fd2000fffffffffe8ffa6b1fe14808a09ffac408a41494900d8cba0feffa430e86540293ff82a67da01f80113fe0d9603210e3ffff5ffffc23e18a1fff8bd82f008c93fffa18bfffffca7ffffffe2780c086ff42400215fffd8618fc822909081fb28074e3a44c11fcba0003fff18f84c49bfff020938481e7c08e500c4f809884e43ffff14006800383e9effff9903ffffff4cbff0bc07d1fcc40e5e3fffe8232117415107fb64fffff85c62227ffdf6820091c39087ffff80fff783ee1e12843a13ffe08529072fee6fffe7ffe8521943843a3f80901ff2cffffc03c093ffffffffff5c760044f24179160fffffffd5fffc66c7437ff847a3e1f108a2c8701cf0061ffd8c (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b399362 : NoSquares 399362 401410 := checkEncoded_sound choose 2048 399362 0x2880fff10110e8260487a443fd00fcbbffc154ffe846706fa558110f8fff2c40b708070a153047d2f0fffe07bff72f977fff9ffffffa0981a8800c1d07fff2c0a8428300ffe3ffe385480a5c13f45108fe0ffffffffffca3fe88865001834c143d81903461100e420341ffce80695fe40c01e16125a66cdf00190bf87fc10f098280443f60443c3fc5a01510d209a3e08b9127200ff85ddaa71002fe2164002fe07897fa8b00a6c00e57c80478acfa83fca4671ffff1f06ccbfff881c04879083e01e01e2aa6a04300fffe87d69f9c7ff4c7d483fbfdcd704001a22c8369be4197ffc78a02418421c7fffffc15a7fff4189b8f4843fffffc0940a76803020df42d9ff2c1e0c90c0197d0c14d381f000284e1c3ff8307b1bfe7322fe98de2fc5ff3e0c0223fce051fffff884d8802243f90b2414864fa23fcf601c60f1fffff407014463fc1fecc41e27ff09ac3c1f2fe490e84f98fea04463bd9ae807ffffe206fffea0c4103c5bc0c302c0d7f1fffe983f098bd327fd0d2020021ea3ffffffff0068a5e5c0e803ff89b016230e19218981c01381e93ff29f601ffff9020205f41269f244c1848198bf04a092df0034c3209c73328b2e3c0de9dffffffff9031452fc6022921fc2cfbb23c029f4b01086d1005ffe4a0ff8129e3d88713e3fffddfb9437ffff1f532400fffa7fffb608a95100163c509f401240fd802 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b401410 : NoSquares 401410 403458 := checkEncoded_sound choose 2048 401410 0xd31052fff80ffffff17833086ffff90011e94c73e1018458040fff0e120df4f8ca4ffe3ba81ff061242bcb88ffffa03400bffe0af1ffd0001848c0824080a5eb83e83112807cd37f9035348213640947548fbc3619fe61630fffff820223800f8da852c83fa00b5a00e294fffd4621f0f01e871038707480c773790243d4201bc06ffa7ffb8071010645d1a1f11fb86d8bc5930401de101c8f30817668013ff82ffffffffffe2e0cd2fffffe023fe8e1dffeec44c7fc428ffff9e228081fffffffc2854402a1cc7f11a80447c50c42078c8bc7a0a811ffffff9f9042a9407e82388074fffe605081240091e01007fc09ff0fe143fe9501ff207e33fc247c39387f707ec5009a022a0440337fef08a438933ffffffffff006b12f0fffc98cffffff023bfe8480435fe5a84c4100992c8c4a4349a23e7a9f00c790377402943e3f281eb0019403fffe387e0d407638bff9340bfc4416696ac37fe78081878401a7fffffe113fcc241d9f1434150e1b20761a471cffa010543682011fc09fffbbca0ffe4c017b90c57fe0ffffa060c241fffffc6287e9eeffffffff07ffff0a007ffffe1a3abc4849ea82e4e5701393043ca01ffff1a8a0fffa023f7f9127a0c08107ffff283ffffffcfd6870ff0b0c4888963c5641a340414421bfec2ffffd143c090208c3f0733881100fff188040afe18140c562907f1ffffe1ffffc312291b0041092ffff78 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b403458 : NoSquares 403458 405506 := checkEncoded_sound choose 2048 403458 0x19f912944405946466444826a3c0e3213040fc641fed3e80e62059c4c2482fff82b162072840a6ffe241304f3fffe8178c5f0c7c21bffaffff8780f120b21ffebc7a0490877ffb457956fe4f103ff8669ff1121009c6900014082808ffffe01488193fff85272047ffffff417a207e4403fff87f7f81fd97fd68a048c001814fc62c4587ff8fb0a226e3222123fff8030ff5fff9fd11f415fffc84197080c070ba0a35119142f42a4fffff49cfc5e405202fe40253ffff4b21fe09038d466084a08c7fffbfc8f9f1438144ff6863240c81082151080bc08391f212e2a61ff67fc3f175020bc3fdaef0719b8487d8e14f0138077ffffcfff9be4e4900533ff0428206119038e2208cacf8fcb847e9fe907ffffca84bf35a83c627f981016c0910639403cb904302518447fa296dffdff210fdfe00997fc199ce3ff209ffffffffffc31168ff362382a15807dffff2c0c271f6c918e17c7ffffc0e0a10188a3fffffe0889181805f02d30e38a301f9240fffff84074fdfff2d4cbfffe1ffe0584073ca063140a7ff8c881d2163fe67fa0080a3814fbfff080b8f413117f454620140147bffe1cfe8d2382ce7e07ffff1a025f80697ffc48204fffd9c8c65ffff7f92045f468b21fffffff880d96487fe80f1fe2025501128d094167e019610d587ff80f8207ffca0001c049ff5e8c829a5d0cfffffc8707c4d8ec800c0ffffe1fff987e2049bfc4fc6bffb0f (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b405506 : NoSquares 405506 407554 := checkEncoded_sound choose 2048 405506 0x6ff82ffc780340c634f43e24ffeb5ff9f7ffffa0ddc0120832b8027e24654ff1fffe04e712851de400d18313e0a0f81906c467a0ffffffff1fffffc4091066428b600014e96f601921e1b83ffeb1e18d7fa964180618338dfffffffff40187fffffffffe8a5ffc0b4fffe0c8409c229a007fff5fffff6084d962c205221480146017fe150ff8c8726404f0436b7febc82b02a7fe0190223081fffd061c208599aff787840f08701ff85140c43f163ffffe93fffd3f83e433fd80a90a07bffffffffe07fffffffffa3e9e178c0243fd01291ffe5002f3091fff81fca53d7c533d08700d348ffffc9e03395001527fc8689577ff80c002a1c3f7fe43fff886ffd908113ff96c9156180ff04e1befffe43082115ffc2f3fffffe2808c3fff0e5134a098e10f4020d01b6030e07967f0299a50920229ff8798053647858e00ea6841fff8147a7918840ff6f041a103cfc00247fc03c4d8e3e7e8c8c8c257f8a1300a3fca0442206a158021150f4144d401fca22800fc60be531b827ffffe07c6617ffec8f1239004fd305c4420ff8127c03227be5cbb108c402c059d048c3ffc3110247ffe2081023fffff81134718596cc728340421e98730002168034707800fa8895f2683ffffc4a0181ffffffcb8b09561fffdff8cac0525ffffffc8600d4011054f0495ff1087fffffff8bffffff07010337ffffc212de20007fef003ff47fdc0f0de20a80217ce040ce0f (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b407554 : NoSquares 407554 409602 := checkEncoded_sound choose 2048 407554 0x1682ffc5ffc078648a7fe08c5481f8f83828ff88ee7c1010d579413137fe7ff948fe3ffffff1b7fe6101f84201fe450fc807fe00e26802b01e1f20b19515981cfffca1162816283ff23c924023007c5a01e3ffffc610965502426145b4209f82494420038e2094523fe458828347e8698c029f1609823c607fffbbe03ffe19501730133fc681f7146bfffe687fd3807888831ca00b47affffffe6c30cff0327cc41f67609ff157a2ec205f401c6253ffe01035098070fe8944b8d0179c81404510e09ffc37c10633c8900a082f8bcf0314af37fffc4a028a2c919270073fa34067f0a080d00cc10159ff2e98fe09ef8bc88de63e8c031290145047fffce19bdff0100511888010cf704c0431f3386d043c4031509c33ca400a397ffff20482f8e0a4bf11e17e1a20a23fa9b0bc80287f856c9f17bc2c83fc40cfc6a191e9063ec9fffa591403e8925fff7c0f1a0ffcf01e118b0f10f0c78050093fd901780ffff807e47d3ff8127441ff2c11ad8d10804dc879cbff80481a628f3ff348a2006fee12539608b02308084810b2fc7fffe6c3f0eabfffff019bb83781c24beffc839040480f411c201c07b489f2175102a202c2848fc9fd97d21446f510624f423a088205f335205590008a0118fc023d2287fc47bfffbffffffff8a07440023b29710587007 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b409602 : NoSquares 409602 411650 := checkEncoded_sound choose 2048 409602 0x72ffff9f986cc004ffff23ff63ffffffc0320048060b85c691e7fff9923c3ff8811c2db27c151607ff30419a3c0cffffffffffa10e3348bf1ffd157087c00526350a6921fcc007ffd0ffffc4431fff72880441f8e1fea53ffffe2849884bf901e0047c61861624092fbc09e241a7d014091ff0116dfa1c0184ffffe99ffffffffef12087013ffffffffffd1a4607fcc482a29637fffe0381a1a3fe21ffe7b20e2200888026a9e1fff80fffff9203a8108c9018fa3730fbfe23fffff83040e98ffca423c890e40441fffffdcb0988867c02d68a0b6d857fe99ffe0a3fc04800ae20ffffffc00e1e472cf7fffffffc81c770fff8d07df27a400fff6a7fff2402300cbfffc620fa407fcfe419b879287fd07ff9ec0704e50dffcb6a101e46500c46926ff8e2090747fc1c68018c40c3fffffc47c7215ffff87ffffffff0d1d013280270e21e346f0e1b31f000300fea8196053fffa0804638e2184031442005f8f8f52a744851ffffffe00933e81c7f85ff22c9fffffffe001aa3ebf9f758005859ffe167447ffc0bd9269f803ffae200c17ffe3ff8f8518ffc40282b1ef0b91e1c529fc018805784f401619e14b806ffff801189a63fffd01fe585672fe037f6608800abcf029f868e2820c0f820bbffffd06133821280004b1987fff8103bf6025574a1641f3df03f89c023fffe31425c031f9ffffff2fc78c3c0a0fffef23c23631d0ff3d1053261882c840fb4c010a13258fdb1c2b840441d64 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b411650 : NoSquares 411650 413698 := checkEncoded_sound choose 2048 411650 0x4678f2d2ccfc33951e12134f8139a018c03fffe0600b608fe87fffffff8c7fffffffffe041080fff0187f44219f975978c3f55cb79116877e23fe77da341f201179107d981e1fbc02014c1af0a8fa0b2b1f044a60c21780cc4542403f284300b23ff8ae2bffdb3b07fff22105ff38a8297d9fffc15833c00280e2018063e7ffa85efee01ffd3b01fe2e84e1023ffffff31b8ff281c1f3d10681608bfffffffff33c4140483e01ffd9a2c4580b401a74fff12f2307fffffffc6010c23ffe4192140189c3f7b870e8088081be8926c421f915b0808163ffdab1f81042fc6708180108aac5617ec103412f8427f1b283fffffffb80073e07c50293fffc0200a28d9bfe9b608a7c847fe05e96f10f1113ffffffc4cc50783e812a010ffffc8250c28ffffffff8c023ff4c184f229a302362800f6350c3803ffc6187e3011504e185c97f045e7851944f22c1094131f0066e24c143dd3dfb8a4bf4206018640260c41175d008c50e9a4213786f1e5070018f8053e10200f2a87ff03f7ff0f9aa790ea8033017ff00102718ea00843ffffffef8a8040b1818c50ffffffe291413ba790670940acc78b0888c479e04a82a03e39fc00fffffff6f828320169d1ffd05057f0c8947280f857e8d27d47c14071647207dc820a055084d840f0104c05f8ffffffb04e181ecb851287070dfff804032fa2bffe4889 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b413698 : NoSquares 413698 415746 := checkEncoded_sound choose 2048 413698 0x9840b9be504e026a8033ffffffd042a11c7ffff02bfe3f100e7fc2ff67ec24c60c5038b284045ffa3c1d053e8630ffd1b357bffc003119658810f11278bbffeb170ffffffcb2047fe1093e0ed8009ee3d6bf80740833fff451ffe8001e6003a40102789e17fe9fc09595542483b1222994400185835e4ffe3f90080fffe3f3c5a07f254202fc618fffd41478689023d210801c280e1068603d6f450f1c7f087bfffb0a8fffe018d8f7fc21d1343e80b30fff2104ce3ffc163244fffe4e09ac03443c5ac18d9b231904ac00c68863e08a016d3f883101efc7e4460372e3ff14130310ffffffc2a821600250070effff0f85fffd1e99ff83fff0808aff9c593e918c950520223ffffcf10911f1801f1928cd7d00882c7fffffff420690bfc988e800b40c453ffc11883c7efbe1500a0c3fa34104b823f9400785ffa3ff7ff8414c0388d5ffff87ac8384fc7ff982129339065ff80a3141c37f210888318e023d85f6ffb7ff9e8090227ffffffb815f46a1fffff8460e8c1e0c9ffc0c2ff49e660a5c2485c24f22e2a880161bc306607fe0ffd82c29005472078047ffc93ff937ffffff2455002d9a0e283e801221327fa8000fff3de362f10127fffc3c06300ff2912893e1d3fe0ba9bffffffffe1b18e187e09e266613c09c1780bb8090d402ff506cee247e002ae192a9ffd40281020f040f38230c3f41504189 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b415746 : NoSquares 415746 417794 := checkEncoded_sound choose 2048 415746 0x43ffff4724013e02457022078f650174063f22040a1fffb3001923450cd2fc7fffff9967a8252181613ccce7e41a852229ed110617e1a045301e8dfc8422420c1f950413ff043feac3ffffffffffc3fc2006ffe803207f20465d303fe7ffbca7d08a4e211a4a40620d310330087ffffff9239105c42148df013fe831e844809aa104c60ff6012bef8213fffe064bfc03fffff8cd00ee0811634fff838d5061e00849ff17fb3fb80389fe1fff2c5c31c19f081befc7fffe0a40426e1018072810244fd4054b8801ffffd07ffffff8ba99494200d1c105a4fc14890803c9efc309d0a8cc80208f0200f066a278023ffe5f153e647864662ff85984191141f02d3fffffffc45407ffc787341f8e418622a5c2aec102e63a02003381bff9ffff0fe1001b2bd11c20a2ffe84c0283221a1ede12417ffffffffff1223fff80476785ca2130780b1ffffcc8b00480ffff86597fe1be9fe031540c7cc4bfc7ffffffc024f9032183e8071f08ff31407fc44008962273a37d1883fe0bc6941e6b067e493fda014c78037a04f080fc5ffffffffc85be8101c7fec47fc403fb061da05202017ffa36ffd8a02371f395fe0d1a0e0d5d0c144897ffffe01701f20090293ffffffffba04cca10c27ffffe40071f823f3501fa6410407521ffde483c06931c5228a10a5215bffe183ffff3fd087fe3ffe01fc486a10039189620fffbcc6014 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b417794 : NoSquares 417794 419842 := checkEncoded_sound choose 2048 417794 0xa006685f8b7e0787c04043df3082fc417de6900fa0e0862941c260bfff917e2fd388231b1bfc00e4ffffffff838028f171c1e9f8fc82b908396822a81402d2fe209503fc30130815de2000dfcb78230908321e0489a580d5fffe94000f3f101800fff00fffc2b0f17f43fc1b1207200ff185ffe2d45fffc064c71400761963ffe8e8e90821423ec7ffcbc9bf040c909e40c957fffff9303fff86b38034c27e4e8fffffffdf38300188a8511800ca6867ffffffe1890d0745eb0c011d8dfe702608f08247fefc43fe1fff45079a87ff40ffa3f1607190894e234bce8e4e40108abfc0893208d01fff83fd00ea23008fe788b8400310a3415e07fcc541712c24677e3787f01ff64241fe7ffc0a6fff3a036460e2e81fa6d031f0c3fdffff3d1ffffffe19601e4122004bf0f0a603d0500be716f322b9cfffffffd0a6e680633ffffe00806e7ff062489e240c7e7fff807e2a15400ffdc2d098bef01ec397fff97092144cd06e35ffffffffffec2021a0188e3e91403460244c8e7fffdc641042a801628873d017e27be269fe209ffff90a44400a04db023864800f961d60941183bb4250903fffffff8bcc7ff213f3ffffffe0b13e0b1bffe03fc078764346bf600555ffe28ffffffffff924818508832405480047d00453c833390437ff61337ffec225065a409fffff9ffa5180ffffffc0e80e30430d80b1c1f6857fc2a10ffffff19518b8c2ff0bfffc (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b419842 : NoSquares 419842 421890 := checkEncoded_sound choose 2048 419842 0x183889fa27fe9209181b023830e8f1ff9b0690014f8b01a498039b0200582dc32423ffffe13245fc90318878580a224c7ffffffc8e221b1f1bd48484a4009bf04245f0d0a04c68fff63f63ffff99f2f93fa3001ffc7c4208fc3402a5fffffffe012f00ff8c05a53e3fffa8488102bdc207ffe10a1ff3ffffc0008423d588c092201ffe13c7e0a63fffd10abfe7ffffffe0281195e09883e307c146039f38804038fffffffffffbc7eb5c51872ffc30c161ace3063f027f1fffe1d03c7fc30b60a381ffcd047300f1fe94401d1f054463213e081887ff8098ffc0906e10fd90fc0aa404ebf500811300b11f9aafffffec7bfffffffff08243c6408f813823ff13ba7f024043fedffbffe0c4154bf8ffec12f101fffffffe214bac0c848dff33f81d00f06c016bfc39083300896047ffffffff92a2093ff8807fa1ffec21a13fff04bf0914078e407960e588d80c20201d305ff9cd470c69098271021409ba88095e04f34f630fa893a0067fffff051cb8b2322199a07a0015ffc95223c0202125100a74518f7fff0fd00883f2b860029f5de0e9a7807fc44aefff94068ffff8612057ffee580bff18c97f07febc7ffa10890502307ff81407200710844388f4077c0867fe1ffffffff9ff7c433fffca082a2631e0f03c0c8efffe282482a078ffe2d8217e228b09b3fff00a3a44e9001ffc24e04042e2fabf90831fff23267c2e3fe0550223 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b421890 : NoSquares 421890 423938 := checkEncoded_sound choose 2048 421890 0x7089d23ef44462d1f07ffffffffff40269fffffff28020fff07c6565c3e90022047fff6114ffc0f9487fac1903c485d0f01fffff01450a8ff83eb0c6c87a810307d155c7fc110ff48f102303febfcdc0ff0d206fe7cfffe305c3e1f2429a64fffff0efffe48810186c29a2164700ff28136105fb240ea07c7ffff182397e3c662021445e21f4b8f847d1c6fff827e7f80141a0080033450547c22af03061fe600692a3e7ffffff281021face6018b14bffc4a01fc1f1f88491f00e55118c2c62c81f2b908a3fe4cbc109031311fc1a60f0900f225687f807d8109854affff828e1f2e5380a58b5d8217cefe6800781a10231ffff81270f43206401fe38afc5c921f8c84c352380a92861fffffff81001bce33f0398c227ffe609094112194ff01fe8fe358d7fa10f400ffc54261403fc10cd85c09bf9783d018077ff38084ffe4482741c79fe10244ffa602d26c34448fc450fffffff8c02f60a3140264c433ffffffffffe70dfffebfffa097f41e828488507f1800482042e9807ffa870de36854406043f29d2887c40278644fc0c13080f8e19413b457fc860fff51f8059effff0ee0e4f17c73288c841086ffe2a0ffff2dc0640280c3000ffffffe40a1fce087008e08cfffb8f9148516d1f93b108b879f51c1112c50f9b81827fffffffc37b00c46d6a3c0a0c3482c457ffc2137e104c740a9983c5d1c31407ff (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b423938 : NoSquares 423938 425986 := checkEncoded_sound choose 2048 423938 0x17c15e0ffffe8506c6444a3e01807c6400c22b7ffc82a601fffffad28060734a81207ff88800fc409c055601ffc7f806fa486c7f880649d42813c3e0cb4813f0ff01fd11ffffe870101cf29ff8af0f23ea0bf02a1e0981d148302a81e00ffe8fb1fc1802a7fffd2d08220534304339072ba4037fe4848f5c16c679a4fffeffffc015e800f81dffe30087907ffe00302ffff0c7a82ffffffffe5c27ffd628233ffe0114ffef04c5004463e3299be20dc3c0fffe5801ffafffffffd0ffe0d159103e75e841219b0e7091f1f3fc726111aa20018085400cdfff851f7570819ff828dffd8aa1c047fffff04b6ffb08707fff00501001f800c71413408add956094d1cb04be07c540020ffff8280c81794ffffffc43393785a604de19b8a00dd34c1ef208005409ffc611ffd03093010ff8b81e2044811e5c6806005c7ff147a0318cc7ff97802607f89432883ffffc7fff1fc814143fffffffe93a01affff21005a4bc71aab9244502e02eff8ffffffffc29fc06fff8dfffe2f60fdf310b04001b49a03c2048cbffe307ff83f97a7fffffff5f90cb0cfc8fe503c887ffffffffffe1c083e03fb5805963235b01fc3c93fff3083c9c203607f30019602e1ffffffc2f8980b797c07ff13706df48725a020212e0037cd0e1ffec25000ff80242904898b2f087fcc8581b9523c0638678fff807a7e23c38504cc01fff1323fa98bffb7ffbffdfff8041fc1ed2293e3f24040f (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b425986 : NoSquares 425986 428034 := checkEncoded_sound choose 2048 425986 0x5c013cb001c09021fffffd8a4202218d506a01379fffe4fffffe14006d8d8de50306097d3ff030401ffe0161ca263fe78a4528b3fd4ff83e921ff6881ff3008d3241dffa0600065e6657808cbd0fffe3bff3ff10c9a81f101a0ff04003ff4df2329001fff5058f883cb0332283ffff104f150307c27d00fffffffc4b1fffffe06621623f4e6be4893ffffc80e303845241c097fff81891c60403e354035ff3c3bf1018618c60fe3ff8b030889873c785e623fffe912388be2fc74121629001bf0301943ffff0ffe8683fd821f00b37e088889f89cf32646d220afa5cfb13ff1790c17fff0cb804c5e2de3fc8003fffffffe08692a84821116d61a3f2747ca902747c07fc0a8e5000140f7ffffffffc3e92020ff08781084b85ff95c190237fffb028b1811380164840a7fffff00432fe119250bf001fffffffe9e19ffcbfffffffaf0be0510ffe320082bbff0262012ca04104e130f0700f20c3a5ff10fd20546d914414c393fffffffe4bdc303f7cd07ffcb1047c7c03fffffffc07bffff7380c2228bba31130fe4bc4189c07980857ff8ffe2011bd034886866410bc1fc43353ff9601c744141c43fd40c7e01c619e146003e013ff81c02d6111a22c198c3084410d27fffe1fff438c0bf6c202513fffff9cc070601675708602b10360fffffffc528145ed0be07ff3a03df832e01457c2148413c8034409643fb782fffffcb9470a5ffc6 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b428034 : NoSquares 428034 430082 := checkEncoded_sound choose 2048 428034 0x180d0e4ffff79883ff553ff15e120c0744bff80298072010c03ffffd06e25814303a0f0aee3e100f4b122851047ffe3038009003b4de02c9ffffffffeffc2fffffffff1ffffff02f428120a6880d9790208519c8c827fff8323285c7e1467ffffe0e813f8fe30871fe549e0e07e262ac783b3ffbe102ed8affe120f0380a08487808400d1fff07f3a0a1ffffe900f60948a353fffff041ee49ce3009811d2902407fec1dc3ec21d2200db21104ab1bdc00a94c403ba86014013856201b8e1ff02263ffffffe980c300c418fffff8e1f09043ffffecd102903fe00ac641623dc89262f8ffffff084fdfffffffd0810693dc619a9600ffbe0dfd401ff4fffffe1fff82bc2fdff0f4818d010bffffc332f822a88039c24ff585005fc04b2a450fc77fa158bffc47ffa9804340f417f863f17c1946dfc8a7f017fffffffc3447e54131016613003dc60c62c0638879106b90079fffbffffff2709421c6201c007ffd29e4d106d4e01b280504e9ffffffe040144da21f182040ff9ffffff8f462ffff0414ef129f14a8f961120198c04228fe4f902204c7e0b013a39a202a7ff82840e9e02df06a9e75201921fc50480fd0a086001e1fffffe06ae05fa1fff04c80311d0fffd33cacffffffffc7f2074fd2525fd1ffffffe2fa733ff3fe21118a122a1a4fffe80a308857d80621500984511ffff407fff7043a2016dc008019e1cbfc95f0fc1ea49e80ffffffe2820bfffffff9a (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b430082 : NoSquares 430082 432130 := checkEncoded_sound choose 2048 430082 0x888f062a07b9f80f0e1098219fa103ffa1209bffffff1a104dc027fff4841fffffc47fa0c07818158fffffc0ff85cae4d6ffa013100bffdfc9fdfffff410b40437ffd62824fb023c3f2c03040db47a803fc8f19ffb0bf8c68248188a00610c28550412e0a2a21e1fc42f8a04021ff22ea39b00e388fffff8303c801b909418134f893867c6cc508fffff00c4850f2ca711a2a70627787c314b03f473ff920b895c3ff00740248fffc23107ff23054ffc116407ffc3fc61f78c09f94e8efff5ffc0440513d280818f8c0d1ffd81083c554012081a05c2864ffe55430501fffffd7fffffffbe47180b903d07e8477f91528c41fffffffffcb08630a3fdc008804481f8104604ffc7c3993cca024165a403d20a80294c0443cfff7fff0ffffe07a7f8801e19ed4c87d3f39fa4241779804405750bff0b484fff2bf12753ffffff8524c07fd9c0008664a6203a830478877fffcdf4b202303473e46a3cf711008a83fff08120143601884f1c028ba800fff3c3c10258e49da4a0105c339ffff8c6105441bfe020710c542260a311ebff87ff9080e12b0bf88903df9c52200433ab7fe3fffe9bf8239818012080632422a98e05a7fd3b90233821d7fe191fffff50bf8c08cb1f026202d08e0091ffca8af003ff4df8c000049e33fe63b0237874f8be1fffefe4508d0a4ffffffff7f9288fe91f58d5c3ffffffff080b712a68 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b432130 : NoSquares 432130 434178 := checkEncoded_sound choose 2048 432130 0x6243ffff7f004704358861f8821f9fc2179f0d490457edb01494562ff01ff8f88910d05e081ffffffc8c0c0af8c7d44105c43047b054921c7fffa0e1f040425001f0c1497785d7e7ffe00bff804107834336e241599fd717f735217f2742f8ebfc8610401fe13ff9419379fe4c440ffffffff8398f4b08250783010eb02828638a18840007c66047f00e420bfdffd06154847520a308c7daa9f20813807c484920997e47111ffcc08822a51c03ffffa4fc089ffec5c3ffafa904483a3fffb0f0410e805864505a00283fcc1fee5d317c071c3040b03ffff001541183f20415683ffe9e01318ff1751c0d4405a2408157023c78a00a066ffffffe44c9040a2357ffc07e19708222efe0065f807ff1be06ff89a117fffff20ffe870ffc10175e0bffc61808a070244607eff8e7ff4025fc58f11f0984830005207c1f70148011e17e00b2c3ff83e481fffc4692f27c2657ffff10ce8e0002e281b184e7ffe9fc9fffff865fe20ffb9ff247c2c52810a43528d220303c405872203cac8d607c60e82cfe2b18063ffcffc1a3e7c80941e9d600dffffffff85e6002210427e30807805e48916bb4ec04004f3fffe563fffe1bfff8c783e190c0142fffffff8c85bcd800fc909040008dfc38613e7fbff3580294404c9e9088e0fc47c780541c3fa401f5001f43ffe76c03fadded20a405f8e1ff8a (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b434178 : NoSquares 434178 436226 := checkEncoded_sound choose 2048 434178 0x19fa084280d2b873018aeb1261bc80aa453facfcf2d0111100883124f91fffffffe441402ae00e4b083afe01e146a220ef0a198a663fdfffe0a81fffff3c601f1effd4203f0463fd5806881ec9ffc5c41fffc63f977d41845080c9647a0019fc61994ff2a8021f7e408e37c38ac3d16048423c03b96fffaa07fffffe30043cf86e0c81fc37fe2907985386cb053fff05293ffffc146a8a0c341ffffffc049090bf2804b01ff0ffffffff040f6813bfff7ffffe0bfd8f9a8a5207ffffffffcd207ff8c3ffffffc0f80da3013e45cffe3ffff0ec6a2011f8000f0c40fdbeffccc7f0f0031ffe125984294a4f8affffffffffe43fffffffff1bf414260fe011a0843f00f884837ffe08023fff690fff0ffc44b07d5298d049fef8f1c6784071278e814003f12357ad806901933fffc0a1022c27d1880178787a189e603f91206459bffe301867e7e10fffffec453c4e298135f891624161904dfff8063806204fffffffff8bff0363e63fffd2708206857fffe8fffe030161ffa1487c2513f018317bffe7b8494fa353909188c3f7ffffffffe2d4985117641ff8c6ffffffe28ceb800700603fffb0fa065ed031fe008404bfc7fff8d1fffa1517fe1471d282621f049f7fbffd0380103d003e58fff84280006483b8a76b067fffd35010276ffbfff684e6807fffffc6b601fca00f60201fcc1c60fb0b4e353e41662512f86003fffffcff70e1ffe3fe003fc091fa043ffffffffcca26e240ff1fff82541ffe60e3fb23c9456140650 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b436226 : NoSquares 436226 438274 := checkEncoded_sound choose 2048 436226 0xfffe129b600881be0c9709c0444d7fffff887a6c907b7c7cafe0267fffe3f50181fffffc00be1bcd3fff0bc41ffffffff1c7ff80ba45a43002c811ffffea3127019501ffffe50121023121018f51e1433061dd09ffc7a28960fff8bffffffff900903c03ff054f2133901ffffffffd5a6e1a7fffffffc043c828d0a6267fd19700640042414ff8ffeb00327114f03826029f02064444706bf590bff0a7e357e422408bf909cb9901900a023fff5811024000ff8da1fffffb43ffffffff2601e528c514a77fecc0c0b1868869fc1ff22c3f410c3fb0020cffffb2ffffffffff0a98800e307fe220c00b3ffe8f238afa0cb5056777818041820c06ae29c1ffff1422e2038fff0a3483f4a7ff8231c2f56313c01839450f7fff9800f2130b09002ebff25ffc254078a07f91214425374409c12c67848c0e40714b021b3ffa2f4405603ffffffffffc41503d0e4fbc3ffffffe0593410f91097cb3e81340fff40cb2061c143fc30ff14ffff806096203634a4c7ffc386d8503e91393bffff8187ff412500974ffa11201ec2f896224fff0225a7fc73fffffffe4608108381ffd4050ffffcff840a82d158287011f8c1c43fffe1fa3614243fff9fc022002bee0032522bd916083767f5587814043037ffe86410a67fbf035c6204ffc0a3d206307ffffe310935501790000147263efd7e0c08101032effffe177806a6c80698ec112245fc45ffff401b001fffffffecc4 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b438274 : NoSquares 438274 440322 := checkEncoded_sound choose 2048 438274 0x2420470003f8c2ffc6e17d47ff0cf988388e120e024609477e88479019ffbe0efffffe651f61548e10c6003cf700fa620ff88112c0fe923ffb0201e022fffffff8c4aa9dff003ffffc88bebe80f9641874129f07ffe390a13fe800c05e5ff8174083245a663c3c4c1f9628ff9ff83ebf088172fe6d0030eb3fc03a504185382a01f040fffffc40864138bf144e8be1fa7f9914b38288223ffd8a33d485fffc1e804032c47400043906409fea726f021b21825bfffa113fc0187fffffffc097103fff41ff0b3840403ff2bffffa3947d4461f163d37887fffffffffe503c200c0123e7c1269820a79bc4b0de18c25e11fff718ff9e49b201363fffe47fc4c65fff006a39620a217a1fff9008183c547fc823fffe07fffffffe8e424188c042ba92898d8004b1fffe3cefffcfffffffe11e4f0204ca01d1e21b551001964c1926027ffc8b4ff104805c4d400ffe1ffff438296c099ffd06fc5ffbc10243830cffae01c6612227f504fffffc0437a0bfe4e0ff083b1bf98918c601dffd22822905a1031fe4632150f0f080fc8051ffffffc06b26c8c6018451abf804fd802d9010077fffabc7ff2200851431cffffffc5f3e239f50a93fff92087542c04883413402c0685300fc807b181228200c5fff3822d39218cff9ffaa8044062c427c8e750670863c441ff0e8d03fffff80905850c243fb2c07fbf0a88a221bf2ec0472c118 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b440322 : NoSquares 440322 442370 := checkEncoded_sound choose 2048 440322 0xc98440cffffff1bef60c5507fc5a017bf018fba7c967e1fff0affde80fe24c7fd8ffea121239f8e02a781f067e3257bffe04093303f4a9ffd0c133ffc8800b80523fffffd607fd200827e4ffffcaffe18404c490889f85e905883f1c3ffc7e8907bc46361a08190c55824fc1287fc1161002e899fe3307fa3c7ffb7fffffffffcaa8c4007e0516b90f8201128ff813309ffffe203e82041ff294f820bffffffa2c12e0a79f405721b29187efd820ffffc62248213c522280f8c0f3f1c3ffffe1800cbfffffffffbffffffc4070e18ffffffff8a29604a384649e0e60f12680ffa487ffffffffff91fffffff01170993ffb00a7fffe3ff00fec36ffaff8d002819007725c05e87f01109bfffffffffff08bff8e3ff404c1bf15933bf017fffff3ff9a8865581ffc025061ffffffe87ffdff16512442f1fed42220a23a801b028e580751d838dfe0200841256c10963f4c204c7ff314a7fc1f8bffc71089fe3c7e242141ffb3f8405fffe5e224e240ed023ffffec1fffcc430c7fa0062884818c7ff91222cb7bc6e5dff1fffffff7500cbffffff0bf30427fdfc02ffc8f6000de8806483fd8c13e75428f4ffc13325fc8a007e398143d3037fff0e0ab82804637c2231ff70b27a10ea0780a3e77805e4a0640447fffc800cad3fffff0c7c2fc10604ffffffffc53f0d4438fe00f318a08714130ff43e020717e6201f7ed07f215c8a006c821fb05ffffffc100355fd1ff9b9214222251024055f61fffc23ffffa249071e8d13ffe44ebc214628 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b442370 : NoSquares 442370 444418 := checkEncoded_sound choose 2048 442370 0xad3fff433feff810241004c47062ff067fffff1864e2f0b27ff0072806447e512c9f68fe12fc649e73cf0e5f11c1fffffffffff17ffc739080ffc78433dc3ffff82207600918942084ba5019f12fff1e913087bdaf022fffc040a47f1e3fc20e034980c4e081c4bf3c450abfa09c4888a1fe064445fa0441d23d8ffb038720cfffffffffffe0e8c05e0520122ea11e0e42127f862021f19164278fff91b130a6c8c00fdf03df505904883af62007fffff86a9c0bffbb5fc40862d9ce0770448ec3ffffffff8daa81be112a181f8dff85d78c29f32101c0420577e68b12f1a8d2047fc1c213fbc4802d04a3fcb1bc62904207dea5455ffe420cf08191622fffe09841a2791ed6928124054c8708261f08c4414ffdc006c3b4007fe4c283c25f0c81ffffc601e193fffffe2444b7fcff0fffffffc00f0f8570f689fc18ac2231f813108ff7b6f3ffe3940e609ff84013d300fffffffe21e7ff22d44d781f19fdc148e7fffd07c4448f61b08091efd21fffff7f35783e082531a2004a80632a66303944821162fbd8807e24097f83e13c005fee7d1be11e200767a240427f934085041f0be581267fe0000b4c202640b454800845c638e27ffffc6ea0a289ee04a0c3c9dfcf80d8832cfefc83fffe8541801ff6ac791f8c98044996820823fff896810cc46e8108260814903ffffdfff69fa01010ffffc075e7c4be271fb0c010 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b444418 : NoSquares 444418 446466 := checkEncoded_sound choose 2048 444418 0x59fffffff00721b2fcbcd0a32231ffffc02020aca02ffffc07b3f7fc11976207d9b91001e52c18fffff851224e6311e32c08459500d247fe20a9f483202681bcfffd780fffffffc89469c5461410ef7ffe0a00c1ffe35ffc4d123c61ffffffffa0015c2200e7c3d061a2f3fff0795074126c9e825bfe401f7fe963d7ffffffffca05fd0e020212c9fffe0f998002159fffcfb0bafffe403f608f1dfffffa8d85e21d120cffef838da8104c10d0eaff260f604265c05a60210ff958fffa033bc70ed6f902ffe7e01f2bffc360423fff1e0953c781fff9283fffff8c87fff9ffffc1e225fffc2177661e2412fe1a0478437fffe70ffff054f11b3fff3ffc7ff814c21104c10d500f31bfe1635c847ff8185b920703fffffe0040909884a2f20a03f8633d0c384bd1419801628809c3cfbc83fe30250e0ffe6b52f06101e71408f422c0ffffffffc5eaa285a38a1903c3ffc3e31851117fffff83d0930ef1f93e03fe1ffff2016d637d9f14043ce0603447d503fff40182fffc058292708c387f9621127f11fb1a80a11547fffff0a2388abffc80908100fffff733802a027fffffe2d006030e08871bffc694ff82987f878523ffe8494400fffffffff4f1410403d31fff7ffe8fc3ea417f77ffffffffe5e3c4c676007fd408fe04601786d1ffffffffe78380466acb0082223110dfffffffff8b50ffa148a186ffcabf123d360134806af0438200ffa2c00ff1fff047e998220020f8a5882312bfdc3782a22c4cc804ac3 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b446466 : NoSquares 446466 448514 := checkEncoded_sound choose 2048 446466 0x603fff0ee8aa07e0189ffe19900ccff0265d3cfa521429a0680a00e19c54425078f0e4c7e8931fffffc054e3c0228634063e224fffa9ffffc1ab807ab9effffffffe0060a5f0dd9bf00047e87c75098d43f9428ed90074c7880c018c1190072052887f1612cafffffdc08ffe82d7fff3c60a22033c02247841003e1ab08538bf8c6e547f47c1fb311252e90445e2070c9ffff84a6216f3f18002086800bcd12c21664a3b5c830a03a2437c19e1ffffc5044048524bf008ffffffffc7f8047c41e97cd0f8d11bc28deffd1fffff81d63c0a67187c386c703887ff81a549c028107059017f94fffffff8541400fe07c102f5127c5bd83e9e31020842f8f2007198a474bf0e138e343fdff81450ad8fe444f700fffffffff18024023fe84ff7fc888963ffff052201c7c5fa11254012c00b10980140473e0274243f7cc70c391b117f9a320096a5bc3025e3c094fbff86098a2cc20ffc3803c09c7ffffd84413097f0f87d205afc84f314312f80dffffff884f8840fc5fffffff2863fffe4500a109f9816c1e901290529ffc9856a441183fe9918bff83000effffc66859fff9fc22ebf1fff207fc6ffffd991f41a5cafffe3fc3ff8c00017bdc18201c0ffc380f883e37ffffffe406fffffe0ca9205211e4e5f0e121feb2fff0080862899f2f1fffe13280d003c7f803a0683ff9830905e1fc07578c8d25c0101f7e1050ffff923806 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b448514 : NoSquares 448514 450562 := checkEncoded_sound choose 2048 448514 0xc2008981fffff05e317840252a140711a11ffffff88a43ffffe3ffe0be3a87ea64017f9e2357106fffe478e8428e9449dfe89f0ce400d27905c00ff3fffc076f84b12a308c819f27fffffff3a043ff983ffbffff8c62147ff117d83c0810a4182bc0319bfffff5c623ffffffc1080cfffd0447fff89e1eb20081ffeac0184f116ffffe8c4f1823f4d43b51067e41fc3dfffffffffff61212012849c3fffffffb025b3c28d290407ff7ed48a71ef3ee1f81435724427d83041a863cf52022807897fff85ff8fff4ff1287e1cc228d2071084c507808668645c4103ad261e7c08fffffd87f10cc08100fd5884ec48ffffc0cffc0785cdffffe2213e40610980f91fff80451209430fff503188f85f052a0ee6122474c005ffe09812e7ffaa1c0800784dc3e3f400df894dff83ffffffffff007448fafffa0098852aa0ffffc0f002d00127fff4ffc6081340cf923fefff8d3230ffc20ffb17d1c86073001a214f1ffffc366c7f948b91ffe3f900fe7f582e8047f027ffffffeffffffe6ae283003fa405ff001e0248c7a0984c1688e3f07b68f918faa29fcfff0002e047d71ffffff2413d2e220c4043fa3f8ffa00243f93dfff188769fc48a59f83ffff8fc70161401412680ba8106ba201c69a7ffffffe80e0020564ffffffffff87e3f7ee0c3134e33e8e415011ffffea07ff1ff453fff500298a6fff051bffffffffa4d252480110778081fcff6923ee2481773ffa5d01f16038e22bb80a4ffd8429c07f20fc7fc8a0cc98 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b450562 : NoSquares 450562 452610 := checkEncoded_sound choose 2048 450562 0x118fcb07f11fffffffffc9a204c46a07fcaa8000bd9a448080fe101fca0101012320fffffec698d5f3d613e067811c72b66004c278acfdc05effd05100e401afe0a3f6620ab0391008fc07f5ffffff3a78071a24b47ffffff7980a86a3db2e18118e111f043c1180ff871e8257ffffa050b40d80dc8c0511033f02f638d2c6f8f07200bdfff63ffffffffffc0225833e1ac05759004e3d1f3f57406303da014008ff880a960f433308603843ff17fc88c89781160b1fc3e21ffff05c9007ff1fff3fff940e813e2d6733004a8811043fec0ffa80a1fffffffe0acfe9806e7e5ffff10503e96784c341789418ca07dee7ffc20412a60298063ff10f0c50c3ffffc23982fc7f88b0ffffffffff4da8413ef0a19f0c7e0157f7ff2247ffffe003d04f1b0a26012018083c6a19ffcbc0f9802d7fb6026a410219d0a243e39cfeae40c248f73ffe0408523ff91f2df38e0fe2fff0024274ffa0e45887fffffe2801f981fc7528c0f2d7907020d924be867fd8063f12384427709019e1ff8009fb48803fffde32c578f8ce072a0fae0fffc24bff9057ff17ea4ffff9570090f84f07ffff1805a4deaa002312d08fffffffffe08ffff02272a3f825279a2034782693243b7871f0017e2513c0fe0c655fc77ffffffffff3fe087d33e03541436233de3612c20202006d1f83ff03f2fcc5810b3304208fc006940d8e20345ff91360ca7d088b1f4b8d68f3d3c020f (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b452610 : NoSquares 452610 454658 := checkEncoded_sound choose 2048 452610 0xa166f11a0289afe747857f71f12cfee204e7ffffffffffdc466010003f062003e9988402dc03fff896122ba5b88df220e40f4fffffa1e3fff3308ffffffbe4007e810c2408f00028c7fd637fff39d00a44dc605824261727e8084d3a4f243c17e05669fa072208866ec3c1241465479048ff2b147fcfe8641ff008ee2821a79e3ffffffffe20003fffffff53fe42a7fd4c986b73fffc9b7f1ffffc0592440f1408c207f8e05d0300131bffff9362290a504ffec28d2c12009fe90a34216ec82f201404a21007db0ff2f7f3ccc54813010e9b2878c444d408a103fffffc0381fffeffe03017967fc0e3fdffe80021d3fd00fff32697fe2605c618ff8d880801111f96038c08ca7cff85f240d27ffc1084201af45e1e26a24fa024240c9fe17fe66fffffffff0d820a836918688a11dc72f00962239fff20828942821806380f3202ff17217042690140ff404a3fc1db0410b20f1ffffff128c88224f9086f63f813482dfcdffc212307f17f886b005e872040c19402a8a8fff87817ac0a70f08fa043406182ffed45827ffffffffffe8477fffffffc46c43fffff9ff0ac7d22600246d383e21c58107d622c23c638a889e07ffdf27c274fa038624961f0087ffe03ffffe016ff780ff011143d0bb2bc3ffffffffff1036a0232161cbffc1f8002c423fd1883fc844efff68fff443420551fd4601bc242807f1240e93ff0cf843da57fc11199159 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b454658 : NoSquares 454658 456706 := checkEncoded_sound choose 2048 454658 0x111fffffd2cc7ffffff40dc0079c3e47ffffffffffc86b38b0204008628153fffffffe01b8fc216fee110c07ffffe1d549882ff9c63067b143493ffffffc485063f13c7e3e432161618fe4bf950b10d22304b143e100cfc01e47f03fffff9cf041696ee31ffffffffc202dbf131e1f47fffc03c551024402792c0111bffc0bfc46221ff428c6abffe87ff8001e4f2137b3301168150be0b6c947f48182bfffffffffff05eff9ffffffa828401ff03ff16b807ffe370fff2f8a00207c41f7fffff65230088deffffffffe2c85841305415ff3901fcfe00d0414048909b00ffc441e5f5c0eaffff706ffffd24129d31ffff83122381947f1f900217bff859715c10e0721783604156227ffc7b8185417fffe1ffffff9100618861fa454148a4233fff90109083ffffff344672908808887fcd2a6bff4308f456208412412d9fd1c8fa4fc3ffffffc89256009b986ff8940cfbffe1c08a64604001188408e08b0871ffec18fffffffe8411861f7c82afe14690989e03f8f69f2717c640f280ff866892702b9081ffb1a07d243d991647d01ffffffa681800fffc107fff3ff00fffa53fc284807b3bff021a92bc1fa0fe37e029c3c00062a047fffff00e9ffff91137ffe3c09ff80f1425ffe898af479617fb003fffa4588303e00a7f1fffffffff0325a20910e2e07facfdf0e8bffffff802eacd0247f0ffcf8bfe1fff58f82500b060a000f8e827c0232ffe7288cbbc0b670d1686f63ff40b80a3ffbffd43943ffe003703fd00bff58f242 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b456706 : NoSquares 456706 458754 := checkEncoded_sound choose 2048 456706 0x141016f7831aa009cfe7ffffff902ffffffffffe0741068fffff08fe58831f91ff8282aa6c1c9584b5403e3200c27fffe2501024bffffffd9fc031ff9e0fa3fbfc1580270fde7677200c6013fff84183fffffffa0d08ff8962844b078a83780773ffe60a357ffff8801a0c72183ef7ffe34101470a049b4007e46fca10e8fe04987fff4fffd53037fc145093200b2105e8483e2869ff05b40d162fff04fa0044829707d07f0fffc1074423d216a078282050d3d1d4fd0227e7fff008f8108f21ff7b44e1cc042613ff80532e1fc3fffbfc442b4317ffffe508ff700c67ff40ae9901c1ff0bffff8e184df0444294b203b74ffffc5a3fff2427bfbf85301010278ce1c1943de0e2cfe5e08889e1c612940583019ffc7e0d9024411f87ff09d1ffffc080030304610171c4038a41b197fc50fffbc963c19e42ffc7f187fffffc99fc8e58f83c1a0091f9fffffff3ffe0624150fffffffffd82ffe0e22d12070b818de197ff8870effe73ffc04a9551f70062046863e37ffffff3f905443c5d03f9c20a3e3fffffffff0ffff962ff17c80be0853fe6fc2111e0bff3fffff907df948fd38d108ffc42ced808940003b00cc7e1e410c318062511b091fffffbe7851294c163fcf1a5a13fde01fb61fe00ee903012a780b08383f53fffd1ef31f80481120430b3fc022348613ffcc31c47da3c6011234fffffff100c80360fd47317f350215620c9fffff807b50740cff1a054d5ffffc10007fffff090dbff8dfffffffff86fffffffe (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b458754 : NoSquares 458754 460802 := checkEncoded_sound choose 2048 458754 0x11750202a661071448e4430ff80a224638f8290854030d438480ffff0146aa406c32b882da9ffa8e31fb0026b87ffa141f8bff091a391c1038b930b5500dff1080440227a2348014b02cbffffffa043fc104009804b992a00279011ff810f630bf0c0409fff13828ffff184431902c1304b4d08f17fd07ffe18f04121be3f34065f02bff8a90e041ff3d6707ffffffc7d08e5232e58e0fab4843ff0850026fff0bfc178e8b180b88890efdff31ff80148514f1054e83ffe4f2c4105c691e048807fc0bffffffedf000139e79c603f2fff1fb8e50207ffe1127ffd12cafe504c980981c83e1c07fffe48ac006f07fffe0a1ffd0048ffe482b1f9092fa64630433ff12608463ffe905f42e12c18de0c001dff5c3427f0414e17febf3d4440d868905281fffffffbfff40b1c411ff8033ff4f14426285e41fdc7fffffffffa21017fcffffe8b8c0bc0000bf003ffffd1fa015e01f820856cbbff7f20333f47e0d7ec53cffcc80ff1990a11191e04600ff3fffffffcf13fe7f9505990ff23fee018fc24d271ffff81c3c5080e3f161d22247ff87ffffffc3ff8e1863fff12388311fffffff9bb859103ae41c3f05368207781c1905f95ffe12a7ffa5fc9203fcffff136cff1c3fffffe87ffffffc350a0d086313ebffa8d03f46304955df2073ff1f943e0100c035d08805c5025c4064c5c5e3affff81c7fff80405c478a2963023de31798ffff8460a390138cba7e0dff0 (by decide) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem b460802 : NoSquares 460802 462101 := checkEncoded_sound choose 1299 460802 0x127f9404313416205a0a84233858631704186c60cb3e1017f9608851fffff6d1fe40a3089e2c99d60f5f2604844ff3fd058400782a898347283f162947ffff804dfffff46ffffffffffe5a7082443e0906003ff9e83662fae27c7ffff8ea7c3fb8110428627f71901e76a1448193211221ffffffffa74f43d428854621000213c7c018e02b89fffffffffffe7390946018c1a5223dccc8fafe8419ffffffe5fbe0328838807ffffe101fd3c46413ffffc494887bffec618fffffffa0b53c6080a7f650ffffffc04723888fffffffffd420f800ea20e3eac1037efffffe07720d3187067ca27e1fb03ab58948087fc7e06221bfc4f03fffe38062f86ffffa9054c59404f88607ffff1ec7ffa527f01cca8fffe637c4707f160ffc1fffffffc44c403dbfdd107ffd80a07ffff813789fab00e15c680c8509038502042bff385189f80eb60a44311ff61ffe1208c00e1928c1142c3fa7b920834 (by decide) (by decide +kernel)
private theorem j2050_6146 : NoSquares 2050 6146 := NoSquares.join b2050 b4098
private theorem j2_6146 : NoSquares 2 6146 := NoSquares.join b2 j2050_6146
private theorem j6146_10242 : NoSquares 6146 10242 := NoSquares.join b6146 b8194
private theorem j10242_14338 : NoSquares 10242 14338 := NoSquares.join b10242 b12290
private theorem j6146_14338 : NoSquares 6146 14338 := NoSquares.join j6146_10242 j10242_14338
private theorem j2_14338 : NoSquares 2 14338 := NoSquares.join j2_6146 j6146_14338
private theorem j16386_20482 : NoSquares 16386 20482 := NoSquares.join b16386 b18434
private theorem j14338_20482 : NoSquares 14338 20482 := NoSquares.join b14338 j16386_20482
private theorem j20482_24578 : NoSquares 20482 24578 := NoSquares.join b20482 b22530
private theorem j24578_28674 : NoSquares 24578 28674 := NoSquares.join b24578 b26626
private theorem j20482_28674 : NoSquares 20482 28674 := NoSquares.join j20482_24578 j24578_28674
private theorem j14338_28674 : NoSquares 14338 28674 := NoSquares.join j14338_20482 j20482_28674
private theorem j2_28674 : NoSquares 2 28674 := NoSquares.join j2_14338 j14338_28674
private theorem j30722_34818 : NoSquares 30722 34818 := NoSquares.join b30722 b32770
private theorem j28674_34818 : NoSquares 28674 34818 := NoSquares.join b28674 j30722_34818
private theorem j34818_38914 : NoSquares 34818 38914 := NoSquares.join b34818 b36866
private theorem j38914_43010 : NoSquares 38914 43010 := NoSquares.join b38914 b40962
private theorem j34818_43010 : NoSquares 34818 43010 := NoSquares.join j34818_38914 j38914_43010
private theorem j28674_43010 : NoSquares 28674 43010 := NoSquares.join j28674_34818 j34818_43010
private theorem j45058_49154 : NoSquares 45058 49154 := NoSquares.join b45058 b47106
private theorem j43010_49154 : NoSquares 43010 49154 := NoSquares.join b43010 j45058_49154
private theorem j49154_53250 : NoSquares 49154 53250 := NoSquares.join b49154 b51202
private theorem j53250_57346 : NoSquares 53250 57346 := NoSquares.join b53250 b55298
private theorem j49154_57346 : NoSquares 49154 57346 := NoSquares.join j49154_53250 j53250_57346
private theorem j43010_57346 : NoSquares 43010 57346 := NoSquares.join j43010_49154 j49154_57346
private theorem j28674_57346 : NoSquares 28674 57346 := NoSquares.join j28674_43010 j43010_57346
private theorem j2_57346 : NoSquares 2 57346 := NoSquares.join j2_28674 j28674_57346
private theorem j59394_63490 : NoSquares 59394 63490 := NoSquares.join b59394 b61442
private theorem j57346_63490 : NoSquares 57346 63490 := NoSquares.join b57346 j59394_63490
private theorem j63490_67586 : NoSquares 63490 67586 := NoSquares.join b63490 b65538
private theorem j67586_71682 : NoSquares 67586 71682 := NoSquares.join b67586 b69634
private theorem j63490_71682 : NoSquares 63490 71682 := NoSquares.join j63490_67586 j67586_71682
private theorem j57346_71682 : NoSquares 57346 71682 := NoSquares.join j57346_63490 j63490_71682
private theorem j73730_77826 : NoSquares 73730 77826 := NoSquares.join b73730 b75778
private theorem j71682_77826 : NoSquares 71682 77826 := NoSquares.join b71682 j73730_77826
private theorem j77826_81922 : NoSquares 77826 81922 := NoSquares.join b77826 b79874
private theorem j81922_86018 : NoSquares 81922 86018 := NoSquares.join b81922 b83970
private theorem j77826_86018 : NoSquares 77826 86018 := NoSquares.join j77826_81922 j81922_86018
private theorem j71682_86018 : NoSquares 71682 86018 := NoSquares.join j71682_77826 j77826_86018
private theorem j57346_86018 : NoSquares 57346 86018 := NoSquares.join j57346_71682 j71682_86018
private theorem j88066_92162 : NoSquares 88066 92162 := NoSquares.join b88066 b90114
private theorem j86018_92162 : NoSquares 86018 92162 := NoSquares.join b86018 j88066_92162
private theorem j92162_96258 : NoSquares 92162 96258 := NoSquares.join b92162 b94210
private theorem j96258_100354 : NoSquares 96258 100354 := NoSquares.join b96258 b98306
private theorem j92162_100354 : NoSquares 92162 100354 := NoSquares.join j92162_96258 j96258_100354
private theorem j86018_100354 : NoSquares 86018 100354 := NoSquares.join j86018_92162 j92162_100354
private theorem j102402_106498 : NoSquares 102402 106498 := NoSquares.join b102402 b104450
private theorem j100354_106498 : NoSquares 100354 106498 := NoSquares.join b100354 j102402_106498
private theorem j106498_110594 : NoSquares 106498 110594 := NoSquares.join b106498 b108546
private theorem j110594_114690 : NoSquares 110594 114690 := NoSquares.join b110594 b112642
private theorem j106498_114690 : NoSquares 106498 114690 := NoSquares.join j106498_110594 j110594_114690
private theorem j100354_114690 : NoSquares 100354 114690 := NoSquares.join j100354_106498 j106498_114690
private theorem j86018_114690 : NoSquares 86018 114690 := NoSquares.join j86018_100354 j100354_114690
private theorem j57346_114690 : NoSquares 57346 114690 := NoSquares.join j57346_86018 j86018_114690
private theorem j2_114690 : NoSquares 2 114690 := NoSquares.join j2_57346 j57346_114690
private theorem j116738_120834 : NoSquares 116738 120834 := NoSquares.join b116738 b118786
private theorem j114690_120834 : NoSquares 114690 120834 := NoSquares.join b114690 j116738_120834
private theorem j120834_124930 : NoSquares 120834 124930 := NoSquares.join b120834 b122882
private theorem j124930_129026 : NoSquares 124930 129026 := NoSquares.join b124930 b126978
private theorem j120834_129026 : NoSquares 120834 129026 := NoSquares.join j120834_124930 j124930_129026
private theorem j114690_129026 : NoSquares 114690 129026 := NoSquares.join j114690_120834 j120834_129026
private theorem j131074_135170 : NoSquares 131074 135170 := NoSquares.join b131074 b133122
private theorem j129026_135170 : NoSquares 129026 135170 := NoSquares.join b129026 j131074_135170
private theorem j135170_139266 : NoSquares 135170 139266 := NoSquares.join b135170 b137218
private theorem j139266_143362 : NoSquares 139266 143362 := NoSquares.join b139266 b141314
private theorem j135170_143362 : NoSquares 135170 143362 := NoSquares.join j135170_139266 j139266_143362
private theorem j129026_143362 : NoSquares 129026 143362 := NoSquares.join j129026_135170 j135170_143362
private theorem j114690_143362 : NoSquares 114690 143362 := NoSquares.join j114690_129026 j129026_143362
private theorem j145410_149506 : NoSquares 145410 149506 := NoSquares.join b145410 b147458
private theorem j143362_149506 : NoSquares 143362 149506 := NoSquares.join b143362 j145410_149506
private theorem j149506_153602 : NoSquares 149506 153602 := NoSquares.join b149506 b151554
private theorem j153602_157698 : NoSquares 153602 157698 := NoSquares.join b153602 b155650
private theorem j149506_157698 : NoSquares 149506 157698 := NoSquares.join j149506_153602 j153602_157698
private theorem j143362_157698 : NoSquares 143362 157698 := NoSquares.join j143362_149506 j149506_157698
private theorem j159746_163842 : NoSquares 159746 163842 := NoSquares.join b159746 b161794
private theorem j157698_163842 : NoSquares 157698 163842 := NoSquares.join b157698 j159746_163842
private theorem j163842_167938 : NoSquares 163842 167938 := NoSquares.join b163842 b165890
private theorem j167938_172034 : NoSquares 167938 172034 := NoSquares.join b167938 b169986
private theorem j163842_172034 : NoSquares 163842 172034 := NoSquares.join j163842_167938 j167938_172034
private theorem j157698_172034 : NoSquares 157698 172034 := NoSquares.join j157698_163842 j163842_172034
private theorem j143362_172034 : NoSquares 143362 172034 := NoSquares.join j143362_157698 j157698_172034
private theorem j114690_172034 : NoSquares 114690 172034 := NoSquares.join j114690_143362 j143362_172034
private theorem j174082_178178 : NoSquares 174082 178178 := NoSquares.join b174082 b176130
private theorem j172034_178178 : NoSquares 172034 178178 := NoSquares.join b172034 j174082_178178
private theorem j178178_182274 : NoSquares 178178 182274 := NoSquares.join b178178 b180226
private theorem j182274_186370 : NoSquares 182274 186370 := NoSquares.join b182274 b184322
private theorem j178178_186370 : NoSquares 178178 186370 := NoSquares.join j178178_182274 j182274_186370
private theorem j172034_186370 : NoSquares 172034 186370 := NoSquares.join j172034_178178 j178178_186370
private theorem j188418_192514 : NoSquares 188418 192514 := NoSquares.join b188418 b190466
private theorem j186370_192514 : NoSquares 186370 192514 := NoSquares.join b186370 j188418_192514
private theorem j192514_196610 : NoSquares 192514 196610 := NoSquares.join b192514 b194562
private theorem j196610_200706 : NoSquares 196610 200706 := NoSquares.join b196610 b198658
private theorem j192514_200706 : NoSquares 192514 200706 := NoSquares.join j192514_196610 j196610_200706
private theorem j186370_200706 : NoSquares 186370 200706 := NoSquares.join j186370_192514 j192514_200706
private theorem j172034_200706 : NoSquares 172034 200706 := NoSquares.join j172034_186370 j186370_200706
private theorem j202754_206850 : NoSquares 202754 206850 := NoSquares.join b202754 b204802
private theorem j200706_206850 : NoSquares 200706 206850 := NoSquares.join b200706 j202754_206850
private theorem j206850_210946 : NoSquares 206850 210946 := NoSquares.join b206850 b208898
private theorem j210946_215042 : NoSquares 210946 215042 := NoSquares.join b210946 b212994
private theorem j206850_215042 : NoSquares 206850 215042 := NoSquares.join j206850_210946 j210946_215042
private theorem j200706_215042 : NoSquares 200706 215042 := NoSquares.join j200706_206850 j206850_215042
private theorem j215042_219138 : NoSquares 215042 219138 := NoSquares.join b215042 b217090
private theorem j219138_223234 : NoSquares 219138 223234 := NoSquares.join b219138 b221186
private theorem j215042_223234 : NoSquares 215042 223234 := NoSquares.join j215042_219138 j219138_223234
private theorem j223234_227330 : NoSquares 223234 227330 := NoSquares.join b223234 b225282
private theorem j227330_231426 : NoSquares 227330 231426 := NoSquares.join b227330 b229378
private theorem j223234_231426 : NoSquares 223234 231426 := NoSquares.join j223234_227330 j227330_231426
private theorem j215042_231426 : NoSquares 215042 231426 := NoSquares.join j215042_223234 j223234_231426
private theorem j200706_231426 : NoSquares 200706 231426 := NoSquares.join j200706_215042 j215042_231426
private theorem j172034_231426 : NoSquares 172034 231426 := NoSquares.join j172034_200706 j200706_231426
private theorem j114690_231426 : NoSquares 114690 231426 := NoSquares.join j114690_172034 j172034_231426
private theorem j2_231426 : NoSquares 2 231426 := NoSquares.join j2_114690 j114690_231426
private theorem j233474_237570 : NoSquares 233474 237570 := NoSquares.join b233474 b235522
private theorem j231426_237570 : NoSquares 231426 237570 := NoSquares.join b231426 j233474_237570
private theorem j237570_241666 : NoSquares 237570 241666 := NoSquares.join b237570 b239618
private theorem j241666_245762 : NoSquares 241666 245762 := NoSquares.join b241666 b243714
private theorem j237570_245762 : NoSquares 237570 245762 := NoSquares.join j237570_241666 j241666_245762
private theorem j231426_245762 : NoSquares 231426 245762 := NoSquares.join j231426_237570 j237570_245762
private theorem j247810_251906 : NoSquares 247810 251906 := NoSquares.join b247810 b249858
private theorem j245762_251906 : NoSquares 245762 251906 := NoSquares.join b245762 j247810_251906
private theorem j251906_256002 : NoSquares 251906 256002 := NoSquares.join b251906 b253954
private theorem j256002_260098 : NoSquares 256002 260098 := NoSquares.join b256002 b258050
private theorem j251906_260098 : NoSquares 251906 260098 := NoSquares.join j251906_256002 j256002_260098
private theorem j245762_260098 : NoSquares 245762 260098 := NoSquares.join j245762_251906 j251906_260098
private theorem j231426_260098 : NoSquares 231426 260098 := NoSquares.join j231426_245762 j245762_260098
private theorem j262146_266242 : NoSquares 262146 266242 := NoSquares.join b262146 b264194
private theorem j260098_266242 : NoSquares 260098 266242 := NoSquares.join b260098 j262146_266242
private theorem j266242_270338 : NoSquares 266242 270338 := NoSquares.join b266242 b268290
private theorem j270338_274434 : NoSquares 270338 274434 := NoSquares.join b270338 b272386
private theorem j266242_274434 : NoSquares 266242 274434 := NoSquares.join j266242_270338 j270338_274434
private theorem j260098_274434 : NoSquares 260098 274434 := NoSquares.join j260098_266242 j266242_274434
private theorem j276482_280578 : NoSquares 276482 280578 := NoSquares.join b276482 b278530
private theorem j274434_280578 : NoSquares 274434 280578 := NoSquares.join b274434 j276482_280578
private theorem j280578_284674 : NoSquares 280578 284674 := NoSquares.join b280578 b282626
private theorem j284674_288770 : NoSquares 284674 288770 := NoSquares.join b284674 b286722
private theorem j280578_288770 : NoSquares 280578 288770 := NoSquares.join j280578_284674 j284674_288770
private theorem j274434_288770 : NoSquares 274434 288770 := NoSquares.join j274434_280578 j280578_288770
private theorem j260098_288770 : NoSquares 260098 288770 := NoSquares.join j260098_274434 j274434_288770
private theorem j231426_288770 : NoSquares 231426 288770 := NoSquares.join j231426_260098 j260098_288770
private theorem j290818_294914 : NoSquares 290818 294914 := NoSquares.join b290818 b292866
private theorem j288770_294914 : NoSquares 288770 294914 := NoSquares.join b288770 j290818_294914
private theorem j294914_299010 : NoSquares 294914 299010 := NoSquares.join b294914 b296962
private theorem j299010_303106 : NoSquares 299010 303106 := NoSquares.join b299010 b301058
private theorem j294914_303106 : NoSquares 294914 303106 := NoSquares.join j294914_299010 j299010_303106
private theorem j288770_303106 : NoSquares 288770 303106 := NoSquares.join j288770_294914 j294914_303106
private theorem j305154_309250 : NoSquares 305154 309250 := NoSquares.join b305154 b307202
private theorem j303106_309250 : NoSquares 303106 309250 := NoSquares.join b303106 j305154_309250
private theorem j309250_313346 : NoSquares 309250 313346 := NoSquares.join b309250 b311298
private theorem j313346_317442 : NoSquares 313346 317442 := NoSquares.join b313346 b315394
private theorem j309250_317442 : NoSquares 309250 317442 := NoSquares.join j309250_313346 j313346_317442
private theorem j303106_317442 : NoSquares 303106 317442 := NoSquares.join j303106_309250 j309250_317442
private theorem j288770_317442 : NoSquares 288770 317442 := NoSquares.join j288770_303106 j303106_317442
private theorem j319490_323586 : NoSquares 319490 323586 := NoSquares.join b319490 b321538
private theorem j317442_323586 : NoSquares 317442 323586 := NoSquares.join b317442 j319490_323586
private theorem j323586_327682 : NoSquares 323586 327682 := NoSquares.join b323586 b325634
private theorem j327682_331778 : NoSquares 327682 331778 := NoSquares.join b327682 b329730
private theorem j323586_331778 : NoSquares 323586 331778 := NoSquares.join j323586_327682 j327682_331778
private theorem j317442_331778 : NoSquares 317442 331778 := NoSquares.join j317442_323586 j323586_331778
private theorem j333826_337922 : NoSquares 333826 337922 := NoSquares.join b333826 b335874
private theorem j331778_337922 : NoSquares 331778 337922 := NoSquares.join b331778 j333826_337922
private theorem j337922_342018 : NoSquares 337922 342018 := NoSquares.join b337922 b339970
private theorem j342018_346114 : NoSquares 342018 346114 := NoSquares.join b342018 b344066
private theorem j337922_346114 : NoSquares 337922 346114 := NoSquares.join j337922_342018 j342018_346114
private theorem j331778_346114 : NoSquares 331778 346114 := NoSquares.join j331778_337922 j337922_346114
private theorem j317442_346114 : NoSquares 317442 346114 := NoSquares.join j317442_331778 j331778_346114
private theorem j288770_346114 : NoSquares 288770 346114 := NoSquares.join j288770_317442 j317442_346114
private theorem j231426_346114 : NoSquares 231426 346114 := NoSquares.join j231426_288770 j288770_346114
private theorem j348162_352258 : NoSquares 348162 352258 := NoSquares.join b348162 b350210
private theorem j346114_352258 : NoSquares 346114 352258 := NoSquares.join b346114 j348162_352258
private theorem j352258_356354 : NoSquares 352258 356354 := NoSquares.join b352258 b354306
private theorem j356354_360450 : NoSquares 356354 360450 := NoSquares.join b356354 b358402
private theorem j352258_360450 : NoSquares 352258 360450 := NoSquares.join j352258_356354 j356354_360450
private theorem j346114_360450 : NoSquares 346114 360450 := NoSquares.join j346114_352258 j352258_360450
private theorem j362498_366594 : NoSquares 362498 366594 := NoSquares.join b362498 b364546
private theorem j360450_366594 : NoSquares 360450 366594 := NoSquares.join b360450 j362498_366594
private theorem j366594_370690 : NoSquares 366594 370690 := NoSquares.join b366594 b368642
private theorem j370690_374786 : NoSquares 370690 374786 := NoSquares.join b370690 b372738
private theorem j366594_374786 : NoSquares 366594 374786 := NoSquares.join j366594_370690 j370690_374786
private theorem j360450_374786 : NoSquares 360450 374786 := NoSquares.join j360450_366594 j366594_374786
private theorem j346114_374786 : NoSquares 346114 374786 := NoSquares.join j346114_360450 j360450_374786
private theorem j376834_380930 : NoSquares 376834 380930 := NoSquares.join b376834 b378882
private theorem j374786_380930 : NoSquares 374786 380930 := NoSquares.join b374786 j376834_380930
private theorem j380930_385026 : NoSquares 380930 385026 := NoSquares.join b380930 b382978
private theorem j385026_389122 : NoSquares 385026 389122 := NoSquares.join b385026 b387074
private theorem j380930_389122 : NoSquares 380930 389122 := NoSquares.join j380930_385026 j385026_389122
private theorem j374786_389122 : NoSquares 374786 389122 := NoSquares.join j374786_380930 j380930_389122
private theorem j391170_395266 : NoSquares 391170 395266 := NoSquares.join b391170 b393218
private theorem j389122_395266 : NoSquares 389122 395266 := NoSquares.join b389122 j391170_395266
private theorem j395266_399362 : NoSquares 395266 399362 := NoSquares.join b395266 b397314
private theorem j399362_403458 : NoSquares 399362 403458 := NoSquares.join b399362 b401410
private theorem j395266_403458 : NoSquares 395266 403458 := NoSquares.join j395266_399362 j399362_403458
private theorem j389122_403458 : NoSquares 389122 403458 := NoSquares.join j389122_395266 j395266_403458
private theorem j374786_403458 : NoSquares 374786 403458 := NoSquares.join j374786_389122 j389122_403458
private theorem j346114_403458 : NoSquares 346114 403458 := NoSquares.join j346114_374786 j374786_403458
private theorem j405506_409602 : NoSquares 405506 409602 := NoSquares.join b405506 b407554
private theorem j403458_409602 : NoSquares 403458 409602 := NoSquares.join b403458 j405506_409602
private theorem j409602_413698 : NoSquares 409602 413698 := NoSquares.join b409602 b411650
private theorem j413698_417794 : NoSquares 413698 417794 := NoSquares.join b413698 b415746
private theorem j409602_417794 : NoSquares 409602 417794 := NoSquares.join j409602_413698 j413698_417794
private theorem j403458_417794 : NoSquares 403458 417794 := NoSquares.join j403458_409602 j409602_417794
private theorem j419842_423938 : NoSquares 419842 423938 := NoSquares.join b419842 b421890
private theorem j417794_423938 : NoSquares 417794 423938 := NoSquares.join b417794 j419842_423938
private theorem j423938_428034 : NoSquares 423938 428034 := NoSquares.join b423938 b425986
private theorem j428034_432130 : NoSquares 428034 432130 := NoSquares.join b428034 b430082
private theorem j423938_432130 : NoSquares 423938 432130 := NoSquares.join j423938_428034 j428034_432130
private theorem j417794_432130 : NoSquares 417794 432130 := NoSquares.join j417794_423938 j423938_432130
private theorem j403458_432130 : NoSquares 403458 432130 := NoSquares.join j403458_417794 j417794_432130
private theorem j434178_438274 : NoSquares 434178 438274 := NoSquares.join b434178 b436226
private theorem j432130_438274 : NoSquares 432130 438274 := NoSquares.join b432130 j434178_438274
private theorem j438274_442370 : NoSquares 438274 442370 := NoSquares.join b438274 b440322
private theorem j442370_446466 : NoSquares 442370 446466 := NoSquares.join b442370 b444418
private theorem j438274_446466 : NoSquares 438274 446466 := NoSquares.join j438274_442370 j442370_446466
private theorem j432130_446466 : NoSquares 432130 446466 := NoSquares.join j432130_438274 j438274_446466
private theorem j446466_450562 : NoSquares 446466 450562 := NoSquares.join b446466 b448514
private theorem j450562_454658 : NoSquares 450562 454658 := NoSquares.join b450562 b452610
private theorem j446466_454658 : NoSquares 446466 454658 := NoSquares.join j446466_450562 j450562_454658
private theorem j454658_458754 : NoSquares 454658 458754 := NoSquares.join b454658 b456706
private theorem j458754_462101 : NoSquares 458754 462101 := NoSquares.join b458754 b460802
private theorem j454658_462101 : NoSquares 454658 462101 := NoSquares.join j454658_458754 j458754_462101
private theorem j446466_462101 : NoSquares 446466 462101 := NoSquares.join j446466_454658 j454658_462101
private theorem j432130_462101 : NoSquares 432130 462101 := NoSquares.join j432130_446466 j446466_462101
private theorem j403458_462101 : NoSquares 403458 462101 := NoSquares.join j403458_432130 j432130_462101
private theorem j346114_462101 : NoSquares 346114 462101 := NoSquares.join j346114_403458 j403458_462101
private theorem j231426_462101 : NoSquares 231426 462101 := NoSquares.join j231426_346114 j346114_462101
private theorem j2_462101 : NoSquares 2 462101 := NoSquares.join j2_231426 j231426_462101
theorem checked : NoSquares 2 462101 := j2_462101
end A340230.SquareCertificate

theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1.H1 := by
  intro r hlo hhi
  by_cases h1 : r = 1
  · subst r
    intro hrun
    exact (by decide : ¬((1*1+2 : ℕ).divisors.card = 2^2*(1*1:ℕ).divisors.card))
      (hrun 2 (by decide))
  · exact A340230.SquareCertificate.checked r (by omega) (by omega)
