import OMAStatements.S_oeis_a308838

/-
Adapted from David Lai, Magic Squares of Squares over Finite Fields and an Extension to Arbitrary Powers.
https://github.com/jiji7879/magic-squares-fields-lean/tree/93efc5597843c9da7e5ce26176f90a40ea7508d6

MIT License

Copyright (c) 2026 David Lai

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace Proof_S_oeis_a308838

section

structure Square3 (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  g : R
  h : R
  i : R

theorem Square3.ext_fields {R : Type*} {x y : Square3 R}
    (ha : x.a = y.a)
    (hb : x.b = y.b)
    (hc : x.c = y.c)
    (hd : x.d = y.d)
    (he : x.e = y.e)
    (hf : x.f = y.f)
    (hg : x.g = y.g)
    (hh : x.h = y.h)
    (hi : x.i = y.i)
    : x = y := by
  cases x
  cases y
  simp_all

namespace Square3

variable {R : Type*}

def IsMagic [Add R] (M : Square3 R) : Prop :=
  M.a + M.b + M.c = M.d + M.e + M.f ∧
  M.a + M.b + M.c = M.g + M.h + M.i ∧
  M.a + M.b + M.c = M.a + M.d + M.g ∧
  M.a + M.b + M.c = M.b + M.e + M.h ∧
  M.a + M.b + M.c = M.c + M.f + M.i ∧
  M.a + M.b + M.c = M.a + M.e + M.i ∧
  M.a + M.b + M.c = M.c + M.e + M.g

def parametrized [Ring R] (E U V : R) : Square3 R where
  a := E + U
  b := E - U - V
  c := E + V
  d := E - U + V
  e := E
  f := E + U - V
  g := E - V
  h := E + U + V
  i := E - U

theorem parametrized_isMagic [CommRing R] (E U V : R) :
    IsMagic (parametrized E U V) := by
  unfold IsMagic parametrized
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · ring

theorem universal_form [CommRing R] (M : Square3 R) (hM : IsMagic M) :
    M = parametrized M.e (M.a - M.e) (M.c - M.e) := by
  rcases hM with ⟨hr2, hr3, hc1, hc2, hc3, hd1, hd2⟩
  have hs : M.a + M.b + M.c = 3 * M.e := by
    linear_combination hc2 + hd1 + hd2 - hr3
  have hb : M.b = 3 * M.e - M.a - M.c := by
    linear_combination hs
  have hi : M.i = 2 * M.e - M.a := by
    linear_combination hs - hd1
  have hg : M.g = 2 * M.e - M.c := by
    linear_combination hs - hd2
  have hh : M.h = M.a + M.c - M.e := by
    linear_combination -hc2
  have hd : M.d = M.e - M.a + M.c := by
    linear_combination hs - hc1 - hg
  have hf : M.f = M.e + M.a - M.c := by
    linear_combination hs - hr2 - hd
  apply Square3.ext_fields <;> simp [parametrized, hb, hd, hf, hg, hh, hi] <;> ring

def entries (M : Square3 R) : Fin 9 → R :=
  ![M.a, M.b, M.c, M.d, M.e, M.f, M.g, M.h, M.i]

def PairwiseDistinct (M : Square3 R) : Prop :=
  Function.Injective M.entries

end Square3

end

section

def IsNthPower {R : Type*} [Monoid R] (n : ℕ) (x : R) : Prop :=
  ∃ y : R, y ^ n = x

def IsMagicOfPowers {R : Type*} [CommRing R] (n : ℕ) (M : Square3 R) : Prop :=
  M.IsMagic ∧ M.PairwiseDistinct ∧ ∀ k : Fin 9, IsNthPower n (M.entries k)

def IsNParker (R : Type*) [CommRing R] (n : ℕ) : Prop :=
  ¬ ∃ M : Square3 R, IsMagicOfPowers n M

def IsParker (R : Type*) [CommRing R] : Prop :=
  IsNParker R 2

end

section

namespace Square3

variable {R S : Type*}

def map (f : R → S) (M : Square3 R) : Square3 S where
  a := f M.a
  b := f M.b
  c := f M.c
  d := f M.d
  e := f M.e
  f := f M.f
  g := f M.g
  h := f M.h
  i := f M.i

@[simp] theorem map_entries (f : R → S) (M : Square3 R) (k : Fin 9) :
    (M.map f).entries k = f (M.entries k) := by
  fin_cases k <;> rfl

theorem map_isMagicOfPowers [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) {n : ℕ} {M : Square3 R}
    (hM : IsMagicOfPowers n M) : IsMagicOfPowers n (M.map f) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases hM.1 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simpa only [IsMagic, map, ← map_add] using
      And.intro (congrArg f h1) (And.intro (congrArg f h2)
        (And.intro (congrArg f h3) (And.intro (congrArg f h4)
          (And.intro (congrArg f h5) (And.intro (congrArg f h6) (congrArg f h7))))))
  · intro i j hij
    exact hM.2.1 (hf (by simpa only [map_entries] using hij))
  · intro k
    obtain ⟨x, hx⟩ := hM.2.2 k
    exact ⟨f x, by simpa only [map_entries, ← map_pow] using congrArg f hx⟩

end Square3

theorem exists_magic_of_powers_iff_of_ringEquiv {F K : Type*}
    [CommRing F] [CommRing K] (e : F ≃+* K) (n : ℕ) :
    (∃ M : Square3 F, IsMagicOfPowers n M) ↔
      ∃ M : Square3 K, IsMagicOfPowers n M := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M.map e, Square3.map_isMagicOfPowers e.toRingHom e.injective hM⟩
  · rintro ⟨M, hM⟩
    exact ⟨M.map e.symm, Square3.map_isMagicOfPowers e.symm.toRingHom e.symm.injective hM⟩

theorem isNParker_iff_of_ringEquiv {F K : Type*} [CommRing F] [CommRing K]
    (e : F ≃+* K) (n : ℕ) : IsNParker F n ↔ IsNParker K n := by
  exact not_congr (exists_magic_of_powers_iff_of_ringEquiv e n)

theorem isNParker_iff_of_card_eq {F K : Type*} [Field F] [Field K]
    [Fintype F] [Fintype K] (hcard : Fintype.card F = Fintype.card K) (n : ℕ) :
    IsNParker F n ↔ IsNParker K n :=
  isNParker_iff_of_ringEquiv (FiniteField.ringEquivOfCardEq hcard) n

theorem isNParker_iff_zmod_of_card_eq {F : Type*} [Field F] [Fintype F]
    {p : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p) (n : ℕ) :
    IsNParker F n ↔ IsNParker (ZMod p) n :=
  isNParker_iff_of_card_eq (hcard.trans (ZMod.card p).symm) n

end

section
namespace Certificates

structure NatSquareCertificate where
  q : ℕ
  roots : Square3 ℕ

namespace NatSquareCertificate

def residues (c : NatSquareCertificate) : Square3 ℕ :=
  c.roots.map (fun r => r ^ 2 % c.q)

def magicModulo (q : ℕ) (m : Square3 ℕ) : Prop :=
  (m.a + m.b + m.c) % q = (m.d + m.e + m.f) % q ∧
  (m.a + m.b + m.c) % q = (m.g + m.h + m.i) % q ∧
  (m.a + m.b + m.c) % q = (m.a + m.d + m.g) % q ∧
  (m.a + m.b + m.c) % q = (m.b + m.e + m.h) % q ∧
  (m.a + m.b + m.c) % q = (m.c + m.f + m.i) % q ∧
  (m.a + m.b + m.c) % q = (m.a + m.e + m.i) % q ∧
  (m.a + m.b + m.c) % q = (m.c + m.e + m.g) % q

instance (q : ℕ) (m : Square3 ℕ) : Decidable (magicModulo q m) := by
  unfold magicModulo
  infer_instance

def Valid (c : NatSquareCertificate) : Prop :=
  0 < c.q ∧ Function.Injective c.residues.entries ∧ magicModulo c.q c.residues

instance (c : NatSquareCertificate) : Decidable c.Valid := by
  unfold Valid
  infer_instance

def square (c : NatSquareCertificate) : Square3 (ZMod c.q) :=
  c.residues.map Nat.cast

private theorem cast_line_eq {q a b c d e f : ℕ}
    (h : (a + b + c) % q = (d + e + f) % q) :
    (a : ZMod q) + b + c = (d : ZMod q) + e + f := by
  simpa only [Nat.cast_add] using (ZMod.natCast_eq_natCast_iff' _ _ q).mpr h

theorem valid_sound {c : NatSquareCertificate} (hc : c.Valid) :
    IsMagicOfPowers 2 c.square := by
  rcases hc with ⟨_, hd, hm⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨cast_line_eq h1, cast_line_eq h2, cast_line_eq h3,
      cast_line_eq h4, cast_line_eq h5, cast_line_eq h6, cast_line_eq h7⟩
  · intro i j hij
    apply hd
    have hv := congrArg ZMod.val hij
    simpa only [square, residues, Square3.map_entries, ZMod.val_natCast, Nat.mod_mod] using hv
  · intro k
    refine ⟨(c.roots.entries k : ZMod c.q), ?_⟩
    simp only [square, residues, Square3.map_entries, ZMod.natCast_mod, Nat.cast_pow]

end NatSquareCertificate
end Certificates
end

section
namespace Certificates

def q3Exceptions : List ℕ := [3, 7, 11, 19, 23, 27, 31, 43, 47, 67, 243]

inductive Q3Step where
  | factor (d : ℕ)
  | exception
  | witness (roots : Square3 ℕ)

namespace Q3Step

def Valid (q : ℕ) : Q3Step → Prop
  | .factor d => 1 < d ∧ d < q ∧ q % d = 0
  | .exception => q ∈ q3Exceptions
  | .witness roots => (NatSquareCertificate.mk q roots).Valid

instance (q : ℕ) (s : Q3Step) : Decidable (s.Valid q) := by
  cases s <;> unfold Valid <;> infer_instance

theorem valid_sound {s : Q3Step} {q : ℕ} (h : s.Valid q)
    (hp : q.Prime) (he : q ∉ q3Exceptions) :
    ∃ M : Square3 (ZMod q), IsMagicOfPowers 2 M := by
  cases s with
  | factor d =>
    obtain ⟨hd, hdq, hm⟩ := h
    have hv := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm)
    omega
  | exception => exact False.elim (he h)
  | witness roots => exact ⟨_, NatSquareCertificate.valid_sound h⟩

end Q3Step

end Certificates
end

section
namespace Certificates

open jacobiSym in
private def jacobiLoop : ℕ → ℕ → ℕ → Bool → ℤ
  | 0, _, _, _ => 0
  | fuel + 1, a, b, flip =>
    if a % 4 = 0 then jacobiLoop fuel (a / 4) b flip
    else if a % 2 = 0 then jacobiLoop fuel (a / 2) b (xor (b % 8 = 3 ∨ b % 8 = 5) flip)
    else if a = 1 then if flip then -1 else 1
    else if b % a = 0 then 0
    else jacobiLoop fuel (b % a) a (xor (a % 4 = 3 ∧ b % 4 = 3) flip)

open jacobiSym in
private theorem jacobiLoop_correct {fuel a b : ℕ} {flip : Bool}
    (ha : 0 < a) (hf : a < fuel) (hb2 : b % 2 = 1) (hb1 : b > 1) :
    jacobiLoop fuel a b flip = if flip then -jacobiSym a b else jacobiSym a b := by
  induction fuel generalizing a b flip with
  | zero => omega
  | succ fuel ih =>
    unfold jacobiLoop
    split <;> rename_i ha4
    · have hpos : 0 < a / 4 :=
        Nat.div_pos (Nat.le_of_dvd ha (Nat.dvd_of_mod_eq_zero ha4)) (by decide)
      rw [ih hpos (by omega) hb2 hb1]
      simp only [Int.natCast_ediv, Nat.cast_ofNat, div_four_left (a := a) (mod_cast ha4) hb2]
    split <;> rename_i ha2
    · have hpos : 0 < a / 2 :=
        Nat.div_pos (Nat.le_of_dvd ha (Nat.dvd_of_mod_eq_zero ha2)) (by decide)
      rw [ih hpos (by omega) hb2 hb1]
      simp only [Int.natCast_ediv, Nat.cast_ofNat, ← even_odd (a := a) (mod_cast ha2) hb2]
      by_cases h : b % 8 = 3 ∨ b % 8 = 5 <;> simp [h]; cases flip <;> simp
    split <;> rename_i ha1
    · subst a
      simp
    split <;> rename_i hba
    · suffices jacobiSym a b = 0 by simp [this]
      refine eq_zero_iff.mpr ⟨fun h ↦ absurd (h ▸ hb1) (by decide), ?_⟩
      rwa [Int.gcd_natCast_natCast, Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero hba)]
    have hlt := Nat.mod_lt b ha
    rw [ih (Nat.pos_of_ne_zero hba) (by omega) (by omega) (by omega)]
    simp only [Int.natCast_mod, ← mod_left]
    rw [← quadratic_reciprocity_if (Nat.mod_two_ne_zero.mp ha2) hb2]
    by_cases h : a % 4 = 3 ∧ b % 4 = 3 <;> simp [h]; cases flip <;> simp

private def residueTest (q a : ℕ) : Bool :=
  a == 0 || jacobiLoop (a + 1) a q false == 1

private theorem residueTest_sound {q a : ℕ} [Fact q.Prime]
    (hq : q % 4 = 3) (h : residueTest q a = true) :
    IsNthPower 2 (a : ZMod q) := by
  haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  simp only [residueTest, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact ⟨0, by simp⟩
  by_cases ha : a = 0
  · subst a
    exact ⟨0, by simp⟩
  have h' : legendreSym q (a : ℤ) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    have hj := jacobiLoop_correct (fuel := a + 1) (b := q) (flip := false)
      (Nat.pos_of_ne_zero ha) (by omega) (by omega) (Fact.out : q.Prime).one_lt
    simp only [Bool.false_eq_true, if_false] at hj
    exact hj.symm.trans h
  have hs : IsSquare (a : ZMod q) := by
    by_cases hz : (a : ZMod q) = 0
    · simp [hz]
    apply (quadraticChar_one_iff_isSquare hz).mp
    simpa only [legendreSym, Int.cast_natCast] using h'
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp hs
  exact ⟨r, hr.symm⟩

private def primeResidues (q u v : ℕ) : Square3 ℕ :=
  (Square3.parametrized (1 : ℤ) (u : ℤ) (v : ℤ)).map (fun x => (x % (q : ℤ)).toNat)

private def primeWitnessCheck (q u v : ℕ) : Bool :=
  let xs := List.ofFn (primeResidues q u v).entries
  decide xs.Nodup && xs.all (residueTest q)

private theorem primeResidue_cast {q u v : ℕ} (hq : 0 < q) (k : Fin 9) :
    ((primeResidues q u v).entries k : ZMod q) =
      (Square3.parametrized (1 : ZMod q) (u : ZMod q) (v : ZMod q)).entries k := by
  simp only [primeResidues, Square3.map_entries]
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne')),
    ZMod.intCast_mod]
  fin_cases k <;> simp [Square3.parametrized, Square3.entries]

private theorem primeWitness_sound {q u v : ℕ} (hp : q.Prime) (hm : q % 4 = 3)
    (h : primeWitnessCheck q u v = true) :
    ∃ M : Square3 (ZMod q), IsMagicOfPowers 2 M := by
  letI : Fact q.Prime := ⟨hp⟩
  letI : NeZero q := ⟨hp.ne_zero⟩
  simp only [primeWitnessCheck, Bool.and_eq_true, decide_eq_true_eq, List.nodup_ofFn] at h
  refine ⟨Square3.parametrized (1 : ZMod q) (u : ZMod q) (v : ZMod q),
    Square3.parametrized_isMagic _ _ _, ?_, ?_⟩
  · intro i j hij
    rw [← primeResidue_cast hp.pos, ← primeResidue_cast hp.pos] at hij
    apply h.1
    have hi (k : Fin 9) : (primeResidues q u v).entries k < q := by
      simp only [primeResidues, Square3.map_entries]
      have hq' : (0 : ℤ) < q := by exact_mod_cast hp.pos
      have hlt := Int.emod_lt_of_pos ((Square3.parametrized (1 : ℤ) (u : ℤ) (v : ℤ)).entries k) hq'
      omega
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (hi i), Nat.mod_eq_of_lt (hi j)]
      using congrArg ZMod.val hij
  · intro k
    rw [← primeResidue_cast hp.pos]
    exact residueTest_sound hm (List.all_eq_true.mp h.2 _ (List.mem_ofFn.mpr ⟨k, rfl⟩))

end Certificates

namespace Certificates

private def sieveModulus : ℕ := 2903775511555279803023174864166140404845228761969778627101141839318630354131913148718157825308298335287985368473982611555148661663333023178291402119421484553385515765831512441803996425951513086447100980862026122164262081616021130587497853802885830115639327460909636718944783285770656342604598491113326147439710

private theorem sieveModulus_dvd_factorial : sieveModulus ∣ Nat.factorial 744 := by
  decide +kernel

private def skipPrimeTest (q : ℕ) : Bool :=
  q3Exceptions.contains q ||
    if q ≤ 744 then q.minFac < q else q.gcd sieveModulus != 1

private theorem skipPrimeTest_false {q : ℕ} (hp : q.Prime) (he : q ∉ q3Exceptions) :
    skipPrimeTest q = false := by
  simp only [skipPrimeTest, List.contains_eq_mem, decide_eq_false_iff_not.mpr he, Bool.false_or]
  split_ifs with hs
  · simp [hp.minFac_eq]
  · suffices hg : q.gcd sieveModulus = 1 by simp [hg]
    rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left q sieveModulus) with h | h
    · exact h
    · exact False.elim (hs ((hp.dvd_factorial).mp
        (h ▸ (Nat.gcd_dvd_right q sieveModulus).trans sieveModulus_dvd_factorial)))

private def checkPrimeCode (q code : ℕ) : Bool :=
  if code < 4096 then
    let v := ((8 * code + 1).sqrt + 1) / 2
    primeWitnessCheck q (code - v * (v - 1) / 2) v
  else primeWitnessCheck q (code - 4096) (3 * (code - 4096))

private theorem checkPrimeCode_sound {q code : ℕ} (hp : q.Prime) (hm : q % 4 = 3)
    (h : checkPrimeCode q code = true) :
    ∃ M : Square3 (ZMod q), IsMagicOfPowers 2 M := by
  unfold checkPrimeCode at h
  split at h <;> exact primeWitness_sound hp hm h

private def checkPrimeBlock : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, q, data =>
    if skipPrimeTest q then checkPrimeBlock n (q + 4) data
    else checkPrimeCode q (data % 8192) && checkPrimeBlock n (q + 4) (data / 8192)

private theorem checkPrimeBlock_sound {n q data k : ℕ} (hk : k < n)
    (hc : checkPrimeBlock n q data = true)
    (hp : (q + 4 * k).Prime) (hm : (q + 4 * k) % 4 = 3)
    (hq : q + 4 * k < 553739) (he : q + 4 * k ∉ q3Exceptions) :
    ∃ M : Square3 (ZMod (q + 4 * k)), IsMagicOfPowers 2 M := by
  induction n generalizing q data k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero] at hp hm hq he ⊢
      simp only [checkPrimeBlock, skipPrimeTest_false hp he, Bool.false_eq_true, if_false, Bool.and_eq_true] at hc
      exact checkPrimeCode_sound hp hm hc.1
    | succ k =>
      have heq : q + 4 * (k + 1) = (q + 4) + 4 * k := by omega
      rw [heq] at hp hm hq he ⊢
      simp only [checkPrimeBlock] at hc
      split at hc
      · exact ih (by omega) hc hp hm hq he
      · exact ih (by omega) (Bool.and_eq_true_iff.mp hc).2 hp hm hq he

private def PrimeInterval (lo hi : ℕ) : Prop := ∀ q, lo ≤ q → q < hi → q < 553739 →
    q % 4 = 3 → q.Prime → q ∉ q3Exceptions → ∃ M : Square3 (ZMod q), IsMagicOfPowers 2 M

private theorem primeInterval_of_check {lo n data : ℕ} (hl : lo % 4 = 3)
    (h : checkPrimeBlock n lo data = true) : PrimeInterval lo (lo + 4 * n) := by
  intro q hlo hhi hq hm hp he
  have hk : (q - lo) / 4 < n := by omega
  have heq : lo + 4 * ((q - lo) / 4) = q := by omega
  generalize (q - lo) / 4 = k at hk heq
  subst q
  exact checkPrimeBlock_sound hk h hp hm hq he

private theorem primeInterval_union {a b c : ℕ} (hab : PrimeInterval a b)
    (hbc : PrimeInterval b c) : PrimeInterval a c := by
  intro q ha hc hq hm hp he
  by_cases hb : q < b
  · exact hab q ha hb hq hm hp he
  · exact hbc q (by omega) hc hq hm hp he

end Certificates

namespace Certificates

private theorem primeBlock0 : PrimeInterval 3 4099 :=
  primeInterval_of_check (n := 1024) (data := 0x36d0f019b812c07410901503640544a003d80a83d24541c205d007e3640c717588a810503d8a0821807b1e001980540f908283801b207b12b80a807e1b93f782a00cc50b0e5897858c03f22804a41c00750150a4805403f13787e02c41f82a80b342e802a1eb00a859e04b1f801280746c705d812c2ee1053e0827c34811102581980541e91ab0a484980f501380e86a411106109781500e01d501987b41f803600fc1b202701d041420a06611f84f815f12609480fc08c18f01504440541e90dd80a83e84c105406900cc1e002587701ea04b025012c4ae02a05411b00cc0270bf0dec05434912b91245c412925e0c105c443603a86ec67602a01d04143f607b03323ccf724a50578390c6003f1a4009c7740a801d09f04be02a202075420a18f1ba80a81940752858ff80cc13e0ee083408c20d22a00a820a0a8260908022008432580e84b433f03a88fc252304086012c24c04b08281d47e014225602a00541330e481ec98425f0bf035407e4510150b181f413e1e080a822002a20c00a83b811801f9280d86027209812c27c1a403a8da041a29407a88640f625f01500a83d274403a86900544a5088095c21803f12f04a4e5a0af0bb908041a5c70151218c24066) (by decide) (by decide +kernel)

private theorem primeBlock1 : PrimeInterval 4099 8195 :=
  primeInterval_of_check (n := 1024) (data := 0x9bc15c03a14100a805502d1d501ed19e07511707547280f5025850808c02a31a05f86d004b1a902b80cc3ed01387603b82cd0420414b1212901500a80741fb023019815c25701f809c04e105015071407e23f01502103921e00ba06900960c201501d47a21050b1128075402a0d280a807e1111b20ce828426001386940cc04b46587f80d812401f844424c58905d8e10eea11101f81184e607b2501b708401350d201983f620c08492782225d608c009c3aa10503304443aa02a102922c0cc4a0072019813e0d516a98c00960a801503380541fb0bf07240f626f34d80a80ea03f16b8ea894e45001500e87cb10401504cc0961d5077812c3d207b0c78ee82846dc01380a820a2f407780a87c206c06c847008c0d50bb8d4815e03a228036415c02a08e00a83f60c208281d47a00e08e904a01ea02a09997dcf7202731380e917418103604d432404b26285d093c04b0f9863805402a0f001981940a549108640ea4a001506940cc1110f602bc07e04a01d078030407b) (by decide) (by decide +kernel)

private theorem primeBlock2 : PrimeInterval 8195 12291 :=
  primeInterval_of_check (n := 1024) (data := 0x13e03a84c00a80d804b1770cfc37622e2b800a84ac0d90150830bd603a08d41806744a709a8b5c2667b00888a383c007521002ec4e403f02580fc3e84921eb03800f602a45f012c3f00271a900fc7a03fc0d207a42205d40d28a5c1c827e0bb91440f63b60ba04442380750e2812c05412903302b830207501500a807e1050671a6c15e03f0150490074260015031808c1d50e284a420a0e090601d40cc10510281ed14004a80c041415039417e809c0743481c787700cc02a1390bf41503b608282ec07e8cf10c83383f626f036012c71e33f013871415c03f0d281ec05444d10c87802e807b2df875471e24c0ee012828425f015073832406c0d200a84c01e90d280e809618203309800541280860444f1a04b0150b1805427e1ca12780ea21d01d00a807427c08608b80551b7015036404e33b2ea0f040cc39c0c7104409414214b83080540660fd90740544200ea812c2e80a80c08e3c3721110ec07801760e40139fbc7244190dc812c47e03f) (by decide) (by decide +kernel)

private theorem primeBlock3 : PrimeInterval 12291 16387 :=
  primeInterval_of_check (n := 1024) (data := 0x22207b17a009c324105015036407412614911240ea2c708e0b3469013e01d22f805412801504140f63e511716d422243303a80fc31e02a0f49b4825210501381ec9403561630bd07541d502581ec41a25701387a420a2fd08887a405403a0ee04cc6900a80258e0c2220ae01f812c15e02a13f0980f1a04b01d00a80741fe07780a83fa0272c004442e811001f831a03c02a05704900d80d50860508aa002a04204143481b90f48424f6020507d019831c22e0949dcc09610505780a83f05890c784a42e802708c00e84fc3d11d5009c074027070012c3aa17709984f87ea21912d23c8054084033128075402701d0338940027033097823803f05781284bc111033036415021d01f82a00540ca03d80a810858511704161da07b06c8b7020a04b08481ec5ae0f5025811a58002a17103643d825f025827c0ea3790dd81d42e80a801f8cec05403a0828b183f60660ba18c015e4c5036009c7ca027) (by decide) (by decide +kernel)

private theorem primeBlock4 : PrimeInterval 16387 20483 :=
  primeInterval_of_check (n := 1024) (data := 0x23002a0ea91503020f50f180a84bc38420e8f040d81050f98cec04e02a12b90580cc47412d02be38403a015036421804602580a8e5c11c0df8f040cc105023036404e105033114037207b0150e3c51c1dc19d84d431e02a0d2812c2ee61601500e808c07b03a89681c004b01f863c6de110318012a1d802a0f48ea80d804a0d204900541fb0330f040f61d808608347fc07508884140d802a08c00a808c06607016d409610901f8cec0f608493822f807e0e08a481983f604b08e01ec4ae075013871423806c0c781ec4ae02a0ee03085be135117106017604b20e830807e25a13f1b0c15c0d537b044405427205400a89824c512f849022203f0f4869420a38416311241b31f30a100a80d818f015084c04e03f06a84240cc0c609f009c19c3ba08887a420a03a02580a84ae02708284600ea0ae34d80e82e802a13e00a81f210501d03640540a8) (by decide) (by decide +kernel)

private theorem primeBlock5 : PrimeInterval 20483 24579 :=
  primeInterval_of_check (n := 1024) (data := 0x11007780a86900af01384a00cc1dc1e881d407e8ba0330980b7e1b902580fc4de02a0c081ec05423f01507700f64a005723642220d90d288fc0540750c7009c4c01d8084846230e20807000a809442e0de02bc07e03a0f006086de0af01f8cfc18403a0861cb822202a0631b0c30206c03304141083482868a0809629708e00a87540271e080e82c418e0a103804be06622482b8075146054009c58c03f054063c3720fa1f800a827c454082985805423f03a87cc1080f505404142220ce01500a82fc07507a80a81b207b09f0fd00542240ec10441ea48808e02bc07425f015046005410508e011831e1f30ba00e834802a013875405449210180e898202a03304143aa11a0888820096046015038005420d17e809c07411109302bc2522e203a86483f00fa01f860405404601380fc20a72e2ff097c6a403f0d2009c1c007b46506386a423f01502a03aa04b0f48ce8284129) (by decide) (by decide +kernel)

private theorem primeBlock6 : PrimeInterval 24579 28675 :=
  primeInterval_of_check (n := 1024) (data := 0x24f00a81ea04b033081409613e05d80fc8a02dc01f87e04c03d005d84d42224c50d280a805408402300fc18c142077940c3aa07b2530118d3602a0540e7062802a13007541c80660c7850894a02a3558f580cc09f08887a420a0a803a84142300750c7cb7c07475325289aa28804b0e4836415004b0f481ec37e27e2d281d43f6133015038009402a01d012c08c17702581288a01111a487800750c3250237c20a3c003a84d60c803f20880a870202a24301ec3aa0750ec15d037305f02581ec0540750150a502fc02a06a84240cc4b70d2012c0cc22e015095c31c10502501b12982601d786e415e2fd03d809c4982e2102c4400541420998e10692118025895c20a4c10d206e408c0f5084881415e22e0930d480960ae16381b005402a08284704c124605400e81c0356015075409611001d04cce6c1e0088884c2391920330ed820a066) (by decide) (by decide +kernel)

private theorem primeBlock7 : PrimeInterval 28675 32771 :=
  primeInterval_of_check (n := 1024) (data := 0x8c009c24818105794ac09603f01500e80544a003d864a06a02a1a480e80d8129126041425217403d81ec05425708e06ec37225701d044487e075033050804e574088847015e02a01f87ec8a00751f823b00540af0ba009c31c02a088841440a356015036415c3aa82a00a815018f0d2009c34a02a01d0d207ac10905421b4b4f11208881d409603a12f836417626f01f84700cc0ae13501180ea03a38800a805418e0150cec21839009f01280cc066015114405422e194060426a02a0230e283aa0ae06c81d405402703d91501b20ae2d280fc6c603a07007541aa25e11f80a84de0ae03a84a41ea14201385f83c21111ff00a82e8066063009c5dc10501d162445c18101380a807410525b87ec3960a807215c0f800c205403640542130150fc075e02a25001981c02c61ba80a88ca0271a884443bc1a48c587d021218e) (by decide) (by decide +kernel)

private theorem primeBlock8 : PrimeInterval 32771 36867 :=
  primeInterval_of_check (n := 1024) (data := 0x49e36b012c0744490579cb804e3c00150604f7202a19d82bc2381e90d287ec4481c509204443f60d909f00a807e34803304302221d801f84d405402a0bb90ccb7e18109ac1bc0541180540f5838a07b0ea89a804e03a8ae80a87b60f91b31e343c006607000a88d62820e582b880802703308144321e901fc5242520af013819847e58516380fc04e0af01f80a830202a03d8dec3e61a512f04444484a50258c40054075082871434802a24a914414a11106710b87ca0461eb01b02e81290ea91500541050ec0364dac25a10688b807e27201d0cec0f61d502584140541d51d5019851807b0a111403aa10503a80a80f62f40ba01281500d906716743f606c2c4839005402a0f01de60ee04b0150760c9602a06c8128ae01050c70d9015004b04206940ea1e907a86ec0f612413504141de02a08d011807e3ce0c700a80940f5025841415e03a) (by decide) (by decide +kernel)

private theorem primeBlock9 : PrimeInterval 36867 40963 :=
  primeInterval_of_check (n := 1024) (data := 0x15049e16680a83aa1110828d2008c02a03a85083d313b05401ec08c02a0ea841478218f08887a404e03f102812c30407516e046875e1330f0809c08c1422c012480541f40570ff86c83b636b072c40603f0828bb82e83e50d205083b045003a8cec2185340f483d404e03f0610d8c15e181015069027c1fb05d81d405404601f84140cc13345f038024803f0d200a827c616015084cae002a25607a423804b1a481ec2fc25701387240cc027088075422213329c831826a0271eb09580cc1e901d484c0ea02a082847007417412d01ed19e10521981ec1b21d507a81b037249e02500a818c26a03d869004e34808884cc09626f0d2846827c03a81c063805427e03a85d028403f19d03080ea03f0dc809cae0111015185902232803a844409411c015097834807b0ea80e82520d90ec019a47c0af0258d4415002a0e280e820a0c2) (by decide) (by decide +kernel)

private theorem primeBlock10 : PrimeInterval 40963 45059 :=
  primeInterval_of_check (n := 1024) (data := 0x63c05420903a8b203aa06608283645e804b02508643b006603aa4340743f007205dc4de49e025819875e10501d43382520af0150ca015e58912f80a81b210501381ec07f1f005704721680ef0fd84cc41a04b88b80a80541d5082812805422e2ff011859e03a036009c20a11803d8b5c07e5c701d00a842602a0f641a007461605704d43484330701f9c4be1050150ff822203a02582be04018f01385887380ae22800a83f60ce0fd827cdac3e5025812c05403f02501ec074369015096815e1290f0012c3aa07b0d2811841002a03a80a81de02713780a80740bb03300a85fa04b08282a119e0d90c1009c73804a08286e60e018f0541f7407410c0f607240f603f0ff009c2fc04b03305d008c10c0a108b808c02a01501981ea02a0d202a031e02a1fa84442221e00579b6015c2560ba233c518075) (by decide) (by decide +kernel)

private theorem primeBlock11 : PrimeInterval 45059 49155 :=
  primeInterval_of_check (n := 1024) (data := 0x9cc75e34809a91400ea02a0ea80a804e2ee02302b81c03e50231f740ea10912b80e858c10508281ec2ee0af07200fc69002a01f84f834818f0f007700741c903a8b180f628212f80a84ac02a0330bf40f61d53e080a81ea04b033075420a02701d0414c9607b87811400740af0d283183b0450015077030202a05401d496617e09f0508a165a503304146c80f503d8d2409617401509c87da1dc03600fd19e2ee13f02b80740d903d9a6c2221fb01505d00740ca8ff904c09619203604f894a1a4025ca8c05406612b81986c83aa03d875432423f16e12dc4be0af88304912c00ae015078009406605704a415003f08606382381090150d580cc39c02587a445c27e01501b01f2450013812c37225602304447540c609400a820a1280ff09a807e0af01d176a1a6027) (by decide) (by decide +kernel)

private theorem primeBlock12 : PrimeInterval 49155 53251 :=
  primeInterval_of_check (n := 1024) (data := 0x18288a85880541cb033096805426f102812c4991a60c700a83b003f21212945c410909400e80541d52c4812cf7007b01f92ec31f092308009c0cc02703d80a807e17421200a822209f0f084a415002a02507381c803f06102b834802a015106020a589057835410807508e07b024c0ef0a111500cc20c0828380fec1d517a00a807e3680ba07241b204b1a9035420b03801389c808c0661f800e8ed202a0c71cba12402a01f80a83d20e010400a80541e912b12800540f9077809c30428205d83182e80660dd80fc5dc1fe01381284fc0660c7849a690129084869005404601507a4eea10501f863c8404c50d204242223e508601ee13e02a0bf04140cc33b013838004e03f0ba04602845fe0c70bb81c88ba02581d405403a0fd87f42ee0ae4a605d005406c01f80a83d21cb01d1064f260a8) (by decide) (by decide +kernel)

private theorem primeBlock13 : PrimeInterval 53251 57347 :=
  primeInterval_of_check (n := 1024) (data := 0x22029408883081501771b1809c75406608884140ea03f36b05080741051e80a38096476013846007e02a025841421207b21000a80ea1a408283e452807b0230128d86105033082434a0e00ea80a84320c206c83083aa06c1040d449281f83970198bfc07509480fc87e3c101510d875403a0df83185fa2ee084811894a6cc1040508744075015027c3d210c01d04a415e12412fc320b120bb0fa03083f607b03a83e807e02a0579294220027025878013e58905409780f645106100a80ea1e901500fc3721f40c781282222050bf07ec94002a1eb009c07e105025012c07e02a01d104405407b01387a48a03aa01d04145c41d5088046041a06603a80a83d26cc01d04240960ae03309681ea47707c8414ef60a83f780fc8a04ae054162408c4a50138cec27c27e01d12b058c11c08881181ea0e4) (by decide) (by decide +kernel)

private theorem primeBlock14 : PrimeInterval 57347 61443 :=
  primeInterval_of_check (n := 1024) (data := 0x27033012c3f60fa01f82bc0541c51ce0198dac07501f811805445098204163c01420fb81984bc07b02301d40541811d50b5c3aa03f1a9049089206619d819821202a013841427c0af13781b007e2cd0dd84447ca02a19d82b809610c0881134b6919412d033845c1ce08e038004e1110db07a43f00a801d07cc15e1fb088097c25277301502b88221a401383e4f2618f08e07544ac10512f09bc8a204b14b009c0541050330e500f610c01d097831c1dc08e07540960bb013841409404606c897c8a002a03610ac95886f01fc2000540ae094869439c1051668f0004e13e05403648a21c50d280a80940af02580a87821110c905081b202a01f81ec5043f9094c3383782c601d03805e81e902580a815e1d50920d204c012901507801b2027) (by decide) (by decide +kernel)

private theorem primeBlock15 : PrimeInterval 61443 65539 :=
  primeInterval_of_check (n := 1024) (data := 0xdec25712f0da04fc28e07d440c05413e015075405425e02300e831c02709a87a41ea0660ea90cc23817e025895c8087b003d87787e806614a00a81aa36f09a83180548a703d863c07402701f869404e1bf0c79b0c47e14225984303aa0a50a101ecd8e02a03a809c23403a3a98e3c6d12070ff009c19c1051301dd437207530804440741dc01d04685fa02a10604700f60d9015433ca1625703307a493c14208c1dd40cc0e0106075407e0a8063063c08c04b0bb87542520d905780e83f6105057106007e13306c81ec05410501381287e002a0a1043203004602584d4054066082860421802a0ee0bb8f6017405781d469025701d08240ea75c01d01181b26c7036175a2e211101d23f42e80842da80a875e1bb0888fe41b212903d942c7f202a01384147e802a04f97ac34802a224835431c348) (by decide) (by decide +kernel)

private theorem primeBlock16 : PrimeInterval 65539 69635 :=
  primeInterval_of_check (n := 1024) (data := 0x8280e80ea03a01517143aa589088809c40a07b01f8d8c0f61811410b207a002a0e298d031c1a401504a015c06601508648e81e105700fe3a82cd01f8c1015049e12d162407411a01502bc77404608285d009403a01502b841a10509483bc2227750bf14d88d802701d09780ea20d8e981986d01bf057838005403a0828da040606606c82bc70841801502a013e6b601507a48a802a13f1a6c0ea1a503304140f62d70d20b2022204b22681d431c02a109875421810905784a604033a0ec01d407e20801d04144d414201516d404e0e003d80a83aa02a0dc80e8e20256042044425202a01381ec22206c17105089763aa0888414d061420c7896a15e55001f80a86c802a23b012c20a3ed0dd869020a12828587f42840c288680a80f61e901500fc2e80750c08308378066025876020a0bb) (by decide) (by decide +kernel)

private theorem primeBlock17 : PrimeInterval 69635 73731 :=
  primeInterval_of_check (n := 1024) (data := 0x22482b81de1110150ea813e03f01505083781d502300a80cc0270ec01986c818f02300fc09617401d162438a02724300ea078075094914022202a0c702a02661f801501ec1b225f01511b078210508887704ae45401507800541a404f82a112e04b0ba0fac07e04b06c82bc3c007b13782bc6a402708e02bc34a02a06c85f805422e0fe86048ec0270a1049114f1a301381b03b0105814044419c0c629a809c23010c13982bc07508508e00a83b002701d04141b243308c00fc1b202a06c87a40f657019d82b83aa1a40bb895c75407b094009c0541050930b340960e006104442ee1091b400e80541bb02502a0d8627c01fc25c70223f2248ff0d8e35109481b00961d503d8fd441011806101d40541e90d2012837603a0360380590066228835415e0af) (by decide) (by decide +kernel)

private theorem primeBlock18 : PrimeInterval 73731 77827 :=
  primeInterval_of_check (n := 1024) (data := 0x3b802a0c781b05b817e837019820a11113e0ebc6ea02701505f820a0e0088895c7e820506101d45187e736604440cc04b01d162426a18e0138c10266162208898031c02785200a88926c3015012c1de1052f581ec0f61a501501184be35217102bc8e80460d210606d01d50e48cec05402701f841420a0d902580fc0541330c780a83b048b015042409403a89a06483482e20f6081422225a03d80a805429410281982844a501387600ea0a801f863815003f08284603f66d62b8097804e49006c80a80540e42df809c58e3db08285082660a80bf0444b5c06606c80a821804b03a80e84be50b057833805403f0fd84f80ea2e208486fc0741740138fc03e803f065012c7205f71300dbd19e0660150fb41ea26008800fc19c1ce2560bb832417e08282a024802a01500e820a1e009403640ea775) (by decide) (by decide +kernel)

private theorem primeBlock19 : PrimeInterval 77827 81923 :=
  primeInterval_of_check (n := 1024) (data := 0x7a40ea5030c7c57c09418f01505d01ea0271a902b889002702506902521dc19d8f080ea23f25702bc22203f015114430202a09f009c0745501040fd024838f0bf05d02fc04b01517f423410c01d0b886c60a80dd89785c41d501f942c15002a18204141b20ae8ec04241c002a01503562b825f0c082a01080ef08e05f893c135228009c3d20750d2895c05403f8b9081415e04b0700e4052804b0f080fc5045ca252c3342520ae1e0812807402a20c82b83d20750fd83d44100ce033095c04e1d50d200a807425a0ba036431e02a0998f581501c5313cb2c3021f322684a407e02a03d80a83b86fe06c81d40cc13306c8694096046015031804f0470150e3c0ea02a1fa05dc87e11105781180748a7070097c86625f054009c58e1ec) (by decide) (by decide +kernel)

private theorem primeBlock20 : PrimeInterval 81923 86019 :=
  primeInterval_of_check (n := 1024) (data := 0xf604637b05dc6301dc08886481503c10ea87ec0741f3015095c04e03f082819815c04b1a480e81b265f013844405403f1f681982382240ba07244ae02a08e01981b202a02302b86a212409207546b422903a80a830406c1e002a007e182126097c05444903d80a880814240504143aa22e02300a80cc105209914027c27e0f60ea807e38a12f0198d3a04b0541da407414209980e808c63403304901841f70ba43821d006608891346d802a07c84706c83aa0e580fc4de0af0a100a87e804b03310fc45c1240fd87f431e0d90a1009c15e0e003d80a84bc03f2c4809c45c0f90fd812c30411103a87540cc20912f81ec05403f08d229808c36321b095c0ea04b061009c3241050c7098027c0a802580e805407b12b897c3c002701d03642660ae) (by decide) (by decide +kernel)

private theorem primeBlock21 : PrimeInterval 86019 90115 :=
  primeInterval_of_check (n := 1024) (data := 0x542fd01500e818417405701d431c36301384cc0cc0d505400fc45225701d04140f60e02df8ed815c02a03d80a87d645408280a86a225f05781986cc257077812c0f622e08286ec05404b015095c22212609487b007e02a1394b9413e14202580a80d803a14142a041a1110150d4415e04b0fd8648376142033075420a027130089007406c06c819820a03a85680fc37202a0c90f047ca1102c487ec0d804b08287a467e07b1fa044428427234480a82fc25e01510660c002a01f84444ae2560150e10a7238a0fd9b5805403f0330b7c17604b01f811834802a06300aa67e03a0f603d40cc10509481ec09610503a83641b2192086180418411103a82bc07e0a80151a004d40af45f00a808c03f13012ec04e1e919d49300740d9057071445c142) (by decide) (by decide +kernel)

private theorem primeBlock22 : PrimeInterval 90115 94211 :=
  primeInterval_of_check (n := 1024) (data := 0x3510d206481770d006c84146d01110330ca026a25f224876007e02a0fa04a405407b2c48c602380d90a1047004e10503303182180d901380fc2e81cb03300a83b02240ee04a420a03a4a6046005403a0ec01ec0d813e02580e867402a0f4897c3f61bf01507e034813e1170c601c802a0bb80a83b01331eb00a837217424a08b84c00ce13981d47a20a8885012c95802a01503080ea11c12b00fc0540a81ab07a4b7e1bc01500e824825e1e8897809402a0fd819826604a02307700cc27e0d287543f603f01d041408c0e005d8444ee603a0fc01ec04e02712f924028425722881d420a07b1d501980ea02a023069005410921fc1fc1b202a09480fc1b20c201f89786080461e0027c6f220501389c815c1e9082809c3fa03a318021067e25a07a84d40961183bd80a805426f) (by decide) (by decide +kernel)

private theorem primeBlock23 : PrimeInterval 94211 98307 :=
  primeInterval_of_check (n := 1024) (data := 0x5402bc05439c0230b34096433025044420a1dc01d12822400d50ea91400cc41609491040f60f907007f421233f03a819824802a07a85dc20a0af1ab009c07e1e024f038023803a3f380a80f65f735087ec2e81d5082812c38a0ef13f097c054256063009c8dc3da01500e85dc0bb03304f851c36608886ec7381812b801d423894c01d01180541740940604176084033041426606601500a84261d5015012c7ac07503604a43d83aa0a101d404e02a12b06ec15c03a2ff009c0541d585e887405404625385dc20a24c1b1869023804a23b019804e24c099811851c02734604442fc43302580a83b00f908e108020a105088819815c04b12f00a81c072e01510b84be02a16382bc09611a12d06942480ce22a07dc3f61771b200a80f60fa) (by decide) (by decide +kernel)

private theorem primeBlock24 : PrimeInterval 98307 102403 :=
  primeInterval_of_check (n := 1024) (data := 0x1301f2007407501d00a83aa44d10680a818c25707a81d45dc1d504f81ecd1614202581980d81a41ff02104bc06608e00a83b010509481d405404a03604f884014210e82bc07410c0c080a83aa04b0150cee0780271b404a43720f512b9b480541e0033009c3d202a0ba07381b204b0ba0e7007f1d8094809c20a0460610bd005402a04208fc0541110c081d42380f503304445280460230f4005433b1668f0421202a0e704443aa03f01500a910e07b3080a084321dc1f6809c74438f0150d2407433b0578d983aa3d60f084443fc27222a07a489018e01502b80d81b908602bc0743d00e280a84e41058868508a0603f0dc895c1f441101504140f60af0d209781ea04b01384141ea02a13f07a405403f09482a00ea4ac0258ea839604b) (by decide) (by decide +kernel)

private theorem primeBlock25 : PrimeInterval 102403 106499 :=
  primeInterval_of_check (n := 1024) (data := 0xf8003a01501eeaa864b01380fd19e02a11f81d427c0d5025063c09611c0150ea84de2f401f90440cc0c606c844415041809f07806ea25706c81d428404b0578380054105102812807e02a08281ec3720ef03d812c3b010503a9a2c05407b09f18583b814207a87783760af11f812c0ea74a01501180cc6dc057a33c22202a03a83d44de02a85909cc05404a01f91503020660f489787f207b1041bd80ea10c0e5809c6a4219023108005411817a04244bc06c10400a84fc02708281ec24c04b2da80e82e802a0230f041b204b01380e805404b0ba01ec39607b0a105883aa634256069422204605409bc4ae1a406a9624a160ae0c1096815e02a05780fc93c2fd01500a820a09f11f81d475424c02309f805508a0150d2022206606c812c0540c22a2812c0cc12908282a015e1e0) (by decide) (by decide +kernel)

private theorem primeBlock26 : PrimeInterval 106499 110595 :=
  primeInterval_of_check (n := 1024) (data := 0x2584900541dc256060415c1ec03307a408c25703300a83b006c14b88142661111b401d40751bf1a880a820a69b0c782a025203f08480a82500ae18c08fc7ca2570360d4822218f02589c805449403a8364d9802a01f8468ae017709f04cc5c403a36b02bc18402701f9d7c20a2df02300e813e1a501512b004f01808280a82340272eb05f834a1ec10989bc09602a0f480a80f61740578a0858c0af228050818c105067041472841903a8b20d8611101d02ec07e0e001507a46d003a1b21b7015f0700fd88b8ee61350a10c400541d501504f807431c08c096805427e025812c05543609480e80551f602300a870820501f812c1080660f4819805402a130069005403f102850827c0460d2012c39c68908282a01b202701d011893c0af) (by decide) (by decide +kernel)

private theorem primeBlock27 : PrimeInterval 110595 114691 :=
  primeInterval_of_check (n := 1024) (data := 0x17e0d202a009628e03d809c31e3d6015084c07417403612b84fc1a403a82bc0541d808287ec248436015131494002a17104240f603a06a89cc69007b17a01ec096257015063c13e3f508482b871e18105d80a8094105252914009603a06c869005433b03d80a87800270dc80fc38a02a06502a00ea1bb0ea81ecab610c033009c3d20e0077809c222084033031859a02a088841407f12906c80a80f612901382bc0742d71a881283aa10519d0604dac20d03a87a46743640a145a00cc25f0ec09c84f80d90259d702180660ba04f807e02a01d04900cc47601f80fc93c02a01507a626a111015012c4ae2820dd8128f7002a0fd92803482cd03d812c7063c109481d43b811105791e818c03a08281980d86c701d04cc47e027) (by decide) (by decide +kernel)

private theorem primeBlock28 : PrimeInterval 114691 118787 :=
  primeInterval_of_check (n := 1024) (data := 0x111701501b00ea33b01d012c3b80660c78f3820a0d905416ec04e10501d046815c03a02300a82221050578b203d20463d81b580cc02a03306900f602a01f844476c0750fc17987f81a503a839015c07501500e86201053970b207a011101d084c58c22411700fc47e0d90948ea83f61110c086907a0027082876069004b06105d00963af0bb84a43ee13505787d00541e00fdc0d80740ae01f80a845c0278be041405417401f80a815013308603bc45c18e0f4860478207b01500fc676142025819809603f07002b804e04a01f812820a06608d06e415e1f83180d2434a1fe2a100a807e02709a81983aa22e89e00a83c00660630f046c619201f84240cc18f013897c2123900571dd488203a16680a815e0d901507a42e80bb) (by decide) (by decide +kernel)

private theorem primeBlock29 : PrimeInterval 118787 122883 :=
  primeInterval_of_check (n := 1024) (data := 0xa83aa02701d04cc08c12401f83e809403a166863cb1202a17a00a805404b0fd80a80f691e015063815e1a403307ec09626002587148a8066228009c0f634821b060815002a0948b1c23802a08283087ca8f20ba096815e03a08600a80f602a025841431f125104019820a1e919d036408c22981e009c0cc27e0dd80e82220d507003080cc2df08e096914e02a01f81183f6075137863c15c03f1a900a815007b228049069207b209809c0961a403a8f3839625f01507543f607508887a407e1290c0929418441108883280ea2c601504140cc0e005d88b805403a03d87560300e40ee00ea03c02708e01992641d803d8b700f678d01503e41b209f03a80a81840f907d00fc25202a0138c1020a07b89301d475e03a21f80a85be0f5015078007433b0150d901501110ec09f8348135) (by decide) (by decide +kernel)

private theorem primeBlock30 : PrimeInterval 122883 126979 :=
  primeInterval_of_check (n := 1024) (data := 0x6306e404e0a801fc7b045c18e02304140f70f725702a02841d801f88fe1c012903d80fc1941291eb050a0e80270ea80a895c2971260968c4e06606304d43b04183c887dc23807501d00a84e411c106872c4f802a06103640f64501c5041405429701d16240541a507c844093c14222804148403c10150a3008c03a18212201760d901506907241b908282bc58c02a08285084be22401f8c1034a02a08e1de02204500c081d44981b60ba01187e838418a14d496e0751b20bb813e2cd0c907ec15e0c605709782301c51b183e809603a015036405420503d82b82841a408291240966c301381b01b21a401380a82300fa0dc8ea822254d0f082a007e5703d800a807e10514905088a011105d8ea805546419d031845c04b0bb87a46c811002581980cc0e0) (by decide) (by decide +kernel)

private theorem primeBlock31 : PrimeInterval 126979 131075 :=
  primeInterval_of_check (n := 1024) (data := 0x93020a0fa0c781d405426001f80a807449e01503182220d903a84703aa0f503301eca1622416400a84b410c16681ec3d203a08d044487e1240c78e0c2520a808280fd19e13305700a823807b12d09a80ea04b1d7809c07e1740d2895c3f61351c503bc2841bf015075494002a01d05d015006601503080ea38f057812c20a25e0c089584c03f40150ce807e0270c782b84ae10c0330354ee610c8b2819831c02a025846815002a02503d422217e912809c04e6ab0bb9ee4ae108601f84244ae03a04f87b004e23f01504f82180750dc81983b006601380fc0960af104809c0962560ba03e420a03a2da860405436f12b84144061111a4072c6760270f480a83b803f0540a0a44a046257012c0ea02a0828bf44261a5) (by decide) (by decide +kernel)

private theorem primeBlock32 : PrimeInterval 131075 135171 :=
  primeInterval_of_check (n := 1024) (data := 0x1182ef09a01d00a80ea1fe0d20fc022202a1b480a81501330fd880c04e06601503bc34802a10c836478204b1f802a005404601f87ec0ea49e0c0850844803a10287600741e00880c604be1d50bb84141c81a501504cc0cc11113911202181fb01f9dd47da04601d01981c03d008e15c031c03f0250e50fec1bf0150210f7202a070027c4de07b02501986760271350d221e007503a83903b00af02589f80541050ec07ec0f60660700bb82e802a06101d40744b301506e407413301501b00cc10508889786c61280ea90cc21803a0ee02bc09411103304240ea03a061041445c17737b060415d25802586e44ae3c101504447a01092c480a8ee01fb0f4846026a1d50fd80a852e10c20c05dcef20ef) (by decide) (by decide +kernel)

private theorem primeBlock33 : PrimeInterval 135171 139267 :=
  primeInterval_of_check (n := 1024) (data := 0x2fd01380a807f0980150c6034812903300a83f61d502582bc0cc18101504604bc3d009481d40542c601506380ea04b08480a807e027099c19805403f06cc53c7e80660258da009414212b91500ea4a0306060405410908c039034a1111c503e407e3e501380a807e1182d285d20901090d200a822202a0f000a87e002a0e285083d2066084c74c4062c603a8b3c3f602a1ca01ec3aa3680670bd05c4066088821020a02a13780e80ea77501d05d009403f109841404e23f01502bca1649f228844426620509983541840750ea84143f03c107010ccf824a001381d4bcc0a80f980a805407b36b00fc24c07501f87dc2528fd01d1280c603aa0f00cfc7283aa03d89f83242fd015027c7ac02a094812831c04b06703903d20af) (by decide) (by decide +kernel)

private theorem primeBlock34 : PrimeInterval 139267 143363 :=
  primeInterval_of_check (n := 1024) (data := 0xe826633b0258754218550015078407411103608201b210c08880ea2c811c0578b18fde07b01f84246c811a1d500a882602a106869051c4502da975020a06c06c895ccd20d545381d43e63ba0d201986901d501d18c00ea02a12b87ec0cc0a810688140741a40150b0e6760e422881180541a503307540f604b02300a82ee10c1db043004e3842ce9dc04e407501f975808c027082927807403f01388fc4ae55012b01ecae00af02589780f60ef072011825202a0ea860475e33a05d81987ca02a3d801d494e02a08283080cc4a52c2827c09625f1490930b0004b082a32c2220270570b207540f908e011804e066082863c05403f02301d4252450872063815c25f0c700a873825e14b83640d8111) (by decide) (by decide +kernel)

private theorem primeBlock35 : PrimeInterval 143363 147459 :=
  primeInterval_of_check (n := 1024) (data := 0xaf0bb9d7023807b13796240ea02a31a00a808c03a025811817604b015097810803a025ca2815014201f8da03720ca0f4809c1b226a104044485c07b13e16bc3f633b0c787540547dd05401984e41110f480e820a04a03a929415d2731c20b7c04e03a0c787a44bc8640c7897c15c08416387702663aa02580a80540e01490bf43b818e21702a00cc3fe06104302384a001500a807e1100c080e807418e01516d420a33f06302a04e61e021b046834845003300a83d2066141069005403a03a908004e0660bf114015c04a015047023804602591501c803f0c705f894a181015041405407b25603d44ae1a502300a83484600151d4c96e0750ba0118cbe17719d00fc3c011806cc76024c5d6025809c0ea02a) (by decide) (by decide +kernel)

private theorem primeBlock36 : PrimeInterval 147459 151555 :=
  primeInterval_of_check (n := 1024) (data := 0x11109a80a815002a0bf01d493c1a501d11241f41b906105d00960fa013819815e3aa8c781280ea26f3d8075409602a25300a851c06608285d02840660330d5805409f03d87548a011137f01281ea11137b04701500d901500e820a28c11f838015c04b09980e804e07b0150b1c07e0af03a875452e04b06700a804e2c60330380218111141012c5ae02703ac0c206210501d444c95806c01d06ec2200663ba82bc47e02a06c81ecba84333dc92803ef04703304140941420fa16142ee364088809c07e0d9015012c40a04b0f480fca1618e1eb00a80f60ae01384601de07b01505f82221e002500fc37e0f9088872c75404631800a88ca02a03320283fc0c208282bc09607506100a80741e003d83643031cb0ee16741c0111933812c6740d9) (by decide) (by decide +kernel)

private theorem primeBlock37 : PrimeInterval 151555 155651 :=
  primeInterval_of_check (n := 1024) (data := 0x541d801d02bc22210536b05081b20af0f0041408c066054115007e02702300fc3720f908280a830202a11703bc85c26f0259e4c20a4900d200a805409f08882bc0ea14201501d43aa0ae01f83280541050881b5813e41823601d41b207b0c9012c20a02a01d12b03aa3aa07c85d078204b104009c3aa02a1dd05d008c04b0fd81d4b121f80e709bc26a02a0ec03e83720271c5041422203f8ab09681081e02fb81ec93c61016300a875402a01f812831c0660579a2415e02a08e00fc3b01050c090c44ae0ef099875423802a03d80e84be06613985d03041b917707decbc02a0f486ec0742ee21991c004e2fd08887ecdac14201504702204ae10688fc6740f5013906438a17419d80a81502291e08414096111) (by decide) (by decide +kernel)

private theorem primeBlock38 : PrimeInterval 155651 159747 :=
  primeInterval_of_check (n := 1024) (data := 0x15e12901503bc4323d10fd81d405403f0829cb80cc0e08579f0005402a12bc14c3f002a10487a43480661ce04304ae0a812f07a43b8111092167404e11107c80ea60a2dc03a80e823842b0578dec2e802a09203644be02a01501ec1b20bb28587a41de174106c59804e0d9099929c0541920d297ac07422e01506083f66c3036044407e1a5013821045c29701d40783f01350ea844441a07b01507a419402a14704443aa3f401d0d8c1c80c2054019858e02a0ee04141f403a08281180d80e006c80e821218f0bf0d58f1a02a0c082b82841e917e85dc3aa45003d81986f60758f7009c07e0660258b185c406c0a1095c0940a818c44488a003a05400e87ca03a2560b1c15009f0a101284101d801501987843aa) (by decide) (by decide +kernel)

private theorem primeBlock39 : PrimeInterval 159747 163843 :=
  primeInterval_of_check (n := 1024) (data := 0xaf01d01b22101f31c504f897410501502bc26a1fb08887b01b204b03300a820a0750860a5c78202a29c863c2220a802580fc26a02a03d90ccd3611a891812c07425705700fc8560d9023009cdb817401d04d43f604b03d8118e940750ea86904b43f088c019820a71a0570b1807e06609f162427c0a806a80a84fc7f625996d423817411700fc6760a8094812821812403d81284be02a0fd819858e02a05283d407e25619405080541ce10c87ec2843e507015c041010902302bc27c1a408280a894e1420420fac8a806601507541c01b903d875404e03f025a3086a406c1d781d425218101380a820a1bb3e400a82301b918c009cbcc03f250453c21806603d9cb847e06c12b897c45c19207a809c07e111) (by decide) (by decide +kernel)

private theorem primeBlock40 : PrimeInterval 163843 167939 :=
  primeInterval_of_check (n := 1024) (data := 0x49010981d44c11370e582bc0740f501511500541b90150d4415c349025142d0f8027082904c07e04a025864847e3ba01500fc3f625703a84cc8a049e17100e87e003a22811402221e001506e418c7c80c701b02225ae0d2049009694c015019805406625007704e402a12b8e103ef0ed26080e820a04a24f063c8f4129057860405458902584240540af1ce012c22030403a869404e1740150db01c8046086081625e1e9841032805427e08287f47ca41103609a8866260088009c3f011c0ec019820a1c902585083aa1bf17e82a06c80d90258bb820a12925609bc05406c1301b0c6a402a08c02a0054046013889007e23f01382a07d60f50ef05d00961d80e706901b227e14100a807e5c501506940cc1b9) (by decide) (by decide +kernel)

private theorem primeBlock41 : PrimeInterval 167939 172035 :=
  primeInterval_of_check (n := 1024) (data := 0x3d00c700a805442e01f80a858e0af09487a41c82fd11709f847e0660e581282fc03f03308b84de04b12b0414074046082819828403a12f00a807e1f814b97983f602a0ba063817610502303800f620d0150c507740f50138d44d0a02703307a41504ac01387ec7d60fa0fc097c1aa1b905406900544a001502125f011108281183021420d2019813e2d7072437004e1e90829ec10c803f12b03382122940dd80e80968a701504141841e106c82a0a1602a02300a827c35202307f8f2602a025858871407b486811a1be1d512f80a894a03a19d044409411a03a9bd83c003a01504142ee47601503083485e6340009c23003a06502b83aa04b106812cc6833b01501ec08d03825300a834804b088841445c22e) (by decide) (by decide +kernel)

private theorem primeBlock42 : PrimeInterval 172035 176131 :=
  primeInterval_of_check (n := 1024) (data := 0x2a0fd8d240741bf0630ea80cc1110bf0f5808c06601501d414a1e910284a415e25606c872c21835101504a007e39c21202a0285090130129c0f604b01f8ce88a21f308c009c3aa0ef0ba011805406c05409f82e811106311b007e25a9bc038017633a01d0c600540274a607ec58e02a03a83bc0cc27c03d87ec92a1f792f809c3720af12d044407e1350571f9c04e03f0dd841442626f08880e840a02702302bc07e2df09f08143fa03a05405083aa36401505dc05449e01d0fc03b034803a877015d06e0c704a004e1bb36b04440740d90150754b0a2cd19d812c0cc368088c2a096e0270d280a894a1111d1096840a07507200a818417712b07801767ce05400a824910d) (by decide) (by decide +kernel)

private theorem primeBlock43 : PrimeInterval 176131 180227 :=
  primeInterval_of_check (n := 1024) (data := 0x2a04e647a015097818c3aa0d2009c07450323a08b82220a822482b89401820dd830822046525e0508c6003f015046834802a0fb96240740d92100f0420a09f02580a831c3640ea843005403a07201982222c605780fc09633b01d011808c0d94a600e804e1d509480a807e0ca8ac83e820a1b91d5012c3240d901500fe14804a1f8108009625a17a1dcc3f603f092011822209f0c784a43b802a36606040f61bf025809d17c0460540754e5c1dc03304cc1b20270d280a840a0bb025809c18441886183641f41050330b3415c02705700fc27c0c62268414054352088863c0cc1050c901ec3e63c00b101980f61d582007600d813506c83902ee1d503a831805425e0f081ec26a3af0e586080ea10c) (by decide) (by decide +kernel)

private theorem primeBlock44 : PrimeInterval 180227 184323 :=
  primeInterval_of_check (n := 1024) (data := 0x75e0c23dc81d43b00751fa009c19c0d901504604be17408881b007469b0c7192c04e7ef14a00a805450d01500fc0540a80828e101081dc03d8364e0407b023047031e1e901500fc09633f05783180540ef2248754a840ae01380e82481051fc849815e4bc01381ec32402710980a82181fb0fc03d40960d506100a80cc3aa0c784300541111eb05d041a06c22800a87061110701b580ea1243ba84440740fa07000a80f610521f80fc94c45007002b87740d50f9846047e1771db00a827c03f1a484a404e06605d960008c02a252850805407501f83d41b202a0650d443d20f5033012c2180270150b1884007b0f600fc31c06616304a4212105015009c07425708281d431e03a06101d407e02a08842182221e109301ec7ca94d) (by decide) (by decide +kernel)

private theorem primeBlock45 : PrimeInterval 184323 188419 :=
  primeInterval_of_check (n := 1024) (data := 0x1b21d80d2839113633a07d01d415003f2a804d41b202a057844405404601f91d005402a82b80a821202a025869427c07b130044052423f0d280a80f602a12b87707ca11103a84680ea33b08281ec0cc0ae06a80fc6a402a0ec00e804e02a02580a87f202a094895c4261d801507841b202704204306a40750a10b7c77502311700fc4ae07b09988fc07e02a1e702a030210c0150128da404b0150f4004e7af0d20d4823018110401ec184951015009c20a64b01f863c09602a22822980cc04b01d04603f00ce0fc01ec0cc1b922802b809621908880a82fc1fb01514e408c03a01383551fa26003d812c0cc1e91b401b00541c512f027c19c07508884cc20a1051b2047093c0752c2812c86603f25703d404f10d3a290cc3021d5) (by decide) (by decide +kernel)

private theorem primeBlock46 : PrimeInterval 188419 192515 :=
  primeInterval_of_check (n := 1024) (data := 0xaf07006902e8084082812c1c002a06100a8fce105094019847e6c71c8036408c1050150cec47e2c619f883661c027015075420a02a01500fc24814208e019843a0f901d184023807501380e820a03a03a81ee70604b0c0812c2fc1ce0fb863c75412412b01ec1ea04b24401b031c04b24f009cfde1de054012c58c1fb37d078008c4a509a83903b002a2b8044420a11101d049021804b0c0846004e2600230f5805445d25388342120af01f8cec4fc1fb08282a117402703a83bc1941d8117009c07e26a015063cbcc1050ea84d48ec02a09986d83482cd0f480a819c0a82da044475e0ae01f962480803f1ce09684ac0a510c88fcf5425705403643b11f81d7841443216209492941ea11002581980540f9) (by decide) (by decide +kernel)

private theorem primeBlock47 : PrimeInterval 192515 196611 :=
  primeInterval_of_check (n := 1024) (data := 0x25e0570cec0543d601f89f919e04b01f80e805435603d87544be1e001502bc3d80660bf0b3441a04b0c700a810839211f89f81f202a0ee0e102e80ef1710f3820a0bb01f82b807f15601d05d03041a5015039020a6c316685fa3a01d80df84900541b62e286043484111c787700541d503a80e83e67d21dd00a807e066252812c83010901501180ea0d945f081459a0270259de45e81110f4860805402a2ce87540960a82560ed86a4111163039005403a13f07ec23006c08e16fc07e44401d069422202a8c307ec0541098c7836436c3aa06a83d40543aa0331f4827c02a01f877030202a0ee0b88b8a02701500e80ea12946780a84de0a801f81ec04e1f8015044447e0a80c909a820a25e01506480ea02a093089004e03f) (by decide) (by decide +kernel)

private theorem primeBlock48 : PrimeInterval 196611 200707 :=
  primeInterval_of_check (n := 1024) (data := 0x7413386716d422203a015089004e5c50c782bc26a0ef088914004e5d408281d48a21110ee049851802a12b8d4807e2c6023115013e793219c72007426f36900a82e85c5482012c0ea11c06a8e5008c5d00ec019820a02a08481b01b271008284cc0cc174890108007e17e01f897c0540c603da3e80cc1050dc869475e1fb03306903fc1d801516d423802a05400fc26603a03d83640ea1421b400a8df420d015075422210501d0604f6010509481ec3fc10c1e00198054075070064840a4b703a84906201e0057063c17625701500fc08c22e12f849069202a1d500a804e02a13e0a5c1c004b07a872c3482ee16318403aa0f5023043007e33a057860413e02a) (by decide) (by decide +kernel)

private theorem primeBlock49 : PrimeInterval 200707 204803 :=
  primeInterval_of_check (n := 1024) (data := 0x8fc4ae0ef01507602521092c480a83fc11c0f489802841331e800a80cc41d08601ec3d83aa01f81981c81e9082850805403a0f009780f626083e81d4222702015097807e25a2ba011823823f0bb80a80d803f2ad02bc28426001506940cc1112ea162405410508e00fc34a0d911702101aa1fb01f809cba80660dc8430b6a02a12f809c3d202a0230d58184084015009c20a17e25282ec0547b005780a831c1fb1d78cec0540c607a81ec26a1f802543e40541810150e5034802729c8d484e6027094841407458901504a008c06c05700a87ea22e08280e81b20ae0a107e071e1d502520280962570330fb405418f286c1c03b80a8033082005453905780fc15002a) (by decide) (by decide +kernel)

private theorem primeBlock50 : PrimeInterval 204803 208899 :=
  primeInterval_of_check (n := 1024) (data := 0x30402a06343900542c60330ebc1c01bb3bf009c3241e317e80e82e806c1d5012c0cc8fd85302a004e257023041431e04b01f863817602a01380fc3fc02703a812c30272e26280a8cbe1a40f48bf422207501503be0c01110f600e8eea5b4015019893c4ae05d812ce741a401507560fa111025036493f0ff03300a81080d91d5009c0741dc02589780ea07501fa2e82523640150b1875426012f8b7071420505400fc3fc1a41b211505c41b903d80e8b7e33b07d086474453911704d40540a81b20fd00541a512f0e3c23802a08e23b03c00d9015064820a181057889007435201511803aa04b0fd80a839602a12d07a45fa07b20c843024802a1ce019805407b0d281282e828201506900ea1050bf05080ea0270829fbc0f604b) (by decide) (by decide +kernel)

private theorem primeBlock51 : PrimeInterval 208899 212995 :=
  primeInterval_of_check (n := 1024) (data := 0x541111a911c02fc12901507a40960c20bb942c4ac07502587d00541050f001180ea0d901507a4252124015027c1c00a80a102a021806c0f0019818c1bf0c900a807406608891242221d501f8ff004e12801d04148a91130700d9807402a013c16c8a00bb0a1114020a1d50881b302486c3015036408c0840528d441c002a17e8890eea0d506c82bc05417e03a88fc7a003a013833815e10c082809c09403a0c0809c238111042069025204b1eb019805410516691c005417405701b031c10c0f482bc07e14225002ec19c03a082838015003f01f8e506c81f702584140f60c63180cec0cc1e01c78a083483f00e706480f61d801507704ae0a809483645c412903608fc09602a1390eaa23a6c701500e813e02a) (by decide) (by decide +kernel)

private theorem primeBlock52 : PrimeInterval 212995 217091 :=
  primeInterval_of_check (n := 1024) (data := 0xa80541d5836809c3241a401d02a00cc02a08604441501ec1ce00e8d8e2c70fa07ec30207512f80a83e85bf10980fc0541e947e81ecf48066070069005418f03d91446a45d406101d46740ae06c81d404e02a0b1036441a44907d035405403f015036426a10c0bb84145c41a40999b0c21824c104046815e1b9015104423803a015041420a07b05783900960ce01f836404e18108800a83d202a01f80a831c0ae09f0bd03c004b07a81ec19c02a054009c3f644d086071434a1111f6809c0cc38f05700fc04e02a033027c59a0af09ac3486c60270150fb4bee10503d863c04e2570d207541c0177082819821803f088819824833a09f0414c6025701507ec3f64ae208812c0ea03f12f81ec1081110150d4808c589) (by decide) (by decide +kernel)

private theorem primeBlock53 : PrimeInterval 217091 221187 :=
  primeInterval_of_check (n := 1024) (data := 0xcc3ba3c88b882300bb06c81d407e69b09a929819c03a033096831e0ae08882a013e02a06501ec8a03e507a82102e804a0dd84ce1ea13e1ab00a83041d502580a85fa0e420c0cec07410503d8198c205fe0571a6c4b403a0dc84306761d520c041405403a0c700a83761d51d501183722f4025809c0541050b100a827c07b1f801d44be03a1a880a820a69b05282a02486fe01f89bc17602a10180a80960270c7012c1080a80ee04704de25f03600a837207b2fb8ea807e20c03a96d02300660dc87ec1500af01504ccf7204b0c900e831c046228044420a02a25004a40cc1f303304140f602a01d07700cc0d908e00a82c40ae12f811807e10587c82b80961dc01389bc7b61a50150f002e81113790fe41c82c6) (by decide) (by decide +kernel)

private theorem primeBlock54 : PrimeInterval 221187 225283 :=
  primeInterval_of_check (n := 1024) (data := 0x114028426f0ba012c82c23f06100a83f61c508889f807e3e584f80fe2141810d281986cc11009245bc0ea0270c7083404e2ee04f80a84af0ef04f87ec0ea03a0e481d418417705781281b202a03d84f804e0462c483180960840ba09680541e908600a809612609484161300d901504144260752c28fac15c0e401f88140540af01f84f919e10903d8cec26606c03a84143b022e09f0b7041a0c201504141de18f0ea8bd005403a033012c3b006624404a41762080fc011822203a01381d41b202a01508fc18c75c20c07544b414201501980541fb03a930434802a22881987e80e422484a4054133015033808c1810a10b1c6740a836387ec0747b90fd84f821207b1dd00a80cc02a) (by decide) (by decide +kernel)

private theorem primeBlock55 : PrimeInterval 225283 229379 :=
  primeInterval_of_check (n := 1024) (data := 0x3d2105015009c23810512f82a007e174015044405425e13504707ea1e008884604c00c20f48738054109057819843306103a812c3d28fa05400a804e03f082c6480ea45410c80e807e0d910180a83d207b01d12801c01dc47900a805418106704444e61d509200e80960af0150e700cd0663bd83900742570360b3475402a02300a869007b01502bc21806608e03e42e81bf0a107f48a002a13f06902e811c0c786901c810505798401c007506c84708a003a01504423d411c01394e407e02a054041409611c0150754cbe5a308889780ea0ca07008643721e118c02bc2303b6088897c07410908e00aa56e17e01f838020a04b86104441ea3d001504140ea02a0c7809c07e33a) (by decide) (by decide +kernel)

private theorem primeBlock56 : PrimeInterval 229379 233475 :=
  primeInterval_of_check (n := 1024) (data := 0x4140f6364054012c69002a0d200a822224c11f8ce88a03fc094876005402707a809c0f60f53bd85d01760661e08b3c0ea0d901504144e407513784a407412605700e82180461bd841405402716681b031e11c02304140cc10c03d877058e0d902584f80541820c901d52981422189fbc0748cf01386fc07e18f1eb09f80540842c00ebc3b9078260812c1ea06603d89bc348208025012c15013e09305dc23818e06a956c15e54209980e80cc13e02580fc87e0ae01d072c94e1d501502946760a80fd86384ae046285895cb1202a163009c31e03a0ee09682e81ce02304448304a001380a820a07b04f835407e02a05787f8d0007b1b781d4a161e922801d420a1f721f8a5c4af16301507543c002a04200a807e43f054063c054046) (by decide) (by decide +kernel)

private theorem primeBlock57 : PrimeInterval 233475 237571 :=
  primeInterval_of_check (n := 1024) (data := 0x106844430202a03d83641501f70f004442fc124033009c3d810503d8ea805404b05401981b211101d11341aa6270fd81280cc13502580e817602a01507f8d3602a26082105040d91fa8bb80ea02a0c783bc07e3630c0836434804b1a9041407e65f0230e50eea0af37b00fc0541fe8718b880541118ed863c20a1d5086082058c02a0998f0428411137d00ea08c0a81631ec052e177057047087e02a057836501402a03d8e3c2e803a06c88b83e61d507a8cfc5041350bb86ec05411101380e86d0124057083459a0f50f003641f402a06104142300462b802bc2848cf1170d200ea03f2da00a844802a2098cec2ee3af0f48ea80f60f501509802123902248b183481d5) (by decide) (by decide +kernel)

private theorem primeBlock58 : PrimeInterval 237571 241667 :=
  primeInterval_of_check (n := 1024) (data := 0x12800f602a0ec00a86766c70df8f583b90d0015041458e13e08811800740e01ca077047e22e05700a86310850dc80fc0540a808880a867407b163c41404e07547123f413e0f50dd81ecd121fb03a83bc15e2560f986086d01110ea841415e02a3d801280cc03f29c80a80742820d2809c4ac69b05705081ea25e12b0d482fc72e87481983ee0d903d80a80740a51a901d40cc0d909987ec252133013872c1b206c02591d815e03f0ff00a83ee1e001509682181051a901ec34814202501d43ee02a39d012c212066139012c3b004b057076007e26f08281987e041101502bc074027023044420a17406c82bc3760f908605d02fc2f408c0dbc0cc0660c706901ea38f05781d434a25e0949ab00ea02a02504444f8075) (by decide) (by decide +kernel)

private theorem primeBlock59 : PrimeInterval 241667 245763 :=
  primeInterval_of_check (n := 1024) (data := 0x41e005404b16306940961e91dd050847e027015063c7540ef05401d41b20e01c902bc0743f005784140d80ae0c707700540c2077c0604bc27e0b1012c09611801502103f606606500a874403a088872c3fc1f31c787543f603f06502bc04e4b701d07ec4ae07b25702ecde002a05406903aa11101f863cbac27303d91e83d210503a8690bee02a106929475425e0258b183c014207000fc20a1b93bac28005418e16b92420e633f0fa41cc05404b08286900f61e9033043076c09f81807606ac04b2fe81986a40750a105f80f626f11f812e0e404a0e489f80541e90258ea80f704e05703d409602a033009c3aa11103a81d42221d503600fcb122081b200a80541050f0819883238105400fc2e826f01d063c21802a) (by decide) (by decide +kernel)

private theorem primeBlock60 : PrimeInterval 245763 249859 :=
  primeInterval_of_check (n := 1024) (data := 0x117011839c02a0e2896834a03a102836426602a03a841415025a06100a807e1fb0c0cab889207b0f6012d1fa03f19d809c31e13e0331804e5c1fb033096834a02a106875405417405700a808c1110889ee426a02701d041409645112b89680f671a013844407e02a177043022207b24f01180cc1d508e01983aa1bb21f82a018417401d150815c3ba01d06480cc0af22480a858c0ae01389f832417401fa2e84be38f10281283b006c082849815c0c60fc0fd06900af01f88340ea02a13780a807f0a507d08645dc07501f80a805402a01f831847e0661b404443aa25701387540cc1b90ea81180cc0ca09f009c2220a504200e8aa0177130012c4b407506c88b86a403a) (by decide) (by decide +kernel)

private theorem primeBlock61 : PrimeInterval 249859 253955 :=
  primeInterval_of_check (n := 1024) (data := 0x7a4774027161869004e1b905705dc45c027086097a0f00af02307841b226005404a43022fd015171471e1051a400a820a04b0e284141b204b08481d40ea3b62da81d42e804b0c780e820a06607002a022203a29a92803aa42002584300cc1e91a40bd024829601509805c41331b402bc09433b05400a807e105252897c2527b9163012c2123f91b202a023820508892941ea1fd09480a804e19201507780547c80bb84cc4c01a403304443240ae01d1b5884003f08283083f03af033012c07e174015121834a61009483822ea027077819820a1b907008200cc10507000e80cc49e015041428411801500fc4d438f01380fc0f602a1f8044437603a0fc009c58e14217e875421204a) (by decide) (by decide +kernel)

private theorem primeBlock62 : PrimeInterval 253955 258051 :=
  primeInterval_of_check (n := 1024) (data := 0x12b897815014211704708a804b1379cfc20a0a84790b888a01920d200a82225501170fc0de40660828ebc1c02f4023430c0d824c0c783643aa03f033009c25206601507ec0f606c0dc92dc218182013811893e0ae104075471407b04f81b00542d506c83bc45c2dc02302bc07445028e00a805488836380fc07e02a01502101aa10503d80e83fc94c09a878022211a1dd009c4e602a14942dc25204621702bc94c04b01501983f603f02309cc37313b88800e851802a013914005417403d84cc0540a806a87a43f61d803d84f82186dc01380a83ee105013812807e17405d8cec8820e022802b87383940c082b807410c0fd844404e1d509486fc31e1a509a883458c02a) (by decide) (by decide +kernel)

private theorem primeBlock63 : PrimeInterval 258051 262147 :=
  primeInterval_of_check (n := 1024) (data := 0xcc1740ea8978aa0075015041423806612f85d0ee01330ec1e342522130150ea83d272e08e012c05402a13001ecba825f013914015c0e4015179807e18f082827e0a803a015011807e1a40138b343d223f3418b1c3f61d509a84a43aa4770c080a819d1e3117128005404b03a80e8dac11c01380fcba825f08d095c15003a1e003649400ae0e496dc20a1dc0a1009c20a13e11706906cc07509a80a819c1a502582a02521050a102b805403a39701d40ea2e201f82b91741fd01f8f9426a13e2d4844408c0660f607ec0cc3ed1e085f86d01d80c0847005404b036086420a12909981d407425a0f001981c014286b80ea0600af01f8b3404e3aa01502bc3d206602581ec3c00751a88a0805402a) (by decide) (by decide +kernel)

private theorem primeBlock64 : PrimeInterval 262147 266243 :=
  primeInterval_of_check (n := 1024) (data := 0x1fbc20a25f87300e804e0af01d09bc054181013844415e22e07a878058c11825284d404e0661e7041407e28e057819895820809309a80961ec05780fc2842cd01504602206d221987601c002a8ca009c07437b0fdc1803d21a408815480cc1e91fa00a80f61a401500e831c34805781d40cc2c704201d44d41330fd92b813e04b015095c07f1121ab01ec05402a1a482bc0cc11c088036408c20d11f81d43ee181137c3f46a425703a85081c002a0de05dc25223f01501981c00af135081421818e03d80a85be03a1e800a831c0e429c836409617e01505f83920a81b2095e1f2111067049858e0d901381ec31e09f02580fc05404601504446a40d906c83e434807b03d8b18d3602a0ea81d41c010c13787cc348111) (by decide) (by decide +kernel)

private theorem primeBlock65 : PrimeInterval 266243 270339 :=
  primeInterval_of_check (n := 1024) (data := 0x258f001c803f2490ed83480d913507ec04e44901fc1980d81d502580a80cc02703303647e81100ec05d00ea027139044420a03a25d00e83c007b16bc3c01840a801514d5298105054467c0cc17402303800f610512f927810803f21000a809610505d80fc8080af08c00a825210901501ec3ee2e212f0ed8d8612922481281c894c0150198b685b703d84a40cd0280150e124c802a01d04143920fa0f9c1340540a825704303ef1a4025878005403a01503bc0965d408604444de68303a80a83b002a01d012815c04b01504cc2225390fd82b807458906c81b022211a05700fc05425a0ef03652981d5086041471e17e21f92785901d801501183b010903306081de03f) (by decide) (by decide +kernel)

private theorem primeBlock66 : PrimeInterval 270339 274435 :=
  primeInterval_of_check (n := 1024) (data := 0x1b202a0258ee80cc1111b18ea8096111092009c0cc02a08280e86380a803a86381b212403304a405402a094027cdac02a228041469013e17e8508f1202a0f480a80ea1810f980a84e606619f812cd1218105704a0248272082909243417410280e834a1d501501ec07413508284a43fa04b0f002a059a7b014607a45fa027036063841a4200d28de42221e909202b807e0a803d897c0ea20d47602bc1b21a4137821086c03a19d80a817604b22481ec08c0a801501d407404b0ec04240cc174025875431c0460330e103b83aa01380a809602a25002b809606603d81288a0027228075405403f02302bc26a25a015069022207508483640ea02a08284442ee0d9) (by decide) (by decide +kernel)

private theorem primeBlock67 : PrimeInterval 274435 278531 :=
  primeInterval_of_check (n := 1024) (data := 0xc605407600ea2080a1009c21802701d05d026604b06c80a818445190f87a420a03a2d388fc1b207509a80fd19602711f84445be03a2098d4426a1d5117080c37220808c05dc05402a08884a40cc3ba03304243aa10506300a808c49e07002ec5040270ea887405418e34d80a8d3a1ce12f04a40f6142862047034a02708485d02fc18f02580a877403f2a104a483202a13f09cc4c04542b810602302970150b183c202708800e86ac8cf01504700d811104200a82380d90bf06900744650c7812a09c06608280fc6760a801d47e820a04681c02bc07e027057863c0f62190828d2095826a01502bc73811103d86e434804b02584f820a06608600a870238f0ec01b02481b912f81d41c82c322804700542c6082a1903b003a) (by decide) (by decide +kernel)

private theorem primeBlock68 : PrimeInterval 278531 282627 :=
  primeInterval_of_check (n := 1024) (data := 0x1ea46b2eb0ee86763b6015097877444917a012c8ca4330e2847020a11a09f02bd29803a03600e80f61d5088878405425a0138ed820a0e40f485d02e80e402500a83f606625000aa05a03f1c5095c15c0a806307a43f60ae01380e83f61772c281b059012908489f88400f503d9c381b21b608284a422059d09a84cd0de06601501980f61ec08606383b806c08c04442e8129099847024802a01d0415264066057830815c26f09980a91fa0461bc9dec0540e003308142224500f486043d23842370cec4c006621f87a407e20809980fc52e3eb06c82be22a02a163069052402a22807e034804a09480a81501fb03310807e81741a903281aa1e908280e8d8e1bb01500a8074105257027c2e812801f843005418e03d98a8054363) (by decide) (by decide +kernel)

private theorem primeBlock69 : PrimeInterval 282627 286723 :=
  primeInterval_of_check (n := 1024) (data := 0xf4878494011101d09c841054a0c9019885c11105703541f41050138fd0e5c02a0848364a1606622488343d2451013836421204b0bb84a47541110ea80fe09025a01d063c0ea5350fc00a807402a0ea84300cc0f903d997c08c25a84587b03c00d908d02b808d0d30330d2471e1051e803906760ae01500a831c06c2088f002222080540d8c0540271c5041649e0d901384cc0960d594b80a83b00ef0250f047540af03a929405406601f833831f08407d047031e1d5363841413e07b01d075434825e1a903640f61f323700a80cc4a0130009c3b01770bf02b84be0af015078031d1ef350812c07e1cb01504140541fe05704a43aa1bf) (by decide) (by decide +kernel)

private theorem primeBlock70 : PrimeInterval 286723 290819 :=
  primeInterval_of_check (n := 1024) (data := 0x5c41d80fc03bc2222570fd82bc41a4c105781ec0cc1813180a080540ae0d20638ab70c216684142480660848b1804e02a1b20bd004e0d903d87b004e1740610bd00cc25e10e81b005418208288343b802a9020f960a81dc2c290803b82f403d835405404617e80e86a404622482a009626f02506900ea3c20570b2015c02a0e708fc1c00e410289c807e02a0f4878018c0af0f48bd00ea1fb03d812c05402a12f069405492212d012c0540c20d201983f61b901d03640541f809414e40540a80ea87140cc17403d812c1b21291a480fc8a00af12b80fc23007b137914022203a21983e81b202a0ea844463007512b811809694c) (by decide) (by decide +kernel)

private theorem primeBlock71 : PrimeInterval 290819 294915 :=
  primeInterval_of_check (n := 1024) (data := 0xf50ba03e80541d801384600cc0d901f95d004e8cf01501ec4d402a0f486942222c60ee012c08c6c703a836405417403d84cc0748fd03306382341290540e2820b0f21ab06387fc585088809c26626001381ec0748cf08e07a4ed212909480a80ea1d507a914407425a0dc85d015e2ee015009c07e10502300e83aa04b088128010811c0f48fc07540e40e2809c22204b02502b82842940720b1875478901500a808c7451f284a40741a40889da40f603f09a81d4392450033075420a0d9286971c0ea02a067012c15010501d009c18403a03303661a00af01d0d2030425791b0e702e802a06c812c93c37509a81ec2383ba01543903d2027) (by decide) (by decide +kernel)

private theorem primeBlock72 : PrimeInterval 294915 299011 :=
  primeInterval_of_check (n := 1024) (data := 0x4b411c22481d43481e901500fc18c6c701503e81ea1051a401eca6c0270bb80a80945e635482bc30204b1c080a837263401f85080ea04603d956c31e1292d2847007417408898a80960af03aa25c7e80d5023012c0cc1e006c90c43b818e02592de18613e01fcadc3c006625291407ac02a1e8812c8a211001512800ea1e9106c1e005417703303280f61ec13e04448880750720a082520a809487548a01c90998490252111036060421807b0150b7cb4a0660888ed851820d1098e884bc5f712b843040a27312b82bc2842571fa042420a0ae06512dc0ea13e05784300f604b0150f4015c20d07a82a037618207787cc04e1ec0d287a423412803a812c05404a) (by decide) (by decide +kernel)

private theorem primeBlock73 : PrimeInterval 299011 303107 :=
  primeInterval_of_check (n := 1024) (data := 0x15c0af01d0dec34a0d9106864820a25e01f82b841010c163011813e0f502584d611610516680a807e1dc08887603e602703a84a4075082088836678e38f93d00fc1b233b0151a6c2662f403315d01c0129015009c32479a07a80a84de8670138e3c0cc2570e482ec15e1e002504700f609f2ce850805403f07a836486c10501501ec07e1330420e700962fd02309c804e18f106819831e3ba094819820a0ae13502bc0540270f009c820a13e06101b007e25a0f4c1e075e4a60150d5815c04b0ea91647283c11ba80a805417e3d80ebc2124c106c91403f603a01509781502df03a850917403f01507603f002a08281ec93e1d582f84140f607b02589c83d218f0ea83380ea06608e04440cc11a1ce02a00960ae) (by decide) (by decide +kernel)

private theorem primeBlock74 : PrimeInterval 303107 307203 :=
  primeInterval_of_check (n := 1024) (data := 0x9c0f602a02596b807423f0150ea80cc1c5025a29c0cc02a106038004e39003a8de4252260117050804e1240e481d609a4c222800fc6c62601fa00a808c44903d8364b120f508287f430414208291201ea11001505d0096124025841407494c25003084bc8ba057012c0544c501505fa21c1dc0bf00e89821350d201983e604b31801980541fe03d87a44be0d995181d420a0e426100a808c02a0828ee84c007508e47200740271668380222027361cc3c2383ed0fe83d40f704601501b027c1e901d11240cc02a1fa05d00ea03a025a0444ae10535081d47080c2057c82805402a1d500fc1c0535054083476c10508881ec26a07b36b00a80cc0660c7869015e1771a880a80961ce12f04443b002712b841445c476) (by decide) (by decide +kernel)

private theorem primeBlock75 : PrimeInterval 307203 311299 :=
  primeInterval_of_check (n := 1024) (data := 0x1d478c70843f10688fc2ee02a01501d46c802789784cc7540ae05780a83c00c208d04d41aa88701f84cc34802a2c2844437211016e9e3418c06c0258a5c23802a83e841405428225b81981c002a025819815e03a03a836415e03a01d00a8b121110ba18a88400ae0f482a025235213500a83d20a825006901de31005401981b209f01f850815002a02300fc4b43af0bb9044aa06c301d0cfc0540af070012822220d04f914405408406c8ea804e07b0138d2487e06c0528c402e80d50fb878007e0d901d0b1c07e02a01501ecdac33b03a91440cc11109f0d2008c2570330cec0f61d508600a88924ae015192c49803f0c0812820a07b094812c07e02a) (by decide) (by decide +kernel)

private theorem primeBlock76 : PrimeInterval 311299 315395 :=
  primeInterval_of_check (n := 1024) (data := 0x1501f80c78ed80740d921000a80961ce09300e895839c0fd91400d811114101d407402701507b08a03af01f809cd6c04b12b997c86626f03d80a83c03e50d205f81ea03f05787e0b3a02a08c012c0eb08401507ec0f61f32c4839007e03a01507b01c014213987ec3aa04607786080cc02708e019882618101503082381110ef078007412901501280cc2d709491408303521ff097c05407b01f836494022e033041467e1a40fa01d44bc1810c08210252109054127804e1a40ba02b80541e0082819894a0af482009c07e1f801503e404e1421fa07e022217e1a4849826b0ec01500a8b3a418094050813e10c1a4087415e02a082847052e33a03a83640f61e9025809ce24110) (by decide) (by decide +kernel)

private theorem primeBlock77 : PrimeInterval 315395 319491 :=
  primeInterval_of_check (n := 1024) (data := 0x551f901381183aa1a401516a42e80fa19d81180cc10501f836408c02712f22f843a0ae0f4c55822202a0ee03800d81f719d01ec58e04a1e806482221dc0fc00a878227312f044441002a1fe00e823825a03d83640d814237b00fc27c02716e8b7c30202a19d81d45901ec072042459a1183c9809c20a06c1ca01ec2181921a901d44de1bb117012c15e33b057009c07e04a10689ccd120ae0fc0fc0a9a02a1e080a8b8a04b0bf00fc8a804b08287a42e813339704d4c201d50d280a85ae04a0f480fc8660a804f81183f622e01d0cec20a06604f82b809603f023069031e02a46780a813e27e05786900cc1290ba01ec0cc0d901501ec21838a16384a40ea21901f82b805403f0c107800f64ae05795c004e19217e895c7e00e4082809c176105) (by decide) (by decide +kernel)

private theorem primeBlock78 : PrimeInterval 319491 323587 :=
  primeInterval_of_check (n := 1024) (data := 0x3f12f086434a04b08882bc94006c02300fc176470084844405411c015009c2851b202587604fc10c0889b580ea0ca06c81ec0543521fa844437208408e00ea29202a139041441a04b08c02b84c105492987ec04e0ae036095c7541350c101183aa25e015069015026f0ba04cc150084082812c4ae1bb46101180ea0af171009c0541110138d2007423f22802a041017e12f91b8cbe04b025830804e02a082871439618e20981986900d512602a088217e015030808c0e036b00e8e6c06c06c80a80f686f01381ec2521a40f485080cc10503600a827c03f057127860918502584708ec13505407ec2c44a522a03902500bb01d00a843210508800e86305420ea87ec3d218f2eb07608a0066) (by decide) (by decide +kernel)

private theorem primeBlock79 : PrimeInterval 323587 327683 :=
  primeInterval_of_check (n := 1024) (data := 0x2e212f02a0dac0c605707620bc2130330dec59a51801f8da00540c602306492a24181a400e81c006c0a101984e636302347bc0cc10503a8380e1c0e0086009c07404b19d05088dc1a405780a820a1e003d82bc23402a0bf0b1c1f27dd14704440f606c01505dc1ea02a25287a40741cb0888424bfc25708887543c007505d80a8ba8424990089005403a01380a8ae004b0fd80fc6c81fb102884c83210c1068198e5c1a501503d408c0ae06a80aa17a0e0036009c05403a09207ec2200a80670e501de07b0ea897c054449015041408c1bb01384140cc1110ea8bd004e03f088895e0ea39201d11341940af1c180e809411c033097c5dc25701f809cdec11c0150d4808c77b03304447ca0ef22800a84ac075063027c3d21a5) (by decide) (by decide +kernel)

private theorem primeBlock80 : PrimeInterval 327683 331779 :=
  primeInterval_of_check (n := 1024) (data := 0x7418e0b1038015c02a05400a86a20271061b1c07e18e0650ed87ea10503d8ee82842c803307a458e0e002513140546f6057836405453611204141b202a01f878445c23f1300f0022217401d043031e02a0ea809c2e803a0c7009c3e626f83700a820a80a01501188a210913909bc5b802702306e415c03f250009c20a07b22a1b0e0600a801f80a867602a03d812c3481fb177078c8921a402588b847e02a09f03d45be1bb08c02bc1aa11103a812c05411c12b8b7c4de1292da80a80ea02a01d45fc15c04b0f008341b20270bf04cc0740c203612780942fd11f82a007e10503a86e431e0af092233c05449412f097804e0e003a812c20a17403d84f83f01d80bb869005425a0f480fc0ea2dc) (by decide) (by decide +kernel)

private theorem primeBlock81 : PrimeInterval 331779 335875 :=
  primeInterval_of_check (n := 1024) (data := 0x3e61dc01d009c58e1d50dc8fd42ee1051d78a3834820d033019826602708882b8b3a03a03a80a80540660dc961409602a01f81ec05402a25002a04ae2f40fd884c28411802589cc04e02a0d280a86920ca0720b3404e04b033044407e5a508289bcb7e4bb057912415e02a22821bcbac1a40c91a1621a0270bb8a380f61d50138814266449015019820a03a0e282b83b002a01d07ec94a0a802580e86a402a02500a871e29201d00a82661a42ea0ce844811c23d00a82380c603d812c1840ae11f8b348a2075084863845c10536b04a4b3a03f0d2c2001b242005791944bc04b0ea9a3008c28e16381d41de0460ea8a0a1ec04b01506946fc0ae) (by decide) (by decide +kernel)

private theorem primeBlock82 : PrimeInterval 335875 339971 :=
  primeInterval_of_check (n := 1024) (data := 0x1c906c844420a4881e000a815e1d50f1929409713b3ba81983aa18f01d07700ea14205400a805410509f46144c00fa10c830815013e015036408c3d0025912489a0840f0012c22227201386480541100150da02520ae03307700963aa01d05f82480662ea0b7c09603f01506e434802a0c081191741050151f040744a636b075437629217e80a895c07b91280a807417e07780fc150046013878420a17423b05d005411008e05d00f60c6054039049842e02505dc4ae1a41a907241504330ec0e7045c7d201386083f64201410b70c2c12901504ccf6002702500a8b1210512f01ec07e18e033039004e10503308fc34802a09f01ec3aa04b3d810ccba825703a87a4c2c23f) (by decide) (by decide +kernel)

private theorem primeBlock83 : PrimeInterval 339971 344067 :=
  primeInterval_of_check (n := 1024) (data := 0x361812c3c61b908881ec2fc1fb08600a8220174163812c6080ef07217f420a0ae22a08341b233713782bc8a003f0c080a818c0e401509fa1867fd08289800f60a803300e808c09f06c80a84ae0ef0579ec00741f812d414c71410901504400f603f36b00a81940f903a8444d1604602595c00540660f001d40541a501f8cfc95c02a0610f0425209f0ea9e4c7da07509980a80d818f3b982bc4f833b015012c6d002705782a024812908480a80cc02a1f59a006c802a01d23602380a80bb80a82e822e0f001d41aa0c201d01180cc4a53c98e5007e0af01f80a805418129581983ee10903d83bc08c0660c080a815e02a07200fc31e12406704144be28285408642e82c6) (by decide) (by decide +kernel)

private theorem primeBlock84 : PrimeInterval 344067 348163 :=
  primeInterval_of_check (n := 1024) (data := 0x60c01507540ea02a2ff03e41ea0af033104c0d803a3e7012c15c02a0230198dac21d01d00a80ea2f401500fc3d211107001ec4de027082838013e07b01f830840a0bb03a80a82521050540364150027025083447e03f0c902b805407b0ec432c754476015036431e1a509991d80cc53501f872c6a21f308885dc78403a86682bc04e0c21d78834096109065084c05515514100fc67602a042019820a04b25311404fc88801503e46761c91ca04401de0fa0d204443d21fb054012c3c01281710d200ea03f01500a827c6b60c784900cc1050ea8bf44fc0270f48dec0f61d8013849888802a06107240ea02a01384142ee18f057012e15a20501f836438a027) (by decide) (by decide +kernel)

private theorem primeBlock85 : PrimeInterval 348163 352259 :=
  primeInterval_of_check (n := 1024) (data := 0xb343b002a0ba095c07e8cf05403383c047008801988560bb02580fc04e04601f84f80541101c500a8dac02a02586902121a4015476c4bc0f50150d8c4be1b905784980d81ec02500e820a0ce0fd819831e06c306012c15c03a130044404e02a08480e867602a0578f387e80663a980a805413e01d0d4843a1331a402a021811101f84900f71bf11f8bb813e64b01387ec04e11101f83648ec02a16386943c62130258b180540e009482bc18c04617101982221d819d82bc0541d801380fc20a0660e582bc07429422800a830204602342d015011c0ea87ec3d204b137c3540543921e080a823003a1c202bc0cc3f4025850819417e0150ed804e1050c792940ea22e2c480e887e0e0015035420a72e35b08fcd16111) (by decide) (by decide +kernel)

private theorem primeBlock86 : PrimeInterval 352259 356355 :=
  primeInterval_of_check (n := 1024) (data := 0x6902120c205d863c1c002a03300fc1b2027818127891011803601ec22239c03d80fc47e4ba09a812c2181110a10f080cc3c10ec009c07e2e208484900cc1110f002bc07420d0e703e80741dc02302a02e84a012b9ee471e10510281180740f5025827c50404622a05dc0541d508286041b20270ba012c15c1f30d201d48a00d905700a84b42c631a02a024838406101d407e282015114023007508284443aa769252812c0ea2570330bf405403a08489f01b204b07a819850420805400a820a2731fc9dd407402a01d07542660e403d839009606606c8ebc1ea04a05d819809602a09491b00ea07501f89f80ea03a0ee02bc6a202a22800a86a407b20202b85901d5082863cf7202a) (by decide) (by decide +kernel)

private theorem primeBlock87 : PrimeInterval 356355 360451 :=
  primeInterval_of_check (n := 1024) (data := 0x2503f00f480a805410513783800963f0015084e12c10906c809c3d81100fd928005420d2ea081419d03508882a005472d0fa027c6a402a14902bc07e0f5015130404e3c00fd80e86ac02a0c7097c2121350a104cc05406c0ec01b005418f04200a8074126033063c09634820c075420a03a025878031c06605700e86a402a02302bc94a02701f8b1c15c08408885d040611808283d441a1a50ee03182520af0e292ec04e03a08281ec93c3641068f4022203f07d00e80540d914b80a83d269b0848ea834804b067009c3d21051e084443aa03f054019809649e01387606d0133228095c05436f1300f0007402a0fe85d094010c03307ec09612801500a837602a) (by decide) (by decide +kernel)

private theorem primeBlock88 : PrimeInterval 360451 364547 :=
  primeInterval_of_check (n := 1024) (data := 0xc601380e832407b05403644c00ae01d03180f70a816e881405418f19b841421225f448809c1c00f501383d48924b706112482fc03f46581b005403f02505dc24823f01500e82661e936380a808c03a065448c94e1e90888f580cc1e9228809c0741091c202b80965b78c30fc04ae1e10a1127c15044d09f012c31c13e033012c3ee07b1f2811809602a1710da00cc11116304a459a12903a81b007e20d01500e820a1e01301a6c2664500138a5021802a015012c20a02a0c09e4c18c0750f981182386a1013819820a0a813781ec6f204606c92507e810503600e898411802501b00540ae08600a871507901f809c94004b03a81b02180c2) (by decide) (by decide +kernel)

private theorem primeBlock89 : PrimeInterval 364547 368643 :=
  primeInterval_of_check (n := 1024) (data := 0xfc76c0ae01d00a80f68cf0e4809c07e450300895c20a4360c7869041a589015019837602701f812c15e4ac01503380543b6082812815e58901d0b1815e2d70c781ec0548cf01502b83d212936180a807e1110ec02bc4b4027033081409602a01f841420a18110404440ea03f023483025213319d839058c1741d5009c32410c01504683d203f1a483544c011108481b123c04b05789f8c682240dc97f832407507005d015e17e2ea0a5c21811c03a80a875402a02306900545c703a8380baa0460d2095820a0af01d097820a0750541f380ea3f401504f8720539228049015031c12f89f86cc2c60ea8f0405403a03a819895802a08896b86d003f) (by decide) (by decide +kernel)

private theorem primeBlock90 : PrimeInterval 368643 372739 :=
  primeInterval_of_check (n := 1024) (data := 0x1e0809c09603a06501982221e903d84a42c40d908600e809411a257019813e03a0fc00a807e1054a602a0b1203f3b4844005423f0c104f80d817407a812c05427e0df8fb42e804b2fe84a00cc1d508282b807406c01503380f64ae05780fc69002a08c00aa1f207510c87543484c50150de42180e017a00e845c06609a869409625708280fe0701f809982b8fde02a21f83647ea1f720c05d007402708887542120460d205080ea02a077830815006614101b086603f033104407410908885f80541dc07002a02181cb1fa033a12402a0f007f805403f02502ec45c1d508e13081504a5) (by decide) (by decide +kernel)

private theorem primeBlock91 : PrimeInterval 372739 376835 :=
  primeInterval_of_check (n := 1024) (data := 0x5d009403a19d80a83aa07b18c0bd052522901380a820a02a0230bf422218214a011827c22e05700a858c58525d81d422243f03a8604108027084844407436405784d41502570138db020a02a13000a8f800e402309f06f202a0c104242521d802582bc05411c0e291504b50cc85d00a80ea03a12d00a88400270150d44ef65b405405080d80e403d84900cc10506c86903d203f13e10cc0cc128084812c47e02a01501d42843680138f584987750888a480740c60c905dc2521a5220a33c0541c92500bd0498027088c47c37213e03307ec9843f0210041424c1fd19d819809610903d898022008403306043480270ba01ec21834803a8b340ea25e06a82b807e4ac0ec01ec1b225f0a100a8184075) (by decide) (by decide +kernel)

private theorem primeBlock92 : PrimeInterval 376835 380931 :=
  primeInterval_of_check (n := 1024) (data := 0x3d426a1293f785dc05402a03304cc75438f06c809c07e10512f072c09634906102b80740e001501288a010501501ec04e0fa2f307141c0046033009c0cc4bb1ca00fc0ea0e41fa8d8c1aa105057114041a2cd1b404440d807501f82b80744510eac80072033a81b00a82481cb0d2142c1aa02a01507ec9401d510286044b411106300e808c0750a10f400960af25d01ec26715d0151ce80540d92f586eca1a02712f860407e45012b09c831e02a07787ec15003f2df809c19c13305704d44d42c705400fcc5411c2da04f8a5610906c880e0e6075015083004e03f0dc819895829417a019820a03a02580a807411803d81d415e02a01f8b5c0f6105) (by decide) (by decide +kernel)

private theorem primeBlock93 : PrimeInterval 380931 385027 :=
  primeInterval_of_check (n := 1024) (data := 0x7540540752e2812c0cc1f745d02bc3c01f8033162443a3eb0e484140547c1063436031c0a803307800f62d7295883405449f082809c3b002a2eb036405519411200fc08c1e013f05d0d3614201381d407402a26084407141c52b8012c0cc04608601ec05411c12b009c07407522684701b236603304440741f8057046007e27e30804708a004b08480a831e02a884044420a34907008343481b914b8c601852d8015041405425f12b0ee80ea25a0d204443aa07501507ec4c002a023031a0ee04a07a81ec41a0661e103643d24491c7838025202a13901b073803f0a1063c05404608289a82e841107008fc3c207b01d0ff015c3d6) (by decide) (by decide +kernel)

private theorem primeBlock94 : PrimeInterval 385027 389123 :=
  primeInterval_of_check (n := 1024) (data := 0x3bc07e11119d84d41c002a077812c07e18e057030807e12408486080ea03f088831832406608887600f612422800a83aa3aa01f83380cc11c04f80a8784084057812c0ea06c06cc23c2181f736b00a824c33b01504703aa27309f0ce828503e20b03640961ce088897809602a12b80a831c0d58cf90fc19c5d401500a83f603a16681d43d204b03d88b84b406619d87f40541090d205f807e18105780a807410502309a823438f01d11409582970ec009c07e18113503d43c21b910684cc25206601507a42ee0d90fa00fc4f83d60861e443aa0ae01f88fc0d8118163050a20a03a13900e81b204a0ec012c3b903805787542c41fb09f06904ae02a) (by decide) (by decide +kernel)

private theorem primeBlock95 : PrimeInterval 389123 393219 :=
  primeInterval_of_check (n := 1024) (data := 0x541a4094841467602a08c00fc31c18f06c84702e802a25b86940f66d61711a0005437931803900cc17406c81ec08c1240bb8bf4372027088877024c027077844439c0af34d84902660a8023097c59a07523d00e88660a8023021022210503d80a847e0fa0ea841421269b0bb87540ea1a40f48fd005403a05d83082e803a013876005403f08284cc0cc0ae1068a5038a0751d500a83aa4543dc00a895810c0330f0837280a01381981ea1110250da015e33b09217683488fd01d041420a07b3cf04688ec0d901f9da409449e0d2009c1c002a17104249400a80c90f583b01a5025849005402708601ec0541dc0888b183b806602584a00ea8e20828d5804e03a08287240f606645f00e823402a05700fc1b202a015175020b1200ba01181b245401505dc1500c6) (by decide) (by decide +kernel)

private theorem primeBlock96 : PrimeInterval 393219 397315 :=
  primeInterval_of_check (n := 1024) (data := 0x406005403a08e01d41b309f04f82bc30207b09490fc07e02a0c082b83d21fb094875434a27c2f300a813e0460ba02b80541111a40e10b4a02a015012826a23f01d02a04de3aa01505f8f9002a25302ec46a111042012858c06619d812837818e0250468108129057041415e03f01389687026970151de06760ae11703bc7a20f502589f8d8602a10483d40540e0015042471434803a84cc15003f0f99ec005403a0829cb845d07d01f81d407402a02582bc23822e07041a89283f903304140ea02a09482bc1c00c203316b82520af12b81183f620d2ea00fc176282013914022203f015101015e0ef03a92788a0213015041408c90d01f8d484ae181) (by decide) (by decide +kernel)

private theorem primeBlock97 : PrimeInterval 397315 401411 :=
  primeInterval_of_check (n := 1024) (data := 0x3800ea0e40230e5034802a8e7011810810507780a820a06619d863c21803f08d03380ea2e20fb87ec47e07501380e820a04613518303b116b02500fc0540ae0828e284c00f50a1162404e42001504607e809f05406900cc3680f480fc05407b033129489a0ae0720d2005402a166844473802a02300fc27c04b0ea81ec04e5d408e192c04e111023019826a8791e089580cc11109f04147383fe14a00e807e25f03d897c05402a054069040a07b09443c004e2560828ca004e03a08881182120d902589ccb941dc01d129832411c0f001ec7a017403600a83e806c01384440742c784e04a43aa2f417712940961e906300a898449f05707cc0cc1d5) (by decide) (by decide +kernel)

private theorem primeBlock98 : PrimeInterval 401411 405507 :=
  primeInterval_of_check (n := 1024) (data := 0x15e03a099875423802a0650bb80cc10506c8bf409604606101983f607b84b406c2c43940230bd015c02a01500fc20a07b01f846041a03f06c809ca161f7102884c34804b0151120054046061082405475703300e80d803f0940e3c31c02a0c7968c4de25f0fd84443aa174025a4780cc02a1eb1ec005404b057819894011102582ec0540460f016d45be04b01504600542cd01387704fc03a06512801aa1bb02589300f604a0ea809c4c01e907a90fc4fc33a06c80a815004b08282bc0745501ab02b804e03f082cd3427c07501d00a84fd22901505d004e0f903305d01b21350e280a80cc2820d200a84ae1770920e282121d50571a6c284465) (by decide) (by decide +kernel)

private theorem primeBlock99 : PrimeInterval 405507 409603 :=
  primeInterval_of_check (n := 1024) (data := 0x8c18e0258e487141921a908fc0ea24c19d811834a02701d012c0540a825380a805410508885dc7e0394094a4100540d501384244be4a005781d40961e90ee027c09617703303bc4d402a08881b00960f508887b020a03f19d82a004e07525702bcc540ae01d0a5c3aa18e01501ee340142082875469211c117009c0cc25607a87a405403f1a48cec1b202a14106384b402a08e01ec0ea2820c080e86a402713903e83aa02a11740607ca1e90a1012c0cc06613780e815e3d61bd841415e78d09a85f805403a070127858e0af01f827cb7e04b0dd863c1b20a802588640541e32500bf404e11c14a050808c17484d00fe0f04a00150c4005403a0330b5e104433) (by decide) (by decide +kernel)

private theorem primeBlock100 : PrimeInterval 409603 413699 :=
  primeInterval_of_check (n := 1024) (data := 0xa3802a03a88d418c22e03302bc4321fe05700a820a1050c7962494b0341a9060805404b082872c0f61810540198266174109819805426008888d405403f02581180ea0c62d7047015c02a0dd81ec4f80a801d00a830468c08280a80f602a05787dc5fa07512f12cc30220d09204900545f70f600fc4b420503a8cec5900e0015046009603a19d809c3f61050331b1c2840bb01f80aa5bc1f808800fc15c1050ba03641ea21911f80a83ee1771a88dbcbfc35205d81986c61fb2a108341501bb0610a5c0cc1fe0c704701ea02a02300fc054181042019809607b08604d44193a501501981b21d50ba04243b01111a4021075407506700a84ae1e00150a0807e13e) (by decide) (by decide +kernel)

private theorem primeBlock101 : PrimeInterval 413699 417795 :=
  primeInterval_of_check (n := 1024) (data := 0x2a0f481981c025f03d8fd02220ce0ba06e46c81111ed00fcd360bb01d07802220660570fc004e36401f8f5805402a36e012c31d1231a401ec1b24410151ad84fc55b06701b041203a0f0019830207501f809c0ea18f1fa009c3aa03a866812c3aa06614641985b802a0ec10cc0f608401d03544b4256061041415e5a509492b04ae0750c082ec2846c30258d4805441112f838004e04b06c809c34a25621f8694ef61d5015080c32402a12d108008c0ef0bf00e8eea02a01f895c09603f0ee00a807402a065044004e1d801500e81b20750ea81986d00e002581ee2801e025380a83fa3c102582a004e2720bb80fc26a02a2d781ee3ee0273f38b5c1ea02706c844420a17403d91403aa10c) (by decide) (by decide +kernel)

private theorem primeBlock102 : PrimeInterval 417795 421891 :=
  primeInterval_of_check (n := 1024) (data := 0x3481390d441b206621982103c00a801f80a82661fb2c480a84e407506c8ebc07e0c604212782840c201380a820a46001f8d583e806605780e815002a0c700e820a075057142c4be10c03d950840a07b11f80a83aa17712f10804fc14202500a83aa6270d204441b21092c484703f714d06a80a82311d183484140741810a10754774177082812c70207b025809c2c402a082846877444903303d42fc1f801f812c20a04622683807140751f2809cb1257001505f807f1c901506041f41290d2858822014211f809c34a1a502302b831e04b1ff06ec3b041a03a80fc1b21bf01f81ec4c044d06cc5940f602a842812c73843f12f80a815e06c0c710b87e8046) (by decide) (by decide +kernel)

private theorem primeBlock103 : PrimeInterval 421891 425987 :=
  primeInterval_of_check (n := 1024) (data := 0x257033075420a0bb3e702bc4ae03f0c7078092802a89300aa2c80ef17123f442611c02581d477407b12f050805421d1c5071415c6d60a100a820a22406c81b009602705780fc0f61e019dc73804e1e917e87e096e1e903610442301b905d81982181110ba044498a1fb82a012c04e02701f84140cc3d008880e813e02a09401ec3c002a03d8380b6820d22801982224c524f04a405402a16300a86d013e025069009611109480a804e03a0f005f80eb07201f8d901b22130150df804e046015047216c3fe025069009602a0150ea821802a10405d01c81e913900e808c0d90a100e823003f07000a80540f99a880a84bd1f90330ea82221b9015041405407b) (by decide) (by decide +kernel)

private theorem primeBlock104 : PrimeInterval 425987 430083 :=
  primeInterval_of_check (n := 1024) (data := 0x3a1ce06fc0ea17405722e809603a3e080e80540ca22a00fc18c94c09a87a45c41290ea843025222e23b00a83d21e1260809c6c60f5015031841a11125982b83f01fe05781ec93c23f2eb00a81c06d60fc129c17611c08286940f602a042041478203a09303546080a803a91b875403f01d07ec08c0ae11f844414a02a06300a86a30ad01503800960f508284f80f61a402589680ea02a08604246cc11c03a87540d802a0330ff86f62940a100fc3e839401380a83241fb015495c24c26a025835514e27308887a408c17403a89f809606608884140d803a0a102ec18407525284d489a6270c7812c20a10903a87dc34810503d809c4ac0d908881d484004b) (by decide) (by decide +kernel)

private theorem primeBlock105 : PrimeInterval 430083 434179 :=
  primeInterval_of_check (n := 1024) (data := 0x2e888b0720a0834a07b0f080a889203f0a109cc3f61f309200a804e7440860d9008c1d50150fc00cc22e0f4a51431c27e2a101b0b003af01d15280550c70150ebc1b27890540e284bc11007781ec3e602a0c087a46c6351033021009618e01f878076c10503d819847e4c51fa08fc05410501f809c2841e91ce0e2869007b01381d40541d508283181b202a3559dec0cc6b60a104cc4be539094897c0ea02713904142220bb28e09787a21050dc9624096273042060428429705400a83aa02a01500e809662703a9074784436054012c15e02a12b87803f62821c9436094d15509480fc05407501f863805411001d0c604d40751ce0b202301050d20c6032402a01d012c0cc03f) (by decide) (by decide +kernel)

private theorem primeBlock106 : PrimeInterval 434179 438275 :=
  primeInterval_of_check (n := 1024) (data := 0x2300ae0c701ec05444901d01d420a11801380a804e03a03a898023033f01d00a83f618e0c7897c7f2111015009c7803792c283640961621e103d44d40270f481181f203f21f84443481ec05d80e807e10537802a009617402500e805411101504a4054109023437005424c0ba012c3fa04b067078c0f610c0150d240cc40406a8e2820a14201500a80f64928c780e804e25705400fc3d21051a9044059a0a8117076069004602300a82ee02a0bb83bc27c02a1028e1021233b0c08a0809625616784140ea03a16e096807e04b1c200ea15c02a01385f847e38f0f000a840a0c607c819822220316684a005417e22800fcfde0a80c0975894a02a02588b82fc10509200a8d3a07b) (by decide) (by decide +kernel)

private theorem primeBlock107 : PrimeInterval 438275 442371 :=
  primeInterval_of_check (n := 1024) (data := 0x3f602724f91d81764310d2906072807b1e800a80ea1a401380e84bc04b054009c2521dc834012c15e257015046094b0401a409c815031801380a822210501381ecc201241c21b3018402708281986a23c101500e894c11c0ec035407f0d509983080740460828f9652810910680a878002701f91206ea1d8084846828447601387a434a42b14900a807e04a0ba095c2228ec02584700ea03f11f82bc3c04c21b784ccb0a3aa25d01180541111a400e8d3602a057012c3aa1291b1850831c25f082929c75417e0d2063840a0ae10446b415e0e0023415c3020af285809c19411c1a409f826606608285d00960270e480a830409f0540fd0674390057962443202a02300e84ae3f0) (by decide) (by decide +kernel)

private theorem primeBlock108 : PrimeInterval 442371 446467 :=
  primeInterval_of_check (n := 1024) (data := 0x4141de11c06a80a81de5b722800a858c0a80150ea83b802a08284140cc0af025c134a7217486d844009633a10980fc75406610289800540661ce036405422e11704a405427e0d244402840d90f001d43fc58001f82b807418f08280a82123af0361830376105023418820a36401380fc2e838a0c083640540e40a103180541e009984440741dc06700fc2e81e912f00a898307301509680cc1f40d207e00f613e03ac27c2222fd84f02bc05445102584985dc08408280a84ae3aa03d927828425601f83800550fa07200a807e33b2df809c2848e01068a080f723701501b004e10c24f07541aa04619d063c0541110dd81d407403a03d86d815c03a12f0980754084) (by decide) (by decide +kernel)

private theorem primeBlock109 : PrimeInterval 446467 450563 :=
  primeInterval_of_check (n := 1024) (data := 0x8292807ac04607ac10090c34825d86e47ac0660ba02bd29811c0ff0d902e809f0f9c8e472022e01f80a80f602a0fb8dbd19e0af0fd827c1b20ef0bb97dc20a64b16f812c23416203600fc47e02a01504703f620d1300a0826a04b01500e80f611101500e815004b0ea84401b26160a1095c6ea02703300a81c053910283643f11a4025842415e2c603a812c07e34901507607da4c11f8009c3d21ce0f4812cd3602a01507542384bb0150b880d81f30c78dd40cc1fb06300a80cc0fa0ee00a826604a01507b059a06c0a107b01de36810989bc0f606636600a8bee02703a81986500ef26280fc67611801500fc3030ff054098004e33b) (by decide) (by decide +kernel)

private theorem primeBlock110 : PrimeInterval 450563 454659 :=
  primeInterval_of_check (n := 1024) (data := 0x15044415c135130012c71403f01500fc18406613010b81840ae01f8bf48261e922816246c80f907a8754692328117009c0cc32c24f064825213e015043043a06612b07a44be0a823604702fc07501f838005425f20ed0300542c347ea4342841fb257012c1ea09f2df82b820a1d803604a407e0ae01f83bc0541421fa8460054084033069408c109094812c71e539117031876c03a12b84161d449e05708b80540af01d06900541bf03d80a82841e903ac83409402a0fd81d41b20f9099836431c105054095c6080752ea00e82e802705787f821804a01507547141050c09a2404e0af088869026a04b) (by decide) (by decide +kernel)

private theorem primeBlock111 : PrimeInterval 454659 458755 :=
  primeInterval_of_check (n := 1024) (data := 0x12c77404b0fd80e919e0ae0bf04903c0066025930834802708280a858c0661d5075445c20813784145ba64b01500a807425e0c783d4aa003f0c1063e13e0af295881407e0ef015422c22227e05704a43aa10502581281ea0e4023097c0541b90d200e81f406640880a87081d50571ee404e03f3f381d62c810901503640545d4082846807e33b01502b837e0660721dcc0f607b0df809c0540d9025827c5be1d53e403900ea1050f00b5e2400a8166c4e02521dc086041422207b26108341c804603301981b204a126097c7080c205406040ea03a19d80a80740661c0a2e826a03a1ca044005426a092077007e45001502a00cc1bb02585d01de04b0ec009c3c610c) (by decide) (by decide +kernel)

private theorem primeBlock112 : PrimeInterval 458755 462851 :=
  primeInterval_of_check (n := 1024) (data := 0x7cc0f62cd479044407402706c81ec22218201f80a826a07502322f80542570f086903ee450033129432421d25001d40ea18108e00e804e04b08e42b804e50b0ec04704ae02a01501989581d8222035415c27e10282106d003f0a14554d3a04603302a08a011101f8308c9602a06301ec47e02a01501b026620d01501d40cc0d903d912489002a10e913405436812d019815c111102895c15003a2490fd01b21820ec08342224a509ac29405418109404311963b613e02bc0ea4a60259b482840c601500a820a1331eb129c20a41305407801f211a0c0812c22014213780a80d845125280fc40a257) (by decide) (by decide +kernel)

private theorem primeBlock113 : PrimeInterval 462851 466947 :=
  primeInterval_of_check (n := 1024) (data := 0xb0a03f05700a8f1a22e01381d42ee12910986e409602a03309680d8066070009c2225391710d4415e03a03303644d414202580e804e20d082821023411181685dc05408403a80a88a2129252819840a1e105701b025003f023084c1502cd1a400a84b41a4015095e5be18e02300fc19517319d849034a06608288647540d5036009c0cc18f01500fc3b96b10c080a8e2041803600a84ae02701d04140f6181057cb542e83fc01f9b301c007b01d225c1501e923a01ec25202a015043005411001504ccc4e4c1025809c4e61e91e8038005402a08882bc24894c01502bc07e13e0f484a405435203d9e3418c06c0a104144981c521004145e811104f812c34a06612f075420a03f) (by decide) (by decide +kernel)

private theorem primeBlock114 : PrimeInterval 466947 471043 :=
  primeInterval_of_check (n := 1024) (data := 0xdc8fd441804b23804240744200150cec2180660f48d4808c07b0ec11503c006c0c7009c4ae03a02301d41502820ee0e280744540ec00a820a11882a063c6b40d51c500fc51c0af20881ec4bc02703d96240d807b0d2012c52e0c20fd81d405402a16385dc9580f5094841430239c3c482bc07e11a015011807418f013875422204606c87ec0f669b0828fb407410908882bc0cc02705706fc18c0ae015009c20a105088407878033f05d80fc1c00461e880e847e1420ea87541ea0ce0df80a83aa02a0f483d405403a05701980543520fd81d44be04b01509784f803a06100e805404622804442e803f25300a86a20af04204303c219208606383aa174036050805404a171041404e04a) (by decide) (by decide +kernel)

private theorem primeBlock115 : PrimeInterval 471043 475139 :=
  primeInterval_of_check (n := 1024) (data := 0x2e803a0540fc050407b072162404e1770c09ff40f602701d03083e61a408881d485c0ae07002ec0541e014105dc47e1420ec01d43480271a887a62240d50848d580ea38f0c905d094a3c103a80a834a02a0250430074451088811815e0e0025830831e02a02514342340af01d00e82e81a401506383aa8cf01387d007e0c607a87ec3aa25a14100a80cc0270f483808a202702588b80ea11c01500fc20a25785985088a071e01d03640541d512f9dec3fc2ee0230760eea0660860a500547ef086019824c1290c9041428440405400a807447608d03e80961110230d900543f034d93040960ef03304a04c00460bb878041202a088875467e04b06101d42220af01500e80f6075) (by decide) (by decide +kernel)

private theorem primeBlock116 : PrimeInterval 475139 479235 :=
  primeInterval_of_check (n := 1024) (data := 0x8a01d509a8ca005413e0bf06906a404b1a901983fc27284f844458c10501d012c05402701f87ec184450057450022202a05780e808c02a01504a007e02705408643ee10c12b84682fc6c703300a83fc1a409400fc90c0ae06308203960460f605080741050701e4c7ca0752a10d4815003a09f42903b807b0578bd02ee7dd0f4895c20a10c05788740740af0fd812808c06608c00fc4c018e03d91400541dc34d87f83ee04b03d8b5c7ea07b0f987608a002a03acaf40541f701506e415018f01506900960af11f809c07e10509f0380d1221d1a481d46de02a20216d46a20270c087a40cc1ec1a483642481d830b01987821ec01f872c04e10c10c8b2005403a0f0895c1500e00dda33c0540af06c821221a3af) (by decide) (by decide +kernel)

private theorem primeBlock117 : PrimeInterval 479235 483331 :=
  primeInterval_of_check (n := 1024) (data := 0x2581981b210c0bf00e8213018057836478213e057009c4fc18107200fc05418f17a06040f61e911f812c4bc02a22887f405422e252869409604b0fd90801ea02703d87a421802a1c792b80551150948b340ea02a01d0f080cd09c01382bc0541d502584140541810150bd008c20d02509680cc1b6397038009606602584143f035109981d413e25f0540bb805418f01501ec05402a03d9298f2613e0d20690a1613501501b005417410689800541dc08282a03f007501500fc3b01fb19406e41b203f0ee009c3c009f01382a01ea0663a2039067422e109c27c0cc25e03a8fd427c17403344211dc257082895c15c02a08887ec0f618101506382842e1) (by decide) (by decide +kernel)

private theorem primeBlock118 : PrimeInterval 483331 487427 :=
  primeInterval_of_check (n := 1024) (data := 0x18f07a80a845c11c16b809c40a0ae01f8b7094c13303d9e4c1770b113f00fc0540d90150390efc1fb10689bc4d402701394d074403f18e0128a7206601384247d607505780a805436304f812c07402a03a8f041b249512f80a840a1d50259cb8b1202703608b8fde0d90151c60ee610522807603f610503605d015e14246784a44e42091ce00e858e0750720c7008c257015021019402a08e00a85fa09f08e00fc04e04a0e486e41505ae05785d034807b03d8d906c811c1c904a494a2929bf80a898a0750d2009c05403f061019872004b0f008fc284075015041458c18f11f91340540a801d00aa0c002a19f811807402a0258414bfc5d6) (by decide) (by decide +kernel)

private theorem primeBlock119 : PrimeInterval 487427 491523 :=
  primeInterval_of_check (n := 1024) (data := 0x72c05410503600fc20a07b8e802b807e03a0c083bc05411187185081de1050ec05d00f606606c81ec72802a0d288742c41e905400fc4d43ed14900fce8807b83802ec054580171078440a0c612d06487541e9084897c2ee02a0d24db0ae81743d8019894e5d4015095c21810507d04a007e18203ac1dc07425a08607b226404b0fd838084006606a90b85046d603307f80963db05407142228fa013846023104206c812c7f210901d0690054110015047022302003a81ec27c0f501501983aa25e11f89802fc3d601390fc09606607003080740ae01500e820a0ae015030815e03f19d841469003f057878022202a0f48414db002a) (by decide) (by decide +kernel)

private theorem primeBlock120 : PrimeInterval 491523 495619 :=
  primeInterval_of_check (n := 1024) (data := 0x1f812c15e02a0230e7026617701d0690054181013886415c1331d11cb82186c301380a804e08401f827c40a22e015012c20a45019d82bc05404601f84704ae0750c79b1c7f21291a4009c17610c859009c6a202706c8b5420a13e09a84443d24a0013809c2220a81b181986a40ae01fc7c807406606c84a426602a088841467407b0c081d45b86f016f812c08c1e903d875409627203a81d4fde22e03605d025220c02580a805407b06cc0b405411817a075405403a22a00a8da606608283e422220d09496140541e913983640541330860ea808c06601d047084013502580fc69013e070114004e07b01502bc0ea34802586084de02a0b10fd005411114101d436c0c6) (by decide) (by decide +kernel)

private theorem primeBlock121 : PrimeInterval 495619 499715 :=
  primeInterval_of_check (n := 1024) (data := 0x2301b039644d06c827c09403a32900a858c1110150118b124bb09486ec22226f0a100a80cc31e0ea8fd407e174057142c6c60c202584a40ea02a01505f843237502580e85040a803d821073802a01f9b581c010c08e012c28472d01387a495818124a8b181501240ba08642390d012d0f002480af015084c2fc8f201f83e47e83fe04f81ec28402a03a875405427e0ec027c0cc3d6033044420a03a9fc84600eb15401f92b80f65d4013914015c1a506a809c3aa10510486948920af07781b06901e905788fc8620c208284405ae07508e00fc3b003f01500a820a0273180cec15c20c0bb84711d818f1eb012c45c1f323281980541d517e80a84fc04b12b8e282120ae) (by decide) (by decide +kernel)

private theorem primeBlock122 : PrimeInterval 499715 503811 :=
  primeInterval_of_check (n := 1024) (data := 0x4e0ce03a80e89401111a4128031c0751d104a426633a10c87543f64a02ad87a478203a8e88b3424810c21b0424b12142057809d19e20d92f80a820a21306c80a80ea8be03d9bc022212936b07541c002a01f88140ea0af01f841415e4330d2032804e1d501d063805406c07788145dc04b033058878202a0e581ec0741cb015095c3f6181057009c07e10504f8364074174023036405494510e81ec0744a6025875475e02a015075415018e042069440a3d601506480ea1ec01380a807e105141161409709301d00a860802a08803803d23aa025036408d156013809c07e33f0c7863c05426f05d850805403a) (by decide) (by decide +kernel)

private theorem primeBlock123 : PrimeInterval 503811 507907 :=
  primeInterval_of_check (n := 1024) (data := 0xa911002a16e058887e10c08800a83aa351228811809644905d91501de12401d41e009602a0ec02a01ea13312ba53523c0c60a107542341110c786ec3d21e009f01280748e0094842498211c0d20444ba803f02582a08d803a082950822203a44e80e86ac07b0ee00fc0540af0f4c3243b01cb03307f81de02a22800a82e80af03300a818433a0ea80fc98202a06700fc20a5891149b0c15c0d9023075420a1101f6897c0961d504204d460806601504f80cc02a03d86900541d80ee106409618f09980fc08c02a0fd8ff809718706a8d9015c31817a00a871e10501548a809611007a8b706ea02a03a86040540ce1a401d41b225e01f8cec0541bf01500e83c01d88ab02bc09603f) (by decide) (by decide +kernel)

private theorem primeBlock124 : PrimeInterval 507907 512003 :=
  primeInterval_of_check (n := 1024) (data := 0x80a02581ec0f602a05400a83aa075013812c4de0a50331ec0a0604b0ea878015e25f013895c05410508e108047e25f81f81187ca1d8015077007e0ae0258f0422225716b81180cc4a503d8b8405433b072027c0543520ea85080ea02a39709cc1b289106c81ec04e35202502b83d290d03a849032441102584d425006619d87540541740ec031804e26f02581d43d31d00fc0cec04e1fb12d02a01c803a21702bc1b20c601522e805443f0f984a0194181042009c75414201508143d21050f98b1c05404a0fd819847e174088827c07e1a513f04901c806608484604c02fd0bf02a05860661d50d481c806625604300cc219082812c0ea2571ce01b01b203a05780fc4ae04b) (by decide) (by decide +kernel)

private theorem primeBlock125 : PrimeInterval 512003 516099 :=
  primeInterval_of_check (n := 1024) (data := 0xa1a1fb0d206383fc02702347ec20a03f08e04140cc23f057106007e02705404300540ae22804441f21a42c280a84ae0d912f86e44f80ae0e280a807410512b84140f625a9ce0bb807e0ce0fe80a858c03a0c702b80961d5033229c0cc1050dd88141aa0a80a1044437204b1ce114015e0462ff04d407e25784484140f603f2021e4c15e04b07c87a43d21a407c8f0405403f12f01b031e1f302303bc25204b8ce80a86d006606c883409603f0ba0c401de1920fd87700f603a094819825207b24f012e07002a04207e075403a1f8019828427c1638ebc1503ba1ca01d43b817401381ec3020a8) (by decide) (by decide +kernel)

private theorem primeBlock126 : PrimeInterval 516099 520195 :=
  primeInterval_of_check (n := 1024) (data := 0xd284441841090720a300541a403300fc5b82c703600a808c02a08284a431c0d903d80a843a11c015012807e02a0d201988e004b03d92940541d50f001987e802a0ee0e4065812909f00e92a244103a80a80541d803a89806c802a1379a6c20a02a088038252202a06301b00f602705404141ea0270ba01180ea04b1a486481f403a0ec45fc25007b03622f80ea0d501f80a80ea12604211403f603a0c741803aa33a01505dc27c1d501d17140cc11c0d2812c0cc1091ff02b817602a02304142480d9025809c0741b919dcb3007e42085c80a83f012925981ec218142088162405402707c8f945fa04a0c092207141fb03a80fcb4a13501500fc3e823f0ee03080743c1015075404e03a21000a89401d503a84442fc424) (by decide) (by decide +kernel)

private theorem primeBlock127 : PrimeInterval 520195 524291 :=
  primeInterval_of_check (n := 1024) (data := 0x3180540ef033012c07402a06100fc20a29608284f822218f01512b01c810505705083aa04b1b2097c05407512d07a45e833f0ba02bc1aa02717104cc26a20c141414020a5850150d9058c1fb02587608a014202500a80541a4013929426603a3e0012e23625a02304140cc11c01501d40743d601504403ab3661d512980961e903304148e802a0fd8f943481a401f9a7494018f01504443b00a8013872418407b06c88fc24c07508e08fc2121a4015075465002a03a8508754110219811805410503303647541811a4012c67411109a809c18402a1d501280cc5501b78d2007e2d701380fc59a02a16385f80cc38a088886452e2c6) (by decide) (by decide +kernel)

private theorem primeBlock128 : PrimeInterval 524291 528387 :=
  primeInterval_of_check (n := 1024) (data := 0x8280e86d04a61ff47005be02701d038005418201500a818c046117019804e03f023012c1c002a061043009622e1ce04440ea38111f88b83b803a03d8da00540468ab12980960750f4827c0545d40fd81981ea03a1dd00a8620066082c4342520ae01500e873806624f02a213003f01382bc84058502584700540a816411447b409f1fa15680d81c5013927823002a0ee01d424802a0ba07547a020d033072cef625f2490ea84de07b01d00a83aa10c0e2884c5e806606c821075433a0948d484de111363860415e02a13f00a807e1181b2161422202a253811871e0272f5924034804b22a00a821802a) (by decide) (by decide +kernel)

private theorem primeBlock129 : PrimeInterval 528387 532483 :=
  primeInterval_of_check (n := 1024) (data := 0xa825742700971b301f80e86c802a01504448a802a25004a410807b01504143aa2f406709f031e50b070076007402a02504140cc0af11f812c2e825f0150364176066082881434a11c01507ec14a1e90d251002120d908887a415c02708e04f85ae0bb0df82bc0541e908287d007e18f015041409627e2e5041437602703d809c1c87361c08ce83f603a02589f805403a03d8380c2017403a80fe3b090402580a80742c70e704442221f803d84cc3aa419286842494e04b0d201d41b210508282a02841291a400a858c03f0c0809caa002708494d415e1d532f81d409628202581ec18402a0540face880660ea8d2408c066250019859a1d5) (by decide) (by decide +kernel)

private theorem primeBlock130 : PrimeInterval 532483 536579 :=
  primeInterval_of_check (n := 1024) (data := 0x2701d04443aa38f1b400a867e1331e808b84ae2601d5142c28402a03300a83aa02a08600e840a0ae0b112f04ae3f484a841415e5890ec00fc0ea13e05d96fc21245006c812c3f603f0138b208a21770f0833a49c02a0ec03bc1c027303a8cec08c0ef0889a0015003f033036415c04b01500e81de02a03d87a40f602a0d2819820a2c6166883427c06c12b96bc13e04b033063804e0ef072086415e02a0920ea815e03a102809c15c1fe0d2811804e0f90828cec47e10c09204a41851af0ea8d240ea31c0df82ec0541050828d9022203a1b206e61bc3f001f82bc0961f70f49ff426a02708281990da07b0d200fc0ea4c20c789bc2ee109072039015002a) (by decide) (by decide +kernel)

private theorem primeBlock131 : PrimeInterval 536579 540675 :=
  primeInterval_of_check (n := 1024) (data := 0x7b01d15c00541d505402103aa1bb1b200a839602728184602ee02708885dc51c0ae2c4882043a0ae06300a81087910c085085e81051a9043005418f0f614e434838a03309cc3aa1c902580e820a27306c9141298111130069004e2e221987f407e0c60d28d485fa11102588fc0cc0272fb812815c35601512dcf600a50c903640ea04608285dc31e0e413980e82e83c10150754c6004b1ce009d2980af0360dec3b006601503640f602a0ba03e813e25701fc1402384a7015041404e0ae015032841a04b08286906740e00fc0118b1202a08281982661a503d80a845c06c06a992c1aa24c03a80fcb6818201d0e70184066) (by decide) (by decide +kernel)

private theorem primeBlock132 : PrimeInterval 540675 544771 :=
  primeInterval_of_check (n := 1024) (data := 0x1d50f0012c08c11c088c1b80544920e586080cc02a061081430403f0829b0c93c07501d00a815023f0fd80fc47e3f40828b8826627e0a101ecd3602a01512784180ef01f85dcb680f50bb84141c002708e04140f63d03508e4007e348057809c1b202a868809c67e04a01f89f81de04b2c480a80cc02a24a01985046ab0ba019845c0270fa05d031c02a08c00a807410502301ee22a142088842423002a03d838015e0660f010cc1c007b11704608a00271ed04140541330f4869005425e08e03180cc0f936e02bc0541bf0fd92dc3fa6d603600fc05423f02300a929811101503290de0f502581ec45c37b01385f83021bc0dc809c18410503a904423803a067104c52e13e) (by decide) (by decide +kernel)

private theorem primeBlock133 : PrimeInterval 544771 548867 :=
  primeInterval_of_check (n := 1024) (data := 0x4440972aa015077820a0660ea809c6921924368bd00cc33f09218a894e03a0fd86e60f80ae10688fc22202a01f96d005413e025838009606608881ec34804b02304f84d42571c082bc26a02a86a9ee084002a02300a80741051b189a807e43f01504604fc46c02580a81503ba1a401180cc12407005d09820e41b1895c20a07503d81d632e0af07211d80540c205784300543e502580a8b1202709f063c3f002708286940f603f0ec06041ea1290ba0b5415c19201500fc3b029706c812c70804a07a80a875e02a12f94e40744c10c9019846a368093012c05402a088019823853e22804444120bb08287841c003a0138ff834a0d901387a431e0a8) (by decide) (by decide +kernel)

private theorem primeBlock134 : PrimeInterval 548867 552963 :=
  primeInterval_of_check (n := 1024) (data := 0xfc892129057831834804b26280fc0964a701f81986c61dc0138f5807e02a0230e103243480940bd00ea0c601503640f603f08d04600cc02712b843092413e01503647d60ae10683080ea03f02586e40f623f1b2012c2221dc09f04a42840270bb87a434803a0ee02a01c02cd0db047017657002580a82382031b180fc05427e01f80a8f8003a8cf832815e3c10fd84623e8133210069005403a12b80a823004b01f809c0741fb023036409625e03a83186ea0271029a2420a1d50fe91d01c807b11700a80541e0137809c34802a24a104405410c11707601500a8015011822213e08e23f40540af0231b582e804601d0b2020a09f) (by decide) (by decide +kernel)

private theorem primeBlock135 : PrimeInterval 552963 553739 :=
  primeInterval_of_check (n := 194) (data := 0x25e1a401d467604b015044440a1e90fd83180540ce08287fa0ee075015229c1f203f07002b80cc3af1b181ec1aa2131c207a43f606c) (by decide) (by decide +kernel)

private theorem q3Prime_covered : PrimeInterval 3 553739 :=
  (primeInterval_union (primeInterval_union (primeInterval_union (primeInterval_union (primeInterval_union (primeInterval_union (primeInterval_union (primeInterval_union primeBlock0 primeBlock1) (primeInterval_union primeBlock2 primeBlock3)) (primeInterval_union (primeInterval_union primeBlock4 primeBlock5) (primeInterval_union primeBlock6 primeBlock7))) (primeInterval_union (primeInterval_union (primeInterval_union primeBlock8 primeBlock9) (primeInterval_union primeBlock10 primeBlock11)) (primeInterval_union (primeInterval_union primeBlock12 primeBlock13) (primeInterval_union primeBlock14 primeBlock15)))) (primeInterval_union (primeInterval_union (primeInterval_union (primeInterval_union primeBlock16 primeBlock17) (primeInterval_union primeBlock18 primeBlock19)) (primeInterval_union (primeInterval_union primeBlock20 primeBlock21) (primeInterval_union primeBlock22 primeBlock23))) (primeInterval_union (primeInterval_union (primeInterval_union primeBlock24 primeBlock25) (primeInterval_union primeBlock26 primeBlock27)) (primeInterval_union (primeInterval_union primeBlock28 primeBlock29) (primeInterval_union primeBlock30 primeBlock31))))) (primeInterval_union (primeInterval_union (primeInterval_union (primeInterval_union (primeInterval_union primeBlock32 primeBlock33) (primeInterval_union primeBlock34 primeBlock35)) (primeInterval_union (primeInterval_union primeBlock36 primeBlock37) (primeInterval_union primeBlock38 primeBlock39))) (primeInterval_union (primeInterval_union (primeInterval_union primeBlock40 primeBlock41) (primeInterval_union primeBlock42 primeBlock43)) (primeInterval_union (primeInterval_union primeBlock44 primeBlock45) (primeInterval_union primeBlock46 primeBlock47)))) (primeInterval_union (primeInterval_union (primeInterval_union (primeInterval_union primeBlock48 primeBlock49) (primeInterval_union primeBlock50 primeBlock51)) (primeInterval_union (primeInterval_union primeBlock52 primeBlock53) (primeInterval_union primeBlock54 primeBlock55))) (primeInterval_union (primeInterval_union (primeInterval_union primeBlock56 primeBlock57) (primeInterval_union primeBlock58 primeBlock59)) (primeInterval_union (primeInterval_union primeBlock60 primeBlock61) (primeInterval_union primeBlock62 primeBlock63)))))) (primeInterval_union (primeInterval_union (primeInterval_union (primeInterval_union (primeInterval_union (primeInterval_union primeBlock64 primeBlock65) (primeInterval_union primeBlock66 primeBlock67)) (primeInterval_union (primeInterval_union primeBlock68 primeBlock69) (primeInterval_union primeBlock70 primeBlock71))) (primeInterval_union (primeInterval_union (primeInterval_union primeBlock72 primeBlock73) (primeInterval_union primeBlock74 primeBlock75)) (primeInterval_union (primeInterval_union primeBlock76 primeBlock77) (primeInterval_union primeBlock78 primeBlock79)))) (primeInterval_union (primeInterval_union (primeInterval_union (primeInterval_union primeBlock80 primeBlock81) (primeInterval_union primeBlock82 primeBlock83)) (primeInterval_union (primeInterval_union primeBlock84 primeBlock85) (primeInterval_union primeBlock86 primeBlock87))) (primeInterval_union (primeInterval_union (primeInterval_union primeBlock88 primeBlock89) (primeInterval_union primeBlock90 primeBlock91)) (primeInterval_union (primeInterval_union primeBlock92 primeBlock93) (primeInterval_union primeBlock94 primeBlock95))))) (primeInterval_union (primeInterval_union (primeInterval_union (primeInterval_union (primeInterval_union primeBlock96 primeBlock97) (primeInterval_union primeBlock98 primeBlock99)) (primeInterval_union (primeInterval_union primeBlock100 primeBlock101) (primeInterval_union primeBlock102 primeBlock103))) (primeInterval_union (primeInterval_union (primeInterval_union primeBlock104 primeBlock105) (primeInterval_union primeBlock106 primeBlock107)) (primeInterval_union (primeInterval_union primeBlock108 primeBlock109) (primeInterval_union primeBlock110 primeBlock111)))) (primeInterval_union (primeInterval_union (primeInterval_union (primeInterval_union primeBlock112 primeBlock113) (primeInterval_union primeBlock114 primeBlock115)) (primeInterval_union (primeInterval_union primeBlock116 primeBlock117) (primeInterval_union primeBlock118 primeBlock119))) (primeInterval_union (primeInterval_union (primeInterval_union primeBlock120 primeBlock121) (primeInterval_union primeBlock122 primeBlock123)) (primeInterval_union (primeInterval_union primeBlock124 primeBlock125) (primeInterval_union primeBlock126 primeBlock127))))))) (primeInterval_union (primeInterval_union (primeInterval_union primeBlock128 primeBlock129) (primeInterval_union primeBlock130 primeBlock131)) (primeInterval_union (primeInterval_union primeBlock132 primeBlock133) (primeInterval_union primeBlock134 primeBlock135))))

end Certificates

namespace Certificates

theorem not_squareParker_of_prime_card_q3 {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) (hq : Fintype.card F < 553736)
    (hm : Fintype.card F % 4 = 3) (he : Fintype.card F ∉ q3Exceptions) :
    ¬ IsParker F := by
  letI : Fact (Fintype.card F).Prime := ⟨hp⟩
  have hw := q3Prime_covered _ (by omega) (by omega) (by omega) hm hp he
  intro h
  exact ((isNParker_iff_zmod_of_card_eq rfl 2).mp h) hw

end Certificates
end

section
namespace Certificates.DensePolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

def eval (h : R →+* S) (x : S) : List R → S
  | [] => 0
  | a :: p => h a + x * eval h x p

def add : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def neg (p : List R) : List R := p.map (- ·)
def sub (p q : List R) : List R := add p (neg q)
def scale (a : R) (p : List R) : List R := p.map (a * ·)
def mul : List R → List R → List R
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

@[simp] theorem eval_add (h : R →+* S) (x : S) (p q : List R) :
    eval h x (add p q) = eval h x p + eval h x q := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons a p ih =>
    cases q with
    | nil => simp [add, eval]
    | cons b q => simp [add, eval, ih]; ring

@[simp] theorem eval_neg (h : R →+* S) (x : S) (p : List R) :
    eval h x (neg p) = -eval h x p := by
  induction p with
  | nil => simp [neg, eval]
  | cons a p ih => simp [neg, eval, neg] at ih ⊢; rw [ih]; ring

@[simp] theorem eval_sub (h : R →+* S) (x : S) (p q : List R) :
    eval h x (sub p q) = eval h x p - eval h x q := by simp [sub, sub_eq_add_neg]

@[simp] theorem eval_scale (h : R →+* S) (x : S) (a : R) (p : List R) :
    eval h x (scale a p) = h a * eval h x p := by
  induction p with
  | nil => simp [scale, eval]
  | cons b p ih => simp only [scale, List.map_cons, eval, map_mul] at ih ⊢; rw [ih]; ring

@[simp] theorem eval_mul (h : R →+* S) (x : S) (p q : List R) :
    eval h x (mul p q) = eval h x p * eval h x q := by
  induction p with
  | nil => simp [mul, eval]
  | cons a p ih => simp [mul, eval, ih]; ring

def eqCheck [DecidableEq R] (p q : List R) : Bool :=
  (sub p q).all (fun a => decide (a = 0))

theorem eval_zero_of_all [DecidableEq R] (h : R →+* S) (x : S) (p : List R)
    (hp : p.all (fun a => decide (a = 0)) = true) : eval h x p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp [eval, hp.1, ih hp.2]

theorem eqCheck_sound [DecidableEq R] (h : R →+* S) (x : S) {p q : List R}
    (hc : eqCheck p q = true) : eval h x p = eval h x q := by
  have hz := eval_zero_of_all h x (sub p q) hc
  simpa only [eval_sub, sub_eq_zero] using hz

noncomputable def poly (p : List R) : Polynomial R := eval Polynomial.C Polynomial.X p

@[simp] theorem eval_poly (h : R →+* S) (x : S) (p : List R) :
    Polynomial.eval₂ h x (poly p) = eval h x p := by
  induction p with
  | nil => simp [poly, eval]
  | cons a p ih => simpa [poly, eval] using congrArg (fun z => x * z) ih

end Certificates.DensePolynomial
end

section
namespace Certificates.DensePolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

structure PowStep (R : Type*) where
  bit : Bool
  value : List R
  quotient : List R

def exponent (n : ℕ) : List (PowStep R) → ℕ
  | [] => n
  | s :: rest => exponent (2 * n + if s.bit then 1 else 0) rest

def checkPow [DecidableEq R] (f r : List R) : List (PowStep R) → Bool
  | [] => eqCheck r [0, 1]
  | s :: rest =>
    eqCheck (mul (mul r r) (if s.bit then [0, 1] else [1]))
      (add s.value (mul f s.quotient)) && checkPow f s.value rest

theorem checkPow_sound [DecidableEq R] (h : R →+* S) (x : S)
    {f r : List R} {steps : List (PowStep R)} (hc : checkPow f r steps = true)
    (hf : eval h x f = 0) {n : ℕ} (hr : eval h x r = x ^ n) :
    x ^ exponent n steps = x := by
  induction steps generalizing r n with
  | nil =>
    have hz := eqCheck_sound h x hc
    simpa [exponent, eval, hr] using hz
  | cons s rest ih =>
    simp only [checkPow, Bool.and_eq_true] at hc
    apply ih hc.2
    have hz := eqCheck_sound h x hc.1
    cases hb : s.bit <;>
      simpa [eval_add, eval_mul, hf, hr, eval, hb, pow_add, pow_mul, pow_two,
        mul_comm, mul_left_comm, mul_assoc] using hz.symm

theorem dvd_X_pow_sub_X_of_check [DecidableEq R] {f : List R}
    {steps : List (PowStep R)} (hc : checkPow f [1] steps = true) :
    poly f ∣ (Polynomial.X ^ exponent 0 steps - Polynomial.X : Polynomial R) := by
  let fp := poly f
  have hf : eval (AdjoinRoot.of fp) (AdjoinRoot.root fp) f = 0 := by
    rw [← eval_poly]
    exact AdjoinRoot.eval₂_root fp
  have hr : eval (AdjoinRoot.of fp) (AdjoinRoot.root fp) [1] =
      AdjoinRoot.root fp ^ 0 := by simp [eval]
  have hp := checkPow_sound (AdjoinRoot.of fp) (AdjoinRoot.root fp) hc hf hr
  apply AdjoinRoot.mk_eq_zero.mp
  simpa only [map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero] using hp

end Certificates.DensePolynomial
end

section
namespace Certificates
open DensePolynomial

structure ExtensionSquareCertificate (R : Type*) where
  modulus : List R
  entries : Square3 (List R)
  roots : Square3 (List R)
  rootQuotients : Square3 (List R)
  inverses : Fin 9 → Fin 9 → List R
  inverseQuotients : Fin 9 → Fin 9 → List R
  powerSteps : List (PowStep R)

namespace ExtensionSquareCertificate
variable {R S : Type*} [CommRing R] [DecidableEq R]

def magicCheck (m : Square3 (List R)) : Bool :=
  eqCheck (add (add m.a m.b) m.c) (add (add m.d m.e) m.f) &&
  eqCheck (add (add m.a m.b) m.c) (add (add m.g m.h) m.i) &&
  eqCheck (add (add m.a m.b) m.c) (add (add m.a m.d) m.g) &&
  eqCheck (add (add m.a m.b) m.c) (add (add m.b m.e) m.h) &&
  eqCheck (add (add m.a m.b) m.c) (add (add m.c m.f) m.i) &&
  eqCheck (add (add m.a m.b) m.c) (add (add m.a m.e) m.i) &&
  eqCheck (add (add m.a m.b) m.c) (add (add m.c m.e) m.g)

def Valid (c : ExtensionSquareCertificate R) : Prop :=
  magicCheck c.entries = true ∧
  (∀ i : Fin 9, eqCheck (mul (c.roots.entries i) (c.roots.entries i))
    (add (c.entries.entries i) (mul c.modulus (c.rootQuotients.entries i))) = true) ∧
  (∀ i j : Fin 9, i ≠ j →
    eqCheck (mul (c.inverses i j) (sub (c.entries.entries i) (c.entries.entries j)))
      (add [1] (mul c.modulus (c.inverseQuotients i j))) = true) ∧
  checkPow c.modulus [1] c.powerSteps = true

instance (c : ExtensionSquareCertificate R) : Decidable c.Valid := by
  unfold Valid
  infer_instance

theorem valid_sound [CommRing S] [Nontrivial S] (h : R →+* S) (x : S)
    {c : ExtensionSquareCertificate R} (hc : c.Valid) (hf : eval h x c.modulus = 0) :
    IsMagicOfPowers 2 (c.entries.map (eval h x)) := by
  rcases hc with ⟨hm, hr, hd, _⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [magicCheck, Bool.and_eq_true] at hm
    rcases hm with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨by simpa only [eval_add, Square3.map] using eqCheck_sound h x h1,
      by simpa only [eval_add, Square3.map] using eqCheck_sound h x h2,
      by simpa only [eval_add, Square3.map] using eqCheck_sound h x h3,
      by simpa only [eval_add, Square3.map] using eqCheck_sound h x h4,
      by simpa only [eval_add, Square3.map] using eqCheck_sound h x h5,
      by simpa only [eval_add, Square3.map] using eqCheck_sound h x h6,
      by simpa only [eval_add, Square3.map] using eqCheck_sound h x h7⟩
  · intro i j hij
    by_contra hne
    have hi := eqCheck_sound h x (hd i j hne)
    simp only [Square3.map_entries] at hij
    simp [eval_mul, eval_sub, eval_add, eval, hf, hij] at hi
  · intro i
    refine ⟨eval h x (c.roots.entries i), ?_⟩
    have hi := eqCheck_sound h x (hr i)
    simpa [eval_mul, eval_add, hf, pow_two, Square3.map_entries] using hi

theorem exists_magic_of_card {p d : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F]
    {c : ExtensionSquareCertificate (ZMod p)} (hc : c.Valid)
    (hdegree : (poly c.modulus).degree ≠ 0)
    (hexponent : exponent 0 c.powerSteps = p ^ d)
    (hcard : Fintype.card F = p ^ d) :
    ∃ M : Square3 F, IsMagicOfPowers 2 M := by
  letI : CharP F p := charP_of_card_eq_prime_pow hcard
  letI : Algebra (ZMod p) F := (ZMod.castHom dvd_rfl F).toAlgebra
  let h : ZMod p →+* F := algebraMap (ZMod p) F
  have hdvd := dvd_X_pow_sub_X_of_check hc.2.2.2
  rw [hexponent, ← hcard] at hdvd
  have hsplit := FiniteField.splits_X_pow_card_sub_X (K := F) (p := p)
  have hnz : Polynomial.map h (Polynomial.X ^ Fintype.card F - Polynomial.X) ≠ 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
    exact FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card
  have hf := hsplit.of_dvd hnz (Polynomial.map_dvd h hdvd)
  have hd : (Polynomial.map h (poly c.modulus)).degree ≠ 0 := by
    rwa [Polynomial.degree_map_eq_of_injective h.injective]
  obtain ⟨x, hx⟩ := hf.exists_eval_eq_zero hd
  have hx' : eval h x c.modulus = 0 := by
    simpa only [Polynomial.eval_map, eval_poly] using hx
  exact ⟨_, valid_sound h x hc hx'⟩

end ExtensionSquareCertificate
end Certificates
end

section
namespace Certificates
open DensePolynomial Polynomial

local instance q3Extension343_prime : Fact (Nat.Prime 7) := ⟨by norm_num⟩

def q3Extension343 : ExtensionSquareCertificate (ZMod 7) where
  modulus := [2, 0, 0, 1]
  entries := ⟨[0, 4, 2], [3, 2], [0, 1, 5], [1, 4, 3], [1], [1, 3, 4], [2, 6, 2], [6, 5], [2, 3, 5]⟩
  roots := ⟨[3, 2, 2], [5, 1, 2], [1, 1, 2], [2, 3, 2], [1], [6, 2], [4, 0, 2], [4, 2, 3], [5, 4, 1]⟩
  rootQuotients := ⟨[1, 4], [4, 4], [4, 4], [5, 4], [], [], [0, 4], [5, 2], [1, 1]⟩
  inverses := ![![[], [3, 5, 3], [4, 4, 5], [4, 6, 3], [5, 5, 2], [5, 0, 4], [4, 3, 4], [2, 0, 3], [6, 6, 1]],
    ![[4, 2, 4], [], [3, 5, 1], [1, 0, 5], [3, 4, 3], [1, 1, 6], [2, 2, 5], [5, 2, 5], [2, 0, 3]],
    ![[3, 3, 2], [4, 2, 6], [], [5, 5, 2], [5, 0, 4], [6, 1, 4], [6, 0, 2], [2, 2, 5], [4, 3, 4]],
    ![[3, 1, 4], [6, 0, 2], [2, 2, 5], [], [3, 3, 2], [5, 5, 1], [6, 1, 4], [1, 1, 6], [5, 0, 4]],
    ![[2, 2, 5], [4, 3, 4], [2, 0, 3], [4, 4, 5], [], [3, 3, 2], [5, 0, 4], [3, 4, 3], [5, 5, 2]],
    ![[2, 0, 3], [6, 6, 1], [1, 6, 3], [2, 2, 6], [4, 4, 5], [], [5, 5, 2], [1, 0, 5], [4, 6, 3]],
    ![[3, 4, 3], [5, 5, 2], [1, 0, 5], [1, 6, 3], [2, 0, 3], [2, 2, 5], [], [3, 5, 1], [4, 4, 5]],
    ![[5, 0, 4], [2, 5, 2], [5, 5, 2], [6, 6, 1], [4, 3, 4], [6, 0, 2], [4, 2, 6], [], [3, 5, 3]],
    ![[1, 1, 6], [5, 0, 4], [3, 4, 3], [2, 0, 3], [2, 2, 5], [3, 1, 4], [3, 3, 2], [4, 2, 4], []]]
  inverseQuotients := ![![[], [2, 6], [3, 6], [1, 4], [4, 4], [4, 6], [6], [4, 6], [4, 4]],
    ![[2, 6], [], [4, 2], [4, 6], [6], [4, 4], [4, 4], [6], [4, 6]],
    ![[3, 6], [4, 2], [], [4, 4], [4, 6], [0, 4], [4, 6], [4, 4], [6]],
    ![[1, 4], [4, 6], [4, 4], [], [3, 6], [3, 6], [0, 4], [4, 4], [4, 6]],
    ![[4, 4], [6], [4, 6], [3, 6], [], [3, 6], [4, 6], [6], [4, 4]],
    ![[4, 6], [4, 4], [0, 4], [3, 6], [3, 6], [], [4, 4], [4, 6], [1, 4]],
    ![[6], [4, 4], [4, 6], [0, 4], [4, 6], [4, 4], [], [4, 2], [3, 6]],
    ![[4, 6], [6], [4, 4], [4, 4], [6], [4, 6], [4, 2], [], [2, 6]],
    ![[4, 4], [4, 6], [6], [4, 6], [4, 4], [1, 4], [3, 6], [2, 6], []]]
  powerSteps := [
    ⟨true, [0, 1], []⟩,
    ⟨false, [0, 0, 1], []⟩,
    ⟨true, [0, 0, 5], [0, 0, 1]⟩,
    ⟨false, [0, 6], [0, 4]⟩,
    ⟨true, [5], [1]⟩,
    ⟨false, [4], []⟩,
    ⟨true, [0, 2], []⟩,
    ⟨true, [6], [4]⟩,
    ⟨true, [0, 1], []⟩]

theorem q3Extension343_checked : q3Extension343.Valid := by
  decide +kernel

theorem q3Extension343_degree : (poly q3Extension343.modulus).degree ≠ 0 := by
  intro h
  have hz : (poly q3Extension343.modulus).coeff 3 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
  norm_num [q3Extension343, poly, DensePolynomial.eval, Polynomial.coeff_X_mul, Polynomial.coeff_one, Polynomial.coeff_natCast_ite] at hz

theorem not_squareParker_of_card_343 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 343) : ¬ IsParker F := by
  intro h
  exact h (ExtensionSquareCertificate.exists_magic_of_card (d := 3)
    q3Extension343_checked q3Extension343_degree (by decide +kernel) hcard)

end Certificates
end

section
namespace Certificates
open DensePolynomial Polynomial

local instance q3Extension1331_prime : Fact (Nat.Prime 11) := ⟨by norm_num⟩

def q3Extension1331 : ExtensionSquareCertificate (ZMod 11) where
  modulus := [4, 1, 0, 1]
  entries := ⟨[5, 2], [8, 5, 9], [1, 4, 2], [8, 2, 2], [1], [5, 9, 9], [1, 7, 9], [5, 6, 2], [8, 9]⟩
  roots := ⟨[10, 9, 3], [4, 4, 3], [8, 3, 4], [5, 9, 1], [1], [7, 3], [3, 9, 5], [7, 0, 2], [0, 10, 1]⟩
  rootQuotients := ⟨[10, 9], [2, 9], [2, 5], [7, 1], [], [], [2, 3], [0, 4], [9, 1]⟩
  inverses := ![![[], [5, 4, 4], [6, 7, 8], [1, 6, 9], [5, 9, 1], [5, 1, 7], [0, 5, 7], [6, 10, 4], [8, 10, 6]],
    ![[6, 7, 7], [], [2, 8, 5], [3, 5, 2], [0, 6, 4], [3, 1, 5], [6, 2, 10], [0, 3, 2], [6, 10, 4]],
    ![[5, 4, 3], [9, 3, 6], [], [5, 9, 1], [5, 1, 7], [7, 8, 4], [8, 6, 9], [6, 2, 10], [0, 5, 7]],
    ![[10, 5, 2], [8, 6, 9], [6, 2, 10], [], [5, 4, 3], [8, 2, 7], [7, 8, 4], [3, 1, 5], [5, 1, 7]],
    ![[6, 2, 10], [0, 5, 7], [6, 10, 4], [6, 7, 8], [], [5, 4, 3], [5, 1, 7], [0, 6, 4], [5, 9, 1]],
    ![[6, 10, 4], [8, 10, 6], [4, 3, 7], [3, 9, 4], [6, 7, 8], [], [5, 9, 1], [3, 5, 2], [1, 6, 9]],
    ![[0, 6, 4], [5, 9, 1], [3, 5, 2], [4, 3, 7], [6, 10, 4], [6, 2, 10], [], [2, 8, 5], [6, 7, 8]],
    ![[5, 1, 7], [0, 8, 9], [5, 9, 1], [8, 10, 6], [0, 5, 7], [8, 6, 9], [9, 3, 6], [], [5, 4, 4]],
    ![[3, 1, 5], [5, 1, 7], [0, 6, 4], [6, 10, 4], [6, 2, 10], [10, 5, 2], [5, 4, 3], [6, 7, 7], []]]
  inverseQuotients := ![![[], [7, 8], [3, 6], [10, 4], [2], [8, 3], [8, 3], [8, 3], [2]],
    ![[7, 8], [], [6, 2], [8, 3], [8, 3], [2], [2], [8, 3], [8, 3]],
    ![[3, 6], [6, 2], [], [2], [8, 3], [1, 5], [8, 3], [2], [8, 3]],
    ![[10, 4], [8, 3], [2], [], [3, 6], [3, 6], [1, 5], [2], [8, 3]],
    ![[2], [8, 3], [8, 3], [3, 6], [], [3, 6], [8, 3], [8, 3], [2]],
    ![[8, 3], [2], [1, 5], [3, 6], [3, 6], [], [2], [8, 3], [10, 4]],
    ![[8, 3], [2], [8, 3], [1, 5], [8, 3], [2], [], [6, 2], [3, 6]],
    ![[8, 3], [8, 3], [2], [2], [8, 3], [8, 3], [6, 2], [], [7, 8]],
    ![[2], [8, 3], [8, 3], [8, 3], [2], [10, 4], [3, 6], [7, 8], []]]
  powerSteps := [
    ⟨true, [0, 1], []⟩,
    ⟨false, [0, 0, 1], []⟩,
    ⟨true, [4, 1, 7], [10, 0, 1]⟩,
    ⟨false, [4, 7, 8], [3, 5]⟩,
    ⟨false, [8, 7, 5], [2, 9]⟩,
    ⟨true, [2, 10, 8], [5, 4, 3]⟩,
    ⟨true, [3, 0, 9], [2, 6, 9]⟩,
    ⟨false, [9, 6, 6], [0, 4]⟩,
    ⟨false, [2, 2, 9], [6, 3]⟩,
    ⟨true, [10], [3, 3, 4]⟩,
    ⟨true, [0, 1], []⟩]

theorem q3Extension1331_checked : q3Extension1331.Valid := by
  decide +kernel

theorem q3Extension1331_degree : (poly q3Extension1331.modulus).degree ≠ 0 := by
  intro h
  have hz : (poly q3Extension1331.modulus).coeff 3 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
  norm_num [q3Extension1331, poly, DensePolynomial.eval, Polynomial.coeff_X_mul, Polynomial.coeff_one, Polynomial.coeff_natCast_ite] at hz

theorem not_squareParker_of_card_1331 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 1331) : ¬ IsParker F := by
  intro h
  exact h (ExtensionSquareCertificate.exists_magic_of_card (d := 3)
    q3Extension1331_checked q3Extension1331_degree (by decide +kernel) hcard)

end Certificates
end

section
namespace Certificates
open DensePolynomial Polynomial

local instance q3Extension2187_prime : Fact (Nat.Prime 3) := ⟨by norm_num⟩

def q3Extension2187 : ExtensionSquareCertificate (ZMod 3) where
  modulus := [2, 0, 1, 0, 0, 0, 0, 1]
  entries := ⟨[1, 1], [1, 2, 0, 0, 0, 2], [1, 0, 0, 0, 0, 1], [1, 2, 0, 0, 0, 1], [1], [1, 1, 0, 0, 0, 2], [1, 0, 0, 0, 0, 2], [1, 1, 0, 0, 0, 1], [1, 2]⟩
  roots := ⟨[1, 2, 2, 1, 2, 2, 1], [2, 0, 0, 2, 1, 1, 1], [0, 1, 0, 0, 0, 0, 1], [2, 2, 1, 1, 2, 1], [1], [0, 2, 1, 2, 1], [1, 0, 1, 0, 1, 2, 1], [0, 1, 0, 0, 2, 0, 1], [0, 1, 2, 1, 0, 1]⟩
  rootQuotients := ⟨[0, 0, 1, 2, 1, 1], [0, 2, 0, 0, 2, 1], [1, 0, 0, 0, 0, 1], [0, 0, 1, 1], [], [1, 1], [0, 0, 1, 0, 1, 1], [1, 1, 0, 1, 0, 1], [1, 2, 0, 1]⟩
  inverses := ![![[], [0, 0, 2, 0, 1, 2, 1], [0, 0, 1, 0, 2, 1, 2], [1, 0, 2, 2, 2], [0, 1, 0, 0, 0, 0, 1], [0, 1, 1, 0, 1, 0, 1], [2, 0, 1, 1, 1], [0, 2, 2, 0, 2, 0, 2], [0, 2, 0, 0, 0, 0, 2]],
    ![[0, 0, 1, 0, 2, 1, 2], [], [0, 0, 2, 0, 1, 2, 1], [0, 1, 1, 0, 1, 0, 1], [1, 0, 2, 2, 2], [0, 1, 0, 0, 0, 0, 1], [0, 2, 0, 0, 0, 0, 2], [2, 0, 1, 1, 1], [0, 2, 2, 0, 2, 0, 2]],
    ![[0, 0, 2, 0, 1, 2, 1], [0, 0, 1, 0, 2, 1, 2], [], [0, 1, 0, 0, 0, 0, 1], [0, 1, 1, 0, 1, 0, 1], [1, 0, 2, 2, 2], [0, 2, 2, 0, 2, 0, 2], [0, 2, 0, 0, 0, 0, 2], [2, 0, 1, 1, 1]],
    ![[2, 0, 1, 1, 1], [0, 2, 2, 0, 2, 0, 2], [0, 2, 0, 0, 0, 0, 2], [], [0, 0, 2, 0, 1, 2, 1], [0, 0, 1, 0, 2, 1, 2], [1, 0, 2, 2, 2], [0, 1, 0, 0, 0, 0, 1], [0, 1, 1, 0, 1, 0, 1]],
    ![[0, 2, 0, 0, 0, 0, 2], [2, 0, 1, 1, 1], [0, 2, 2, 0, 2, 0, 2], [0, 0, 1, 0, 2, 1, 2], [], [0, 0, 2, 0, 1, 2, 1], [0, 1, 1, 0, 1, 0, 1], [1, 0, 2, 2, 2], [0, 1, 0, 0, 0, 0, 1]],
    ![[0, 2, 2, 0, 2, 0, 2], [0, 2, 0, 0, 0, 0, 2], [2, 0, 1, 1, 1], [0, 0, 2, 0, 1, 2, 1], [0, 0, 1, 0, 2, 1, 2], [], [0, 1, 0, 0, 0, 0, 1], [0, 1, 1, 0, 1, 0, 1], [1, 0, 2, 2, 2]],
    ![[1, 0, 2, 2, 2], [0, 1, 0, 0, 0, 0, 1], [0, 1, 1, 0, 1, 0, 1], [2, 0, 1, 1, 1], [0, 2, 2, 0, 2, 0, 2], [0, 2, 0, 0, 0, 0, 2], [], [0, 0, 2, 0, 1, 2, 1], [0, 0, 1, 0, 2, 1, 2]],
    ![[0, 1, 1, 0, 1, 0, 1], [1, 0, 2, 2, 2], [0, 1, 0, 0, 0, 0, 1], [0, 2, 0, 0, 0, 0, 2], [2, 0, 1, 1, 1], [0, 2, 2, 0, 2, 0, 2], [0, 0, 1, 0, 2, 1, 2], [], [0, 0, 2, 0, 1, 2, 1]],
    ![[0, 1, 0, 0, 0, 0, 1], [0, 1, 1, 0, 1, 0, 1], [1, 0, 2, 2, 2], [0, 2, 2, 0, 2, 0, 2], [0, 2, 0, 0, 0, 0, 2], [2, 0, 1, 1, 1], [0, 0, 2, 0, 1, 2, 1], [0, 0, 1, 0, 2, 1, 2], []]]
  inverseQuotients := ![![[], [1, 0, 1, 2, 1], [1, 0, 1, 2, 1], [1, 1, 1], [1], [1, 0, 1, 0, 1], [1, 1, 1], [1, 0, 1, 0, 1], [1]],
    ![[1, 0, 1, 2, 1], [], [1, 0, 1, 2, 1], [1, 0, 1, 0, 1], [1, 1, 1], [1], [1], [1, 1, 1], [1, 0, 1, 0, 1]],
    ![[1, 0, 1, 2, 1], [1, 0, 1, 2, 1], [], [1], [1, 0, 1, 0, 1], [1, 1, 1], [1, 0, 1, 0, 1], [1], [1, 1, 1]],
    ![[1, 1, 1], [1, 0, 1, 0, 1], [1], [], [1, 0, 1, 2, 1], [1, 0, 1, 2, 1], [1, 1, 1], [1], [1, 0, 1, 0, 1]],
    ![[1], [1, 1, 1], [1, 0, 1, 0, 1], [1, 0, 1, 2, 1], [], [1, 0, 1, 2, 1], [1, 0, 1, 0, 1], [1, 1, 1], [1]],
    ![[1, 0, 1, 0, 1], [1], [1, 1, 1], [1, 0, 1, 2, 1], [1, 0, 1, 2, 1], [], [1], [1, 0, 1, 0, 1], [1, 1, 1]],
    ![[1, 1, 1], [1], [1, 0, 1, 0, 1], [1, 1, 1], [1, 0, 1, 0, 1], [1], [], [1, 0, 1, 2, 1], [1, 0, 1, 2, 1]],
    ![[1, 0, 1, 0, 1], [1, 1, 1], [1], [1], [1, 1, 1], [1, 0, 1, 0, 1], [1, 0, 1, 2, 1], [], [1, 0, 1, 2, 1]],
    ![[1], [1, 0, 1, 0, 1], [1, 1, 1], [1, 0, 1, 0, 1], [1], [1, 1, 1], [1, 0, 1, 2, 1], [1, 0, 1, 2, 1], []]]
  powerSteps := [
    ⟨true, [0, 1], []⟩,
    ⟨false, [0, 0, 1], []⟩,
    ⟨false, [0, 0, 0, 0, 1], []⟩,
    ⟨false, [0, 1, 0, 2], [0, 1]⟩,
    ⟨true, [1, 0, 2, 1, 0, 1], [1]⟩,
    ⟨false, [2, 2, 0, 1, 1, 2, 1], [1, 2, 0, 1]⟩,
    ⟨false, [0, 1, 2, 2, 0, 1], [2, 2, 0, 0, 1, 1]⟩,
    ⟨false, [1, 1, 0, 1, 2, 1], [1, 1, 0, 1]⟩,
    ⟨true, [0, 2, 2, 1, 0, 2, 2], [0, 1, 0, 1, 1]⟩,
    ⟨false, [0, 0, 2, 0, 0, 1, 1], [0, 0, 1, 1, 2, 1]⟩,
    ⟨true, [1], [1, 0, 1, 0, 1, 2, 1]⟩,
    ⟨true, [0, 1], []⟩]

theorem q3Extension2187_checked : q3Extension2187.Valid := by
  decide +kernel

theorem q3Extension2187_degree : (poly q3Extension2187.modulus).degree ≠ 0 := by
  intro h
  have hz : (poly q3Extension2187.modulus).coeff 7 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
  norm_num [q3Extension2187, poly, DensePolynomial.eval, Polynomial.coeff_X_mul, Polynomial.coeff_one, Polynomial.coeff_natCast_ite] at hz

theorem not_squareParker_of_card_2187 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2187) : ¬ IsParker F := by
  intro h
  exact h (ExtensionSquareCertificate.exists_magic_of_card (d := 7)
    q3Extension2187_checked q3Extension2187_degree (by decide +kernel) hcard)

end Certificates
end

section
namespace Certificates
open DensePolynomial Polynomial

local instance q3Extension6859_prime : Fact (Nat.Prime 19) := ⟨by norm_num⟩

def q3Extension6859 : ExtensionSquareCertificate (ZMod 19) where
  modulus := [2, 0, 0, 1]
  entries := ⟨[17, 1], [13, 15], [11, 3], [14, 2], [1], [7, 17], [10, 16], [8, 4], [4, 18]⟩
  roots := ⟨[14, 1, 2], [7, 4, 7], [17, 15, 4], [14, 18, 2], [1], [15, 8, 8], [15, 10, 3], [3, 3, 8], [6, 8, 1]⟩
  rootQuotients := ⟨[4, 4], [18, 11], [6, 16], [15, 4], [], [14, 7], [3, 9], [10, 7], [16, 1]⟩
  inverses := ![![[], [4, 14, 11], [9, 3, 1], [18, 6, 2], [1, 13, 17], [13, 17, 12], [5, 8, 9], [6, 2, 7], [10, 16, 18]],
    ![[15, 5, 8], [], [8, 9, 3], [3, 1, 13], [14, 11, 10], [9, 3, 1], [18, 6, 2], [7, 15, 5], [6, 2, 7]],
    ![[10, 16, 18], [11, 10, 16], [], [1, 13, 17], [13, 17, 12], [4, 14, 11], [16, 18, 6], [18, 6, 2], [5, 8, 9]],
    ![[1, 13, 17], [16, 18, 6], [18, 6, 2], [], [10, 16, 18], [5, 8, 9], [4, 14, 11], [9, 3, 1], [13, 17, 12]],
    ![[18, 6, 2], [5, 8, 9], [6, 2, 7], [9, 3, 1], [], [10, 16, 18], [13, 17, 12], [14, 11, 10], [1, 13, 17]],
    ![[6, 2, 7], [10, 16, 18], [15, 5, 8], [14, 11, 10], [9, 3, 1], [], [1, 13, 17], [3, 1, 13], [18, 6, 2]],
    ![[14, 11, 10], [1, 13, 17], [3, 1, 13], [15, 5, 8], [6, 2, 7], [18, 6, 2], [], [8, 9, 3], [9, 3, 1]],
    ![[13, 17, 12], [12, 4, 14], [1, 13, 17], [10, 16, 18], [5, 8, 9], [16, 18, 6], [11, 10, 16], [], [4, 14, 11]],
    ![[9, 3, 1], [13, 17, 12], [14, 11, 10], [6, 2, 7], [18, 6, 2], [1, 13, 17], [10, 16, 18], [15, 5, 8], []]]
  inverseQuotients := ![![[], [17], [17], [17], [17], [17], [17], [17], [17]],
    ![[17], [], [17], [17], [17], [17], [17], [17], [17]],
    ![[17], [17], [], [17], [17], [17], [17], [17], [17]],
    ![[17], [17], [17], [], [17], [17], [17], [17], [17]],
    ![[17], [17], [17], [17], [], [17], [17], [17], [17]],
    ![[17], [17], [17], [17], [17], [], [17], [17], [17]],
    ![[17], [17], [17], [17], [17], [17], [], [17], [17]],
    ![[17], [17], [17], [17], [17], [17], [17], [], [17]],
    ![[17], [17], [17], [17], [17], [17], [17], [17], []]]
  powerSteps := [
    ⟨true, [0, 1], []⟩,
    ⟨true, [17], [1]⟩,
    ⟨false, [4], []⟩,
    ⟨true, [0, 16], []⟩,
    ⟨false, [0, 0, 9], []⟩,
    ⟨true, [0, 0, 9], [0, 0, 5]⟩,
    ⟨true, [0, 0, 9], [0, 0, 5]⟩,
    ⟨false, [0, 9], [0, 5]⟩,
    ⟨false, [0, 0, 5], []⟩,
    ⟨true, [0, 0, 7], [0, 0, 6]⟩,
    ⟨false, [0, 16], [0, 11]⟩,
    ⟨true, [1], [9]⟩,
    ⟨true, [0, 1], []⟩]

theorem q3Extension6859_checked : q3Extension6859.Valid := by
  decide +kernel

theorem q3Extension6859_degree : (poly q3Extension6859.modulus).degree ≠ 0 := by
  intro h
  have hz : (poly q3Extension6859.modulus).coeff 3 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
  norm_num [q3Extension6859, poly, DensePolynomial.eval, Polynomial.coeff_X_mul, Polynomial.coeff_one, Polynomial.coeff_natCast_ite] at hz

theorem not_squareParker_of_card_6859 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 6859) : ¬ IsParker F := by
  intro h
  exact h (ExtensionSquareCertificate.exists_magic_of_card (d := 3)
    q3Extension6859_checked q3Extension6859_degree (by decide +kernel) hcard)

end Certificates
end

section
namespace Certificates
open DensePolynomial Polynomial

local instance q3Extension12167_prime : Fact (Nat.Prime 23) := ⟨by norm_num⟩

def q3Extension12167 : ExtensionSquareCertificate (ZMod 23) where
  modulus := [3, 1, 0, 1]
  entries := ⟨[14, 10, 1], [18, 6, 19], [17, 7, 3], [4, 20, 2], [1], [21, 3, 21], [8, 16, 20], [7, 17, 4], [11, 13, 22]⟩
  roots := ⟨[9, 5, 3], [9, 19, 6], [7, 18, 2], [2, 5], [1], [2, 8, 3], [22, 2, 9], [7, 5, 6], [12, 12, 6]⟩
  rootQuotients := ⟨[7, 9], [21, 13], [3, 4], [], [], [2, 9], [13, 12], [14, 13], [6, 13]⟩
  inverses := ![![[], [11, 7, 22], [7, 17, 14], [14, 11, 5], [9, 12, 18], [3, 4, 6], [8, 3, 16], [20, 19, 17], [16, 6, 9]],
    ![[12, 16, 1], [], [2, 18, 4], [10, 21, 20], [15, 20, 7], [7, 17, 14], [14, 11, 5], [19, 10, 15], [20, 19, 17]],
    ![[16, 6, 9], [21, 5, 19], [], [9, 12, 18], [3, 4, 6], [11, 7, 22], [13, 2, 3], [14, 11, 5], [8, 3, 16]],
    ![[9, 12, 18], [13, 2, 3], [14, 11, 5], [], [16, 6, 9], [8, 3, 16], [11, 7, 22], [7, 17, 14], [3, 4, 6]],
    ![[14, 11, 5], [8, 3, 16], [20, 19, 17], [7, 17, 14], [], [16, 6, 9], [3, 4, 6], [15, 20, 7], [9, 12, 18]],
    ![[20, 19, 17], [16, 6, 9], [12, 16, 1], [15, 20, 7], [7, 17, 14], [], [9, 12, 18], [10, 21, 20], [14, 11, 5]],
    ![[15, 20, 7], [9, 12, 18], [10, 21, 20], [12, 16, 1], [20, 19, 17], [14, 11, 5], [], [2, 18, 4], [7, 17, 14]],
    ![[3, 4, 6], [4, 13, 8], [9, 12, 18], [16, 6, 9], [8, 3, 16], [13, 2, 3], [21, 5, 19], [], [11, 7, 22]],
    ![[7, 17, 14], [3, 4, 6], [15, 20, 7], [20, 19, 17], [14, 11, 5], [9, 12, 18], [16, 6, 9], [12, 16, 1], []]]
  inverseQuotients := ![![[], [8, 18], [8, 18], [8, 18], [8, 18], [8, 18], [8, 18], [8, 18], [8, 18]],
    ![[8, 18], [], [8, 18], [8, 18], [8, 18], [8, 18], [8, 18], [8, 18], [8, 18]],
    ![[8, 18], [8, 18], [], [8, 18], [8, 18], [8, 18], [8, 18], [8, 18], [8, 18]],
    ![[8, 18], [8, 18], [8, 18], [], [8, 18], [8, 18], [8, 18], [8, 18], [8, 18]],
    ![[8, 18], [8, 18], [8, 18], [8, 18], [], [8, 18], [8, 18], [8, 18], [8, 18]],
    ![[8, 18], [8, 18], [8, 18], [8, 18], [8, 18], [], [8, 18], [8, 18], [8, 18]],
    ![[8, 18], [8, 18], [8, 18], [8, 18], [8, 18], [8, 18], [], [8, 18], [8, 18]],
    ![[8, 18], [8, 18], [8, 18], [8, 18], [8, 18], [8, 18], [8, 18], [], [8, 18]],
    ![[8, 18], [8, 18], [8, 18], [8, 18], [8, 18], [8, 18], [8, 18], [8, 18], []]]
  powerSteps := [
    ⟨true, [0, 1], []⟩,
    ⟨false, [0, 0, 1], []⟩,
    ⟨true, [3, 1, 20], [22, 0, 1]⟩,
    ⟨true, [9, 7, 8], [20, 17, 9]⟩,
    ⟨true, [4, 7, 6], [14, 20, 18]⟩,
    ⟨true, [1, 2, 2], [15, 15, 13]⟩,
    ⟨true, [11, 19, 7], [4, 8, 4]⟩,
    ⟨false, [13, 5, 6], [13, 3]⟩,
    ⟨false, [12, 8, 7], [14, 13]⟩,
    ⟨false, [15, 2, 22], [20, 3]⟩,
    ⟨false, [7, 15, 19], [19, 1]⟩,
    ⟨true, [1, 3, 6], [15, 18, 16]⟩,
    ⟨true, [22], [8, 13, 13]⟩,
    ⟨true, [0, 1], []⟩]

theorem q3Extension12167_checked : q3Extension12167.Valid := by
  decide +kernel

theorem q3Extension12167_degree : (poly q3Extension12167.modulus).degree ≠ 0 := by
  intro h
  have hz : (poly q3Extension12167.modulus).coeff 3 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
  norm_num [q3Extension12167, poly, DensePolynomial.eval, Polynomial.coeff_X_mul, Polynomial.coeff_one, Polynomial.coeff_natCast_ite] at hz

theorem not_squareParker_of_card_12167 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 12167) : ¬ IsParker F := by
  intro h
  exact h (ExtensionSquareCertificate.exists_magic_of_card (d := 3)
    q3Extension12167_checked q3Extension12167_degree (by decide +kernel) hcard)

end Certificates
end

section
namespace Certificates
open DensePolynomial Polynomial

local instance q3Extension16807_prime : Fact (Nat.Prime 7) := ⟨by norm_num⟩

def q3Extension16807 : ExtensionSquareCertificate (ZMod 7) where
  modulus := [3, 1, 0, 0, 0, 1]
  entries := ⟨[2, 1, 1], [0, 5, 5, 6], [1, 1, 1, 1], [0, 0, 0, 1], [1], [2, 0, 0, 6], [1, 6, 6, 6], [2, 2, 2, 1], [0, 6, 6]⟩
  roots := ⟨[4, 1], [4, 4, 0, 6, 3], [2, 3, 1, 5, 2], [5, 1, 1, 2, 1], [1], [0, 1, 2, 0, 2], [0, 1, 1, 0, 1], [5, 4, 0, 0, 3], [4, 0, 4, 3, 2]⟩
  rootQuotients := ⟨[], [3, 1, 1, 2], [1, 1, 6, 4], [6, 6, 4, 1], [], [4, 1, 0, 4], [2, 2, 0, 1], [3, 0, 0, 2], [3, 4, 5, 4]⟩
  inverses := ![![[], [6, 2, 1, 1, 3], [4, 2, 6, 2, 2], [6, 1, 6, 1, 4], [3, 0, 4, 3], [6, 4, 3, 0, 6], [5, 5, 6, 4, 3], [1, 3, 4, 0, 1], [5, 0, 2, 5]],
    ![[1, 5, 6, 6, 4], [], [3, 3, 4, 3, 1], [4, 5, 2, 0, 4], [2, 2, 1, 3, 4], [2, 0, 5, 2], [4, 0, 3, 4], [1, 1, 4, 5, 2], [1, 3, 4, 0, 1]],
    ![[3, 5, 1, 5, 5], [4, 4, 3, 4, 6], [], [3, 0, 4, 3], [6, 4, 3, 0, 6], [4, 1, 5], [3, 2, 5, 0, 3], [4, 0, 3, 4], [5, 5, 6, 4, 3]],
    ![[1, 6, 1, 6, 3], [3, 2, 5, 0, 3], [4, 0, 3, 4], [], [3, 5, 1, 5, 5], [5, 6, 4, 6, 6], [4, 1, 5], [2, 0, 5, 2], [6, 4, 3, 0, 6]],
    ![[4, 0, 3, 4], [5, 5, 6, 4, 3], [1, 3, 4, 0, 1], [4, 2, 6, 2, 2], [], [3, 5, 1, 5, 5], [6, 4, 3, 0, 6], [2, 2, 1, 3, 4], [3, 0, 4, 3]],
    ![[1, 3, 4, 0, 1], [5, 0, 2, 5], [3, 6, 2], [2, 1, 3, 1, 1], [4, 2, 6, 2, 2], [], [3, 0, 4, 3], [4, 5, 2, 0, 4], [6, 1, 6, 1, 4]],
    ![[2, 2, 1, 3, 4], [3, 0, 4, 3], [4, 5, 2, 0, 4], [3, 6, 2], [1, 3, 4, 0, 1], [4, 0, 3, 4], [], [3, 3, 4, 3, 1], [4, 2, 6, 2, 2]],
    ![[6, 4, 3, 0, 6], [6, 6, 3, 2, 5], [3, 0, 4, 3], [5, 0, 2, 5], [5, 5, 6, 4, 3], [3, 2, 5, 0, 3], [4, 4, 3, 4, 6], [], [6, 2, 1, 1, 3]],
    ![[2, 0, 5, 2], [6, 4, 3, 0, 6], [2, 2, 1, 3, 4], [1, 3, 4, 0, 1], [4, 0, 3, 4], [1, 6, 1, 6, 3], [3, 5, 1, 5, 5], [1, 5, 6, 6, 4], []]]
  inverseQuotients := ![![[], [6, 3, 3], [1, 5, 5], [6, 3, 3], [3], [2, 6, 6], [6, 3, 3], [2, 6, 6], [3]],
    ![[6, 3, 3], [], [1, 5, 5], [2, 6, 6], [6, 3, 3], [3], [3], [6, 3, 3], [2, 6, 6]],
    ![[1, 5, 5], [1, 5, 5], [], [3], [2, 6, 6], [3], [2, 6, 6], [3], [6, 3, 3]],
    ![[6, 3, 3], [2, 6, 6], [3], [], [1, 5, 5], [1, 5, 5], [3], [3], [2, 6, 6]],
    ![[3], [6, 3, 3], [2, 6, 6], [1, 5, 5], [], [1, 5, 5], [2, 6, 6], [6, 3, 3], [3]],
    ![[2, 6, 6], [3], [3], [1, 5, 5], [1, 5, 5], [], [3], [2, 6, 6], [6, 3, 3]],
    ![[6, 3, 3], [3], [2, 6, 6], [3], [2, 6, 6], [3], [], [1, 5, 5], [1, 5, 5]],
    ![[2, 6, 6], [6, 3, 3], [3], [3], [6, 3, 3], [2, 6, 6], [1, 5, 5], [], [6, 3, 3]],
    ![[3], [2, 6, 6], [6, 3, 3], [2, 6, 6], [3], [6, 3, 3], [1, 5, 5], [6, 3, 3], []]]
  powerSteps := [
    ⟨true, [0, 1], []⟩,
    ⟨false, [0, 0, 1], []⟩,
    ⟨false, [0, 0, 0, 0, 1], []⟩,
    ⟨false, [0, 0, 0, 4, 6], [0, 0, 0, 1]⟩,
    ⟨false, [0, 1, 1, 5, 6], [0, 2, 6, 1]⟩,
    ⟨false, [4, 0, 1, 2, 3], [1, 2, 4, 1]⟩,
    ⟨true, [1, 2, 1, 4, 5], [2, 4, 3, 5, 2]⟩,
    ⟨true, [1, 6, 3, 0, 2], [2, 0, 5, 5, 4]⟩,
    ⟨false, [6, 1, 2, 3, 2], [3, 5, 0, 4]⟩,
    ⟨true, [1, 0, 1, 0, 2], [2, 2, 3, 5, 4]⟩,
    ⟨false, [1, 2, 5, 2, 1], [0, 4, 0, 4]⟩,
    ⟨false, [6, 1, 2, 3, 6], [3, 0, 4, 1]⟩,
    ⟨true, [2, 2, 1, 3, 1], [4, 3, 5, 1, 1]⟩,
    ⟨true, [1], [2, 3, 4, 6, 1]⟩,
    ⟨true, [0, 1], []⟩]

theorem q3Extension16807_checked : q3Extension16807.Valid := by
  decide +kernel

theorem q3Extension16807_degree : (poly q3Extension16807.modulus).degree ≠ 0 := by
  intro h
  have hz : (poly q3Extension16807.modulus).coeff 5 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
  norm_num [q3Extension16807, poly, DensePolynomial.eval, Polynomial.coeff_X_mul, Polynomial.coeff_one, Polynomial.coeff_natCast_ite] at hz

theorem not_squareParker_of_card_16807 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 16807) : ¬ IsParker F := by
  intro h
  exact h (ExtensionSquareCertificate.exists_magic_of_card (d := 5)
    q3Extension16807_checked q3Extension16807_degree (by decide +kernel) hcard)

end Certificates
end

section
namespace Certificates
open DensePolynomial Polynomial

local instance q3Extension19683_prime : Fact (Nat.Prime 3) := ⟨by norm_num⟩

def q3Extension19683 : ExtensionSquareCertificate (ZMod 3) where
  modulus := [1, 0, 1, 2, 0, 0, 0, 0, 0, 1]
  entries := ⟨[1, 1, 1, 0, 0, 1], [1, 2, 1, 2, 0, 2, 2], [1, 0, 1, 1, 0, 0, 1], [1, 2, 0, 1, 0, 2, 1], [1], [1, 1, 0, 2, 0, 1, 2], [1, 0, 2, 2, 0, 0, 2], [1, 1, 2, 1, 0, 1, 1], [1, 2, 2, 0, 0, 2]⟩
  roots := ⟨[1, 0, 2, 1, 0, 1, 2, 1, 1], [1, 1, 0, 2, 2, 1, 1, 0, 1], [0, 1, 2, 2, 1, 2, 0, 0, 1], [1, 1, 1, 1], [1], [0, 0, 2, 2, 2, 0, 1, 1], [1, 0, 1, 0, 0, 0, 2, 1, 1], [2, 1, 2, 2, 1, 1, 0, 0, 1], [0, 2, 2, 1, 1, 1]⟩
  rootQuotients := ⟨[0, 2, 0, 0, 0, 2, 2, 1], [0, 0, 0, 2, 2, 2, 0, 1], [2, 0, 1, 2, 1, 0, 0, 1], [], [], [2, 2, 1, 1, 2, 1], [0, 0, 0, 1, 1, 2, 2, 1], [0, 0, 1, 2, 2, 0, 0, 1], [2, 1]⟩
  inverses := ![![[], [2, 1, 2, 0, 1, 0, 1, 0, 1], [1, 2, 1, 0, 2, 0, 2, 0, 2], [2, 0, 1, 0, 1, 1, 0, 2, 2], [0, 1, 1, 0, 2, 1, 2, 1, 2], [1, 1, 0, 2, 1, 2, 1, 2], [1, 0, 2, 0, 2, 2, 0, 1, 1], [2, 2, 0, 1, 2, 1, 2, 1], [0, 2, 2, 0, 1, 2, 1, 2, 1]],
    ![[1, 2, 1, 0, 2, 0, 2, 0, 2], [], [2, 1, 2, 0, 1, 0, 1, 0, 1], [1, 1, 0, 2, 1, 2, 1, 2], [2, 0, 1, 0, 1, 1, 0, 2, 2], [0, 1, 1, 0, 2, 1, 2, 1, 2], [0, 2, 2, 0, 1, 2, 1, 2, 1], [1, 0, 2, 0, 2, 2, 0, 1, 1], [2, 2, 0, 1, 2, 1, 2, 1]],
    ![[2, 1, 2, 0, 1, 0, 1, 0, 1], [1, 2, 1, 0, 2, 0, 2, 0, 2], [], [0, 1, 1, 0, 2, 1, 2, 1, 2], [1, 1, 0, 2, 1, 2, 1, 2], [2, 0, 1, 0, 1, 1, 0, 2, 2], [2, 2, 0, 1, 2, 1, 2, 1], [0, 2, 2, 0, 1, 2, 1, 2, 1], [1, 0, 2, 0, 2, 2, 0, 1, 1]],
    ![[1, 0, 2, 0, 2, 2, 0, 1, 1], [2, 2, 0, 1, 2, 1, 2, 1], [0, 2, 2, 0, 1, 2, 1, 2, 1], [], [2, 1, 2, 0, 1, 0, 1, 0, 1], [1, 2, 1, 0, 2, 0, 2, 0, 2], [2, 0, 1, 0, 1, 1, 0, 2, 2], [0, 1, 1, 0, 2, 1, 2, 1, 2], [1, 1, 0, 2, 1, 2, 1, 2]],
    ![[0, 2, 2, 0, 1, 2, 1, 2, 1], [1, 0, 2, 0, 2, 2, 0, 1, 1], [2, 2, 0, 1, 2, 1, 2, 1], [1, 2, 1, 0, 2, 0, 2, 0, 2], [], [2, 1, 2, 0, 1, 0, 1, 0, 1], [1, 1, 0, 2, 1, 2, 1, 2], [2, 0, 1, 0, 1, 1, 0, 2, 2], [0, 1, 1, 0, 2, 1, 2, 1, 2]],
    ![[2, 2, 0, 1, 2, 1, 2, 1], [0, 2, 2, 0, 1, 2, 1, 2, 1], [1, 0, 2, 0, 2, 2, 0, 1, 1], [2, 1, 2, 0, 1, 0, 1, 0, 1], [1, 2, 1, 0, 2, 0, 2, 0, 2], [], [0, 1, 1, 0, 2, 1, 2, 1, 2], [1, 1, 0, 2, 1, 2, 1, 2], [2, 0, 1, 0, 1, 1, 0, 2, 2]],
    ![[2, 0, 1, 0, 1, 1, 0, 2, 2], [0, 1, 1, 0, 2, 1, 2, 1, 2], [1, 1, 0, 2, 1, 2, 1, 2], [1, 0, 2, 0, 2, 2, 0, 1, 1], [2, 2, 0, 1, 2, 1, 2, 1], [0, 2, 2, 0, 1, 2, 1, 2, 1], [], [2, 1, 2, 0, 1, 0, 1, 0, 1], [1, 2, 1, 0, 2, 0, 2, 0, 2]],
    ![[1, 1, 0, 2, 1, 2, 1, 2], [2, 0, 1, 0, 1, 1, 0, 2, 2], [0, 1, 1, 0, 2, 1, 2, 1, 2], [0, 2, 2, 0, 1, 2, 1, 2, 1], [1, 0, 2, 0, 2, 2, 0, 1, 1], [2, 2, 0, 1, 2, 1, 2, 1], [1, 2, 1, 0, 2, 0, 2, 0, 2], [], [2, 1, 2, 0, 1, 0, 1, 0, 1]],
    ![[0, 1, 1, 0, 2, 1, 2, 1, 2], [1, 1, 0, 2, 1, 2, 1, 2], [2, 0, 1, 0, 1, 1, 0, 2, 2], [2, 2, 0, 1, 2, 1, 2, 1], [0, 2, 2, 0, 1, 2, 1, 2, 1], [1, 0, 2, 0, 2, 2, 0, 1, 1], [2, 1, 2, 0, 1, 0, 1, 0, 1], [1, 2, 1, 0, 2, 0, 2, 0, 2], []]]
  inverseQuotients := ![![[], [2, 1, 0, 1, 2, 1], [2, 1, 0, 1, 2, 1], [2, 1, 0, 1, 2, 1], [2, 0, 2, 1, 2], [2, 0, 2, 1, 2], [2, 1, 0, 1, 2, 1], [2, 0, 2, 1, 2], [2, 0, 2, 1, 2]],
    ![[2, 1, 0, 1, 2, 1], [], [2, 1, 0, 1, 2, 1], [2, 0, 2, 1, 2], [2, 1, 0, 1, 2, 1], [2, 0, 2, 1, 2], [2, 0, 2, 1, 2], [2, 1, 0, 1, 2, 1], [2, 0, 2, 1, 2]],
    ![[2, 1, 0, 1, 2, 1], [2, 1, 0, 1, 2, 1], [], [2, 0, 2, 1, 2], [2, 0, 2, 1, 2], [2, 1, 0, 1, 2, 1], [2, 0, 2, 1, 2], [2, 0, 2, 1, 2], [2, 1, 0, 1, 2, 1]],
    ![[2, 1, 0, 1, 2, 1], [2, 0, 2, 1, 2], [2, 0, 2, 1, 2], [], [2, 1, 0, 1, 2, 1], [2, 1, 0, 1, 2, 1], [2, 1, 0, 1, 2, 1], [2, 0, 2, 1, 2], [2, 0, 2, 1, 2]],
    ![[2, 0, 2, 1, 2], [2, 1, 0, 1, 2, 1], [2, 0, 2, 1, 2], [2, 1, 0, 1, 2, 1], [], [2, 1, 0, 1, 2, 1], [2, 0, 2, 1, 2], [2, 1, 0, 1, 2, 1], [2, 0, 2, 1, 2]],
    ![[2, 0, 2, 1, 2], [2, 0, 2, 1, 2], [2, 1, 0, 1, 2, 1], [2, 1, 0, 1, 2, 1], [2, 1, 0, 1, 2, 1], [], [2, 0, 2, 1, 2], [2, 0, 2, 1, 2], [2, 1, 0, 1, 2, 1]],
    ![[2, 1, 0, 1, 2, 1], [2, 0, 2, 1, 2], [2, 0, 2, 1, 2], [2, 1, 0, 1, 2, 1], [2, 0, 2, 1, 2], [2, 0, 2, 1, 2], [], [2, 1, 0, 1, 2, 1], [2, 1, 0, 1, 2, 1]],
    ![[2, 0, 2, 1, 2], [2, 1, 0, 1, 2, 1], [2, 0, 2, 1, 2], [2, 0, 2, 1, 2], [2, 1, 0, 1, 2, 1], [2, 0, 2, 1, 2], [2, 1, 0, 1, 2, 1], [], [2, 1, 0, 1, 2, 1]],
    ![[2, 0, 2, 1, 2], [2, 0, 2, 1, 2], [2, 1, 0, 1, 2, 1], [2, 0, 2, 1, 2], [2, 0, 2, 1, 2], [2, 1, 0, 1, 2, 1], [2, 1, 0, 1, 2, 1], [2, 1, 0, 1, 2, 1], []]]
  powerSteps := [
    ⟨true, [0, 1], []⟩,
    ⟨false, [0, 0, 1], []⟩,
    ⟨false, [0, 0, 0, 0, 1], []⟩,
    ⟨true, [2, 0, 2, 1], [1]⟩,
    ⟨true, [0, 1, 0, 2, 1, 1, 1, 1], []⟩,
    ⟨false, [0, 2, 0, 2, 2, 2, 1, 1, 2], [0, 1, 1, 0, 2, 1]⟩,
    ⟨false, [1, 2, 1, 0, 1, 0, 2, 1, 2], [2, 1, 1, 1, 1, 2, 1, 1]⟩,
    ⟨true, [0, 0, 1, 0, 0, 0, 1, 0, 1], [0, 1, 0, 2, 2, 1, 0, 1, 1]⟩,
    ⟨true, [2, 1, 2, 2, 1, 1, 0, 1], [1, 2, 0, 0, 1, 0, 2, 0, 1]⟩,
    ⟨true, [1, 1, 0, 0, 2, 0, 1, 0, 2], [2, 0, 2, 2, 2, 0, 1]⟩,
    ⟨false, [1, 0, 1, 1, 0, 0, 2], [0, 2, 0, 0, 0, 1, 0, 1]⟩,
    ⟨false, [0, 0, 1, 2, 1, 1, 0, 0, 1], [1, 0, 0, 1]⟩,
    ⟨false, [2, 2, 1, 1, 2, 0, 0, 1, 2], [1, 1, 1, 2, 2, 0, 0, 1]⟩,
    ⟨true, [2], [1, 1, 1, 2, 2, 0, 1, 1, 1]⟩,
    ⟨true, [0, 1], []⟩]

theorem q3Extension19683_checked : q3Extension19683.Valid := by
  decide +kernel

theorem q3Extension19683_degree : (poly q3Extension19683.modulus).degree ≠ 0 := by
  intro h
  have hz : (poly q3Extension19683.modulus).coeff 9 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
  norm_num [q3Extension19683, poly, DensePolynomial.eval, Polynomial.coeff_X_mul, Polynomial.coeff_one, Polynomial.coeff_natCast_ite] at hz

theorem not_squareParker_of_card_19683 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 19683) : ¬ IsParker F := by
  intro h
  exact h (ExtensionSquareCertificate.exists_magic_of_card (d := 9)
    q3Extension19683_checked q3Extension19683_degree (by decide +kernel) hcard)

end Certificates
end

section
namespace Certificates
open DensePolynomial Polynomial

local instance q3Extension29791_prime : Fact (Nat.Prime 31) := ⟨by norm_num⟩

def q3Extension29791 : ExtensionSquareCertificate (ZMod 31) where
  modulus := [3, 0, 0, 1]
  entries := ⟨[3, 3], [24, 19], [7, 9], [5, 6], [1], [28, 25], [26, 22], [9, 12], [30, 28]⟩
  roots := ⟨[25, 16, 11], [22, 8, 7], [5, 25, 15], [23, 21, 14], [1], [10, 2, 6], [30, 7, 9], [13, 26, 5], [4, 11, 12]⟩
  rootQuotients := ⟨[11, 28], [19, 18], [6, 8], [30, 10], [], [24, 5], [2, 19], [12, 25], [16, 20]⟩
  inverses := ![![[], [5, 8, 19], [3, 11, 30], [6, 22, 29], [25, 9, 2], [29, 3, 11], [14, 10, 16], [2, 28, 20], [28, 20, 1]],
    ![[26, 23, 12], [], [23, 12, 13], [1, 14, 10], [17, 21, 15], [3, 11, 30], [6, 22, 29], [24, 26, 23], [2, 28, 20]],
    ![[28, 20, 1], [8, 19, 18], [], [25, 9, 2], [29, 3, 11], [5, 8, 19], [30, 17, 21], [6, 22, 29], [14, 10, 16]],
    ![[25, 9, 2], [30, 17, 21], [6, 22, 29], [], [28, 20, 1], [14, 10, 16], [5, 8, 19], [3, 11, 30], [29, 3, 11]],
    ![[6, 22, 29], [14, 10, 16], [2, 28, 20], [3, 11, 30], [], [28, 20, 1], [29, 3, 11], [17, 21, 15], [25, 9, 2]],
    ![[2, 28, 20], [28, 20, 1], [26, 23, 12], [17, 21, 15], [3, 11, 30], [], [25, 9, 2], [1, 14, 10], [6, 22, 29]],
    ![[17, 21, 15], [25, 9, 2], [1, 14, 10], [26, 23, 12], [2, 28, 20], [6, 22, 29], [], [23, 12, 13], [3, 11, 30]],
    ![[29, 3, 11], [7, 5, 8], [25, 9, 2], [28, 20, 1], [14, 10, 16], [30, 17, 21], [8, 19, 18], [], [5, 8, 19]],
    ![[3, 11, 30], [29, 3, 11], [17, 21, 15], [2, 28, 20], [6, 22, 29], [25, 9, 2], [28, 20, 1], [26, 23, 12], []]]
  inverseQuotients := ![![[], [6], [6], [6], [6], [6], [6], [6], [6]],
    ![[6], [], [6], [6], [6], [6], [6], [6], [6]],
    ![[6], [6], [], [6], [6], [6], [6], [6], [6]],
    ![[6], [6], [6], [], [6], [6], [6], [6], [6]],
    ![[6], [6], [6], [6], [], [6], [6], [6], [6]],
    ![[6], [6], [6], [6], [6], [], [6], [6], [6]],
    ![[6], [6], [6], [6], [6], [6], [], [6], [6]],
    ![[6], [6], [6], [6], [6], [6], [6], [], [6]],
    ![[6], [6], [6], [6], [6], [6], [6], [6], []]]
  powerSteps := [
    ⟨true, [0, 1], []⟩,
    ⟨true, [28], [1]⟩,
    ⟨true, [0, 9], []⟩,
    ⟨false, [0, 0, 19], []⟩,
    ⟨true, [0, 0, 2], [0, 0, 20]⟩,
    ⟨false, [0, 19], [0, 4]⟩,
    ⟨false, [0, 0, 20], []⟩,
    ⟨false, [0, 9], [0, 28]⟩,
    ⟨true, [5], [19]⟩,
    ⟨false, [25], []⟩,
    ⟨true, [0, 5], []⟩,
    ⟨true, [18], [25]⟩,
    ⟨true, [0, 14], []⟩,
    ⟨true, [1], [10]⟩,
    ⟨true, [0, 1], []⟩]

theorem q3Extension29791_checked : q3Extension29791.Valid := by
  decide +kernel

theorem q3Extension29791_degree : (poly q3Extension29791.modulus).degree ≠ 0 := by
  intro h
  have hz : (poly q3Extension29791.modulus).coeff 3 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
  norm_num [q3Extension29791, poly, DensePolynomial.eval, Polynomial.coeff_X_mul, Polynomial.coeff_one, Polynomial.coeff_natCast_ite] at hz

theorem not_squareParker_of_card_29791 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 29791) : ¬ IsParker F := by
  intro h
  exact h (ExtensionSquareCertificate.exists_magic_of_card (d := 3)
    q3Extension29791_checked q3Extension29791_degree (by decide +kernel) hcard)

end Certificates
end

section
namespace Certificates
open DensePolynomial Polynomial

local instance q3Extension79507_prime : Fact (Nat.Prime 43) := ⟨by norm_num⟩

def q3Extension79507 : ExtensionSquareCertificate (ZMod 43) where
  modulus := [3, 0, 0, 1]
  entries := ⟨[1, 16, 1], [1, 22, 39], [1, 5, 3], [1, 32, 2], [1], [1, 11, 41], [1, 38, 40], [1, 21, 4], [1, 27, 42]⟩
  roots := ⟨[35, 12, 17], [20, 39, 21], [3, 30, 1], [21, 24, 15], [1], [42, 16], [39, 8, 3], [10, 26, 18], [29, 9, 6]⟩
  rootQuotients := ⟨[21, 31], [4, 11], [17, 1], [32, 10], [], [], [5, 9], [33, 23], [22, 36]⟩
  inverses := ![![[], [34, 14, 38], [1, 8, 34], [2, 16, 25], [41, 27, 18], [28, 9, 6], [21, 39, 26], [15, 34, 37], [42, 35, 9]],
    ![[9, 29, 5], [], [31, 33, 22], [29, 17, 40], [22, 4, 17], [1, 8, 34], [2, 16, 25], [11, 2, 30], [15, 34, 37]],
    ![[42, 35, 9], [12, 10, 21], [], [41, 27, 18], [28, 9, 6], [34, 14, 38], [14, 26, 3], [2, 16, 25], [21, 39, 26]],
    ![[41, 27, 18], [14, 26, 3], [2, 16, 25], [], [42, 35, 9], [21, 39, 26], [34, 14, 38], [1, 8, 34], [28, 9, 6]],
    ![[2, 16, 25], [21, 39, 26], [15, 34, 37], [1, 8, 34], [], [42, 35, 9], [28, 9, 6], [22, 4, 17], [41, 27, 18]],
    ![[15, 34, 37], [42, 35, 9], [9, 29, 5], [22, 4, 17], [1, 8, 34], [], [41, 27, 18], [29, 17, 40], [2, 16, 25]],
    ![[22, 4, 17], [41, 27, 18], [29, 17, 40], [9, 29, 5], [15, 34, 37], [2, 16, 25], [], [31, 33, 22], [1, 8, 34]],
    ![[28, 9, 6], [32, 41, 13], [41, 27, 18], [42, 35, 9], [21, 39, 26], [14, 26, 3], [12, 10, 21], [], [34, 14, 38]],
    ![[1, 8, 34], [28, 9, 6], [22, 4, 17], [15, 34, 37], [2, 16, 25], [41, 27, 18], [42, 35, 9], [9, 29, 5], []]]
  inverseQuotients := ![![[], [14, 18], [14, 18], [14, 18], [14, 18], [14, 18], [14, 18], [14, 18], [14, 18]],
    ![[14, 18], [], [14, 18], [14, 18], [14, 18], [14, 18], [14, 18], [14, 18], [14, 18]],
    ![[14, 18], [14, 18], [], [14, 18], [14, 18], [14, 18], [14, 18], [14, 18], [14, 18]],
    ![[14, 18], [14, 18], [14, 18], [], [14, 18], [14, 18], [14, 18], [14, 18], [14, 18]],
    ![[14, 18], [14, 18], [14, 18], [14, 18], [], [14, 18], [14, 18], [14, 18], [14, 18]],
    ![[14, 18], [14, 18], [14, 18], [14, 18], [14, 18], [], [14, 18], [14, 18], [14, 18]],
    ![[14, 18], [14, 18], [14, 18], [14, 18], [14, 18], [14, 18], [], [14, 18], [14, 18]],
    ![[14, 18], [14, 18], [14, 18], [14, 18], [14, 18], [14, 18], [14, 18], [], [14, 18]],
    ![[14, 18], [14, 18], [14, 18], [14, 18], [14, 18], [14, 18], [14, 18], [14, 18], []]]
  powerSteps := [
    ⟨true, [0, 1], []⟩,
    ⟨false, [0, 0, 1], []⟩,
    ⟨false, [0, 40], [0, 1]⟩,
    ⟨true, [16], [9]⟩,
    ⟨true, [0, 41], []⟩,
    ⟨false, [0, 0, 4], []⟩,
    ⟨true, [0, 0, 38], [0, 0, 16]⟩,
    ⟨true, [0, 0, 11], [0, 0, 25]⟩,
    ⟨false, [0, 24], [0, 35]⟩,
    ⟨true, [35], [17]⟩,
    ⟨false, [21], []⟩,
    ⟨false, [11], []⟩,
    ⟨true, [0, 35], []⟩,
    ⟨false, [0, 0, 21], []⟩,
    ⟨false, [0, 10], [0, 11]⟩,
    ⟨true, [1], [14]⟩,
    ⟨true, [0, 1], []⟩]

theorem q3Extension79507_checked : q3Extension79507.Valid := by
  decide +kernel

theorem q3Extension79507_degree : (poly q3Extension79507.modulus).degree ≠ 0 := by
  intro h
  have hz : (poly q3Extension79507.modulus).coeff 3 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
  norm_num [q3Extension79507, poly, DensePolynomial.eval, Polynomial.coeff_X_mul, Polynomial.coeff_one, Polynomial.coeff_natCast_ite] at hz

theorem not_squareParker_of_card_79507 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 79507) : ¬ IsParker F := by
  intro h
  exact h (ExtensionSquareCertificate.exists_magic_of_card (d := 3)
    q3Extension79507_checked q3Extension79507_degree (by decide +kernel) hcard)

end Certificates
end

section
namespace Certificates
open DensePolynomial Polynomial

local instance q3Extension103823_prime : Fact (Nat.Prime 47) := ⟨by norm_num⟩

def q3Extension103823 : ExtensionSquareCertificate (ZMod 47) where
  modulus := [4, 1, 0, 1]
  entries := ⟨[21, 8], [15, 15], [14, 24], [41, 16], [1], [8, 31], [35, 23], [34, 32], [28, 39]⟩
  roots := ⟨[45, 12, 15], [40, 23, 15], [7, 10, 21], [3, 18, 5], [1], [6, 25, 18], [24, 43, 11], [37, 1, 20], [28, 18, 17]⟩
  rootQuotients := ⟨[31, 37], [32, 37], [44, 18], [39, 25], [], [7, 42], [6, 27], [40, 24], [1, 7]⟩
  inverses := ![![[], [19, 21, 1], [23, 18, 21], [46, 36, 42], [1, 11, 5], [16, 35, 33], [12, 38, 13], [31, 12, 14], [24, 29, 26]],
    ![[28, 26, 46], [], [20, 32, 6], [39, 6, 7], [35, 9, 34], [23, 18, 21], [46, 36, 42], [41, 28, 17], [31, 12, 14]],
    ![[24, 29, 26], [27, 15, 41], [], [1, 11, 5], [16, 35, 33], [19, 21, 1], [8, 41, 40], [46, 36, 42], [12, 38, 13]],
    ![[1, 11, 5], [8, 41, 40], [46, 36, 42], [], [24, 29, 26], [12, 38, 13], [19, 21, 1], [23, 18, 21], [16, 35, 33]],
    ![[46, 36, 42], [12, 38, 13], [31, 12, 14], [23, 18, 21], [], [24, 29, 26], [16, 35, 33], [35, 9, 34], [1, 11, 5]],
    ![[31, 12, 14], [24, 29, 26], [28, 26, 46], [35, 9, 34], [23, 18, 21], [], [1, 11, 5], [39, 6, 7], [46, 36, 42]],
    ![[35, 9, 34], [1, 11, 5], [39, 6, 7], [28, 26, 46], [31, 12, 14], [46, 36, 42], [], [20, 32, 6], [23, 18, 21]],
    ![[16, 35, 33], [6, 19, 30], [1, 11, 5], [24, 29, 26], [12, 38, 13], [8, 41, 40], [27, 15, 41], [], [19, 21, 1]],
    ![[23, 18, 21], [16, 35, 33], [35, 9, 34], [31, 12, 14], [46, 36, 42], [1, 11, 5], [24, 29, 26], [28, 26, 46], []]]
  inverseQuotients := ![![[], [40], [40], [40], [40], [40], [40], [40], [40]],
    ![[40], [], [40], [40], [40], [40], [40], [40], [40]],
    ![[40], [40], [], [40], [40], [40], [40], [40], [40]],
    ![[40], [40], [40], [], [40], [40], [40], [40], [40]],
    ![[40], [40], [40], [40], [], [40], [40], [40], [40]],
    ![[40], [40], [40], [40], [40], [], [40], [40], [40]],
    ![[40], [40], [40], [40], [40], [40], [], [40], [40]],
    ![[40], [40], [40], [40], [40], [40], [40], [], [40]],
    ![[40], [40], [40], [40], [40], [40], [40], [40], []]]
  powerSteps := [
    ⟨true, [0, 1], []⟩,
    ⟨true, [43, 46], [1]⟩,
    ⟨false, [16, 8, 1], []⟩,
    ⟨false, [4, 1, 1], [16, 1]⟩,
    ⟨true, [15, 0, 2], [8, 2, 1]⟩,
    ⟨false, [37, 31, 9], [0, 4]⟩,
    ⟨true, [20, 35, 2], [42, 41, 34]⟩,
    ⟨false, [28, 22, 32], [46, 4]⟩,
    ⟨true, [21, 10, 5], [30, 45, 37]⟩,
    ⟨true, [35, 38, 32], [3, 6, 25]⟩,
    ⟨false, [4, 33, 28], [35, 37]⟩,
    ⟨false, [3, 27, 12], [15, 32]⟩,
    ⟨false, [2, 19, 46], [37, 3]⟩,
    ⟨true, [33, 35, 16], [27, 9, 1]⟩,
    ⟨true, [31, 36, 25], [4, 39, 21]⟩,
    ⟨true, [46], [12, 14, 14]⟩,
    ⟨true, [0, 1], []⟩]

theorem q3Extension103823_checked : q3Extension103823.Valid := by
  decide +kernel

theorem q3Extension103823_degree : (poly q3Extension103823.modulus).degree ≠ 0 := by
  intro h
  have hz : (poly q3Extension103823.modulus).coeff 3 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
  norm_num [q3Extension103823, poly, DensePolynomial.eval, Polynomial.coeff_X_mul, Polynomial.coeff_one, Polynomial.coeff_natCast_ite] at hz

theorem not_squareParker_of_card_103823 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 103823) : ¬ IsParker F := by
  intro h
  exact h (ExtensionSquareCertificate.exists_magic_of_card (d := 3)
    q3Extension103823_checked q3Extension103823_degree (by decide +kernel) hcard)

end Certificates
end

section
namespace Certificates
open DensePolynomial Polynomial

local instance q3Extension161051_prime : Fact (Nat.Prime 11) := ⟨by norm_num⟩

def q3Extension161051 : ExtensionSquareCertificate (ZMod 11) where
  modulus := [2, 0, 0, 0, 0, 1]
  entries := ⟨[1, 0, 0, 1], [1, 0, 0, 7], [1, 0, 0, 3], [1, 0, 0, 2], [1], [1, 0, 0, 9], [1, 0, 0, 8], [1, 0, 0, 4], [1, 0, 0, 10]⟩
  roots := ⟨[3, 0, 4, 6, 1], [4, 1, 8, 4, 2], [3, 0, 5, 7, 5], [7, 8, 5, 2, 3], [1], [3, 0, 9, 10, 3], [7, 7, 4, 8, 5], [8, 0, 10, 9, 2], [7, 2, 1, 10, 1]⟩
  rootQuotients := ⟨[4, 0, 1, 1], [2, 4, 5, 4], [4, 0, 4, 3], [2, 1, 1, 9], [], [4, 0, 5, 9], [2, 5, 3, 3], [4, 0, 3, 4], [2, 3, 9, 1]⟩
  inverses := ![![[], [0, 0, 1], [0, 0, 3], [0, 0, 6], [0, 0, 5], [0, 0, 9], [0, 0, 4], [0, 0, 2], [0, 0, 8]],
    ![[0, 0, 10], [], [0, 0, 4], [0, 0, 1], [0, 0, 7], [0, 0, 3], [0, 0, 6], [0, 0, 9], [0, 0, 2]],
    ![[0, 0, 8], [0, 0, 7], [], [0, 0, 5], [0, 0, 9], [0, 0, 1], [0, 0, 10], [0, 0, 6], [0, 0, 4]],
    ![[0, 0, 5], [0, 0, 10], [0, 0, 6], [], [0, 0, 8], [0, 0, 4], [0, 0, 1], [0, 0, 3], [0, 0, 9]],
    ![[0, 0, 6], [0, 0, 4], [0, 0, 2], [0, 0, 3], [], [0, 0, 8], [0, 0, 9], [0, 0, 7], [0, 0, 5]],
    ![[0, 0, 2], [0, 0, 8], [0, 0, 10], [0, 0, 7], [0, 0, 3], [], [0, 0, 5], [0, 0, 1], [0, 0, 6]],
    ![[0, 0, 7], [0, 0, 5], [0, 0, 1], [0, 0, 10], [0, 0, 2], [0, 0, 6], [], [0, 0, 4], [0, 0, 3]],
    ![[0, 0, 9], [0, 0, 2], [0, 0, 5], [0, 0, 8], [0, 0, 4], [0, 0, 10], [0, 0, 7], [], [0, 0, 1]],
    ![[0, 0, 3], [0, 0, 9], [0, 0, 7], [0, 0, 2], [0, 0, 6], [0, 0, 5], [0, 0, 8], [0, 0, 10], []]]
  inverseQuotients := ![![[], [5], [5], [5], [5], [5], [5], [5], [5]],
    ![[5], [], [5], [5], [5], [5], [5], [5], [5]],
    ![[5], [5], [], [5], [5], [5], [5], [5], [5]],
    ![[5], [5], [5], [], [5], [5], [5], [5], [5]],
    ![[5], [5], [5], [5], [], [5], [5], [5], [5]],
    ![[5], [5], [5], [5], [5], [], [5], [5], [5]],
    ![[5], [5], [5], [5], [5], [5], [], [5], [5]],
    ![[5], [5], [5], [5], [5], [5], [5], [], [5]],
    ![[5], [5], [5], [5], [5], [5], [5], [5], []]]
  powerSteps := [
    ⟨true, [0, 1], []⟩,
    ⟨false, [0, 0, 1], []⟩,
    ⟨false, [0, 0, 0, 0, 1], []⟩,
    ⟨true, [0, 0, 0, 0, 9], [0, 0, 0, 0, 1]⟩,
    ⟨true, [0, 0, 0, 0, 3], [0, 0, 0, 0, 4]⟩,
    ⟨true, [0, 0, 0, 0, 4], [0, 0, 0, 0, 9]⟩,
    ⟨false, [0, 0, 0, 1], [0, 0, 0, 5]⟩,
    ⟨true, [0, 0, 9], [0, 0, 1]⟩,
    ⟨false, [0, 0, 0, 0, 4], []⟩,
    ⟨true, [0, 0, 0, 0, 1], [0, 0, 0, 0, 5]⟩,
    ⟨false, [0, 0, 0, 9], [0, 0, 0, 1]⟩,
    ⟨false, [0, 3], [0, 4]⟩,
    ⟨false, [0, 0, 9], []⟩,
    ⟨true, [3], [4]⟩,
    ⟨true, [0, 9], []⟩,
    ⟨false, [0, 0, 4], []⟩,
    ⟨true, [1], [5]⟩,
    ⟨true, [0, 1], []⟩]

theorem q3Extension161051_checked : q3Extension161051.Valid := by
  decide +kernel

theorem q3Extension161051_degree : (poly q3Extension161051.modulus).degree ≠ 0 := by
  intro h
  have hz : (poly q3Extension161051.modulus).coeff 5 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
  norm_num [q3Extension161051, poly, DensePolynomial.eval, Polynomial.coeff_X_mul, Polynomial.coeff_one, Polynomial.coeff_natCast_ite] at hz

theorem not_squareParker_of_card_161051 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 161051) : ¬ IsParker F := by
  intro h
  exact h (ExtensionSquareCertificate.exists_magic_of_card (d := 5)
    q3Extension161051_checked q3Extension161051_degree (by decide +kernel) hcard)

end Certificates
end

section
namespace Certificates
open DensePolynomial Polynomial

local instance q3Extension177147_prime : Fact (Nat.Prime 3) := ⟨by norm_num⟩

def q3Extension177147 : ExtensionSquareCertificate (ZMod 3) where
  modulus := [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  entries := ⟨[0, 0, 1, 1], [2, 1, 2, 1, 2], [1, 2, 0, 1, 1], [2, 2, 2, 0, 1], [1], [0, 1, 1, 0, 2], [1, 1, 0, 2, 2], [0, 2, 1, 2, 1], [2, 0, 2, 2]⟩
  roots := ⟨[0, 0, 1, 2, 1, 1, 2, 1], [0, 1, 0, 0, 2, 1, 2, 1, 1], [0, 2, 1, 0, 2, 0, 0, 1, 0, 0, 1], [1, 0, 0, 2, 0, 0, 2, 0, 1, 1], [1], [2, 2, 2, 0, 0, 2, 0, 1, 0, 2, 1], [0, 2, 1, 0, 2, 1, 1, 0, 1, 1, 1], [1, 2, 2, 0, 1, 0, 2, 2, 1, 1, 1], [1, 1, 2, 2, 0, 2, 0, 1, 1]⟩
  rootQuotients := ⟨[0, 0, 1, 1], [2, 1, 0, 2, 2, 1], [1, 2, 0, 2, 0, 0, 2, 0, 0, 1], [1, 2, 0, 1, 1, 1, 2, 1], [], [2, 2, 0, 0, 1, 1, 2, 1, 1, 1], [1, 1, 0, 2, 1, 0, 2, 0, 2, 1], [2, 1, 1, 1, 2, 0, 0, 0, 2, 1], [1, 1, 1, 1, 2, 1]⟩
  inverses := ![![[], [1, 2, 0, 1, 0, 2, 2, 0, 2], [2, 1, 0, 2, 0, 1, 1, 0, 1], [1, 0, 1, 0, 2, 0, 0, 1, 1], [2, 2, 2, 2, 1, 1, 0, 2, 1, 2], [2, 1, 2, 1, 1, 0, 2, 1, 2, 0, 2], [2, 0, 2, 0, 1, 0, 0, 2, 2], [1, 2, 1, 2, 2, 0, 1, 2, 1, 0, 1], [1, 1, 1, 1, 2, 2, 0, 1, 2, 1]],
    ![[2, 1, 0, 2, 0, 1, 1, 0, 1], [], [1, 2, 0, 1, 0, 2, 2, 0, 2], [2, 1, 2, 1, 1, 0, 2, 1, 2, 0, 2], [1, 0, 1, 0, 2, 0, 0, 1, 1], [2, 2, 2, 2, 1, 1, 0, 2, 1, 2], [1, 1, 1, 1, 2, 2, 0, 1, 2, 1], [2, 0, 2, 0, 1, 0, 0, 2, 2], [1, 2, 1, 2, 2, 0, 1, 2, 1, 0, 1]],
    ![[1, 2, 0, 1, 0, 2, 2, 0, 2], [2, 1, 0, 2, 0, 1, 1, 0, 1], [], [2, 2, 2, 2, 1, 1, 0, 2, 1, 2], [2, 1, 2, 1, 1, 0, 2, 1, 2, 0, 2], [1, 0, 1, 0, 2, 0, 0, 1, 1], [1, 2, 1, 2, 2, 0, 1, 2, 1, 0, 1], [1, 1, 1, 1, 2, 2, 0, 1, 2, 1], [2, 0, 2, 0, 1, 0, 0, 2, 2]],
    ![[2, 0, 2, 0, 1, 0, 0, 2, 2], [1, 2, 1, 2, 2, 0, 1, 2, 1, 0, 1], [1, 1, 1, 1, 2, 2, 0, 1, 2, 1], [], [1, 2, 0, 1, 0, 2, 2, 0, 2], [2, 1, 0, 2, 0, 1, 1, 0, 1], [1, 0, 1, 0, 2, 0, 0, 1, 1], [2, 2, 2, 2, 1, 1, 0, 2, 1, 2], [2, 1, 2, 1, 1, 0, 2, 1, 2, 0, 2]],
    ![[1, 1, 1, 1, 2, 2, 0, 1, 2, 1], [2, 0, 2, 0, 1, 0, 0, 2, 2], [1, 2, 1, 2, 2, 0, 1, 2, 1, 0, 1], [2, 1, 0, 2, 0, 1, 1, 0, 1], [], [1, 2, 0, 1, 0, 2, 2, 0, 2], [2, 1, 2, 1, 1, 0, 2, 1, 2, 0, 2], [1, 0, 1, 0, 2, 0, 0, 1, 1], [2, 2, 2, 2, 1, 1, 0, 2, 1, 2]],
    ![[1, 2, 1, 2, 2, 0, 1, 2, 1, 0, 1], [1, 1, 1, 1, 2, 2, 0, 1, 2, 1], [2, 0, 2, 0, 1, 0, 0, 2, 2], [1, 2, 0, 1, 0, 2, 2, 0, 2], [2, 1, 0, 2, 0, 1, 1, 0, 1], [], [2, 2, 2, 2, 1, 1, 0, 2, 1, 2], [2, 1, 2, 1, 1, 0, 2, 1, 2, 0, 2], [1, 0, 1, 0, 2, 0, 0, 1, 1]],
    ![[1, 0, 1, 0, 2, 0, 0, 1, 1], [2, 2, 2, 2, 1, 1, 0, 2, 1, 2], [2, 1, 2, 1, 1, 0, 2, 1, 2, 0, 2], [2, 0, 2, 0, 1, 0, 0, 2, 2], [1, 2, 1, 2, 2, 0, 1, 2, 1, 0, 1], [1, 1, 1, 1, 2, 2, 0, 1, 2, 1], [], [1, 2, 0, 1, 0, 2, 2, 0, 2], [2, 1, 0, 2, 0, 1, 1, 0, 1]],
    ![[2, 1, 2, 1, 1, 0, 2, 1, 2, 0, 2], [1, 0, 1, 0, 2, 0, 0, 1, 1], [2, 2, 2, 2, 1, 1, 0, 2, 1, 2], [1, 1, 1, 1, 2, 2, 0, 1, 2, 1], [2, 0, 2, 0, 1, 0, 0, 2, 2], [1, 2, 1, 2, 2, 0, 1, 2, 1, 0, 1], [2, 1, 0, 2, 0, 1, 1, 0, 1], [], [1, 2, 0, 1, 0, 2, 2, 0, 2]],
    ![[2, 2, 2, 2, 1, 1, 0, 2, 1, 2], [2, 1, 2, 1, 1, 0, 2, 1, 2, 0, 2], [1, 0, 1, 0, 2, 0, 0, 1, 1], [1, 2, 1, 2, 2, 0, 1, 2, 1, 0, 1], [1, 1, 1, 1, 2, 2, 0, 1, 2, 1], [2, 0, 2, 0, 1, 0, 0, 2, 2], [1, 2, 0, 1, 0, 2, 2, 0, 2], [2, 1, 0, 2, 0, 1, 1, 0, 1], []]]
  inverseQuotients := ![![[], [0, 2], [0, 2], [0, 2], [0, 2], [1, 2, 2, 2], [0, 2], [1, 2, 2, 2], [0, 2]],
    ![[0, 2], [], [0, 2], [1, 2, 2, 2], [0, 2], [0, 2], [0, 2], [0, 2], [1, 2, 2, 2]],
    ![[0, 2], [0, 2], [], [0, 2], [1, 2, 2, 2], [0, 2], [1, 2, 2, 2], [0, 2], [0, 2]],
    ![[0, 2], [1, 2, 2, 2], [0, 2], [], [0, 2], [0, 2], [0, 2], [0, 2], [1, 2, 2, 2]],
    ![[0, 2], [0, 2], [1, 2, 2, 2], [0, 2], [], [0, 2], [1, 2, 2, 2], [0, 2], [0, 2]],
    ![[1, 2, 2, 2], [0, 2], [0, 2], [0, 2], [0, 2], [], [0, 2], [1, 2, 2, 2], [0, 2]],
    ![[0, 2], [0, 2], [1, 2, 2, 2], [0, 2], [1, 2, 2, 2], [0, 2], [], [0, 2], [0, 2]],
    ![[1, 2, 2, 2], [0, 2], [0, 2], [0, 2], [0, 2], [1, 2, 2, 2], [0, 2], [], [0, 2]],
    ![[0, 2], [1, 2, 2, 2], [0, 2], [1, 2, 2, 2], [0, 2], [0, 2], [0, 2], [0, 2], []]]
  powerSteps := [
    ⟨true, [0, 1], []⟩,
    ⟨false, [0, 0, 1], []⟩,
    ⟨true, [0, 0, 0, 0, 0, 1], []⟩,
    ⟨false, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], []⟩,
    ⟨true, [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1], [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩,
    ⟨true, [0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 1], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1]⟩,
    ⟨false, [2, 1, 1, 0, 1, 2, 1, 0, 1, 1, 1], [2, 1, 0, 1, 1, 0, 2, 0, 0, 1]⟩,
    ⟨false, [2, 0, 1, 2, 2, 2, 0, 0, 1, 2], [1, 2, 0, 2, 0, 0, 2, 0, 2, 1]⟩,
    ⟨true, [0, 0, 0, 2, 1, 0, 2], [0, 2, 0, 0, 2, 0, 1, 1, 1]⟩,
    ⟨true, [1, 0, 0, 0, 2, 0, 0, 1, 1, 1, 2], [1, 0, 1]⟩,
    ⟨true, [0, 1, 1, 1, 2, 2, 0, 1, 1, 1, 1], [0, 0, 1, 1, 0, 2, 0, 0, 2, 1, 1]⟩,
    ⟨true, [2, 0, 1, 2, 2, 2, 0, 1, 2, 2, 1], [2, 0, 0, 1, 0, 0, 0, 1, 0, 2, 1]⟩,
    ⟨true, [0, 1, 1, 0, 2, 0, 1, 1, 1, 2, 2], [0, 0, 1, 2, 1, 2, 2, 1, 2, 1, 1]⟩,
    ⟨true, [2, 2, 1, 0, 1, 0, 2, 0, 1, 2], [2, 2, 0, 1, 2, 0, 0, 2, 2, 2, 1]⟩,
    ⟨true, [2, 2, 0, 2, 2, 0, 1, 0, 2, 2, 2], [2, 1, 0, 1, 1, 2, 1, 1, 1]⟩,
    ⟨false, [1, 1, 2, 0, 1, 1, 0, 1], [0, 2, 1, 0, 1, 2, 2, 0, 2, 1]⟩,
    ⟨true, [1], [1, 2, 2, 0, 1]⟩,
    ⟨true, [0, 1], []⟩]

theorem q3Extension177147_checked : q3Extension177147.Valid := by
  decide +kernel

theorem q3Extension177147_degree : (poly q3Extension177147.modulus).degree ≠ 0 := by
  intro h
  have hz : (poly q3Extension177147.modulus).coeff 11 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
  norm_num [q3Extension177147, poly, DensePolynomial.eval, Polynomial.coeff_X_mul, Polynomial.coeff_one, Polynomial.coeff_natCast_ite] at hz

theorem not_squareParker_of_card_177147 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 177147) : ¬ IsParker F := by
  intro h
  exact h (ExtensionSquareCertificate.exists_magic_of_card (d := 11)
    q3Extension177147_checked q3Extension177147_degree (by decide +kernel) hcard)

end Certificates
end

section
namespace Certificates
open DensePolynomial Polynomial

local instance q3Extension205379_prime : Fact (Nat.Prime 59) := ⟨by norm_num⟩

def q3Extension205379 : ExtensionSquareCertificate (ZMod 59) where
  modulus := [1, 1, 0, 1]
  entries := ⟨[6, 8], [40, 27], [16, 24], [11, 16], [1], [50, 43], [45, 35], [21, 32], [55, 51]⟩
  roots := ⟨[15, 29, 17], [7, 50, 29], [0, 13, 13], [39, 38, 9], [1], [50, 45, 1], [28, 48, 12], [44, 51, 2], [36, 19, 28]⟩
  rootQuotients := ⟨[42, 53], [9, 15], [43, 51], [35, 22], [], [31, 1], [31, 26], [27, 4], [2, 17]⟩
  inverses := ![![[], [14, 1, 22], [24, 27, 4], [48, 54, 8], [11, 5, 51], [43, 41, 17], [47, 16, 57], [16, 18, 42], [35, 32, 55]],
    ![[45, 58, 37], [], [49, 33, 18], [8, 9, 21], [12, 43, 2], [24, 27, 4], [48, 54, 8], [6, 51, 1], [16, 18, 42]],
    ![[35, 32, 55], [10, 26, 41], [], [11, 5, 51], [43, 41, 17], [14, 1, 22], [51, 50, 38], [48, 54, 8], [47, 16, 57]],
    ![[11, 5, 51], [51, 50, 38], [48, 54, 8], [], [35, 32, 55], [47, 16, 57], [14, 1, 22], [24, 27, 4], [43, 41, 17]],
    ![[48, 54, 8], [47, 16, 57], [16, 18, 42], [24, 27, 4], [], [35, 32, 55], [43, 41, 17], [12, 43, 2], [11, 5, 51]],
    ![[16, 18, 42], [35, 32, 55], [45, 58, 37], [12, 43, 2], [24, 27, 4], [], [11, 5, 51], [8, 9, 21], [48, 54, 8]],
    ![[12, 43, 2], [11, 5, 51], [8, 9, 21], [45, 58, 37], [16, 18, 42], [48, 54, 8], [], [49, 33, 18], [24, 27, 4]],
    ![[43, 41, 17], [53, 8, 58], [11, 5, 51], [35, 32, 55], [47, 16, 57], [51, 50, 38], [10, 26, 41], [], [14, 1, 22]],
    ![[24, 27, 4], [43, 41, 17], [12, 43, 2], [16, 18, 42], [48, 54, 8], [11, 5, 51], [35, 32, 55], [45, 58, 37], []]]
  inverseQuotients := ![![[], [54], [54], [54], [54], [54], [54], [54], [54]],
    ![[54], [], [54], [54], [54], [54], [54], [54], [54]],
    ![[54], [54], [], [54], [54], [54], [54], [54], [54]],
    ![[54], [54], [54], [], [54], [54], [54], [54], [54]],
    ![[54], [54], [54], [54], [], [54], [54], [54], [54]],
    ![[54], [54], [54], [54], [54], [], [54], [54], [54]],
    ![[54], [54], [54], [54], [54], [54], [], [54], [54]],
    ![[54], [54], [54], [54], [54], [54], [54], [], [54]],
    ![[54], [54], [54], [54], [54], [54], [54], [54], []]]
  powerSteps := [
    ⟨true, [0, 1], []⟩,
    ⟨true, [58, 58], [1]⟩,
    ⟨false, [1, 2, 1], []⟩,
    ⟨false, [56, 58, 5], [4, 1]⟩,
    ⟨true, [54, 14, 50], [5, 49, 25]⟩,
    ⟨false, [41, 31, 28], [43, 22]⟩,
    ⟨false, [4, 22, 54], [25, 17]⟩,
    ⟨false, [0, 17, 6], [16, 25]⟩,
    ⟨true, [42, 15, 55], [17, 27, 36]⟩,
    ⟨false, [55, 7, 50], [57, 16]⟩,
    ⟨false, [24, 48, 40], [51, 22]⟩,
    ⟨true, [31, 12, 50], [28, 5, 7]⟩,
    ⟨false, [56, 53, 36], [20, 22]⟩,
    ⟨false, [28, 57, 58], [40, 57]⟩,
    ⟨false, [13, 1, 6], [4, 1]⟩,
    ⟨false, [39, 37, 3], [12, 36]⟩,
    ⟨true, [58], [1, 45, 9]⟩,
    ⟨true, [0, 1], []⟩]

theorem q3Extension205379_checked : q3Extension205379.Valid := by
  decide +kernel

theorem q3Extension205379_degree : (poly q3Extension205379.modulus).degree ≠ 0 := by
  intro h
  have hz : (poly q3Extension205379.modulus).coeff 3 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
  norm_num [q3Extension205379, poly, DensePolynomial.eval, Polynomial.coeff_X_mul, Polynomial.coeff_one, Polynomial.coeff_natCast_ite] at hz

theorem not_squareParker_of_card_205379 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 205379) : ¬ IsParker F := by
  intro h
  exact h (ExtensionSquareCertificate.exists_magic_of_card (d := 3)
    q3Extension205379_checked q3Extension205379_degree (by decide +kernel) hcard)

end Certificates
end

section
namespace Certificates
open DensePolynomial Polynomial

local instance q3Extension300763_prime : Fact (Nat.Prime 67) := ⟨by norm_num⟩

def q3Extension300763 : ExtensionSquareCertificate (ZMod 67) where
  modulus := [2, 0, 0, 1]
  entries := ⟨[32, 2], [11, 59], [27, 6], [63, 4], [1], [6, 63], [42, 61], [58, 8], [37, 65]⟩
  roots := ⟨[58, 42, 31], [19, 15, 17], [31, 22, 3], [64, 42, 26], [1], [42, 30, 18], [60, 11, 23], [61, 29, 31], [37, 25, 16]⟩
  rootQuotients := ⟨[58, 23], [41, 21], [65, 9], [40, 6], [], [8, 56], [37, 60], [56, 23], [63, 55]⟩
  inverses := ![![[], [23, 5, 4], [43, 21, 57], [19, 42, 47], [48, 25, 20], [16, 53, 29], [12, 23, 5], [51, 14, 38], [24, 46, 10]],
    ![[44, 62, 63], [], [41, 6, 45], [59, 7, 19], [55, 44, 62], [43, 21, 57], [19, 42, 47], [61, 22, 31], [51, 14, 38]],
    ![[24, 46, 10], [26, 61, 22], [], [48, 25, 20], [16, 53, 29], [23, 5, 4], [8, 60, 48], [19, 42, 47], [12, 23, 5]],
    ![[48, 25, 20], [8, 60, 48], [19, 42, 47], [], [24, 46, 10], [12, 23, 5], [23, 5, 4], [43, 21, 57], [16, 53, 29]],
    ![[19, 42, 47], [12, 23, 5], [51, 14, 38], [43, 21, 57], [], [24, 46, 10], [16, 53, 29], [55, 44, 62], [48, 25, 20]],
    ![[51, 14, 38], [24, 46, 10], [44, 62, 63], [55, 44, 62], [43, 21, 57], [], [48, 25, 20], [59, 7, 19], [19, 42, 47]],
    ![[55, 44, 62], [48, 25, 20], [59, 7, 19], [44, 62, 63], [51, 14, 38], [19, 42, 47], [], [41, 6, 45], [43, 21, 57]],
    ![[16, 53, 29], [6, 45, 36], [48, 25, 20], [24, 46, 10], [12, 23, 5], [8, 60, 48], [26, 61, 22], [], [23, 5, 4]],
    ![[43, 21, 57], [16, 53, 29], [55, 44, 62], [51, 14, 38], [19, 42, 47], [48, 25, 20], [24, 46, 10], [44, 62, 63], []]]
  inverseQuotients := ![![[], [40], [40], [40], [40], [40], [40], [40], [40]],
    ![[40], [], [40], [40], [40], [40], [40], [40], [40]],
    ![[40], [40], [], [40], [40], [40], [40], [40], [40]],
    ![[40], [40], [40], [], [40], [40], [40], [40], [40]],
    ![[40], [40], [40], [40], [], [40], [40], [40], [40]],
    ![[40], [40], [40], [40], [40], [], [40], [40], [40]],
    ![[40], [40], [40], [40], [40], [40], [], [40], [40]],
    ![[40], [40], [40], [40], [40], [40], [40], [], [40]],
    ![[40], [40], [40], [40], [40], [40], [40], [40], []]]
  powerSteps := [
    ⟨true, [0, 1], []⟩,
    ⟨false, [0, 0, 1], []⟩,
    ⟨false, [0, 65], [0, 1]⟩,
    ⟨true, [59], [4]⟩,
    ⟨false, [64], []⟩,
    ⟨false, [9], []⟩,
    ⟨true, [0, 14], []⟩,
    ⟨false, [0, 0, 62], []⟩,
    ⟨true, [0, 0, 17], [0, 0, 25]⟩,
    ⟨true, [0, 0, 25], [0, 0, 21]⟩,
    ⟨false, [0, 23], [0, 22]⟩,
    ⟨true, [14], [60]⟩,
    ⟨true, [0, 62], []⟩,
    ⟨false, [0, 0, 25], []⟩,
    ⟨true, [0, 0, 23], [0, 0, 22]⟩,
    ⟨true, [0, 0, 14], [0, 0, 60]⟩,
    ⟨false, [0, 10], [0, 62]⟩,
    ⟨true, [1], [33]⟩,
    ⟨true, [0, 1], []⟩]

theorem q3Extension300763_checked : q3Extension300763.Valid := by
  decide +kernel

theorem q3Extension300763_degree : (poly q3Extension300763.modulus).degree ≠ 0 := by
  intro h
  have hz : (poly q3Extension300763.modulus).coeff 3 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
  norm_num [q3Extension300763, poly, DensePolynomial.eval, Polynomial.coeff_X_mul, Polynomial.coeff_one, Polynomial.coeff_natCast_ite] at hz

theorem not_squareParker_of_card_300763 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 300763) : ¬ IsParker F := by
  intro h
  exact h (ExtensionSquareCertificate.exists_magic_of_card (d := 3)
    q3Extension300763_checked q3Extension300763_degree (by decide +kernel) hcard)

end Certificates
end

section
namespace Certificates
open DensePolynomial Polynomial

local instance q3Extension357911_prime : Fact (Nat.Prime 71) := ⟨by norm_num⟩

def q3Extension357911 : ExtensionSquareCertificate (ZMod 71) where
  modulus := [1, 1, 0, 1]
  entries := ⟨[69, 4], [13, 55], [63, 12], [66, 8], [1], [7, 63], [10, 59], [60, 16], [4, 67]⟩
  roots := ⟨[59, 43, 5], [0, 10, 10], [25, 44, 8], [63, 51, 32], [1], [54, 27, 21], [23, 8, 28], [21, 15, 34], [38, 43, 25]⟩
  rootQuotients := ⟨[4, 25], [58, 29], [65, 64], [69, 30], [], [69, 15], [22, 3], [26, 20], [20, 57]⟩
  inverses := ![![[], [49, 15, 20], [55, 69, 21], [39, 67, 42], [32, 4, 29], [58, 25, 57], [8, 1, 25], [13, 46, 14], [16, 2, 50]],
    ![[22, 56, 51], [], [36, 40, 6], [42, 23, 7], [63, 70, 46], [55, 69, 21], [39, 67, 42], [67, 35, 23], [13, 46, 14]],
    ![[16, 2, 50], [35, 31, 65], [], [32, 4, 29], [58, 25, 57], [49, 15, 20], [29, 48, 64], [39, 67, 42], [8, 1, 25]],
    ![[32, 4, 29], [29, 48, 64], [39, 67, 42], [], [16, 2, 50], [8, 1, 25], [49, 15, 20], [55, 69, 21], [58, 25, 57]],
    ![[39, 67, 42], [8, 1, 25], [13, 46, 14], [55, 69, 21], [], [16, 2, 50], [58, 25, 57], [63, 70, 46], [32, 4, 29]],
    ![[13, 46, 14], [16, 2, 50], [22, 56, 51], [63, 70, 46], [55, 69, 21], [], [32, 4, 29], [42, 23, 7], [39, 67, 42]],
    ![[63, 70, 46], [32, 4, 29], [42, 23, 7], [22, 56, 51], [13, 46, 14], [39, 67, 42], [], [36, 40, 6], [55, 69, 21]],
    ![[58, 25, 57], [4, 36, 48], [32, 4, 29], [16, 2, 50], [8, 1, 25], [29, 48, 64], [35, 31, 65], [], [49, 15, 20]],
    ![[55, 69, 21], [58, 25, 57], [63, 70, 46], [13, 46, 14], [39, 67, 42], [32, 4, 29], [16, 2, 50], [22, 56, 51], []]]
  inverseQuotients := ![![[], [45], [45], [45], [45], [45], [45], [45], [45]],
    ![[45], [], [45], [45], [45], [45], [45], [45], [45]],
    ![[45], [45], [], [45], [45], [45], [45], [45], [45]],
    ![[45], [45], [45], [], [45], [45], [45], [45], [45]],
    ![[45], [45], [45], [45], [], [45], [45], [45], [45]],
    ![[45], [45], [45], [45], [45], [], [45], [45], [45]],
    ![[45], [45], [45], [45], [45], [45], [], [45], [45]],
    ![[45], [45], [45], [45], [45], [45], [45], [], [45]],
    ![[45], [45], [45], [45], [45], [45], [45], [45], []]]
  powerSteps := [
    ⟨true, [0, 1], []⟩,
    ⟨false, [0, 0, 1], []⟩,
    ⟨true, [1, 1, 70], [70, 0, 1]⟩,
    ⟨false, [3, 3, 69], [69, 1]⟩,
    ⟨true, [7, 28, 26], [64, 59, 4]⟩,
    ⟨true, [25, 38, 35], [46, 36, 37]⟩,
    ⟨true, [19, 43, 3], [52, 33, 18]⟩,
    ⟨false, [32, 18, 37], [45, 9]⟩,
    ⟨true, [26, 2, 13], [45, 54, 20]⟩,
    ⟨true, [57, 42, 25], [14, 52, 27]⟩,
    ⟨false, [13, 4, 13], [41, 57]⟩,
    ⟨false, [65, 44, 43], [33, 27]⟩,
    ⟨false, [15, 16, 68], [21, 3]⟩,
    ⟨false, [37, 70, 15], [46, 9]⟩,
    ⟨true, [37, 16, 15], [34, 41, 12]⟩,
    ⟨false, [37, 53, 5], [54, 12]⟩,
    ⟨true, [41, 28, 30], [30, 33, 25]⟩,
    ⟨true, [70], [1, 47, 48]⟩,
    ⟨true, [0, 1], []⟩]

theorem q3Extension357911_checked : q3Extension357911.Valid := by
  decide +kernel

theorem q3Extension357911_degree : (poly q3Extension357911.modulus).degree ≠ 0 := by
  intro h
  have hz : (poly q3Extension357911.modulus).coeff 3 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
  norm_num [q3Extension357911, poly, DensePolynomial.eval, Polynomial.coeff_X_mul, Polynomial.coeff_one, Polynomial.coeff_natCast_ite] at hz

theorem not_squareParker_of_card_357911 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 357911) : ¬ IsParker F := by
  intro h
  exact h (ExtensionSquareCertificate.exists_magic_of_card (d := 3)
    q3Extension357911_checked q3Extension357911_degree (by decide +kernel) hcard)

end Certificates
end

section
namespace Certificates
open DensePolynomial Polynomial

local instance q3Extension493039_prime : Fact (Nat.Prime 79) := ⟨by norm_num⟩

def q3Extension493039 : ExtensionSquareCertificate (ZMod 79) where
  modulus := [2, 0, 0, 1]
  entries := ⟨[25, 6], [63, 55], [73, 18], [49, 12], [1], [32, 67], [8, 61], [18, 24], [56, 73]⟩
  roots := ⟨[73, 41, 15], [65, 32, 14], [54, 69, 2], [21, 77, 30], [1], [33, 6, 21], [54, 67, 25], [2, 37, 33], [10, 57, 39]⟩
  rootQuotients := ⟨[45, 67], [27, 38], [39, 4], [38, 31], [], [15, 46], [32, 72], [72, 62], [22, 20]⟩
  inverses := ![![[], [61, 44, 68], [45, 48, 67], [11, 17, 55], [68, 62, 24], [49, 47, 8], [17, 55, 6], [30, 32, 71], [34, 31, 12]],
    ![[18, 35, 11], [], [58, 25, 53], [15, 16, 75], [62, 24, 73], [45, 48, 67], [11, 17, 55], [31, 12, 76], [30, 32, 71]],
    ![[34, 31, 12], [21, 54, 26], [], [68, 62, 24], [49, 47, 8], [61, 44, 68], [64, 63, 4], [11, 17, 55], [17, 55, 6]],
    ![[68, 62, 24], [64, 63, 4], [11, 17, 55], [], [34, 31, 12], [17, 55, 6], [61, 44, 68], [45, 48, 67], [49, 47, 8]],
    ![[11, 17, 55], [17, 55, 6], [30, 32, 71], [45, 48, 67], [], [34, 31, 12], [49, 47, 8], [62, 24, 73], [68, 62, 24]],
    ![[30, 32, 71], [34, 31, 12], [18, 35, 11], [62, 24, 73], [45, 48, 67], [], [68, 62, 24], [15, 16, 75], [11, 17, 55]],
    ![[62, 24, 73], [68, 62, 24], [15, 16, 75], [18, 35, 11], [30, 32, 71], [11, 17, 55], [], [58, 25, 53], [45, 48, 67]],
    ![[49, 47, 8], [48, 67, 3], [68, 62, 24], [34, 31, 12], [17, 55, 6], [64, 63, 4], [21, 54, 26], [], [61, 44, 68]],
    ![[45, 48, 67], [49, 47, 8], [62, 24, 73], [30, 32, 71], [11, 17, 55], [68, 62, 24], [34, 31, 12], [18, 35, 11], []]]
  inverseQuotients := ![![[], [65], [65], [65], [65], [65], [65], [65], [65]],
    ![[65], [], [65], [65], [65], [65], [65], [65], [65]],
    ![[65], [65], [], [65], [65], [65], [65], [65], [65]],
    ![[65], [65], [65], [], [65], [65], [65], [65], [65]],
    ![[65], [65], [65], [65], [], [65], [65], [65], [65]],
    ![[65], [65], [65], [65], [65], [], [65], [65], [65]],
    ![[65], [65], [65], [65], [65], [65], [], [65], [65]],
    ![[65], [65], [65], [65], [65], [65], [65], [], [65]],
    ![[65], [65], [65], [65], [65], [65], [65], [65], []]]
  powerSteps := [
    ⟨true, [0, 1], []⟩,
    ⟨true, [77], [1]⟩,
    ⟨true, [0, 4], []⟩,
    ⟨true, [47], [16]⟩,
    ⟨false, [76], []⟩,
    ⟨false, [9], []⟩,
    ⟨false, [2], []⟩,
    ⟨false, [4], []⟩,
    ⟨true, [0, 16], []⟩,
    ⟨false, [0, 0, 19], []⟩,
    ⟨true, [0, 0, 68], [0, 0, 45]⟩,
    ⟨true, [0, 0, 74], [0, 0, 42]⟩,
    ⟨true, [0, 0, 29], [0, 0, 25]⟩,
    ⟨true, [0, 0, 56], [0, 0, 51]⟩,
    ⟨false, [0, 48], [0, 55]⟩,
    ⟨true, [53], [13]⟩,
    ⟨true, [0, 44], []⟩,
    ⟨true, [78], [40]⟩,
    ⟨true, [0, 1], []⟩]

theorem q3Extension493039_checked : q3Extension493039.Valid := by
  decide +kernel

theorem q3Extension493039_degree : (poly q3Extension493039.modulus).degree ≠ 0 := by
  intro h
  have hz : (poly q3Extension493039.modulus).coeff 3 = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
  norm_num [q3Extension493039, poly, DensePolynomial.eval, Polynomial.coeff_X_mul, Polynomial.coeff_one, Polynomial.coeff_natCast_ite] at hz

theorem not_squareParker_of_card_493039 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 493039) : ¬ IsParker F := by
  intro h
  exact h (ExtensionSquareCertificate.exists_magic_of_card (d := 3)
    q3Extension493039_checked q3Extension493039_degree (by decide +kernel) hcard)

end Certificates
end

section
namespace Certificates

theorem not_squareParker_of_card_q3_extension {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F ∈ ([343, 1331, 2187, 6859, 12167, 16807, 19683, 29791, 79507, 103823, 161051, 177147, 205379, 300763, 357911, 493039] : List ℕ)) : ¬ IsParker F := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcard
  rcases hcard with hcard | hcard | hcard | hcard | hcard | hcard | hcard | hcard | hcard | hcard | hcard | hcard | hcard | hcard | hcard | hcard
  · exact not_squareParker_of_card_343 hcard
  · exact not_squareParker_of_card_1331 hcard
  · exact not_squareParker_of_card_2187 hcard
  · exact not_squareParker_of_card_6859 hcard
  · exact not_squareParker_of_card_12167 hcard
  · exact not_squareParker_of_card_16807 hcard
  · exact not_squareParker_of_card_19683 hcard
  · exact not_squareParker_of_card_29791 hcard
  · exact not_squareParker_of_card_79507 hcard
  · exact not_squareParker_of_card_103823 hcard
  · exact not_squareParker_of_card_161051 hcard
  · exact not_squareParker_of_card_177147 hcard
  · exact not_squareParker_of_card_205379 hcard
  · exact not_squareParker_of_card_300763 hcard
  · exact not_squareParker_of_card_357911 hcard
  · exact not_squareParker_of_card_493039 hcard

end Certificates
end

section
namespace Certificates

local instance q3ExtensionCoveragePrimeDecidable (n : ℕ) : Decidable n.Prime :=
  Nat.decidablePrime' n

private theorem q3_extension_grid : ∀ p ∈ Finset.range 83, ∀ n ∈ Finset.range 20,
    p.Prime → 1 < n → p ^ n < 553736 → p ^ n % 4 = 3 →
      p ^ n ∈ ([27, 243, 343, 1331, 2187, 6859, 12167, 16807, 19683, 29791,
        79507, 103823, 161051, 177147, 205379, 300763, 357911, 493039] : List ℕ) := by
  decide +kernel

theorem q3_prime_power_coverage {q : ℕ} (hq : q < 553736)
    (hpp : IsPrimePow q) (hm : q % 4 = 3) :
    q.Prime ∨ q ∈ ([27, 243, 343, 1331, 2187, 6859, 12167, 16807, 19683, 29791,
      79507, 103823, 161051, 177147, 205379, 300763, 357911, 493039] : List ℕ) := by
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).mp hpp
  by_cases hn1 : n = 1
  · left
    simpa [hn1] using hp
  right
  have hn2 : n ≠ 2 := by
    intro hn2
    subst n
    have hr : p % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases hv : p % 4 <;> norm_num [Nat.pow_mod, hv] at hm
  have hn3 : 3 ≤ n := by omega
  have hn20 : n < 20 := by
    by_contra hh
    have hlow : 2 ^ 20 ≤ p ^ n :=
      (Nat.pow_le_pow_left hp.two_le 20).trans (Nat.pow_le_pow_right hp.one_lt.le (by omega))
    norm_num at hlow
    omega
  have hp83 : p < 83 := by
    by_contra hh
    have hlow : 83 ^ 3 ≤ p ^ n :=
      (Nat.pow_le_pow_left (by omega : 83 ≤ p) 3).trans
        (Nat.pow_le_pow_right hp.one_lt.le hn3)
    norm_num at hlow
    omega
  exact q3_extension_grid p (Finset.mem_range.mpr hp83) n (Finset.mem_range.mpr hn20)
    hp (by omega) hq hm

end Certificates
end

section
namespace Square3

variable {R : Type*} [CommRing R]

def centerZero (x : R) : Square3 R :=
  parametrized 0 x 1

def centerOne (u v : R) : Square3 R :=
  parametrized 1 u v

def centerOneLine (t b : R) : Square3 R :=
  centerOne t (b * t)

@[simp] theorem centerZero_a (x : R) : (centerZero x).a = x := by
  simp [centerZero, parametrized]
@[simp] theorem centerZero_b (x : R) : (centerZero x).b = -x - 1 := by
  simp [centerZero, parametrized]
@[simp] theorem centerZero_c (x : R) : (centerZero x).c = 1 := by
  simp [centerZero, parametrized]
@[simp] theorem centerZero_d (x : R) : (centerZero x).d = 1 - x := by
  simp [centerZero, parametrized]; ring
@[simp] theorem centerZero_e (x : R) : (centerZero x).e = 0 := by
  simp [centerZero, parametrized]
@[simp] theorem centerZero_f (x : R) : (centerZero x).f = x - 1 := by
  simp [centerZero, parametrized]
@[simp] theorem centerZero_g (x : R) : (centerZero x).g = -1 := by
  simp [centerZero, parametrized]
@[simp] theorem centerZero_h (x : R) : (centerZero x).h = x + 1 := by
  simp [centerZero, parametrized]
@[simp] theorem centerZero_i (x : R) : (centerZero x).i = -x := by
  simp [centerZero, parametrized]

theorem centerZero_isMagic (x : R) : IsMagic (centerZero x) := by
  exact parametrized_isMagic 0 x 1

theorem centerOne_isMagic (u v : R) : IsMagic (centerOne u v) := by
  exact parametrized_isMagic 1 u v

end Square3
end

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in

theorem neg_one_isSquare_iff_card_mod_four_ne_three :
    IsSquare (-1 : F) ↔ Fintype.card F % 4 ≠ 3 := by
  exact FiniteField.isSquare_neg_one_iff

end

section

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def quadraticCharC
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

@[simp]
theorem quadraticCharC_apply (x : F) :
    quadraticCharC F x = (quadraticChar F x : ℂ) := by
  simp [quadraticCharC]

theorem quadraticCharC_isQuadratic :
    (quadraticCharC F).IsQuadratic := by
  exact (quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)

theorem quadraticCharC_sq_eq_one :
    quadraticCharC F ^ 2 = 1 := by
  exact (quadraticCharC_isQuadratic (F := F)).sq_eq_one

theorem quadraticCharC_ne_one
    (hodd : ringChar F ≠ 2) :
    quadraticCharC F ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (F := F) hodd
  have heval :=
    congrArg (fun χ : MulChar F ℂ => χ (a : F)) h
  have hbad : ((-1 : ℤ) : ℂ) = 1 := by
    simpa [quadraticCharC, ha] using heval
  norm_num at hbad

omit [Fintype F] [DecidableEq F] in

private theorem mulChar_value_eq_neg_one_of_sq_eq_one
    (g : Fˣ)
    (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g)
    (θ : MulChar F ℂ)
    (hsq : θ ^ 2 = 1)
    (hne : θ ≠ 1) :
    θ (g : F) = -1 := by
  have hval2 : θ (g : F) ^ 2 = 1 := by
    have h :=
      congrArg (fun ξ : MulChar F ℂ => ξ (g : F)) hsq
    simpa [pow_two] using h
  have hvalne : θ (g : F) ≠ 1 := by
    intro hval
    apply hne
    apply (MulChar.eq_iff hg θ 1).2
    simpa using hval
  have hfac :
      (θ (g : F) - 1) * (θ (g : F) + 1) = 0 := by
    calc
      (θ (g : F) - 1) * (θ (g : F) + 1)
          = θ (g : F) ^ 2 - 1 := by ring
      _ = 0 := by rw [hval2]; ring
  rcases mul_eq_zero.mp hfac with h | h
  · exact False.elim (hvalne (sub_eq_zero.mp h))
  · linear_combination h

omit [DecidableEq F] in

theorem mulChar_eq_of_sq_eq_one_of_ne_one
    (χ ψ : MulChar F ℂ)
    (hχsq : χ ^ 2 = 1)
    (hψsq : ψ ^ 2 = 1)
    (hχne : χ ≠ 1)
    (hψne : ψ ≠ 1) :
    χ = ψ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  apply (MulChar.eq_iff hg χ ψ).2
  rw [mulChar_value_eq_neg_one_of_sq_eq_one
        (F := F) g hg χ hχsq hχne,
      mulChar_value_eq_neg_one_of_sq_eq_one
        (F := F) g hg ψ hψsq hψne]

omit [DecidableEq F] in

theorem exists_quartic_mulChar
    (hqmod : Fintype.card F % 4 = 1) :
    ∃ chi4 : MulChar F ℂ, orderOf chi4 = 4 := by
  have hdiv : 4 ∣ Fintype.card F - 1 := by
    omega
  exact MulChar.exists_mulChar_orderOf
    F hdiv (Complex.isPrimitiveRoot_exp 4 (by norm_num))

omit [Fintype F] [DecidableEq F] in
theorem quartic_ne_one
    {chi4 : MulChar F ℂ}
    (hchi4 : orderOf chi4 = 4) :
    chi4 ≠ 1 := by
  intro h
  have hone : orderOf chi4 = 1 := by
    rw [h]
    simp
  omega

omit [Fintype F] [DecidableEq F] in
theorem quartic_sq_ne_one
    {chi4 : MulChar F ℂ}
    (hchi4 : orderOf chi4 = 4) :
    chi4 ^ 2 ≠ 1 := by
  intro h
  have hdvd : orderOf chi4 ∣ 2 :=
    orderOf_dvd_of_pow_eq_one h
  rw [hchi4] at hdvd
  norm_num at hdvd

omit [Fintype F] [DecidableEq F] in
theorem quartic_fourth_eq_one
    {chi4 : MulChar F ℂ}
    (hchi4 : orderOf chi4 = 4) :
    chi4 ^ 4 = 1 := by
  have h := pow_orderOf_eq_one chi4
  simpa [hchi4] using h

theorem quartic_sq_eq_quadraticCharC
    (hodd : ringChar F ≠ 2)
    {chi4 : MulChar F ℂ}
    (hchi4 : orderOf chi4 = 4) :
    chi4 ^ 2 = quadraticCharC F := by
  apply mulChar_eq_of_sq_eq_one_of_ne_one
      (F := F) (chi4 ^ 2) (quadraticCharC F)
  · have h4 := quartic_fourth_eq_one (F := F) hchi4
    calc
      (chi4 ^ 2) ^ 2 = chi4 ^ (2 * 2) := by rw [pow_mul]
      _ = chi4 ^ 4 := by norm_num
      _ = 1 := h4
  · exact quadraticCharC_sq_eq_one (F := F)
  · exact quartic_sq_ne_one (F := F) hchi4
  · exact quadraticCharC_ne_one (F := F) hodd

theorem quadraticCharC_neg_one_eq_one_of_card_mod_four_one
    (_hodd : ringChar F ≠ 2)
    (hqmod : Fintype.card F % 4 = 1) :
    quadraticCharC F (-1) = 1 := by
  have hs : IsSquare (-1 : F) := by
    apply (FiniteField.isSquare_neg_one_iff (F := F)).2
    omega
  have hne : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hχ : quadraticChar F (-1) = 1 :=
    (quadraticChar_one_iff_isSquare hne).2 hs
  simp [quadraticCharC, hχ]

end

section
namespace Square3

variable {R : Type*} [CommRing R]

def centerOneCoeff (b : R) : Fin 9 → R :=
  ![1, -(1 + b), b, b - 1, 0, 1 - b, -b, 1 + b, -1]

def CenterOneGoodB (b : R) : Prop :=
  Function.Injective (centerOneCoeff b)

theorem centerOneLine_entry_formula (t b : R) (k : Fin 9) :
    (centerOneLine t b).entries k = 1 + centerOneCoeff b k * t := by
  fin_cases k <;>
    simp [centerOneCoeff, entries, centerOneLine, centerOne, parametrized] <;>
    ring

theorem centerOneLine_isMagic (t b : R) :
    (centerOneLine t b).IsMagic := by
  simpa [centerOneLine] using centerOne_isMagic t (b * t)

theorem centerOneLine_pairwiseDistinct
    [IsDomain R]
    {t b : R}
    (hb : CenterOneGoodB b)
    (ht : t ≠ 0) :
    (centerOneLine t b).PairwiseDistinct := by
  intro i j hij
  rw [centerOneLine_entry_formula, centerOneLine_entry_formula] at hij
  have hmul :
      centerOneCoeff b i * t = centerOneCoeff b j * t := by
    exact add_left_cancel hij
  have hcoeff :
      centerOneCoeff b i = centerOneCoeff b j := by
    exact mul_right_cancel₀ ht hmul
  exact hb hcoeff

theorem centerOneCoeff_ne_zero_of_good
    {b : R}
    (hb : CenterOneGoodB b)
    {k : Fin 9}
    (hk : k ≠ 4) :
    centerOneCoeff b k ≠ 0 := by
  intro hz
  have h4 : centerOneCoeff b (4 : Fin 9) = 0 := by
    simp [centerOneCoeff]
  have heq :
      centerOneCoeff b k = centerOneCoeff b (4 : Fin 9) := by
    simpa [h4] using hz
  exact hk (hb heq)

end Square3
end

section
namespace Square3

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def centerOneForbiddenB : Finset F :=
  {0, 1, -1, 2, -2, (1 : F) / 2, -(1 : F) / 2}

omit [Fintype F] in
@[simp]
theorem mem_centerOneForbiddenB (b : F) :
    b ∈ (centerOneForbiddenB : Finset F) ↔
      b = 0 ∨ b = 1 ∨ b = -1 ∨ b = 2 ∨ b = -2 ∨
      b = (1 : F) / 2 ∨ b = -(1 : F) / 2 := by
  simp [centerOneForbiddenB, or_assoc, or_comm]

omit [Fintype F] in

theorem centerOneForbiddenB_card_le :
    (centerOneForbiddenB : Finset F).card ≤ 7 := by
  classical
  unfold centerOneForbiddenB
  calc
    ({0, 1, -1, 2, -2, (1 : F) / 2, -(1 : F) / 2} : Finset F).card
        ≤ ({1, -1, 2, -2, (1 : F) / 2, -(1 : F) / 2} : Finset F).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ (({-1, 2, -2, (1 : F) / 2, -(1 : F) / 2} : Finset F).card + 1) + 1 := by
      exact Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ ≤ ((({2, -2, (1 : F) / 2, -(1 : F) / 2} : Finset F).card + 1) + 1) + 1 := by
      gcongr
      exact Finset.card_insert_le _ _
    _ ≤ (((({-2, (1 : F) / 2, -(1 : F) / 2} : Finset F).card + 1) + 1) + 1) + 1 := by
      gcongr
      exact Finset.card_insert_le _ _
    _ ≤ ((((({(1 : F) / 2, -(1 : F) / 2} : Finset F).card + 1) + 1) + 1) + 1) + 1 := by
      gcongr
      exact Finset.card_insert_le _ _
    _ ≤ (((((({-(1 : F) / 2} : Finset F).card + 1) + 1) + 1) + 1) + 1) + 1 := by
      gcongr
      exact Finset.card_insert_le _ _
    _ = 7 := by simp

theorem exists_not_mem_centerOneForbiddenB
    (hq : 7 < Fintype.card F) :
    ∃ b : F, b ∉ (centerOneForbiddenB : Finset F) := by
  by_contra h
  push Not at h
  have hall : (Finset.univ : Finset F) ⊆ centerOneForbiddenB := by
    intro b hb
    exact h b
  have hcard :
      Fintype.card F ≤ (centerOneForbiddenB : Finset F).card := by
    simpa using Finset.card_le_card hall
  have hseven := centerOneForbiddenB_card_le (F := F)
  omega

end Square3
end

section
namespace Square3

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section admissibleProof

omit [Fintype F] in

theorem centerOneGoodB_of_not_mem_forbidden
    (hodd : ringChar F ≠ 2)
    {b : F}
    (hb : b ∉ (centerOneForbiddenB : Finset F)) :
    CenterOneGoodB b := by
  have htwo : (2 : F) ≠ 0 := Ring.two_ne_zero hodd
  have hbn :
      b ≠ 0 ∧ b ≠ 1 ∧ b ≠ -1 ∧ b ≠ 2 ∧ b ≠ -2 ∧
      b ≠ (1 : F) / 2 ∧ b ≠ -(1 : F) / 2 := by
    simpa [centerOneForbiddenB, not_or] using hb
  rcases hbn with ⟨hb0, hb1, hbm1, hb2, hbm2, hbhalf, hbmhalf⟩

  have h2b0 : 2 * b ≠ (0 : F) := mul_ne_zero htwo hb0

  have h2b1 : 2 * b ≠ (1 : F) := by
    intro h
    apply hbhalf
    apply (eq_div_iff htwo).2
    simpa [mul_comm] using h

  have h2bm1 : 2 * b ≠ (-1 : F) := by
    intro h
    apply hbmhalf
    have heq : b = (-1 : F) / 2 := by
      apply (eq_div_iff htwo).2
      simpa [mul_comm] using h
    simpa [neg_div] using heq

  have h2b2 : 2 * b ≠ (2 : F) := by
    intro h
    apply hb1
    apply mul_left_cancel₀ htwo
    simpa using h

  have h2bm2 : 2 * b ≠ (-2 : F) := by
    intro h
    apply hbm1
    apply mul_left_cancel₀ htwo
    calc
      2 * b = -2 := h
      _ = 2 * (-1 : F) := by ring

  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [centerOneCoeff] at hij ⊢

  all_goals
    first
    | exact one_ne_zero (by linear_combination hij)
    | exact one_ne_zero (by linear_combination hij.symm)
    | exact hb0 (by linear_combination hij)
    | exact hb0 (by linear_combination hij.symm)
    | exact hb1 (by linear_combination hij)
    | exact hb1 (by linear_combination hij.symm)
    | exact hbm1 (by linear_combination hij)
    | exact hbm1 (by linear_combination hij.symm)
    | exact hb2 (by linear_combination hij)
    | exact hb2 (by linear_combination hij.symm)
    | exact hbm2 (by linear_combination hij)
    | exact hbm2 (by linear_combination hij.symm)
    | exact h2b0 (by linear_combination hij)
    | exact h2b0 (by linear_combination hij.symm)
    | exact h2b1 (by linear_combination hij)
    | exact h2b1 (by linear_combination hij.symm)
    | exact h2bm1 (by linear_combination hij)
    | exact h2bm1 (by linear_combination hij.symm)
    | exact h2b2 (by linear_combination hij)
    | exact h2b2 (by linear_combination hij.symm)
    | exact h2bm2 (by linear_combination hij)
    | exact h2bm2 (by linear_combination hij.symm)
    | exact htwo (by linear_combination hij)
    | exact htwo (by linear_combination hij.symm)

end admissibleProof

theorem exists_centerOneGoodB
    (hodd : ringChar F ≠ 2)
    (hq : 7 < Fintype.card F) :
    ∃ b : F, CenterOneGoodB b := by
  obtain ⟨b, hb⟩ := exists_not_mem_centerOneForbiddenB (F := F) hq
  exact ⟨b, centerOneGoodB_of_not_mem_forbidden (F := F) hodd hb⟩

end Square3
end

section
namespace Square3

variable {R : Type*} [CommRing R]

theorem centerOneLine_isMagicOfPowers
    [IsDomain R]
    (n : ℕ)
    {t b : R}
    (hb : CenterOneGoodB b)
    (ht : t ≠ 0)
    (hp : ∀ k : Fin 9, IsNthPower n (1 + centerOneCoeff b k * t)) :
    IsMagicOfPowers n (centerOneLine t b) := by
  refine ⟨centerOneLine_isMagic t b,
    centerOneLine_pairwiseDistinct hb ht, ?_⟩
  intro k
  rw [centerOneLine_entry_formula]
  exact hp k

end Square3
end

section
namespace Square3

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def centerOneBadT (b : F) : Finset F :=
  Finset.univ.image (fun k : Fin 9 => (-1 : F) / centerOneCoeff b k)

omit [Fintype F] in

theorem centerOneBadT_card_le (b : F) :
    (centerOneBadT b).card ≤ 9 := by
  classical
  calc
    (centerOneBadT b).card ≤ (Finset.univ : Finset (Fin 9)).card :=
      Finset.card_image_le
    _ = 9 := by simp

omit [Fintype F] in

theorem zero_mem_centerOneBadT (b : F) :
    0 ∈ centerOneBadT b := by
  classical
  refine Finset.mem_image.mpr ⟨(4 : Fin 9), by simp, ?_⟩
  simp [centerOneCoeff]

end Square3
end

section
namespace Square3

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] in

theorem ne_zero_of_not_mem_centerOneBadT
    {b t : F}
    (ht : t ∉ centerOneBadT b) :
    t ≠ 0 := by
  intro h
  subst t
  exact ht (zero_mem_centerOneBadT b)



end Square3
end

section
namespace Square3

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def centerOnePowerParameters (n : ℕ) (b : F) : Finset F := by
  classical
  exact Finset.univ.filter (fun t =>
    ∀ k : Fin 9, IsNthPower n (1 + centerOneCoeff b k * t))

omit [DecidableEq F] in
@[simp]
theorem mem_centerOnePowerParameters
    (n : ℕ) (b t : F) :
    t ∈ centerOnePowerParameters n b ↔
      ∀ k : Fin 9, IsNthPower n (1 + centerOneCoeff b k * t) := by
  classical
  simp [centerOnePowerParameters]

theorem exists_power_parameter_outside_bad
    {n : ℕ} {b : F}
    (hcard : 9 < (centerOnePowerParameters n b).card) :
    ∃ t : F,
      t ∈ centerOnePowerParameters n b ∧ t ∉ centerOneBadT b := by
  by_contra h
  push Not at h
  have hsub : centerOnePowerParameters n b ⊆ centerOneBadT b := by
    intro t ht
    exact h t ht
  have hle :
      (centerOnePowerParameters n b).card ≤ (centerOneBadT b).card :=
    Finset.card_le_card hsub
  have hbadcard := centerOneBadT_card_le b
  omega

theorem exists_centerOne_magic_of_powers_of_parameter
    (n : ℕ)
    {b t : F}
    (hb : CenterOneGoodB b)
    (htpow : t ∈ centerOnePowerParameters n b)
    (htbad : t ∉ centerOneBadT b) :
    ∃ M : Square3 F, IsMagicOfPowers n M := by
  refine ⟨centerOneLine t b, ?_⟩
  have ht0 : t ≠ 0 := ne_zero_of_not_mem_centerOneBadT htbad
  apply centerOneLine_isMagicOfPowers n hb ht0
  exact (mem_centerOnePowerParameters n b t).mp htpow

end Square3
end

section

theorem centerZero_numeric_bound {q : ℕ} (hq : 77 ≤ q) :
    (q : ℝ) - 3 - 2 * Real.sqrt (q : ℝ) > 56 := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hsqrt : (Real.sqrt (q : ℝ)) ^ 2 = (q : ℝ) := Real.sq_sqrt hq0
  have hsquare : 0 ≤ (Real.sqrt (q : ℝ) - 9) ^ 2 := sq_nonneg _
  have hqR : (77 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  nlinarith

theorem centerOne_numeric_bound {q : ℕ} (hq : 553736 ≤ q) :
    (q : ℝ) - 741 * Real.sqrt (q : ℝ) > 2332 := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hsqrt : (Real.sqrt (q : ℝ)) ^ 2 = (q : ℝ) := Real.sq_sqrt hq0
  have hsquare : 0 ≤ (Real.sqrt (q : ℝ) - 744) ^ 2 := sq_nonneg _
  have hqR : (553736 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  nlinarith

end

section

def centerOneC1 (d : ℕ) : ℝ :=
  (d : ℝ) ^ 7 * (7 * (d : ℝ) - 8) + 1

@[simp]
theorem centerOneC1_one : centerOneC1 1 = 0 := by
  norm_num [centerOneC1]

@[simp]
theorem centerOneC1_two : centerOneC1 2 = 769 := by
  norm_num [centerOneC1]

end

section
namespace Square3

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def HasCenterOneSquareCountBound (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∀ b : F, CenterOneGoodB b →
    (Fintype.card F : ℝ) - 28 -
        741 * Real.sqrt (Fintype.card F : ℝ)
      ≤ 256 * ((centerOnePowerParameters 2 b).card : ℝ)

end Square3
end

section
namespace Square3

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

end Square3
end

section

def powerIndex (n q : ℕ) : ℕ := Nat.gcd n (q - 1)

theorem powerIndex_pos
    {n q : ℕ}
    (hn : 0 < n) :
    0 < powerIndex n q := by
  unfold powerIndex
  exact Nat.gcd_pos_of_pos_left (q - 1) hn

end

section

open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in

theorem mulChar_eq_one_iff_power_order (chi : MulChar F ℂ) {x : F} (hx : x ≠ 0) :
    chi x = 1 ↔ IsNthPower (orderOf chi) x := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    let ev : MulChar F ℂ →* ℂ :=
      { toFun := fun tau => tau (g : F)
        map_one' := MulChar.one_apply_coe g
        map_mul' := fun _ _ => rfl }
    have hevinj : Function.Injective ev := fun tau psi he => (MulChar.eq_iff hg tau psi).mpr he
    have horder : orderOf (chi (g : F)) = orderOf chi := orderOf_injective ev hevinj chi
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff (Units.mk0 x hx) g).mp
      (mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 x hx)))
    have hxg : (g : F) ^ k = x := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using
        congrArg (fun u : Fˣ => (u : F)) hk
    have hdvd : orderOf chi ∣ k := by
      rw [← horder]
      exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hxg, h])
    refine ⟨(g : F) ^ (k / orderOf chi), ?_⟩
    rw [← pow_mul, Nat.div_mul_cancel hdvd, hxg]
  · rintro ⟨y, rfl⟩
    have hy : y ≠ 0 := by intro h; simp [h, chi.orderOf_pos.ne'] at hx
    rw [map_pow, ← chi.pow_apply' chi.orderOf_pos.ne', pow_orderOf_eq_one]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hy)

omit [DecidableEq F] in

theorem isNthPower_powerIndex_iff {n : ℕ} (hn : 0 < n) {x : F} (hx : x ≠ 0) :
    IsNthPower (powerIndex n (Fintype.card F)) x ↔ IsNthPower n x := by
  let q := Fintype.card F - 1
  let d := Nat.gcd n q
  have hd : 0 < d := Nat.gcd_pos_of_pos_left q hn
  constructor
  · rintro ⟨y, hy⟩
    change y ^ d = x at hy
    have hy0 : y ≠ 0 := by
      intro he
      rw [he, zero_pow hd.ne'] at hy
      exact hx hy.symm
    let u : Fˣ := Units.mk0 y hy0
    have huq : u ^ q = 1 := by
      apply Units.ext
      exact FiniteField.pow_card_sub_one_eq_one y hy0
    have hbez : u ^ d = (u ^ Nat.gcdA n q) ^ n := by
      rw [← zpow_natCast u d, Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul,
        zpow_mul, zpow_natCast, zpow_natCast, huq, one_zpow, mul_one]
      rw [← zpow_natCast u n, ← zpow_mul,
        ← zpow_natCast (u ^ Nat.gcdA n q) n, ← zpow_mul]
      congr 1
      ring
    refine ⟨((u ^ Nat.gcdA n q : Fˣ) : F), ?_⟩
    have hfield := congrArg (fun v : Fˣ => (v : F)) hbez
    simpa only [Units.val_pow_eq_pow_val, u, Units.val_mk0] using hfield.symm.trans hy
  · rintro ⟨y, rfl⟩
    refine ⟨y ^ (n / d), ?_⟩
    change (y ^ (n / d)) ^ d = y ^ n
    rw [← pow_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left n q)]

omit [DecidableEq F] in

theorem mulChar_eq_one_iff_nthPower {n : ℕ} (hn : 0 < n) (chi : MulChar F ℂ)
    (horder : orderOf chi = powerIndex n (Fintype.card F)) {x : F} (hx : x ≠ 0) :
    chi x = 1 ↔ IsNthPower n x := by
  rw [mulChar_eq_one_iff_power_order chi hx, horder, isNthPower_powerIndex_iff hn hx]


end

section

open scoped BigOperators Classical

def powerExponentSupport {r d : ℕ} (e : Fin r → Fin d) : Finset (Fin r) :=
  Finset.univ.filter (fun i => (e i : ℕ) ≠ 0)

@[simp]
theorem mem_powerExponentSupport {r d : ℕ} (e : Fin r → Fin d) (i : Fin r) :
    i ∈ powerExponentSupport e ↔ (e i : ℕ) ≠ 0 := by
  simp [powerExponentSupport]

end

section
namespace LN97

open Polynomial
open scoped BigOperators

section Rescale

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private def affineRescale (l : V →ₗ[F] F) (b : V) (c a : F) (x : V) : V :=
  x + ((a - 1) * (c + l x)) • b

private theorem affineRescale_comp (l : V →ₗ[F] F) (b : V) (hb : l b = 1)
    (c a d : F) (x : V) :
    affineRescale l b c a (affineRescale l b c d x) = affineRescale l b c (a * d) x := by
  simp only [affineRescale, map_add, map_smul, hb, smul_eq_mul, mul_one]
  rw [add_assoc, ← add_smul]
  congr 1
  congr 1
  ring

private def affineRescaleEquiv (l : V →ₗ[F] F) (b : V) (hb : l b = 1)
    (c : F) (u : Fˣ) : V ≃ V where
  toFun := affineRescale l b c u
  invFun := affineRescale l b c ↑u⁻¹
  left_inv x := by rw [affineRescale_comp l b hb]; simp [affineRescale]
  right_inv x := by rw [affineRescale_comp l b hb]; simp [affineRescale]

end Rescale

variable {F : Type*} [Field F]

noncomputable def monicOfCoeffs (n : ℕ) (v : Fin n → F) : Polynomial F :=
  X ^ n + ((degreeLTEquiv F n).symm v : Polynomial F)

noncomputable def monicOfCoeffsEquiv (n : ℕ) :
    (Fin n → F) ≃ {p : Polynomial F // p.Monic ∧ p.natDegree = n} :=
  (degreeLTEquiv F n).symm.toEquiv.trans (monicEquivDegreeLT n).symm

@[simp]
theorem monicOfCoeffsEquiv_val (n : ℕ) (v : Fin n → F) :
    (monicOfCoeffsEquiv n v).1 = monicOfCoeffs n v := rfl

theorem monicOfCoeffs_monic (n : ℕ) (v : Fin n → F) : (monicOfCoeffs n v).Monic :=
  (monicOfCoeffsEquiv n v).2.1

@[simp]
theorem monicOfCoeffs_natDegree (n : ℕ) (v : Fin n → F) :
    (monicOfCoeffs n v).natDegree = n := (monicOfCoeffsEquiv n v).2.2

@[simp]
theorem monicOfCoeffs_zero (v : Fin 0 → F) : monicOfCoeffs 0 v = 1 := by
  simp [monicOfCoeffs, degreeLTEquiv]

@[simp]
theorem monicOfCoeffs_one (v : Fin 1 → F) : monicOfCoeffs 1 v = X + C (v 0) := by
  simp [monicOfCoeffs, degreeLTEquiv]

private noncomputable def lowerEval (n : ℕ) (a : F) : (Fin n → F) →ₗ[F] F :=
  (Polynomial.leval a).comp
    ((degreeLT F n).subtype.comp (degreeLTEquiv F n).symm.toLinearMap)

private theorem monicOfCoeffs_eval (n : ℕ) (v : Fin n → F) (a : F) :
    (monicOfCoeffs n v).eval a = a ^ n + lowerEval n a v := by
  simp [monicOfCoeffs, lowerEval, Polynomial.leval_apply]

noncomputable def splitEvaluationWeight {r : ℕ} (roots : Fin r → F)
    (chars : Fin r → MulChar F ℂ) (g : Polynomial F) : ℂ :=
  ∏ i, chars i (g.eval (roots i))

@[simp]
theorem splitEvaluationWeight_one {r : ℕ} (roots : Fin r → F)
    (chars : Fin r → MulChar F ℂ) : splitEvaluationWeight roots chars 1 = 1 := by
  simp [splitEvaluationWeight]

theorem splitEvaluationWeight_mul {r : ℕ} (roots : Fin r → F)
    (chars : Fin r → MulChar F ℂ) (g h : Polynomial F) :
    splitEvaluationWeight roots chars (g * h) =
      splitEvaluationWeight roots chars g * splitEvaluationWeight roots chars h := by
  simp [splitEvaluationWeight, Finset.prod_mul_distrib]

theorem exists_monic_rescale {r n : ℕ} (roots : Fin r → F)
    (hinj : Function.Injective roots) (hn : r ≤ n) (j : Fin r) (u : Fˣ) :
    ∃ e : (Fin n → F) ≃ (Fin n → F), ∀ v i,
      (monicOfCoeffs n (e v)).eval (roots i) =
        if i = j then (u : F) * (monicOfCoeffs n v).eval (roots i)
        else (monicOfCoeffs n v).eval (roots i) := by
  classical
  let p := Lagrange.basis Finset.univ roots j
  have hp : p ∈ degreeLT F n := by
    rw [mem_degreeLT]
    have hdegree := Lagrange.degree_basis hinj.injOn (Finset.mem_univ j)
    simp only [Finset.card_univ, Fintype.card_fin] at hdegree
    change p.degree = _ at hdegree
    rw [hdegree]
    exact_mod_cast (show r - 1 < n by have := j.isLt; omega)
  let b : Fin n → F := degreeLTEquiv F n ⟨p, hp⟩
  have hb (i : Fin r) : lowerEval n (roots i) b = if i = j then 1 else 0 := by
    change (Polynomial.eval (roots i) ((degreeLTEquiv F n).symm b : Polynomial F)) = _
    rw [show (degreeLTEquiv F n).symm b = ⟨p, hp⟩ from
      (degreeLTEquiv F n).symm_apply_apply _]
    change p.eval (roots i) = _
    split_ifs with hij
    · subst i
      exact Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ j)
    · exact Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)
  have hbj : lowerEval n (roots j) b = 1 := by simpa using hb j
  let e := affineRescaleEquiv (lowerEval n (roots j)) b hbj (roots j ^ n) u
  refine ⟨e, ?_⟩
  intro v i
  simp only [monicOfCoeffs_eval]
  change roots i ^ n + lowerEval n (roots i)
    (v + (((u : F) - 1) * (roots j ^ n + lowerEval n (roots j) v)) • b) = _
  rw [map_add, map_smul, hb]
  split_ifs with hij
  · subst i
    simp only [smul_eq_mul, mul_one]
    ring
  · simp

section Finite

variable [Fintype F]

theorem sum_splitEvaluationWeight_monic_eq_zero {r n : ℕ}
    (roots : Fin r → F) (hinj : Function.Injective roots)
    (chars : Fin r → MulChar F ℂ) (hn : r ≤ n)
    (hchars : ∃ j, chars j ≠ 1) :
    ∑ v : Fin n → F, splitEvaluationWeight roots chars (monicOfCoeffs n v) = 0 := by
  classical
  obtain ⟨j, hj⟩ := hchars
  obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hj
  obtain ⟨e, he⟩ := exists_monic_rescale roots hinj hn j u
  apply eq_zero_of_mul_eq_self_left hu
  calc
    _ = ∑ v : Fin n → F, splitEvaluationWeight roots chars (monicOfCoeffs n (e v)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      simp only [splitEvaluationWeight]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i => chars i ((monicOfCoeffs n (e v)).eval (roots i)))
          (Finset.mem_univ j), he v j, if_pos rfl, map_mul]
      have hrest : (∏ i ∈ Finset.univ.erase j, chars i ((monicOfCoeffs n (e v)).eval (roots i))) =
          ∏ i ∈ Finset.univ.erase j, chars i ((monicOfCoeffs n v).eval (roots i)) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [he v i, if_neg (Finset.mem_erase.mp hi).1]
      rw [hrest]
      ring
    _ = _ := e.sum_comp (fun v => splitEvaluationWeight roots chars (monicOfCoeffs n v))

end Finite
end LN97
end

section
namespace LN97

open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F]

noncomputable def splitWeightPhase {r : ℕ} (chars : Fin r → MulChar F ℂ) : ℂ :=
  ∏ i, chars i (-1)

noncomputable def splitDegreeWeight {r : ℕ} (roots : Fin r → F)
    (chars : Fin r → MulChar F ℂ) (n : ℕ) (g : Polynomial F) : ℂ :=
  splitWeightPhase chars ^ n * splitEvaluationWeight roots chars g

omit [Fintype F] in
theorem splitDegreeWeight_mul {r : ℕ} (roots : Fin r → F)
    (chars : Fin r → MulChar F ℂ) (n k : ℕ) (g h : Polynomial F) :
    splitDegreeWeight roots chars (n + k) (g * h) =
      splitDegreeWeight roots chars n g * splitDegreeWeight roots chars k h := by
  simp only [splitDegreeWeight, pow_add, splitEvaluationWeight_mul]
  ring

noncomputable def splitLCoeff {r : ℕ} (roots : Fin r → F)
    (chars : Fin r → MulChar F ℂ) (n : ℕ) : ℂ :=
  ∑ v : Fin n → F, splitDegreeWeight roots chars n (monicOfCoeffs n v)

@[simp]
theorem splitLCoeff_zero {r : ℕ} (roots : Fin r → F)
    (chars : Fin r → MulChar F ℂ) : splitLCoeff roots chars 0 = 1 := by
  simp [splitLCoeff, splitDegreeWeight]

theorem splitLCoeff_eq_zero {r n : ℕ} (roots : Fin r → F)
    (hinj : Function.Injective roots) (chars : Fin r → MulChar F ℂ)
    (hchars : ∃ j, chars j ≠ 1) (hn : r ≤ n) : splitLCoeff roots chars n = 0 := by
  simp only [splitLCoeff, splitDegreeWeight, ← Finset.mul_sum,
    sum_splitEvaluationWeight_monic_eq_zero roots hinj chars hn hchars, mul_zero]

theorem splitLCoeff_one {r : ℕ} (roots : Fin r → F)
    (chars : Fin r → MulChar F ℂ) :
    splitLCoeff roots chars 1 = ∑ t : F, ∏ i, chars i (t - roots i) := by
  classical
  have hlinear (v : Fin 1 → F) :
      splitDegreeWeight roots chars 1 (monicOfCoeffs 1 v) =
        ∏ i, chars i (-(v 0) - roots i) := by
    simp only [splitDegreeWeight, pow_one, splitEvaluationWeight, monicOfCoeffs_one,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      splitWeightPhase, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← map_mul]
    congr 1
    ring
  simp only [splitLCoeff, hlinear]
  let e : (Fin 1 → F) ≃ F := (Equiv.funUnique (Fin 1) F).trans (Equiv.neg F)
  exact e.sum_comp (fun t => ∏ i, chars i (t - roots i))

noncomputable def splitLPolynomial {r : ℕ} (roots : Fin r → F)
    (chars : Fin r → MulChar F ℂ) : Polynomial ℂ :=
  ∑ n ∈ Finset.range r, Polynomial.monomial n (splitLCoeff roots chars n)

theorem splitLPolynomial_coeff {r : ℕ} (roots : Fin r → F)
    (hinj : Function.Injective roots) (chars : Fin r → MulChar F ℂ)
    (hchars : ∃ j, chars j ≠ 1) (n : ℕ) :
    (splitLPolynomial roots chars).coeff n = splitLCoeff roots chars n := by
  classical
  simp only [splitLPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hn : n < r
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn
      simp [hbn]
    · intro h
      exact (h (Finset.mem_range.mpr hn)).elim
  · rw [splitLCoeff_eq_zero roots hinj chars hchars (by omega)]
    apply Finset.sum_eq_zero
    intro b hb
    have hbn : b ≠ n := by have := Finset.mem_range.mp hb; omega
    simp [hbn]

theorem splitLPolynomial_degree_lt {r : ℕ} (roots : Fin r → F)
    (chars : Fin r → MulChar F ℂ) : (splitLPolynomial roots chars).degree < r := by
  apply Polynomial.mem_degreeLT.mp
  apply (Polynomial.degreeLT ℂ r).sum_mem
  intro n hn
  apply Polynomial.mem_degreeLT.mpr
  exact (Polynomial.degree_monomial_le _ _).trans_lt
    (by exact_mod_cast Finset.mem_range.mp hn)

theorem splitLPolynomial_coeff_zero {r : ℕ} (roots : Fin r → F)
    (hinj : Function.Injective roots) (chars : Fin r → MulChar F ℂ)
    (hchars : ∃ j, chars j ≠ 1) : (splitLPolynomial roots chars).coeff 0 = 1 := by
  rw [splitLPolynomial_coeff roots hinj chars hchars, splitLCoeff_zero]

theorem splitLPolynomial_ne_zero {r : ℕ} (roots : Fin r → F)
    (hinj : Function.Injective roots) (chars : Fin r → MulChar F ℂ)
    (hchars : ∃ j, chars j ≠ 1) : splitLPolynomial roots chars ≠ 0 := by
  intro h
  have hc := splitLPolynomial_coeff_zero roots hinj chars hchars
  simp [h] at hc

theorem splitLPolynomial_natDegree_le {r : ℕ} (roots : Fin r → F)
    (hinj : Function.Injective roots) (chars : Fin r → MulChar F ℂ)
    (hchars : ∃ j, chars j ≠ 1) : (splitLPolynomial roots chars).natDegree ≤ r - 1 := by
  have h := splitLPolynomial_degree_lt roots chars
  rw [Polynomial.degree_eq_natDegree (splitLPolynomial_ne_zero roots hinj chars hchars)] at h
  have hn : (splitLPolynomial roots chars).natDegree < r := by exact_mod_cast h
  omega

end LN97
end

section
namespace LN97

open Polynomial
open scoped BigOperators

theorem exists_reciprocal_roots (P : Polynomial ℂ) (hP : P.coeff 0 = 1) :
    ∃ (d : ℕ) (alpha : Fin d → ℂ), d = P.natDegree ∧
      P = ∏ i, (1 - C (alpha i) * X) := by
  classical
  have hP0 : P ≠ 0 := by intro hz; simp [hz] at hP
  have hzero : P.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hP]
  let l := P.roots.toList
  let a : Fin l.length → ℂ := l.get
  have hdegree : l.length = P.natDegree := by
    simpa [l] using (IsAlgClosed.card_roots_eq_natDegree (p := P))
  have hmem (i : Fin l.length) : a i ∈ P.roots := by
    exact Multiset.mem_toList.mp (List.get_mem l i)
  have hne (i : Fin l.length) : a i ≠ 0 := by
    intro hz
    have he := (Polynomial.mem_roots hP0).mp (hmem i)
    rw [Polynomial.IsRoot, hz, hzero] at he
    exact one_ne_zero he
  have hprod : (∏ i, (X - C (a i))) = (P.roots.map (fun x => X - C x)).prod := by
    rw [show (∏ i, (X - C (a i))) = (l.map (fun x => X - C x)).prod from
      Fin.prod_univ_fun_getElem l (fun x => X - C x)]
    change (Multiset.map (fun x => X - C x) (l : Multiset ℂ)).prod = _
    rw [show (l : Multiset ℂ) = P.roots from Multiset.coe_toList _]
  have hfactor : P = C P.leadingCoeff * ∏ i, (X - C (a i)) := by
    rw [hprod]
    exact (IsAlgClosed.splits P).eq_prod_roots
  have hconst : P.leadingCoeff * ∏ i, -a i = 1 := by
    have h := congrArg (Polynomial.eval (0 : ℂ)) hfactor
    simpa only [hzero, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, zero_sub] using h.symm
  refine ⟨l.length, fun i => (a i)⁻¹, hdegree, ?_⟩
  calc
    P = C P.leadingCoeff * ∏ i, (C (-a i) * (1 - C ((a i)⁻¹) * X)) := by
      conv_lhs => rw [hfactor]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ (hne i)]
      simp [sub_eq_add_neg, add_comm]
    _ = C (P.leadingCoeff * ∏ i, -a i) * ∏ i, (1 - C ((a i)⁻¹) * X) := by
      rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, ← map_mul]
    _ = _ := by rw [hconst]; simp

variable {F : Type*} [Field F] [Fintype F]

theorem splitLPolynomial_exists_reciprocal_roots {r : ℕ} (roots : Fin r → F)
    (hinj : Function.Injective roots) (chars : Fin r → MulChar F ℂ)
    (hchars : ∃ j, chars j ≠ 1) :
    ∃ (d : ℕ) (alpha : Fin d → ℂ), d ≤ r - 1 ∧
      splitLPolynomial roots chars = ∏ i, (1 - C (alpha i) * X) := by
  obtain ⟨d, alpha, hd, hfactor⟩ := exists_reciprocal_roots
    (splitLPolynomial roots chars) (splitLPolynomial_coeff_zero roots hinj chars hchars)
  exact ⟨d, alpha, hd ▸ splitLPolynomial_natDegree_le roots hinj chars hchars, hfactor⟩

end LN97
end

section
namespace LN97

open scoped BigOperators

noncomputable def formalLogDerivative (P : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.derivative ℂ P * P⁻¹

theorem formalLogDerivative_mul (P Q : PowerSeries ℂ)
    (hP : PowerSeries.constantCoeff P ≠ 0) (hQ : PowerSeries.constantCoeff Q ≠ 0) :
    formalLogDerivative (P * Q) = formalLogDerivative P + formalLogDerivative Q := by
  simp only [formalLogDerivative, Derivation.leibniz, smul_eq_mul, PowerSeries.mul_inv_rev]
  calc
    _ = (PowerSeries.derivative ℂ P * P⁻¹) * (Q * Q⁻¹) +
        (PowerSeries.derivative ℂ Q * Q⁻¹) * (P * P⁻¹) := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel P hP, PowerSeries.mul_inv_cancel Q hQ]; ring

@[simp]
theorem formalLogDerivative_one : formalLogDerivative 1 = 0 := by
  simp [formalLogDerivative, Derivation.map_one_eq_zero]

noncomputable def reciprocalFactor (a : ℂ) : PowerSeries ℂ :=
  1 - PowerSeries.C a * PowerSeries.X

theorem reciprocalFactor_constantCoeff (a : ℂ) :
    PowerSeries.constantCoeff (reciprocalFactor a) = 1 := by simp [reciprocalFactor]

theorem reciprocalFactor_inv (a : ℂ) :
    (reciprocalFactor a)⁻¹ = PowerSeries.mk (fun n => a ^ n) := by
  symm
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp [reciprocalFactor])).mpr
  ext n
  rw [reciprocalFactor, mul_sub, mul_one]
  have heq : PowerSeries.mk (fun n => a ^ n) * (PowerSeries.C a * PowerSeries.X) =
      PowerSeries.C a * PowerSeries.mk (fun n => a ^ n) * PowerSeries.X := by ring
  rw [heq, map_sub]
  cases n with
  | zero => simp [PowerSeries.coeff_mk]
  | succ n =>
    rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]
    simp [PowerSeries.coeff_mk, pow_succ, mul_comm]

private theorem reciprocalFactor_logDerivative_coeff (a : ℂ) (n : ℕ) :
    PowerSeries.coeff n (formalLogDerivative (reciprocalFactor a)) = -a ^ (n + 1) := by
  have hd : PowerSeries.derivative ℂ (reciprocalFactor a) = -PowerSeries.C a := by
    simp [reciprocalFactor, map_sub, Derivation.leibniz, Derivation.map_one_eq_zero,
      PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul]
  rw [formalLogDerivative, hd, reciprocalFactor_inv, neg_mul, map_neg,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  simp [pow_succ, mul_comm]

private theorem formalLogDerivative_prod_reciprocalFactors
    {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    formalLogDerivative (∏ i ∈ s, reciprocalFactor (a i)) =
      ∑ i ∈ s, formalLogDerivative (reciprocalFactor (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      formalLogDerivative_mul, ih]
    · simp [reciprocalFactor_constantCoeff]
    · simp [map_prod, reciprocalFactor_constantCoeff]

theorem logDerivative_coeff_eq_neg_powerSum
    {d : ℕ} (alpha : Fin d → ℂ) (P : Polynomial ℂ)
    (hP : P = ∏ i, (1 - Polynomial.C (alpha i) * Polynomial.X)) (n : ℕ) :
    PowerSeries.coeff n (formalLogDerivative (P : PowerSeries ℂ)) =
      -(∑ i, alpha i ^ (n + 1)) := by
  have hcoe : (P : PowerSeries ℂ) = ∏ i, reciprocalFactor (alpha i) := by
    rw [hP]
    change Polynomial.coeToPowerSeries.ringHom
      (∏ i : Fin d, (1 - Polynomial.C (alpha i) * Polynomial.X)) = _
    rw [map_prod]
    simp [reciprocalFactor]
  rw [hcoe, formalLogDerivative_prod_reciprocalFactors, map_sum]
  simp only [reciprocalFactor_logDerivative_coeff, Finset.sum_neg_distrib]

theorem logDerivative_coeff_zero (P : Polynomial ℂ) (hP : P.coeff 0 = 1) :
    PowerSeries.coeff 0 (formalLogDerivative (P : PowerSeries ℂ)) = P.coeff 1 := by
  rw [formalLogDerivative, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul, PowerSeries.constantCoeff_inv, Polynomial.constantCoeff_coe, hP]
  simp only [inv_one, mul_one]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative,
    Polynomial.coeff_coe]
  simp

variable {F : Type*} [Field F] [Fintype F]

noncomputable def splitLTrace {r : ℕ} (roots : Fin r → F)
    (chars : Fin r → MulChar F ℂ) (s : ℕ) : ℂ :=
  PowerSeries.coeff (s - 1) (formalLogDerivative (splitLPolynomial roots chars : PowerSeries ℂ))

theorem splitLTrace_one {r : ℕ} (roots : Fin r → F)
    (hinj : Function.Injective roots) (chars : Fin r → MulChar F ℂ)
    (hchars : ∃ j, chars j ≠ 1) :
    splitLTrace roots chars 1 = ∑ t : F, ∏ i, chars i (t - roots i) := by
  simp only [splitLTrace, Nat.sub_self]
  rw [logDerivative_coeff_zero _ (splitLPolynomial_coeff_zero roots hinj chars hchars),
    splitLPolynomial_coeff roots hinj chars hchars, splitLCoeff_one]

theorem splitLTrace_exists_powerSum_representation {r : ℕ} (roots : Fin r → F)
    (hinj : Function.Injective roots) (chars : Fin r → MulChar F ℂ)
    (hchars : ∃ j, chars j ≠ 1) :
    ∃ (d : ℕ) (alpha : Fin d → ℂ), d ≤ r - 1 ∧
      ∀ s : ℕ, 0 < s → splitLTrace roots chars s = -(∑ i, alpha i ^ s) := by
  obtain ⟨d, alpha, hd, hfactor⟩ := splitLPolynomial_exists_reciprocal_roots roots hinj chars hchars
  refine ⟨d, alpha, hd, ?_⟩
  intro s hs
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  simpa only [splitLTrace, Nat.succ_eq_add_one, Nat.add_sub_cancel] using
    logDerivative_coeff_eq_neg_powerSum alpha _ hfactor n

end LN97
end

section
namespace LN97

variable {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E]

noncomputable def normLift (chi : MulChar F ℂ) : MulChar E ℂ where
  toMonoidHom := chi.toMonoidHom.comp (Algebra.norm F)
  map_nonunit' x hx := by
    have hx0 : x = 0 := by simpa only [isUnit_iff_ne_zero, not_not] using hx
    change chi (Algebra.norm F x) = 0
    rw [hx0, Algebra.norm_zero, MulChar.map_zero]

@[simp]
theorem normLift_apply (chi : MulChar F ℂ) (x : E) :
    normLift (E := E) chi x = chi (Algebra.norm F x) := rfl

@[simp]
theorem normLift_one : normLift (F := F) (E := E) 1 = 1 := by
  apply MulChar.ext'
  intro x
  by_cases hx : x = 0
  · simp [hx, MulChar.map_zero]
  · have hn : Algebra.norm F x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
    simp only [normLift_apply, MulChar.one_apply (isUnit_iff_ne_zero.mpr hn),
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]

@[simp]
theorem normLift_mul (chi psi : MulChar F ℂ) :
    normLift (E := E) (chi * psi) = normLift (E := E) chi * normLift (E := E) psi := by
  apply MulChar.ext'
  intro x
  simp

noncomputable def normLiftHom : MulChar F ℂ →* MulChar E ℂ where
  toFun := normLift
  map_one' := normLift_one
  map_mul' := normLift_mul

@[simp]
theorem normLift_pow (chi : MulChar F ℂ) (n : ℕ) :
    normLift (E := E) (chi ^ n) = normLift (E := E) chi ^ n :=
  map_pow (normLiftHom (F := F) (E := E)) chi n

theorem normLift_injective : Function.Injective (normLift (F := F) (E := E)) := by
  intro chi psi h
  apply MulChar.ext'
  intro x
  obtain ⟨y, hy⟩ := FiniteField.norm_surjective F E x
  have he := congrArg (fun theta : MulChar E ℂ => theta y) h
  simpa only [normLift_apply, hy] using he

@[simp]
theorem normLift_orderOf (chi : MulChar F ℂ) :
    orderOf (normLift (E := E) chi) = orderOf chi :=
  orderOf_injective (normLiftHom (F := F) (E := E)) normLift_injective chi

theorem normLift_ne_one {chi : MulChar F ℂ} (hchi : chi ≠ 1) :
    normLift (E := E) chi ≠ 1 := by
  intro h
  apply hchi
  apply normLift_injective (E := E)
  simpa using h

variable [Fintype F] [DecidableEq F] [DecidableEq E]

theorem normLift_quadraticCharC (hodd : ringChar F ≠ 2) :
    normLift (E := E) (quadraticCharC F) = quadraticCharC E := by
  have hoddE : ringChar E ≠ 2 := by rwa [← Algebra.ringChar_eq F E]
  apply mulChar_eq_of_sq_eq_one_of_ne_one (F := E)
    (normLift (E := E) (quadraticCharC F)) (quadraticCharC E)
  · change normLiftHom (F := F) (E := E) (quadraticCharC F) ^ 2 = 1
    rw [← map_pow, quadraticCharC_sq_eq_one, map_one]
  · exact quadraticCharC_sq_eq_one
  · exact normLift_ne_one (quadraticCharC_ne_one hodd)
  · exact quadraticCharC_ne_one hoddE

end LN97
end

section
namespace LN97

open scoped BigOperators Classical
open Polynomial IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

theorem norm_eq_minpoly_constant (x : E) :
    Algebra.norm F x =
      ((-1 : F) ^ (minpoly F x).natDegree * (minpoly F x).coeff 0) ^
        (Module.finrank F E / (minpoly F x).natDegree) := by
  have hx := IsIntegral.of_finite F x
  have hd : 0 < (minpoly F x).natDegree := minpoly.natDegree_pos hx
  have hr : Module.finrank F E / (minpoly F x).natDegree =
      Module.finrank F⟮x⟯ E := by
    rw [← adjoin.finrank hx, ← Module.finrank_mul_finrank F F⟮x⟯ E]
    exact Nat.mul_div_right _ (by rwa [adjoin.finrank hx])
  rw [hr, Algebra.norm_eq_norm_adjoin F x, ← adjoin.powerBasis_gen hx,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_dim,
    adjoin.powerBasis_gen, IntermediateField.minpoly_gen]

theorem norm_sub_algebraMap_eq_minpoly_eval (x : E) (a : F) :
    Algebra.norm F (x - algebraMap F E a) =
      ((-1 : F) ^ (minpoly F x).natDegree * (minpoly F x).eval a) ^
        (Module.finrank F E / (minpoly F x).natDegree) := by
  rw [norm_eq_minpoly_constant, minpoly.sub_algebraMap]
  simp only [natDegree_comp, natDegree_X_add_C, mul_one,
    coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]

variable [Fintype F] [Fintype E]

noncomputable def splitExtensionSum {r : ℕ} (roots : Fin r → F)
    (chars : Fin r → MulChar F ℂ) : ℂ :=
  ∑ x : E, ∏ i, normLift (E := E) (chars i) (x - algebraMap F E (roots i))

omit [Fintype F] in

theorem splitExtensionSummand_eq_minpoly_weight {r : ℕ} (roots : Fin r → F)
    (chars : Fin r → MulChar F ℂ) (x : E) :
    (∏ i, normLift (E := E) (chars i) (x - algebraMap F E (roots i))) =
      splitDegreeWeight roots chars (minpoly F x).natDegree (minpoly F x) ^
        (Module.finrank F E / (minpoly F x).natDegree) := by
  simp only [normLift_apply, norm_sub_algebraMap_eq_minpoly_eval,
    map_pow, map_mul, Finset.prod_pow, Finset.prod_mul_distrib,
    splitDegreeWeight, splitWeightPhase, splitEvaluationWeight]

noncomputable def extensionMinimalPolynomials : Finset (Polynomial F) := by
  classical
  exact Finset.univ.image (minpoly F : E → Polynomial F)

omit [Fintype F] in

theorem mem_extensionMinimalPolynomials_iff (p : Polynomial F) :
    p ∈ extensionMinimalPolynomials (F := F) (E := E) ↔
      p.Monic ∧ Irreducible p ∧ p.natDegree ∣ Module.finrank F E := by
  classical
  constructor
  · intro hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    have hx := IsIntegral.of_finite F x
    exact ⟨minpoly.monic hx, minpoly.irreducible hx, minpoly.degree_dvd hx⟩
  · rintro ⟨hmon, hirr, hd⟩
    letI : Fact (Irreducible p) := ⟨hirr⟩
    have hr : Module.finrank F (AdjoinRoot p) = p.natDegree :=
      (AdjoinRoot.powerBasis hirr.ne_zero).finrank
    obtain ⟨phi⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
      (F := F) (K := AdjoinRoot p) (L := E) (hr.symm ▸ hd)
    have he := minpoly.eq_of_irreducible hirr (AdjoinRoot.aeval_algHom_eq_zero p phi)
    apply Finset.mem_image.mpr
    refine ⟨phi (AdjoinRoot.root p), Finset.mem_univ _, ?_⟩
    simpa only [hmon.leadingCoeff, inv_one, C_1, mul_one] using he.symm

theorem card_minpoly_fiber (p : Polynomial F)
    (hp : p ∈ extensionMinimalPolynomials (F := F) (E := E)) :
    (Finset.univ.filter (fun x : E => minpoly F x = p)).card = p.natDegree := by
  classical
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
  have hx := IsIntegral.of_finite F x
  have hmon := minpoly.monic hx
  have hirr := minpoly.irreducible hx
  have hnz : (minpoly F x).map (algebraMap F E) ≠ 0 :=
    (hmon.map _).ne_zero
  have hfiber : Finset.univ.filter (fun y : E => minpoly F y = minpoly F x) =
      ((minpoly F x).map (algebraMap F E)).roots.toFinset := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Multiset.mem_toFinset, mem_roots hnz, IsRoot.def, eval_map_algebraMap]
    constructor
    · intro h
      rw [← h]
      exact minpoly.aeval F y
    · intro h
      have he := minpoly.eq_of_irreducible hirr h
      simpa only [hmon.leadingCoeff, inv_one, C_1, mul_one] using he.symm
  rw [hfiber, Multiset.card_toFinset,
    Multiset.dedup_eq_self.mpr (nodup_roots
      (PerfectField.separable_of_irreducible hirr).map),
    ← (Normal.splits (inferInstance : Normal F E) x).natDegree_eq_card_roots,
    natDegree_map]

theorem splitExtensionSum_eq_sum_minpoly_weights {r : ℕ} (roots : Fin r → F)
    (chars : Fin r → MulChar F ℂ) :
    splitExtensionSum (E := E) roots chars =
      ∑ p ∈ extensionMinimalPolynomials (F := F) (E := E),
        (p.natDegree : ℂ) *
          splitDegreeWeight roots chars p.natDegree p ^
            (Module.finrank F E / p.natDegree) := by
  classical
  unfold splitExtensionSum
  simp_rw [splitExtensionSummand_eq_minpoly_weight]
  rw [← Finset.sum_fiberwise_of_maps_to'
    (s := Finset.univ) (t := extensionMinimalPolynomials (F := F) (E := E))
    (g := minpoly F) (fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    (fun p : Polynomial F => splitDegreeWeight roots chars p.natDegree p ^
      (Module.finrank F E / p.natDegree))]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_const, nsmul_eq_mul, card_minpoly_fiber p hp]

end LN97
end

section
namespace LN97

open scoped BigOperators Classical

noncomputable def eulerFactor (d : ℕ) (a : ℂ) : PowerSeries ℂ :=
  1 - PowerSeries.C a * PowerSeries.X ^ d

theorem eulerFactor_constantCoeff {d : ℕ} (hd : 0 < d) (a : ℂ) :
    PowerSeries.constantCoeff (eulerFactor d a) = 1 := by
  simp [eulerFactor, Nat.ne_of_gt hd]

theorem formalLogDerivative_inv (P : PowerSeries ℂ)
    (hP : PowerSeries.constantCoeff P ≠ 0) :
    formalLogDerivative P⁻¹ = -formalLogDerivative P := by
  have h := formalLogDerivative_mul P P⁻¹ hP (by simpa using hP)
  rw [PowerSeries.mul_inv_cancel P hP, formalLogDerivative_one] at h
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using h.symm)

theorem eulerFactor_inv_coeff {d : ℕ} (hd : 0 < d) (a : ℂ) (n : ℕ) :
    PowerSeries.coeff n (eulerFactor d a)⁻¹ =
      if d ∣ n then a ^ (n / d) else 0 := by
  have hexpand : PowerSeries.expand d (Nat.ne_of_gt hd) (reciprocalFactor a) =
      eulerFactor d a := by
    simp [reciprocalFactor, eulerFactor, map_sub, PowerSeries.expand_C]
  have hinv : (eulerFactor d a)⁻¹ =
      PowerSeries.expand d (Nat.ne_of_gt hd) (PowerSeries.mk (fun k => a ^ k)) := by
    symm
    apply (PowerSeries.eq_inv_iff_mul_eq_one (by rw [eulerFactor_constantCoeff hd]; norm_num)).mpr
    rw [← hexpand, ← reciprocalFactor_inv, ← map_mul,
      PowerSeries.inv_mul_cancel _ (by rw [reciprocalFactor_constantCoeff]; norm_num), map_one]
  rw [hinv, PowerSeries.coeff_expand]
  simp only [PowerSeries.coeff_mk]

private theorem X_mul_eulerFactor_logDerivative {d : ℕ} (hd : 0 < d) (a : ℂ) :
    PowerSeries.X * formalLogDerivative (eulerFactor d a) =
      PowerSeries.C (d : ℂ) * (1 - (eulerFactor d a)⁻¹) := by
  have hpow : (PowerSeries.X : PowerSeries ℂ) ^ (d - 1) * PowerSeries.X =
      PowerSeries.X ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hderiv : PowerSeries.X * PowerSeries.derivative ℂ (eulerFactor d a) =
      PowerSeries.C (d : ℂ) * (eulerFactor d a - 1) := by
    simp only [eulerFactor, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz,
      PowerSeries.derivative_C, PowerSeries.derivative_pow, PowerSeries.derivative_X,
      smul_eq_mul, mul_zero, add_zero, mul_one, zero_sub]
    rw [show (d : PowerSeries ℂ) = PowerSeries.C (d : ℂ) by simp]
    calc
      _ = -(PowerSeries.C (d : ℂ) * PowerSeries.C a *
        (PowerSeries.X ^ (d - 1) * PowerSeries.X)) := by ring
      _ = _ := by rw [hpow]; ring
  rw [formalLogDerivative, ← mul_assoc, hderiv]
  have hc : PowerSeries.constantCoeff (eulerFactor d a) ≠ 0 := by
    rw [eulerFactor_constantCoeff hd]; norm_num
  calc
    _ = PowerSeries.C (d : ℂ) *
        ((eulerFactor d a) * (eulerFactor d a)⁻¹ - (eulerFactor d a)⁻¹) := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel _ hc]

theorem eulerFactor_inv_logDerivative_coeff {d s : ℕ} (hd : 0 < d) (hs : 0 < s) (a : ℂ) :
    PowerSeries.coeff (s - 1) (formalLogDerivative (eulerFactor d a)⁻¹) =
      if d ∣ s then (d : ℂ) * a ^ (s / d) else 0 := by
  have hc : PowerSeries.constantCoeff (eulerFactor d a) ≠ 0 := by
    rw [eulerFactor_constantCoeff hd]; norm_num
  have he := congrArg (PowerSeries.coeff s) (X_mul_eulerFactor_logDerivative hd a)
  rw [show s = (s - 1) + 1 from (Nat.sub_add_cancel hs).symm,
    PowerSeries.coeff_succ_X_mul] at he
  rw [Nat.sub_add_cancel hs, PowerSeries.coeff_C_mul, map_sub,
    PowerSeries.coeff_one, if_neg (Nat.ne_of_gt hs), zero_sub, eulerFactor_inv_coeff hd] at he
  rw [formalLogDerivative_inv _ hc, map_neg, he]
  split_ifs <;> ring

theorem eulerFactor_logDerivative_coeff {d s : ℕ} (hd : 0 < d) (hs : 0 < s) (a : ℂ) :
    PowerSeries.coeff (s - 1) (formalLogDerivative (eulerFactor d a)) =
      -(if d ∣ s then (d : ℂ) * a ^ (s / d) else 0) := by
  have hc : PowerSeries.constantCoeff (eulerFactor d a) ≠ 0 := by
    rw [eulerFactor_constantCoeff hd]; norm_num
  have h := eulerFactor_inv_logDerivative_coeff hd hs a
  rw [formalLogDerivative_inv _ hc, map_neg] at h
  linear_combination -h

theorem formalLogDerivative_prod {ι : Type*} (S : Finset ι) (P : ι → PowerSeries ℂ)
    (hP : ∀ i ∈ S, PowerSeries.constantCoeff (P i) ≠ 0) :
    formalLogDerivative (∏ i ∈ S, P i) = ∑ i ∈ S, formalLogDerivative (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, formalLogDerivative_mul]
    · rw [ih (fun j hj => hP j (Finset.mem_insert_of_mem hj))]
    · exact hP i (Finset.mem_insert_self _ _)
    · simpa only [map_prod] using Finset.prod_ne_zero_iff.mpr
        (fun j hj => hP j (Finset.mem_insert_of_mem hj))

end LN97
end

section
namespace LN97

open scoped BigOperators Classical
open Polynomial

variable {F : Type*} [Field F] [Fintype F]

noncomputable def monicPolynomials (n : ℕ) : Finset (Polynomial F) :=
  Finset.univ.image (monicOfCoeffs n)

@[simp]
theorem mem_monicPolynomials (n : ℕ) (g : Polynomial F) :
    g ∈ monicPolynomials n ↔ g.Monic ∧ g.natDegree = n := by
  constructor
  · intro hg
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨monicOfCoeffs_monic n v, monicOfCoeffs_natDegree n v⟩
  · intro hg
    obtain ⟨v, hv⟩ := (monicOfCoeffsEquiv (F := F) n).surjective ⟨g, hg⟩
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, congrArg Subtype.val hv⟩

theorem sum_monicPolynomials (n : ℕ) (f : Polynomial F → ℂ) :
    ∑ g ∈ monicPolynomials n, f g = ∑ v : Fin n → F, f (monicOfCoeffs n v) := by
  apply Finset.sum_image
  intro v _ w _ h
  apply (monicOfCoeffsEquiv n).injective
  exact Subtype.ext h

@[simp]
theorem monicPolynomials_zero : monicPolynomials (F := F) 0 = {1} := by
  ext g
  rw [mem_monicPolynomials, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hd⟩
    exact eq_one_of_monic_natDegree_zero hm hd
  · rintro rfl
    exact ⟨monic_one, natDegree_one⟩

noncomputable def avoidingSeries (w : Polynomial F → ℂ) (S : Finset (Polynomial F)) :
    PowerSeries ℂ :=
  PowerSeries.mk (fun n =>
    ∑ g ∈ (monicPolynomials n).filter (fun g => ∀ p ∈ S, ¬ p ∣ g), w g)

@[simp]
theorem avoidingSeries_coeff (w : Polynomial F → ℂ) (S : Finset (Polynomial F)) (n : ℕ) :
    PowerSeries.coeff n (avoidingSeries w S) =
      ∑ g ∈ (monicPolynomials n).filter (fun g => ∀ p ∈ S, ¬ p ∣ g), w g := by
  simp [avoidingSeries, PowerSeries.coeff_mk]

omit [Fintype F] in
private theorem prime_not_dvd_distinct_monic {p q : Polynomial F}
    (hp : p.Monic) (hq : q.Monic) (hi : Irreducible p) (hj : Irreducible q)
    (hne : p ≠ q) : ¬ p ∣ q := by
  intro hd
  have ha : Associated p q := hi.associated_of_dvd hj hd
  have he := normalize_eq_normalize_iff_associated.mpr ha
  rw [hp.normalize_eq_self, hq.normalize_eq_self] at he
  exact hne he

omit [Fintype F] in
private theorem avoiding_mul_iff (S : Finset (Polynomial F)) (p h : Polynomial F)
    (hS : ∀ q ∈ S, q.Monic ∧ Irreducible q)
    (hp : p.Monic) (hi : Irreducible p) (hnot : p ∉ S) :
    (∀ q ∈ S, ¬ q ∣ p * h) ↔ ∀ q ∈ S, ¬ q ∣ h := by
  constructor
  · intro hav q hq hd
    exact hav q hq (dvd_mul_of_dvd_right hd p)
  · intro hav q hq hd
    rcases (hS q hq).2.prime.dvd_or_dvd hd with hqp | hqh
    · exact prime_not_dvd_distinct_monic (hS q hq).1 hp (hS q hq).2 hi
        (fun he => hnot (he ▸ hq)) hqp
    · exact hav q hq hqh

theorem sum_monic_divisible_avoiding
    (w : Polynomial F → ℂ)
    (hw : ∀ g h : Polynomial F, g.Monic → h.Monic → w (g * h) = w g * w h)
    (S : Finset (Polynomial F)) (hS : ∀ q ∈ S, q.Monic ∧ Irreducible q)
    (p : Polynomial F) (hp : p.Monic) (hi : Irreducible p) (hnot : p ∉ S) (n : ℕ) :
    (∑ g ∈ (monicPolynomials n).filter (fun g =>
      (∀ q ∈ S, ¬ q ∣ g) ∧ p ∣ g), w g) =
      if p.natDegree ≤ n then
        w p * PowerSeries.coeff (n - p.natDegree) (avoidingSeries w S) else 0 := by
  by_cases hdn : p.natDegree ≤ n
  · rw [if_pos hdn, avoidingSeries_coeff, Finset.mul_sum]
    symm
    apply Finset.sum_bij (fun h _ => p * h)
    · intro h hh
      obtain ⟨⟨hm, hd⟩, hav⟩ := (Finset.mem_filter.mp hh).imp_left (mem_monicPolynomials _ h).mp
      apply Finset.mem_filter.mpr
      refine ⟨(mem_monicPolynomials _ _).mpr ⟨hp.mul hm, ?_⟩, ?_⟩
      · rw [hp.natDegree_mul hm, hd, Nat.add_sub_of_le hdn]
      · exact ⟨(avoiding_mul_iff S p h hS hp hi hnot).mpr hav, dvd_mul_right p h⟩
    · intro h _ k _ he
      exact mul_left_cancel₀ hp.ne_zero he
    · intro g hg
      obtain ⟨⟨gm, gd⟩, hav, hdvd⟩ :=
        (Finset.mem_filter.mp hg).imp_left (mem_monicPolynomials _ g).mp
      obtain ⟨h, rfl⟩ := hdvd
      have hm : h.Monic := hp.of_mul_monic_left gm
      refine ⟨h, Finset.mem_filter.mpr ⟨(mem_monicPolynomials _ _).mpr ⟨hm, ?_⟩,
        (avoiding_mul_iff S p h hS hp hi hnot).mp hav⟩, rfl⟩
      rw [hp.natDegree_mul hm] at gd
      omega
    · intro h hh
      exact (hw p h hp ((mem_monicPolynomials _ _).mp (Finset.mem_filter.mp hh).1).1).symm
  · rw [if_neg hdn]
    apply Finset.sum_eq_zero
    intro g hg
    have hgmon := (mem_monicPolynomials _ _).mp (Finset.mem_filter.mp hg).1
    have hdvd := (Finset.mem_filter.mp hg).2.2
    exact (hdn (hgmon.2 ▸ natDegree_le_of_dvd hdvd hgmon.1.ne_zero)).elim

theorem avoidingSeries_insert
    (w : Polynomial F → ℂ)
    (hw : ∀ g h : Polynomial F, g.Monic → h.Monic → w (g * h) = w g * w h)
    (S : Finset (Polynomial F)) (hS : ∀ q ∈ S, q.Monic ∧ Irreducible q)
    (p : Polynomial F) (hp : p.Monic) (hi : Irreducible p) (hnot : p ∉ S) :
    avoidingSeries w (insert p S) = eulerFactor p.natDegree (w p) * avoidingSeries w S := by
  ext n
  rw [eulerFactor, sub_mul, one_mul]
  have hreorder : PowerSeries.C (w p) * PowerSeries.X ^ p.natDegree * avoidingSeries w S =
      PowerSeries.C (w p) * (avoidingSeries w S * PowerSeries.X ^ p.natDegree) := by ring
  rw [hreorder, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((monicPolynomials n).filter (fun g => ∀ q ∈ S, ¬ q ∣ g)) (fun g => p ∣ g) w
  simp only [Finset.filter_filter] at hsplit
  have hins : PowerSeries.coeff n (avoidingSeries w (insert p S)) =
      ∑ g ∈ (monicPolynomials n).filter (fun g =>
        (∀ q ∈ S, ¬ q ∣ g) ∧ ¬ p ∣ g), w g := by
    simp only [avoidingSeries_coeff, Finset.mem_insert, forall_eq_or_imp]
    congr 2
    ext g
    tauto
  rw [hins]
  rw [sum_monic_divisible_avoiding w hw S hS p hp hi hnot n] at hsplit
  rw [avoidingSeries_coeff]
  by_cases hd : p.natDegree ≤ n
  · rw [if_pos hd] at hsplit ⊢
    linear_combination hsplit
  · rw [if_neg hd] at hsplit ⊢
    simpa only [mul_zero, sub_zero, zero_add] using hsplit

theorem avoidingSeries_eq_prod_mul
    (w : Polynomial F → ℂ)
    (hw : ∀ g h : Polynomial F, g.Monic → h.Monic → w (g * h) = w g * w h)
    (S : Finset (Polynomial F)) (hS : ∀ q ∈ S, q.Monic ∧ Irreducible q) :
    avoidingSeries w S =
      (∏ p ∈ S, eulerFactor p.natDegree (w p)) * avoidingSeries w ∅ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp' := hS p (Finset.mem_insert_self _ _)
    have hS' := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [avoidingSeries_insert w hw S hS' p hp'.1 hp'.2 hp,
      ih hS', Finset.prod_insert hp, mul_assoc]

theorem avoidingSeries_constantCoeff (w : Polynomial F → ℂ) (hw1 : w 1 = 1)
    (S : Finset (Polynomial F)) (hS : ∀ q ∈ S, Irreducible q) :
    PowerSeries.constantCoeff (avoidingSeries w S) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, avoidingSeries_coeff, monicPolynomials_zero]
  have hav : ∀ q ∈ S, ¬ q ∣ (1 : Polynomial F) := by
    intro q hq hd
    exact (hS q hq).not_isUnit (isUnit_of_dvd_one hd)
  rw [Finset.filter_singleton, if_pos hav, Finset.sum_singleton, hw1]

noncomputable def monicIrreduciblesThrough (n : ℕ) : Finset (Polynomial F) :=
  ((Finset.range (n + 1)).biUnion (fun d => monicPolynomials d)).filter Irreducible

@[simp]
theorem mem_monicIrreduciblesThrough (n : ℕ) (p : Polynomial F) :
    p ∈ monicIrreduciblesThrough n ↔ p.Monic ∧ Irreducible p ∧ p.natDegree ≤ n := by
  simp only [monicIrreduciblesThrough, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_range, mem_monicPolynomials]
  constructor
  · rintro ⟨⟨d, hd, hm, he⟩, hi⟩
    exact ⟨hm, hi, by omega⟩
  · rintro ⟨hm, hi, hd⟩
    exact ⟨⟨p.natDegree, by omega, hm, rfl⟩, hi⟩

theorem avoidingSeries_coeff_eq_zero (w : Polynomial F → ℂ) {n k : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) :
    PowerSeries.coeff k (avoidingSeries w (monicIrreduciblesThrough n)) = 0 := by
  rw [avoidingSeries_coeff]
  apply Finset.sum_eq_zero
  intro g hg
  obtain ⟨hgm, hgd⟩ := (mem_monicPolynomials _ _).mp (Finset.mem_filter.mp hg).1
  have hunit : ¬ IsUnit g := by
    intro hu
    have he := hgm.eq_one_of_isUnit hu
    simp only [he, natDegree_one] at hgd
    omega
  obtain ⟨p, hp⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hgm.ne_zero hunit
  obtain ⟨hirr, hmon, hdvd⟩ := (Polynomial.mem_normalizedFactors_iff hgm.ne_zero).mp hp
  have hpn : p.natDegree ≤ n := (natDegree_le_of_dvd hdvd hgm.ne_zero).trans (hgd ▸ hkn)
  exact ((Finset.mem_filter.mp hg).2 p
    ((mem_monicIrreduciblesThrough n p).mpr ⟨hmon, hirr, hpn⟩) hdvd).elim

theorem logDerivative_coeff_eq_zero_of_initial_vanishing (P : PowerSeries ℂ)
    {n : ℕ} (hn : 0 < n) (hP : ∀ k, 0 < k → k ≤ n → PowerSeries.coeff k P = 0) :
    PowerSeries.coeff (n - 1) (formalLogDerivative P) = 0 := by
  rw [formalLogDerivative, PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [PowerSeries.coeff_derivative, hP (ij.1 + 1) (by omega) (by omega), zero_mul, zero_mul]

theorem monicSeries_logDerivative_coeff
    (w : Polynomial F → ℂ) (hw1 : w 1 = 1)
    (hw : ∀ g h : Polynomial F, g.Monic → h.Monic → w (g * h) = w g * w h)
    {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff (n - 1) (formalLogDerivative (avoidingSeries w ∅)) =
      ∑ p ∈ monicIrreduciblesThrough n,
        if p.natDegree ∣ n then (p.natDegree : ℂ) * w p ^ (n / p.natDegree) else 0 := by
  let S := monicIrreduciblesThrough (F := F) n
  have hS (p : Polynomial F) (hp : p ∈ S) : p.Monic ∧ Irreducible p :=
    let h := (mem_monicIrreduciblesThrough n p).mp hp
    ⟨h.1, h.2.1⟩
  have hd (p : Polynomial F) (hp : p ∈ S) : 0 < p.natDegree :=
    (hS p hp).2.natDegree_pos
  have hprod : PowerSeries.constantCoeff (∏ p ∈ S, eulerFactor p.natDegree (w p)) ≠ 0 := by
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    rw [eulerFactor_constantCoeff (hd p hp)]
    norm_num
  have hL : PowerSeries.constantCoeff (avoidingSeries w ∅) ≠ 0 := by
    rw [avoidingSeries_constantCoeff w hw1 ∅ (by simp)]
    norm_num
  have he := congrArg (fun P => PowerSeries.coeff (n - 1) (formalLogDerivative P))
    (avoidingSeries_eq_prod_mul w hw S hS)
  rw [logDerivative_coeff_eq_zero_of_initial_vanishing _ hn
    (fun k hk hkn => avoidingSeries_coeff_eq_zero w hk hkn),
    formalLogDerivative_mul _ _ hprod hL, map_add, formalLogDerivative_prod] at he
  · rw [map_sum] at he
    have heval : (∑ p ∈ S, PowerSeries.coeff (n - 1)
        (formalLogDerivative (eulerFactor p.natDegree (w p)))) =
        -(∑ p ∈ S, if p.natDegree ∣ n then
          (p.natDegree : ℂ) * w p ^ (n / p.natDegree) else 0) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      exact eulerFactor_logDerivative_coeff (hd p hp) hn (w p)
    rw [heval] at he
    linear_combination -he
  · intro p hp
    rw [eulerFactor_constantCoeff (hd p hp)]
    norm_num

end LN97
end

section
namespace LN97

open scoped BigOperators Classical
open Polynomial

variable {F : Type*} [Field F] [Fintype F]

theorem splitLPolynomial_eq_monicSeries {r : ℕ} (roots : Fin r → F)
    (hinj : Function.Injective roots) (chars : Fin r → MulChar F ℂ)
    (hchars : ∃ j, chars j ≠ 1) :
    (splitLPolynomial roots chars : PowerSeries ℂ) =
      avoidingSeries (fun g => splitDegreeWeight roots chars g.natDegree g) ∅ := by
  ext n
  rw [Polynomial.coeff_coe, splitLPolynomial_coeff roots hinj chars hchars,
    avoidingSeries_coeff]
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
    Finset.filter_true_of_mem]
  rw [sum_monicPolynomials]
  simp only [monicOfCoeffs_natDegree, splitLCoeff]

theorem splitLTrace_eq_extensionSum
    {E : Type*} [Field E] [Fintype E] [Algebra F E]
    {r : ℕ} (roots : Fin r → F) (hinj : Function.Injective roots)
    (chars : Fin r → MulChar F ℂ) (hchars : ∃ j, chars j ≠ 1) :
    splitLTrace roots chars (Module.finrank F E) = splitExtensionSum (E := E) roots chars := by
  let w : Polynomial F → ℂ := fun g => splitDegreeWeight roots chars g.natDegree g
  have hw1 : w 1 = 1 := by simp [w, splitDegreeWeight, splitEvaluationWeight]
  have hw (g h : Polynomial F) (hg : g.Monic) (hh : h.Monic) : w (g * h) = w g * w h := by
    dsimp [w]
    rw [hg.natDegree_mul hh, splitDegreeWeight_mul]
  rw [splitLTrace, splitLPolynomial_eq_monicSeries roots hinj chars hchars,
    monicSeries_logDerivative_coeff w hw1 hw Module.finrank_pos, ← Finset.sum_filter]
  have hset : (monicIrreduciblesThrough (Module.finrank F E)).filter
      (fun p : Polynomial F => p.natDegree ∣ Module.finrank F E) =
      extensionMinimalPolynomials (F := F) (E := E) := by
    ext p
    rw [Finset.mem_filter, mem_monicIrreduciblesThrough, mem_extensionMinimalPolynomials_iff]
    constructor
    · rintro ⟨⟨hm, hi, _⟩, hd⟩
      exact ⟨hm, hi, hd⟩
    · rintro ⟨hm, hi, hd⟩
      exact ⟨⟨hm, hi, Nat.le_of_dvd Module.finrank_pos hd⟩, hd⟩
  rw [hset, splitExtensionSum_eq_sum_minpoly_weights]

end LN97
end

section
namespace LN97

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

theorem coeff_eq_zero_of_primitiveRoot_scale_invariant_domain
    {m n : ℕ} {zeta : R} {B : Polynomial R}
    (hzeta : IsPrimitiveRoot zeta m)
    (hinv : B.comp (C zeta * X) = B)
    (hndvd : ¬ m ∣ n) :
    B.coeff n = 0 := by
  have hc := congrArg (fun P : Polynomial R => P.coeff n) hinv
  simp only [Polynomial.comp_C_mul_X_coeff] at hc
  have hpow : zeta ^ n ≠ 1 := by
    intro h
    exact hndvd (hzeta.dvd_of_pow_eq_one n h)
  by_contra hcoeff
  have hzpow : zeta ^ n = 1 := by
    apply mul_left_cancel₀ hcoeff
    simpa using hc
  exact hpow hzpow

theorem expand_contract_eq_of_primitiveRoot_scale_invariant_domain
    {m : ℕ} {zeta : R} {B : Polynomial R}
    (hm : 0 < m)
    (hzeta : IsPrimitiveRoot zeta m)
    (hinv : B.comp (C zeta * X) = B) :
    (Polynomial.expand R m) (Polynomial.contract m B) = B := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_expand hm]
  by_cases hdvd : m ∣ n
  · rw [if_pos hdvd]
    rw [Polynomial.coeff_contract (Nat.ne_of_gt hm)]
    rw [Nat.div_mul_cancel hdvd]
  · rw [if_neg hdvd]
    have hz :=
      coeff_eq_zero_of_primitiveRoot_scale_invariant_domain
        (R := R) hzeta hinv hdvd
    simpa using hz.symm

theorem natDegree_contract_mul_eq_of_primitiveRoot_scale_invariant_domain
    {m : ℕ} {zeta : R} {B : Polynomial R}
    (hm : 0 < m)
    (hzeta : IsPrimitiveRoot zeta m)
    (hinv : B.comp (C zeta * X) = B) :
    (Polynomial.contract m B).natDegree * m = B.natDegree := by
  have h :=
    congrArg Polynomial.natDegree
      (expand_contract_eq_of_primitiveRoot_scale_invariant_domain
        (R := R) hm hzeta hinv)
  simpa [Polynomial.natDegree_expand] using h

end LN97
end

section
namespace LN97

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

noncomputable def domainOrbitFactor
    (zeta : R) (A : Polynomial R) (j : ℕ) : Polynomial R :=
  A.comp (C (zeta ^ j) * X)

noncomputable def domainOrbitProduct
    (m : ℕ) (zeta : R) (A : Polynomial R) : Polynomial R :=
  ∏ j ∈ Finset.range m, domainOrbitFactor zeta A j

omit [IsDomain R] in
@[simp]
theorem domainOrbitFactor_zero (zeta : R) (A : Polynomial R) :
    domainOrbitFactor zeta A 0 = A := by
  simp [domainOrbitFactor]

omit [IsDomain R] in
theorem domainOrbitFactor_comp_scale
    (zeta : R) (A : Polynomial R) (j : ℕ) :
    (domainOrbitFactor zeta A j).comp (C zeta * X) =
      domainOrbitFactor zeta A (j + 1) := by
  simp [domainOrbitFactor, Polynomial.comp_assoc, pow_succ]
  ring_nf

omit [IsDomain R] in
theorem domainOrbitFactor_period
    {m : ℕ} {zeta : R}
    (hzeta : IsPrimitiveRoot zeta m)
    (A : Polynomial R) :
    domainOrbitFactor zeta A m = domainOrbitFactor zeta A 0 := by
  simp [domainOrbitFactor, hzeta.pow_eq_one]

theorem domain_prod_range_shift_eq
    {M : Type*} [CommMonoidWithZero M] [IsRightCancelMulZero M]
    (m : ℕ) (f : ℕ → M)
    (h0 : f 0 ≠ 0)
    (hperiod : f m = f 0) :
    (∏ j ∈ Finset.range m, f (j + 1)) =
      ∏ j ∈ Finset.range m, f j := by
  have hsucc := Finset.prod_range_succ f m
  have hsucc' := Finset.prod_range_succ' f m
  have hmul :
      (∏ j ∈ Finset.range m, f (j + 1)) * f 0 =
        (∏ j ∈ Finset.range m, f j) * f 0 := by
    calc
      (∏ j ∈ Finset.range m, f (j + 1)) * f 0 =
          ∏ j ∈ Finset.range (m + 1), f j := hsucc'.symm
      _ = (∏ j ∈ Finset.range m, f j) * f m := hsucc
      _ = (∏ j ∈ Finset.range m, f j) * f 0 := by rw [hperiod]
  exact mul_right_cancel₀ h0 hmul

theorem domainOrbitProduct_scale_invariant
    {m : ℕ} {zeta : R}
    (hzeta : IsPrimitiveRoot zeta m)
    (A : Polynomial R) :
    (domainOrbitProduct m zeta A).comp (C zeta * X) =
      domainOrbitProduct m zeta A := by
  by_cases hA : A = 0
  · subst A
    simp [domainOrbitProduct, domainOrbitFactor]
  · rw [domainOrbitProduct, Polynomial.prod_comp]
    have hshift :
        (∏ j ∈ Finset.range m, domainOrbitFactor zeta A (j + 1)) =
          ∏ j ∈ Finset.range m, domainOrbitFactor zeta A j := by
      apply domain_prod_range_shift_eq
      · simpa using hA
      · exact domainOrbitFactor_period hzeta A
    calc
      (∏ j ∈ Finset.range m,
          (domainOrbitFactor zeta A j).comp (C zeta * X)) =
          ∏ j ∈ Finset.range m, domainOrbitFactor zeta A (j + 1) := by
            apply Finset.prod_congr rfl
            intro j hj
            exact domainOrbitFactor_comp_scale zeta A j
      _ = ∏ j ∈ Finset.range m, domainOrbitFactor zeta A j := hshift

theorem domainOrbitProduct_natDegree_le
    (m : ℕ) (zeta : R) (A : Polynomial R) :
    (domainOrbitProduct m zeta A).natDegree ≤ m * A.natDegree := by
  unfold domainOrbitProduct
  calc
    (∏ j ∈ Finset.range m, domainOrbitFactor zeta A j).natDegree
        ≤ ∑ j ∈ Finset.range m, (domainOrbitFactor zeta A j).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ Finset.range m, A.natDegree := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        (domainOrbitFactor zeta A j).natDegree =
            (A.comp (C (zeta ^ j) * X)).natDegree := rfl
        _ ≤ A.natDegree * (C (zeta ^ j) * X).natDegree :=
          Polynomial.natDegree_comp_le
        _ ≤ A.natDegree * 1 := by
          apply Nat.mul_le_mul_left
          simpa using
            Polynomial.natDegree_C_mul_le (zeta ^ j) (X : Polynomial R)
        _ = A.natDegree := by simp
    _ = m * A.natDegree := by simp

end LN97
end

section
namespace LN97

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

noncomputable def firstBlockPolynomial
    {m : ℕ} (a : Fin m → R) : Polynomial R :=
  ∑ i : Fin m, C (a i) * X ^ (i : ℕ)

omit [IsDomain R] in
theorem eval_firstBlockPolynomial
    {m : ℕ} (a : Fin m → R) (y : R) :
    eval y (firstBlockPolynomial a) =
      ∑ i : Fin m, a i * y ^ (i : ℕ) := by
  unfold firstBlockPolynomial
  change
    (Polynomial.evalRingHom y)
        (∑ i : Fin m, C (a i) * X ^ (i : ℕ)) =
      ∑ i : Fin m, a i * y ^ (i : ℕ)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp

theorem firstBlockPolynomial_natDegree_le
    {m : ℕ} (hm : 0 < m)
    (a : Fin m → R) :
    (firstBlockPolynomial a).natDegree ≤ m - 1 := by
  unfold firstBlockPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  calc
    (C (a i) * X ^ (i : ℕ)).natDegree
        ≤ (X ^ (i : ℕ) : Polynomial R).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    _ = (i : ℕ) := by simp
    _ ≤ m - 1 := by omega

omit [IsDomain R] in
theorem map_firstBlockPolynomial
    {S : Type*} [CommRing S]
    {m : ℕ}
    (phi : R →+* S)
    (a : Fin m → R) :
    Polynomial.map phi (firstBlockPolynomial a) =
      firstBlockPolynomial (fun i => phi (a i)) := by
  unfold firstBlockPolynomial
  change
    (Polynomial.mapRingHom phi)
        (∑ i : Fin m, C (a i) * X ^ (i : ℕ)) =
      ∑ i : Fin m, C (phi (a i)) * X ^ (i : ℕ)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F]

noncomputable def firstBlockOrbitProduct
    {m : ℕ} (zeta : F) (a : Fin m → Polynomial F) :
    Polynomial (Polynomial F) :=
  domainOrbitProduct m (Polynomial.C zeta) (firstBlockPolynomial a)

noncomputable def firstBlockSymmetric
    {m : ℕ} (zeta : F) (a : Fin m → Polynomial F) :
    Polynomial (Polynomial F) :=
  Polynomial.contract m (firstBlockOrbitProduct zeta a)

theorem C_isPrimitiveRoot
    {m : ℕ} {zeta : F}
    (hzeta : IsPrimitiveRoot zeta m) :
    IsPrimitiveRoot (Polynomial.C zeta) m := by
  exact hzeta.map_of_injective Polynomial.C_injective

theorem firstBlockOrbitProduct_scale_invariant
    {m : ℕ} {zeta : F}
    (hzeta : IsPrimitiveRoot zeta m)
    (a : Fin m → Polynomial F) :
    (firstBlockOrbitProduct zeta a).comp
        (Polynomial.C (Polynomial.C zeta) * Polynomial.X) =
      firstBlockOrbitProduct zeta a := by
  exact domainOrbitProduct_scale_invariant
    (R := Polynomial F) (C_isPrimitiveRoot hzeta)
      (firstBlockPolynomial a)

theorem firstBlockOrbit_eq_symmetric_comp
    {m : ℕ} {zeta : F}
    (hm : 0 < m)
    (hzeta : IsPrimitiveRoot zeta m)
    (a : Fin m → Polynomial F) :
    firstBlockOrbitProduct zeta a =
      (firstBlockSymmetric zeta a).comp (X ^ m) := by
  unfold firstBlockSymmetric
  have h :=
    expand_contract_eq_of_primitiveRoot_scale_invariant_domain
      (R := Polynomial F) hm (C_isPrimitiveRoot hzeta)
      (firstBlockOrbitProduct_scale_invariant hzeta a)
  rw [Polynomial.expand_eq_comp_X_pow] at h
  exact h.symm

theorem firstBlockSymmetric_natDegree_le
    {m : ℕ} {zeta : F}
    (hm : 0 < m)
    (hzeta : IsPrimitiveRoot zeta m)
    (a : Fin m → Polynomial F) :
    (firstBlockSymmetric zeta a).natDegree ≤ m - 1 := by
  have hA :
      (firstBlockPolynomial a).natDegree ≤ m - 1 :=
    firstBlockPolynomial_natDegree_le
      (R := Polynomial F) hm a
  have hB :
      (firstBlockOrbitProduct zeta a).natDegree ≤ m * (m - 1) := by
    exact le_trans
      (domainOrbitProduct_natDegree_le
        (R := Polynomial F) m (Polynomial.C zeta)
          (firstBlockPolynomial a))
      (Nat.mul_le_mul_left m hA)
  have hscale :
      (firstBlockSymmetric zeta a).natDegree * m =
        (firstBlockOrbitProduct zeta a).natDegree := by
    unfold firstBlockSymmetric
    exact
      natDegree_contract_mul_eq_of_primitiveRoot_scale_invariant_domain
        (R := Polynomial F) hm (C_isPrimitiveRoot hzeta)
        (firstBlockOrbitProduct_scale_invariant hzeta a)
  have hmul :
      (firstBlockSymmetric zeta a).natDegree * m ≤ (m - 1) * m := by
    calc
      (firstBlockSymmetric zeta a).natDegree * m =
          (firstBlockOrbitProduct zeta a).natDegree := hscale
      _ ≤ m * (m - 1) := hB
      _ = (m - 1) * m := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hmul hm

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F]

def CoeffNatDegreeLE (D : ℕ) (P : Polynomial (Polynomial F)) : Prop :=
  ∀ n, (P.coeff n).natDegree ≤ D

theorem coeffNatDegreeLE_mul
    {D E : ℕ} {P Q : Polynomial (Polynomial F)}
    (hP : CoeffNatDegreeLE D P)
    (hQ : CoeffNatDegreeLE E Q) :
    CoeffNatDegreeLE (D + E) (P * Q) := by
  intro n
  rw [Polynomial.coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro ij hij
  exact le_trans Polynomial.natDegree_mul_le
    (Nat.add_le_add (hP ij.1) (hQ ij.2))

theorem coeffNatDegreeLE_finset_prod
    {ι : Type*} (s : Finset ι)
    (P : ι → Polynomial (Polynomial F)) {D : ℕ}
    (hP : ∀ i ∈ s, CoeffNatDegreeLE D (P i)) :
    CoeffNatDegreeLE (s.card * D) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro n
      simp only [Finset.prod_empty, Finset.card_empty, zero_mul]
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
  | @insert i s hi ih =>
      have hiP : CoeffNatDegreeLE D (P i) := hP i (Finset.mem_insert_self i s)
      have hsP : ∀ j ∈ s, CoeffNatDegreeLE D (P j) := by
        intro j hj
        exact hP j (Finset.mem_insert_of_mem hj)
      have htail :
          CoeffNatDegreeLE (s.card * D) (∏ j ∈ s, P j) :=
        ih hsP
      have hmul :
          CoeffNatDegreeLE (D + s.card * D)
            (P i * ∏ j ∈ s, P j) :=
        coeffNatDegreeLE_mul hiP htail
      rw [Finset.prod_insert hi]
      simpa [Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm] using hmul

theorem firstBlockPolynomial_coeffNatDegreeLE
    {m D : ℕ} (a : Fin m → Polynomial F)
    (ha : ∀ i, (a i).natDegree ≤ D) :
    CoeffNatDegreeLE D (firstBlockPolynomial a) := by
  intro n
  unfold firstBlockPolynomial
  rw [Polynomial.finsetSum_coeff]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · simpa using ha i
  · simp

theorem firstBlockOrbitFactor_coeffNatDegreeLE
    {m D : ℕ} (zeta : F) (a : Fin m → Polynomial F)
    (ha : ∀ i, (a i).natDegree ≤ D) (j : ℕ) :
    CoeffNatDegreeLE D
      (domainOrbitFactor (Polynomial.C zeta)
        (firstBlockPolynomial a) j) := by
  intro n
  unfold domainOrbitFactor
  rw [Polynomial.comp_C_mul_X_coeff]
  calc
    ((firstBlockPolynomial a).coeff n *
          ((Polynomial.C zeta) ^ j) ^ n).natDegree
        ≤ ((firstBlockPolynomial a).coeff n).natDegree +
            (((Polynomial.C zeta) ^ j) ^ n).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ D + 0 := by
      apply Nat.add_le_add
      · exact firstBlockPolynomial_coeffNatDegreeLE a ha n
      · simp
    _ = D := by simp

theorem firstBlockOrbitProduct_coeffNatDegreeLE
    {m D : ℕ} (zeta : F) (a : Fin m → Polynomial F)
    (ha : ∀ i, (a i).natDegree ≤ D) :
    CoeffNatDegreeLE (m * D) (firstBlockOrbitProduct zeta a) := by
  unfold firstBlockOrbitProduct domainOrbitProduct
  simpa using
    (coeffNatDegreeLE_finset_prod
      (F := F) (Finset.range m)
      (fun j =>
        domainOrbitFactor (Polynomial.C zeta)
          (firstBlockPolynomial a) j)
      (fun j hj => firstBlockOrbitFactor_coeffNatDegreeLE zeta a ha j))

theorem firstBlockSymmetric_coeff_natDegree_le
    {m D : ℕ} (hm : 0 < m) (zeta : F)
    (a : Fin m → Polynomial F)
    (ha : ∀ i, (a i).natDegree ≤ D) (r : ℕ) :
    ((firstBlockSymmetric zeta a).coeff r).natDegree ≤ m * D := by
  unfold firstBlockSymmetric
  rw [Polynomial.coeff_contract (Nat.ne_of_gt hm)]
  exact firstBlockOrbitProduct_coeffNatDegreeLE zeta a ha (r * m)

end LN97
end

section
namespace LN97

open Polynomial

variable {K : Type*} [Field K]

theorem ln97_6_51_pow_dvd
    (f : Polynomial K) (c : K) (M : ℕ)
    (hvanish : ∀ n < M, eval c ((hasseDeriv n) f) = 0) :
    (X - C c) ^ M ∣ f := by
  have hcoeff :
      ∀ n < M, ((taylor c) f).coeff n = 0 := by
    intro n hn
    rw [Polynomial.taylor_coeff]
    exact hvanish n hn

  have hdvdTaylor : X ^ M ∣ (taylor c) f := by
    exact Polynomial.X_pow_dvd_iff.mpr hcoeff

  rcases hdvdTaylor with ⟨q, hq⟩
  refine ⟨(taylor (-c)) q, ?_⟩

  have ht := congrArg (fun p : Polynomial K => (taylor (-c)) p) hq

  
  
  simpa [Polynomial.taylor_taylor, Polynomial.taylor_mul,
    Polynomial.taylor_X_pow, sub_eq_add_neg] using ht

theorem ln97_6_51_rootMultiplicity
    (f : Polynomial K) (c : K) (M : ℕ)
    (hf : f ≠ 0)
    (hvanish : ∀ n < M, eval c ((hasseDeriv n) f) = 0) :
    M ≤ rootMultiplicity c f := by
  apply (Polynomial.le_rootMultiplicity_iff hf).2
  exact ln97_6_51_pow_dvd f c M hvanish

end LN97
end

section
namespace LN97

open Polynomial

variable {K : Type*} [Field K]

end LN97
end

section
namespace LN97

open Polynomial

variable {K : Type*} [Field K]

theorem hasseDeriv_pow_factor_dvd
    (f : Polynomial K) (t n : ℕ) :
    f ^ (t - n) ∣ (hasseDeriv n) (f ^ t) := by
  induction t generalizing n with
  | zero =>
      simp
  | succ t ih =>
      rw [pow_succ, Polynomial.hasseDeriv_mul]
      apply Finset.dvd_sum
      intro ij hij
      rcases ij with ⟨i, j⟩
      have hsum : i + j = n := by
        simpa using hij
      have hIH :
          f ^ (t - i) ∣ (hasseDeriv i) (f ^ t) :=
        ih i
      by_cases hj0 : j = 0
      · subst j
        simp only [add_zero] at hsum
        subst n
        by_cases hi : i ≤ t
        · rcases hIH with ⟨a, ha⟩
          refine ⟨a, ?_⟩
          have hexp :
              t + 1 - i = (t - i) + 1 := by
            omega
          rw [Polynomial.hasseDeriv_zero', ha, hexp, pow_succ]
          ring
        · have hexp : t + 1 - i = 0 := by
            omega
          simp [hexp]
      · have hexp :
            t + 1 - n ≤ t - i := by
          omega
        have hpow :
            f ^ (t + 1 - n) ∣ f ^ (t - i) :=
          pow_dvd_pow f hexp
        rcases hpow with ⟨b, hb⟩
        rcases hIH with ⟨a, ha⟩
        refine ⟨b * a * (hasseDeriv j) f, ?_⟩
        rw [ha, hb]
        ring

theorem ln97_6_49_factor
    (w f : Polynomial K) (t n : ℕ) (hnt : n ≤ t) :
    ∃ w₁ : Polynomial K,
      (hasseDeriv n) (w * f ^ t) = w₁ * f ^ (t - n) := by
  have hdvd :
      f ^ (t - n) ∣ (hasseDeriv n) (w * f ^ t) := by
    rw [Polynomial.hasseDeriv_mul]
    apply Finset.dvd_sum
    intro ij hij
    rcases ij with ⟨i, j⟩
    have hsum : i + j = n := by
      simpa using hij
    have hjle : j ≤ n := by
      omega
    have hexp : t - n ≤ t - j := by
      omega
    have hpow :
        f ^ (t - n) ∣ f ^ (t - j) :=
      pow_dvd_pow f hexp
    have hderiv :
        f ^ (t - j) ∣ (hasseDeriv j) (f ^ t) :=
      hasseDeriv_pow_factor_dvd f t j
    have hterm :
        f ^ (t - n) ∣ (hasseDeriv j) (f ^ t) :=
      hpow.trans hderiv
    rcases hterm with ⟨a, ha⟩
    refine ⟨(hasseDeriv i) w * a, ?_⟩
    rw [ha]
    ring
  rcases hdvd with ⟨w₁, hw₁⟩
  refine ⟨w₁, ?_⟩
  rw [hw₁]
  ring

end LN97
end

section
namespace LN97

open Polynomial

variable {K : Type*} [Field K]

theorem ln97_6_49
    (w f : Polynomial K) (t n : ℕ)
    (hnt : n ≤ t)
    (hf : f ≠ 0)
    (hfdeg : 1 ≤ f.natDegree) :
    ∃ w₁ : Polynomial K,
      (hasseDeriv n) (w * f ^ t) = w₁ * f ^ (t - n) ∧
      w₁.natDegree ≤ w.natDegree + n * (f.natDegree - 1) := by
  obtain ⟨w₁, hw₁⟩ := ln97_6_49_factor w f t n hnt
  refine ⟨w₁, hw₁, ?_⟩

  by_cases hw₁zero : w₁ = 0
  · subst w₁
    simp

  have hfpow : f ^ (t - n) ≠ 0 :=
    pow_ne_zero _ hf

  have hderiv_ne :
      (hasseDeriv n) (w * f ^ t) ≠ 0 := by
    intro hz
    have hprod : w₁ * f ^ (t - n) = 0 := by
      rw [← hw₁]
      exact hz
    exact hw₁zero ((mul_eq_zero.mp hprod).resolve_right hfpow)

  have hw : w ≠ 0 := by
    intro hwzero
    apply hderiv_ne
    subst w
    simp

  have hbaseDegree :
      (w * f ^ t).natDegree =
        w.natDegree + t * f.natDegree := by
    rw [Polynomial.natDegree_mul hw (pow_ne_zero _ hf)]
    rw [Polynomial.natDegree_pow]

  have hfactorDegree :
      ((hasseDeriv n) (w * f ^ t)).natDegree =
        w₁.natDegree + (t - n) * f.natDegree := by
    rw [hw₁]
    rw [Polynomial.natDegree_mul hw₁zero hfpow]
    rw [Polynomial.natDegree_pow]

  have hderivDegree :=
    Polynomial.natDegree_hasseDeriv_le (w * f ^ t) n

  have hmain :
      w₁.natDegree + (t - n) * f.natDegree ≤
        w.natDegree + t * f.natDegree - n := by
    calc
      w₁.natDegree + (t - n) * f.natDegree =
          ((hasseDeriv n) (w * f ^ t)).natDegree := hfactorDegree.symm
      _ ≤ (w * f ^ t).natDegree - n := hderivDegree
      _ = w.natDegree + t * f.natDegree - n := by rw [hbaseDegree]

  
  
  
  
  have ht :
      t = (t - n) + n := by
    omega

  have hfd :
      f.natDegree = (f.natDegree - 1) + 1 := by
    omega

  have hnfd :
      n * f.natDegree =
        n * (f.natDegree - 1) + n := by
    calc
      n * f.natDegree =
          n * ((f.natDegree - 1) + 1) := by
            exact congrArg (fun d : ℕ => n * d) hfd
      _ = n * (f.natDegree - 1) + n := by
        rw [Nat.mul_add, Nat.mul_one]

  have hbeforeSub :
      w.natDegree + t * f.natDegree =
        n + ((t - n) * f.natDegree +
          (w.natDegree + n * (f.natDegree - 1))) := by
    calc
      w.natDegree + t * f.natDegree =
          w.natDegree + ((t - n) + n) * f.natDegree := by
            exact congrArg
              (fun s : ℕ => w.natDegree + s * f.natDegree) ht
      _ = w.natDegree +
          ((t - n) * f.natDegree + n * f.natDegree) := by
            rw [Nat.add_mul]
      _ = w.natDegree +
          ((t - n) * f.natDegree +
            (n * (f.natDegree - 1) + n)) := by
            rw [hnfd]
      _ = n + ((t - n) * f.natDegree +
          (w.natDegree + n * (f.natDegree - 1))) := by
            ac_rfl

  have hnormalized :
      w.natDegree + t * f.natDegree - n =
        (t - n) * f.natDegree +
          (w.natDegree + n * (f.natDegree - 1)) := by
    rw [hbeforeSub]
    omega

  rw [hnormalized] at hmain

  have hcancel :
      (t - n) * f.natDegree + w₁.natDegree ≤
        (t - n) * f.natDegree +
          (w.natDegree + n * (f.natDegree - 1)) := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hmain

  exact Nat.le_of_add_le_add_left hcancel

end LN97
end

section
namespace LN97

open Polynomial

variable {K : Type*} [Field K]

theorem natCast_eq_zero_of_char_dvd
    {p a : ℕ} [CharP K p] (hpa : p ∣ a) :
    (a : K) = 0 := by
  rcases hpa with ⟨b, rfl⟩
  rw [Nat.cast_mul, CharP.cast_eq_zero K p, zero_mul]

theorem primePow_choose_cast_eq_zero
    {p s n : ℕ} [CharP K p]
    (hp : Nat.Prime p)
    (hn0 : n ≠ 0)
    (hnq : n ≠ p ^ s) :
    ((p ^ s).choose n : K) = 0 := by
  apply natCast_eq_zero_of_char_dvd (K := K) (p := p)
  exact hp.dvd_choose_pow hn0 hnq

theorem ln97_6_50_X_primePow
    {p s n : ℕ} [CharP K p]
    (hp : Nat.Prime p)
    (hnpos : 0 < n)
    (hnlt : n < p ^ s) :
    (hasseDeriv n) (X ^ (p ^ s) : Polynomial K) = 0 := by
  rw [← Polynomial.monomial_one_right_eq_X_pow]
  rw [Polynomial.hasseDeriv_monomial]
  have hcast :
      ((p ^ s).choose n : K) = 0 :=
    primePow_choose_cast_eq_zero (K := K) hp
      (Nat.ne_of_gt hnpos) (Nat.ne_of_lt hnlt)
  rw [hcast]
  simp

theorem hasseDeriv_frobeniusMonomial_eq_zero
    {p s n : ℕ} [CharP K p]
    (hp : Nat.Prime p)
    (hnpos : 0 < n)
    (hnlt : n < p ^ s)
    (r : ℕ) :
    (hasseDeriv n) ((X ^ (p ^ s) : Polynomial K) ^ r) = 0 := by
  induction r generalizing n with
  | zero =>
      simpa using Polynomial.hasseDeriv_apply_one (R := K) n hnpos
  | succ r ih =>
      rw [pow_succ, Polynomial.hasseDeriv_mul]
      apply Finset.sum_eq_zero
      intro ij hij
      rcases ij with ⟨i, j⟩
      have hsum : i + j = n := by
        simpa using hij
      by_cases hi0 : i = 0
      · subst i
        have hj : j = n := by omega
        subst j
        rw [Polynomial.hasseDeriv_zero']
        rw [ln97_6_50_X_primePow (K := K) hp hnpos hnlt]
        simp
      · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
        have hile : i ≤ n := by omega
        have hilt : i < p ^ s := lt_of_le_of_lt hile hnlt
        rw [ih (n := i) hipos hilt]
        simp

theorem hasseDeriv_mul_frobeniusMonomial
    {p s n : ℕ} [CharP K p]
    (hp : Nat.Prime p)
    (_hnpos : 0 < n)
    (hnlt : n < p ^ s)
    (w : Polynomial K) (r : ℕ) :
    (hasseDeriv n)
        (w * (X ^ (p ^ s) : Polynomial K) ^ r) =
      (hasseDeriv n) w * (X ^ (p ^ s) : Polynomial K) ^ r := by
  rw [Polynomial.hasseDeriv_mul]
  classical
  have hanti :
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        (hasseDeriv ij.1) w *
          (hasseDeriv ij.2) ((X ^ (p ^ s) : Polynomial K) ^ r)) =
      ∑ i ∈ Finset.range n.succ,
        (hasseDeriv i) w *
          (hasseDeriv (n - i)) ((X ^ (p ^ s) : Polynomial K) ^ r) := by
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j =>
        (hasseDeriv i) w *
          (hasseDeriv j) ((X ^ (p ^ s) : Polynomial K) ^ r)) n
  rw [hanti]
  have hsingle :
      (∑ i ∈ Finset.range n.succ,
        (hasseDeriv i) w *
          (hasseDeriv (n - i)) ((X ^ (p ^ s) : Polynomial K) ^ r)) =
      (hasseDeriv n) w *
        (hasseDeriv (n - n)) ((X ^ (p ^ s) : Polynomial K) ^ r) := by
    apply Finset.sum_eq_single_of_mem n
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
    intro i hi hin
    have hi_le : i ≤ n := by
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hi_lt : i < n := lt_of_le_of_ne hi_le hin
    have hjpos : 0 < n - i := Nat.sub_pos_of_lt hi_lt
    have hjlt : n - i < p ^ s := by
      exact lt_of_le_of_lt (Nat.sub_le n i) hnlt
    rw [hasseDeriv_frobeniusMonomial_eq_zero
      (K := K) hp hjpos hjlt r]
    simp
  simpa [Polynomial.hasseDeriv_zero'] using hsingle

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F]

noncomputable def blockEval (q : ℕ) (E : Polynomial (Polynomial F)) :
    Polynomial F :=
  eval (X ^ q) E

def BlockRelation {m : ℕ} (q : ℕ) (g : Polynomial F)
    (E : Fin m → Polynomial (Polynomial F)) : Prop :=
  ∑ i : Fin m, blockEval q (E i) * g ^ (i : ℕ) = 0

noncomputable def blockTail :
    ℕ → Polynomial (Polynomial F) → Polynomial (Polynomial F)
  | 0, E => E
  | r + 1, E => (blockTail r E).divX

@[simp] theorem blockTail_zero (E : Polynomial (Polynomial F)) :
    blockTail 0 E = E := rfl

@[simp] theorem blockTail_succ (r : ℕ) (E : Polynomial (Polynomial F)) :
    blockTail (r + 1) E = (blockTail r E).divX := rfl

theorem blockTail_coeff (r j : ℕ) (E : Polynomial (Polynomial F)) :
    (blockTail r E).coeff j = E.coeff (r + j) := by
  induction r generalizing j with
  | zero =>
      simp
  | succ r ih =>
      calc
        (blockTail (r + 1) E).coeff j =
            (blockTail r E).coeff (j + 1) := by
              rw [blockTail_succ, Polynomial.coeff_divX]
        _ = E.coeff (r + (j + 1)) := ih (j + 1)
        _ = E.coeff ((r + 1) + j) := by
              congr 1
              omega

theorem blockEval_eq_blockEval_divX_mul
    (q : ℕ) (E : Polynomial (Polynomial F))
    (h0 : E.coeff 0 = 0) :
    blockEval q E = blockEval q E.divX * X ^ q := by
  have hsplit := Polynomial.divX_mul_X_add E
  have hE : E = E.divX * X := by
    simpa [h0] using hsplit.symm
  calc
    blockEval q E =
        blockEval q (E.divX * X) := by
          exact congrArg (blockEval q) hE
    _ = blockEval q E.divX * X ^ q := by
      simp [blockEval, Polynomial.eval_mul]

theorem blockRelation_divX
    {m q : ℕ} (g : Polynomial F)
    (E : Fin m → Polynomial (Polynomial F))
    (h0 : ∀ i, (E i).coeff 0 = 0)
    (hrel : BlockRelation q g E) :
    BlockRelation q g (fun i => (E i).divX) := by
  unfold BlockRelation at hrel ⊢
  have hprod :
      (∑ i : Fin m, blockEval q ((E i).divX) * g ^ (i : ℕ)) * X ^ q = 0 := by
    calc
      (∑ i : Fin m, blockEval q ((E i).divX) * g ^ (i : ℕ)) * X ^ q
          =
        ∑ i : Fin m,
          (blockEval q ((E i).divX) * g ^ (i : ℕ)) * X ^ q := by
            rw [Finset.sum_mul]
      _ =
        ∑ i : Fin m, blockEval q (E i) * g ^ (i : ℕ) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [blockEval_eq_blockEval_divX_mul (F := F) q (E i) (h0 i)]
          ring
      _ = 0 := hrel
  have hX : (X ^ q : Polynomial F) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  exact (mul_eq_zero.mp hprod).resolve_right hX

theorem adjoinRoot_mk_blockEval
    (q : ℕ) (E : Polynomial (Polynomial F)) :
    (AdjoinRoot.mk (X ^ q : Polynomial F)) (blockEval q E) =
      (AdjoinRoot.mk (X ^ q : Polynomial F)) (E.coeff 0) := by
  let φ : Polynomial F →+* AdjoinRoot (X ^ q : Polynomial F) :=
    AdjoinRoot.mk (X ^ q : Polynomial F)
  have hXq : φ (X ^ q : Polynomial F) = 0 := by
    exact AdjoinRoot.mk_self
  calc
    φ (blockEval q E)
        = eval (φ (X ^ q : Polynomial F)) (E.map φ) := by
            symm
            exact Polynomial.eval_map_apply φ (X ^ q : Polynomial F)
    _ = eval 0 (E.map φ) := by rw [hXq]
    _ = φ (eval 0 E) := by
      exact Polynomial.eval_zero_map φ E
    _ = φ (E.coeff 0) := by
      exact congrArg φ (Polynomial.coeff_zero_eq_eval_zero E).symm

def QuotientPowerIndependent
    (m q D : ℕ) (g : Polynomial F) : Prop :=
  ∀ a : Fin m → Polynomial F,
    (∀ i, (a i).natDegree ≤ D) →
    (∑ i : Fin m,
      (AdjoinRoot.mk (X ^ q : Polynomial F)) (a i) *
        ((AdjoinRoot.mk (X ^ q : Polynomial F)) g) ^ (i : ℕ)) = 0 →
    ∀ i, a i = 0

theorem firstBlock_vanishes_of_quotientPowerIndependent
    {m q D : ℕ} {g : Polynomial F}
    (hind : QuotientPowerIndependent (F := F) m q D g)
    (E : Fin m → Polynomial (Polynomial F))
    (hdeg : ∀ i j, ((E i).coeff j).natDegree ≤ D)
    (hrel : BlockRelation q g E) :
    ∀ i, (E i).coeff 0 = 0 := by
  apply hind (fun i => (E i).coeff 0)
  · intro i
    exact hdeg i 0
  · have hmap :
        (AdjoinRoot.mk (X ^ q : Polynomial F))
          (∑ i : Fin m, blockEval q (E i) * g ^ (i : ℕ)) = 0 := by
      rw [hrel]
      simp
    rw [map_sum] at hmap
    simpa [map_mul, map_pow, adjoinRoot_mk_blockEval (F := F)] using hmap

theorem blockRelation_blockTail
    {m q D : ℕ} {g : Polynomial F}
    (hind : QuotientPowerIndependent (F := F) m q D g)
    (E : Fin m → Polynomial (Polynomial F))
    (hdeg : ∀ i j, ((E i).coeff j).natDegree ≤ D)
    (hrel : BlockRelation q g E) :
    ∀ r, BlockRelation q g (fun i => blockTail r (E i)) := by
  intro r
  induction r with
  | zero =>
      simpa using hrel
  | succ r ihr =>
      apply blockRelation_divX (F := F) g (fun i => blockTail r (E i))
      · intro i
        apply firstBlock_vanishes_of_quotientPowerIndependent
          (F := F) hind (fun i => blockTail r (E i))
        · intro i j
          rw [blockTail_coeff]
          exact hdeg i (r + j)
        · exact ihr
      · exact ihr

theorem ln97_6_46_of_quotientPowerIndependent
    {m q D : ℕ} {g : Polynomial F}
    (hind : QuotientPowerIndependent (F := F) m q D g)
    (E : Fin m → Polynomial (Polynomial F))
    (hdeg : ∀ i j, ((E i).coeff j).natDegree ≤ D)
    (hrel : BlockRelation q g E) :
    ∀ i, E i = 0 := by
  intro i
  apply Polynomial.ext
  intro j
  have hrelTail :=
    blockRelation_blockTail (F := F) hind E hdeg hrel j
  have hzero :
      (blockTail j (E i)).coeff 0 = 0 := by
    have hall :=
      firstBlock_vanishes_of_quotientPowerIndependent
        (F := F) hind (fun i => blockTail j (E i))
        (by
          intro i' t
          rw [blockTail_coeff]
          exact hdeg i' (j + t))
        hrelTail
    exact hall i
  rw [blockTail_coeff] at hzero
  simpa using hzero

end LN97
end

section
namespace LN97

open Polynomial

abbrev XCardQuotient (F : Type*) [Field F] [Fintype F] :=
  AdjoinRoot (X ^ Fintype.card F : Polynomial F)

noncomputable def XCardMk (F : Type*) [Field F] [Fintype F] :
    Polynomial F →+* XCardQuotient F :=
  AdjoinRoot.mk (X ^ Fintype.card F : Polynomial F)

variable {F : Type*} [Field F] [Fintype F]

theorem mapped_firstBlockPolynomial_eval_eq_zero
    {m : ℕ}
    (a : Fin m → Polynomial F)
    (g : Polynomial F)
    (hrel :
      ∑ i : Fin m,
        (XCardMk F) (a i) *
          ((XCardMk F) g) ^ (i : ℕ) = 0) :
    Polynomial.eval ((XCardMk F) g)
      (Polynomial.map (XCardMk F)
        (firstBlockPolynomial a)) = 0 := by
  rw [map_firstBlockPolynomial]
  simpa [eval_firstBlockPolynomial] using hrel

theorem map_orbit_eval_zero_of_map_A_eval_zero
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    {m : ℕ}
    (phi : R →+* S)
    (zeta : R)
    (A : Polynomial R)
    (y : S)
    (hm : 0 < m)
    (hA : Polynomial.eval y (Polynomial.map phi A) = 0) :
    Polynomial.eval y
      (Polynomial.map phi (domainOrbitProduct m zeta A)) = 0 := by
  unfold domainOrbitProduct
  rw [Polynomial.eval_map]
  rw [Polynomial.eval₂_finsetProd]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hm)
  simpa [domainOrbitFactor, Polynomial.eval_map] using hA

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F]

noncomputable def firstBlockCleared {m : ℕ}
    (zeta : F) (a : Fin m → Polynomial F) (f : Polynomial F) : Polynomial F :=
  ∑ i ∈ Finset.range m,
    (firstBlockSymmetric zeta a).coeff i * C (f.eval 0) ^ i * f ^ (m - 1 - i)

theorem firstBlockCleared_natDegree_le
    {m D : ℕ} (hm : 0 < m) (zeta : F)
    (a : Fin m → Polynomial F) (ha : ∀ i, (a i).natDegree ≤ D)
    (f : Polynomial F) :
    (firstBlockCleared zeta a f).natDegree ≤ m * D + (m - 1) * f.natDegree := by
  unfold firstBlockCleared
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  calc
    _ ≤ ((firstBlockSymmetric zeta a).coeff i * C (f.eval 0) ^ i).natDegree +
        (f ^ (m - 1 - i)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ m * D + (m - 1 - i) * f.natDegree := by
      apply Nat.add_le_add
      · rw [← map_pow]
        exact (Polynomial.natDegree_mul_C_le _ _).trans
          (firstBlockSymmetric_coeff_natDegree_le hm zeta a ha i)
      · exact Polynomial.natDegree_pow_le
    _ ≤ m * D + (m - 1) * f.natDegree :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _

theorem pow_mul_card_sub_one_pow
    {R : Type*} [CommMonoid R] (x : R) {q n i : ℕ}
    (hq : 0 < q) (hi : i ≤ n) :
    x ^ n * (x ^ (q - 1)) ^ i = (x ^ q) ^ i * x ^ (n - i) := by
  simp only [← pow_mul, ← pow_add]
  congr 1
  have hq' : q - 1 + 1 = q := Nat.sub_add_cancel hq
  have hi' : n - i + i = n := Nat.sub_add_cancel hi
  nlinarith

theorem firstBlock_degree_budget {q m k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hkq : k ≤ q / m) :
    m * (q / m - k) + (m - 1) * k < q := by
  have hdiv : m * (q / m) ≤ q := Nat.mul_div_le q m
  have hsub : q / m - k + k = q / m := Nat.sub_add_cancel hkq
  have hm' : m - 1 + 1 = m := Nat.sub_add_cancel hm
  nlinarith

theorem firstBlockCleared_map_eq_mul_eval₂
    {K : Type*} [Field K] (phi : Polynomial F →+* K)
    {m : ℕ} (hm : 0 < m) {zeta : F} (hzeta : IsPrimitiveRoot zeta m)
    (a : Fin m → Polynomial F) (f : Polynomial F) (hf : phi f ≠ 0) :
    phi (firstBlockCleared zeta a f) =
      (phi f) ^ (m - 1) *
        (firstBlockSymmetric zeta a).eval₂ phi (phi (C (f.eval 0)) / phi f) := by
  have hdeg : (firstBlockSymmetric zeta a).natDegree < m :=
    lt_of_le_of_lt (firstBlockSymmetric_natDegree_le hm hzeta a) (by omega)
  rw [eval₂_eq_sum_range' phi hdeg]
  simp only [firstBlockCleared, map_sum, map_mul, map_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ m - 1 := by have := Finset.mem_range.mp hi; omega
  rw [div_pow, pow_sub₀ (phi f) hf hi']
  ring

variable [Fintype F]

theorem XCardMk_pow_card (f : Polynomial F) :
    (XCardMk F) (f ^ Fintype.card F) = (XCardMk F) (C (f.eval 0)) := by
  have hh :
      (XCardMk F).comp (FiniteField.frobeniusAlgHom F (Polynomial F)).toRingHom =
        (XCardMk F).comp (Polynomial.C.comp (Polynomial.evalRingHom 0)) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [RingHom.comp_apply, FiniteField.frobeniusAlgHom_apply,
        ← map_pow, FiniteField.pow_card]
    · change (XCardMk F) (X ^ Fintype.card F) = (XCardMk F) (C (eval 0 X))
      simp [XCardMk]
  exact DFunLike.congr_fun hh f

theorem firstBlockSymmetric_quotient_eval_eq_zero
    {m : ℕ} (hm : 0 < m) {zeta : F} (hzeta : IsPrimitiveRoot zeta m)
    (a : Fin m → Polynomial F) (g : Polynomial F)
    (hrel : ∑ i : Fin m, (XCardMk F) (a i) * ((XCardMk F) g) ^ (i : ℕ) = 0) :
    (firstBlockSymmetric zeta a).eval₂ (XCardMk F) (((XCardMk F) g) ^ m) = 0 := by
  have hA := mapped_firstBlockPolynomial_eval_eq_zero a g hrel
  have hB := map_orbit_eval_zero_of_map_A_eval_zero
    (XCardMk F) (C zeta) (firstBlockPolynomial a) ((XCardMk F) g) hm hA
  change eval ((XCardMk F) g) (map (XCardMk F) (firstBlockOrbitProduct zeta a)) = 0 at hB
  rw [firstBlockOrbit_eq_symmetric_comp hm hzeta, eval_map, eval₂_comp] at hB
  simpa using hB

theorem firstBlockCleared_quotient_eq_zero
    {m : ℕ} (hm : 0 < m) (hmq : m ∣ Fintype.card F - 1)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta m)
    (a : Fin m → Polynomial F) (f : Polynomial F)
    (hrel : ∑ i : Fin m, (XCardMk F) (a i) *
      ((XCardMk F) (f ^ ((Fintype.card F - 1) / m))) ^ (i : ℕ) = 0) :
    (XCardMk F) (firstBlockCleared zeta a f) = 0 := by
  have hG := firstBlockSymmetric_quotient_eval_eq_zero hm hzeta a
    (f ^ ((Fintype.card F - 1) / m)) hrel
  rw [map_pow, ← pow_mul, Nat.div_mul_cancel hmq] at hG
  have hdeg : (firstBlockSymmetric zeta a).natDegree < m :=
    lt_of_le_of_lt (firstBlockSymmetric_natDegree_le hm hzeta a) (by omega)
  rw [eval₂_eq_sum_range' (XCardMk F) hdeg] at hG
  calc
    (XCardMk F) (firstBlockCleared zeta a f) =
        ((XCardMk F) f) ^ (m - 1) *
          ∑ i ∈ Finset.range m, (XCardMk F) ((firstBlockSymmetric zeta a).coeff i) *
            (((XCardMk F) f) ^ (Fintype.card F - 1)) ^ i := by
      simp only [firstBlockCleared, map_sum, map_mul, map_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ m - 1 := by have := Finset.mem_range.mp hi; omega
      have hp := pow_mul_card_sub_one_pow ((XCardMk F) f)
        (q := Fintype.card F) Fintype.card_pos hi'
      have hf : ((XCardMk F) f) ^ Fintype.card F = (XCardMk F) (C (f.eval 0)) := by
        rw [← map_pow, XCardMk_pow_card]
      rw [hf] at hp
      calc
        _ = (XCardMk F) ((firstBlockSymmetric zeta a).coeff i) *
            (((XCardMk F) (C (f.eval 0))) ^ i * ((XCardMk F) f) ^ (m - 1 - i)) := by ring
        _ = _ := by rw [← hp]; ring
    _ = 0 := by rw [hG, mul_zero]

theorem eq_zero_of_XCardMk_eq_zero {P : Polynomial F}
    (hdeg : P.natDegree < Fintype.card F) (hzero : (XCardMk F) P = 0) : P = 0 := by
  apply Polynomial.eq_zero_of_dvd_of_natDegree_lt
    (AdjoinRoot.mk_eq_zero.mp hzero)
  simpa using hdeg

theorem firstBlockCleared_eq_zero
    {m D : ℕ} (hm : 0 < m) (hmq : m ∣ Fintype.card F - 1)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta m)
    (a : Fin m → Polynomial F) (ha : ∀ i, (a i).natDegree ≤ D)
    (f : Polynomial F)
    (hbudget : m * D + (m - 1) * f.natDegree < Fintype.card F)
    (hrel : ∑ i : Fin m, (XCardMk F) (a i) *
      ((XCardMk F) (f ^ ((Fintype.card F - 1) / m))) ^ (i : ℕ) = 0) :
    firstBlockCleared zeta a f = 0 := by
  exact eq_zero_of_XCardMk_eq_zero
    ((firstBlockCleared_natDegree_le hm zeta a ha f).trans_lt hbudget)
    (firstBlockCleared_quotient_eq_zero hm hmq hzeta a f hrel)

theorem ln97_6_20
    {m D : ℕ} (hm : 0 < m) (hmq : m ∣ Fintype.card F - 1)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta m)
    (a : Fin m → Polynomial F) (ha : ∀ i, (a i).natDegree ≤ D)
    (f : Polynomial F) (hf : f ≠ 0)
    (hbudget : m * D + (m - 1) * f.natDegree < Fintype.card F)
    (hrel : ∑ i : Fin m, (XCardMk F) (a i) *
      ((XCardMk F) (f ^ ((Fintype.card F - 1) / m))) ^ (i : ℕ) = 0) :
    (firstBlockSymmetric zeta a).eval₂ (algebraMap (Polynomial F) (RatFunc F))
      ((algebraMap (Polynomial F) (RatFunc F)) (C (f.eval 0)) /
        (algebraMap (Polynomial F) (RatFunc F)) f) = 0 := by
  have hzero := firstBlockCleared_eq_zero hm hmq hzeta a ha f hbudget hrel
  have hf' : (algebraMap (Polynomial F) (RatFunc F)) f ≠ 0 :=
    RatFunc.algebraMap_ne_zero hf
  have hmap := firstBlockCleared_map_eq_mul_eval₂
    (algebraMap (Polynomial F) (RatFunc F)) hm hzeta a f hf'
  rw [hzero, map_zero] at hmap
  exact (mul_eq_zero.mp hmap.symm).resolve_left (pow_ne_zero _ hf')

end LN97
end

section
namespace LN97

open Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem polynomial_eq_zero_of_aeval_eq_zero_of_natDegree_lt_minpoly
    (Y : L) (P : Polynomial K)
    (hdeg : P.natDegree < (minpoly K Y).natDegree)
    (hroot : (Polynomial.aeval Y) P = 0) :
    P = 0 := by
  exact Polynomial.eq_zero_of_dvd_of_natDegree_lt
    (minpoly.dvd K Y hroot) hdeg

theorem polynomial_eq_zero_of_aeval_eq_zero_of_natDegree_lt_degree
    (Y : L) (m : ℕ)
    (hYdeg : (minpoly K Y).natDegree = m)
    (P : Polynomial K)
    (hPdeg : P.natDegree < m)
    (hroot : (Polynomial.aeval Y) P = 0) :
    P = 0 := by
  apply polynomial_eq_zero_of_aeval_eq_zero_of_natDegree_lt_minpoly Y P
  · simpa [hYdeg] using hPdeg
  · exact hroot

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F]

structure KummerRootData (m : ℕ) (f : Polynomial F) where
  L : Type*
  instFieldL : Field L
  instAlgebra : Algebra (RatFunc F) L
  Y : L
  minpoly_degree : (minpoly (RatFunc F) Y).natDegree = m
  pow_eq :
    Y ^ m =
      algebraMap (RatFunc F) L
        ((algebraMap (Polynomial F) (RatFunc F)) f)

instance {m : ℕ} {f : Polynomial F} (K : KummerRootData m f) : Field K.L := K.instFieldL
instance {m : ℕ} {f : Polynomial F} (K : KummerRootData m f) : Algebra (RatFunc F) K.L := K.instAlgebra

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F]

noncomputable def kummerPolynomial
    (m : ℕ) (f : Polynomial F) : Polynomial (Polynomial F) :=
  X ^ m - C f

noncomputable def kummerRatFuncPolynomial
    (m : ℕ) (f : Polynomial F) : Polynomial (RatFunc F) :=
  X ^ m - C ((algebraMap (Polynomial F) (RatFunc F)) f)

@[simp]
theorem map_kummerPolynomial
    (m : ℕ) (f : Polynomial F) :
    (kummerPolynomial m f).map
        (algebraMap (Polynomial F) (RatFunc F)) =
      kummerRatFuncPolynomial m f := by
  simp [kummerPolynomial, kummerRatFuncPolynomial]

theorem kummerPolynomial_monic
    {m : ℕ} (hm : 0 < m) (f : Polynomial F) :
    (kummerPolynomial m f).Monic := by
  exact Polynomial.monic_X_pow_sub_C f (Nat.ne_of_gt hm)

theorem kummerRatFuncPolynomial_monic
    {m : ℕ} (hm : 0 < m) (f : Polynomial F) :
    (kummerRatFuncPolynomial m f).Monic := by
  exact Polynomial.monic_X_pow_sub_C
    ((algebraMap (Polynomial F) (RatFunc F)) f)
    (Nat.ne_of_gt hm)

theorem kummerRatFuncPolynomial_irreducible
    {m : ℕ} (hm : 0 < m) {f : Polynomial F}
    (hirr : Irreducible (kummerPolynomial m f)) :
    Irreducible (kummerRatFuncPolynomial m f) := by
  have hmonic : (kummerPolynomial m f).Monic :=
    kummerPolynomial_monic hm f
  rw [← map_kummerPolynomial]
  exact
    (hmonic.irreducible_iff_irreducible_map_fraction_map
      (K := RatFunc F)).mp hirr

noncomputable def kummerRootDataOfIrreducible
    {m : ℕ} (hm : 0 < m) {f : Polynomial F}
    (hirr : Irreducible (kummerPolynomial m f)) :
    KummerRootData m f := by
  have hPirr : Irreducible (kummerRatFuncPolynomial m f) :=
    kummerRatFuncPolynomial_irreducible hm hirr
  letI : Fact (Irreducible (kummerRatFuncPolynomial m f)) := ⟨hPirr⟩
  have hPmonic : (kummerRatFuncPolynomial m f).Monic :=
    kummerRatFuncPolynomial_monic hm f
  have hPne : kummerRatFuncPolynomial m f ≠ 0 := hPmonic.ne_zero
  refine
    { L := AdjoinRoot (kummerRatFuncPolynomial m f)
      instFieldL := inferInstance
      instAlgebra := inferInstance
      Y := AdjoinRoot.root (kummerRatFuncPolynomial m f)
      minpoly_degree := ?_
      pow_eq := ?_ }
  · have hminpoly :
        minpoly (RatFunc F)
            (AdjoinRoot.root (kummerRatFuncPolynomial m f)) =
          kummerRatFuncPolynomial m f := by
      calc
        minpoly (RatFunc F)
            (AdjoinRoot.root (kummerRatFuncPolynomial m f)) =
            kummerRatFuncPolynomial m f *
              C (kummerRatFuncPolynomial m f).leadingCoeff⁻¹ :=
          AdjoinRoot.minpoly_root hPne
        _ = kummerRatFuncPolynomial m f := by
          simp [hPmonic.leadingCoeff]
    rw [hminpoly]
    change
      (X ^ m - C ((algebraMap (Polynomial F) (RatFunc F)) f)).natDegree = m
    exact Polynomial.natDegree_X_pow_sub_C
  · rw [AdjoinRoot.algebraMap_eq]
    apply sub_eq_zero.mp
    have hroot :=
      (AdjoinRoot.mk_self
        (f := kummerRatFuncPolynomial m f))
    change
      (AdjoinRoot.mk (kummerRatFuncPolynomial m f))
          (X ^ m - C ((algebraMap (Polynomial F) (RatFunc F)) f)) = 0
        at hroot
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at hroot
    exact hroot

end LN97
end

section
namespace LN97

open Polynomial

theorem polynomial_eq_zero_of_eval₂_inv_eq_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (hm : 0 < m) (Y : L) (hY : Y ≠ 0)
    (hYdeg : (minpoly K Y).natDegree = m)
    (P : Polynomial K) (hP : P.natDegree ≤ m - 1)
    (hroot : P.eval₂ (algebraMap K L) Y⁻¹ = 0) : P = 0 := by
  letI : Invertible (Y⁻¹) := invertibleOfNonzero (inv_ne_zero hY)
  have hreflect := (Polynomial.eval₂_reflect_eq_zero_iff
    (algebraMap K L) (Y⁻¹) (m - 1) P hP).mpr hroot
  have hr : (Polynomial.aeval Y) (P.reflect (m - 1)) = 0 := by
    simpa only [invOf_eq_inv, inv_inv, Polynomial.aeval_def] using hreflect
  have hd : (P.reflect (m - 1)).natDegree < m := by
    exact (Polynomial.natDegree_reflect_le.trans (max_le le_rfl hP)).trans_lt (by omega)
  exact Polynomial.reflect_eq_zero_iff.mp
    (polynomial_eq_zero_of_aeval_eq_zero_of_natDegree_lt_degree Y m hYdeg _ hd hr)

variable {F : Type*} [Field F]

theorem firstBlockPolynomial_coeff_fin {m : ℕ} (a : Fin m → Polynomial F) (i : Fin m) :
    (firstBlockPolynomial a).coeff (i : ℕ) = a i := by
  classical
  simp only [firstBlockPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    have hne : (i : ℕ) ≠ (j : ℕ) := by intro h; exact hji (Fin.ext h.symm)
    simp [hne]
  · simp

theorem firstBlock_vanishes_of_inverse_root_orbit
    {L : Type*} [Field L] [Algebra (RatFunc F) L]
    {m : ℕ} (hm : 0 < m) {zeta : F} (hzeta : IsPrimitiveRoot zeta m)
    (Y : L) (hY : Y ≠ 0) (hYdeg : (minpoly (RatFunc F) Y).natDegree = m)
    (a : Fin m → Polynomial F)
    (hG : (firstBlockSymmetric zeta a).eval₂
      ((algebraMap (RatFunc F) L).comp (algebraMap (Polynomial F) (RatFunc F)))
      ((Y⁻¹) ^ m) = 0) : ∀ i, a i = 0 := by
  let iota : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  let phi : Polynomial F →+* L := (algebraMap (RatFunc F) L).comp iota
  have hB : (firstBlockOrbitProduct zeta a).eval₂ phi Y⁻¹ = 0 := by
    rw [firstBlockOrbit_eq_symmetric_comp hm hzeta, Polynomial.eval₂_comp]
    simpa [phi, iota] using hG
  rw [firstBlockOrbitProduct, domainOrbitProduct, Polynomial.eval₂_finsetProd] at hB
  obtain ⟨j, hj, hfactor⟩ := Finset.prod_eq_zero_iff.mp hB
  let P := domainOrbitFactor (C zeta) (firstBlockPolynomial a) j
  have hP : P.natDegree ≤ m - 1 := by
    calc
      P.natDegree ≤ (firstBlockPolynomial a).natDegree *
          (C ((C zeta) ^ j) * X).natDegree := Polynomial.natDegree_comp_le
      _ ≤ (firstBlockPolynomial a).natDegree * 1 := by
        apply Nat.mul_le_mul_left
        simpa using Polynomial.natDegree_C_mul_le ((C zeta) ^ j) (X : Polynomial (Polynomial F))
      _ ≤ m - 1 := by simpa using firstBlockPolynomial_natDegree_le hm a
  have hzero : P.map iota = 0 := by
    apply polynomial_eq_zero_of_eval₂_inv_eq_zero hm Y hY hYdeg
    · exact Polynomial.natDegree_map_le.trans hP
    · rw [Polynomial.eval₂_map]
      exact hfactor
  have hPzero : P = 0 := Polynomial.map_injective iota (RatFunc.algebraMap_injective F)
    (by simpa using hzero)
  have hscale : (C zeta) ^ j ∈ nonZeroDivisors (Polynomial F) := by
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      (pow_ne_zero _ (Polynomial.C_ne_zero.mpr (hzeta.ne_zero (Nat.ne_of_gt hm))))
  have hA : firstBlockPolynomial a = 0 :=
    (Polynomial.comp_C_mul_X_eq_zero_iff hscale).mp hPzero
  intro i
  have hc := congrArg (fun Q : Polynomial (Polynomial F) => Q.coeff (i : ℕ)) hA
  simpa only [firstBlockPolynomial_coeff_fin, Polynomial.coeff_zero] using hc

noncomputable def normalizedKummerBase (f : Polynomial F) : Polynomial F :=
  C ((f.eval 0)⁻¹) * f

variable [Fintype F]

theorem exists_primitiveRoot_of_dvd_card_sub_one
    {m : ℕ} (_hm : 0 < m) (hmq : m ∣ Fintype.card F - 1) :
    ∃ zeta : F, IsPrimitiveRoot zeta m := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hu' : IsPrimitiveRoot (u : F) (Fintype.card F - 1) := by
    rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf]
    simpa [Nat.card_eq_fintype_card, Fintype.card_units] using hu
  exact ⟨(u : F) ^ ((Fintype.card F - 1) / m),
    hu'.pow (by have := Fintype.one_lt_card (α := F); omega)
      (Nat.div_mul_cancel hmq).symm⟩

theorem quotientPowerIndependent_of_kummerRootData
    {m D : ℕ} (hm : 0 < m) (hmq : m ∣ Fintype.card F - 1)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta m)
    (f : Polynomial F) (hf0 : f.eval 0 ≠ 0)
    (hbudget : m * D + (m - 1) * f.natDegree < Fintype.card F)
    (K : KummerRootData m (normalizedKummerBase f)) :
    QuotientPowerIndependent m (Fintype.card F) D
      (f ^ ((Fintype.card F - 1) / m)) := by
  intro a ha hrel
  let iota : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  let rho : RatFunc F →+* K.L := algebraMap (RatFunc F) K.L
  have hf : f ≠ 0 := by intro h; simp [h] at hf0
  have hf' : iota f ≠ 0 := RatFunc.algebraMap_ne_zero hf
  have hc : iota (C (f.eval 0)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hf0)
  have hcinv : iota (C ((f.eval 0)⁻¹)) = (iota (C (f.eval 0)))⁻¹ :=
    map_inv₀ (iota.comp Polynomial.C) (f.eval 0)
  have hnorm : iota (normalizedKummerBase f) = (iota (C (f.eval 0)))⁻¹ * iota f := by
    rw [normalizedKummerBase, map_mul, hcinv]
  have hY : K.Y ≠ 0 := by
    intro hz
    have hp := K.pow_eq
    rw [hz, zero_pow (Nat.ne_of_gt hm)] at hp
    have hp' : rho (iota (normalizedKummerBase f)) = 0 := hp.symm
    rw [hnorm] at hp'
    exact ((_root_.map_ne_zero rho).mpr (mul_ne_zero (inv_ne_zero hc) hf')) hp'
  have hinv : (K.Y⁻¹) ^ m = rho (iota (C (f.eval 0)) / iota f) := by
    rw [inv_pow, K.pow_eq]
    change (rho (iota (normalizedKummerBase f)))⁻¹ = _
    rw [hnorm, map_mul, map_inv₀, mul_inv, inv_inv]
    simp only [div_eq_mul_inv, map_mul, map_inv₀]
  have h620 := ln97_6_20 hm hmq hzeta a ha f hf hbudget hrel
  have hG := congrArg rho h620
  rw [Polynomial.hom_eval₂, map_zero] at hG
  apply firstBlock_vanishes_of_inverse_root_orbit hm hzeta K.Y hY K.minpoly_degree a
  rw [hinv]
  exact hG

theorem quotientPowerIndependent_of_normalized_irreducible
    {m D : ℕ} (hm : 0 < m) (hmq : m ∣ Fintype.card F - 1)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta m)
    (f : Polynomial F) (hf0 : f.eval 0 ≠ 0)
    (hbudget : m * D + (m - 1) * f.natDegree < Fintype.card F)
    (hirr : Irreducible (kummerPolynomial m (normalizedKummerBase f))) :
    QuotientPowerIndependent m (Fintype.card F) D
      (f ^ ((Fintype.card F - 1) / m)) :=
  quotientPowerIndependent_of_kummerRootData hm hmq hzeta f hf0 hbudget
    (kummerRootDataOfIrreducible hm hirr)

theorem ln97_6_46_of_normalized_irreducible
    {m D : ℕ} (hm : 0 < m) (hmq : m ∣ Fintype.card F - 1)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta m)
    (f : Polynomial F) (hf0 : f.eval 0 ≠ 0)
    (hbudget : m * D + (m - 1) * f.natDegree < Fintype.card F)
    (hirr : Irreducible (kummerPolynomial m (normalizedKummerBase f)))
    (E : Fin m → Polynomial (Polynomial F))
    (hdeg : ∀ i j, ((E i).coeff j).natDegree ≤ D)
    (hrel : BlockRelation (Fintype.card F) (f ^ ((Fintype.card F - 1) / m)) E) :
    ∀ i, E i = 0 :=
  ln97_6_46_of_quotientPowerIndependent
    (quotientPowerIndependent_of_normalized_irreducible hm hmq hzeta f hf0 hbudget hirr)
    E hdeg hrel

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F]

def KummerAbsolutelyIrreducible (m : ℕ) (f : Polynomial F) : Prop :=
  Irreducible (kummerPolynomial m (f.map (algebraMap F (AlgebraicClosure F))))

theorem kummer_irreducible_normalize_of_isAlgClosed
    [IsAlgClosed F] {m : ℕ} (hm : 0 < m)
    (f : Polynomial F) (a : F) (ha : a ≠ 0)
    (hirr : Irreducible (kummerPolynomial m f)) :
    Irreducible (kummerPolynomial m (C a⁻¹ * f)) := by
  obtain ⟨alpha, halpha⟩ := IsAlgClosed.exists_pow_nat_eq a hm
  have halpha0 : alpha ≠ 0 := by
    intro h
    simp [h, zero_pow (Nat.ne_of_gt hm)] at halpha
    exact ha halpha.symm
  letI : Invertible (C alpha : Polynomial F) :=
    (IsUnit.map Polynomial.C (isUnit_iff_ne_zero.mpr halpha0)).invertible
  let e := Polynomial.algEquivCMulXAddC (C alpha : Polynomial F) 0
  have he : Irreducible (e (kummerPolynomial m f)) :=
    hirr.map e.toRingEquiv.toMulEquiv
  have heq : e (kummerPolynomial m f) =
      C (C a) * kummerPolynomial m (C a⁻¹ * f) := by
    simp only [e, Polynomial.algEquivCMulXAddC_apply, kummerPolynomial,
      map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.algebraMap_eq, map_zero, add_zero, mul_pow,
      ← Polynomial.C_pow, halpha]
    rw [mul_sub, ← Polynomial.C_mul, ← mul_assoc, ← Polynomial.C_mul,
      mul_inv_cancel₀ ha, Polynomial.C_1, one_mul]
  rw [heq] at he
  exact (irreducible_isUnit_mul
    ((isUnit_iff_ne_zero.mpr ha).map Polynomial.C |>.map Polynomial.C)).mp he

theorem KummerAbsolutelyIrreducible.normalized_irreducible
    {m : ℕ} {f : Polynomial F} (hirr : KummerAbsolutelyIrreducible m f)
    (hm : 0 < m) (hf0 : f.eval 0 ≠ 0) :
    Irreducible (kummerPolynomial m (normalizedKummerBase f)) := by
  let phi := algebraMap F (AlgebraicClosure F)
  have h := kummer_irreducible_normalize_of_isAlgClosed hm (f.map phi)
    (phi (f.eval 0)) ((map_ne_zero phi).mpr hf0) hirr
  apply Polynomial.Monic.irreducible_of_irreducible_map (Polynomial.mapRingHom phi)
    _ (kummerPolynomial_monic hm _)
  simpa [kummerPolynomial, normalizedKummerBase, Polynomial.map_mul,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    map_inv₀] using h

theorem KummerAbsolutelyIrreducible.taylor
    {m : ℕ} {f : Polynomial F} (hirr : KummerAbsolutelyIrreducible m f) (c : F) :
    KummerAbsolutelyIrreducible m (Polynomial.taylor c f) := by
  let phi := algebraMap F (AlgebraicClosure F)
  let e := Polynomial.mapEquiv (Polynomial.taylorEquiv (phi c)).toRingEquiv
  have h := hirr.map e.toMulEquiv
  change Irreducible (e (kummerPolynomial m (f.map phi))) at h
  convert h using 1
  simp only [KummerAbsolutelyIrreducible, e, Polynomial.mapEquiv_apply,
    kummerPolynomial, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_taylor, phi] <;> rfl

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [Fintype F]

theorem exists_eval_ne_zero_of_natDegree_lt_card
    (P : Polynomial F)
    (hP : P ≠ 0)
    (hdeg : P.natDegree < Fintype.card F) :
    ∃ c : F, eval c P ≠ 0 := by
  classical
  by_contra h
  have hall : ∀ c : F, eval c P = 0 := by
    intro c
    by_contra hc
    exact h ⟨c, hc⟩
  have hzero : P = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      P
      (f := fun c : F => c)
      Function.injective_id
      hall
      hdeg
  exact hP hzero

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F]

noncomputable def blockTranslate (c : F) (E : Polynomial (Polynomial F)) :
    Polynomial (Polynomial F) :=
  Polynomial.taylor (C c) (E.map (Polynomial.taylorAlgHom c).toRingHom)

theorem coeffNatDegreeLE_taylor_constant {D : ℕ}
    {E : Polynomial (Polynomial F)} (hE : CoeffNatDegreeLE D E) (c : F) :
    CoeffNatDegreeLE D (Polynomial.taylor (C c) E) := by
  intro j
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_apply,
    Polynomial.sum_def, Polynomial.eval_finsetSum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  rw [Polynomial.eval_monomial]
  calc
    ((↑(k.choose j) * E.coeff k) * (C c) ^ (k - j)).natDegree
        ≤ (↑(k.choose j) * E.coeff k).natDegree + ((C c) ^ (k - j)).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ (0 + D) + 0 := by
      apply Nat.add_le_add
      · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (by simp) (hE k))
      · simp
    _ = D := by omega

theorem coeffNatDegreeLE_blockTranslate {D : ℕ}
    {E : Polynomial (Polynomial F)} (hE : CoeffNatDegreeLE D E) (c : F) :
    CoeffNatDegreeLE D (blockTranslate c E) := by
  apply coeffNatDegreeLE_taylor_constant
  intro j
  rw [Polynomial.coeff_map]
  change (Polynomial.taylor c (E.coeff j)).natDegree ≤ D
  simpa only [Polynomial.natDegree_taylor] using hE j

theorem blockTranslate_eq_zero_iff (c : F) (E : Polynomial (Polynomial F)) :
    blockTranslate c E = 0 ↔ E = 0 := by
  rw [blockTranslate, Polynomial.taylor_eq_zero]
  exact Polynomial.map_eq_zero_iff (Polynomial.taylor_injective c)

variable [Fintype F]

theorem taylor_X_pow_card (c : F) :
    Polynomial.taylor c (X ^ Fintype.card F) =
      (X : Polynomial F) ^ Fintype.card F + C c := by
  rw [Polynomial.taylor_X_pow]
  have h := (FiniteField.frobeniusAlgHom F (Polynomial F)).map_add X (C c)
  change (X + C c) ^ Fintype.card F =
    (X : Polynomial F) ^ Fintype.card F + (C c) ^ Fintype.card F at h
  simpa only [← Polynomial.C_pow, FiniteField.pow_card] using h

theorem blockEval_blockTranslate (c : F) (E : Polynomial (Polynomial F)) :
    blockEval (Fintype.card F) (blockTranslate c E) =
      Polynomial.taylor c (blockEval (Fintype.card F) E) := by
  unfold blockEval blockTranslate
  rw [Polynomial.taylor_eval]
  have h := Polynomial.eval₂_at_apply
    (Polynomial.taylorAlgHom c).toRingHom (X ^ Fintype.card F) (p := E)
  rw [← Polynomial.eval_map] at h
  change eval (Polynomial.taylor c (X ^ Fintype.card F))
    (E.map (Polynomial.taylorAlgHom c).toRingHom) =
      Polynomial.taylor c (eval (X ^ Fintype.card F) E) at h
  rw [taylor_X_pow_card] at h
  exact h

theorem BlockRelation.blockTranslate {m : ℕ} {g : Polynomial F}
    {E : Fin m → Polynomial (Polynomial F)}
    (hrel : BlockRelation (Fintype.card F) g E) (c : F) :
    BlockRelation (Fintype.card F) (Polynomial.taylor c g)
      (fun i => blockTranslate c (E i)) := by
  have h := congrArg (Polynomial.taylorAlgHom c) hrel
  simp only [BlockRelation, map_sum, map_mul, map_pow, map_zero] at h ⊢
  change (∑ i : Fin m, Polynomial.taylor c (blockEval (Fintype.card F) (E i)) *
    (Polynomial.taylor c g) ^ (i : ℕ)) = 0 at h
  simpa only [blockEval_blockTranslate] using h

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [Fintype F]

theorem ln97_6_46_of_degree_budget
    {m D : ℕ} (hm : 2 ≤ m) (hmq : m ∣ Fintype.card F - 1)
    (f : Polynomial F) (hf : f ≠ 0)
    (hirr : KummerAbsolutelyIrreducible m f)
    (hbudget : m * D + (m - 1) * f.natDegree < Fintype.card F)
    (E : Fin m → Polynomial (Polynomial F))
    (hdeg : ∀ i j, ((E i).coeff j).natDegree ≤ D)
    (hrel : BlockRelation (Fintype.card F) (f ^ ((Fintype.card F - 1) / m)) E) :
    ∀ i, E i = 0 := by
  have hm0 : 0 < m := by omega
  have hkq : f.natDegree < Fintype.card F := by
    have hmul : f.natDegree ≤ (m - 1) * f.natDegree := by
      calc
        f.natDegree = 1 * f.natDegree := by omega
        _ ≤ (m - 1) * f.natDegree := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨c, hc⟩ := exists_eval_ne_zero_of_natDegree_lt_card f hf hkq
  obtain ⟨zeta, hzeta⟩ := exists_primitiveRoot_of_dvd_card_sub_one hm0 hmq
  have hc0 : (Polynomial.taylor c f).eval 0 ≠ 0 := by
    simpa only [Polynomial.taylor_eval, zero_add] using hc
  have hbudget' : m * D + (m - 1) * (Polynomial.taylor c f).natDegree <
      Fintype.card F := by
    simpa only [Polynomial.natDegree_taylor] using hbudget
  have hrel' := hrel.blockTranslate c
  rw [Polynomial.taylor_pow] at hrel'
  have hz := ln97_6_46_of_normalized_irreducible hm0 hmq hzeta
    (Polynomial.taylor c f) hc0 hbudget'
    ((hirr.taylor c).normalized_irreducible hm0 hc0)
    (fun i => blockTranslate c (E i))
    (fun i => coeffNatDegreeLE_blockTranslate (hdeg i) c) hrel'
  intro i
  exact (blockTranslate_eq_zero_iff c (E i)).mp (hz i)

end LN97
end

section
namespace LN97

open Polynomial

abbrev StepanovUnknownIndex (m u D : ℕ) :=
  Fin m × (Fin (u + 1) × Fin (D + 1))

abbrev StepanovUnknowns (F : Type*) (m u D : ℕ) :=
  StepanovUnknownIndex m u D → F

variable {F : Type*} [Field F] [DecidableEq F]

noncomputable def stepanovInnerPolynomial
    {m u D : ℕ}
    (v : StepanovUnknowns F m u D)
    (i : Fin m) (j : Fin (u + 1)) :
    Polynomial F :=
  (Polynomial.ofFn (D + 1))
    (fun l : Fin (D + 1) => v (i, (j, l)))

noncomputable def stepanovDecode
    {m u D : ℕ}
    (v : StepanovUnknowns F m u D)
    (i : Fin m) :
    Polynomial (Polynomial F) :=
  (Polynomial.ofFn (u + 1))
    (fun j : Fin (u + 1) => stepanovInnerPolynomial v i j)

theorem stepanovInnerPolynomial_natDegree_le
    {m u D : ℕ}
    (v : StepanovUnknowns F m u D)
    (i : Fin m) (j : Fin (u + 1)) :
    (stepanovInnerPolynomial v i j).natDegree ≤ D := by
  have hlt :
      (stepanovInnerPolynomial v i j).natDegree < D + 1 := by
    simpa [stepanovInnerPolynomial] using
      (Polynomial.ofFn_natDegree_lt
        (R := F) (n := D + 1) (Nat.succ_pos D)
        (fun l : Fin (D + 1) => v (i, (j, l))))
  omega

theorem stepanovDecode_natDegree_le
    {m u D : ℕ}
    (v : StepanovUnknowns F m u D)
    (i : Fin m) :
    (stepanovDecode v i).natDegree ≤ u := by
  have hlt :
      (stepanovDecode v i).natDegree < u + 1 := by
    simpa [stepanovDecode] using
      (Polynomial.ofFn_natDegree_lt
        (R := Polynomial F) (n := u + 1) (Nat.succ_pos u)
        (fun j : Fin (u + 1) => stepanovInnerPolynomial v i j))
  omega

theorem stepanovDecode_coeff_natDegree_le
    {m u D : ℕ}
    (v : StepanovUnknowns F m u D)
    (i : Fin m) (j : ℕ) :
    ((stepanovDecode v i).coeff j).natDegree ≤ D := by
  by_cases hj : j < u + 1
  · change
      (((Polynomial.ofFn (u + 1))
        (fun jj : Fin (u + 1) =>
          stepanovInnerPolynomial v i jj)).coeff j).natDegree ≤ D
    rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
    exact stepanovInnerPolynomial_natDegree_le
      v i ⟨j, hj⟩
  · have hge : u + 1 ≤ j := Nat.le_of_not_gt hj
    change
      (((Polynomial.ofFn (u + 1))
        (fun jj : Fin (u + 1) =>
          stepanovInnerPolynomial v i jj)).coeff j).natDegree ≤ D
    rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ hge]
    simp

theorem stepanovUnknown_slice_eq_zero_of_decode_eq_zero
    {m u D : ℕ}
    (v : StepanovUnknowns F m u D)
    (i : Fin m)
    (hzero : stepanovDecode v i = 0) :
    ∀ j : Fin (u + 1), ∀ l : Fin (D + 1),
      v (i, (j, l)) = 0 := by
  have houter :
      (fun j : Fin (u + 1) =>
        stepanovInnerPolynomial v i j) = 0 := by
    apply (Polynomial.injective_ofFn
      (R := Polynomial F) (u + 1))
    simpa [stepanovDecode] using hzero
  intro j l
  have hinner : stepanovInnerPolynomial v i j = 0 := by
    exact congrFun houter j
  have hcoeff :
      (fun ll : Fin (D + 1) => v (i, (j, ll))) = 0 := by
    apply (Polynomial.injective_ofFn (R := F) (D + 1))
    simpa [stepanovInnerPolynomial] using hinner
  exact congrFun hcoeff l

theorem exists_stepanovDecode_ne_zero_of_ne_zero
    {m u D : ℕ}
    (v : StepanovUnknowns F m u D)
    (hv : v ≠ 0) :
    ∃ i : Fin m, stepanovDecode v i ≠ 0 := by
  by_contra h
  apply hv
  funext idx
  rcases idx with ⟨i, ⟨j, l⟩⟩
  have hi : stepanovDecode v i = 0 := by
    by_contra hne
    exact h ⟨i, hne⟩
  exact stepanovUnknown_slice_eq_zero_of_decode_eq_zero
    v i hi j l

theorem stepanovUnknowns_finrank
    (F : Type*) [Field F]
    (m u D : ℕ) :
    Module.finrank F (StepanovUnknowns F m u D)
      = m * (u + 1) * (D + 1) := by
  change
    Module.finrank F
      (StepanovUnknownIndex m u D → F)
      = m * (u + 1) * (D + 1)
  rw [Module.finrank_pi]
  simp [StepanovUnknownIndex, Nat.mul_assoc]

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

def stepanovCoefficientSlice
    {m u D : ℕ}
    (i : Fin m) (j : Fin (u + 1)) :
    StepanovUnknowns F m u D →ₗ[F] (Fin (D + 1) → F) where
  toFun := fun v l => v (i, (j, l))
  map_add' := by
    intro x y
    rfl
  map_smul' := by
    intro a x
    rfl

noncomputable def stepanovInnerLinear
    {m u D : ℕ}
    (i : Fin m) (j : Fin (u + 1)) :
    StepanovUnknowns F m u D →ₗ[F] Polynomial F :=
  (Polynomial.ofFn (D + 1)).comp
    (stepanovCoefficientSlice (F := F) i j)

@[simp]
theorem stepanovInnerLinear_apply
    {m u D : ℕ}
    (v : StepanovUnknowns F m u D)
    (i : Fin m) (j : Fin (u + 1)) :
    stepanovInnerLinear (F := F) i j v =
      stepanovInnerPolynomial v i j := by
  rfl

end LN97
end

section
namespace LN97

open Polynomial

variable {F V : Type*}
  [Field F]
  [AddCommGroup V] [Module F V]

noncomputable def residualPowerMulLinear
    (f : Polynomial F) (M n : ℕ) :
    Polynomial F →ₗ[F] Polynomial F :=
  LinearMap.mulLeft F (f ^ (M - n))

noncomputable def hassePowerTermLinear
    (f : Polynomial F) (M n : ℕ)
    (w : V →ₗ[F] Polynomial F) :
    V →ₗ[F] Polynomial F :=
  (hasseDeriv n).comp
    ((LinearMap.mulLeft F (f ^ M)).comp w)

theorem residualPowerMulLinear_injective
    (f : Polynomial F) (M n : ℕ)
    (hf : f ≠ 0) :
    Function.Injective
      (residualPowerMulLinear (F := F) f M n) := by
  intro a b hab
  change f ^ (M - n) * a = f ^ (M - n) * b at hab
  exact mul_left_cancel₀ (pow_ne_zero _ hf) hab

theorem hassePowerTermLinear_mem_range
    (f : Polynomial F) (M n : ℕ)
    (hnt : n ≤ M)
    (hf : f ≠ 0)
    (hfdeg : 1 ≤ f.natDegree)
    (w : V →ₗ[F] Polynomial F)
    (v : V) :
    hassePowerTermLinear f M n w v ∈
      LinearMap.range (residualPowerMulLinear (F := F) f M n) := by
  obtain ⟨w₁, hw₁, hwdeg⟩ :=
    ln97_6_49 (w v) f M n hnt hf hfdeg
  refine ⟨w₁, ?_⟩
  change f ^ (M - n) * w₁ =
    (hasseDeriv n) (f ^ M * w v)
  simpa [mul_comm] using hw₁.symm

noncomputable def hassePowerFactorLinear
    (f : Polynomial F) (M n : ℕ)
    (hnt : n ≤ M)
    (hf : f ≠ 0)
    (hfdeg : 1 ≤ f.natDegree)
    (w : V →ₗ[F] Polynomial F) :
    V →ₗ[F] Polynomial F :=
  (hassePowerTermLinear f M n w).codRestrictOfInjective
    (residualPowerMulLinear (F := F) f M n)
    (residualPowerMulLinear_injective (F := F) f M n hf)
    (hassePowerTermLinear_mem_range
      (F := F) f M n hnt hf hfdeg w)

theorem hassePowerFactorLinear_spec
    (f : Polynomial F) (M n : ℕ)
    (hnt : n ≤ M)
    (hf : f ≠ 0)
    (hfdeg : 1 ≤ f.natDegree)
    (w : V →ₗ[F] Polynomial F)
    (v : V) :
    (hasseDeriv n) (f ^ M * w v) =
      f ^ (M - n) *
        hassePowerFactorLinear f M n hnt hf hfdeg w v := by
  have h := LinearMap.codRestrictOfInjective_comp_apply
    (hassePowerTermLinear f M n w)
    (residualPowerMulLinear (F := F) f M n)
    (residualPowerMulLinear_injective (F := F) f M n hf)
    (hassePowerTermLinear_mem_range
      (F := F) f M n hnt hf hfdeg w)
    v
  exact h.symm

theorem hassePowerFactorLinear_natDegree_le
    (f : Polynomial F) (M n W : ℕ)
    (hnt : n ≤ M)
    (hf : f ≠ 0)
    (hfdeg : 1 ≤ f.natDegree)
    (w : V →ₗ[F] Polynomial F)
    (v : V)
    (hwdeg : (w v).natDegree ≤ W) :
    (hassePowerFactorLinear f M n hnt hf hfdeg w v).natDegree
      ≤ W + n * (f.natDegree - 1) := by
  obtain ⟨w₁, hw₁, hw₁deg⟩ :=
    ln97_6_49 (w v) f M n hnt hf hfdeg
  have hcanon :=
    hassePowerFactorLinear_spec
      (F := F) f M n hnt hf hfdeg w v
  have hw₁' :
      (hasseDeriv n) (f ^ M * w v) =
        f ^ (M - n) * w₁ := by
    simpa [mul_comm] using hw₁
  have heq :
      hassePowerFactorLinear f M n hnt hf hfdeg w v = w₁ := by
    apply residualPowerMulLinear_injective
      (F := F) f M n hf
    change f ^ (M - n) *
        hassePowerFactorLinear f M n hnt hf hfdeg w v =
      f ^ (M - n) * w₁
    exact hcanon.symm.trans hw₁'
  rw [heq]
  exact le_trans hw₁deg
    (Nat.add_le_add_right hwdeg _)

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

noncomputable def stepanovBookDerivativeCoeffLinear
    {m u D M : ℕ}
    (f : Polynomial F) (s : ℕ)
    (hf : f ≠ 0)
    (hfdeg : 1 ≤ f.natDegree)
    (n : Fin M)
    (i : Fin m) (j : Fin (u + 1)) :
    StepanovUnknowns F m u D →ₗ[F] Polynomial F :=
  hassePowerFactorLinear
    f (M + s * (i : ℕ)) (n : ℕ)
      (by omega) hf hfdeg
    (stepanovInnerLinear (F := F) i j)

theorem book_factor_exponent
    {M n s i : ℕ}
    (hn : n ≤ M) :
    M + s * i - n = (M - n) + s * i := by
  omega

theorem stepanovBookDerivativeCoeff_spec
    {m u D M : ℕ}
    (f : Polynomial F) (s : ℕ)
    (hf : f ≠ 0)
    (hfdeg : 1 ≤ f.natDegree)
    (v : StepanovUnknowns F m u D)
    (n : Fin M)
    (i : Fin m) (j : Fin (u + 1)) :
    (hasseDeriv (n : ℕ))
      (f ^ M *
        stepanovInnerPolynomial v i j *
        (f ^ s) ^ (i : ℕ)) =
      f ^ (M - (n : ℕ)) *
        stepanovBookDerivativeCoeffLinear
          f s hf hfdeg n i j v *
        (f ^ s) ^ (i : ℕ) := by
  have hnM : (n : ℕ) ≤ M := Nat.le_of_lt n.isLt
  have hcore :=
    hassePowerFactorLinear_spec
      (F := F)
      f (M + s * (i : ℕ)) (n : ℕ)
      (by omega) hf hfdeg
      (stepanovInnerLinear (F := F) i j) v
  have hexp :
      M + s * (i : ℕ) - (n : ℕ) =
        (M - (n : ℕ)) + s * (i : ℕ) :=
    book_factor_exponent hnM
  calc
    (hasseDeriv (n : ℕ))
        (f ^ M *
          stepanovInnerPolynomial v i j *
          (f ^ s) ^ (i : ℕ))
        =
      (hasseDeriv (n : ℕ))
        (f ^ (M + s * (i : ℕ)) *
          stepanovInnerPolynomial v i j) := by
            congr 1
            rw [← pow_mul, pow_add]
            ring
    _ =
      f ^ (M + s * (i : ℕ) - (n : ℕ)) *
        stepanovBookDerivativeCoeffLinear
          f s hf hfdeg n i j v := hcore
    _ =
      f ^ (M - (n : ℕ)) *
        stepanovBookDerivativeCoeffLinear
          f s hf hfdeg n i j v *
        (f ^ s) ^ (i : ℕ) := by
          rw [hexp, pow_add, pow_mul]
          ring

theorem stepanovBookDerivativeCoeff_natDegree_le
    {m u D M : ℕ}
    (f : Polynomial F) (s : ℕ)
    (hf : f ≠ 0)
    (hfdeg : 1 ≤ f.natDegree)
    (v : StepanovUnknowns F m u D)
    (n : Fin M)
    (i : Fin m) (j : Fin (u + 1)) :
    (stepanovBookDerivativeCoeffLinear
      f s hf hfdeg n i j v).natDegree
      ≤ D + (n : ℕ) * (f.natDegree - 1) := by
  exact hassePowerFactorLinear_natDegree_le
    (F := F)
    f (M + s * (i : ℕ)) (n : ℕ) D
    (by omega) hf hfdeg
    (stepanovInnerLinear (F := F) i j) v
    (stepanovInnerPolynomial_natDegree_le v i j)

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [Fintype F]

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [Fintype F]

theorem hasseDeriv_mul_cardMonomial
    (n : ℕ)
    (hnlt : n < Fintype.card F)
    (w : Polynomial F)
    (j : ℕ) :
    (hasseDeriv n)
        (w * (X ^ Fintype.card F : Polynomial F) ^ j) =
      (hasseDeriv n) w *
        (X ^ Fintype.card F : Polynomial F) ^ j := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨p, hpchar, s, hp, hcard⟩ := FiniteField.card' F
    letI : CharP F p := hpchar
    have hnlt' : n < p ^ (s : ℕ) := by
      simpa [hcard] using hnlt
    simpa [hcard] using
      (hasseDeriv_mul_frobeniusMonomial
        (K := F) hp hnpos hnlt' w j)

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def stepanovBracket
    {m : ℕ} (q : ℕ) (g : Polynomial F)
    (E : Fin m → Polynomial (Polynomial F)) : Polynomial F :=
  ∑ i : Fin m, blockEval q (E i) * g ^ (i : ℕ)

noncomputable def stepanovAuxiliary
    {m : ℕ} (q M : ℕ) (f g : Polynomial F)
    (E : Fin m → Polynomial (Polynomial F)) : Polynomial F :=
  f ^ M * stepanovBracket q g E






end LN97
end

section
namespace LN97

open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] in

theorem blockEval_stepanovDecode
    {m u D q : ℕ}
    (v : StepanovUnknowns F m u D)
    (i : Fin m) :
    blockEval q (stepanovDecode v i) =
      ∑ j : Fin (u + 1),
        stepanovInnerPolynomial v i j *
          (X ^ q : Polynomial F) ^ (j : ℕ) := by
  unfold blockEval stepanovDecode
  rw [Polynomial.ofFn_eq_sum_monomial]
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  simp [stepanovInnerPolynomial]

omit [Fintype F] in

theorem stepanovAuxiliary_decode_eq_doubleSum
    {m u D q M : ℕ}
    (f g : Polynomial F)
    (v : StepanovUnknowns F m u D) :
    stepanovAuxiliary q M f g (stepanovDecode v) =
      ∑ i : Fin m,
        ∑ j : Fin (u + 1),
          f ^ M *
            stepanovInnerPolynomial v i j *
            g ^ (i : ℕ) *
            (X ^ q : Polynomial F) ^ (j : ℕ) := by
  unfold stepanovAuxiliary stepanovBracket
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [blockEval_stepanovDecode]
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

end LN97
end

section
namespace LN97

open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem stepanovDerivativeExpansion
    {m u D M : ℕ}
    (f : Polynomial F) (s : ℕ)
    (hf : f ≠ 0)
    (hfdeg : 1 ≤ f.natDegree)
    (hMcard : M ≤ Fintype.card F)
    (v : StepanovUnknowns F m u D)
    (n : Fin M) :
    (hasseDeriv (n : ℕ))
      (stepanovAuxiliary
        (Fintype.card F) M f (f ^ s)
        (stepanovDecode v))
      =
    f ^ (M - (n : ℕ)) *
      (∑ i : Fin m,
        ∑ j : Fin (u + 1),
          stepanovBookDerivativeCoeffLinear
              f s hf hfdeg n i j v *
            (f ^ s) ^ (i : ℕ) *
            (X ^ Fintype.card F : Polynomial F) ^ (j : ℕ)) := by
  have hncard : (n : ℕ) < Fintype.card F :=
    lt_of_lt_of_le n.isLt hMcard

  rw [stepanovAuxiliary_decode_eq_doubleSum]
  simp only [map_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj

  have hfrob :=
    hasseDeriv_mul_cardMonomial
      (F := F) (n : ℕ) hncard
      (f ^ M *
        stepanovInnerPolynomial v i j *
        (f ^ s) ^ (i : ℕ))
      (j : ℕ)

  have hterm :=
    stepanovBookDerivativeCoeff_spec
      (F := F) f s hf hfdeg v n i j

  calc
    (hasseDeriv (n : ℕ))
        (f ^ M *
          stepanovInnerPolynomial v i j *
          (f ^ s) ^ (i : ℕ) *
          (X ^ Fintype.card F : Polynomial F) ^ (j : ℕ))
        =
      (hasseDeriv (n : ℕ))
          (f ^ M *
            stepanovInnerPolynomial v i j *
            (f ^ s) ^ (i : ℕ)) *
        (X ^ Fintype.card F : Polynomial F) ^ (j : ℕ) := hfrob
    _ =
      (f ^ (M - (n : ℕ)) *
          stepanovBookDerivativeCoeffLinear
            f s hf hfdeg n i j v *
          (f ^ s) ^ (i : ℕ)) *
        (X ^ Fintype.card F : Polynomial F) ^ (j : ℕ) := by
          rw [hterm]
    _ =
      f ^ (M - (n : ℕ)) *
        (stepanovBookDerivativeCoeffLinear
            f s hf hfdeg n i j v *
          (f ^ s) ^ (i : ℕ) *
          (X ^ Fintype.card F : Polynomial F) ^ (j : ℕ)) := by
          ring

end LN97
end

section
namespace LN97

open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

structure StepanovDerivativeData
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m u D M Emax : ℕ)
    (f g : Polynomial F) where
  eDeriv :
    StepanovUnknowns F m u D →ₗ[F]
      (Fin M → Fin m → Fin (u + 1) → Polynomial F)
  degree_le :
    ∀ v n i j, (eDeriv v n i j).natDegree ≤ Emax
  expansion_eval :
    ∀ v (n : Fin M) (c : F),
      eval c
        ((hasseDeriv (n : ℕ))
          (stepanovAuxiliary
            (Fintype.card F) M f g
            (stepanovDecode v)))
        =
      eval c (f ^ (M - (n : ℕ))) *
        (∑ i : Fin m,
          ∑ j : Fin (u + 1),
            eval c (eDeriv v n i j) *
              (eval c g) ^ (i : ℕ) *
              (c ^ Fintype.card F) ^ (j : ℕ))

end LN97
end

section
namespace LN97

open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def stepanovBookEDerivLinear
    {m u D M : ℕ}
    (f : Polynomial F) (s : ℕ)
    (hf : f ≠ 0)
    (hfdeg : 1 ≤ f.natDegree) :
    StepanovUnknowns F m u D →ₗ[F]
      (Fin M → Fin m → Fin (u + 1) → Polynomial F) where
  toFun := fun v n i j =>
    stepanovBookDerivativeCoeffLinear
      f s hf hfdeg n i j v
  map_add' := by
    intro x y
    funext n i j
    simp
  map_smul' := by
    intro a x
    funext n i j
    simp

omit [Fintype F] in

theorem stepanovBookEDeriv_degree_le
    {m u D M K : ℕ}
    (f : Polynomial F) (s : ℕ)
    (hf : f ≠ 0)
    (hfdeg : 1 ≤ f.natDegree)
    (hfK : f.natDegree ≤ K)
    (v : StepanovUnknowns F m u D)
    (n : Fin M) (i : Fin m) (j : Fin (u + 1)) :
    (stepanovBookEDerivLinear f s hf hfdeg v n i j).natDegree
      ≤ D + (M - 1) * (K - 1) := by
  have h0 :=
    stepanovBookDerivativeCoeff_natDegree_le
      (F := F) f s hf hfdeg v n i j
  have hn : (n : ℕ) ≤ M - 1 := by omega
  have hk : f.natDegree - 1 ≤ K - 1 := by omega
  have hmul :
      (n : ℕ) * (f.natDegree - 1)
        ≤ (M - 1) * (K - 1) :=
    Nat.mul_le_mul hn hk
  exact le_trans h0 (Nat.add_le_add_left hmul D)

noncomputable def stepanovDerivativeDataOfPower
    {m u D M K : ℕ}
    (f : Polynomial F) (s : ℕ)
    (hf : f ≠ 0)
    (hfdeg : 1 ≤ f.natDegree)
    (hfK : f.natDegree ≤ K)
    (hMcard : M ≤ Fintype.card F) :
    StepanovDerivativeData
      F m u D M (D + (M - 1) * (K - 1))
      f (f ^ s) where
  eDeriv :=
    stepanovBookEDerivLinear f s hf hfdeg
  degree_le := by
    intro v n i j
    exact stepanovBookEDeriv_degree_le
      (F := F) f s hf hfdeg hfK v n i j
  expansion_eval := by
    intro v n c
    have hpoly :=
      stepanovDerivativeExpansion
        (F := F) f s hf hfdeg hMcard v n
    have hev := congrArg (fun P : Polynomial F => eval c P) hpoly
    simpa [stepanovBookEDerivLinear, Polynomial.eval_mul, Polynomial.eval_finsetSum] using hev

end LN97
end

section
namespace LN97

open Polynomial

abbrev StepanovConstraintIndex (r M N : ℕ) :=
  Fin r × (Fin M × Fin (N + 1))

abbrev StepanovConstraintSpace
    (F : Type*) (r M N : ℕ) :=
  StepanovConstraintIndex r M N → F

variable {F V : Type*}
  [Field F]
  [AddCommGroup V] [Module F V]

noncomputable def polynomialFamilyCoeffConstraints
    {r M : ℕ}
    (N : ℕ)
    (S : V →ₗ[F] (Fin r → Fin M → Polynomial F)) :
    V →ₗ[F] StepanovConstraintSpace F r M N where
  toFun := fun v idx =>
    (S v idx.1 idx.2.1).coeff (idx.2.2 : ℕ)
  map_add' := by
    intro x y
    funext idx
    simp
  map_smul' := by
    intro a x
    funext idx
    simp

@[simp]
theorem polynomialFamilyCoeffConstraints_apply
    {r M N : ℕ}
    (S : V →ₗ[F] (Fin r → Fin M → Polynomial F))
    (v : V)
    (t : Fin r) (n : Fin M) (l : Fin (N + 1)) :
    polynomialFamilyCoeffConstraints N S v (t, (n, l))
      = (S v t n).coeff (l : ℕ) := by
  rfl

theorem polynomial_eq_zero_of_coeff_window_eq_zero
    (P : Polynomial F) (N : ℕ)
    (hdeg : P.natDegree ≤ N)
    (hcoeff : ∀ l : Fin (N + 1), P.coeff (l : ℕ) = 0) :
    P = 0 := by
  apply Polynomial.ext
  intro j
  simp only [Polynomial.coeff_zero]
  by_cases hj : j ≤ N
  · exact hcoeff ⟨j, Nat.lt_succ_of_le hj⟩
  · exact
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mp hdeg)
        j (Nat.lt_of_not_ge hj)

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] in

theorem natDegree_mul_le_add
    (P Q : Polynomial F) :
    (P * Q).natDegree ≤ P.natDegree + Q.natDegree := by
  by_cases hP : P = 0
  · subst P
    simp
  by_cases hQ : Q = 0
  · subst Q
    simp
  rw [Polynomial.natDegree_mul hP hQ]

omit [Fintype F] in

theorem blockEval_natDegree_le
    (q D u : ℕ)
    (E : Polynomial (Polynomial F))
    (houter : E.natDegree ≤ u)
    (hcoeff : ∀ j, (E.coeff j).natDegree ≤ D) :
    (blockEval q E).natDegree ≤ D + q * u := by
  unfold blockEval
  rw [Polynomial.eval_eq_sum_range]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  have hiE : i ≤ E.natDegree := by
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hiu : i ≤ u := le_trans hiE houter
  have hmul :=
    natDegree_mul_le_add
      (F := F) (E.coeff i) ((X ^ q : Polynomial F) ^ i)
  calc
    (E.coeff i * (X ^ q : Polynomial F) ^ i).natDegree
        ≤ (E.coeff i).natDegree +
            ((X ^ q : Polynomial F) ^ i).natDegree := hmul
    _ = (E.coeff i).natDegree + i * q := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow]
      simp
    _ ≤ D + u * q := by
      exact Nat.add_le_add (hcoeff i) (Nat.mul_le_mul_right q hiu)
    _ = D + q * u := by
      rw [Nat.mul_comm u q]

omit [Fintype F] in

theorem stepanovBracket_natDegree_le
    {m : ℕ}
    (q D u G : ℕ)
    (g : Polynomial F)
    (E : Fin m → Polynomial (Polynomial F))
    (houter : ∀ i, (E i).natDegree ≤ u)
    (hcoeff : ∀ i j, ((E i).coeff j).natDegree ≤ D)
    (hg : g.natDegree ≤ G) :
    (stepanovBracket q g E).natDegree
      ≤ D + q * u + (m - 1) * G := by
  unfold stepanovBracket
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  have hb :
      (blockEval q (E i)).natDegree ≤ D + q * u :=
    blockEval_natDegree_le
      (F := F) q D u (E i) (houter i) (hcoeff i)
  have hipred : (i : ℕ) ≤ m - 1 :=
    Nat.le_pred_of_lt i.isLt
  have hgpow :
      (g ^ (i : ℕ)).natDegree ≤ (m - 1) * G := by
    calc
      (g ^ (i : ℕ)).natDegree
          = (i : ℕ) * g.natDegree := by
              rw [Polynomial.natDegree_pow]
      _ ≤ (m - 1) * g.natDegree :=
          Nat.mul_le_mul_right g.natDegree hipred
      _ ≤ (m - 1) * G :=
          Nat.mul_le_mul_left (m - 1) hg
  have hmul :=
    natDegree_mul_le_add
      (F := F) (blockEval q (E i)) (g ^ (i : ℕ))
  exact le_trans hmul (Nat.add_le_add hb hgpow)

omit [Fintype F] in

theorem stepanovAuxiliary_natDegree_le
    {m : ℕ}
    (q M D u K G : ℕ)
    (f g : Polynomial F)
    (E : Fin m → Polynomial (Polynomial F))
    (houter : ∀ i, (E i).natDegree ≤ u)
    (hcoeff : ∀ i j, ((E i).coeff j).natDegree ≤ D)
    (hf : f.natDegree ≤ K)
    (hg : g.natDegree ≤ G) :
    (stepanovAuxiliary q M f g E).natDegree
      ≤ M * K + (D + q * u + (m - 1) * G) := by
  unfold stepanovAuxiliary
  have hmul :=
    natDegree_mul_le_add
      (F := F) (f ^ M) (stepanovBracket q g E)
  have hfpow :
      (f ^ M).natDegree ≤ M * K := by
    rw [Polynomial.natDegree_pow]
    exact Nat.mul_le_mul_left M hf
  have hbracket :
      (stepanovBracket q g E).natDegree
        ≤ D + q * u + (m - 1) * G :=
    stepanovBracket_natDegree_le
      (F := F) q D u G g E houter hcoeff hg
  exact le_trans hmul (Nat.add_le_add hfpow hbracket)

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def stepanovSTN
    {m r u : ℕ}
    (b : Fin r → Fin m → F)
    (e : Fin m → Fin (u + 1) → Polynomial F)
    (t : Fin r) :
    Polynomial F :=
  Finset.univ.sum (fun i : Fin m =>
    Finset.univ.sum (fun j : Fin (u + 1) =>
      C (b t i) * e i j * X ^ (j : ℕ)))

omit [Fintype F] in

theorem stepanovSTN_natDegree_le
    {m r u Edeg : ℕ}
    (b : Fin r → Fin m → F)
    (e : Fin m → Fin (u + 1) → Polynomial F)
    (he : ∀ i j, (e i j).natDegree ≤ Edeg)
    (t : Fin r) :
    (stepanovSTN b e t).natDegree ≤ Edeg + u := by
  have hinner :
      ∀ i : Fin m,
        (Finset.univ.sum (fun j : Fin (u + 1) =>
          C (b t i) * e i j * X ^ (j : ℕ))).natDegree
          ≤ Edeg + u := by
    intro i
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    have hce :
        (C (b t i) * e i j).natDegree ≤ Edeg := by
      calc
        (C (b t i) * e i j).natDegree
            ≤ (C (b t i)).natDegree + (e i j).natDegree :=
          natDegree_mul_le_add (F := F) _ _
        _ ≤ 0 + Edeg := by
          exact Nat.add_le_add (by simp) (he i j)
        _ = Edeg := by simp
    have hjle : (j : ℕ) ≤ u := by
      omega
    have hx :
        (X ^ (j : ℕ) : Polynomial F).natDegree ≤ u := by
      rw [Polynomial.natDegree_pow]
      simpa using hjle
    exact le_trans
      (natDegree_mul_le_add
        (F := F) (C (b t i) * e i j)
          (X ^ (j : ℕ) : Polynomial F))
      (Nat.add_le_add hce hx)
  unfold stepanovSTN
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact hinner i

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F]

noncomputable def powerRemainder
    (B : Polynomial F) (i : ℕ) : Polynomial F :=
  (X ^ i : Polynomial F) %ₘ B

noncomputable def powerReductionCoeff
    (B : Polynomial F) (i t : ℕ) : F :=
  (powerRemainder B i).coeff t

theorem eval_powerRemainder_eq_pow_of_isRoot
    (B : Polynomial F) (i : ℕ) (c : F)
    (hc : B.IsRoot c) :
    eval c (powerRemainder B i) = c ^ i := by
  have hroot : (aeval c) B = 0 := by
    simpa [Polynomial.aeval_def] using hc
  have h :=
    Polynomial.aeval_modByMonic_eq_self_of_root
      (p := (X ^ i : Polynomial F))
      (q := B) hroot
  simpa [powerRemainder, Polynomial.aeval_def] using h

theorem powerRemainder_natDegree_lt
    (B : Polynomial F) (i : ℕ)
    (hB : B.Monic)
    (hB1 : B ≠ 1) :
    (powerRemainder B i).natDegree < B.natDegree := by
  exact Polynomial.natDegree_modByMonic_lt
    (X ^ i : Polynomial F) hB hB1

theorem powerRemainder_natDegree_lt_of_natDegree_eq
    (B : Polynomial F) (i r : ℕ)
    (hB : B.Monic)
    (hr : 0 < r)
    (hdeg : B.natDegree = r) :
    (powerRemainder B i).natDegree < r := by
  have hB1 : B ≠ 1 := by
    intro h
    rw [h] at hdeg
    simp at hdeg
    omega
  simpa [hdeg] using
    powerRemainder_natDegree_lt (F := F) B i hB hB1

theorem powerRemainder_eq_sum_range
    (B : Polynomial F) (i r : ℕ)
    (hB : B.Monic)
    (hr : 0 < r)
    (hdeg : B.natDegree = r) :
    powerRemainder B i =
      ∑ t ∈ Finset.range r,
        monomial t (powerReductionCoeff B i t) := by
  have hlt :
      (powerRemainder B i).natDegree < r :=
    powerRemainder_natDegree_lt_of_natDegree_eq
      (F := F) B i r hB hr hdeg
  simpa [powerReductionCoeff] using
    (Polynomial.as_sum_range'
      (powerRemainder B i) r hlt)

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F]

theorem pow_eq_sum_powerReductionCoeff
    (B : Polynomial F) (i r : ℕ) (c : F)
    (hB : B.Monic)
    (hr : 0 < r)
    (hdeg : B.natDegree = r)
    (hc : B.IsRoot c) :
    c ^ i =
      ∑ t ∈ Finset.range r,
        powerReductionCoeff B i t * c ^ t := by
  have hrem :=
    powerRemainder_eq_sum_range
      (F := F) B i r hB hr hdeg
  have heval :=
    congrArg (fun P : Polynomial F => eval c P) hrem
  rw [eval_powerRemainder_eq_pow_of_isRoot
    (F := F) B i c hc] at heval
  simpa [Polynomial.eval_finsetSum, Polynomial.eval_monomial] using heval

end LN97
end

section
namespace LN97

open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in

theorem pow_eq_sum_fin_powerReductionCoeff
    {r : ℕ}
    (B : Polynomial F) (i : ℕ) (c : F)
    (hB : B.Monic)
    (hr : 0 < r)
    (hdeg : B.natDegree = r)
    (hc : B.IsRoot c) :
    c ^ i =
      ∑ t : Fin r,
        powerReductionCoeff B i (t : ℕ) * c ^ (t : ℕ) := by
  simpa only [Finset.sum_range] using
    (pow_eq_sum_powerReductionCoeff
      (F := F) B i r c hB hr hdeg hc)

omit [Fintype F] [DecidableEq F] in

theorem eval_stepanovSTN
    {m r u : ℕ}
    (b : Fin r → Fin m → F)
    (e : Fin m → Fin (u + 1) → Polynomial F)
    (t : Fin r) (c : F) :
    eval c (stepanovSTN b e t)
      =
    ∑ i : Fin m,
      ∑ j : Fin (u + 1),
        b t i * eval c (e i j) * c ^ (j : ℕ) := by
  unfold stepanovSTN
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  simp [mul_assoc]

omit [Fintype F] [DecidableEq F] in

theorem sum_e_mul_pow_eq_sum_STN_mul_pow
    {m r u : ℕ}
    (B : Polynomial F)
    (hB : B.Monic)
    (hr : 0 < r)
    (hdeg : B.natDegree = r)
    (e : Fin m → Fin (u + 1) → Polynomial F)
    (c z : F)
    (hz : B.IsRoot z) :
    (∑ i : Fin m,
      ∑ j : Fin (u + 1),
        eval c (e i j) * z ^ (i : ℕ) * c ^ (j : ℕ))
      =
    ∑ t : Fin r,
      eval c
        (stepanovSTN
          (fun tt ii =>
            powerReductionCoeff B (ii : ℕ) (tt : ℕ))
          e t) *
        z ^ (t : ℕ) := by
  let b : Fin r → Fin m → F :=
    fun tt ii => powerReductionCoeff B (ii : ℕ) (tt : ℕ)

  have hzpow :
      ∀ i : Fin m,
        z ^ (i : ℕ) =
          ∑ t : Fin r, b t i * z ^ (t : ℕ) := by
    intro i
    exact pow_eq_sum_fin_powerReductionCoeff
      (F := F) B (i : ℕ) z hB hr hdeg hz

  calc
    (∑ i : Fin m,
      ∑ j : Fin (u + 1),
        eval c (e i j) * z ^ (i : ℕ) * c ^ (j : ℕ))
        =
      ∑ i : Fin m,
        ∑ j : Fin (u + 1),
          eval c (e i j) *
            (∑ t : Fin r, b t i * z ^ (t : ℕ)) *
            c ^ (j : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [hzpow i]

    _ =
      ∑ i : Fin m,
        ∑ j : Fin (u + 1),
          ∑ t : Fin r,
            eval c (e i j) *
              (b t i * z ^ (t : ℕ)) *
              c ^ (j : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum, Finset.sum_mul]

    _ =
      ∑ i : Fin m,
        ∑ t : Fin r,
          ∑ j : Fin (u + 1),
            eval c (e i j) *
              (b t i * z ^ (t : ℕ)) *
              c ^ (j : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]

    _ =
      ∑ t : Fin r,
        ∑ i : Fin m,
          ∑ j : Fin (u + 1),
            eval c (e i j) *
              (b t i * z ^ (t : ℕ)) *
              c ^ (j : ℕ) := by
      rw [Finset.sum_comm]

    _ =
      ∑ t : Fin r,
        (∑ i : Fin m,
          ∑ j : Fin (u + 1),
            b t i * eval c (e i j) * c ^ (j : ℕ)) *
          z ^ (t : ℕ) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring

    _ =
      ∑ t : Fin r,
        eval c (stepanovSTN b e t) *
          z ^ (t : ℕ) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [eval_stepanovSTN]

    _ =
      ∑ t : Fin r,
        eval c
          (stepanovSTN
            (fun tt ii =>
              powerReductionCoeff B (ii : ℕ) (tt : ℕ))
            e t) *
          z ^ (t : ℕ) := by
      rfl

end LN97
end

section
namespace LN97

variable {F : Type*} [Field F] [Fintype F]

theorem finiteField_pow_card (c : F) :
    c ^ Fintype.card F = c := by
  simpa using (FiniteField.pow_card_pow (K := F) 1 c)

end LN97
end

section
namespace LN97

open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in

theorem eval_doubleSum_eq_zero_of_stepanovSTN_eq_zero
    {m r u : ℕ}
    (B : Polynomial F)
    (hB : B.Monic)
    (hr : 0 < r)
    (hdeg : B.natDegree = r)
    (e : Fin m → Fin (u + 1) → Polynomial F)
    (g : Polynomial F)
    (c : F)
    (hc : B.IsRoot (eval c g))
    (hstn : ∀ t : Fin r,
      stepanovSTN
        (fun tt ii =>
          powerReductionCoeff B (ii : ℕ) (tt : ℕ))
        e t = 0) :
    (∑ i : Fin m,
      ∑ j : Fin (u + 1),
        eval c (e i j) *
          (eval c g) ^ (i : ℕ) * c ^ (j : ℕ)) = 0 := by
  have hred :=
    sum_e_mul_pow_eq_sum_STN_mul_pow
      (F := F) B hB hr hdeg e c (eval c g) hc
  rw [hred]
  apply Finset.sum_eq_zero
  intro t ht
  rw [hstn t]
  simp

omit [DecidableEq F] in

theorem eval_doubleSum_frobenius_eq_zero_of_stepanovSTN_eq_zero
    {m r u : ℕ}
    (B : Polynomial F)
    (hB : B.Monic)
    (hr : 0 < r)
    (hdeg : B.natDegree = r)
    (e : Fin m → Fin (u + 1) → Polynomial F)
    (g : Polynomial F)
    (c : F)
    (hc : B.IsRoot (eval c g))
    (hstn : ∀ t : Fin r,
      stepanovSTN
        (fun tt ii =>
          powerReductionCoeff B (ii : ℕ) (tt : ℕ))
        e t = 0) :
    (∑ i : Fin m,
      ∑ j : Fin (u + 1),
        eval c (e i j) *
          (eval c g) ^ (i : ℕ) *
          (c ^ Fintype.card F) ^ (j : ℕ)) = 0 := by
  simpa [finiteField_pow_card] using
    (eval_doubleSum_eq_zero_of_stepanovSTN_eq_zero
      (F := F) B hB hr hdeg e g c hc hstn)

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def stepanovSTNFamilyLinear
    {m r u D M Emax : ℕ}
    {f g : Polynomial F}
    (B : Polynomial F)
    (data : StepanovDerivativeData F m u D M Emax f g) :
    StepanovUnknowns F m u D →ₗ[F]
      (Fin r → Fin M → Polynomial F) where
  toFun := fun v t n =>
    stepanovSTN
      (fun tt ii =>
        powerReductionCoeff B (ii : ℕ) (tt : ℕ))
      (fun i j => data.eDeriv v n i j) t
  map_add' := by
    intro x y
    funext t n
    simp [stepanovSTN, Finset.sum_add_distrib, mul_add, add_mul]
  map_smul' := by
    intro a x
    funext t n
    simp [stepanovSTN, Finset.smul_sum]

end LN97
end

section
namespace LN97

open Polynomial

abbrev StepanovVariableConstraintIndex (r M : ℕ) (N : Fin M → ℕ) :=
  (n : Fin M) × (Fin r × Fin (N n + 1))

abbrev StepanovVariableConstraintSpace (F : Type*) (r M : ℕ) (N : Fin M → ℕ) :=
  StepanovVariableConstraintIndex r M N → F

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

noncomputable def polynomialFamilyVariableConstraints
    {r M : ℕ} (N : Fin M → ℕ)
    (S : V →ₗ[F] (Fin r → Fin M → Polynomial F)) :
    V →ₗ[F] StepanovVariableConstraintSpace F r M N where
  toFun := fun v idx => (S v idx.2.1 idx.1).coeff (idx.2.2 : ℕ)
  map_add' := by intro x y; funext idx; simp
  map_smul' := by intro a x; funext idx; simp

theorem polynomialFamily_eq_zero_of_variableConstraints_eq_zero
    {r M : ℕ} (N : Fin M → ℕ)
    (S : V →ₗ[F] (Fin r → Fin M → Polynomial F)) (v : V)
    (hdeg : ∀ t n, (S v t n).natDegree ≤ N n)
    (hz : polynomialFamilyVariableConstraints N S v = 0) :
    ∀ t n, S v t n = 0 := by
  intro t n
  apply polynomial_eq_zero_of_coeff_window_eq_zero _ (N n) (hdeg t n)
  intro l
  exact congrFun hz ⟨n, t, l⟩

theorem stepanovVariableConstraintSpace_finrank
    (F : Type*) [Field F] (r M : ℕ) (N : Fin M → ℕ) :
    Module.finrank F (StepanovVariableConstraintSpace F r M N) =
      r * ∑ n : Fin M, (N n + 1) := by
  rw [Module.finrank_pi]
  simp [StepanovVariableConstraintIndex, ← Finset.mul_sum]

theorem exists_nonzero_stepanovUnknown_in_variable_kernel
    {m u D r M : ℕ} {N : Fin M → ℕ}
    (T : StepanovUnknowns F m u D →ₗ[F]
      StepanovVariableConstraintSpace F r M N)
    (hcount : r * ∑ n : Fin M, (N n + 1) < m * (u + 1) * (D + 1)) :
    ∃ v : StepanovUnknowns F m u D, v ≠ 0 ∧ T v = 0 := by
  have hdim : Module.finrank F (StepanovVariableConstraintSpace F r M N) <
      Module.finrank F (StepanovUnknowns F m u D) := by
    rw [stepanovVariableConstraintSpace_finrank, stepanovUnknowns_finrank]
    exact hcount
  obtain ⟨v, hvker, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) hdim)
  exact ⟨v, hvne, LinearMap.mem_ker.mp hvker⟩

end LN97
end

section
namespace LN97

def stepanovU (r m M k : ℕ) : ℕ :=
  (r * (M + k + 1)) / m

theorem stepanovU_mul_le
    (r m M k : ℕ) :
    stepanovU r m M k * m
      ≤ r * (M + k + 1) := by
  simpa [stepanovU] using
    Nat.div_mul_le_self (r * (M + k + 1)) m

theorem lt_stepanovU_succ_mul
    (r m M k : ℕ)
    (hm : 0 < m) :
    r * (M + k + 1)
      < (stepanovU r m M k + 1) * m := by
  have hdiv :
      (r * (M + k + 1)) / m
        < (r * (M + k + 1)) / m + 1 :=
    Nat.lt_succ_self _
  have h :=
    (Nat.div_lt_iff_lt_mul hm).mp hdiv
  simpa [stepanovU] using h

end LN97
end

section
namespace LN97

theorem ln97_6_52_count_middle_comparison
    (r k M Q : ℚ)
    (hr : 0 ≤ r)
    (hk : 0 ≤ k)
    (hM : 0 ≤ M)
    (hquad : M ^ 2 + 6 * M ≤ 2 * Q) :
    (1 / 2 : ℚ) * r * M ^ 2 * (k + 1) +
        r * M * (k + 1)
      ≤ r * Q * (k + 1) - 2 * r * k * M := by
  have hk1 : 0 ≤ k + 1 := by linarith
  have hscale0 : 0 ≤ (1 / 2 : ℚ) * r * (k + 1) := by
    positivity
  have hs :=
    mul_le_mul_of_nonneg_left hquad hscale0
  have hkstep : k ≤ k + 1 := by linarith
  have hfac : 0 ≤ 2 * r * M := by positivity
  have hkm0 :=
    mul_le_mul_of_nonneg_left hkstep hfac
  have hkm :
      2 * r * k * M ≤ 2 * r * (k + 1) * M := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hkm0
  nlinarith [hs, hkm]

theorem ln97_6_52_S_lt_A_of_bounds
    (S A r k M Q : ℚ)
    (hr : 0 ≤ r)
    (hk : 0 ≤ k)
    (hM : 0 ≤ M)
    (hquad : M ^ 2 + 6 * M ≤ 2 * Q)
    (hS :
      S <
        r * Q * M +
          (1 / 2 : ℚ) * r * M ^ 2 * (k + 1) +
          r * M * (k + 1))
    (hA :
      r * Q * M + r * Q * (k + 1) - 2 * r * k * M ≤ A) :
    S < A := by
  have hmid :=
    ln97_6_52_count_middle_comparison
      r k M Q hr hk hM hquad
  linarith

end LN97
end

section
namespace LN97

end LN97
end

section
namespace LN97

def stepanovEquationCount (r M D k u : ℕ) : ℕ :=
  r * ∑ n ∈ Finset.range M, (D + n * (k - 1) + u + 1)

theorem twice_sum_linear (M D k u : ℕ) :
    2 * (∑ n ∈ Finset.range M, (D + n * k + u + 1)) + k * M =
      2 * M * (D + u + 1) + k * M ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ]
      nlinarith

theorem ln97_6_52_quadratic_floor {q m M : ℕ} (hm : 0 < m)
    (hshift : (M + 3) ^ 2 * m ≤ 2 * q) :
    M ^ 2 + 6 * M ≤ 2 * (q / m) := by
  have hrem := Nat.mod_lt q hm
  have hdiv := Nat.mod_add_div q m
  have hmul : (M ^ 2 + 6 * M) * m ≤ 2 * (q / m) * m := by
    nlinarith
  exact Nat.le_of_mul_le_mul_right hmul hm

theorem ln97_6_52_parameter_bounds {q m k M : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hM : k + 1 ≤ M)
    (hshift : (M + 3) ^ 2 * m ≤ 2 * q) :
    k ≤ q / m ∧ M ≤ q := by
  have hquad := ln97_6_52_quadratic_floor hm hshift
  have hMfloor : M ≤ q / m := by nlinarith
  exact ⟨by omega, hMfloor.trans (Nat.div_le_self q m)⟩

theorem ln97_6_52_equationCount_lt_unknowns {q m r k M : ℕ}
    (hm : 0 < m) (hr : 0 < r) (hrm : r < m)
    (hk : 0 < k) (hM : k + 1 ≤ M)
    (hshift : (M + 3) ^ 2 * m ≤ 2 * q) :
    stepanovEquationCount r M (q / m - k) k (stepanovU r m M k) <
      m * (stepanovU r m M k + 1) * (q / m - k + 1) := by
  let Q := q / m
  let D := Q - k
  let u := stepanovU r m M k
  have hkQ : k ≤ Q := (ln97_6_52_parameter_bounds hm hk hM hshift).1
  have hD : D + k = Q := Nat.sub_add_cancel hkQ
  have hu := stepanovU_mul_le r m M k
  have hu' := lt_stepanovU_succ_mul r m M k hm
  change u * m ≤ r * (M + k + 1) at hu
  change r * (M + k + 1) < (u + 1) * m at hu'
  have hu_small : u < M + k + 1 := by nlinarith
  have hquad := ln97_6_52_quadratic_floor hm hshift
  have hsum := twice_sum_linear M D (k - 1) u
  have hkm : k - 1 + 1 = k := by omega
  have hS : (stepanovEquationCount r M D k u : ℚ) <
      (r : ℚ) * Q * M + (1 / 2 : ℚ) * r * M ^ 2 * (k + 1) +
        r * M * (k + 1) := by
    have hs : (2 : ℚ) * (∑ n ∈ Finset.range M, (D + n * (k - 1) + u + 1) : ℕ) +
        (k - 1 : ℕ) * M = 2 * M * (D + u + 1) + (k - 1 : ℕ) * (M : ℚ) ^ 2 := by
      exact_mod_cast hsum
    have hd : (D : ℚ) + k = Q := by exact_mod_cast hD
    have hkm' : (k - 1 : ℕ) + (1 : ℚ) = k := by exact_mod_cast hkm
    have huq : (u : ℚ) < M + k + 1 := by exact_mod_cast hu_small
    have hrq : (0 : ℚ) < r := by exact_mod_cast hr
    have hMq : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
    have hkq : (1 : ℚ) ≤ k := by exact_mod_cast hk
    have hprod := mul_lt_mul_of_pos_left huq (mul_pos hrq hMq)
    have hnonneg : (0 : ℚ) ≤ r * (k - 1 : ℕ) * M := by positivity
    have hdk := mul_le_mul_of_nonneg_left (show (D : ℚ) + 1 ≤ Q by linarith)
      (le_of_lt (mul_pos hrq hMq))
    unfold stepanovEquationCount
    rw [Nat.cast_mul]
    nlinarith [congrArg (fun x : ℚ => (r : ℚ) * x) hs,
      congrArg (fun x : ℚ => (r : ℚ) * (M : ℚ) ^ 2 * x) hkm']
  have hA : (r : ℚ) * Q * M + r * Q * (k + 1) - 2 * r * k * M ≤
      (m * (u + 1) * (D + 1) : ℕ) := by
    have hd : (D : ℚ) + k = Q := by exact_mod_cast hD
    have huq : (r : ℚ) * (M + k + 1) ≤ (u + 1) * m := by
      exact_mod_cast hu'.le
    have hMq : (k : ℚ) + 1 ≤ M := by exact_mod_cast hM
    have hp := mul_le_mul_of_nonneg_right huq (show (0 : ℚ) ≤ D by positivity)
    have hp' := mul_le_mul_of_nonneg_left hMq (show (0 : ℚ) ≤ r * k by positivity)
    push_cast
    nlinarith [show (0 : ℚ) ≤ m * (u + 1) by positivity]
  have hq : (M : ℚ) ^ 2 + 6 * M ≤ 2 * Q := by exact_mod_cast hquad
  have h := ln97_6_52_S_lt_A_of_bounds
    (stepanovEquationCount r M D k u) (m * (u + 1) * (D + 1))
    r k M Q (by positivity) (by positivity) (by positivity) hq hS (by push_cast at hA; exact hA)
  exact_mod_cast h

theorem ln97_6_52_auxiliary_degree_bound {q m r k M : ℕ}
    (hq : 0 < q) (hm : 0 < m) (hrm : r < m) (hk : 0 < k)
    (hM : M ≤ q) :
    m * (M * k + (q / m - k + q * stepanovU r m M k +
      (m - 1) * (((q - 1) / m) * k))) <
      r * q * M + 4 * k * q * m := by
  let u := stepanovU r m M k
  have hu := stepanovU_mul_le r m M k
  change u * m ≤ r * (M + k + 1) at hu
  have hD : m * (q / m - k) ≤ q := by
    exact (Nat.mul_le_mul_left m (Nat.sub_le (q / m) k)).trans (Nat.mul_div_le q m)
  have hs : m * ((q - 1) / m) ≤ q := (Nat.mul_div_le (q - 1) m).trans (Nat.sub_le q 1)
  have hbase : m * (M * k + (q / m - k + q * u +
      (m - 1) * (((q - 1) / m) * k))) ≤
      m * k * q + q + r * q * (M + k + 1) + (m - 1) * q * k := by
    have h1 := Nat.mul_le_mul_left (m * k) hM
    have h2 := Nat.mul_le_mul_left q hu
    have h3 := Nat.mul_le_mul_left ((m - 1) * k) hs
    nlinarith
  have hpred : m - 1 + 1 = m := by omega
  have hr : r + 1 ≤ m := by omega
  have hmk : m ≤ m * k := Nat.le_mul_of_pos_right m hk
  have hgap : m * k + 1 + r * (k + 1) + (m - 1) * k < 4 * k * m := by
    have h1 := Nat.mul_le_mul_right (k + 1) hr
    nlinarith
  have hfinal := Nat.mul_lt_mul_of_pos_right hgap hq
  dsimp [u] at hbase
  nlinarith

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem ln97_6_52_of_equationCount
    {m r u D M : ℕ} (hm : 2 ≤ m) (hmq : m ∣ Fintype.card F - 1)
    (f B : Polynomial F) (hk : 0 < f.natDegree)
    (hirr : KummerAbsolutelyIrreducible m f)
    (hbudget : m * D + (m - 1) * f.natDegree < Fintype.card F)
    (hMcard : M ≤ Fintype.card F)
    (hB : B.Monic) (hr : 0 < r) (hBdeg : B.natDegree = r)
    (hcount : stepanovEquationCount r M D f.natDegree u <
      m * (u + 1) * (D + 1)) :
    ∃ h : Polynomial F, h ≠ 0 ∧
      (∀ c, B.IsRoot (eval c (f ^ ((Fintype.card F - 1) / m))) ∨ f.IsRoot c →
        M ≤ rootMultiplicity c h) ∧
      h.natDegree ≤ M * f.natDegree +
        (D + Fintype.card F * u +
          (m - 1) * (((Fintype.card F - 1) / m) * f.natDegree)) := by
  have hf : f ≠ 0 := by intro h; simp [h] at hk
  let s := (Fintype.card F - 1) / m
  let data := stepanovDerivativeDataOfPower
    (m := m) (u := u) (D := D) (M := M) (K := f.natDegree)
    f s hf hk le_rfl hMcard
  let S := stepanovSTNFamilyLinear (r := r) B data
  let N : Fin M → ℕ := fun n => D + (n : ℕ) * (f.natDegree - 1) + u
  let T := polynomialFamilyVariableConstraints N S
  have hcount' : r * ∑ n : Fin M, (N n + 1) < m * (u + 1) * (D + 1) := by
    change r * (∑ n : Fin M, (fun j : ℕ => D + j * (f.natDegree - 1) + u + 1) n) < _
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => D + j * (f.natDegree - 1) + u + 1) M]
    exact hcount
  obtain ⟨v, hvne, hvker⟩ := exists_nonzero_stepanovUnknown_in_variable_kernel T hcount'
  have hstn : ∀ t n, S v t n = 0 := by
    apply polynomialFamily_eq_zero_of_variableConstraints_eq_zero N S v _ hvker
    intro t n
    change (stepanovSTN
      (fun tt ii => powerReductionCoeff B (ii : ℕ) (tt : ℕ))
      (fun i j => stepanovBookDerivativeCoeffLinear f s hf hk n i j v) t).natDegree ≤
        D + (n : ℕ) * (f.natDegree - 1) + u
    exact stepanovSTN_natDegree_le (m := m) (r := r) (u := u) _ _
      (fun i j => stepanovBookDerivativeCoeff_natDegree_le f s hf hk v n i j) t
  let E := stepanovDecode v
  let h := stepanovAuxiliary (Fintype.card F) M f (f ^ s) E
  have hcoeff : ∀ i j, ((E i).coeff j).natDegree ≤ D :=
    stepanovDecode_coeff_natDegree_le v
  have hne : h ≠ 0 := by
    apply mul_ne_zero (pow_ne_zero M hf)
    intro hzero
    have hall := ln97_6_46_of_degree_budget hm hmq f hf hirr hbudget E hcoeff hzero
    obtain ⟨i, hi⟩ := exists_stepanovDecode_ne_zero_of_ne_zero v hvne
    exact hi (hall i)
  refine ⟨h, hne, ?_, ?_⟩
  · intro c hc
    apply ln97_6_51_rootMultiplicity h c M hne
    intro n hn
    let nn : Fin M := ⟨n, hn⟩
    have hexp := data.expansion_eval v nn c
    change eval c ((hasseDeriv (nn : ℕ)) h) = 0
    rw [hexp]
    rcases hc with hc | hc
    · have hsum := eval_doubleSum_frobenius_eq_zero_of_stepanovSTN_eq_zero
        B hB hr hBdeg (fun i j => data.eDeriv v nn i j) (f ^ s) c hc
        (fun t => hstn t nn)
      rw [hsum, mul_zero]
    · have hpos : M - (nn : ℕ) ≠ 0 := by have := nn.isLt; omega
      simp only [Polynomial.IsRoot] at hc
      simp [hc, hpos]
  · exact stepanovAuxiliary_natDegree_le (Fintype.card F) M D u f.natDegree
      (s * f.natDegree) f (f ^ s) E (stepanovDecode_natDegree_le v) hcoeff
      le_rfl (by rw [Polynomial.natDegree_pow])

theorem ln97_6_52_cleared
    {m M : ℕ} (hm : 2 ≤ m) (hmq : m ∣ Fintype.card F - 1)
    (f : Polynomial F) (hk : 0 < f.natDegree)
    (hirr : KummerAbsolutelyIrreducible m f)
    (B : Polynomial F) (hr : 0 < B.natDegree) (hrm : B.natDegree < m)
    (hM : f.natDegree + 1 ≤ M)
    (hshift : (M + 3) ^ 2 * m ≤ 2 * Fintype.card F) :
    ∃ h : Polynomial F, h ≠ 0 ∧
      (∀ c, B.IsRoot (eval c (f ^ ((Fintype.card F - 1) / m))) ∨ f.IsRoot c →
        M ≤ rootMultiplicity c h) ∧
      m * h.natDegree < B.natDegree * Fintype.card F * M +
        4 * f.natDegree * Fintype.card F * m := by
  have hm0 : 0 < m := by omega
  obtain ⟨hkq, hMcard⟩ := ln97_6_52_parameter_bounds hm0 hk hM hshift
  have hB0 : B ≠ 0 := by intro hz; simp [hz] at hr
  let B' := B * C B.leadingCoeff⁻¹
  have hB' : B'.Monic := Polynomial.monic_mul_leadingCoeff_inv hB0
  have hBdeg : B'.natDegree = B.natDegree :=
    Polynomial.natDegree_mul_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hB0))
  obtain ⟨h, hh, hmult, hdeg⟩ := ln97_6_52_of_equationCount
    (u := stepanovU B.natDegree m M f.natDegree)
    (D := Fintype.card F / m - f.natDegree)
    hm hmq f B' hk hirr (firstBlock_degree_budget hm0 hk hkq)
    hMcard hB' hr hBdeg
    (ln97_6_52_equationCount_lt_unknowns hm0 hr hrm hk hM hshift)
  refine ⟨h, hh, ?_, ?_⟩
  · intro c hc
    apply hmult c
    rcases hc with hc | hc
    · left
      change eval (eval c (f ^ ((Fintype.card F - 1) / m)))
        (B * C B.leadingCoeff⁻¹) = 0
      rw [Polynomial.eval_mul, hc, zero_mul]
    · exact Or.inr hc
  · exact (Nat.mul_le_mul_left m hdeg).trans_lt
      (ln97_6_52_auxiliary_degree_bound (Fintype.card_pos) hm0 hrm hk hMcard)

end LN97
end

section
namespace LN97

theorem sqrt_q_over_m_ge_ten_k
    (q m k : ℝ)
    (hq : 100 * m * k ^ 2 ≤ q)
    (hm : 0 < m)
    (_hk : 0 ≤ k) :
    10 * k ≤ Real.sqrt (q / m) := by
  have hleft0 : 0 ≤ 100 * m * k ^ 2 := by
    positivity
  have hq0 : 0 ≤ q := by
    linarith
  have hdiv :
      100 * k ^ 2 ≤ q / m := by
    apply (le_div_iff₀ hm).2
    nlinarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt (q / m) :=
    Real.sqrt_nonneg _
  have hqdiv_nonneg : 0 ≤ q / m :=
    div_nonneg hq0 (le_of_lt hm)
  have hsquare :
      (10 * k) ^ 2 ≤ (Real.sqrt (q / m)) ^ 2 := by
    rw [Real.sq_sqrt hqdiv_nonneg]
    nlinarith
  nlinarith

theorem sqrt_q_over_m_ge_k_add_one
    (q m k : ℝ)
    (hq : 100 * m * k ^ 2 ≤ q)
    (hm : 0 < m)
    (hk : 1 ≤ k) :
    k + 1 ≤ Real.sqrt (q / m) := by
  have h10 :=
    sqrt_q_over_m_ge_ten_k q m k hq hm
      (le_trans (by norm_num) hk)
  linarith

end LN97
end

section
namespace LN97

noncomputable def theorem653Multiplicity (q m : ℕ) : ℕ :=
  ⌈Real.sqrt ((q : ℝ) / m)⌉₊

theorem theorem653Multiplicity_spec {q m k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hq : 100 * m * k ^ 2 ≤ q) :
    k + 1 ≤ theorem653Multiplicity q m ∧
    (theorem653Multiplicity q m + 3) ^ 2 * m ≤ 2 * q ∧
    Real.sqrt ((q : ℝ) / m) ≤ theorem653Multiplicity q m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hqR : 100 * (m : ℝ) * (k : ℝ) ^ 2 ≤ q := by exact_mod_cast hq
  let s := Real.sqrt ((q : ℝ) / m)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs10 : 10 ≤ s := by
    have h := sqrt_q_over_m_ge_ten_k q m k hqR hmR (by positivity)
    dsimp [s]; linarith
  have hsq : s ^ 2 = (q : ℝ) / m := Real.sq_sqrt (by positivity)
  have hlow : s ≤ (theorem653Multiplicity q m : ℝ) := Nat.le_ceil s
  have hupp : (theorem653Multiplicity q m : ℝ) < s + 1 := Nat.ceil_lt_add_one hs0
  refine ⟨?_, ?_, hlow⟩
  · have h := sqrt_q_over_m_ge_k_add_one q m k hqR hmR hkR
    have : (k : ℝ) + 1 ≤ theorem653Multiplicity q m := h.trans hlow
    exact_mod_cast this
  · have hbound : ((theorem653Multiplicity q m : ℝ) + 3) ^ 2 ≤ 2 * s ^ 2 := by
      have hnonneg : (0 : ℝ) ≤ theorem653Multiplicity q m := by positivity
      nlinarith
    rw [hsq] at hbound
    have h := mul_le_mul_of_nonneg_right hbound hmR.le
    have heq : 2 * ((q : ℝ) / m) * m = 2 * q := by field_simp
    rw [heq] at h
    exact_mod_cast h

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

theorem card_mul_le_natDegree_of_rootMultiplicity
    (h : Polynomial F) (T : Finset F) (M : ℕ)
    (hM : 0 < M)
    (hmult : ∀ c ∈ T, M ≤ rootMultiplicity c h) :
    M * T.card ≤ h.natDegree := by
  have hsub : T ⊆ h.roots.toFinset := by
    intro c hc
    have hpos : 0 < rootMultiplicity c h :=
      lt_of_lt_of_le hM (hmult c hc)
    have hcount : 0 < Multiset.count c h.roots := by
      simpa only [Polynomial.count_roots] using hpos
    have hmem : c ∈ h.roots := Multiset.count_pos.mp hcount
    simpa using hmem

  calc
    M * T.card =
        Finset.sum T (fun _ => M) := by
      simp [Nat.mul_comm]
    _ ≤ Finset.sum T (fun c => rootMultiplicity c h) := by
      apply Finset.sum_le_sum
      intro c hc
      exact hmult c hc
    _ = Finset.sum T (fun c => Multiset.count c h.roots) := by
      apply Finset.sum_congr rfl
      intro c hc
      exact (Polynomial.count_roots h).symm
    _ ≤ Finset.sum h.roots.toFinset
          (fun c => Multiset.count c h.roots) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro c hc hnot
      exact Nat.zero_le _
    _ = h.roots.card := by
      exact Multiset.toFinset_sum_count_eq h.roots
    _ ≤ h.natDegree := Polynomial.card_roots' h

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def stepanovT
    (B g : Polynomial F) : Finset F := by
  classical
  exact Finset.univ.filter (fun c => B.IsRoot (eval c g))

@[simp] theorem mem_stepanovT
    (B g : Polynomial F) (c : F) :
    c ∈ stepanovT B g ↔ B.IsRoot (eval c g) := by
  classical
  simp [stepanovT]

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def stepanovPowerExponent (m q : ℕ) : ℕ := (q - 1) / m

noncomputable def stepanovG (m : ℕ) (f : Polynomial F) : Polynomial F :=
  f ^ stepanovPowerExponent m (Fintype.card F)

noncomputable def stepanovT0 (f : Polynomial F) : Finset F := by
  classical
  exact Finset.univ.filter (fun c => eval c f = 0)

noncomputable def stepanovT1 (m : ℕ) (f : Polynomial F) : Finset F := by
  classical
  exact Finset.univ.filter
    (fun c => eval c (stepanovG m f) = 1)

noncomputable def geometricPolynomial (m : ℕ) : Polynomial F :=
  ∑ i ∈ Finset.range m, X ^ i

noncomputable def stepanovT2 (m : ℕ) (f : Polynomial F) : Finset F := by
  classical
  exact Finset.univ.filter
    (fun c => eval (eval c (stepanovG m f)) (geometricPolynomial (F := F) m) = 0)

@[simp] theorem mem_stepanovT0 (f : Polynomial F) (c : F) :
    c ∈ stepanovT0 f ↔ eval c f = 0 := by
  classical
  simp [stepanovT0]

@[simp] theorem mem_stepanovT1 (m : ℕ) (f : Polynomial F) (c : F) :
    c ∈ stepanovT1 m f ↔ eval c (stepanovG m f) = 1 := by
  classical
  simp [stepanovT1]

@[simp] theorem mem_stepanovT2 (m : ℕ) (f : Polynomial F) (c : F) :
    c ∈ stepanovT2 m f ↔
      eval (eval c (stepanovG m f)) (geometricPolynomial (F := F) m) = 0 := by
  classical
  simp [stepanovT2]

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem stepanovPowerExponent_pos {m : ℕ} (hmq : m ∣ Fintype.card F - 1) :
    0 < (Fintype.card F - 1) / m := by
  have hq := Fintype.one_lt_card (α := F)
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hz
    subst m
    simp only [zero_dvd_iff] at hmq
    omega
  exact Nat.div_pos (Nat.le_of_dvd (by omega) hmq) hm

omit [DecidableEq F] in
theorem exists_pow_eq_iff_stepanovPower
    {m : ℕ} (hm : 0 < m) (hmq : m ∣ Fintype.card F - 1)
    {a : F} (ha : a ≠ 0) :
    (∃ y : F, y ^ m = a) ↔ a ^ ((Fintype.card F - 1) / m) = 1 := by
  let s := (Fintype.card F - 1) / m
  have hs : 0 < s := stepanovPowerExponent_pos hmq
  have hms : m * s = Fintype.card F - 1 := Nat.mul_div_cancel' hmq
  constructor
  · rintro ⟨y, rfl⟩
    have hy : y ≠ 0 := by intro h; simp [h, hm.ne'] at ha
    rw [← pow_mul, hms]
    exact FiniteField.pow_card_sub_one_eq_one y hy
  · intro hapow
    have hq : 0 < Fintype.card F - 1 := by have := Fintype.one_lt_card (α := F); omega
    letI : NeZero (Fintype.card F - 1) := ⟨hq.ne'⟩
    obtain ⟨zeta, hzeta⟩ := exists_primitiveRoot_of_dvd_card_sub_one hq (dvd_refl _)
    obtain ⟨j, hj, hja⟩ := hzeta.eq_pow_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one a ha)
    have hjdiv : m ∣ j := by
      have hd : Fintype.card F - 1 ∣ j * s :=
        (hzeta.pow_eq_one_iff_dvd _).mp (by rw [pow_mul, hja]; exact hapow)
      rw [← hms] at hd
      exact Nat.dvd_of_mul_dvd_mul_right hs hd
    refine ⟨zeta ^ (j / m), ?_⟩
    rw [← pow_mul, Nat.div_mul_cancel hjdiv, hja]

theorem card_power_fiber_of_exists
    {m : ℕ} (hm : 0 < m) {zeta : F} (hzeta : IsPrimitiveRoot zeta m)
    {a : F} (ha : a ≠ 0) (hex : ∃ y : F, y ^ m = a) :
    (Finset.univ.filter (fun y : F => y ^ m = a)).card = m := by
  obtain ⟨alpha, halpha⟩ := hex
  have halpha0 : alpha ≠ 0 := by intro h; simp [h, hm.ne'] at halpha; exact ha halpha.symm
  have hset : Finset.univ.filter (fun y : F => y ^ m = a) =
      (Finset.range m).image (fun i => zeta ^ i * alpha) := by
    ext y
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rw [← Polynomial.mem_nthRoots hm, hzeta.nthRoots_eq halpha]
    simp
  rw [hset, Finset.card_image_of_injOn, Finset.card_range]
  exact hzeta.injOn_pow_mul halpha0

theorem card_power_fiber
    {m : ℕ} (hm : 0 < m) (hmq : m ∣ Fintype.card F - 1) (a : F) :
    (Finset.univ.filter (fun y : F => y ^ m = a)).card =
      (if a = 0 then 1 else 0) +
        (if a ^ ((Fintype.card F - 1) / m) = 1 then m else 0) := by
  have hs := stepanovPowerExponent_pos hmq
  by_cases ha : a = 0
  · simp [ha, pow_eq_zero_iff hm.ne', zero_pow hs.ne', Finset.filter_eq']
  · by_cases hp : a ^ ((Fintype.card F - 1) / m) = 1
    · obtain ⟨zeta, hzeta⟩ := exists_primitiveRoot_of_dvd_card_sub_one hm hmq
      simpa [ha, hp] using card_power_fiber_of_exists hm hzeta ha
        ((exists_pow_eq_iff_stepanovPower hm hmq ha).mpr hp)
    · have hnone : ¬ ∃ y : F, y ^ m = a :=
        fun h => hp ((exists_pow_eq_iff_stepanovPower hm hmq ha).mp h)
      have hzero : Finset.univ.filter (fun y : F => y ^ m = a) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hnone ⟨y, (Finset.mem_filter.mp hy).2⟩
      simp [hzero, ha, hp]

noncomputable def stepanovSolutionCount (m : ℕ) (f : Polynomial F) : ℕ :=
  (Finset.univ.filter (fun xy : F × F => xy.2 ^ m = eval xy.1 f)).card

theorem stepanovSolutionCount_eq_sum (m : ℕ) (f : Polynomial F) :
    stepanovSolutionCount m f =
      ∑ x : F, (Finset.univ.filter (fun y : F => y ^ m = eval x f)).card := by
  simp only [stepanovSolutionCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Finset.univ_product_univ, Finset.sum_product]

theorem ln97_6_45_solutions {m : ℕ} (hm : 0 < m)
    (hmq : m ∣ Fintype.card F - 1) (f : Polynomial F) :
    stepanovSolutionCount m f = (stepanovT0 f).card + m * (stepanovT1 m f).card := by
  rw [stepanovSolutionCount_eq_sum]
  simp_rw [card_power_fiber hm hmq]
  simp [stepanovT0, stepanovT1, stepanovG, stepanovPowerExponent,
    Finset.sum_add_distrib, ← Finset.sum_filter, Nat.mul_comm]

end LN97
end

section
namespace LN97

structure Lemma645Counts where
  q : ℕ
  m : ℕ
  N : ℕ
  t0 : ℕ
  t1 : ℕ
  t2 : ℕ
  solutions : N = t0 + m * t1
  partition : t0 + t1 + t2 = q

noncomputable def concrete645Counts
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (m N : ℕ) (f : Polynomial F)
    (hsol : N = (stepanovT0 f).card + m * (stepanovT1 m f).card)
    (hpart : (stepanovT0 f).card + (stepanovT1 m f).card +
      (stepanovT2 m f).card = Fintype.card F) :
    Lemma645Counts :=
  { q := Fintype.card F
    m := m
    N := N
    t0 := (stepanovT0 f).card
    t1 := (stepanovT1 m f).card
    t2 := (stepanovT2 m f).card
    solutions := hsol
    partition := hpart }

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem cast_divisor_card_sub_one_ne_zero {m : ℕ}
    (hmq : m ∣ Fintype.card F - 1) : (m : F) ≠ 0 := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcast : (m : F) * (((Fintype.card F - 1) / m : ℕ) : F) = -1 := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hmq, Nat.cast_sub hq]
    simp [Nat.cast_card_eq_zero]
  intro hz
  simp [hz] at hcast

omit [DecidableEq F] in
theorem eval_stepanovG_of_eval_eq_zero {m : ℕ}
    (hmq : m ∣ Fintype.card F - 1) (f : Polynomial F) (c : F)
    (hc : eval c f = 0) : eval c (stepanovG m f) = 0 := by
  simp [stepanovG, stepanovPowerExponent, hc, (stepanovPowerExponent_pos hmq).ne']

omit [DecidableEq F] in
theorem eval_stepanovG_pow {m : ℕ}
    (hmq : m ∣ Fintype.card F - 1) (f : Polynomial F) (c : F)
    (hc : eval c f ≠ 0) : (eval c (stepanovG m f)) ^ m = 1 := by
  simp only [stepanovG, stepanovPowerExponent, Polynomial.eval_pow,
    ← pow_mul, Nat.div_mul_cancel hmq]
  exact FiniteField.pow_card_sub_one_eq_one _ hc

omit [Fintype F] [DecidableEq F] in
theorem eval_geometricPolynomial_zero {m : ℕ} (hm : 0 < m) :
    eval (0 : F) (geometricPolynomial (F := F) m) = 1 := by
  simp [geometricPolynomial, hm.ne']

omit [Fintype F] [DecidableEq F] in
theorem eval_geometricPolynomial_one (m : ℕ) :
    eval (1 : F) (geometricPolynomial (F := F) m) = (m : F) := by
  simp [geometricPolynomial]

omit [Fintype F] [DecidableEq F] in
theorem eval_geometricPolynomial_eq_zero {m : ℕ} {a : F}
    (ha : a ^ m = 1) (ha1 : a ≠ 1) :
    eval a (geometricPolynomial (F := F) m) = 0 := by
  have h := geom_sum_mul a m
  rw [ha, sub_self, mul_eq_zero] at h
  simpa [geometricPolynomial] using h.resolve_right (sub_ne_zero.mpr ha1)

theorem stepanovT0_disjoint_T1 {m : ℕ}
    (hmq : m ∣ Fintype.card F - 1) (f : Polynomial F) :
    Disjoint (stepanovT0 f) (stepanovT1 m f) := by
  apply Finset.disjoint_left.mpr
  intro c hc0 hc1
  have hz := eval_stepanovG_of_eval_eq_zero hmq f c ((mem_stepanovT0 f c).mp hc0)
  have hone := (mem_stepanovT1 m f c).mp hc1
  exact zero_ne_one (hz.symm.trans hone)

theorem stepanovT0_disjoint_T2 {m : ℕ} (hm : 0 < m)
    (hmq : m ∣ Fintype.card F - 1) (f : Polynomial F) :
    Disjoint (stepanovT0 f) (stepanovT2 m f) := by
  apply Finset.disjoint_left.mpr
  intro c hc0 hc2
  have hz := eval_stepanovG_of_eval_eq_zero hmq f c ((mem_stepanovT0 f c).mp hc0)
  have hgeo := (mem_stepanovT2 m f c).mp hc2
  rw [hz, eval_geometricPolynomial_zero hm] at hgeo
  exact one_ne_zero hgeo

theorem stepanovT1_disjoint_T2 {m : ℕ}
    (hmq : m ∣ Fintype.card F - 1) (f : Polynomial F) :
    Disjoint (stepanovT1 m f) (stepanovT2 m f) := by
  apply Finset.disjoint_left.mpr
  intro c hc1 hc2
  have hone := (mem_stepanovT1 m f c).mp hc1
  have hgeo := (mem_stepanovT2 m f c).mp hc2
  rw [hone, eval_geometricPolynomial_one] at hgeo
  exact cast_divisor_card_sub_one_ne_zero hmq hgeo

theorem stepanovT_union {m : ℕ}
    (hmq : m ∣ Fintype.card F - 1) (f : Polynomial F) :
    (stepanovT0 f ∪ stepanovT1 m f) ∪ stepanovT2 m f = Finset.univ := by
  ext c
  simp only [Finset.mem_union, mem_stepanovT0, mem_stepanovT1, mem_stepanovT2,
    Finset.mem_univ, iff_true]
  by_cases hc0 : eval c f = 0
  · exact Or.inl (Or.inl hc0)
  by_cases hc1 : eval c (stepanovG m f) = 1
  · exact Or.inl (Or.inr hc1)
  exact Or.inr (eval_geometricPolynomial_eq_zero (eval_stepanovG_pow hmq f c hc0) hc1)

theorem ln97_6_45_partition {m : ℕ} (hm : 0 < m)
    (hmq : m ∣ Fintype.card F - 1) (f : Polynomial F) :
    (stepanovT0 f).card + (stepanovT1 m f).card + (stepanovT2 m f).card =
      Fintype.card F := by
  have h := congrArg Finset.card (stepanovT_union hmq f)
  rw [Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨stepanovT0_disjoint_T2 hm hmq f,
        stepanovT1_disjoint_T2 hmq f⟩),
    Finset.card_union_of_disjoint (stepanovT0_disjoint_T1 hmq f),
    Finset.card_univ] at h
  exact h

noncomputable def lemma645CountsOfField {m : ℕ} (hm : 0 < m)
    (hmq : m ∣ Fintype.card F - 1) (f : Polynomial F) : Lemma645Counts :=
  concrete645Counts m (stepanovSolutionCount m f) f
    (ln97_6_45_solutions hm hmq f) (ln97_6_45_partition hm hmq f)

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def stepanovFullT (m : ℕ) (f B : Polynomial F) : Finset F :=
  stepanovT0 f ∪ stepanovT B (stepanovG m f)

@[simp] theorem mem_stepanovFullT (m : ℕ) (f B : Polynomial F) (c : F) :
    c ∈ stepanovFullT m f B ↔
      f.IsRoot c ∨ B.IsRoot (eval c (stepanovG m f)) := by
  simp [stepanovFullT, Polynomial.IsRoot]

theorem ln97_6_28 {m : ℕ} (hm : 2 ≤ m) (hmq : m ∣ Fintype.card F - 1)
    (f : Polynomial F) (hk : 0 < f.natDegree)
    (hirr : KummerAbsolutelyIrreducible m f)
    (hq : 100 * m * f.natDegree ^ 2 ≤ Fintype.card F)
    (B : Polynomial F) (hr : 0 < B.natDegree) (hrm : B.natDegree < m) :
    ((stepanovFullT m f B).card : ℝ) <
      (B.natDegree : ℝ) * Fintype.card F / m +
        4 * f.natDegree * Real.sqrt m * Real.sqrt (Fintype.card F) := by
  let q := Fintype.card F
  let M := theorem653Multiplicity q m
  have hm0 : 0 < m := by omega
  obtain ⟨hMk, hshift, hMlow⟩ := theorem653Multiplicity_spec hm0 hk hq
  have hMpos : 0 < M := by dsimp [M, q]; omega
  obtain ⟨h, hh, hmult, hdeg⟩ := ln97_6_52_cleared hm hmq f hk hirr B hr hrm hMk hshift
  have hcard : M * (stepanovFullT m f B).card ≤ h.natDegree := by
    apply card_mul_le_natDegree_of_rootMultiplicity h _ M hMpos
    intro c hc
    have hc' := (mem_stepanovFullT m f B c).mp hc
    exact hmult c (by simpa only [stepanovG, stepanovPowerExponent] using hc'.symm)
  have hcard' := (Nat.mul_le_mul_left m hcard).trans_lt hdeg
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hcount : (M : ℝ) * (stepanovFullT m f B).card <
      ((B.natDegree : ℝ) * q / m) * M + 4 * f.natDegree * q := by
    apply (mul_lt_mul_iff_right₀ hmR).mp
    have heq : (m : ℝ) * (((B.natDegree : ℝ) * q / m) * M +
        4 * f.natDegree * q) = B.natDegree * q * M + 4 * f.natDegree * q * m := by
      field_simp
    rw [heq]
    exact_mod_cast hcard'
  have hsqrt : Real.sqrt ((q : ℝ) / m) * Real.sqrt m = Real.sqrt q := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hmR.ne']
  have hprod : Real.sqrt ((q : ℝ) / m) *
      (4 * f.natDegree * Real.sqrt m * Real.sqrt q) = 4 * f.natDegree * q := by
    calc
      _ = 4 * f.natDegree *
          ((Real.sqrt ((q : ℝ) / m) * Real.sqrt m) * Real.sqrt q) := by ring
      _ = 4 * f.natDegree * q := by
        rw [hsqrt, Real.mul_self_sqrt (by positivity)]
  have herror := mul_le_mul_of_nonneg_right hMlow
    (show (0 : ℝ) ≤ 4 * f.natDegree * Real.sqrt m * Real.sqrt q by positivity)
  rw [hprod] at herror
  apply (mul_lt_mul_iff_right₀ hMR).mp
  change (M : ℝ) * (stepanovFullT m f B).card <
    M * ((B.natDegree : ℝ) * q / m + 4 * f.natDegree * Real.sqrt m * Real.sqrt q)
  nlinarith

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F]

noncomputable def theorem653B1 : Polynomial F := X - 1

@[simp] theorem theorem653B1_monic :
    (theorem653B1 : Polynomial F).Monic := by
  simpa [theorem653B1] using
    (Polynomial.monic_X_sub_C (1 : F))

@[simp] theorem theorem653B1_natDegree :
    (theorem653B1 : Polynomial F).natDegree = 1 := by
  simpa [theorem653B1] using
    (Polynomial.natDegree_X_sub_C (1 : F))

noncomputable def theorem653B2 (m : ℕ) : Polynomial F :=
  geometricPolynomial (F := F) m

theorem theorem653B2_natDegree
    (m : ℕ) (hm : 1 < m) :
    (theorem653B2 (F := F) m).natDegree = m - 1 := by
  unfold theorem653B2 geometricPolynomial
  have hm0 : m ≠ 0 := by omega
  have hpred : m - 1 < m := Nat.pred_lt hm0
  have hlead :
      (∑ i ∈ Finset.range m, (X : Polynomial F) ^ i).coeff (m - 1) = 1 := by
    simp [Polynomial.coeff_X_pow, hpred]
  apply le_antisymm
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    have hi' : i < m := Finset.mem_range.mp hi
    rw [Polynomial.natDegree_pow]
    simp
    omega
  · exact Polynomial.le_natDegree_of_ne_zero (by simpa using hlead)

end LN97
end

section
namespace LN97

theorem theorem653_upper_arithmetic
    (q m N t0 t1 A : ℝ)
    (hm : 0 < m)
    (hm1 : 1 ≤ m)
    (hN : N = t0 + m * t1)
    (h01 : t0 + t1 < q / m + A)
    (ht0 : 0 ≤ t0) :
    N < q + m * A := by
  have hmne : m ≠ 0 := ne_of_gt hm
  have hmul0 := mul_lt_mul_of_pos_left h01 hm
  have hqm : m * (q / m) = q := by
    field_simp [hmne]
  have hmul : m * t0 + m * t1 < q + m * A := by
    calc
      m * t0 + m * t1 = m * (t0 + t1) := by ring
      _ < m * (q / m + A) := hmul0
      _ = q + m * A := by rw [mul_add, hqm]
  have hNle : N ≤ m * t0 + m * t1 := by
    rw [hN]
    nlinarith
  linarith

theorem theorem653_lower_arithmetic
    (q m N t0 t1 t2 A : ℝ)
    (hm : 0 < m)
    (hN : N = t0 + m * t1)
    (hpart : t0 + t1 + t2 = q)
    (h02 : t0 + t2 < (m - 1) * q / m + A)
    (ht0 : 0 ≤ t0) :
    q - m * A < N := by
  have hmne : m ≠ 0 := ne_of_gt hm
  have hmul0 := mul_lt_mul_of_pos_left h02 hm
  have hdiv : m * (((m - 1) * q) / m) = (m - 1) * q := by
    field_simp [hmne]
  have hmul :
      m * t0 + m * t2 < (m - 1) * q + m * A := by
    calc
      m * t0 + m * t2 = m * (t0 + t2) := by ring
      _ < m * (((m - 1) * q) / m + A) := hmul0
      _ = (m - 1) * q + m * A := by rw [mul_add, hdiv]
  nlinarith

theorem theorem653_abs_arithmetic
    (q m N t0 t1 t2 A : ℝ)
    (hm : 0 < m)
    (hm1 : 1 ≤ m)
    (hN : N = t0 + m * t1)
    (hpart : t0 + t1 + t2 = q)
    (h01 : t0 + t1 < q / m + A)
    (h02 : t0 + t2 < (m - 1) * q / m + A)
    (ht0 : 0 ≤ t0) :
    |N - q| < m * A := by
  have hu := theorem653_upper_arithmetic
    q m N t0 t1 A hm hm1 hN h01 ht0
  have hl := theorem653_lower_arithmetic
    q m N t0 t1 t2 A hm hN hpart h02 ht0
  rw [abs_lt]
  constructor <;> linarith

end LN97
end

section
namespace LN97

theorem theorem653_error_rewrite
    (m k q : ℝ) :
    m * (4 * k * Real.sqrt m * Real.sqrt q) =
      4 * k * (m * Real.sqrt m) * Real.sqrt q := by
  ring

theorem mul_sqrt_eq_rpow_three_halves
    (m : ℝ) (hm : 0 ≤ m) :
    m * Real.sqrt m = m ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  calc
    m * m ^ (1 / 2 : ℝ)
        = m ^ (1 : ℝ) * m ^ (1 / 2 : ℝ) := by simp
    _ = m ^ ((1 : ℝ) + (1 / 2 : ℝ)) := by
      symm
      exact Real.rpow_add_of_nonneg hm (by norm_num) (by norm_num)
    _ = m ^ (3 / 2 : ℝ) := by norm_num

end LN97
end

section
namespace LN97

theorem ln97_6_53_from_two_T_bounds
    (C : Lemma645Counts)
    (k : ℝ)
    (hm : 0 < (C.m : ℝ))
    (h01 :
      (C.t0 : ℝ) + C.t1 <
        (C.q : ℝ) / C.m +
          4 * k * Real.sqrt C.m * Real.sqrt C.q)
    (h02 :
      (C.t0 : ℝ) + C.t2 <
        ((C.m : ℝ) - 1) * C.q / C.m +
          4 * k * Real.sqrt C.m * Real.sqrt C.q) :
    |(C.N : ℝ) - C.q| <
      (C.m : ℝ) *
        (4 * k * Real.sqrt C.m * Real.sqrt C.q) := by
  have hmNat : 0 < C.m := by
    exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ C.m := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hmNat))
  apply theorem653_abs_arithmetic
    (q := C.q) (m := C.m) (N := C.N)
    (t0 := C.t0) (t1 := C.t1) (t2 := C.t2)
    (A := 4 * k * Real.sqrt C.m * Real.sqrt C.q)
    hm hm1
  · exact_mod_cast C.solutions
  · exact_mod_cast C.partition
  · exact h01
  · exact h02
  · positivity

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem stepanovFullT_B1 (m : ℕ) (f : Polynomial F) :
    stepanovFullT m f theorem653B1 = stepanovT0 f ∪ stepanovT1 m f := by
  ext c
  simp [stepanovFullT, theorem653B1, Polynomial.IsRoot, sub_eq_zero]

theorem stepanovFullT_B2 (m : ℕ) (f : Polynomial F) :
    stepanovFullT m f (theorem653B2 m) = stepanovT0 f ∪ stepanovT2 m f := by
  ext c
  simp [stepanovFullT, theorem653B2, Polynomial.IsRoot]

theorem ln97_6_53 {m : ℕ} (hm : 2 ≤ m) (hmq : m ∣ Fintype.card F - 1)
    (f : Polynomial F) (hk : 0 < f.natDegree)
    (hirr : KummerAbsolutelyIrreducible m f)
    (hq : 100 * m * f.natDegree ^ 2 ≤ Fintype.card F) :
    |(stepanovSolutionCount m f : ℝ) - Fintype.card F| <
      4 * f.natDegree * (m : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Fintype.card F) := by
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have h01 := ln97_6_28 hm hmq f hk hirr hq theorem653B1
    (by simp) (by simp only [theorem653B1_natDegree]; omega)
  rw [stepanovFullT_B1, Finset.card_union_of_disjoint (stepanovT0_disjoint_T1 hmq f)] at h01
  simp only [theorem653B1_natDegree, Nat.cast_add, Nat.cast_one, one_mul] at h01
  have h02 := ln97_6_28 hm hmq f hk hirr hq (theorem653B2 m)
    (by rw [theorem653B2_natDegree m (by omega)]; omega)
    (by rw [theorem653B2_natDegree m (by omega)]; omega)
  rw [stepanovFullT_B2,
    Finset.card_union_of_disjoint (stepanovT0_disjoint_T2 hm0 hmq f),
    theorem653B2_natDegree m (by omega)] at h02
  simp only [Nat.cast_add, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one] at h02
  have hmain := ln97_6_53_from_two_T_bounds (lemma645CountsOfField hm0 hmq f)
    f.natDegree hmR h01 h02
  change |(stepanovSolutionCount m f : ℝ) - Fintype.card F| <
    (m : ℝ) * (4 * f.natDegree * Real.sqrt m * Real.sqrt (Fintype.card F)) at hmain
  rw [theorem653_error_rewrite, mul_sqrt_eq_rpow_three_halves _ (by positivity)] at hmain
  exact hmain

end LN97
end

section
namespace LN97

open Polynomial

variable {F : Type*} [Field F]

theorem kummerPolynomial_irreducible_of_simple_root
    {m : ℕ} (hm : 0 < m) {f : Polynomial F} {a : F}
    (ha : f.rootMultiplicity a = 1) : Irreducible (kummerPolynomial m f) := by
  have hf : f ≠ 0 := by
    intro h
    simp [h] at ha
  let P : Ideal (Polynomial F) := Ideal.span {X - C a}
  have hP : P.IsPrime :=
    (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).mpr (prime_X_sub_C a)
  have hmonic := kummerPolynomial_monic hm f
  have hdeg : (kummerPolynomial m f).natDegree = m := natDegree_X_pow_sub_C
  have hdiv : X - C a ∣ f := by
    simpa using (le_rootMultiplicity_iff hf).mp (show 1 ≤ f.rootMultiplicity a by omega)
  have hnotdiv : ¬ (X - C a) ^ 2 ∣ f := by
    rw [← le_rootMultiplicity_iff hf, ha]
    omega
  have he : (kummerPolynomial m f).IsEisensteinAt P := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hmonic.leadingCoeff]
      intro hmem
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hmem isUnit_one)
    · intro n hn
      rw [hdeg] at hn
      change (X ^ m - C f).coeff n ∈ P
      rw [coeff_sub, coeff_X_pow, coeff_C]
      have hnm : n ≠ m := Nat.ne_of_lt hn
      simp only [hnm, if_false, zero_sub]
      by_cases hn0 : n = 0
      · simp only [hn0, ite_true]
        exact Ideal.mem_span_singleton.mpr (dvd_neg.mpr hdiv)
      · simp only [hn0, if_false, neg_zero]
        exact P.zero_mem
    · change (X ^ m - C f).coeff 0 ∉ P ^ 2
      rw [coeff_sub, coeff_X_pow, coeff_C]
      simp only [Ne.symm (Nat.ne_of_gt hm), if_false, if_true,
        zero_sub]
      simpa only [P, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg] using hnotdiv
  exact he.irreducible hP hmonic.isPrimitive (by omega)

theorem kummerAbsolutelyIrreducible_of_simple_root
    {m : ℕ} (hm : 0 < m) {f : Polynomial F} {a : F}
    (ha : f.rootMultiplicity a = 1) : KummerAbsolutelyIrreducible m f := by
  apply kummerPolynomial_irreducible_of_simple_root hm
    (a := algebraMap F (AlgebraicClosure F) a)
  rw [← eq_rootMultiplicity_map (algebraMap F (AlgebraicClosure F)).injective a]
  exact ha

theorem rootMultiplicity_prod_distinct_linear
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (roots : ι → F)
    (hinj : Set.InjOn roots s) {j : ι} (hj : j ∈ s) :
    (∏ i ∈ s, (X - C (roots i))).rootMultiplicity (roots j) = 1 := by
  classical
  have hrest : (∏ i ∈ s.erase j, (X - C (roots i))).eval (roots j) ≠ 0 := by
    rw [Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    intro heq
    exact (Finset.mem_erase.mp hi).1 (hinj (Finset.mem_erase.mp hi).2 hj heq.symm)
  have hrest0 : (∏ i ∈ s.erase j, (X - C (roots i))) ≠ 0 := by
    intro hz
    simp [hz] at hrest
  rw [← Finset.prod_erase_mul s (fun i => X - C (roots i)) hj,
    rootMultiplicity_mul (mul_ne_zero hrest0 (X_sub_C_ne_zero _)),
    rootMultiplicity_eq_zero hrest, rootMultiplicity_X_sub_C_self, zero_add]

end LN97
end

section
namespace LN97

open Polynomial IntermediateField

variable {F : Type*} [Field F]

end LN97
end

section
namespace LN97

open scoped BigOperators Classical
open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

end LN97
end

section
namespace LN97

open scoped BigOperators Classical
open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

end LN97
end

section
namespace LN97

open scoped BigOperators Classical

end LN97
end

section
namespace LN97

open scoped BigOperators

private theorem le_of_powers_bounded {a B K : ℝ} (hB : 0 < B)
    (h : ∀ n : ℕ, 0 < n → a ^ n ≤ K * B ^ n) : a ≤ B := by
  by_contra! hab
  have hratio : 1 < a / B := (lt_div_iff₀ hB).mpr (by simpa using hab)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max K 1) hratio
  have hn0 : 0 < n := by
    by_contra! hn0
    have : n = 0 := Nat.eq_zero_of_le_zero hn0
    simp only [this, pow_zero] at hn
    exact (not_lt_of_ge (le_max_right K 1)) hn
  have hb := (div_le_iff₀ (pow_pos hB n)).mpr (h n hn0)
  rw [← div_pow] at hb
  exact (not_lt_of_ge (hb.trans (le_max_left K 1))) hn

theorem ln97_6_55 {ι : Type*} [Fintype ι] (omega : ι → ℂ)
    {B C : ℝ} (hB : 0 < B)
    (hbound : ∀ s : ℕ, 0 < s → ‖∑ i, omega i ^ s‖ ≤ C * B ^ s)
    (j : ι) : ‖omega j‖ ≤ B := by
  classical
  let values : Finset ℂ := Finset.univ.image omega
  let p : Polynomial ℂ := Lagrange.basis values id (omega j)
  let fiber : Finset ι := Finset.univ.filter (fun i => omega i = omega j)
  have hfiber : 1 ≤ (fiber.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr
      (show fiber.Nonempty from ⟨j, by simp [fiber]⟩))
  have heval (i : ι) : p.eval (omega i) = if omega i = omega j then 1 else 0 := by
    have hi : omega i ∈ values := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    split_ifs with hij
    · rw [hij]
      exact Lagrange.eval_basis_self (fun _ _ _ _ h => h)
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    · exact Lagrange.eval_basis_of_ne (v := id) (Ne.symm hij) hi
  have hisolate (s : ℕ) :
      ∑ i, omega i ^ s * p.eval (omega i) = (fiber.card : ℂ) * omega j ^ s := by
    simp_rw [heval]
    calc
      ∑ i, omega i ^ s * (if omega i = omega j then 1 else 0) =
          ∑ i ∈ fiber, omega j ^ s := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs with hij <;> simp [hij]
      _ = _ := by simp
  have hshift (s : ℕ) :
      ∑ i, omega i ^ s * p.eval (omega i) =
        ∑ k ∈ p.support, p.coeff k * ∑ i, omega i ^ (s + k) := by
    simp_rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
    ring
  let K : ℝ := ∑ k ∈ p.support, ‖p.coeff k‖ * C * B ^ k
  apply le_of_powers_bounded hB (K := K)
  intro s hs
  calc
    ‖omega j‖ ^ s ≤ (fiber.card : ℝ) * ‖omega j‖ ^ s := by
      nlinarith [pow_nonneg (norm_nonneg (omega j)) s]
    _ = ‖∑ i, omega i ^ s * p.eval (omega i)‖ := by
      rw [hisolate, norm_mul, norm_pow, Complex.norm_natCast]
    _ = ‖∑ k ∈ p.support, p.coeff k * ∑ i, omega i ^ (s + k)‖ := by rw [hshift]
    _ ≤ ∑ k ∈ p.support, ‖p.coeff k * ∑ i, omega i ^ (s + k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ p.support, ‖p.coeff k‖ * (C * B ^ (s + k)) := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound (s + k) (by omega)) (norm_nonneg _)
    _ = K * B ^ s := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_add]
      ring

end LN97
end

section

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def HasSplitQuadraticWeilBound (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∀ (r : ℕ) (roots : Fin r → F),
    0 < r →
    Function.Injective roots →
    ‖∑ x : F,
        ((quadraticChar F
          (∏ i : Fin r, (x - roots i)) : ℤ) : ℂ)‖
      ≤ (r - 1 : ℕ) * Real.sqrt (Fintype.card F : ℝ)

end

section

namespace LN97

open scoped BigOperators Classical
open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem sqrt_nat_pow (q s : ℕ) :
    Real.sqrt ((q : ℝ) ^ s) = Real.sqrt (q : ℝ) ^ s := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]


end LN97
end

section

open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

end

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem quadraticChar_linear_shift_sum (hodd : ringChar F ≠ 2) (a : F) :
    ∑ x : F, (quadraticChar F) (x - a) = 0 := by
  calc
    ∑ x : F, (quadraticChar F) (x - a) = ∑ x : F, (quadraticChar F) x := by
      simpa using (Equiv.subRight a).sum_comp (fun x : F => (quadraticChar F) x)
    _ = 0 := quadraticChar_sum_zero hodd

theorem quadraticChar_jacobi_self (hodd : ringChar F ≠ 2) :
    jacobiSum (quadraticChar F) (quadraticChar F) = -(quadraticChar F) (-1) := by
  have h := jacobiSum_nontrivial_inv (quadraticChar_ne_one hodd)
  rw [(quadraticChar_isQuadratic F).inv] at h
  exact h

theorem quadraticChar_y_mul_y_sub_one_sum (hodd : ringChar F ≠ 2) :
    ∑ y : F, (quadraticChar F) (y * (y - 1)) = -1 := by
  have hJ : jacobiSum (quadraticChar F) (quadraticChar F) = -(quadraticChar F) (-1) := quadraticChar_jacobi_self hodd
  have hneg_sq : (quadraticChar F) (-1 : F) ^ 2 = 1 := by
    exact quadraticChar_sq_one (by simp)
  calc
    ∑ y : F, (quadraticChar F) (y * (y - 1))
        = ∑ y : F, (quadraticChar F) y * (quadraticChar F) (y - 1) := by
            apply Finset.sum_congr rfl
            intro y hy
            rw [map_mul]
    _ = (quadraticChar F) (-1 : F) * ∑ y : F, (quadraticChar F) y * (quadraticChar F) (1 - y) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y hy
          have hsub : y - 1 = (-1 : F) * (1 - y) := by ring
          rw [hsub, map_mul]
          ring
    _ = (quadraticChar F) (-1 : F) * jacobiSum (quadraticChar F) (quadraticChar F) := by
          rfl
    _ = -1 := by
          rw [hJ]
          calc
            (quadraticChar F) (-1 : F) * -(quadraticChar F) (-1 : F) = -((quadraticChar F) (-1 : F) ^ 2) := by ring
            _ = -1 := by rw [hneg_sq]

theorem quadraticChar_two_root_sum (hodd : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ x : F, (quadraticChar F) ((x - a) * (x - b)) = -1 := by
  let d : F := b - a
  have hd : d ≠ 0 := by
    dsimp [d]
    exact sub_ne_zero.mpr (Ne.symm hab)
  let e : F ≃ F := (Equiv.mulLeft₀ d hd).trans (Equiv.addLeft a)
  have he_apply (y : F) : e y = a + d * y := by
    simp [e]
  have hsq : (quadraticChar F) (d ^ 2) = 1 := quadraticChar_sq_one' hd
  calc
    ∑ x : F, (quadraticChar F) ((x - a) * (x - b))
        = ∑ y : F, (quadraticChar F) ((e y - a) * (e y - b)) := by
            simpa using ((e.sum_comp (fun x : F => (quadraticChar F) ((x - a) * (x - b)))).symm)
    _ = ∑ y : F, (quadraticChar F) (y * (y - 1)) := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [he_apply]
          have hprod :
              (a + d * y - a) * (a + d * y - b) = d ^ 2 * (y * (y - 1)) := by
            dsimp [d]
            ring
          rw [hprod, map_mul, hsq]
          simp
    _ = -1 := quadraticChar_y_mul_y_sub_one_sum hodd

end

section

def HasCenterZeroCubicWeilBound
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  |((∑ x : F,
      (quadraticChar F) ((x - 1) * x * (x + 1)) : ℤ) : ℝ)|
    ≤ 2 * Real.sqrt (Fintype.card F : ℝ)

end

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def centerZeroWeight (x : F) : ℤ :=
  (1 + (quadraticChar F) (x - 1)) * (1 + (quadraticChar F) x) * (1 + (quadraticChar F) (x + 1))

theorem centerZeroWeight_expand (x : F) :
    centerZeroWeight x =
      1 + (quadraticChar F) (x - 1) + (quadraticChar F) x + (quadraticChar F) (x + 1) +
      (quadraticChar F) ((x - 1) * x) +
      (quadraticChar F) ((x - 1) * (x + 1)) +
      (quadraticChar F) (x * (x + 1)) +
      (quadraticChar F) ((x - 1) * x * (x + 1)) := by
  simp only [centerZeroWeight, map_mul]
  ring

theorem centerZeroWeight_sum_identity (hodd : ringChar F ≠ 2) :
    ∑ x : F, centerZeroWeight x =
      (Fintype.card F : ℤ) - 3 +
        ∑ x : F, (quadraticChar F) ((x - 1) * x * (x + 1)) := by
  have hlin1 : ∑ x : F, (quadraticChar F) (x - 1) = 0 :=
    quadraticChar_linear_shift_sum hodd 1
  have hlin0 : ∑ x : F, (quadraticChar F) x = 0 := quadraticChar_sum_zero hodd
  have hlinm1 : ∑ x : F, (quadraticChar F) (x + 1) = 0 := by
    simpa [sub_neg_eq_add] using quadraticChar_linear_shift_sum (F := F) hodd (-1)

  have hq10 : ∑ x : F, (quadraticChar F) ((x - 1) * x) = -1 := by
    simpa using quadraticChar_two_root_sum (F := F) hodd (a := (1 : F)) (b := 0) one_ne_zero

  have h1m1 : (1 : F) ≠ -1 := by
    exact Ne.symm (Ring.neg_one_ne_one_of_char_ne_two hodd)
  have hq1m1 : ∑ x : F, (quadraticChar F) ((x - 1) * (x + 1)) = -1 := by
    simpa [sub_neg_eq_add] using
      quadraticChar_two_root_sum (F := F) hodd (a := (1 : F)) (b := (-1 : F)) h1m1

  have hq0m1 : ∑ x : F, (quadraticChar F) (x * (x + 1)) = -1 := by
    have h0m1 : (0 : F) ≠ -1 := by simp
    simpa [sub_neg_eq_add] using
      quadraticChar_two_root_sum (F := F) hodd (a := (0 : F)) (b := (-1 : F)) h0m1

  calc
    ∑ x : F, centerZeroWeight x
        = ∑ x : F,
            (1 + (quadraticChar F) (x - 1) + (quadraticChar F) x + (quadraticChar F) (x + 1) +
              (quadraticChar F) ((x - 1) * x) +
              (quadraticChar F) ((x - 1) * (x + 1)) +
              (quadraticChar F) (x * (x + 1)) +
              (quadraticChar F) ((x - 1) * x * (x + 1))) := by
            apply Finset.sum_congr rfl
            intro x hx
            exact centerZeroWeight_expand x
    _ = (Fintype.card F : ℤ) - 3 +
          ∑ x : F, (quadraticChar F) ((x - 1) * x * (x + 1)) := by
          simp only [Finset.sum_add_distrib]
          rw [hlin1, hlin0, hlinm1, hq10, hq1m1, hq0m1]
          have hconst : (∑ _x : F, (1 : ℤ)) = (Fintype.card F : ℤ) := by
            simp
          rw [hconst]
          ring

theorem centerZeroWeight_sum_lower_bound
    (hodd : ringChar F ≠ 2)
    (hWeil : HasCenterZeroCubicWeilBound F) :
    (Fintype.card F : ℝ) - 3 - 2 * Real.sqrt (Fintype.card F : ℝ)
      ≤ ((∑ x : F, centerZeroWeight x : ℤ) : ℝ) := by
  have hidR :
      ((∑ x : F, centerZeroWeight x : ℤ) : ℝ) =
        (Fintype.card F : ℝ) - 3 +
          ((∑ x : F, (quadraticChar F) ((x - 1) * x * (x + 1)) : ℤ) : ℝ) := by
    norm_cast
    exact centerZeroWeight_sum_identity (F := F) hodd
  have hTlower :
      -(2 * Real.sqrt (Fintype.card F : ℝ)) ≤
        ((∑ x : F, (quadraticChar F) ((x - 1) * x * (x + 1)) : ℤ) : ℝ) :=
    (abs_le.mp hWeil).1
  rw [hidR]
  calc
    (Fintype.card F : ℝ) - 3 - 2 * Real.sqrt (Fintype.card F : ℝ)
        = ((Fintype.card F : ℝ) - 3) +
            (-(2 * Real.sqrt (Fintype.card F : ℝ))) := by ring
    _ ≤ ((Fintype.card F : ℝ) - 3) +
          ((∑ x : F, (quadraticChar F) ((x - 1) * x * (x + 1)) : ℤ) : ℝ) := by
      linarith

theorem centerZeroWeight_sum_gt_56
    (hodd : ringChar F ≠ 2)
    (hWeil : HasCenterZeroCubicWeilBound F)
    (hq : 77 ≤ Fintype.card F) :
    56 < ((∑ x : F, centerZeroWeight x : ℤ) : ℝ) := by
  have hnum := centerZero_numeric_bound hq
  have hlower := centerZeroWeight_sum_lower_bound (F := F) hodd hWeil
  linarith

end

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in

theorem isNthPower_two_iff_isSquare (x : F) :
    IsNthPower 2 x ↔ IsSquare x := by
  constructor
  · rintro ⟨y, hy⟩
    rw [← hy]
    exact IsSquare.sq y
  · intro hx
    rcases hx.exists_sq with ⟨y, hy⟩
    exact ⟨y, hy.symm⟩

theorem centerZeroWeight_ne_zero_forces_char_one
    (x : F)
    (hxm1 : x ≠ 1)
    (hx0 : x ≠ 0)
    (hxp1 : x ≠ -1)
    (hw : centerZeroWeight x ≠ 0) :
    (quadraticChar F) (x - 1) = 1 ∧ (quadraticChar F) x = 1 ∧ (quadraticChar F) (x + 1) = 1 := by
  have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hxm1
  have hadd : x + 1 ≠ 0 := by
    intro h
    apply hxp1
    linear_combination h

  have hf1 : 1 + (quadraticChar F) (x - 1) ≠ 0 := by
    intro hz
    apply hw
    change (1 + (quadraticChar F) (x - 1)) * (1 + (quadraticChar F) x) * (1 + (quadraticChar F) (x + 1)) = 0
    rw [hz]
    simp
  have hf2 : 1 + (quadraticChar F) x ≠ 0 := by
    intro hz
    apply hw
    change (1 + (quadraticChar F) (x - 1)) * (1 + (quadraticChar F) x) * (1 + (quadraticChar F) (x + 1)) = 0
    rw [hz]
    simp
  have hf3 : 1 + (quadraticChar F) (x + 1) ≠ 0 := by
    intro hz
    apply hw
    change (1 + (quadraticChar F) (x - 1)) * (1 + (quadraticChar F) x) * (1 + (quadraticChar F) (x + 1)) = 0
    rw [hz]
    simp

  have hc1 : (quadraticChar F) (x - 1) = 1 := by
    rcases quadraticChar_dichotomy hsub with h | h
    · exact h
    · exfalso
      apply hf1
      simp [h]
  have hc2 : (quadraticChar F) x = 1 := by
    rcases quadraticChar_dichotomy hx0 with h | h
    · exact h
    · exfalso
      apply hf2
      simp [h]
  have hc3 : (quadraticChar F) (x + 1) = 1 := by
    rcases quadraticChar_dichotomy hadd with h | h
    · exact h
    · exfalso
      apply hf3
      simp [h]
  exact ⟨hc1, hc2, hc3⟩

theorem centerZeroWeight_ne_zero_forces_squares
    (x : F)
    (hxm1 : x ≠ 1)
    (hx0 : x ≠ 0)
    (hxp1 : x ≠ -1)
    (hw : centerZeroWeight x ≠ 0) :
    IsSquare (x - 1) ∧ IsSquare x ∧ IsSquare (x + 1) := by
  obtain ⟨hc1, hc2, hc3⟩ :=
    centerZeroWeight_ne_zero_forces_char_one (F := F) x hxm1 hx0 hxp1 hw
  have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hxm1
  have hadd : x + 1 ≠ 0 := by
    intro h
    apply hxp1
    linear_combination h
  exact ⟨
    (quadraticChar_one_iff_isSquare hsub).mp hc1,
    (quadraticChar_one_iff_isSquare hx0).mp hc2,
    (quadraticChar_one_iff_isSquare hadd).mp hc3
  ⟩

omit [Fintype F] [DecidableEq F] in

theorem centerZero_all_entries_are_squares
    (x : F)
    (hneg : IsSquare (-1 : F))
    (hxm : IsSquare (x - 1))
    (hx : IsSquare x)
    (hxp : IsSquare (x + 1)) :
    ∀ k : Fin 9, IsNthPower 2 ((Square3.centerZero x).entries k) := by
  have hnegx : IsSquare (-x) := by
    simpa using hneg.mul hx
  have hnegxm : IsSquare (1 - x) := by
    simpa [neg_sub] using hneg.mul hxm
  have hnegxp : IsSquare (-x - 1) := by
    have heq : (-1 : F) * (x + 1) = -x - 1 := by
      ring
    rw [← heq]
    exact hneg.mul hxp

  intro k
  fin_cases k <;>
    simp [Square3.entries, isNthPower_two_iff_isSquare,
      hnegx, hnegxm, hnegxp, hneg, hxm, hx, hxp]

end

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def centerZeroBadValues : Finset F :=
  [(-2 : F), (-1 : F), (-1 : F) / 2, 0, (1 : F) / 2, 1, 2].toFinset

omit [Fintype F] in
@[simp] theorem mem_centerZeroBadValues (x : F) :
    x ∈ (centerZeroBadValues : Finset F) ↔
      x = -2 ∨ x = -1 ∨ x = (-1 : F) / 2 ∨ x = 0 ∨
      x = (1 : F) / 2 ∨ x = 1 ∨ x = 2 := by
  simp [centerZeroBadValues]

omit [Fintype F] in

theorem centerZeroBadValues_card_le :
    (centerZeroBadValues : Finset F).card ≤ 7 := by
  simpa [centerZeroBadValues] using
    (List.toFinset_card_le
      [(-2 : F), (-1 : F), (-1 : F) / 2, 0, (1 : F) / 2, 1, 2])

omit [Fintype F] [DecidableEq F] in

private theorem two_ne_zero_of_ringChar_ne_two
    (hodd : ringChar F ≠ 2) : (2 : F) ≠ 0 := by
  intro htwo
  apply Ring.neg_one_ne_one_of_char_ne_two hodd
  calc
    (-1 : F) = 1 - 2 := by ring
    _ = 1 := by rw [htwo]; ring

omit [Fintype F] in

theorem centerZero_pairwiseDistinct_of_not_mem_bad
    (hodd : ringChar F ≠ 2)
    {x : F}
    (hxgood : x ∉ (centerZeroBadValues : Finset F)) :
    (Square3.centerZero x).PairwiseDistinct := by
  have htwo : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two (F := F) hodd
  have hnegone : (-1 : F) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hodd
  have hgood :
      x ≠ -2 ∧ x ≠ -1 ∧ x ≠ (-1 : F) / 2 ∧ x ≠ 0 ∧
      x ≠ (1 : F) / 2 ∧ x ≠ 1 ∧ x ≠ 2 := by
    simpa [mem_centerZeroBadValues] using hxgood
  rcases hgood with ⟨hneg2, hneg1, hnegHalf, hzero, hhalf, hone, htwoVal⟩

  have eq_neg_half_of_two_mul_eq_neg_one {y : F}
      (h : (2 : F) * y = -1) : y = (-1 : F) / 2 := by
    apply (eq_div_iff htwo).2
    linear_combination h

  have eq_half_of_two_mul_eq_one {y : F}
      (h : (2 : F) * y = 1) : y = (1 : F) / 2 := by
    apply (eq_div_iff htwo).2
    linear_combination h

  have eq_zero_of_two_mul_eq_zero {y : F}
      (h : (2 : F) * y = 0) : y = 0 := by
    exact (mul_eq_zero.mp h).resolve_left htwo

  have eq_neg_one_of_two_mul_eq_neg_two {y : F}
      (h : (2 : F) * y = -2) : y = -1 := by
    apply mul_left_cancel₀ htwo
    linear_combination h

  have eq_one_of_two_mul_eq_two {y : F}
      (h : (2 : F) * y = 2) : y = 1 := by
    apply mul_left_cancel₀ htwo
    linear_combination h

  
  
  

  have h01 : x ≠ -x - 1 := by
    intro h
    apply hnegHalf
    apply eq_neg_half_of_two_mul_eq_neg_one
    linear_combination h
  have h02 : x ≠ (1 : F) := hone
  have h03 : x ≠ 1 - x := by
    intro h
    apply hhalf
    apply eq_half_of_two_mul_eq_one
    linear_combination h
  have h04 : x ≠ 0 := hzero
  have h05 : x ≠ x - 1 := by
    intro h
    apply (one_ne_zero : (1 : F) ≠ 0)
    linear_combination h
  have h06 : x ≠ -1 := hneg1
  have h07 : x ≠ x + 1 := by
    intro h
    apply (one_ne_zero : (1 : F) ≠ 0)
    linear_combination (-1) * h
  have h08 : x ≠ -x := by
    intro h
    apply hzero
    apply eq_zero_of_two_mul_eq_zero
    linear_combination h

  have h12 : -x - 1 ≠ (1 : F) := by
    intro h
    apply hneg2
    linear_combination (-1) * h
  have h13 : -x - 1 ≠ 1 - x := by
    intro h
    apply htwo
    linear_combination (-1) * h
  have h14 : -x - 1 ≠ 0 := by
    intro h
    apply hneg1
    linear_combination (-1) * h
  have h15 : -x - 1 ≠ x - 1 := by
    intro h
    apply hzero
    apply eq_zero_of_two_mul_eq_zero
    linear_combination (-1) * h
  have h16 : -x - 1 ≠ -1 := by
    intro h
    apply hzero
    linear_combination (-1) * h
  have h17 : -x - 1 ≠ x + 1 := by
    intro h
    apply hneg1
    apply eq_neg_one_of_two_mul_eq_neg_two
    linear_combination (-1) * h
  have h18 : -x - 1 ≠ -x := by
    intro h
    apply (one_ne_zero : (1 : F) ≠ 0)
    linear_combination (-1) * h

  have h23 : (1 : F) ≠ 1 - x := by
    intro h
    apply hzero
    linear_combination h
  have h24 : (1 : F) ≠ 0 := one_ne_zero
  have h25 : (1 : F) ≠ x - 1 := by
    intro h
    apply htwoVal
    linear_combination (-1) * h
  have h26 : (1 : F) ≠ -1 := Ne.symm hnegone
  have h27 : (1 : F) ≠ x + 1 := by
    intro h
    apply hzero
    linear_combination (-1) * h
  have h28 : (1 : F) ≠ -x := by
    intro h
    apply hneg1
    linear_combination h

  have h34 : 1 - x ≠ (0 : F) := by
    intro h
    apply hone
    linear_combination (-1) * h
  have h35 : 1 - x ≠ x - 1 := by
    intro h
    apply hone
    apply eq_one_of_two_mul_eq_two
    linear_combination (-1) * h
  have h36 : 1 - x ≠ (-1 : F) := by
    intro h
    apply htwoVal
    linear_combination (-1) * h
  have h37 : 1 - x ≠ x + 1 := by
    intro h
    apply hzero
    apply eq_zero_of_two_mul_eq_zero
    linear_combination (-1) * h
  have h38 : 1 - x ≠ -x := by
    intro h
    apply (one_ne_zero : (1 : F) ≠ 0)
    linear_combination h

  have h45 : (0 : F) ≠ x - 1 := by
    intro h
    apply hone
    linear_combination (-1) * h
  have h46 : (0 : F) ≠ -1 := by
    intro h
    apply (one_ne_zero : (1 : F) ≠ 0)
    linear_combination h
  have h47 : (0 : F) ≠ x + 1 := by
    intro h
    apply hneg1
    linear_combination (-1) * h
  have h48 : (0 : F) ≠ -x := by
    intro h
    apply hzero
    linear_combination h

  have h56 : x - 1 ≠ (-1 : F) := by
    intro h
    apply hzero
    linear_combination h
  have h57 : x - 1 ≠ x + 1 := by
    intro h
    apply htwo
    linear_combination (-1) * h
  have h58 : x - 1 ≠ -x := by
    intro h
    apply hhalf
    apply eq_half_of_two_mul_eq_one
    linear_combination h

  have h67 : (-1 : F) ≠ x + 1 := by
    intro h
    apply hneg2
    linear_combination (-1) * h
  have h68 : (-1 : F) ≠ -x := by
    intro h
    apply hone
    linear_combination h

  have h78 : x + 1 ≠ -x := by
    intro h
    apply hnegHalf
    apply eq_neg_half_of_two_mul_eq_neg_one
    linear_combination h

  
  
  let L : List F :=
    [x, -x - 1, 1, 1 - x, 0, x - 1, -1, x + 1, -x]

  have hLnodup : L.Nodup := by
    dsimp [L]
    simp [h01, h02, h03, h04, h05, h06, h07, h08,
      h12, h13, h14, h15, h16, h17, h18,
      h23, h24, h25, h26, h27, h28,
      h34, h35, h36, h37, h38,
      h45, h46, h47, h48,
      h56, h57, h58, h67, h68, h78]

  have hentries :
      (Square3.centerZero x).entries = L.get := by
    funext i
    fin_cases i <;> simp [Square3.entries, L]

  change Function.Injective (Square3.centerZero x).entries
  rw [hentries]
  exact hLnodup.injective_get

theorem one_add_quadraticChar_cases (y : F) :
    1 + (quadraticChar F) y = 0 ∨ 1 + (quadraticChar F) y = 1 ∨ 1 + (quadraticChar F) y = 2 := by
  by_cases hy : y = 0
  · subst y
    simp
  · rcases quadraticChar_dichotomy hy with h | h
    · right
      right
      simp [h]
    · left
      simp [h]

theorem centerZeroWeight_bounds (x : F) :
    0 ≤ centerZeroWeight x ∧ centerZeroWeight x ≤ 8 := by
  rcases one_add_quadraticChar_cases (F := F) (x - 1) with h1 | h1 | h1 <;>
  rcases one_add_quadraticChar_cases (F := F) x with h2 | h2 | h2 <;>
  rcases one_add_quadraticChar_cases (F := F) (x + 1) with h3 | h3 | h3 <;>
  change 0 ≤ (1 + (quadraticChar F) (x - 1)) * (1 + (quadraticChar F) x) * (1 + (quadraticChar F) (x + 1)) ∧
    (1 + (quadraticChar F) (x - 1)) * (1 + (quadraticChar F) x) * (1 + (quadraticChar F) (x + 1)) ≤ 8 <;>
  rw [h1, h2, h3] <;> norm_num

theorem exists_good_centerZero_parameter_of_sum_gt_56
    (hsum : 56 < ((∑ x : F, centerZeroWeight x : ℤ) : ℝ)) :
    ∃ x : F, x ∉ (centerZeroBadValues : Finset F) ∧ centerZeroWeight x ≠ 0 := by
  by_contra h
  push Not at h
  have hout : ∀ x : F, x ∉ (centerZeroBadValues : Finset F) → centerZeroWeight x = 0 := by
    intro x hx
    exact h x hx

  have hsum_eq :
      ∑ x : F, centerZeroWeight x =
        ∑ x ∈ (centerZeroBadValues : Finset F), centerZeroWeight x := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x hxuniv hxnot
    exact hout x hxnot

  have hbad_sum :
      (∑ x ∈ (centerZeroBadValues : Finset F), centerZeroWeight x) ≤
        (centerZeroBadValues : Finset F).card • (8 : ℤ) := by
    exact Finset.sum_le_card_nsmul _ _ _
      (fun x hx => (centerZeroWeight_bounds (F := F) x).2)

  have hcard := centerZeroBadValues_card_le (F := F)
  have hcardZ : ((centerZeroBadValues : Finset F).card : ℤ) ≤ 7 := by
    exact_mod_cast hcard
  have hbad_sum' :
      (∑ x ∈ (centerZeroBadValues : Finset F), centerZeroWeight x) ≤ 56 := by
    have hbad_sum_cast :
        (∑ x ∈ (centerZeroBadValues : Finset F), centerZeroWeight x) ≤
          ((centerZeroBadValues : Finset F).card : ℤ) * 8 := by
      simpa [nsmul_eq_mul] using hbad_sum
    nlinarith
  have htotalZ : (∑ x : F, centerZeroWeight x) ≤ 56 := by
    rw [hsum_eq]
    exact hbad_sum'
  have htotalR : ((∑ x : F, centerZeroWeight x : ℤ) : ℝ) ≤ 56 := by
    exact_mod_cast htotalZ
  linarith

theorem exists_centerZero_magic_of_squares_of_card_ge_77
    (hodd : ringChar F ≠ 2)
    (hneg : IsSquare (-1 : F))
    (hWeil : HasCenterZeroCubicWeilBound F)
    (hq : 77 ≤ Fintype.card F) :
    ∃ M : Square3 F, IsMagicOfPowers 2 M := by
  have hsum := centerZeroWeight_sum_gt_56 (F := F) hodd hWeil hq
  obtain ⟨x, hxgood, hw⟩ :=
    exists_good_centerZero_parameter_of_sum_gt_56 (F := F) hsum

  have hdistinct : (Square3.centerZero x).PairwiseDistinct :=
    centerZero_pairwiseDistinct_of_not_mem_bad (F := F) hodd hxgood

  have hgood :
      x ≠ -2 ∧ x ≠ -1 ∧ x ≠ (-1 : F) / 2 ∧ x ≠ 0 ∧
      x ≠ (1 : F) / 2 ∧ x ≠ 1 ∧ x ≠ 2 := by
    simpa [mem_centerZeroBadValues] using hxgood
  rcases hgood with ⟨_, hxneg1, _, hx0, _, hx1, _⟩

  obtain ⟨hxm, hx, hxp⟩ :=
    centerZeroWeight_ne_zero_forces_squares (F := F) x hx1 hx0 hxneg1 hw
  have hpowers := centerZero_all_entries_are_squares (F := F) x hneg hxm hx hxp

  refine ⟨Square3.centerZero x, ?_, hdistinct, hpowers⟩
  exact Square3.centerZero_isMagic x

theorem exists_centerZero_magic_of_squares_of_card_mod_four_one
    (hodd : ringChar F ≠ 2)
    (hWeil : HasCenterZeroCubicWeilBound F)
    (hq : 77 ≤ Fintype.card F)
    (hqmod : Fintype.card F % 4 = 1) :
    ∃ M : Square3 F, IsMagicOfPowers 2 M := by
  have hneg : IsSquare (-1 : F) := by
    apply (neg_one_isSquare_iff_card_mod_four_ne_three (F := F)).2
    omega
  exact exists_centerZero_magic_of_squares_of_card_ge_77
    (F := F) hodd hneg hWeil hq

end

section

open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]



end

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in

theorem IsNthPower.mul {n : ℕ} {a b : F}
    (ha : IsNthPower n a) (hb : IsNthPower n b) : IsNthPower n (a * b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x * y, mul_pow x y n⟩



end

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem isNthPower_iff_pow_card_sub_one_div_eq_one {n : ℕ} (hn : 0 < n)
    {x : F} (hx : x ≠ 0) :
    IsNthPower n x ↔ x ^ ((Fintype.card F - 1) / powerIndex n (Fintype.card F)) = 1 := by
  let q := Fintype.card F
  let d := powerIndex n q
  let c := (q - 1) / d
  have hd : 0 < d := powerIndex_pos hn
  have hq : 0 < q - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hdvd : d ∣ q - 1 := Nat.gcd_dvd_right n (q - 1)
  have hc : 0 < c := Nat.div_pos (Nat.le_of_dvd hq hdvd) hd
  have hmul : d * c = q - 1 := Nat.mul_div_cancel' hdvd
  obtain ⟨chi, hchi⟩ := MulChar.exists_mulChar_orderOf F hdvd
    (Complex.isPrimitiveRoot_exp d hd.ne')
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hgorder : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units]
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff (Units.mk0 x hx) g).mp
    (mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 x hx)))
  have hxg : (g : F) ^ k = x := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using
      congrArg (fun u : Fˣ => (u : F)) hk
  let ev : MulChar F ℂ →* ℂ :=
    { toFun := fun tau => tau (g : F)
      map_one' := MulChar.one_apply_coe g
      map_mul' := fun _ _ => rfl }
  have hevinj : Function.Injective ev := fun tau psi he => (MulChar.eq_iff hg tau psi).mpr he
  have horder : orderOf (chi (g : F)) = d :=
    (orderOf_injective ev hevinj chi).trans hchi
  have hleft : IsNthPower n x ↔ d ∣ k := by
    rw [← mulChar_eq_one_iff_nthPower hn chi hchi hx,
      ← hxg, map_pow, ← orderOf_dvd_iff_pow_eq_one, horder]
  have hright : x ^ c = 1 ↔ g ^ (k * c) = 1 := by
    constructor
    · intro h
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_one, pow_mul, hxg] using h
    · intro h
      have hh := congrArg (fun u : Fˣ => (u : F)) h
      simpa only [Units.val_pow_eq_pow_val, Units.val_one, pow_mul, hxg] using hh
  change IsNthPower n x ↔ x ^ c = 1
  rw [hleft, hright, ← orderOf_dvd_iff_pow_eq_one, hgorder, ← hmul]
  exact (Nat.mul_dvd_mul_iff_right hc).symm

theorem isNthPower_iff_zero_or_pow_eq_one {n : ℕ} (hn : 0 < n) (x : F) :
    IsNthPower n x ↔ x = 0 ∨
      x ^ ((Fintype.card F - 1) / powerIndex n (Fintype.card F)) = 1 := by
  by_cases hx : x = 0
  · subst x
    exact iff_of_true ⟨0, zero_pow hn.ne'⟩ (Or.inl rfl)
  · simp only [hx, false_or]
    exact isNthPower_iff_pow_card_sub_one_div_eq_one hn hx

end

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in

theorem IsNthPower.inv {n : ℕ} {a : F} (ha : IsNthPower n a) :
    IsNthPower n a⁻¹ := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨x⁻¹, inv_pow x n⟩

namespace Square3

def scale (s : F) (M : Square3 F) : Square3 F where
  a := s * M.a
  b := s * M.b
  c := s * M.c
  d := s * M.d
  e := s * M.e
  f := s * M.f
  g := s * M.g
  h := s * M.h
  i := s * M.i

omit [Fintype F] [DecidableEq F] in
@[simp] theorem scale_entries (s : F) (M : Square3 F) (k : Fin 9) :
    (scale s M).entries k = s * M.entries k := by
  fin_cases k <;> rfl

omit [Fintype F] [DecidableEq F] in
theorem scale_isMagic {M : Square3 F} (hM : M.IsMagic) (s : F) :
    (scale s M).IsMagic := by
  rcases hM with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  change s * M.a + s * M.b + s * M.c = s * M.d + s * M.e + s * M.f ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination s * h1
  · change s * M.a + s * M.b + s * M.c = s * M.g + s * M.h + s * M.i
    linear_combination s * h2
  · change s * M.a + s * M.b + s * M.c = s * M.a + s * M.d + s * M.g
    linear_combination s * h3
  · change s * M.a + s * M.b + s * M.c = s * M.b + s * M.e + s * M.h
    linear_combination s * h4
  · change s * M.a + s * M.b + s * M.c = s * M.c + s * M.f + s * M.i
    linear_combination s * h5
  · change s * M.a + s * M.b + s * M.c = s * M.a + s * M.e + s * M.i
    linear_combination s * h6
  · change s * M.a + s * M.b + s * M.c = s * M.c + s * M.e + s * M.g
    linear_combination s * h7

omit [Fintype F] [DecidableEq F] in
theorem scale_isMagicOfPowers {n : ℕ} {M : Square3 F} (hM : IsMagicOfPowers n M)
    {s : F} (hs : s ≠ 0) (hsp : IsNthPower n s) :
    IsMagicOfPowers n (scale s M) := by
  refine ⟨scale_isMagic hM.1 s, ?_, ?_⟩
  · intro i j hij
    apply hM.2.1
    exact mul_left_cancel₀ hs (by simpa only [scale_entries] using hij)
  · intro k
    rw [scale_entries]
    exact hsp.mul (hM.2.2 k)

end Square3

omit [Fintype F] [DecidableEq F] in

theorem exists_magic_of_powers_iff_normalized (n : ℕ) :
    (∃ M : Square3 F, IsMagicOfPowers n M) ↔
      (∃ x : F, IsMagicOfPowers n (Square3.centerZero x)) ∨
      (∃ u v : F, IsMagicOfPowers n (Square3.centerOne u v)) := by
  constructor
  · rintro ⟨M, hM⟩
    by_cases he : M.e = 0
    · left
      have hc : M.c ≠ 0 := by
        intro hc
        have heq : M.entries (2 : Fin 9) = M.entries (4 : Fin 9) := by
          simp [Square3.entries, hc, he]
        have hi := hM.2.1 heq
        exact (by decide : (2 : Fin 9) ≠ 4) hi
      have hp : IsNthPower n M.c := by simpa [Square3.entries] using hM.2.2 (2 : Fin 9)
      let N := Square3.scale M.c⁻¹ M
      have hN : IsMagicOfPowers n N :=
        Square3.scale_isMagicOfPowers hM (inv_ne_zero hc) hp.inv
      have hNe : N.e = 0 := by simp [N, Square3.scale, he]
      have hNc : N.c = 1 := by simp [N, Square3.scale, hc]
      have hform : N = Square3.centerZero N.a := by
        simpa [Square3.centerZero, hNe, hNc] using Square3.universal_form N hN.1
      exact ⟨N.a, hform ▸ hN⟩
    · right
      have hp : IsNthPower n M.e := by simpa [Square3.entries] using hM.2.2 (4 : Fin 9)
      let N := Square3.scale M.e⁻¹ M
      have hN : IsMagicOfPowers n N :=
        Square3.scale_isMagicOfPowers hM (inv_ne_zero he) hp.inv
      have hNe : N.e = 1 := by simp [N, Square3.scale, he]
      have hform : N = Square3.centerOne (N.a - 1) (N.c - 1) := by
        simpa [Square3.centerOne, hNe] using Square3.universal_form N hN.1
      exact ⟨N.a - 1, N.c - 1, hform ▸ hN⟩
  · rintro (⟨x, hx⟩ | ⟨u, v, huv⟩)
    · exact ⟨Square3.centerZero x, hx⟩
    · exact ⟨Square3.centerOne u v, huv⟩

omit [Fintype F] [DecidableEq F] in

theorem isNParker_iff_normalized_fail (n : ℕ) :
    IsNParker F n ↔
      (∀ x : F, ¬ IsMagicOfPowers n (Square3.centerZero x)) ∧
      (∀ u v : F, ¬ IsMagicOfPowers n (Square3.centerOne u v)) := by
  rw [IsNParker, exists_magic_of_powers_iff_normalized]
  simp only [not_or, not_exists]

omit [Fintype F] [DecidableEq F] in

def normalizedPowerConditions (n : ℕ) (M : Square3 F) : Prop :=
  Function.Injective M.entries ∧ ∀ k : Fin 9,
    M.entries k = 0 ∨ M.entries k ^
      ((Fintype.card F - 1) / powerIndex n (Fintype.card F)) = 1

instance (n : ℕ) (M : Square3 F) : Decidable (normalizedPowerConditions n M) :=
  inferInstanceAs (Decidable (Function.Injective M.entries ∧ ∀ k : Fin 9,
    M.entries k = 0 ∨ M.entries k ^
      ((Fintype.card F - 1) / powerIndex n (Fintype.card F)) = 1))

def normalizedPowerSearchSucceeds (n : ℕ) : Bool :=
  decide ((∃ x : F, normalizedPowerConditions n (Square3.centerZero x)) ∨
    (∃ u v : F, normalizedPowerConditions n (Square3.centerOne u v)))

theorem normalizedPowerConditions_iff {n : ℕ} (hn : 0 < n)
    {M : Square3 F} (hM : M.IsMagic) :
    normalizedPowerConditions n M ↔ IsMagicOfPowers n M := by
  simp only [normalizedPowerConditions, IsMagicOfPowers,
    ← isNthPower_iff_zero_or_pow_eq_one hn, hM, true_and, Square3.PairwiseDistinct]

theorem normalizedPowerSearchSucceeds_eq_true_iff {n : ℕ} (hn : 0 < n) :
    normalizedPowerSearchSucceeds (F := F) n = true ↔
      ∃ M : Square3 F, IsMagicOfPowers n M := by
  rw [normalizedPowerSearchSucceeds, decide_eq_true_eq,
    exists_magic_of_powers_iff_normalized]
  simp only [normalizedPowerConditions_iff hn (Square3.centerZero_isMagic _),
    normalizedPowerConditions_iff hn (Square3.centerOne_isMagic _ _)]

theorem isNParker_iff_normalizedPowerSearch_eq_false {n : ℕ} (hn : 0 < n) :
    IsNParker F n ↔ normalizedPowerSearchSucceeds (F := F) n = false := by
  rw [IsNParker, ← normalizedPowerSearchSucceeds_eq_true_iff hn]
  cases normalizedPowerSearchSucceeds (F := F) n <;> decide

end

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def powerEntryTest (n : ℕ) (x : F) : Prop :=
  x = 0 ∨ x ^ ((Fintype.card F - 1) / powerIndex n (Fintype.card F)) = 1

instance (n : ℕ) (x : F) : Decidable (powerEntryTest n x) :=
  inferInstanceAs (Decidable (x = 0 ∨ x ^
    ((Fintype.card F - 1) / powerIndex n (Fintype.card F)) = 1))

def centerOnePowerOffsets (n : ℕ) : Finset F :=
  Finset.univ.filter fun u => powerEntryTest n (1 + u) ∧ powerEntryTest n (1 - u)

theorem centerOne_offsets_of_conditions {n : ℕ} {u v : F}
    (h : normalizedPowerConditions n (Square3.centerOne u v)) :
    u ∈ centerOnePowerOffsets n ∧ v ∈ centerOnePowerOffsets n := by
  have h0 := h.2 (0 : Fin 9)
  have h8 := h.2 (8 : Fin 9)
  have h2 := h.2 (2 : Fin 9)
  have h6 := h.2 (6 : Fin 9)
  constructor
  · rw [centerOnePowerOffsets, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [powerEntryTest, Square3.centerOne,
      Square3.parametrized, Square3.entries] using And.intro h0 h8
  · rw [centerOnePowerOffsets, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [powerEntryTest, Square3.centerOne,
      Square3.parametrized, Square3.entries] using And.intro h2 h6

def prunedPowerSearchSucceeds (n : ℕ) : Bool :=
  decide ((∃ x : F, normalizedPowerConditions n (Square3.centerZero x)) ∨
    (∃ u ∈ centerOnePowerOffsets (F := F) n,
      ∃ v ∈ centerOnePowerOffsets (F := F) n,
        normalizedPowerConditions n (Square3.centerOne u v)))

theorem prunedPowerSearchSucceeds_eq_normalized (n : ℕ) :
    prunedPowerSearchSucceeds (F := F) n = normalizedPowerSearchSucceeds (F := F) n := by
  unfold prunedPowerSearchSucceeds normalizedPowerSearchSucceeds
  congr 1
  apply propext
  constructor
  · rintro (hz | ⟨u, _, v, _, h⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨u, v, h⟩
  · rintro (hz | ⟨u, v, h⟩)
    · exact Or.inl hz
    · have hm := centerOne_offsets_of_conditions h
      exact Or.inr ⟨u, hm.1, v, hm.2, h⟩

theorem isNParker_iff_prunedPowerSearch_eq_false {n : ℕ} (hn : 0 < n) :
    IsNParker F n ↔ prunedPowerSearchSucceeds (F := F) n = false := by
  rw [prunedPowerSearchSucceeds_eq_normalized,
    ← isNParker_iff_normalizedPowerSearch_eq_false hn]

end

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in

theorem isNParker_of_power_index_bound {n : ℕ} (hn : 0 < n)
    (hsmall : (Fintype.card F - 1) / powerIndex n (Fintype.card F) < 8) :
    IsNParker F n := by
  classical
  let c := (Fintype.card F - 1) / powerIndex n (Fintype.card F)
  have hq : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hc : 0 < c := Nat.div_pos
    (Nat.le_of_dvd hq (Nat.gcd_dvd_right n (Fintype.card F - 1))) (powerIndex_pos hn)
  let p : Polynomial F := Polynomial.X ^ (c + 1) - Polynomial.X
  have hdeg : p.natDegree = c + 1 := by
    dsimp [p]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp
      omega
  have hp : p ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  rintro ⟨M, _, hdist, hpowers⟩
  apply hp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hdist
  · intro i
    obtain hzero | hpow := (isNthPower_iff_zero_or_pow_eq_one hn _).mp (hpowers i)
    · simp [p, hzero]
    · have hpow' : M.entries i ^ c = 1 := hpow
      simp [p, pow_succ, hpow']
  · rw [hdeg, Fintype.card_fin]
    omega

theorem squareParker_of_card_small
    (hq : Fintype.card F = 3 ∨ Fintype.card F = 5 ∨ Fintype.card F = 7 ∨
      Fintype.card F = 9 ∨ Fintype.card F = 11 ∨ Fintype.card F = 13) : IsParker F := by
  change IsNParker F 2
  rcases hq with hq | hq | hq | hq | hq | hq
  all_goals apply isNParker_of_power_index_bound (by norm_num : 0 < 2)
  all_goals norm_num [hq, powerIndex, Nat.gcd]

end

section

namespace Certificates

theorem square_parker_17 : letI : Fact (Nat.Prime 17) := ⟨by decide⟩;
    IsNParker (ZMod 17) 2 := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  rw [isNParker_iff_prunedPowerSearch_eq_false (by decide : 0 < 2)]
  decide +kernel

theorem square_parker_19 : letI : Fact (Nat.Prime 19) := ⟨by decide⟩;
    IsNParker (ZMod 19) 2 := by
  letI : Fact (Nat.Prime 19) := ⟨by decide⟩
  rw [isNParker_iff_prunedPowerSearch_eq_false (by decide : 0 < 2)]
  decide +kernel

theorem square_parker_23 : letI : Fact (Nat.Prime 23) := ⟨by decide⟩;
    IsNParker (ZMod 23) 2 := by
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  rw [isNParker_iff_prunedPowerSearch_eq_false (by decide : 0 < 2)]
  decide +kernel

theorem square_parker_31 : letI : Fact (Nat.Prime 31) := ⟨by decide⟩;
    IsNParker (ZMod 31) 2 := by
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  rw [isNParker_iff_prunedPowerSearch_eq_false (by decide : 0 < 2)]
  decide +kernel

theorem square_parker_43 : letI : Fact (Nat.Prime 43) := ⟨by decide⟩;
    IsNParker (ZMod 43) 2 := by
  letI : Fact (Nat.Prime 43) := ⟨by decide⟩
  rw [isNParker_iff_prunedPowerSearch_eq_false (by decide : 0 < 2)]
  decide +kernel

theorem square_parker_47 : letI : Fact (Nat.Prime 47) := ⟨by decide⟩;
    IsNParker (ZMod 47) 2 := by
  letI : Fact (Nat.Prime 47) := ⟨by decide⟩
  rw [isNParker_iff_prunedPowerSearch_eq_false (by decide : 0 < 2)]
  decide +kernel

theorem square_parker_67 : letI : Fact (Nat.Prime 67) := ⟨by decide⟩;
    IsNParker (ZMod 67) 2 := by
  letI : Fact (Nat.Prime 67) := ⟨by decide⟩
  rw [isNParker_iff_prunedPowerSearch_eq_false (by decide : 0 < 2)]
  decide +kernel

end Certificates
end

section

namespace Certificates

theorem square_witness_29 : letI : Fact (Nat.Prime 29) := ⟨by decide⟩;
    IsMagicOfPowers 2 (Square3.centerZero (5 : ZMod 29)) := by
  letI : Fact (Nat.Prime 29) := ⟨by decide⟩
  apply (normalizedPowerConditions_iff (by decide : 0 < 2) (Square3.centerZero_isMagic _)).mp
  decide +kernel

theorem square_witness_37 : letI : Fact (Nat.Prime 37) := ⟨by decide⟩;
    IsMagicOfPowers 2 (Square3.centerZero (10 : ZMod 37)) := by
  letI : Fact (Nat.Prime 37) := ⟨by decide⟩
  apply (normalizedPowerConditions_iff (by decide : 0 < 2) (Square3.centerZero_isMagic _)).mp
  decide +kernel

theorem square_witness_41 : letI : Fact (Nat.Prime 41) := ⟨by decide⟩;
    IsMagicOfPowers 2 (Square3.centerZero (9 : ZMod 41)) := by
  letI : Fact (Nat.Prime 41) := ⟨by decide⟩
  apply (normalizedPowerConditions_iff (by decide : 0 < 2) (Square3.centerZero_isMagic _)).mp
  decide +kernel

theorem square_witness_53 : letI : Fact (Nat.Prime 53) := ⟨by decide⟩;
    IsMagicOfPowers 2 (Square3.centerZero (10 : ZMod 53)) := by
  letI : Fact (Nat.Prime 53) := ⟨by decide⟩
  apply (normalizedPowerConditions_iff (by decide : 0 < 2) (Square3.centerZero_isMagic _)).mp
  decide +kernel

theorem square_witness_61 : letI : Fact (Nat.Prime 61) := ⟨by decide⟩;
    IsMagicOfPowers 2 (Square3.centerZero (4 : ZMod 61)) := by
  letI : Fact (Nat.Prime 61) := ⟨by decide⟩
  apply (normalizedPowerConditions_iff (by decide : 0 < 2) (Square3.centerZero_isMagic _)).mp
  decide +kernel

theorem square_witness_73 : letI : Fact (Nat.Prime 73) := ⟨by decide⟩;
    IsMagicOfPowers 2 (Square3.centerZero (3 : ZMod 73)) := by
  letI : Fact (Nat.Prime 73) := ⟨by decide⟩
  apply (normalizedPowerConditions_iff (by decide : 0 < 2) (Square3.centerZero_isMagic _)).mp
  decide +kernel

end Certificates
end

section
namespace Certificates

instance quadraticFintype {R : Type*} [Fintype R] (a b : R) :
    Fintype (QuadraticAlgebra R a b) :=
  Fintype.ofEquiv (R × R) (QuadraticAlgebra.equivProd a b).symm

instance quadraticDecidableEq {R : Type*} [DecidableEq R] (a b : R) :
    DecidableEq (QuadraticAlgebra R a b) :=
  (QuadraticAlgebra.equivProd a b).injective.decidableEq

@[simp] theorem quadratic_card {R : Type*} [Fintype R] (a b : R) :
    Fintype.card (QuadraticAlgebra R a b) = Fintype.card R ^ 2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd a b), Fintype.card_prod, pow_two]

abbrev Field25 := QuadraticAlgebra (ZMod 5) 2 0

instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (∀ r : ZMod 5, r ^ 2 ≠ 2 + 0 * r) := ⟨by decide +kernel⟩

abbrev Field49 := QuadraticAlgebra (ZMod 7) (-1) 0

instance : Fact (Nat.Prime 7) := ⟨by decide⟩
instance : Fact (∀ r : ZMod 7, r ^ 2 ≠ -1 + 0 * r) := ⟨by decide +kernel⟩

theorem square_parker_25 : IsNParker Field25 2 := by
  rw [isNParker_iff_prunedPowerSearch_eq_false (by decide : 0 < 2)]
  decide +kernel

theorem square_witness_49 :
    IsMagicOfPowers 2 (Square3.centerZero (⟨0, 1⟩ : Field49)) := by
  apply (normalizedPowerConditions_iff (by decide : 0 < 2)
    (Square3.centerZero_isMagic _)).mp
  decide +kernel

end Certificates
end

section

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem sum_over_squares_via_quadraticCharC
    (hodd : ringChar F ≠ 2)
    (f : F → ℂ) :
    (∑ x : F, f (x ^ 2)) =
      ∑ y : F, (1 + quadraticCharC F y) * f y := by
  calc
    (∑ x : F, f (x ^ 2))
        = ∑ y : F,
            ∑ x ∈ (Finset.univ : Finset F) with x ^ 2 = y, f y := by
          symm
          simpa using
            (Finset.sum_fiberwise'
              (Finset.univ : Finset F)
              (fun x : F => x ^ 2) f)
    _ = ∑ y : F, (1 + quadraticCharC F y) * f y := by
          apply Finset.sum_congr rfl
          intro y hy
          have hrootFinset :
              {x : F | x ^ 2 = y}.toFinset =
                Finset.univ.filter (fun x : F => x ^ 2 = y) := by
            ext x
            simp
          have hcardZ :
              (((Finset.univ.filter fun x : F => x ^ 2 = y).card : ℕ) : ℤ)
                = quadraticChar F y + 1 := by
            have h := quadraticChar_card_sqrts (F := F) hodd y
            rw [hrootFinset] at h
            exact h
          have hcardC :
              (((Finset.univ.filter fun x : F => x ^ 2 = y).card : ℕ) : ℂ)
                = 1 + quadraticCharC F y := by
            have h :=
              congrArg (fun z : ℤ => (z : ℂ)) hcardZ
            simpa [quadraticCharC, add_comm] using h
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [hcardC]

end

section

open scoped BigOperators ComplexConjugate

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in

theorem star_jacobiSum
    (χ φ : MulChar F ℂ) :
    star (jacobiSum χ φ) =
      jacobiSum χ⁻¹ φ⁻¹ := by
  simp [jacobiSum, MulChar.star_apply']

omit [DecidableEq F] in

theorem jacobiSum_norm_eq_sqrt_card
    {χ φ : MulChar F ℂ}
    (hχ : χ ≠ 1)
    (hφ : φ ≠ 1)
    (hχφ : χ * φ ≠ 1) :
    ‖jacobiSum χ φ‖ =
      Real.sqrt (Fintype.card F : ℝ) := by
  have hFchar : ringChar F ≠ 0 :=
    CharP.ringChar_ne_zero_of_finite F
  have hchar : ringChar ℂ ≠ ringChar F := by
    simpa using (Ne.symm hFchar)
  have hprod :=
    jacobiSum_mul_jacobiSum_inv
      (F := F) (F' := ℂ) hchar hχ hφ hχφ
  have hstar := star_jacobiSum (F := F) χ φ
  rw [← hstar] at hprod
  have hnorm := congrArg norm hprod
  have hsq :
      ‖jacobiSum χ φ‖ ^ 2 =
        (Fintype.card F : ℝ) := by
    simpa [pow_two] using hnorm
  have hq0 : 0 ≤ (Fintype.card F : ℝ) := by
    positivity
  have hsqrt_sq :
      (Real.sqrt (Fintype.card F : ℝ)) ^ 2 =
        (Fintype.card F : ℝ) :=
    Real.sq_sqrt hq0
  have hn0 : 0 ≤ ‖jacobiSum χ φ‖ :=
    norm_nonneg _
  have hs0 :
      0 ≤ Real.sqrt (Fintype.card F : ℝ) :=
    Real.sqrt_nonneg _
  nlinarith

end

section

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem cubic_quadratic_sum_eq_two_jacobiSums
    (hodd : ringChar F ≠ 2)
    (hqmod : Fintype.card F % 4 = 1)
    {chi4 : MulChar F ℂ}
    (hchi4 : orderOf chi4 = 4) :
    (∑ x : F,
        quadraticCharC F ((x - 1) * x * (x + 1))) =
      jacobiSum chi4 (quadraticCharC F) +
        jacobiSum (chi4 * quadraticCharC F) (quadraticCharC F) := by
  let η : MulChar F ℂ := quadraticCharC F
  have hchi4sq : chi4 ^ 2 = η := by
    simpa [η] using
      quartic_sq_eq_quadraticCharC
        (F := F) hodd hchi4
  have hηneg : η (-1) = 1 := by
    simpa [η] using
      quadraticCharC_neg_one_eq_one_of_card_mod_four_one
        (F := F) hodd hqmod
  have hfib :=
    sum_over_squares_via_quadraticCharC
      (F := F) hodd
      (fun t : F => chi4 t * η (t - 1))
  calc
    (∑ x : F,
        quadraticCharC F ((x - 1) * x * (x + 1)))
        = ∑ x : F,
            (fun t : F => chi4 t * η (t - 1)) (x ^ 2) := by
              apply Finset.sum_congr rfl
              intro x hx
              have hchi4x : chi4 (x ^ 2) = η x := by
                have heval :=
                  congrArg
                    (fun χ : MulChar F ℂ => χ x) hchi4sq
                simpa [pow_two] using heval
              change
                quadraticCharC F ((x - 1) * x * (x + 1)) =
                  chi4 (x ^ 2) * η (x ^ 2 - 1)
              rw [hchi4x]
              change
                η ((x - 1) * x * (x + 1)) =
                  η x * η (x ^ 2 - 1)
              rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]
              simp only [map_mul]
              ring
    _ = ∑ t : F,
          (1 + quadraticCharC F t) *
            (chi4 t * η (t - 1)) := by
          exact hfib
    _ = jacobiSum chi4 η +
          jacobiSum (chi4 * η) η := by
          rw [jacobiSum, jacobiSum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro t ht
          have hshift : η (t - 1) = η (1 - t) := by
            rw [show t - 1 = (-1 : F) * (1 - t) by ring]
            rw [map_mul, hηneg, one_mul]
          rw [hshift]
          change
            (1 + quadraticCharC F t) *
                (chi4 t * η (1 - t)) =
              chi4 t * η (1 - t) +
                (chi4 t * η t) * η (1 - t)
          simp [η]
          ring
    _ = jacobiSum chi4 (quadraticCharC F) +
          jacobiSum (chi4 * quadraticCharC F) (quadraticCharC F) := by
          simp [η]

end

section

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem cubic_quadratic_sum_norm_le
    (hodd : ringChar F ≠ 2)
    (hqmod : Fintype.card F % 4 = 1) :
    ‖∑ x : F,
        quadraticCharC F ((x - 1) * x * (x + 1))‖
      ≤ 2 * Real.sqrt (Fintype.card F : ℝ) := by
  obtain ⟨chi4, hchi4⟩ :=
    exists_quartic_mulChar (F := F) hqmod
  let η : MulChar F ℂ := quadraticCharC F

  have hηsq : η ^ 2 = 1 := by
    simpa [η] using
      quadraticCharC_sq_eq_one (F := F)
  have hηmul : η * η = 1 := by
    simpa [pow_two] using hηsq
  have hchi4ne : chi4 ≠ 1 :=
    quartic_ne_one (F := F) hchi4
  have hηne : η ≠ 1 := by
    simpa [η] using
      quadraticCharC_ne_one (F := F) hodd

  have hchi4ηne : chi4 * η ≠ 1 := by
    intro h
    have hleq : chi4 = η := by
      calc
        chi4 = chi4 * 1 := by simp
        _ = chi4 * (η * η) := by rw [hηmul]
        _ = (chi4 * η) * η := by group
        _ = η := by rw [h]; simp
    have hsquare : chi4 ^ 2 = 1 := by
      rw [hleq]
      exact hηsq
    exact (quartic_sq_ne_one (F := F) hchi4) hsquare

  have hchi4ηηne : (chi4 * η) * η ≠ 1 := by
    intro h
    apply hchi4ne
    calc
      chi4 = chi4 * 1 := by simp
      _ = chi4 * (η * η) := by rw [hηmul]
      _ = (chi4 * η) * η := by group
      _ = 1 := h

  have hJ1 :
      ‖jacobiSum chi4 η‖ =
        Real.sqrt (Fintype.card F : ℝ) :=
    jacobiSum_norm_eq_sqrt_card
      (F := F) hchi4ne hηne hchi4ηne

  have hJ2 :
      ‖jacobiSum (chi4 * η) η‖ =
        Real.sqrt (Fintype.card F : ℝ) :=
    jacobiSum_norm_eq_sqrt_card
      (F := F) hchi4ηne hηne hchi4ηηne

  have hid :
      (∑ x : F,
          quadraticCharC F ((x - 1) * x * (x + 1))) =
        jacobiSum chi4 η + jacobiSum (chi4 * η) η := by
    simpa [η] using
      cubic_quadratic_sum_eq_two_jacobiSums
        (F := F) hodd hqmod hchi4

  rw [hid]
  calc
    ‖jacobiSum chi4 η + jacobiSum (chi4 * η) η‖
        ≤ ‖jacobiSum chi4 η‖ + ‖jacobiSum (chi4 * η) η‖ :=
          norm_add_le _ _
    _ = 2 * Real.sqrt (Fintype.card F : ℝ) := by
          rw [hJ1, hJ2]
          ring

theorem centerZeroCubicCharacterSum_abs_le
    (hodd : ringChar F ≠ 2)
    (hqmod : Fintype.card F % 4 = 1) :
    |(((∑ x : F,
        quadraticChar F ((x - 1) * x * (x + 1)) : ℤ) : ℝ))|
      ≤ 2 * Real.sqrt (Fintype.card F : ℝ) := by
  have hnorm :=
    cubic_quadratic_sum_norm_le
      (F := F) hodd hqmod
  have hcast :
      (∑ x : F,
          quadraticCharC F ((x - 1) * x * (x + 1))) =
        ((∑ x : F,
            quadraticChar F ((x - 1) * x * (x + 1)) : ℤ) : ℂ) := by
    simp [quadraticCharC]
  rw [hcast] at hnorm
  rw [Complex.norm_intCast] at hnorm
  exact hnorm

theorem centerZeroCubicWeilBound_of_card_mod_four_one
    (hodd : ringChar F ≠ 2)
    (hqmod : Fintype.card F % 4 = 1) :
    HasCenterZeroCubicWeilBound F := by
  exact centerZeroCubicCharacterSum_abs_le
    (F := F) hodd hqmod

end

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem exists_centerZero_magic_of_squares_of_card_mod_four_one_unconditional
    (hodd : ringChar F ≠ 2)
    (hq : 77 ≤ Fintype.card F)
    (hqmod : Fintype.card F % 4 = 1) :
    ∃ M : Square3 F, IsMagicOfPowers 2 M := by
  have hWeil :
      HasCenterZeroCubicWeilBound F :=
    centerZeroCubicWeilBound_of_card_mod_four_one
      (F := F) hodd hqmod
  exact
    exists_centerZero_magic_of_squares_of_card_mod_four_one
      (F := F) hodd hWeil hq hqmod

end

section
open Certificates

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem q1_card_coverage : ∀ q ∈ Finset.range 77, IsPrimePow q → q % 4 = 1 →
    q ∈ ([5, 9, 13, 17, 25, 29, 37, 41, 49, 53, 61, 73] : List ℕ) := by
  decide +kernel

omit [DecidableEq F] in

theorem not_squareParker_of_card_q1_witness
    (hq : Fintype.card F ∈ ([29, 37, 41, 49, 53, 61, 73] : List ℕ)) : ¬ IsParker F := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq | hq | hq | hq | hq | hq
  · letI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
    intro h
    exact ((isNParker_iff_zmod_of_card_eq hq 2).mp h) ⟨_, square_witness_29⟩
  · letI : Fact (Nat.Prime 37) := ⟨by norm_num⟩
    intro h
    exact ((isNParker_iff_zmod_of_card_eq hq 2).mp h) ⟨_, square_witness_37⟩
  · letI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
    intro h
    exact ((isNParker_iff_zmod_of_card_eq hq 2).mp h) ⟨_, square_witness_41⟩
  · intro h
    have hc : Fintype.card F = Fintype.card Field49 := by simpa using hq
    exact ((isNParker_iff_of_card_eq hc 2).mp h) ⟨_, square_witness_49⟩
  · letI : Fact (Nat.Prime 53) := ⟨by norm_num⟩
    intro h
    exact ((isNParker_iff_zmod_of_card_eq hq 2).mp h) ⟨_, square_witness_53⟩
  · letI : Fact (Nat.Prime 61) := ⟨by norm_num⟩
    intro h
    exact ((isNParker_iff_zmod_of_card_eq hq 2).mp h) ⟨_, square_witness_61⟩
  · letI : Fact (Nat.Prime 73) := ⟨by norm_num⟩
    intro h
    exact ((isNParker_iff_zmod_of_card_eq hq 2).mp h) ⟨_, square_witness_73⟩

theorem squareParker_iff_of_card_mod_four_one
    (hmod : Fintype.card F % 4 = 1) :
    IsParker F ↔ Fintype.card F ∈ ([5, 9, 13, 17, 25] : List ℕ) := by
  have hodd : ringChar F ≠ 2 := by
    intro h
    have he := FiniteField.even_card_of_char_two h
    omega
  constructor
  · intro h
    have hq : Fintype.card F < 77 := by
      by_contra hq
      exact h (exists_centerZero_magic_of_squares_of_card_mod_four_one_unconditional
        hodd (by omega) hmod)
    have hc := q1_card_coverage _ (Finset.mem_range.mpr hq)
      (FiniteField.isPrimePow_card F) hmod
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    all_goals first
      | (solve | simp [hc])
      | exact False.elim (not_squareParker_of_card_q1_witness (by simp [hc]) h)
  · intro hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | hq | hq | hq | hq
    · apply squareParker_of_card_small
      simp [hq]
    · apply squareParker_of_card_small
      simp [hq]
    · apply squareParker_of_card_small
      simp [hq]
    · letI : Fact (Nat.Prime 17) := ⟨by decide⟩
      exact (isNParker_iff_zmod_of_card_eq hq 2).mpr square_parker_17
    · have hc : Fintype.card F = Fintype.card Field25 := by simpa using hq
      exact (isNParker_iff_of_card_eq hc 2).mpr square_parker_25

end

section
namespace Certificates

 structure CubicAlgebra (R : Type*) (a b : R) where
  c0 : R
  c1 : R
  c2 : R
  deriving DecidableEq

theorem CubicAlgebra.ext_fields {R : Type*} {a b : R} {x y : CubicAlgebra R a b}
    (h0 : x.c0 = y.c0)
    (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2)
    : x = y := by
  cases x
  cases y
  simp_all

namespace CubicAlgebra

variable {R : Type*} {a b : R}

def equivProd (a b : R) : CubicAlgebra R a b ≃ R × R × R where
  toFun x := (x.c0, x.c1, x.c2)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩

instance [Fintype R] : Fintype (CubicAlgebra R a b) :=
  Fintype.ofEquiv (R × R × R) (equivProd a b).symm

instance [Nontrivial R] : Nontrivial (CubicAlgebra R a b) :=
  (equivProd a b).nontrivial

@[simp] theorem card [Fintype R] :
    Fintype.card (CubicAlgebra R a b) = Fintype.card R ^ 3 := by
  rw [Fintype.card_congr (equivProd a b)]
  simp [pow_succ, mul_assoc]

instance [Zero R] : Zero (CubicAlgebra R a b) := ⟨⟨0, 0, 0⟩⟩
instance [One R] [Zero R] : One (CubicAlgebra R a b) := ⟨⟨1, 0, 0⟩⟩
instance [Add R] : Add (CubicAlgebra R a b) :=
  ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩⟩
instance [Neg R] : Neg (CubicAlgebra R a b) :=
  ⟨fun x => ⟨-x.c0, -x.c1, -x.c2⟩⟩
instance [Mul R] [Add R] : Mul (CubicAlgebra R a b) :=
  ⟨fun x y =>
    ⟨x.c0*y.c0 + a*(x.c1*y.c2 + x.c2*y.c1),
     x.c0*y.c1 + x.c1*y.c0 + b*(x.c1*y.c2 + x.c2*y.c1) + a*x.c2*y.c2,
     x.c0*y.c2 + x.c1*y.c1 + x.c2*y.c0 + b*x.c2*y.c2⟩⟩
instance {S : Type*} [SMul S R] : SMul S (CubicAlgebra R a b) :=
  ⟨fun n x => ⟨n • x.c0, n • x.c1, n • x.c2⟩⟩
instance [NatCast R] [Zero R] : NatCast (CubicAlgebra R a b) := ⟨fun n => ⟨n, 0, 0⟩⟩
instance [IntCast R] [Zero R] : IntCast (CubicAlgebra R a b) := ⟨fun n => ⟨n, 0, 0⟩⟩

@[simp] theorem c0_zero [Zero R] : (0 : CubicAlgebra R a b).c0 = 0 := rfl
@[simp] theorem c0_one [Zero R] [One R] : (1 : CubicAlgebra R a b).c0 = 1 := rfl
@[simp] theorem c0_add [Add R] (x y : CubicAlgebra R a b) :
    (x+y).c0 = x.c0+y.c0 := rfl
@[simp] theorem c0_neg [Neg R] (x : CubicAlgebra R a b) : (-x).c0 = -x.c0 := rfl
@[simp] theorem c0_mul [Mul R] [Add R] (x y : CubicAlgebra R a b) :
    (x*y).c0 = x.c0*y.c0 + a*(x.c1*y.c2 + x.c2*y.c1) := rfl
@[simp] theorem c0_smul {S : Type*} [SMul S R] (n : S) (x : CubicAlgebra R a b) :
    (n • x).c0 = n • x.c0 := rfl
@[simp] theorem c0_natCast [NatCast R] [Zero R] (n : ℕ) :
    (n : CubicAlgebra R a b).c0 = n := rfl
@[simp] theorem c0_intCast [IntCast R] [Zero R] (n : ℤ) :
    (n : CubicAlgebra R a b).c0 = n := rfl

@[simp] theorem c1_zero [Zero R] : (0 : CubicAlgebra R a b).c1 = 0 := rfl
@[simp] theorem c1_one [Zero R] [One R] : (1 : CubicAlgebra R a b).c1 = 0 := rfl
@[simp] theorem c1_add [Add R] (x y : CubicAlgebra R a b) :
    (x+y).c1 = x.c1+y.c1 := rfl
@[simp] theorem c1_neg [Neg R] (x : CubicAlgebra R a b) : (-x).c1 = -x.c1 := rfl
@[simp] theorem c1_mul [Mul R] [Add R] (x y : CubicAlgebra R a b) :
    (x*y).c1 = x.c0*y.c1 + x.c1*y.c0 + b*(x.c1*y.c2 + x.c2*y.c1) + a*x.c2*y.c2 := rfl
@[simp] theorem c1_smul {S : Type*} [SMul S R] (n : S) (x : CubicAlgebra R a b) :
    (n • x).c1 = n • x.c1 := rfl
@[simp] theorem c1_natCast [NatCast R] [Zero R] (n : ℕ) :
    (n : CubicAlgebra R a b).c1 = 0 := rfl
@[simp] theorem c1_intCast [IntCast R] [Zero R] (n : ℤ) :
    (n : CubicAlgebra R a b).c1 = 0 := rfl

@[simp] theorem c2_zero [Zero R] : (0 : CubicAlgebra R a b).c2 = 0 := rfl
@[simp] theorem c2_one [Zero R] [One R] : (1 : CubicAlgebra R a b).c2 = 0 := rfl
@[simp] theorem c2_add [Add R] (x y : CubicAlgebra R a b) :
    (x+y).c2 = x.c2+y.c2 := rfl
@[simp] theorem c2_neg [Neg R] (x : CubicAlgebra R a b) : (-x).c2 = -x.c2 := rfl
@[simp] theorem c2_mul [Mul R] [Add R] (x y : CubicAlgebra R a b) :
    (x*y).c2 = x.c0*y.c2 + x.c1*y.c1 + x.c2*y.c0 + b*x.c2*y.c2 := rfl
@[simp] theorem c2_smul {S : Type*} [SMul S R] (n : S) (x : CubicAlgebra R a b) :
    (n • x).c2 = n • x.c2 := rfl
@[simp] theorem c2_natCast [NatCast R] [Zero R] (n : ℕ) :
    (n : CubicAlgebra R a b).c2 = 0 := rfl
@[simp] theorem c2_intCast [IntCast R] [Zero R] (n : ℤ) :
    (n : CubicAlgebra R a b).c2 = 0 := rfl

instance [CommRing R] : CommRing (CubicAlgebra R a b) where
  nsmul := (· • ·)
  zsmul := (· • ·)
  natCast := Nat.cast
  intCast := Int.cast
  add_assoc x y z := by apply CubicAlgebra.ext_fields <;> simp [add_assoc]
  zero_add x := by apply CubicAlgebra.ext_fields <;> simp
  add_zero x := by apply CubicAlgebra.ext_fields <;> simp
  add_comm x y := by apply CubicAlgebra.ext_fields <;> simp [add_comm]
  neg_add_cancel x := by apply CubicAlgebra.ext_fields <;> simp
  nsmul_zero x := by apply CubicAlgebra.ext_fields <;> simp
  nsmul_succ n x := by apply CubicAlgebra.ext_fields <;> simp <;> ring
  zsmul_zero' x := by apply CubicAlgebra.ext_fields <;> simp
  zsmul_succ' n x := by apply CubicAlgebra.ext_fields <;> simp <;> ring
  zsmul_neg' n x := by apply CubicAlgebra.ext_fields <;> simp [Int.negSucc_eq] <;> ring
  natCast_zero := by apply CubicAlgebra.ext_fields <;> simp
  natCast_succ n := by apply CubicAlgebra.ext_fields <;> simp
  intCast_ofNat n := by apply CubicAlgebra.ext_fields <;> simp
  intCast_negSucc n := by apply CubicAlgebra.ext_fields <;> simp
  mul_assoc x y z := by apply CubicAlgebra.ext_fields <;> simp <;> ring
  one_mul x := by apply CubicAlgebra.ext_fields <;> simp
  mul_one x := by apply CubicAlgebra.ext_fields <;> simp
  zero_mul x := by apply CubicAlgebra.ext_fields <;> simp
  mul_zero x := by apply CubicAlgebra.ext_fields <;> simp
  left_distrib x y z := by apply CubicAlgebra.ext_fields <;> simp <;> ring
  right_distrib x y z := by apply CubicAlgebra.ext_fields <;> simp <;> ring
  mul_comm x y := by apply CubicAlgebra.ext_fields <;> simp <;> ring

end CubicAlgebra
end Certificates
end

section

variable {F : Type*} [Field F]

theorem isNParker_of_finite_supersets (n : ℕ) (powers offsets : List F)
    (hpowers : ∀ x : F, x ^ n ∈ powers)
    (hoffsets : ∀ u : F, 1 + u ∈ powers → 1 - u ∈ powers → u ∈ offsets)
    (hzero : (-1 : F) ∈ powers → ∀ x ∈ powers, x - 1 ∈ powers → x + 1 ∈ powers →
      ¬ (Square3.centerZero x).PairwiseDistinct)
    (hone : ∀ u ∈ offsets, ∀ v ∈ offsets, u + v ∈ offsets → u - v ∈ offsets →
      ¬ (Square3.centerOne u v).PairwiseDistinct) : IsNParker F n := by
  have hmem {x : F} (hx : IsNthPower n x) : x ∈ powers := by
    obtain ⟨y, rfl⟩ := hx
    exact hpowers y
  rw [isNParker_iff_normalized_fail]
  constructor
  · intro x hx
    have hneg : (-1 : F) ∈ powers := by
      simpa [Square3.entries] using hmem (hx.2.2 (6 : Fin 9))
    apply hzero hneg x
    · simpa [Square3.entries] using hmem (hx.2.2 (0 : Fin 9))
    · simpa [Square3.entries] using hmem (hx.2.2 (5 : Fin 9))
    · simpa [Square3.entries] using hmem (hx.2.2 (7 : Fin 9))
    · exact hx.2.1
  · intro u v h
    have h0 := hmem (h.2.2 (0 : Fin 9))
    have h1 := hmem (h.2.2 (1 : Fin 9))
    have h2 := hmem (h.2.2 (2 : Fin 9))
    have h3 := hmem (h.2.2 (3 : Fin 9))
    have h5 := hmem (h.2.2 (5 : Fin 9))
    have h6 := hmem (h.2.2 (6 : Fin 9))
    have h7 := hmem (h.2.2 (7 : Fin 9))
    have h8 := hmem (h.2.2 (8 : Fin 9))
    change 1 + u ∈ powers at h0
    change 1 - u - v ∈ powers at h1
    change 1 + v ∈ powers at h2
    change 1 - u + v ∈ powers at h3
    change 1 + u - v ∈ powers at h5
    change 1 - v ∈ powers at h6
    change 1 + u + v ∈ powers at h7
    change 1 - u ∈ powers at h8
    apply hone u (hoffsets u h0 h8) v (hoffsets v h2 h6)
    · apply hoffsets
      · simpa only [← add_assoc] using h7
      · simpa only [sub_add_eq_sub_sub] using h1
    · apply hoffsets
      · simpa only [add_sub_assoc] using h5
      · have heq : (1 : F) - (u - v) = 1 - u + v := by ring
        simpa only [heq] using h3
    · exact h.2.1

theorem isNParker_of_finite_supersets_bool [DecidableEq F]
    (n : ℕ) (powers offsets : List F)
    (hpowers : ∀ x : F, x ^ n ∈ powers)
    (hoffsets : ∀ u : F, 1 + u ∈ powers → 1 - u ∈ powers → u ∈ offsets)
    (hzero : powers.all (fun x => decide ((-1 : F) ∈ powers →
      x - 1 ∈ powers → x + 1 ∈ powers →
        ¬ Function.Injective (Square3.centerZero x).entries)) = true)
    (hone : offsets.all (fun u => offsets.all (fun v => decide
      (u + v ∈ offsets → u - v ∈ offsets →
        ¬ Function.Injective (Square3.centerOne u v).entries))) = true) : IsNParker F n := by
  apply isNParker_of_finite_supersets n powers offsets hpowers hoffsets
  · intro hneg x hx hm hp
    have hc := List.all_eq_true.mp hzero x hx
    exact (of_decide_eq_true hc) hneg hm hp
  · intro u hu v hv hs hd
    have hc := List.all_eq_true.mp (List.all_eq_true.mp hone u hu) v hv
    exact (of_decide_eq_true hc) hs hd

end

section
namespace Certificates

abbrev Field27 := CubicAlgebra (ZMod 3) 1 1

private def inverseTable27 : List Field27 :=
  [⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨2, 0, 0⟩, ⟨2, 0, 1⟩, ⟨0, 2, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 2⟩, ⟨0, 2, 2⟩, ⟨0, 1, 2⟩, ⟨1, 1, 2⟩, ⟨2, 2, 2⟩, ⟨0, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩, ⟨1, 1, 0⟩, ⟨1, 2, 2⟩, ⟨0, 0, 2⟩, ⟨2, 2, 1⟩, ⟨0, 2, 0⟩, ⟨1, 1, 1⟩, ⟨2, 2, 0⟩, ⟨0, 0, 1⟩, ⟨2, 1, 1⟩, ⟨1, 2, 0⟩, ⟨1, 2, 1⟩, ⟨1, 0, 1⟩]

private def inverseCertificate27 (x : Field27) : Field27 :=
  inverseTable27[x.c0.val + 3 * x.c1.val + 9 * x.c2.val]?.getD 0

private theorem inverseCertificate27_correct : ∀ x : Field27,
    x ≠ 0 → x * inverseCertificate27 x = 1 := by
  decide +kernel

theorem field27_isField : IsField Field27 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_comm := mul_comm
  mul_inv_cancel {x} hx := ⟨inverseCertificate27 x, inverseCertificate27_correct x hx⟩

noncomputable instance : Field Field27 := field27_isField.toField

theorem square_parker_27 : IsNParker Field27 2 := by
  let powers : List Field27 := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨1, 0, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨1, 2, 2⟩, ⟨2, 0, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 0⟩]
  let offsets : List Field27 := [⟨0, 0, 0⟩, ⟨2, 0, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨1, 0, 2⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩]
  apply isNParker_of_finite_supersets_bool 2 powers offsets
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

abbrev Field343 := CubicAlgebra (ZMod 7) 2 0

private def inverseTable343 : List Field343 :=
  [⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨4, 0, 0⟩, ⟨5, 0, 0⟩, ⟨2, 0, 0⟩, ⟨3, 0, 0⟩, ⟨6, 0, 0⟩, ⟨0, 0, 4⟩, ⟨5, 2, 5⟩, ⟨6, 4, 5⟩, ⟨2, 4, 1⟩, ⟨3, 1, 5⟩, ⟨4, 2, 1⟩, ⟨1, 1, 1⟩, ⟨0, 0, 2⟩, ⟨5, 4, 6⟩, ⟨6, 1, 6⟩, ⟨2, 1, 4⟩, ⟨3, 2, 6⟩, ⟨4, 4, 4⟩, ⟨1, 2, 4⟩, ⟨0, 0, 6⟩, ⟨6, 3, 5⟩, ⟨3, 6, 5⟩, ⟨4, 3, 4⟩, ⟨5, 5, 5⟩, ⟨1, 5, 4⟩, ⟨2, 6, 4⟩, ⟨0, 0, 1⟩, ⟨5, 1, 3⟩, ⟨6, 2, 3⟩, ⟨2, 2, 2⟩, ⟨3, 4, 3⟩, ⟨4, 1, 2⟩, ⟨1, 4, 2⟩, ⟨0, 0, 5⟩, ⟨6, 5, 3⟩, ⟨3, 3, 3⟩, ⟨4, 5, 1⟩, ⟨5, 6, 3⟩, ⟨1, 6, 1⟩, ⟨2, 3, 1⟩, ⟨0, 0, 3⟩, ⟨6, 6, 6⟩, ⟨3, 5, 6⟩, ⟨4, 6, 2⟩, ⟨5, 3, 6⟩, ⟨1, 3, 2⟩, ⟨2, 5, 2⟩, ⟨0, 4, 0⟩, ⟨3, 6, 4⟩, ⟨5, 6, 1⟩, ⟨3, 3, 6⟩, ⟨6, 6, 2⟩, ⟨6, 3, 3⟩, ⟨5, 3, 5⟩, ⟨2, 5, 6⟩, ⟨6, 1, 0⟩, ⟨1, 0, 3⟩, ⟨0, 6, 5⟩, ⟨0, 3, 1⟩, ⟨3, 6, 1⟩, ⟨5, 6, 4⟩, ⟨4, 5, 3⟩, ⟨2, 0, 5⟩, ⟨0, 3, 4⟩, ⟨3, 6, 2⟩, ⟨5, 1, 0⟩, ⟨0, 6, 6⟩, ⟨6, 6, 4⟩, ⟨4, 1, 1⟩, ⟨5, 1, 6⟩, ⟨6, 5, 0⟩, ⟨1, 0, 2⟩, ⟨3, 4, 5⟩, ⟨6, 4, 2⟩, ⟨6, 1, 2⟩, ⟨1, 5, 5⟩, ⟨0, 3, 2⟩, ⟨3, 1, 0⟩, ⟨5, 6, 2⟩, ⟨4, 0, 6⟩, ⟨6, 6, 1⟩, ⟨0, 6, 3⟩, ⟨2, 1, 2⟩, ⟨5, 4, 3⟩, ⟨6, 1, 5⟩, ⟨3, 4, 4⟩, ⟨3, 5, 0⟩, ⟨3, 1, 4⟩, ⟨4, 0, 4⟩, ⟨1, 1, 4⟩, ⟨5, 5, 0⟩, ⟨6, 4, 6⟩, ⟨5, 1, 1⟩, ⟨3, 1, 3⟩, ⟨2, 0, 1⟩, ⟨5, 4, 1⟩, ⟨0, 2, 0⟩, ⟨3, 3, 1⟩, ⟨5, 3, 2⟩, ⟨3, 5, 5⟩, ⟨6, 3, 4⟩, ⟨6, 5, 6⟩, ⟨5, 5, 3⟩, ⟨4, 6, 6⟩, ⟨2, 0, 3⟩, ⟨0, 5, 1⟩, ⟨3, 3, 4⟩, ⟨5, 4, 0⟩, ⟨0, 3, 5⟩, ⟨6, 3, 1⟩, ⟨1, 6, 3⟩, ⟨0, 5, 4⟩, ⟨3, 4, 0⟩, ⟨5, 3, 4⟩, ⟨4, 0, 5⟩, ⟨6, 3, 2⟩, ⟨0, 3, 6⟩, ⟨1, 4, 1⟩, ⟨5, 6, 0⟩, ⟨6, 2, 5⟩, ⟨5, 4, 2⟩, ⟨3, 4, 6⟩, ⟨2, 0, 2⟩, ⟨5, 2, 2⟩, ⟨2, 6, 5⟩, ⟨6, 4, 0⟩, ⟨1, 0, 6⟩, ⟨0, 3, 3⟩, ⟨0, 5, 2⟩, ⟨3, 3, 2⟩, ⟨5, 3, 1⟩, ⟨4, 4, 2⟩, ⟨5, 4, 5⟩, ⟨6, 6, 0⟩, ⟨1, 0, 4⟩, ⟨3, 2, 3⟩, ⟨6, 2, 4⟩, ⟨6, 4, 4⟩, ⟨2, 4, 4⟩, ⟨5, 2, 6⟩, ⟨6, 4, 3⟩, ⟨3, 2, 1⟩, ⟨3, 6, 0⟩, ⟨3, 4, 1⟩, ⟨4, 0, 1⟩, ⟨0, 6, 0⟩, ⟨2, 1, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 6⟩, ⟨4, 1, 4⟩, ⟨2, 2, 3⟩, ⟨4, 2, 5⟩, ⟨3, 5, 3⟩, ⟨1, 5, 6⟩, ⟨1, 6, 6⟩, ⟨4, 6, 1⟩, ⟨6, 0, 6⟩, ⟨1, 4, 0⟩, ⟨2, 5, 4⟩, ⟨6, 5, 5⟩, ⟨2, 6, 3⟩, ⟨5, 0, 3⟩, ⟨4, 5, 2⟩, ⟨2, 5, 3⟩, ⟨1, 6, 4⟩, ⟨2, 4, 0⟩, ⟨3, 4, 2⟩, ⟨1, 2, 5⟩, ⟨0, 2, 4⟩, ⟨2, 5, 0⟩, ⟨4, 2, 6⟩, ⟨0, 1, 5⟩, ⟨5, 0, 1⟩, ⟨5, 5, 6⟩, ⟨3, 0, 5⟩, ⟨4, 5, 5⟩, ⟨4, 4, 0⟩, ⟨4, 6, 5⟩, ⟨1, 5, 1⟩, ⟨2, 6, 2⟩, ⟨5, 4, 4⟩, ⟨2, 2, 5⟩, ⟨4, 2, 3⟩, ⟨0, 1, 3⟩, ⟨0, 2, 1⟩, ⟨6, 0, 2⟩, ⟨1, 5, 0⟩, ⟨6, 4, 1⟩, ⟨0, 2, 2⟩, ⟨1, 2, 3⟩, ⟨3, 0, 4⟩, ⟨2, 2, 6⟩, ⟨4, 5, 0⟩, ⟨0, 1, 6⟩, ⟨0, 1, 0⟩, ⟨3, 5, 2⟩, ⟨5, 5, 4⟩, ⟨3, 6, 3⟩, ⟨6, 5, 1⟩, ⟨6, 6, 5⟩, ⟨5, 6, 6⟩, ⟨1, 3, 6⟩, ⟨0, 6, 1⟩, ⟨3, 2, 0⟩, ⟨5, 5, 1⟩, ⟨4, 0, 3⟩, ⟨6, 5, 4⟩, ⟨0, 5, 5⟩, ⟨2, 3, 3⟩, ⟨6, 2, 0⟩, ⟨1, 0, 5⟩, ⟨0, 5, 6⟩, ⟨0, 6, 4⟩, ⟨3, 5, 4⟩, ⟨5, 5, 2⟩, ⟨2, 2, 1⟩, ⟨5, 1, 5⟩, ⟨6, 2, 6⟩, ⟨3, 1, 2⟩, ⟨3, 3, 0⟩, ⟨3, 2, 2⟩, ⟨4, 0, 2⟩, ⟨4, 3, 5⟩, ⟨2, 0, 6⟩, ⟨0, 6, 2⟩, ⟨3, 5, 1⟩, ⟨5, 2, 0⟩, ⟨0, 5, 3⟩, ⟨6, 5, 2⟩, ⟨1, 2, 2⟩, ⟨5, 3, 0⟩, ⟨6, 1, 3⟩, ⟨5, 2, 4⟩, ⟨3, 2, 5⟩, ⟨2, 0, 4⟩, ⟨5, 1, 4⟩, ⟨4, 2, 4⟩, ⟨5, 2, 3⟩, ⟨6, 3, 0⟩, ⟨1, 0, 1⟩, ⟨3, 1, 6⟩, ⟨6, 1, 1⟩, ⟨6, 2, 1⟩, ⟨0, 5, 0⟩, ⟨2, 2, 4⟩, ⟨1, 2, 1⟩, ⟨1, 4, 3⟩, ⟨4, 2, 2⟩, ⟨2, 4, 5⟩, ⟨4, 4, 6⟩, ⟨5, 3, 3⟩, ⟨3, 0, 6⟩, ⟨4, 3, 6⟩, ⟨4, 1, 0⟩, ⟨4, 5, 6⟩, ⟨1, 3, 4⟩, ⟨2, 5, 1⟩, ⟨3, 3, 5⟩, ⟨1, 3, 3⟩, ⟨1, 5, 3⟩, ⟨4, 5, 4⟩, ⟨6, 0, 3⟩, ⟨1, 1, 0⟩, ⟨2, 3, 2⟩, ⟨5, 1, 2⟩, ⟨2, 4, 6⟩, ⟨4, 4, 5⟩, ⟨0, 2, 5⟩, ⟨0, 4, 4⟩, ⟨6, 0, 1⟩, ⟨1, 3, 0⟩, ⟨6, 3, 6⟩, ⟨2, 5, 5⟩, ⟨5, 0, 5⟩, ⟨4, 3, 1⟩, ⟨2, 3, 5⟩, ⟨1, 5, 2⟩, ⟨2, 1, 0⟩, ⟨6, 1, 4⟩, ⟨0, 4, 1⟩, ⟨1, 4, 5⟩, ⟨3, 0, 2⟩, ⟨2, 4, 3⟩, ⟨4, 3, 0⟩, ⟨0, 2, 3⟩, ⟨3, 1, 1⟩, ⟨1, 4, 6⟩, ⟨0, 4, 2⟩, ⟨2, 3, 0⟩, ⟨4, 4, 3⟩, ⟨0, 2, 6⟩, ⟨5, 0, 4⟩, ⟨0, 3, 0⟩, ⟨2, 4, 2⟩, ⟨1, 4, 4⟩, ⟨1, 1, 5⟩, ⟨4, 4, 1⟩, ⟨2, 1, 6⟩, ⟨4, 1, 3⟩, ⟨6, 6, 3⟩, ⟨2, 3, 6⟩, ⟨5, 0, 6⟩, ⟨4, 6, 4⟩, ⟨2, 6, 6⟩, ⟨1, 3, 1⟩, ⟨2, 2, 0⟩, ⟨5, 6, 5⟩, ⟨3, 0, 3⟩, ⟨4, 6, 3⟩, ⟨4, 2, 0⟩, ⟨4, 3, 3⟩, ⟨1, 6, 2⟩, ⟨2, 3, 4⟩, ⟨6, 2, 2⟩, ⟨0, 1, 4⟩, ⟨1, 1, 6⟩, ⟨3, 0, 1⟩, ⟨2, 1, 5⟩, ⟨4, 6, 0⟩, ⟨0, 4, 5⟩, ⟨3, 6, 6⟩, ⟨1, 6, 5⟩, ⟨1, 3, 5⟩, ⟨4, 3, 2⟩, ⟨6, 0, 5⟩, ⟨1, 2, 0⟩, ⟨2, 6, 1⟩, ⟨3, 2, 4⟩, ⟨1, 1, 3⟩, ⟨0, 1, 1⟩, ⟨2, 6, 0⟩, ⟨4, 1, 5⟩, ⟨0, 4, 3⟩, ⟨5, 0, 2⟩, ⟨5, 2, 1⟩, ⟨2, 1, 3⟩, ⟨4, 1, 6⟩, ⟨0, 4, 6⟩, ⟨0, 1, 2⟩, ⟨6, 0, 4⟩, ⟨1, 6, 0⟩]

private def inverseCertificate343 (x : Field343) : Field343 :=
  inverseTable343[x.c0.val + 7 * x.c1.val + 49 * x.c2.val]?.getD 0

private theorem inverseCertificate343_correct : ∀ x : Field343,
    x ≠ 0 → x * inverseCertificate343 x = 1 := by
  decide +kernel

theorem field343_isField : IsField Field343 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_comm := mul_comm
  mul_inv_cancel {x} hx := ⟨inverseCertificate343 x, inverseCertificate343_correct x hx⟩

noncomputable instance : Field Field343 := field343_isField.toField

end Certificates
end

section
namespace Certificates

 structure QuinticAlgebra (R : Type*) (a b : R) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  deriving DecidableEq

theorem QuinticAlgebra.ext_fields {R : Type*} {a b : R} {x y : QuinticAlgebra R a b}
    (h0 : x.c0 = y.c0)
    (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2)
    (h3 : x.c3 = y.c3)
    (h4 : x.c4 = y.c4)
    : x = y := by
  cases x
  cases y
  simp_all

namespace QuinticAlgebra

variable {R : Type*} {a b : R}

def equivProd (a b : R) : QuinticAlgebra R a b ≃ R × R × R × R × R where
  toFun x := (x.c0, x.c1, x.c2, x.c3, x.c4)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩

instance [Fintype R] : Fintype (QuinticAlgebra R a b) :=
  Fintype.ofEquiv (R × R × R × R × R) (equivProd a b).symm

instance [Nontrivial R] : Nontrivial (QuinticAlgebra R a b) :=
  (equivProd a b).nontrivial

@[simp] theorem card [Fintype R] :
    Fintype.card (QuinticAlgebra R a b) = Fintype.card R ^ 5 := by
  rw [Fintype.card_congr (equivProd a b)]
  simp [pow_succ, mul_assoc]

instance [Zero R] : Zero (QuinticAlgebra R a b) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance [One R] [Zero R] : One (QuinticAlgebra R a b) := ⟨⟨1, 0, 0, 0, 0⟩⟩
instance [Add R] : Add (QuinticAlgebra R a b) :=
  ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4⟩⟩
instance [Neg R] : Neg (QuinticAlgebra R a b) :=
  ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4⟩⟩
instance [Mul R] [Add R] : Mul (QuinticAlgebra R a b) :=
  ⟨fun x y =>
    ⟨x.c0*y.c0 + a*(x.c1*y.c4 + x.c2*y.c3 + x.c3*y.c2 + x.c4*y.c1),
     x.c0*y.c1 + x.c1*y.c0 + a*(x.c2*y.c4 + x.c3*y.c3 + x.c4*y.c2) + b*(x.c1*y.c4 + x.c2*y.c3 + x.c3*y.c2 + x.c4*y.c1),
     x.c0*y.c2 + x.c1*y.c1 + x.c2*y.c0 + a*(x.c3*y.c4 + x.c4*y.c3) + b*(x.c2*y.c4 + x.c3*y.c3 + x.c4*y.c2),
     x.c0*y.c3 + x.c1*y.c2 + x.c2*y.c1 + x.c3*y.c0 + a*(x.c4*y.c4) + b*(x.c3*y.c4 + x.c4*y.c3),
     x.c0*y.c4 + x.c1*y.c3 + x.c2*y.c2 + x.c3*y.c1 + x.c4*y.c0 + b*(x.c4*y.c4)⟩⟩
instance {S : Type*} [SMul S R] : SMul S (QuinticAlgebra R a b) :=
  ⟨fun n x => ⟨n • x.c0, n • x.c1, n • x.c2, n • x.c3, n • x.c4⟩⟩
instance [NatCast R] [Zero R] : NatCast (QuinticAlgebra R a b) := ⟨fun n => ⟨n, 0, 0, 0, 0⟩⟩
instance [IntCast R] [Zero R] : IntCast (QuinticAlgebra R a b) := ⟨fun n => ⟨n, 0, 0, 0, 0⟩⟩

@[simp] theorem c0_zero [Zero R] : (0 : QuinticAlgebra R a b).c0 = 0 := rfl
@[simp] theorem c0_one [Zero R] [One R] : (1 : QuinticAlgebra R a b).c0 = 1 := rfl
@[simp] theorem c0_add [Add R] (x y : QuinticAlgebra R a b) :
    (x+y).c0 = x.c0+y.c0 := rfl
@[simp] theorem c0_neg [Neg R] (x : QuinticAlgebra R a b) : (-x).c0 = -x.c0 := rfl
@[simp] theorem c0_mul [Mul R] [Add R] (x y : QuinticAlgebra R a b) :
    (x*y).c0 = x.c0*y.c0 + a*(x.c1*y.c4 + x.c2*y.c3 + x.c3*y.c2 + x.c4*y.c1) := rfl
@[simp] theorem c0_smul {S : Type*} [SMul S R] (n : S) (x : QuinticAlgebra R a b) :
    (n • x).c0 = n • x.c0 := rfl
@[simp] theorem c0_natCast [NatCast R] [Zero R] (n : ℕ) :
    (n : QuinticAlgebra R a b).c0 = n := rfl
@[simp] theorem c0_intCast [IntCast R] [Zero R] (n : ℤ) :
    (n : QuinticAlgebra R a b).c0 = n := rfl

@[simp] theorem c1_zero [Zero R] : (0 : QuinticAlgebra R a b).c1 = 0 := rfl
@[simp] theorem c1_one [Zero R] [One R] : (1 : QuinticAlgebra R a b).c1 = 0 := rfl
@[simp] theorem c1_add [Add R] (x y : QuinticAlgebra R a b) :
    (x+y).c1 = x.c1+y.c1 := rfl
@[simp] theorem c1_neg [Neg R] (x : QuinticAlgebra R a b) : (-x).c1 = -x.c1 := rfl
@[simp] theorem c1_mul [Mul R] [Add R] (x y : QuinticAlgebra R a b) :
    (x*y).c1 = x.c0*y.c1 + x.c1*y.c0 + a*(x.c2*y.c4 + x.c3*y.c3 + x.c4*y.c2) + b*(x.c1*y.c4 + x.c2*y.c3 + x.c3*y.c2 + x.c4*y.c1) := rfl
@[simp] theorem c1_smul {S : Type*} [SMul S R] (n : S) (x : QuinticAlgebra R a b) :
    (n • x).c1 = n • x.c1 := rfl
@[simp] theorem c1_natCast [NatCast R] [Zero R] (n : ℕ) :
    (n : QuinticAlgebra R a b).c1 = 0 := rfl
@[simp] theorem c1_intCast [IntCast R] [Zero R] (n : ℤ) :
    (n : QuinticAlgebra R a b).c1 = 0 := rfl

@[simp] theorem c2_zero [Zero R] : (0 : QuinticAlgebra R a b).c2 = 0 := rfl
@[simp] theorem c2_one [Zero R] [One R] : (1 : QuinticAlgebra R a b).c2 = 0 := rfl
@[simp] theorem c2_add [Add R] (x y : QuinticAlgebra R a b) :
    (x+y).c2 = x.c2+y.c2 := rfl
@[simp] theorem c2_neg [Neg R] (x : QuinticAlgebra R a b) : (-x).c2 = -x.c2 := rfl
@[simp] theorem c2_mul [Mul R] [Add R] (x y : QuinticAlgebra R a b) :
    (x*y).c2 = x.c0*y.c2 + x.c1*y.c1 + x.c2*y.c0 + a*(x.c3*y.c4 + x.c4*y.c3) + b*(x.c2*y.c4 + x.c3*y.c3 + x.c4*y.c2) := rfl
@[simp] theorem c2_smul {S : Type*} [SMul S R] (n : S) (x : QuinticAlgebra R a b) :
    (n • x).c2 = n • x.c2 := rfl
@[simp] theorem c2_natCast [NatCast R] [Zero R] (n : ℕ) :
    (n : QuinticAlgebra R a b).c2 = 0 := rfl
@[simp] theorem c2_intCast [IntCast R] [Zero R] (n : ℤ) :
    (n : QuinticAlgebra R a b).c2 = 0 := rfl

@[simp] theorem c3_zero [Zero R] : (0 : QuinticAlgebra R a b).c3 = 0 := rfl
@[simp] theorem c3_one [Zero R] [One R] : (1 : QuinticAlgebra R a b).c3 = 0 := rfl
@[simp] theorem c3_add [Add R] (x y : QuinticAlgebra R a b) :
    (x+y).c3 = x.c3+y.c3 := rfl
@[simp] theorem c3_neg [Neg R] (x : QuinticAlgebra R a b) : (-x).c3 = -x.c3 := rfl
@[simp] theorem c3_mul [Mul R] [Add R] (x y : QuinticAlgebra R a b) :
    (x*y).c3 = x.c0*y.c3 + x.c1*y.c2 + x.c2*y.c1 + x.c3*y.c0 + a*(x.c4*y.c4) + b*(x.c3*y.c4 + x.c4*y.c3) := rfl
@[simp] theorem c3_smul {S : Type*} [SMul S R] (n : S) (x : QuinticAlgebra R a b) :
    (n • x).c3 = n • x.c3 := rfl
@[simp] theorem c3_natCast [NatCast R] [Zero R] (n : ℕ) :
    (n : QuinticAlgebra R a b).c3 = 0 := rfl
@[simp] theorem c3_intCast [IntCast R] [Zero R] (n : ℤ) :
    (n : QuinticAlgebra R a b).c3 = 0 := rfl

@[simp] theorem c4_zero [Zero R] : (0 : QuinticAlgebra R a b).c4 = 0 := rfl
@[simp] theorem c4_one [Zero R] [One R] : (1 : QuinticAlgebra R a b).c4 = 0 := rfl
@[simp] theorem c4_add [Add R] (x y : QuinticAlgebra R a b) :
    (x+y).c4 = x.c4+y.c4 := rfl
@[simp] theorem c4_neg [Neg R] (x : QuinticAlgebra R a b) : (-x).c4 = -x.c4 := rfl
@[simp] theorem c4_mul [Mul R] [Add R] (x y : QuinticAlgebra R a b) :
    (x*y).c4 = x.c0*y.c4 + x.c1*y.c3 + x.c2*y.c2 + x.c3*y.c1 + x.c4*y.c0 + b*(x.c4*y.c4) := rfl
@[simp] theorem c4_smul {S : Type*} [SMul S R] (n : S) (x : QuinticAlgebra R a b) :
    (n • x).c4 = n • x.c4 := rfl
@[simp] theorem c4_natCast [NatCast R] [Zero R] (n : ℕ) :
    (n : QuinticAlgebra R a b).c4 = 0 := rfl
@[simp] theorem c4_intCast [IntCast R] [Zero R] (n : ℤ) :
    (n : QuinticAlgebra R a b).c4 = 0 := rfl

instance [CommRing R] : CommRing (QuinticAlgebra R a b) where
  nsmul := (· • ·)
  zsmul := (· • ·)
  natCast := Nat.cast
  intCast := Int.cast
  add_assoc x y z := by apply QuinticAlgebra.ext_fields <;> simp [add_assoc]
  zero_add x := by apply QuinticAlgebra.ext_fields <;> simp
  add_zero x := by apply QuinticAlgebra.ext_fields <;> simp
  add_comm x y := by apply QuinticAlgebra.ext_fields <;> simp [add_comm]
  neg_add_cancel x := by apply QuinticAlgebra.ext_fields <;> simp
  nsmul_zero x := by apply QuinticAlgebra.ext_fields <;> simp
  nsmul_succ n x := by apply QuinticAlgebra.ext_fields <;> simp <;> ring
  zsmul_zero' x := by apply QuinticAlgebra.ext_fields <;> simp
  zsmul_succ' n x := by apply QuinticAlgebra.ext_fields <;> simp <;> ring
  zsmul_neg' n x := by apply QuinticAlgebra.ext_fields <;> simp [Int.negSucc_eq] <;> ring
  natCast_zero := by apply QuinticAlgebra.ext_fields <;> simp
  natCast_succ n := by apply QuinticAlgebra.ext_fields <;> simp
  intCast_ofNat n := by apply QuinticAlgebra.ext_fields <;> simp
  intCast_negSucc n := by apply QuinticAlgebra.ext_fields <;> simp
  mul_assoc x y z := by apply QuinticAlgebra.ext_fields <;> simp <;> ring
  one_mul x := by apply QuinticAlgebra.ext_fields <;> simp
  mul_one x := by apply QuinticAlgebra.ext_fields <;> simp
  zero_mul x := by apply QuinticAlgebra.ext_fields <;> simp
  mul_zero x := by apply QuinticAlgebra.ext_fields <;> simp
  left_distrib x y z := by apply QuinticAlgebra.ext_fields <;> simp <;> ring
  right_distrib x y z := by apply QuinticAlgebra.ext_fields <;> simp <;> ring
  mul_comm x y := by apply QuinticAlgebra.ext_fields <;> simp <;> ring

end QuinticAlgebra
end Certificates
end

section
namespace Certificates

abbrev Field243 := QuinticAlgebra (ZMod 3) 1 1

private def inverseTable243 : List Field243 := [⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 1⟩, ⟨0, 2, 1, 2, 1⟩, ⟨0, 1, 1, 1, 1⟩, ⟨1, 0, 0, 0, 2⟩, ⟨0, 2, 2, 2, 2⟩, ⟨0, 1, 2, 1, 2⟩, ⟨1, 0, 0, 1, 2⟩, ⟨0, 2, 0, 1, 0⟩, ⟨0, 1, 0, 1, 0⟩, ⟨2, 1, 2, 1, 0⟩, ⟨1, 1, 0, 2, 1⟩, ⟨1, 1, 0, 1, 1⟩, ⟨1, 1, 1, 1, 0⟩, ⟨2, 2, 2, 0, 1⟩, ⟨2, 0, 1, 2, 2⟩, ⟨2, 0, 0, 2, 1⟩, ⟨0, 2, 0, 2, 0⟩, ⟨0, 1, 0, 2, 0⟩, ⟨2, 2, 2, 2, 0⟩, ⟨1, 0, 2, 1, 1⟩, ⟨1, 1, 1, 0, 2⟩, ⟨1, 2, 1, 2, 0⟩, ⟨2, 2, 0, 2, 2⟩, ⟨2, 2, 0, 1, 2⟩, ⟨2, 0, 1, 2, 1⟩, ⟨2, 0, 2, 1, 0⟩, ⟨1, 2, 2, 0, 2⟩, ⟨2, 0, 1, 0, 0⟩, ⟨0, 0, 0, 2, 1⟩, ⟨2, 1, 0, 2, 0⟩, ⟨1, 0, 1, 0, 0⟩, ⟨1, 2, 0, 2, 0⟩, ⟨1, 0, 0, 2, 1⟩, ⟨2, 2, 1, 0, 2⟩, ⟨2, 0, 2, 0, 1⟩, ⟨2, 2, 0, 0, 2⟩, ⟨0, 0, 2, 1, 1⟩, ⟨0, 2, 1, 0, 0⟩, ⟨2, 1, 1, 0, 2⟩, ⟨0, 0, 1, 1, 1⟩, ⟨2, 1, 2, 1, 1⟩, ⟨2, 1, 2, 2, 1⟩, ⟨0, 1, 1, 0, 1⟩, ⟨0, 0, 2, 1, 2⟩, ⟨1, 0, 0, 1, 0⟩, ⟨0, 2, 0, 1, 2⟩, ⟨1, 2, 0, 2, 2⟩, ⟨0, 1, 1, 0, 0⟩, ⟨1, 1, 2, 2, 2⟩, ⟨2, 0, 0, 2, 2⟩, ⟨1, 1, 0, 2, 2⟩, ⟨1, 0, 2, 1, 2⟩, ⟨2, 1, 1, 0, 1⟩, ⟨1, 0, 1, 2, 0⟩, ⟨2, 0, 2, 0, 0⟩, ⟨2, 0, 0, 1, 2⟩, ⟨2, 1, 0, 1, 0⟩, ⟨1, 0, 2, 0, 0⟩, ⟨1, 2, 0, 1, 0⟩, ⟨0, 0, 0, 1, 2⟩, ⟨0, 2, 2, 0, 2⟩, ⟨2, 0, 0, 2, 0⟩, ⟨0, 0, 1, 2, 1⟩, ⟨2, 2, 1, 1, 1⟩, ⟨2, 2, 0, 1, 1⟩, ⟨1, 0, 0, 1, 1⟩, ⟨0, 1, 0, 2, 1⟩, ⟨0, 2, 2, 0, 0⟩, ⟨2, 1, 0, 1, 1⟩, ⟨1, 1, 2, 0, 1⟩, ⟨1, 1, 0, 0, 1⟩, ⟨1, 0, 1, 0, 2⟩, ⟨0, 0, 2, 2, 2⟩, ⟨1, 2, 1, 1, 2⟩, ⟨1, 2, 1, 2, 2⟩, ⟨0, 0, 1, 2, 2⟩, ⟨1, 2, 2, 0, 1⟩, ⟨0, 1, 2, 0, 0⟩, ⟨1, 1, 2, 1, 2⟩, ⟨2, 2, 2, 2, 2⟩, ⟨0, 1, 0, 0, 0⟩, ⟨1, 2, 1, 0, 2⟩, ⟨1, 0, 2, 2, 0⟩, ⟨0, 0, 2, 0, 1⟩, ⟨1, 2, 0, 2, 1⟩, ⟨2, 1, 2, 0, 2⟩, ⟨0, 0, 2, 0, 2⟩, ⟨1, 1, 0, 0, 2⟩, ⟨0, 1, 2, 0, 2⟩, ⟨0, 2, 0, 2, 1⟩, ⟨0, 0, 2, 1, 0⟩, ⟨1, 0, 1, 2, 1⟩, ⟨1, 0, 0, 2, 0⟩, ⟨2, 0, 2, 0, 2⟩, ⟨2, 1, 0, 0, 2⟩, ⟨2, 2, 0, 2, 1⟩, ⟨2, 1, 0, 0, 1⟩, ⟨0, 1, 2, 0, 1⟩, ⟨1, 0, 1, 1, 0⟩, ⟨1, 0, 2, 0, 1⟩, ⟨0, 0, 2, 2, 0⟩, ⟨0, 2, 0, 0, 2⟩, ⟨2, 0, 2, 1, 1⟩, ⟨1, 2, 2, 2, 0⟩, ⟨1, 2, 1, 0, 0⟩, ⟨0, 1, 0, 2, 2⟩, ⟨2, 1, 1, 2, 0⟩, ⟨2, 1, 2, 2, 2⟩, ⟨1, 2, 0, 1, 2⟩, ⟨2, 1, 1, 0, 0⟩, ⟨2, 2, 1, 2, 0⟩, ⟨0, 0, 0, 2, 2⟩, ⟨0, 1, 2, 2, 2⟩, ⟨1, 1, 1, 2, 0⟩, ⟨0, 2, 1, 1, 0⟩, ⟨2, 2, 1, 2, 2⟩, ⟨0, 2, 1, 1, 2⟩, ⟨2, 1, 0, 0, 0⟩, ⟨2, 0, 0, 0, 2⟩, ⟨2, 1, 2, 1, 2⟩, ⟨2, 1, 0, 2, 2⟩, ⟨1, 0, 0, 2, 2⟩, ⟨0, 1, 1, 2, 0⟩, ⟨0, 1, 1, 1, 0⟩, ⟨1, 1, 2, 0, 0⟩, ⟨0, 2, 2, 0, 1⟩, ⟨2, 2, 1, 1, 2⟩, ⟨2, 0, 2, 2, 2⟩, ⟨1, 2, 1, 1, 0⟩, ⟨2, 2, 2, 1, 2⟩, ⟨2, 0, 2, 2, 1⟩, ⟨1, 1, 1, 1, 2⟩, ⟨1, 1, 0, 1, 0⟩, ⟨2, 2, 0, 1, 0⟩, ⟨0, 0, 2, 0, 0⟩, ⟨0, 2, 1, 2, 0⟩, ⟨1, 1, 1, 0, 0⟩, ⟨0, 2, 0, 2, 2⟩, ⟨2, 0, 1, 0, 1⟩, ⟨0, 2, 0, 0, 1⟩, ⟨2, 2, 1, 0, 1⟩, ⟨2, 0, 1, 2, 0⟩, ⟨1, 1, 1, 0, 1⟩, ⟨0, 0, 0, 1, 0⟩, ⟨1, 0, 2, 2, 1⟩, ⟨0, 1, 1, 2, 2⟩, ⟨2, 1, 1, 1, 2⟩, ⟨1, 1, 0, 0, 0⟩, ⟨1, 2, 2, 2, 2⟩, ⟨0, 0, 0, 0, 2⟩, ⟨0, 2, 2, 2, 1⟩, ⟨0, 1, 1, 2, 1⟩, ⟨1, 2, 2, 1, 1⟩, ⟨1, 0, 2, 2, 2⟩, ⟨0, 2, 1, 2, 2⟩, ⟨2, 2, 1, 1, 0⟩, ⟨0, 0, 2, 2, 1⟩, ⟨1, 2, 2, 1, 2⟩, ⟨1, 1, 1, 2, 2⟩, ⟨2, 2, 1, 2, 1⟩, ⟨0, 2, 0, 0, 0⟩, ⟨1, 1, 1, 1, 1⟩, ⟨2, 1, 0, 1, 2⟩, ⟨0, 0, 1, 0, 1⟩, ⟨1, 2, 1, 0, 1⟩, ⟨2, 1, 2, 0, 1⟩, ⟨0, 0, 1, 0, 2⟩, ⟨2, 0, 1, 1, 0⟩, ⟨1, 2, 0, 0, 2⟩, ⟨2, 0, 2, 2, 0⟩, ⟨0, 2, 1, 0, 2⟩, ⟨1, 0, 1, 2, 2⟩, ⟨2, 1, 2, 0, 0⟩, ⟨2, 1, 1, 1, 0⟩, ⟨2, 0, 1, 0, 2⟩, ⟨0, 1, 0, 0, 1⟩, ⟨0, 0, 1, 1, 0⟩, ⟨2, 2, 0, 0, 1⟩, ⟨0, 1, 0, 1, 2⟩, ⟨0, 2, 1, 0, 1⟩, ⟨1, 0, 1, 0, 1⟩, ⟨1, 1, 0, 1, 2⟩, ⟨1, 2, 0, 0, 1⟩, ⟨0, 0, 1, 2, 0⟩, ⟨2, 0, 0, 1, 0⟩, ⟨2, 0, 2, 1, 2⟩, ⟨2, 2, 0, 2, 0⟩, ⟨0, 0, 1, 0, 0⟩, ⟨1, 1, 0, 2, 0⟩, ⟨1, 0, 2, 0, 2⟩, ⟨1, 1, 2, 0, 2⟩, ⟨0, 1, 0, 0, 2⟩, ⟨0, 1, 2, 1, 0⟩, ⟨0, 1, 0, 1, 1⟩, ⟨2, 2, 2, 0, 0⟩, ⟨0, 1, 1, 1, 2⟩, ⟨2, 1, 1, 2, 2⟩, ⟨0, 2, 2, 1, 2⟩, ⟨0, 0, 1, 1, 2⟩, ⟨2, 2, 2, 1, 1⟩, ⟨2, 1, 1, 2, 1⟩, ⟨2, 0, 1, 1, 1⟩, ⟨1, 1, 2, 2, 0⟩, ⟨0, 1, 2, 1, 1⟩, ⟨1, 0, 2, 1, 0⟩, ⟨0, 0, 0, 2, 0⟩, ⟨2, 2, 2, 0, 2⟩, ⟨2, 2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1⟩, ⟨2, 1, 1, 1, 1⟩, ⟨2, 0, 1, 1, 2⟩, ⟨1, 2, 2, 2, 1⟩, ⟨0, 2, 2, 1, 1⟩, ⟨0, 2, 0, 1, 1⟩, ⟨1, 2, 1, 1, 1⟩, ⟨1, 2, 2, 1, 0⟩, ⟨0, 0, 0, 1, 1⟩, ⟨2, 2, 2, 1, 0⟩, ⟨0, 2, 1, 1, 1⟩, ⟨2, 1, 0, 2, 1⟩, ⟨1, 1, 2, 1, 0⟩, ⟨1, 2, 2, 0, 0⟩, ⟨0, 2, 2, 2, 0⟩, ⟨0, 1, 1, 0, 2⟩, ⟨2, 2, 1, 0, 0⟩, ⟨1, 1, 1, 2, 1⟩, ⟨2, 2, 2, 2, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, 1, 2, 2, 1⟩, ⟨2, 1, 2, 2, 0⟩, ⟨1, 0, 1, 1, 1⟩, ⟨0, 1, 2, 2, 0⟩, ⟨0, 1, 2, 2, 1⟩, ⟨1, 1, 2, 1, 1⟩, ⟨1, 2, 0, 1, 1⟩, ⟨0, 2, 2, 1, 0⟩, ⟨2, 0, 0, 1, 1⟩, ⟨1, 2, 0, 0, 0⟩, ⟨1, 2, 1, 2, 1⟩, ⟨1, 0, 0, 0, 1⟩]

private def inverseCertificate243 (x : Field243) : Field243 :=
  inverseTable243[x.c0.val + 3*x.c1.val + 9*x.c2.val + 27*x.c3.val + 81*x.c4.val]?.getD 0

private theorem inverseCertificate243_correct : ∀ x : Field243,
    x ≠ 0 → x * inverseCertificate243 x = 1 := by decide +kernel

theorem field243_isField : IsField Field243 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_comm := mul_comm
  mul_inv_cancel {x} hx := ⟨inverseCertificate243 x, inverseCertificate243_correct x hx⟩

noncomputable instance : Field Field243 := field243_isField.toField

theorem square_parker_243 : IsNParker Field243 2 := by
  let powers : List Field243 := [⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 2, 1⟩, ⟨0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 1⟩, ⟨0, 0, 1, 1, 0⟩, ⟨0, 0, 1, 1, 1⟩, ⟨0, 0, 1, 1, 2⟩, ⟨0, 0, 1, 2, 1⟩, ⟨0, 0, 2, 0, 1⟩, ⟨0, 0, 2, 1, 0⟩, ⟨0, 0, 2, 1, 1⟩, ⟨0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, 1⟩, ⟨0, 1, 0, 1, 0⟩, ⟨0, 1, 0, 2, 2⟩, ⟨0, 1, 1, 0, 0⟩, ⟨0, 1, 1, 0, 1⟩, ⟨0, 1, 1, 0, 2⟩, ⟨0, 1, 1, 1, 0⟩, ⟨0, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 2⟩, ⟨0, 1, 1, 2, 0⟩, ⟨0, 1, 2, 0, 1⟩, ⟨0, 1, 2, 0, 2⟩, ⟨0, 1, 2, 1, 0⟩, ⟨0, 1, 2, 2, 1⟩, ⟨0, 2, 0, 0, 1⟩, ⟨0, 2, 0, 1, 0⟩, ⟨0, 2, 0, 1, 2⟩, ⟨0, 2, 0, 2, 1⟩, ⟨0, 2, 0, 2, 2⟩, ⟨0, 2, 1, 0, 0⟩, ⟨0, 2, 1, 1, 0⟩, ⟨0, 2, 1, 1, 1⟩, ⟨0, 2, 1, 2, 1⟩, ⟨0, 2, 1, 2, 2⟩, ⟨0, 2, 2, 1, 1⟩, ⟨0, 2, 2, 1, 2⟩, ⟨1, 0, 0, 0, 0⟩, ⟨1, 0, 0, 1, 0⟩, ⟨1, 0, 0, 1, 2⟩, ⟨1, 0, 0, 2, 2⟩, ⟨1, 0, 1, 0, 0⟩, ⟨1, 0, 1, 0, 1⟩, ⟨1, 0, 1, 0, 2⟩, ⟨1, 0, 1, 2, 2⟩, ⟨1, 0, 2, 0, 1⟩, ⟨1, 0, 2, 1, 1⟩, ⟨1, 0, 2, 2, 0⟩, ⟨1, 0, 2, 2, 2⟩, ⟨1, 1, 0, 0, 0⟩, ⟨1, 1, 0, 0, 1⟩, ⟨1, 1, 0, 0, 2⟩, ⟨1, 1, 0, 1, 0⟩, ⟨1, 1, 0, 1, 1⟩, ⟨1, 1, 0, 1, 2⟩, ⟨1, 1, 0, 2, 0⟩, ⟨1, 1, 0, 2, 1⟩, ⟨1, 1, 1, 0, 0⟩, ⟨1, 1, 1, 1, 0⟩, ⟨1, 1, 1, 1, 1⟩, ⟨1, 1, 1, 2, 0⟩, ⟨1, 1, 1, 2, 2⟩, ⟨1, 1, 2, 0, 0⟩, ⟨1, 1, 2, 0, 2⟩, ⟨1, 1, 2, 1, 1⟩, ⟨1, 1, 2, 1, 2⟩, ⟨1, 1, 2, 2, 1⟩, ⟨1, 2, 0, 1, 0⟩, ⟨1, 2, 0, 2, 0⟩, ⟨1, 2, 0, 2, 1⟩, ⟨1, 2, 1, 0, 0⟩, ⟨1, 2, 1, 0, 1⟩, ⟨1, 2, 1, 0, 2⟩, ⟨1, 2, 1, 1, 1⟩, ⟨1, 2, 1, 2, 1⟩, ⟨1, 2, 1, 2, 2⟩, ⟨1, 2, 2, 0, 2⟩, ⟨1, 2, 2, 1, 0⟩, ⟨1, 2, 2, 1, 1⟩, ⟨1, 2, 2, 1, 2⟩, ⟨1, 2, 2, 2, 1⟩, ⟨1, 2, 2, 2, 2⟩, ⟨2, 0, 0, 0, 1⟩, ⟨2, 0, 0, 0, 2⟩, ⟨2, 0, 0, 1, 0⟩, ⟨2, 0, 0, 1, 2⟩, ⟨2, 0, 0, 2, 2⟩, ⟨2, 0, 1, 0, 0⟩, ⟨2, 0, 1, 0, 1⟩, ⟨2, 0, 1, 1, 2⟩, ⟨2, 0, 1, 2, 0⟩, ⟨2, 0, 1, 2, 1⟩, ⟨2, 0, 2, 1, 0⟩, ⟨2, 0, 2, 1, 2⟩, ⟨2, 0, 2, 2, 0⟩, ⟨2, 0, 2, 2, 1⟩, ⟨2, 0, 2, 2, 2⟩, ⟨2, 1, 0, 0, 0⟩, ⟨2, 1, 0, 0, 1⟩, ⟨2, 1, 0, 0, 2⟩, ⟨2, 1, 0, 1, 1⟩, ⟨2, 1, 0, 2, 1⟩, ⟨2, 1, 0, 2, 2⟩, ⟨2, 1, 1, 0, 0⟩, ⟨2, 1, 1, 0, 2⟩, ⟨2, 1, 1, 1, 0⟩, ⟨2, 1, 2, 1, 0⟩, ⟨2, 1, 2, 2, 0⟩, ⟨2, 1, 2, 2, 1⟩, ⟨2, 2, 0, 1, 1⟩, ⟨2, 2, 1, 0, 2⟩, ⟨2, 2, 1, 1, 0⟩, ⟨2, 2, 1, 1, 1⟩, ⟨2, 2, 1, 2, 0⟩, ⟨2, 2, 2, 0, 1⟩, ⟨2, 2, 2, 0, 2⟩, ⟨2, 2, 2, 1, 2⟩, ⟨2, 2, 2, 2, 1⟩]
  let offsets : List Field243 := [⟨0, 0, 0, 0, 0⟩, ⟨0, 2, 1, 0, 0⟩, ⟨0, 1, 2, 0, 0⟩, ⟨0, 1, 0, 1, 0⟩, ⟨0, 2, 0, 1, 0⟩, ⟨2, 0, 1, 1, 0⟩, ⟨2, 2, 1, 1, 0⟩, ⟨2, 0, 2, 1, 0⟩, ⟨2, 1, 2, 1, 0⟩, ⟨0, 2, 2, 1, 0⟩, ⟨0, 1, 0, 2, 0⟩, ⟨0, 2, 0, 2, 0⟩, ⟨1, 0, 1, 2, 0⟩, ⟨0, 1, 1, 2, 0⟩, ⟨1, 2, 1, 2, 0⟩, ⟨1, 0, 2, 2, 0⟩, ⟨1, 1, 2, 2, 0⟩, ⟨2, 0, 0, 0, 1⟩, ⟨2, 2, 0, 0, 1⟩, ⟨2, 1, 1, 0, 1⟩, ⟨0, 2, 1, 0, 1⟩, ⟨0, 0, 2, 0, 1⟩, ⟨2, 1, 2, 0, 1⟩, ⟨1, 2, 2, 0, 1⟩, ⟨2, 0, 0, 1, 1⟩, ⟨1, 1, 0, 1, 1⟩, ⟨1, 2, 0, 1, 1⟩, ⟨2, 0, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1⟩, ⟨0, 0, 2, 1, 1⟩, ⟨0, 1, 2, 1, 1⟩, ⟨0, 2, 2, 1, 1⟩, ⟨2, 0, 0, 2, 1⟩, ⟨1, 1, 0, 2, 1⟩, ⟨0, 2, 0, 2, 1⟩, ⟨2, 0, 1, 2, 1⟩, ⟨0, 2, 1, 2, 1⟩, ⟨1, 0, 2, 2, 1⟩, ⟨1, 2, 2, 2, 1⟩, ⟨1, 0, 0, 0, 2⟩, ⟨1, 1, 0, 0, 2⟩, ⟨0, 0, 1, 0, 2⟩, ⟨2, 1, 1, 0, 2⟩, ⟨1, 2, 1, 0, 2⟩, ⟨0, 1, 2, 0, 2⟩, ⟨1, 2, 2, 0, 2⟩, ⟨1, 0, 0, 1, 2⟩, ⟨0, 1, 0, 1, 2⟩, ⟨2, 2, 0, 1, 2⟩, ⟨2, 0, 1, 1, 2⟩, ⟨2, 1, 1, 1, 2⟩, ⟨1, 0, 2, 1, 2⟩, ⟨0, 1, 2, 1, 2⟩, ⟨1, 0, 0, 2, 2⟩, ⟨2, 1, 0, 2, 2⟩, ⟨2, 2, 0, 2, 2⟩, ⟨0, 0, 1, 2, 2⟩, ⟨0, 1, 1, 2, 2⟩, ⟨0, 2, 1, 2, 2⟩, ⟨1, 0, 2, 2, 2⟩, ⟨0, 2, 2, 2, 2⟩]
  apply isNParker_of_finite_supersets_bool 2 powers offsets
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Certificates
end

section
open Certificates

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem squareParker_of_card_exception
    (hq : Fintype.card F ∈ ([3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27, 31, 43, 47, 67, 243] : List ℕ)) : IsParker F := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · apply squareParker_of_card_small
    simp [hq]
  · apply squareParker_of_card_small
    simp [hq]
  · apply squareParker_of_card_small
    simp [hq]
  · apply squareParker_of_card_small
    simp [hq]
  · apply squareParker_of_card_small
    simp [hq]
  · apply squareParker_of_card_small
    simp [hq]
  · letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    exact (isNParker_iff_zmod_of_card_eq hq 2).mpr square_parker_17
  · letI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    exact (isNParker_iff_zmod_of_card_eq hq 2).mpr square_parker_19
  · letI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
    exact (isNParker_iff_zmod_of_card_eq hq 2).mpr square_parker_23
  · have hc : Fintype.card F = Fintype.card Field25 := by simpa using hq
    exact (isNParker_iff_of_card_eq hc 2).mpr square_parker_25
  · have hc : Fintype.card F = Fintype.card Field27 := by simpa using hq
    exact (isNParker_iff_of_card_eq hc 2).mpr square_parker_27
  · letI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
    exact (isNParker_iff_zmod_of_card_eq hq 2).mpr square_parker_31
  · letI : Fact (Nat.Prime 43) := ⟨by norm_num⟩
    exact (isNParker_iff_zmod_of_card_eq hq 2).mpr square_parker_43
  · letI : Fact (Nat.Prime 47) := ⟨by norm_num⟩
    exact (isNParker_iff_zmod_of_card_eq hq 2).mpr square_parker_47
  · letI : Fact (Nat.Prime 67) := ⟨by norm_num⟩
    exact (isNParker_iff_zmod_of_card_eq hq 2).mpr square_parker_67
  · have hc : Fintype.card F = Fintype.card Field243 := by simpa using hq
    exact (isNParker_iff_of_card_eq hc 2).mpr square_parker_243

end

section

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem quadraticChar_abs_le_one (a : F) : |(quadraticChar F a : ℝ)| ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · rcases quadraticChar_dichotomy ha with h | h <;> simp [h]

theorem quadraticChar_affine_product_sum {ι : Type*} [Fintype ι]
    (coeff : ι → F) (hcoeff : ∀ i, coeff i ≠ 0) :
    (∑ t : F, quadraticChar F (∏ i, (1 + coeff i * t))) =
      quadraticChar F (∏ i, coeff i) *
        ∑ t : F, quadraticChar F (∏ i, (t - -(coeff i)⁻¹)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← map_mul, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [sub_neg_eq_add, mul_add, mul_inv_cancel₀ (hcoeff i), add_comm]

theorem quadraticChar_affine_sum (hodd : ringChar F ≠ 2)
    {a : F} (ha : a ≠ 0) :
    ∑ t : F, quadraticChar F (1 + a * t) = 0 := by
  have hfactor (t : F) : 1 + a * t = a * (t - -a⁻¹) := by
    simp [sub_neg_eq_add, mul_add, mul_inv_cancel₀ ha, add_comm]
  simp_rw [hfactor, map_mul, ← Finset.mul_sum,
    quadraticChar_linear_shift_sum hodd, mul_zero]

theorem quadraticChar_affine_pair_sum (hodd : ringChar F ≠ 2)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∑ t : F, quadraticChar F ((1 + a * t) * (1 + b * t)) =
      -quadraticChar F (a * b) := by
  have hfactor (t : F) : (1 + a * t) * (1 + b * t) =
      (a * b) * ((t - -a⁻¹) * (t - -b⁻¹)) := by
    have h1 : 1 + a * t = a * (t - -a⁻¹) := by
      simp [sub_neg_eq_add, mul_add, mul_inv_cancel₀ ha, add_comm]
    have h2 : 1 + b * t = b * (t - -b⁻¹) := by
      simp [sub_neg_eq_add, mul_add, mul_inv_cancel₀ hb, add_comm]
    rw [h1, h2]
    ring
  have hne : -a⁻¹ ≠ -b⁻¹ := by simpa using hab
  simp_rw [hfactor, map_mul]
  rw [← Finset.mul_sum]
  simp_rw [← map_mul]
  rw [quadraticChar_two_root_sum hodd hne]
  ring

theorem HasSplitQuadraticWeilBound.affine
    (hWeil : HasSplitQuadraticWeilBound F)
    {ι : Type*} [Fintype ι] (coeff : ι → F)
    (hpos : 0 < Fintype.card ι) (hinj : Function.Injective coeff)
    (hcoeff : ∀ i, coeff i ≠ 0) :
    |((∑ t : F, quadraticChar F (∏ i, (1 + coeff i * t)) : ℤ) : ℝ)| ≤
      (Fintype.card ι - 1 : ℕ) * Real.sqrt (Fintype.card F : ℝ) := by
  classical
  let e := (Fintype.equivFin ι).symm
  have hrootinj : Function.Injective (fun i : Fin (Fintype.card ι) => -(coeff (e i))⁻¹) := by
    intro i j hij
    apply e.injective
    apply hinj
    simpa using hij
  have h := hWeil (Fintype.card ι) (fun i => -(coeff (e i))⁻¹) hpos hrootinj
  have hprod (t : F) :
      (∏ i : Fin (Fintype.card ι), (t - -(coeff (e i))⁻¹)) =
        ∏ i : ι, (t - -(coeff i)⁻¹) := e.prod_comp (fun i : ι => t - -(coeff i)⁻¹)
  simp_rw [hprod] at h
  have hnorm :
      |((∑ t : F, quadraticChar F (∏ i, (t - -(coeff i)⁻¹)) : ℤ) : ℝ)| ≤
        (Fintype.card ι - 1 : ℕ) * Real.sqrt (Fintype.card F : ℝ) := by
    simpa only [← Int.cast_sum, Complex.norm_intCast] using h
  rw [quadraticChar_affine_product_sum coeff hcoeff, Int.cast_mul, abs_mul]
  calc
    _ ≤ 1 * |((∑ t : F, quadraticChar F (∏ i, (t - -(coeff i)⁻¹)) : ℤ) : ℝ)| :=
      mul_le_mul_of_nonneg_right (quadraticChar_abs_le_one _) (abs_nonneg _)
    _ ≤ _ := by simpa using hnorm

end

section
namespace LN97

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem quadratic_sum_eq_solutionCount_sub_card
    (hodd : ringChar F ≠ 2) (f : Polynomial F) :
    (∑ x : F, quadraticChar F (f.eval x)) =
      (stepanovSolutionCount 2 f : ℤ) - Fintype.card F := by
  have hfiber (x : F) :
      ((Finset.univ.filter (fun y : F => y ^ 2 = f.eval x)).card : ℤ) =
        quadraticChar F (f.eval x) + 1 := by
    simpa using quadraticChar_card_sqrts hodd (f.eval x)
  rw [stepanovSolutionCount_eq_sum, Nat.cast_sum]
  simp_rw [hfiber]
  simp [Finset.sum_add_distrib]

theorem coarse_quadratic_bound_of_simple_root
    (hodd : ringChar F ≠ 2) (f : Polynomial F) {a : F}
    (ha : f.rootMultiplicity a = 1)
    (hq : 200 * f.natDegree ^ 2 ≤ Fintype.card F) :
    |((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ)| <
      4 * f.natDegree * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Fintype.card F) := by
  have hmq : 2 ∣ Fintype.card F - 1 := by
    have h := FiniteField.odd_card_of_char_ne_two hodd
    omega
  have hk : 0 < f.natDegree := by
    by_contra! hn
    have hf := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)
    rw [hf, Polynomial.rootMultiplicity_C] at ha
    omega
  have hirr := kummerAbsolutelyIrreducible_of_simple_root (by norm_num : 0 < 2) ha
  have h := ln97_6_53 (by norm_num : 2 ≤ 2) hmq f hk hirr (by simpa using hq)
  rw [quadratic_sum_eq_solutionCount_sub_card hodd f, Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast]
  exact h

end LN97

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

end

section
namespace LN97

open scoped BigOperators Classical
open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem quadratic_split_sum_uniform_coarse
    (hodd : ringChar F ≠ 2) {r : ℕ} (roots : Fin r → F) (hr : 0 < r)
    (hinj : Function.Injective roots) :
    ‖∑ x : F, ((quadraticChar F (∏ i, (x - roots i)) : ℤ) : ℂ)‖ ≤
      (200 * (r : ℝ) ^ 2 + 12 * r) * Real.sqrt (Fintype.card F : ℝ) := by
  have hC : 0 ≤ 200 * (r : ℝ) ^ 2 + 12 * r := by positivity
  by_cases hq : 200 * r ^ 2 ≤ Fintype.card F
  · let f : Polynomial F := ∏ i, (X - C (roots i))
    have hdegree : f.natDegree = r := by
      dsimp [f]
      rw [natDegree_prod_of_monic]
      · simp
      · intro i _
        exact monic_X_sub_C _
    have ha : f.rootMultiplicity (roots ⟨0, hr⟩) = 1 :=
      rootMultiplicity_prod_distinct_linear Finset.univ roots
        (fun _ _ _ _ h => hinj h) (Finset.mem_univ _)
    have h := coarse_quadratic_bound_of_simple_root hodd f ha (by simpa [hdegree] using hq)
    have heval (x : F) : f.eval x = ∏ i, (x - roots i) := by simp [f, eval_prod]
    simp only [heval, hdegree] at h
    rw [← Int.cast_sum, Complex.norm_intCast]
    have htwo : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
      rw [← mul_sqrt_eq_rpow_three_halves 2 (by norm_num)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
    calc
      _ ≤ 4 * r * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Fintype.card F) := h.le
      _ ≤ 4 * r * 3 * Real.sqrt (Fintype.card F) := by gcongr
      _ ≤ _ := by nlinarith [Real.sqrt_nonneg (Fintype.card F : ℝ), sq_nonneg (r : ℝ)]
  · have htriv : ‖∑ x : F, ((quadraticChar F (∏ i, (x - roots i)) : ℤ) : ℂ)‖ ≤
        (Fintype.card F : ℝ) := by
      calc
        _ ≤ ∑ x : F, ‖((quadraticChar F (∏ i, (x - roots i)) : ℤ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _x : F, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          rw [Complex.norm_intCast]
          exact quadraticChar_abs_le_one _
        _ = _ := by simp
    have hsmall : (Fintype.card F : ℝ) ≤ 200 * (r : ℝ) ^ 2 := by exact_mod_cast (not_le.mp hq).le
    have hsqrt : 1 ≤ Real.sqrt (Fintype.card F : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))
    calc
      _ ≤ (Fintype.card F : ℝ) := htriv
      _ ≤ 200 * (r : ℝ) ^ 2 + 12 * r := by nlinarith
      _ ≤ _ := le_mul_of_one_le_right hC hsqrt


theorem sharp_quadratic_weil (hodd : ringChar F ≠ 2) : HasSplitQuadraticWeilBound F := by
  intro r roots hr hinj
  let chars : Fin r → MulChar F ℂ := fun _ => quadraticCharC F
  have hchars : ∃ j, chars j ≠ 1 := ⟨⟨0, hr⟩, quadraticCharC_ne_one hodd⟩
  obtain ⟨d, alpha, hd, htrace⟩ :=
    splitLTrace_exists_powerSum_representation roots hinj chars hchars
  let B := Real.sqrt (Fintype.card F : ℝ)
  have hB : 0 < B := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := F))
  have hbound (s : ℕ) (hs : 0 < s) :
      ‖∑ i, alpha i ^ s‖ ≤ (200 * (r : ℝ) ^ 2 + 12 * r) * B ^ s := by
    letI : NeZero s := ⟨Nat.ne_of_gt hs⟩
    obtain ⟨p, hp⟩ := CharP.exists F
    letI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
    let E := FiniteField.Extension F p s
    letI : Fintype E := Fintype.ofFinite E
    letI : DecidableEq E := Classical.decEq E
    have hoddE : ringChar E ≠ 2 := by rwa [← Algebra.ringChar_eq F E]
    let eroots : Fin r → E := fun i => algebraMap F E (roots i)
    have hei : Function.Injective eroots := (algebraMap F E).injective.comp hinj
    have hsum : splitExtensionSum (E := E) roots chars = -(∑ i, alpha i ^ s) := by
      rw [← splitLTrace_eq_extensionSum roots hinj chars hchars,
        show Module.finrank F E = s from FiniteField.finrank_extension F p s]
      exact htrace s hs
    have heval : splitExtensionSum (E := E) roots chars =
        ∑ x : E, ((quadraticChar E (∏ i, (x - eroots i)) : ℤ) : ℂ) := by
      simp only [splitExtensionSum, chars, normLift_quadraticCharC hodd,
        quadraticCharC_apply, map_prod, Int.cast_prod, eroots]
    have hcard : Fintype.card E = Fintype.card F ^ s := by
      simpa only [Fintype.card_eq_nat_card] using FiniteField.natCard_extension F p s
    calc
      _ = ‖splitExtensionSum (E := E) roots chars‖ := by rw [hsum, norm_neg]
      _ ≤ (200 * (r : ℝ) ^ 2 + 12 * r) * Real.sqrt (Fintype.card E : ℝ) := by
        rw [heval]
        exact quadratic_split_sum_uniform_coarse hoddE eroots hr hei
      _ = _ := by rw [hcard, Nat.cast_pow, sqrt_nat_pow]
  have hfirst : (∑ x : F, ((quadraticChar F (∏ i, (x - roots i)) : ℤ) : ℂ)) =
      -(∑ i, alpha i) := by
    have h := htrace 1 (by norm_num)
    rw [splitLTrace_one roots hinj chars hchars] at h
    simpa only [chars, quadraticCharC_apply, map_prod, Int.cast_prod, pow_one] using h
  rw [hfirst, norm_neg]
  calc
    ‖∑ i, alpha i‖ ≤ ∑ i, ‖alpha i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum fun i _ => ln97_6_55 alpha hB hbound i
    _ = (d : ℝ) * B := by simp
    _ ≤ (r - 1 : ℕ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hB.le

end LN97
end

section
namespace Square3

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem centerOne_square_parameters_card_gt_nine
    (hodd : ringChar F ≠ 2)
    (hCount : HasCenterOneSquareCountBound F)
    (hq : 553736 ≤ Fintype.card F) :
    ∃ b : F,
      CenterOneGoodB b ∧ 9 < (centerOnePowerParameters 2 b).card := by
  have hq7 : 7 < Fintype.card F := by omega
  obtain ⟨b, hb⟩ := exists_centerOneGoodB (F := F) hodd hq7
  have hlower := hCount b hb
  have hnum := centerOne_numeric_bound hq
  have hstrict :
      (2304 : ℝ) <
        (Fintype.card F : ℝ) - 28 -
          741 * Real.sqrt (Fintype.card F : ℝ) := by
    linarith
  have hmul :
      (2304 : ℝ) < 256 * ((centerOnePowerParameters 2 b).card : ℝ) :=
    lt_of_lt_of_le hstrict hlower
  have hcardR :
      (9 : ℝ) < ((centerOnePowerParameters 2 b).card : ℝ) := by
    nlinarith
  have hcard : 9 < (centerOnePowerParameters 2 b).card := by
    exact_mod_cast hcardR
  exact ⟨b, hb, hcard⟩

theorem exists_centerOne_magic_of_squares_of_count_bound
    (hodd : ringChar F ≠ 2)
    (hCount : HasCenterOneSquareCountBound F)
    (hq : 553736 ≤ Fintype.card F) :
    ∃ M : Square3 F, IsMagicOfPowers 2 M := by
  obtain ⟨b, hb, hcard⟩ :=
    centerOne_square_parameters_card_gt_nine
      (F := F) hodd hCount hq
  obtain ⟨t, htpow, htbad⟩ :=
    exists_power_parameter_outside_bad (F := F) hcard
  exact exists_centerOne_magic_of_powers_of_parameter
    (F := F) 2 hb htpow htbad

end Square3
end

section

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def affineSquareWeight (coeff : Fin 8 → F) (t : F) : ℝ :=
  ∏ i, (1 + (quadraticChar F (1 + coeff i * t) : ℝ))

private noncomputable def squareMinorLower (q : ℝ) (error : ℕ → ℝ) (r : ℕ) : ℝ :=
  if r = 0 then q else if r = 1 then 0 else if r = 2 then -1
  else -error r

private theorem square_minor_lower (hodd : ringChar F ≠ 2)
    (error : ℕ → ℝ)
    (coeff : Fin 8 → F) (hinj : Function.Injective coeff)
    (hnonzero : ∀ i, coeff i ≠ 0)
    (hlarge : ∀ s : Finset (Fin 8), 3 ≤ s.card →
      |((∑ t : F, quadraticChar F (∏ i ∈ s, (1 + coeff i * t)) : ℤ) : ℝ)| ≤ error s.card)
    (s : Finset (Fin 8)) :
    squareMinorLower (Fintype.card F) error s.card ≤
      ((∑ t : F, quadraticChar F (∏ i ∈ s, (1 + coeff i * t)) : ℤ) : ℝ) := by
  classical
  by_cases h0 : s.card = 0
  · have hs : s = ∅ := Finset.card_eq_zero.mp h0
    simp [hs, squareMinorLower]
  by_cases h1 : s.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.card_singleton, squareMinorLower, Finset.prod_singleton]
    rw [quadraticChar_affine_sum hodd (hnonzero i)]
    norm_num
  by_cases h2 : s.card = 2
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
    have hc : coeff i ≠ coeff j := fun h => hij (hinj h)
    simp only [Finset.prod_pair hij, quadraticChar_affine_pair_sum hodd
      (hnonzero i) (hnonzero j) hc, Int.cast_neg]
    rw [show ({i, j} : Finset (Fin 8)).card = 2 by simp [hij]]
    simp only [squareMinorLower, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true]
    have h := (abs_le.mp (quadraticChar_abs_le_one (coeff i * coeff j))).2
    linarith
  · simpa only [squareMinorLower, h0, h1, h2, ite_false] using
      (abs_le.mp (hlarge s (by omega))).1

theorem affineSquareWeight_sum_lower_with_error
    (hodd : ringChar F ≠ 2) (error : ℕ → ℝ)
    (coeff : Fin 8 → F) (hinj : Function.Injective coeff)
    (hnonzero : ∀ i, coeff i ≠ 0)
    (hlarge : ∀ s : Finset (Fin 8), 3 ≤ s.card →
      |((∑ t : F, quadraticChar F (∏ i ∈ s, (1 + coeff i * t)) : ℤ) : ℝ)| ≤ error s.card) :
    (Fintype.card F : ℝ) - 28 -
      (∑ r ∈ Finset.range 9, if 3 ≤ r then (Nat.choose 8 r : ℝ) * error r else 0) ≤
        ∑ t : F, affineSquareWeight coeff t := by
  classical
  have hexpand : (∑ t : F, affineSquareWeight coeff t) =
      ∑ s ∈ (Finset.univ : Finset (Fin 8)).powerset,
        ((∑ t : F, quadraticChar F (∏ i ∈ s, (1 + coeff i * t)) : ℤ) : ℝ) := by
    conv_lhs => simp only [affineSquareWeight, Finset.prod_one_add]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Int.cast_sum, map_prod, Int.cast_prod]
  rw [hexpand]
  calc
    _ = ∑ s ∈ (Finset.univ : Finset (Fin 8)).powerset,
        squareMinorLower (Fintype.card F) error s.card := by
      rw [Finset.sum_powerset_apply_card]
      norm_num [squareMinorLower, Finset.sum_range_succ, Nat.choose]
      ring
    _ ≤ _ := Finset.sum_le_sum fun s _ =>
      square_minor_lower hodd error coeff hinj hnonzero hlarge s

theorem affineSquareWeight_sum_lower
    (hodd : ringChar F ≠ 2) (hWeil : HasSplitQuadraticWeilBound F)
    (coeff : Fin 8 → F) (hinj : Function.Injective coeff)
    (hnonzero : ∀ i, coeff i ≠ 0) :
    (Fintype.card F : ℝ) - 28 - 741 * Real.sqrt (Fintype.card F : ℝ) ≤
      ∑ t : F, affineSquareWeight coeff t := by
  have h := affineSquareWeight_sum_lower_with_error hodd
    (fun r => (r - 1 : ℕ) * Real.sqrt (Fintype.card F : ℝ)) coeff hinj hnonzero ?_
  · convert h using 1
    norm_num [Finset.sum_range_succ, Nat.choose]
    ring
  · intro s hs
    have h := hWeil.affine (fun i : s => coeff i)
      (by simpa using (show 0 < s.card by omega))
      (fun i j hij => Subtype.ext (hinj hij)) (fun i => hnonzero i)
    have hprod (t : F) : (∏ i : s, (1 + coeff i * t)) =
        ∏ i ∈ s, (1 + coeff i * t) :=
      Finset.prod_coe_sort s (fun i => 1 + coeff i * t)
    simpa only [Fintype.card_coe, hprod] using h

theorem affineSquareWeight_le_indicator (coeff : Fin 8 → F) (t : F) :
    affineSquareWeight coeff t ≤
      if ∀ i, IsSquare (1 + coeff i * t) then (256 : ℝ) else 0 := by
  classical
  by_cases h : ∀ i, IsSquare (1 + coeff i * t)
  · rw [if_pos h]
    calc
      _ ≤ ∏ _i : Fin 8, (2 : ℝ) := by
        apply Finset.prod_le_prod
        · intro i _
          have hl := (abs_le.mp (quadraticChar_abs_le_one (1 + coeff i * t))).1
          linarith
        · intro i _
          have hu := (abs_le.mp (quadraticChar_abs_le_one (1 + coeff i * t))).2
          linarith
      _ = _ := by norm_num
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hchi := quadraticChar_neg_one_iff_not_isSquare.mpr hi
    have hz : affineSquareWeight coeff t = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hchi]
    exact hz.le

namespace Square3

def centerOneNoncenterCoeff (b : F) (i : Fin 8) : F :=
  centerOneCoeff b ((4 : Fin 9).succAbove i)

omit [DecidableEq F] in
theorem noncenter_squares_iff_mem (b t : F) :
    (∀ i, IsSquare (1 + centerOneNoncenterCoeff b i * t)) ↔
      t ∈ centerOnePowerParameters 2 b := by
  rw [mem_centerOnePowerParameters]
  constructor
  · intro h k
    rw [isNthPower_two_iff_isSquare]
    by_cases hk : k = 4
    · subst k
      simp [centerOneCoeff]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
      exact h i
  · intro h i
    exact (isNthPower_two_iff_isSquare _).mp (h ((4 : Fin 9).succAbove i))

theorem hasCenterOneSquareCountBound_of_weil
    (hodd : ringChar F ≠ 2) (hWeil : HasSplitQuadraticWeilBound F) :
    HasCenterOneSquareCountBound F := by
  classical
  intro b hb
  have hinj : Function.Injective (centerOneNoncenterCoeff b) :=
    hb.comp Fin.succAbove_right_injective
  have hnz (i : Fin 8) : centerOneNoncenterCoeff b i ≠ 0 :=
    centerOneCoeff_ne_zero_of_good hb (Fin.succAbove_ne _ _)
  calc
    _ ≤ ∑ t : F, affineSquareWeight (centerOneNoncenterCoeff b) t :=
      affineSquareWeight_sum_lower hodd hWeil _ hinj hnz
    _ ≤ ∑ t : F, if t ∈ centerOnePowerParameters 2 b then (256 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro t _
      simpa only [noncenter_squares_iff_mem] using
        affineSquareWeight_le_indicator (centerOneNoncenterCoeff b) t
    _ = _ := by
      rw [Finset.sum_ite_mem]
      simp [mul_comm]

end Square3

namespace Square3

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem hasCenterOneSquareCountBound (hodd : ringChar F ≠ 2) :
    HasCenterOneSquareCountBound F :=
  hasCenterOneSquareCountBound_of_weil hodd (LN97.sharp_quadratic_weil hodd)

theorem exists_centerOne_magic_of_squares_of_card_ge_553736
    (hodd : ringChar F ≠ 2) (hq : 553736 ≤ Fintype.card F) :
    ∃ M : Square3 F, IsMagicOfPowers 2 M :=
  exists_centerOne_magic_of_squares_of_count_bound hodd
    (hasCenterOneSquareCountBound hodd) hq

theorem not_isParker_of_card_ge_553736
    (hodd : ringChar F ≠ 2) (hq : 553736 ≤ Fintype.card F) : ¬ IsParker F := by
  intro hP
  exact hP (exists_centerOne_magic_of_squares_of_card_ge_553736 hodd hq)

end Square3
end

section

open Certificates

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem squareParker_iff_of_char_ne_two (hodd : ringChar F ≠ 2) :
    IsParker F ↔ Fintype.card F ∈
      ([3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27, 31, 43, 47, 67, 243] : List ℕ) := by
  constructor
  · intro h
    
    have hq : Fintype.card F < 553736 := by
      by_contra hq
      exact Square3.not_isParker_of_card_ge_553736 hodd (by omega) h
    
    have hcardodd := FiniteField.odd_card_of_char_ne_two hodd
    have hm : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by omega
    rcases hm with hm | hm
    · have hc := (squareParker_iff_of_card_mod_four_one hm).mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      omega
    · have he : Fintype.card F ∈ q3Exceptions := by
        by_contra he
        
        obtain hp | hx := q3_prime_power_coverage hq (FiniteField.isPrimePow_card F) hm
        · exact not_squareParker_of_prime_card_q3 hp hq hm he h
        · have hn27 : Fintype.card F ≠ 27 := fun h27 => he (by simp [q3Exceptions, h27])
          have hn243 : Fintype.card F ≠ 243 := fun h243 => he (by simp [q3Exceptions, h243])
          have hw : Fintype.card F ∈
              ([343, 1331, 2187, 6859, 12167, 16807, 19683, 29791, 79507, 103823,
                161051, 177147, 205379, 300763, 357911, 493039] : List ℕ) := by
            simpa only [List.mem_cons, List.not_mem_nil, or_false, hn27, hn243, false_or] using hx
          exact not_squareParker_of_card_q3_extension hw h
      simp only [q3Exceptions, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
      omega
  · exact squareParker_of_card_exception

end

private def fromArray {F : Type*} (M : Fin 3 → Fin 3 → F) : Square3 F :=
  ⟨M 0 0, M 0 1, M 0 2, M 1 0, M 1 1, M 1 2, M 2 0, M 2 1, M 2 2⟩

private theorem entries_fromArray {F : Type*} (M : Fin 3 → Fin 3 → F)
    (i j : Fin 3) :
    (fromArray M).entries (finProdFinEquiv (i, j)) = M i j := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem parker_iff_array (F : Type*) [Field F] :
    IsParker F ↔ OMA.S_oeis_a308838.IsParker F := by
  apply not_congr
  constructor
  · rintro ⟨M, hmagic, hdist, hpow⟩
    let f : Fin 3 → Fin 3 → F := fun i j => M.entries (finProdFinEquiv (i, j))
    refine ⟨f, ?_, ?_, ?_⟩
    · exact hdist.comp finProdFinEquiv.injective
    · intro i j
      obtain ⟨x, hx⟩ := hpow (finProdFinEquiv (i, j))
      exact (isSquare_iff_exists_sq _).mpr ⟨x, hx.symm⟩
    · obtain ⟨hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩ := hmagic
      exact ⟨by intro i; fin_cases i; exacts [rfl, hr1.symm, hr2.symm],
        by intro j; fin_cases j; exacts [hc0.symm, hc1.symm, hc2.symm],
        hd0.symm, hd1.symm⟩
  · rintro ⟨M, hdist, hsq, hmagic⟩
    obtain ⟨hr, hc, hd0, hd1⟩ := hmagic
    refine ⟨fromArray M, ?_, ?_, ?_⟩
    · exact ⟨(hr 1).symm, (hr 2).symm, (hc 0).symm, (hc 1).symm, (hc 2).symm,
        hd0.symm, hd1.symm⟩
    · intro a b hab
      obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := 3) (n := 3)).surjective a
      obtain ⟨⟨k, l⟩, rfl⟩ := (finProdFinEquiv (m := 3) (n := 3)).surjective b
      rw [entries_fromArray, entries_fromArray] at hab
      exact congrArg finProdFinEquiv (hdist hab)
    · intro a
      obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := 3) (n := 3)).surjective a
      rw [entries_fromArray]
      obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq _).mp (hsq i j)
      exact ⟨x, hx.symm⟩

end Proof_S_oeis_a308838

theorem OMA.solution : type_of% @OMA.S_oeis_a308838.main := by
  intro F _ _ hodd
  classical
  rw [← Proof_S_oeis_a308838.parker_iff_array,
    Proof_S_oeis_a308838.squareParker_iff_of_char_ne_two hodd]
  simp only [OMA.S_oeis_a308838.known, Finset.mem_insert, Finset.mem_singleton,
    List.mem_cons, List.not_mem_nil, or_false]
