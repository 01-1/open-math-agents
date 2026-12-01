import Mathlib.Data.Nat.Basic

/-!
# A306517 — the explicit binary regular-language family

A. H. M. Smeets gives the productions T → 1010010 T | 101 and conjectures
that every word 10 T 00 belongs to A306517. The entry defines a term by its
10…00 shape, its eventual nonpalindromic four-phase behaviour under binary
reverse-and-add, and its absence from every smaller starting value's trajectory.
Infinitely many seeds are the stated consequence. An orbit is followed until
a palindrome, as usual in reverse-and-add. A positive word ending in zero is
read as an ordinary integer when reversed.

The four phases below use exactly the four pairs of affixes and mirrored
growth rules displayed in the source. Allowing a finite lead-in implements
“results in”; the four fixed terminal words may depend on the orbit. Here a
cycle is the repeating digit pattern, since reverse-and-add is increasing.

Scope: the separate conjecture about deriving *all* sequence terms from
unspecified terminal words is not the regular-language inclusion. The
author's remark about other powers-of-two bases specifies no productions or
inclusion there. Neither is asserted here. This file proposes the fully
specified binary family for human review as an individual conjecture.

Source: https://oeis.org/A306517 (comments and sequence name).
Credit: @qingzhumengxiao
-/

namespace OMA.S_oeis_a306517

abbrev Word := List Bool

def value : Word → Nat
  | [] => 0
  | b :: w => (if b then 1 else 0) * 2 ^ w.length + value w

/-- Reverse the indicated number of low bits, using an initially zero accumulator. -/
def revAux : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | k+1, n, a => revAux k (n/2) (2*a+n%2)

def reverseBinary (n : Nat) : Nat :=
  revAux (if n = 0 then 0 else n.log2+1) n 0

def iterateRA (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => let u := iterateRA n k; u + reverseBinary u

def reaches (m n : Nat) : Prop :=
  ∃ k : Nat, iterateRA m k = n ∧
    ∀ i : Fin k, iterateRA m i.val ≠ reverseBinary (iterateRA m i.val)

def grew (p : Word) (b : Bool) (j : Nat) (core s : Word) : Word :=
  p ++ List.replicate j b ++ core ++ List.replicate j (!b) ++ s

def fourPhases (n : Nat) : Prop :=
  (∀ i, iterateRA n i ≠ reverseBinary (iterateRA n i)) ∧
  ∃ t : Nat, ∃ a b c d : Word, ∀ j : Nat,
    iterateRA n (t+4*j) =
      value (grew [true,false] true j a [false,false]) ∧
    iterateRA n (t+4*j+1) =
      value (grew [true,true] false j b [false,true]) ∧
    iterateRA n (t+4*j+2) =
      value (grew [true,false] true j c [false,false,false]) ∧
    iterateRA n (t+4*j+3) =
      value (grew [true,true] false j d [true,false,true])

def member (w : Word) : Prop :=
  (∃ v : Word, w = [true,false] ++ v ++ [false,false]) ∧
  fourPhases (value w) ∧
  ¬ ∃ m, 0 < m ∧ m < value w ∧ reaches m (value w)

def regularTail : Nat → Word
  | 0 => [true,false,true]
  | k+1 => [true,false,true,false,false,true,false] ++ regularTail k

def regularWord (k : Nat) : Word := [true,false] ++ regularTail k ++ [false,false]

theorem main :
    (∀ k : Nat, member (regularWord k)) ∧
    (∀ bound : Nat, ∃ w : Word, bound < value w ∧ member w) := by
  sorry

end OMA.S_oeis_a306517
