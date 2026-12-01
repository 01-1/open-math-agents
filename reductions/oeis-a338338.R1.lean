import OMAStatements.S_oeis_a338338
import Mathlib

/-!
# Reduction R1 for OEIS A338338

The target `OMA.S_oeis_a338338.main` says that every lexicographically least valid
sequence is a bijection from the positive integers onto the positive integers.
Recall that `Set.BijOn a (Set.Ici 1) (Set.Ici 1)` unfolds to the conjunction of
`Set.MapsTo`, `Set.InjOn` and `Set.SurjOn`.

The reduction splits the target into the two genuinely different halves:

* `H1` (provable): the sequence maps positive integers to positive integers and is
  injective on them. This is a direct consequence of the `Valid` predicate, which
  requires all values at indices `n >= 1` to be positive and the sequence to be
  injective there. It is proved below as `h1_holds`.
* `H2` (open core): the sequence is surjective onto the positive integers, i.e. every
  positive integer occurs. This is the arithmetic content of the OEIS conjecture: the
  local run-of-three rule must not leave any value permanently unused.

`main` assembles the three components of `Set.BijOn` from `H1` and `H2`.
-/

open OMA.S_oeis_a338338

namespace OMA.R_oeis_a338338_R1

/-- The positive-image and injectivity part of `Set.BijOn`, derived from `Valid`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a →
    Set.MapsTo a (Set.Ici 1) (Set.Ici 1) ∧ Set.InjOn a (Set.Ici 1)

/-- The open core: a lexicographically least valid sequence hits every positive integer. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → Set.SurjOn a (Set.Ici 1) (Set.Ici 1)

/-- `H1` holds: positivity and injectivity are exactly the first two conjuncts of
`Valid`, and `LexLeast` provides `Valid`. -/
lemma h1_holds : H1 := by
  intro a ha
  have hvalid : Valid a := ha.1
  refine ⟨?_, hvalid.2.1⟩
  intro n hn
  exact Set.mem_Ici.mpr (Nat.succ_le_of_lt (hvalid.1 n hn))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338338.main := by
  intro h1 h2 a ha
  exact ⟨(h1 a ha).1, (h1 a ha).2, h2 a ha⟩

end OMA.R_oeis_a338338_R1
