import Mathlib

/-!
# If a timed automaton always terminates, does there exist a trace with a maximum length?

Source: https://mathoverflow.net/questions/283411
Credit: @Panos Vasilikos

The question asks: for a finite timed automaton and an initial configuration `(q₀, δ₀)`,
if every trace starting from `(q₀, δ₀)` terminates (in particular, there is no infinite
trace starting from `(q₀, δ₀)`), does there necessarily exist a trace of maximum finite
length?

Answer: Yes. By Alur-Dill region equivalence, the infinitely many clock valuations
partition into finitely many regions that form a time-abstract bisimulation preserving
all integer-constant guards, location invariants, and clock resets. Any finite trace
longer than the number of `(location, region)` pairs must revisit a `(location, region)`
pair, and repeating the intervening transition cycle via bisimulation yields an infinite
trace, contradicting termination. Hence trace lengths are uniformly bounded and attain
a maximum.

What is stated:
* Standard Alur-Dill timed automata with finite locations `Q`, finite clocks `X`,
  integer-constant clock constraints (`<`, `≤`, `=`, `≥`, `>` against `ℕ`), location
  invariants held continuously over each delay interval `[0, t]`, and finite transitions
  with guards and clock resets.
* For any timed automaton `A` and configuration `(q₀, δ₀)`, if no infinite trace starts
  at `(q₀, δ₀)`, then there exists `N : ℕ` such that a valid trace of length `N` starts
  at `(q₀, δ₀)` and every valid finite trace starting at `(q₀, δ₀)` has length `≤ N`.
-/

namespace OMA.S_mo_283411

/-- An atomic clock constraint comparing a clock against a natural-number constant. -/
inductive AtomicConstraint (X : Type) where
  | lt (x : X) (c : ℕ)
  | le (x : X) (c : ℕ)
  | eq (x : X) (c : ℕ)
  | ge (x : X) (c : ℕ)
  | gt (x : X) (c : ℕ)

/-- Evaluate an atomic clock constraint on a clock valuation `δ : X → NNReal`. -/
def AtomicConstraint.eval {X : Type} (δ : X → NNReal) : AtomicConstraint X → Prop
  | .lt x c => (δ x : ℝ) < (c : ℝ)
  | .le x c => (δ x : ℝ) ≤ (c : ℝ)
  | .eq x c => (δ x : ℝ) = (c : ℝ)
  | .ge x c => (c : ℝ) ≤ (δ x : ℝ)
  | .gt x c => (c : ℝ) < (δ x : ℝ)

/-- A clock guard is a finite conjunction of atomic clock constraints. -/
abbrev Guard (X : Type) := List (AtomicConstraint X)

/-- Evaluate a guard on a clock valuation. -/
def evalGuard {X : Type} (g : Guard X) (δ : X → NNReal) : Prop :=
  ∀ a ∈ g, a.eval δ

/-- Advance all clocks simultaneously by a nonnegative delay `t : NNReal`. -/
def delay {X : Type} (δ : X → NNReal) (t : NNReal) : X → NNReal :=
  fun x => δ x + t

/-- Reset the clocks marked `true` in `r` to `0`, keeping all other clocks unchanged. -/
def resetClocks {X : Type} (r : X → Bool) (δ : X → NNReal) : X → NNReal :=
  fun x => if r x then 0 else δ x

/-- A discrete transition of a timed automaton. -/
structure Transition (Q X : Type) where
  src : Q
  guard : Guard X
  reset : X → Bool
  dst : Q

/-- A finite timed automaton with locations `Q`, clocks `X`, location invariants,
and a finite list of transitions. -/
structure TimedAutomaton (Q X : Type) where
  inv : Q → Guard X
  transitions : List (Transition Q X)

/-- One timed-automaton step from `(q, δ)` to `(q', δ')`: delay by `t : NNReal` while
maintaining the invariant of `q` throughout `[0, t]`, fire an enabled transition from
`q` to `q'`, reset its clocks, and satisfy the invariant of `q'`. -/
def Step {Q X : Type} (A : TimedAutomaton Q X)
    (s s' : Q × (X → NNReal)) : Prop :=
  ∃ e ∈ A.transitions,
    e.src = s.1 ∧ e.dst = s'.1 ∧
    ∃ t : NNReal,
      (∀ u : NNReal, u ≤ t → evalGuard (A.inv s.1) (delay s.2 u)) ∧
      evalGuard e.guard (delay s.2 t) ∧
      s'.2 = resetClocks e.reset (delay s.2 t) ∧
      evalGuard (A.inv s'.1) s'.2

/-- If a finite timed automaton has no infinite trace starting from configuration
`(q₀, δ₀)`, then there exists a trace from `(q₀, δ₀)` of maximum finite length `N`. -/
theorem main :
    ∀ (Q X : Type) [Fintype Q] [Fintype X]
      (A : TimedAutomaton Q X) (q₀ : Q) (δ₀ : X → NNReal),
      (¬ ∃ c : ℕ → Q × (X → NNReal),
          c 0 = (q₀, δ₀) ∧ ∀ k : ℕ, Step A (c k) (c (k + 1))) →
      ∃ N : ℕ,
        (∃ c : Fin (N + 1) → Q × (X → NNReal),
            c 0 = (q₀, δ₀) ∧ ∀ i : Fin N, Step A (c i.castSucc) (c i.succ)) ∧
        (∀ (n : ℕ) (c : Fin (n + 1) → Q × (X → NNReal)),
            c 0 = (q₀, δ₀) →
            (∀ i : Fin n, Step A (c i.castSucc) (c i.succ)) →
            n ≤ N) := by
  sorry

end OMA.S_mo_283411
