import Mathlib

/-!
# Exact bit length for locally distance-preserving chessboard labels

Source: https://mathoverflow.net/questions/161917
Credit: @lozeio

Both board dimensions are positive. Each square receives its own binary word.
The Hamming-distance constraint is imposed precisely for Manhattan distances
at most the integer cutoff. The dimension formula includes a finite
one-dimensional search for larger cutoffs. Each search extends valid paths one
word at a time, starting at length zero.
-/

namespace OMA.S_mo_161917

abbrev Word (k : ℕ) := Fin k → Bool

def manhattan {m n : ℕ} (x y : Fin m × Fin n) : ℕ :=
  Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val

def validPath {k : ℕ} (c : ℤ) (s : List (Word k)) : Prop :=
  s.Nodup ∧ ∀ i j : Fin s.length, (Nat.dist i.val j.val : ℤ) ≤ c →
    hammingDist (s.get i) (s.get j) = Nat.dist i.val j.val

instance {k : ℕ} (c : ℤ) (s : List (Word k)) : Decidable (validPath c s) := by
  unfold validPath
  infer_instance

def lineCandidates (k : ℕ) (c : ℤ) : ℕ → Finset (List (Word k))
  | 0 => {[]}
  | t+1 => (lineCandidates k c t).biUnion fun s =>
      ((Finset.univ : Finset (Word k)).image fun x => x :: s).filter (validPath c)

/-- Search bit lengths up to the unary encoding bound. -/
def lineMinimum (n : ℕ) (c : ℤ) : ℕ :=
  n - Nat.findGreatest (fun d => (lineCandidates (n-d) c n).Nonempty) n

/-- Exact values for lengths up to four times the positive cutoff, followed
by the finite path search for longer lines. -/
def axisMinimum (n : ℕ) (c : ℤ) : ℕ :=
  if n ≤ c.toNat+1 then n-1
  else if n ≤ 2*c.toNat then c.toNat
  else if n ≤ 4*c.toNat then c.toNat+1
  else lineMinimum n c

def gridMinimum (m n : ℕ) (c : ℤ) : ℕ :=
  if c ≤ 0 then Nat.clog 2 (m*n)
  else if c ≤ 2 then Nat.clog 2 m + Nat.clog 2 n
  else axisMinimum m c + axisMinimum n c

theorem main : ∀ m n : ℕ, 0 < m → 0 < n → ∀ (c : ℤ) (L : ℕ),
    (∃ F : Fin m × Fin n → Word L, Function.Injective F ∧
      ∀ x y, (manhattan x y : ℤ) ≤ c → hammingDist (F x) (F y) = manhattan x y) ↔
      gridMinimum m n c ≤ L := by
  sorry

end OMA.S_mo_161917
