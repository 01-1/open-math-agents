import Mathlib
/-! # Computing the density of a set of multiples
https://mathoverflow.net/questions/218623

A sparse dynamic program for the complementary inclusion-exclusion sum.
Each row stores a distinct subset LCM and its combined signed multiplicity.
-/
namespace OMA.S_mo_218623
abbrev Table := List (ℕ × ℤ)

def pushKeys (a : ℕ) (t : Table) : Finset ℕ :=
  (t.map Prod.fst).toFinset ∪ (t.map (fun p => Nat.lcm a p.1)).toFinset

def update (a : ℕ) (t : Table) : Table :=
  (pushKeys a t).sort.map fun k => (k, (t.map (fun p =>
    (if p.1 = k then p.2 else 0) - (if Nat.lcm a p.1 = k then p.2 else 0))).sum)

def rows : List ℕ → Table
  | [] => [(1,1)]
  | a :: as => update a (rows as)

def density (as : List ℕ) : ℚ :=
  1 - ((rows as).map (fun p => (p.2 : ℚ) * (p.1 : ℚ)⁻¹)).sum

/-- The computed rational equals the inclusion-exclusion density (written as
one minus the complementary sum, including the empty subset). -/
theorem main : ∀ (as : List ℕ), as.Nodup → (∀ a ∈ as, 0 < a) →
  density as = 1 - ∑ s ∈ as.toFinset.powerset,
    (-1 : ℚ)^s.card * ((s.lcm (fun n : ℕ => n) : ℕ) : ℚ)⁻¹ := by sorry
end OMA.S_mo_218623
