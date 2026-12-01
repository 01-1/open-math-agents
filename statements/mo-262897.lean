import Mathlib
/-! # Osculating space of a curve on Segre
https://mathoverflow.net/questions/262897

A counterexample on Segre(P² × P²), hence also to the proposed general
manifold assertion. The analytic source lift is (1,t,t³) ⊗ (1,t,t³).
G n is its nth Taylor coefficient; coefficients and derivatives define the
same projective wedge flags. Orders 0 through 4 are independent, order 5
vanishes, and order 6 adds a new direction (k=5, m=6).
Every analytic replacement has local homogeneous factor lifts with Taylor
coefficients a,b, whose Segre lift has coefficients J a b. We rule out even
arbitrary formal lifts with nonzero constant term and the required flags.
-/
namespace OMA.S_mo_262897
abbrev V := Fin 3 → Fin 3 → ℂ
def w (i : Fin 3) : ℕ := if i.val = 0 then 0 else if i.val = 1 then 1 else 3
def G (n : ℕ) : V := fun i j => if w i + w j = n then 1 else 0
def J (a b : ℕ → Fin 3 → ℂ) (n : ℕ) : V := fun i j => ∑ k ∈ Finset.range (n+1), a k i * b (n-k) j
def flag (v : ℕ → V) (n : ℕ) := Submodule.span ℂ (v '' Set.Iic n)
def compressed (n : ℕ) := G (if n = 5 then 6 else n)
theorem main : LinearIndependent ℂ (fun i : Fin 6 => compressed i) ∧ G 5 = 0 ∧ ¬ ∃ a b, J a b 0 ≠ 0 ∧ ∀ n, 1 ≤ n → n ≤ 5 → flag (J a b) n = flag compressed n := by sorry
end OMA.S_mo_262897
