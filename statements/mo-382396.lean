import Mathlib

/-! # Are there uniform compounds of 135 BC₈ polytopes?
https://mathoverflow.net/questions/382396

Use the usual dominant chamber, in increasing coordinate order. A zero
coordinate makes the signed permutation orbit already D₈-transitive. In the
remaining case normalize the smallest coordinate to 1 by rescaling. The
simple reflections are change of its sign and adjacent interchanges; the
nontrivial simple-reflection edges of the orbit polytope have squared lengths
4 and 2 times the squared adjacent gaps. `UniformSeed` imposes just the
necessary equal-edge condition. We use the rational realization of W(E₈) as
isometries of its root lattice. The vertices of the compound are the E₈
saturation of the signed permutation orbit. Failure of E₈ transitivity here
does not depend on multiplicities of coincident vertices.
-/
namespace OMA.S_mo_382396
abbrev V := Fin 8 → ℝ
abbrev QV := Fin 8 → ℚ
abbrev Mat := Fin 8 → Fin 8 → ℚ

def UniformSeed (x : V) : Prop := x 0 = 1 ∧ Monotone x ∧
  ∀ i : Fin 7, x i.succ = x i.castSucc ∨ 2 * (x i.succ - x i.castSucc)^2 = 4

def Lattice (v : QV) : Prop :=
  ((∀ i, ∃ z : ℤ, v i = z) ∨ (∀ i, ∃ z : ℤ, v i = z + 1/2)) ∧
  ∃ k : ℤ, (∑ i, v i) = 2 * (k : ℚ)

def E8 (A : Mat) : Prop :=
  (∀ i j, (∑ k, A k i * A k j) = if i = j then 1 else 0) ∧
  ∀ v, Lattice v ↔ Lattice (fun i => ∑ j, A i j * v j)

noncomputable def act (A : Mat) (v : V) : V := fun i => ∑ j, (A i j : ℝ) * v j

def BCOrbit (x v : V) : Prop := ∃ p : Equiv.Perm (Fin 8), ∃ s : Fin 8 → ℝ,
  (∀ i, s i = 1 ∨ s i = -1) ∧ ∀ i, v i = s i * x (p i)

def Compound (x v : V) : Prop := ∃ w A, BCOrbit x w ∧ E8 A ∧ act A w = v

theorem main : ∀ x, UniformSeed x → ¬ (∀ v w, Compound x v → Compound x w →
    ∃ A, E8 A ∧ act A v = w) := by sorry
end OMA.S_mo_382396
