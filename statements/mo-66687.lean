import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.NormNum

/-!
# Characterization of Unusual Topologies of ℝ

Source: https://mathoverflow.net/questions/66687

Both intervals carry their subspace topologies from the same refinement of the usual real
topology. The classification uses two disjoint labeled rays in the closed interval, starting
at 0 and 1, and a permutation of the remaining points. These data specify a shift that advances
along the rays and acts by the permutation off them.

Choose any family of subsets of ℝ and add the usual real opens. For the continuous-bijection
classification, generate a topology by these sets and all their iterated pullbacks along the
shift. A pullback is taken on the closed interval and then extended by its exterior. For the
homeomorphism classification, also allow forward images of traces on the closed interval.
These images lie in the open interval. The two equivalences characterize every refinement.

The last conjunct tests the proposed isolated-point condition. It gives a refinement with
a homeomorphism in which no sequence of isolated points in (0,1) converges to 0 in the
usual topology, even without a monotonicity requirement.
-/

namespace OMA.S_mo_66687

open Set

abbrev ClosedInterval := Icc (0 : ℝ) 1
abbrev OpenInterval := Ioo (0 : ℝ) 1

abbrev usualTopology : TopologicalSpace ℝ := inferInstance

def endpoint (b : Bool) : ClosedInterval :=
  if b then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩

structure OrbitData where
  ray : Bool × ℕ ↪ ClosedInterval
  start : ∀ b, ray (b, 0) = endpoint b
  perm : Equiv.Perm ((range ray)ᶜ : Set ClosedInterval)

noncomputable def OrbitData.coordinates (d : OrbitData) :
    (Bool × ℕ) ⊕ ((range d.ray)ᶜ : Set ClosedInterval) ≃ ClosedInterval := by
  classical
  exact ((Equiv.ofInjective d.ray d.ray.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (range d.ray))

noncomputable def OrbitData.advance (d : OrbitData) (x : ClosedInterval) : ClosedInterval :=
  d.coordinates (Sum.map (fun i => (i.1, i.2 + 1)) d.perm (d.coordinates.symm x))

def pull (g : ClosedInterval → ClosedInterval) (U : Set ℝ) : Set ℝ :=
  ((↑) : ClosedInterval → ℝ) '' {x | (g x : ℝ) ∈ U} ∪ (Icc (0 : ℝ) 1)ᶜ

def push (g : ClosedInterval → ClosedInterval) (U : Set ℝ) : Set ℝ :=
  (fun x => (g x : ℝ)) '' {x | (x : ℝ) ∈ U}

def transport (g : ClosedInterval → ClosedInterval) : List Bool → Set ℝ → Set ℝ
  | [], U => U
  | false :: w, U => pull g (transport g w U)
  | true :: w, U => push g (transport g w U)

def generators (d : OrbitData) (both : Bool) (seed : Set (Set ℝ)) : Set (Set ℝ) :=
  {U | ∃ V ∈ seed ∪ {V | @IsOpen ℝ usualTopology V}, ∃ w : List Bool,
    (∀ b ∈ w, b = false ∨ both = true) ∧ U = transport d.advance w V}

abbrev orbitTopology (d : OrbitData) (both : Bool) (seed : Set (Set ℝ)) : TopologicalSpace ℝ :=
  TopologicalSpace.generateFrom (generators d both seed)

def HasContinuousBijection (t : TopologicalSpace ℝ) : Prop :=
  letI : TopologicalSpace ℝ := t
  ∃ f : ClosedInterval → OpenInterval, Function.Bijective f ∧ Continuous f

def HasHomeomorphism (t : TopologicalSpace ℝ) : Prop :=
  letI : TopologicalSpace ℝ := t
  Nonempty (ClosedInterval ≃ₜ OpenInterval)

theorem main :
    (∀ t : TopologicalSpace ℝ,
      ((t ≤ usualTopology ∧ HasContinuousBijection t) ↔ ∃ d seed, t = orbitTopology d false seed) ∧
      ((t ≤ usualTopology ∧ HasHomeomorphism t) ↔ ∃ d seed, t = orbitTopology d true seed)) ∧
    (∃ t : TopologicalSpace ℝ, t ≤ usualTopology ∧
      HasHomeomorphism t ∧
      ¬ ∃ s : ℕ → ℝ, (∀ n, s n ∈ Ioo (0 : ℝ) 1 ∧ @IsOpen ℝ t {s n}) ∧
        Filter.Tendsto s Filter.atTop (@nhds ℝ usualTopology 0)) := by
  sorry

end OMA.S_mo_66687
