import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.MetricSpace.Defs

/-!
# Is the following generalization of piecewise continuity equivalent to any other common types of functions on metric spaces?

Source: https://mathoverflow.net/questions/395373

The author clarifies the edited condition (3) at
https://mathoverflow.net/questions/395373#comment1012084_395373. If a sequence in the domain
tends to a point in the intersection of the closures along a maximal branch, its image tends
to the image of that point. The sequence may use any points of the domain.

A rooted tree is encoded by a set of finite lists closed under taking the tail, with the empty
list as root and prepending an entry as a child step. This records the path from a node back to
the root and allows arbitrary branching. A maximal branch is either an infinite path from the
root or a path from the root to a leaf. For a leaf, the intersection of the closures along its
path is the closure of its own label, by nesting.

The characterization is that the points of discontinuity form a meagre subset of the domain.
Both metric spaces are arbitrary. The universe of the tree may be any universe at least as
large as that of the domain.
-/

namespace OMA.S_mo_395373

open Filter Set
open scoped Topology

universe u v w

/-- A rooted tree with open labels whose children have dense union in the parent label. -/
structure LabelledTree (X : Type u) [TopologicalSpace X] (ι : Type w) where
  nodes : Set (List ι)
  root_mem : [] ∈ nodes
  parent_mem : ∀ {i t}, i :: t ∈ nodes → t ∈ nodes
  label : List ι → Set X
  label_open : ∀ t ∈ nodes, IsOpen (label t)
  root_dense : Dense (label [])
  child_subset : ∀ {i t}, i :: t ∈ nodes → label (i :: t) ⊆ label t
  children_dense : ∀ t ∈ nodes,
    label t ⊆ closure (⋃ i : {i : ι // i :: t ∈ nodes}, label (i.1 :: t))

/-- The sequential condition at a point of a maximal branch's closure intersection. -/
def SeqContinuousAt {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (x : X) : Prop :=
  ∀ s : ℕ → X, Tendsto s atTop (𝓝 x) → Tendsto (f ∘ s) atTop (𝓝 (f x))

/-- The condition on all infinite maximal branches and all finite maximal branches. -/
def BranchCondition {X : Type u} {Y : Type v} {ι : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (T : LabelledTree X ι) (f : X → Y) : Prop :=
  (∀ b : ℕ → List ι,
    b 0 = [] → (∀ n, b n ∈ T.nodes) → (∀ n, ∃ i, b (n + 1) = i :: b n) →
      ∀ x, (∀ n, x ∈ closure (T.label (b n))) → SeqContinuousAt f x) ∧
  (∀ t ∈ T.nodes, (∀ i, i :: t ∉ T.nodes) →
    ∀ x ∈ closure (T.label t), SeqContinuousAt f x)

/-- The tree continuity property with witnesses in a specified universe. -/
def TreeContinuous {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∃ (ι : Type (max u w)) (T : LabelledTree X ι), BranchCondition T f

theorem main :
    ∀ (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] (f : X → Y),
      TreeContinuous.{u, v, w} f ↔ IsMeagre {x | ¬ ContinuousAt f x} := by
  sorry

end OMA.S_mo_395373
