import Mathlib
/-! # Closed embedding into a normal Hausdorff space and left lifting property
Source: https://mathoverflow.net/questions/392570
-/
namespace OMA.S_mo_392570
inductive Five | a | b | c | d | e deriving DecidableEq
inductive Three | a | m | e

/-- Open sets are closed under following the indicated steps (from a closed point to an adjacent open point). -/
def stepTopology {P : Type} (R : P → P → Prop) : TopologicalSpace P where
  IsOpen U := ∀ x y, R x y → x ∈ U → y ∈ U
  isOpen_univ := by simp
  isOpen_inter := by intro s t hs ht x y h hx; exact ⟨hs x y h hx.1, ht x y h hx.2⟩
  isOpen_sUnion := by
    intro S h x y r hx
    obtain ⟨s, hs, hxs⟩ := hx
    exact ⟨s, hs, h s hs x y r hxs⟩
def step (x y : Five) : Prop :=
  (x = .a ∧ y = .b) ∨ (x = .c ∧ y = .b) ∨ (x = .c ∧ y = .d) ∨ (x = .e ∧ y = .d)
instance : TopologicalSpace Five := stepTopology step
instance : TopologicalSpace Three := stepTopology fun x y => (x = .a ∨ x = .e) ∧ y = .m
def g : Five → Three
  | .a => .a
  | .e => .e
  | _ => .m

theorem main : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [NormalSpace Y] [T2Space Y] (f : X → Y), Continuous f →
  (Topology.IsClosedEmbedding f ↔
   ∀ (u : X → Five) (v : Y → Three), Continuous u → Continuous v → g ∘ u = v ∘ f →
     ∃ w : Y → Five, Continuous w ∧ w ∘ f = u ∧ g ∘ w = v) := by sorry
end OMA.S_mo_392570
