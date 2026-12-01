import Mathlib

/-! # What are the algebras for the ultrafilter monad on topological spaces?
https://mathoverflow.net/questions/348574

A `β`-space is a topological space `(X, τ)` equipped with an additional compact Hausdorff
refinement `τ'` such that every `τ`-open neighborhood `U` of `x` contains the `τ'`-closure
of some `τ`-open neighborhood `V` of `x`.

Question 1 asks whether there are additional restrictions on `(X, τ)` admitting a `β`-space
structure beyond compactness. We formalize both the additional necessary conditions
(local compactness, c-separatedness, and c-complete separatedness) and the fact that even
all of these together are not sufficient: there exists a compact, locally compact,
c-separated, c-completely separated topological space admitting no `β`-space structure.
-/

namespace OMA.S_mo_348574

/-- A `β`-space structure on `(X, τ)` consists of an additional topology `τ'` on `X` such that:
1. `(X, τ')` is compact Hausdorff;
2. `τ'` refines `τ` (every `τ`-open set is `τ'`-open);
3. For every `x ∈ X` and every `τ`-open neighborhood `U` of `x`, there exists a `τ`-open
   neighborhood `V` of `x` whose `τ'`-closure is contained in `U`. -/
def IsBetaSpace {X : Type*} (τ τ' : TopologicalSpace X) : Prop :=
  @CompactSpace X τ' ∧
  @T2Space X τ' ∧
  (∀ U : Set X, τ.IsOpen U → τ'.IsOpen U) ∧
  (∀ (x : X) (U : Set X), τ.IsOpen U → x ∈ U →
    ∃ V : Set X, τ.IsOpen V ∧ x ∈ V ∧ @closure X τ' V ⊆ U)

/-- A subset of `(X, τ)` is either `τ`-closed or a singleton. -/
def IsClosedOrSingleton {X : Type*} (τ : TopologicalSpace X) (C : Set X) : Prop :=
  @IsClosed X τ C ∨ ∃ x : X, C = {x}

/-- `(X, τ)` is c-separated: for any disjoint subsets `C, D` which are each `τ`-closed or a
singleton, there exist `τ`-compact subsets `K, L` with `C ∩ K = ∅`, `D ∩ L = ∅`, and
`K ∪ L = Set.univ`. -/
def IsCSeparated {X : Type*} (τ : TopologicalSpace X) : Prop :=
  ∀ C D : Set X, IsClosedOrSingleton τ C → IsClosedOrSingleton τ D → Disjoint C D →
    ∃ K L : Set X, @IsCompact X τ K ∧ @IsCompact X τ L ∧
      Disjoint C K ∧ Disjoint D L ∧ K ∪ L = Set.univ

/-- `(X, τ)` is c-completely separated: for any disjoint subsets `C, D` which are each `τ`-closed
or a singleton, there exists `f : X → ℝ` taking values in `[0, 1]`, equal to `0` on `C` and `1`
on `D`, such that `f ⁻¹' [a, b]` is `τ`-compact for every `a ≤ b`. -/
def IsCCompletelySeparated {X : Type*} (τ : TopologicalSpace X) : Prop :=
  ∀ C D : Set X, IsClosedOrSingleton τ C → IsClosedOrSingleton τ D → Disjoint C D →
    ∃ f : X → ℝ, (∀ x ∈ C, f x = 0) ∧ (∀ x ∈ D, f x = 1) ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a b : ℝ, a ≤ b → @IsCompact X τ (f ⁻¹' Set.Icc a b))

theorem main :
    (∀ (X : Type) (τ τ' : TopologicalSpace X), IsBetaSpace τ τ' →
      @CompactSpace X τ ∧ @LocallyCompactSpace X τ ∧
      IsCSeparated τ ∧ IsCCompletelySeparated τ) ∧
    (∃ (X : Type) (τ : TopologicalSpace X),
      @CompactSpace X τ ∧ @LocallyCompactSpace X τ ∧
      IsCSeparated τ ∧ IsCCompletelySeparated τ ∧
      ¬ ∃ τ' : TopologicalSpace X, IsBetaSpace τ τ') := by
  sorry

end OMA.S_mo_348574
