import OMAStatements.S_mse_4941096
import Mathlib

/-! In a putative example every one-way infinite simple directed path
contains arbitrarily late sources of transitive triangles. A segment containing
no such source has nonincreasing outdegree. On a constant-degree tail, the
next layer of neighbours traps every continuation. -/

namespace OMA.R_mse_4941096_R1
open OMA.S_mse_4941096

private def source (out : ℤ → Finset ℤ) (v : ℤ) : Prop :=
  ∃ x ∈ out v, ∃ y ∈ out v, y ∈ out x

private theorem ray_sources {out : ℤ → Finset ℤ} (h : exampleGraph out)
    (f : ℕ → ℤ) (hinj : Function.Injective f) (edge : ∀ i, f (i+1) ∈ out (f i))
    (N : ℕ) : ∃ i ≥ N, source out (f i) := by
  classical
  rcases h with ⟨_, _, conn, ⟨W, bound⟩, tight⟩
  by_contra! clean
  have sub {i : ℕ} (hi : N ≤ i) {x : ℤ} (hx : x ∈ out (f i)) :
      out x ⊆ second out (f i) := by
    intro y hy
    apply Finset.mem_sdiff.mpr
    exact ⟨Finset.mem_biUnion.mpr ⟨x,hx,hy⟩,fun hh => clean i hi ⟨x,hx,y,hh,hy⟩⟩
  let deg (i : ℕ) := (out (f i)).card
  have drop (i : ℕ) (hi : N ≤ i) : deg (i+1) ≤ deg i := by
    change (out (f (i+1))).card ≤ (out (f i)).card
    rw [tight (f i)]
    exact Finset.card_le_card (sub hi (edge i))
  have ex : ∃ d : ℕ, ∃ i ≥ N, deg i = d := ⟨deg N,N,le_rfl,rfl⟩
  obtain ⟨i,hi,hmi⟩ := Nat.find_spec ex
  have eqdeg : ∀ j ≥ i, deg j = Nat.find ex := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hmi
    | succ j hj ih =>
      apply Nat.le_antisymm
      · exact (drop j (by omega)).trans ih.le
      · exact Nat.find_min' ex ⟨j+1,by omega,rfl⟩
  have layer (j : ℕ) (hj : i ≤ j) {x : ℤ} (hx : x ∈ out (f j)) :
      out x ⊆ out (f (j+1)) := by
    have subset := sub (hi.trans hj) (edge j)
    have eq : out (f (j+1)) = second out (f j) := by
      apply Finset.eq_of_subset_of_card_le subset
      rw [←tight]
      exact (eqdeg j hj).trans (eqdeg (j+1) (by omega)).symm |>.le
    rw [eq]
    exact sub (hi.trans hj) hx
  let indices := f ⁻¹' Set.Icc (-(W : ℤ)) (W : ℤ)
  have fin : indices.Finite :=
    (Set.finite_Icc (-(W : ℤ)) (W : ℤ)).preimage hinj.injOn
  obtain ⟨last,hlast⟩ := fin.bddAbove
  let start := max i (last+1)
  have escapes (j : ℕ) (hj : start ≤ j) : (0 : ℤ) ∉ out (f j) := by
    intro hh
    have ⟨hlo,hhi⟩ := bound _ _ hh
    have hj' : j ∈ indices := show f j ∈ Set.Icc _ _ from ⟨by omega,by omega⟩
    have := hlast hj'
    dsimp [start] at hj
    omega
  have trap {z : ℤ} (walk : Relation.ReflTransGen (fun x y => y ∈ out x)
      (f (start+1)) z) : ∃ j ≥ start, z ∈ out (f j) := by
    induction walk with
    | refl => exact ⟨start,le_rfl,edge start⟩
    | tail _ step ih =>
      obtain ⟨j,hj,hx⟩ := ih
      exact ⟨j+1,by omega,layer j ((Nat.le_max_left ..).trans hj) hx step⟩
  obtain ⟨j,hj,hz⟩ := trap (conn (f (start+1)) 0)
  exact escapes j hj hz

/-- Positive simple paths of unbounded length have a positive directed ray. -/
def H1 : Prop := ∀ out : ℤ → Finset ℤ, exampleGraph out →
  ∃ f : ℕ → ℤ, Function.Injective f ∧ (∀ i, f (i+1) ∈ out (f i)) ∧ ∀ i, 0 < f i

/-- An upper barrier for sources of transitive triangles. -/
def H2 : Prop := ∀ out : ℤ → Finset ℤ, exampleGraph out → ∃ B : ℤ,
  ∀ v : ℤ, B < v → ¬ ∃ x ∈ out v, ∃ y ∈ out v, y ∈ out x

theorem main : H1 → H2 → type_of% @OMA.S_mse_4941096.main := by
  rintro hRay hBound ⟨out,hex⟩
  obtain ⟨f,hinj,edge,hpos⟩ := hRay out hex
  obtain ⟨B,hB⟩ := hBound out hex
  have finite := (Set.finite_Icc (0 : ℤ) B).preimage hinj.injOn
  obtain ⟨k,hk⟩ := finite.bddAbove
  obtain ⟨i,hi,hs⟩ := ray_sources hex f hinj edge (k+1)
  apply hB (f i) _ hs
  by_contra! h
  have hmem : i ∈ f ⁻¹' Set.Icc 0 B := ⟨(hpos i).le,h⟩
  have := hk hmem
  omega

end OMA.R_mse_4941096_R1
