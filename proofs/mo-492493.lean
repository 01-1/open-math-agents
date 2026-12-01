import OMAStatements.S_mo_492493
import Mathlib
open OMA.S_mo_492493 ZFSet
private def exc (x : ZFSet.{0}) := {y : ZFSet | y ∈ x ∧ y ∉ Set.range num}
private inductive Good : ZFSet.{0} → Prop
| mk (x) (f : (exc x).Finite) (h : ∀ y ∈ x, Good y) : Good x
private theorem fin {x} (h : Good x) : (exc x).Finite := by cases h; assumption
private theorem down {x} (h : Good x) : ∀ y ∈ x, Good y := by cases h; assumption
private theorem nm {n : ℕ} {y} (h : y ∈ num n) : ∃ k < n, num k = y := by
  induction n with
  | zero => simp [num] at h
  | succ n ih =>
    rcases mem_insert_iff.mp h with e|e
    · exact ⟨n, by omega, e.symm⟩
    · obtain ⟨k,hk,rfl⟩ := ih e
      exact ⟨k, by omega,rfl⟩
private theorem ng (n) : Good (num n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    constructor
    · apply Set.finite_empty.subset
      intro y hy
      obtain ⟨k,_,hk⟩ := nm hy.1
      exact (hy.2 ⟨k,hk⟩).elim
    · intro y hy
      obtain ⟨k,hk,rfl⟩ := nm hy
      exact ih k hk
private theorem lessmem {i j : ℕ} (h : i < j) : num i ∈ num j := by
  induction j with
  | zero => omega
  | succ j ih =>
    apply mem_insert_iff.mpr
    by_cases e : i = j
    · exact Or.inl (congrArg num e)
    · exact Or.inr (ih (by omega))
private theorem ni : Function.Injective num := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · have := lessmem h; rw [e] at this; exact (ZFSet.mem_irrefl _ this).elim
  · exact h
  · have := lessmem h; rw [e] at this; exact (ZFSet.mem_irrefl _ this).elim

theorem OMA.solution : type_of% @OMA.S_mo_492493.main := by
  classical
  let w := ZFSet.range num
  have hw (x) : x ∈ w ↔ ∃ n, num n = x := ZFSet.mem_range
  refine ⟨Good,w,fun _ => down,ng 0,?_,?_,?_,?_,hw,?_⟩
  · intro x y hx hy
    constructor
    · apply ((Set.finite_singleton y).insert x).subset
      intro z hz
      simpa using (mem_pair.mp hz.1)
    · intro z hz
      rcases mem_pair.mp hz with rfl|rfl <;> assumption
  · intro x hx
    constructor
    · apply ((fin hx).biUnion (fun y hy => fin (down hx y hy.1))).subset
      intro z hz
      obtain ⟨y,hy,hz'⟩ := mem_sUnion.mp hz.1
      apply Set.mem_iUnion₂.mpr
      refine ⟨y,⟨hy,?_⟩,hz',hz.2⟩
      intro h
      obtain ⟨k,rfl⟩ := h
      obtain ⟨l,_,hl⟩ := nm hz'
      exact hz.2 ⟨l,hl⟩
    · intro z hz
      obtain ⟨y,hy,hz⟩ := mem_sUnion.mp hz
      exact down (down hx y hy) z hz
  · intro x hx p
    constructor
    · exact (fin hx).subset (fun _ h => ⟨(mem_sep.mp h.1).1,h.2⟩)
    · exact fun y hy => down hx y (mem_sep.mp hy).1
  · constructor
    · exact Set.finite_empty.subset (fun _ h => (h.2 ((hw _).mp h.1)).elim)
    · intro y hy
      obtain ⟨k,rfl⟩ := (hw _).mp hy
      exact ng k
  · rintro ⟨p,hp,H⟩
    let f := fun i => ZFSet.pair (num i) (num 0)
    have hf : Function.Injective f := fun _ _ h => ni (ZFSet.pair_injective h).1
    apply (Set.infinite_range_of_injective hf)
    apply (fin hp).subset
    rintro _ ⟨i,rfl⟩
    refine ⟨(H _).mpr ⟨_,(hw _).mpr ⟨i,rfl⟩,_,(hw _).mpr ⟨0,rfl⟩,rfl⟩,?_⟩
    rintro ⟨k,e⟩
    cases k with
    | zero =>
      have h : ({num i} : ZFSet) ∈ f i := by simp [f,ZFSet.pair]
      rw [← e] at h
      simp [num] at h
    | succ k =>
      have h := lessmem (Nat.zero_lt_succ k)
      rw [e] at h
      have hi : num i ∈ (∅ : ZFSet) := by
        rcases mem_pair.mp h with t|t <;> change (∅ : ZFSet) = _ at t <;> rw [t] <;> simp
      simp at hi
