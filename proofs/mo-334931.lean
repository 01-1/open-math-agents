import OMAStatements.S_mo_334931
import Mathlib
open Set OMA.S_mo_334931
namespace Cyc
-- Zero is the identity atom. The forbidden positive triples are exactly
-- the permutations of (n,n,n+1).
def R (a b c : ℕ) : Prop := (a = 0 ∧ b = c) ∨ (b = 0 ∧ a = c) ∨ (c = 0 ∧ a = b) ∨ (0 < a ∧ 0 < b ∧ 0 < c ∧ ¬ (a = b ∧ c = a+1) ∧ ¬ (a = c ∧ b = a+1) ∧ ¬ (b = c ∧ a = b+1))
def M (x y : Set ℕ) : Set ℕ := {c | ∃ a ∈ x, ∃ b ∈ y, R a b c}
def E : Set ℕ := {0}
private theorem swap {a b c} : R a b c ↔ R b a c := by unfold R; omega
private theorem rot {a b c} : R a b c ↔ R a c b := by unfold R; omega
private theorem unit (x : Set ℕ) : M E x = x := by ext c; simp [M,E,R]; grind
private theorem comm (x y : Set ℕ) : M x y = M y x := by ext; simp only [M,mem_ofPred_eq]; grind [swap]
private theorem join (x y z : Set ℕ) : M (x ∪ y) z = M x z ∪ M y z := by ext; simp only [M,mem_ofPred_eq, mem_union]; aesop
private theorem reassoc {a b c d i} (h : R a b i) (k : R i c d) : ∃ j, R b c j ∧ R a j d := by
  by_cases H : a=0 ∨ b=0 ∨ c=0 ∨ d=0
  · rcases H with H|H|H|H <;> subst_vars
    · exact ⟨d, by unfold R at *; omega⟩
    · exact ⟨c, by unfold R at *; omega⟩
    · exact ⟨b, by unfold R at *; omega⟩
    · exact ⟨a, by unfold R at *; omega⟩
  · exact ⟨a+b+c+d+2, by unfold R; omega⟩
private theorem inc (x y z : Set ℕ) : M (M x y) z ⊆ M x (M y z) := by
  rintro d ⟨i,⟨a,ha,b,hb,h⟩,c,hc,k⟩; obtain ⟨j,l,p⟩ := reassoc h k; exact ⟨a,ha,j,⟨b,hb,c,hc,l⟩,p⟩
private theorem assoc (x y z : Set ℕ) : M (M x y) z = M x (M y z) := by
  apply Subset.antisymm (inc ..); rw [comm x, comm y z, comm (M x y), comm x y]; exact inc ..
private theorem tarski (x y : Set ℕ) : M x (M x y)ᶜ ∪ yᶜ = yᶜ := by
  apply union_eq_right.mpr; rintro c ⟨a,ha,b,hb,h⟩ hc; exact hb ⟨a,ha,c,hc,rot.mp h⟩
private theorem square (n : ℕ) (hn : 0<n) : M {n} {n} = ({n+1} : Set ℕ)ᶜ := by ext c; simp [M,R]; omega
private theorem cyc (x : Set ℕ) : (range (power M E x)).Finite := by
  by_cases H : ∃ n ∈ x, 0<n
  · obtain ⟨a,ha,h⟩ := H
    have full : M (M x x) x = univ := by
      apply eq_univ_of_forall; intro c
      by_cases hc : c=0
      · subst c; exact ⟨a,⟨a,ha,a,ha,by unfold R; omega⟩,a,ha,by unfold R; omega⟩
      · exact ⟨a+c+2,⟨a,ha,a,ha,by unfold R; omega⟩,a,ha,by unfold R; omega⟩
    have stab : M univ x = univ := by
      apply eq_univ_of_forall; intro c; by_cases hc : c=0
      · subst c; exact ⟨a,trivial,a,ha,by unfold R; omega⟩
      · exact ⟨a+c+2,trivial,a,ha,by unfold R; omega⟩
    have later (n : ℕ) : power M E x (3+n) = univ := by induction n with | zero => simpa [power,unit] using full | succ n ih => exact (congrArg (M · x) ih).trans stab
    apply (show ({E,x,M x x,univ} : Set (Set ℕ)).Finite by simp).subset
    rintro _ ⟨n,rfl⟩
    cases n with
    | zero => simp [power]
    | succ n =>
      cases n with
      | zero => simp [power, unit]
      | succ n =>
        cases n with
        | zero => simp [power, unit]
        | succ n => rw [show n + 1 + 1 + 1 = 3 + n by omega, later]; simp
  · have casesX : x = ∅ ∨ x = E := by by_cases h : 0 ∈ x <;> simp_all [Set.ext_iff,E] <;> grind
    have stable : M x x = x := by
      rcases casesX with rfl|rfl
      · simp [M]
      · exact unit _
    have later (n : ℕ) : power M E x (n+1) = x := by
      induction n with
      | zero => simpa [power] using unit x
      | succ n ih => rw [power, ih, stable]
    apply (show ({E,x} : Set (Set ℕ)).Finite by simp).subset
    rintro _ ⟨n,rfl⟩
    cases n with
    | zero => simp [power]
    | succ n => rw [later]; simp
end Cyc
open Cyc in
theorem OMA.solution : type_of% @OMA.S_mo_334931.main := by
  classical
  let g : Set (Set ℕ) := {{1}}
  let s : Set (Set ℕ) := {x | ∀ t, Closed M E id t → g ⊆ t → x ∈ t}
  have cl : Closed M E id s := by
    refine ⟨fun t ht _ => ht.1, ?_, ?_, ?_⟩
    · intro x hx t ht hg; exact ht.2.1 _ (hx t ht hg)
    · exact fun _ h => h
    · intro x hx y hy; constructor <;> intro t ht hg
      · exact (ht.2.2.2 _ (hx t ht hg) _ (hy t ht hg)).1
      · exact (ht.2.2.2 _ (hx t ht hg) _ (hy t ht hg)).2
  have gs : g ⊆ s := fun _ h _ _ hg => hg h
  have alln (n : ℕ) : {n+1} ∈ s := by
    induction n with
    | zero => exact gs (by simp [g])
    | succ n ih =>
      have hm := (cl.2.2.2 _ ih _ ih).2
      have hc : ({n+1+1} : Set ℕ)ᶜ ∈ s := by
        rw [← Cyc.square (n+1) (by omega)]
        exact hm
      simpa using cl.2.1 _ hc
  refine ⟨Set ℕ,inferInstance,M,E,id,s,g,cl,?_,by simp [g],gs,fun t ht hg _ hx => hx t ht hg,fun x _ => Cyc.cyc x,?_,?_,?_⟩
  · apply (Set.infinite_range_of_injective (f := fun n : ℕ => ({n+1} : Set ℕ)) (by intro a b h; simpa using h)).mono; rintro _ ⟨n,rfl⟩; exact alln n
  · intro x _; exact ⟨Cyc.unit _,(Cyc.comm ..).trans (Cyc.unit _),rfl⟩
  · intro x _ y _; exact ⟨Cyc.comm ..,rfl,Cyc.tarski ..⟩
  · intro x _ y _ z _; exact ⟨Cyc.assoc ..,Cyc.join ..⟩
