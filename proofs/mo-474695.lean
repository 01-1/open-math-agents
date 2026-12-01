import OMAStatements.S_mo_474695
import Mathlib
open OMA.S_mo_474695 FirstOrder
namespace Counter
def L : FirstOrder.Language where
  Functions _ := Empty
  Relations k := Bool × (Fin k → Bool)
instance : L.Structure Bool where
  funMap := fun e => nomatch e
  RelMap := fun (b,a) v => if b then v = a else v ≠ a

def meet : Clone where
  mem k f := ∃ S : Fin k → Prop, ∀ v, f v ↔ ∀ i, S i → v i
  proj k i := ⟨(· = i), by simp⟩
  comp k n f g hf hg := by
    obtain ⟨S,hS⟩ := hf
    choose T hT using hg
    refine ⟨fun j => ∃ i, S i ∧ T i j, fun v => ?_⟩
    simp only [hS,hT]; aesop

def joinC : Clone where
  mem k f := ∃ S : Fin k → Prop, ∀ v, f v ↔ ∃ i, S i ∧ v i
  proj k i := ⟨(· = i), by simp⟩
  comp k n f g hf hg := by
    obtain ⟨S,hS⟩ := hf
    choose T hT using hg
    refine ⟨fun j => ∃ i, S i ∧ T i j, fun v => ?_⟩
    simp only [hS,hT]; aesop

lemma atom (C : Clone) {n} (a : Fin n → Bool) (b : Bool) : Def L Bool C n (fun v => if b then v = a else v ≠ a) := by
  exact Def.rel (L := L) (b,a) (fun i => .var (.inl i))
lemma mdef {n} (p : (Fin n → Bool) → Prop) : Def L Bool meet n p := by
  classical
  let e := (Fintype.equivFin (Fin n → Bool)).symm
  let S := fun i => ¬p (e i)
  have H := Def.conn (C := meet) (fun v => ∀ i, S i → v i) ⟨S,fun _ => Iff.rfl⟩ (fun i => atom meet (e i) false)
  convert H using 1
  funext v; apply propext; simp [S]; constructor
  · rintro h i hi rfl; contradiction
  · intro h; by_contra hp; obtain ⟨i,rfl⟩ := e.surjective v; exact h i hp rfl
lemma jdef (C : Clone) (hc : ∀ k f, joinC.mem k f → C.mem k f) {n} (p : (Fin n → Bool) → Prop) : Def L Bool C n p := by
  classical
  let e := (Fintype.equivFin (Fin n → Bool)).symm
  let S := fun i => p (e i)
  have H := Def.conn (C := C) (fun v => ∃ i, S i ∧ v i) (hc _ _ ⟨S,fun _ => Iff.rfl⟩) (fun i => atom C (e i) true)
  convert H using 1
  funext v; apply propext; simp [S]; constructor
  · intro h; obtain ⟨i,rfl⟩ := e.surjective v; exact ⟨i,h,rfl⟩
  · rintro ⟨i,h,rfl⟩; exact h
lemma narrow {k f} (hf : (core L Bool).mem k f) : (∃ b : Prop, ∀ v, f v ↔ b) ∨ ∃ i, ∀ v, f v ↔ v i := by
  obtain ⟨S,hs⟩ := hf meet (fun _ _ _ => mdef _)
  obtain ⟨T,ht⟩ := hf joinC (fun _ _ _ => jdef _ (fun _ _ => id) _)
  by_cases h : ∃ t, T t
  · obtain ⟨t,ht'⟩ := h
    have sub := (hs (fun j => j = t)).mp ((ht _).mpr ⟨t,ht',rfl⟩)
    by_cases st : S t
    · right; exact ⟨t, fun v => (hs v).trans ⟨fun a => a t st,fun a j hj => sub j hj ▸ a⟩⟩
    · left; refine ⟨True, fun v => (hs v).trans ⟨fun _ => trivial,fun _ i hi => ?_⟩⟩; exact (st (sub i hi ▸ hi)).elim
  · left; refine ⟨False, fun v => (ht v).trans ?_⟩; aesop
abbrev maj := Bool.atLeastTwo
lemma idemM (x : Bool) : maj x x x = x := by cases x <;> rfl
abbrev mix {n} (v w u : Fin n → Bool) := fun i => maj (v i) (w i) (u i)
def Closed {n} (p : (Fin n → Bool) → Prop) := ∀ v w u, p v → p w → p u → p (mix v w u)
def Good {n} (p : (Fin n → Bool) → Prop) := Closed p ∨ Closed (fun v => ¬p v)
lemma mixTerm {n} (t : Term L Bool n) (v w u : Fin n → Bool) : val t (mix v w u) = maj (val t v) (val t w) (val t u) := by
  cases t with
  | var a => cases a with
             | inl i => rfl
             | inr x => exact (idemM x).symm
  | func e => exact nomatch e
lemma mixCons {n} (a b c : Bool) (v w u : Fin n → Bool) : mix (Fin.cons a v) (Fin.cons b w) (Fin.cons c u) = Fin.cons (maj a b c) (mix v w u) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
lemma cEx {n} {p : (Fin (n+1) → Bool) → Prop} (h : Closed p) : Closed (fun v => ∃ x, p (Fin.cons x v)) := by
  rintro v w u ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
  exact ⟨_, mixCons a b c v w u ▸ h _ _ _ ha hb hc⟩
lemma cAll {n} {p : (Fin (n+1) → Bool) → Prop} (h : Closed p) : Closed (fun v => ∀ x, p (Fin.cons x v)) := by
  intro v w u hv hw hu x
  have H := h _ _ _ (hv x) (hw x) (hu x)
  rwa [mixCons, idemM] at H
lemma invariant {n p} (h : Def L Bool (core L Bool) n p) : Good p := by
  classical
  induction h with
  | eq s t => left; intro v w u hv hw hu; rw [mixTerm,mixTerm,hv,hw,hu]
  | rel r t =>
    obtain ⟨b,a⟩ := r
    have H : Closed (fun v => (fun i => val (t i) v) = a) := by
      intro v w u hv hw hu; funext i
      rw [mixTerm, congrFun hv i, congrFun hw i, congrFun hu i, idemM]
    cases b with
    | true => exact Or.inl H
    | false => right; change Closed (fun v => ¬ ((fun i => val (t i) v) ≠ a)); simpa using H
  | conn f hf hp ih =>
    rcases narrow hf with ⟨b,hb⟩ | ⟨i,hi⟩
    · left; intro v w u hv _ _; exact (hb _).mpr ((hb _).mp hv)
    · simpa only [Good,Closed,hi] using ih i
  | ex h ih =>
    rcases ih with h | h
    · exact Or.inl (cEx h)
    · right; simpa only [not_exists] using cAll h
  | all h ih =>
    rcases ih with h | h
    · exact Or.inl (cAll h)
    · right; simpa only [Classical.not_forall] using cEx h

abbrev parity (v : Fin 3 → Bool) := xor (xor (v 0) (v 1)) (v 2) = true
lemma bad : ¬ Good parity := by
  rintro (h|h)
  · have H := h ![true,false,false] ![false,true,false] ![false,false,true] rfl rfl rfl
    exact Bool.noConfusion H
  · have H := h ![false,true,true] ![true,false,true] ![true,true,false] (by decide) (by decide) (by decide)
    exact H rfl
end Counter
open Counter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474695.main) := by
  intro h
  exact bad (invariant (h L Bool 3 parity (jdef full (fun _ _ _ => trivial) _)))
