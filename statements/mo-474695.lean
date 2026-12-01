import Mathlib
/-! # On necessary connectives in a structure
https://mathoverflow.net/questions/474695 -/
namespace OMA.S_mo_474695
abbrev Op (k : Nat) := (Fin k → Prop) → Prop
structure Clone where
  mem : ∀ k, Op k → Prop
  proj : ∀ k (i : Fin k), mem k (fun v => v i)
  comp : ∀ k n f (g : Fin k → Op n), mem k f → (∀ i, mem n (g i)) → mem n (fun v => f (fun i => g i v))
open FirstOrder
abbrev Term (L : FirstOrder.Language) (M : Type) (n : Nat) := L.Term (Fin n ⊕ M)
noncomputable def val {L : FirstOrder.Language} {M : Type} [L.Structure M] {n} (t : Term L M n) (v : Fin n → M) := t.realize (Sum.elim v id)
inductive Def (L : FirstOrder.Language) (M : Type) [L.Structure M] (C : Clone) : (n : Nat) → ((Fin n → M) → Prop) → Prop where
| eq {n} (s t : Term L M n) : Def L M C n (fun v => val s v = val t v)
| rel {n k} (r : L.Relations k) (t : Fin k → Term L M n) : Def L M C n (fun v => Language.Structure.RelMap r (fun i => val (t i) v))
| conn {n k} (f : Op k) (hf : C.mem k f) {p : Fin k → (Fin n → M) → Prop} (hp : ∀ i, Def L M C n (p i)) : Def L M C n (fun v => f (fun i => p i v))
| ex {n p} (h : Def L M C (n+1) p) : Def L M C n (fun v => ∃ x, p (Fin.cons x v))
| all {n p} (h : Def L M C (n+1) p) : Def L M C n (fun v => ∀ x, p (Fin.cons x v))
def full : Clone := ⟨fun _ _ => True, by simp, by simp⟩
def Strong (L : FirstOrder.Language) (M : Type) [L.Structure M] (C : Clone) := ∀ n p, Def L M full n p → Def L M C n p
def core (L : FirstOrder.Language) (M : Type) [L.Structure M] : Clone where
  mem k f := ∀ C, Strong L M C → C.mem k f
  proj k i C _ := C.proj k i
  comp k n f g hf hg C h := C.comp k n f g (hf C h) (fun i => hg i C h)
theorem main : ∀ (L : FirstOrder.Language.{0,0}) (M : Type) [L.Structure M] [Nonempty M], Strong L M (core L M) := by sorry
end OMA.S_mo_474695
