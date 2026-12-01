import OMAStatements.S_mo_256795
import Mathlib
open OMA.S_mo_256795
namespace Harrop
def R (h : List F) : F → Type
| .atom n => D h (.atom n)
| .bot => D h .bot
| .conj a b => R h a × R h b
| .disj a b => Sum (R h a) (R h b)
| .arr a b => D h (.arr a b) × (R h a → R h b)

def readR {h : List F} : (a : F) → R h a → D h a
| .atom _, v => v
| .bot, v => v
| .conj _ _, v => .pair (readR _ v.1) (readR _ v.2)
| .disj _ _, .inl v => .inl (readR _ v)
| .disj _ _, .inr v => .inr (readR _ v)
| .arr _ _, v => v.1

def boom {h : List F} (d : D h .bot) : (a : F) → R h a
| .atom _ => .abort d
| .bot => d
| .conj a b => (boom d a, boom d b)
| .disj a _ => .inl (boom d a)
| .arr _ b => (.abort d, fun _ => boom d b)

abbrev RE (g h : List F) := (a : F) → a ∈ g → R h a

def addR {g h : List F} {x : F} (e : RE g h) (v : R h x) : RE (x::g) h := by
  intro a m
  if eq : a = x then exact eq.symm ▸ v else exact e a ((List.mem_cons.mp m).resolve_left eq)

def evalD {h g : List F} {a : F} (d : D g a) (e : RE g h) : R h a :=
  match d with
  | .hyp m => e _ m
  | .abort t => boom (evalD t e) _
  | .pair s t => (evalD s e, evalD t e)
  | .fst t => (evalD t e).1
  | .snd t => (evalD t e).2
  | .inl t => Sum.inl (evalD t e)
  | .inr t => Sum.inr (evalD t e)
  | .cases t s u => Sum.elim (fun v => evalD s (addR e v)) (fun v => evalD u (addR e v)) (evalD t e)
  | .lam t => (D.sub (.lam t) (fun z m => readR z (e z m)), fun v => evalD t (addR e v))
  | .app s t => (evalD s e).2 (evalD t e)
  | .sub t s => evalD t (fun z m => evalD (s z m) e)
termination_by structural d

def transform (a b c : F) (d : D [] (.arr (neg a) (.disj b c))) : D [] (.disj (.arr (neg a) b) (.arr (neg a) c)) := by
  let n : D [neg a] (neg a) := .hyp List.mem_cons_self
  let f := evalD d (h := [neg a]) (fun _ m => False.elim (List.not_mem_nil m))
  cases f.2 (n, fun v => D.app n (readR a v)) with
  | inl v => exact .inl (.lam (readR b v))
  | inr v => exact .inr (.lam (readR c v))
end Harrop

theorem OMA.solution : type_of% @OMA.S_mo_256795.main := by
  exact ⟨Harrop.transform⟩
