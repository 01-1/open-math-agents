import OMAStatements.S_mo_223525
import Mathlib
open OMA.S_mo_223525
namespace KripkeGL
private def sat : F → ℕ → Prop
  | .var _, _ => False
  | .bot, _ => False
  | .imp a b, n => sat a n → sat b n
  | .box a, n => ∀ m < n, sat a m
private theorem evalAt (n : ℕ) (a : F) : propVal (fun f => sat f n) a ↔ sat a n := by
  induction a with
  | imp a b ha hb => simp only [propVal, sat, ha, hb]
  | _ => rfl
private theorem sound {c a} (d : Der c a) : ∀ n, sat a n := by
  induction d with
  | taut a h => exact fun n => (evalAt n a).mp (h _)
  | K a b => exact fun _ h k m hm => h m hm (k m hm)
  | L a =>
    intro n h m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      exact h m hm (fun j hj => ih j hj (lt_trans hj hm))
  | mp _ _ h k => exact fun n => h n (k n)
  | nec _ h => exact fun _ m _ => h m
  | conec _ _ h => exact fun n => h (n+1) n (Nat.lt_succ_self n)
private theorem result (g : F) (p : Der false (.imp g (neg (.box g)))) (q : Der false (.imp (neg (.box g)) g)) : ¬ Der true g ∧ ¬ Der true (neg g) := by
  have h0 : ¬ sat g 0 := fun hg => sound p 0 hg (fun m hm => False.elim ((Nat.not_lt_zero m) hm))
  have h1 : sat g 1 := sound q 1 (fun hb => h0 (hb 0 (by decide)))
  exact ⟨fun d => h0 (sound d 0), fun d => sound d 1 h1⟩
end KripkeGL

theorem OMA.solution : type_of% @OMA.S_mo_223525.main := by
  exact KripkeGL.result
