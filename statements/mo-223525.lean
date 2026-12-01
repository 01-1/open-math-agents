import Mathlib
/-! # A Question on Provability Logic and Co-Necessitation
https://mathoverflow.net/questions/223525 -/
namespace OMA.S_mo_223525
inductive F where
  | var : ℕ → F
  | bot : F
  | imp : F → F → F
  | box : F → F

def neg (a : F) := F.imp a F.bot

-- A propositional assignment treats boxed formulas as opaque letters.
def propVal (v : F → Prop) : F → Prop
  | .var n => v (.var n)
  | .bot => False
  | .imp a b => propVal v a → propVal v b
  | .box a => v (.box a)

inductive Der (cn : Bool) : F → Prop where
  | taut (a) : (∀ v, propVal v a) → Der cn a
  | K (a b) : Der cn (.imp (.box (.imp a b)) (.imp (.box a) (.box b)))
  | L (a) : Der cn (.imp (.box (.imp (.box a) a)) (.box a))
  | mp {a b} : Der cn (.imp a b) → Der cn a → Der cn b
  | nec {a} : Der cn a → Der cn (.box a)
  | conec {a} : cn = true → Der cn (.box a) → Der cn a

theorem main : ∀ g : F, Der false (.imp g (neg (.box g))) → Der false (.imp (neg (.box g)) g) → ¬ Der true g ∧ ¬ Der true (neg g) := by sorry
end OMA.S_mo_223525
