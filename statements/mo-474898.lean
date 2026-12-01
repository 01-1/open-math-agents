import Mathlib

/-! # A property of < in Primitive recursive arithmetic
Source: https://mathoverflow.net/questions/474898
-/
namespace OMA.S_mo_474898

def sg : Nat → Nat
  | 0 => 0
  | _ + 1 => 1

def pred : Nat → Nat
  | 0 => 0
  | n + 1 => n

def minus : Nat → Nat → Nat
  | a, 0 => a
  | a, b + 1 => pred (minus a b)

def Klt (x y : Nat) : Nat := sg (minus (x + 1) y)

theorem main : (∀ x y, minus (x+1) y = 1 → x = y) ∧
    (∀ x y, Klt x (y+1) = 0 → Klt x y = 0 ∨ x = y) := by sorry
end OMA.S_mo_474898
