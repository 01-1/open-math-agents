import Mathlib.Init

/-!
# A231270. Rows with letter-disjoint American English number names

Source: https://oeis.org/A231270. Credit: @darad124.
Use American short-scale cardinal names without "and". For arbitrarily large
scale names use the Conway–Wechsler extension described in The Book of Numbers
(Conway and Guy) and https://kyodaisuu.github.io/illion/. Use the spelling
"quin" in compound scale names as in the cited table. Ignore spaces and hyphens.
-/

namespace OMA.S_oeis_a231270

private def word (words : List String) (i : Nat) := words[i]?.getD ""

def small (n : Nat) : String :=
  word ["","one","two","three","four","five","six","seven","eight","nine","ten",
        "eleven","twelve","thirteen","fourteen","fifteen","sixteen","seventeen",
        "eighteen","nineteen"] n

def underHundred (n : Nat) : String :=
  if n < 20 then small n else
  word ["","","twenty","thirty","forty","fifty","sixty","seventy","eighty","ninety"]
    (n/10) ++ small (n%10)

def chunk (n : Nat) : String :=
  (if n < 100 then "" else small (n/100) ++ "hundred") ++ underHundred (n%100)

/-- Stem of one group of a scale index, before the suffix "illi". -/
def stem (n : Nat) : String := Id.run do
  if n < 10 then
    return word ["n","m","b","tr","quadr","quint","sext","sept","oct","non"] n
  let u := n%10
  let t := n/10%10
  let h := n/100
  let flags := if t > 0 then
    word ["","N","MS","NS","NS","NS","N","N","MX",""] t
    else word ["","NX","N","NS","NS","NS","N","N","MX",""] h
  let unit := word ["","un","duo","tre","quattuor","quin","se","septe","octo","nove"] u
  let joiner := if u == 3 && (flags.contains 'S' || flags.contains 'X') then "s"
    else if u == 6 && flags.contains 'S' then "s"
    else if u == 6 && flags.contains 'X' then "x"
    else if (u == 7 || u == 9) && flags.contains 'M' then "m"
    else if (u == 7 || u == 9) && flags.contains 'N' then "n" else ""
  let tens := word ["","deci","viginti","triginta","quadraginta","quinquaginta",
    "sexaginta","septuaginta","octoginta","nonaginta"] t
  let hundreds := word ["","centi","ducenti","trecenti","quadringenti","quingenti",
    "sescenti","septingenti","octingenti","nongenti"] h
  return (unit ++ joiner ++ tens ++ hundreds).dropEnd 1 |>.toString

/-- Read the base-1000 groups of an -illion index from high to low. -/
def illion (n : Nat) : String :=
  if n < 1000 then stem n ++ "illi" else illion (n/1000) ++ stem (n%1000) ++ "illi"
termination_by n

def scale : Nat → String
  | 0 => ""
  | 1 => "thousand"
  | i+2 => illion (i+1) ++ "on"

/-- Sparse base-1000 notation, with (place, nonzero coefficient) in
descending order. The empty list represents zero. -/
abbrev Numeral := List (Nat × Nat)

def valid (xs : Numeral) : Prop :=
  xs.Pairwise (fun a b => b.1 < a.1) ∧ ∀ a ∈ xs, 0 < a.2 ∧ a.2 < 1000

def value (xs : Numeral) : Nat := (xs.map fun (i,c) => c*1000^i).sum

def letters : Numeral → String
  | [] => "zero"
  | x::xs => String.join ((x::xs).map fun (i,c) => chunk c ++ scale i)

def inRow (r x : Numeral) : Prop :=
  (letters r).toList.all (fun c => !(letters x).toList.contains c) = true

def lastRow := 6000000000000000000006006000006

theorem main : (∀ r x, valid r → valid x → value r = lastRow →
      (inRow r x ↔ value x = 3)) ∧
    (∀ r x, valid r → valid x → lastRow < value r → ¬ inRow r x) := by
  sorry

end OMA.S_oeis_a231270
