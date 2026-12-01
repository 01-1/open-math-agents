import Mathlib
/-! # Joint distribution on order statistics and sample history
https://mathoverflow.net/questions/236434

`n` observations precede the specified suffix of length `m`. Values in `Fin P` encode 1 through P. The rank test for value v at zero-based rank j is (# strictly below v) ≤ j < (# at or below v).
-/
namespace OMA.S_mo_236434
abbrev Word (P n : ℕ) := Fin n → Fin P
def hist {P n} (x : Word P n) (v : Fin P) : ℕ := ∑ i : Fin n, if x i = v then 1 else 0
def ranks {P m} (n : ℕ) (y : Word P m) (h : Fin P → ℕ) : Prop := ∀ i, (∑ v : Fin P, if v < y i then h v else 0) ≤ n + i.val ∧ n + i.val < (∑ v : Fin P, if v ≤ y i then h v else 0)
noncomputable def ways {P m} (n : ℕ) (y : Word P m) : ℕ → (Fin P → ℕ) → ℕ
| 0, h => by classical exact if ranks n y h then 1 else 0
| r+1, h => ∑ a : Fin P, ways n y r (fun v => h v + if a = v then 1 else 0)
open Classical in
theorem main : ∀ (P n m : ℕ), 0 < P → 0 < m → ∀ (s y : Word P m),
 ((Finset.univ.filter (fun w : Word P n × Word P m => w.2 = s ∧ ranks n y (fun v => hist w.2 v + hist w.1 v))).card : ℚ) / Fintype.card (Word P n × Word P m) = (ways n y n (hist s) : ℚ) / (P : ℚ)^(n+m) := by sorry
end OMA.S_mo_236434
