import Mathlib
/-! # Counting 0-1 square matrices of prescribed rational rank
https://mathoverflow.net/questions/283176 -/
namespace OMA.S_mo_283176

noncomputable def Count (n k : ℕ) : ℕ := Nat.card {A : Matrix (Fin n) (Fin n) Bool // (A.map (fun b => if b = true then (1 : ℚ) else 0)).rank = k}

theorem main : ∀ n k : ℕ, k ≤ n → 2 ^ (k * (n-k)) ≤ Count n k := by sorry
end OMA.S_mo_283176
