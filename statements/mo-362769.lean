import Mathlib.Data.Real.Basic

/-!
# Rent-splitting English / second-price auction incentives

Source: https://mathoverflow.net/questions/362769

Three roommates hold an auction to decide who gets the one superior room in an apartment
with total monthly rent `p`. The winner pays `p / 3 + δ` (and receives the superior room,
worth `v i` more than the two identical smaller rooms), while each of the two losers pays
`p / 3 - δ / 2`.

Unlike a traditional second-price / English auction, losers benefit when `δ` is large.
The question asks whether each bidder `i` is still incentivized never to bid higher than
their indifference value. The answer is no: overbidding above `indiffThreshold (v i)` can
strictly increase a bidder's utility by raising `δ` while still losing.
-/

namespace OMA.S_mo_362769

/-- The second-highest bid among three bidders. -/
noncomputable def secondHighest (b : Fin 3 → ℝ) : ℝ :=
  min (max (b 0) (b 1)) (min (max (b 0) (b 2)) (max (b 1) (b 2)))

/-- A winner-selection rule chooses a bidder whose bid is maximal. -/
def IsValidWinner (winner : (Fin 3 → ℝ) → Fin 3) : Prop :=
  ∀ (b : Fin 3 → ℝ) (j : Fin 3), b j ≤ b (winner b)

/-- Net utility of bidder `i` when total rent is `p`, big-room premium is `v i`,
winner is `w`, and the auction price parameter is `δ`. -/
noncomputable def utility (p : ℝ) (v : Fin 3 → ℝ) (w : Fin 3) (δ : ℝ) (i : Fin 3) : ℝ :=
  if i = w then v i - (p / 3 + δ) else -(p / 3 - δ / 2)

/-- The indifference threshold for `δ` at which bidder `i` is indifferent between winning
and losing: `v i - (p / 3 + δ) = -(p / 3 - δ / 2) ↔ δ = (2 / 3) * v i`. -/
noncomputable def indiffThreshold (v_i : ℝ) : ℝ := (2 / 3) * v_i

/-- Claim that in this rent-splitting second-price auction, bidding at most one's
indifference threshold is weakly dominant for every bidder. (False; disproved in
`proofs/mo-362769.lean`.) -/
theorem main :
    ∃ winner : (Fin 3 → ℝ) → Fin 3, IsValidWinner winner ∧
      ∀ (p : ℝ), 0 < p →
      ∀ (v : Fin 3 → ℝ), (∀ j, 0 < v j) →
      ∀ (i : Fin 3) (b : Fin 3 → ℝ), (∀ j, 0 < b j) →
      ∀ (b' : ℝ), indiffThreshold (v i) < b' →
        ∃ b_low : ℝ, 0 ≤ b_low ∧ b_low ≤ indiffThreshold (v i) ∧
          utility p v (winner (Function.update b i b')) (secondHighest (Function.update b i b')) i ≤
          utility p v (winner (Function.update b i b_low)) (secondHighest (Function.update b i b_low)) i := by
  sorry

end OMA.S_mo_362769
