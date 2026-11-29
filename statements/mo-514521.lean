import Mathlib

/-!
# MathOverflow 514521: does optimal play in the mod-5 finger game 1 + 1 terminate?

Source: https://mathoverflow.net/questions/514521 (Regarding the outcome of a game).

The state is `((a₁, a₂), (b₁, b₂))`, the two hands of player 1 and of player 2, each a value in
`ℤ/5ℤ` (`ZMod 5`). The initial state is `((1, 1), (1, 1))`. Player 1 moves first, then the
players alternate. On a turn the player to move makes one of these moves.

* Attack: choose an own hand `aᵢ ≠ 0` and an opponent hand `bⱼ ≠ 0`; then `bⱼ` becomes
  `bⱼ + aᵢ mod 5`. A hand with value `0` is dead and cannot attack.
* Special move: replace the own pair `(a₁, a₂)` by any pair `(a₁', a₂')` in `(ℤ/5ℤ)²` with
  `a₁' + a₂' ≡ a₁ + a₂ (mod 5)` and `{a₁', a₂'} ≠ {a₁, a₂}` as sets. The source puts no other
  limit on the new pair, so it may revive a dead hand or set a hand to `0`.
  The source adds: after performing the special move, it cannot be used again in the next round.
  This file reads that limit as: a player who made a special move may not make one on their own
  next turn. The special move of the opponent puts no limit on the mover.

A player both of whose hands are `0` loses, and the game stops there.

The question: under optimal play from the initial state, does the game end in finitely many
moves, or does it cycle forever? In a game whose state graph has cycles, optimal play ends exactly
when one of the two players can force a win, that is, can make sure the opponent loses after
finitely many moves whatever the opponent does. So `main` states that the game ends under optimal
play; its negation states that neither player can force a win, so optimal play cycles forever.

Not formalized: the question about the historical literature, and the open-ended edit about
general techniques for `ℤ/nℤ` and how the cycle grows with `n`.
-/

namespace OMA.S_mo_514521

/-- The two hands of one player, each a value in `ℤ/5ℤ`. -/
abbrev Hands := ZMod 5 × ZMod 5

/-- A position, seen from the player about to move. -/
structure Pos where
  /-- The hands of the player to move. -/
  mover : Hands
  /-- The hands of the other player. -/
  other : Hands
  /-- The previous move of the player to move was a special move. -/
  moverUsedSpecial : Bool
  /-- The move just made, by the other player, was a special move. -/
  otherUsedSpecial : Bool

/-- Hand `i` of a pair of hands. -/
def hand (h : Hands) (i : Fin 2) : ZMod 5 := if i = 0 then h.1 else h.2

/-- The pair `h` after `x` is added to hand `j`, mod 5. -/
def hit (h : Hands) (j : Fin 2) (x : ZMod 5) : Hands :=
  if j = 0 then (h.1 + x, h.2) else (h.1, h.2 + x)

/-- The game is over: some player has both hands at `0`. -/
def Pos.over (p : Pos) : Prop := p.mover = (0, 0) ∨ p.other = (0, 0)

/-- `Move p q`: the player to move at `p` has a legal move that leads to `q`, where the other
player is then to move. No move is possible once the game is over. -/
inductive Move : Pos → Pos → Prop
  /-- Attack with own hand `i ≠ 0` on the opponent hand `j ≠ 0`. -/
  | attack (p : Pos) (i j : Fin 2) : ¬ p.over → hand p.mover i ≠ 0 → hand p.other j ≠ 0 →
      Move p ⟨hit p.other j (hand p.mover i), p.mover, p.otherUsedSpecial, false⟩
  /-- Special move to the new own pair `(c, d)`, allowed only if the mover did not make a
  special move on their previous turn. -/
  | special (p : Pos) (c d : ZMod 5) : ¬ p.over → p.moverUsedSpecial = false →
      c + d = p.mover.1 + p.mover.2 → ({c, d} : Set (ZMod 5)) ≠ {p.mover.1, p.mover.2} →
      Move p ⟨p.other, (c, d), p.otherUsedSpecial, true⟩

/-- `Forced true p`: the player to move at `p` can force a win.
`Forced false p`: the other player can force a win. -/
inductive Forced : Bool → Pos → Prop
  /-- The other player has lost and the player to move has not. -/
  | otherLost (p : Pos) : p.other = (0, 0) → p.mover ≠ (0, 0) → Forced true p
  /-- The player to move has lost. -/
  | moverLost (p : Pos) : p.mover = (0, 0) → Forced false p
  /-- The player to move has a move after which the other player cannot escape a loss. -/
  | move (p q : Pos) : Move p q → Forced false q → Forced true p
  /-- The game is not over and every move of the player to move gives the other player a
  forced win. -/
  | allMoves (p : Pos) : ¬ p.over → (∀ q, Move p q → Forced true q) → Forced false p

/-- The initial state `((1, 1), (1, 1))`, player 1 to move, no special move made yet. -/
def start : Pos := ⟨(1, 1), (1, 1), false, false⟩

/-- Under optimal play from the initial state the game ends after finitely many moves: player 1
or player 2 can force a win. -/
theorem main : Forced true start ∨ Forced false start := by
  sorry

end OMA.S_mo_514521
