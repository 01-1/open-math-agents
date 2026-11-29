import Mathlib

/-!
# Are infinite loops possible in the game Prodway?

Source: https://mathoverflow.net/questions/455347 (cross-posted as Puzzling Stack Exchange
question 121944).

The question asks whether infinitely repeating sequences of moves (cycles) are possible in the
game Prodway. The rules, from the question:

* Two players, Black and White, play on the points of an initially empty square grid. The top and
  bottom edges are Black's; the left and right edges are White's.
* A crosscut is a 2x2 area with two diagonally adjacent black stones and two diagonally adjacent
  white stones.
* Black plays first, then turns alternate. On a turn the player places a stone of their color on
  an empty point, or on a point holding an enemy stone: then the enemy stone is first moved to an
  orthogonally adjacent empty point. The newly placed stone must not be part of any crosscut. If
  the moved enemy stone is part of one or more crosscuts, the other enemy stones in those
  crosscuts are removed.
* A player wins if, after a full move by either player, a chain of orthogonally connected stones
  of their color touches both edges of their color. Passing is not allowed; a player with no
  legal move has their turn skipped.

Conventions:
* The board size is not fixed by the source, so `main` asks for some board size `n ≥ 1`.
* Row `0` is the top edge and column `0` the left edge. `cell b r c` reads a point by natural
  coordinates; points off the board read as empty.
* `Legal late P m b'`: in position `P`, move `m` is legal and leaves board `b'`.
  `place r c` puts a stone on the empty point `(r, c)`. `push r c r' c'` moves the enemy stone at
  `(r, c)` to the adjacent empty point `(r', c')`, puts the mover's stone at `(r, c)`, then
  removes every other stone of the moved stone's color that shares a crosscut with it.
* The source does not say whether the new stone's crosscut test comes before or after those
  removals. `late = false` tests before the removals, `late = true` tests after. `main` asks for a
  cycle under each of the two readings.
* `Step late P Q`: the game goes from `P` to `Q` in one turn: nobody has won in `P`, and either
  the player to move makes a legal move, or has none and is skipped. A play along `Step` from the
  empty board never reaches a won position, so it is a game that never ends.
* A cycle is a play from the empty board that is periodic from some turn on.
-/

namespace OMA.S_mo_455347

/-- Stone colors. -/
inductive Stone
  | black
  | white
  deriving DecidableEq

/-- The other color. -/
def Stone.other : Stone → Stone
  | .black => .white
  | .white => .black

/-- An `n × n` board: each point is empty or holds a stone. -/
abbrev Board (n : ℕ) := Fin n → Fin n → Option Stone

/-- The point in row `r`, column `c`; points off the board read as empty. -/
def cell {n : ℕ} (b : Board n) (r c : ℕ) : Option Stone :=
  if h : r < n ∧ c < n then b ⟨r, h.1⟩ ⟨c, h.2⟩ else none

/-- The 2x2 area with top-left point `(i, j)` is a crosscut. -/
def Crosscut {n : ℕ} (b : Board n) (i j : ℕ) : Prop :=
  ∃ s : Stone, cell b i j = some s ∧ cell b (i + 1) (j + 1) = some s ∧
    cell b i (j + 1) = some s.other ∧ cell b (i + 1) j = some s.other

/-- The point `(r, c)` lies in the 2x2 area with top-left point `(i, j)`. -/
def InArea (i j r c : ℕ) : Prop := (r = i ∨ r = i + 1) ∧ (c = j ∨ c = j + 1)

/-- The point `(r, c)` is part of a crosscut. -/
def InCrosscut {n : ℕ} (b : Board n) (r c : ℕ) : Prop :=
  ∃ i j, InArea i j r c ∧ Crosscut b i j

/-- The points `(r, c)` and `(r', c')` are part of a common crosscut. -/
def ShareCrosscut {n : ℕ} (b : Board n) (r c r' c' : ℕ) : Prop :=
  ∃ i j, InArea i j r c ∧ InArea i j r' c' ∧ Crosscut b i j

/-- Orthogonal adjacency of points. -/
def Adjacent (r c r' c' : ℕ) : Prop :=
  (r = r' ∧ (c + 1 = c' ∨ c' + 1 = c)) ∨ (c = c' ∧ (r + 1 = r' ∨ r' + 1 = r))

/-- The board `b` with the point `(r, c)` set to `v`. -/
def setCell {n : ℕ} (b : Board n) (r c : ℕ) (v : Option Stone) : Board n :=
  fun i j => if i.val = r ∧ j.val = c then v else b i j

/-- A position: the board and the player to move. -/
structure Pos (n : ℕ) where
  board : Board n
  toMove : Stone

/-- A move: place on an empty point, or push the enemy stone at `(r, c)` to `(r', c')`. -/
inductive Move
  | place (r c : ℕ)
  | push (r c r' c' : ℕ)

/-- The board after a push, before any removal. -/
def pushed {n : ℕ} (P : Pos n) (r c r' c' : ℕ) : Board n :=
  setCell (setCell P.board r' c' (some P.toMove.other)) r c (some P.toMove)

/-- On board `b`, the point `(i, j)` holds a stone of color `s` that is removed because it shares
a crosscut with the moved stone at `(r, c)`. -/
def Captured {n : ℕ} (b : Board n) (s : Stone) (r c : ℕ) (i j : Fin n) : Prop :=
  b i j = some s ∧ ¬ (i.val = r ∧ j.val = c) ∧ ShareCrosscut b i.val j.val r c

/-- In position `P`, move `m` is legal and leaves the board `b'`. -/
def Legal {n : ℕ} (late : Bool) (P : Pos n) : Move → Board n → Prop
  | .place r c, b' => r < n ∧ c < n ∧ cell P.board r c = none ∧
      (∀ i j, b' i j = setCell P.board r c (some P.toMove) i j) ∧ ¬ InCrosscut b' r c
  | .push r c r' c', b' => r < n ∧ c < n ∧ r' < n ∧ c' < n ∧ Adjacent r c r' c' ∧
      cell P.board r c = some P.toMove.other ∧ cell P.board r' c' = none ∧
      (∀ i j, (Captured (pushed P r c r' c') P.toMove.other r' c' i j → b' i j = none) ∧
        (¬ Captured (pushed P r c r' c') P.toMove.other r' c' i j →
          b' i j = pushed P r c r' c' i j)) ∧
      ¬ InCrosscut (if late then b' else pushed P r c r' c') r c

/-- The first edge of a color: Black the top row, White the left column. -/
def Edge1 : Stone → ℕ → ℕ → Prop
  | .black, r, _ => r = 0
  | .white, _, c => c = 0

/-- The second edge of a color: Black the bottom row, White the right column. -/
def Edge2 (n : ℕ) : Stone → ℕ → ℕ → Prop
  | .black, r, _ => r + 1 = n
  | .white, _, c => c + 1 = n

/-- Two orthogonally adjacent points both hold a stone of color `s`. -/
def Link {n : ℕ} (b : Board n) (s : Stone) (x y : ℕ × ℕ) : Prop :=
  cell b x.1 x.2 = some s ∧ cell b y.1 y.2 = some s ∧ Adjacent x.1 x.2 y.1 y.2

/-- A chain of stones of color `s` touches both edges of color `s`. -/
def Wins {n : ℕ} (b : Board n) (s : Stone) : Prop :=
  ∃ x y : ℕ × ℕ, cell b x.1 x.2 = some s ∧ Edge1 s x.1 x.2 ∧ cell b y.1 y.2 = some s ∧
    Edge2 n s y.1 y.2 ∧ Relation.ReflTransGen (Link b s) x y

/-- Some player has won. -/
def GameOver {n : ℕ} (P : Pos n) : Prop := Wins P.board .black ∨ Wins P.board .white

/-- One turn of the game: a legal move, or a skipped turn when there is no legal move. -/
inductive Step {n : ℕ} (late : Bool) : Pos n → Pos n → Prop
  | move (P : Pos n) (m : Move) (b' : Board n) :
      ¬ GameOver P → Legal late P m b' → Step late P ⟨b', P.toMove.other⟩
  | skip (P : Pos n) :
      ¬ GameOver P → (∀ m b', ¬ Legal late P m b') → Step late P ⟨P.board, P.toMove.other⟩

/-- The empty board with Black to move. -/
def start (n : ℕ) : Pos n := ⟨fun _ _ => none, .black⟩

/-- Under either reading of the rules, some square board has a game of Prodway from the empty
board that never ends and repeats periodically from some turn on. -/
theorem main : ∀ late : Bool, ∃ n : ℕ, 0 < n ∧ ∃ f : ℕ → Pos n, f 0 = start n ∧
    (∀ k, Step late (f k) (f (k + 1))) ∧
    ∃ p N : ℕ, 0 < p ∧ ∀ k, N ≤ k → f (k + p) = f k := by
  sorry

end OMA.S_mo_455347
