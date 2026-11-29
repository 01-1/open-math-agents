import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

/-! The no-13 case with bound 261. The dyadic window search and its
original soundness proof are adapted from aroth01, PR 46524.
The search reserves one three in the odd exponent class or while the
large Fermat divisor lies above the current window. A divisor of the
seed closes the 17 and 257 classes. -/

namespace X1Guarded

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)


-- Section 1. The checks, as functions that the kernel evaluates. They are written with the kernel's own
-- arithmetic on numerals (`Nat.mul`, `Nat.beq`, ...) and avoid `Nat.log2`.

/-- The product of the odd primes up to 47. -/
def PRIM : ℕ := 307444891294245705

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 v
  | Nat.succ f, b, e => Nat.mod (Nat.mul (Nat.pow (powMod v f b (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) v

/-- A certificate that `v` is not prime: a prime factor up to 47 (for `v > 47`), or the failure of Fermat's test
to the base 3. -/
def comp (fu v : ℕ) : Bool :=
  or (and (Nat.blt 47 v) (not (Nat.beq (Nat.gcd v PRIM) 1)))
    (and (Nat.blt 3 v) (not (Nat.beq (powMod v fu 3 (Nat.sub v 1)) 1)))

/-- Membership in a list of numbers. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

/-- From the power of two `pw` that brings `w` into `(N, 2 * N]`, the one for `cw = c * w`, where `pc` is the power
of two with `pc ≤ c < 2 * pc`. -/
def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

/-- The candidates `2 ^ i * (w * d) - 1` of the window `(N, 2 * N)`, for the products `d` of the first components
of a sublist; `pw` is the power of two for `w`. -/
def gen (N : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ
  | [], w, pw, acc =>
    cond (and (Nat.blt N (Nat.mul pw w)) (Nat.blt (Nat.mul pw w) (Nat.mul 2 N))) (Nat.sub (Nat.mul pw w) 1 :: acc) acc
  | e :: t, w, pw, acc =>
    cond (Nat.ble (Nat.mul e.1 w) N)
      (gen N t (Nat.mul e.1 w) (stepP N (Nat.mul e.1 w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc)

/-- The same for `w`, `3 * w`, `3 ^ 2 * w`, ... as long as the ledger allows the power of `3`. -/
def genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | Nat.succ k, w, pw, acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) (Nat.pow 3 8)) 0)))
      (genZ N OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N OQ w pw acc))
      acc

/-- The numbers known not to be simple primes of `n`. -/
def isBad (v : ℕ) : Bool := Nat.beq v 3

/-- A candidate that needs no attention: certainly not prime, known not to be a simple prime, or one of the listed
members. -/
def dead (fu : ℕ) (F : List ℕ) (v : ℕ) : Bool := or (comp fu v) (or (isBad v) (memB v F))

/-- The first member of the list that is not dead, with the members after it. -/
def firstLive (fu : ℕ) (F : List ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | v :: r => cond (dead fu F v) (firstLive fu F r) (some (v, r))

/-- The open members that do not divide `y1`. -/
def keepO (y1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

/-- The primes known to divide no `p + 1`. -/
def isClosed (mark : ℕ) (y : ℕ) : Bool := or (Nat.beq y 547) (Nat.beq y mark)

/-- The new member `y` of the window of `N` joins the open members, with its power of two, unless it is closed. -/
def consO (mark : ℕ) (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed mark y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

/-- The candidates that remain possible once `y` is a member: not `y`, sharing no member with `y + 1` (`D` is
`gcd (y + 1) Pi`), and within the ledger. -/
def keepR (y D S2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t =>
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) (Nat.pow 3 8)) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

/-- The members that are at least `N`. -/
def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

/-- The weight of the known members alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul 2 2187) Pi) (Nat.mul 2188 S)

/-- `ledgerGo S k r`: the first `t ≥ r` with `3 ^ (8)` dividing `3 ^ (t + 1) * S`, at most `r + k`. -/
def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 3 (Nat.succ r)) S) (Nat.pow 3 8)) 0) r (ledgerGo S k (Nat.succ r))

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 7 0

/-- The weight of the known members together with everything that can still come above `N` is too small. -/
def lowOkA (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : Bool :=
  and (Nat.ble 5 N)
    (Nat.blt (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 64) 1) 2188) S)
        (Nat.pow (Nat.succ N) (Nat.succ (Nat.add (List.length OQ) (ledgerLeftA S)))))
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 64)) 2187) Pi)
        (Nat.pow (Nat.sub N 1) (Nat.add (List.length OQ) (ledgerLeftA S)))) (Nat.sub N 3)))

/-- The next window starts at `2 * N - 1`. -/
def advN (N : ℕ) : ℕ := Nat.sub (Nat.mul 2 N) 1
/-- The power of two of the next window. -/
def advP (PN N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 PN) N') (Nat.mul 2 PN) PN
/-- The number of steps of the Fermat test in the next window. -/
def advFu (fu N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 N') (Nat.pow 256 fu)) fu (Nat.succ fu)

/-- Equality of lists of numbers. -/
def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqL s t)
  | _, _ => false

/-- Equality of lists of pairs of numbers. -/
def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.1 b.1) (and (Nat.beq a.2 b.2) (eqP s t))
  | _, _ => false

/-- Is the state at the start of a window one of the listed states (proved by another evaluation)? -/
def isHole : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)) → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _, _, _, _ => false
  | h :: t, Pi, N, S, PN, fu, F, OQ =>
    or (and (Nat.beq h.1 Pi) (and (Nat.beq h.2.1 N) (and (Nat.beq h.2.2.1 S) (and (Nat.beq h.2.2.2.1 PN)
        (and (Nat.beq h.2.2.2.2.1 fu) (and (eqL h.2.2.2.2.2.1 F) (eqP h.2.2.2.2.2.2 OQ)))))))
      (isHole t Pi N S PN fu F OQ)

/-- The search mark with fuel. A step is a contradiction of one of the two kinds; or a split on the first live candidate
`y` of the window (with `y` as a member, or without it); or, when no candidate is left, the next window, which is
either a listed state or searched in turn. -/
def stopEarly (mark N : ℕ) (F : List ℕ) (S : ℕ) : Bool :=
  Nat.beq mark 0 && Nat.beq (Nat.mod S 2187) 0 && Nat.ble (Nat.mul 2 N) 17179869184 &&
    F.all (fun x => Nat.blt x 17179869184)

def search (mark : ℕ) (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, N, PN, fu, F, OQ, S, Pi, l =>
    or (or (stopEarly mark N F S) (upOkA Pi S)) (or (lowOkA OQ S Pi N)
      (match firstLive fu F l with
      | none =>
        or (isHole holes Pi (advN N) S (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ)
          (search mark holes f (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi
            (genZ (advN N) OQ S 8 1 (Nat.mul 2 (advP PN (advN N))) []))
      | some (y, r) =>
        and (search mark holes f N PN fu F (consO mark y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
            (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
          (search mark holes f N PN fu F OQ S Pi r)))

-- Section 2. The same functions in the usual notation (all by unfolding).

theorem powMod_zero (v b e : ℕ) : powMod v 0 b e = 1 % v := rfl
theorem powMod_succ (v f b e : ℕ) :
    powMod v (f + 1) b e = (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v := rfl
theorem comp_eq (fu v : ℕ) : comp fu v =
    ((Nat.blt 47 v && !(Nat.beq (Nat.gcd v PRIM) 1)) || (Nat.blt 3 v && !(Nat.beq (powMod v fu 3 (v - 1)) 1))) := rfl
theorem memB_cons (v x : ℕ) (t : List ℕ) : memB v (x :: t) = (Nat.beq v x || memB v t) := rfl
theorem stepP_eq (N cw pc pw : ℕ) :
    stepP N cw pc pw = cond (Nat.ble (pw / pc * cw) (2 * N)) (pw / pc) (pw / pc / 2) := rfl
theorem gen_nil (N w pw : ℕ) (acc : List ℕ) : gen N [] w pw acc =
    cond (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N)) ((pw * w - 1) :: acc) acc := rfl
theorem gen_cons (N : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) : gen N (e :: t) w pw acc =
    cond (Nat.ble (e.1 * w) N) (gen N t (e.1 * w) (stepP N (e.1 * w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc) := rfl
theorem genZ_zero (N : ℕ) (OQ : List (ℕ × ℕ)) (S w pw : ℕ) (acc : List ℕ) : genZ N OQ S 0 w pw acc = acc := rfl
theorem genZ_succ (N : ℕ) (OQ : List (ℕ × ℕ)) (S k w pw : ℕ) (acc : List ℕ) : genZ N OQ S (k + 1) w pw acc =
    cond (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0))
      (genZ N OQ S k (3 * w) (stepP N (3 * w) 2 pw) (gen N OQ w pw acc)) acc := rfl
theorem dead_eq (fu : ℕ) (F : List ℕ) (v : ℕ) : dead fu F v = (comp fu v || (isBad v || memB v F)) := rfl
theorem firstLive_cons (fu : ℕ) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu F (v :: r) = cond (dead fu F v) (firstLive fu F r) (some (v, r)) := rfl
theorem keepO_cons (y1 : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    keepO y1 (e :: t) = cond (Nat.beq (y1 % e.1) 0) (keepO y1 t) (e :: keepO y1 t) := rfl
theorem consO_eq {mark : ℕ} (y PN : ℕ) (OQ : List (ℕ × ℕ)) :
    consO mark y PN OQ = cond (isClosed mark y) OQ ((y, cond (Nat.ble (2 * PN) y) (2 * PN) PN) :: OQ) := rfl
theorem keepR_cons (y D S2 v : ℕ) (t : List ℕ) : keepR y D S2 (v :: t) =
    cond (!(Nat.beq v y) && (Nat.beq (Nat.gcd (v + 1) D) 1 && !(Nat.beq ((v + 1) * S2 % 3 ^ 8) 0)))
      (v :: keepR y D S2 t) (keepR y D S2 t) := rfl
theorem keepGe_cons (N x : ℕ) (t : List ℕ) :
    keepGe N (x :: t) = cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t) := rfl
theorem upOkA_eq (Pi S : ℕ) : upOkA Pi S = Nat.ble (2 * 2187 * Pi) (2188 * S) := rfl
theorem ledgerGo_succ (S k r : ℕ) : ledgerGo S (k + 1) r =
    cond (Nat.beq (3 ^ (r + 1) * S % 3 ^ 8) 0) r (ledgerGo S k (r + 1)) := rfl
theorem lowOkA_eq (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : lowOkA OQ S Pi N =
    (Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * 2188 * S * (N + 1) ^ (OQ.length + ledgerLeftA S + 1))
      (2 * 2 ^ 64 * 2187 * Pi * (N - 1) ^ (OQ.length + ledgerLeftA S) * (N - 3))) := rfl
theorem advN_eq (N : ℕ) : advN N = 2 * N - 1 := rfl
theorem advP_eq (PN N' : ℕ) : advP PN N' = cond (Nat.ble (2 * PN) N') (2 * PN) PN := rfl
theorem advFu_eq (fu N' : ℕ) : advFu fu N' = cond (Nat.ble (2 * N') (256 ^ fu)) fu (fu + 1) := rfl

theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he
    rw [he, Nat.beq_refl] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h
    by_contra hlt
    rw [Nat.ble_eq_true_of_le (not_lt.mp hlt)] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (not_le.mpr h)

theorem blt_false {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hlt
    have h2 : Nat.blt a b = true := by
      rw [Nat.blt_eq]
      exact not_le.mp hlt
    rw [h2] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.blt a b
    · rfl
    · rw [Nat.blt_eq] at hb
      exact absurd hb (not_lt.mpr h)

-- Section 3. The setting.

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (mark : ℕ) (X : List ℕ) : List ℕ :=
  X.filter (fun c => !(isClosed mark c) && X.all (fun x => (x + 1) % c != 0))

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (mark : ℕ) (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 3 ∉ P
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  hc5 : ∀ p ∈ P, ¬ mark ∣ p + 1
  led : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m
  reserve : mark = 0 → (¬ 3^7 ∣ ∏ p ∈ P,(p+1)) ∨
    ∃ q ∈ P, 2^34 ≤ q ∧ 3 ∣ q+1

/-- What the numbers of a state say about the list `X` of known simple primes. -/
structure Base (mark : ℕ) (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  xP : ∀ x ∈ X, x ∈ P
  nd : X.Nodup
  hS : S = succProd X
  hPi : Pi = X.prod
  oq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2
  op : ∀ c ∈ opens mark X, ∃ e ∈ OQ, e.1 = c
  fX : ∀ x ∈ F, x ∈ X
  pn : ∃ k, PN = 2 ^ k
  pn1 : PN ≤ N
  pn2 : N < 2 * PN
  hfu : 2 * N ≤ 256 ^ fu

/-- The state at the start of a window: every simple prime below `N` is in `X`, and the members of `X` that are
at least `N` are listed in `F`. -/
structure Inv (mark : ℕ) (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  base : Base mark P X N PN fu F OQ S Pi
  cl : ∀ p ∈ P, p < N → p ∈ X
  fge : ∀ x ∈ X, N ≤ x → x ∈ F

/-- The state inside a window: every simple prime below `2 * N - 1` is in `X` or among the candidates `l` still
to be decided. -/
structure Win (mark : ℕ) (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ)
    (l : List ℕ) : Prop where
  base : Base mark P X N PN fu F OQ S Pi
  cov : ∀ p ∈ P, p + 1 < 2 * N → p ∈ X ∨ p ∈ l
  xb : ∀ x ∈ X, x ∈ F ∨ x + 1 < 2 * N
  lX : ∀ v ∈ l, v ∈ X → v ∈ F
  lb : ∀ v ∈ l, N ≤ v ∧ v + 1 < 2 * N

-- Section 4. Elementary lemmas.

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero, powMod_zero]
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    rw [powMod_succ, powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem prim_coprime {p : ℕ} (hp : p.Prime) (h47 : 47 < p) : Nat.gcd p PRIM = 1 := by
  have hP : PRIM = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), 0 < a ∧ a ≤ 47 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem not_comp {p fu : ℕ} (hp : p.Prime) (hfu : p - 1 < 256 ^ fu) : comp fu p = false := by
  rw [comp_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff]
  refine ⟨?_, ?_⟩
  · by_cases h47 : 47 < p
    · right
      rw [prim_coprime hp h47]
      rfl
    · left
      rw [blt_false]
      omega
  · by_cases h3 : 3 < p
    · right
      have hcop : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
      have h := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime hp] at h
      have h1 : 3 ^ (p - 1) % p = 1 := by
        have h2 : 3 ^ (p - 1) % p = 1 % p := h
        rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
        exact h2
      rw [powMod_eq p fu 3 (p - 1) hfu, h1]
      rfl
    · left
      rw [blt_false]
      omega

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    rw [memB_cons, Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem firstLive_none (fu : ℕ) (F : List ℕ) :
    ∀ l : List ℕ, firstLive fu F l = none → ∀ v ∈ l, dead fu F v = true
  | [], _, v, hv => absurd hv List.not_mem_nil
  | u :: r, h, v, hv => by
    rw [firstLive_cons] at h
    cases hd : dead fu F u
    · rw [hd, cond_false] at h
      exact absurd h (by simp)
    · rw [hd, cond_true] at h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact firstLive_none fu F r h v hv

theorem firstLive_some (fu : ℕ) (F : List ℕ) : ∀ (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive fu F l = some (y, r) →
    ∃ pre : List ℕ, l = pre ++ y :: r ∧ (∀ v ∈ pre, dead fu F v = true) ∧ dead fu F y = false
  | [], y, r, h => by
    have h0 : firstLive fu F [] = none := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | u :: t, y, r, h => by
    rw [firstLive_cons] at h
    cases hd : dead fu F u
    · rw [hd, cond_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, fun v hv => absurd hv List.not_mem_nil, hd⟩
    · rw [hd, cond_true] at h
      obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu F t y r h
      refine ⟨u :: pre, by rw [hl]; rfl, fun v hv => ?_, hy⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact hpre v hv

theorem mem_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by
    have h0 : keepO y1 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, e => by
    rw [keepO_cons]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (Nat.mod_eq_zero_of_dvd hdv)
      rw [cond_false, List.mem_cons, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hna⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)
      rw [cond_true, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd ha h2
        · exact ⟨h, h2⟩

theorem mem_keepR (y D S2 : ℕ) : ∀ (t : List ℕ) (v : ℕ), v ∈ keepR y D S2 t ↔
    v ∈ t ∧ v ≠ y ∧ Nat.gcd (v + 1) D = 1 ∧ ¬ 3 ^ 8 ∣ (v + 1) * S2
  | [], v => by
    have h0 : keepR y D S2 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, v => by
    rw [keepR_cons]
    cases hd : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 3 ^ 8) 0)))
    · have hna : ¬ (a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 8 ∣ (a + 1) * S2) := by
        rintro ⟨h1, h2, h3⟩
        have hb : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 &&
            !(Nat.beq ((a + 1) * S2 % 3 ^ 8) 0))) = true := by
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff]
          exact ⟨h1, by rw [h2]; rfl, fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)⟩
        rw [hb] at hd
        exact absurd hd (by simp)
      rw [cond_false, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff] at hd
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 8 ∣ (a + 1) * S2 :=
        ⟨hd.1, Nat.eq_of_beq_eq_true hd.2.1, fun h0 => hd.2.2 (Nat.mod_eq_zero_of_dvd h0)⟩
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem mem_keepGe (N : ℕ) : ∀ (t : List ℕ) (x : ℕ), x ∈ keepGe N t ↔ x ∈ t ∧ N ≤ x
  | [], x => by
    have h0 : keepGe N [] = [] := rfl
    rw [h0]
    simp
  | a :: t, x => by
    rw [keepGe_cons]
    cases hd : Nat.ble N a
    · have hna : ¬ N ≤ a := not_le.mpr (ble_false.mp hd)
      rw [cond_false, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · have ha : N ≤ a := Nat.le_of_ble_eq_true hd
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem eqL_eq : ∀ (s t : List ℕ), eqL s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqL [] (b :: t) = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqL (a :: s) [] = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, b :: t, h => by
    have h0 : eqL (a :: s) (b :: t) = (Nat.beq a b && eqL s t) := rfl
    rw [h0, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq s t h.2]

theorem eqP_eq : ∀ (s t : List (ℕ × ℕ)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqP [] (b :: t) = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqP (a :: s) [] = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqP_eq s t h.2.2]

theorem isHole_mem : ∀ (hs : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) (Pi N S PN fu : ℕ) (F : List ℕ)
    (OQ : List (ℕ × ℕ)), isHole hs Pi N S PN fu F OQ = true → (Pi, N, S, PN, fu, F, OQ) ∈ hs
  | [], Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole [] Pi N S PN fu F OQ = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | (a1, a2, a3, a4, a5, a6, a7) :: t, Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5, a6, a7) :: t) Pi N S PN fu F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (Nat.beq a4 PN && (Nat.beq a5 fu &&
          (eqL a6 F && eqP a7 OQ)))))) || isHole t Pi N S PN fu F OQ) := rfl
    rw [h0, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
        Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, eqL_eq _ _ h6, eqP_eq _ _ h7]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (isHole_mem t _ _ _ _ _ _ _ h)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem isClosed_false {mark : ℕ} {c : ℕ} : isClosed mark c = false ↔ c ≠ 547 ∧ c ≠ mark := by
  unfold isClosed
  simp only [Bool.or_eq_false_iff, beq_false_iff]

theorem mem_opens_iff {mark : ℕ} {X : List ℕ} {c : ℕ} :
    c ∈ opens mark X ↔ c ∈ X ∧ isClosed mark c = false ∧ ∀ x ∈ X, ¬ c ∣ x + 1 := by
  unfold opens
  rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx
    rw [bne_iff_ne] at h4
    exact h4 (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]
    exact fun h0 => h3 x hx (Nat.dvd_of_mod_eq_zero h0)

theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd
  rw [List.map_cons, List.prod_cons]

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 8 ∣ 3 ^ a * s) :
    3 ^ 8 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 3 ^ 8 ∣ 3 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by
    have h0 : ledgerGo S 0 r = r := rfl
    rw [h0]
    omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (3 ^ (r + 1) * S % 3 ^ 8) 0
    · rw [cond_false]
      exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]
      by_contra hlt
      exact h (pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 8 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 7 0 c h ?_
  by_contra hlt
  exact h (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) S)

-- Section 5. The candidates.

theorem pow_unique {N w a i : ℕ} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5
    omega
  · rw [h]
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5
    omega

theorem stepP_inv {N c pc w pw k : ℕ} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) (hcw : c * w ≤ N) :
    (∃ a', stepP N (c * w) pc pw = 2 ^ a') ∧ N < stepP N (c * w) pc pw * (c * w) ∧
      stepP N (c * w) pc pw * (c * w) ≤ 2 * N := by
  obtain ⟨a, rfl⟩ := hpw
  subst hk
  have hka : k < a := by
    by_contra hge
    have h3 : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have h4 : 2 ^ a * w ≤ c * w := Nat.mul_le_mul_right w (h3.trans hk1)
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = k + (b + 1) := ⟨a - k - 1, by omega⟩
  have hdiv : 2 ^ (k + (b + 1)) / 2 ^ k = 2 ^ (b + 1) := by
    rw [pow_add]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by
      rw [pow_succ]
      exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt
      omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5
      exact h5.trans h2
  · rw [cond_true]
    exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, Nat.le_of_ble_eq_true hg⟩

theorem acc_sub_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ gen N t w pw acc
  | [], w, pw, acc, v, h => by
    rw [gen_nil]
    cases (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact List.mem_cons_of_mem _ h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons]
    cases Nat.ble (e.1 * w) N
    · rw [cond_false]
      exact acc_sub_gen N t w pw acc v h
    · rw [cond_true]
      exact acc_sub_gen N t _ _ _ v (acc_sub_gen N t w pw acc v h)

theorem gen_bounds (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ gen N t w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | [], w, pw, acc, v, h => by
    rw [gen_nil] at h
    cases hb : (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
    · rw [hb, cond_false] at h
      exact Or.inl h
    · rw [hb, cond_true] at h
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hb
      rcases List.mem_cons.mp h with rfl | h
      · right
        omega
      · exact Or.inl h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons] at h
    cases hb : Nat.ble (e.1 * w) N
    · rw [hb, cond_false] at h
      exact gen_bounds N t w pw acc v h
    · rw [hb, cond_true] at h
      rcases gen_bounds N t _ _ _ v h with h | h
      · exact gen_bounds N t w pw acc v h
      · exact Or.inr h

theorem mem_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)),
    (∀ e ∈ t, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
    ∀ (w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ d : ℕ, d ∣ (t.map Prod.fst).prod → d * w ≤ N →
    ∀ (T i : ℕ), T = 2 ^ i * (d * w) → N < T → T < 2 * N → T - 1 ∈ gen N t w pw acc
  | [], _, w, pw, acc, ⟨a, ha⟩, h1, h2, d, hd, _, T, i, hT, hNT, hT2 => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    subst hd
    rw [one_mul] at hT
    have hEq : pw * w = T := by
      rw [ha, hT]
      rw [ha] at h1 h2
      rw [hT] at hNT hT2
      exact pow_unique h1 h2 hNT hT2
    have hg : (Nat.blt N T && Nat.blt T (2 * N)) = true := by
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]
      exact ⟨hNT, hT2⟩
    rw [gen_nil, hEq, hg, cond_true]
    exact List.mem_cons_self
  | e :: t, hl, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2 => by
    have he := hl e List.mem_cons_self
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.prod_cons] at hd
    rw [gen_cons]
    by_cases hcd : e.1 ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ (t.map Prod.fst).prod := Nat.dvd_of_mul_dvd_mul_left he.1.pos hd
      have hd'0 : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with h0 | h0
        · rw [h0, mul_zero, zero_mul, mul_zero] at hT
          omega
        · exact h0
      have hcw : e.1 * w ≤ N := (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right e.1 hd'0)).trans hle
      have hg : Nat.ble (e.1 * w) N = true := Nat.ble_eq_true_of_le hcw
      obtain ⟨k, hk, hk1, hk2⟩ := he.2
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw
      rw [hg, cond_true]
      refine mem_gen N t ht (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2
      · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
        rw [e2]
        exact hle
      · rw [hT]
        ring
    · have hcop : Nat.Coprime d e.1 := ((Nat.Prime.coprime_iff_not_dvd he.1).mpr hcd).symm
      rw [mul_comm] at hd
      have hd' : d ∣ (t.map Prod.fst).prod := Nat.Coprime.dvd_of_dvd_mul_right hcop hd
      have ih := mem_gen N t ht w pw acc hpw h1 h2 d hd' hle T i hT hNT hT2
      cases hg : Nat.ble (e.1 * w) N
      · rw [cond_false]
        exact ih
      · rw [cond_true]
        exact acc_sub_gen N t _ _ _ _ ih

theorem acc_sub_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, h => h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ]
    cases (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact acc_sub_genZ N OQ S k _ _ _ v (acc_sub_gen N OQ w pw acc v h)

theorem genZ_bounds (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genZ N OQ S k w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ] at h
    cases hb : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0))
    · rw [hb, cond_false] at h
      exact Or.inl h
    · rw [hb, cond_true] at h
      rcases genZ_bounds N OQ S k _ _ _ v h with h | h
      · exact gen_bounds N OQ w pw acc v h
      · exact Or.inr h

theorem mem_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ)
    (hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (k w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ (j d : ℕ), j < k → d ∣ (OQ.map Prod.fst).prod → 3 ^ j * w * d ≤ N →
    ¬ 3 ^ 8 ∣ 3 ^ j * w * S →
    ∀ (T i : ℕ), T = 2 ^ i * (3 ^ j * w * d) → N < T → T < 2 * N → T - 1 ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, w, pw, acc, hpw, h1, h2, j, d, hj, hd, hle, hled, T, i, hT, hNT, hT2 => by
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT
        omega
      · exact h0
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT
        omega
      · exact h0
    have hzj : 0 < 3 ^ j := by positivity
    have hwN : w ≤ N := by
      have h3 : w ≤ 3 ^ j * w := Nat.le_mul_of_pos_left w hzj
      exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff]
      refine ⟨Nat.ble_eq_true_of_le hwN, fun h0 => hled ?_⟩
      have e : 3 ^ j * w * S = 3 ^ j * (w * S) := by ring
      rw [e]
      exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) _
    rw [genZ_succ, hguard, cond_true]
    rcases j with _ | j
    · apply acc_sub_genZ
      rw [pow_zero, one_mul] at hT hle
      refine mem_gen N OQ hOQ w pw acc hpw h1 h2 d hd ?_ T i ?_ hNT hT2
      · rw [mul_comm]
        exact hle
      · rw [hT, mul_comm d w]
    · have hZw : 3 * w ≤ N := by
        have h3 : 3 * w ≤ 3 ^ (j + 1) * w :=
          Nat.mul_le_mul_right w (Nat.le_self_pow (by omega) 3)
        exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv (c := 3) (pc := 2) (k := 1) hpw h1 h2 (by norm_num)
        (by norm_num) (by norm_num) hZw
      have e : 3 ^ j * (3 * w) = 3 ^ (j + 1) * w := by rw [pow_succ]; ring
      refine mem_genZ N OQ S hOQ k (3 * w) (stepP N (3 * w) 2 pw) _ hpw' h1' h2' j d (by omega) hd ?_ ?_
        T i ?_ hNT hT2
      · rw [e]
        exact hle
      · rw [e]
        exact hled
      · rw [e]
        exact hT

/-- A simple prime of the window `[N, 2 * N - 1)` outside `X` is one of the candidates. -/
theorem cand_mem {mark : ℕ} {m : ℕ} {P : Finset ℕ} (C : Ctx mark P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base mark P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ genZ N OQ S 8 1 (2 * PN) [] := by
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens mark X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 p hp (e ▸ hcp), fun e => C.hc5 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 8 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 8 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ i * (3 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 3 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * 1 * d) ≤ 2 ^ i * (3 ^ j * 1 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hled : ¬ 3 ^ 8 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hmem := mem_genZ N OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 8 1 (2 * PN) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by have := b.pn2; omega) (by have := b.pn1; omega)
    j d hjL hdD hwN hled (p + 1) i hpw (by omega) hpN'
  rwa [Nat.add_sub_cancel] at hmem

theorem bad_false {mark : ℕ} {m : ℕ} {P : Finset ℕ} (C : Ctx mark P m) {p : ℕ} (hp : p ∈ P) : isBad p = false := by
  unfold isBad
  simp only [Bool.or_eq_false_iff, beq_false_iff]
  exact fun e => C.hz (e ▸ hp)

/-- A simple prime of the window that the scan skips is one of the listed members. -/
theorem live_of_mem {mark : ℕ} {m : ℕ} {P : Finset ℕ} (C : Ctx mark P m) {N fu : ℕ} {F : List ℕ} (hfu : 2 * N ≤ 256 ^ fu)
    {p : ℕ} (hp : p ∈ P) (hpb : p + 1 < 2 * N) (hd : dead fu F p = true) : p ∈ F := by
  rw [dead_eq, Bool.or_eq_true, Bool.or_eq_true] at hd
  rcases hd with hd | hd | hd
  · rw [not_comp (C.hP p hp).1 (by omega)] at hd
    exact absurd hd (by simp)
  · rw [bad_false C hp] at hd
    exact absurd hd (by simp)
  · exact (memB_iff p F).mp hd

-- Section 6. The two contradictions.

theorem up_kill {mark : ℕ} {m : ℕ} {P : Finset ℕ} (C : Ctx mark P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base mark P X N PN fu F OQ S Pi) (hchk : upOkA Pi S = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [upOkA_eq, b.hS, b.hPi, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 2187 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {mark : ℕ} {m : ℕ} {P : Finset ℕ} (C : Ctx mark P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 2188 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 2187 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 2188 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 2187 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {mark : ℕ} {m : ℕ} {P : Finset ℕ} (C : Ctx mark P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base mark P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hchk : lowOkA OQ S Pi N = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [lowOkA_eq, b.hS, b.hPi, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ OQ.map Prod.fst := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    have hop : g q ∈ opens mark X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 q hqP (e ▸ (hg q).1), fun e => C.hc5 q hqP (e ▸ (hg q).1)⟩,
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact List.mem_map.mpr ⟨e, he, hec⟩
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ OQ.length := by
    have hlen : (OQ.map Prod.fst).toFinset.card ≤ OQ.length :=
      (List.toFinset_card_le _).trans (le_of_eq (List.length_map _))
    refine (Finset.card_le_card_of_injOn g (t := (OQ.map Prod.fst).toFinset) ?_ ?_).trans hlen
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 8 ∣
      3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      ledgerLeftA (succProd X) := ledger_spec hledB
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 7. The search mark is sound.

theorem win_cl {mark : ℕ} {P : Finset ℕ} {X : List ℕ} {N PN fu : ℕ} {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ}
    {l : List ℕ} (hN : 1 ≤ N) (w : Win mark P X N PN fu F OQ S Pi l) : ∀ p ∈ P, p < N → p ∈ X := fun p hp hpN => by
  rcases w.cov p hp (by omega) with h | h
  · exact h
  · have := (w.lb p h).1
    omega

/-- The start of a window: the candidates are those of `genZ`. -/
theorem win_of_inv {mark : ℕ} {m : ℕ} {P : Finset ℕ} (C : Ctx mark P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (hN : 1 ≤ N) (i : Inv mark P X N PN fu F OQ S Pi) :
    Win mark P X N PN fu F OQ S Pi (genZ N OQ S 8 1 (2 * PN) []) := by
  have hbnd : ∀ v ∈ genZ N OQ S 8 1 (2 * PN) [], N ≤ v ∧ v + 1 < 2 * N := fun v hv => by
    rcases genZ_bounds N OQ S _ _ _ _ v hv with h | h
    · exact absurd h List.not_mem_nil
    · exact h
  refine ⟨i.base, fun p hp hp2 => ?_, fun x hx => ?_, fun v hv hvX => i.fge v hvX (hbnd v hv).1, hbnd⟩
  · by_cases hpN : p < N
    · exact Or.inl (i.cl p hp hpN)
    · by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (cand_mem C i.base i.cl hp hpN hp2 hpX)
  · by_cases hxN : N ≤ x
    · exact Or.inl (i.fge x hx hxN)
    · right
      omega

/-- When no candidate of the window is left, the next window starts. -/
theorem adv_inv {mark : ℕ} {m : ℕ} {P : Finset ℕ} (C : Ctx mark P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (hN : 1 ≤ N) (w : Win mark P X N PN fu F OQ S Pi l)
    (hall : ∀ v ∈ l, dead fu F v = true) :
    Inv mark P X (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi := by
  have b := w.base
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hf := b.hfu
  rw [advN_eq]
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.op, fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1, ?_, ?_, ?_, ?_⟩,
    fun p hp hpN => ?_, fun x hx hxN => ?_⟩
  · rw [advP_eq]
    cases Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      exact ⟨kp, hkp⟩
    · rw [cond_true]
      exact ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      omega
    · rw [cond_true]
      exact Nat.le_of_ble_eq_true hb
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      exact ble_false.mp hb
    · rw [cond_true]
      omega
  · rw [advFu_eq]
    cases hb : Nat.ble (2 * (2 * N - 1)) (256 ^ fu)
    · rw [cond_false, pow_succ]
      omega
    · rw [cond_true]
      exact Nat.le_of_ble_eq_true hb
  · rcases w.cov p hp (by omega) with h | h
    · exact h
    · exact b.fX p (live_of_mem C hf hp (by omega) (hall p h))
  · rcases w.xb x hx with h | h
    · exact (mem_keepGe _ F x).mpr ⟨h, hxN⟩
    · omega

/-- The candidate `y` is a simple prime: it joins the members. -/
theorem incl_win {mark : ℕ} {m : ℕ} {P : Finset ℕ} (C : Ctx mark P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ} (w : Win mark P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, dead fu F v = true) (hy : dead fu F y = false) (hyP : y ∈ P) :
    Win mark P (y :: X) N PN fu F (consO mark y PN (keepO (y + 1) OQ)) ((y + 1) * S) (y * Pi)
      (keepR y (Nat.gcd (y + 1) Pi) ((y + 1) * S) r) := by
  have b := w.base
  have hyl : y ∈ pre ++ y :: r := List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  obtain ⟨hyN, hy2⟩ := w.lb y hyl
  have hyX : y ∉ X := fun hm => by
    have hF := w.lX y hyl hm
    rw [dead_eq, (memB_iff y F).mpr hF, Bool.or_true, Bool.or_true] at hy
    exact absurd hy (by simp)
  have hyp := (C.hP y hyP).1
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hyP
    · exact b.xP x hx
  have hnd' : (y :: X).Nodup := List.nodup_cons.mpr ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  refine ⟨⟨hXP', hnd', hS', by rw [List.prod_cons, b.hPi], fun e he => ?_, fun c hc => ?_,
    fun x hx => List.mem_cons_of_mem _ (b.fX x hx), b.pn, b.pn1, b.pn2, b.hfu⟩, fun p hp hpb => ?_,
    fun x hx => ?_, fun v hv hvX => ?_, fun v hv => w.lb v (hrl v ((mem_keepR _ _ _ r v).mp hv).1)⟩
  · rw [consO_eq] at he
    cases hcl : isClosed mark y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨List.mem_cons_self, ?_⟩
        cases hb : Nat.ble (2 * PN) y
        · rw [cond_false]
          exact ⟨kp, hkp, by omega, by have := ble_false.mp hb; omega⟩
        · rw [cond_true]
          have := Nat.le_of_ble_eq_true hb
          exact ⟨kp + 1, by rw [hkp, pow_succ]; ring, this, by omega⟩
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    rw [consO_eq]
    rcases List.mem_cons.mp hcm with rfl | hcX
    · rw [hcc, cond_false]
      exact ⟨_, List.mem_cons_self, rfl⟩
    · have hop : c ∈ opens mark X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y List.mem_cons_self⟩
      cases isClosed mark y
      · rw [cond_false]
        exact ⟨e, List.mem_cons_of_mem _ hk, hec⟩
      · rw [cond_true]
        exact ⟨e, hk, hec⟩
  · rcases w.cov p hp hpb with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ (b.fX p (live_of_mem C b.hfu hp hpb (hpre p h))))
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl List.mem_cons_self
        · by_cases hpy : p = y
          · exact Or.inl (hpy ▸ List.mem_cons_self)
          · by_cases hpX : p ∈ X
            · exact Or.inl (List.mem_cons_of_mem _ hpX)
            · right
              refine (mem_keepR _ _ _ r p).mpr ⟨h, hpy, ?_, fun hd => ?_⟩
              · by_contra hg
                obtain ⟨c, hc, hcg⟩ := Nat.exists_prime_and_dvd hg
                have hcp : c ∣ p + 1 := hcg.trans (Nat.gcd_dvd_left _ _)
                have hcy : c ∣ y + 1 := (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _)
                have hcPi : c ∣ X.prod := by
                  rw [← b.hPi]
                  exact (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_right _ _)
                obtain ⟨x, hx, hcx⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hc)).mp hcPi
                have hxP := b.xP x hx
                have hcx' : c = x := (Nat.prime_dvd_prime_iff_eq hc (C.hP x hxP).1).mp hcx
                have hcP : c ∈ P := hcx' ▸ hxP
                exact hpy (C.s3 c hc (C.hP c hcP).2 (fun hz => C.hz (hz ▸ hcP)) p hp y hyP hcp hcy)
              · have h4 := prod_mul_dvd hXP' hnd' (T := {p}) (Finset.singleton_subset_iff.mpr hp)
                  (fun q hq => by
                    rw [Finset.mem_singleton.mp hq]
                    exact fun hm => (List.mem_cons.mp hm).elim hpy hpX)
                rw [Finset.prod_singleton, ← hS'] at h4
                exact C.led (hd.trans h4)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr hy2
    · exact w.xb x hx
  · obtain ⟨hvr, hvy, -, -⟩ := (mem_keepR _ _ _ r v).mp hv
    rcases List.mem_cons.mp hvX with h | h
    · exact absurd h hvy
    · exact w.lX v (hrl v hvr) h

/-- The candidate `y` is not a simple prime: it is dropped. -/
theorem excl_win {mark : ℕ} {m : ℕ} {P : Finset ℕ} (C : Ctx mark P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ} (w : Win mark P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, dead fu F v = true) (hyP : y ∉ P) : Win mark P X N PN fu F OQ S Pi r := by
  have b := w.base
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  refine ⟨b, fun p hp hpb => ?_, w.xb, fun v hv hvX => w.lX v (hrl v hv) hvX, fun v hv => w.lb v (hrl v hv)⟩
  rcases w.cov p hp hpb with h | h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl (b.fX p (live_of_mem C b.hfu hp hpb (hpre p h)))
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd hp hyP
      · exact Or.inr h

theorem stop_kill {mark : ℕ} {m : ℕ} {P : Finset ℕ} (C : Ctx mark P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (w : Win mark P X N PN fu F OQ S Pi l)
    (h : stopEarly mark N F S = true) : False := by
  simp only [stopEarly,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,List.all_eq_true,Nat.blt_eq] at h
  obtain ⟨⟨⟨hm,hd⟩,hN⟩,hF⟩ := h
  change 2*N ≤ 17179869184 at hN
  have dv : (3:ℕ)^7 ∣ S := Nat.dvd_of_mod_eq_zero hd
  rcases C.reserve hm with small | ⟨q,hq,lower,q3⟩
  · have ds := prod_mul_dvd w.base.xP w.base.nd (T:=∅) (Finset.empty_subset _) (by simp)
    simp only [Finset.prod_empty,one_mul,← w.base.hS] at ds
    exact small (dv.trans ds)
  · have out : q ∉ X := by
      intro hx
      rcases w.xb q hx with mem | low
      · have h := hF q mem
        omega
      · omega
    have ds := prod_mul_dvd w.base.xP w.base.nd (T:={q}) (Finset.singleton_subset_iff.mpr hq)
      (fun p hp => Finset.mem_singleton.mp hp ▸ out)
    rw [Finset.prod_singleton,← w.base.hS] at ds
    apply C.led
    apply Dvd.dvd.trans _ ds
    rw [show (3:ℕ)^8=3*3^7 by decide]
    exact mul_dvd_mul q3 dv

theorem sound {mark : ℕ} {m : ℕ} {P : Finset ℕ} (C : Ctx mark P m) (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv mark P X N PN fu F OQ S Pi → False) :
    ∀ (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l X : List ℕ), 1 ≤ N →
      Win mark P X N PN fu F OQ S Pi l → search mark holes f N PN fu F OQ S Pi l = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by simp [search] at h
  | f + 1, N, PN, fu, F, OQ, S, Pi, l, X, hN, w, h => by
    unfold search at h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h | h
    · exact stop_kill C w h
    · exact up_kill C w.base h
    · exact low_kill C w.base (win_cl hN w) h
    · split at h
      · rename_i hnone
        have hi := adv_inv C hN w (firstLive_none fu F l hnone)
        have hN' : 1 ≤ advN N := by
          rw [advN_eq]
          omega
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        · exact hh _ _ _ _ _ _ _ (isHole_mem _ _ _ _ _ _ _ _ h) X hi
        · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN' (win_of_inv C hN' hi) h
      · rename_i y r hsome
        obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu F l y r hsome
        subst hl
        rw [Bool.and_eq_true] at h
        by_cases hyP : y ∈ P
        · exact sound C holes hh f _ _ _ _ _ _ _ _ (y :: X) hN (incl_win C w hpre hy hyP) h.1
        · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN (excl_win C w hpre hyP) h.2

/-- One evaluation of the search, started at the beginning of a window. -/
theorem chunk_sound {mark : ℕ} {m : ℕ} {P : Finset ℕ} (C : Ctx mark P m)
    (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv mark P X N PN fu F OQ S Pi → False)
    (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (hN : 1 ≤ N)
    (h : search mark holes f N PN fu F OQ S Pi (genZ N OQ S 8 1 (2 * PN) []) = true) :
    ∀ X, Inv mark P X N PN fu F OQ S Pi → False :=
  fun X i => sound C holes hh f N PN fu F OQ S Pi _ X hN (win_of_inv C hN i) h

/-- The open members of a list with their powers of two, for the root of the search. -/
def mkOQ (mark : ℕ) (X : List ℕ) : List (ℕ × ℕ) := (opens mark X).map (fun c => (c, 2 ^ Nat.log2 c))

/-- The root: the state made from a list of simple primes that contains all those below `N`. -/
theorem inv_root {mark : ℕ} {m : ℕ} {P : Finset ℕ} (C : Ctx mark P m) {X : List ℕ} {N fu : ℕ} (hXP : ∀ x ∈ X, x ∈ P)
    (hn : X.Nodup) (hcl : ∀ p ∈ P, p < N → p ∈ X) (hN : 1 ≤ N) (hfu : 2 * N ≤ 256 ^ fu) :
    Inv mark P X N (2 ^ Nat.log2 N) fu (keepGe N X) (mkOQ mark X) (succProd X) X.prod := by
  have hN0 : N ≠ 0 := by omega
  refine ⟨⟨hXP, hn, rfl, rfl, fun e he => ?_, fun c hc => ⟨(c, 2 ^ Nat.log2 c), ?_, rfl⟩,
    fun x hx => ((mem_keepGe N X x).mp hx).1, ⟨_, rfl⟩, Nat.log2_self_le hN0, ?_, hfu⟩, hcl,
    fun x hx hxN => (mem_keepGe N X x).mpr ⟨hx, hxN⟩⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    have hcX := (mem_opens_iff.mp hc).1
    have hc0 : c ≠ 0 := (C.hP c (hXP c hcX)).1.ne_zero
    refine ⟨hcX, Nat.log2 c, rfl, Nat.log2_self_le hc0, ?_⟩
    have h1 : c < 2 ^ (Nat.log2 c + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1
    omega
  · exact List.mem_map.mpr ⟨c, hc, rfl⟩
  · have h1 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1
    omega


end X1Guarded

namespace X1C4P0M0
open X1Guarded
def b1 : ℕ := 12608112055
def s1 : ℕ := 20908523520
def q1 : List (ℕ × ℕ) := [(7,4),(11,8),(19,16)]
set_option maxHeartbeats 0 in
theorem c1 : search 0 [] 100000 23 16 1 [23,137,547] q1 s1 b1 (genZ 23 q1 s1 8 1 32 []) = true := by
  decide +kernel

theorem d1 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 23 16 1 [23,137,547] q1 s1 b1 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c1
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

theorem root {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m)
  (xp : ∀ u ∈ ([5,7,11,19,23,137,547] : List ℕ),u ∈ P)
  (small : ∀ u ∈ P,u<23 → u ∈ ([5,7,11,19,23,137,547] : List ℕ)) : False :=
  d1 C [5,7,11,19,23,137,547] (inv_root C (N:=23) (fu:=1) xp (by decide) small (by decide) (by decide))

end X1C4P0M0

namespace X1C4P0M1
open X1Guarded
def b3034 : ℕ := 660644462684716160332455796876572244648972296636354164615
def s3034 : ℕ := 1320673430219401366255179449487334114643491550931525304320
def q3034 : List (ℕ × ℕ) := [(131071,65536),(34303,32768),(15583,8192),(16333,8192),(8191,4096),(5503,4096)]
set_option maxHeartbeats 0 in
theorem c3034 : search 0 [] 100000 180225 131072 3 [] q3034 s3034 b3034 (genZ 180225 q3034 s3034 8 1 262144 []) = true := by
  decide +kernel

theorem d3034 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 180225 131072 3 [] q3034 s3034 b3034 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c3034
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b2207 : ℕ := 1568241910420605869326734395
def s2207 : ℕ := 3133178674684864913536450560
def q2207 : List (ℕ × ℕ) := [(1021,512),(487,256),(67,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c2207 : search 0 [(b3034,180225,s3034,131072,3,[],q3034)] 100000 2817 2048 2 [] q2207 s2207 b2207 (genZ 2817 q2207 s2207 8 1 4096 []) = true := by
  decide +kernel

theorem d2207 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 2817 2048 2 [] q2207 s2207 b2207 → False := by
  apply chunk_sound C [(b3034,180225,s3034,131072,3,[],q3034)] _ 100000 _ _ _ _ _ _ _ (by decide) c2207
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d3034 C

def b35 : ℕ := 1535986200216068432249495
def s35 : ℕ := 3065732558400063516180480
def q35 : List (ℕ × ℕ) := [(487,256),(67,64),(73,64),(43,32),(7,4)]
set_option maxHeartbeats 0 in
theorem c35 : search 0 [(b2207,2817,s2207,2048,2,[],q2207)] 100000 705 512 2 [] q35 s35 b35 (genZ 705 q35 s35 8 1 1024 []) = true := by
  decide +kernel

theorem d35 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 705 512 2 [] q35 s35 b35 → False := by
  apply chunk_sound C [(b2207,2817,s2207,2048,2,[],q2207)] _ 100000 _ _ _ _ _ _ _ (by decide) c35
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d2207 C

def b7757 : ℕ := 1895539438048987942057385
def s7757 : ℕ := 3781907787206635731025920
def q7757 : List (ℕ × ℕ) := [(601,512),(67,64),(73,64),(61,32)]
set_option maxHeartbeats 0 in
theorem c7757 : search 0 [] 100000 705 512 2 [] q7757 s7757 b7757 (genZ 705 q7757 s7757 8 1 1024 []) = true := by
  decide +kernel

theorem d7757 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 705 512 2 [] q7757 s7757 b7757 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c7757
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b17482 : ℕ := 438071935999754067764444336066706875984142125915
def s17482 : ℕ := 875738977696059109422088415660054444446486364160
def q17482 : List (ℕ × ℕ) := [(131071,65536),(138493,131072),(1783,1024),(127,64),(73,64),(61,32),(43,32)]
set_option maxHeartbeats 0 in
theorem c17482 : search 0 [] 100000 360449 262144 3 [] q17482 s17482 b17482 (genZ 360449 q17482 s17482 8 1 524288 []) = true := by
  decide +kernel

theorem d17482 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 360449 262144 3 [] q17482 s17482 b17482 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c17482
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b15039 : ℕ := 438071935999754067764444336066706875984142125915
def s15039 : ℕ := 875738977696059109422088415660054444446486364160
def q15039 : List (ℕ × ℕ) := [(131071,65536),(138493,131072),(1783,1024),(127,64),(73,64),(61,32),(43,32)]
set_option maxHeartbeats 0 in
theorem c15039 : search 0 [(b17482,360449,s17482,262144,3,[],q17482)] 100000 180225 131072 3 [] q15039 s15039 b15039 (genZ 180225 q15039 s15039 8 1 262144 []) = true := by
  decide +kernel

theorem d15039 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 180225 131072 3 [] q15039 s15039 b15039 → False := by
  apply chunk_sound C [(b17482,360449,s17482,262144,3,[],q17482)] _ 100000 _ _ _ _ _ _ _ (by decide) c15039
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d17482 C

def b23819 : ℕ := 93721429718674295786879045050032006232482736005577685051363634498619868585
def s23819 : ℕ := 187357185080288158834328789052321310654118306582315068278850589892028661760
def q23819 : List (ℕ × ℕ) := [(16777183,8388608),(7995391,4194304),(4194271,2097152),(100447,65536),(69247,65536),(1783,1024),(127,64)]
set_option maxHeartbeats 0 in
theorem c23819 : search 0 [] 100000 23068673 16777216 4 [] q23819 s23819 b23819 (genZ 23068673 q23819 s23819 8 1 33554432 []) = true := by
  decide +kernel

theorem d23819 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 23068673 16777216 4 [] q23819 s23819 b23819 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c23819
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b23650 : ℕ := 166580311092880174166460777534519557442009480973318295
def s23650 : ℕ := 333008203833156002140557549801772161110252329484943360
def q23650 : List (ℕ × ℕ) := [(524287,262144),(131071,65536),(100447,65536),(69247,65536),(1783,1024),(127,64),(61,32)]
set_option maxHeartbeats 0 in
theorem c23650 : search 0 [(b23819,23068673,s23819,16777216,4,[],q23819)] 100000 2883585 2097152 3 [] q23650 s23650 b23650 (genZ 2883585 q23650 s23650 8 1 4194304 []) = true := by
  decide +kernel

theorem d23650 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 2883585 2097152 3 [] q23650 s23650 b23650 → False := by
  apply chunk_sound C [(b23819,23068673,s23819,16777216,4,[],q23819)] _ 100000 _ _ _ _ _ _ _ (by decide) c23650
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d23819 C

def b31126 : ℕ := 16600041820294373260476340999454159413719618191467615755933880054957508059760611286139432272288411494733074445
def s31126 : ℕ := 33184909900527243912306927729191714495426086052114132746982700073120001377626874308314641714994935408707502080
def q31126 : List (ℕ × ℕ) := [(127926013,67108864),(57968893,33554432),(4194271,2097152),(2215903,2097152),(1048573,524288),(149503,131072),(43,32)]
set_option maxHeartbeats 0 in
theorem c31126 : search 0 [] 100000 1476395009 1073741824 4 [] q31126 s31126 b31126 (genZ 1476395009 q31126 s31126 8 1 2147483648 []) = true := by
  decide +kernel

theorem d31126 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 1476395009 1073741824 4 [] q31126 s31126 b31126 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c31126
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b30780 : ℕ := 123895495083012724992405276299206316674055518573223588770505
def s30780 : ℕ := 247677314312742775280613647369738671884988148199560954511360
def q30780 : List (ℕ × ℕ) := [(524287,262144),(499711,262144),(131071,65536),(149503,131072),(69247,65536),(1783,1024),(127,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c30780 : search 0 [(b31126,1476395009,s31126,1073741824,4,[],q31126)] 100000 720897 524288 3 [] q30780 s30780 b30780 (genZ 720897 q30780 s30780 8 1 1048576 []) = true := by
  decide +kernel

theorem d30780 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 720897 524288 3 [] q30780 s30780 b30780 → False := by
  apply chunk_sound C [(b31126,1476395009,s31126,1073741824,4,[],q31126)] _ 100000 _ _ _ _ _ _ _ (by decide) c30780
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d31126 C

def b28511 : ℕ := 472898042845279056652594149704179114325324747465
def s28511 : ℕ := 945358500162257000989500675082247459547182530560
def q28511 : List (ℕ × ℕ) := [(131071,65536),(149503,131072),(69247,65536),(1783,1024),(127,64),(61,32),(43,32)]
set_option maxHeartbeats 0 in
theorem c28511 : search 0 [(b30780,720897,s30780,524288,3,[],q30780)] 100000 180225 131072 3 [] q28511 s28511 b28511 (genZ 180225 q28511 s28511 8 1 262144 []) = true := by
  decide +kernel

theorem d28511 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 180225 131072 3 [] q28511 s28511 b28511 → False := by
  apply chunk_sound C [(b30780,720897,s30780,524288,3,[],q30780)] _ 100000 _ _ _ _ _ _ _ (by decide) c28511
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d30780 C

def b35946 : ℕ := 3163134136741597537524960366709558432441655
def s35946 : ℕ := 6323299043251397962526090774041145785712640
def q35946 : List (ℕ × ℕ) := [(131071,65536),(69247,65536),(1783,1024),(127,64),(73,64),(61,32),(43,32)]
set_option maxHeartbeats 0 in
theorem c35946 : search 0 [] 100000 180225 131072 3 [] q35946 s35946 b35946 (genZ 180225 q35946 s35946 8 1 262144 []) = true := by
  decide +kernel

theorem d35946 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 180225 131072 3 [] q35946 s35946 b35946 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c35946
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b13727 : ℕ := 24132982404510513672169742862338415305
def s13727 : ℕ := 48242943140040572834213949386910597120
def q13727 : List (ℕ × ℕ) := [(69247,65536),(1783,1024),(127,64),(73,64),(61,32),(43,32)]
set_option maxHeartbeats 0 in
theorem c13727 : search 0 [(b15039,180225,s15039,131072,3,[],q15039),(b23650,2883585,s23650,2097152,3,[],q23650),(b28511,180225,s28511,131072,3,[],q28511),(b35946,180225,s35946,131072,3,[],q35946)] 100000 90113 65536 3 [] q13727 s13727 b13727 (genZ 90113 q13727 s13727 8 1 131072 []) = true := by
  decide +kernel

theorem d13727 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 90113 65536 3 [] q13727 s13727 b13727 → False := by
  apply chunk_sound C [(b15039,180225,s15039,131072,3,[],q15039),(b23650,2883585,s23650,2097152,3,[],q23650),(b28511,180225,s28511,131072,3,[],q28511),(b35946,180225,s35946,131072,3,[],q35946)] _ 100000 _ _ _ _ _ _ _ (by decide) c13727
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d15039 C
  · exact d23650 C
  · exact d28511 C
  · exact d35946 C

def b41188 : ℕ := 348505818367734539722583546757815
def s41188 : ℕ := 696669118819901987555076672061440
def q41188 : List (ℕ × ℕ) := [(1783,1024),(541,512),(127,64),(73,64),(61,32),(43,32)]
set_option maxHeartbeats 0 in
theorem c41188 : search 0 [] 100000 90113 65536 3 [] q41188 s41188 b41188 (genZ 90113 q41188 s41188 8 1 131072 []) = true := by
  decide +kernel

theorem d41188 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 90113 65536 3 [] q41188 s41188 b41188 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c41188
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b12074 : ℕ := 348505818367734539722583546757815
def s12074 : ℕ := 696669118819901987555076672061440
def q12074 : List (ℕ × ℕ) := [(1783,1024),(541,512),(127,64),(73,64),(61,32),(43,32)]
set_option maxHeartbeats 0 in
theorem c12074 : search 0 [(b13727,90113,s13727,65536,3,[],q13727),(b41188,90113,s41188,65536,3,[],q41188)] 100000 45057 32768 3 [] q12074 s12074 b12074 (genZ 45057 q12074 s12074 8 1 65536 []) = true := by
  decide +kernel

theorem d12074 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 45057 32768 3 [] q12074 s12074 b12074 → False := by
  apply chunk_sound C [(b13727,90113,s13727,65536,3,[],q13727),(b41188,90113,s41188,65536,3,[],q41188)] _ 100000 _ _ _ _ _ _ _ (by decide) c12074
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d13727 C
  · exact d41188 C

def b46925 : ℕ := 412132015373762529448070806527906914523095
def s46925 : ℕ := 823883896830761415400557679710940566650880
def q46925 : List (ℕ × ℕ) := [(69247,65536),(15607,8192),(223,128),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c46925 : search 0 [] 100000 360449 262144 3 [] q46925 s46925 b46925 (genZ 360449 q46925 s46925 8 1 524288 []) = true := by
  decide +kernel

theorem d46925 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 360449 262144 3 [] q46925 s46925 b46925 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c46925
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b51831 : ℕ := 30537222852654055825388735846689971991120962291014842978505
def s51831 : ℕ := 61046510583673938320770107123170762302250028286602494607360
def q51831 : List (ℕ × ℕ) := [(524287,262144),(499423,262144),(131071,65536),(149503,131072),(541,512),(223,128),(127,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c51831 : search 0 [] 100000 2883585 2097152 3 [] q51831 s51831 b51831 (genZ 2883585 q51831 s51831 8 1 4194304 []) = true := by
  decide +kernel

theorem d51831 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 2883585 2097152 3 [] q51831 s51831 b51831 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c51831
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b50637 : ℕ := 5951622674971659847330148692765129385
def s50637 : ℕ := 11897583999982113785243728045733314560
def q50637 : List (ℕ × ℕ) := [(15607,8192),(541,512),(223,128),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c50637 : search 0 [(b51831,2883585,s51831,2097152,3,[],q51831)] 100000 90113 65536 3 [] q50637 s50637 b50637 (genZ 90113 q50637 s50637 8 1 131072 []) = true := by
  decide +kernel

theorem d50637 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 90113 65536 3 [] q50637 s50637 b50637 → False := by
  apply chunk_sound C [(b51831,2883585,s51831,2097152,3,[],q51831)] _ 100000 _ _ _ _ _ _ _ (by decide) c50637
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d51831 C

def b57395 : ℕ := 2620263536573417913738375490981045549108195527066711371032567730273412367725365
def s57395 : ℕ := 5238131839237723262551760914607579270420811787754090909273810585776919559536640
def q57395 : List (ℕ × ℕ) := [(33554167,16777216),(2215903,2097152),(524287,262144),(249727,131072),(18541,16384),(223,128),(43,32)]
set_option maxHeartbeats 0 in
theorem c57395 : search 0 [] 100000 92274689 67108864 4 [] q57395 s57395 b57395 (genZ 92274689 q57395 s57395 8 1 134217728 []) = true := by
  decide +kernel

theorem d57395 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 92274689 67108864 4 [] q57395 s57395 b57395 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c57395
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b57358 : ℕ := 8402166404651394549369559177637558046093718283041995923315
def s57358 : ℕ := 16796640140131372461896712012685387828781527093161712680960
def q57358 : List (ℕ × ℕ) := [(524287,262144),(249727,131072),(131071,65536),(69247,65536),(18541,16384),(223,128),(43,32)]
set_option maxHeartbeats 0 in
theorem c57358 : search 0 [(b57395,92274689,s57395,67108864,4,[],q57395)] 100000 1441793 1048576 3 [] q57358 s57358 b57358 (genZ 1441793 q57358 s57358 8 1 2097152 []) = true := by
  decide +kernel

theorem d57358 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 1441793 1048576 3 [] q57358 s57358 b57358 → False := by
  apply chunk_sound C [(b57395,92274689,s57395,67108864,4,[],q57395)] _ 100000 _ _ _ _ _ _ _ (by decide) c57358
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d57395 C

def b56804 : ℕ := 489609771067144938713185162032031915305485
def s56804 : ℕ := 978758022490772563067474403972338543493120
def q56804 : List (ℕ × ℕ) := [(69247,65536),(18541,16384),(1951,1024),(223,128),(43,32)]
set_option maxHeartbeats 0 in
theorem c56804 : search 0 [(b57358,1441793,s57358,1048576,3,[],q57358)] 100000 90113 65536 3 [] q56804 s56804 b56804 (genZ 90113 q56804 s56804 8 1 131072 []) = true := by
  decide +kernel

theorem d56804 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 90113 65536 3 [] q56804 s56804 b56804 → False := by
  apply chunk_sound C [(b57358,1441793,s57358,1048576,3,[],q57358)] _ 100000 _ _ _ _ _ _ _ (by decide) c56804
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d57358 C

def b64305 : ℕ := 381343158516797581042490465353055
def s64305 : ℕ := 762274730906081098490756538040320
def q64305 : List (ℕ × ℕ) := [(1951,1024),(541,512),(223,128),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c64305 : search 0 [] 100000 22529 16384 2 [] q64305 s64305 b64305 (genZ 22529 q64305 s64305 8 1 32768 []) = true := by
  decide +kernel

theorem d64305 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 22529 16384 2 [] q64305 s64305 b64305 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c64305
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b66513 : ℕ := 203609401915412084131713676915794804432540134101654191715110408554345
def s66513 : ℕ := 407032688725845203005525669553693531071838668617180343960031157288960
def q66513 : List (ℕ × ℕ) := [(4194271,2097152),(1048573,524288),(15493,8192),(9343,8192),(5503,4096),(4327,4096),(223,128)]
set_option maxHeartbeats 0 in
theorem c66513 : search 0 [] 100000 1476395009 1073741824 4 [] q66513 s66513 b66513 (genZ 1476395009 q66513 s66513 8 1 2147483648 []) = true := by
  decide +kernel

theorem d66513 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 1476395009 1073741824 4 [] q66513 s66513 b66513 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c66513
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b72955 : ℕ := 97133606573615055733367286654870329398648934103807178235
def s72955 : ℕ := 194178315636136414416328461370034811098692689188911841280
def q72955 : List (ℕ × ℕ) := [(524287,262144),(262111,131072),(18541,16384),(5503,4096),(4327,4096),(223,128),(61,32)]
set_option maxHeartbeats 0 in
theorem c72955 : search 0 [] 100000 1441793 1048576 3 [] q72955 s72955 b72955 (genZ 1441793 q72955 s72955 8 1 2097152 []) = true := by
  decide +kernel

theorem d72955 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 1441793 1048576 3 [] q72955 s72955 b72955 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c72955
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b70162 : ℕ := 185268005069008111460645193672302249337955993766405
def s70162 : ℕ := 370365744850418881256730005970067617604623201730560
def q70162 : List (ℕ × ℕ) := [(262111,131072),(18541,16384),(5503,4096),(4327,4096),(223,128),(61,32)]
set_option maxHeartbeats 0 in
theorem c70162 : search 0 [(b72955,1441793,s72955,1048576,3,[],q72955)] 100000 360449 262144 3 [] q70162 s70162 b70162 (genZ 360449 q70162 s70162 8 1 524288 []) = true := by
  decide +kernel

theorem d70162 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 360449 262144 3 [] q70162 s70162 b70162 → False := by
  apply chunk_sound C [(b72955,1441793,s72955,1048576,3,[],q72955)] _ 100000 _ _ _ _ _ _ _ (by decide) c70162
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d72955 C

def b76805 : ℕ := 17711663390649187822938967337953933533605265739492096919104212987238070564522522735
def s76805 : ℕ := 35407135648926406512118459486423977584965070171518381587432383221539245219402219520
def q76805 : List (ℕ × ℕ) := [(35446783,33554432),(2454337,2097152),(1048447,524288),(1048573,524288),(499711,262144),(18541,16384)]
set_option maxHeartbeats 0 in
theorem c76805 : search 0 [] 100000 46137345 33554432 4 [] q76805 s76805 b76805 (genZ 46137345 q76805 s76805 8 1 67108864 []) = true := by
  decide +kernel

theorem d76805 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 46137345 33554432 4 [] q76805 s76805 b76805 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c76805
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b76171 : ℕ := 185183878870050295926446048359633541416149102898953454235
def s76171 : ℕ := 370197604318630966612792730161697425237112078424373985280
def q76171 : List (ℕ × ℕ) := [(524287,262144),(499711,262144),(18541,16384),(8191,4096),(5503,4096),(4327,4096),(223,128)]
set_option maxHeartbeats 0 in
theorem c76171 : search 0 [(b76805,46137345,s76805,33554432,4,[],q76805)] 100000 720897 524288 3 [] q76171 s76171 b76171 (genZ 720897 q76171 s76171 8 1 1048576 []) = true := by
  decide +kernel

theorem d76171 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 720897 524288 3 [] q76171 s76171 b76171 → False := by
  apply chunk_sound C [(b76805,46137345,s76805,33554432,4,[],q76805)] _ 100000 _ _ _ _ _ _ _ (by decide) c76171
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d76805 C

def b82033 : ℕ := 1190605581626673456946183739932569408723129305
def s82033 : ℕ := 2380055733158517216962286794663307680132628480
def q82033 : List (ℕ × ℕ) := [(31231,16384),(8191,4096),(5503,4096),(4327,4096),(223,128),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c82033 : search 0 [] 100000 45057 32768 3 [] q82033 s82033 b82033 (genZ 45057 q82033 s82033 8 1 65536 []) = true := by
  decide +kernel

theorem d82033 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 45057 32768 3 [] q82033 s82033 b82033 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c82033
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b66407 : ℕ := 4654200601487808191614157820827999705
def s66407 : ℕ := 9302450919380020770722869164292177920
def q66407 : List (ℕ × ℕ) := [(5503,4096),(4327,4096),(223,128),(127,64),(73,64),(61,32)]
set_option maxHeartbeats 0 in
theorem c66407 : search 0 [(b66513,1476395009,s66513,1073741824,4,[],q66513),(b70162,360449,s70162,262144,3,[],q70162),(b76171,720897,s76171,524288,3,[],q76171),(b82033,45057,s82033,32768,3,[],q82033)] 100000 5633 4096 2 [] q66407 s66407 b66407 (genZ 5633 q66407 s66407 8 1 8192 []) = true := by
  decide +kernel

theorem d66407 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 5633 4096 2 [] q66407 s66407 b66407 → False := by
  apply chunk_sound C [(b66513,1476395009,s66513,1073741824,4,[],q66513),(b70162,360449,s70162,262144,3,[],q70162),(b76171,720897,s76171,524288,3,[],q76171),(b82033,45057,s82033,32768,3,[],q82033)] _ 100000 _ _ _ _ _ _ _ (by decide) c66407
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d66513 C
  · exact d70162 C
  · exact d76171 C
  · exact d82033 C

def b86910 : ℕ := 286187893368553132367332159223848773164696519749595
def s86910 : ℕ := 572113583267477465009141517291758955277667228712960
def q86910 : List (ℕ × ℕ) := [(524287,262144),(12553,8192),(8191,4096),(4327,4096),(223,128),(127,64),(61,32)]
set_option maxHeartbeats 0 in
theorem c86910 : search 0 [] 100000 720897 524288 3 [] q86910 s86910 b86910 (genZ 720897 q86910 s86910 8 1 1048576 []) = true := by
  decide +kernel

theorem d86910 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 720897 524288 3 [] q86910 s86910 b86910 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c86910
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b85715 : ℕ := 43484515915834948174755606803778714851645
def s85715 : ℕ := 86922101390686914081634489471146110484480
def q85715 : List (ℕ × ℕ) := [(8191,4096),(6277,4096),(4327,4096),(223,128),(127,64),(61,32)]
set_option maxHeartbeats 0 in
theorem c85715 : search 0 [(b86910,720897,s86910,524288,3,[],q86910)] 100000 11265 8192 2 [] q85715 s85715 b85715 (genZ 11265 q85715 s85715 8 1 16384 []) = true := by
  decide +kernel

theorem d85715 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 11265 8192 2 [] q85715 s85715 b85715 → False := by
  apply chunk_sound C [(b86910,720897,s86910,524288,3,[],q86910)] _ 100000 _ _ _ _ _ _ _ (by decide) c85715
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d86910 C

def b85710 : ℕ := 845756969196403451138316885485735
def s85710 : ℕ := 1690125530410614238866800356884480
def q85710 : List (ℕ × ℕ) := [(4327,4096),(223,128),(127,64),(73,64),(61,32),(43,32)]
set_option maxHeartbeats 0 in
theorem c85710 : search 0 [(b85715,11265,s85715,8192,2,[],q85715)] 100000 5633 4096 2 [] q85710 s85710 b85710 (genZ 5633 q85710 s85710 8 1 8192 []) = true := by
  decide +kernel

theorem d85710 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 5633 4096 2 [] q85710 s85710 b85710 → False := by
  apply chunk_sound C [(b85715,11265,s85715,8192,2,[],q85715)] _ 100000 _ _ _ _ _ _ _ (by decide) c85710
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d85715 C

def b10727 : ℕ := 195460358030137150713731658305
def s10727 : ℕ := 390509595751066136521903964160
def q10727 : List (ℕ × ℕ) := [(541,512),(223,128),(127,64),(73,64),(61,32),(43,32)]
set_option maxHeartbeats 0 in
theorem c10727 : search 0 [(b12074,45057,s12074,32768,3,[],q12074),(b46925,360449,s46925,262144,3,[],q46925),(b50637,90113,s50637,65536,3,[],q50637),(b56804,90113,s56804,65536,3,[],q56804),(b64305,22529,s64305,16384,2,[],q64305),(b66407,5633,s66407,4096,2,[],q66407),(b85710,5633,s85710,4096,2,[],q85710)] 100000 1409 1024 2 [] q10727 s10727 b10727 (genZ 1409 q10727 s10727 8 1 2048 []) = true := by
  decide +kernel

theorem d10727 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 1409 1024 2 [] q10727 s10727 b10727 → False := by
  apply chunk_sound C [(b12074,45057,s12074,32768,3,[],q12074),(b46925,360449,s46925,262144,3,[],q46925),(b50637,90113,s50637,65536,3,[],q50637),(b56804,90113,s56804,65536,3,[],q56804),(b64305,22529,s64305,16384,2,[],q64305),(b66407,5633,s66407,4096,2,[],q66407),(b85710,5633,s85710,4096,2,[],q85710)] _ 100000 _ _ _ _ _ _ _ (by decide) c10727
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d12074 C
  · exact d46925 C
  · exact d50637 C
  · exact d56804 C
  · exact d64305 C
  · exact d66407 C
  · exact d85710 C

def b95053 : ℕ := 4889833355381954874781771086800637979145305715
def s95053 : ℕ := 9775111063946215986625029787092797058271150080
def q95053 : List (ℕ × ℕ) := [(34687,32768),(15583,8192),(9343,8192),(5503,4096),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c95053 : search 0 [] 100000 90113 65536 3 [] q95053 s95053 b95053 (genZ 90113 q95053 s95053 8 1 131072 []) = true := by
  decide +kernel

theorem d95053 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 90113 65536 3 [] q95053 s95053 b95053 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c95053
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b98965 : ℕ := 2641301463944977999728169752692654079282208096517669540419853855
def s98965 : ℕ := 5280188425935527510432824199241867888173435925669413016840437760
def q98965 : List (ℕ × ℕ) := [(2096893,1048576),(131071,65536),(74167,65536),(15583,8192),(5503,4096),(271,256),(223,128)]
set_option maxHeartbeats 0 in
theorem c98965 : search 0 [] 100000 23068673 16777216 4 [] q98965 s98965 b98965 (genZ 23068673 q98965 s98965 8 1 33554432 []) = true := by
  decide +kernel

theorem d98965 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 23068673 16777216 4 [] q98965 s98965 b98965 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c98965
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b103827 : ℕ := 1863083178098545135946018095767449095294201009063637714709071335163139730643687669904222155
def s103827 : ℕ := 3724463355077514680243692492783513660938712675329006504552002017669948571462097934787543040
def q103827 : List (ℕ × ℕ) := [(2147483647,1073741824),(568328191,536870912),(607576063,536870912),(1994623,1048576),(1048447,524288),(131071,65536),(5503,4096),(223,128)]
set_option maxHeartbeats 0 in
theorem c103827 : search 0 [] 100000 47244640257 34359738368 5 [] q103827 s103827 b103827 (genZ 47244640257 q103827 s103827 8 1 68719476736 []) = true := by
  decide +kernel

theorem d103827 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 47244640257 34359738368 5 [] q103827 s103827 b103827 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c103827
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b103256 : ℕ := 867565711478754341334464232019108406879617560628454794798757010121781723930253365
def s103256 : ℕ := 1734338400455897059405079340927076368098479078770152528095991358938602996739604480
def q103256 : List (ℕ × ℕ) := [(568328191,536870912),(607576063,536870912),(1994623,1048576),(1048447,524288),(131071,65536),(5503,4096),(223,128)]
set_option maxHeartbeats 0 in
theorem c103256 : search 0 [(b103827,47244640257,s103827,34359738368,5,[],q103827)] 100000 1476395009 1073741824 4 [] q103256 s103256 b103256 (genZ 1476395009 q103256 s103256 8 1 2147483648 []) = true := by
  decide +kernel

theorem d103256 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 1476395009 1073741824 4 [] q103256 s103256 b103256 → False := by
  apply chunk_sound C [(b103827,47244640257,s103827,34359738368,5,[],q103827)] _ 100000 _ _ _ _ _ _ _ (by decide) c103256
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d103827 C

def b101747 : ℕ := 2512479487469472144144599241174957309495580251400697876201060405
def s101747 : ℕ := 5022662356272289216798541812599307115466996166617114298244136960
def q101747 : List (ℕ × ℕ) := [(1994623,1048576),(1048447,524288),(131071,65536),(74167,65536),(5503,4096),(271,256),(223,128)]
set_option maxHeartbeats 0 in
theorem c101747 : search 0 [(b103256,1476395009,s103256,1073741824,4,[],q103256)] 100000 369098753 268435456 4 [] q101747 s101747 b101747 (genZ 369098753 q101747 s101747 8 1 536870912 []) = true := by
  decide +kernel

theorem d101747 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 369098753 268435456 4 [] q101747 s101747 b101747 → False := by
  apply chunk_sound C [(b103256,1476395009,s103256,1073741824,4,[],q103256)] _ 100000 _ _ _ _ _ _ _ (by decide) c101747
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d103256 C

def b111319 : ℕ := 1381073691829598209027744076883410131538336513778073817836831871208688088765
def s111319 : ℕ := 2760884967125489942830118431433299270570656779317659971309346062978651258880
def q111319 : List (ℕ × ℕ) := [(1994623,1048576),(1048573,524288),(524221,262144),(74167,65536),(5503,4096),(271,256),(223,128)]
set_option maxHeartbeats 0 in
theorem c111319 : search 0 [] 100000 369098753 268435456 4 [] q111319 s111319 b111319 (genZ 369098753 q111319 s111319 8 1 536870912 []) = true := by
  decide +kernel

theorem d111319 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 369098753 268435456 4 [] q111319 s111319 b111319 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c111319
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b117043 : ℕ := 58533658049676733611575614902279092123219969881115744491737818394702953980722576205409280050479985
def s117043 : ℕ := 117013811716112271188653532826966128661695500301033631019331118404584140059661468599845771982929920
def q117043 : List (ℕ × ℕ) := [(255311743,134217728),(67108351,33554432),(9817351,8388608),(524287,262144),(524221,262144),(149503,131072),(271,256),(127,64)]
set_option maxHeartbeats 0 in
theorem c117043 : search 0 [] 100000 738197505 536870912 4 [] q117043 s117043 b117043 (genZ 738197505 q117043 s117043 8 1 1073741824 []) = true := by
  decide +kernel

theorem d117043 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 738197505 536870912 4 [] q117043 s117043 b117043 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c117043
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b117003 : ℕ := 347987776906983112315089522032008462110132673620138251298930781014314701895
def s117003 : ℕ := 695657381569940510834422437433366031984530682959871214871969605355485265920
def q117003 : List (ℕ × ℕ) := [(1994623,1048576),(524287,262144),(524221,262144),(131071,65536),(149503,131072),(5503,4096),(271,256),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c117003 : search 0 [(b117043,738197505,s117043,536870912,4,[],q117043)] 100000 5767169 4194304 3 [] q117003 s117003 b117003 (genZ 5767169 q117003 s117003 8 1 8388608 []) = true := by
  decide +kernel

theorem d117003 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 5767169 4194304 3 [] q117003 s117003 b117003 → False := by
  apply chunk_sound C [(b117043,738197505,s117043,536870912,4,[],q117043)] _ 100000 _ _ _ _ _ _ _ (by decide) c117003
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d117043 C

def b124025 : ℕ := 3319502407693547436954230585664717455127840106764205687667770742757142215639348843654468261194477025119495
def s124025 : ℕ := 6635970533352248991322524416630134312359070524593410267582977642449006635221909528331268665966285144719360
def q124025 : List (ℕ × ℕ) := [(2147483647,1073741824),(568328191,536870912),(1994623,1048576),(2795521,2097152),(1048573,524288),(262111,131072),(131071,65536),(149503,131072),(223,128)]
set_option maxHeartbeats 0 in
theorem c124025 : search 0 [] 100000 2952790017 2147483648 5 [] q124025 s124025 b124025 (genZ 2952790017 q124025 s124025 8 1 4294967296 []) = true := by
  decide +kernel

theorem d124025 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 2952790017 2147483648 5 [] q124025 s124025 b124025 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c124025
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b122526 : ℕ := 2719843550937841042398164083149678319491542127337984807668638153981838134912823738780935
def s122526 : ℕ := 5437200942333392703565089789095326039472016641070487290136796262166302722450573450280960
def q122526 : List (ℕ × ℕ) := [(1994623,1048576),(2795521,2097152),(1048573,524288),(262111,131072),(131071,65536),(149503,131072),(271,256),(223,128)]
set_option maxHeartbeats 0 in
theorem c122526 : search 0 [(b124025,2952790017,s124025,2147483648,5,[],q124025)] 100000 369098753 268435456 4 [] q122526 s122526 b122526 (genZ 369098753 q122526 s122526 8 1 536870912 []) = true := by
  decide +kernel

theorem d122526 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 369098753 268435456 4 [] q122526 s122526 b122526 → False := by
  apply chunk_sound C [(b124025,2952790017,s124025,2147483648,5,[],q124025)] _ 100000 _ _ _ _ _ _ _ (by decide) c122526
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d124025 C

def b116974 : ℕ := 634774779355704229766383813894229916370067806152236406995
def s116974 : ℕ := 1268963694100397418951538096633497516086578339361618657280
def q116974 : List (ℕ × ℕ) := [(262111,131072),(131071,65536),(149503,131072),(15583,8192),(5503,4096),(271,256),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c116974 : search 0 [(b117003,5767169,s117003,4194304,3,[],q117003),(b122526,369098753,s122526,268435456,4,[],q122526)] 100000 360449 262144 3 [] q116974 s116974 b116974 (genZ 360449 q116974 s116974 8 1 524288 []) = true := by
  decide +kernel

theorem d116974 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 360449 262144 3 [] q116974 s116974 b116974 → False := by
  apply chunk_sound C [(b117003,5767169,s117003,4194304,3,[],q117003),(b122526,369098753,s122526,268435456,4,[],q122526)] _ 100000 _ _ _ _ _ _ _ (by decide) c116974
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d117003 C
  · exact d122526 C

def b116953 : ℕ := 123588452831817227797131785394068094573965
def s116953 : ℕ := 247058359802512662048855830437567534202880
def q116953 : List (ℕ × ℕ) := [(15583,8192),(8191,4096),(5503,4096),(271,256),(223,128),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c116953 : search 0 [(b116974,360449,s116974,262144,3,[],q116974)] 100000 90113 65536 3 [] q116953 s116953 b116953 (genZ 90113 q116953 s116953 8 1 131072 []) = true := by
  decide +kernel

theorem d116953 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 90113 65536 3 [] q116953 s116953 b116953 → False := by
  apply chunk_sound C [(b116974,360449,s116974,262144,3,[],q116974)] _ 100000 _ _ _ _ _ _ _ (by decide) c116953
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d116974 C

def b133320 : ℕ := 2674211846071136061009621384595782191391304372678295
def s133320 : ℕ := 5345968176967290991982334943416379176829830152847360
def q133320 : List (ℕ × ℕ) := [(524287,262144),(34687,32768),(18541,16384),(8191,4096),(5503,4096),(487,256),(223,128)]
set_option maxHeartbeats 0 in
theorem c133320 : search 0 [] 100000 720897 524288 3 [] q133320 s133320 b133320 (genZ 720897 q133320 s133320 8 1 1048576 []) = true := by
  decide +kernel

theorem d133320 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 720897 524288 3 [] q133320 s133320 b133320 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c133320
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b97304 : ℕ := 7930979454008677905225680895467374355
def s97304 : ℕ := 15853334176239262195126785834032824320
def q97304 : List (ℕ × ℕ) := [(8191,4096),(5503,4096),(487,256),(271,256),(223,128),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c97304 : search 0 [(b98965,23068673,s98965,16777216,4,[],q98965),(b101747,369098753,s101747,268435456,4,[],q101747),(b111319,369098753,s111319,268435456,4,[],q111319),(b116953,90113,s116953,65536,3,[],q116953),(b133320,720897,s133320,524288,3,[],q133320)] 100000 11265 8192 2 [] q97304 s97304 b97304 (genZ 11265 q97304 s97304 8 1 16384 []) = true := by
  decide +kernel

theorem d97304 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 11265 8192 2 [] q97304 s97304 b97304 → False := by
  apply chunk_sound C [(b98965,23068673,s98965,16777216,4,[],q98965),(b101747,369098753,s101747,268435456,4,[],q101747),(b111319,369098753,s111319,268435456,4,[],q111319),(b116953,90113,s116953,65536,3,[],q116953),(b133320,720897,s133320,524288,3,[],q133320)] _ 100000 _ _ _ _ _ _ _ (by decide) c97304
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d98965 C
  · exact d101747 C
  · exact d111319 C
  · exact d116953 C
  · exact d133320 C

def b138698 : ℕ := 640920059737676418647017195266695368054610598338495
def s138698 : ℕ := 1281243357373558421798915904253827096021716183285760
def q138698 : List (ℕ × ℕ) := [(131071,65536),(34687,32768),(15583,8192),(8191,4096),(6277,4096),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c138698 : search 0 [] 100000 180225 131072 3 [] q138698 s138698 b138698 (genZ 180225 q138698 s138698 8 1 262144 []) = true := by
  decide +kernel

theorem d138698 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 180225 131072 3 [] q138698 s138698 b138698 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c138698
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b137674 : ℕ := 175950451683321242879089311635
def s137674 : ℕ := 351602735657786484543706890240
def q137674 : List (ℕ × ℕ) := [(487,256),(271,256),(223,128),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c137674 : search 0 [(b138698,180225,s138698,131072,3,[],q138698)] 100000 5633 4096 2 [] q137674 s137674 b137674 (genZ 5633 q137674 s137674 8 1 8192 []) = true := by
  decide +kernel

theorem d137674 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 5633 4096 2 [] q137674 s137674 b137674 → False := by
  apply chunk_sound C [(b138698,180225,s138698,131072,3,[],q138698)] _ 100000 _ _ _ _ _ _ _ (by decide) c137674
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d138698 C

def b143871 : ℕ := 102025900703774667916325840730058405458652216295
def s143871 : ℕ := 203945674181374269257395329184108003614177361920
def q143871 : List (ℕ × ℕ) := [(8191,4096),(9343,8192),(4327,4096),(1201,1024),(487,256),(127,64)]
set_option maxHeartbeats 0 in
theorem c143871 : search 0 [] 100000 11265 8192 2 [] q143871 s143871 b143871 (genZ 11265 q143871 s143871 8 1 16384 []) = true := by
  decide +kernel

theorem d143871 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 11265 8192 2 [] q143871 s143871 b143871 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c143871
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b143855 : ℕ := 256541281662631175923542501678545
def s143855 : ℕ := 512153334827523238048477048995840
def q143855 : List (ℕ × ℕ) := [(601,512),(487,256),(541,512),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c143855 : search 0 [(b143871,11265,s143871,8192,2,[],q143871)] 100000 705 512 2 [] q143855 s143855 b143855 (genZ 705 q143855 s143855 8 1 1024 []) = true := by
  decide +kernel

theorem d143855 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 705 512 2 [] q143855 s143855 b143855 → False := by
  apply chunk_sound C [(b143871,11265,s143871,8192,2,[],q143871)] _ 100000 _ _ _ _ _ _ _ (by decide) c143855
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d143871 C

def b10709 : ℕ := 5978431684312749115685
def s10709 : ℕ := 11825390774927920988160
def q10709 : List (ℕ × ℕ) := [(127,64),(73,64),(61,32),(43,32),(7,4),(17,16)]
set_option maxHeartbeats 0 in
theorem c10709 : search 0 [(b10727,1409,s10727,1024,2,[],q10727),(b95053,90113,s95053,65536,3,[],q95053),(b97304,11265,s97304,8192,2,[],q97304),(b137674,5633,s137674,4096,2,[],q137674),(b143855,705,s143855,512,2,[],q143855)] 100000 177 128 2 [547] q10709 s10709 b10709 (genZ 177 q10709 s10709 8 1 256 []) = true := by
  decide +kernel

theorem d10709 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 177 128 2 [547] q10709 s10709 b10709 → False := by
  apply chunk_sound C [(b10727,1409,s10727,1024,2,[],q10727),(b95053,90113,s95053,65536,3,[],q95053),(b97304,11265,s97304,8192,2,[],q97304),(b137674,5633,s137674,4096,2,[],q137674),(b143855,705,s143855,512,2,[],q143855)] _ 100000 _ _ _ _ _ _ _ (by decide) c10709
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d10727 C
  · exact d95053 C
  · exact d97304 C
  · exact d137674 C
  · exact d143855 C

def b7 : ℕ := 10571359809299135
def s7 : ℕ := 20136413563453440
def q7 : List (ℕ × ℕ) := [(31,16),(37,32),(43,32),(7,4),(17,16)]
set_option maxHeartbeats 0 in
theorem c7 : search 0 [(b35,705,s35,512,2,[],q35),(b7757,705,s7757,512,2,[],q7757),(b10709,177,s10709,128,2,[547],q10709)] 100000 45 32 1 [137,547] q7 s7 b7 (genZ 45 q7 s7 8 1 64 []) = true := by
  decide +kernel

theorem d7 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 45 32 1 [137,547] q7 s7 b7 → False := by
  apply chunk_sound C [(b35,705,s35,512,2,[],q35),(b7757,705,s7757,512,2,[],q7757),(b10709,177,s10709,128,2,[547],q10709)] _ 100000 _ _ _ _ _ _ _ (by decide) c7
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d35 C
  · exact d7757 C
  · exact d10709 C

def b1 : ℕ := 214337904935
def s1 : ℕ := 376353423360
def q1 : List (ℕ × ℕ) := [(7,4),(11,8),(17,16),(19,16)]
set_option maxHeartbeats 0 in
theorem c1 : search 0 [(b7,45,s7,32,1,[137,547],q7)] 100000 23 16 1 [23,137,547] q1 s1 b1 (genZ 23 q1 s1 8 1 32 []) = true := by
  decide +kernel

theorem d1 {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m) :
    ∀ X, Inv 0 P X 23 16 1 [23,137,547] q1 s1 b1 → False := by
  apply chunk_sound C [(b7,45,s7,32,1,[137,547],q7)] _ 100000 _ _ _ _ _ _ _ (by decide) c1
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d7 C

theorem root {m : ℕ} {P : Finset ℕ} (C : Ctx 0 P m)
  (xp : ∀ u ∈ ([5,7,11,17,19,23,137,547] : List ℕ),u ∈ P)
  (small : ∀ u ∈ P,u<23 → u ∈ ([5,7,11,17,19,23,137,547] : List ℕ)) : False :=
  d1 C [5,7,11,17,19,23,137,547] (inv_root C (N:=23) (fu:=1) xp (by decide) small (by decide) (by decide))

end X1C4P0M1

namespace X1C4P17M1
open X1Guarded
def b24 : ℕ := 34849576528590228820844172092965
def s24 : ℕ := 69650546789918964345248510115840
def q24 : List (ℕ × ℕ) := [(3181,2048),(1951,1024),(1303,1024)]
set_option maxHeartbeats 0 in
theorem c24 : search 17 [] 100000 5633 4096 2 [] q24 s24 b24 (genZ 5633 q24 s24 8 1 8192 []) = true := by
  decide +kernel

theorem d24 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5633 4096 2 [] q24 s24 b24 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c24
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b10 : ℕ := 26438970883057136635
def s10 : ℕ := 52435220919232757760
def q10 : List (ℕ × ℕ) := [(61,32),(37,32),(43,32),(41,32)]
set_option maxHeartbeats 0 in
theorem c10 : search 17 [(b24,5633,s24,4096,2,[],q24)] 100000 89 64 1 [137,547] q10 s10 b10 (genZ 89 q10 s10 8 1 128 []) = true := by
  decide +kernel

theorem d10 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 89 64 1 [137,547] q10 s10 b10 → False := by
  apply chunk_sound C [(b24,5633,s24,4096,2,[],q24)] _ 100000 _ _ _ _ _ _ _ (by decide) c10
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d24 C

def b5374 : ℕ := 1874524970167596089163205
def s5374 : ℕ := 3743215587998805692252160
def q5374 : List (ℕ × ℕ) := [(487,256),(127,64),(47,32),(37,32),(43,32),(7,4)]
set_option maxHeartbeats 0 in
theorem c5374 : search 17 [] 100000 2817 2048 2 [] q5374 s5374 b5374 (genZ 2817 q5374 s5374 8 1 4096 []) = true := by
  decide +kernel

theorem d5374 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 2817 2048 2 [] q5374 s5374 b5374 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c5374
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b7567 : ℕ := 517190330722171624747777615826505829975999645
def s7567 : ℕ := 1033904410661075638968143131870032711710146560
def q7567 : List (ℕ × ℕ) := [(131071,65536),(88873,65536),(8191,4096),(1951,1024),(127,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c7567 : search 17 [] 100000 360449 262144 3 [] q7567 s7567 b7567 (genZ 360449 q7567 s7567 8 1 524288 []) = true := by
  decide +kernel

theorem d7567 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q7567 s7567 b7567 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c7567
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b9159 : ℕ := 44399077171876653818823889274470315
def s9159 : ℕ := 88755593947981014438262603272683520
def q9159 : List (ℕ × ℕ) := [(8191,4096),(1951,1024),(1201,1024),(127,64),(47,32),(37,32)]
set_option maxHeartbeats 0 in
theorem c9159 : search 17 [] 100000 90113 65536 3 [] q9159 s9159 b9159 (genZ 90113 q9159 s9159 8 1 131072 []) = true := by
  decide +kernel

theorem d9159 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q9159 s9159 b9159 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c9159
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b6726 : ℕ := 5420470903659706240852629626965
def s6726 : ℕ := 10834423089353151176545727938560
def q6726 : List (ℕ × ℕ) := [(1951,1024),(1201,1024),(127,64),(47,32),(37,32)]
set_option maxHeartbeats 0 in
theorem c6726 : search 17 [(b7567,360449,s7567,262144,3,[],q7567),(b9159,90113,s9159,65536,3,[],q9159)] 100000 5633 4096 2 [] q6726 s6726 b6726 (genZ 5633 q6726 s6726 8 1 8192 []) = true := by
  decide +kernel

theorem d6726 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5633 4096 2 [] q6726 s6726 b6726 → False := by
  apply chunk_sound C [(b7567,360449,s7567,262144,3,[],q7567),(b9159,90113,s9159,65536,3,[],q9159)] _ 100000 _ _ _ _ _ _ _ (by decide) c6726
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d7567 C
  · exact d9159 C

def b12871 : ℕ := 226153334144368620470625712153706471886254016187661155
def s12871 : ℕ := 452099941426539478730821087722633855083970468815831040
def q12871 : List (ℕ × ℕ) := [(6152191,4194304),(524287,262144),(131071,65536),(37591,32768),(8191,4096),(601,512),(61,32)]
set_option maxHeartbeats 0 in
theorem c12871 : search 17 [] 100000 184549377 134217728 4 [] q12871 s12871 b12871 (genZ 184549377 q12871 s12871 8 1 268435456 []) = true := by
  decide +kernel

theorem d12871 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 184549377 134217728 4 [] q12871 s12871 b12871 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c12871
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b12275 : ℕ := 36759803807191392541393092664663121136234882205
def s12275 : ℕ := 73485993516869999949744918188937187767217029120
def q12275 : List (ℕ × ℕ) := [(524287,262144),(131071,65536),(37591,32768),(8191,4096),(751,512),(601,512),(61,32)]
set_option maxHeartbeats 0 in
theorem c12275 : search 17 [(b12871,184549377,s12871,134217728,4,[],q12871)] 100000 5767169 4194304 3 [] q12275 s12275 b12275 (genZ 5767169 q12275 s12275 8 1 8388608 []) = true := by
  decide +kernel

theorem d12275 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5767169 4194304 3 [] q12275 s12275 b12275 → False := by
  apply chunk_sound C [(b12871,184549377,s12871,134217728,4,[],q12871)] _ 100000 _ _ _ _ _ _ _ (by decide) c12275
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d12871 C

def b15782 : ℕ := 154144078859650406314323739903660930712404451417508265
def s15782 : ℕ := 308147057579202993485550748085652547614780976665722880
def q15782 : List (ℕ × ℕ) := [(2096893,1048576),(131071,65536),(37591,32768),(751,512),(601,512),(61,32)]
set_option maxHeartbeats 0 in
theorem c15782 : search 17 [] 100000 2883585 2097152 3 [] q15782 s15782 b15782 (genZ 2883585 q15782 s15782 8 1 4194304 []) = true := by
  decide +kernel

theorem d15782 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 2883585 2097152 3 [] q15782 s15782 b15782 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c15782
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b17913 : ℕ := 534930650302084451907393089523115165
def s17913 : ℕ := 1069361948129808296649497325254737920
def q17913 : List (ℕ × ℕ) := [(37591,32768),(8191,4096),(751,512),(601,512),(61,32)]
set_option maxHeartbeats 0 in
theorem c17913 : search 17 [] 100000 180225 131072 3 [] q17913 s17913 b17913 (genZ 180225 q17913 s17913 8 1 262144 []) = true := by
  decide +kernel

theorem d17913 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q17913 s17913 b17913 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c17913
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b20146 : ℕ := 233006793419576123802024421167270409456555
def s20146 : ℕ := 465799489058620974556425736518612717404160
def q20146 : List (ℕ × ℕ) := [(524287,262144),(31231,16384),(8191,4096),(751,512),(601,512),(127,64),(37,32)]
set_option maxHeartbeats 0 in
theorem c20146 : search 17 [] 100000 720897 524288 3 [] q20146 s20146 b20146 (genZ 720897 q20146 s20146 8 1 1048576 []) = true := by
  decide +kernel

theorem d20146 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q20146 s20146 b20146 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c20146
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b22053 : ℕ := 14230285182678951129456335014315
def s22053 : ℕ := 28446529797026183673374583029760
def q22053 : List (ℕ × ℕ) := [(8191,4096),(751,512),(601,512),(127,64),(61,32),(37,32)]
set_option maxHeartbeats 0 in
theorem c22053 : search 17 [] 100000 90113 65536 3 [] q22053 s22053 b22053 (genZ 90113 q22053 s22053 8 1 131072 []) = true := by
  decide +kernel

theorem d22053 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q22053 s22053 b22053 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c22053
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b11765 : ℕ := 14230285182678951129456335014315
def s11765 : ℕ := 28446529797026183673374583029760
def q11765 : List (ℕ × ℕ) := [(8191,4096),(751,512),(601,512),(127,64),(61,32),(37,32)]
set_option maxHeartbeats 0 in
theorem c11765 : search 17 [(b12275,5767169,s12275,4194304,3,[],q12275),(b15782,2883585,s15782,2097152,3,[],q15782),(b17913,180225,s17913,131072,3,[],q17913),(b20146,720897,s20146,524288,3,[],q20146),(b22053,90113,s22053,65536,3,[],q22053)] 100000 22529 16384 2 [] q11765 s11765 b11765 (genZ 22529 q11765 s11765 8 1 32768 []) = true := by
  decide +kernel

theorem d11765 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 22529 16384 2 [] q11765 s11765 b11765 → False := by
  apply chunk_sound C [(b12275,5767169,s12275,4194304,3,[],q12275),(b15782,2883585,s15782,2097152,3,[],q15782),(b17913,180225,s17913,131072,3,[],q17913),(b20146,720897,s20146,524288,3,[],q20146),(b22053,90113,s22053,65536,3,[],q22053)] _ 100000 _ _ _ _ _ _ _ (by decide) c11765
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d12275 C
  · exact d15782 C
  · exact d17913 C
  · exact d20146 C
  · exact d22053 C

def b23624 : ℕ := 33410159241618716783124744067915
def s23624 : ℕ := 66782673468799751514445798440960
def q23624 : List (ℕ × ℕ) := [(19231,16384),(751,512),(127,64),(61,32),(37,32)]
set_option maxHeartbeats 0 in
theorem c23624 : search 17 [] 100000 22529 16384 2 [] q23624 s23624 b23624 (genZ 22529 q23624 s23624 8 1 32768 []) = true := by
  decide +kernel

theorem d23624 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 22529 16384 2 [] q23624 s23624 b23624 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c23624
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b26365 : ℕ := 11154851498869813752752272481040399624563395
def s26365 : ℕ := 22298904276639858939428137228064336935649280
def q26365 : List (ℕ × ℕ) := [(25447,16384),(8191,4096),(6823,4096),(751,512),(127,64)]
set_option maxHeartbeats 0 in
theorem c26365 : search 17 [] 100000 45057 32768 3 [] q26365 s26365 b26365 (genZ 45057 q26365 s26365 8 1 65536 []) = true := by
  decide +kernel

theorem d26365 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 45057 32768 3 [] q26365 s26365 b26365 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c26365
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b25244 : ℕ := 7843590394693739230856827607245
def s25244 : ℕ := 15674760193332054821974227025920
def q25244 : List (ℕ × ℕ) := [(3181,2048),(751,512),(853,512),(127,64)]
set_option maxHeartbeats 0 in
theorem c25244 : search 17 [(b26365,45057,s26365,32768,3,[],q26365)] 100000 5633 4096 2 [] q25244 s25244 b25244 (genZ 5633 q25244 s25244 8 1 8192 []) = true := by
  decide +kernel

theorem d25244 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5633 4096 2 [] q25244 s25244 b25244 → False := by
  apply chunk_sound C [(b26365,45057,s26365,32768,3,[],q26365)] _ 100000 _ _ _ _ _ _ _ (by decide) c25244
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d26365 C

def b29210 : ℕ := 32590024991374007637350786903077894388615446939381705
def s29210 : ℕ := 65149835816323555375148885866531751090218088037089280
def q29210 : List (ℕ × ℕ) := [(131071,65536),(54583,32768),(8191,4096),(6007,4096),(5503,4096),(127,64),(37,32)]
set_option maxHeartbeats 0 in
theorem c29210 : search 17 [] 100000 360449 262144 3 [] q29210 s29210 b29210 (genZ 360449 q29210 s29210 8 1 524288 []) = true := by
  decide +kernel

theorem d29210 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q29210 s29210 b29210 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c29210
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b28233 : ℕ := 248644055446086530486154732191544234717179596855
def s28233 : ℕ := 497053801088894312859717451984647759172196106240
def q28233 : List (ℕ × ℕ) := [(54583,32768),(8191,4096),(6007,4096),(5503,4096),(127,64),(37,32)]
set_option maxHeartbeats 0 in
theorem c28233 : search 17 [(b29210,360449,s29210,262144,3,[],q29210)] 100000 90113 65536 3 [] q28233 s28233 b28233 (genZ 90113 q28233 s28233 8 1 131072 []) = true := by
  decide +kernel

theorem d28233 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q28233 s28233 b28233 → False := by
  apply chunk_sound C [(b29210,360449,s29210,262144,3,[],q29210)] _ 100000 _ _ _ _ _ _ _ (by decide) c28233
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d29210 C

def b27884 : ℕ := 13569090833699983334613367595935
def s27884 : ℕ := 27113098712790581313685149450240
def q27884 : List (ℕ × ℕ) := [(5503,4096),(751,512),(853,512),(127,64),(37,32)]
set_option maxHeartbeats 0 in
theorem c27884 : search 17 [(b28233,90113,s28233,65536,3,[],q28233)] 100000 5633 4096 2 [] q27884 s27884 b27884 (genZ 5633 q27884 s27884 8 1 8192 []) = true := by
  decide +kernel

theorem d27884 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5633 4096 2 [] q27884 s27884 b27884 → False := by
  apply chunk_sound C [(b28233,90113,s28233,65536,3,[],q28233)] _ 100000 _ _ _ _ _ _ _ (by decide) c27884
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d28233 C

def b34908 : ℕ := 31879431789336906530383081788866455
def s34908 : ℕ := 63702225425701470796503258633338880
def q34908 : List (ℕ × ℕ) := [(3181,2048),(1951,1024),(1777,1024),(751,512)]
set_option maxHeartbeats 0 in
theorem c34908 : search 17 [] 100000 5633 4096 2 [] q34908 s34908 b34908 (genZ 5633 q34908 s34908 8 1 8192 []) = true := by
  decide +kernel

theorem d34908 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5633 4096 2 [] q34908 s34908 b34908 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c34908
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b36804 : ℕ := 5639745094075014286320363715
def s36804 : ℕ := 11259592488700407522294497280
def q36804 : List (ℕ × ℕ) := [(1951,1024),(751,512),(127,64),(37,32),(43,32),(7,4)]
set_option maxHeartbeats 0 in
theorem c36804 : search 17 [] 100000 2817 2048 2 [] q36804 s36804 b36804 (genZ 2817 q36804 s36804 8 1 4096 []) = true := by
  decide +kernel

theorem d36804 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 2817 2048 2 [] q36804 s36804 b36804 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c36804
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b25238 : ℕ := 3849127248804098745715
def s25238 : ℕ := 7670523745899191992320
def q25238 : List (ℕ × ℕ) := [(127,64),(61,32),(47,32),(37,32),(43,32),(7,4)]
set_option maxHeartbeats 0 in
theorem c25238 : search 17 [(b25244,5633,s25244,4096,2,[],q25244),(b27884,5633,s27884,4096,2,[],q27884),(b34908,5633,s34908,4096,2,[],q34908),(b36804,2817,s36804,2048,2,[],q36804)] 100000 705 512 2 [] q25238 s25238 b25238 (genZ 705 q25238 s25238 8 1 1024 []) = true := by
  decide +kernel

theorem d25238 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 705 512 2 [] q25238 s25238 b25238 → False := by
  apply chunk_sound C [(b25244,5633,s25244,4096,2,[],q25244),(b27884,5633,s27884,4096,2,[],q27884),(b34908,5633,s34908,4096,2,[],q34908),(b36804,2817,s36804,2048,2,[],q36804)] _ 100000 _ _ _ _ _ _ _ (by decide) c25238
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d25244 C
  · exact d27884 C
  · exact d34908 C
  · exact d36804 C

def b4731 : ℕ := 3849127248804098745715
def s4731 : ℕ := 7670523745899191992320
def q4731 : List (ℕ × ℕ) := [(127,64),(61,32),(47,32),(37,32),(43,32),(7,4)]
set_option maxHeartbeats 0 in
theorem c4731 : search 17 [(b5374,2817,s5374,2048,2,[],q5374),(b6726,5633,s6726,4096,2,[],q6726),(b11765,22529,s11765,16384,2,[],q11765),(b23624,22529,s23624,16384,2,[],q23624),(b25238,705,s25238,512,2,[],q25238)] 100000 353 256 2 [547] q4731 s4731 b4731 (genZ 353 q4731 s4731 8 1 512 []) = true := by
  decide +kernel

theorem d4731 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 353 256 2 [547] q4731 s4731 b4731 → False := by
  apply chunk_sound C [(b5374,2817,s5374,2048,2,[],q5374),(b6726,5633,s6726,4096,2,[],q6726),(b11765,22529,s11765,16384,2,[],q11765),(b23624,22529,s23624,16384,2,[],q23624),(b25238,705,s25238,512,2,[],q25238)] _ 100000 _ _ _ _ _ _ _ (by decide) c4731
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d5374 C
  · exact d6726 C
  · exact d11765 C
  · exact d23624 C
  · exact d25238 C

def b40428 : ℕ := 44406053965303537893693089640962335
def s40428 : ℕ := 88770119835536942702266028591677440
def q40428 : List (ℕ × ℕ) := [(7927,4096),(5503,4096),(223,128),(127,64),(73,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c40428 : search 17 [] 100000 90113 65536 3 [] q40428 s40428 b40428 (genZ 90113 q40428 s40428 8 1 131072 []) = true := by
  decide +kernel

theorem d40428 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q40428 s40428 b40428 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c40428
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b43311 : ℕ := 235674187144282084029640078972707714110305637367865
def s43311 : ℕ := 471132160658954447364185096241489496961962695720960
def q43311 : List (ℕ × ℕ) := [(262111,131072),(131071,65536),(149503,131072),(5503,4096),(991,512),(223,128),(127,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c43311 : search 17 [] 100000 720897 524288 3 [] q43311 s43311 b43311 (genZ 720897 q43311 s43311 8 1 1048576 []) = true := by
  decide +kernel

theorem d43311 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q43311 s43311 b43311 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c43311
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b45945 : ℕ := 61822505934467374624791612473205508458618326088647437274543433254362425793815969729639309921757735
def s45945 : ℕ := 123588501012255203188760424661805371150455145813915100114121956019644702925377701286966761818685440
def q45945 : List (ℕ × ℕ) := [(47694781,33554432),(33554167,16777216),(1048447,524288),(1048573,524288),(149503,131072),(5503,4096),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c45945 : search 17 [] 100000 738197505 536870912 4 [] q45945 s45945 b45945 (genZ 738197505 q45945 s45945 8 1 1073741824 []) = true := by
  decide +kernel

theorem d45945 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 738197505 536870912 4 [] q45945 s45945 b45945 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c45945
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b53391 : ℕ := 531976555464065304816074613686466615794137292562909068842868624219545
def s53391 : ℕ := 1063466189095637194173772302076082583991252127901944070755305044049920
def q53391 : List (ℕ × ℕ) := [(770047,524288),(1397761,1048576),(1048447,524288),(524287,262144),(131071,65536),(149503,131072),(991,512),(223,128)]
set_option maxHeartbeats 0 in
theorem c53391 : search 17 [] 100000 1441793 1048576 3 [] q53391 s53391 b53391 (genZ 1441793 q53391 s53391 8 1 2097152 []) = true := by
  decide +kernel

theorem d53391 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 1441793 1048576 3 [] q53391 s53391 b53391 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c53391
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b56597 : ℕ := 6793533553238919044672398843338436548135275362613386486792411205020583426280773845
def s56597 : ℕ := 13580855628040015224813598572303061977452139915222607793192062842210351427973283840
def q56597 : List (ℕ × ℕ) := [(4194271,2097152),(2029567,1048576),(2096893,1048576),(770047,524288),(524287,262144),(149503,131072),(5503,4096),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c56597 : search 17 [] 100000 5767169 4194304 3 [] q56597 s56597 b56597 (genZ 5767169 q56597 s56597 8 1 8388608 []) = true := by
  decide +kernel

theorem d56597 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5767169 4194304 3 [] q56597 s56597 b56597 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c56597
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b45305 : ℕ := 471406818314814032946529936112425687238421171559705
def s45305 : ℕ := 942379357860616489514687903408688062290904261591040
def q45305 : List (ℕ × ℕ) := [(524287,262144),(131071,65536),(149503,131072),(8191,4096),(5503,4096),(991,512),(223,128),(127,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c45305 : search 17 [(b45945,738197505,s45945,536870912,4,[],q45945),(b53391,1441793,s53391,1048576,3,[],q53391),(b56597,5767169,s56597,4194304,3,[],q56597)] 100000 720897 524288 3 [] q45305 s45305 b45305 (genZ 720897 q45305 s45305 8 1 1048576 []) = true := by
  decide +kernel

theorem d45305 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q45305 s45305 b45305 → False := by
  apply chunk_sound C [(b45945,738197505,s45945,536870912,4,[],q45945),(b53391,1441793,s53391,1048576,3,[],q53391),(b56597,5767169,s56597,4194304,3,[],q56597)] _ 100000 _ _ _ _ _ _ _ (by decide) c45305
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d45945 C
  · exact d53391 C
  · exact d56597 C

def b60166 : ℕ := 6859937479553346864826423143564470672665
def s60166 : ℕ := 13713424528550480165208688462861581680640
def q60166 : List (ℕ × ℕ) := [(149503,131072),(8191,4096),(5503,4096),(991,512),(223,128),(127,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c60166 : search 17 [] 100000 180225 131072 3 [] q60166 s60166 b60166 (genZ 180225 q60166 s60166 8 1 262144 []) = true := by
  decide +kernel

theorem d60166 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q60166 s60166 b60166 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c60166
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b61537 : ℕ := 433257025883489804494988167621341279595178117084585515285
def s61537 : ℕ := 866114081402593905292792423528876211117217344091995504640
def q61537 : List (ℕ × ℕ) := [(524287,262144),(524221,262144),(131071,65536),(5503,4096),(991,512),(223,128),(127,64),(73,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c61537 : search 17 [] 100000 720897 524288 3 [] q61537 s61537 b61537 (genZ 720897 q61537 s61537 8 1 1048576 []) = true := by
  decide +kernel

theorem d61537 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q61537 s61537 b61537 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c61537
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b61532 : ℕ := 6014186105847619960266109093798376858905
def s61532 : ℕ := 12022728353797681240730904953741660651520
def q61532 : List (ℕ × ℕ) := [(131071,65536),(8191,4096),(5503,4096),(991,512),(223,128),(127,64),(73,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c61532 : search 17 [(b61537,720897,s61537,524288,3,[],q61537)] 100000 180225 131072 3 [] q61532 s61532 b61532 (genZ 180225 q61532 s61532 8 1 262144 []) = true := by
  decide +kernel

theorem d61532 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q61532 s61532 b61532 → False := by
  apply chunk_sound C [(b61537,720897,s61537,524288,3,[],q61537)] _ 100000 _ _ _ _ _ _ _ (by decide) c61532
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d61537 C

def b43301 : ℕ := 45884948660249940568593427179150055
def s43301 : ℕ := 91726137953168344426963081006940160
def q43301 : List (ℕ × ℕ) := [(8191,4096),(5503,4096),(991,512),(223,128),(127,64),(73,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c43301 : search 17 [(b43311,720897,s43311,524288,3,[],q43311),(b45305,720897,s45305,524288,3,[],q45305),(b60166,180225,s60166,131072,3,[],q60166),(b61532,180225,s61532,131072,3,[],q61532)] 100000 90113 65536 3 [] q43301 s43301 b43301 (genZ 90113 q43301 s43301 8 1 131072 []) = true := by
  decide +kernel

theorem d43301 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q43301 s43301 b43301 → False := by
  apply chunk_sound C [(b43311,720897,s43311,524288,3,[],q43311),(b45305,720897,s45305,524288,3,[],q45305),(b60166,180225,s60166,131072,3,[],q60166),(b61532,180225,s61532,131072,3,[],q61532)] _ 100000 _ _ _ _ _ _ _ (by decide) c43301
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d43311 C
  · exact d45305 C
  · exact d60166 C
  · exact d61532 C

def b40328 : ℕ := 5601873844493949526137642190105
def s40328 : ℕ := 11197038324361370169307016724480
def q40328 : List (ℕ × ℕ) := [(5503,4096),(991,512),(223,128),(127,64),(73,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c40328 : search 17 [(b40428,90113,s40428,65536,3,[],q40428),(b43301,90113,s43301,65536,3,[],q43301)] 100000 5633 4096 2 [] q40328 s40328 b40328 (genZ 5633 q40328 s40328 8 1 8192 []) = true := by
  decide +kernel

theorem d40328 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5633 4096 2 [] q40328 s40328 b40328 → False := by
  apply chunk_sound C [(b40428,90113,s40428,65536,3,[],q40428),(b43301,90113,s43301,65536,3,[],q43301)] _ 100000 _ _ _ _ _ _ _ (by decide) c40328
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d40428 C
  · exact d43301 C

def b68217 : ℕ := 21216636032458838015326214375748570427562735955235
def s68217 : ℕ := 42413878198857545179679090695432057729769715793920
def q68217 : List (ℕ × ℕ) := [(131071,65536),(149503,131072),(16381,8192),(7927,4096),(223,128),(127,64),(47,32),(43,32)]
set_option maxHeartbeats 0 in
theorem c68217 : search 17 [] 100000 369098753 268435456 4 [] q68217 s68217 b68217 (genZ 369098753 q68217 s68217 8 1 536870912 []) = true := by
  decide +kernel

theorem d68217 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 369098753 268435456 4 [] q68217 s68217 b68217 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c68217
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b66179 : ℕ := 21216636032458838015326214375748570427562735955235
def s66179 : ℕ := 42413878198857545179679090695432057729769715793920
def q66179 : List (ℕ × ℕ) := [(131071,65536),(149503,131072),(16381,8192),(7927,4096),(223,128),(127,64),(47,32),(43,32)]
set_option maxHeartbeats 0 in
theorem c66179 : search 17 [(b68217,369098753,s68217,268435456,4,[],q68217)] 100000 184549377 134217728 4 [] q66179 s66179 b66179 (genZ 184549377 q66179 s66179 8 1 268435456 []) = true := by
  decide +kernel

theorem d66179 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 184549377 134217728 4 [] q66179 s66179 b66179 → False := by
  apply chunk_sound C [(b68217,369098753,s68217,268435456,4,[],q68217)] _ 100000 _ _ _ _ _ _ _ (by decide) c66179
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d68217 C

def b69908 : ℕ := 22830613901166352236054052476351791538960219717161007805
def s69908 : ℕ := 45640289131179975972100101687099392176269598691709419520
def q69908 : List (ℕ × ℕ) := [(524287,262144),(306847,262144),(131071,65536),(16381,8192),(7927,4096),(127,64),(73,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c69908 : search 17 [] 100000 720897 524288 3 [] q69908 s69908 b69908 (genZ 720897 q69908 s69908 8 1 1048576 []) = true := by
  decide +kernel

theorem d69908 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q69908 s69908 b69908 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c69908
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b71419 : ℕ := 141914450094371604685700048666237937884609245
def s71419 : ℕ := 283697280332683708661166863063410060799508480
def q71419 : List (ℕ × ℕ) := [(131071,65536),(16381,8192),(7927,4096),(223,128),(127,64),(73,64),(47,32),(43,32)]
set_option maxHeartbeats 0 in
theorem c71419 : search 17 [] 100000 360449 262144 3 [] q71419 s71419 b71419 (genZ 360449 q71419 s71419 8 1 524288 []) = true := by
  decide +kernel

theorem d71419 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q71419 s71419 b71419 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c71419
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b73025 : ℕ := 160627301092713749006627470992046737459162445
def s73025 : ℕ := 321103343421354005981892075138673504294010880
def q73025 : List (ℕ × ℕ) := [(131071,65536),(18541,16384),(8191,4096),(7927,4096),(223,128),(47,32),(43,32)]
set_option maxHeartbeats 0 in
theorem c73025 : search 17 [] 100000 180225 131072 3 [] q73025 s73025 b73025 (genZ 180225 q73025 s73025 8 1 262144 []) = true := by
  decide +kernel

theorem d73025 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q73025 s73025 b73025 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c73025
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b75886 : ℕ := 81354649908777329295326594258500873995843017323327063379932773976586617380120415
def s75886 : ℕ := 162634933007949913606378602749386239561051366720574707914718028952417906762711040
def q75886 : List (ℕ × ℕ) := [(67108351,33554432),(770047,524288),(1048573,524288),(262111,131072),(50221,32768),(7927,4096),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c75886 : search 17 [] 100000 92274689 67108864 4 [] q75886 s75886 b75886 (genZ 92274689 q75886 s75886 8 1 134217728 []) = true := by
  decide +kernel

theorem d75886 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 92274689 67108864 4 [] q75886 s75886 b75886 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c75886
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b74912 : ℕ := 2863655823628837330874858739681523787943916324415715445
def s74912 : ℕ := 5724670063051876016412203849684844908880829416493547520
def q74912 : List (ℕ × ℕ) := [(262111,131072),(131071,65536),(50221,32768),(7927,4096),(223,128),(127,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c74912 : search 17 [(b75886,92274689,s75886,67108864,4,[],q75886)] 100000 360449 262144 3 [] q74912 s74912 b74912 (genZ 360449 q74912 s74912 8 1 524288 []) = true := by
  decide +kernel

theorem d74912 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q74912 s74912 b74912 → False := by
  apply chunk_sound C [(b75886,92274689,s75886,67108864,4,[],q75886)] _ 100000 _ _ _ _ _ _ _ (by decide) c74912
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d75886 C

def b65829 : ℕ := 66096672365946080117615863574254495
def s65829 : ℕ := 132122969057543356580116879764357120
def q65829 : List (ℕ × ℕ) := [(8191,4096),(7927,4096),(223,128),(127,64),(73,64),(47,32),(43,32)]
set_option maxHeartbeats 0 in
theorem c65829 : search 17 [(b66179,184549377,s66179,134217728,4,[],q66179),(b69908,720897,s69908,524288,3,[],q69908),(b71419,360449,s71419,262144,3,[],q71419),(b73025,180225,s73025,131072,3,[],q73025),(b74912,360449,s74912,262144,3,[],q74912)] 100000 11265 8192 2 [] q65829 s65829 b65829 (genZ 11265 q65829 s65829 8 1 16384 []) = true := by
  decide +kernel

theorem d65829 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 11265 8192 2 [] q65829 s65829 b65829 → False := by
  apply chunk_sound C [(b66179,184549377,s66179,134217728,4,[],q66179),(b69908,720897,s69908,524288,3,[],q69908),(b71419,360449,s71419,262144,3,[],q71419),(b73025,180225,s73025,131072,3,[],q73025),(b74912,360449,s74912,262144,3,[],q74912)] _ 100000 _ _ _ _ _ _ _ (by decide) c65829
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d66179 C
  · exact d69908 C
  · exact d71419 C
  · exact d73025 C
  · exact d74912 C

def b81363 : ℕ := 878596794528780539902119492153821312491545108346742018694471528895748529338105738763715
def s81363 : ℕ := 1756390402777331519104627177087322047152361910647710304008704696618013140461061469634560
def q81363 : List (ℕ × ℕ) := [(4194271,2097152),(770047,524288),(1397761,1048576),(1048573,524288),(63463,32768),(16381,8192),(1783,1024),(73,64)]
set_option maxHeartbeats 0 in
theorem c81363 : search 17 [] 100000 23068673 16777216 4 [] q81363 s81363 b81363 (genZ 23068673 q81363 s81363 8 1 33554432 []) = true := by
  decide +kernel

theorem d81363 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 23068673 16777216 4 [] q81363 s81363 b81363 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c81363
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b79652 : ℕ := 354009743037325622138781337853686781691665104886809683745
def s79652 : ℕ := 707692242417716737166195127837290423261971741628474327040
def q79652 : List (ℕ × ℕ) := [(131071,65536),(63463,32768),(16381,8192),(5503,4096),(1783,1024),(127,64),(73,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c79652 : search 17 [(b81363,23068673,s81363,16777216,4,[],q81363)] 100000 180225 131072 3 [] q79652 s79652 b79652 (genZ 180225 q79652 s79652 8 1 262144 []) = true := by
  decide +kernel

theorem d79652 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q79652 s79652 b79652 → False := by
  apply chunk_sound C [(b81363,23068673,s81363,16777216,4,[],q81363)] _ 100000 _ _ _ _ _ _ _ (by decide) c79652
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d81363 C

def b84152 : ℕ := 50266752063386451785164954883797586524345869444642975122782849251551207215
def s84152 : ℕ := 100487540369974143987388067809782349001856122279851892499610791265425162240
def q84152 : List (ℕ × ℕ) := [(1015423,524288),(524287,262144),(228223,131072),(131071,65536),(74167,65536),(16381,8192),(5503,4096),(47,32)]
set_option maxHeartbeats 0 in
theorem c84152 : search 17 [] 100000 5767169 4194304 3 [] q84152 s84152 b84152 (genZ 5767169 q84152 s84152 8 1 8388608 []) = true := by
  decide +kernel

theorem d84152 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5767169 4194304 3 [] q84152 s84152 b84152 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c84152
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b86230 : ℕ := 42558665738690035974596771548545389473431509065
def s86230 : ℕ := 85076000947147632557786504643454843612959866880
def q86230 : List (ℕ × ℕ) := [(16381,8192),(7933,4096),(5503,4096),(1783,1024),(127,64),(73,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c86230 : search 17 [] 100000 90113 65536 3 [] q86230 s86230 b86230 (genZ 90113 q86230 s86230 8 1 131072 []) = true := by
  decide +kernel

theorem d86230 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q86230 s86230 b86230 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c86230
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b79335 : ℕ := 42558665738690035974596771548545389473431509065
def s79335 : ℕ := 85076000947147632557786504643454843612959866880
def q79335 : List (ℕ × ℕ) := [(16381,8192),(7933,4096),(5503,4096),(1783,1024),(127,64),(73,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c79335 : search 17 [(b79652,180225,s79652,131072,3,[],q79652),(b84152,5767169,s84152,4194304,3,[],q84152),(b86230,90113,s86230,65536,3,[],q86230)] 100000 45057 32768 3 [] q79335 s79335 b79335 (genZ 45057 q79335 s79335 8 1 65536 []) = true := by
  decide +kernel

theorem d79335 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 45057 32768 3 [] q79335 s79335 b79335 → False := by
  apply chunk_sound C [(b79652,180225,s79652,131072,3,[],q79652),(b84152,5767169,s84152,4194304,3,[],q84152),(b86230,90113,s86230,65536,3,[],q86230)] _ 100000 _ _ _ _ _ _ _ (by decide) c79335
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d79652 C
  · exact d84152 C
  · exact d86230 C

def b87759 : ℕ := 400689496712963455227101201705952421668101013961683556945
def s87759 : ℕ := 801002903119845180108386647561899586626997926582540042240
def q87759 : List (ℕ × ℕ) := [(131071,65536),(63463,32768),(18541,16384),(8191,4096),(5503,4096),(1783,1024),(47,32)]
set_option maxHeartbeats 0 in
theorem c87759 : search 17 [] 100000 180225 131072 3 [] q87759 s87759 b87759 (genZ 180225 q87759 s87759 8 1 262144 []) = true := by
  decide +kernel

theorem d87759 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q87759 s87759 b87759 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c87759
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b90098 : ℕ := 1224865823785698899691120820096315934968874257654675276495
def s90098 : ℕ := 2448599101207801462465362897879484121731324891493553930240
def q90098 : List (ℕ × ℕ) := [(262111,131072),(131071,65536),(13723,8192),(7933,4096),(5503,4096),(1783,1024),(127,64)]
set_option maxHeartbeats 0 in
theorem c90098 : search 17 [] 100000 360449 262144 3 [] q90098 s90098 b90098 (genZ 360449 q90098 s90098 8 1 524288 []) = true := by
  decide +kernel

theorem d90098 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q90098 s90098 b90098 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c90098
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b91427 : ℕ := 559154428594179010165310730118249068547566128106489556856006545
def s91427 : ℕ := 1117794612085706680430653471515141831607885981091625928218378240
def q91427 : List (ℕ × ℕ) := [(524287,262144),(228223,131072),(131071,65536),(13723,8192),(8191,4096),(7933,4096),(5503,4096),(127,64)]
set_option maxHeartbeats 0 in
theorem c91427 : search 17 [] 100000 720897 524288 3 [] q91427 s91427 b91427 (genZ 720897 q91427 s91427 8 1 1048576 []) = true := by
  decide +kernel

theorem d91427 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q91427 s91427 b91427 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c91427
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b89993 : ℕ := 35653047428853144721286337583828116704956998895
def s89993 : ℕ := 71272313331623373777503478801536703317315420160
def q89993 : List (ℕ × ℕ) := [(13723,8192),(8191,4096),(7933,4096),(5503,4096),(1783,1024),(127,64)]
set_option maxHeartbeats 0 in
theorem c89993 : search 17 [(b90098,360449,s90098,262144,3,[],q90098),(b91427,720897,s91427,524288,3,[],q91427)] 100000 90113 65536 3 [] q89993 s89993 b89993 (genZ 90113 q89993 s89993 8 1 131072 []) = true := by
  decide +kernel

theorem d89993 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q89993 s89993 b89993 → False := by
  apply chunk_sound C [(b90098,360449,s90098,262144,3,[],q90098),(b91427,720897,s91427,524288,3,[],q91427)] _ 100000 _ _ _ _ _ _ _ (by decide) c89993
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d90098 C
  · exact d91427 C

def b79298 : ℕ := 39982800811094519197018417125131455
def s79298 : ℕ := 79902065482642737528174871345889280
def q79298 : List (ℕ × ℕ) := [(5503,4096),(3967,2048),(1783,1024),(127,64),(73,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c79298 : search 17 [(b79335,45057,s79335,32768,3,[],q79335),(b87759,180225,s87759,131072,3,[],q87759),(b89993,90113,s89993,65536,3,[],q89993)] 100000 5633 4096 2 [] q79298 s79298 b79298 (genZ 5633 q79298 s79298 8 1 8192 []) = true := by
  decide +kernel

theorem d79298 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5633 4096 2 [] q79298 s79298 b79298 → False := by
  apply chunk_sound C [(b79335,45057,s79335,32768,3,[],q79335),(b87759,180225,s87759,131072,3,[],q87759),(b89993,90113,s89993,65536,3,[],q89993)] _ 100000 _ _ _ _ _ _ _ (by decide) c79298
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d79335 C
  · exact d87759 C
  · exact d89993 C

def b96085 : ℕ := 81107347099876656290246637623276661770221269152276243252438065
def s96085 : ℕ := 162139723506444290510515548836365527518761976710370567305297920
def q96085 : List (ℕ × ℕ) := [(262111,131072),(131071,65536),(63463,32768),(12553,8192),(1783,1024),(127,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c96085 : search 17 [] 100000 360449 262144 3 [] q96085 s96085 b96085 (genZ 360449 q96085 s96085 8 1 524288 []) = true := by
  decide +kernel

theorem d96085 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q96085 s96085 b96085 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c96085
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b97436 : ℕ := 37025714524594267067906581567664980555803745431528720582185125122415
def s97436 : ℕ := 74017387840733635570067100441858278833061730726296774604612352081920
def q97436 : List (ℕ × ℕ) := [(524287,262144),(228223,131072),(131071,65536),(63463,32768),(12553,8192),(8191,4096),(127,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c97436 : search 17 [] 100000 720897 524288 3 [] q97436 s97436 b97436 (genZ 720897 q97436 s97436 8 1 1048576 []) = true := by
  decide +kernel

theorem d97436 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q97436 s97436 b97436 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c97436
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b95770 : ℕ := 2360849683962028537779619528351116420475174834446865
def s95770 : ℕ := 4719463129572294073349230858984935664058356759265280
def q95770 : List (ℕ × ℕ) := [(63463,32768),(12553,8192),(8191,4096),(1783,1024),(127,64),(47,32)]
set_option maxHeartbeats 0 in
theorem c95770 : search 17 [(b96085,360449,s96085,262144,3,[],q96085),(b97436,720897,s97436,524288,3,[],q97436)] 100000 90113 65536 3 [] q95770 s95770 b95770 (genZ 90113 q95770 s95770 8 1 131072 []) = true := by
  decide +kernel

theorem d95770 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q95770 s95770 b95770 → False := by
  apply chunk_sound C [(b96085,360449,s96085,262144,3,[],q96085),(b97436,720897,s97436,524288,3,[],q97436)] _ 100000 _ _ _ _ _ _ _ (by decide) c95770
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d96085 C
  · exact d97436 C

def b79295 : ℕ := 1831519302421174910942699455
def s79295 : ℕ := 3658540923804074379564810240
def q79295 : List (ℕ × ℕ) := [(1783,1024),(127,64),(73,64),(47,32),(31,16),(43,32)]
set_option maxHeartbeats 0 in
theorem c79295 : search 17 [(b79298,5633,s79298,4096,2,[],q79298),(b95770,90113,s95770,65536,3,[],q95770)] 100000 2817 2048 2 [] q79295 s79295 b79295 (genZ 2817 q79295 s79295 8 1 4096 []) = true := by
  decide +kernel

theorem d79295 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 2817 2048 2 [] q79295 s79295 b79295 → False := by
  apply chunk_sound C [(b79298,5633,s79298,4096,2,[],q79298),(b95770,90113,s95770,65536,3,[],q95770)] _ 100000 _ _ _ _ _ _ _ (by decide) c79295
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d79298 C
  · exact d95770 C

def b39926 : ℕ := 1027212171857080712811385
def s39926 : ℕ := 2050751638903629136527360
def q39926 : List (ℕ × ℕ) := [(223,128),(127,64),(73,64),(47,32),(31,16),(43,32)]
set_option maxHeartbeats 0 in
theorem c39926 : search 17 [(b40328,5633,s40328,4096,2,[],q40328),(b65829,11265,s65829,8192,2,[],q65829),(b79295,2817,s79295,2048,2,[],q79295)] 100000 705 512 2 [] q39926 s39926 b39926 (genZ 705 q39926 s39926 8 1 1024 []) = true := by
  decide +kernel

theorem d39926 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 705 512 2 [] q39926 s39926 b39926 → False := by
  apply chunk_sound C [(b40328,5633,s40328,4096,2,[],q40328),(b65829,11265,s65829,8192,2,[],q65829),(b79295,2817,s79295,2048,2,[],q79295)] _ 100000 _ _ _ _ _ _ _ (by decide) c39926
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d40328 C
  · exact d65829 C
  · exact d79295 C

def b104359 : ℕ := 11166351749530503951812417593628730674696995
def s104359 : ℕ := 22322449450391732288649562091300219560919040
def q104359 : List (ℕ × ℕ) := [(524287,262144),(15583,8192),(8191,4096),(223,128),(257,256),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c104359 : search 17 [] 100000 720897 524288 3 [] q104359 s104359 b104359 (genZ 720897 q104359 s104359 8 1 1048576 []) = true := by
  decide +kernel

theorem d104359 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q104359 s104359 b104359 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c104359
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b106336 : ℕ := 3321474413144729798652971114916507245975545
def s106336 : ℕ := 6639868738917535614991981845111792079994880
def q106336 : List (ℕ × ℕ) := [(131071,65536),(18541,16384),(8191,4096),(487,256),(223,128),(257,256)]
set_option maxHeartbeats 0 in
theorem c106336 : search 17 [] 100000 180225 131072 3 [] q106336 s106336 b106336 (genZ 180225 q106336 s106336 8 1 262144 []) = true := by
  decide +kernel

theorem d106336 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q106336 s106336 b106336 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c106336
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b103803 : ℕ := 1366756488866006144681230560006595
def s103803 : ℕ := 2732077351144174321310912080773120
def q103803 : List (ℕ × ℕ) := [(8191,4096),(487,256),(223,128),(257,256),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c103803 : search 17 [(b104359,720897,s104359,524288,3,[],q104359),(b106336,180225,s106336,131072,3,[],q106336)] 100000 11265 8192 2 [] q103803 s103803 b103803 (genZ 11265 q103803 s103803 8 1 16384 []) = true := by
  decide +kernel

theorem d103803 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 11265 8192 2 [] q103803 s103803 b103803 → False := by
  apply chunk_sound C [(b104359,720897,s104359,524288,3,[],q104359),(b106336,180225,s106336,131072,3,[],q106336)] _ 100000 _ _ _ _ _ _ _ (by decide) c103803
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d104359 C
  · exact d106336 C

def b103625 : ℕ := 342629898259647964569023035
def s103625 : ℕ := 683412983664634409747742720
def q103625 : List (ℕ × ℕ) := [(223,128),(257,256),(127,64),(73,64),(61,32)]
set_option maxHeartbeats 0 in
theorem c103625 : search 17 [(b103803,11265,s103803,8192,2,[],q103803)] 100000 353 256 2 [547] q103625 s103625 b103625 (genZ 353 q103625 s103625 8 1 512 []) = true := by
  decide +kernel

theorem d103625 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 353 256 2 [547] q103625 s103625 b103625 → False := by
  apply chunk_sound C [(b103803,11265,s103803,8192,2,[],q103803)] _ 100000 _ _ _ _ _ _ _ (by decide) c103625
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d103803 C

def b112164 : ℕ := 1303863785529023607552637715215429594510118514623171734489014518305
def s112164 : ℕ := 2606535574016821336244223486394453106191196712186391710313186590720
def q112164 : List (ℕ × ℕ) := [(10897687,8388608),(524287,262144),(262111,131072),(31231,16384),(5503,4096),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c112164 : search 17 [] 100000 11534337 8388608 4 [] q112164 s112164 b112164 (genZ 11534337 q112164 s112164 8 1 16777216 []) = true := by
  decide +kernel

theorem d112164 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 11534337 8388608 4 [] q112164 s112164 b112164 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c112164
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b114858 : ℕ := 639144672779785651133349240454789547958445
def s114858 : ℕ := 1277696670286795764981738281919904764395520
def q114858 : List (ℕ × ℕ) := [(31231,16384),(8191,4096),(5503,4096),(1783,1024),(191,128),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c114858 : search 17 [] 100000 360449 262144 3 [] q114858 s114858 b114858 (genZ 360449 q114858 s114858 8 1 524288 []) = true := by
  decide +kernel

theorem d114858 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q114858 s114858 b114858 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c114858
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b111458 : ℕ := 639144672779785651133349240454789547958445
def s111458 : ℕ := 1277696670286795764981738281919904764395520
def q111458 : List (ℕ × ℕ) := [(31231,16384),(8191,4096),(5503,4096),(1783,1024),(191,128),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c111458 : search 17 [(b112164,11534337,s112164,8388608,4,[],q112164),(b114858,360449,s114858,262144,3,[],q114858)] 100000 180225 131072 3 [] q111458 s111458 b111458 (genZ 180225 q111458 s111458 8 1 262144 []) = true := by
  decide +kernel

theorem d111458 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q111458 s111458 b111458 → False := by
  apply chunk_sound C [(b112164,11534337,s112164,8388608,4,[],q112164),(b114858,360449,s114858,262144,3,[],q114858)] _ 100000 _ _ _ _ _ _ _ (by decide) c111458
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d112164 C
  · exact d114858 C

def b118147 : ℕ := 2682377490503643337699696400872521560003245
def s118147 : ℕ := 5362136845793765833365983609368780650577920
def q118147 : List (ℕ × ℕ) := [(131071,65536),(8191,4096),(5503,4096),(1783,1024),(191,128),(127,64),(73,64),(61,32)]
set_option maxHeartbeats 0 in
theorem c118147 : search 17 [] 100000 180225 131072 3 [] q118147 s118147 b118147 (genZ 180225 q118147 s118147 8 1 262144 []) = true := by
  decide +kernel

theorem d118147 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q118147 s118147 b118147 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c118147
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b116731 : ℕ := 20465072292907228431153316911235296595
def s116731 : ℕ := 40909857527113081614425534129095311360
def q116731 : List (ℕ × ℕ) := [(8191,4096),(5503,4096),(1783,1024),(191,128),(127,64),(73,64),(61,32)]
set_option maxHeartbeats 0 in
theorem c116731 : search 17 [(b118147,180225,s118147,131072,3,[],q118147)] 100000 90113 65536 3 [] q116731 s116731 b116731 (genZ 90113 q116731 s116731 8 1 131072 []) = true := by
  decide +kernel

theorem d116731 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q116731 s116731 b116731 → False := by
  apply chunk_sound C [(b118147,180225,s118147,131072,3,[],q118147)] _ 100000 _ _ _ _ _ _ _ (by decide) c116731
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d118147 C

def b121983 : ℕ := 17775688037568483216900858673708051347929745145
def s121983 : ℕ := 35534408377734768376766303884001563466834903040
def q121983 : List (ℕ × ℕ) := [(31231,16384),(16381,8192),(9343,8192),(1783,1024),(191,128),(127,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c121983 : search 17 [] 100000 90113 65536 3 [] q121983 s121983 b121983 (genZ 90113 q121983 s121983 8 1 131072 []) = true := by
  decide +kernel

theorem d121983 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q121983 s121983 b121983 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c121983
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b120972 : ℕ := 454021944521470401859433858515
def s120972 : ℕ := 907318149103410446132072939520
def q120972 : List (ℕ × ℕ) := [(1783,1024),(191,128),(127,64),(73,64),(61,32),(43,32)]
set_option maxHeartbeats 0 in
theorem c120972 : search 17 [(b121983,90113,s121983,65536,3,[],q121983)] 100000 5633 4096 2 [] q120972 s120972 b120972 (genZ 5633 q120972 s120972 8 1 8192 []) = true := by
  decide +kernel

theorem d120972 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5633 4096 2 [] q120972 s120972 b120972 → False := by
  apply chunk_sound C [(b121983,90113,s121983,65536,3,[],q121983)] _ 100000 _ _ _ _ _ _ _ (by decide) c120972
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d121983 C

def b125919 : ℕ := 366825585725154832150218489576032788986415
def s125919 : ℕ := 733296904871016263380424486211178526146560
def q125919 : List (ℕ × ℕ) := [(16381,8192),(5503,4096),(1951,1024),(223,128),(191,128),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c125919 : search 17 [] 100000 90113 65536 3 [] q125919 s125919 b125919 (genZ 90113 q125919 s125919 8 1 131072 []) = true := by
  decide +kernel

theorem d125919 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q125919 s125919 b125919 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c125919
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b129293 : ℕ := 25920856763907286155422902775082744130078149835
def s129293 : ℕ := 51817535638512447939397426319252425392280043520
def q129293 : List (ℕ × ℕ) := [(74167,65536),(15607,8192),(8191,4096),(5503,4096),(223,128),(191,128)]
set_option maxHeartbeats 0 in
theorem c129293 : search 17 [] 100000 90113 65536 3 [] q129293 s129293 b129293 (genZ 90113 q129293 s129293 8 1 131072 []) = true := by
  decide +kernel

theorem d129293 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q129293 s129293 b129293 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c129293
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b132205 : ℕ := 8901930919432477844024826193398716407490385942959065
def s132205 : ℕ := 17795542035763689383974336134780319685409331551928320
def q132205 : List (ℕ × ℕ) := [(149503,131072),(170371,131072),(15607,8192),(8191,4096),(5503,4096),(127,64)]
set_option maxHeartbeats 0 in
theorem c132205 : search 17 [] 100000 180225 131072 3 [] q132205 s132205 b132205 (genZ 180225 q132205 s132205 8 1 262144 []) = true := by
  decide +kernel

theorem d132205 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q132205 s132205 b132205 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c132205
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b135269 : ℕ := 785855315381250385106354437934823782017088324712230431629146369626888118485
def s135269 : ℕ := 1570990753624144294820960702445406102403293402009525230081428099732172963840
def q135269 : List (ℕ × ℕ) := [(1397761,1048576),(524287,262144),(524221,262144),(131071,65536),(170371,131072),(15607,8192),(73,64)]
set_option maxHeartbeats 0 in
theorem c135269 : search 17 [] 100000 1441793 1048576 3 [] q135269 s135269 b135269 (genZ 1441793 q135269 s135269 8 1 2097152 []) = true := by
  decide +kernel

theorem d135269 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 1441793 1048576 3 [] q135269 s135269 b135269 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c135269
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b134051 : ℕ := 562224382695790185236499256979429088389995374539875151495245875100885
def s134051 : ℕ := 1123932939673667115589750402747682439788242491933194084601976659640320
def q134051 : List (ℕ × ℕ) := [(524287,262144),(524221,262144),(131071,65536),(170371,131072),(15607,8192),(5503,4096),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c134051 : search 17 [(b135269,1441793,s135269,1048576,3,[],q135269)] 100000 720897 524288 3 [] q134051 s134051 b134051 (genZ 720897 q134051 s134051 8 1 1048576 []) = true := by
  decide +kernel

theorem d134051 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q134051 s134051 b134051 → False := by
  apply chunk_sound C [(b135269,1441793,s135269,1048576,3,[],q135269)] _ 100000 _ _ _ _ _ _ _ (by decide) c134051
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d135269 C

def b137149 : ℕ := 2092953013440022074146756269647099465636744460953110175883932502391695344023655655
def s137149 : ℕ := 4183990685223876711796546651893312461597958607172989785353274662910506219769692160
def q137149 : List (ℕ × ℕ) := [(2795521,2097152),(524287,262144),(499423,262144),(262111,131072),(131071,65536),(170371,131072),(73,64)]
set_option maxHeartbeats 0 in
theorem c137149 : search 17 [] 100000 2883585 2097152 3 [] q137149 s137149 b137149 (genZ 2883585 q137149 s137149 8 1 4194304 []) = true := by
  decide +kernel

theorem d137149 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 2883585 2097152 3 [] q137149 s137149 b137149 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c137149
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b133442 : ℕ := 2045625705633611574504608524136731626596539786006168021255
def s133442 : ℕ := 4089359004123258872821725977389185011184228569195867013120
def q133442 : List (ℕ × ℕ) := [(262111,131072),(131071,65536),(170371,131072),(15607,8192),(5503,4096),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c133442 : search 17 [(b134051,720897,s134051,524288,3,[],q134051),(b137149,2883585,s137149,2097152,3,[],q137149)] 100000 360449 262144 3 [] q133442 s133442 b133442 (genZ 360449 q133442 s133442 8 1 524288 []) = true := by
  decide +kernel

theorem d133442 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q133442 s133442 b133442 → False := by
  apply chunk_sound C [(b134051,720897,s134051,524288,3,[],q134051),(b137149,2883585,s137149,2097152,3,[],q137149)] _ 100000 _ _ _ _ _ _ _ (by decide) c133442
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d134051 C
  · exact d137149 C

def b139303 : ℕ := 7804425245921047092661538524276858379070469327903705
def s139303 : ℕ := 15601571099847618090059691953780006299536948209909760
def q139303 : List (ℕ × ℕ) := [(131071,65536),(170371,131072),(15607,8192),(8191,4096),(5503,4096),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c139303 : search 17 [] 100000 360449 262144 3 [] q139303 s139303 b139303 (genZ 360449 q139303 s139303 8 1 524288 []) = true := by
  decide +kernel

theorem d139303 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q139303 s139303 b139303 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c139303
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b141053 : ℕ := 1795065943554606307547425842332402746776519992412324501715
def s141053 : ℕ := 3588474212619700975056578079282938017468169112348618915840
def q141053 : List (ℕ × ℕ) := [(262111,131072),(131071,65536),(149503,131072),(15607,8192),(5503,4096),(223,128),(191,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c141053 : search 17 [] 100000 360449 262144 3 [] q141053 s141053 b141053 (genZ 360449 q141053 s141053 8 1 524288 []) = true := by
  decide +kernel

theorem d141053 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q141053 s141053 b141053 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c141053
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b144178 : ℕ := 1222053907872657031121202205791728101185256170692558935601941158485155
def s144178 : ℕ := 2442983111486056442794362888756467053082990530306598931550265325649920
def q144178 : List (ℕ × ℕ) := [(524287,262144),(681487,524288),(499423,262144),(131071,65536),(149503,131072),(8191,4096),(5503,4096),(127,64)]
set_option maxHeartbeats 0 in
theorem c144178 : search 17 [] 100000 720897 524288 3 [] q144178 s144178 b144178 (genZ 720897 q144178 s144178 8 1 1048576 []) = true := by
  decide +kernel

theorem d144178 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q144178 s144178 b144178 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c144178
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b146485 : ℕ := 729684669110373128368138266620646507543120626262263351362999133170888688605
def s146485 : ℕ := 1458700790015512461782635655214571420836708150004033254019836760890896547840
def q146485 : List (ℕ × ℕ) := [(1048447,524288),(524287,262144),(388111,262144),(499423,262144),(131071,65536),(149503,131072),(5503,4096),(223,128)]
set_option maxHeartbeats 0 in
theorem c146485 : search 17 [] 100000 1441793 1048576 3 [] q146485 s146485 b146485 (genZ 1441793 q146485 s146485 8 1 2097152 []) = true := by
  decide +kernel

theorem d146485 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 1441793 1048576 3 [] q146485 s146485 b146485 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c146485
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b144174 : ℕ := 6848495269388184042437844433588833535320989933319565
def s144174 : ℕ := 13690613984173563114457094979561935422522315316920320
def q144174 : List (ℕ × ℕ) := [(131071,65536),(149503,131072),(15607,8192),(8191,4096),(5503,4096),(223,128),(191,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c144174 : search 17 [(b144178,720897,s144178,524288,3,[],q144178),(b146485,1441793,s146485,1048576,3,[],q146485)] 100000 360449 262144 3 [] q144174 s144174 b144174 (genZ 360449 q144174 s144174 8 1 524288 []) = true := by
  decide +kernel

theorem d144174 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q144174 s144174 b144174 → False := by
  apply chunk_sound C [(b144178,720897,s144178,524288,3,[],q144178),(b146485,1441793,s146485,1048576,3,[],q146485)] _ 100000 _ _ _ _ _ _ _ (by decide) c144174
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d144178 C
  · exact d146485 C

def b150414 : ℕ := 52250270993493480956411749613483024737134758515
def s150414 : ℕ := 104451095460308556476265678249831660633257410560
def q150414 : List (ℕ × ℕ) := [(149503,131072),(15607,8192),(8191,4096),(5503,4096),(223,128),(191,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c150414 : search 17 [] 100000 180225 131072 3 [] q150414 s150414 b150414 (genZ 180225 q150414 s150414 8 1 262144 []) = true := by
  decide +kernel

theorem d150414 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q150414 s150414 b150414 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c150414
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b151891 : ℕ := 3784859788203906179214077642856682941323035222666475540963918730688622039834774808911005
def s151891 : ℕ := 7566259711754397575263452409839983785328393862559601796117807820271306251227879765442560
def q151891 : List (ℕ × ℕ) := [(9817351,8388608),(1048573,524288),(499423,262144),(524221,262144),(223087,131072),(131071,65536),(127,64)]
set_option maxHeartbeats 0 in
theorem c151891 : search 17 [] 100000 46137345 33554432 4 [] q151891 s151891 b151891 (genZ 46137345 q151891 s151891 8 1 67108864 []) = true := by
  decide +kernel

theorem d151891 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 46137345 33554432 4 [] q151891 s151891 b151891 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c151891
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b151871 : ℕ := 2678580872288626029790924522507299061357521357747257487235
def s151871 : ℕ := 5354676364143460048717237602680009072940783597332704788480
def q151871 : List (ℕ × ℕ) := [(223087,131072),(262111,131072),(131071,65536),(15607,8192),(5503,4096),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c151871 : search 17 [(b151891,46137345,s151891,33554432,4,[],q151891)] 100000 360449 262144 3 [] q151871 s151871 b151871 (genZ 360449 q151871 s151871 8 1 524288 []) = true := by
  decide +kernel

theorem d151871 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q151871 s151871 b151871 → False := by
  apply chunk_sound C [(b151891,46137345,s151891,33554432,4,[],q151891)] _ 100000 _ _ _ _ _ _ _ (by decide) c151871
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d151891 C

def b154523 : ℕ := 12006889116302725079412626116749515038337157063151405
def s154523 : ℕ := 24002529782612511872970476236642083271806567799848960
def q154523 : List (ℕ × ℕ) := [(262111,131072),(131071,65536),(15607,8192),(5503,4096),(223,128),(191,128),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c154523 : search 17 [] 100000 360449 262144 3 [] q154523 s154523 b154523 (genZ 360449 q154523 s154523 8 1 524288 []) = true := by
  decide +kernel

theorem d154523 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q154523 s154523 b154523 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c154523
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b151868 : ℕ := 45808413673225179711697052457735520593707082355
def s151868 : ℕ := 91573563143284213897000046684783921651074990080
def q151868 : List (ℕ × ℕ) := [(131071,65536),(15607,8192),(8191,4096),(5503,4096),(223,128),(191,128),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c151868 : search 17 [(b151871,360449,s151871,262144,3,[],q151871),(b154523,360449,s154523,262144,3,[],q154523)] 100000 180225 131072 3 [] q151868 s151868 b151868 (genZ 180225 q151868 s151868 8 1 262144 []) = true := by
  decide +kernel

theorem d151868 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q151868 s151868 b151868 → False := by
  apply chunk_sound C [(b151871,360449,s151871,262144,3,[],q151871),(b154523,360449,s154523,262144,3,[],q154523)] _ 100000 _ _ _ _ _ _ _ (by decide) c151868
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d151871 C
  · exact d154523 C

def b131283 : ℕ := 349493127184695163016205357842204000837005
def s131283 : ℕ := 698650841852449141670227406957885144432640
def q131283 : List (ℕ × ℕ) := [(15607,8192),(8191,4096),(5503,4096),(223,128),(191,128),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c131283 : search 17 [(b132205,180225,s132205,131072,3,[],q132205),(b133442,360449,s133442,262144,3,[],q133442),(b139303,360449,s139303,262144,3,[],q139303),(b141053,360449,s141053,262144,3,[],q141053),(b144174,360449,s144174,262144,3,[],q144174),(b150414,180225,s150414,131072,3,[],q150414),(b151868,180225,s151868,131072,3,[],q151868)] 100000 90113 65536 3 [] q131283 s131283 b131283 (genZ 90113 q131283 s131283 8 1 131072 []) = true := by
  decide +kernel

theorem d131283 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q131283 s131283 b131283 → False := by
  apply chunk_sound C [(b132205,180225,s132205,131072,3,[],q132205),(b133442,360449,s133442,262144,3,[],q133442),(b139303,360449,s139303,262144,3,[],q139303),(b141053,360449,s141053,262144,3,[],q141053),(b144174,360449,s144174,262144,3,[],q144174),(b150414,180225,s150414,131072,3,[],q150414),(b151868,180225,s151868,131072,3,[],q151868)] _ 100000 _ _ _ _ _ _ _ (by decide) c131283
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d132205 C
  · exact d133442 C
  · exact d139303 C
  · exact d141053 C
  · exact d144174 C
  · exact d150414 C
  · exact d151868 C

def b124777 : ℕ := 22393357287415593196399395004946754715
def s124777 : ℕ := 44762355321146152080357983531386798080
def q124777 : List (ℕ × ℕ) := [(8191,4096),(5503,4096),(1951,1024),(223,128),(191,128),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c124777 : search 17 [(b125919,90113,s125919,65536,3,[],q125919),(b129293,90113,s129293,65536,3,[],q129293),(b131283,90113,s131283,65536,3,[],q131283)] 100000 11265 8192 2 [] q124777 s124777 b124777 (genZ 11265 q124777 s124777 8 1 16384 []) = true := by
  decide +kernel

theorem d124777 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 11265 8192 2 [] q124777 s124777 b124777 → False := by
  apply chunk_sound C [(b125919,90113,s125919,65536,3,[],q125919),(b129293,90113,s129293,65536,3,[],q129293),(b131283,90113,s131283,65536,3,[],q131283)] _ 100000 _ _ _ _ _ _ _ (by decide) c124777
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d125919 C
  · exact d129293 C
  · exact d131283 C

def b160536 : ℕ := 320641221271957239348111735000050051450305
def s160536 : ℕ := 640970350550340967262928611616737187594240
def q160536 : List (ℕ × ℕ) := [(12553,8192),(8191,4096),(1951,1024),(223,128),(191,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c160536 : search 17 [] 100000 90113 65536 3 [] q160536 s160536 b160536 (genZ 90113 q160536 s160536 8 1 131072 []) = true := by
  decide +kernel

theorem d160536 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q160536 s160536 b160536 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c160536
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b160440 : ℕ := 496801353764099132937608220955
def s160440 : ℕ := 992760665386691250476348866560
def q160440 : List (ℕ × ℕ) := [(1951,1024),(223,128),(191,128),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c160440 : search 17 [(b160536,90113,s160536,65536,3,[],q160536)] 100000 5633 4096 2 [] q160440 s160440 b160440 (genZ 5633 q160440 s160440 8 1 8192 []) = true := by
  decide +kernel

theorem d160440 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5633 4096 2 [] q160440 s160440 b160440 → False := by
  apply chunk_sound C [(b160536,90113,s160536,65536,3,[],q160536)] _ 100000 _ _ _ _ _ _ _ (by decide) c160440
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d160536 C

def b111067 : ℕ := 254639340729932923084371205
def s111067 : ℕ := 508586406448100025858785280
def q111067 : List (ℕ × ℕ) := [(223,128),(191,128),(127,64),(73,64),(61,32),(43,32)]
set_option maxHeartbeats 0 in
theorem c111067 : search 17 [(b111458,180225,s111458,131072,3,[],q111458),(b116731,90113,s116731,65536,3,[],q116731),(b120972,5633,s120972,4096,2,[],q120972),(b124777,11265,s124777,8192,2,[],q124777),(b160440,5633,s160440,4096,2,[],q160440)] 100000 1409 1024 2 [] q111067 s111067 b111067 (genZ 1409 q111067 s111067 8 1 2048 []) = true := by
  decide +kernel

theorem d111067 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 1409 1024 2 [] q111067 s111067 b111067 → False := by
  apply chunk_sound C [(b111458,180225,s111458,131072,3,[],q111458),(b116731,90113,s116731,65536,3,[],q116731),(b120972,5633,s120972,4096,2,[],q120972),(b124777,11265,s124777,8192,2,[],q124777),(b160440,5633,s160440,4096,2,[],q160440)] _ 100000 _ _ _ _ _ _ _ (by decide) c111067
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d111458 C
  · exact d116731 C
  · exact d120972 C
  · exact d124777 C
  · exact d160440 C

def b163805 : ℕ := 58209917866266739613319232591089632321399335
def s163805 : ℕ := 116365849921173551211015042032218045195223040
def q163805 : List (ℕ × ℕ) := [(15583,8192),(5503,4096),(1783,1024),(1531,1024),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c163805 : search 17 [] 100000 180225 131072 3 [] q163805 s163805 b163805 (genZ 180225 q163805 s163805 8 1 262144 []) = true := by
  decide +kernel

theorem d163805 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q163805 s163805 b163805 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c163805
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b168116 : ℕ := 1398947938870113377949820667190765994156840188528892294438105
def s168116 : ℕ := 2796616635793503499254095939783965585615369507003497720053760
def q168116 : List (ℕ × ℕ) := [(1048447,524288),(524287,262144),(48991,32768),(9343,8192),(1783,1024),(487,256),(127,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c168116 : search 17 [] 100000 5767169 4194304 3 [] q168116 s168116 b168116 (genZ 5767169 q168116 s168116 8 1 8388608 []) = true := by
  decide +kernel

theorem d168116 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5767169 4194304 3 [] q168116 s168116 b168116 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c168116
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b166921 : ℕ := 1334304870794721505187978664816405592420828318960226215
def s166921 : ℕ := 2667387067163563189833063671048984389893794930224005120
def q166921 : List (ℕ × ℕ) := [(524287,262144),(48991,32768),(8191,4096),(9343,8192),(1783,1024),(487,256),(127,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c166921 : search 17 [(b168116,5767169,s168116,4194304,3,[],q168116)] 100000 720897 524288 3 [] q166921 s166921 b166921 (genZ 720897 q166921 s166921 8 1 1048576 []) = true := by
  decide +kernel

theorem d166921 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q166921 s166921 b166921 → False := by
  apply chunk_sound C [(b168116,5767169,s168116,4194304,3,[],q168116)] _ 100000 _ _ _ _ _ _ _ (by decide) c166921
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d168116 C

def b170622 : ℕ := 6808889570668315419011169242992950496443809807545
def s170622 : ℕ := 13611339949193558080059314128066747580695802019840
def q170622 : List (ℕ × ℕ) := [(131071,65536),(8191,4096),(9343,8192),(1783,1024),(1531,1024),(487,256),(127,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c170622 : search 17 [] 100000 180225 131072 3 [] q170622 s170622 b170622 (genZ 180225 q170622 s170622 8 1 262144 []) = true := by
  decide +kernel

theorem d170622 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q170622 s170622 b170622 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c170622
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b169732 : ℕ := 51948101186901110230418393412676720986669895
def s169732 : ℕ := 103846282571361984863733780884298306127134720
def q169732 : List (ℕ × ℕ) := [(8191,4096),(9343,8192),(1783,1024),(1531,1024),(487,256),(127,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c169732 : search 17 [(b170622,180225,s170622,131072,3,[],q170622)] 100000 90113 65536 3 [] q169732 s169732 b169732 (genZ 90113 q169732 s169732 8 1 131072 []) = true := by
  decide +kernel

theorem d169732 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q169732 s169732 b169732 → False := by
  apply chunk_sound C [(b170622,180225,s170622,131072,3,[],q170622)] _ 100000 _ _ _ _ _ _ _ (by decide) c169732
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d170622 C

def b174412 : ℕ := 646093009887562820133399223232283660377009629735775796671755
def s174412 : ℕ := 1291594952164908019153094569409580608741617167321540266557440
def q174412 : List (ℕ × ℕ) := [(1994623,1048576),(228223,131072),(16381,8192),(1531,1024),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c174412 : search 17 [] 100000 2883585 2097152 3 [] q174412 s174412 b174412 (genZ 2883585 q174412 s174412 8 1 4194304 []) = true := by
  decide +kernel

theorem d174412 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 2883585 2097152 3 [] q174412 s174412 b174412 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c174412
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b174332 : ℕ := 1419301984276009621299829769447641329540722691595
def s174332 : ℕ := 2837291688794292265583402297409184768577702461440
def q174332 : List (ℕ × ℕ) := [(15583,8192),(16381,8192),(1783,1024),(1531,1024),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c174332 : search 17 [(b174412,2883585,s174412,2097152,3,[],q174412)] 100000 180225 131072 3 [] q174332 s174332 b174332 (genZ 180225 q174332 s174332 8 1 262144 []) = true := by
  decide +kernel

theorem d174332 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q174332 s174332 b174332 → False := by
  apply chunk_sound C [(b174412,2883585,s174412,2097152,3,[],q174412)] _ 100000 _ _ _ _ _ _ _ (by decide) c174332
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d174412 C

def b177442 : ℕ := 365217995142945218985670016508823404746805916106727357475037124461690766254656588915
def s177442 : ℕ := 730102102247403490935196088500271634250751351963143865848541415994414679668681605120
def q177442 : List (ℕ × ℕ) := [(3135487,2097152),(4194271,2097152),(1048573,524288),(228223,131072),(18541,16384),(16381,8192),(487,256),(43,32)]
set_option maxHeartbeats 0 in
theorem c177442 : search 17 [] 100000 23068673 16777216 4 [] q177442 s177442 b177442 (genZ 23068673 q177442 s177442 8 1 33554432 []) = true := by
  decide +kernel

theorem d177442 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 23068673 16777216 4 [] q177442 s177442 b177442 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c177442
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b177285 : ℕ := 221341834986515980940622714634838630731769665465969615
def s177285 : ℕ := 442477864422757598365258185528760332439121028804771840
def q177285 : List (ℕ × ℕ) := [(131071,65536),(18541,16384),(16381,8192),(1783,1024),(1531,1024),(487,256),(43,32)]
set_option maxHeartbeats 0 in
theorem c177285 : search 17 [(b177442,23068673,s177442,16777216,4,[],q177442)] 100000 180225 131072 3 [] q177285 s177285 b177285 (genZ 180225 q177285 s177285 8 1 262144 []) = true := by
  decide +kernel

theorem d177285 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q177285 s177285 b177285 → False := by
  apply chunk_sound C [(b177442,23068673,s177442,16777216,4,[],q177442)] _ 100000 _ _ _ _ _ _ _ (by decide) c177285
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d177442 C

def b180771 : ℕ := 132424349203372412912253075091526208806410498830621125255318055624486265
def s180771 : ℕ := 264727625517367427708290930323997669590751650881543887353053020170485760
def q180771 : List (ℕ × ℕ) := [(16777183,8388608),(131071,65536),(50221,32768),(16381,8192),(1783,1024),(1531,1024),(487,256),(127,64)]
set_option maxHeartbeats 0 in
theorem c180771 : search 17 [] 100000 23068673 16777216 4 [] q180771 s180771 b180771 (genZ 23068673 q180771 s180771 8 1 33554432 []) = true := by
  decide +kernel

theorem d180771 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 23068673 16777216 4 [] q180771 s180771 b180771 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c180771
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b180742 : ℕ := 91080150438042072855023408165798712028538965
def s180742 : ℕ := 182064405081769267555403124833751589359452160
def q180742 : List (ℕ × ℕ) := [(16381,8192),(1783,1024),(1531,1024),(487,256),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c180742 : search 17 [(b180771,23068673,s180771,16777216,4,[],q180771)] 100000 22529 16384 2 [] q180742 s180742 b180742 (genZ 22529 q180742 s180742 8 1 32768 []) = true := by
  decide +kernel

theorem d180742 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 22529 16384 2 [] q180742 s180742 b180742 → False := by
  apply chunk_sound C [(b180771,23068673,s180771,16777216,4,[],q180771)] _ 100000 _ _ _ _ _ _ _ (by decide) c180742
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d180771 C

def b186216 : ℕ := 121363588081655749049361606196910381275717410691556187283649872789427665
def s186216 : ℕ := 242616015190209913177382071966740148035091062367702958142483299649454080
def q186216 : List (ℕ × ℕ) := [(1048447,524288),(1048573,524288),(131071,65536),(18541,16384),(15583,8192),(1783,1024),(1531,1024),(43,32)]
set_option maxHeartbeats 0 in
theorem c186216 : search 17 [] 100000 1441793 1048576 3 [] q186216 s186216 b186216 (genZ 1441793 q186216 s186216 8 1 2097152 []) = true := by
  decide +kernel

theorem d186216 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 1441793 1048576 3 [] q186216 s186216 b186216 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c186216
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b188466 : ℕ := 115741668039951199439010546902228439293895046593376128589664117605
def s188466 : ℕ := 231377103752534311529164438529603202096457724841263428372707409920
def q188466 : List (ℕ × ℕ) := [(1048447,524288),(524287,262144),(131071,65536),(18541,16384),(15583,8192),(1783,1024),(1531,1024),(43,32)]
set_option maxHeartbeats 0 in
theorem c188466 : search 17 [] 100000 1441793 1048576 3 [] q188466 s188466 b188466 (genZ 1441793 q188466 s188466 8 1 2097152 []) = true := by
  decide +kernel

theorem d188466 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 1441793 1048576 3 [] q188466 s188466 b188466 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c188466
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b184482 : ℕ := 210559173102672518832655134738702788760952731637641445
def s184482 : ℕ := 420923882258836186846794259753400135559227329562542080
def q184482 : List (ℕ × ℕ) := [(131071,65536),(18541,16384),(15583,8192),(8191,4096),(1783,1024),(1531,1024),(43,32)]
set_option maxHeartbeats 0 in
theorem c184482 : search 17 [(b186216,1441793,s186216,1048576,3,[],q186216),(b188466,1441793,s188466,1048576,3,[],q188466)] 100000 180225 131072 3 [] q184482 s184482 b184482 (genZ 180225 q184482 s184482 8 1 262144 []) = true := by
  decide +kernel

theorem d184482 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q184482 s184482 b184482 → False := by
  apply chunk_sound C [(b186216,1441793,s186216,1048576,3,[],q186216),(b188466,1441793,s188466,1048576,3,[],q188466)] _ 100000 _ _ _ _ _ _ _ (by decide) c184482
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d186216 C
  · exact d188466 C

def b190744 : ℕ := 1606451260024509760608030264045462297235488640795
def s190744 : ℕ := 3211394365378083700918535306956482967828577648640
def q190744 : List (ℕ × ℕ) := [(18541,16384),(15583,8192),(8191,4096),(1783,1024),(1531,1024),(43,32)]
set_option maxHeartbeats 0 in
theorem c190744 : search 17 [] 100000 180225 131072 3 [] q190744 s190744 b190744 (genZ 180225 q190744 s190744 8 1 262144 []) = true := by
  decide +kernel

theorem d190744 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q190744 s190744 b190744 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c190744
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b194906 : ℕ := 8059945529171104237589345878336275682789484973673517140280498737507193311167294530117365830773129335
def s194906 : ℕ := 16112522905606130924400367397865533081885563850244036303249713489800415218258807850359662716796272640
def q194906 : List (ℕ × ℕ) := [(4194271,2097152),(1994623,1048576),(1048573,524288),(524221,262144),(195967,131072),(228223,131072),(25111,16384),(127,64)]
set_option maxHeartbeats 0 in
theorem c194906 : search 17 [] 100000 23068673 16777216 4 [] q194906 s194906 b194906 (genZ 23068673 q194906 s194906 8 1 33554432 []) = true := by
  decide +kernel

theorem d194906 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 23068673 16777216 4 [] q194906 s194906 b194906 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c194906
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b193400 : ℕ := 2175696973759531017670473435113834407307068402945
def s193400 : ℕ := 4349290006653782650062898210996181657216656343040
def q193400 : List (ℕ × ℕ) := [(25111,16384),(15583,8192),(8191,4096),(1783,1024),(1531,1024),(127,64)]
set_option maxHeartbeats 0 in
theorem c193400 : search 17 [(b194906,23068673,s194906,16777216,4,[],q194906)] 100000 45057 32768 3 [] q193400 s193400 b193400 (genZ 45057 q193400 s193400 8 1 65536 []) = true := by
  decide +kernel

theorem d193400 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 45057 32768 3 [] q193400 s193400 b193400 → False := by
  apply chunk_sound C [(b194906,23068673,s194906,16777216,4,[],q194906)] _ 100000 _ _ _ _ _ _ _ (by decide) c193400
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d194906 C

def b197428 : ℕ := 86643183216898212642685414165657855414243495
def s197428 : ℕ := 173195683603607145988487504420045462616145920
def q197428 : List (ℕ × ℕ) := [(15583,8192),(8191,4096),(1783,1024),(1531,1024),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c197428 : search 17 [] 100000 45057 32768 3 [] q197428 s197428 b197428 (genZ 45057 q197428 s197428 8 1 65536 []) = true := by
  decide +kernel

theorem d197428 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 45057 32768 3 [] q197428 s197428 b197428 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c197428
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b174310 : ℕ := 5560109299679022822478689223234156158265
def s174310 : ℕ := 11113686062859801462300276207651787898880
def q174310 : List (ℕ × ℕ) := [(8191,4096),(1783,1024),(1531,1024),(487,256),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c174310 : search 17 [(b174332,180225,s174332,131072,3,[],q174332),(b177285,180225,s177285,131072,3,[],q177285),(b180742,22529,s180742,16384,2,[],q180742),(b184482,180225,s184482,131072,3,[],q184482),(b190744,180225,s190744,131072,3,[],q190744),(b193400,45057,s193400,32768,3,[],q193400),(b197428,45057,s197428,32768,3,[],q197428)] 100000 11265 8192 2 [] q174310 s174310 b174310 (genZ 11265 q174310 s174310 8 1 16384 []) = true := by
  decide +kernel

theorem d174310 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 11265 8192 2 [] q174310 s174310 b174310 → False := by
  apply chunk_sound C [(b174332,180225,s174332,131072,3,[],q174332),(b177285,180225,s177285,131072,3,[],q177285),(b180742,22529,s180742,16384,2,[],q180742),(b184482,180225,s184482,131072,3,[],q184482),(b190744,180225,s190744,131072,3,[],q190744),(b193400,45057,s193400,32768,3,[],q193400),(b197428,45057,s197428,32768,3,[],q197428)] _ 100000 _ _ _ _ _ _ _ (by decide) c174310
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d174332 C
  · exact d177285 C
  · exact d180742 C
  · exact d184482 C
  · exact d190744 C
  · exact d193400 C
  · exact d197428 C

def b165746 : ℕ := 678807141945919035829409012725449415
def s165746 : ℕ := 1356651130720190608190951685504368640
def q165746 : List (ℕ × ℕ) := [(1783,1024),(1531,1024),(487,256),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c165746 : search 17 [(b166921,720897,s166921,524288,3,[],q166921),(b169732,90113,s169732,65536,3,[],q169732),(b174310,11265,s174310,8192,2,[],q174310)] 100000 5633 4096 2 [] q165746 s165746 b165746 (genZ 5633 q165746 s165746 8 1 8192 []) = true := by
  decide +kernel

theorem d165746 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5633 4096 2 [] q165746 s165746 b165746 → False := by
  apply chunk_sound C [(b166921,720897,s166921,524288,3,[],q166921),(b169732,90113,s169732,65536,3,[],q169732),(b174310,11265,s174310,8192,2,[],q174310)] _ 100000 _ _ _ _ _ _ _ (by decide) c165746
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d166921 C
  · exact d169732 C
  · exact d174310 C

def b201612 : ℕ := 3303260448175973850430729461556415133643477602259393867485050515
def s201612 : ℕ := 6603480016278112889705327367563236516159869192188238427041300480
def q201612 : List (ℕ × ℕ) := [(524287,262144),(131071,65536),(149503,131072),(8191,4096),(6121,4096),(5503,4096),(487,256),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c201612 : search 17 [] 100000 720897 524288 3 [] q201612 s201612 b201612 (genZ 720897 q201612 s201612 8 1 1048576 []) = true := by
  decide +kernel

theorem d201612 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q201612 s201612 b201612 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c201612
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b205566 : ℕ := 48069224442221967628243326027212853686535625552066195
def s205566 : ℕ := 96093281409093657416892927250057058935051743060295680
def q205566 : List (ℕ × ℕ) := [(149503,131072),(8191,4096),(6121,4096),(5503,4096),(487,256),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c205566 : search 17 [] 100000 180225 131072 3 [] q205566 s205566 b205566 (genZ 180225 q205566 s205566 8 1 262144 []) = true := by
  decide +kernel

theorem d205566 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q205566 s205566 b205566 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c205566
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b206972 : ℕ := 1257723868635089266678427305818210689018706977826432183495866092733065
def s206972 : ℕ := 2514294266614179347002887079359360107566154676443401055461524079902720
def q206972 : List (ℕ × ℕ) := [(524221,262144),(217201,131072),(131071,65536),(6121,4096),(5503,4096),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c206972 : search 17 [] 100000 720897 524288 3 [] q206972 s206972 b206972 (genZ 720897 q206972 s206972 8 1 1048576 []) = true := by
  decide +kernel

theorem d206972 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q206972 s206972 b206972 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c206972
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b209486 : ℕ := 4915137315630696211119118952998380076839908545813413019802824506127615903913733955
def s209486 : ℕ := 9825777453673491439429380054204603501976797265910474352126790555392096688479928320
def q209486 : List (ℕ × ℕ) := [(2795521,2097152),(524287,262144),(217201,131072),(262111,131072),(131071,65536),(6121,4096),(73,64)]
set_option maxHeartbeats 0 in
theorem c209486 : search 17 [] 100000 2883585 2097152 3 [] q209486 s209486 b209486 (genZ 2883585 q209486 s209486 8 1 4194304 []) = true := by
  decide +kernel

theorem d209486 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 2883585 2097152 3 [] q209486 s209486 b209486 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c209486
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b208300 : ℕ := 1257882217452343661087656955531182893309407340193709619012777332767555
def s208300 : ℕ := 2514610818421613098041382584216534582821102706492970254140061914234880
def q208300 : List (ℕ × ℕ) := [(524287,262144),(217201,131072),(262111,131072),(131071,65536),(6121,4096),(5503,4096),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c208300 : search 17 [(b209486,2883585,s209486,2097152,3,[],q209486)] 100000 720897 524288 3 [] q208300 s208300 b208300 (genZ 720897 q208300 s208300 8 1 1048576 []) = true := by
  decide +kernel

theorem d208300 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q208300 s208300 b208300 → False := by
  apply chunk_sound C [(b209486,2883585,s209486,2097152,3,[],q209486)] _ 100000 _ _ _ _ _ _ _ (by decide) c208300
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d209486 C

def b212709 : ℕ := 1647094202231889833007017701353847970946029776117386069191978687392885
def s212709 : ℕ := 3292674255511708630619209482471874879747811615676893785690125914603520
def q212709 : List (ℕ × ℕ) := [(524287,262144),(284407,262144),(262111,131072),(131071,65536),(6121,4096),(5503,4096),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c212709 : search 17 [] 100000 720897 524288 3 [] q212709 s212709 b212709 (genZ 720897 q212709 s212709 8 1 1048576 []) = true := by
  decide +kernel

theorem d212709 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q212709 s212709 b212709 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c212709
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b211467 : ℕ := 3141588866845620496039416772404900314037978771393122601155433355
def s211467 : ℕ := 6280277739547173749197405781692266234870551329950130053882839040
def q211467 : List (ℕ × ℕ) := [(284407,262144),(262111,131072),(131071,65536),(6121,4096),(5503,4096),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c211467 : search 17 [(b212709,720897,s212709,524288,3,[],q212709)] 100000 360449 262144 3 [] q211467 s211467 b211467 (genZ 360449 q211467 s211467 8 1 524288 []) = true := by
  decide +kernel

theorem d211467 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q211467 s211467 b211467 → False := by
  apply chunk_sound C [(b212709,720897,s212709,524288,3,[],q212709)] _ 100000 _ _ _ _ _ _ _ (by decide) c211467
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d212709 C

def b206965 : ℕ := 42142842062476843401145669222108024223914643697684115
def s206965 : ℕ := 84246164523041014721659552657584270847168651450122240
def q206965 : List (ℕ × ℕ) := [(131071,65536),(8191,4096),(6121,4096),(5503,4096),(487,256),(223,128),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c206965 : search 17 [(b206972,720897,s206972,524288,3,[],q206972),(b208300,720897,s208300,524288,3,[],q208300),(b211467,360449,s211467,262144,3,[],q211467)] 100000 180225 131072 3 [] q206965 s206965 b206965 (genZ 180225 q206965 s206965 8 1 262144 []) = true := by
  decide +kernel

theorem d206965 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q206965 s206965 b206965 → False := by
  apply chunk_sound C [(b206972,720897,s206972,524288,3,[],q206972),(b208300,720897,s208300,524288,3,[],q208300),(b211467,360449,s211467,262144,3,[],q211467)] _ 100000 _ _ _ _ _ _ _ (by decide) c206965
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d206972 C
  · exact d208300 C
  · exact d211467 C

def b200831 : ℕ := 321526821817769326556947526318621390116155699565
def s200831 : ℕ := 642747226890876882336880131970094839837407313920
def q200831 : List (ℕ × ℕ) := [(8191,4096),(6121,4096),(5503,4096),(487,256),(223,128),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c200831 : search 17 [(b201612,720897,s201612,524288,3,[],q201612),(b205566,180225,s205566,131072,3,[],q205566),(b206965,180225,s206965,131072,3,[],q206965)] 100000 90113 65536 3 [] q200831 s200831 b200831 (genZ 90113 q200831 s200831 8 1 131072 []) = true := by
  decide +kernel

theorem d200831 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q200831 s200831 b200831 → False := by
  apply chunk_sound C [(b201612,720897,s201612,524288,3,[],q201612),(b205566,180225,s205566,131072,3,[],q205566),(b206965,180225,s206965,131072,3,[],q206965)] _ 100000 _ _ _ _ _ _ _ (by decide) c200831
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d201612 C
  · exact d205566 C
  · exact d206965 C

def b218757 : ℕ := 39253671324352255714436274730633791980973715
def s218757 : ℕ := 78460354845077744425888687984630717753589760
def q218757 : List (ℕ × ℕ) := [(6121,4096),(5503,4096),(487,256),(223,128),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c218757 : search 17 [] 100000 11265 8192 2 [] q218757 s218757 b218757 (genZ 11265 q218757 s218757 8 1 16384 []) = true := by
  decide +kernel

theorem d218757 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 11265 8192 2 [] q218757 s218757 b218757 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c218757
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b222711 : ℕ := 770171333811039541076110216620628124363986361399250062639919211894320424315
def s222711 : ℕ := 1539638010976196747483307776631880183692272497674292324584767403245866844160
def q222711 : List (ℕ × ℕ) := [(1397761,1048576),(1048447,524288),(524287,262144),(131071,65536),(15583,8192),(9343,8192),(3061,2048),(223,128)]
set_option maxHeartbeats 0 in
theorem c222711 : search 17 [] 100000 1441793 1048576 3 [] q222711 s222711 b222711 (genZ 1441793 q222711 s222711 8 1 2097152 []) = true := by
  decide +kernel

theorem d222711 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 1441793 1048576 3 [] q222711 s222711 b222711 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c222711
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b223935 : ℕ := 551003593469154985062618156194534061519806577375710198410113897793915
def s223935 : ℕ := 1101502266463243919553763642617183886593191471562606741766314582343680
def q223935 : List (ℕ × ℕ) := [(1048447,524288),(524287,262144),(131071,65536),(15583,8192),(9343,8192),(5503,4096),(3061,2048),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c223935 : search 17 [] 100000 1441793 1048576 3 [] q223935 s223935 b223935 (genZ 1441793 q223935 s223935 8 1 2097152 []) = true := by
  decide +kernel

theorem d223935 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 1441793 1048576 3 [] q223935 s223935 b223935 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c223935
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b221484 : ℕ := 525542629688629930804912557520345865379753652188150853987005445
def s221484 : ℕ := 1050602668385312308816234703692680883165585199802571745824604160
def q221484 : List (ℕ × ℕ) := [(524287,262144),(131071,65536),(15583,8192),(8191,4096),(9343,8192),(5503,4096),(3061,2048),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c221484 : search 17 [(b222711,1441793,s222711,1048576,3,[],q222711),(b223935,1441793,s223935,1048576,3,[],q223935)] 100000 720897 524288 3 [] q221484 s221484 b221484 (genZ 720897 q221484 s221484 8 1 1048576 []) = true := by
  decide +kernel

theorem d221484 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q221484 s221484 b221484 → False := by
  apply chunk_sound C [(b222711,1441793,s222711,1048576,3,[],q222711),(b223935,1441793,s223935,1048576,3,[],q223935)] _ 100000 _ _ _ _ _ _ _ (by decide) c221484
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d222711 C
  · exact d223935 C

def b220950 : ℕ := 490773582134196833527456418623571254346551658395
def s220950 : ℕ := 981024189491727146121497542164091176648274083840
def q220950 : List (ℕ × ℕ) := [(8191,4096),(9343,8192),(5503,4096),(3061,2048),(487,256),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c220950 : search 17 [(b221484,720897,s221484,524288,3,[],q221484)] 100000 11265 8192 2 [] q220950 s220950 b220950 (genZ 11265 q220950 s220950 8 1 16384 []) = true := by
  decide +kernel

theorem d220950 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 11265 8192 2 [] q220950 s220950 b220950 → False := by
  apply chunk_sound C [(b221484,720897,s221484,524288,3,[],q221484)] _ 100000 _ _ _ _ _ _ _ (by decide) c220950
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d221484 C

def b199956 : ℕ := 6412950714646668144818865337466719813915
def s199956 : ℕ := 12816131140979703434480347596313413550080
def q199956 : List (ℕ × ℕ) := [(5503,4096),(3061,2048),(487,256),(223,128),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c199956 : search 17 [(b200831,90113,s200831,65536,3,[],q200831),(b218757,11265,s218757,8192,2,[],q218757),(b220950,11265,s220950,8192,2,[],q220950)] 100000 5633 4096 2 [] q199956 s199956 b199956 (genZ 5633 q199956 s199956 8 1 8192 []) = true := by
  decide +kernel

theorem d199956 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5633 4096 2 [] q199956 s199956 b199956 → False := by
  apply chunk_sound C [(b200831,90113,s200831,65536,3,[],q200831),(b218757,11265,s218757,8192,2,[],q218757),(b220950,11265,s220950,8192,2,[],q220950)] _ 100000 _ _ _ _ _ _ _ (by decide) c199956
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d200831 C
  · exact d218757 C
  · exact d220950 C

def b232540 : ℕ := 754429911646664059730679220839191658429901932574621130840138755058059691005
def s232540 : ℕ := 1508170017099254686447051815895219211848769418024081926921572721327509340160
def q232540 : List (ℕ × ℕ) := [(4194271,2097152),(524287,262144),(391711,262144),(8191,4096),(9343,8192),(487,256),(223,128),(127,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c232540 : search 17 [] 100000 11534337 8388608 4 [] q232540 s232540 b232540 (genZ 11534337 q232540 s232540 8 1 16777216 []) = true := by
  decide +kernel

theorem d232540 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 11534337 8388608 4 [] q232540 s232540 b232540 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c232540
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b234151 : ℕ := 343078357392115290271127809633791816509613665637204846201321565
def s234151 : ℕ := 685841552518069446451617266171362233892969781163165850596802560
def q234151 : List (ℕ × ℕ) := [(391711,262144),(131071,65536),(8191,4096),(9343,8192),(487,256),(223,128),(127,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c234151 : search 17 [] 100000 720897 524288 3 [] q234151 s234151 b234151 (genZ 720897 q234151 s234151 8 1 1048576 []) = true := by
  decide +kernel

theorem d234151 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q234151 s234151 b234151 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c234151
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b235586 : ℕ := 705668806011412263746682739101234383939706600640068079904195562515048144856722185
def s235586 : ℕ := 1410692488808759823757163351934773759394344145027889995982116545839183593461514240
def q235586 : List (ℕ × ℕ) := [(2096893,1048576),(524287,262144),(699007,524288),(131071,65536),(12241,8192),(9343,8192),(487,256),(223,128)]
set_option maxHeartbeats 0 in
theorem c235586 : search 17 [] 100000 11534337 8388608 4 [] q235586 s235586 b235586 (genZ 11534337 q235586 s235586 8 1 16777216 []) = true := by
  decide +kernel

theorem d235586 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 11534337 8388608 4 [] q235586 s235586 b235586 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c235586
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b237749 : ℕ := 504826094925300109375867809403868142611136785806442972098728534900110203255
def s237749 : ℕ := 1009189714683361694861765604597176423871307454393267280300568900895904890880
def q237749 : List (ℕ × ℕ) := [(1048447,524288),(1048573,524288),(131071,65536),(12241,8192),(9343,8192),(487,256),(223,128),(127,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c237749 : search 17 [] 100000 1441793 1048576 3 [] q237749 s237749 b237749 (genZ 1441793 q237749 s237749 8 1 2097152 []) = true := by
  decide +kernel

theorem d237749 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 1441793 1048576 3 [] q237749 s237749 b237749 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c237749
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b239384 : ℕ := 386836446097881465556696250287371352288892212545163292162216728455371107195
def s239384 : ℕ := 773318733221166799003254839203167408526005600930484136729450196869327093760
def q239384 : List (ℕ × ℕ) := [(803497,524288),(1048447,524288),(524287,262144),(131071,65536),(12241,8192),(487,256),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c239384 : search 17 [] 100000 1441793 1048576 3 [] q239384 s239384 b239384 (genZ 1441793 q239384 s239384 8 1 2097152 []) = true := by
  decide +kernel

theorem d239384 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 1441793 1048576 3 [] q239384 s239384 b239384 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c239384
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b231750 : ℕ := 875845604009372446194076269580869101224151646589462246915
def s231750 : ℕ := 1750882159642976080517362925239365232346646978298254458880
def q231750 : List (ℕ × ℕ) := [(131071,65536),(12241,8192),(8191,4096),(9343,8192),(487,256),(223,128),(127,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c231750 : search 17 [(b232540,11534337,s232540,8388608,4,[],q232540),(b234151,720897,s234151,524288,3,[],q234151),(b235586,11534337,s235586,8388608,4,[],q235586),(b237749,1441793,s237749,1048576,3,[],q237749),(b239384,1441793,s239384,1048576,3,[],q239384)] 100000 360449 262144 3 [] q231750 s231750 b231750 (genZ 360449 q231750 s231750 8 1 524288 []) = true := by
  decide +kernel

theorem d231750 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q231750 s231750 b231750 → False := by
  apply chunk_sound C [(b232540,11534337,s232540,8388608,4,[],q232540),(b234151,720897,s234151,524288,3,[],q234151),(b235586,11534337,s235586,8388608,4,[],q235586),(b237749,1441793,s237749,1048576,3,[],q237749),(b239384,1441793,s239384,1048576,3,[],q239384)] _ 100000 _ _ _ _ _ _ _ (by decide) c231750
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d232540 C
  · exact d234151 C
  · exact d235586 C
  · exact d237749 C
  · exact d239384 C

def b230260 : ℕ := 875845604009372446194076269580869101224151646589462246915
def s230260 : ℕ := 1750882159642976080517362925239365232346646978298254458880
def q230260 : List (ℕ × ℕ) := [(131071,65536),(12241,8192),(8191,4096),(9343,8192),(487,256),(223,128),(127,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c230260 : search 17 [(b231750,360449,s231750,262144,3,[],q231750)] 100000 180225 131072 3 [] q230260 s230260 b230260 (genZ 180225 q230260 s230260 8 1 262144 []) = true := by
  decide +kernel

theorem d230260 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q230260 s230260 b230260 → False := by
  apply chunk_sound C [(b231750,360449,s231750,262144,3,[],q231750)] _ 100000 _ _ _ _ _ _ _ (by decide) c230260
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d231750 C

def b243806 : ℕ := 1451385440230407219642785664481344841002105437441369864365
def s243806 : ℕ := 2901421408376874470829256149962162835664035163729381294080
def q243806 : List (ℕ × ℕ) := [(217201,131072),(12241,8192),(8191,4096),(9343,8192),(127,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c243806 : search 17 [] 100000 360449 262144 3 [] q243806 s243806 b243806 (genZ 360449 q243806 s243806 8 1 524288 []) = true := by
  decide +kernel

theorem d243806 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q243806 s243806 b243806 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c243806
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b241451 : ℕ := 6682222642761346493076853534198023218134840251386365
def s241451 : ℕ := 13358170773643311161173728372492715700886894060503040
def q241451 : List (ℕ × ℕ) := [(12241,8192),(8191,4096),(9343,8192),(487,256),(223,128),(127,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c241451 : search 17 [(b243806,360449,s243806,262144,3,[],q243806)] 100000 180225 131072 3 [] q241451 s241451 b241451 (genZ 180225 q241451 s241451 8 1 262144 []) = true := by
  decide +kernel

theorem d241451 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q241451 s241451 b241451 → False := by
  apply chunk_sound C [(b243806,360449,s243806,262144,3,[],q243806)] _ 100000 _ _ _ _ _ _ _ (by decide) c241451
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d243806 C

def b229533 : ℕ := 545888623704055754683183852152440423015671942765
def s229533 : ℕ := 1091175524721721218850982549623649379258854277120
def q229533 : List (ℕ × ℕ) := [(8191,4096),(9343,8192),(6121,4096),(487,256),(223,128),(127,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c229533 : search 17 [(b230260,180225,s230260,131072,3,[],q230260),(b241451,180225,s241451,131072,3,[],q241451)] 100000 11265 8192 2 [] q229533 s229533 b229533 (genZ 11265 q229533 s229533 8 1 16384 []) = true := by
  decide +kernel

theorem d229533 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 11265 8192 2 [] q229533 s229533 b229533 → False := by
  apply chunk_sound C [(b230260,180225,s230260,131072,3,[],q230260),(b241451,180225,s241451,131072,3,[],q241451)] _ 100000 _ _ _ _ _ _ _ (by decide) c229533
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d230260 C
  · exact d241451 C

def b249501 : ℕ := 12959400902066060122909054620414937411035511094312136363807486483348158996156956957915
def s249501 : ℕ := 25906951325546098680914549380734013628842617309469779085729806091465178281103201402880
def q249501 : List (ℕ × ℕ) := [(4194271,2097152),(1048573,524288),(149503,131072),(24481,16384),(16381,8192),(487,256),(223,128),(127,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c249501 : search 17 [] 100000 5767169 4194304 3 [] q249501 s249501 b249501 (genZ 5767169 q249501 s249501 8 1 8388608 []) = true := by
  decide +kernel

theorem d249501 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5767169 4194304 3 [] q249501 s249501 b249501 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c249501
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b247813 : ℕ := 286816516635790775490163087648877907598217700452212336855
def s247813 : ℕ := 573360772642728689995244454358704700230869883289432227840
def q247813 : List (ℕ × ℕ) := [(24481,16384),(16381,8192),(487,256),(223,128),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c247813 : search 17 [(b249501,5767169,s249501,4194304,3,[],q249501)] 100000 90113 65536 3 [] q247813 s247813 b247813 (genZ 90113 q247813 s247813 8 1 131072 []) = true := by
  decide +kernel

theorem d247813 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q247813 s247813 b247813 → False := by
  apply chunk_sound C [(b249501,5767169,s249501,4194304,3,[],q249501)] _ 100000 _ _ _ _ _ _ _ (by decide) c247813
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d249501 C

def b247757 : ℕ := 11715882383717608573594342046847674016511486477358455
def s247757 : ℕ := 23419686816548022628675943728400649466173918931845120
def q247757 : List (ℕ × ℕ) := [(12241,8192),(16381,8192),(487,256),(223,128),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c247757 : search 17 [(b247813,90113,s247813,65536,3,[],q247813)] 100000 22529 16384 2 [] q247757 s247757 b247757 (genZ 22529 q247757 s247757 8 1 32768 []) = true := by
  decide +kernel

theorem d247757 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 22529 16384 2 [] q247757 s247757 b247757 → False := by
  apply chunk_sound C [(b247813,90113,s247813,65536,3,[],q247813)] _ 100000 _ _ _ _ _ _ _ (by decide) c247757
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d247813 C

def b256518 : ℕ := 10691778974425735172150578957700389447939016317248789888175492577245
def s256518 : ℕ := 21373700096101342414656960564461631751226817480829283998828949667840
def q256518 : List (ℕ × ℕ) := [(262111,131072),(149503,131072),(24481,16384),(15583,8192),(223,128),(127,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c256518 : search 17 [] 100000 360449 262144 3 [] q256518 s256518 b256518 (genZ 360449 q256518 s256518 8 1 524288 []) = true := by
  decide +kernel

theorem d256518 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q256518 s256518 b256518 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c256518
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b260212 : ℕ := 57633703458747334270656748336992697211952107395537708511946079628415844621138959923305
def s260212 : ℕ := 115214716773622123681510707694295185422774363964996980123732197695456756033770561208320
def q260212 : List (ℕ × ℕ) := [(11184127,8388608),(1048573,524288),(262111,131072),(131071,65536),(24481,16384),(15583,8192),(223,128),(73,64)]
set_option maxHeartbeats 0 in
theorem c260212 : search 17 [] 100000 11534337 8388608 4 [] q260212 s260212 b260212 (genZ 11534337 q260212 s260212 8 1 16777216 []) = true := by
  decide +kernel

theorem d260212 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 11534337 8388608 4 [] q260212 s260212 b260212 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c260212
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b259372 : ℕ := 5153169617865331310227141406476580354635825165034133510102851981957630186168215
def s259372 : ℕ := 10301627160706862768515409309898383264459631002524021553019797135320407280189440
def q259372 : List (ℕ × ℕ) := [(1048573,524288),(262111,131072),(131071,65536),(24481,16384),(15583,8192),(223,128),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c259372 : search 17 [(b260212,11534337,s260212,8388608,4,[],q260212)] 100000 5767169 4194304 3 [] q259372 s259372 b259372 (genZ 5767169 q259372 s259372 8 1 8388608 []) = true := by
  decide +kernel

theorem d259372 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5767169 4194304 3 [] q259372 s259372 b259372 → False := by
  apply chunk_sound C [(b260212,11534337,s260212,8388608,4,[],q260212)] _ 100000 _ _ _ _ _ _ _ (by decide) c259372
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d260212 C

def b262892 : ℕ := 9802494096925441274950996710396449399998639577936756414977193699254390676495965
def s262892 : ℕ := 19596015897588310832413620573604488400904015385445828302218593862942750870077440
def q262892 : List (ℕ × ℕ) := [(1994623,1048576),(524287,262144),(262111,131072),(131071,65536),(24481,16384),(223,128),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c262892 : search 17 [] 100000 2883585 2097152 3 [] q262892 s262892 b262892 (genZ 2883585 q262892 s262892 8 1 4194304 []) = true := by
  decide +kernel

theorem d262892 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 2883585 2097152 3 [] q262892 s262892 b262892 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c262892
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b258389 : ℕ := 9373605626355026552971836916749147143072813306208679019371183103965
def s258389 : ℕ := 18738586385623094719699253097610197699705702996891427067466476421120
def q258389 : List (ℕ × ℕ) := [(262111,131072),(131071,65536),(24481,16384),(15583,8192),(223,128),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c258389 : search 17 [(b259372,5767169,s259372,4194304,3,[],q259372),(b262892,2883585,s262892,2097152,3,[],q262892)] 100000 360449 262144 3 [] q258389 s258389 b258389 (genZ 360449 q258389 s258389 8 1 524288 []) = true := by
  decide +kernel

theorem d258389 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q258389 s258389 b258389 → False := by
  apply chunk_sound C [(b259372,5767169,s259372,4194304,3,[],q259372),(b262892,2883585,s262892,2097152,3,[],q262892)] _ 100000 _ _ _ _ _ _ _ (by decide) c258389
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d259372 C
  · exact d262892 C

def b265410 : ℕ := 6031965966132177665540833688097055618806907033817654972825381015506063439743645
def s265410 : ℕ := 12058409577229950110505949283212054115142694187963809766410453478262082916843520
def q265410 : List (ℕ × ℕ) := [(1048447,524288),(524287,262144),(306847,262144),(131071,65536),(24481,16384),(15583,8192),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c265410 : search 17 [] 100000 1441793 1048576 3 [] q265410 s265410 b265410 (genZ 1441793 q265410 s265410 8 1 2097152 []) = true := by
  decide +kernel

theorem d265410 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 1441793 1048576 3 [] q265410 s265410 b265410 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c265410
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b266932 : ℕ := 35761969647801986765041669051467306381925265655423385586149315
def s266932 : ℕ := 71490761146468283480722947051680952034648177103266645813493760
def q266932 : List (ℕ × ℕ) := [(131071,65536),(24481,16384),(15583,8192),(8191,4096),(223,128),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c266932 : search 17 [] 100000 360449 262144 3 [] q266932 s266932 b266932 (genZ 360449 q266932 s266932 8 1 524288 []) = true := by
  decide +kernel

theorem d266932 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 360449 262144 3 [] q266932 s266932 b266932 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c266932
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b255240 : ℕ := 272844257294153449390343165547430830480619402121166280765
def s255240 : ℕ := 545431222125765102239402367032477966572938362909444014080
def q255240 : List (ℕ × ℕ) := [(24481,16384),(15583,8192),(8191,4096),(223,128),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c255240 : search 17 [(b256518,360449,s256518,262144,3,[],q256518),(b258389,360449,s258389,262144,3,[],q258389),(b265410,1441793,s265410,1048576,3,[],q265410),(b266932,360449,s266932,262144,3,[],q266932)] 100000 90113 65536 3 [] q255240 s255240 b255240 (genZ 90113 q255240 s255240 8 1 131072 []) = true := by
  decide +kernel

theorem d255240 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 90113 65536 3 [] q255240 s255240 b255240 → False := by
  apply chunk_sound C [(b256518,360449,s256518,262144,3,[],q256518),(b258389,360449,s258389,262144,3,[],q258389),(b265410,1441793,s265410,1048576,3,[],q265410),(b266932,360449,s266932,262144,3,[],q266932)] _ 100000 _ _ _ _ _ _ _ (by decide) c255240
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d256518 C
  · exact d258389 C
  · exact d265410 C
  · exact d266932 C

def b270346 : ℕ := 10885079814176934731709101102389918744248000713019119179407749519919085660248253735197124249019833315057929404005
def s270346 : ℕ := 21760209370760052858667796399232693736319690224844487061095123224890966625135616774695849193702945524491128668160
def q270346 : List (ℕ × ℕ) := [(67108351,33554432),(6267367,4194304),(1994623,1048576),(2096893,1048576),(524287,262144),(25111,16384),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c270346 : search 17 [] 100000 92274689 67108864 4 [] q270346 s270346 b270346 (genZ 92274689 q270346 s270346 8 1 134217728 []) = true := by
  decide +kernel

theorem d270346 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 92274689 67108864 4 [] q270346 s270346 b270346 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c270346
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b269616 : ℕ := 7533401968454780007757225001543444813625245727319269151637644457841905605
def s269616 : ℕ := 15059866564722312901446406945787867603877421580117979774160881486617640960
def q269616 : List (ℕ × ℕ) := [(524287,262144),(391711,262144),(131071,65536),(25111,16384),(15583,8192),(8191,4096),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c269616 : search 17 [(b270346,92274689,s270346,67108864,4,[],q270346)] 100000 720897 524288 3 [] q269616 s269616 b269616 (genZ 720897 q269616 s269616 8 1 1048576 []) = true := by
  decide +kernel

theorem d269616 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 720897 524288 3 [] q269616 s269616 b269616 → False := by
  apply chunk_sound C [(b270346,92274689,s270346,67108864,4,[],q270346)] _ 100000 _ _ _ _ _ _ _ (by decide) c269616
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d270346 C

def b268652 : ℕ := 36682276860665646405659954722086333505842299982571652933041765
def s268652 : ℕ := 73330446610167124204228194034875094661142268745087493246812160
def q268652 : List (ℕ × ℕ) := [(131071,65536),(25111,16384),(15583,8192),(12241,8192),(8191,4096),(223,128),(127,64)]
set_option maxHeartbeats 0 in
theorem c268652 : search 17 [(b269616,720897,s269616,524288,3,[],q269616)] 100000 180225 131072 3 [] q268652 s268652 b268652 (genZ 180225 q268652 s268652 8 1 262144 []) = true := by
  decide +kernel

theorem d268652 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 180225 131072 3 [] q268652 s268652 b268652 → False := by
  apply chunk_sound C [(b269616,720897,s269616,524288,3,[],q269616)] _ 100000 _ _ _ _ _ _ _ (by decide) c268652
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d269616 C

def b255097 : ℕ := 11145143470207648763953399189062163738434680042529565
def s255097 : ℕ := 22278867009466755258532896292479289542232593861181440
def q255097 : List (ℕ × ℕ) := [(15583,8192),(12241,8192),(8191,4096),(223,128),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c255097 : search 17 [(b255240,90113,s255240,65536,3,[],q255240),(b268652,180225,s268652,131072,3,[],q268652)] 100000 22529 16384 2 [] q255097 s255097 b255097 (genZ 22529 q255097 s255097 8 1 32768 []) = true := by
  decide +kernel

theorem d255097 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 22529 16384 2 [] q255097 s255097 b255097 → False := by
  apply chunk_sound C [(b255240,90113,s255240,65536,3,[],q255240),(b268652,180225,s268652,131072,3,[],q268652)] _ 100000 _ _ _ _ _ _ _ (by decide) c255097
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d255240 C
  · exact d268652 C

def b246616 : ℕ := 58427552574553757324540709852557039817582355
def s246616 : ℕ := 116778202560115712633880837930613161307668480
def q246616 : List (ℕ × ℕ) := [(8191,4096),(6121,4096),(487,256),(223,128),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c246616 : search 17 [(b247757,22529,s247757,16384,2,[],q247757),(b255097,22529,s255097,16384,2,[],q255097)] 100000 11265 8192 2 [] q246616 s246616 b246616 (genZ 11265 q246616 s246616 8 1 16384 []) = true := by
  decide +kernel

theorem d246616 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 11265 8192 2 [] q246616 s246616 b246616 → False := by
  apply chunk_sound C [(b247757,22529,s247757,16384,2,[],q247757),(b255097,22529,s255097,16384,2,[],q255097)] _ 100000 _ _ _ _ _ _ _ (by decide) c246616
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d247757 C
  · exact d255097 C

def b228337 : ℕ := 1165355390631776875307807620837128805
def s228337 : ℕ := 2328512198579161234462272455725547520
def q228337 : List (ℕ × ℕ) := [(3061,2048),(487,256),(223,128),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c228337 : search 17 [(b229533,11265,s229533,8192,2,[],q229533),(b246616,11265,s246616,8192,2,[],q246616)] 100000 5633 4096 2 [] q228337 s228337 b228337 (genZ 5633 q228337 s228337 8 1 8192 []) = true := by
  decide +kernel

theorem d228337 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 5633 4096 2 [] q228337 s228337 b228337 → False := by
  apply chunk_sound C [(b229533,11265,s229533,8192,2,[],q229533),(b246616,11265,s246616,8192,2,[],q246616)] _ 100000 _ _ _ _ _ _ _ (by decide) c228337
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d229533 C
  · exact d246616 C

def b163778 : ℕ := 248667981530302715950890060355
def s163778 : ℕ := 496380332693345625238174433280
def q163778 : List (ℕ × ℕ) := [(487,256),(383,256),(223,128),(127,64),(73,64),(43,32)]
set_option maxHeartbeats 0 in
theorem c163778 : search 17 [(b163805,180225,s163805,131072,3,[],q163805),(b165746,5633,s165746,4096,2,[],q165746),(b199956,5633,s199956,4096,2,[],q199956),(b228337,5633,s228337,4096,2,[],q228337)] 100000 1409 1024 2 [] q163778 s163778 b163778 (genZ 1409 q163778 s163778 8 1 2048 []) = true := by
  decide +kernel

theorem d163778 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 1409 1024 2 [] q163778 s163778 b163778 → False := by
  apply chunk_sound C [(b163805,180225,s163805,131072,3,[],q163805),(b165746,5633,s165746,4096,2,[],q165746),(b199956,5633,s199956,4096,2,[],q199956),(b228337,5633,s228337,4096,2,[],q228337)] _ 100000 _ _ _ _ _ _ _ (by decide) c163778
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d163805 C
  · exact d165746 C
  · exact d199956 C
  · exact d228337 C

def b163774 : ℕ := 1333190265601743052797755
def s163774 : ℕ := 2648887533583854301347840
def q163774 : List (ℕ × ℕ) := [(223,128),(127,64),(73,64),(61,32),(43,32)]
set_option maxHeartbeats 0 in
theorem c163774 : search 17 [(b163778,1409,s163778,1024,2,[],q163778)] 100000 353 256 2 [547] q163774 s163774 b163774 (genZ 353 q163774 s163774 8 1 512 []) = true := by
  decide +kernel

theorem d163774 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 353 256 2 [547] q163774 s163774 b163774 → False := by
  apply chunk_sound C [(b163778,1409,s163778,1024,2,[],q163778)] _ 100000 _ _ _ _ _ _ _ (by decide) c163774
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d163778 C

def b3629 : ℕ := 10571359809299135
def s3629 : ℕ := 20136413563453440
def q3629 : List (ℕ × ℕ) := [(31,16),(37,32),(43,32),(7,4)]
set_option maxHeartbeats 0 in
theorem c3629 : search 17 [(b4731,353,s4731,256,2,[547],q4731),(b39926,705,s39926,512,2,[],q39926),(b103625,353,s103625,256,2,[547],q103625),(b111067,1409,s111067,1024,2,[],q111067),(b163774,353,s163774,256,2,[547],q163774)] 100000 45 32 1 [137,547] q3629 s3629 b3629 (genZ 45 q3629 s3629 8 1 64 []) = true := by
  decide +kernel

theorem d3629 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 45 32 1 [137,547] q3629 s3629 b3629 → False := by
  apply chunk_sound C [(b4731,353,s4731,256,2,[547],q4731),(b39926,705,s39926,512,2,[],q39926),(b103625,353,s103625,256,2,[547],q103625),(b111067,1409,s111067,1024,2,[],q111067),(b163774,353,s163774,256,2,[547],q163774)] _ 100000 _ _ _ _ _ _ _ (by decide) c3629
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d4731 C
  · exact d39926 C
  · exact d103625 C
  · exact d111067 C
  · exact d163774 C

def b1 : ℕ := 214337904935
def s1 : ℕ := 376353423360
def q1 : List (ℕ × ℕ) := [(7,4),(11,8),(19,16)]
set_option maxHeartbeats 0 in
theorem c1 : search 17 [(b10,89,s10,64,1,[137,547],q10),(b3629,45,s3629,32,1,[137,547],q3629)] 100000 23 16 1 [23,137,547] q1 s1 b1 (genZ 23 q1 s1 8 1 32 []) = true := by
  decide +kernel

theorem d1 {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m) :
    ∀ X, Inv 17 P X 23 16 1 [23,137,547] q1 s1 b1 → False := by
  apply chunk_sound C [(b10,89,s10,64,1,[137,547],q10),(b3629,45,s3629,32,1,[137,547],q3629)] _ 100000 _ _ _ _ _ _ _ (by decide) c1
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d10 C
  · exact d3629 C

theorem root {m : ℕ} {P : Finset ℕ} (C : Ctx 17 P m)
  (xp : ∀ u ∈ ([5,7,11,17,19,23,137,547] : List ℕ),u ∈ P)
  (small : ∀ u ∈ P,u<23 → u ∈ ([5,7,11,17,19,23,137,547] : List ℕ)) : False :=
  d1 C [5,7,11,17,19,23,137,547] (inv_root C (N:=23) (fu:=1) xp (by decide) small (by decide) (by decide))

end X1C4P17M1

namespace X1C4P257M0
open X1Guarded
def b1 : ℕ := 139332246319805
def s1 : ℕ := 237353558999040
def q1 : List (ℕ × ℕ) := [(7,4),(19,16)]
set_option maxHeartbeats 0 in
theorem c1 : search 257 [] 100000 23 16 1 [23,43,137,257,547] q1 s1 b1 (genZ 23 q1 s1 8 1 32 []) = true := by
  decide +kernel

theorem d1 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 23 16 1 [23,43,137,257,547] q1 s1 b1 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c1
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

theorem root {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m)
  (xp : ∀ u ∈ ([5,7,11,19,23,43,137,257,547] : List ℕ),u ∈ P)
  (small : ∀ u ∈ P,u<23 → u ∈ ([5,7,11,19,23,43,137,257,547] : List ℕ)) : False :=
  d1 C [5,7,11,19,23,43,137,257,547] (inv_root C (N:=23) (fu:=1) xp (by decide) small (by decide) (by decide))

end X1C4P257M0

namespace X1C4P257M1
open X1Guarded
def b1298 : ℕ := 11166351749530503951812417593628730674696995
def s1298 : ℕ := 22322449450391732288649562091300219560919040
def q1298 : List (ℕ × ℕ) := [(524287,262144),(15583,8192),(8191,4096),(223,128),(127,64),(73,64),(17,16)]
set_option maxHeartbeats 0 in
theorem c1298 : search 257 [] 100000 720897 524288 3 [] q1298 s1298 b1298 (genZ 720897 q1298 s1298 8 1 1048576 []) = true := by
  decide +kernel

theorem d1298 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 720897 524288 3 [] q1298 s1298 b1298 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c1298
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b3232 : ℕ := 870594979903778272254728911901880630749896075495
def s3232 : ℕ := 1740389274895153095116778345385942045671617986560
def q3232 : List (ℕ × ℕ) := [(262111,131072),(131071,65536),(18541,16384),(487,256),(223,128),(17,16)]
set_option maxHeartbeats 0 in
theorem c3232 : search 257 [] 100000 360449 262144 3 [] q3232 s3232 b3232 (genZ 360449 q3232 s3232 8 1 524288 []) = true := by
  decide +kernel

theorem d3232 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 360449 262144 3 [] q3232 s3232 b3232 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c3232
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b5021 : ℕ := 721427564009448456997223979130980290333134349545
def s5021 : ℕ := 1442192769830366570647488440721971463359047925760
def q5021 : List (ℕ × ℕ) := [(217201,131072),(131071,65536),(18541,16384),(8191,4096),(17,16)]
set_option maxHeartbeats 0 in
theorem c5021 : search 257 [] 100000 360449 262144 3 [] q5021 s5021 b5021 (genZ 360449 q5021 s5021 8 1 524288 []) = true := by
  decide +kernel

theorem d5021 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 360449 262144 3 [] q5021 s5021 b5021 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c5021
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b3226 : ℕ := 25341032060064619928534695813082277895
def s3226 : ℕ := 50658178244915280265746931801695191040
def q3226 : List (ℕ × ℕ) := [(18541,16384),(8191,4096),(487,256),(223,128),(17,16)]
set_option maxHeartbeats 0 in
theorem c3226 : search 257 [(b3232,360449,s3232,262144,3,[],q3232),(b5021,360449,s5021,262144,3,[],q5021)] 100000 90113 65536 3 [] q3226 s3226 b3226 (genZ 90113 q3226 s3226 8 1 131072 []) = true := by
  decide +kernel

theorem d3226 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 90113 65536 3 [] q3226 s3226 b3226 → False := by
  apply chunk_sound C [(b3232,360449,s3232,262144,3,[],q3232),(b5021,360449,s5021,262144,3,[],q5021)] _ 100000 _ _ _ _ _ _ _ (by decide) c3226
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d3232 C
  · exact d5021 C

def b202 : ℕ := 1366756488866006144681230560006595
def s202 : ℕ := 2732077351144174321310912080773120
def q202 : List (ℕ × ℕ) := [(8191,4096),(487,256),(223,128),(127,64),(73,64),(17,16)]
set_option maxHeartbeats 0 in
theorem c202 : search 257 [(b1298,720897,s1298,524288,3,[],q1298),(b3226,90113,s3226,65536,3,[],q3226)] 100000 11265 8192 2 [] q202 s202 b202 (genZ 11265 q202 s202 8 1 16384 []) = true := by
  decide +kernel

theorem d202 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 11265 8192 2 [] q202 s202 b202 → False := by
  apply chunk_sound C [(b1298,720897,s1298,524288,3,[],q1298),(b3226,90113,s3226,65536,3,[],q3226)] _ 100000 _ _ _ _ _ _ _ (by decide) c202
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d1298 C
  · exact d3226 C

def b10204 : ℕ := 12995509217129373681558809236920091066642883975155
def s10204 : ℕ := 25978823767259767510504852813620868097881543802880
def q10204 : List (ℕ × ℕ) := [(131071,65536),(8191,4096),(9343,8192),(1951,1024),(1783,1024),(1087,1024),(127,64)]
set_option maxHeartbeats 0 in
theorem c10204 : search 257 [] 100000 180225 131072 3 [] q10204 s10204 b10204 (genZ 180225 q10204 s10204 8 1 262144 []) = true := by
  decide +kernel

theorem d10204 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 180225 131072 3 [] q10204 s10204 b10204 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c10204
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b12855 : ℕ := 10612075714004166793038627673358823947635
def s12855 : ℕ := 21211761127808132817079639445935918940160
def q12855 : List (ℕ × ℕ) := [(8191,4096),(1951,1024),(1783,1024),(1087,1024),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c12855 : search 257 [] 100000 11265 8192 2 [] q12855 s12855 b12855 (genZ 11265 q12855 s12855 8 1 16384 []) = true := by
  decide +kernel

theorem d12855 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 11265 8192 2 [] q12855 s12855 b12855 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c12855
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b16374 : ℕ := 30859581247960904491360425768399379637545
def s16374 : ℕ := 61689486988024189571626741848846851112960
def q16374 : List (ℕ × ℕ) := [(16381,8192),(1021,512),(541,512),(127,64),(61,32)]
set_option maxHeartbeats 0 in
theorem c16374 : search 257 [] 100000 45057 32768 3 [] q16374 s16374 b16374 (genZ 45057 q16374 s16374 8 1 65536 []) = true := by
  decide +kernel

theorem d16374 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 45057 32768 3 [] q16374 s16374 b16374 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c16374
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b16367 : ℕ := 1883864309136249587409830032867308445
def s16367 : ℕ := 3765687155904296763009812101626593280
def q16367 : List (ℕ × ℕ) := [(8191,4096),(1021,512),(541,512),(127,64),(61,32)]
set_option maxHeartbeats 0 in
theorem c16367 : search 257 [(b16374,45057,s16374,32768,3,[],q16374)] 100000 11265 8192 2 [] q16367 s16367 b16367 (genZ 11265 q16367 s16367 8 1 16384 []) = true := by
  decide +kernel

theorem d16367 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 11265 8192 2 [] q16367 s16367 b16367 → False := by
  apply chunk_sound C [(b16374,45057,s16374,32768,3,[],q16374)] _ 100000 _ _ _ _ _ _ _ (by decide) c16367
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d16374 C

def b20362 : ℕ := 1599692440816704166867396021788276007890116709985
def s20362 : ℕ := 3197902384465112695640952594479486781718202941440
def q20362 : List (ℕ × ℕ) := [(28663,16384),(8191,4096),(4327,4096),(1951,1024),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c20362 : search 257 [] 100000 180225 131072 3 [] q20362 s20362 b20362 (genZ 180225 q20362 s20362 8 1 262144 []) = true := by
  decide +kernel

theorem d20362 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 180225 131072 3 [] q20362 s20362 b20362 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c20362
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b20227 : ℕ := 6813620219079749760990370966970729435545
def s20227 : ℕ := 13618788145972350408338280456523748474880
def q20227 : List (ℕ × ℕ) := [(3583,2048),(4327,4096),(1951,1024),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c20227 : search 257 [(b20362,180225,s20362,131072,3,[],q20362)] 100000 5633 4096 2 [] q20227 s20227 b20227 (genZ 5633 q20227 s20227 8 1 8192 []) = true := by
  decide +kernel

theorem d20227 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 5633 4096 2 [] q20227 s20227 b20227 → False := by
  apply chunk_sound C [(b20362,180225,s20362,131072,3,[],q20362)] _ 100000 _ _ _ _ _ _ _ (by decide) c20227
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d20362 C

def b23678 : ℕ := 1574675345292292526228419451576318335
def s23678 : ℕ := 3146670089180302774569842989030440960
def q23678 : List (ℕ × ℕ) := [(3583,2048),(1951,1024),(541,512),(127,64),(73,64)]
set_option maxHeartbeats 0 in
theorem c23678 : search 257 [] 100000 5633 4096 2 [] q23678 s23678 b23678 (genZ 5633 q23678 s23678 8 1 8192 []) = true := by
  decide +kernel

theorem d23678 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 5633 4096 2 [] q23678 s23678 b23678 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c23678
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b19730 : ℕ := 225261488850875550374121238495
def s19730 : ℕ := 449783373677567246529692958720
def q19730 : List (ℕ × ℕ) := [(541,512),(127,64),(73,64),(61,32),(7,4)]
set_option maxHeartbeats 0 in
theorem c19730 : search 257 [(b20227,5633,s20227,4096,2,[],q20227),(b23678,5633,s23678,4096,2,[],q23678)] 100000 1409 1024 2 [] q19730 s19730 b19730 (genZ 1409 q19730 s19730 8 1 2048 []) = true := by
  decide +kernel

theorem d19730 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 1409 1024 2 [] q19730 s19730 b19730 → False := by
  apply chunk_sound C [(b20227,5633,s20227,4096,2,[],q20227),(b23678,5633,s23678,4096,2,[],q23678)] _ 100000 _ _ _ _ _ _ _ (by decide) c19730
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d20227 C
  · exact d23678 C

def b15525 : ℕ := 416379831517330037660113195
def s15525 : ℕ := 829858623021341783265116160
def q15525 : List (ℕ × ℕ) := [(271,256),(127,64),(73,64),(61,32),(7,4)]
set_option maxHeartbeats 0 in
theorem c15525 : search 257 [(b16367,11265,s16367,8192,2,[],q16367),(b19730,1409,s19730,1024,2,[],q19730)] 100000 353 256 2 [547] q15525 s15525 b15525 (genZ 353 q15525 s15525 8 1 512 []) = true := by
  decide +kernel

theorem d15525 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 353 256 2 [547] q15525 s15525 b15525 → False := by
  apply chunk_sound C [(b16367,11265,s16367,8192,2,[],q16367),(b19730,1409,s19730,1024,2,[],q19730)] _ 100000 _ _ _ _ _ _ _ (by decide) c15525
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d16367 C
  · exact d19730 C

def b26524 : ℕ := 314468536758854981179788265
def s26524 : ℕ := 628001120124258646795223040
def q26524 : List (ℕ × ℕ) := [(223,128),(127,64),(67,64),(61,32),(37,32)]
set_option maxHeartbeats 0 in
theorem c26524 : search 257 [] 100000 1409 1024 2 [] q26524 s26524 b26524 (genZ 1409 q26524 s26524 8 1 2048 []) = true := by
  decide +kernel

theorem d26524 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 1409 1024 2 [] q26524 s26524 b26524 → False := by
  apply chunk_sound C [] _ 100000 _ _ _ _ _ _ _ (by decide) c26524
  intro Pi N S PN fu F OQ h
  exact False.elim (List.not_mem_nil h)

def b4 : ℕ := 2716839470989877695
def s4 : ℕ := 5195194699370987520
def q4 : List (ℕ × ℕ) := [(31,16),(37,32),(7,4),(17,16)]
set_option maxHeartbeats 0 in
theorem c4 : search 257 [(b202,11265,s202,8192,2,[],q202),(b10204,180225,s10204,131072,3,[],q10204),(b12855,11265,s12855,8192,2,[],q12855),(b15525,353,s15525,256,2,[547],q15525),(b26524,1409,s26524,1024,2,[],q26524)] 100000 45 32 1 [137,257,547] q4 s4 b4 (genZ 45 q4 s4 8 1 64 []) = true := by
  decide +kernel

theorem d4 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 45 32 1 [137,257,547] q4 s4 b4 → False := by
  apply chunk_sound C [(b202,11265,s202,8192,2,[],q202),(b10204,180225,s10204,131072,3,[],q10204),(b12855,11265,s12855,8192,2,[],q12855),(b15525,353,s15525,256,2,[547],q15525),(b26524,1409,s26524,1024,2,[],q26524)] _ 100000 _ _ _ _ _ _ _ (by decide) c4
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d202 C
  · exact d10204 C
  · exact d12855 C
  · exact d15525 C
  · exact d26524 C

def b1 : ℕ := 2368648187436685
def s1 : ℕ := 4272364061982720
def q1 : List (ℕ × ℕ) := [(7,4),(17,16),(19,16)]
set_option maxHeartbeats 0 in
theorem c1 : search 257 [(b4,45,s4,32,1,[137,257,547],q4)] 100000 23 16 1 [23,43,137,257,547] q1 s1 b1 (genZ 23 q1 s1 8 1 32 []) = true := by
  decide +kernel

theorem d1 {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m) :
    ∀ X, Inv 257 P X 23 16 1 [23,43,137,257,547] q1 s1 b1 → False := by
  apply chunk_sound C [(b4,45,s4,32,1,[137,257,547],q4)] _ 100000 _ _ _ _ _ _ _ (by decide) c1
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact d4 C

theorem root {m : ℕ} {P : Finset ℕ} (C : Ctx 257 P m)
  (xp : ∀ u ∈ ([5,7,11,17,19,23,43,137,257,547] : List ℕ),u ∈ P)
  (small : ∀ u ∈ P,u<23 → u ∈ ([5,7,11,17,19,23,43,137,257,547] : List ℕ)) : False :=
  d1 C [5,7,11,17,19,23,43,137,257,547] (inv_root C (N:=23) (fu:=1) xp (by decide) small (by decide) (by decide))

end X1C4P257M1

namespace X1Endpoint


def squares (q x : ℕ) : ℕ → ℕ
  | 0 => x % q
  | s+1 => let r := squares q x s; r*r % q

theorem squares_eq (q x s : ℕ) : squares q x s = x^(2^s) % q := by
  induction s with
  | zero => simp [squares]
  | succ s ih =>
    simp only [squares, ih, ← Nat.mul_mod, pow_succ 2, pow_mul, sq]

def avoids (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f+1, k, r => (r+1 != q) && (k%2 != 0 || avoids q f (k/2) (r*r%q))

theorem avoids_sound (q f k r s : ℕ) (hr : r < q) (hs : s < f) (hk : 2^s ∣ k)
    (ok : avoids q f k r = true) : squares q r s + 1 ≠ q := by
  induction f generalizing k r s with
  | zero => omega
  | succ f ih =>
    simp only [avoids, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true] at ok
    cases s with
    | zero => simpa [squares, Nat.mod_eq_of_lt hr] using ok.1
    | succ s =>
      rw [pow_succ, Nat.mul_comm] at hk
      obtain ⟨j,hj⟩ := hk
      have he : k % 2 = 0 := by rw [hj, Nat.mul_assoc]; omega
      have hd : 2^s ∣ k/2 := by
        use j
        rw [hj, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      have ht := ih (k/2) (r*r%q) s (Nat.mod_lt _ (by omega)) (by omega) hd
        (ok.2.resolve_left (by simpa using he))
      rw [squares_eq] at ht ⊢
      rw [← Nat.pow_mod, ← sq, ← pow_mul, ← pow_succ'] at ht
      exact ht

def fermatRow (i : ℕ) : Bool :=
  let k := 3*i+2
  let q := 2097152*k+1
  q == 167772161 || avoids q 19 k (squares q 2 20)

def rows (start len : ℕ) : Bool :=
  (List.range' start len).all fermatRow

theorem rows_sound {start len i : ℕ} (ok : rows start len = true)
    (lo : start ≤ i) (hi : i < start+len) : fermatRow i = true := by
  apply List.all_eq_true.mp ok
  simpa [List.mem_range'_1] using And.intro lo hi


theorem windowFerm0 : rows 0 512 = true := by decide +kernel
theorem windowFerm1 : rows 512 512 = true := by decide +kernel
theorem windowFerm2 : rows 1024 512 = true := by decide +kernel
theorem windowFerm3 : rows 1536 512 = true := by decide +kernel
theorem windowFerm4 : rows 2048 512 = true := by decide +kernel
theorem windowFerm5 : rows 2560 512 = true := by decide +kernel
theorem classification (i : ℕ) (hi : i < 2730) : fermatRow i = true := by
  by_cases h0 : i < 512
  · exact rows_sound windowFerm0 (by omega) (by omega)
  by_cases h1 : i < 1024
  · exact rows_sound windowFerm1 (by omega) (by omega)
  by_cases h2 : i < 1536
  · exact rows_sound windowFerm2 (by omega) (by omega)
  by_cases h3 : i < 2048
  · exact rows_sound windowFerm3 (by omega) (by omega)
  by_cases h4 : i < 2560
  · exact rows_sound windowFerm4 (by omega) (by omega)
  exact rows_sound windowFerm5 (by omega) (by omega)



set_option maxHeartbeats 2000000 in
theorem classify_small_fermat
    (allRows : ∀ i < 2730, fermatRow i = true) {q t : ℕ}
    (ht : 20 ≤ t) (hp : q.Prime) (hq : q < 2^34) (hm : q%3 = 2)
    (hd : q ∣ Nat.fermatNumber t) : q = 167772161 := by
  obtain ⟨j,hj⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) hp hd
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
  let k := (2*j)*2^s
  have hqk : q = 2097152*k+1 := by
    rw [hj]
    dsimp [k]
    rw [show 20+s+2 = 22+s by omega, pow_add]
    ring
  have hpos : 0 < k := by have := hp.two_le; omega
  have hks : 2^s ∣ k := dvd_mul_left _ _
  have hs : s < 19 := by
    by_contra! hs
    have h := (Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans (Nat.le_of_dvd hpos hks)
    clear * - h hq hqk
    change 524288 ≤ k at h
    change q < 17179869184 at hq
    omega
  have hkm : k % 3 = 2 := by
    rw [hqk, Nat.add_mod, Nat.mul_mod] at hm
    omega
  let i := k/3
  have hki : k=3*i+2 := by dsimp [i]; omega
  have hi : i < 2730 := by
    clear * - hki hq hqk
    change q < 17179869184 at hq
    omega
  have ok := allRows i hi
  simp only [fermatRow, ← hki, ← hqk, Bool.or_eq_true, beq_iff_eq] at ok
  rcases ok with eq | h
  · exact eq
  exfalso
  have hr : squares q 2 20 < q := by rw [squares_eq]; exact Nat.mod_lt _ hp.pos
  have hx := avoids_sound q 19 k (squares q 2 20) s hr hs hks h
  simp only [squares_eq, ← Nat.pow_mod, ← pow_mul, ← pow_add] at hx
  change q ∣ 2^(2^(20+s))+1 at hd
  have hrem := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod] at hrem
  have hlt := Nat.mod_lt (2^(2^(20+s))) hp.pos
  have ho := hp.two_le
  rw [Nat.mod_eq_of_lt (by omega : 1 < q)] at hrem
  by_cases he : 2^(2^(20+s)) % q + 1 < q
  · rw [Nat.mod_eq_of_lt he] at hrem
    omega
  · omega

-- The Fermat witness argument uses the same mod-3 factor lemma as the merged
-- unitary reduction. The Fermat-number progression is Mathlib's Euler theorem.
theorem high_seed_exists {a : ℕ} (ha : a ≠ 0) (ha20 : 2^20 ∣ a) :
    ∃ t q : ℕ, 20 ≤ t ∧ q.Prime ∧ q%3=2 ∧ q ∣ Nat.fermatNumber t ∧ q ∣ 2^a+1 := by
  obtain ⟨t,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd ha
  have ht : 20 ≤ t := by
    by_contra! hl
    have htp : 2^(t+1) ∣ 2^20 := pow_dvd_pow 2 hl
    have hdiv := htp.trans ha20
    rw [he, pow_succ] at hdiv
    have hu2 := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^t)).mp hdiv
    exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr hu2)
  have hm : Nat.fermatNumber t % 3 = 2 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    change (2^(2^(t+1))+1) % 3 = 2
    rw [pow_succ', pow_mul]
    change 4^(2^t)+1 ≡ 2 [MOD 3]
    simpa using (h4.pow (2^t)).add_right 1
  obtain ⟨q,hp,hd,hm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ hm
  refine ⟨t,q,ht,hp,hm,hd,hd.trans ?_⟩
  simpa [Nat.fermatNumber, he, pow_mul] using hu.nat_add_dvd_pow_add_pow (2^2^t) 1



open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
theorem large_endpoint {a : ℕ} {P : Finset ℕ} (ha : 0 < a) (h20 : 2^20 ∣ a)
    (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^7)*∏ p ∈ P,(p+1) = 2^(a+1)*3^7*∏ p ∈ P,p)
    (known : 13 ∈ P ∨ 19 ∈ P) :
    ∃ q ∈ P, 2^34 ≤ q ∧ q%3 = 2 ∧ (∀ p ∈ P, ¬q ∣ p+1) := by
  obtain ⟨t,q,ht,qp,hm,dv,seed⟩ := high_seed_exists ha.ne' h20
  obtain ⟨cl,mem,unique,free,_⟩ := facts hP (prime_dvd_prime_pow (z:=3) (e:=7) Nat.prime_three) E
  have q2 : q ≠ 2 := by
    rintro rfl
    have hodd := Nat.odd_fermatNumber t
    exact hodd.not_two_dvd_nat dv
  have q3 : q ∉ ({3}:Finset ℕ) := by simpa using (show q≠3 by omega)
  have mq := mem q qp q2 q3 seed
  refine ⟨q,mq,?_,hm,free q qp q2 q3 seed⟩
  by_contra! small
  have e := classify_small_fermat classification ht qp small hm dv
  subst q
  have p1 := cl 27962027 (by norm_num) (by decide) (by decide) _ mq (by decide)
  have p2 := cl 7541 (by norm_num) (by decide) (by decide) _ p1 (by decide)
  have p3 := cl 419 (by norm_num) (by decide) (by decide) _ p2 (by decide)
  rcases known with m | m
  · have bad := unique 7 (by decide) (by decide) (by decide) _ p3 _ m (by decide) (by decide)
    omega
  · have bad := unique 5 (by decide) (by decide) (by decide) _ p3 _ m (by decide) (by decide)
    omega

end X1Endpoint

namespace X1WindowFacts
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

structure Support (P : Finset ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 3 ∉ P
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p+1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ r ∈ P, c ∣ p+1 → c ∣ r+1 → p=r
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c*c ∣ p+1
  hc : ∀ p ∈ P, ¬547 ∣ p+1

theorem support {a : ℕ} {P : Finset ℕ} (pp : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (z : 3 ∉ P) (E : (2^a+1)*(1+3^7)*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^7*(∏ p ∈ P,p)) :
    Support P := by
  obtain ⟨f1,_,f3,_,_,f6,_,f8⟩ := facts pp (prime_dvd_prime_pow (z:=3) (e:=7) Nat.prime_three) E
  exact ⟨pp,z,fun c cp h2 h3 => f1 c cp h2 (by simpa using h3),
    fun c cp h2 h3 => f3 c cp h2 (by simpa using h3),
    fun c cp h2 h3 => f6 c cp h2 (by simpa using h3),
    f8 547 (by norm_num) (by decide) (by decide) (by decide)⟩

theorem erase_support {P : Finset ℕ} (D : Support P) (q : ℕ) (closed : ∀ p ∈ P,¬ q ∣ p+1) :
    Support (P.erase q) := by
  have sub := erase_subset q P
  refine ⟨fun p hp => D.hP p (sub hp),fun h => D.hz (sub h),?_,?_,?_,fun p hp => D.hc p (sub hp)⟩
  · intro c cp h2 h3 p hp dv
    exact mem_erase.mpr ⟨fun e => closed p (sub hp) (e ▸ dv),D.s1 c cp h2 h3 p (sub hp) dv⟩
  · intro c cp h2 h3 p hp r hr
    exact D.s3 c cp h2 h3 p (sub hp) r (sub hr)
  · intro c cp h2 h3 p hp
    exact D.s6 c cp h2 h3 p (sub hp)

def gain (P : Finset ℕ) : ℚ := ∏ p ∈ P,(1+1/(p:ℚ))

theorem gain_pos (P : Finset ℕ) : 0 < gain P :=
  prod_pos fun p _ => by positivity

theorem gain_ratio {P : Finset ℕ} (D : Support P) :
    gain P = (↑(∏ p ∈ P,(p+1)):ℚ)/↑(∏ p ∈ P,p) := by
  have pos (p : ℕ) (hp : p ∈ P) : 0 < (p:ℚ) := by exact_mod_cast (D.hP p hp).1.pos
  unfold gain
  push_cast
  rw [← prod_div_distrib]
  exact prod_congr rfl fun p hp => by have := pos p hp; field_simp

theorem mass_full {a : ℕ} {P : Finset ℕ} (D : Support P)
    (E : (2^a+1)*(1+3^7)*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^7*(∏ p ∈ P,p)) :
    (1+1/(2:ℚ)^a)*(2188/2187)*gain P=2 := by
  have den : (0:ℚ)<↑(∏ p ∈ P,p) := by exact_mod_cast (prod_pos (fun p hp => (D.hP p hp).1.pos) : 0 < ∏ p ∈ P,p)
  have eq := congrArg (Nat.cast : ℕ → ℚ) E
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at eq
  rw [pow_succ (2:ℚ) a] at eq
  rw [gain_ratio D]
  field_simp
  linarith only [eq]

theorem expense {a : ℕ} {P : Finset ℕ} (D : Support P)
    (E : (2^a+1)*(1+3^7)*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^7*(∏ p ∈ P,p)) :
    ¬3^8 ∣ (2^a+1)*∏ p ∈ P,(p+1) := by
  intro hd
  have d : 3^7*3 ∣ (2^a+1)*(1+3^7)*∏ p ∈ P,(p+1) := by
    rw [mul_right_comm]
    exact hd.mul_right _
  rw [E,mul_right_comm,mul_comm (2^(a+1) * _) (3^7)] at d
  have d3 := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 3^7) d
  rcases Nat.prime_three.dvd_mul.mp d3 with h | h
  · have k := Nat.prime_three.dvd_of_dvd_pow h
    exact (by decide : ¬3∣2) k
  · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
    exact D.hz (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (D.hP p hp).1).mp dv) ▸ hp)


end X1WindowFacts

namespace X1Family4
open Finset X1WindowFacts
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow three_dvd_two_pow_add_one five_dvd_two_pow_add_one)
theorem dvd17 {m : ℕ} (hm : m % 8 = 4) : 17 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 16 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

theorem dvd257 {m : ℕ} (hm : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 8 * k := ⟨m / 8, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 256 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h


theorem five_classes {a : ℕ}
    (hd : ∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11,13} : Finset ℕ) → a%(2*d) ≠ d)
    (hf : ∀ d ∈ ({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288} : Finset ℕ),
      a%(2*d) ≠ d) :
    a%2=1 ∨ a%4=2 ∨ a%8=4 ∨ a%16=8 ∨ 1048576 ∣ a := by
  by_cases e2 : a%2=1
  · exact Or.inl e2
  apply Or.inr
  by_cases e4 : a%4=2
  · exact Or.inl e4
  apply Or.inr
  by_cases e8 : a%8=4
  · exact Or.inl e8
  apply Or.inr
  by_cases e16 : a%16=8
  · exact Or.inl e16
  apply Or.inr
  have d4 : 16 ∣ a := by omega
  have d5 : 32 ∣ a := by
    have e := hd 16 (by decide) (by decide) (by decide)
    clear * - d4 e
    omega
  have d6 : 64 ∣ a := by
    have e := hd 32 (by decide) (by decide) (by decide)
    clear * - d5 e
    omega
  have d7 : 128 ∣ a := by
    have e := hd 64 (by decide) (by decide) (by decide)
    clear * - d6 e
    omega
  have d8 : 256 ∣ a := by
    have e := hd 128 (by decide) (by decide) (by decide)
    clear * - d7 e
    omega
  have d9 : 512 ∣ a := by
    have e := hd 256 (by decide) (by decide) (by decide)
    clear * - d8 e
    omega
  have d10 : 1024 ∣ a := by
    have e := hf 512 (by decide)
    clear * - d9 e
    omega
  have d11 : 2048 ∣ a := by
    have e := hf 1024 (by decide)
    clear * - d10 e
    omega
  have d12 : 4096 ∣ a := by
    have e := hf 2048 (by decide)
    clear * - d11 e
    omega
  have d13 : 8192 ∣ a := by
    have e := hf 4096 (by decide)
    clear * - d12 e
    omega
  have d14 : 16384 ∣ a := by
    have e := hf 8192 (by decide)
    clear * - d13 e
    omega
  have d15 : 32768 ∣ a := by
    have e := hf 16384 (by decide)
    clear * - d14 e
    omega
  have d16 : 65536 ∣ a := by
    have e := hf 32768 (by decide)
    clear * - d15 e
    omega
  have d17 : 131072 ∣ a := by
    have e := hf 65536 (by decide)
    clear * - d16 e
    omega
  have d18 : 262144 ∣ a := by
    have e := hf 131072 (by decide)
    clear * - d17 e
    omega
  have d19 : 524288 ∣ a := by
    have e := hf 262144 (by decide)
    clear * - d18 e
    omega
  have d20 : 1048576 ∣ a := by
    have e := hf 524288 (by decide)
    clear * - d19 e
    omega
  exact d20



theorem solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H4 := by
  refine ⟨261,?_⟩
  intro a ha no5 hmod exclusions _ Q prop E
  let G : Finset ℕ := {5,7,11,19,23,137,547}
  let P := G ∪ Q
  have dis : Disjoint G Q := disjoint_left.mpr (by
    intro p hg hq
    apply (prop p hq).2.1
    simp only [G,mem_insert,mem_singleton] at hg ⊢
    clear * - hg
    tauto)
  have gp : ∀ p ∈ G,p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p h
    simp only [G,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have pr (p : ℕ) (h : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    rcases mem_union.mp h with hg | hq
    · exact gp p hg
    · obtain ⟨prime,exc,_⟩ := prop p hq
      simp only [mem_insert,mem_singleton,not_or] at exc
      exact ⟨prime,exc.1,exc.2.1⟩
  have eq : (2^a+1)*(1+3^7)*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^7*(∏ p ∈ P,p) := by
    rw [show P=G∪Q from rfl,prod_union (f:=fun p:ℕ => p+1) dis,prod_union (f:=fun p:ℕ => p) dis]
    have gx : (∏ p ∈ G,(p+1)) = 20908523520 := by decide
    have gy : (∏ p ∈ G,p) = 12608112055 := by decide
    rw [gx,gy]
    nlinarith only [E]
  have D := support (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) (fun h => (pr 3 h).2.2 rfl) eq
  have exp := expense D eq
  have led : ¬3^8∣∏ p ∈ P,(p+1) := fun h => exp (h.mul_left _)
  have mk (mark : ℕ) (cl : ∀ p ∈ P,¬mark∣p+1)
      (res : mark=0 → (¬3^7 ∣ ∏ p ∈ P,(p+1)) ∨ ∃ q ∈ P,2^34 ≤ q ∧ 3∣q+1) :
      X1Guarded.Ctx mark P a :=
    ⟨D.hP,D.hz,eq,D.s1,D.s3,D.s6,D.hc,cl,led,by omega,res⟩
  have m5 : 5 ∈ P := mem_union_left _ (by decide : 5 ∈ G)
  have m7 : 7 ∈ P := mem_union_left _ (by decide : 7 ∈ G)
  have m11 : 11 ∈ P := mem_union_left _ (by decide : 11 ∈ G)
  have m19 : 19 ∈ P := mem_union_left _ (by decide : 19 ∈ G)
  have m23 : 23 ∈ P := mem_union_left _ (by decide : 23 ∈ G)
  have m137 : 137 ∈ P := mem_union_left _ (by decide : 137 ∈ G)
  have m547 : 547 ∈ P := mem_union_left _ (by decide : 547 ∈ G)
  have n13 : 13 ∉ P := by
    intro h
    rcases mem_union.mp h with hg | hq
    · exact (by decide : 13 ∉ G) hg
    · exact (prop 13 hq).2.1 (by decide)
  have small (p : ℕ) (hp : p ∈ P) (lt : p<23) : p ∈ ([5,7,11,19,23,137,547] : List ℕ) ∨ p=17 := by
    have prime := (D.hP p hp).1
    have two := (D.hP p hp).2
    have z := D.hz
    clear * - lt hp prime two z n13
    interval_cases p <;> first | decide | exact False.elim (by contradiction)
  obtain ⟨_,seed,_,free,_⟩ := facts D.hP (prime_dvd_prime_pow (z:=3) (e:=7) Nat.prime_three) eq
  have root0_0 (C : X1Guarded.Ctx 0 P a) (n17 : 17 ∉ P) : False := by
    apply X1C4P0M0.root C
    · intro p h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp lt
      rcases small p hp lt with h | rfl
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
        clear * - h
        tauto
      · exact (n17 hp).elim
  have root0_1 (C : X1Guarded.Ctx 0 P a) (m17 : 17 ∈ P) : False := by
    apply X1C4P0M1.root C
    · intro p h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp lt
      rcases small p hp lt with h | rfl
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
        clear * - h
        tauto
      · decide
  have root17_1 (C : X1Guarded.Ctx 17 P a) (m17 : 17 ∈ P) : False := by
    apply X1C4P17M1.root C
    · intro p h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp lt
      rcases small p hp lt with h | rfl
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
        clear * - h
        tauto
      · decide
  have root257_0 (C : X1Guarded.Ctx 257 P a) (n17 : 17 ∉ P) (m43 : 43 ∈ P) (m257 : 257 ∈ P) : False := by
    apply X1C4P257M0.root C
    · intro p h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp lt
      rcases small p hp lt with h | rfl
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
        clear * - h
        tauto
      · exact (n17 hp).elim
  have root257_1 (C : X1Guarded.Ctx 257 P a) (m17 : 17 ∈ P) (m43 : 43 ∈ P) (m257 : 257 ∈ P) : False := by
    apply X1C4P257M1.root C
    · intro p h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp lt
      rcases small p hp lt with h | rfl
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
        clear * - h
        tauto
      · decide
  have use0 (res : (¬3^7 ∣ ∏ p ∈ P,(p+1)) ∨ ∃ q ∈ P,2^34 ≤ q ∧ 3∣q+1) : False := by
    have C := mk 0 (fun p _ => by simp) (fun _ => res)
    by_cases h : 17 ∈ P
    · exact root0_1 C h
    · exact root0_0 C h
  exfalso
  rcases five_classes hmod exclusions with odd | five | seventeen | big | high
  · refine use0 (Or.inl fun h => exp ?_)
    rw [show (3:ℕ)^8=3*3^7 by decide]
    exact mul_dvd_mul (three_dvd_two_pow_add_one odd) h
  · exact no5 (five_dvd_two_pow_add_one five)
  · have dv := dvd17 seventeen
    exact root17_1 (mk 17 (free 17 (by norm_num) (by decide) (by decide) dv) (fun e => False.elim ((by decide : (17:ℕ) ≠ 0) e)))
      (seed 17 (by norm_num) (by decide) (by decide) dv)
  · have dv := dvd257 big
    have mq := seed 257 (by norm_num) (by decide) (by decide) dv
    have m43 := D.s1 43 (by norm_num) (by decide) (by decide) 257 mq (by decide)
    have C := mk 257 (free 257 (by norm_num) (by decide) (by decide) dv) (fun e => False.elim ((by decide : (257:ℕ) ≠ 0) e))
    by_cases h : 17 ∈ P
    · exact root257_1 C h m43 mq
    · exact root257_0 C h m43 mq
  · obtain ⟨q,hq,lo,rem,_⟩ := X1Endpoint.large_endpoint (by omega : 0<a) high D.hP eq (Or.inr m19)
    exact use0 (Or.inr ⟨q,hq,lo,Nat.dvd_of_mod_eq_zero (by omega)⟩)

end X1Family4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H4 := X1Family4.solution
