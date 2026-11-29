import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2

/-!
We may take the bound 63. The remaining case has a binary exponent at least 64 and
congruent to 4 modulo 8, with 5, 7, and 13 in the prime support.
The factor 17 of the binary term and the factor 547 of 1 + 3^7
cannot occur again in a successor of a simple prime. The initial support
also includes 137 and 23, forced by 547 and 137, respectively.

The window search and its soundness proof are adapted from @aroth01's
proof for the class 2 modulo 4, retargeted in the merged proof of
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R1.H3.
The new certificates run the search with 17 in place of 5. Every chunk
is checked by Lean's kernel. The external enumeration chose where to
split the computation.
-/

namespace OMA.P_Erdos1052_z3_e7_even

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

end OMA.P_Erdos1052_z3_e7_even

namespace OMA.P_Erdos1052_z3_e7_even_with_5_7_13

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.P_Erdos1052_z3_e7_even (dvd17 dvd257)

-- Section 1. The checks, as functions that the kernel evaluates. They are written with the kernel's own
-- arithmetic on numerals (`Nat.mul`, `Nat.beq`, ...) and avoid `Nat.log2`.

/-- The product of the odd primes up to 47. -/
def PRIM : ℕ := 307444891294245705

/-- Compute the low bits of the exponent by squaring and reducing at each bit. -/
def fastPowMod (v b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => Nat.mod 1 v
  | Nat.succ f, e =>
    let x := fastPowMod v b f (Nat.div e 2)
    let square := Nat.mod (Nat.mul x x) v
    cond (Nat.beq (Nat.mod e 2) 0) square (Nat.mod (Nat.mul square b) v)

theorem fastPowMod_succ (v b f e : ℕ) :
    fastPowMod v b (f+1) e =
      (let x := fastPowMod v b f (e / 2)
       let square := x * x % v
       cond (Nat.beq (e % 2) 0) square (square * b % v)) := rfl

theorem fastPowMod_eq (v b : ℕ) : ∀ f e, e < 2 ^ f → fastPowMod v b f e = b ^ e % v
  | 0, e, h => by
    simp only [pow_zero] at h
    have he : e = 0 := by omega
    subst e
    rfl
  | f + 1, e, h => by
    have hlt : e / 2 < 2 ^ f := by
      rw [pow_succ] at h
      omega
    have power : b ^ e = b ^ (e / 2) * b ^ (e / 2) * b ^ (e % 2) := by
      conv_lhs => rw [← Nat.div_add_mod e 2, mul_comm 2 (e / 2), pow_add, pow_mul, pow_two]
    have square : ((b ^ (e / 2) % v) * (b ^ (e / 2) % v)) % v =
        (b ^ (e / 2) * b ^ (e / 2)) % v :=
      (Nat.mul_mod _ _ _).symm
    rw [fastPowMod_succ]
    dsimp only
    rw [fastPowMod_eq v b f (e / 2) hlt, square]
    rw [power]
    by_cases h0 : e % 2 = 0
    · simp [h0]
    · have h1 : e % 2 = 1 := by omega
      simp [h1, Nat.mod_mul_mod]
      rfl

def powMod (v f b e : ℕ) : ℕ := fastPowMod v b (Nat.mul 8 f) e

theorem powMod_eq (v : ℕ) (f b e : ℕ) (h : e < 256 ^ f) :
    powMod v f b e = b ^ e % v := by
  apply fastPowMod_eq
  change e < 2 ^ (8 * f)
  rw [pow_mul]
  exact h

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
def isClosed (y : ℕ) : Bool := or (Nat.beq y 547) (Nat.beq y 17)

/-- The new member `y` of the window of `N` joins the open members, with its power of two, unless it is closed. -/
def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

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

/-- A linear estimate for the reciprocal of the upper bound on the tail. -/
def lowLinear (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : Bool :=
  let t := Nat.add (List.length OQ) (ledgerLeftA S)
  and (Nat.ble 5 N)
    (Nat.blt (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 64) 1) 2188) S) (Nat.succ N))
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 64)) 2187) Pi)
        (Nat.sub N (Nat.add 3 (Nat.mul 2 t)))))

theorem tail_linear_le (N : ℕ) (hN : 5 ≤ N) (t : ℕ) :
    (N + 1) ^ t * (N - (3 + 2 * t)) ≤ (N - 1) ^ t * (N - 3) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : (N + 1) * (N - (3 + 2 * (t + 1))) ≤ (N - 1) * (N - (3 + 2 * t)) := by
      by_cases h : N ≤ 3 + 2 * (t + 1)
      · simp [Nat.sub_eq_zero_of_le h]
      · have hprev : 3 + 2 * t ≤ N := by omega
        have hnext : 3 + 2 * (t + 1) ≤ N := by omega
        have h1 : 1 ≤ N := by omega
        zify [hprev, hnext, h1] at *
        nlinarith only
    calc
      (N + 1) ^ (t + 1) * (N - (3 + 2 * (t + 1))) =
          (N + 1) ^ t * ((N + 1) * (N - (3 + 2 * (t + 1)))) := by rw [pow_succ, mul_assoc]
      _ ≤ (N + 1) ^ t * ((N - 1) * (N - (3 + 2 * t))) := Nat.mul_le_mul_left _ hstep
      _ = (N - 1) * ((N + 1) ^ t * (N - (3 + 2 * t))) := by ac_rfl
      _ ≤ (N - 1) * ((N - 1) ^ t * (N - 3)) := Nat.mul_le_mul_left _ ih
      _ = (N - 1) ^ (t + 1) * (N - 3) := by rw [pow_succ]; ac_rfl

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

/-- The search with fuel. A step is a contradiction of one of the two kinds; or a split on the first live candidate
`y` of the window (with `y` as a member, or without it); or, when no candidate is left, the next window, which is
either a listed state or searched in turn. -/
def search (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, N, PN, fu, F, OQ, S, Pi, l =>
    or (upOkA Pi S) (or (lowOkA OQ S Pi N)
      (match firstLive fu F l with
      | none =>
        or (isHole holes Pi (advN N) S (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ)
          (search holes f (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi
            (genZ (advN N) OQ S 8 1 (Nat.mul 2 (advP PN (advN N))) []))
      | some (y, r) =>
        and (search holes f N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
            (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
          (search holes f N PN fu F OQ S Pi r)))

/-- Skip checking the two bounds again when only the candidate list changed. -/
def searchLinear (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) :
    ℕ → Bool → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, checkBounds, N, PN, fu, F, OQ, S, Pi, l =>
    or (and checkBounds (or (upOkA Pi S) (lowLinear OQ S Pi N)))
      (match firstLive fu F l with
      | none =>
        or (isHole holes Pi (advN N) S (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ)
          (searchLinear holes f true (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi
            (genZ (advN N) OQ S 8 1 (Nat.mul 2 (advP PN (advN N))) []))
      | some (y, r) =>
        and (searchLinear holes f true N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
            (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
          (searchLinear holes f false N PN fu F OQ S Pi r))

/-- Remove dead candidates before dividing up the candidates in a window. -/
def filterLive (fu : ℕ) (F : List ℕ) (l : List ℕ) : List ℕ :=
  l.filter (fun v => !dead fu F v)

theorem firstLive_filter (fu : ℕ) (F : List ℕ) (l : List ℕ) :
    (firstLive fu F l).map (fun p => (p.1, filterLive fu F p.2)) =
      match filterLive fu F l with
      | [] => none
      | y :: r => some (y, r) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    cases h : dead fu F v <;> simp [firstLive, filterLive, h, filterLive] at ih ⊢
    exact ih

theorem keepR_as_filter (y D S2 : ℕ) (l : List ℕ) :
    keepR y D S2 l = l.filter (fun v =>
      and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) (Nat.pow 3 8)) 0)))) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [keepR, List.filter_cons, ih, Bool.cond_eq_ite]

theorem keepR_filter (fu : ℕ) (F : List ℕ) (y D S2 : ℕ) (l : List ℕ) :
    filterLive fu F (keepR y D S2 l) = keepR y D S2 (filterLive fu F l) := by
  simp only [filterLive, keepR_as_filter, List.filter_filter]
  congr 2
  ext v
  exact Bool.and_comm _ _

/-- Search a window after removing its dead candidates. -/
def searchFiltered (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) :
    ℕ → Bool → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, checkBounds, N, PN, fu, F, OQ, S, Pi, l =>
    or (and checkBounds (or (upOkA Pi S) (lowLinear OQ S Pi N)))
      (match l with
      | [] =>
        or (isHole holes Pi (advN N) S (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ)
          (searchFiltered holes f true (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi
            (filterLive (advFu fu (advN N)) (keepGe (advN N) F)
              (genZ (advN N) OQ S 8 1 (Nat.mul 2 (advP PN (advN N))) [])))
      | y :: r =>
        and (searchFiltered holes f true N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
            (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
          (searchFiltered holes f false N PN fu F OQ S Pi r))

-- Section 2. The same functions in the usual notation (all by unfolding).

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
theorem consO_eq (y PN : ℕ) (OQ : List (ℕ × ℕ)) :
    consO y PN OQ = cond (isClosed y) OQ ((y, cond (Nat.ble (2 * PN) y) (2 * PN) PN) :: OQ) := rfl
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
theorem lowLinear_correct (OQ : List (ℕ × ℕ)) (S Pi N : ℕ)
    (h : lowLinear OQ S Pi N = true) : lowOkA OQ S Pi N = true := by
  simp only [lowLinear, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨hN, h⟩ := h
  rw [lowOkA_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  refine ⟨hN, ?_⟩
  change (2 ^ 64 + 1) * 2188 * S * (N + 1) <
    2 * 2 ^ 64 * 2187 * Pi * (N - (3 + 2 * (OQ.length + ledgerLeftA S))) at h
  generalize OQ.length + ledgerLeftA S = t at h ⊢
  calc
    (2 ^ 64 + 1) * 2188 * S * (N + 1) ^ (t + 1) =
        ((2 ^ 64 + 1) * 2188 * S * (N + 1)) * (N + 1) ^ t := by rw [Nat.pow_succ (N + 1) t]; ac_rfl
    _ < (2 * 2 ^ 64 * 2187 * Pi * (N - (3 + 2 * t))) * (N + 1) ^ t :=
      Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (Nat.succ_pos N))
    _ = (2 * 2 ^ 64 * 2187 * Pi) * ((N + 1) ^ t * (N - (3 + 2 * t))) := by ac_rfl
    _ ≤ (2 * 2 ^ 64 * 2187 * Pi) * ((N - 1) ^ t * (N - 3)) :=
      Nat.mul_le_mul_left _ (tail_linear_le N hN t)
    _ = 2 * 2 ^ 64 * 2187 * Pi * (N - 1) ^ t * (N - 3) := by ac_rfl

theorem search_of_linear (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (f : ℕ) (checkBounds : Bool) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l : List ℕ)
    (h : searchLinear holes f checkBounds N PN fu F OQ S Pi l = true) :
    search holes f N PN fu F OQ S Pi l = true := by
  induction f generalizing checkBounds N PN fu F OQ S Pi l with
  | zero => simp [searchLinear] at h
  | succ f ih =>
    cases hBounds : (upOkA Pi S || lowOkA OQ S Pi N) with
    | true => simp [search, ← Bool.or_assoc, hBounds]
    | false =>
      obtain ⟨hup, hlow⟩ := Bool.or_eq_false_iff.mp hBounds
      have hLinear : lowLinear OQ S Pi N = false := by
        cases hb : lowLinear OQ S Pi N with
        | false => rfl
        | true => exact absurd (lowLinear_correct _ _ _ _ hb) (by rw [hlow]; decide)
      cases hLive : firstLive fu F l with
      | none =>
        simp [searchLinear, search, hup, hlow, hLinear, hLive, Bool.or_eq_true] at h ⊢
        exact h.imp_right (ih _ _ _ _ _ _ _ _ _)
      | some yr =>
        obtain ⟨y, r⟩ := yr
        simp [searchLinear, search, hup, hlow, hLinear, hLive, Bool.and_eq_true] at h ⊢
        exact ⟨ih _ _ _ _ _ _ _ _ _ h.1, ih _ _ _ _ _ _ _ _ _ h.2⟩

theorem searchFiltered_eq (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (f : ℕ) (checkBounds : Bool) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l : List ℕ) :
    searchFiltered holes f checkBounds N PN fu F OQ S Pi (filterLive fu F l) =
      searchLinear holes f checkBounds N PN fu F OQ S Pi l := by
  induction f generalizing checkBounds N PN fu F OQ S Pi l with
  | zero => rfl
  | succ f ih =>
    have hs := firstLive_filter fu F l
    cases hf : filterLive fu F l with
    | nil =>
      cases h : firstLive fu F l with
      | none => simp [searchFiltered, searchLinear, h, ih]
      | some p => simp [h, hf] at hs
    | cons y r =>
      cases h : firstLive fu F l with
      | none => simp [h, hf] at hs
      | some p =>
        obtain ⟨v, t⟩ := p
        simp only [h, hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, htail⟩ := hs
        simp [searchFiltered, searchLinear, h, ← htail, ← keepR_filter, ih]

theorem search_of_filtered (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l : List ℕ)
    (h : searchFiltered holes f true N PN fu F OQ S Pi (filterLive fu F l) = true) :
    search holes f N PN fu F OQ S Pi l = true := by
  rw [searchFiltered_eq] at h
  exact search_of_linear _ _ _ _ _ _ _ _ _ _ _ h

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
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => !(isClosed c) && X.all (fun x => (x + 1) % c != 0))

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 3 ∉ P
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  hc17 : ∀ p ∈ P, ¬ 17 ∣ p + 1
  led : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

/-- What the numbers of a state say about the list `X` of known simple primes. -/
structure Base (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  xP : ∀ x ∈ X, x ∈ P
  nd : X.Nodup
  hS : S = succProd X
  hPi : Pi = X.prod
  oq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2
  op : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c
  fX : ∀ x ∈ F, x ∈ X
  pn : ∃ k, PN = 2 ^ k
  pn1 : PN ≤ N
  pn2 : N < 2 * PN
  hfu : 2 * N ≤ 256 ^ fu

/-- The state at the start of a window: every simple prime below `N` is in `X`, and the members of `X` that are
at least `N` are listed in `F`. -/
structure Inv (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cl : ∀ p ∈ P, p < N → p ∈ X
  fge : ∀ x ∈ X, N ≤ x → x ∈ F

/-- The state inside a window: every simple prime below `2 * N - 1` is in `X` or among the candidates `l` still
to be decided. -/
structure Win (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ)
    (l : List ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cov : ∀ p ∈ P, p + 1 < 2 * N → p ∈ X ∨ p ∈ l
  xb : ∀ x ∈ X, x ∈ F ∨ x + 1 < 2 * N
  lX : ∀ v ∈ l, v ∈ X → v ∈ F
  lb : ∀ v ∈ l, N ≤ v ∧ v + 1 < 2 * N

-- Section 4. Elementary lemmas.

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

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 ∧ c ≠ 17 := by
  unfold isClosed
  simp only [Bool.or_eq_false_iff, beq_false_iff]

theorem mem_opens_iff {X : List ℕ} {c : ℕ} :
    c ∈ opens X ↔ c ∈ X ∧ isClosed c = false ∧ ∀ x ∈ X, ¬ c ∣ x + 1 := by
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
theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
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
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 p hp (e ▸ hcp), fun e => C.hc17 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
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

theorem bad_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {p : ℕ} (hp : p ∈ P) : isBad p = false := by
  unfold isBad
  simp only [Bool.or_eq_false_iff, beq_false_iff]
  exact fun e => C.hz (e ▸ hp)

/-- A simple prime of the window that the scan skips is one of the listed members. -/
theorem live_of_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {N fu : ℕ} {F : List ℕ} (hfu : 2 * N ≤ 256 ^ fu)
    {p : ℕ} (hp : p ∈ P) (hpb : p + 1 < 2 * N) (hd : dead fu F p = true) : p ∈ F := by
  rw [dead_eq, Bool.or_eq_true, Bool.or_eq_true] at hd
  rcases hd with hd | hd | hd
  · rw [not_comp (C.hP p hp).1 (by omega)] at hd
    exact absurd hd (by simp)
  · rw [bad_false C hp] at hd
    exact absurd hd (by simp)
  · exact (memB_iff p F).mp hd

-- Section 6. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hchk : upOkA Pi S = true) : False := by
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

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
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

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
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
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 q hqP (e ▸ (hg q).1), fun e => C.hc17 q hqP (e ▸ (hg q).1)⟩,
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

-- Section 7. The search is sound.

theorem win_cl {P : Finset ℕ} {X : List ℕ} {N PN fu : ℕ} {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ}
    {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l) : ∀ p ∈ P, p < N → p ∈ X := fun p hp hpN => by
  rcases w.cov p hp (by omega) with h | h
  · exact h
  · have := (w.lb p h).1
    omega

/-- The start of a window: the candidates are those of `genZ`. -/
theorem win_of_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (hN : 1 ≤ N) (i : Inv P X N PN fu F OQ S Pi) :
    Win P X N PN fu F OQ S Pi (genZ N OQ S 8 1 (2 * PN) []) := by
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
theorem adv_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l)
    (hall : ∀ v ∈ l, dead fu F v = true) :
    Inv P X (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi := by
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
theorem incl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ} (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, dead fu F v = true) (hy : dead fu F y = false) (hyP : y ∈ P) :
    Win P (y :: X) N PN fu F (consO y PN (keepO (y + 1) OQ)) ((y + 1) * S) (y * Pi)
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
    cases hcl : isClosed y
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
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y List.mem_cons_self⟩
      cases isClosed y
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
theorem excl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ} (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, dead fu F v = true) (hyP : y ∉ P) : Win P X N PN fu F OQ S Pi r := by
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

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False) :
    ∀ (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l X : List ℕ), 1 ≤ N →
      Win P X N PN fu F OQ S Pi l → search holes f N PN fu F OQ S Pi l = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by simp [search] at h
  | f + 1, N, PN, fu, F, OQ, S, Pi, l, X, hN, w, h => by
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with h | h | h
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
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False)
    (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (hN : 1 ≤ N)
    (h : search holes f N PN fu F OQ S Pi (genZ N OQ S 8 1 (2 * PN) []) = true) :
    ∀ X, Inv P X N PN fu F OQ S Pi → False :=
  fun X i => sound C holes hh f N PN fu F OQ S Pi _ X hN (win_of_inv C hN i) h

/-- The open members of a list with their powers of two, for the root of the search. -/
def mkOQ (X : List ℕ) : List (ℕ × ℕ) := (opens X).map (fun c => (c, 2 ^ Nat.log2 c))

/-- The root: the state made from a list of simple primes that contains all those below `N`. -/
theorem inv_root {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N fu : ℕ} (hXP : ∀ x ∈ X, x ∈ P)
    (hn : X.Nodup) (hcl : ∀ p ∈ P, p < N → p ∈ X) (hN : 1 ≤ N) (hfu : 2 * N ≤ 256 ^ fu) :
    Inv P X N (2 ^ Nat.log2 N) fu (keepGe N X) (mkOQ X) (succProd X) X.prod := by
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

-- The numerical certificates and their composition.

def x0 : List ℕ := [5, 7, 13, 17, 23, 137, 547]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have checked0 : searchFiltered []
      51 true 524289 524288 3 [] [(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)] 236722818618279192940415729050350307369837469368320 118415903141573955169519269668704918784754878843815
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)] 236722818618279192940415729050350307369837469368320 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close0 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)] 236722818618279192940415729050350307369837469368320 118415903141573955169519269668704918784754878843815 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked0)
  have checked1 : searchFiltered []
      43 true 65537 65536 3 [] [(52321, 32768), (8191, 4096), (5503, 4096), (7933, 4096), (29, 16)] 287838336136857952151935005162590989178634240 143987335777432626658157939285169573136002595
      (filterLive 3 [] (genZ 65537 [(52321, 32768), (8191, 4096), (5503, 4096), (7933, 4096), (29, 16)] 287838336136857952151935005162590989178634240 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close1 : ∀ X, Inv P X 65537 65536 3 [] [(52321, 32768), (8191, 4096), (5503, 4096), (7933, 4096), (29, 16)] 287838336136857952151935005162590989178634240 143987335777432626658157939285169573136002595 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked1)
  have checked2 : searchFiltered [
        (118415903141573955169519269668704918784754878843815, 524289, 236722818618279192940415729050350307369837469368320, 524288, 3, [], [(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)]),
        (143987335777432626658157939285169573136002595, 65537, 287838336136857952151935005162590989178634240, 65536, 3, [], [(52321, 32768), (8191, 4096), (5503, 4096), (7933, 4096), (29, 16)])]
      47 true 8193 8192 2 [] [(8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)] 210277767620147790293514982690652160 105194714476900096283004926732570995
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)] 210277767620147790293514982690652160 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close2 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)] 210277767620147790293514982690652160 105194714476900096283004926732570995 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close0
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close1) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked2)
  have checked3 : searchFiltered []
      54 true 8193 8192 2 [] [(8191, 4096), (4987, 4096), (3967, 2048), (127, 64), (103, 64)] 24018682493793664602155023073280 12017007170110111493299944403435
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (4987, 4096), (3967, 2048), (127, 64), (103, 64)] 24018682493793664602155023073280 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close3 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (4987, 4096), (3967, 2048), (127, 64), (103, 64)] 24018682493793664602155023073280 12017007170110111493299944403435 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked3)
  have checked4 : searchFiltered [
        (105194714476900096283004926732570995, 8193, 210277767620147790293514982690652160, 8192, 2, [], [(8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)]),
        (12017007170110111493299944403435, 8193, 24018682493793664602155023073280, 8192, 2, [], [(8191, 4096), (4987, 4096), (3967, 2048), (127, 64), (103, 64)])]
      67 true 33 32 1 [137, 547] [(31, 16), (29, 16), (11, 8), (13, 8)] 252909500497920 131840373419755
      (filterLive 1 [137, 547] (genZ 33 [(31, 16), (29, 16), (11, 8), (13, 8)] 252909500497920 8 1 (2 * 32) [])) = true := by
    decide +kernel
  have close4 : ∀ X, Inv P X 33 32 1 [137, 547] [(31, 16), (29, 16), (11, 8), (13, 8)] 252909500497920 131840373419755 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close2
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close3) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked4)
  have checked5 : searchFiltered []
      61 true 4097 4096 2 [] [(991, 512), (751, 512), (19, 16), (11, 8), (13, 8)] 6037326106222091304960 3021450453082160334235
      (filterLive 2 [] (genZ 4097 [(991, 512), (751, 512), (19, 16), (11, 8), (13, 8)] 6037326106222091304960 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close5 : ∀ X, Inv P X 4097 4096 2 [] [(991, 512), (751, 512), (19, 16), (11, 8), (13, 8)] 6037326106222091304960 3021450453082160334235 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked5)
  have checked6 : searchFiltered []
      49 true 32769 32768 3 [] [(8191, 4096), (607, 512), (991, 512), (47, 32), (11, 8), (13, 8)] 39987137607713024146145280 20003277365307532630779445
      (filterLive 3 [] (genZ 32769 [(8191, 4096), (607, 512), (991, 512), (47, 32), (11, 8), (13, 8)] 39987137607713024146145280 8 1 (2 * 32768) [])) = true := by
    decide +kernel
  have close6 : ∀ X, Inv P X 32769 32768 3 [] [(8191, 4096), (607, 512), (991, 512), (47, 32), (11, 8), (13, 8)] 39987137607713024146145280 20003277365307532630779445 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked6)
  have checked7 : searchFiltered []
      39 true 131073 131072 3 [] [(131071, 65536), (19423, 16384), (8191, 4096), (1033, 1024), (31, 16), (13, 8)] 106115244608419930583598456561991680 53082424043849938469035917695237155
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (19423, 16384), (8191, 4096), (1033, 1024), (31, 16), (13, 8)] 106115244608419930583598456561991680 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close7 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (19423, 16384), (8191, 4096), (1033, 1024), (31, 16), (13, 8)] 106115244608419930583598456561991680 53082424043849938469035917695237155 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked7)
  have checked8 : searchFiltered [
        (53082424043849938469035917695237155, 131073, 106115244608419930583598456561991680, 131072, 3, [], [(131071, 65536), (19423, 16384), (8191, 4096), (1033, 1024), (31, 16), (13, 8)])]
      49 true 4097 4096 2 [] [(1033, 1024), (607, 512), (31, 16), (13, 8)] 5087907887904907591680 2545604312375373133885
      (filterLive 2 [] (genZ 4097 [(1033, 1024), (607, 512), (31, 16), (13, 8)] 5087907887904907591680 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close8 : ∀ X, Inv P X 4097 4096 2 [] [(1033, 1024), (607, 512), (31, 16), (13, 8)] 5087907887904907591680 2545604312375373133885 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close7) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked8)
  have checked9 : searchFiltered []
      39 true 131073 131072 3 [] [(19423, 16384), (8191, 4096), (7933, 4096), (1663, 1024), (47, 32), (11, 8)] 41017056980349504701143480682812538880 20518032650560801682342713229652023905
      (filterLive 3 [] (genZ 131073 [(19423, 16384), (8191, 4096), (7933, 4096), (1663, 1024), (47, 32), (11, 8)] 41017056980349504701143480682812538880 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close9 : ∀ X, Inv P X 131073 131072 3 [] [(19423, 16384), (8191, 4096), (7933, 4096), (1663, 1024), (47, 32), (11, 8)] 41017056980349504701143480682812538880 20518032650560801682342713229652023905 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked9)
  have checked10 : searchFiltered [
        (2545604312375373133885, 4097, 5087907887904907591680, 4096, 2, [], [(1033, 1024), (607, 512), (31, 16), (13, 8)]),
        (20518032650560801682342713229652023905, 131073, 41017056980349504701143480682812538880, 131072, 3, [], [(19423, 16384), (8191, 4096), (7933, 4096), (1663, 1024), (47, 32), (11, 8)])]
      46 true 1025 1024 2 [] [(607, 512), (47, 32), (31, 16), (11, 8), (13, 8)] 4920607241687531520 2464282974225917845
      (filterLive 2 [] (genZ 1025 [(607, 512), (47, 32), (31, 16), (11, 8), (13, 8)] 4920607241687531520 8 1 (2 * 1024) [])) = true := by
    decide +kernel
  have close10 : ∀ X, Inv P X 1025 1024 2 [] [(607, 512), (47, 32), (31, 16), (11, 8), (13, 8)] 4920607241687531520 2464282974225917845 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close8
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close9) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked10)
  have checked11 : searchFiltered [
        (3021450453082160334235, 4097, 6037326106222091304960, 4096, 2, [], [(991, 512), (751, 512), (19, 16), (11, 8), (13, 8)]),
        (20003277365307532630779445, 32769, 39987137607713024146145280, 32768, 3, [], [(8191, 4096), (607, 512), (991, 512), (47, 32), (11, 8), (13, 8)]),
        (2464282974225917845, 1025, 4920607241687531520, 1024, 2, [], [(607, 512), (47, 32), (31, 16), (11, 8), (13, 8)])]
      66 true 513 512 2 [547] [(47, 32), (31, 16), (19, 16), (11, 8), (13, 8)] 8093104015933440 4059774257373835
      (filterLive 2 [547] (genZ 513 [(47, 32), (31, 16), (19, 16), (11, 8), (13, 8)] 8093104015933440 8 1 (2 * 512) [])) = true := by
    decide +kernel
  have close11 : ∀ X, Inv P X 513 512 2 [547] [(47, 32), (31, 16), (19, 16), (11, 8), (13, 8)] 8093104015933440 4059774257373835 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close5
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close6
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close10) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked11)
  have checked12 : searchFiltered []
      64 true 257 256 2 [547] [(227, 128), (61, 32), (11, 8), (13, 8)] 2383419132692398080 1196078598762882835
      (filterLive 2 [547] (genZ 257 [(227, 128), (61, 32), (11, 8), (13, 8)] 2383419132692398080 8 1 (2 * 256) [])) = true := by
    decide +kernel
  have close12 : ∀ X, Inv P X 257 256 2 [547] [(227, 128), (61, 32), (11, 8), (13, 8)] 2383419132692398080 1196078598762882835 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked12)
  have checked13 : searchFiltered []
      56 true 262145 262144 3 [] [(262111, 131072), (131071, 65536), (67231, 65536), (15607, 8192), (607, 512), (13, 8)] 703493771802170560191077398439746201919957237760 351909489267162163132125704283564022636693369945
      (filterLive 3 [] (genZ 262145 [(262111, 131072), (131071, 65536), (67231, 65536), (15607, 8192), (607, 512), (13, 8)] 703493771802170560191077398439746201919957237760 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close13 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (67231, 65536), (15607, 8192), (607, 512), (13, 8)] 703493771802170560191077398439746201919957237760 351909489267162163132125704283564022636693369945 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked13)
  have checked14 : searchFiltered [
        (351909489267162163132125704283564022636693369945, 262145, 703493771802170560191077398439746201919957237760, 262144, 3, [], [(262111, 131072), (131071, 65536), (67231, 65536), (15607, 8192), (607, 512), (13, 8)])]
      51 true 65537 65536 3 [] [(15607, 8192), (8191, 4096), (607, 512), (191, 128), (11, 8), (13, 8)] 304570190965218221866041338757120 152359502722958449287895578547495
      (filterLive 3 [] (genZ 65537 [(15607, 8192), (8191, 4096), (607, 512), (191, 128), (11, 8), (13, 8)] 304570190965218221866041338757120 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close14 : ∀ X, Inv P X 65537 65536 3 [] [(15607, 8192), (8191, 4096), (607, 512), (191, 128), (11, 8), (13, 8)] 304570190965218221866041338757120 152359502722958449287895578547495 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close13) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked14)
  have checked15 : searchFiltered []
      40 true 65537 65536 3 [] [(19423, 16384), (8191, 4096), (1951, 1024), (191, 128), (11, 8), (13, 8)] 379034558515402277135186248335360 189612265098226562473172026791055
      (filterLive 3 [] (genZ 65537 [(19423, 16384), (8191, 4096), (1951, 1024), (191, 128), (11, 8), (13, 8)] 379034558515402277135186248335360 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close15 : ∀ X, Inv P X 65537 65536 3 [] [(19423, 16384), (8191, 4096), (1951, 1024), (191, 128), (11, 8), (13, 8)] 379034558515402277135186248335360 189612265098226562473172026791055 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked15)
  have checked16 : searchFiltered [
        (189612265098226562473172026791055, 65537, 379034558515402277135186248335360, 65536, 3, [], [(19423, 16384), (8191, 4096), (1951, 1024), (191, 128), (11, 8), (13, 8)])]
      41 true 16385 16384 2 [] [(8191, 4096), (1951, 1024), (607, 512), (191, 128), (11, 8), (13, 8)] 19513723152563955783318896640 9762254291212817920669928785
      (filterLive 2 [] (genZ 16385 [(8191, 4096), (1951, 1024), (607, 512), (191, 128), (11, 8), (13, 8)] 19513723152563955783318896640 8 1 (2 * 16384) [])) = true := by
    decide +kernel
  have close16 : ∀ X, Inv P X 16385 16384 2 [] [(8191, 4096), (1951, 1024), (607, 512), (191, 128), (11, 8), (13, 8)] 19513723152563955783318896640 9762254291212817920669928785 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close15) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked16)
  have checked17 : searchFiltered [
        (152359502722958449287895578547495, 65537, 304570190965218221866041338757120, 65536, 3, [], [(15607, 8192), (8191, 4096), (607, 512), (191, 128), (11, 8), (13, 8)]),
        (9762254291212817920669928785, 16385, 19513723152563955783318896640, 16384, 2, [], [(8191, 4096), (1951, 1024), (607, 512), (191, 128), (11, 8), (13, 8)])]
      63 true 8193 8192 2 [] [(8191, 4096), (1951, 1024), (607, 512), (191, 128), (11, 8), (13, 8)] 19513723152563955783318896640 9762254291212817920669928785
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (1951, 1024), (607, 512), (191, 128), (11, 8), (13, 8)] 19513723152563955783318896640 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close17 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (1951, 1024), (607, 512), (191, 128), (11, 8), (13, 8)] 19513723152563955783318896640 9762254291212817920669928785 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close14
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close16) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked17)
  have checked18 : searchFiltered []
      60 true 262145 262144 3 [] [(262111, 131072), (1663, 1024), (607, 512), (191, 128), (61, 32), (11, 8)] 4360141182855276492957683558645760 2181073711949538643076290218022255
      (filterLive 3 [] (genZ 262145 [(262111, 131072), (1663, 1024), (607, 512), (191, 128), (61, 32), (11, 8)] 4360141182855276492957683558645760 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close18 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (1663, 1024), (607, 512), (191, 128), (61, 32), (11, 8)] 4360141182855276492957683558645760 2181073711949538643076290218022255 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked18)
  have checked19 : searchFiltered []
      43 true 262145 262144 3 [] [(8191, 4096), (1663, 1024), (607, 512), (191, 128), (61, 32), (11, 8)] 16634649244808618044796436480 8321183437358747412646894705
      (filterLive 3 [] (genZ 262145 [(8191, 4096), (1663, 1024), (607, 512), (191, 128), (61, 32), (11, 8)] 16634649244808618044796436480 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close19 : ∀ X, Inv P X 262145 262144 3 [] [(8191, 4096), (1663, 1024), (607, 512), (191, 128), (61, 32), (11, 8)] 16634649244808618044796436480 8321183437358747412646894705 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked19)
  have checked20 : searchFiltered [
        (9762254291212817920669928785, 8193, 19513723152563955783318896640, 8192, 2, [], [(8191, 4096), (1951, 1024), (607, 512), (191, 128), (11, 8), (13, 8)]),
        (2181073711949538643076290218022255, 262145, 4360141182855276492957683558645760, 262144, 3, [], [(262111, 131072), (1663, 1024), (607, 512), (191, 128), (61, 32), (11, 8)]),
        (8321183437358747412646894705, 262145, 16634649244808618044796436480, 262144, 3, [], [(8191, 4096), (1663, 1024), (607, 512), (191, 128), (61, 32), (11, 8)])]
      53 true 257 256 2 [547] [(191, 128), (61, 32), (19, 16), (11, 8), (13, 8)] 2007089795951493120 1006392124950267055
      (filterLive 2 [547] (genZ 257 [(191, 128), (61, 32), (19, 16), (11, 8), (13, 8)] 2007089795951493120 8 1 (2 * 256) [])) = true := by
    decide +kernel
  have close20 : ∀ X, Inv P X 257 256 2 [547] [(191, 128), (61, 32), (19, 16), (11, 8), (13, 8)] 2007089795951493120 1006392124950267055 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close17
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close18
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close19) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked20)
  have checked21 : searchFiltered []
      49 true 131073 131072 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (3623, 2048), (11, 8), (13, 8)] 188375444831223609351259103855923691520 94232211254648019205792027369539763705
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (15607, 8192), (8191, 4096), (3623, 2048), (11, 8), (13, 8)] 188375444831223609351259103855923691520 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close21 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (3623, 2048), (11, 8), (13, 8)] 188375444831223609351259103855923691520 94232211254648019205792027369539763705 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked21)
  have checked22 : searchFiltered []
      62 true 8193 8192 2 [] [(4831, 4096), (6143, 4096), (1951, 1024), (11, 8), (13, 8)] 92080381126161166352536043520 46066544012550264639989017465
      (filterLive 2 [] (genZ 8193 [(4831, 4096), (6143, 4096), (1951, 1024), (11, 8), (13, 8)] 92080381126161166352536043520 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close22 : ∀ X, Inv P X 8193 8192 2 [] [(4831, 4096), (6143, 4096), (1951, 1024), (11, 8), (13, 8)] 92080381126161166352536043520 46066544012550264639989017465 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked22)
  have checked23 : searchFiltered []
      52 true 262145 262144 3 [] [(131071, 65536), (49141, 32768), (15607, 8192), (16381, 8192), (151, 128), (11, 8), (13, 8)] 6317533662748739231440792254678607396826884771676160 3160230759496417235973720946777331478064249711527355
      (filterLive 3 [] (genZ 262145 [(131071, 65536), (49141, 32768), (15607, 8192), (16381, 8192), (151, 128), (11, 8), (13, 8)] 6317533662748739231440792254678607396826884771676160 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close23 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (49141, 32768), (15607, 8192), (16381, 8192), (151, 128), (11, 8), (13, 8)] 6317533662748739231440792254678607396826884771676160 3160230759496417235973720946777331478064249711527355 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked23)
  have checked24 : searchFiltered [
        (3160230759496417235973720946777331478064249711527355, 262145, 6317533662748739231440792254678607396826884771676160, 262144, 3, [], [(131071, 65536), (49141, 32768), (15607, 8192), (16381, 8192), (151, 128), (11, 8), (13, 8)])]
      49 true 16385 16384 2 [] [(15607, 8192), (16381, 8192), (6143, 4096), (151, 128), (11, 8), (13, 8)] 39915750947137639284875913692153118720 19968496252934760961598779613737689955
      (filterLive 2 [] (genZ 16385 [(15607, 8192), (16381, 8192), (6143, 4096), (151, 128), (11, 8), (13, 8)] 39915750947137639284875913692153118720 8 1 (2 * 16384) [])) = true := by
    decide +kernel
  have close24 : ∀ X, Inv P X 16385 16384 2 [] [(15607, 8192), (16381, 8192), (6143, 4096), (151, 128), (11, 8), (13, 8)] 39915750947137639284875913692153118720 19968496252934760961598779613737689955 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close23) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked24)
  have checked25 : searchFiltered []
      39 true 32769 32768 3 [] [(9661, 8192), (8191, 4096), (1951, 1024), (11, 8), (13, 8)] 1186240856587958919064271003320320 593422658318034712985947510386005
      (filterLive 3 [] (genZ 32769 [(9661, 8192), (8191, 4096), (1951, 1024), (11, 8), (13, 8)] 1186240856587958919064271003320320 8 1 (2 * 32768) [])) = true := by
    decide +kernel
  have close25 : ∀ X, Inv P X 32769 32768 3 [] [(9661, 8192), (8191, 4096), (1951, 1024), (11, 8), (13, 8)] 1186240856587958919064271003320320 593422658318034712985947510386005 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked25)
  have checked26 : searchFiltered [
        (593422658318034712985947510386005, 32769, 1186240856587958919064271003320320, 32768, 3, [], [(9661, 8192), (8191, 4096), (1951, 1024), (11, 8), (13, 8)])]
      38 true 8193 8192 2 [] [(8191, 4096), (4831, 4096), (1951, 1024), (11, 8), (13, 8)] 122773841501548221803381391360 61424558360214751370039075705
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (4831, 4096), (1951, 1024), (11, 8), (13, 8)] 122773841501548221803381391360 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close26 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (4831, 4096), (1951, 1024), (11, 8), (13, 8)] 122773841501548221803381391360 61424558360214751370039075705 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close25) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked26)
  have checked27 : searchFiltered [
        (46066544012550264639989017465, 8193, 92080381126161166352536043520, 8192, 2, [], [(4831, 4096), (6143, 4096), (1951, 1024), (11, 8), (13, 8)]),
        (19968496252934760961598779613737689955, 16385, 39915750947137639284875913692153118720, 16384, 2, [], [(15607, 8192), (16381, 8192), (6143, 4096), (151, 128), (11, 8), (13, 8)]),
        (61424558360214751370039075705, 8193, 122773841501548221803381391360, 8192, 2, [], [(8191, 4096), (4831, 4096), (1951, 1024), (11, 8), (13, 8)])]
      49 true 4097 4096 2 [] [(1951, 1024), (151, 128), (11, 8), (13, 8)] 3101622764677040701440 1552272913101956150105
      (filterLive 2 [] (genZ 4097 [(1951, 1024), (151, 128), (11, 8), (13, 8)] 3101622764677040701440 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close27 : ∀ X, Inv P X 4097 4096 2 [] [(1951, 1024), (151, 128), (11, 8), (13, 8)] 3101622764677040701440 1552272913101956150105 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close22
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close24
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close26) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked27)
  have checked28 : searchFiltered [
        (94232211254648019205792027369539763705, 131073, 188375444831223609351259103855923691520, 131072, 3, [], [(131071, 65536), (15607, 8192), (8191, 4096), (3623, 2048), (11, 8), (13, 8)]),
        (1552272913101956150105, 4097, 3101622764677040701440, 4096, 2, [], [(1951, 1024), (151, 128), (11, 8), (13, 8)])]
      52 true 2049 2048 2 [] [(1951, 1024), (151, 128), (11, 8), (13, 8)] 3101622764677040701440 1552272913101956150105
      (filterLive 2 [] (genZ 2049 [(1951, 1024), (151, 128), (11, 8), (13, 8)] 3101622764677040701440 8 1 (2 * 2048) [])) = true := by
    decide +kernel
  have close28 : ∀ X, Inv P X 2049 2048 2 [] [(1951, 1024), (151, 128), (11, 8), (13, 8)] 3101622764677040701440 1552272913101956150105 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close21
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close27) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked28)
  have checked29 : searchFiltered []
      47 true 524289 524288 3 [] [(131071, 65536), (24571, 16384), (16381, 8192), (1663, 1024), (151, 128), (61, 32), (11, 8)] 7021355935014574750758089549613866334289920 3512289904392683605991026902443480397831145
      (filterLive 3 [] (genZ 524289 [(131071, 65536), (24571, 16384), (16381, 8192), (1663, 1024), (151, 128), (61, 32), (11, 8)] 7021355935014574750758089549613866334289920 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close29 : ∀ X, Inv P X 524289 524288 3 [] [(131071, 65536), (24571, 16384), (16381, 8192), (1663, 1024), (151, 128), (61, 32), (11, 8)] 7021355935014574750758089549613866334289920 3512289904392683605991026902443480397831145 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked29)
  have checked30 : searchFiltered [
        (3512289904392683605991026902443480397831145, 524289, 7021355935014574750758089549613866334289920, 524288, 3, [], [(131071, 65536), (24571, 16384), (16381, 8192), (1663, 1024), (151, 128), (61, 32), (11, 8)])]
      49 true 8193 8192 2 [] [(8191, 4096), (6143, 4096), (1663, 1024), (151, 128), (61, 32), (11, 8)] 133077193958468944358371491840 66576429510940533123501306745
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (6143, 4096), (1663, 1024), (151, 128), (61, 32), (11, 8)] 133077193958468944358371491840 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close30 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6143, 4096), (1663, 1024), (151, 128), (61, 32), (11, 8)] 133077193958468944358371491840 66576429510940533123501306745 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close29) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked30)
  have checked31 : searchFiltered []
      31 true 16385 16384 2 [] [(8191, 4096), (4831, 4096), (1663, 1024), (61, 32), (11, 8)] 104659668165254221865177579520 52357273476697658394861600665
      (filterLive 2 [] (genZ 16385 [(8191, 4096), (4831, 4096), (1663, 1024), (61, 32), (11, 8)] 104659668165254221865177579520 8 1 (2 * 16384) [])) = true := by
    decide +kernel
  have close31 : ∀ X, Inv P X 16385 16384 2 [] [(8191, 4096), (4831, 4096), (1663, 1024), (61, 32), (11, 8)] 104659668165254221865177579520 52357273476697658394861600665 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked31)
  have checked32 : searchFiltered [
        (66576429510940533123501306745, 8193, 133077193958468944358371491840, 8192, 2, [], [(8191, 4096), (6143, 4096), (1663, 1024), (151, 128), (61, 32), (11, 8)]),
        (52357273476697658394861600665, 16385, 104659668165254221865177579520, 16384, 2, [], [(8191, 4096), (4831, 4096), (1663, 1024), (61, 32), (11, 8)])]
      55 true 4097 4096 2 [] [(1663, 1024), (151, 128), (61, 32), (11, 8)] 2644006291200100270080 1323131652736316287865
      (filterLive 2 [] (genZ 4097 [(1663, 1024), (151, 128), (61, 32), (11, 8)] 2644006291200100270080 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close32 : ∀ X, Inv P X 4097 4096 2 [] [(1663, 1024), (151, 128), (61, 32), (11, 8)] 2644006291200100270080 1323131652736316287865 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close30
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close31) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked32)
  have checked33 : searchFiltered []
      62 true 8193 8192 2 [] [(8191, 4096), (4831, 4096), (6143, 4096), (2683, 2048), (13, 8)] 1037193413005079377794965994209280 518902736732056535621876249531395
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (4831, 4096), (6143, 4096), (2683, 2048), (13, 8)] 1037193413005079377794965994209280 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close33 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (4831, 4096), (6143, 4096), (2683, 2048), (13, 8)] 1037193413005079377794965994209280 518902736732056535621876249531395 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked33)
  have checked34 : searchFiltered []
      60 true 4097 4096 2 [] [(2287, 2048), (151, 128), (61, 32)] 3635508650400137871360 1819604383528535989385
      (filterLive 2 [] (genZ 4097 [(2287, 2048), (151, 128), (61, 32)] 3635508650400137871360 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close34 : ∀ X, Inv P X 4097 4096 2 [] [(2287, 2048), (151, 128), (61, 32)] 3635508650400137871360 1819604383528535989385 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked34)
  have checked35 : searchFiltered [
        (518902736732056535621876249531395, 8193, 1037193413005079377794965994209280, 8192, 2, [], [(8191, 4096), (4831, 4096), (6143, 4096), (2683, 2048), (13, 8)]),
        (1819604383528535989385, 4097, 3635508650400137871360, 4096, 2, [], [(2287, 2048), (151, 128), (61, 32)])]
      64 true 2049 2048 2 [] [(151, 128), (61, 32), (11, 8), (13, 8)] 1588946088461598720 795629376269582855
      (filterLive 2 [] (genZ 2049 [(151, 128), (61, 32), (11, 8), (13, 8)] 1588946088461598720 8 1 (2 * 2048) [])) = true := by
    decide +kernel
  have close35 : ∀ X, Inv P X 2049 2048 2 [] [(151, 128), (61, 32), (11, 8), (13, 8)] 1588946088461598720 795629376269582855 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close33
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close34) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked35)
  have checked36 : searchFiltered []
      50 true 32769 32768 3 [] [(8191, 4096), (6121, 4096), (607, 512), (487, 256), (11, 8), (13, 8)] 280199541615756758277700874180870799360 140167754023844639645467371051608948935
      (filterLive 3 [] (genZ 32769 [(8191, 4096), (6121, 4096), (607, 512), (487, 256), (11, 8), (13, 8)] 280199541615756758277700874180870799360 8 1 (2 * 32768) [])) = true := by
    decide +kernel
  have close36 : ∀ X, Inv P X 32769 32768 3 [] [(8191, 4096), (6121, 4096), (607, 512), (487, 256), (11, 8), (13, 8)] 280199541615756758277700874180870799360 140167754023844639645467371051608948935 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked36)
  have checked37 : searchFiltered []
      54 true 131073 131072 3 [] [(131071, 65536), (19423, 16384), (12241, 8192), (487, 256), (11, 8), (13, 8)] 1066052143408781926679151492989638521722587054080 533274736178115454181331381621510094472470600105
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (19423, 16384), (12241, 8192), (487, 256), (11, 8), (13, 8)] 1066052143408781926679151492989638521722587054080 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close37 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (19423, 16384), (12241, 8192), (487, 256), (11, 8), (13, 8)] 1066052143408781926679151492989638521722587054080 533274736178115454181331381621510094472470600105 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked37)
  have checked38 : searchFiltered []
      63 true 8193 8192 2 [] [(8191, 4096), (3061, 2048), (607, 512), (487, 256), (11, 8), (13, 8)] 45769281544553537778128205517946880 22899486035589714041082726850450735
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (3061, 2048), (607, 512), (487, 256), (11, 8), (13, 8)] 45769281544553537778128205517946880 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close38 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (3061, 2048), (607, 512), (487, 256), (11, 8), (13, 8)] 45769281544553537778128205517946880 22899486035589714041082726850450735 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked38)
  have checked39 : searchFiltered [
        (140167754023844639645467371051608948935, 32769, 280199541615756758277700874180870799360, 32768, 3, [], [(8191, 4096), (6121, 4096), (607, 512), (487, 256), (11, 8), (13, 8)]),
        (533274736178115454181331381621510094472470600105, 131073, 1066052143408781926679151492989638521722587054080, 131072, 3, [], [(131071, 65536), (19423, 16384), (12241, 8192), (487, 256), (11, 8), (13, 8)]),
        (22899486035589714041082726850450735, 8193, 45769281544553537778128205517946880, 8192, 2, [], [(8191, 4096), (3061, 2048), (607, 512), (487, 256), (11, 8), (13, 8)])]
      55 true 2049 2048 2 [] [(1531, 1024), (607, 512), (487, 256), (11, 8), (13, 8)] 1824647452986326920168734720 913325281622183232282965485
      (filterLive 2 [] (genZ 2049 [(1531, 1024), (607, 512), (487, 256), (11, 8), (13, 8)] 1824647452986326920168734720 8 1 (2 * 2048) [])) = true := by
    decide +kernel
  have close39 : ∀ X, Inv P X 2049 2048 2 [] [(1531, 1024), (607, 512), (487, 256), (11, 8), (13, 8)] 1824647452986326920168734720 913325281622183232282965485 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close36
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close37
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close38) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked39)
  have checked40 : searchFiltered []
      48 true 32769 32768 3 [] [(15583, 8192), (9133, 8192), (8191, 4096), (1531, 1024), (19, 16)] 9143814362046577467377332449147471821537280 4574096918936505374689616893079597203649515
      (filterLive 3 [] (genZ 32769 [(15583, 8192), (9133, 8192), (8191, 4096), (1531, 1024), (19, 16)] 9143814362046577467377332449147471821537280 8 1 (2 * 32768) [])) = true := by
    decide +kernel
  have close40 : ∀ X, Inv P X 32769 32768 3 [] [(15583, 8192), (9133, 8192), (8191, 4096), (1531, 1024), (19, 16)] 9143814362046577467377332449147471821537280 4574096918936505374689616893079597203649515 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked40)
  have checked41 : searchFiltered [
        (913325281622183232282965485, 2049, 1824647452986326920168734720, 2048, 2, [], [(1531, 1024), (607, 512), (487, 256), (11, 8), (13, 8)]),
        (4574096918936505374689616893079597203649515, 32769, 9143814362046577467377332449147471821537280, 32768, 3, [], [(15583, 8192), (9133, 8192), (8191, 4096), (1531, 1024), (19, 16)])]
      57 true 513 512 2 [547] [(487, 256), (383, 256), (19, 16), (11, 8), (13, 8)] 1958919640848657285120 982791966166747441705
      (filterLive 2 [547] (genZ 513 [(487, 256), (383, 256), (19, 16), (11, 8), (13, 8)] 1958919640848657285120 8 1 (2 * 512) [])) = true := by
    decide +kernel
  have close41 : ∀ X, Inv P X 513 512 2 [547] [(487, 256), (383, 256), (19, 16), (11, 8), (13, 8)] 1958919640848657285120 982791966166747441705 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close39
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close40) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked41)
  have checked42 : searchFiltered []
      54 true 8193 8192 2 [] [(8191, 4096), (4567, 4096), (1951, 1024), (1531, 1024), (607, 512)] 156225176578233521419098727217532764160 78155191835915976021612953041112386735
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (4567, 4096), (1951, 1024), (1531, 1024), (607, 512)] 156225176578233521419098727217532764160 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close42 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (4567, 4096), (1951, 1024), (1531, 1024), (607, 512)] 156225176578233521419098727217532764160 78155191835915976021612953041112386735 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked42)
  have checked43 : searchFiltered []
      62 true 4097 4096 2 [] [(3061, 2048), (571, 512), (607, 512), (61, 32)] 6548779357781237895300026204160 3277901930806944848181453483805
      (filterLive 2 [] (genZ 4097 [(3061, 2048), (571, 512), (607, 512), (61, 32)] 6548779357781237895300026204160 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close43 : ∀ X, Inv P X 4097 4096 2 [] [(3061, 2048), (571, 512), (607, 512), (61, 32)] 6548779357781237895300026204160 3277901930806944848181453483805 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked43)
  have checked44 : searchFiltered []
      49 true 1025 1024 2 [] [(607, 512), (383, 256), (61, 32), (11, 8), (13, 8)] 2440621191877015633920 1224958364400853587505
      (filterLive 2 [] (genZ 1025 [(607, 512), (383, 256), (61, 32), (11, 8), (13, 8)] 2440621191877015633920 8 1 (2 * 1024) [])) = true := by
    decide +kernel
  have close44 : ∀ X, Inv P X 1025 1024 2 [] [(607, 512), (383, 256), (61, 32), (11, 8), (13, 8)] 2440621191877015633920 1224958364400853587505 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked44)
  have checked45 : searchFiltered [
        (78155191835915976021612953041112386735, 8193, 156225176578233521419098727217532764160, 8192, 2, [], [(8191, 4096), (4567, 4096), (1951, 1024), (1531, 1024), (607, 512)]),
        (3277901930806944848181453483805, 4097, 6548779357781237895300026204160, 4096, 2, [], [(3061, 2048), (571, 512), (607, 512), (61, 32)]),
        (1224958364400853587505, 1025, 2440621191877015633920, 1024, 2, [], [(607, 512), (383, 256), (61, 32), (11, 8), (13, 8)])]
      58 true 513 512 2 [547] [(383, 256), (61, 32), (19, 16), (11, 8), (13, 8)] 4014179591902986240 2018053318617551215
      (filterLive 2 [547] (genZ 513 [(383, 256), (61, 32), (19, 16), (11, 8), (13, 8)] 4014179591902986240 8 1 (2 * 512) [])) = true := by
    decide +kernel
  have close45 : ∀ X, Inv P X 513 512 2 [547] [(383, 256), (61, 32), (19, 16), (11, 8), (13, 8)] 4014179591902986240 2018053318617551215 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close42
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close43
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close44) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked45)
  have checked46 : searchFiltered [
        (982791966166747441705, 513, 1958919640848657285120, 512, 2, [547], [(487, 256), (383, 256), (19, 16), (11, 8), (13, 8)]),
        (2018053318617551215, 513, 4014179591902986240, 512, 2, [547], [(383, 256), (61, 32), (19, 16), (11, 8), (13, 8)])]
      55 true 257 256 2 [547] [(61, 32), (19, 16), (11, 8), (13, 8)] 10453592687247360 5269068717017105
      (filterLive 2 [547] (genZ 257 [(61, 32), (19, 16), (11, 8), (13, 8)] 10453592687247360 8 1 (2 * 256) [])) = true := by
    decide +kernel
  have close46 : ∀ X, Inv P X 257 256 2 [547] [(61, 32), (19, 16), (11, 8), (13, 8)] 10453592687247360 5269068717017105 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close41
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close45) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked46)
  have checked47 : searchFiltered []
      49 true 262145 262144 3 [] [(262111, 131072), (131071, 65536), (5503, 4096), (1823, 1024), (31, 16), (13, 8)] 20961221858047830073618262501212815360 10485459102957591978432326368870005385
      (filterLive 3 [] (genZ 262145 [(262111, 131072), (131071, 65536), (5503, 4096), (1823, 1024), (31, 16), (13, 8)] 20961221858047830073618262501212815360 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close47 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (5503, 4096), (1823, 1024), (31, 16), (13, 8)] 20961221858047830073618262501212815360 10485459102957591978432326368870005385 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked47)
  have checked48 : searchFiltered []
      53 true 1048577 1048576 3 [] [(1048447, 524288), (1048573, 524288), (253951, 131072), (131071, 65536), (5503, 4096), (1823, 1024), (13, 8)] 11705695590807612011917435571567830765787914323948994560 5855532179632408955275004536431463788805986062542936645
      (filterLive 3 [] (genZ 1048577 [(1048447, 524288), (1048573, 524288), (253951, 131072), (131071, 65536), (5503, 4096), (1823, 1024), (13, 8)] 11705695590807612011917435571567830765787914323948994560 8 1 (2 * 1048576) [])) = true := by
    decide +kernel
  have close48 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048447, 524288), (1048573, 524288), (253951, 131072), (131071, 65536), (5503, 4096), (1823, 1024), (13, 8)] 11705695590807612011917435571567830765787914323948994560 5855532179632408955275004536431463788805986062542936645 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked48)
  have checked49 : searchFiltered [
        (5855532179632408955275004536431463788805986062542936645, 1048577, 11705695590807612011917435571567830765787914323948994560, 1048576, 3, [], [(1048447, 524288), (1048573, 524288), (253951, 131072), (131071, 65536), (5503, 4096), (1823, 1024), (13, 8)])]
      47 true 524289 524288 3 [] [(524287, 262144), (253951, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (1823, 1024), (13, 8)] 10647588181006551862061359284438019898081280 5326245986089832782589126167971230855238295
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (253951, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (1823, 1024), (13, 8)] 10647588181006551862061359284438019898081280 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close49 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (253951, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (1823, 1024), (13, 8)] 10647588181006551862061359284438019898081280 5326245986089832782589126167971230855238295 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close48) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked49)
  have checked50 : searchFiltered [
        (10485459102957591978432326368870005385, 262145, 20961221858047830073618262501212815360, 262144, 3, [], [(262111, 131072), (131071, 65536), (5503, 4096), (1823, 1024), (31, 16), (13, 8)]),
        (5326245986089832782589126167971230855238295, 524289, 10647588181006551862061359284438019898081280, 524288, 3, [], [(524287, 262144), (253951, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (1823, 1024), (13, 8)])]
      50 true 65537 65536 3 [] [(8191, 4096), (5503, 4096), (1823, 1024), (31, 16), (13, 8)] 610126325433814852294410240 305207773334406738751540585
      (filterLive 3 [] (genZ 65537 [(8191, 4096), (5503, 4096), (1823, 1024), (31, 16), (13, 8)] 610126325433814852294410240 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close50 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (5503, 4096), (1823, 1024), (31, 16), (13, 8)] 610126325433814852294410240 305207773334406738751540585 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close47
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close49) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked50)
  have checked51 : searchFiltered []
      72 true 65537 65536 3 [] [(3967, 2048), (1663, 1024), (43, 32), (19, 16)] 48983695500128173424640 24503432901467112007415
      (filterLive 3 [] (genZ 65537 [(3967, 2048), (1663, 1024), (43, 32), (19, 16)] 48983695500128173424640 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close51 : ∀ X, Inv P X 65537 65536 3 [] [(3967, 2048), (1663, 1024), (43, 32), (19, 16)] 48983695500128173424640 24503432901467112007415 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked51)
  have checked52 : searchFiltered []
      56 true 4097 4096 2 [] [(1663, 1024), (43, 32), (31, 16), (19, 16)] 12344681325637140480 6176816965330756745
      (filterLive 2 [] (genZ 4097 [(1663, 1024), (43, 32), (31, 16), (19, 16)] 12344681325637140480 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close52 : ∀ X, Inv P X 4097 4096 2 [] [(1663, 1024), (43, 32), (31, 16), (19, 16)] 12344681325637140480 6176816965330756745 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked52)
  have checked53 : searchFiltered []
      51 true 65537 65536 3 [] [(8191, 4096), (3967, 2048), (2063, 2048), (19, 16), (13, 8)] 497734633906533168977018880 248983654709727605000598265
      (filterLive 3 [] (genZ 65537 [(8191, 4096), (3967, 2048), (2063, 2048), (19, 16), (13, 8)] 497734633906533168977018880 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close53 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (3967, 2048), (2063, 2048), (19, 16), (13, 8)] 497734633906533168977018880 248983654709727605000598265 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked53)
  have checked54 : searchFiltered []
      53 true 32769 32768 3 [] [(8191, 4096), (5503, 4096), (7933, 4096), (6143, 4096), (19, 16), (13, 8)] 64700851575430089321081533135585280 32366004627929290805731624528983835
      (filterLive 3 [] (genZ 32769 [(8191, 4096), (5503, 4096), (7933, 4096), (6143, 4096), (19, 16), (13, 8)] 64700851575430089321081533135585280 8 1 (2 * 32768) [])) = true := by
    decide +kernel
  have close54 : ∀ X, Inv P X 32769 32768 3 [] [(8191, 4096), (5503, 4096), (7933, 4096), (6143, 4096), (19, 16), (13, 8)] 64700851575430089321081533135585280 32366004627929290805731624528983835 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked54)
  have checked55 : searchFiltered [
        (32366004627929290805731624528983835, 32769, 64700851575430089321081533135585280, 32768, 3, [], [(8191, 4096), (5503, 4096), (7933, 4096), (6143, 4096), (19, 16), (13, 8)])]
      52 true 4097 4096 2 [] [(3967, 2048), (43, 32), (19, 16), (13, 8)] 29437317007288565760 14734475587172045705
      (filterLive 2 [] (genZ 4097 [(3967, 2048), (43, 32), (19, 16), (13, 8)] 29437317007288565760 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close55 : ∀ X, Inv P X 4097 4096 2 [] [(3967, 2048), (43, 32), (19, 16), (13, 8)] 29437317007288565760 14734475587172045705 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close54) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked55)
  have checked56 : searchFiltered [
        (305207773334406738751540585, 65537, 610126325433814852294410240, 65536, 3, [], [(8191, 4096), (5503, 4096), (1823, 1024), (31, 16), (13, 8)]),
        (24503432901467112007415, 65537, 48983695500128173424640, 65536, 3, [], [(3967, 2048), (1663, 1024), (43, 32), (19, 16)]),
        (6176816965330756745, 4097, 12344681325637140480, 4096, 2, [], [(1663, 1024), (43, 32), (31, 16), (19, 16)]),
        (248983654709727605000598265, 65537, 497734633906533168977018880, 65536, 3, [], [(8191, 4096), (3967, 2048), (2063, 2048), (19, 16), (13, 8)]),
        (14734475587172045705, 4097, 29437317007288565760, 4096, 2, [], [(3967, 2048), (43, 32), (19, 16), (13, 8)])]
      66 true 1025 1024 2 [] [(43, 32), (31, 16), (19, 16), (13, 8)] 7418678681272320 3714261554618615
      (filterLive 2 [] (genZ 1025 [(43, 32), (31, 16), (19, 16), (13, 8)] 7418678681272320 8 1 (2 * 1024) [])) = true := by
    decide +kernel
  have close56 : ∀ X, Inv P X 1025 1024 2 [] [(43, 32), (31, 16), (19, 16), (13, 8)] 7418678681272320 3714261554618615 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close50
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close51
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close52
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close53
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close55) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked56)
  have checked57 : searchFiltered []
      59 true 513 512 2 [547] [(227, 128), (127, 64), (103, 64), (31, 16), (11, 8)] 511743153135503278080 256490231974053612535
      (filterLive 2 [547] (genZ 513 [(227, 128), (127, 64), (103, 64), (31, 16), (11, 8)] 511743153135503278080 8 1 (2 * 512) [])) = true := by
    decide +kernel
  have close57 : ∀ X, Inv P X 513 512 2 [547] [(227, 128), (127, 64), (103, 64), (31, 16), (11, 8)] 511743153135503278080 256490231974053612535 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked57)
  have checked58 : searchFiltered []
      59 true 262145 262144 3 [] [(131071, 65536), (126943, 65536), (8191, 4096), (1051, 1024), (823, 512), (127, 64), (19, 16)] 277809942327566331001512699136888079237775360 138968947963156148283163696471393911197282095
      (filterLive 3 [] (genZ 262145 [(131071, 65536), (126943, 65536), (8191, 4096), (1051, 1024), (823, 512), (127, 64), (19, 16)] 277809942327566331001512699136888079237775360 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close58 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (126943, 65536), (8191, 4096), (1051, 1024), (823, 512), (127, 64), (19, 16)] 277809942327566331001512699136888079237775360 138968947963156148283163696471393911197282095 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked58)
  have checked59 : searchFiltered []
      43 true 131073 131072 3 [] [(131071, 65536), (8191, 4096), (3967, 2048), (1051, 1024), (823, 512), (127, 64), (19, 16)] 2188444844400415387899488744146143805440 1094735022515271801384587543002717055665
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (8191, 4096), (3967, 2048), (1051, 1024), (823, 512), (127, 64), (19, 16)] 2188444844400415387899488744146143805440 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close59 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (8191, 4096), (3967, 2048), (1051, 1024), (823, 512), (127, 64), (19, 16)] 2188444844400415387899488744146143805440 1094735022515271801384587543002717055665 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked59)
  have checked60 : searchFiltered [
        (138968947963156148283163696471393911197282095, 262145, 277809942327566331001512699136888079237775360, 262144, 3, [], [(131071, 65536), (126943, 65536), (8191, 4096), (1051, 1024), (823, 512), (127, 64), (19, 16)]),
        (1094735022515271801384587543002717055665, 131073, 2188444844400415387899488744146143805440, 131072, 3, [], [(131071, 65536), (8191, 4096), (3967, 2048), (1051, 1024), (823, 512), (127, 64), (19, 16)])]
      52 true 513 512 2 [547] [(263, 256), (127, 64), (103, 64), (31, 16), (19, 16)] 592544703630582743040 297167096956722907915
      (filterLive 2 [547] (genZ 513 [(263, 256), (127, 64), (103, 64), (31, 16), (19, 16)] 592544703630582743040 8 1 (2 * 512) [])) = true := by
    decide +kernel
  have close60 : ∀ X, Inv P X 513 512 2 [547] [(263, 256), (127, 64), (103, 64), (31, 16), (19, 16)] 592544703630582743040 297167096956722907915 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close58
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close59) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked60)
  have checked61 : searchFiltered []
      48 true 1048577 1048576 3 [] [(1048447, 524288), (131071, 65536), (24481, 16384), (7927, 4096), (823, 512), (127, 64), (19, 16), (11, 8)] 54119559694632691827816379105913198654753104573505095889835786240 27072169892240259726931326743079787153388327101978646474112636205
      (filterLive 3 [] (genZ 1048577 [(1048447, 524288), (131071, 65536), (24481, 16384), (7927, 4096), (823, 512), (127, 64), (19, 16), (11, 8)] 54119559694632691827816379105913198654753104573505095889835786240 8 1 (2 * 1048576) [])) = true := by
    decide +kernel
  have close61 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048447, 524288), (131071, 65536), (24481, 16384), (7927, 4096), (823, 512), (127, 64), (19, 16), (11, 8)] 54119559694632691827816379105913198654753104573505095889835786240 27072169892240259726931326743079787153388327101978646474112636205 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked61)
  have checked62 : searchFiltered [
        (27072169892240259726931326743079787153388327101978646474112636205, 1048577, 54119559694632691827816379105913198654753104573505095889835786240, 1048576, 3, [], [(1048447, 524288), (131071, 65536), (24481, 16384), (7927, 4096), (823, 512), (127, 64), (19, 16), (11, 8)])]
      56 true 65537 65536 3 [] [(24481, 16384), (8191, 4096), (7927, 4096), (823, 512), (127, 64), (19, 16), (11, 8)] 393819696129792396960658849442061907079576853455831040 197001699413166873418872186265998143946996971358305965
      (filterLive 3 [] (genZ 65537 [(24481, 16384), (8191, 4096), (7927, 4096), (823, 512), (127, 64), (19, 16), (11, 8)] 393819696129792396960658849442061907079576853455831040 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close62 : ∀ X, Inv P X 65537 65536 3 [] [(24481, 16384), (8191, 4096), (7927, 4096), (823, 512), (127, 64), (19, 16), (11, 8)] 393819696129792396960658849442061907079576853455831040 197001699413166873418872186265998143946996971358305965 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close61) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked62)
  have checked63 : searchFiltered [
        (197001699413166873418872186265998143946996971358305965, 65537, 393819696129792396960658849442061907079576853455831040, 65536, 3, [], [(24481, 16384), (8191, 4096), (7927, 4096), (823, 512), (127, 64), (19, 16), (11, 8)])]
      36 true 2049 2048 2 [] [(1531, 1024), (991, 512), (823, 512), (127, 64), (19, 16), (11, 8)] 1079309667859301271791405629440 540371489920729766650777170745
      (filterLive 2 [] (genZ 2049 [(1531, 1024), (991, 512), (823, 512), (127, 64), (19, 16), (11, 8)] 1079309667859301271791405629440 8 1 (2 * 2048) [])) = true := by
    decide +kernel
  have close63 : ∀ X, Inv P X 2049 2048 2 [] [(1531, 1024), (991, 512), (823, 512), (127, 64), (19, 16), (11, 8)] 1079309667859301271791405629440 540371489920729766650777170745 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close62) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked63)
  have checked64 : searchFiltered []
      57 true 524289 524288 3 [] [(524287, 262144), (524221, 262144), (155383, 131072), (131071, 65536), (63487, 32768), (48991, 32768), (823, 512), (127, 64), (11, 8)] 480365369689179769340129146482049771462564978245976440264678624161830010880 240292754743412487987051773341118038122785464022047220453437468131504158365
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (524221, 262144), (155383, 131072), (131071, 65536), (63487, 32768), (48991, 32768), (823, 512), (127, 64), (11, 8)] 480365369689179769340129146482049771462564978245976440264678624161830010880 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close64 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (524221, 262144), (155383, 131072), (131071, 65536), (63487, 32768), (48991, 32768), (823, 512), (127, 64), (11, 8)] 480365369689179769340129146482049771462564978245976440264678624161830010880 240292754743412487987051773341118038122785464022047220453437468131504158365 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked64)
  have checked65 : searchFiltered [
        (240292754743412487987051773341118038122785464022047220453437468131504158365, 524289, 480365369689179769340129146482049771462564978245976440264678624161830010880, 524288, 3, [], [(524287, 262144), (524221, 262144), (155383, 131072), (131071, 65536), (63487, 32768), (48991, 32768), (823, 512), (127, 64), (11, 8)])]
      54 true 32769 32768 3 [] [(19423, 16384), (8191, 4096), (1531, 1024), (823, 512), (127, 64), (31, 16), (11, 8)] 105260780849609771645456250808282644480 52657556232143241087807837760262185945
      (filterLive 3 [] (genZ 32769 [(19423, 16384), (8191, 4096), (1531, 1024), (823, 512), (127, 64), (31, 16), (11, 8)] 105260780849609771645456250808282644480 8 1 (2 * 32768) [])) = true := by
    decide +kernel
  have close65 : ∀ X, Inv P X 32769 32768 3 [] [(19423, 16384), (8191, 4096), (1531, 1024), (823, 512), (127, 64), (31, 16), (11, 8)] 105260780849609771645456250808282644480 52657556232143241087807837760262185945 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close64) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked65)
  have checked66 : searchFiltered [
        (52657556232143241087807837760262185945, 32769, 105260780849609771645456250808282644480, 32768, 3, [], [(19423, 16384), (8191, 4096), (1531, 1024), (823, 512), (127, 64), (31, 16), (11, 8)])]
      56 true 4097 4096 2 [] [(1531, 1024), (607, 512), (823, 512), (127, 64), (31, 16), (11, 8)] 661512377075055618194732482560 330984353563958595718488135865
      (filterLive 2 [] (genZ 4097 [(1531, 1024), (607, 512), (823, 512), (127, 64), (31, 16), (11, 8)] 661512377075055618194732482560 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close66 : ∀ X, Inv P X 4097 4096 2 [] [(1531, 1024), (607, 512), (823, 512), (127, 64), (31, 16), (11, 8)] 661512377075055618194732482560 330984353563958595718488135865 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close65) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked66)
  have checked67 : searchFiltered []
      40 true 8388609 8388608 4 [] [(1048447, 524288), (131071, 65536), (98047, 65536), (7927, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)] 552244631294835986636795997244028397379964432264724480 276248597461520767061143907117123679638401735720624945
      (filterLive 4 [] (genZ 8388609 [(1048447, 524288), (131071, 65536), (98047, 65536), (7927, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)] 552244631294835986636795997244028397379964432264724480 8 1 (2 * 8388608) [])) = true := by
    decide +kernel
  have close67 : ∀ X, Inv P X 8388609 8388608 4 [] [(1048447, 524288), (131071, 65536), (98047, 65536), (7927, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)] 552244631294835986636795997244028397379964432264724480 276248597461520767061143907117123679638401735720624945 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked67)
  have checked68 : searchFiltered []
      54 true 262145 262144 3 [] [(210943, 131072), (262111, 131072), (131071, 65536), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (11, 8)] 297029749469285152081409857525508746371469120225935360 148583182438672138103707310087754806871396356019443665
      (filterLive 3 [] (genZ 262145 [(210943, 131072), (262111, 131072), (131071, 65536), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (11, 8)] 297029749469285152081409857525508746371469120225935360 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close68 : ∀ X, Inv P X 262145 262144 3 [] [(210943, 131072), (262111, 131072), (131071, 65536), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (11, 8)] 297029749469285152081409857525508746371469120225935360 148583182438672138103707310087754806871396356019443665 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked68)
  have checked69 : searchFiltered []
      55 true 2097153 2097152 3 [] [(524287, 262144), (308101, 262144), (524221, 262144), (131071, 65536), (7927, 4096), (383, 256), (103, 64), (11, 8)] 119237386947076628981021947356420744648132734611021849765273927680 59645976024160676980475038629636631192745429879730826307510717185
      (filterLive 3 [] (genZ 2097153 [(524287, 262144), (308101, 262144), (524221, 262144), (131071, 65536), (7927, 4096), (383, 256), (103, 64), (11, 8)] 119237386947076628981021947356420744648132734611021849765273927680 8 1 (2 * 2097152) [])) = true := by
    decide +kernel
  have close69 : ∀ X, Inv P X 2097153 2097152 3 [] [(524287, 262144), (308101, 262144), (524221, 262144), (131071, 65536), (7927, 4096), (383, 256), (103, 64), (11, 8)] 119237386947076628981021947356420744648132734611021849765273927680 59645976024160676980475038629636631192745429879730826307510717185 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked69)
  have checked70 : searchFiltered []
      50 true 524289 524288 3 [] [(524287, 262144), (308101, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (7927, 4096), (383, 256), (11, 8)] 183053265111247663202685126370863784882200260721216092897280 91568606668415733064158365421170125685850854046144159138805
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (308101, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (7927, 4096), (383, 256), (11, 8)] 183053265111247663202685126370863784882200260721216092897280 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close70 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (308101, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (7927, 4096), (383, 256), (11, 8)] 183053265111247663202685126370863784882200260721216092897280 91568606668415733064158365421170125685850854046144159138805 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked70)
  have checked71 : searchFiltered [
        (148583182438672138103707310087754806871396356019443665, 262145, 297029749469285152081409857525508746371469120225935360, 262144, 3, [], [(210943, 131072), (262111, 131072), (131071, 65536), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (11, 8)]),
        (59645976024160676980475038629636631192745429879730826307510717185, 2097153, 119237386947076628981021947356420744648132734611021849765273927680, 2097152, 3, [], [(524287, 262144), (308101, 262144), (524221, 262144), (131071, 65536), (7927, 4096), (383, 256), (103, 64), (11, 8)]),
        (91568606668415733064158365421170125685850854046144159138805, 524289, 183053265111247663202685126370863784882200260721216092897280, 524288, 3, [], [(524287, 262144), (308101, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (7927, 4096), (383, 256), (11, 8)])]
      49 true 131073 131072 3 [] [(131071, 65536), (8191, 4096), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (103, 64), (11, 8)] 5372122009877101031173767376210825964421120 2687319419728426460151481817589710627101105
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (8191, 4096), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (103, 64), (11, 8)] 5372122009877101031173767376210825964421120 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close71 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (8191, 4096), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (103, 64), (11, 8)] 5372122009877101031173767376210825964421120 2687319419728426460151481817589710627101105 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close68
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close69
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close70) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked71)
  have checked72 : searchFiltered [
        (276248597461520767061143907117123679638401735720624945, 8388609, 552244631294835986636795997244028397379964432264724480, 8388608, 4, [], [(1048447, 524288), (131071, 65536), (98047, 65536), (7927, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)]),
        (2687319419728426460151481817589710627101105, 131073, 5372122009877101031173767376210825964421120, 131072, 3, [], [(131071, 65536), (8191, 4096), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (103, 64), (11, 8)])]
      48 true 65537 65536 3 [] [(8191, 4096), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (103, 64), (11, 8)] 40986038283364113091840876588522536960 20502776508368948586273712854786418255
      (filterLive 3 [] (genZ 65537 [(8191, 4096), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (103, 64), (11, 8)] 40986038283364113091840876588522536960 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close72 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (103, 64), (11, 8)] 40986038283364113091840876588522536960 20502776508368948586273712854786418255 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close67
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close71) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked72)
  have checked73 : searchFiltered []
      50 true 65537 65536 3 [] [(13183, 8192), (16381, 8192), (1213, 1024), (991, 512), (383, 256), (127, 64), (11, 8)] 1116571184714935261659985239122295033692160 558545403114632269200912850622621550743995
      (filterLive 3 [] (genZ 65537 [(13183, 8192), (16381, 8192), (1213, 1024), (991, 512), (383, 256), (127, 64), (11, 8)] 1116571184714935261659985239122295033692160 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close73 : ∀ X, Inv P X 65537 65536 3 [] [(13183, 8192), (16381, 8192), (1213, 1024), (991, 512), (383, 256), (127, 64), (11, 8)] 1116571184714935261659985239122295033692160 558545403114632269200912850622621550743995 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked73)
  have checked74 : searchFiltered []
      45 true 8193 8192 2 [] [(8191, 4096), (7927, 4096), (1531, 1024), (607, 512), (127, 64), (103, 64), (11, 8)] 51722084555283213555766246238563860480 25877783045600049699575477642768348185
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (7927, 4096), (1531, 1024), (607, 512), (127, 64), (103, 64), (11, 8)] 51722084555283213555766246238563860480 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close74 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (7927, 4096), (1531, 1024), (607, 512), (127, 64), (103, 64), (11, 8)] 51722084555283213555766246238563860480 25877783045600049699575477642768348185 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked74)
  have checked75 : searchFiltered []
      46 true 536870913 536870912 4 [] [(6749383, 4194304), (1048573, 524288), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (31, 16), (11, 8)] 72788198559167187542496768275882718613708896444560499357599662080 36410740458968045211105711680458825857900213821480501577849538195
      (filterLive 4 [] (genZ 536870913 [(6749383, 4194304), (1048573, 524288), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (31, 16), (11, 8)] 72788198559167187542496768275882718613708896444560499357599662080 8 1 (2 * 536870912) [])) = true := by
    decide +kernel
  have close75 : ∀ X, Inv P X 536870913 536870912 4 [] [(6749383, 4194304), (1048573, 524288), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (31, 16), (11, 8)] 72788198559167187542496768275882718613708896444560499357599662080 36410740458968045211105711680458825857900213821480501577849538195 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked75)
  have checked76 : searchFiltered []
      51 true 16777217 16777216 4 [] [(12535807, 8388608), (1048573, 524288), (131071, 65536), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 135191431070390498293285924719493925824857630521673246674213928960 67626628259311233920744378889726292373872768181152561951680218155
      (filterLive 4 [] (genZ 16777217 [(12535807, 8388608), (1048573, 524288), (131071, 65536), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 135191431070390498293285924719493925824857630521673246674213928960 8 1 (2 * 16777216) [])) = true := by
    decide +kernel
  have close76 : ∀ X, Inv P X 16777217 16777216 4 [] [(12535807, 8388608), (1048573, 524288), (131071, 65536), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 135191431070390498293285924719493925824857630521673246674213928960 67626628259311233920744378889726292373872768181152561951680218155 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked76)
  have checked77 : searchFiltered [
        (36410740458968045211105711680458825857900213821480501577849538195, 536870913, 72788198559167187542496768275882718613708896444560499357599662080, 536870912, 4, [], [(6749383, 4194304), (1048573, 524288), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (31, 16), (11, 8)]),
        (67626628259311233920744378889726292373872768181152561951680218155, 16777217, 135191431070390498293285924719493925824857630521673246674213928960, 16777216, 4, [], [(12535807, 8388608), (1048573, 524288), (131071, 65536), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])]
      43 true 4194305 4194304 3 [] [(1048573, 524288), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 10784421001852493137521404660911680030904879088900631429120 5394676885126839773517921813069257717023943347337156830165
      (filterLive 3 [] (genZ 4194305 [(1048573, 524288), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 10784421001852493137521404660911680030904879088900631429120 8 1 (2 * 4194304) [])) = true := by
    decide +kernel
  have close77 : ∀ X, Inv P X 4194305 4194304 3 [] [(1048573, 524288), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 10784421001852493137521404660911680030904879088900631429120 5394676885126839773517921813069257717023943347337156830165 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close75
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close76) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked77)
  have checked78 : searchFiltered []
      57 true 268435457 268435456 4 [] [(67108351, 33554432), (13663231, 8388608), (16777183, 8388608), (1048447, 524288), (6121, 4096), (127, 64), (103, 64), (31, 16)] 165879886006622454703447456892532282946858764249448661674704640647793125611274240 82977867270148408603980138981866441396455581032417028914835830162358767083452505
      (filterLive 4 [] (genZ 268435457 [(67108351, 33554432), (13663231, 8388608), (16777183, 8388608), (1048447, 524288), (6121, 4096), (127, 64), (103, 64), (31, 16)] 165879886006622454703447456892532282946858764249448661674704640647793125611274240 8 1 (2 * 268435456) [])) = true := by
    decide +kernel
  have close78 : ∀ X, Inv P X 268435457 268435456 4 [] [(67108351, 33554432), (13663231, 8388608), (16777183, 8388608), (1048447, 524288), (6121, 4096), (127, 64), (103, 64), (31, 16)] 165879886006622454703447456892532282946858764249448661674704640647793125611274240 82977867270148408603980138981866441396455581032417028914835830162358767083452505 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked78)
  have checked79 : searchFiltered []
      35 true 16777217 16777216 4 [] [(16777183, 8388608), (1048447, 524288), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 180910474088803883600768666782776465680674538735995027529568092160 90496605649318920109127648666130200109208169132848955476459414105
      (filterLive 4 [] (genZ 16777217 [(16777183, 8388608), (1048447, 524288), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 180910474088803883600768666782776465680674538735995027529568092160 8 1 (2 * 16777216) [])) = true := by
    decide +kernel
  have close79 : ∀ X, Inv P X 16777217 16777216 4 [] [(16777183, 8388608), (1048447, 524288), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 180910474088803883600768666782776465680674538735995027529568092160 90496605649318920109127648666130200109208169132848955476459414105 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked79)
  have checked80 : searchFiltered []
      44 true 16777217 16777216 4 [] [(12535807, 8388608), (1048447, 524288), (524287, 262144), (131071, 65536), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 135175186036358690139750786496998750248642759600359413955606609920 67618502019973893348868111055498150401078210273605042396240671545
      (filterLive 4 [] (genZ 16777217 [(12535807, 8388608), (1048447, 524288), (524287, 262144), (131071, 65536), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 135175186036358690139750786496998750248642759600359413955606609920 8 1 (2 * 16777216) [])) = true := by
    decide +kernel
  have close80 : ∀ X, Inv P X 16777217 16777216 4 [] [(12535807, 8388608), (1048447, 524288), (524287, 262144), (131071, 65536), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 135175186036358690139750786496998750248642759600359413955606609920 67618502019973893348868111055498150401078210273605042396240671545 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked80)
  have checked81 : searchFiltered [
        (82977867270148408603980138981866441396455581032417028914835830162358767083452505, 268435457, 165879886006622454703447456892532282946858764249448661674704640647793125611274240, 268435456, 4, [], [(67108351, 33554432), (13663231, 8388608), (16777183, 8388608), (1048447, 524288), (6121, 4096), (127, 64), (103, 64), (31, 16)]),
        (90496605649318920109127648666130200109208169132848955476459414105, 16777217, 180910474088803883600768666782776465680674538735995027529568092160, 16777216, 4, [], [(16777183, 8388608), (1048447, 524288), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]),
        (67618502019973893348868111055498150401078210273605042396240671545, 16777217, 135175186036358690139750786496998750248642759600359413955606609920, 16777216, 4, [], [(12535807, 8388608), (1048447, 524288), (524287, 262144), (131071, 65536), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])]
      68 true 8388609 8388608 4 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 10783125111389604095703347282999129393864580536041985802240 5394028642908581262368518521025263902122791956960173556935
      (filterLive 4 [] (genZ 8388609 [(1048447, 524288), (524287, 262144), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 10783125111389604095703347282999129393864580536041985802240 8 1 (2 * 8388608) [])) = true := by
    decide +kernel
  have close81 : ∀ X, Inv P X 8388609 8388608 4 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 10783125111389604095703347282999129393864580536041985802240 5394028642908581262368518521025263902122791956960173556935 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close78
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close79
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close80) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked81)
  have checked82 : searchFiltered []
      46 true 4194305 4194304 3 [] [(4194271, 2097152), (1554733, 1048576), (524287, 262144), (8191, 4096), (1213, 1024), (103, 64), (31, 16), (11, 8)] 67067240242821692580486346479284489002365329612034168922035978240 33548960736647507974767548998719519260010027414839663010908567515
      (filterLive 3 [] (genZ 4194305 [(4194271, 2097152), (1554733, 1048576), (524287, 262144), (8191, 4096), (1213, 1024), (103, 64), (31, 16), (11, 8)] 67067240242821692580486346479284489002365329612034168922035978240 8 1 (2 * 4194304) [])) = true := by
    decide +kernel
  have close82 : ∀ X, Inv P X 4194305 4194304 3 [] [(4194271, 2097152), (1554733, 1048576), (524287, 262144), (8191, 4096), (1213, 1024), (103, 64), (31, 16), (11, 8)] 67067240242821692580486346479284489002365329612034168922035978240 33548960736647507974767548998719519260010027414839663010908567515 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked82)
  have checked83 : searchFiltered [
        (33548960736647507974767548998719519260010027414839663010908567515, 4194305, 67067240242821692580486346479284489002365329612034168922035978240, 4194304, 3, [], [(4194271, 2097152), (1554733, 1048576), (524287, 262144), (8191, 4096), (1213, 1024), (103, 64), (31, 16), (11, 8)])]
      53 true 1048577 1048576 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 10284844943563823952836332639290770161099625862266880 5144779509988183725422952730109642072630082357010105
      (filterLive 3 [] (genZ 1048577 [(524287, 262144), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 10284844943563823952836332639290770161099625862266880 8 1 (2 * 1048576) [])) = true := by
    decide +kernel
  have close83 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 10284844943563823952836332639290770161099625862266880 5144779509988183725422952730109642072630082357010105 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close82) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked83)
  have checked84 : searchFiltered []
      50 true 33554433 33554432 4 [] [(33554167, 16777216), (2096893, 1048576), (783487, 524288), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 4755395237746439238971940523324497706142406363412257758644966880252541020405760 2378784900360549539424301249406509337359373811749381684453359257494241278590435
      (filterLive 4 [] (genZ 33554433 [(33554167, 16777216), (2096893, 1048576), (783487, 524288), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 4755395237746439238971940523324497706142406363412257758644966880252541020405760 8 1 (2 * 33554432) [])) = true := by
    decide +kernel
  have close84 : ∀ X, Inv P X 33554433 33554432 4 [] [(33554167, 16777216), (2096893, 1048576), (783487, 524288), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 4755395237746439238971940523324497706142406363412257758644966880252541020405760 2378784900360549539424301249406509337359373811749381684453359257494241278590435 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked84)
  have checked85 : searchFiltered [
        (2378784900360549539424301249406509337359373811749381684453359257494241278590435, 33554433, 4755395237746439238971940523324497706142406363412257758644966880252541020405760, 33554432, 4, [], [(33554167, 16777216), (2096893, 1048576), (783487, 524288), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])]
      51 true 2097153 2097152 3 [] [(2096893, 1048576), (783487, 524288), (131071, 65536), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 33789639061513461971509764874081337142452896922759539242628546560 16902549783760560822177639003047004368019996545992053621637830955
      (filterLive 3 [] (genZ 2097153 [(2096893, 1048576), (783487, 524288), (131071, 65536), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 33789639061513461971509764874081337142452896922759539242628546560 8 1 (2 * 2097152) [])) = true := by
    decide +kernel
  have close85 : ∀ X, Inv P X 2097153 2097152 3 [] [(2096893, 1048576), (783487, 524288), (131071, 65536), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 33789639061513461971509764874081337142452896922759539242628546560 16902549783760560822177639003047004368019996545992053621637830955 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close84) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked85)
  have checked86 : searchFiltered [
        (5394676885126839773517921813069257717023943347337156830165, 4194305, 10784421001852493137521404660911680030904879088900631429120, 4194304, 3, [], [(1048573, 524288), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]),
        (5394028642908581262368518521025263902122791956960173556935, 8388609, 10783125111389604095703347282999129393864580536041985802240, 8388608, 4, [], [(1048447, 524288), (524287, 262144), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]),
        (5144779509988183725422952730109642072630082357010105, 1048577, 10284844943563823952836332639290770161099625862266880, 1048576, 3, [], [(524287, 262144), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]),
        (16902549783760560822177639003047004368019996545992053621637830955, 2097153, 33789639061513461971509764874081337142452896922759539242628546560, 2097152, 3, [], [(2096893, 1048576), (783487, 524288), (131071, 65536), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])]
      61 true 262145 262144 3 [] [(131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 19616784941795013337776818541127720186423541760 9812906881132249560685183363519679245585113415
      (filterLive 3 [] (genZ 262145 [(131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 19616784941795013337776818541127720186423541760 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close86 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 19616784941795013337776818541127720186423541760 9812906881132249560685183363519679245585113415 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close77
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close81
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close83
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close85) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked86)
  have checked87 : searchFiltered []
      42 true 262145 262144 3 [] [(262111, 131072), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 39228780629453846252375468913666297863035944960 19623492881876655130431247923610155158193343015
      (filterLive 3 [] (genZ 262145 [(262111, 131072), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 39228780629453846252375468913666297863035944960 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close87 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 39228780629453846252375468913666297863035944960 19623492881876655130431247923610155158193343015 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked87)
  have checked88 : searchFiltered []
      42 true 524289 524288 3 [] [(524287, 262144), (308101, 262144), (253951, 131072), (8191, 4096), (6121, 4096), (103, 64), (11, 8)] 6139513762553683744563760782734606932089289046868791132160 3071165279314770540182611699693142459834357748374481695005
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (308101, 262144), (253951, 131072), (8191, 4096), (6121, 4096), (103, 64), (11, 8)] 6139513762553683744563760782734606932089289046868791132160 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close88 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (308101, 262144), (253951, 131072), (8191, 4096), (6121, 4096), (103, 64), (11, 8)] 6139513762553683744563760782734606932089289046868791132160 3071165279314770540182611699693142459834357748374481695005 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked88)
  have checked89 : searchFiltered [
        (3071165279314770540182611699693142459834357748374481695005, 524289, 6139513762553683744563760782734606932089289046868791132160, 524288, 3, [], [(524287, 262144), (308101, 262144), (253951, 131072), (8191, 4096), (6121, 4096), (103, 64), (11, 8)])]
      42 true 262145 262144 3 [] [(253951, 131072), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)] 38007520824727838341942585923434957861195612160 19012577270108688483230943537084374606858764615
      (filterLive 3 [] (genZ 262145 [(253951, 131072), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)] 38007520824727838341942585923434957861195612160 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close89 : ∀ X, Inv P X 262145 262144 3 [] [(253951, 131072), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)] 38007520824727838341942585923434957861195612160 19012577270108688483230943537084374606858764615 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close88) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked89)
  have checked90 : searchFiltered []
      44 true 262145 262144 3 [] [(8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 149664191755638224317755268410703431598080 74867109285290030294154949329139773447865
      (filterLive 3 [] (genZ 262145 [(8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 149664191755638224317755268410703431598080 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close90 : ∀ X, Inv P X 262145 262144 3 [] [(8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 149664191755638224317755268410703431598080 74867109285290030294154949329139773447865 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked90)
  have checked91 : searchFiltered [
        (19623492881876655130431247923610155158193343015, 262145, 39228780629453846252375468913666297863035944960, 262144, 3, [], [(262111, 131072), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]),
        (19012577270108688483230943537084374606858764615, 262145, 38007520824727838341942585923434957861195612160, 262144, 3, [], [(253951, 131072), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)]),
        (74867109285290030294154949329139773447865, 262145, 149664191755638224317755268410703431598080, 262144, 3, [], [(8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])]
      63 true 131073 131072 3 [] [(8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 149664191755638224317755268410703431598080 74867109285290030294154949329139773447865
      (filterLive 3 [] (genZ 131073 [(8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 149664191755638224317755268410703431598080 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close91 : ∀ X, Inv P X 131073 131072 3 [] [(8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 149664191755638224317755268410703431598080 74867109285290030294154949329139773447865 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close87
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close89
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close90) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked91)
  have checked92 : searchFiltered []
      41 true 2097153 2097152 3 [] [(524287, 262144), (131071, 65536), (24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 376276480930880151899328272614108623864603322276286300160 188224387605859810071838943001361369860514992346896103255
      (filterLive 3 [] (genZ 2097153 [(524287, 262144), (131071, 65536), (24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 376276480930880151899328272614108623864603322276286300160 8 1 (2 * 2097152) [])) = true := by
    decide +kernel
  have close92 : ∀ X, Inv P X 2097153 2097152 3 [] [(524287, 262144), (131071, 65536), (24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 376276480930880151899328272614108623864603322276286300160 188224387605859810071838943001361369860514992346896103255 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked92)
  have checked93 : searchFiltered [
        (188224387605859810071838943001361369860514992346896103255, 2097153, 376276480930880151899328272614108623864603322276286300160, 2097152, 3, [], [(524287, 262144), (131071, 65536), (24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])]
      53 true 65537 65536 3 [] [(24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 5475543452934364204692658278714350655567298560 2739051453942107242143524445992061675818153815
      (filterLive 3 [] (genZ 65537 [(24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 5475543452934364204692658278714350655567298560 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close93 : ∀ X, Inv P X 65537 65536 3 [] [(24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 5475543452934364204692658278714350655567298560 2739051453942107242143524445992061675818153815 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close92) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked93)
  have checked94 : searchFiltered []
      44 true 131073 131072 3 [] [(131071, 65536), (26161, 16384), (12241, 8192), (1213, 1024), (31, 16), (11, 8)] 766939672736514407097069270597004757417201888133120 383647162510643249572393906535461138096968635483065
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (26161, 16384), (12241, 8192), (1213, 1024), (31, 16), (11, 8)] 766939672736514407097069270597004757417201888133120 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close94 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (26161, 16384), (12241, 8192), (1213, 1024), (31, 16), (11, 8)] 766939672736514407097069270597004757417201888133120 383647162510643249572393906535461138096968635483065 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked94)
  have checked95 : searchFiltered [
        (2739051453942107242143524445992061675818153815, 65537, 5475543452934364204692658278714350655567298560, 65536, 3, [], [(24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]),
        (383647162510643249572393906535461138096968635483065, 131073, 766939672736514407097069270597004757417201888133120, 131072, 3, [], [(131071, 65536), (26161, 16384), (12241, 8192), (1213, 1024), (31, 16), (11, 8)])]
      46 true 8193 8192 2 [] [(6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 18269554657670681679413484913415946240 9140167169489687497760340535849075015
      (filterLive 2 [] (genZ 8193 [(6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 18269554657670681679413484913415946240 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close95 : ∀ X, Inv P X 8193 8192 2 [] [(6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 18269554657670681679413484913415946240 9140167169489687497760340535849075015 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close93
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close94) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked95)
  have checked96 : searchFiltered []
      51 true 16385 16384 2 [] [(16381, 8192), (7933, 4096), (1531, 1024), (1213, 1024), (127, 64), (103, 64), (11, 8)] 4117657067426380471094603963344876953120276480 2059896600008307003371410784400187226372249515
      (filterLive 2 [] (genZ 16385 [(16381, 8192), (7933, 4096), (1531, 1024), (1213, 1024), (127, 64), (103, 64), (11, 8)] 4117657067426380471094603963344876953120276480 8 1 (2 * 16384) [])) = true := by
    decide +kernel
  have close96 : ∀ X, Inv P X 16385 16384 2 [] [(16381, 8192), (7933, 4096), (1531, 1024), (1213, 1024), (127, 64), (103, 64), (11, 8)] 4117657067426380471094603963344876953120276480 2059896600008307003371410784400187226372249515 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked96)
  have checked97 : searchFiltered []
      56 true 32769 32768 3 [] [(13183, 8192), (8191, 4096), (7933, 4096), (1531, 1024), (1213, 1024), (127, 64), (11, 8)] 3313831691914869987236677979046444741175541760 1657750862457085112352439312053456333878601145
      (filterLive 3 [] (genZ 32769 [(13183, 8192), (8191, 4096), (7933, 4096), (1531, 1024), (1213, 1024), (127, 64), (11, 8)] 3313831691914869987236677979046444741175541760 8 1 (2 * 32768) [])) = true := by
    decide +kernel
  have close97 : ∀ X, Inv P X 32769 32768 3 [] [(13183, 8192), (8191, 4096), (7933, 4096), (1531, 1024), (1213, 1024), (127, 64), (11, 8)] 3313831691914869987236677979046444741175541760 1657750862457085112352439312053456333878601145 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked97)
  have checked98 : searchFiltered [
        (9812906881132249560685183363519679245585113415, 262145, 19616784941795013337776818541127720186423541760, 262144, 3, [], [(131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]),
        (74867109285290030294154949329139773447865, 131073, 149664191755638224317755268410703431598080, 131072, 3, [], [(8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]),
        (9140167169489687497760340535849075015, 8193, 18269554657670681679413484913415946240, 8192, 2, [], [(6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]),
        (2059896600008307003371410784400187226372249515, 16385, 4117657067426380471094603963344876953120276480, 16384, 2, [], [(16381, 8192), (7933, 4096), (1531, 1024), (1213, 1024), (127, 64), (103, 64), (11, 8)]),
        (1657750862457085112352439312053456333878601145, 32769, 3313831691914869987236677979046444741175541760, 32768, 3, [], [(13183, 8192), (8191, 4096), (7933, 4096), (1531, 1024), (1213, 1024), (127, 64), (11, 8)])]
      57 true 2049 2048 2 [] [(1531, 1024), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 974606827389705728748064604160 487829916006174698185329415315
      (filterLive 2 [] (genZ 2049 [(1531, 1024), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 974606827389705728748064604160 8 1 (2 * 2048) [])) = true := by
    decide +kernel
  have close98 : ∀ X, Inv P X 2049 2048 2 [] [(1531, 1024), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 974606827389705728748064604160 487829916006174698185329415315 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close86
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close91
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close95
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close96
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close97) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked98)
  have checked99 : searchFiltered [
        (540371489920729766650777170745, 2049, 1079309667859301271791405629440, 2048, 2, [], [(1531, 1024), (991, 512), (823, 512), (127, 64), (19, 16), (11, 8)]),
        (330984353563958595718488135865, 4097, 661512377075055618194732482560, 4096, 2, [], [(1531, 1024), (607, 512), (823, 512), (127, 64), (31, 16), (11, 8)]),
        (20502776508368948586273712854786418255, 65537, 40986038283364113091840876588522536960, 65536, 3, [], [(8191, 4096), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (103, 64), (11, 8)]),
        (558545403114632269200912850622621550743995, 65537, 1116571184714935261659985239122295033692160, 65536, 3, [], [(13183, 8192), (16381, 8192), (1213, 1024), (991, 512), (383, 256), (127, 64), (11, 8)]),
        (25877783045600049699575477642768348185, 8193, 51722084555283213555766246238563860480, 8192, 2, [], [(8191, 4096), (7927, 4096), (1531, 1024), (607, 512), (127, 64), (103, 64), (11, 8)]),
        (487829916006174698185329415315, 2049, 974606827389705728748064604160, 2048, 2, [], [(1531, 1024), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])]
      48 true 513 512 2 [547] [(383, 256), (127, 64), (103, 64), (31, 16), (19, 16), (11, 8)] 861883205280847626240 432756646898953892515
      (filterLive 2 [547] (genZ 513 [(383, 256), (127, 64), (103, 64), (31, 16), (19, 16), (11, 8)] 861883205280847626240 8 1 (2 * 512) [])) = true := by
    decide +kernel
  have close99 : ∀ X, Inv P X 513 512 2 [547] [(383, 256), (127, 64), (103, 64), (31, 16), (19, 16), (11, 8)] 861883205280847626240 432756646898953892515 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close63
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close66
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close72
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close73
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close74
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close98) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked99)
  have checked100 : searchFiltered [
        (256490231974053612535, 513, 511743153135503278080, 512, 2, [547], [(227, 128), (127, 64), (103, 64), (31, 16), (11, 8)]),
        (297167096956722907915, 513, 592544703630582743040, 512, 2, [547], [(263, 256), (127, 64), (103, 64), (31, 16), (19, 16)]),
        (432756646898953892515, 513, 861883205280847626240, 512, 2, [547], [(383, 256), (127, 64), (103, 64), (31, 16), (19, 16), (11, 8)])]
      81 true 129 128 2 [137, 547] [(127, 64), (103, 64), (31, 16), (19, 16), (11, 8)] 2244487513752207360 1129912916185258205
      (filterLive 2 [137, 547] (genZ 129 [(127, 64), (103, 64), (31, 16), (19, 16), (11, 8)] 2244487513752207360 8 1 (2 * 128) [])) = true := by
    decide +kernel
  have close100 : ∀ X, Inv P X 129 128 2 [137, 547] [(127, 64), (103, 64), (31, 16), (19, 16), (11, 8)] 2244487513752207360 1129912916185258205 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close57
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close60
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close99) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked100)
  have checked101 : searchFiltered []
      47 true 262145 262144 3 [] [(131071, 65536), (67231, 65536), (8191, 4096), (991, 512), (823, 512), (151, 128)] 30197210419502309668012337081773216235520 15105606468918567915320671510491898698445
      (filterLive 3 [] (genZ 262145 [(131071, 65536), (67231, 65536), (8191, 4096), (991, 512), (823, 512), (151, 128)] 30197210419502309668012337081773216235520 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close101 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (67231, 65536), (8191, 4096), (991, 512), (823, 512), (151, 128)] 30197210419502309668012337081773216235520 15105606468918567915320671510491898698445 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked101)
  have checked102 : searchFiltered [
        (15105606468918567915320671510491898698445, 262145, 30197210419502309668012337081773216235520, 262144, 3, [], [(131071, 65536), (67231, 65536), (8191, 4096), (991, 512), (823, 512), (151, 128)])]
      55 true 65537 65536 3 [] [(8191, 4096), (991, 512), (823, 512), (151, 128), (191, 128), (11, 8)] 3426737744430575317228065914880 1714201940383297411428327390445
      (filterLive 3 [] (genZ 65537 [(8191, 4096), (991, 512), (823, 512), (151, 128), (191, 128), (11, 8)] 3426737744430575317228065914880 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close102 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (991, 512), (823, 512), (151, 128), (191, 128), (11, 8)] 3426737744430575317228065914880 1714201940383297411428327390445 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close101) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked102)
  have checked103 : searchFiltered []
      51 true 129 128 2 [137, 547] [(127, 64), (31, 16), (19, 16), (11, 8), (13, 8)] 21581610709155840 10970028312478235
      (filterLive 2 [137, 547] (genZ 129 [(127, 64), (31, 16), (19, 16), (11, 8), (13, 8)] 21581610709155840 8 1 (2 * 128) [])) = true := by
    decide +kernel
  have close103 : ∀ X, Inv P X 129 128 2 [137, 547] [(127, 64), (31, 16), (19, 16), (11, 8), (13, 8)] 21581610709155840 10970028312478235 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked103)
  have checked104 : searchFiltered [
        (1129912916185258205, 129, 2244487513752207360, 128, 2, [137, 547], [(127, 64), (103, 64), (31, 16), (19, 16), (11, 8)]),
        (1714201940383297411428327390445, 65537, 3426737744430575317228065914880, 65536, 3, [], [(8191, 4096), (991, 512), (823, 512), (151, 128), (191, 128), (11, 8)]),
        (10970028312478235, 129, 21581610709155840, 128, 2, [137, 547], [(127, 64), (31, 16), (19, 16), (11, 8), (13, 8)])]
      55 true 65 64 1 [137, 547] [(31, 16), (19, 16), (11, 8), (13, 8)] 168606333665280 86378175688805
      (filterLive 1 [137, 547] (genZ 65 [(31, 16), (19, 16), (11, 8), (13, 8)] 168606333665280 8 1 (2 * 64) [])) = true := by
    decide +kernel
  have close104 : ∀ X, Inv P X 65 64 1 [137, 547] [(31, 16), (19, 16), (11, 8), (13, 8)] 168606333665280 86378175688805 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close100
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close102
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close103) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked104)
  have checked105 : searchFiltered []
      58 true 4097 4096 2 [] [(1663, 1024), (607, 512), (751, 512), (127, 64), (43, 32)] 1083683676860642077767106560 542167206625689948352584535
      (filterLive 2 [] (genZ 4097 [(1663, 1024), (607, 512), (751, 512), (127, 64), (43, 32)] 1083683676860642077767106560 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close105 : ∀ X, Inv P X 4097 4096 2 [] [(1663, 1024), (607, 512), (751, 512), (127, 64), (43, 32)] 1083683676860642077767106560 542167206625689948352584535 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked105)
  have checked106 : searchFiltered [
        (542167206625689948352584535, 4097, 1083683676860642077767106560, 4096, 2, [], [(1663, 1024), (607, 512), (751, 512), (127, 64), (43, 32)])]
      58 true 65 64 1 [137, 547] [(43, 32), (47, 32), (19, 16), (13, 8)] 11128018021908480 5631299776357255
      (filterLive 1 [137, 547] (genZ 65 [(43, 32), (47, 32), (19, 16), (13, 8)] 11128018021908480 8 1 (2 * 64) [])) = true := by
    decide +kernel
  have close106 : ∀ X, Inv P X 65 64 1 [137, 547] [(43, 32), (47, 32), (19, 16), (13, 8)] 11128018021908480 5631299776357255 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close105) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked106)
  have checked107 : searchFiltered []
      68 true 65 64 1 [137, 547] [(37, 32), (11, 8), (13, 8)] 200220021227520 103096532273735
      (filterLive 1 [137, 547] (genZ 65 [(37, 32), (11, 8), (13, 8)] 200220021227520 8 1 (2 * 64) [])) = true := by
    decide +kernel
  have close107 : ∀ X, Inv P X 65 64 1 [137, 547] [(37, 32), (11, 8), (13, 8)] 200220021227520 103096532273735 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked107)
  have checked108 : searchFiltered []
      66 true 2097153 2097152 3 [] [(1685503, 1048576), (524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (127, 64), (61, 32), (59, 32)] 1294955808553552982109836611944164651522823449676349440 647774116553992659743379717858352015484280753493142935
      (filterLive 3 [] (genZ 2097153 [(1685503, 1048576), (524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (127, 64), (61, 32), (59, 32)] 1294955808553552982109836611944164651522823449676349440 8 1 (2 * 2097152) [])) = true := by
    decide +kernel
  have close108 : ∀ X, Inv P X 2097153 2097152 3 [] [(1685503, 1048576), (524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (127, 64), (61, 32), (59, 32)] 1294955808553552982109836611944164651522823449676349440 647774116553992659743379717858352015484280753493142935 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked108)
  have checked109 : searchFiltered [
        (647774116553992659743379717858352015484280753493142935, 2097153, 1294955808553552982109836611944164651522823449676349440, 2097152, 3, [], [(1685503, 1048576), (524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (127, 64), (61, 32), (59, 32)])]
      44 true 1048577 1048576 3 [] [(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (823, 512), (127, 64), (61, 32), (59, 32)] 768289964635831764332707968621946107231322767360 384320951403819904054385971344074745333755415145
      (filterLive 3 [] (genZ 1048577 [(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (823, 512), (127, 64), (61, 32), (59, 32)] 768289964635831764332707968621946107231322767360 8 1 (2 * 1048576) [])) = true := by
    decide +kernel
  have close109 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (823, 512), (127, 64), (61, 32), (59, 32)] 768289964635831764332707968621946107231322767360 384320951403819904054385971344074745333755415145 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close108) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked109)
  have checked110 : searchFiltered [
        (384320951403819904054385971344074745333755415145, 1048577, 768289964635831764332707968621946107231322767360, 1048576, 3, [], [(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (823, 512), (127, 64), (61, 32), (59, 32)])]
      59 true 4097 4096 2 [] [(823, 512), (127, 64), (43, 32), (61, 32), (59, 32)] 15135961909539605588213760 7574282684156709964087645
      (filterLive 2 [] (genZ 4097 [(823, 512), (127, 64), (43, 32), (61, 32), (59, 32)] 15135961909539605588213760 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close110 : ∀ X, Inv P X 4097 4096 2 [] [(823, 512), (127, 64), (43, 32), (61, 32), (59, 32)] 15135961909539605588213760 7574282684156709964087645 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close109) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked110)
  have checked111 : searchFiltered []
      50 true 65537 65536 3 [] [(15583, 8192), (8191, 4096), (79, 64), (43, 32), (47, 32), (13, 8)] 5501842890962374270065227857920 2752267388131776164018443529455
      (filterLive 3 [] (genZ 65537 [(15583, 8192), (8191, 4096), (79, 64), (43, 32), (47, 32), (13, 8)] 5501842890962374270065227857920 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close111 : ∀ X, Inv P X 65537 65536 3 [] [(15583, 8192), (8191, 4096), (79, 64), (43, 32), (47, 32), (13, 8)] 5501842890962374270065227857920 2752267388131776164018443529455 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked111)
  have checked112 : searchFiltered [
        (2752267388131776164018443529455, 65537, 5501842890962374270065227857920, 65536, 3, [], [(15583, 8192), (8191, 4096), (79, 64), (43, 32), (47, 32), (13, 8)])]
      57 true 8193 8192 2 [] [(8191, 4096), (487, 256), (79, 64), (43, 32), (47, 32), (13, 8)] 353044333352308410553466880 176619867043045380479910385
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (487, 256), (79, 64), (43, 32), (47, 32), (13, 8)] 353044333352308410553466880 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close112 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (487, 256), (79, 64), (43, 32), (47, 32), (13, 8)] 353044333352308410553466880 176619867043045380479910385 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close111) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked112)
  have checked113 : searchFiltered []
      49 true 16777217 16777216 4 [] [(4194271, 2097152), (1048573, 524288), (499423, 262144), (16381, 8192), (6007, 4096), (79, 64), (43, 32), (13, 8)] 246238585501571142060953143011558588584146077309960482315252447985008640 123175595609110955718900057127645059624270855368380154602703255562453535
      (filterLive 4 [] (genZ 16777217 [(4194271, 2097152), (1048573, 524288), (499423, 262144), (16381, 8192), (6007, 4096), (79, 64), (43, 32), (13, 8)] 246238585501571142060953143011558588584146077309960482315252447985008640 8 1 (2 * 16777216) [])) = true := by
    decide +kernel
  have close113 : ∀ X, Inv P X 16777217 16777216 4 [] [(4194271, 2097152), (1048573, 524288), (499423, 262144), (16381, 8192), (6007, 4096), (79, 64), (43, 32), (13, 8)] 246238585501571142060953143011558588584146077309960482315252447985008640 123175595609110955718900057127645059624270855368380154602703255562453535 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked113)
  have checked114 : searchFiltered [
        (123175595609110955718900057127645059624270855368380154602703255562453535, 16777217, 246238585501571142060953143011558588584146077309960482315252447985008640, 16777216, 4, [], [(4194271, 2097152), (1048573, 524288), (499423, 262144), (16381, 8192), (6007, 4096), (79, 64), (43, 32), (13, 8)])]
      50 true 8193 8192 2 [] [(8191, 4096), (6007, 4096), (1951, 1024), (79, 64), (43, 32), (13, 8)] 6380239787180252143260528877240320 3192018727122591718868465856891985
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (6007, 4096), (1951, 1024), (79, 64), (43, 32), (13, 8)] 6380239787180252143260528877240320 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close114 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6007, 4096), (1951, 1024), (79, 64), (43, 32), (13, 8)] 6380239787180252143260528877240320 3192018727122591718868465856891985 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close113) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked114)
  have checked115 : searchFiltered [
        (3192018727122591718868465856891985, 8193, 6380239787180252143260528877240320, 8192, 2, [], [(8191, 4096), (6007, 4096), (1951, 1024), (79, 64), (43, 32), (13, 8)])]
      49 true 4097 4096 2 [] [(1951, 1024), (751, 512), (79, 64), (43, 32), (13, 8)] 129633466152800744500101120 64874029318836478893056905
      (filterLive 2 [] (genZ 4097 [(1951, 1024), (751, 512), (79, 64), (43, 32), (13, 8)] 129633466152800744500101120 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close115 : ∀ X, Inv P X 4097 4096 2 [] [(1951, 1024), (751, 512), (79, 64), (43, 32), (13, 8)] 129633466152800744500101120 64874029318836478893056905 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close114) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked115)
  have checked116 : searchFiltered []
      56 true 4097 4096 2 [] [(1663, 1024), (751, 512), (79, 64), (43, 32), (61, 32)] 110507217048289159245987840 55297545236916998666916265
      (filterLive 2 [] (genZ 4097 [(1663, 1024), (751, 512), (79, 64), (43, 32), (61, 32)] 110507217048289159245987840 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close116 : ∀ X, Inv P X 4097 4096 2 [] [(1663, 1024), (751, 512), (79, 64), (43, 32), (61, 32)] 110507217048289159245987840 55297545236916998666916265 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked116)
  have checked117 : searchFiltered [
        (176619867043045380479910385, 8193, 353044333352308410553466880, 8192, 2, [], [(8191, 4096), (487, 256), (79, 64), (43, 32), (47, 32), (13, 8)]),
        (64874029318836478893056905, 4097, 129633466152800744500101120, 4096, 2, [], [(1951, 1024), (751, 512), (79, 64), (43, 32), (13, 8)]),
        (55297545236916998666916265, 4097, 110507217048289159245987840, 4096, 2, [], [(1663, 1024), (751, 512), (79, 64), (43, 32), (61, 32)])]
      52 true 257 256 2 [547] [(79, 64), (43, 32), (61, 32), (47, 32), (13, 8)] 88311951021865697280 44276539067907050905
      (filterLive 2 [547] (genZ 257 [(79, 64), (43, 32), (61, 32), (47, 32), (13, 8)] 88311951021865697280 8 1 (2 * 256) [])) = true := by
    decide +kernel
  have close117 : ∀ X, Inv P X 257 256 2 [547] [(79, 64), (43, 32), (61, 32), (47, 32), (13, 8)] 88311951021865697280 44276539067907050905 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close112
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close115
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close116) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked117)
  have checked118 : searchFiltered []
      60 true 4097 4096 2 [] [(2557, 2048), (751, 512), (487, 256), (103, 64), (43, 32)] 137946601070247550643403604623360 69048455804927502216809210149435
      (filterLive 2 [] (genZ 4097 [(2557, 2048), (751, 512), (487, 256), (103, 64), (43, 32)] 137946601070247550643403604623360 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close118 : ∀ X, Inv P X 4097 4096 2 [] [(2557, 2048), (751, 512), (487, 256), (103, 64), (43, 32)] 137946601070247550643403604623360 69048455804927502216809210149435 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked118)
  have checked119 : searchFiltered [
        (69048455804927502216809210149435, 4097, 137946601070247550643403604623360, 4096, 2, [], [(2557, 2048), (751, 512), (487, 256), (103, 64), (43, 32)])]
      52 true 513 512 2 [547] [(487, 256), (103, 64), (43, 32), (47, 32), (5, 4)] 56025101728271598354432 28113360458041589625895
      (filterLive 2 [547] (genZ 513 [(487, 256), (103, 64), (43, 32), (47, 32), (5, 4)] 56025101728271598354432 8 1 (2 * 512) [])) = true := by
    decide +kernel
  have close119 : ∀ X, Inv P X 513 512 2 [547] [(487, 256), (103, 64), (43, 32), (47, 32), (5, 4)] 56025101728271598354432 28113360458041589625895 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close118) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked119)
  have checked120 : searchFiltered []
      47 true 262145 262144 3 [] [(16381, 8192), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)] 466821957959123484515745672588165120 233519407631688654675059153272414435
      (filterLive 3 [] (genZ 262145 [(16381, 8192), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)] 466821957959123484515745672588165120 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close120 : ∀ X, Inv P X 262145 262144 3 [] [(16381, 8192), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)] 466821957959123484515745672588165120 233519407631688654675059153272414435 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked120)
  have checked121 : searchFiltered [
        (233519407631688654675059153272414435, 262145, 466821957959123484515745672588165120, 262144, 3, [], [(16381, 8192), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)])]
      57 true 131073 131072 3 [] [(16381, 8192), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)] 466821957959123484515745672588165120 233519407631688654675059153272414435
      (filterLive 3 [] (genZ 131073 [(16381, 8192), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)] 466821957959123484515745672588165120 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close121 : ∀ X, Inv P X 131073 131072 3 [] [(16381, 8192), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)] 466821957959123484515745672588165120 233519407631688654675059153272414435 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close120) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked121)
  have checked122 : searchFiltered []
      43 true 262145 262144 3 [] [(131071, 65536), (55261, 32768), (8191, 4096), (823, 512), (127, 64), (61, 32), (47, 32)] 5703391699652262856749648240230376729665863680 2853018089715705748896191919079518491892861235
      (filterLive 3 [] (genZ 262145 [(131071, 65536), (55261, 32768), (8191, 4096), (823, 512), (127, 64), (61, 32), (47, 32)] 5703391699652262856749648240230376729665863680 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close122 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (55261, 32768), (8191, 4096), (823, 512), (127, 64), (61, 32), (47, 32)] 5703391699652262856749648240230376729665863680 2853018089715705748896191919079518491892861235 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked122)
  have checked123 : searchFiltered [
        (2853018089715705748896191919079518491892861235, 262145, 5703391699652262856749648240230376729665863680, 262144, 3, [], [(131071, 65536), (55261, 32768), (8191, 4096), (823, 512), (127, 64), (61, 32), (47, 32)])]
      52 true 65537 65536 3 [] [(55261, 32768), (8191, 4096), (823, 512), (127, 64), (61, 32), (47, 32)] 43513425442903616765973268434374822461440 21766966680010877683821683813196805486285
      (filterLive 3 [] (genZ 65537 [(55261, 32768), (8191, 4096), (823, 512), (127, 64), (61, 32), (47, 32)] 43513425442903616765973268434374822461440 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close123 : ∀ X, Inv P X 65537 65536 3 [] [(55261, 32768), (8191, 4096), (823, 512), (127, 64), (61, 32), (47, 32)] 43513425442903616765973268434374822461440 21766966680010877683821683813196805486285 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close122) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked123)
  have checked124 : searchFiltered []
      61 true 65537 65536 3 [] [(39877, 32768), (31231, 16384), (8191, 4096), (823, 512), (47, 32), (11, 8)] 35490941403093291825557713957495882383360 17753784280665531222529126037902531190245
      (filterLive 3 [] (genZ 65537 [(39877, 32768), (31231, 16384), (8191, 4096), (823, 512), (47, 32), (11, 8)] 35490941403093291825557713957495882383360 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close124 : ∀ X, Inv P X 65537 65536 3 [] [(39877, 32768), (31231, 16384), (8191, 4096), (823, 512), (47, 32), (11, 8)] 35490941403093291825557713957495882383360 17753784280665531222529126037902531190245 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked124)
  have checked125 : searchFiltered []
      37 true 32769 32768 3 [] [(8191, 4096), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)] 28496029664212152638001811292160 14255503792911828012640202263135
      (filterLive 3 [] (genZ 32769 [(8191, 4096), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)] 28496029664212152638001811292160 8 1 (2 * 32768) [])) = true := by
    decide +kernel
  have close125 : ∀ X, Inv P X 32769 32768 3 [] [(8191, 4096), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)] 28496029664212152638001811292160 14255503792911828012640202263135 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked125)
  have checked126 : searchFiltered [
        (21766966680010877683821683813196805486285, 65537, 43513425442903616765973268434374822461440, 65536, 3, [], [(55261, 32768), (8191, 4096), (823, 512), (127, 64), (61, 32), (47, 32)]),
        (17753784280665531222529126037902531190245, 65537, 35490941403093291825557713957495882383360, 65536, 3, [], [(39877, 32768), (31231, 16384), (8191, 4096), (823, 512), (47, 32), (11, 8)]),
        (14255503792911828012640202263135, 32769, 28496029664212152638001811292160, 32768, 3, [], [(8191, 4096), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)])]
      30 true 16385 16384 2 [] [(8191, 4096), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)] 28496029664212152638001811292160 14255503792911828012640202263135
      (filterLive 2 [] (genZ 16385 [(8191, 4096), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)] 28496029664212152638001811292160 8 1 (2 * 16384) [])) = true := by
    decide +kernel
  have close126 : ∀ X, Inv P X 16385 16384 2 [] [(8191, 4096), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)] 28496029664212152638001811292160 14255503792911828012640202263135 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close123
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close124
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close125) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked126)
  have checked127 : searchFiltered []
      62 true 16385 16384 2 [] [(751, 512), (157, 128), (127, 64), (103, 64), (61, 32), (11, 8)] 3174570962478124938339287040 1588128888829734267731659945
      (filterLive 2 [] (genZ 16385 [(751, 512), (157, 128), (127, 64), (103, 64), (61, 32), (11, 8)] 3174570962478124938339287040 8 1 (2 * 16384) [])) = true := by
    decide +kernel
  have close127 : ∀ X, Inv P X 16385 16384 2 [] [(751, 512), (157, 128), (127, 64), (103, 64), (61, 32), (11, 8)] 3174570962478124938339287040 1588128888829734267731659945 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked127)
  have checked128 : searchFiltered []
      56 true 4097 4096 2 [] [(1033, 1024), (157, 128), (127, 64), (103, 64), (61, 32)] 4365035073407421790216519680 2184470229242497334975771935
      (filterLive 2 [] (genZ 4097 [(1033, 1024), (157, 128), (127, 64), (103, 64), (61, 32)] 4365035073407421790216519680 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close128 : ∀ X, Inv P X 4097 4096 2 [] [(1033, 1024), (157, 128), (127, 64), (103, 64), (61, 32)] 4365035073407421790216519680 2184470229242497334975771935 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked128)
  have checked129 : searchFiltered [
        (233519407631688654675059153272414435, 131073, 466821957959123484515745672588165120, 131072, 3, [], [(16381, 8192), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)]),
        (14255503792911828012640202263135, 16385, 28496029664212152638001811292160, 16384, 2, [], [(8191, 4096), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)]),
        (1588128888829734267731659945, 16385, 3174570962478124938339287040, 16384, 2, [], [(751, 512), (157, 128), (127, 64), (103, 64), (61, 32), (11, 8)]),
        (2184470229242497334975771935, 4097, 4365035073407421790216519680, 4096, 2, [], [(1033, 1024), (157, 128), (127, 64), (103, 64), (61, 32)])]
      59 true 513 512 2 [547] [(157, 128), (127, 64), (103, 64), (61, 32), (47, 32), (11, 8)] 4221503939465591673323520 2114685604300578252638695
      (filterLive 2 [547] (genZ 513 [(157, 128), (127, 64), (103, 64), (61, 32), (47, 32), (11, 8)] 4221503939465591673323520 8 1 (2 * 512) [])) = true := by
    decide +kernel
  have close129 : ∀ X, Inv P X 513 512 2 [547] [(157, 128), (127, 64), (103, 64), (61, 32), (47, 32), (11, 8)] 4221503939465591673323520 2114685604300578252638695 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close121
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close126
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close127
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close128) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked129)
  have checked130 : searchFiltered []
      65 true 524289 524288 3 [] [(524287, 262144), (210943, 131072), (131071, 65536), (991, 512), (127, 64), (79, 64), (43, 32), (47, 32)] 272665249662786355249773563377113460899840 136395251773414692030597951859626468380005
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (210943, 131072), (131071, 65536), (991, 512), (127, 64), (79, 64), (43, 32), (47, 32)] 272665249662786355249773563377113460899840 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close130 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (210943, 131072), (131071, 65536), (991, 512), (127, 64), (79, 64), (43, 32), (47, 32)] 272665249662786355249773563377113460899840 136395251773414692030597951859626468380005 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked130)
  have checked131 : searchFiltered []
      39 true 262145 262144 3 [] [(131071, 65536), (991, 512), (127, 64), (103, 64), (79, 64), (43, 32), (47, 32)] 2465430119651635179691935006720 1233289529380548311564832744805
      (filterLive 3 [] (genZ 262145 [(131071, 65536), (991, 512), (127, 64), (103, 64), (79, 64), (43, 32), (47, 32)] 2465430119651635179691935006720 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close131 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (991, 512), (127, 64), (103, 64), (79, 64), (43, 32), (47, 32)] 2465430119651635179691935006720 1233289529380548311564832744805 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked131)
  have checked132 : searchFiltered [
        (136395251773414692030597951859626468380005, 524289, 272665249662786355249773563377113460899840, 524288, 3, [], [(524287, 262144), (210943, 131072), (131071, 65536), (991, 512), (127, 64), (79, 64), (43, 32), (47, 32)]),
        (1233289529380548311564832744805, 262145, 2465430119651635179691935006720, 262144, 3, [], [(131071, 65536), (991, 512), (127, 64), (103, 64), (79, 64), (43, 32), (47, 32)])]
      50 true 131073 131072 3 [] [(131071, 65536), (991, 512), (127, 64), (103, 64), (79, 64), (43, 32), (47, 32)] 2465430119651635179691935006720 1233289529380548311564832744805
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (991, 512), (127, 64), (103, 64), (79, 64), (43, 32), (47, 32)] 2465430119651635179691935006720 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close132 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (991, 512), (127, 64), (103, 64), (79, 64), (43, 32), (47, 32)] 2465430119651635179691935006720 1233289529380548311564832744805 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close130
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close131) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked132)
  have checked133 : searchFiltered [
        (1233289529380548311564832744805, 131073, 2465430119651635179691935006720, 131072, 3, [], [(131071, 65536), (991, 512), (127, 64), (103, 64), (79, 64), (43, 32), (47, 32)])]
      58 true 513 512 2 [547] [(127, 64), (103, 64), (79, 64), (43, 32), (47, 32), (31, 16)] 18961430516178647777280 9494777172906428408005
      (filterLive 2 [547] (genZ 513 [(127, 64), (103, 64), (79, 64), (43, 32), (47, 32), (31, 16)] 18961430516178647777280 8 1 (2 * 512) [])) = true := by
    decide +kernel
  have close133 : ∀ X, Inv P X 513 512 2 [547] [(127, 64), (103, 64), (79, 64), (43, 32), (47, 32), (31, 16)] 18961430516178647777280 9494777172906428408005 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close132) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked133)
  have checked134 : searchFiltered []
      52 true 131073 131072 3 [] [(131071, 65536), (6007, 4096), (991, 512), (157, 128), (103, 64), (43, 32)] 13749521335468315176138624329286942720 6877942563179673738570473462924652535
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (6007, 4096), (991, 512), (157, 128), (103, 64), (43, 32)] 13749521335468315176138624329286942720 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close134 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (6007, 4096), (991, 512), (157, 128), (103, 64), (43, 32)] 13749521335468315176138624329286942720 6877942563179673738570473462924652535 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked134)
  have checked135 : searchFiltered []
      49 true 524289 524288 3 [] [(524287, 262144), (131071, 65536), (7927, 4096), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 4888545392642934488898949532369132181258240 2445399150861531817562568519759369001245415
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (131071, 65536), (7927, 4096), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 4888545392642934488898949532369132181258240 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close135 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (7927, 4096), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 4888545392642934488898949532369132181258240 2445399150861531817562568519759369001245415 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked135)
  have checked136 : searchFiltered []
      43 true 33554433 33554432 4 [] [(2069503, 1048576), (2029567, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (313, 256), (127, 64), (13, 8)] 3056870659288736675854676808218056538291476865906632515735122221329285120 1529134231296237211723099050968560198379992994850969723404569399819169785
      (filterLive 4 [] (genZ 33554433 [(2069503, 1048576), (2029567, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (313, 256), (127, 64), (13, 8)] 3056870659288736675854676808218056538291476865906632515735122221329285120 8 1 (2 * 33554432) [])) = true := by
    decide +kernel
  have close136 : ∀ X, Inv P X 33554433 33554432 4 [] [(2069503, 1048576), (2029567, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (313, 256), (127, 64), (13, 8)] 3056870659288736675854676808218056538291476865906632515735122221329285120 1529134231296237211723099050968560198379992994850969723404569399819169785 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked136)
  have checked137 : searchFiltered []
      65 true 8388609 8388608 4 [] [(2029567, 1048576), (770047, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (313, 256), (127, 64), (43, 32), (13, 8)] 1084749617401098280355030757640884349040489359491726111039616450560 542622893335076257611188599408386149224756638745285782337604460205
      (filterLive 4 [] (genZ 8388609 [(2029567, 1048576), (770047, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (313, 256), (127, 64), (43, 32), (13, 8)] 1084749617401098280355030757640884349040489359491726111039616450560 8 1 (2 * 8388608) [])) = true := by
    decide +kernel
  have close137 : ∀ X, Inv P X 8388609 8388608 4 [] [(2029567, 1048576), (770047, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (313, 256), (127, 64), (43, 32), (13, 8)] 1084749617401098280355030757640884349040489359491726111039616450560 542622893335076257611188599408386149224756638745285782337604460205 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked137)
  have checked138 : searchFiltered [
        (1529134231296237211723099050968560198379992994850969723404569399819169785, 33554433, 3056870659288736675854676808218056538291476865906632515735122221329285120, 33554432, 4, [], [(2069503, 1048576), (2029567, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (313, 256), (127, 64), (13, 8)]),
        (542622893335076257611188599408386149224756638745285782337604460205, 8388609, 1084749617401098280355030757640884349040489359491726111039616450560, 8388608, 4, [], [(2029567, 1048576), (770047, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (313, 256), (127, 64), (43, 32), (13, 8)])]
      58 true 524289 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 694077716635177791771928990801766027557796238631895040 347198217373579483908946968087627632366815870526224045
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (524221, 262144), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 694077716635177791771928990801766027557796238631895040 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close138 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 694077716635177791771928990801766027557796238631895040 347198217373579483908946968087627632366815870526224045 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close136
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close137) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked138)
  have checked139 : searchFiltered []
      52 true 524289 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 1324014857512996005074050670902339137918279352320 662312683722284082302973303411400215494640372145
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (262111, 131072), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 1324014857512996005074050670902339137918279352320 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close139 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 1324014857512996005074050670902339137918279352320 662312683722284082302973303411400215494640372145 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked139)
  have checked140 : searchFiltered [
        (347198217373579483908946968087627632366815870526224045, 524289, 694077716635177791771928990801766027557796238631895040, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)]),
        (662312683722284082302973303411400215494640372145, 524289, 1324014857512996005074050670902339137918279352320, 524288, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])]
      47 true 262145 262144 3 [] [(262111, 131072), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 2525357928300849924228764859966924930416640 1263263601276179043735536649604892388128335
      (filterLive 3 [] (genZ 262145 [(262111, 131072), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 2525357928300849924228764859966924930416640 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close140 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 2525357928300849924228764859966924930416640 1263263601276179043735536649604892388128335 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close138
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close139) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked140)
  have checked141 : searchFiltered []
      29 true 524289 524288 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 5051332474335383366934938770076681486991360 2526840474922014269919893874775954521155695
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (131071, 65536), (8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 5051332474335383366934938770076681486991360 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close141 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 5051332474335383366934938770076681486991360 2526840474922014269919893874775954521155695 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked141)
  have checked142 : searchFiltered [
        (2526840474922014269919893874775954521155695, 524289, 5051332474335383366934938770076681486991360, 524288, 3, [], [(524287, 262144), (131071, 65536), (8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])]
      64 true 262145 262144 3 [] [(131071, 65536), (8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 9634652088804976209516408481744158720 4819574917787422289547316402611459985
      (filterLive 3 [] (genZ 262145 [(131071, 65536), (8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 9634652088804976209516408481744158720 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close142 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 9634652088804976209516408481744158720 4819574917787422289547316402611459985 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close141) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked142)
  have checked143 : searchFiltered []
      32 true 131073 131072 3 [] [(8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 73506561956825074840670841077760 36770719059039927135272611047535
      (filterLive 3 [] (genZ 131073 [(8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 73506561956825074840670841077760 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close143 : ∀ X, Inv P X 131073 131072 3 [] [(8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 73506561956825074840670841077760 36770719059039927135272611047535 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked143)
  have checked144 : searchFiltered [
        (1263263601276179043735536649604892388128335, 262145, 2525357928300849924228764859966924930416640, 262144, 3, [], [(262111, 131072), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)]),
        (4819574917787422289547316402611459985, 262145, 9634652088804976209516408481744158720, 262144, 3, [], [(131071, 65536), (8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)]),
        (36770719059039927135272611047535, 131073, 73506561956825074840670841077760, 131072, 3, [], [(8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])]
      73 true 65537 65536 3 [] [(8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 73506561956825074840670841077760 36770719059039927135272611047535
      (filterLive 3 [] (genZ 65537 [(8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 73506561956825074840670841077760 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close144 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)] 73506561956825074840670841077760 36770719059039927135272611047535 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close140
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close142
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close143) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked144)
  have checked145 : searchFiltered []
      53 true 524289 524288 3 [] [(131071, 65536), (63487, 32768), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)] 2569233979758834365007283231930252121320980480 1285206713187996561186451813157094397326356905
      (filterLive 3 [] (genZ 524289 [(131071, 65536), (63487, 32768), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)] 2569233979758834365007283231930252121320980480 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close145 : ∀ X, Inv P X 524289 524288 3 [] [(131071, 65536), (63487, 32768), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)] 2569233979758834365007283231930252121320980480 1285206713187996561186451813157094397326356905 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked145)
  have checked146 : searchFiltered []
      47 true 262145 262144 3 [] [(253951, 131072), (262111, 131072), (131071, 65536), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)] 2693708227610190372323156089950808976094739342295040 1347483185428248255540760756106127971606837869052215
      (filterLive 3 [] (genZ 262145 [(253951, 131072), (262111, 131072), (131071, 65536), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)] 2693708227610190372323156089950808976094739342295040 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close146 : ∀ X, Inv P X 262145 262144 3 [] [(253951, 131072), (262111, 131072), (131071, 65536), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)] 2693708227610190372323156089950808976094739342295040 1347483185428248255540760756106127971606837869052215 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked146)
  have checked147 : searchFiltered [
        (1347483185428248255540760756106127971606837869052215, 262145, 2693708227610190372323156089950808976094739342295040, 262144, 3, [], [(253951, 131072), (262111, 131072), (131071, 65536), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)])]
      29 true 131073 131072 3 [] [(131071, 65536), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32), (31, 16)] 40468025134810269106087500502933658664960 20243620161418818989501028764268187145815
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32), (31, 16)] 40468025134810269106087500502933658664960 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close147 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32), (31, 16)] 40468025134810269106087500502933658664960 20243620161418818989501028764268187145815 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close146) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked147)
  have checked148 : searchFiltered [
        (1285206713187996561186451813157094397326356905, 524289, 2569233979758834365007283231930252121320980480, 524288, 3, [], [(131071, 65536), (63487, 32768), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)]),
        (20243620161418818989501028764268187145815, 131073, 40468025134810269106087500502933658664960, 131072, 3, [], [(131071, 65536), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32), (31, 16)])]
      45 true 32769 32768 3 [] [(8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32), (31, 16)] 308746529654009011124324802421063680 154447743294999038608853436414372265
      (filterLive 3 [] (genZ 32769 [(8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32), (31, 16)] 308746529654009011124324802421063680 8 1 (2 * 32768) [])) = true := by
    decide +kernel
  have close148 : ∀ X, Inv P X 32769 32768 3 [] [(8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32), (31, 16)] 308746529654009011124324802421063680 154447743294999038608853436414372265 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close145
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close147) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked148)
  have checked149 : searchFiltered []
      55 true 131073 131072 3 [] [(40063, 32768), (63463, 32768), (8191, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)] 9869913995529815256449001445996944768209088675840 4937242255642242329325359669918538430704335635045
      (filterLive 3 [] (genZ 131073 [(40063, 32768), (63463, 32768), (8191, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)] 9869913995529815256449001445996944768209088675840 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close149 : ∀ X, Inv P X 131073 131072 3 [] [(40063, 32768), (63463, 32768), (8191, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)] 9869913995529815256449001445996944768209088675840 4937242255642242329325359669918538430704335635045 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked149)
  have checked150 : searchFiltered []
      39 true 262145 262144 3 [] [(262111, 131072), (131071, 65536), (40063, 32768), (7933, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)] 5342970269464812603502980104417429604083915485442211840 2672733760279816724408515550787762078153324202178212915
      (filterLive 3 [] (genZ 262145 [(262111, 131072), (131071, 65536), (40063, 32768), (7933, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)] 5342970269464812603502980104417429604083915485442211840 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close150 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (40063, 32768), (7933, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)] 5342970269464812603502980104417429604083915485442211840 2672733760279816724408515550787762078153324202178212915 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked150)
  have checked151 : searchFiltered [
        (4937242255642242329325359669918538430704335635045, 131073, 9869913995529815256449001445996944768209088675840, 131072, 3, [], [(40063, 32768), (63463, 32768), (8191, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)]),
        (2672733760279816724408515550787762078153324202178212915, 262145, 5342970269464812603502980104417429604083915485442211840, 262144, 3, [], [(262111, 131072), (131071, 65536), (40063, 32768), (7933, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)])]
      31 true 32769 32768 3 [] [(8191, 4096), (7933, 4096), (1663, 1024), (313, 256), (127, 64), (43, 32), (47, 32)] 3881786272435636157038833607906468823040 1941870982807612860494512230137985861805
      (filterLive 3 [] (genZ 32769 [(8191, 4096), (7933, 4096), (1663, 1024), (313, 256), (127, 64), (43, 32), (47, 32)] 3881786272435636157038833607906468823040 8 1 (2 * 32768) [])) = true := by
    decide +kernel
  have close151 : ∀ X, Inv P X 32769 32768 3 [] [(8191, 4096), (7933, 4096), (1663, 1024), (313, 256), (127, 64), (43, 32), (47, 32)] 3881786272435636157038833607906468823040 1941870982807612860494512230137985861805 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close149
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close150) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked151)
  have checked152 : searchFiltered []
      52 true 1048577 1048576 3 [] [(524287, 262144), (131071, 65536), (16381, 8192), (5827, 4096), (5503, 4096), (1663, 1024), (313, 256), (127, 64)] 4452587820984184837287748259406995989827450038208430080 2227313558359847807668674153653319750958416940330369735
      (filterLive 3 [] (genZ 1048577 [(524287, 262144), (131071, 65536), (16381, 8192), (5827, 4096), (5503, 4096), (1663, 1024), (313, 256), (127, 64)] 4452587820984184837287748259406995989827450038208430080 8 1 (2 * 1048576) [])) = true := by
    decide +kernel
  have close152 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (131071, 65536), (16381, 8192), (5827, 4096), (5503, 4096), (1663, 1024), (313, 256), (127, 64)] 4452587820984184837287748259406995989827450038208430080 2227313558359847807668674153653319750958416940330369735 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked152)
  have checked153 : searchFiltered []
      53 true 16385 16384 2 [] [(7933, 4096), (3301, 2048), (2503, 2048), (43, 32), (47, 32)] 2354505708550857130103312297788849520640 1177870570581557212809098537145200197255
      (filterLive 2 [] (genZ 16385 [(7933, 4096), (3301, 2048), (2503, 2048), (43, 32), (47, 32)] 2354505708550857130103312297788849520640 8 1 (2 * 16384) [])) = true := by
    decide +kernel
  have close153 : ∀ X, Inv P X 16385 16384 2 [] [(7933, 4096), (3301, 2048), (2503, 2048), (43, 32), (47, 32)] 2354505708550857130103312297788849520640 1177870570581557212809098537145200197255 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked153)
  have checked154 : searchFiltered []
      49 true 65537 65536 3 [] [(16381, 8192), (3967, 2048), (3301, 2048), (2503, 2048), (43, 32), (47, 32)] 39825791598588016033759436503023926630154240 19922207212474592079476198302655555353112185
      (filterLive 3 [] (genZ 65537 [(16381, 8192), (3967, 2048), (3301, 2048), (2503, 2048), (43, 32), (47, 32)] 39825791598588016033759436503023926630154240 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close154 : ∀ X, Inv P X 65537 65536 3 [] [(16381, 8192), (3967, 2048), (3301, 2048), (2503, 2048), (43, 32), (47, 32)] 39825791598588016033759436503023926630154240 19922207212474592079476198302655555353112185 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked154)
  have checked155 : searchFiltered []
      42 true 67108865 67108864 4 [] [(33554167, 16777216), (1048573, 524288), (262111, 131072), (52813, 32768), (3967, 2048), (2503, 2048), (43, 32), (47, 32)] 9012618056014666381245487095537647193204281508236408248981237406609327361782993387520 4508369629977916493348577980788300897424946141482365414289082161836623427264865051845
      (filterLive 4 [] (genZ 67108865 [(33554167, 16777216), (1048573, 524288), (262111, 131072), (52813, 32768), (3967, 2048), (2503, 2048), (43, 32), (47, 32)] 9012618056014666381245487095537647193204281508236408248981237406609327361782993387520 8 1 (2 * 67108864) [])) = true := by
    decide +kernel
  have close155 : ∀ X, Inv P X 67108865 67108864 4 [] [(33554167, 16777216), (1048573, 524288), (262111, 131072), (52813, 32768), (3967, 2048), (2503, 2048), (43, 32), (47, 32)] 9012618056014666381245487095537647193204281508236408248981237406609327361782993387520 4508369629977916493348577980788300897424946141482365414289082161836623427264865051845 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked155)
  have checked156 : searchFiltered [
        (4508369629977916493348577980788300897424946141482365414289082161836623427264865051845, 67108865, 9012618056014666381245487095537647193204281508236408248981237406609327361782993387520, 67108864, 4, [], [(33554167, 16777216), (1048573, 524288), (262111, 131072), (52813, 32768), (3967, 2048), (2503, 2048), (43, 32), (47, 32)])]
      54 true 262145 262144 3 [] [(262111, 131072), (131071, 65536), (52813, 32768), (3967, 2048), (2503, 2048), (43, 32), (47, 32)] 116487385592708041141826590049697572002202570889426118901760 58270508258847426111367121090601562651341272219445079334335
      (filterLive 3 [] (genZ 262145 [(262111, 131072), (131071, 65536), (52813, 32768), (3967, 2048), (2503, 2048), (43, 32), (47, 32)] 116487385592708041141826590049697572002202570889426118901760 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close156 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (52813, 32768), (3967, 2048), (2503, 2048), (43, 32), (47, 32)] 116487385592708041141826590049697572002202570889426118901760 58270508258847426111367121090601562651341272219445079334335 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close155) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked156)
  have checked157 : searchFiltered [
        (58270508258847426111367121090601562651341272219445079334335, 262145, 116487385592708041141826590049697572002202570889426118901760, 262144, 3, [], [(262111, 131072), (131071, 65536), (52813, 32768), (3967, 2048), (2503, 2048), (43, 32), (47, 32)])]
      47 true 32769 32768 3 [] [(26407, 16384), (8191, 4096), (3967, 2048), (2503, 2048), (43, 32), (47, 32)] 64199701168081572910482187716509330634178560 32115605021660249865254133970955695635775195
      (filterLive 3 [] (genZ 32769 [(26407, 16384), (8191, 4096), (3967, 2048), (2503, 2048), (43, 32), (47, 32)] 64199701168081572910482187716509330634178560 8 1 (2 * 32768) [])) = true := by
    decide +kernel
  have close157 : ∀ X, Inv P X 32769 32768 3 [] [(26407, 16384), (8191, 4096), (3967, 2048), (2503, 2048), (43, 32), (47, 32)] 64199701168081572910482187716509330634178560 32115605021660249865254133970955695635775195 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close156) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked157)
  have checked158 : searchFiltered []
      43 true 131073 131072 3 [] [(131071, 65536), (20023, 16384), (8191, 4096), (3967, 2048), (3301, 2048), (43, 32), (47, 32)] 6380552083747797084241251570697034957637770280960 3191778925231714125262488451539286694252863845205
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (20023, 16384), (8191, 4096), (3967, 2048), (3301, 2048), (43, 32), (47, 32)] 6380552083747797084241251570697034957637770280960 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close158 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (20023, 16384), (8191, 4096), (3967, 2048), (3301, 2048), (43, 32), (47, 32)] 6380552083747797084241251570697034957637770280960 3191778925231714125262488451539286694252863845205 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked158)
  have checked159 : searchFiltered [
        (3191778925231714125262488451539286694252863845205, 131073, 6380552083747797084241251570697034957637770280960, 131072, 3, [], [(131071, 65536), (20023, 16384), (8191, 4096), (3967, 2048), (3301, 2048), (43, 32), (47, 32)])]
      43 true 65537 65536 3 [] [(20023, 16384), (8191, 4096), (3967, 2048), (3301, 2048), (43, 32), (47, 32)] 48679749174101235078744900289131431256391680 24351526464524678420569679422139807388765355
      (filterLive 3 [] (genZ 65537 [(20023, 16384), (8191, 4096), (3967, 2048), (3301, 2048), (43, 32), (47, 32)] 48679749174101235078744900289131431256391680 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close159 : ∀ X, Inv P X 65537 65536 3 [] [(20023, 16384), (8191, 4096), (3967, 2048), (3301, 2048), (43, 32), (47, 32)] 48679749174101235078744900289131431256391680 24351526464524678420569679422139807388765355 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close158) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked159)
  have checked160 : searchFiltered []
      37 true 32769 32768 3 [] [(20023, 16384), (26407, 16384), (8191, 4096), (5503, 4096), (47, 32), (31, 16)] 1783161196650181060847041904965208450793807544320 892036382328185938072867490629179166401397124365
      (filterLive 3 [] (genZ 32769 [(20023, 16384), (26407, 16384), (8191, 4096), (5503, 4096), (47, 32), (31, 16)] 1783161196650181060847041904965208450793807544320 8 1 (2 * 32768) [])) = true := by
    decide +kernel
  have close160 : ∀ X, Inv P X 32769 32768 3 [] [(20023, 16384), (26407, 16384), (8191, 4096), (5503, 4096), (47, 32), (31, 16)] 1783161196650181060847041904965208450793807544320 892036382328185938072867490629179166401397124365 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked160)
  have checked161 : searchFiltered [
        (892036382328185938072867490629179166401397124365, 32769, 1783161196650181060847041904965208450793807544320, 32768, 3, [], [(20023, 16384), (26407, 16384), (8191, 4096), (5503, 4096), (47, 32), (31, 16)])]
      56 true 8193 8192 2 [] [(8191, 4096), (5503, 4096), (3301, 2048), (2503, 2048), (47, 32), (31, 16)] 3372129596881086419499875492042857512960 1687074864338066999965353000843022961965
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (5503, 4096), (3301, 2048), (2503, 2048), (47, 32), (31, 16)] 3372129596881086419499875492042857512960 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close161 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (3301, 2048), (2503, 2048), (47, 32), (31, 16)] 3372129596881086419499875492042857512960 1687074864338066999965353000843022961965 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close160) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked161)
  have checked162 : searchFiltered []
      46 true 524289 524288 3 [] [(524287, 262144), (16381, 8192), (5503, 4096), (7933, 4096), (2503, 2048), (127, 64), (47, 32), (13, 8)] 276139088445897766767581904435035424249529285906268160 138133172053194975279791339340260430671122812646529905
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (16381, 8192), (5503, 4096), (7933, 4096), (2503, 2048), (127, 64), (47, 32), (13, 8)] 276139088445897766767581904435035424249529285906268160 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close162 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (16381, 8192), (5503, 4096), (7933, 4096), (2503, 2048), (127, 64), (47, 32), (13, 8)] 276139088445897766767581904435035424249529285906268160 138133172053194975279791339340260430671122812646529905 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked162)
  have checked163 : searchFiltered []
      35 true 67108865 67108864 4 [] [(67108351, 33554432), (1281463, 1048576), (524287, 262144), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 609430024348431316412460614474943592489961085775982801006701954787563567841280 304854350118799364230707878543497015990768912851736879530597028135009625228035
      (filterLive 4 [] (genZ 67108865 [(67108351, 33554432), (1281463, 1048576), (524287, 262144), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 609430024348431316412460614474943592489961085775982801006701954787563567841280 8 1 (2 * 67108864) [])) = true := by
    decide +kernel
  have close163 : ∀ X, Inv P X 67108865 67108864 4 [] [(67108351, 33554432), (1281463, 1048576), (524287, 262144), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 609430024348431316412460614474943592489961085775982801006701954787563567841280 304854350118799364230707878543497015990768912851736879530597028135009625228035 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked163)
  have checked164 : searchFiltered []
      64 true 524289 524288 3 [] [(160183, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 13516708405600668141052563114319906133336644809110606315520 6761462889200347960347227747818878627072005118918786206485
      (filterLive 3 [] (genZ 524289 [(160183, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 13516708405600668141052563114319906133336644809110606315520 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close164 : ∀ X, Inv P X 524289 524288 3 [] [(160183, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 13516708405600668141052563114319906133336644809110606315520 6761462889200347960347227747818878627072005118918786206485 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked164)
  have checked165 : searchFiltered []
      51 true 2097153 2097152 3 [] [(1015423, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (127, 64), (47, 32), (13, 8)] 6172644982169994857757942121615817488280162225638090193098747264394896343040 3087734803578883327354487447248907089596980807246255470048580118162171717145
      (filterLive 3 [] (genZ 2097153 [(1015423, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (127, 64), (47, 32), (13, 8)] 6172644982169994857757942121615817488280162225638090193098747264394896343040 8 1 (2 * 2097152) [])) = true := by
    decide +kernel
  have close165 : ∀ X, Inv P X 2097153 2097152 3 [] [(1015423, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (127, 64), (47, 32), (13, 8)] 6172644982169994857757942121615817488280162225638090193098747264394896343040 3087734803578883327354487447248907089596980807246255470048580118162171717145 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked165)
  have checked166 : searchFiltered []
      49 true 1048577 1048576 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 6078884271171446467444084561341683364072704826395761960618172570664960 3040835990103516787934178610538570713482933523513112732377127677984615
      (filterLive 3 [] (genZ 1048577 [(524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 6078884271171446467444084561341683364072704826395761960618172570664960 8 1 (2 * 1048576) [])) = true := by
    decide +kernel
  have close166 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 6078884271171446467444084561341683364072704826395761960618172570664960 3040835990103516787934178610538570713482933523513112732377127677984615 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked166)
  have checked167 : searchFiltered [
        (3087734803578883327354487447248907089596980807246255470048580118162171717145, 2097153, 6172644982169994857757942121615817488280162225638090193098747264394896343040, 2097152, 3, [], [(1015423, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (127, 64), (47, 32), (13, 8)]),
        (3040835990103516787934178610538570713482933523513112732377127677984615, 1048577, 6078884271171446467444084561341683364072704826395761960618172570664960, 1048576, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])]
      89 true 524289 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 6078884271171446467444084561341683364072704826395761960618172570664960 3040835990103516787934178610538570713482933523513112732377127677984615
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 6078884271171446467444084561341683364072704826395761960618172570664960 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close167 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 6078884271171446467444084561341683364072704826395761960618172570664960 3040835990103516787934178610538570713482933523513112732377127677984615 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close165
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close166) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked167)
  have checked168 : searchFiltered []
      46 true 524289 524288 3 [] [(524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 11594551603644268927467507479365698555131349232474826737629265920 5799945430848975442713968895926411895551355504739031737153749145
      (filterLive 3 [] (genZ 524289 [(524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 11594551603644268927467507479365698555131349232474826737629265920 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close168 : ∀ X, Inv P X 524289 524288 3 [] [(524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 11594551603644268927467507479365698555131349232474826737629265920 5799945430848975442713968895926411895551355504739031737153749145 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked168)
  have checked169 : searchFiltered []
      51 true 524289 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 11596011367648527660884290551220062042555834792121967335629127680 5800675650352650481255383913537555178985453698942073538406755315
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 11596011367648527660884290551220062042555834792121967335629127680 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close169 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 11596011367648527660884290551220062042555834792121967335629127680 5800675650352650481255383913537555178985453698942073538406755315 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked169)
  have checked170 : searchFiltered []
      37 true 524289 524288 3 [] [(524287, 262144), (131071, 65536), (20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 44240673329143754047446475366332186403353661000343240048640 22130607453913229438121192599843406720761256486534611437165
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (131071, 65536), (20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 44240673329143754047446475366332186403353661000343240048640 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close170 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 44240673329143754047446475366332186403353661000343240048640 22130607453913229438121192599843406720761256486534611437165 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked170)
  have checked171 : searchFiltered [
        (304854350118799364230707878543497015990768912851736879530597028135009625228035, 67108865, 609430024348431316412460614474943592489961085775982801006701954787563567841280, 67108864, 4, [], [(67108351, 33554432), (1281463, 1048576), (524287, 262144), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)]),
        (6761462889200347960347227747818878627072005118918786206485, 524289, 13516708405600668141052563114319906133336644809110606315520, 524288, 3, [], [(160183, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)]),
        (3040835990103516787934178610538570713482933523513112732377127677984615, 524289, 6078884271171446467444084561341683364072704826395761960618172570664960, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)]),
        (5799945430848975442713968895926411895551355504739031737153749145, 524289, 11594551603644268927467507479365698555131349232474826737629265920, 524288, 3, [], [(524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)]),
        (5800675650352650481255383913537555178985453698942073538406755315, 524289, 11596011367648527660884290551220062042555834792121967335629127680, 524288, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)]),
        (22130607453913229438121192599843406720761256486534611437165, 524289, 44240673329143754047446475366332186403353661000343240048640, 524288, 3, [], [(524287, 262144), (131071, 65536), (20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])]
      74 true 131073 131072 3 [] [(131071, 65536), (20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 84382387789046772093670798046745655829150506973921280 42210864381365987404076760628898688544177628830267795
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 84382387789046772093670798046745655829150506973921280 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close171 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 84382387789046772093670798046745655829150506973921280 42210864381365987404076760628898688544177628830267795 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close163
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close164
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close167
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close168
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close169
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close170) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked171)
  have checked172 : searchFiltered []
      51 true 524289 524288 3 [] [(524287, 262144), (524221, 262144), (160183, 131072), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 7429046616312614295509820872298860229420640181818990584561625328517120 3716231900288787219458618095321618608218726801480883924059215561356895
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (524221, 262144), (160183, 131072), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 7429046616312614295509820872298860229420640181818990584561625328517120 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close172 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (524221, 262144), (160183, 131072), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 7429046616312614295509820872298860229420640181818990584561625328517120 3716231900288787219458618095321618608218726801480883924059215561356895 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked172)
  have checked173 : searchFiltered []
      24 true 262145 262144 3 [] [(160183, 131072), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 103124301190190644386692528643187760416691931221852160 51586261562056808602568285492739649709485737645389035
      (filterLive 3 [] (genZ 262145 [(160183, 131072), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 103124301190190644386692528643187760416691931221852160 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close173 : ∀ X, Inv P X 262145 262144 3 [] [(160183, 131072), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 103124301190190644386692528643187760416691931221852160 51586261562056808602568285492739649709485737645389035 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked173)
  have checked174 : searchFiltered [
        (3716231900288787219458618095321618608218726801480883924059215561356895, 524289, 7429046616312614295509820872298860229420640181818990584561625328517120, 524288, 3, [], [(524287, 262144), (524221, 262144), (160183, 131072), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)]),
        (51586261562056808602568285492739649709485737645389035, 262145, 103124301190190644386692528643187760416691931221852160, 262144, 3, [], [(160183, 131072), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])]
      38 true 131073 131072 3 [] [(20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 643786527931570221661917099355664488442615562240 322045794884955386043264800214377616285659137645
      (filterLive 3 [] (genZ 131073 [(20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 643786527931570221661917099355664488442615562240 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close174 : ∀ X, Inv P X 131073 131072 3 [] [(20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)] 643786527931570221661917099355664488442615562240 322045794884955386043264800214377616285659137645 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close172
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close173) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked174)
  have checked175 : searchFiltered [
        (1177870570581557212809098537145200197255, 16385, 2354505708550857130103312297788849520640, 16384, 2, [], [(7933, 4096), (3301, 2048), (2503, 2048), (43, 32), (47, 32)]),
        (19922207212474592079476198302655555353112185, 65537, 39825791598588016033759436503023926630154240, 65536, 3, [], [(16381, 8192), (3967, 2048), (3301, 2048), (2503, 2048), (43, 32), (47, 32)]),
        (32115605021660249865254133970955695635775195, 32769, 64199701168081572910482187716509330634178560, 32768, 3, [], [(26407, 16384), (8191, 4096), (3967, 2048), (2503, 2048), (43, 32), (47, 32)]),
        (24351526464524678420569679422139807388765355, 65537, 48679749174101235078744900289131431256391680, 65536, 3, [], [(20023, 16384), (8191, 4096), (3967, 2048), (3301, 2048), (43, 32), (47, 32)]),
        (1687074864338066999965353000843022961965, 8193, 3372129596881086419499875492042857512960, 8192, 2, [], [(8191, 4096), (5503, 4096), (3301, 2048), (2503, 2048), (47, 32), (31, 16)]),
        (138133172053194975279791339340260430671122812646529905, 524289, 276139088445897766767581904435035424249529285906268160, 524288, 3, [], [(524287, 262144), (16381, 8192), (5503, 4096), (7933, 4096), (2503, 2048), (127, 64), (47, 32), (13, 8)]),
        (42210864381365987404076760628898688544177628830267795, 131073, 84382387789046772093670798046745655829150506973921280, 131072, 3, [], [(131071, 65536), (20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)]),
        (322045794884955386043264800214377616285659137645, 131073, 643786527931570221661917099355664488442615562240, 131072, 3, [], [(20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])]
      59 true 2049 2048 2 [] [(313, 256), (127, 64), (43, 32), (47, 32), (31, 16), (13, 8)] 9045331642006298783907840 4529930534502862120366735
      (filterLive 2 [] (genZ 2049 [(313, 256), (127, 64), (43, 32), (47, 32), (31, 16), (13, 8)] 9045331642006298783907840 8 1 (2 * 2048) [])) = true := by
    decide +kernel
  have close175 : ∀ X, Inv P X 2049 2048 2 [] [(313, 256), (127, 64), (43, 32), (47, 32), (31, 16), (13, 8)] 9045331642006298783907840 4529930534502862120366735 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h | h | h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close153
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close154
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close157
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close159
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close161
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close162
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close171
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close174) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked175)
  have checked176 : searchFiltered [
        (154447743294999038608853436414372265, 32769, 308746529654009011124324802421063680, 32768, 3, [], [(8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32), (31, 16)]),
        (1941870982807612860494512230137985861805, 32769, 3881786272435636157038833607906468823040, 32768, 3, [], [(8191, 4096), (7933, 4096), (1663, 1024), (313, 256), (127, 64), (43, 32), (47, 32)]),
        (2227313558359847807668674153653319750958416940330369735, 1048577, 4452587820984184837287748259406995989827450038208430080, 1048576, 3, [], [(524287, 262144), (131071, 65536), (16381, 8192), (5827, 4096), (5503, 4096), (1663, 1024), (313, 256), (127, 64)]),
        (4529930534502862120366735, 2049, 9045331642006298783907840, 2048, 2, [], [(313, 256), (127, 64), (43, 32), (47, 32), (31, 16), (13, 8)])]
      53 true 1025 1024 2 [] [(313, 256), (127, 64), (43, 32), (47, 32), (31, 16), (13, 8)] 9045331642006298783907840 4529930534502862120366735
      (filterLive 2 [] (genZ 1025 [(313, 256), (127, 64), (43, 32), (47, 32), (31, 16), (13, 8)] 9045331642006298783907840 8 1 (2 * 1024) [])) = true := by
    decide +kernel
  have close176 : ∀ X, Inv P X 1025 1024 2 [] [(313, 256), (127, 64), (43, 32), (47, 32), (31, 16), (13, 8)] 9045331642006298783907840 4529930534502862120366735 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close148
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close151
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close152
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close175) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked176)
  have checked177 : searchFiltered [
        (2445399150861531817562568519759369001245415, 524289, 4888545392642934488898949532369132181258240, 524288, 3, [], [(524287, 262144), (131071, 65536), (7927, 4096), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)]),
        (36770719059039927135272611047535, 65537, 73506561956825074840670841077760, 65536, 3, [], [(8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)]),
        (4529930534502862120366735, 1025, 9045331642006298783907840, 1024, 2, [], [(313, 256), (127, 64), (43, 32), (47, 32), (31, 16), (13, 8)])]
      74 true 257 256 2 [547] [(157, 128), (127, 64), (43, 32), (47, 32), (31, 16), (13, 8)] 28806788668809868738560 14472621515983585049095
      (filterLive 2 [547] (genZ 257 [(157, 128), (127, 64), (43, 32), (47, 32), (31, 16), (13, 8)] 28806788668809868738560 8 1 (2 * 256) [])) = true := by
    decide +kernel
  have close177 : ∀ X, Inv P X 257 256 2 [547] [(157, 128), (127, 64), (43, 32), (47, 32), (31, 16), (13, 8)] 28806788668809868738560 14472621515983585049095 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close135
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close144
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close176) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked177)
  have checked178 : searchFiltered [
        (9494777172906428408005, 513, 18961430516178647777280, 512, 2, [547], [(127, 64), (103, 64), (79, 64), (43, 32), (47, 32), (31, 16)]),
        (6877942563179673738570473462924652535, 131073, 13749521335468315176138624329286942720, 131072, 3, [], [(131071, 65536), (6007, 4096), (991, 512), (157, 128), (103, 64), (43, 32)]),
        (14472621515983585049095, 257, 28806788668809868738560, 256, 2, [547], [(157, 128), (127, 64), (43, 32), (47, 32), (31, 16), (13, 8)])]
      52 true 65 64 1 [137, 547] [(43, 32), (47, 32), (31, 16), (5, 4), (13, 8)] 17804828835053568 9187910161424995
      (filterLive 1 [137, 547] (genZ 65 [(43, 32), (47, 32), (31, 16), (5, 4), (13, 8)] 17804828835053568 8 1 (2 * 64) [])) = true := by
    decide +kernel
  have close178 : ∀ X, Inv P X 65 64 1 [137, 547] [(43, 32), (47, 32), (31, 16), (5, 4), (13, 8)] 17804828835053568 9187910161424995 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close133
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close134
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close177) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked178)
  have checked179 : searchFiltered []
      56 true 131073 131072 3 [] [(131071, 65536), (15607, 8192), (191, 128), (127, 64), (103, 64), (79, 64), (43, 32)] 18778451454071088279700280133424250880 9393629652695811993569142366927859255
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (15607, 8192), (191, 128), (127, 64), (103, 64), (79, 64), (43, 32)] 18778451454071088279700280133424250880 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close179 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (15607, 8192), (191, 128), (127, 64), (103, 64), (79, 64), (43, 32)] 18778451454071088279700280133424250880 9393629652695811993569142366927859255 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked179)
  have checked180 : searchFiltered [
        (9393629652695811993569142366927859255, 131073, 18778451454071088279700280133424250880, 131072, 3, [], [(131071, 65536), (15607, 8192), (191, 128), (127, 64), (103, 64), (79, 64), (43, 32)])]
      76 true 8193 8192 2 [] [(1951, 1024), (191, 128), (127, 64), (103, 64), (79, 64), (43, 32)] 9179152667160018674390138880 4592058274251712504077252415
      (filterLive 2 [] (genZ 8193 [(1951, 1024), (191, 128), (127, 64), (103, 64), (79, 64), (43, 32)] 9179152667160018674390138880 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close180 : ∀ X, Inv P X 8193 8192 2 [] [(1951, 1024), (191, 128), (127, 64), (103, 64), (79, 64), (43, 32)] 9179152667160018674390138880 4592058274251712504077252415 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close179) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked180)
  have checked181 : searchFiltered []
      41 true 131073 131072 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (823, 512), (257, 256), (127, 64), (79, 64)] 170331671531685580781143123375996942638120960 85205955539538103705097577579915925093724305
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (15607, 8192), (8191, 4096), (823, 512), (257, 256), (127, 64), (79, 64)] 170331671531685580781143123375996942638120960 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close181 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (823, 512), (257, 256), (127, 64), (79, 64)] 170331671531685580781143123375996942638120960 85205955539538103705097577579915925093724305 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked181)
  have checked182 : searchFiltered [
        (85205955539538103705097577579915925093724305, 131073, 170331671531685580781143123375996942638120960, 131072, 3, [], [(131071, 65536), (15607, 8192), (8191, 4096), (823, 512), (257, 256), (127, 64), (79, 64)])]
      43 true 8193 8192 2 [] [(8191, 4096), (1951, 1024), (823, 512), (257, 256), (127, 64), (79, 64)] 83260348749520328107773798603816960 41652771890849608453497370041269065
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (1951, 1024), (823, 512), (257, 256), (127, 64), (79, 64)] 83260348749520328107773798603816960 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close182 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (1951, 1024), (823, 512), (257, 256), (127, 64), (79, 64)] 83260348749520328107773798603816960 41652771890849608453497370041269065 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close181) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked182)
  have checked183 : searchFiltered [
        (41652771890849608453497370041269065, 8193, 83260348749520328107773798603816960, 8192, 2, [], [(8191, 4096), (1951, 1024), (823, 512), (257, 256), (127, 64), (79, 64)])]
      52 true 513 512 2 [547] [(257, 256), (127, 64), (103, 64), (79, 64), (61, 32)] 6318896719516534371778560 3167013228503278258559455
      (filterLive 2 [547] (genZ 513 [(257, 256), (127, 64), (103, 64), (79, 64), (61, 32)] 6318896719516534371778560 8 1 (2 * 512) [])) = true := by
    decide +kernel
  have close183 : ∀ X, Inv P X 513 512 2 [547] [(257, 256), (127, 64), (103, 64), (79, 64), (61, 32)] 6318896719516534371778560 3167013228503278258559455 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close182) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked183)
  have checked184 : searchFiltered []
      41 true 131073 131072 3 [] [(131071, 65536), (6121, 4096), (487, 256), (127, 64), (103, 64), (79, 64), (43, 32)] 17275864959106734159208545013917167533424640 8641955027539964792286678027169040344313815
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (6121, 4096), (487, 256), (127, 64), (103, 64), (79, 64), (43, 32)] 17275864959106734159208545013917167533424640 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close184 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (6121, 4096), (487, 256), (127, 64), (103, 64), (79, 64), (43, 32)] 17275864959106734159208545013917167533424640 8641955027539964792286678027169040344313815 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked184)
  have checked185 : searchFiltered []
      38 true 32769 32768 3 [] [(10111, 8192), (15583, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (127, 64), (103, 64)] 49959229526409868393454949658913909885129195520 24992016548108990678488329991032507109661562685
      (filterLive 3 [] (genZ 32769 [(10111, 8192), (15583, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (127, 64), (103, 64)] 49959229526409868393454949658913909885129195520 8 1 (2 * 32768) [])) = true := by
    decide +kernel
  have close185 : ∀ X, Inv P X 32769 32768 3 [] [(10111, 8192), (15583, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (127, 64), (103, 64)] 49959229526409868393454949658913909885129195520 24992016548108990678488329991032507109661562685 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked185)
  have checked186 : searchFiltered [
        (24992016548108990678488329991032507109661562685, 32769, 49959229526409868393454949658913909885129195520, 32768, 3, [], [(10111, 8192), (15583, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (127, 64), (103, 64)])]
      71 true 8193 8192 2 [] [(8191, 4096), (5503, 4096), (1531, 1024), (487, 256), (127, 64), (103, 64), (79, 64)] 317029540745358024478097297301244477440 158619332773911505401690659280602441245
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (5503, 4096), (1531, 1024), (487, 256), (127, 64), (103, 64), (79, 64)] 317029540745358024478097297301244477440 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close186 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (1531, 1024), (487, 256), (127, 64), (103, 64), (79, 64)] 317029540745358024478097297301244477440 158619332773911505401690659280602441245 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close185) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked186)
  have checked187 : searchFiltered [
        (8641955027539964792286678027169040344313815, 131073, 17275864959106734159208545013917167533424640, 131072, 3, [], [(131071, 65536), (6121, 4096), (487, 256), (127, 64), (103, 64), (79, 64), (43, 32)]),
        (158619332773911505401690659280602441245, 8193, 317029540745358024478097297301244477440, 8192, 2, [], [(8191, 4096), (5503, 4096), (1531, 1024), (487, 256), (127, 64), (103, 64), (79, 64)])]
      62 true 2049 2048 2 [] [(1531, 1024), (487, 256), (127, 64), (103, 64), (79, 64), (43, 32)] 7031230943044574304582846382080 3519003347457950992152373425565
      (filterLive 2 [] (genZ 2049 [(1531, 1024), (487, 256), (127, 64), (103, 64), (79, 64), (43, 32)] 7031230943044574304582846382080 8 1 (2 * 2048) [])) = true := by
    decide +kernel
  have close187 : ∀ X, Inv P X 2049 2048 2 [] [(1531, 1024), (487, 256), (127, 64), (103, 64), (79, 64), (43, 32)] 7031230943044574304582846382080 3519003347457950992152373425565 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close184
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close186) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked187)
  have checked188 : searchFiltered []
      45 true 1048577 1048576 3 [] [(524287, 262144), (131071, 65536), (16381, 8192), (6793, 4096), (6121, 4096), (1951, 1024), (823, 512), (127, 64)] 27219448964915329758529867105231194731485346465739245128431697920 13615957445527433714647249813517224801254470050706341093218479485
      (filterLive 3 [] (genZ 1048577 [(524287, 262144), (131071, 65536), (16381, 8192), (6793, 4096), (6121, 4096), (1951, 1024), (823, 512), (127, 64)] 27219448964915329758529867105231194731485346465739245128431697920 8 1 (2 * 1048576) [])) = true := by
    decide +kernel
  have close188 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (131071, 65536), (16381, 8192), (6793, 4096), (6121, 4096), (1951, 1024), (823, 512), (127, 64)] 27219448964915329758529867105231194731485346465739245128431697920 13615957445527433714647249813517224801254470050706341093218479485 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked188)
  have checked189 : searchFiltered []
      70 true 1048577 1048576 3 [] [(1048573, 524288), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)] 16441577035725851066268380858478026454578359387786136862018771426807046471680 8224552658441131446208260004227655486779880543151839584590093221350917695405
      (filterLive 3 [] (genZ 1048577 [(1048573, 524288), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)] 16441577035725851066268380858478026454578359387786136862018771426807046471680 8 1 (2 * 1048576) [])) = true := by
    decide +kernel
  have close189 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048573, 524288), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)] 16441577035725851066268380858478026454578359387786136862018771426807046471680 8224552658441131446208260004227655486779880543151839584590093221350917695405 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked189)
  have checked190 : searchFiltered []
      45 true 1048577 1048576 3 [] [(524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)] 15679939647297998106255143517270146365042771790818899631326707916472320 7843567074911457233982049894692744793905508289028841658701962783087985
      (filterLive 3 [] (genZ 1048577 [(524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)] 15679939647297998106255143517270146365042771790818899631326707916472320 8 1 (2 * 1048576) [])) = true := by
    decide +kernel
  have close190 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)] 15679939647297998106255143517270146365042771790818899631326707916472320 7843567074911457233982049894692744793905508289028841658701962783087985 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked190)
  have checked191 : searchFiltered [
        (8224552658441131446208260004227655486779880543151839584590093221350917695405, 1048577, 16441577035725851066268380858478026454578359387786136862018771426807046471680, 1048576, 3, [], [(1048573, 524288), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)]),
        (7843567074911457233982049894692744793905508289028841658701962783087985, 1048577, 15679939647297998106255143517270146365042771790818899631326707916472320, 1048576, 3, [], [(524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)])]
      49 true 262145 262144 3 [] [(131071, 65536), (15607, 8192), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)] 59883208353736204402940111192015574244702091445953479311360 29955459543294409825973507273904660506700579816186260283985
      (filterLive 3 [] (genZ 262145 [(131071, 65536), (15607, 8192), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)] 59883208353736204402940111192015574244702091445953479311360 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close191 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (15607, 8192), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)] 59883208353736204402940111192015574244702091445953479311360 29955459543294409825973507273904660506700579816186260283985 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close189
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close190) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked191)
  have checked192 : searchFiltered []
      39 true 524289 524288 3 [] [(499423, 262144), (131071, 65536), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 729210492658849827899799467148663295308328850260024566679897940951040 364772717805960005077287495153625159693416022943839132478330109210835
      (filterLive 3 [] (genZ 524289 [(499423, 262144), (131071, 65536), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 729210492658849827899799467148663295308328850260024566679897940951040 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close192 : ∀ X, Inv P X 524289 524288 3 [] [(499423, 262144), (131071, 65536), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 729210492658849827899799467148663295308328850260024566679897940951040 364772717805960005077287495153625159693416022943839132478330109210835 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked192)
  have checked193 : searchFiltered []
      46 true 1048577 1048576 3 [] [(1048573, 524288), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 802698595291203238164176823529057561764630609969922542429802707830723051520 401533301695865519101168687569948965560757408087035291050160479425441001895
      (filterLive 3 [] (genZ 1048577 [(1048573, 524288), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 802698595291203238164176823529057561764630609969922542429802707830723051520 8 1 (2 * 1048576) [])) = true := by
    decide +kernel
  have close193 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048573, 524288), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 802698595291203238164176823529057561764630609969922542429802707830723051520 401533301695865519101168687569948965560757408087035291050160479425441001895 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked193)
  have checked194 : searchFiltered [
        (401533301695865519101168687569948965560757408087035291050160479425441001895, 1048577, 802698595291203238164176823529057561764630609969922542429802707830723051520, 1048576, 3, [], [(1048573, 524288), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)])]
      44 true 524289 524288 3 [] [(524287, 262144), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 765514494247619374659467833008502558488605105571874319246712876564480 382933092589515006681622250019740128308431943304887014113619632992115
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 765514494247619374659467833008502558488605105571874319246712876564480 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close194 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 765514494247619374659467833008502558488605105571874319246712876564480 382933092589515006681622250019740128308431943304887014113619632992115 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close193) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked194)
  have checked195 : searchFiltered [
        (364772717805960005077287495153625159693416022943839132478330109210835, 524289, 729210492658849827899799467148663295308328850260024566679897940951040, 524288, 3, [], [(499423, 262144), (131071, 65536), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)]),
        (382933092589515006681622250019740128308431943304887014113619632992115, 524289, 765514494247619374659467833008502558488605105571874319246712876564480, 524288, 3, [], [(524287, 262144), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)])]
      61 true 262145 262144 3 [] [(131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 1460103024001349210089622179047589413621149264472721708768296960 730388303714406435180773603045164439149610696631591121110421645
      (filterLive 3 [] (genZ 262145 [(131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 1460103024001349210089622179047589413621149264472721708768296960 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close195 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 1460103024001349210089622179047589413621149264472721708768296960 730388303714406435180773603045164439149610696631591121110421645 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close192
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close194) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked195)
  have checked196 : searchFiltered []
      49 true 16385 16384 2 [] [(15607, 8192), (12241, 8192), (8191, 4096), (823, 512), (127, 64), (79, 64), (43, 32)] 679996461138901303630769794604101270038859141601034240 340178441155407748524260658136548099499904345232846895
      (filterLive 2 [] (genZ 16385 [(15607, 8192), (12241, 8192), (8191, 4096), (823, 512), (127, 64), (79, 64), (43, 32)] 679996461138901303630769794604101270038859141601034240 8 1 (2 * 16384) [])) = true := by
    decide +kernel
  have close196 : ∀ X, Inv P X 16385 16384 2 [] [(15607, 8192), (12241, 8192), (8191, 4096), (823, 512), (127, 64), (79, 64), (43, 32)] 679996461138901303630769794604101270038859141601034240 340178441155407748524260658136548099499904345232846895 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked196)
  have checked197 : searchFiltered [
        (730388303714406435180773603045164439149610696631591121110421645, 262145, 1460103024001349210089622179047589413621149264472721708768296960, 262144, 3, [], [(131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)]),
        (340178441155407748524260658136548099499904345232846895, 16385, 679996461138901303630769794604101270038859141601034240, 16384, 2, [], [(15607, 8192), (12241, 8192), (8191, 4096), (823, 512), (127, 64), (79, 64), (43, 32)])]
      54 true 8193 8192 2 [] [(8191, 4096), (6121, 4096), (1951, 1024), (823, 512), (127, 64), (79, 64), (43, 32)] 3558828181575987236796960272866936511885475840 1780616766303205106149834819722865497853942585
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (6121, 4096), (1951, 1024), (823, 512), (127, 64), (79, 64), (43, 32)] 3558828181575987236796960272866936511885475840 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close197 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6121, 4096), (1951, 1024), (823, 512), (127, 64), (79, 64), (43, 32)] 3558828181575987236796960272866936511885475840 1780616766303205106149834819722865497853942585 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close195
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close196) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked197)
  have checked198 : searchFiltered [
        (13615957445527433714647249813517224801254470050706341093218479485, 1048577, 27219448964915329758529867105231194731485346465739245128431697920, 1048576, 3, [], [(524287, 262144), (131071, 65536), (16381, 8192), (6793, 4096), (6121, 4096), (1951, 1024), (823, 512), (127, 64)]),
        (29955459543294409825973507273904660506700579816186260283985, 262145, 59883208353736204402940111192015574244702091445953479311360, 262144, 3, [], [(131071, 65536), (15607, 8192), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)]),
        (1780616766303205106149834819722865497853942585, 8193, 3558828181575987236796960272866936511885475840, 8192, 2, [], [(8191, 4096), (6121, 4096), (1951, 1024), (823, 512), (127, 64), (79, 64), (43, 32)])]
      51 true 4097 4096 2 [] [(3061, 2048), (1951, 1024), (823, 512), (127, 64), (79, 64), (43, 32)] 70961657670497795572005298849877852160 35514945532126992840689101925375506735
      (filterLive 2 [] (genZ 4097 [(3061, 2048), (1951, 1024), (823, 512), (127, 64), (79, 64), (43, 32)] 70961657670497795572005298849877852160 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close198 : ∀ X, Inv P X 4097 4096 2 [] [(3061, 2048), (1951, 1024), (823, 512), (127, 64), (79, 64), (43, 32)] 70961657670497795572005298849877852160 35514945532126992840689101925375506735 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close188
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close191
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close197) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked198)
  have checked199 : searchFiltered []
      47 true 33554433 33554432 4 [] [(33554167, 16777216), (210943, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (43, 32)] 1734937089373493642583054722339130861961746981369769754442470522880 867865218203659670631821927930908599509386571187936893870758962745
      (filterLive 4 [] (genZ 33554433 [(33554167, 16777216), (210943, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (43, 32)] 1734937089373493642583054722339130861961746981369769754442470522880 8 1 (2 * 33554432) [])) = true := by
    decide +kernel
  have close199 : ∀ X, Inv P X 33554433 33554432 4 [] [(33554167, 16777216), (210943, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (43, 32)] 1734937089373493642583054722339130861961746981369769754442470522880 867865218203659670631821927930908599509386571187936893870758962745 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked199)
  have checked200 : searchFiltered []
      57 true 524289 524288 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)] 30639622218875338759287416599557947616135555380674560 15326864044389482619132656161331071426168266285170065
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)] 30639622218875338759287416599557947616135555380674560 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close200 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)] 30639622218875338759287416599557947616135555380674560 15326864044389482619132656161331071426168266285170065 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked200)
  have checked201 : searchFiltered [
        (867865218203659670631821927930908599509386571187936893870758962745, 33554433, 1734937089373493642583054722339130861961746981369769754442470522880, 33554432, 4, [], [(33554167, 16777216), (210943, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (43, 32)]),
        (15326864044389482619132656161331071426168266285170065, 524289, 30639622218875338759287416599557947616135555380674560, 524288, 3, [], [(524287, 262144), (131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)])]
      61 true 131073 131072 3 [] [(131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)] 58440441549063375013899644087901969177504645120 29233728939282268336107239281788546018055504495
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)] 58440441549063375013899644087901969177504645120 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close201 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)] 58440441549063375013899644087901969177504645120 29233728939282268336107239281788546018055504495 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close199
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close200) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked201)
  have checked202 : searchFiltered []
      52 true 8388609 8388608 4 [] [(4534471, 4194304), (4194271, 2097152), (524287, 262144), (499423, 262144), (48991, 32768), (16381, 8192), (631, 512), (127, 64)] 6553128988571763358563472133926286459536022498932789169040522769544316171259100528640 3278062946326540854811484158253380778600419951824147684361329225207795900529994541145
      (filterLive 4 [] (genZ 8388609 [(4534471, 4194304), (4194271, 2097152), (524287, 262144), (499423, 262144), (48991, 32768), (16381, 8192), (631, 512), (127, 64)] 6553128988571763358563472133926286459536022498932789169040522769544316171259100528640 8 1 (2 * 8388608) [])) = true := by
    decide +kernel
  have close202 : ∀ X, Inv P X 8388609 8388608 4 [] [(4534471, 4194304), (4194271, 2097152), (524287, 262144), (499423, 262144), (48991, 32768), (16381, 8192), (631, 512), (127, 64)] 6553128988571763358563472133926286459536022498932789169040522769544316171259100528640 3278062946326540854811484158253380778600419951824147684361329225207795900529994541145 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked202)
  have checked203 : searchFiltered [
        (3278062946326540854811484158253380778600419951824147684361329225207795900529994541145, 8388609, 6553128988571763358563472133926286459536022498932789169040522769544316171259100528640, 8388608, 4, [], [(4534471, 4194304), (4194271, 2097152), (524287, 262144), (499423, 262144), (48991, 32768), (16381, 8192), (631, 512), (127, 64)])]
      44 true 262145 262144 3 [] [(131071, 65536), (48991, 32768), (15607, 8192), (16381, 8192), (5503, 4096), (631, 512), (127, 64), (103, 64)] 1315909658211576196001186105080248858791345566786854668206080 658258603402820353327556083606203270365104775428098847237345
      (filterLive 3 [] (genZ 262145 [(131071, 65536), (48991, 32768), (15607, 8192), (16381, 8192), (5503, 4096), (631, 512), (127, 64), (103, 64)] 1315909658211576196001186105080248858791345566786854668206080 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close203 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (48991, 32768), (15607, 8192), (16381, 8192), (5503, 4096), (631, 512), (127, 64), (103, 64)] 1315909658211576196001186105080248858791345566786854668206080 658258603402820353327556083606203270365104775428098847237345 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close202) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked203)
  have checked204 : searchFiltered []
      66 true 16777217 16777216 4 [] [(16777183, 8388608), (3135487, 2097152), (499423, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64)] 40911637477276567712298561755086354971441107507135046054122928162959080150608487195638497280 20465172889256165266792399252798139980354900451997637596693019833893157762617046730619483935
      (filterLive 4 [] (genZ 16777217 [(16777183, 8388608), (3135487, 2097152), (499423, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64)] 40911637477276567712298561755086354971441107507135046054122928162959080150608487195638497280 8 1 (2 * 16777216) [])) = true := by
    decide +kernel
  have close204 : ∀ X, Inv P X 16777217 16777216 4 [] [(16777183, 8388608), (3135487, 2097152), (499423, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64)] 40911637477276567712298561755086354971441107507135046054122928162959080150608487195638497280 20465172889256165266792399252798139980354900451997637596693019833893157762617046730619483935 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked204)
  have checked205 : searchFiltered [
        (20465172889256165266792399252798139980354900451997637596693019833893157762617046730619483935, 16777217, 40911637477276567712298561755086354971441107507135046054122928162959080150608487195638497280, 16777216, 4, [], [(16777183, 8388608), (3135487, 2097152), (499423, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64)])]
      66 true 262145 262144 3 [] [(262111, 131072), (131071, 65536), (13183, 8192), (15607, 8192), (5503, 4096), (1531, 1024), (631, 512), (127, 64)] 5665889266447230753781723582422599919759993452814465037762560 2834257658303466262035201831132687902529463536669254612009035
      (filterLive 3 [] (genZ 262145 [(262111, 131072), (131071, 65536), (13183, 8192), (15607, 8192), (5503, 4096), (1531, 1024), (631, 512), (127, 64)] 5665889266447230753781723582422599919759993452814465037762560 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close205 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (13183, 8192), (15607, 8192), (5503, 4096), (1531, 1024), (631, 512), (127, 64)] 5665889266447230753781723582422599919759993452814465037762560 2834257658303466262035201831132687902529463536669254612009035 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close204) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked205)
  have checked206 : searchFiltered []
      77 true 524289 524288 3 [] [(524287, 262144), (499423, 262144), (195967, 131072), (131071, 65536), (13183, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64)] 1109189283247650873298447870915895502846417197338630346157563463157678080 554848803712941057217282841607075074034541835184529256627708743109576395
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (499423, 262144), (195967, 131072), (131071, 65536), (13183, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64)] 1109189283247650873298447870915895502846417197338630346157563463157678080 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close206 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (499423, 262144), (195967, 131072), (131071, 65536), (13183, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64)] 1109189283247650873298447870915895502846417197338630346157563463157678080 554848803712941057217282841607075074034541835184529256627708743109576395 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked206)
  have checked207 : searchFiltered [
        (2834257658303466262035201831132687902529463536669254612009035, 262145, 5665889266447230753781723582422599919759993452814465037762560, 262144, 3, [], [(262111, 131072), (131071, 65536), (13183, 8192), (15607, 8192), (5503, 4096), (1531, 1024), (631, 512), (127, 64)]),
        (554848803712941057217282841607075074034541835184529256627708743109576395, 524289, 1109189283247650873298447870915895502846417197338630346157563463157678080, 524288, 3, [], [(524287, 262144), (499423, 262144), (195967, 131072), (131071, 65536), (13183, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64)])]
      38 true 65537 65536 3 [] [(13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (631, 512), (127, 64)] 164919212337094739766241519487601263788852028375040 82498769052734472897837186219187715478613430592235
      (filterLive 3 [] (genZ 65537 [(13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (631, 512), (127, 64)] 164919212337094739766241519487601263788852028375040 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close207 : ∀ X, Inv P X 65537 65536 3 [] [(13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (631, 512), (127, 64)] 164919212337094739766241519487601263788852028375040 82498769052734472897837186219187715478613430592235 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close205
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close206) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked207)
  have checked208 : searchFiltered []
      60 true 65537 65536 3 [] [(48991, 32768), (52321, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (631, 512)] 838889009018039155890610781514141227145435964386525346529280 419642917381233782851240014854649361135984972599482782147195
      (filterLive 3 [] (genZ 65537 [(48991, 32768), (52321, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (631, 512)] 838889009018039155890610781514141227145435964386525346529280 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close208 : ∀ X, Inv P X 65537 65536 3 [] [(48991, 32768), (52321, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (631, 512)] 838889009018039155890610781514141227145435964386525346529280 419642917381233782851240014854649361135984972599482782147195 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked208)
  have checked209 : searchFiltered [
        (658258603402820353327556083606203270365104775428098847237345, 262145, 1315909658211576196001186105080248858791345566786854668206080, 262144, 3, [], [(131071, 65536), (48991, 32768), (15607, 8192), (16381, 8192), (5503, 4096), (631, 512), (127, 64), (103, 64)]),
        (82498769052734472897837186219187715478613430592235, 65537, 164919212337094739766241519487601263788852028375040, 65536, 3, [], [(13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (631, 512), (127, 64)]),
        (419642917381233782851240014854649361135984972599482782147195, 65537, 838889009018039155890610781514141227145435964386525346529280, 65536, 3, [], [(48991, 32768), (52321, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (631, 512)])]
      63 true 8193 8192 2 [] [(8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (631, 512), (127, 64), (103, 64)] 801450679004265085880629967577546038968320 400971759364763346984432727962676250452435
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (631, 512), (127, 64), (103, 64)] 801450679004265085880629967577546038968320 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close209 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (631, 512), (127, 64), (103, 64)] 801450679004265085880629967577546038968320 400971759364763346984432727962676250452435 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close203
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close207
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close208) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked209)
  have checked210 : searchFiltered []
      49 true 1048577 1048576 3 [] [(1048447, 524288), (1048573, 524288), (131071, 65536), (97927, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)] 9190259581474700119777695502153844850561396337745151825764633096870208013357547520 4597234742853238908229558773072793148803415553105746781397218802586312007853741795
      (filterLive 3 [] (genZ 1048577 [(1048447, 524288), (1048573, 524288), (131071, 65536), (97927, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)] 9190259581474700119777695502153844850561396337745151825764633096870208013357547520 8 1 (2 * 1048576) [])) = true := by
    decide +kernel
  have close210 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048447, 524288), (1048573, 524288), (131071, 65536), (97927, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)] 9190259581474700119777695502153844850561396337745151825764633096870208013357547520 4597234742853238908229558773072793148803415553105746781397218802586312007853741795 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked210)
  have checked211 : searchFiltered []
      50 true 2097153 2097152 3 [] [(1397761, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (97927, 65536), (13183, 8192), (631, 512), (61, 32)] 25688479541148501665823696214058774571504050724909737144497549298237704953610366290493440 12850120435359030341572816422809047655296170510199855198131989264422204221314867514061795
      (filterLive 3 [] (genZ 2097153 [(1397761, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (97927, 65536), (13183, 8192), (631, 512), (61, 32)] 25688479541148501665823696214058774571504050724909737144497549298237704953610366290493440 8 1 (2 * 2097152) [])) = true := by
    decide +kernel
  have close211 : ∀ X, Inv P X 2097153 2097152 3 [] [(1397761, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (97927, 65536), (13183, 8192), (631, 512), (61, 32)] 25688479541148501665823696214058774571504050724909737144497549298237704953610366290493440 12850120435359030341572816422809047655296170510199855198131989264422204221314867514061795 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked211)
  have checked212 : searchFiltered [
        (4597234742853238908229558773072793148803415553105746781397218802586312007853741795, 1048577, 9190259581474700119777695502153844850561396337745151825764633096870208013357547520, 1048576, 3, [], [(1048447, 524288), (1048573, 524288), (131071, 65536), (97927, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)]),
        (12850120435359030341572816422809047655296170510199855198131989264422204221314867514061795, 2097153, 25688479541148501665823696214058774571504050724909737144497549298237704953610366290493440, 2097152, 3, [], [(1397761, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (97927, 65536), (13183, 8192), (631, 512), (61, 32)])]
      48 true 262145 262144 3 [] [(131071, 65536), (97927, 65536), (13183, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)] 15944535808850001239814284713716593478094227925617279327818219520 7975950293779820682154745049872645595101321269956701151899584735
      (filterLive 3 [] (genZ 262145 [(131071, 65536), (97927, 65536), (13183, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)] 15944535808850001239814284713716593478094227925617279327818219520 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close212 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (97927, 65536), (13183, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)] 15944535808850001239814284713716593478094227925617279327818219520 7975950293779820682154745049872645595101321269956701151899584735 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close210
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close211) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked212)
  have checked213 : searchFiltered []
      48 true 524289 524288 3 [] [(524287, 262144), (499711, 262144), (391711, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64)] 2295956814795635798698183243218586156898021378124158565610664408288066015621051811102720 1148506392988320399258043960894202211931313356300105141538133042353135526479412086017285
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (499711, 262144), (391711, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64)] 2295956814795635798698183243218586156898021378124158565610664408288066015621051811102720 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close213 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (499711, 262144), (391711, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64)] 2295956814795635798698183243218586156898021378124158565610664408288066015621051811102720 1148506392988320399258043960894202211931313356300105141538133042353135526479412086017285 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked213)
  have checked214 : searchFiltered [
        (1148506392988320399258043960894202211931313356300105141538133042353135526479412086017285, 524289, 2295956814795635798698183243218586156898021378124158565610664408288066015621051811102720, 524288, 3, [], [(524287, 262144), (499711, 262144), (391711, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64)])]
      29 true 131073 131072 3 [] [(131071, 65536), (13183, 8192), (12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)] 162818967086532975653687246892784428131833877191582380195840 81447918283821833428520684283932374065388720883481584771305
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (13183, 8192), (12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)] 162818967086532975653687246892784428131833877191582380195840 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close214 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (13183, 8192), (12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)] 162818967086532975653687246892784428131833877191582380195840 81447918283821833428520684283932374065388720883481584771305 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close213) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked214)
  have checked215 : searchFiltered []
      60 true 16385 16384 2 [] [(12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (103, 64), (61, 32)] 94221035882415687953203191394241358546281252782080 47136694475101810774892288719011472883392025313385
      (filterLive 2 [] (genZ 16385 [(12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (103, 64), (61, 32)] 94221035882415687953203191394241358546281252782080 8 1 (2 * 16384) [])) = true := by
    decide +kernel
  have close215 : ∀ X, Inv P X 16385 16384 2 [] [(12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (103, 64), (61, 32)] 94221035882415687953203191394241358546281252782080 47136694475101810774892288719011472883392025313385 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked215)
  have checked216 : searchFiltered [
        (7975950293779820682154745049872645595101321269956701151899584735, 262145, 15944535808850001239814284713716593478094227925617279327818219520, 262144, 3, [], [(131071, 65536), (97927, 65536), (13183, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)]),
        (81447918283821833428520684283932374065388720883481584771305, 131073, 162818967086532975653687246892784428131833877191582380195840, 131072, 3, [], [(131071, 65536), (13183, 8192), (12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)]),
        (47136694475101810774892288719011472883392025313385, 16385, 94221035882415687953203191394241358546281252782080, 16384, 2, [], [(12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (103, 64), (61, 32)])]
      56 true 8193 8192 2 [] [(8191, 4096), (5503, 4096), (6121, 4096), (631, 512), (127, 64), (103, 64), (61, 32)] 7696539444732534549354941299970704014563082240 3850722528804984133231949082510536139481416985
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (5503, 4096), (6121, 4096), (631, 512), (127, 64), (103, 64), (61, 32)] 7696539444732534549354941299970704014563082240 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close216 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (6121, 4096), (631, 512), (127, 64), (103, 64), (61, 32)] 7696539444732534549354941299970704014563082240 3850722528804984133231949082510536139481416985 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close212
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close214
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close215) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked216)
  have checked217 : searchFiltered [
        (29233728939282268336107239281788546018055504495, 131073, 58440441549063375013899644087901969177504645120, 131072, 3, [], [(131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)]),
        (400971759364763346984432727962676250452435, 8193, 801450679004265085880629967577546038968320, 8192, 2, [], [(8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (631, 512), (127, 64), (103, 64)]),
        (3850722528804984133231949082510536139481416985, 8193, 7696539444732534549354941299970704014563082240, 8192, 2, [], [(8191, 4096), (5503, 4096), (6121, 4096), (631, 512), (127, 64), (103, 64), (61, 32)])]
      53 true 1025 1024 2 [] [(631, 512), (383, 256), (127, 64), (103, 64), (43, 32), (61, 32)] 5943877546767553076039516160 2978138474599504928330113495
      (filterLive 2 [] (genZ 1025 [(631, 512), (383, 256), (127, 64), (103, 64), (43, 32), (61, 32)] 5943877546767553076039516160 8 1 (2 * 1024) [])) = true := by
    decide +kernel
  have close217 : ∀ X, Inv P X 1025 1024 2 [] [(631, 512), (383, 256), (127, 64), (103, 64), (43, 32), (61, 32)] 5943877546767553076039516160 2978138474599504928330113495 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close201
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close209
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close216) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked217)
  have checked218 : searchFiltered [
        (35514945532126992840689101925375506735, 4097, 70961657670497795572005298849877852160, 4096, 2, [], [(3061, 2048), (1951, 1024), (823, 512), (127, 64), (79, 64), (43, 32)]),
        (2978138474599504928330113495, 1025, 5943877546767553076039516160, 1024, 2, [], [(631, 512), (383, 256), (127, 64), (103, 64), (43, 32), (61, 32)])]
      38 true 513 512 2 [547] [(383, 256), (127, 64), (103, 64), (79, 64), (43, 32), (61, 32)] 9404869536024609297530880 4719712321076869933962145
      (filterLive 2 [547] (genZ 513 [(383, 256), (127, 64), (103, 64), (79, 64), (43, 32), (61, 32)] 9404869536024609297530880 8 1 (2 * 512) [])) = true := by
    decide +kernel
  have close218 : ∀ X, Inv P X 513 512 2 [547] [(383, 256), (127, 64), (103, 64), (79, 64), (43, 32), (61, 32)] 9404869536024609297530880 4719712321076869933962145 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close198
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close217) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked218)
  have checked219 : searchFiltered []
      50 true 513 512 2 [547] [(487, 256), (127, 64), (103, 64), (79, 64), (43, 32)] 11952021702031274315612160 6001305222883644015246905
      (filterLive 2 [547] (genZ 513 [(487, 256), (127, 64), (103, 64), (79, 64), (43, 32)] 11952021702031274315612160 8 1 (2 * 512) [])) = true := by
    decide +kernel
  have close219 : ∀ X, Inv P X 513 512 2 [547] [(487, 256), (127, 64), (103, 64), (79, 64), (43, 32)] 11952021702031274315612160 6001305222883644015246905 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked219)
  have checked220 : searchFiltered []
      47 true 131073 131072 3 [] [(131071, 65536), (40063, 32768), (13183, 8192), (8191, 4096), (257, 256), (61, 32)] 1389054845746078784499176932888072100260085760 694850547950597204197581529753296570117355285
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (40063, 32768), (13183, 8192), (8191, 4096), (257, 256), (61, 32)] 1389054845746078784499176932888072100260085760 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close220 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (40063, 32768), (13183, 8192), (8191, 4096), (257, 256), (61, 32)] 1389054845746078784499176932888072100260085760 694850547950597204197581529753296570117355285 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked220)
  have checked221 : searchFiltered []
      66 true 131073 131072 3 [] [(131071, 65536), (40063, 32768), (8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (103, 64)] 2581075579171542832595601800346218653348148879032320 1291144280639524449523634229849260457212192915084215
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (40063, 32768), (8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (103, 64)] 2581075579171542832595601800346218653348148879032320 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close221 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (40063, 32768), (8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (103, 64)] 2581075579171542832595601800346218653348148879032320 1291144280639524449523634229849260457212192915084215 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked221)
  have checked222 : searchFiltered [
        (1291144280639524449523634229849260457212192915084215, 131073, 2581075579171542832595601800346218653348148879032320, 131072, 3, [], [(131071, 65536), (40063, 32768), (8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (103, 64)])]
      51 true 4097 4096 2 [] [(1951, 1024), (1531, 1024), (313, 256), (103, 64), (43, 32)] 10901044673322731887467630459617280 5454918384508855633804215681233335
      (filterLive 2 [] (genZ 4097 [(1951, 1024), (1531, 1024), (313, 256), (103, 64), (43, 32)] 10901044673322731887467630459617280 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close222 : ∀ X, Inv P X 4097 4096 2 [] [(1951, 1024), (1531, 1024), (313, 256), (103, 64), (43, 32)] 10901044673322731887467630459617280 5454918384508855633804215681233335 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close221) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked222)
  have checked223 : searchFiltered []
      59 true 524289 524288 3 [] [(524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32)] 12045293403662024175761143512951016830436138615693828423680 6025411396812854608233236343330926128735529629910306712235
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32)] 12045293403662024175761143512951016830436138615693828423680 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close223 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32)] 12045293403662024175761143512951016830436138615693828423680 6025411396812854608233236343330926128735529629910306712235 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked223)
  have checked224 : searchFiltered [
        (6025411396812854608233236343330926128735529629910306712235, 524289, 12045293403662024175761143512951016830436138615693828423680, 524288, 3, [], [(524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32)])]
      51 true 262145 262144 3 [] [(131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)] 45975629773349822482678701494038016575175393280 22998457328745273850556348645835897763309341355
      (filterLive 3 [] (genZ 262145 [(131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)] 45975629773349822482678701494038016575175393280 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close224 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)] 45975629773349822482678701494038016575175393280 22998457328745273850556348645835897763309341355 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close223) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked224)
  have checked225 : searchFiltered [
        (22998457328745273850556348645835897763309341355, 262145, 45975629773349822482678701494038016575175393280, 262144, 3, [], [(131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)])]
      70 true 65537 65536 3 [] [(8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)] 350766218363569812642507183029464848138240 175465643267734844859323180915960798066005
      (filterLive 3 [] (genZ 65537 [(8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)] 350766218363569812642507183029464848138240 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close225 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)] 350766218363569812642507183029464848138240 175465643267734844859323180915960798066005 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close224) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked225)
  have checked226 : searchFiltered []
      56 true 65537 65536 3 [] [(40063, 32768), (31231, 16384), (8191, 4096), (5503, 4096), (6121, 4096), (103, 64)] 5906215510033840716206315877307771475138127330740797440 2954489786287532978418602116955804447332986203317482565
      (filterLive 3 [] (genZ 65537 [(40063, 32768), (31231, 16384), (8191, 4096), (5503, 4096), (6121, 4096), (103, 64)] 5906215510033840716206315877307771475138127330740797440 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close226 : ∀ X, Inv P X 65537 65536 3 [] [(40063, 32768), (31231, 16384), (8191, 4096), (5503, 4096), (6121, 4096), (103, 64)] 5906215510033840716206315877307771475138127330740797440 2954489786287532978418602116955804447332986203317482565 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked226)
  have checked227 : searchFiltered []
      55 true 16385 16384 2 [] [(13183, 8192), (12241, 8192), (8191, 4096), (313, 256), (43, 32), (61, 32)] 138412824423559601189248619916086210851373014056960 69244418545040849944974975352667508343207405787605
      (filterLive 2 [] (genZ 16385 [(13183, 8192), (12241, 8192), (8191, 4096), (313, 256), (43, 32), (61, 32)] 138412824423559601189248619916086210851373014056960 8 1 (2 * 16384) [])) = true := by
    decide +kernel
  have close227 : ∀ X, Inv P X 16385 16384 2 [] [(13183, 8192), (12241, 8192), (8191, 4096), (313, 256), (43, 32), (61, 32)] 138412824423559601189248619916086210851373014056960 69244418545040849944974975352667508343207405787605 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked227)
  have checked228 : searchFiltered [
        (69244418545040849944974975352667508343207405787605, 16385, 138412824423559601189248619916086210851373014056960, 16384, 2, [], [(13183, 8192), (12241, 8192), (8191, 4096), (313, 256), (43, 32), (61, 32)])]
      54 true 8193 8192 2 [] [(8191, 4096), (6121, 4096), (313, 256), (103, 64), (43, 32), (61, 32)] 857584180839366770366385373205424840376320 429095166776590086050306508344624868143035
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (6121, 4096), (313, 256), (103, 64), (43, 32), (61, 32)] 857584180839366770366385373205424840376320 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close228 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6121, 4096), (313, 256), (103, 64), (43, 32), (61, 32)] 857584180839366770366385373205424840376320 429095166776590086050306508344624868143035 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close227) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked228)
  have checked229 : searchFiltered [
        (2954489786287532978418602116955804447332986203317482565, 65537, 5906215510033840716206315877307771475138127330740797440, 65536, 3, [], [(40063, 32768), (31231, 16384), (8191, 4096), (5503, 4096), (6121, 4096), (103, 64)]),
        (429095166776590086050306508344624868143035, 8193, 857584180839366770366385373205424840376320, 8192, 2, [], [(8191, 4096), (6121, 4096), (313, 256), (103, 64), (43, 32), (61, 32)])]
      65 true 4097 4096 2 [] [(3061, 2048), (313, 256), (103, 64), (43, 32), (61, 32)] 17099896920960146024296047370567680 8558434226028501842683087750002685
      (filterLive 2 [] (genZ 4097 [(3061, 2048), (313, 256), (103, 64), (43, 32), (61, 32)] 17099896920960146024296047370567680 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close229 : ∀ X, Inv P X 4097 4096 2 [] [(3061, 2048), (313, 256), (103, 64), (43, 32), (61, 32)] 17099896920960146024296047370567680 8558434226028501842683087750002685 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close226
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close228) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked229)
  have checked230 : searchFiltered []
      61 true 16385 16384 2 [] [(16381, 8192), (5503, 4096), (2503, 2048), (1531, 1024), (103, 64), (61, 32)] 10328991524994425764724159996351197601134018560 5167359611609052926659285646943384235104577315
      (filterLive 2 [] (genZ 16385 [(16381, 8192), (5503, 4096), (2503, 2048), (1531, 1024), (103, 64), (61, 32)] 10328991524994425764724159996351197601134018560 8 1 (2 * 16384) [])) = true := by
    decide +kernel
  have close230 : ∀ X, Inv P X 16385 16384 2 [] [(16381, 8192), (5503, 4096), (2503, 2048), (1531, 1024), (103, 64), (61, 32)] 10328991524994425764724159996351197601134018560 5167359611609052926659285646943384235104577315 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked230)
  have checked231 : searchFiltered []
      63 true 262145 262144 3 [] [(131071, 65536), (48991, 32768), (20023, 16384), (13183, 8192), (8191, 4096), (5503, 4096), (61, 32)] 1068868124243582063279157593662003025867941132460750505246720 534680804374754467187307309698650172632700231268824721598135
      (filterLive 3 [] (genZ 262145 [(131071, 65536), (48991, 32768), (20023, 16384), (13183, 8192), (8191, 4096), (5503, 4096), (61, 32)] 1068868124243582063279157593662003025867941132460750505246720 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close231 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (48991, 32768), (20023, 16384), (13183, 8192), (8191, 4096), (5503, 4096), (61, 32)] 1068868124243582063279157593662003025867941132460750505246720 534680804374754467187307309698650172632700231268824721598135 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked231)
  have checked232 : searchFiltered [
        (5167359611609052926659285646943384235104577315, 16385, 10328991524994425764724159996351197601134018560, 16384, 2, [], [(16381, 8192), (5503, 4096), (2503, 2048), (1531, 1024), (103, 64), (61, 32)]),
        (534680804374754467187307309698650172632700231268824721598135, 262145, 1068868124243582063279157593662003025867941132460750505246720, 262144, 3, [], [(131071, 65536), (48991, 32768), (20023, 16384), (13183, 8192), (8191, 4096), (5503, 4096), (61, 32)])]
      54 true 8193 8192 2 [] [(8191, 4096), (5503, 4096), (2503, 2048), (1531, 1024), (103, 64), (61, 32)] 630508578012112426121606641212989720494080 315448361614617723378260524201415312563615
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (5503, 4096), (2503, 2048), (1531, 1024), (103, 64), (61, 32)] 630508578012112426121606641212989720494080 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close232 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (2503, 2048), (1531, 1024), (103, 64), (61, 32)] 630508578012112426121606641212989720494080 315448361614617723378260524201415312563615 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close230
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close231) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked232)
  have checked233 : searchFiltered [
        (5454918384508855633804215681233335, 4097, 10901044673322731887467630459617280, 4096, 2, [], [(1951, 1024), (1531, 1024), (313, 256), (103, 64), (43, 32)]),
        (175465643267734844859323180915960798066005, 65537, 350766218363569812642507183029464848138240, 65536, 3, [], [(8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)]),
        (8558434226028501842683087750002685, 4097, 17099896920960146024296047370567680, 4096, 2, [], [(3061, 2048), (313, 256), (103, 64), (43, 32), (61, 32)]),
        (315448361614617723378260524201415312563615, 8193, 630508578012112426121606641212989720494080, 8192, 2, [], [(8191, 4096), (5503, 4096), (2503, 2048), (1531, 1024), (103, 64), (61, 32)])]
      63 true 1025 1024 2 [] [(313, 256), (383, 256), (103, 64), (43, 32), (61, 32)] 3645268651728538409914859520 1826231363543609963975069035
      (filterLive 2 [] (genZ 1025 [(313, 256), (383, 256), (103, 64), (43, 32), (61, 32)] 3645268651728538409914859520 8 1 (2 * 1024) [])) = true := by
    decide +kernel
  have close233 : ∀ X, Inv P X 1025 1024 2 [] [(313, 256), (383, 256), (103, 64), (43, 32), (61, 32)] 3645268651728538409914859520 1826231363543609963975069035 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close222
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close225
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close229
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close232) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked233)
  have checked234 : searchFiltered []
      52 true 65537 65536 3 [] [(12241, 8192), (5023, 4096), (823, 512), (487, 256), (43, 32)] 8245295204919077805218911928594979357357181501440 4124594248248504249726093245140775225451355071235
      (filterLive 3 [] (genZ 65537 [(12241, 8192), (5023, 4096), (823, 512), (487, 256), (43, 32)] 8245295204919077805218911928594979357357181501440 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close234 : ∀ X, Inv P X 65537 65536 3 [] [(12241, 8192), (5023, 4096), (823, 512), (487, 256), (43, 32)] 8245295204919077805218911928594979357357181501440 4124594248248504249726093245140775225451355071235 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked234)
  have checked235 : searchFiltered []
      43 true 131073 131072 3 [] [(131071, 65536), (97927, 65536), (15583, 8192), (8191, 4096), (823, 512), (157, 128), (43, 32)] 2689318707266913760623881245403222897289160320825266380084346880 1345287519566334461684634323357952634657299268076219666771535445
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (97927, 65536), (15583, 8192), (8191, 4096), (823, 512), (157, 128), (43, 32)] 2689318707266913760623881245403222897289160320825266380084346880 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close235 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (97927, 65536), (15583, 8192), (8191, 4096), (823, 512), (157, 128), (43, 32)] 2689318707266913760623881245403222897289160320825266380084346880 1345287519566334461684634323357952634657299268076219666771535445 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked235)
  have checked236 : searchFiltered [
        (1345287519566334461684634323357952634657299268076219666771535445, 131073, 2689318707266913760623881245403222897289160320825266380084346880, 131072, 3, [], [(131071, 65536), (97927, 65536), (15583, 8192), (8191, 4096), (823, 512), (157, 128), (43, 32)])]
      26 true 65537 65536 3 [] [(15583, 8192), (12241, 8192), (8191, 4096), (823, 512), (157, 128), (43, 32)] 209519988542710067390013184807499264497413407826247680 104810803469681209268771390627251460177237815174353085
      (filterLive 3 [] (genZ 65537 [(15583, 8192), (12241, 8192), (8191, 4096), (823, 512), (157, 128), (43, 32)] 209519988542710067390013184807499264497413407826247680 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close236 : ∀ X, Inv P X 65537 65536 3 [] [(15583, 8192), (12241, 8192), (8191, 4096), (823, 512), (157, 128), (43, 32)] 209519988542710067390013184807499264497413407826247680 104810803469681209268771390627251460177237815174353085 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close235) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked236)
  have checked237 : searchFiltered [
        (4124594248248504249726093245140775225451355071235, 65537, 8245295204919077805218911928594979357357181501440, 65536, 3, [], [(12241, 8192), (5023, 4096), (823, 512), (487, 256), (43, 32)]),
        (104810803469681209268771390627251460177237815174353085, 65537, 209519988542710067390013184807499264497413407826247680, 65536, 3, [], [(15583, 8192), (12241, 8192), (8191, 4096), (823, 512), (157, 128), (43, 32)])]
      42 true 513 512 2 [547] [(487, 256), (383, 256), (157, 128), (103, 64), (43, 32)] 5665258286762824025600163840 2841452632733987388037886965
      (filterLive 2 [547] (genZ 513 [(487, 256), (383, 256), (157, 128), (103, 64), (43, 32)] 5665258286762824025600163840 8 1 (2 * 512) [])) = true := by
    decide +kernel
  have close237 : ∀ X, Inv P X 513 512 2 [547] [(487, 256), (383, 256), (157, 128), (103, 64), (43, 32)] 5665258286762824025600163840 2841452632733987388037886965 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close234
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close236) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked237)
  have checked238 : searchFiltered []
      46 true 131073 131072 3 [] [(131071, 65536), (20023, 16384), (15583, 8192), (8191, 4096), (4937, 4096), (43, 32)] 15814679914249464317705141695033817442437946453503508480 7911039503707215183758370755700164447226919705686977155
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (20023, 16384), (15583, 8192), (8191, 4096), (4937, 4096), (43, 32)] 15814679914249464317705141695033817442437946453503508480 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close238 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (20023, 16384), (15583, 8192), (8191, 4096), (4937, 4096), (43, 32)] 15814679914249464317705141695033817442437946453503508480 7911039503707215183758370755700164447226919705686977155 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked238)
  have checked239 : searchFiltered []
      64 true 131073 131072 3 [] [(131071, 65536), (20023, 16384), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)] 483505072186401391625519270391129848466924988507436120801280 241865415750224685726720623396947659247998394295170034108695
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (20023, 16384), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)] 483505072186401391625519270391129848466924988507436120801280 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close239 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (20023, 16384), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)] 483505072186401391625519270391129848466924988507436120801280 241865415750224685726720623396947659247998394295170034108695 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked239)
  have checked240 : searchFiltered [
        (241865415750224685726720623396947659247998394295170034108695, 131073, 483505072186401391625519270391129848466924988507436120801280, 131072, 3, [], [(131071, 65536), (20023, 16384), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)])]
      77 true 8193 8192 2 [] [(8191, 4096), (6143, 4096), (2503, 2048), (823, 512), (487, 256), (43, 32)] 481083902562402376989744917935662689157120 240693360438901836222544858385521914863155
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (6143, 4096), (2503, 2048), (823, 512), (487, 256), (43, 32)] 481083902562402376989744917935662689157120 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close240 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6143, 4096), (2503, 2048), (823, 512), (487, 256), (43, 32)] 481083902562402376989744917935662689157120 240693360438901836222544858385521914863155 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close239) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked240)
  have checked241 : searchFiltered []
      40 true 8193 8192 2 [] [(8191, 4096), (5503, 4096), (2503, 2048), (823, 512), (487, 256)] 430970996045485462719979822317364492369920 215617053963092431179010964625675907128755
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (5503, 4096), (2503, 2048), (823, 512), (487, 256)] 430970996045485462719979822317364492369920 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close241 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (2503, 2048), (823, 512), (487, 256)] 430970996045485462719979822317364492369920 215617053963092431179010964625675907128755 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked241)
  have checked242 : searchFiltered [
        (7911039503707215183758370755700164447226919705686977155, 131073, 15814679914249464317705141695033817442437946453503508480, 131072, 3, [], [(131071, 65536), (20023, 16384), (15583, 8192), (8191, 4096), (4937, 4096), (43, 32)]),
        (240693360438901836222544858385521914863155, 8193, 481083902562402376989744917935662689157120, 8192, 2, [], [(8191, 4096), (6143, 4096), (2503, 2048), (823, 512), (487, 256), (43, 32)]),
        (215617053963092431179010964625675907128755, 8193, 430970996045485462719979822317364492369920, 8192, 2, [], [(8191, 4096), (5503, 4096), (2503, 2048), (823, 512), (487, 256)])]
      46 true 4097 4096 2 [] [(2503, 2048), (823, 512), (487, 256), (43, 32)] 9558278373130209783509272693309440 4783509811799804099685228787664435
      (filterLive 2 [] (genZ 4097 [(2503, 2048), (823, 512), (487, 256), (43, 32)] 9558278373130209783509272693309440 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close242 : ∀ X, Inv P X 4097 4096 2 [] [(2503, 2048), (823, 512), (487, 256), (43, 32)] 9558278373130209783509272693309440 4783509811799804099685228787664435 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close238
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close240
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close241) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked242)
  have checked243 : searchFiltered [
        (4783509811799804099685228787664435, 4097, 9558278373130209783509272693309440, 4096, 2, [], [(2503, 2048), (823, 512), (487, 256), (43, 32)])]
      57 true 513 512 2 [547] [(487, 256), (313, 256), (103, 64), (43, 32)] 4632528911571684229266800640 2322127086281300398057072115
      (filterLive 2 [547] (genZ 513 [(487, 256), (313, 256), (103, 64), (43, 32)] 4632528911571684229266800640 8 1 (2 * 512) [])) = true := by
    decide +kernel
  have close243 : ∀ X, Inv P X 513 512 2 [547] [(487, 256), (313, 256), (103, 64), (43, 32)] 4632528911571684229266800640 2322127086281300398057072115 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close242) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked243)
  have checked244 : searchFiltered [
        (694850547950597204197581529753296570117355285, 131073, 1389054845746078784499176932888072100260085760, 131072, 3, [], [(131071, 65536), (40063, 32768), (13183, 8192), (8191, 4096), (257, 256), (61, 32)]),
        (1826231363543609963975069035, 1025, 3645268651728538409914859520, 1024, 2, [], [(313, 256), (383, 256), (103, 64), (43, 32), (61, 32)]),
        (2841452632733987388037886965, 513, 5665258286762824025600163840, 512, 2, [547], [(487, 256), (383, 256), (157, 128), (103, 64), (43, 32)]),
        (2322127086281300398057072115, 513, 4632528911571684229266800640, 512, 2, [547], [(487, 256), (313, 256), (103, 64), (43, 32)])]
      72 true 257 256 2 [547] [(157, 128), (103, 64), (43, 32), (61, 32)] 30232124566485357035520 15233955601428189791165
      (filterLive 2 [547] (genZ 257 [(157, 128), (103, 64), (43, 32), (61, 32)] 30232124566485357035520 8 1 (2 * 256) [])) = true := by
    decide +kernel
  have close244 : ∀ X, Inv P X 257 256 2 [547] [(157, 128), (103, 64), (43, 32), (61, 32)] 30232124566485357035520 15233955601428189791165 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close220
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close233
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close237
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close243) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked244)
  have checked245 : searchFiltered []
      57 true 2097153 2097152 3 [] [(776221, 524288), (524287, 262144), (131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (13, 8)] 1309901068645454472886075708407625397505038785110787953478682542080 655250379062742875759287019743936222092662883627926055962461728835
      (filterLive 3 [] (genZ 2097153 [(776221, 524288), (524287, 262144), (131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (13, 8)] 1309901068645454472886075708407625397505038785110787953478682542080 8 1 (2 * 2097152) [])) = true := by
    decide +kernel
  have close245 : ∀ X, Inv P X 2097153 2097152 3 [] [(776221, 524288), (524287, 262144), (131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (13, 8)] 1309901068645454472886075708407625397505038785110787953478682542080 655250379062742875759287019743936222092662883627926055962461728835 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked245)
  have checked246 : searchFiltered [
        (655250379062742875759287019743936222092662883627926055962461728835, 2097153, 1309901068645454472886075708407625397505038785110787953478682542080, 2097152, 3, [], [(776221, 524288), (524287, 262144), (131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (13, 8)])]
      44 true 131073 131072 3 [] [(131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (191, 128), (127, 64), (13, 8)] 8293265335108277947767566885071941603788524093440 4148554995389069119967835387925647528361916751055
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (191, 128), (127, 64), (13, 8)] 8293265335108277947767566885071941603788524093440 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close246 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (191, 128), (127, 64), (13, 8)] 8293265335108277947767566885071941603788524093440 4148554995389069119967835387925647528361916751055 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close245) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked246)
  have checked247 : searchFiltered []
      41 true 262145 262144 3 [] [(131071, 65536), (107671, 65536), (15607, 8192), (8191, 4096), (191, 128), (127, 64), (13, 8)] 7901433607030277268267377850213823986810602127360 3952536341678603367031195097940026919916026783085
      (filterLive 3 [] (genZ 262145 [(131071, 65536), (107671, 65536), (15607, 8192), (8191, 4096), (191, 128), (127, 64), (13, 8)] 7901433607030277268267377850213823986810602127360 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close247 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (107671, 65536), (15607, 8192), (8191, 4096), (191, 128), (127, 64), (13, 8)] 7901433607030277268267377850213823986810602127360 3952536341678603367031195097940026919916026783085 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked247)
  have checked248 : searchFiltered []
      36 true 67108865 67108864 4 [] [(67108351, 33554432), (63926143, 33554432), (776221, 524288), (1048573, 524288), (262111, 131072), (313, 256), (43, 32), (13, 8)] 6825375223159807398330350678455566804881251831631638274731922177708022821571639559727307816960 3414248134912025311289484365914398552888500692135447946492552080174848557504168322889152822115
      (filterLive 4 [] (genZ 67108865 [(67108351, 33554432), (63926143, 33554432), (776221, 524288), (1048573, 524288), (262111, 131072), (313, 256), (43, 32), (13, 8)] 6825375223159807398330350678455566804881251831631638274731922177708022821571639559727307816960 8 1 (2 * 67108864) [])) = true := by
    decide +kernel
  have close248 : ∀ X, Inv P X 67108865 67108864 4 [] [(67108351, 33554432), (63926143, 33554432), (776221, 524288), (1048573, 524288), (262111, 131072), (313, 256), (43, 32), (13, 8)] 6825375223159807398330350678455566804881251831631638274731922177708022821571639559727307816960 3414248134912025311289484365914398552888500692135447946492552080174848557504168322889152822115 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked248)
  have checked249 : searchFiltered [
        (3414248134912025311289484365914398552888500692135447946492552080174848557504168322889152822115, 67108865, 6825375223159807398330350678455566804881251831631638274731922177708022821571639559727307816960, 67108864, 4, [], [(67108351, 33554432), (63926143, 33554432), (776221, 524288), (1048573, 524288), (262111, 131072), (313, 256), (43, 32), (13, 8)])]
      43 true 524289 524288 3 [] [(524287, 262144), (388111, 262144), (499423, 262144), (262111, 131072), (131071, 65536), (313, 256), (43, 32), (13, 8)] 1954728371722745399481730370871471363822613287927422576463854960640 977813328324076815243514547216172837955317241536622917371338929835
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (388111, 262144), (499423, 262144), (262111, 131072), (131071, 65536), (313, 256), (43, 32), (13, 8)] 1954728371722745399481730370871471363822613287927422576463854960640 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close249 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (388111, 262144), (499423, 262144), (262111, 131072), (131071, 65536), (313, 256), (43, 32), (13, 8)] 1954728371722745399481730370871471363822613287927422576463854960640 977813328324076815243514547216172837955317241536622917371338929835 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close248) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked249)
  have checked250 : searchFiltered [
        (977813328324076815243514547216172837955317241536622917371338929835, 524289, 1954728371722745399481730370871471363822613287927422576463854960640, 524288, 3, [], [(524287, 262144), (388111, 262144), (499423, 262144), (262111, 131072), (131071, 65536), (313, 256), (43, 32), (13, 8)])]
      73 true 262145 262144 3 [] [(262111, 131072), (131071, 65536), (15607, 8192), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 19234903833920796821272930223969516985204143554560 9621933975292515228203634946421584233508648532485
      (filterLive 3 [] (genZ 262145 [(262111, 131072), (131071, 65536), (15607, 8192), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 19234903833920796821272930223969516985204143554560 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close250 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (15607, 8192), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 19234903833920796821272930223969516985204143554560 9621933975292515228203634946421584233508648532485 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close249) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked250)
  have checked251 : searchFiltered []
      36 true 262145 262144 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 73384293103409217514928466548534660699258880 36709386387036466337557885576803660409172635
      (filterLive 3 [] (genZ 262145 [(131071, 65536), (15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 73384293103409217514928466548534660699258880 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close251 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 73384293103409217514928466548534660699258880 36709386387036466337557885576803660409172635 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked251)
  have checked252 : searchFiltered [
        (3952536341678603367031195097940026919916026783085, 262145, 7901433607030277268267377850213823986810602127360, 262144, 3, [], [(131071, 65536), (107671, 65536), (15607, 8192), (8191, 4096), (191, 128), (127, 64), (13, 8)]),
        (9621933975292515228203634946421584233508648532485, 262145, 19234903833920796821272930223969516985204143554560, 262144, 3, [], [(262111, 131072), (131071, 65536), (15607, 8192), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)]),
        (36709386387036466337557885576803660409172635, 262145, 73384293103409217514928466548534660699258880, 262144, 3, [], [(131071, 65536), (15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)])]
      42 true 65537 65536 3 [] [(15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 559877724482797374839236957920338903040 280072528530616737017020436075132259685
      (filterLive 3 [] (genZ 65537 [(15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 559877724482797374839236957920338903040 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close252 : ∀ X, Inv P X 65537 65536 3 [] [(15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close247
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close250
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close251) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked252)
  have checked253 : searchFiltered [
        (4148554995389069119967835387925647528361916751055, 131073, 8293265335108277947767566885071941603788524093440, 131072, 3, [], [(131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (191, 128), (127, 64), (13, 8)]),
        (280072528530616737017020436075132259685, 65537, 559877724482797374839236957920338903040, 65536, 3, [], [(15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)])]
      40 true 4097 4096 2 [] [(1951, 1024), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 4378808866568681216094649712640 2190857627718479652066604475005
      (filterLive 2 [] (genZ 4097 [(1951, 1024), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 4378808866568681216094649712640 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close253 : ∀ X, Inv P X 4097 4096 2 [] [(1951, 1024), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 4378808866568681216094649712640 2190857627718479652066604475005 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close246
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close252) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked253)
  have checked254 : searchFiltered []
      55 true 67108865 67108864 4 [] [(16777183, 8388608), (4194271, 2097152), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 168281555917455830553729350927058958968503603472691317787057450649313607680 84179253149310696227505490424309795176081004709101905935451139841682872895
      (filterLive 4 [] (genZ 67108865 [(16777183, 8388608), (4194271, 2097152), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 168281555917455830553729350927058958968503603472691317787057450649313607680 8 1 (2 * 67108864) [])) = true := by
    decide +kernel
  have close254 : ∀ X, Inv P X 67108865 67108864 4 [] [(16777183, 8388608), (4194271, 2097152), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 168281555917455830553729350927058958968503603472691317787057450649313607680 84179253149310696227505490424309795176081004709101905935451139841682872895 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked254)
  have checked255 : searchFiltered []
      66 true 16777217 16777216 4 [] [(4194271, 2097152), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 10030381494144418428845350383417083520601765080045096828350779883520 5017484350579635224072211075262741973791488398803416874897957532065
      (filterLive 4 [] (genZ 16777217 [(4194271, 2097152), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 10030381494144418428845350383417083520601765080045096828350779883520 8 1 (2 * 16777216) [])) = true := by
    decide +kernel
  have close255 : ∀ X, Inv P X 16777217 16777216 4 [] [(4194271, 2097152), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 10030381494144418428845350383417083520601765080045096828350779883520 5017484350579635224072211075262741973791488398803416874897957532065 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked255)
  have checked256 : searchFiltered []
      41 true 8388609 8388608 4 [] [(7995391, 4194304), (524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)] 19120560601513285249655407110642772391478470568163420689125836062720 9564653599937929679276789645031532252583274237739347326581247508865
      (filterLive 4 [] (genZ 8388609 [(7995391, 4194304), (524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)] 19120560601513285249655407110642772391478470568163420689125836062720 8 1 (2 * 8388608) [])) = true := by
    decide +kernel
  have close256 : ∀ X, Inv P X 8388609 8388608 4 [] [(7995391, 4194304), (524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)] 19120560601513285249655407110642772391478470568163420689125836062720 9564653599937929679276789645031532252583274237739347326581247508865 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked256)
  have checked257 : searchFiltered []
      69 true 2097153 2097152 3 [] [(776221, 524288), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 2621312013010402937864361288917667371416013193821216927907840 1311255657627990367406315400715816688161094992892129537925295
      (filterLive 3 [] (genZ 2097153 [(776221, 524288), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 2621312013010402937864361288917667371416013193821216927907840 8 1 (2 * 2097152) [])) = true := by
    decide +kernel
  have close257 : ∀ X, Inv P X 2097153 2097152 3 [] [(776221, 524288), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 2621312013010402937864361288917667371416013193821216927907840 1311255657627990367406315400715816688161094992892129537925295 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked257)
  have checked258 : searchFiltered []
      62 true 4194305 4194304 3 [] [(2795521, 2097152), (1048573, 524288), (262111, 131072), (131071, 65536), (2503, 2048), (191, 128), (61, 32), (13, 8)] 18691357572453738404305109312726432095615436960759979529969104289089454080 9349953971707945464642898565500424182525812470099948144128698352420863295
      (filterLive 3 [] (genZ 4194305 [(2795521, 2097152), (1048573, 524288), (262111, 131072), (131071, 65536), (2503, 2048), (191, 128), (61, 32), (13, 8)] 18691357572453738404305109312726432095615436960759979529969104289089454080 8 1 (2 * 4194304) [])) = true := by
    decide +kernel
  have close258 : ∀ X, Inv P X 4194305 4194304 3 [] [(2795521, 2097152), (1048573, 524288), (262111, 131072), (131071, 65536), (2503, 2048), (191, 128), (61, 32), (13, 8)] 18691357572453738404305109312726432095615436960759979529969104289089454080 9349953971707945464642898565500424182525812470099948144128698352420863295 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked258)
  have checked259 : searchFiltered [
        (9349953971707945464642898565500424182525812470099948144128698352420863295, 4194305, 18691357572453738404305109312726432095615436960759979529969104289089454080, 4194304, 3, [], [(2795521, 2097152), (1048573, 524288), (262111, 131072), (131071, 65536), (2503, 2048), (191, 128), (61, 32), (13, 8)])]
      54 true 524289 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 4561898487620457787466661882796693109053983181535969280 2281997290389750847827375630409994429919991106984340715
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 4561898487620457787466661882796693109053983181535969280 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close259 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 4561898487620457787466661882796693109053983181535969280 2281997290389750847827375630409994429919991106984340715 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close258) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked259)
  have checked260 : searchFiltered [
        (84179253149310696227505490424309795176081004709101905935451139841682872895, 67108865, 168281555917455830553729350927058958968503603472691317787057450649313607680, 67108864, 4, [], [(16777183, 8388608), (4194271, 2097152), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]),
        (5017484350579635224072211075262741973791488398803416874897957532065, 16777217, 10030381494144418428845350383417083520601765080045096828350779883520, 16777216, 4, [], [(4194271, 2097152), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]),
        (9564653599937929679276789645031532252583274237739347326581247508865, 8388609, 19120560601513285249655407110642772391478470568163420689125836062720, 8388608, 4, [], [(7995391, 4194304), (524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)]),
        (1311255657627990367406315400715816688161094992892129537925295, 2097153, 2621312013010402937864361288917667371416013193821216927907840, 2097152, 3, [], [(776221, 524288), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]),
        (2281997290389750847827375630409994429919991106984340715, 524289, 4561898487620457787466661882796693109053983181535969280, 524288, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])]
      75 true 262145 262144 3 [] [(262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 8701130843392291617329906240075479715450254786560 4352572713780335670782177758384233120256636359445
      (filterLive 3 [] (genZ 262145 [(262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 8701130843392291617329906240075479715450254786560 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close260 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 8701130843392291617329906240075479715450254786560 4352572713780335670782177758384233120256636359445 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close254
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close255
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close256
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close257
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close259) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked260)
  have checked261 : searchFiltered []
      48 true 67108865 67108864 4 [] [(63963007, 33554432), (6209773, 4194304), (1048573, 524288), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)] 4365010170108596737855303512163567923495964571968927056354271650161453968366033635901440 2183503062254843022722298073230547568768858996045597218431458350480839088043328937801765
      (filterLive 4 [] (genZ 67108865 [(63963007, 33554432), (6209773, 4194304), (1048573, 524288), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)] 4365010170108596737855303512163567923495964571968927056354271650161453968366033635901440 8 1 (2 * 67108864) [])) = true := by
    decide +kernel
  have close261 : ∀ X, Inv P X 67108865 67108864 4 [] [(63963007, 33554432), (6209773, 4194304), (1048573, 524288), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)] 4365010170108596737855303512163567923495964571968927056354271650161453968366033635901440 2183503062254843022722298073230547568768858996045597218431458350480839088043328937801765 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked261)
  have checked262 : searchFiltered []
      47 true 67108865 67108864 4 [] [(63963007, 33554432), (2096893, 1048576), (524287, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)] 474665660595362128753953198321842470114165940928383229159993886749452061439426560 237441355091364280566588689056117785173576116337178281527677591414184247208437905
      (filterLive 4 [] (genZ 67108865 [(63963007, 33554432), (2096893, 1048576), (524287, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)] 474665660595362128753953198321842470114165940928383229159993886749452061439426560 8 1 (2 * 67108864) [])) = true := by
    decide +kernel
  have close262 : ∀ X, Inv P X 67108865 67108864 4 [] [(63963007, 33554432), (2096893, 1048576), (524287, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)] 474665660595362128753953198321842470114165940928383229159993886749452061439426560 237441355091364280566588689056117785173576116337178281527677591414184247208437905 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked262)
  have checked263 : searchFiltered [
        (237441355091364280566588689056117785173576116337178281527677591414184247208437905, 67108865, 474665660595362128753953198321842470114165940928383229159993886749452061439426560, 67108864, 4, [], [(63963007, 33554432), (2096893, 1048576), (524287, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)])]
      44 true 33554433 33554432 4 [] [(2096893, 1048576), (524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)] 7420940250267187696268962183921094988437159505199993551897901467508408320 3712166863752423030496184912884376826961498485166250572423488336221970415
      (filterLive 4 [] (genZ 33554433 [(2096893, 1048576), (524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)] 7420940250267187696268962183921094988437159505199993551897901467508408320 8 1 (2 * 33554432) [])) = true := by
    decide +kernel
  have close263 : ∀ X, Inv P X 33554433 33554432 4 [] [(2096893, 1048576), (524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)] 7420940250267187696268962183921094988437159505199993551897901467508408320 3712166863752423030496184912884376826961498485166250572423488336221970415 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close262) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked263)
  have checked264 : searchFiltered []
      56 true 2097153 2097152 3 [] [(1048447, 524288), (524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)] 3539015443921909117136565884551672611222674825336899982496922337280 1770317733786331982841368116009914109571398485838929584114920664155
      (filterLive 3 [] (genZ 2097153 [(1048447, 524288), (524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)] 3539015443921909117136565884551672611222674825336899982496922337280 8 1 (2 * 2097152) [])) = true := by
    decide +kernel
  have close264 : ∀ X, Inv P X 2097153 2097152 3 [] [(1048447, 524288), (524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)] 3539015443921909117136565884551672611222674825336899982496922337280 1770317733786331982841368116009914109571398485838929584114920664155 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked264)
  have checked265 : searchFiltered [
        (2183503062254843022722298073230547568768858996045597218431458350480839088043328937801765, 67108865, 4365010170108596737855303512163567923495964571968927056354271650161453968366033635901440, 67108864, 4, [], [(63963007, 33554432), (6209773, 4194304), (1048573, 524288), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)]),
        (3712166863752423030496184912884376826961498485166250572423488336221970415, 33554433, 7420940250267187696268962183921094988437159505199993551897901467508408320, 33554432, 4, [], [(2096893, 1048576), (524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)]),
        (1770317733786331982841368116009914109571398485838929584114920664155, 2097153, 3539015443921909117136565884551672611222674825336899982496922337280, 2097152, 3, [], [(1048447, 524288), (524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)])]
      61 true 524289 524288 3 [] [(524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)] 3375480180153816991530877911495536842287528637888478954127360 1688514282349352883685458698446286850524059381007270357123365
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)] 3375480180153816991530877911495536842287528637888478954127360 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close265 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)] 3375480180153816991530877911495536842287528637888478954127360 1688514282349352883685458698446286850524059381007270357123365 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close261
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close263
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close264) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked265)
  have checked266 : searchFiltered []
      48 true 1073741825 1073741824 4 [] [(1073733343, 536870912), (397425151, 268435456), (1048447, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 346180472636004979719637833711337581108693775143879035283128720144792095519184377553317825651066389135360 173169381550690668574946064566835496842932895541558897413727046979470567507380150336780907021669750786965
      (filterLive 4 [] (genZ 1073741825 [(1073733343, 536870912), (397425151, 268435456), (1048447, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 346180472636004979719637833711337581108693775143879035283128720144792095519184377553317825651066389135360 8 1 (2 * 1073741824) [])) = true := by
    decide +kernel
  have close266 : ∀ X, Inv P X 1073741825 1073741824 4 [] [(1073733343, 536870912), (397425151, 268435456), (1048447, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 346180472636004979719637833711337581108693775143879035283128720144792095519184377553317825651066389135360 173169381550690668574946064566835496842932895541558897413727046979470567507380150336780907021669750786965 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked266)
  have checked267 : searchFiltered [
        (173169381550690668574946064566835496842932895541558897413727046979470567507380150336780907021669750786965, 1073741825, 346180472636004979719637833711337581108693775143879035283128720144792095519184377553317825651066389135360, 1073741824, 4, [], [(1073733343, 536870912), (397425151, 268435456), (1048447, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])]
      51 true 268435457 268435456 4 [] [(33554167, 16777216), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 811242654599833223840927747562415408678779416916676935368924853230480013287869875486720 405806798399695306761090838455807570932547360861585500248759903304828244600428873366005
      (filterLive 4 [] (genZ 268435457 [(33554167, 16777216), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 811242654599833223840927747562415408678779416916676935368924853230480013287869875486720 8 1 (2 * 268435456) [])) = true := by
    decide +kernel
  have close267 : ∀ X, Inv P X 268435457 268435456 4 [] [(33554167, 16777216), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 811242654599833223840927747562415408678779416916676935368924853230480013287869875486720 405806798399695306761090838455807570932547360861585500248759903304828244600428873366005 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close266) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked267)
  have checked268 : searchFiltered []
      49 true 33554433 33554432 4 [] [(4194271, 2097152), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 24177105347980412562782893247790122785305820037518943559230103790100830790615040 12094080547423373876666073649088280776946343530494602957920543916492644403910515
      (filterLive 4 [] (genZ 33554433 [(4194271, 2097152), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 24177105347980412562782893247790122785305820037518943559230103790100830790615040 8 1 (2 * 33554432) [])) = true := by
    decide +kernel
  have close268 : ∀ X, Inv P X 33554433 33554432 4 [] [(4194271, 2097152), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 24177105347980412562782893247790122785305820037518943559230103790100830790615040 12094080547423373876666073649088280776946343530494602957920543916492644403910515 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked268)
  have checked269 : searchFiltered [
        (405806798399695306761090838455807570932547360861585500248759903304828244600428873366005, 268435457, 811242654599833223840927747562415408678779416916676935368924853230480013287869875486720, 268435456, 4, [], [(33554167, 16777216), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]),
        (12094080547423373876666073649088280776946343530494602957920543916492644403910515, 33554433, 24177105347980412562782893247790122785305820037518943559230103790100830790615040, 33554432, 4, [], [(4194271, 2097152), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])]
      64 true 2097153 2097152 3 [] [(1048447, 524288), (776221, 524288), (1048573, 524288), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 5764315082088241430880709035510840209053161081951514722752864809459384320 2883476186308269989389353632392442161449830859878773440705320165648009965
      (filterLive 3 [] (genZ 2097153 [(1048447, 524288), (776221, 524288), (1048573, 524288), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 5764315082088241430880709035510840209053161081951514722752864809459384320 8 1 (2 * 2097152) [])) = true := by
    decide +kernel
  have close269 : ∀ X, Inv P X 2097153 2097152 3 [] [(1048447, 524288), (776221, 524288), (1048573, 524288), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 5764315082088241430880709035510840209053161081951514722752864809459384320 2883476186308269989389353632392442161449830859878773440705320165648009965 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close267
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close268) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked269)
  have checked270 : searchFiltered []
      38 true 1048577 1048576 3 [] [(1048447, 524288), (1048573, 524288), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 7426116603353475463051432496773912887103381612414379807262438850560 3714761886509473448140869201416145867542659706293405409935211963665
      (filterLive 3 [] (genZ 1048577 [(1048447, 524288), (1048573, 524288), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 7426116603353475463051432496773912887103381612414379807262438850560 8 1 (2 * 1048576) [])) = true := by
    decide +kernel
  have close270 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048447, 524288), (1048573, 524288), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 7426116603353475463051432496773912887103381612414379807262438850560 3714761886509473448140869201416145867542659706293405409935211963665 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked270)
  have checked271 : searchFiltered []
      53 true 1048577 1048576 3 [] [(572311, 524288), (1048447, 524288), (524287, 262144), (388111, 262144), (131071, 65536), (2503, 2048), (61, 32)] 4053176643230171880296375301212572152507987550105284449408416481280 2027516529636108557610151123032612758100015086377853657843021987155
      (filterLive 3 [] (genZ 1048577 [(572311, 524288), (1048447, 524288), (524287, 262144), (388111, 262144), (131071, 65536), (2503, 2048), (61, 32)] 4053176643230171880296375301212572152507987550105284449408416481280 8 1 (2 * 1048576) [])) = true := by
    decide +kernel
  have close271 : ∀ X, Inv P X 1048577 1048576 3 [] [(572311, 524288), (1048447, 524288), (524287, 262144), (388111, 262144), (131071, 65536), (2503, 2048), (61, 32)] 4053176643230171880296375301212572152507987550105284449408416481280 2027516529636108557610151123032612758100015086377853657843021987155 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked271)
  have checked272 : searchFiltered [
        (2883476186308269989389353632392442161449830859878773440705320165648009965, 2097153, 5764315082088241430880709035510840209053161081951514722752864809459384320, 2097152, 3, [], [(1048447, 524288), (776221, 524288), (1048573, 524288), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]),
        (3714761886509473448140869201416145867542659706293405409935211963665, 1048577, 7426116603353475463051432496773912887103381612414379807262438850560, 1048576, 3, [], [(1048447, 524288), (1048573, 524288), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]),
        (2027516529636108557610151123032612758100015086377853657843021987155, 1048577, 4053176643230171880296375301212572152507987550105284449408416481280, 1048576, 3, [], [(572311, 524288), (1048447, 524288), (524287, 262144), (388111, 262144), (131071, 65536), (2503, 2048), (61, 32)])]
      65 true 524289 524288 3 [] [(524287, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 6754851154572667839737444591075533191693472716061409280 3378981616072795843368384323031285784231404513823530715
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 6754851154572667839737444591075533191693472716061409280 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close272 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 6754851154572667839737444591075533191693472716061409280 3378981616072795843368384323031285784231404513823530715 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close269
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close270
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close271) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked272)
  have checked273 : searchFiltered [
        (1688514282349352883685458698446286850524059381007270357123365, 524289, 3375480180153816991530877911495536842287528637888478954127360, 524288, 3, [], [(524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)]),
        (3378981616072795843368384323031285784231404513823530715, 524289, 6754851154572667839737444591075533191693472716061409280, 524288, 3, [], [(524287, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])]
      52 true 262145 262144 3 [] [(131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 33196232310585900749793623489483425846394880 16605837655727289853467339250867888490969995
      (filterLive 3 [] (genZ 262145 [(131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 33196232310585900749793623489483425846394880 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close273 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 33196232310585900749793623489483425846394880 16605837655727289853467339250867888490969995 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close265
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close272) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked273)
  have checked274 : searchFiltered [
        (4352572713780335670782177758384233120256636359445, 262145, 8701130843392291617329906240075479715450254786560, 262144, 3, [], [(262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]),
        (16605837655727289853467339250867888490969995, 262145, 33196232310585900749793623489483425846394880, 262144, 3, [], [(131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])]
      44 true 65537 65536 3 [] [(8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 253267153248488622663830745616786391040 126693453591773083698662093452158665845
      (filterLive 3 [] (genZ 65537 [(8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 253267153248488622663830745616786391040 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close274 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 253267153248488622663830745616786391040 126693453591773083698662093452158665845 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close260
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close273) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked274)
  have checked275 : searchFiltered []
      45 true 131073 131072 3 [] [(131071, 65536), (31231, 16384), (20023, 16384), (9931, 8192), (8191, 4096), (127, 64), (43, 32)] 37462582590359979252154870954427038383086695580958720 18739987400864702917093550925231742597690472268418495
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (31231, 16384), (20023, 16384), (9931, 8192), (8191, 4096), (127, 64), (43, 32)] 37462582590359979252154870954427038383086695580958720 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close275 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (31231, 16384), (20023, 16384), (9931, 8192), (8191, 4096), (127, 64), (43, 32)] 37462582590359979252154870954427038383086695580958720 18739987400864702917093550925231742597690472268418495 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked275)
  have checked276 : searchFiltered [
        (18739987400864702917093550925231742597690472268418495, 131073, 37462582590359979252154870954427038383086695580958720, 131072, 3, [], [(131071, 65536), (31231, 16384), (20023, 16384), (9931, 8192), (8191, 4096), (127, 64), (43, 32)])]
      46 true 8193 8192 2 [] [(8191, 4096), (2503, 2048), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)] 46015107784972496850259946514677760 23022615590000560366829382782511115
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (2503, 2048), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)] 46015107784972496850259946514677760 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close276 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (2503, 2048), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)] 46015107784972496850259946514677760 23022615590000560366829382782511115 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close275) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked276)
  have checked277 : searchFiltered [
        (126693453591773083698662093452158665845, 65537, 253267153248488622663830745616786391040, 65536, 3, [], [(8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]),
        (23022615590000560366829382782511115, 8193, 46015107784972496850259946514677760, 8192, 2, [], [(8191, 4096), (2503, 2048), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)])]
      45 true 2049 2048 2 [] [(313, 256), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)] 2243242247217562098409144320 1122940865053039288604102755
      (filterLive 2 [] (genZ 2049 [(313, 256), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)] 2243242247217562098409144320 8 1 (2 * 2048) [])) = true := by
    decide +kernel
  have close277 : ∀ X, Inv P X 2049 2048 2 [] [(313, 256), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)] 2243242247217562098409144320 1122940865053039288604102755 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close274
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close276) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked277)
  have checked278 : searchFiltered []
      48 true 524289 524288 3 [] [(524287, 262144), (263071, 262144), (20023, 16384), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)] 18753313567408101150613570074402646895194517257799223550798725120 9380959782575124193553711526168100444130573249807806344995727865
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (263071, 262144), (20023, 16384), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)] 18753313567408101150613570074402646895194517257799223550798725120 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close278 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (263071, 262144), (20023, 16384), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)] 18753313567408101150613570074402646895194517257799223550798725120 9380959782575124193553711526168100444130573249807806344995727865 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked278)
  have checked279 : searchFiltered [
        (9380959782575124193553711526168100444130573249807806344995727865, 524289, 18753313567408101150613570074402646895194517257799223550798725120, 524288, 3, [], [(524287, 262144), (263071, 262144), (20023, 16384), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)])]
      52 true 131073 131072 3 [] [(20023, 16384), (8221, 8192), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)] 135966986199595353320990075062802398043807248463953920 68015079364740633471331279682463036653527795701486745
      (filterLive 3 [] (genZ 131073 [(20023, 16384), (8221, 8192), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)] 135966986199595353320990075062802398043807248463953920 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close279 : ∀ X, Inv P X 131073 131072 3 [] [(20023, 16384), (8221, 8192), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)] 135966986199595353320990075062802398043807248463953920 68015079364740633471331279682463036653527795701486745 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close278) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked279)
  have checked280 : searchFiltered []
      57 true 33554433 33554432 4 [] [(1554733, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (487, 256), (313, 256), (43, 32), (13, 8)] 7928853360579152316856431459677354397650957573614996355219764449942211060039680 3966239467323438136278519169202142604047263749479165999208660620309354319066615
      (filterLive 4 [] (genZ 33554433 [(1554733, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (487, 256), (313, 256), (43, 32), (13, 8)] 7928853360579152316856431459677354397650957573614996355219764449942211060039680 8 1 (2 * 33554432) [])) = true := by
    decide +kernel
  have close280 : ∀ X, Inv P X 33554433 33554432 4 [] [(1554733, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (487, 256), (313, 256), (43, 32), (13, 8)] 7928853360579152316856431459677354397650957573614996355219764449942211060039680 3966239467323438136278519169202142604047263749479165999208660620309354319066615 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked280)
  have checked281 : searchFiltered []
      39 true 268435457 268435456 4 [] [(13782007, 8388608), (1048573, 524288), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (127, 64), (13, 8)] 121084778103491508617525800794561905370365469839354823639617371599937744449418108600320 60570072272232907240766598018253510473799182384546697975523133171736758906166601301835
      (filterLive 4 [] (genZ 268435457 [(13782007, 8388608), (1048573, 524288), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (127, 64), (13, 8)] 121084778103491508617525800794561905370365469839354823639617371599937744449418108600320 8 1 (2 * 268435456) [])) = true := by
    decide +kernel
  have close281 : ∀ X, Inv P X 268435457 268435456 4 [] [(13782007, 8388608), (1048573, 524288), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (127, 64), (13, 8)] 121084778103491508617525800794561905370365469839354823639617371599937744449418108600320 60570072272232907240766598018253510473799182384546697975523133171736758906166601301835 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked281)
  have checked282 : searchFiltered []
      52 true 16777217 16777216 4 [] [(16777183, 8388608), (4194271, 2097152), (783487, 524288), (524221, 262144), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 268140992644096341438093573976643379072155431300646847438011963496722282570298446315520 134131804865132982369846035156773668275621323234033046911537978087575144014642203986385
      (filterLive 4 [] (genZ 16777217 [(16777183, 8388608), (4194271, 2097152), (783487, 524288), (524221, 262144), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 268140992644096341438093573976643379072155431300646847438011963496722282570298446315520 8 1 (2 * 16777216) [])) = true := by
    decide +kernel
  have close282 : ∀ X, Inv P X 16777217 16777216 4 [] [(16777183, 8388608), (4194271, 2097152), (783487, 524288), (524221, 262144), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 268140992644096341438093573976643379072155431300646847438011963496722282570298446315520 134131804865132982369846035156773668275621323234033046911537978087575144014642203986385 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked282)
  have checked283 : searchFiltered [
        (3966239467323438136278519169202142604047263749479165999208660620309354319066615, 33554433, 7928853360579152316856431459677354397650957573614996355219764449942211060039680, 33554432, 4, [], [(1554733, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (487, 256), (313, 256), (43, 32), (13, 8)]),
        (60570072272232907240766598018253510473799182384546697975523133171736758906166601301835, 268435457, 121084778103491508617525800794561905370365469839354823639617371599937744449418108600320, 268435456, 4, [], [(13782007, 8388608), (1048573, 524288), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (127, 64), (13, 8)]),
        (134131804865132982369846035156773668275621323234033046911537978087575144014642203986385, 16777217, 268140992644096341438093573976643379072155431300646847438011963496722282570298446315520, 16777216, 4, [], [(16777183, 8388608), (4194271, 2097152), (783487, 524288), (524221, 262144), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])]
      66 true 524289 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 4863570379925746190922892185684486983150840772593989557191945748480 2432901041243400022273212863806795366578775739782569056882922250735
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 4863570379925746190922892185684486983150840772593989557191945748480 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close283 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 4863570379925746190922892185684486983150840772593989557191945748480 2432901041243400022273212863806795366578775739782569056882922250735 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close280
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close281
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close282) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked283)
  have checked284 : searchFiltered []
      64 true 524289 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 9277692237116615080868205046114979880948988734913814294691840 4640983557017746374664908242529000872873798912639075994443035
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 9277692237116615080868205046114979880948988734913814294691840 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close284 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 9277692237116615080868205046114979880948988734913814294691840 4640983557017746374664908242529000872873798912639075994443035 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked284)
  have checked285 : searchFiltered [
        (2432901041243400022273212863806795366578775739782569056882922250735, 524289, 4863570379925746190922892185684486983150840772593989557191945748480, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]),
        (4640983557017746374664908242529000872873798912639075994443035, 524289, 9277692237116615080868205046114979880948988734913814294691840, 524288, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])]
      59 true 262145 262144 3 [] [(262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 17695793604119520341621790020208320390603997678592327680 8851990526215119533127672901538662741730767523587416805
      (filterLive 3 [] (genZ 262145 [(262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 17695793604119520341621790020208320390603997678592327680 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close285 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 17695793604119520341621790020208320390603997678592327680 8851990526215119533127672901538662741730767523587416805 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close283
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close284) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked285)
  have checked286 : searchFiltered []
      70 true 524289 524288 3 [] [(524287, 262144), (202591, 131072), (131071, 65536), (8191, 4096), (6121, 4096), (313, 256), (127, 64), (43, 32)] 7170927793088180939687047509089725018470033900712899316285440 3587111947990669051622169331932627077216811944216240618631835
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (202591, 131072), (131071, 65536), (8191, 4096), (6121, 4096), (313, 256), (127, 64), (43, 32)] 7170927793088180939687047509089725018470033900712899316285440 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close286 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (202591, 131072), (131071, 65536), (8191, 4096), (6121, 4096), (313, 256), (127, 64), (43, 32)] 7170927793088180939687047509089725018470033900712899316285440 3587111947990669051622169331932627077216811944216240618631835 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked286)
  have checked287 : searchFiltered []
      48 true 262145 262144 3 [] [(131071, 65536), (8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 67512336726740936476093387636614578464946273648640 33771915433595383380047662637350827480459681293755
      (filterLive 3 [] (genZ 262145 [(131071, 65536), (8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 67512336726740936476093387636614578464946273648640 8 1 (2 * 262144) [])) = true := by
    decide +kernel
  have close287 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 67512336726740936476093387636614578464946273648640 33771915433595383380047662637350827480459681293755 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked287)
  have checked288 : searchFiltered [
        (8851990526215119533127672901538662741730767523587416805, 262145, 17695793604119520341621790020208320390603997678592327680, 262144, 3, [], [(262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]),
        (3587111947990669051622169331932627077216811944216240618631835, 524289, 7170927793088180939687047509089725018470033900712899316285440, 524288, 3, [], [(524287, 262144), (202591, 131072), (131071, 65536), (8191, 4096), (6121, 4096), (313, 256), (127, 64), (43, 32)]),
        (33771915433595383380047662637350827480459681293755, 262145, 67512336726740936476093387636614578464946273648640, 262144, 3, [], [(131071, 65536), (8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])]
      43 true 65537 65536 3 [] [(8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 515078252614905826386210537999073627204485120 257661232718109905166266089656375761842510405
      (filterLive 3 [] (genZ 65537 [(8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 515078252614905826386210537999073627204485120 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close288 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 515078252614905826386210537999073627204485120 257661232718109905166266089656375761842510405 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close285
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close286
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close287) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked288)
  have checked289 : searchFiltered []
      50 true 32769 32768 3 [] [(12241, 8192), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 769725093812460586745604175559650798857093120 385060572543326010150196948294920730156778155
      (filterLive 3 [] (genZ 32769 [(12241, 8192), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 769725093812460586745604175559650798857093120 8 1 (2 * 32768) [])) = true := by
    decide +kernel
  have close289 : ∀ X, Inv P X 32769 32768 3 [] [(12241, 8192), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 769725093812460586745604175559650798857093120 385060572543326010150196948294920730156778155 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked289)
  have checked290 : searchFiltered []
      61 true 32769 32768 3 [] [(15583, 8192), (8191, 4096), (2503, 2048), (1531, 1024), (127, 64), (43, 32), (13, 8)] 1072230029452927304059796407328188085965946880 536383353785563260614279190907443900317247745
      (filterLive 3 [] (genZ 32769 [(15583, 8192), (8191, 4096), (2503, 2048), (1531, 1024), (127, 64), (43, 32), (13, 8)] 1072230029452927304059796407328188085965946880 8 1 (2 * 32768) [])) = true := by
    decide +kernel
  have close290 : ∀ X, Inv P X 32769 32768 3 [] [(15583, 8192), (8191, 4096), (2503, 2048), (1531, 1024), (127, 64), (43, 32), (13, 8)] 1072230029452927304059796407328188085965946880 536383353785563260614279190907443900317247745 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked290)
  have checked291 : searchFiltered []
      60 true 131073 131072 3 [] [(131071, 65536), (50647, 32768), (48991, 32768), (20023, 16384), (8191, 4096), (127, 64), (43, 32)] 448081753314857930032653175588692762043617735691063378575360 224145493131047153472356710526657304320024518382063860993615
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (50647, 32768), (48991, 32768), (20023, 16384), (8191, 4096), (127, 64), (43, 32)] 448081753314857930032653175588692762043617735691063378575360 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close291 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (50647, 32768), (48991, 32768), (20023, 16384), (8191, 4096), (127, 64), (43, 32)] 448081753314857930032653175588692762043617735691063378575360 224145493131047153472356710526657304320024518382063860993615 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked291)
  have checked292 : searchFiltered []
      53 true 131073 131072 3 [] [(131071, 65536), (101293, 65536), (20023, 16384), (8191, 4096), (1531, 1024), (127, 64), (43, 32)] 926436828875637229848293002287741766787357424050673045995520 463439599839218618045670190022181591036889296819301395595645
      (filterLive 3 [] (genZ 131073 [(131071, 65536), (101293, 65536), (20023, 16384), (8191, 4096), (1531, 1024), (127, 64), (43, 32)] 926436828875637229848293002287741766787357424050673045995520 8 1 (2 * 131072) [])) = true := by
    decide +kernel
  have close292 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (101293, 65536), (20023, 16384), (8191, 4096), (1531, 1024), (127, 64), (43, 32)] 926436828875637229848293002287741766787357424050673045995520 463439599839218618045670190022181591036889296819301395595645 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked292)
  have checked293 : searchFiltered [
        (224145493131047153472356710526657304320024518382063860993615, 131073, 448081753314857930032653175588692762043617735691063378575360, 131072, 3, [], [(131071, 65536), (50647, 32768), (48991, 32768), (20023, 16384), (8191, 4096), (127, 64), (43, 32)]),
        (463439599839218618045670190022181591036889296819301395595645, 131073, 926436828875637229848293002287741766787357424050673045995520, 131072, 3, [], [(131071, 65536), (101293, 65536), (20023, 16384), (8191, 4096), (1531, 1024), (127, 64), (43, 32)])]
      57 true 32769 32768 3 [] [(20023, 16384), (8191, 4096), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)] 1377716511150244888122007396069021960560967680 689212853291942062971168083138018944750834345
      (filterLive 3 [] (genZ 32769 [(20023, 16384), (8191, 4096), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)] 1377716511150244888122007396069021960560967680 8 1 (2 * 32768) [])) = true := by
    decide +kernel
  have close293 : ∀ X, Inv P X 32769 32768 3 [] [(20023, 16384), (8191, 4096), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)] 1377716511150244888122007396069021960560967680 689212853291942062971168083138018944750834345 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close291
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close292) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked293)
  have checked294 : searchFiltered [
        (536383353785563260614279190907443900317247745, 32769, 1072230029452927304059796407328188085965946880, 32768, 3, [], [(15583, 8192), (8191, 4096), (2503, 2048), (1531, 1024), (127, 64), (43, 32), (13, 8)]),
        (689212853291942062971168083138018944750834345, 32769, 1377716511150244888122007396069021960560967680, 32768, 3, [], [(20023, 16384), (8191, 4096), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)])]
      60 true 4097 4096 2 [] [(2503, 2048), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)] 8398835649846190968067368206425128960 4202302337612332211383645976813021665
      (filterLive 2 [] (genZ 4097 [(2503, 2048), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)] 8398835649846190968067368206425128960 8 1 (2 * 4096) [])) = true := by
    decide +kernel
  have close294 : ∀ X, Inv P X 4097 4096 2 [] [(2503, 2048), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)] 8398835649846190968067368206425128960 4202302337612332211383645976813021665 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close290
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close293) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked294)
  have checked295 : searchFiltered []
      48 true 32769 32768 3 [] [(26407, 16384), (15583, 8192), (16381, 8192), (1531, 1024), (313, 256), (43, 32)] 611692482864335641363812629953878966159227363147120640 305998601688839950079590617639022425537481143949880305
      (filterLive 3 [] (genZ 32769 [(26407, 16384), (15583, 8192), (16381, 8192), (1531, 1024), (313, 256), (43, 32)] 611692482864335641363812629953878966159227363147120640 8 1 (2 * 32768) [])) = true := by
    decide +kernel
  have close295 : ∀ X, Inv P X 32769 32768 3 [] [(26407, 16384), (15583, 8192), (16381, 8192), (1531, 1024), (313, 256), (43, 32)] 611692482864335641363812629953878966159227363147120640 305998601688839950079590617639022425537481143949880305 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked295)
  have checked296 : searchFiltered [
        (257661232718109905166266089656375761842510405, 65537, 515078252614905826386210537999073627204485120, 65536, 3, [], [(8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]),
        (385060572543326010150196948294920730156778155, 32769, 769725093812460586745604175559650798857093120, 32768, 3, [], [(12241, 8192), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]),
        (4202302337612332211383645976813021665, 4097, 8398835649846190968067368206425128960, 4096, 2, [], [(2503, 2048), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)]),
        (305998601688839950079590617639022425537481143949880305, 32769, 611692482864335641363812629953878966159227363147120640, 32768, 3, [], [(26407, 16384), (15583, 8192), (16381, 8192), (1531, 1024), (313, 256), (43, 32)])]
      52 true 2049 2048 2 [] [(1531, 1024), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 3354167591791609811528501679882240 1678906247547875434032619247628055
      (filterLive 2 [] (genZ 2049 [(1531, 1024), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 3354167591791609811528501679882240 8 1 (2 * 2048) [])) = true := by
    decide +kernel
  have close296 : ∀ X, Inv P X 2049 2048 2 [] [(1531, 1024), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 3354167591791609811528501679882240 1678906247547875434032619247628055 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close288
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close289
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close294
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close295) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked296)
  have checked297 : searchFiltered [
        (1678906247547875434032619247628055, 2049, 3354167591791609811528501679882240, 2048, 2, [], [(1531, 1024), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])]
      48 true 1025 1024 2 [] [(487, 256), (313, 256), (383, 256), (127, 64), (43, 32), (13, 8)] 2189404433284340608047324856320 1096607607803968278270815968405
      (filterLive 2 [] (genZ 1025 [(487, 256), (313, 256), (383, 256), (127, 64), (43, 32), (13, 8)] 2189404433284340608047324856320 8 1 (2 * 1024) [])) = true := by
    decide +kernel
  have close297 : ∀ X, Inv P X 1025 1024 2 [] [(487, 256), (313, 256), (383, 256), (127, 64), (43, 32), (13, 8)] 2189404433284340608047324856320 1096607607803968278270815968405 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close296) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked297)
  have checked298 : searchFiltered []
      46 true 524289 524288 3 [] [(524287, 262144), (499423, 262144), (131071, 65536), (24481, 16384), (16381, 8192), (2503, 2048), (1117, 1024), (127, 64)] 15169526761268707173193313313878560834134096215347962167387116189162643328545335541760 7588248503163768500153722037293451001780457607246451522191354534724850170609408850555
      (filterLive 3 [] (genZ 524289 [(524287, 262144), (499423, 262144), (131071, 65536), (24481, 16384), (16381, 8192), (2503, 2048), (1117, 1024), (127, 64)] 15169526761268707173193313313878560834134096215347962167387116189162643328545335541760 8 1 (2 * 524288) [])) = true := by
    decide +kernel
  have close298 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (499423, 262144), (131071, 65536), (24481, 16384), (16381, 8192), (2503, 2048), (1117, 1024), (127, 64)] 15169526761268707173193313313878560834134096215347962167387116189162643328545335541760 7588248503163768500153722037293451001780457607246451522191354534724850170609408850555 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked298)
  have checked299 : searchFiltered []
      33 true 65537 65536 3 [] [(20023, 16384), (24481, 16384), (15607, 8192), (8191, 4096), (1117, 1024), (127, 64)] 540264827482446198037948058909522460160156086079790023266869843066880 270262656151111916242766604978273501527529110827021053552824179756015
      (filterLive 3 [] (genZ 65537 [(20023, 16384), (24481, 16384), (15607, 8192), (8191, 4096), (1117, 1024), (127, 64)] 540264827482446198037948058909522460160156086079790023266869843066880 8 1 (2 * 65536) [])) = true := by
    decide +kernel
  have close299 : ∀ X, Inv P X 65537 65536 3 [] [(20023, 16384), (24481, 16384), (15607, 8192), (8191, 4096), (1117, 1024), (127, 64)] 540264827482446198037948058909522460160156086079790023266869843066880 270262656151111916242766604978273501527529110827021053552824179756015 → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil)
      _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked299)
  have checked300 : searchFiltered [
        (7588248503163768500153722037293451001780457607246451522191354534724850170609408850555, 524289, 15169526761268707173193313313878560834134096215347962167387116189162643328545335541760, 524288, 3, [], [(524287, 262144), (499423, 262144), (131071, 65536), (24481, 16384), (16381, 8192), (2503, 2048), (1117, 1024), (127, 64)]),
        (270262656151111916242766604978273501527529110827021053552824179756015, 65537, 540264827482446198037948058909522460160156086079790023266869843066880, 65536, 3, [], [(20023, 16384), (24481, 16384), (15607, 8192), (8191, 4096), (1117, 1024), (127, 64)])]
      50 true 8193 8192 2 [] [(8191, 4096), (6121, 4096), (2503, 2048), (1951, 1024), (1117, 1024), (127, 64)] 5767788584017422574420230348933370581189577471426560 2885967334639976875587348923254977693162741341480815
      (filterLive 2 [] (genZ 8193 [(8191, 4096), (6121, 4096), (2503, 2048), (1951, 1024), (1117, 1024), (127, 64)] 5767788584017422574420230348933370581189577471426560 8 1 (2 * 8192) [])) = true := by
    decide +kernel
  have close300 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6121, 4096), (2503, 2048), (1951, 1024), (1117, 1024), (127, 64)] 5767788584017422574420230348933370581189577471426560 2885967334639976875587348923254977693162741341480815 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close298
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close299) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked300)
  have checked301 : searchFiltered [
        (2885967334639976875587348923254977693162741341480815, 8193, 5767788584017422574420230348933370581189577471426560, 8192, 2, [], [(8191, 4096), (6121, 4096), (2503, 2048), (1951, 1024), (1117, 1024), (127, 64)])]
      31 true 1025 1024 2 [] [(313, 256), (383, 256), (127, 64), (43, 32), (61, 32), (13, 8)] 4486484494435124196818288640 2251761001650858887619745315
      (filterLive 2 [] (genZ 1025 [(313, 256), (383, 256), (127, 64), (43, 32), (61, 32), (13, 8)] 4486484494435124196818288640 8 1 (2 * 1024) [])) = true := by
    decide +kernel
  have close301 : ∀ X, Inv P X 1025 1024 2 [] [(313, 256), (383, 256), (127, 64), (43, 32), (61, 32), (13, 8)] 4486484494435124196818288640 2251761001650858887619745315 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close300) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked301)
  have checked302 : searchFiltered [
        (68015079364740633471331279682463036653527795701486745, 131073, 135966986199595353320990075062802398043807248463953920, 131072, 3, [], [(20023, 16384), (8221, 8192), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)]),
        (1096607607803968278270815968405, 1025, 2189404433284340608047324856320, 1024, 2, [], [(487, 256), (313, 256), (383, 256), (127, 64), (43, 32), (13, 8)]),
        (2251761001650858887619745315, 1025, 4486484494435124196818288640, 1024, 2, [], [(313, 256), (383, 256), (127, 64), (43, 32), (61, 32), (13, 8)])]
      55 true 257 256 2 [547] [(157, 128), (127, 64), (43, 32), (61, 32), (13, 8)] 37208768697212747120640 18783615159042525276485
      (filterLive 2 [547] (genZ 257 [(157, 128), (127, 64), (43, 32), (61, 32), (13, 8)] 37208768697212747120640 8 1 (2 * 256) [])) = true := by
    decide +kernel
  have close302 : ∀ X, Inv P X 257 256 2 [547] [(157, 128), (127, 64), (43, 32), (61, 32), (13, 8)] 37208768697212747120640 18783615159042525276485 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close279
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close297
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close301) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked302)
  have checked303 : searchFiltered [
        (4592058274251712504077252415, 8193, 9179152667160018674390138880, 8192, 2, [], [(1951, 1024), (191, 128), (127, 64), (103, 64), (79, 64), (43, 32)]),
        (3167013228503278258559455, 513, 6318896719516534371778560, 512, 2, [547], [(257, 256), (127, 64), (103, 64), (79, 64), (61, 32)]),
        (3519003347457950992152373425565, 2049, 7031230943044574304582846382080, 2048, 2, [], [(1531, 1024), (487, 256), (127, 64), (103, 64), (79, 64), (43, 32)]),
        (4719712321076869933962145, 513, 9404869536024609297530880, 512, 2, [547], [(383, 256), (127, 64), (103, 64), (79, 64), (43, 32), (61, 32)]),
        (6001305222883644015246905, 513, 11952021702031274315612160, 512, 2, [547], [(487, 256), (127, 64), (103, 64), (79, 64), (43, 32)]),
        (15233955601428189791165, 257, 30232124566485357035520, 256, 2, [547], [(157, 128), (103, 64), (43, 32), (61, 32)]),
        (2190857627718479652066604475005, 4097, 4378808866568681216094649712640, 4096, 2, [], [(1951, 1024), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)]),
        (1122940865053039288604102755, 2049, 2243242247217562098409144320, 2048, 2, [], [(313, 256), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)]),
        (18783615159042525276485, 257, 37208768697212747120640, 256, 2, [547], [(157, 128), (127, 64), (43, 32), (61, 32), (13, 8)])]
      64 true 65 64 1 [137, 547] [(43, 32), (61, 32), (5, 4), (13, 8)] 22997903911944192 11924734464828185
      (filterLive 1 [137, 547] (genZ 65 [(43, 32), (61, 32), (5, 4), (13, 8)] 22997903911944192 8 1 (2 * 64) [])) = true := by
    decide +kernel
  have close303 : ∀ X, Inv P X 65 64 1 [137, 547] [(43, 32), (61, 32), (5, 4), (13, 8)] 22997903911944192 11924734464828185 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close180
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close183
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close187
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close218
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close219
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close244
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close253
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close277
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close302) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked303)
  have checked304 : searchFiltered [
        (7574282684156709964087645, 4097, 15135961909539605588213760, 4096, 2, [], [(823, 512), (127, 64), (43, 32), (61, 32), (59, 32)]),
        (44276539067907050905, 257, 88311951021865697280, 256, 2, [547], [(79, 64), (43, 32), (61, 32), (47, 32), (13, 8)]),
        (28113360458041589625895, 513, 56025101728271598354432, 512, 2, [547], [(487, 256), (103, 64), (43, 32), (47, 32), (5, 4)]),
        (2114685604300578252638695, 513, 4221503939465591673323520, 512, 2, [547], [(157, 128), (127, 64), (103, 64), (61, 32), (47, 32), (11, 8)]),
        (9187910161424995, 65, 17804828835053568, 64, 1, [137, 547], [(43, 32), (47, 32), (31, 16), (5, 4), (13, 8)]),
        (11924734464828185, 65, 22997903911944192, 64, 1, [137, 547], [(43, 32), (61, 32), (5, 4), (13, 8)])]
      39 true 33 32 1 [137, 547] [(31, 16), (11, 8), (5, 4), (13, 8)] 8430316683264 4546219773095
      (filterLive 1 [137, 547] (genZ 33 [(31, 16), (11, 8), (5, 4), (13, 8)] 8430316683264 8 1 (2 * 32) [])) = true := by
    decide +kernel
  have close304 : ∀ X, Inv P X 33 32 1 [137, 547] [(31, 16), (11, 8), (5, 4), (13, 8)] 8430316683264 4546219773095 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close110
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close117
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close119
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close129
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close178
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close303) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked304)
  have checked305 : searchFiltered [
        (131840373419755, 33, 252909500497920, 32, 1, [137, 547], [(31, 16), (29, 16), (11, 8), (13, 8)]),
        (4059774257373835, 513, 8093104015933440, 512, 2, [547], [(47, 32), (31, 16), (19, 16), (11, 8), (13, 8)]),
        (1196078598762882835, 257, 2383419132692398080, 256, 2, [547], [(227, 128), (61, 32), (11, 8), (13, 8)]),
        (1006392124950267055, 257, 2007089795951493120, 256, 2, [547], [(191, 128), (61, 32), (19, 16), (11, 8), (13, 8)]),
        (1552272913101956150105, 2049, 3101622764677040701440, 2048, 2, [], [(1951, 1024), (151, 128), (11, 8), (13, 8)]),
        (1323131652736316287865, 4097, 2644006291200100270080, 4096, 2, [], [(1663, 1024), (151, 128), (61, 32), (11, 8)]),
        (795629376269582855, 2049, 1588946088461598720, 2048, 2, [], [(151, 128), (61, 32), (11, 8), (13, 8)]),
        (5269068717017105, 257, 10453592687247360, 256, 2, [547], [(61, 32), (19, 16), (11, 8), (13, 8)]),
        (3714261554618615, 1025, 7418678681272320, 1024, 2, [], [(43, 32), (31, 16), (19, 16), (13, 8)]),
        (86378175688805, 65, 168606333665280, 64, 1, [137, 547], [(31, 16), (19, 16), (11, 8), (13, 8)]),
        (5631299776357255, 65, 11128018021908480, 64, 1, [137, 547], [(43, 32), (47, 32), (19, 16), (13, 8)]),
        (103096532273735, 65, 200220021227520, 64, 1, [137, 547], [(37, 32), (11, 8), (13, 8)]),
        (4546219773095, 33, 8430316683264, 32, 1, [137, 547], [(31, 16), (11, 8), (5, 4), (13, 8)])]
      83 true 17 16 1 [17, 23, 137, 547] [(11, 8), (5, 4), (13, 8)] 263447396352 146652250745
      (filterLive 1 [17, 23, 137, 547] (genZ 17 [(11, 8), (5, 4), (13, 8)] 263447396352 8 1 (2 * 16) [])) = true := by
    decide +kernel
  have close305 : ∀ X, Inv P X 17 16 1 [17, 23, 137, 547] [(11, 8), (5, 4), (13, 8)] 263447396352 146652250745 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close4
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close11
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close12
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close20
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close28
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close32
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close35
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close46
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close56
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close104
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close106
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close107
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact close304) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked305)
  have checked306 : searchFiltered [
        (146652250745, 17, 263447396352, 16, 1, [17, 23, 137, 547], [(11, 8), (5, 4), (13, 8)])]
      35 true 3 2 1 [5, 7, 13, 17, 23, 137, 547] [(5, 4), (13, 8)] 21953949696 13332022795
      (filterLive 1 [5, 7, 13, 17, 23, 137, 547] (genZ 3 [(5, 4), (13, 8)] 21953949696 8 1 (2 * 2) [])) = true := by
    decide +kernel
  have close306 : ∀ X, Inv P X 3 2 1 [5, 7, 13, 17, 23, 137, 547] [(5, 4), (13, 8)] 21953949696 13332022795 → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact close305) _ _ _ _ _ _ _ _ (by norm_num) (search_of_filtered _ _ _ _ _ _ _ _ _ _ checked306)
  exact close306

-- Section 9. The step.

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2.H1 := by
  refine ⟨63, ?_⟩
  intro n h hS he hcls h5 h7 h13 _
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  have h5P' : 5 ∈ (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ)) := by
    simp [Nat.mem_primeFactors, h5, hn0, show Nat.Prime 5 by norm_num]
  have h7P' : 7 ∈ (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ)) := by
    simp [Nat.mem_primeFactors, h7, hn0, show Nat.Prime 7 by norm_num]
  have h13P' : 13 ∈ (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ)) := by
    simp [Nat.mem_primeFactors, h13, hn0, show Nat.Prime 13 by norm_num]
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P h5P' h7P' h13P'
  generalize padicValNat 2 n = m at E hm hcls
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hqm : 17 ∣ 2 ^ m + 1 := dvd17 hcls
  have hKd : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have h547P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
  have h17P := S2 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
  have h137P := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547P (by norm_num)
  have h23P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137P (by norm_num)
  have hled : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 7 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) := by
      have e8 : (3 : ℕ) ^ 7 * 3 = 3 ^ 8 := by norm_num
      rw [e8]
      exact Dvd.dvd.mul_left hd _
    rw [E] at h1
    have h2 : 3 ^ 7 * 3 ∣ 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p := by ring
      rw [e]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 7 : ℕ) = 2188 := by norm_num
  have e2 : (3 ^ 7 : ℕ) = 2187 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      hz := h3P
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
      hc17 := S4 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
      led := hled
      hm := hm }
  refine root_false C x0 (inv_root C (fun x hx => ?_) (by decide +kernel) (fun p hp hp3 => ?_) (by norm_num) (by norm_num))
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z3_e7_even_with_5_7_13

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2.H1 :=
  OMA.P_Erdos1052_z3_e7_even_with_5_7_13.step_proof
