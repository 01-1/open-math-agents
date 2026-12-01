import OMAStatements.S_oeis_a306517
import Mathlib.Data.List.Induction

/-! Literal trajectory-minimality conjecture for OEIS A306517.
    Words are ordinary binary digits, most significant digit first.
    Source: https://oeis.org/A306517 -/
namespace A306517

abbrev Word := List Bool

open OMA.S_oeis_a306517 (value)

theorem value_append (u v : Word) :
    value (u ++ v) = value u * 2 ^ v.length + value v := by
  induction u with
  | nil => simp [OMA.S_oeis_a306517.value]
  | cons b u ih =>
    simp [OMA.S_oeis_a306517.value, ih, Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

@[simp] theorem value_zeros (k : Nat) : value (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, OMA.S_oeis_a306517.value, ih]

def canonical (w : Word) := w.head? = some true

/-- An ordinary binary reverse-and-add step between canonical digit strings. -/
def Step (u v : Word) : Prop :=
  canonical u ∧ canonical v ∧ value v = value u + value u.reverse

abbrev gramTail := OMA.S_oeis_a306517.regularTail
abbrev candidate := OMA.S_oeis_a306517.regularWord

def block : Word := [true, false, true, false, true, false, false]
def prior : Word := [true, false, false, false, true, true]

/-- k+1 copies of b, with g zeroes in each intervening gap. -/
def spaced (b : Word) (g : Nat) : Nat → Word
  | 0 => b
  | k + 1 => spaced b g k ++ List.replicate g false ++ b

theorem spaced_left (b : Word) (g k : Nat) :
    spaced b g (k+1) = b ++ List.replicate g false ++ spaced b g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (spaced b g (k+1) ++ List.replicate g false ++ b) = _
    calc
      _ = (b ++ List.replicate g false ++ spaced b g k) ++ List.replicate g false ++ b :=
        congrArg (fun w => w ++ List.replicate g false ++ b) ih
      _ = _ := by simp [spaced, List.append_assoc]

theorem spaced_reverse (b : Word) (g k : Nat) :
    (spaced b g k).reverse = spaced b.reverse g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [spaced_left b.reverse g k]
    simp [spaced, List.reverse_append, ih, List.append_assoc]

def geom (q : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => geom q k * q + 1

theorem geom_pos (q k : Nat) : 0 < geom q k := by
  cases k <;> simp [geom]

theorem spaced_value (b : Word) (g k : Nat) :
    value (spaced b g k) = value b * geom (2 ^ (g+b.length)) k := by
  induction k with
  | zero => simp [spaced, geom]
  | succ k ih =>
    simp [spaced, value_append, ih, geom, Nat.pow_add, Nat.mul_add, Nat.mul_assoc]

theorem spaced_canonical (b : Word) (h : canonical b) (g k : Nat) :
    canonical (spaced b g k) := by
  cases k with
  | zero => exact h
  | succ k =>
    rw [spaced_left]
    cases b with
    | nil => contradiction
    | cons a b => exact h

theorem candidate_spaced (k : Nat) : candidate k = spaced block 0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [spaced_left, ← ih]
    rfl

theorem all_have_smaller_predecessors (k : Nat) :
    value (spaced prior 1 k) < value (candidate k) ∧ Step (spaced prior 1 k) (candidate k) := by
  rw [candidate_spaced]
  have positive := geom_pos 128 k
  refine ⟨?_, spaced_canonical prior rfl 1 k,
    spaced_canonical block rfl 0 k, ?_⟩
  · rw [spaced_value, spaced_value]
    change 35 * geom 128 k < 84 * geom 128 k
    omega
  · rw [spaced_reverse, spaced_value, spaced_value, spaced_value]
    change 84 * geom 128 k = 35 * geom 128 k + 49 * geom 128 k
    omega

theorem value_bound (w : Word) : value w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w h =>
    cases b <;> simp [OMA.S_oeis_a306517.value, Nat.pow_succ] <;> omega

theorem value_injective_fixed {u v : Word} (hlen : u.length = v.length)
    (h : value u = value v) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons p u ih =>
    cases v with
    | nil => simp at hlen
    | cons q v =>
      have hl : u.length = v.length := by simpa using hlen
      have hu := value_bound u
      have hv := value_bound v
      rw [hl] at hu
      cases p <;> cases q <;> simp [OMA.S_oeis_a306517.value, hl] at h <;>
        first | exact congrArg _ (ih hl h) | omega

private theorem longer_larger (u v : Word) (hl : u.length < v.length) :
    value (true :: u) < value (true :: v) := by
  have hp : 2 ^ (u.length+1) ≤ 2 ^ v.length := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.pow_succ] at hp
  have hu := value_bound u
  simp [OMA.S_oeis_a306517.value]
  omega

theorem canonical_unique {u v : Word} (hu : canonical u) (hv : canonical v)
    (heq : value u = value v) : u = v := by
  cases u with
  | nil => contradiction
  | cons p u =>
    cases v with
    | nil => contradiction
    | cons q v =>
      cases p <;> cases q <;> simp [canonical] at hu hv
      apply value_injective_fixed ?_ heq
      simp only [List.length_cons, Nat.add_right_cancel_iff]
      by_cases hl : u.length < v.length
      · have := longer_larger u v hl
        omega
      by_cases hr : v.length < u.length
      · have := longer_larger v u hr
        omega
      omega

theorem successor_unique {x y z : Word} (h : Step x y) (h' : Step x z) : y = z :=
  canonical_unique h.2.1 h'.2.1 (h.2.2.trans h'.2.2.symm)

namespace Orbit

structure Digits where
  scale : Int
  direct : Int
  reflected : Int


def sig (w : Word) : Digits :=
  ⟨2 ^ w.length, value w, value w.reverse⟩

def cat (a b : Digits) : Digits :=
  ⟨a.scale * b.scale, a.direct * b.scale + b.direct,
   b.reflected * a.scale + a.reflected⟩

theorem sig_append (u v : Word) : sig (u ++ v) = cat (sig u) (sig v) := by
  simp [sig, cat, List.reverse_append, value_append, Int.natCast_pow, Int.natCast_add,
        Int.natCast_mul, Int.pow_add]

def copies (w : Word) : Nat → Word
  | 0 => []
  | k+1 => w ++ copies w k

def geom0 (q : Int) : Nat → Int
  | 0 => 0
  | k+1 => geom0 q k * q + 1

theorem geom0_succ (q : Int) (k : Nat) : geom0 q (k+1) = geom0 q k * q + 1 := rfl

theorem sig_copies (w : Word) (q a b : Int) (h : sig w = ⟨q,a,b⟩) (k : Nat) :
    sig (copies w k) = ⟨(q-1)*geom0 q k + 1, a*geom0 q k, b*geom0 q k⟩ := by
  induction k with
  | zero => simp [copies, geom0, sig, value]
  | succ k ih =>
    rw [copies, sig_append, h, ih]
    rw [geom0_succ]
    unfold cat
    congr 1 <;> grind only

private theorem sig_10 : sig [true, false] = ⟨4, 2, 1⟩ := rfl
private theorem sig_11 : sig [true, true] = ⟨4, 3, 3⟩ := rfl
private theorem sig_00 : sig [false, false] = ⟨4, 0, 0⟩ := rfl
private theorem sig_01 : sig [false, true] = ⟨4, 1, 2⟩ := rfl
private theorem sig_1010010 : sig [true, false, true, false, false, true, false] = ⟨128, 82, 37⟩ := rfl
private theorem sig_0100111 : sig [false, true, false, false, true, true, true] = ⟨128, 39, 114⟩ := rfl
private theorem sig_1101010 : sig [true, true, false, true, false, true, false] = ⟨128, 106, 43⟩ := rfl
private theorem sig_1000101 : sig [true, false, false, false, true, false, true] = ⟨128, 69, 81⟩ := rfl
private theorem sig_101 : sig [true, false, true] = ⟨8, 5, 5⟩ := rfl
private theorem sig_010 : sig [false, true, false] = ⟨8, 2, 2⟩ := rfl
private theorem sig_1101 : sig [true, true, false, true] = ⟨16, 13, 11⟩ := rfl
private theorem sig_1000 : sig [true, false, false, false] = ⟨16, 8, 1⟩ := rfl
private theorem sig_1 : sig [true] = ⟨2, 1, 1⟩ := rfl
private theorem sig_0 : sig [false] = ⟨2, 0, 0⟩ := rfl

def a (m j : Nat) : Word :=
  [true, false] ++ copies [true] j ++ copies [true, false, true, false, false, true, false] m ++
  [true, false, true] ++ copies [false] j ++ [false, false]
def b (m j : Nat) : Word :=
  [true, true] ++ copies [false] j ++ copies [false, true, false, false, true, true, true] m ++
  [false, true, false] ++ copies [true] j ++ [false, true]
def c (m j : Nat) : Word :=
  [true, false] ++ copies [true] j ++ copies [true, true, false, true, false, true, false] m ++
  [true, true, false, true] ++ copies [false] j ++ [false, false]
def d (m j : Nat) : Word :=
  [true, true] ++ copies [false] j ++ copies [true, false, false, false, true, false, true] m ++
  [true, false, false, false] ++ copies [true] j ++ [false, true]

private theorem of_sig {u v : Word} (hu : canonical u) (hv : canonical v)
    (h : (sig v).direct = (sig u).direct + (sig u).reflected) : Step u v := by
  refine ⟨hu, hv, ?_⟩
  have h' : (value v : Int) = (value u : Int) + (value u.reverse : Int) := h
  omega

theorem four_phases (m j : Nat) :
    Step (a m j) (b m j) ∧ Step (b m j) (c m j) ∧
    Step (c m j) (d m j) ∧ Step (d m j) (a m (j+1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply of_sig <;> try rfl
  all_goals
   simp only [a, b, c, d, sig_append,
     sig_copies _ _ _ _ sig_1, sig_copies _ _ _ _ sig_0,
     sig_copies _ _ _ _ sig_1010010, sig_copies _ _ _ _ sig_0100111,
     sig_copies _ _ _ _ sig_1101010, sig_copies _ _ _ _ sig_1000101,
     sig_10, sig_11, sig_00, sig_01, sig_101, sig_010, sig_1101, sig_1000, cat]
   try simp only [geom0_succ]
   grind only

theorem gramTail_letters (m : Nat) :
    gramTail m = copies [true, false, true, false, false, true, false] m ++ [true, false, true] := by
  induction m with
  | zero => rfl
  | succ m ih => simp [OMA.S_oeis_a306517.regularTail, copies, ih]

theorem starting_word (m : Nat) : candidate m = a m 0 := by
  simp [candidate, OMA.S_oeis_a306517.regularWord, a, copies, gramTail_letters, List.append_assoc]

/-- Count changes of bit, including a specified bit immediately to the left. -/
def scan (previous : Bool) : Word → Nat × Bool
  | [] => (0, previous)
  | digit :: rest =>
    let r := scan digit rest
    ((if previous = digit then 0 else 1) + r.1, r.2)

theorem scan_append (p : Bool) (u v : Word) :
    scan p (u ++ v) =
      let s := scan p u
      let t := scan s.2 v
      (s.1 + t.1, t.2) := by
  induction u generalizing p with
  | nil => simp [scan]
  | cons h u ih => simp [scan, ih, Nat.add_assoc]

theorem scan_copies (p : Bool) (w : Word) (weight : Nat)
    (h : scan p w = (weight,p)) (k : Nat) :
    scan p (copies w k) = (weight*k,p) := by
  induction k with
  | zero => simp [copies, scan]
  | succ k ih => simp [copies, scan_append, h, ih, Nat.mul_succ, Nat.add_comm]

private theorem scan_ones (k : Nat) :
    scan true (copies [true] k) = (0,true) := by
  simpa using scan_copies true [true] 0 rfl k

private theorem scan_zeros (k : Nat) :
    scan false (copies [false] k) = (0,false) := by
  simpa using scan_copies false [false] 0 rfl k

private theorem scan_ones_succ (k : Nat) :
    scan false (copies [true] (k+1)) = (1,true) := by
  simp [copies, scan, scan_ones]

private theorem scan_zeros_succ (k : Nat) :
    scan true (copies [false] (k+1)) = (1,false) := by
  simp [copies, scan, scan_zeros]

private theorem scan_core0 (k : Nat) :
    scan false (copies [true, false, true, false, false, true, false] k) = (6*k,false) :=
  scan_copies false _ 6 rfl k

private theorem scan_core0_succ (k : Nat) :
    scan true (copies [true, false, true, false, false, true, false] (k+1)) = (5+6*k,false) := by
  rw [copies, scan_append]
  change (5+(scan false (copies _ k)).1,(scan false (copies _ k)).2) = _
  rw [scan_core0]

private theorem scan_core1 (k : Nat) :
    scan false (copies [true, true, false, true, false, true, false] k) = (6*k,false) :=
  scan_copies false _ 6 rfl k

private theorem scan_core1_succ (k : Nat) :
    scan true (copies [true, true, false, true, false, true, false] (k+1)) = (5+6*k,false) := by
  rw [copies, scan_append]
  change (5+(scan false (copies _ k)).1,(scan false (copies _ k)).2) = _
  rw [scan_core1]

theorem even_phase_changes (m j : Nat) :
    (scan true (a m j)).1 = 6*m+5 ∧ (scan true (c m j)).1 = 6*m+5 := by
  cases j <;> cases m <;>
    simp only [a, c, scan_append, scan_ones, scan_zeros,
      scan_core0, scan_core1, copies, scan,
      List.nil_append, List.cons_append, Nat.zero_add,
      Nat.add_zero, Nat.mul_succ, Nat.mul_zero, Bool.false_eq_true, Bool.true_eq_false,
      if_false, if_true, and_self] <;> omega

theorem different_even_words {m n j k : Nat} (h : m ≠ n) :
    a m j ≠ a n k ∧ a m j ≠ c n k ∧ c m j ≠ a n k ∧ c m j ≠ c n k := by
  obtain ⟨ha, hc⟩ := even_phase_changes m j
  obtain ⟨hb, hd⟩ := even_phase_changes n k
  constructor
  · intro e; rw [e, hb] at ha; omega
  constructor
  · intro e; rw [e, hd] at ha; omega
  constructor
  · intro e; rw [e, hb] at hc; omega
  · intro e; rw [e, hd] at hc; omega

theorem all_nonpalindromic (m j : Nat) :
    (a m j).reverse ≠ a m j ∧ (b m j).reverse ≠ b m j ∧
    (c m j).reverse ≠ c m j ∧ (d m j).reverse ≠ d m j := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;>
    have h := congrArg (List.take 2) e <;>
    simp [a, b, c, d, List.reverse_append] at h

def EvenPhase (m : Nat) (w : Word) : Prop := ∃ j, w = a m j ∨ w = c m j
def OddPhase (m : Nat) (w : Word) : Prop := ∃ j, w = b m j ∨ w = d m j
def OnTrack (m : Nat) (w : Word) : Prop := EvenPhase m w ∨ OddPhase m w

private theorem even_last {m w} (h : EvenPhase m w) : w.getLast? = some false := by
  obtain ⟨j, h | h⟩ := h <;> subst w <;>
    rw [← List.head?_reverse] <;> simp [a, c, List.reverse_append]

private theorem odd_last {m w} (h : OddPhase m w) : w.getLast? = some true := by
  obtain ⟨j, h | h⟩ := h <;> subst w <;>
    rw [← List.head?_reverse] <;> simp [b, d, List.reverse_append]

private theorem even_disjoint {m n w} (hn : m ≠ n)
    (hm : EvenPhase m w) (hn' : EvenPhase n w) : False := by
  obtain ⟨j, h⟩ := hm
  obtain ⟨k, h'⟩ := hn'
  obtain ⟨haa, hac, hca, hcc⟩ := different_even_words (j := j) (k := k) hn
  rcases h with h | h <;> rcases h' with h' | h' <;> grind only

private theorem odd_next {m w} (h : OddPhase m w) :
    ∃ v, Step w v ∧ EvenPhase m v := by
  obtain ⟨j, h | h⟩ := h <;> subst w
  · exact ⟨c m j, (four_phases m j).2.1, j, Or.inr rfl⟩
  · exact ⟨a m (j+1), (four_phases m j).2.2.2, j+1, Or.inl rfl⟩

theorem tracks_disjoint {m n w} (h : m ≠ n) (hm : OnTrack m w) (hn : OnTrack n w) : False := by
  rcases hm with hm | hm <;> rcases hn with hn | hn
  · exact even_disjoint h hm hn
  · have := even_last hm
    have := odd_last hn
    grind only
  · have := odd_last hm
    have := even_last hn
    grind only
  · obtain ⟨x, sx, hx⟩ := odd_next hm
    obtain ⟨y, sy, hy⟩ := odd_next hn
    have e := successor_unique sx sy
    subst y
    exact even_disjoint h hx hy

end Orbit
end A306517

namespace A306517
open OMA.S_oeis_a306517 (value revAux reverseBinary iterateRA reaches fourPhases grew)

theorem reverse_acc (w : Word) (a : Nat) :
    revAux w.length (value w) a = a*2^w.length + value w.reverse := by
  induction w using List.reverseRecOn generalizing a with
  | nil => simp [revAux, value, OMA.S_oeis_a306517.value]
  | append_singleton w b ih =>
    have hv : value (w++[b]) = value w * 2 + (if b then 1 else 0) := by
      simp [value_append, value, OMA.S_oeis_a306517.value]
    have hd : value (w++[b]) / 2 = value w := by rw [hv]; cases b <;> simp; omega
    have hm : value (w++[b]) % 2 = (if b then 1 else 0) := by rw [hv]; cases b <;> simp
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    rw [revAux, hd, hm, ih]
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,
      OMA.S_oeis_a306517.value,Nat.pow_succ,List.length_reverse,Nat.add_mul]
    ac_rfl

theorem reverse_value (w : Word) (hc : canonical w) :
    reverseBinary (value w) = value w.reverse := by
  obtain ⟨v,rfl⟩ : ∃ v, w = true::v := by
    cases w with
    | nil => contradiction
    | cons b v => cases b <;> simp_all [canonical]
  have hl : 2^v.length ≤ value (true::v) := by simp [value, OMA.S_oeis_a306517.value]
  have hu := value_bound (true::v)
  have hn : value (true::v) ≠ 0 := by have := Nat.two_pow_pos v.length; omega
  have hlog := (Nat.log2_eq_iff hn).mpr (And.intro hl hu)
  simpa only [reverseBinary, if_neg hn, hlog, List.length_cons, Nat.zero_mul, Nat.zero_add] using reverse_acc (true::v) 0

theorem smaller_predecessor (k : Nat) :
    ∃ m, 0 < m ∧ m < value (candidate k) ∧ reaches m (value (candidate k)) := by
  obtain ⟨sm,hs,hv,he⟩ := all_have_smaller_predecessors k
  let m := value (spaced prior 1 k)
  have hm : m = 35*geom 128 k := spaced_value prior 1 k
  have hr : reverseBinary m = 49*geom 128 k := by
    rw [show m = value (spaced prior 1 k) from rfl, reverse_value _ hs, spaced_reverse, spaced_value]
    rfl
  have hpos := geom_pos 128 k
  refine ⟨m, by omega, sm, 1, ?_, ?_⟩
  · change value (spaced prior 1 k) + reverseBinary (value (spaced prior 1 k)) = _
    rw [reverse_value _ hs]
    exact he.symm
  · intro i
    have hi : i.val = 0 := by omega
    simp only [hi,iterateRA]
    change m ≠ reverseBinary m
    omega

namespace Orbit

private theorem step_iter {n i : Nat} {u v : Word} (hi : iterateRA n i = value u) (s : Step u v) :
    iterateRA n (i+1) = value v := by
  rw [iterateRA, hi, reverse_value _ s.1, ← s.2.2]

theorem phase_values (m j : Nat) :
    iterateRA (value (candidate m)) (4*j) = value (a m j) ∧
    iterateRA (value (candidate m)) (4*j+1) = value (b m j) ∧
    iterateRA (value (candidate m)) (4*j+2) = value (c m j) ∧
    iterateRA (value (candidate m)) (4*j+3) = value (d m j) := by
  have hA (q : Nat) : iterateRA (value (candidate m)) (4*q) = value (a m q) := by
    induction q with
    | zero => exact congrArg value (starting_word m)
    | succ q ih =>
      obtain ⟨s₁,s₂,s₃,s₄⟩ := four_phases m q
      exact step_iter (step_iter (step_iter (step_iter ih s₁) s₂) s₃) s₄
  obtain ⟨s₁,s₂,s₃,_⟩ := four_phases m j
  have hB := step_iter (hA j) s₁
  have hC := step_iter hB s₂
  exact ⟨hA j,hB,hC,step_iter hC s₃⟩

theorem iterate_on_track (m i : Nat) :
    ∃ w : Word, OnTrack m w ∧ canonical w ∧ iterateRA (value (candidate m)) i = value w := by
  let j := i/4
  obtain ⟨ha,hb,hc,hd⟩ := phase_values m j
  have h : i=4*j ∨ i=4*j+1 ∨ i=4*j+2 ∨ i=4*j+3 := by dsimp [j]; omega
  rcases h with h|h|h|h <;> rw [h]
  · exact ⟨_,Or.inl ⟨j,Or.inl rfl⟩,rfl,ha⟩
  · exact ⟨_,Or.inr ⟨j,Or.inl rfl⟩,rfl,hb⟩
  · exact ⟨_,Or.inl ⟨j,Or.inr rfl⟩,rfl,hc⟩
  · exact ⟨_,Or.inr ⟨j,Or.inr rfl⟩,rfl,hd⟩

theorem numeric_disjoint {m n : Nat} (hne : m≠n) (i j : Nat) :
    iterateRA (value (candidate m)) i ≠ iterateRA (value (candidate n)) j := by
  obtain ⟨w,hw,hc,he⟩ := iterate_on_track m i
  obtain ⟨v,hv,hd,hf⟩ := iterate_on_track n j
  rw [he,hf]
  intro eq
  exact tracks_disjoint hne hw (canonical_unique hc hd eq ▸ hv)

theorem numeric_nonpalindromic (m i : Nat) :
    iterateRA (value (candidate m)) i ≠ reverseBinary (iterateRA (value (candidate m)) i) := by
  obtain ⟨w,hw,hc,he⟩ := iterate_on_track m i
  have hn : w.reverse ≠ w := by
    rcases hw with ⟨j,rfl|rfl⟩ | ⟨j,rfl|rfl⟩
    · exact (all_nonpalindromic m j).1
    · exact (all_nonpalindromic m j).2.2.1
    · exact (all_nonpalindromic m j).2.1
    · exact (all_nonpalindromic m j).2.2.2
  rw [he,reverse_value _ hc]
  exact fun eq ↦ hn (value_injective_fixed (List.length_reverse (as:=w)) eq.symm)

private theorem singleton_copies (v : Bool) (j : Nat) : copies [v] j = List.replicate j v := by
  induction j with
  | zero => rfl
  | succ j ih => simp [copies,ih,List.replicate_succ]

private theorem grow_shift (p core s : Word) (v : Bool) (j : Nat) :
    p ++ List.replicate (j+1) v ++ core ++ List.replicate (j+1) (!v) ++ s =
    grew p v j ([v]++core++[!v]) s := by
  rw [List.replicate_succ' (a:=v),List.replicate_succ (a:=!v)]
  simp [grew,List.append_assoc]

private theorem grow_shift_suffix (p core s : Word) (v : Bool) (j : Nat) :
    p ++ List.replicate (j+1) v ++ core ++ List.replicate (j+1) (!v) ++ s =
    grew p v j ([v]++core) ([!v]++s) := by
  rw [List.replicate_succ' (a:=v),List.replicate_succ' (a:=!v)]
  simp [grew,List.append_assoc]

/-- All grammar words satisfy the official four-phase predicate. -/
theorem actual_four_phases (m : Nat) : fourPhases (value (candidate m)) := by
  refine ⟨numeric_nonpalindromic m,4,
    [true] ++ (copies [true,false,true,false,false,true,false] m ++ [true,false,true]) ++ [false],
    [false] ++ (copies [false,true,false,false,true,true,true] m ++ [false,true,false]) ++ [true],
    [true] ++ (copies [true,true,false,true,false,true,false] m ++ [true,true,false,true]),
    [false] ++ (copies [true,false,false,false,true,false,true] m ++ [true,false,false,false]),?_⟩
  intro j
  have ⟨ha,hb,hc,hd⟩ := phase_values m (j+1)
  rw [show 4*(j+1)=4+4*j by omega] at ha hb hc hd
  rw [ha,hb,hc,hd]
  refine ⟨congrArg value ?_,congrArg value ?_,congrArg value ?_,congrArg value ?_⟩
  · simp only [a, singleton_copies]
    simpa [List.append_assoc] using (grow_shift [true,false]
      (copies [true,false,true,false,false,true,false] m ++ [true,false,true]) [false,false] true j)
  · simp only [b, singleton_copies]
    simpa [List.append_assoc] using (grow_shift [true,true]
      (copies [false,true,false,false,true,true,true] m ++ [false,true,false]) [false,true] false j)
  · simp only [c, singleton_copies]
    simpa [List.append_assoc] using (grow_shift_suffix [true,false]
      (copies [true,true,false,true,false,true,false] m ++ [true,true,false,true]) [false,false] true j)
  · simp only [d, singleton_copies]
    simpa [List.append_assoc] using (grow_shift_suffix [true,true]
      (copies [true,false,false,false,true,false,true] m ++ [true,false,false,false]) [false,true] false j)

end Orbit

/-- The shape-restricted example already in the original submission. -/
theorem shaped_four_step : reaches 1144 (value (candidate 1)) := by
  exact ⟨4,by decide, by decide⟩

/-- Every word in the proposed grammar violates trajectory minimality. -/
theorem family_nonmembership (k : Nat) : ¬ OMA.S_oeis_a306517.member (candidate k) :=
  fun h ↦ h.2.2 (smaller_predecessor k)

end A306517

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a306517.main) := by
  intro h
  exact A306517.family_nonmembership 1 (h.1 1)
