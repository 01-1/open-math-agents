import OMAReductions.R_oeis_a395008_R1

open OMA.S_oeis_a395008

namespace RecordCertificate
def update (s : Nat × Array Nat) (k : Nat) :=
  match spread k with
  | some v => if s.1 < v then (v, s.2.push k) else s
  | none => s
def acc (n : Nat) : Nat × Array Nat := (List.range' 1 n).foldl update (0,#[])
set_option maxHeartbeats 200000 in
theorem rec_eq (n : Nat) : recordsThrough n = (acc n).2 := by
  simp only [recordsThrough, acc, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one]
  have h : (fun k (s : Nat × Array Nat) =>
      match spread k with
      | some v => if s.1 < v then (pure (ForInStep.yield (v, s.2.push k)) : Id _)
                  else pure (ForInStep.yield (s.1,s.2))
      | _ => pure (ForInStep.yield (s.1,s.2))) =
      fun k s => pure (ForInStep.yield (update s k)) := by
    funext k s
    cases s
    unfold update
    cases spread k <;> simp
    split <;> rfl
  change (Id.run (forIn (List.range' 1 n) (0, #[]) (fun k (s : Nat × Array Nat) =>
    match spread k with
    | some v => if s.1 < v then pure (ForInStep.yield (v,s.2.push k)) else pure (ForInStep.yield (s.1,s.2))
    | _ => pure (ForInStep.yield (s.1,s.2))))).2 = _
  rw [h, List.forIn_pure_yield_eq_foldl]
  rfl
theorem acc_succ (n : Nat) : acc (n+1) = update (acc n) (n+1) := by
  simp [acc, List.range'_concat, List.foldl_append, Nat.add_comm]

private theorem acc_zero : acc 0 = (0,#[]) := by rfl
private theorem range_step (n : Nat) (P : Nat → Prop) (h : ∀ k ≤ n, P k)
    (hs : P (n+1)) : ∀ k ≤ n+1, P k := by
  intro k hk
  by_cases hkn : k ≤ n
  · exact h k hkn
  · have he : k = n+1 := by omega
    exact he ▸ hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp1 : spread 1 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a1 : acc 1 = (1,#[1]) := by
  rw [show 1 = 0 + 1 by rfl, acc_succ, acc_zero]
  simp only [show 0 + 1 = 1 by rfl, update, sp1]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp2 : spread 2 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a2 : acc 2 = (1,#[1]) := by
  rw [show 2 = 1 + 1 by rfl, acc_succ, a1]
  simp only [show 1 + 1 = 2 by rfl, update, sp2]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp3 : spread 3 = some 0 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a3 : acc 3 = (1,#[1]) := by
  rw [show 3 = 2 + 1 by rfl, acc_succ, a2]
  simp only [show 2 + 1 = 3 by rfl, update, sp3]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp4 : spread 4 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a4 : acc 4 = (2,#[1,4]) := by
  rw [show 4 = 3 + 1 by rfl, acc_succ, a3]
  simp only [show 3 + 1 = 4 by rfl, update, sp4]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp5 : spread 5 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a5 : acc 5 = (2,#[1,4]) := by
  rw [show 5 = 4 + 1 by rfl, acc_succ, a4]
  simp only [show 4 + 1 = 5 by rfl, update, sp5]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp6 : spread 6 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a6 : acc 6 = (2,#[1,4]) := by
  rw [show 6 = 5 + 1 by rfl, acc_succ, a5]
  simp only [show 5 + 1 = 6 by rfl, update, sp6]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp7 : spread 7 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a7 : acc 7 = (2,#[1,4]) := by
  rw [show 7 = 6 + 1 by rfl, acc_succ, a6]
  simp only [show 6 + 1 = 7 by rfl, update, sp7]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp8 : spread 8 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a8 : acc 8 = (2,#[1,4]) := by
  rw [show 8 = 7 + 1 by rfl, acc_succ, a7]
  simp only [show 7 + 1 = 8 by rfl, update, sp8]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp9 : spread 9 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a9 : acc 9 = (2,#[1,4]) := by
  rw [show 9 = 8 + 1 by rfl, acc_succ, a8]
  simp only [show 8 + 1 = 9 by rfl, update, sp9]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp10 : spread 10 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a10 : acc 10 = (3,#[1,4,10]) := by
  rw [show 10 = 9 + 1 by rfl, acc_succ, a9]
  simp only [show 9 + 1 = 10 by rfl, update, sp10]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp11 : spread 11 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a11 : acc 11 = (3,#[1,4,10]) := by
  rw [show 11 = 10 + 1 by rfl, acc_succ, a10]
  simp only [show 10 + 1 = 11 by rfl, update, sp11]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp12 : spread 12 = some 0 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a12 : acc 12 = (3,#[1,4,10]) := by
  rw [show 12 = 11 + 1 by rfl, acc_succ, a11]
  simp only [show 11 + 1 = 12 by rfl, update, sp12]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp13 : spread 13 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a13 : acc 13 = (3,#[1,4,10]) := by
  rw [show 13 = 12 + 1 by rfl, acc_succ, a12]
  simp only [show 12 + 1 = 13 by rfl, update, sp13]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp14 : spread 14 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a14 : acc 14 = (3,#[1,4,10]) := by
  rw [show 14 = 13 + 1 by rfl, acc_succ, a13]
  simp only [show 13 + 1 = 14 by rfl, update, sp14]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp15 : spread 15 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a15 : acc 15 = (3,#[1,4,10]) := by
  rw [show 15 = 14 + 1 by rfl, acc_succ, a14]
  simp only [show 14 + 1 = 15 by rfl, update, sp15]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp16 : spread 16 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a16 : acc 16 = (4,#[1,4,10,16]) := by
  rw [show 16 = 15 + 1 by rfl, acc_succ, a15]
  simp only [show 15 + 1 = 16 by rfl, update, sp16]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp17 : spread 17 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a17 : acc 17 = (4,#[1,4,10,16]) := by
  rw [show 17 = 16 + 1 by rfl, acc_succ, a16]
  simp only [show 16 + 1 = 17 by rfl, update, sp17]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp18 : spread 18 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a18 : acc 18 = (4,#[1,4,10,16]) := by
  rw [show 18 = 17 + 1 by rfl, acc_succ, a17]
  simp only [show 17 + 1 = 18 by rfl, update, sp18]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp19 : spread 19 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a19 : acc 19 = (4,#[1,4,10,16]) := by
  rw [show 19 = 18 + 1 by rfl, acc_succ, a18]
  simp only [show 18 + 1 = 19 by rfl, update, sp19]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp20 : spread 20 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a20 : acc 20 = (4,#[1,4,10,16]) := by
  rw [show 20 = 19 + 1 by rfl, acc_succ, a19]
  simp only [show 19 + 1 = 20 by rfl, update, sp20]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp21 : spread 21 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a21 : acc 21 = (4,#[1,4,10,16]) := by
  rw [show 21 = 20 + 1 by rfl, acc_succ, a20]
  simp only [show 20 + 1 = 21 by rfl, update, sp21]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp22 : spread 22 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a22 : acc 22 = (4,#[1,4,10,16]) := by
  rw [show 22 = 21 + 1 by rfl, acc_succ, a21]
  simp only [show 21 + 1 = 22 by rfl, update, sp22]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp23 : spread 23 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a23 : acc 23 = (4,#[1,4,10,16]) := by
  rw [show 23 = 22 + 1 by rfl, acc_succ, a22]
  simp only [show 22 + 1 = 23 by rfl, update, sp23]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp24 : spread 24 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a24 : acc 24 = (4,#[1,4,10,16]) := by
  rw [show 24 = 23 + 1 by rfl, acc_succ, a23]
  simp only [show 23 + 1 = 24 by rfl, update, sp24]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp25 : spread 25 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a25 : acc 25 = (4,#[1,4,10,16]) := by
  rw [show 25 = 24 + 1 by rfl, acc_succ, a24]
  simp only [show 24 + 1 = 25 by rfl, update, sp25]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp26 : spread 26 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a26 : acc 26 = (4,#[1,4,10,16]) := by
  rw [show 26 = 25 + 1 by rfl, acc_succ, a25]
  simp only [show 25 + 1 = 26 by rfl, update, sp26]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp27 : spread 27 = some 0 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a27 : acc 27 = (4,#[1,4,10,16]) := by
  rw [show 27 = 26 + 1 by rfl, acc_succ, a26]
  simp only [show 26 + 1 = 27 by rfl, update, sp27]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp28 : spread 28 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a28 : acc 28 = (4,#[1,4,10,16]) := by
  rw [show 28 = 27 + 1 by rfl, acc_succ, a27]
  simp only [show 27 + 1 = 28 by rfl, update, sp28]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp29 : spread 29 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a29 : acc 29 = (4,#[1,4,10,16]) := by
  rw [show 29 = 28 + 1 by rfl, acc_succ, a28]
  simp only [show 28 + 1 = 29 by rfl, update, sp29]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp30 : spread 30 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a30 : acc 30 = (4,#[1,4,10,16]) := by
  rw [show 30 = 29 + 1 by rfl, acc_succ, a29]
  simp only [show 29 + 1 = 30 by rfl, update, sp30]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp31 : spread 31 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a31 : acc 31 = (4,#[1,4,10,16]) := by
  rw [show 31 = 30 + 1 by rfl, acc_succ, a30]
  simp only [show 30 + 1 = 31 by rfl, update, sp31]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp32 : spread 32 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a32 : acc 32 = (4,#[1,4,10,16]) := by
  rw [show 32 = 31 + 1 by rfl, acc_succ, a31]
  simp only [show 31 + 1 = 32 by rfl, update, sp32]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp33 : spread 33 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a33 : acc 33 = (4,#[1,4,10,16]) := by
  rw [show 33 = 32 + 1 by rfl, acc_succ, a32]
  simp only [show 32 + 1 = 33 by rfl, update, sp33]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp34 : spread 34 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a34 : acc 34 = (4,#[1,4,10,16]) := by
  rw [show 34 = 33 + 1 by rfl, acc_succ, a33]
  simp only [show 33 + 1 = 34 by rfl, update, sp34]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp35 : spread 35 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a35 : acc 35 = (4,#[1,4,10,16]) := by
  rw [show 35 = 34 + 1 by rfl, acc_succ, a34]
  simp only [show 34 + 1 = 35 by rfl, update, sp35]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp36 : spread 36 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a36 : acc 36 = (4,#[1,4,10,16]) := by
  rw [show 36 = 35 + 1 by rfl, acc_succ, a35]
  simp only [show 35 + 1 = 36 by rfl, update, sp36]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp37 : spread 37 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a37 : acc 37 = (6,#[1,4,10,16,37]) := by
  rw [show 37 = 36 + 1 by rfl, acc_succ, a36]
  simp only [show 36 + 1 = 37 by rfl, update, sp37]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp38 : spread 38 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a38 : acc 38 = (6,#[1,4,10,16,37]) := by
  rw [show 38 = 37 + 1 by rfl, acc_succ, a37]
  simp only [show 37 + 1 = 38 by rfl, update, sp38]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp39 : spread 39 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a39 : acc 39 = (6,#[1,4,10,16,37]) := by
  rw [show 39 = 38 + 1 by rfl, acc_succ, a38]
  simp only [show 38 + 1 = 39 by rfl, update, sp39]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp40 : spread 40 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a40 : acc 40 = (6,#[1,4,10,16,37]) := by
  rw [show 40 = 39 + 1 by rfl, acc_succ, a39]
  simp only [show 39 + 1 = 40 by rfl, update, sp40]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp41 : spread 41 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a41 : acc 41 = (6,#[1,4,10,16,37]) := by
  rw [show 41 = 40 + 1 by rfl, acc_succ, a40]
  simp only [show 40 + 1 = 41 by rfl, update, sp41]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp42 : spread 42 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a42 : acc 42 = (6,#[1,4,10,16,37]) := by
  rw [show 42 = 41 + 1 by rfl, acc_succ, a41]
  simp only [show 41 + 1 = 42 by rfl, update, sp42]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp43 : spread 43 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a43 : acc 43 = (6,#[1,4,10,16,37]) := by
  rw [show 43 = 42 + 1 by rfl, acc_succ, a42]
  simp only [show 42 + 1 = 43 by rfl, update, sp43]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp44 : spread 44 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a44 : acc 44 = (6,#[1,4,10,16,37]) := by
  rw [show 44 = 43 + 1 by rfl, acc_succ, a43]
  simp only [show 43 + 1 = 44 by rfl, update, sp44]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp45 : spread 45 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a45 : acc 45 = (6,#[1,4,10,16,37]) := by
  rw [show 45 = 44 + 1 by rfl, acc_succ, a44]
  simp only [show 44 + 1 = 45 by rfl, update, sp45]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp46 : spread 46 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a46 : acc 46 = (6,#[1,4,10,16,37]) := by
  rw [show 46 = 45 + 1 by rfl, acc_succ, a45]
  simp only [show 45 + 1 = 46 by rfl, update, sp46]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp47 : spread 47 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a47 : acc 47 = (6,#[1,4,10,16,37]) := by
  rw [show 47 = 46 + 1 by rfl, acc_succ, a46]
  simp only [show 46 + 1 = 47 by rfl, update, sp47]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp48 : spread 48 = some 0 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a48 : acc 48 = (6,#[1,4,10,16,37]) := by
  rw [show 48 = 47 + 1 by rfl, acc_succ, a47]
  simp only [show 47 + 1 = 48 by rfl, update, sp48]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp49 : spread 49 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a49 : acc 49 = (6,#[1,4,10,16,37]) := by
  rw [show 49 = 48 + 1 by rfl, acc_succ, a48]
  simp only [show 48 + 1 = 49 by rfl, update, sp49]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp50 : spread 50 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a50 : acc 50 = (6,#[1,4,10,16,37]) := by
  rw [show 50 = 49 + 1 by rfl, acc_succ, a49]
  simp only [show 49 + 1 = 50 by rfl, update, sp50]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp51 : spread 51 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a51 : acc 51 = (6,#[1,4,10,16,37]) := by
  rw [show 51 = 50 + 1 by rfl, acc_succ, a50]
  simp only [show 50 + 1 = 51 by rfl, update, sp51]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp52 : spread 52 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a52 : acc 52 = (6,#[1,4,10,16,37]) := by
  rw [show 52 = 51 + 1 by rfl, acc_succ, a51]
  simp only [show 51 + 1 = 52 by rfl, update, sp52]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp53 : spread 53 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a53 : acc 53 = (6,#[1,4,10,16,37]) := by
  rw [show 53 = 52 + 1 by rfl, acc_succ, a52]
  simp only [show 52 + 1 = 53 by rfl, update, sp53]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp54 : spread 54 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a54 : acc 54 = (6,#[1,4,10,16,37]) := by
  rw [show 54 = 53 + 1 by rfl, acc_succ, a53]
  simp only [show 53 + 1 = 54 by rfl, update, sp54]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp55 : spread 55 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a55 : acc 55 = (6,#[1,4,10,16,37]) := by
  rw [show 55 = 54 + 1 by rfl, acc_succ, a54]
  simp only [show 54 + 1 = 55 by rfl, update, sp55]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp56 : spread 56 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a56 : acc 56 = (6,#[1,4,10,16,37]) := by
  rw [show 56 = 55 + 1 by rfl, acc_succ, a55]
  simp only [show 55 + 1 = 56 by rfl, update, sp56]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp57 : spread 57 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a57 : acc 57 = (6,#[1,4,10,16,37]) := by
  rw [show 57 = 56 + 1 by rfl, acc_succ, a56]
  simp only [show 56 + 1 = 57 by rfl, update, sp57]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp58 : spread 58 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a58 : acc 58 = (7,#[1,4,10,16,37,58]) := by
  rw [show 58 = 57 + 1 by rfl, acc_succ, a57]
  simp only [show 57 + 1 = 58 by rfl, update, sp58]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp59 : spread 59 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a59 : acc 59 = (7,#[1,4,10,16,37,58]) := by
  rw [show 59 = 58 + 1 by rfl, acc_succ, a58]
  simp only [show 58 + 1 = 59 by rfl, update, sp59]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp60 : spread 60 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a60 : acc 60 = (7,#[1,4,10,16,37,58]) := by
  rw [show 60 = 59 + 1 by rfl, acc_succ, a59]
  simp only [show 59 + 1 = 60 by rfl, update, sp60]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp61 : spread 61 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a61 : acc 61 = (7,#[1,4,10,16,37,58]) := by
  rw [show 61 = 60 + 1 by rfl, acc_succ, a60]
  simp only [show 60 + 1 = 61 by rfl, update, sp61]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp62 : spread 62 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a62 : acc 62 = (7,#[1,4,10,16,37,58]) := by
  rw [show 62 = 61 + 1 by rfl, acc_succ, a61]
  simp only [show 61 + 1 = 62 by rfl, update, sp62]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp63 : spread 63 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a63 : acc 63 = (7,#[1,4,10,16,37,58]) := by
  rw [show 63 = 62 + 1 by rfl, acc_succ, a62]
  simp only [show 62 + 1 = 63 by rfl, update, sp63]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp64 : spread 64 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a64 : acc 64 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 64 = 63 + 1 by rfl, acc_succ, a63]
  simp only [show 63 + 1 = 64 by rfl, update, sp64]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp65 : spread 65 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a65 : acc 65 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 65 = 64 + 1 by rfl, acc_succ, a64]
  simp only [show 64 + 1 = 65 by rfl, update, sp65]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp66 : spread 66 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a66 : acc 66 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 66 = 65 + 1 by rfl, acc_succ, a65]
  simp only [show 65 + 1 = 66 by rfl, update, sp66]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp67 : spread 67 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a67 : acc 67 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 67 = 66 + 1 by rfl, acc_succ, a66]
  simp only [show 66 + 1 = 67 by rfl, update, sp67]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp68 : spread 68 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a68 : acc 68 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 68 = 67 + 1 by rfl, acc_succ, a67]
  simp only [show 67 + 1 = 68 by rfl, update, sp68]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp69 : spread 69 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a69 : acc 69 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 69 = 68 + 1 by rfl, acc_succ, a68]
  simp only [show 68 + 1 = 69 by rfl, update, sp69]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp70 : spread 70 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a70 : acc 70 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 70 = 69 + 1 by rfl, acc_succ, a69]
  simp only [show 69 + 1 = 70 by rfl, update, sp70]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp71 : spread 71 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a71 : acc 71 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 71 = 70 + 1 by rfl, acc_succ, a70]
  simp only [show 70 + 1 = 71 by rfl, update, sp71]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp72 : spread 72 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a72 : acc 72 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 72 = 71 + 1 by rfl, acc_succ, a71]
  simp only [show 71 + 1 = 72 by rfl, update, sp72]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp73 : spread 73 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a73 : acc 73 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 73 = 72 + 1 by rfl, acc_succ, a72]
  simp only [show 72 + 1 = 73 by rfl, update, sp73]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp74 : spread 74 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a74 : acc 74 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 74 = 73 + 1 by rfl, acc_succ, a73]
  simp only [show 73 + 1 = 74 by rfl, update, sp74]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp75 : spread 75 = some 0 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a75 : acc 75 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 75 = 74 + 1 by rfl, acc_succ, a74]
  simp only [show 74 + 1 = 75 by rfl, update, sp75]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp76 : spread 76 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a76 : acc 76 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 76 = 75 + 1 by rfl, acc_succ, a75]
  simp only [show 75 + 1 = 76 by rfl, update, sp76]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp77 : spread 77 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a77 : acc 77 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 77 = 76 + 1 by rfl, acc_succ, a76]
  simp only [show 76 + 1 = 77 by rfl, update, sp77]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp78 : spread 78 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a78 : acc 78 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 78 = 77 + 1 by rfl, acc_succ, a77]
  simp only [show 77 + 1 = 78 by rfl, update, sp78]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp79 : spread 79 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a79 : acc 79 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 79 = 78 + 1 by rfl, acc_succ, a78]
  simp only [show 78 + 1 = 79 by rfl, update, sp79]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp80 : spread 80 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a80 : acc 80 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 80 = 79 + 1 by rfl, acc_succ, a79]
  simp only [show 79 + 1 = 80 by rfl, update, sp80]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp81 : spread 81 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a81 : acc 81 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 81 = 80 + 1 by rfl, acc_succ, a80]
  simp only [show 80 + 1 = 81 by rfl, update, sp81]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp82 : spread 82 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a82 : acc 82 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 82 = 81 + 1 by rfl, acc_succ, a81]
  simp only [show 81 + 1 = 82 by rfl, update, sp82]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp83 : spread 83 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a83 : acc 83 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 83 = 82 + 1 by rfl, acc_succ, a82]
  simp only [show 82 + 1 = 83 by rfl, update, sp83]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp84 : spread 84 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a84 : acc 84 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 84 = 83 + 1 by rfl, acc_succ, a83]
  simp only [show 83 + 1 = 84 by rfl, update, sp84]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp85 : spread 85 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a85 : acc 85 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 85 = 84 + 1 by rfl, acc_succ, a84]
  simp only [show 84 + 1 = 85 by rfl, update, sp85]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp86 : spread 86 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a86 : acc 86 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 86 = 85 + 1 by rfl, acc_succ, a85]
  simp only [show 85 + 1 = 86 by rfl, update, sp86]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp87 : spread 87 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a87 : acc 87 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 87 = 86 + 1 by rfl, acc_succ, a86]
  simp only [show 86 + 1 = 87 by rfl, update, sp87]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp88 : spread 88 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a88 : acc 88 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 88 = 87 + 1 by rfl, acc_succ, a87]
  simp only [show 87 + 1 = 88 by rfl, update, sp88]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp89 : spread 89 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a89 : acc 89 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 89 = 88 + 1 by rfl, acc_succ, a88]
  simp only [show 88 + 1 = 89 by rfl, update, sp89]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp90 : spread 90 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a90 : acc 90 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 90 = 89 + 1 by rfl, acc_succ, a89]
  simp only [show 89 + 1 = 90 by rfl, update, sp90]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp91 : spread 91 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a91 : acc 91 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 91 = 90 + 1 by rfl, acc_succ, a90]
  simp only [show 90 + 1 = 91 by rfl, update, sp91]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp92 : spread 92 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a92 : acc 92 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 92 = 91 + 1 by rfl, acc_succ, a91]
  simp only [show 91 + 1 = 92 by rfl, update, sp92]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp93 : spread 93 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a93 : acc 93 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 93 = 92 + 1 by rfl, acc_succ, a92]
  simp only [show 92 + 1 = 93 by rfl, update, sp93]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp94 : spread 94 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a94 : acc 94 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 94 = 93 + 1 by rfl, acc_succ, a93]
  simp only [show 93 + 1 = 94 by rfl, update, sp94]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp95 : spread 95 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a95 : acc 95 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 95 = 94 + 1 by rfl, acc_succ, a94]
  simp only [show 94 + 1 = 95 by rfl, update, sp95]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp96 : spread 96 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a96 : acc 96 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 96 = 95 + 1 by rfl, acc_succ, a95]
  simp only [show 95 + 1 = 96 by rfl, update, sp96]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp97 : spread 97 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a97 : acc 97 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 97 = 96 + 1 by rfl, acc_succ, a96]
  simp only [show 96 + 1 = 97 by rfl, update, sp97]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp98 : spread 98 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a98 : acc 98 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 98 = 97 + 1 by rfl, acc_succ, a97]
  simp only [show 97 + 1 = 98 by rfl, update, sp98]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp99 : spread 99 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a99 : acc 99 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 99 = 98 + 1 by rfl, acc_succ, a98]
  simp only [show 98 + 1 = 99 by rfl, update, sp99]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp100 : spread 100 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a100 : acc 100 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 100 = 99 + 1 by rfl, acc_succ, a99]
  simp only [show 99 + 1 = 100 by rfl, update, sp100]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp101 : spread 101 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a101 : acc 101 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 101 = 100 + 1 by rfl, acc_succ, a100]
  simp only [show 100 + 1 = 101 by rfl, update, sp101]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp102 : spread 102 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a102 : acc 102 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 102 = 101 + 1 by rfl, acc_succ, a101]
  simp only [show 101 + 1 = 102 by rfl, update, sp102]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp103 : spread 103 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a103 : acc 103 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 103 = 102 + 1 by rfl, acc_succ, a102]
  simp only [show 102 + 1 = 103 by rfl, update, sp103]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp104 : spread 104 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a104 : acc 104 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 104 = 103 + 1 by rfl, acc_succ, a103]
  simp only [show 103 + 1 = 104 by rfl, update, sp104]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp105 : spread 105 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a105 : acc 105 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 105 = 104 + 1 by rfl, acc_succ, a104]
  simp only [show 104 + 1 = 105 by rfl, update, sp105]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp106 : spread 106 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a106 : acc 106 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 106 = 105 + 1 by rfl, acc_succ, a105]
  simp only [show 105 + 1 = 106 by rfl, update, sp106]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp107 : spread 107 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a107 : acc 107 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 107 = 106 + 1 by rfl, acc_succ, a106]
  simp only [show 106 + 1 = 107 by rfl, update, sp107]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp108 : spread 108 = some 0 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a108 : acc 108 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 108 = 107 + 1 by rfl, acc_succ, a107]
  simp only [show 107 + 1 = 108 by rfl, update, sp108]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp109 : spread 109 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a109 : acc 109 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 109 = 108 + 1 by rfl, acc_succ, a108]
  simp only [show 108 + 1 = 109 by rfl, update, sp109]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp110 : spread 110 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a110 : acc 110 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 110 = 109 + 1 by rfl, acc_succ, a109]
  simp only [show 109 + 1 = 110 by rfl, update, sp110]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp111 : spread 111 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a111 : acc 111 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 111 = 110 + 1 by rfl, acc_succ, a110]
  simp only [show 110 + 1 = 111 by rfl, update, sp111]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp112 : spread 112 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a112 : acc 112 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 112 = 111 + 1 by rfl, acc_succ, a111]
  simp only [show 111 + 1 = 112 by rfl, update, sp112]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp113 : spread 113 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a113 : acc 113 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 113 = 112 + 1 by rfl, acc_succ, a112]
  simp only [show 112 + 1 = 113 by rfl, update, sp113]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp114 : spread 114 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a114 : acc 114 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 114 = 113 + 1 by rfl, acc_succ, a113]
  simp only [show 113 + 1 = 114 by rfl, update, sp114]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp115 : spread 115 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a115 : acc 115 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 115 = 114 + 1 by rfl, acc_succ, a114]
  simp only [show 114 + 1 = 115 by rfl, update, sp115]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp116 : spread 116 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a116 : acc 116 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 116 = 115 + 1 by rfl, acc_succ, a115]
  simp only [show 115 + 1 = 116 by rfl, update, sp116]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp117 : spread 117 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a117 : acc 117 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 117 = 116 + 1 by rfl, acc_succ, a116]
  simp only [show 116 + 1 = 117 by rfl, update, sp117]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp118 : spread 118 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a118 : acc 118 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 118 = 117 + 1 by rfl, acc_succ, a117]
  simp only [show 117 + 1 = 118 by rfl, update, sp118]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp119 : spread 119 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a119 : acc 119 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 119 = 118 + 1 by rfl, acc_succ, a118]
  simp only [show 118 + 1 = 119 by rfl, update, sp119]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp120 : spread 120 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a120 : acc 120 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 120 = 119 + 1 by rfl, acc_succ, a119]
  simp only [show 119 + 1 = 120 by rfl, update, sp120]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp121 : spread 121 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a121 : acc 121 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 121 = 120 + 1 by rfl, acc_succ, a120]
  simp only [show 120 + 1 = 121 by rfl, update, sp121]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp122 : spread 122 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a122 : acc 122 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 122 = 121 + 1 by rfl, acc_succ, a121]
  simp only [show 121 + 1 = 122 by rfl, update, sp122]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp123 : spread 123 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a123 : acc 123 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 123 = 122 + 1 by rfl, acc_succ, a122]
  simp only [show 122 + 1 = 123 by rfl, update, sp123]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp124 : spread 124 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a124 : acc 124 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 124 = 123 + 1 by rfl, acc_succ, a123]
  simp only [show 123 + 1 = 124 by rfl, update, sp124]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp125 : spread 125 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a125 : acc 125 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 125 = 124 + 1 by rfl, acc_succ, a124]
  simp only [show 124 + 1 = 125 by rfl, update, sp125]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp126 : spread 126 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a126 : acc 126 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 126 = 125 + 1 by rfl, acc_succ, a125]
  simp only [show 125 + 1 = 126 by rfl, update, sp126]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp127 : spread 127 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a127 : acc 127 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 127 = 126 + 1 by rfl, acc_succ, a126]
  simp only [show 126 + 1 = 127 by rfl, update, sp127]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp128 : spread 128 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a128 : acc 128 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 128 = 127 + 1 by rfl, acc_succ, a127]
  simp only [show 127 + 1 = 128 by rfl, update, sp128]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp129 : spread 129 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a129 : acc 129 = (8,#[1,4,10,16,37,58,64]) := by
  rw [show 129 = 128 + 1 by rfl, acc_succ, a128]
  simp only [show 128 + 1 = 129 by rfl, update, sp129]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp130 : spread 130 = some 9 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a130 : acc 130 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 130 = 129 + 1 by rfl, acc_succ, a129]
  simp only [show 129 + 1 = 130 by rfl, update, sp130]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp131 : spread 131 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a131 : acc 131 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 131 = 130 + 1 by rfl, acc_succ, a130]
  simp only [show 130 + 1 = 131 by rfl, update, sp131]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp132 : spread 132 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a132 : acc 132 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 132 = 131 + 1 by rfl, acc_succ, a131]
  simp only [show 131 + 1 = 132 by rfl, update, sp132]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp133 : spread 133 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a133 : acc 133 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 133 = 132 + 1 by rfl, acc_succ, a132]
  simp only [show 132 + 1 = 133 by rfl, update, sp133]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp134 : spread 134 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a134 : acc 134 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 134 = 133 + 1 by rfl, acc_succ, a133]
  simp only [show 133 + 1 = 134 by rfl, update, sp134]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp135 : spread 135 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a135 : acc 135 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 135 = 134 + 1 by rfl, acc_succ, a134]
  simp only [show 134 + 1 = 135 by rfl, update, sp135]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp136 : spread 136 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a136 : acc 136 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 136 = 135 + 1 by rfl, acc_succ, a135]
  simp only [show 135 + 1 = 136 by rfl, update, sp136]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp137 : spread 137 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a137 : acc 137 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 137 = 136 + 1 by rfl, acc_succ, a136]
  simp only [show 136 + 1 = 137 by rfl, update, sp137]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp138 : spread 138 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a138 : acc 138 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 138 = 137 + 1 by rfl, acc_succ, a137]
  simp only [show 137 + 1 = 138 by rfl, update, sp138]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp139 : spread 139 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a139 : acc 139 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 139 = 138 + 1 by rfl, acc_succ, a138]
  simp only [show 138 + 1 = 139 by rfl, update, sp139]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp140 : spread 140 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a140 : acc 140 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 140 = 139 + 1 by rfl, acc_succ, a139]
  simp only [show 139 + 1 = 140 by rfl, update, sp140]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp141 : spread 141 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a141 : acc 141 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 141 = 140 + 1 by rfl, acc_succ, a140]
  simp only [show 140 + 1 = 141 by rfl, update, sp141]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp142 : spread 142 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a142 : acc 142 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 142 = 141 + 1 by rfl, acc_succ, a141]
  simp only [show 141 + 1 = 142 by rfl, update, sp142]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp143 : spread 143 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a143 : acc 143 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 143 = 142 + 1 by rfl, acc_succ, a142]
  simp only [show 142 + 1 = 143 by rfl, update, sp143]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp144 : spread 144 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a144 : acc 144 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 144 = 143 + 1 by rfl, acc_succ, a143]
  simp only [show 143 + 1 = 144 by rfl, update, sp144]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp145 : spread 145 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a145 : acc 145 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 145 = 144 + 1 by rfl, acc_succ, a144]
  simp only [show 144 + 1 = 145 by rfl, update, sp145]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp146 : spread 146 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a146 : acc 146 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 146 = 145 + 1 by rfl, acc_succ, a145]
  simp only [show 145 + 1 = 146 by rfl, update, sp146]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp147 : spread 147 = some 0 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a147 : acc 147 = (9,#[1,4,10,16,37,58,64,130]) := by
  rw [show 147 = 146 + 1 by rfl, acc_succ, a146]
  simp only [show 146 + 1 = 147 by rfl, update, sp147]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp148 : spread 148 = some 12 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a148 : acc 148 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 148 = 147 + 1 by rfl, acc_succ, a147]
  simp only [show 147 + 1 = 148 by rfl, update, sp148]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp149 : spread 149 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a149 : acc 149 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 149 = 148 + 1 by rfl, acc_succ, a148]
  simp only [show 148 + 1 = 149 by rfl, update, sp149]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp150 : spread 150 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a150 : acc 150 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 150 = 149 + 1 by rfl, acc_succ, a149]
  simp only [show 149 + 1 = 150 by rfl, update, sp150]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp151 : spread 151 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a151 : acc 151 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 151 = 150 + 1 by rfl, acc_succ, a150]
  simp only [show 150 + 1 = 151 by rfl, update, sp151]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp152 : spread 152 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a152 : acc 152 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 152 = 151 + 1 by rfl, acc_succ, a151]
  simp only [show 151 + 1 = 152 by rfl, update, sp152]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp153 : spread 153 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a153 : acc 153 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 153 = 152 + 1 by rfl, acc_succ, a152]
  simp only [show 152 + 1 = 153 by rfl, update, sp153]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp154 : spread 154 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a154 : acc 154 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 154 = 153 + 1 by rfl, acc_succ, a153]
  simp only [show 153 + 1 = 154 by rfl, update, sp154]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp155 : spread 155 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a155 : acc 155 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 155 = 154 + 1 by rfl, acc_succ, a154]
  simp only [show 154 + 1 = 155 by rfl, update, sp155]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp156 : spread 156 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a156 : acc 156 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 156 = 155 + 1 by rfl, acc_succ, a155]
  simp only [show 155 + 1 = 156 by rfl, update, sp156]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp157 : spread 157 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a157 : acc 157 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 157 = 156 + 1 by rfl, acc_succ, a156]
  simp only [show 156 + 1 = 157 by rfl, update, sp157]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp158 : spread 158 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a158 : acc 158 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 158 = 157 + 1 by rfl, acc_succ, a157]
  simp only [show 157 + 1 = 158 by rfl, update, sp158]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp159 : spread 159 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a159 : acc 159 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 159 = 158 + 1 by rfl, acc_succ, a158]
  simp only [show 158 + 1 = 159 by rfl, update, sp159]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp160 : spread 160 = some 12 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a160 : acc 160 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 160 = 159 + 1 by rfl, acc_succ, a159]
  simp only [show 159 + 1 = 160 by rfl, update, sp160]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp161 : spread 161 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a161 : acc 161 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 161 = 160 + 1 by rfl, acc_succ, a160]
  simp only [show 160 + 1 = 161 by rfl, update, sp161]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp162 : spread 162 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a162 : acc 162 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 162 = 161 + 1 by rfl, acc_succ, a161]
  simp only [show 161 + 1 = 162 by rfl, update, sp162]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp163 : spread 163 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a163 : acc 163 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 163 = 162 + 1 by rfl, acc_succ, a162]
  simp only [show 162 + 1 = 163 by rfl, update, sp163]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp164 : spread 164 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a164 : acc 164 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 164 = 163 + 1 by rfl, acc_succ, a163]
  simp only [show 163 + 1 = 164 by rfl, update, sp164]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp165 : spread 165 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a165 : acc 165 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 165 = 164 + 1 by rfl, acc_succ, a164]
  simp only [show 164 + 1 = 165 by rfl, update, sp165]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp166 : spread 166 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a166 : acc 166 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 166 = 165 + 1 by rfl, acc_succ, a165]
  simp only [show 165 + 1 = 166 by rfl, update, sp166]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp167 : spread 167 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a167 : acc 167 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 167 = 166 + 1 by rfl, acc_succ, a166]
  simp only [show 166 + 1 = 167 by rfl, update, sp167]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp168 : spread 168 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a168 : acc 168 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 168 = 167 + 1 by rfl, acc_succ, a167]
  simp only [show 167 + 1 = 168 by rfl, update, sp168]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp169 : spread 169 = some 9 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a169 : acc 169 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 169 = 168 + 1 by rfl, acc_succ, a168]
  simp only [show 168 + 1 = 169 by rfl, update, sp169]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp170 : spread 170 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a170 : acc 170 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 170 = 169 + 1 by rfl, acc_succ, a169]
  simp only [show 169 + 1 = 170 by rfl, update, sp170]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp171 : spread 171 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a171 : acc 171 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 171 = 170 + 1 by rfl, acc_succ, a170]
  simp only [show 170 + 1 = 171 by rfl, update, sp171]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp172 : spread 172 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a172 : acc 172 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 172 = 171 + 1 by rfl, acc_succ, a171]
  simp only [show 171 + 1 = 172 by rfl, update, sp172]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp173 : spread 173 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a173 : acc 173 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 173 = 172 + 1 by rfl, acc_succ, a172]
  simp only [show 172 + 1 = 173 by rfl, update, sp173]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp174 : spread 174 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a174 : acc 174 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 174 = 173 + 1 by rfl, acc_succ, a173]
  simp only [show 173 + 1 = 174 by rfl, update, sp174]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp175 : spread 175 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a175 : acc 175 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 175 = 174 + 1 by rfl, acc_succ, a174]
  simp only [show 174 + 1 = 175 by rfl, update, sp175]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp176 : spread 176 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a176 : acc 176 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 176 = 175 + 1 by rfl, acc_succ, a175]
  simp only [show 175 + 1 = 176 by rfl, update, sp176]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp177 : spread 177 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a177 : acc 177 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 177 = 176 + 1 by rfl, acc_succ, a176]
  simp only [show 176 + 1 = 177 by rfl, update, sp177]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp178 : spread 178 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a178 : acc 178 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 178 = 177 + 1 by rfl, acc_succ, a177]
  simp only [show 177 + 1 = 178 by rfl, update, sp178]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp179 : spread 179 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a179 : acc 179 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 179 = 178 + 1 by rfl, acc_succ, a178]
  simp only [show 178 + 1 = 179 by rfl, update, sp179]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp180 : spread 180 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a180 : acc 180 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 180 = 179 + 1 by rfl, acc_succ, a179]
  simp only [show 179 + 1 = 180 by rfl, update, sp180]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp181 : spread 181 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a181 : acc 181 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 181 = 180 + 1 by rfl, acc_succ, a180]
  simp only [show 180 + 1 = 181 by rfl, update, sp181]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp182 : spread 182 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a182 : acc 182 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 182 = 181 + 1 by rfl, acc_succ, a181]
  simp only [show 181 + 1 = 182 by rfl, update, sp182]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp183 : spread 183 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a183 : acc 183 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 183 = 182 + 1 by rfl, acc_succ, a182]
  simp only [show 182 + 1 = 183 by rfl, update, sp183]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp184 : spread 184 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a184 : acc 184 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 184 = 183 + 1 by rfl, acc_succ, a183]
  simp only [show 183 + 1 = 184 by rfl, update, sp184]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp185 : spread 185 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a185 : acc 185 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 185 = 184 + 1 by rfl, acc_succ, a184]
  simp only [show 184 + 1 = 185 by rfl, update, sp185]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp186 : spread 186 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a186 : acc 186 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 186 = 185 + 1 by rfl, acc_succ, a185]
  simp only [show 185 + 1 = 186 by rfl, update, sp186]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp187 : spread 187 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a187 : acc 187 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 187 = 186 + 1 by rfl, acc_succ, a186]
  simp only [show 186 + 1 = 187 by rfl, update, sp187]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp188 : spread 188 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a188 : acc 188 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 188 = 187 + 1 by rfl, acc_succ, a187]
  simp only [show 187 + 1 = 188 by rfl, update, sp188]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp189 : spread 189 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a189 : acc 189 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 189 = 188 + 1 by rfl, acc_succ, a188]
  simp only [show 188 + 1 = 189 by rfl, update, sp189]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp190 : spread 190 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a190 : acc 190 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 190 = 189 + 1 by rfl, acc_succ, a189]
  simp only [show 189 + 1 = 190 by rfl, update, sp190]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp191 : spread 191 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a191 : acc 191 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 191 = 190 + 1 by rfl, acc_succ, a190]
  simp only [show 190 + 1 = 191 by rfl, update, sp191]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp192 : spread 192 = some 0 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a192 : acc 192 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 192 = 191 + 1 by rfl, acc_succ, a191]
  simp only [show 191 + 1 = 192 by rfl, update, sp192]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp193 : spread 193 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a193 : acc 193 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 193 = 192 + 1 by rfl, acc_succ, a192]
  simp only [show 192 + 1 = 193 by rfl, update, sp193]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp194 : spread 194 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a194 : acc 194 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 194 = 193 + 1 by rfl, acc_succ, a193]
  simp only [show 193 + 1 = 194 by rfl, update, sp194]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp195 : spread 195 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a195 : acc 195 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 195 = 194 + 1 by rfl, acc_succ, a194]
  simp only [show 194 + 1 = 195 by rfl, update, sp195]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp196 : spread 196 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a196 : acc 196 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 196 = 195 + 1 by rfl, acc_succ, a195]
  simp only [show 195 + 1 = 196 by rfl, update, sp196]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp197 : spread 197 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a197 : acc 197 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 197 = 196 + 1 by rfl, acc_succ, a196]
  simp only [show 196 + 1 = 197 by rfl, update, sp197]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp198 : spread 198 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a198 : acc 198 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 198 = 197 + 1 by rfl, acc_succ, a197]
  simp only [show 197 + 1 = 198 by rfl, update, sp198]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp199 : spread 199 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a199 : acc 199 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 199 = 198 + 1 by rfl, acc_succ, a198]
  simp only [show 198 + 1 = 199 by rfl, update, sp199]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp200 : spread 200 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a200 : acc 200 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 200 = 199 + 1 by rfl, acc_succ, a199]
  simp only [show 199 + 1 = 200 by rfl, update, sp200]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp201 : spread 201 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a201 : acc 201 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 201 = 200 + 1 by rfl, acc_succ, a200]
  simp only [show 200 + 1 = 201 by rfl, update, sp201]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp202 : spread 202 = some 9 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a202 : acc 202 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 202 = 201 + 1 by rfl, acc_succ, a201]
  simp only [show 201 + 1 = 202 by rfl, update, sp202]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp203 : spread 203 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a203 : acc 203 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 203 = 202 + 1 by rfl, acc_succ, a202]
  simp only [show 202 + 1 = 203 by rfl, update, sp203]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp204 : spread 204 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a204 : acc 204 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 204 = 203 + 1 by rfl, acc_succ, a203]
  simp only [show 203 + 1 = 204 by rfl, update, sp204]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp205 : spread 205 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a205 : acc 205 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 205 = 204 + 1 by rfl, acc_succ, a204]
  simp only [show 204 + 1 = 205 by rfl, update, sp205]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp206 : spread 206 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a206 : acc 206 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 206 = 205 + 1 by rfl, acc_succ, a205]
  simp only [show 205 + 1 = 206 by rfl, update, sp206]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp207 : spread 207 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a207 : acc 207 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 207 = 206 + 1 by rfl, acc_succ, a206]
  simp only [show 206 + 1 = 207 by rfl, update, sp207]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp208 : spread 208 = some 12 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a208 : acc 208 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 208 = 207 + 1 by rfl, acc_succ, a207]
  simp only [show 207 + 1 = 208 by rfl, update, sp208]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp209 : spread 209 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a209 : acc 209 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 209 = 208 + 1 by rfl, acc_succ, a208]
  simp only [show 208 + 1 = 209 by rfl, update, sp209]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp210 : spread 210 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a210 : acc 210 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 210 = 209 + 1 by rfl, acc_succ, a209]
  simp only [show 209 + 1 = 210 by rfl, update, sp210]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp211 : spread 211 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a211 : acc 211 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 211 = 210 + 1 by rfl, acc_succ, a210]
  simp only [show 210 + 1 = 211 by rfl, update, sp211]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp212 : spread 212 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a212 : acc 212 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 212 = 211 + 1 by rfl, acc_succ, a211]
  simp only [show 211 + 1 = 212 by rfl, update, sp212]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp213 : spread 213 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a213 : acc 213 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 213 = 212 + 1 by rfl, acc_succ, a212]
  simp only [show 212 + 1 = 213 by rfl, update, sp213]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp214 : spread 214 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a214 : acc 214 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 214 = 213 + 1 by rfl, acc_succ, a213]
  simp only [show 213 + 1 = 214 by rfl, update, sp214]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp215 : spread 215 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a215 : acc 215 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 215 = 214 + 1 by rfl, acc_succ, a214]
  simp only [show 214 + 1 = 215 by rfl, update, sp215]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp216 : spread 216 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a216 : acc 216 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 216 = 215 + 1 by rfl, acc_succ, a215]
  simp only [show 215 + 1 = 216 by rfl, update, sp216]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp217 : spread 217 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a217 : acc 217 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 217 = 216 + 1 by rfl, acc_succ, a216]
  simp only [show 216 + 1 = 217 by rfl, update, sp217]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp218 : spread 218 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a218 : acc 218 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 218 = 217 + 1 by rfl, acc_succ, a217]
  simp only [show 217 + 1 = 218 by rfl, update, sp218]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp219 : spread 219 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a219 : acc 219 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 219 = 218 + 1 by rfl, acc_succ, a218]
  simp only [show 218 + 1 = 219 by rfl, update, sp219]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp220 : spread 220 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a220 : acc 220 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 220 = 219 + 1 by rfl, acc_succ, a219]
  simp only [show 219 + 1 = 220 by rfl, update, sp220]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp221 : spread 221 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a221 : acc 221 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 221 = 220 + 1 by rfl, acc_succ, a220]
  simp only [show 220 + 1 = 221 by rfl, update, sp221]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp222 : spread 222 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a222 : acc 222 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 222 = 221 + 1 by rfl, acc_succ, a221]
  simp only [show 221 + 1 = 222 by rfl, update, sp222]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp223 : spread 223 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a223 : acc 223 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 223 = 222 + 1 by rfl, acc_succ, a222]
  simp only [show 222 + 1 = 223 by rfl, update, sp223]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp224 : spread 224 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a224 : acc 224 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 224 = 223 + 1 by rfl, acc_succ, a223]
  simp only [show 223 + 1 = 224 by rfl, update, sp224]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp225 : spread 225 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a225 : acc 225 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 225 = 224 + 1 by rfl, acc_succ, a224]
  simp only [show 224 + 1 = 225 by rfl, update, sp225]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp226 : spread 226 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a226 : acc 226 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 226 = 225 + 1 by rfl, acc_succ, a225]
  simp only [show 225 + 1 = 226 by rfl, update, sp226]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp227 : spread 227 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a227 : acc 227 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 227 = 226 + 1 by rfl, acc_succ, a226]
  simp only [show 226 + 1 = 227 by rfl, update, sp227]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp228 : spread 228 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a228 : acc 228 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 228 = 227 + 1 by rfl, acc_succ, a227]
  simp only [show 227 + 1 = 228 by rfl, update, sp228]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp229 : spread 229 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a229 : acc 229 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 229 = 228 + 1 by rfl, acc_succ, a228]
  simp only [show 228 + 1 = 229 by rfl, update, sp229]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp230 : spread 230 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a230 : acc 230 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 230 = 229 + 1 by rfl, acc_succ, a229]
  simp only [show 229 + 1 = 230 by rfl, update, sp230]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp231 : spread 231 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a231 : acc 231 = (12,#[1,4,10,16,37,58,64,130,148]) := by
  rw [show 231 = 230 + 1 by rfl, acc_succ, a230]
  simp only [show 230 + 1 = 231 by rfl, update, sp231]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp232 : spread 232 = some 14 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a232 : acc 232 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 232 = 231 + 1 by rfl, acc_succ, a231]
  simp only [show 231 + 1 = 232 by rfl, update, sp232]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp233 : spread 233 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a233 : acc 233 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 233 = 232 + 1 by rfl, acc_succ, a232]
  simp only [show 232 + 1 = 233 by rfl, update, sp233]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp234 : spread 234 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a234 : acc 234 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 234 = 233 + 1 by rfl, acc_succ, a233]
  simp only [show 233 + 1 = 234 by rfl, update, sp234]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp235 : spread 235 = some 14 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a235 : acc 235 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 235 = 234 + 1 by rfl, acc_succ, a234]
  simp only [show 234 + 1 = 235 by rfl, update, sp235]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp236 : spread 236 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a236 : acc 236 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 236 = 235 + 1 by rfl, acc_succ, a235]
  simp only [show 235 + 1 = 236 by rfl, update, sp236]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp237 : spread 237 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a237 : acc 237 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 237 = 236 + 1 by rfl, acc_succ, a236]
  simp only [show 236 + 1 = 237 by rfl, update, sp237]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp238 : spread 238 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a238 : acc 238 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 238 = 237 + 1 by rfl, acc_succ, a237]
  simp only [show 237 + 1 = 238 by rfl, update, sp238]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp239 : spread 239 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a239 : acc 239 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 239 = 238 + 1 by rfl, acc_succ, a238]
  simp only [show 238 + 1 = 239 by rfl, update, sp239]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp240 : spread 240 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a240 : acc 240 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 240 = 239 + 1 by rfl, acc_succ, a239]
  simp only [show 239 + 1 = 240 by rfl, update, sp240]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp241 : spread 241 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a241 : acc 241 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 241 = 240 + 1 by rfl, acc_succ, a240]
  simp only [show 240 + 1 = 241 by rfl, update, sp241]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp242 : spread 242 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a242 : acc 242 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 242 = 241 + 1 by rfl, acc_succ, a241]
  simp only [show 241 + 1 = 242 by rfl, update, sp242]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp243 : spread 243 = some 0 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a243 : acc 243 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 243 = 242 + 1 by rfl, acc_succ, a242]
  simp only [show 242 + 1 = 243 by rfl, update, sp243]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp244 : spread 244 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a244 : acc 244 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 244 = 243 + 1 by rfl, acc_succ, a243]
  simp only [show 243 + 1 = 244 by rfl, update, sp244]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp245 : spread 245 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a245 : acc 245 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 245 = 244 + 1 by rfl, acc_succ, a244]
  simp only [show 244 + 1 = 245 by rfl, update, sp245]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp246 : spread 246 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a246 : acc 246 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 246 = 245 + 1 by rfl, acc_succ, a245]
  simp only [show 245 + 1 = 246 by rfl, update, sp246]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp247 : spread 247 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a247 : acc 247 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 247 = 246 + 1 by rfl, acc_succ, a246]
  simp only [show 246 + 1 = 247 by rfl, update, sp247]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp248 : spread 248 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a248 : acc 248 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 248 = 247 + 1 by rfl, acc_succ, a247]
  simp only [show 247 + 1 = 248 by rfl, update, sp248]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp249 : spread 249 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a249 : acc 249 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 249 = 248 + 1 by rfl, acc_succ, a248]
  simp only [show 248 + 1 = 249 by rfl, update, sp249]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp250 : spread 250 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a250 : acc 250 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 250 = 249 + 1 by rfl, acc_succ, a249]
  simp only [show 249 + 1 = 250 by rfl, update, sp250]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp251 : spread 251 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a251 : acc 251 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 251 = 250 + 1 by rfl, acc_succ, a250]
  simp only [show 250 + 1 = 251 by rfl, update, sp251]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp252 : spread 252 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a252 : acc 252 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 252 = 251 + 1 by rfl, acc_succ, a251]
  simp only [show 251 + 1 = 252 by rfl, update, sp252]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp253 : spread 253 = some 9 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a253 : acc 253 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 253 = 252 + 1 by rfl, acc_succ, a252]
  simp only [show 252 + 1 = 253 by rfl, update, sp253]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp254 : spread 254 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a254 : acc 254 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 254 = 253 + 1 by rfl, acc_succ, a253]
  simp only [show 253 + 1 = 254 by rfl, update, sp254]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp255 : spread 255 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a255 : acc 255 = (14,#[1,4,10,16,37,58,64,130,148,232]) := by
  rw [show 255 = 254 + 1 by rfl, acc_succ, a254]
  simp only [show 254 + 1 = 255 by rfl, update, sp255]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp256 : spread 256 = some 16 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a256 : acc 256 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 256 = 255 + 1 by rfl, acc_succ, a255]
  simp only [show 255 + 1 = 256 by rfl, update, sp256]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp257 : spread 257 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a257 : acc 257 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 257 = 256 + 1 by rfl, acc_succ, a256]
  simp only [show 256 + 1 = 257 by rfl, update, sp257]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp258 : spread 258 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a258 : acc 258 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 258 = 257 + 1 by rfl, acc_succ, a257]
  simp only [show 257 + 1 = 258 by rfl, update, sp258]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp259 : spread 259 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a259 : acc 259 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 259 = 258 + 1 by rfl, acc_succ, a258]
  simp only [show 258 + 1 = 259 by rfl, update, sp259]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp260 : spread 260 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a260 : acc 260 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 260 = 259 + 1 by rfl, acc_succ, a259]
  simp only [show 259 + 1 = 260 by rfl, update, sp260]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp261 : spread 261 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a261 : acc 261 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 261 = 260 + 1 by rfl, acc_succ, a260]
  simp only [show 260 + 1 = 261 by rfl, update, sp261]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp262 : spread 262 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a262 : acc 262 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 262 = 261 + 1 by rfl, acc_succ, a261]
  simp only [show 261 + 1 = 262 by rfl, update, sp262]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp263 : spread 263 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a263 : acc 263 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 263 = 262 + 1 by rfl, acc_succ, a262]
  simp only [show 262 + 1 = 263 by rfl, update, sp263]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp264 : spread 264 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a264 : acc 264 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 264 = 263 + 1 by rfl, acc_succ, a263]
  simp only [show 263 + 1 = 264 by rfl, update, sp264]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp265 : spread 265 = some 12 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a265 : acc 265 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 265 = 264 + 1 by rfl, acc_succ, a264]
  simp only [show 264 + 1 = 265 by rfl, update, sp265]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp266 : spread 266 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a266 : acc 266 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 266 = 265 + 1 by rfl, acc_succ, a265]
  simp only [show 265 + 1 = 266 by rfl, update, sp266]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp267 : spread 267 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a267 : acc 267 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 267 = 266 + 1 by rfl, acc_succ, a266]
  simp only [show 266 + 1 = 267 by rfl, update, sp267]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp268 : spread 268 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a268 : acc 268 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 268 = 267 + 1 by rfl, acc_succ, a267]
  simp only [show 267 + 1 = 268 by rfl, update, sp268]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp269 : spread 269 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a269 : acc 269 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 269 = 268 + 1 by rfl, acc_succ, a268]
  simp only [show 268 + 1 = 269 by rfl, update, sp269]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp270 : spread 270 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a270 : acc 270 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 270 = 269 + 1 by rfl, acc_succ, a269]
  simp only [show 269 + 1 = 270 by rfl, update, sp270]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp271 : spread 271 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a271 : acc 271 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 271 = 270 + 1 by rfl, acc_succ, a270]
  simp only [show 270 + 1 = 271 by rfl, update, sp271]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp272 : spread 272 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a272 : acc 272 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 272 = 271 + 1 by rfl, acc_succ, a271]
  simp only [show 271 + 1 = 272 by rfl, update, sp272]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp273 : spread 273 = some 11 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a273 : acc 273 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 273 = 272 + 1 by rfl, acc_succ, a272]
  simp only [show 272 + 1 = 273 by rfl, update, sp273]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp274 : spread 274 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a274 : acc 274 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 274 = 273 + 1 by rfl, acc_succ, a273]
  simp only [show 273 + 1 = 274 by rfl, update, sp274]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp275 : spread 275 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a275 : acc 275 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 275 = 274 + 1 by rfl, acc_succ, a274]
  simp only [show 274 + 1 = 275 by rfl, update, sp275]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp276 : spread 276 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a276 : acc 276 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 276 = 275 + 1 by rfl, acc_succ, a275]
  simp only [show 275 + 1 = 276 by rfl, update, sp276]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp277 : spread 277 = some 11 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a277 : acc 277 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 277 = 276 + 1 by rfl, acc_succ, a276]
  simp only [show 276 + 1 = 277 by rfl, update, sp277]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp278 : spread 278 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a278 : acc 278 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 278 = 277 + 1 by rfl, acc_succ, a277]
  simp only [show 277 + 1 = 278 by rfl, update, sp278]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp279 : spread 279 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a279 : acc 279 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 279 = 278 + 1 by rfl, acc_succ, a278]
  simp only [show 278 + 1 = 279 by rfl, update, sp279]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp280 : spread 280 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a280 : acc 280 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 280 = 279 + 1 by rfl, acc_succ, a279]
  simp only [show 279 + 1 = 280 by rfl, update, sp280]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp281 : spread 281 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a281 : acc 281 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 281 = 280 + 1 by rfl, acc_succ, a280]
  simp only [show 280 + 1 = 281 by rfl, update, sp281]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp282 : spread 282 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a282 : acc 282 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 282 = 281 + 1 by rfl, acc_succ, a281]
  simp only [show 281 + 1 = 282 by rfl, update, sp282]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp283 : spread 283 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a283 : acc 283 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 283 = 282 + 1 by rfl, acc_succ, a282]
  simp only [show 282 + 1 = 283 by rfl, update, sp283]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp284 : spread 284 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a284 : acc 284 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 284 = 283 + 1 by rfl, acc_succ, a283]
  simp only [show 283 + 1 = 284 by rfl, update, sp284]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp285 : spread 285 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a285 : acc 285 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 285 = 284 + 1 by rfl, acc_succ, a284]
  simp only [show 284 + 1 = 285 by rfl, update, sp285]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp286 : spread 286 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a286 : acc 286 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 286 = 285 + 1 by rfl, acc_succ, a285]
  simp only [show 285 + 1 = 286 by rfl, update, sp286]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp287 : spread 287 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a287 : acc 287 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 287 = 286 + 1 by rfl, acc_succ, a286]
  simp only [show 286 + 1 = 287 by rfl, update, sp287]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp288 : spread 288 = some 12 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a288 : acc 288 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 288 = 287 + 1 by rfl, acc_succ, a287]
  simp only [show 287 + 1 = 288 by rfl, update, sp288]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp289 : spread 289 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a289 : acc 289 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 289 = 288 + 1 by rfl, acc_succ, a288]
  simp only [show 288 + 1 = 289 by rfl, update, sp289]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp290 : spread 290 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a290 : acc 290 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 290 = 289 + 1 by rfl, acc_succ, a289]
  simp only [show 289 + 1 = 290 by rfl, update, sp290]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp291 : spread 291 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a291 : acc 291 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 291 = 290 + 1 by rfl, acc_succ, a290]
  simp only [show 290 + 1 = 291 by rfl, update, sp291]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp292 : spread 292 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a292 : acc 292 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 292 = 291 + 1 by rfl, acc_succ, a291]
  simp only [show 291 + 1 = 292 by rfl, update, sp292]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp293 : spread 293 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a293 : acc 293 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 293 = 292 + 1 by rfl, acc_succ, a292]
  simp only [show 292 + 1 = 293 by rfl, update, sp293]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp294 : spread 294 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a294 : acc 294 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 294 = 293 + 1 by rfl, acc_succ, a293]
  simp only [show 293 + 1 = 294 by rfl, update, sp294]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp295 : spread 295 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a295 : acc 295 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 295 = 294 + 1 by rfl, acc_succ, a294]
  simp only [show 294 + 1 = 295 by rfl, update, sp295]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp296 : spread 296 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a296 : acc 296 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 296 = 295 + 1 by rfl, acc_succ, a295]
  simp only [show 295 + 1 = 296 by rfl, update, sp296]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp297 : spread 297 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a297 : acc 297 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 297 = 296 + 1 by rfl, acc_succ, a296]
  simp only [show 296 + 1 = 297 by rfl, update, sp297]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp298 : spread 298 = some 12 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a298 : acc 298 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 298 = 297 + 1 by rfl, acc_succ, a297]
  simp only [show 297 + 1 = 298 by rfl, update, sp298]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp299 : spread 299 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a299 : acc 299 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 299 = 298 + 1 by rfl, acc_succ, a298]
  simp only [show 298 + 1 = 299 by rfl, update, sp299]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp300 : spread 300 = some 0 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a300 : acc 300 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 300 = 299 + 1 by rfl, acc_succ, a299]
  simp only [show 299 + 1 = 300 by rfl, update, sp300]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp301 : spread 301 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a301 : acc 301 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 301 = 300 + 1 by rfl, acc_succ, a300]
  simp only [show 300 + 1 = 301 by rfl, update, sp301]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp302 : spread 302 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a302 : acc 302 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 302 = 301 + 1 by rfl, acc_succ, a301]
  simp only [show 301 + 1 = 302 by rfl, update, sp302]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp303 : spread 303 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a303 : acc 303 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 303 = 302 + 1 by rfl, acc_succ, a302]
  simp only [show 302 + 1 = 303 by rfl, update, sp303]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp304 : spread 304 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a304 : acc 304 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 304 = 303 + 1 by rfl, acc_succ, a303]
  simp only [show 303 + 1 = 304 by rfl, update, sp304]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp305 : spread 305 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a305 : acc 305 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 305 = 304 + 1 by rfl, acc_succ, a304]
  simp only [show 304 + 1 = 305 by rfl, update, sp305]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp306 : spread 306 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a306 : acc 306 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 306 = 305 + 1 by rfl, acc_succ, a305]
  simp only [show 305 + 1 = 306 by rfl, update, sp306]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp307 : spread 307 = some 14 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a307 : acc 307 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 307 = 306 + 1 by rfl, acc_succ, a306]
  simp only [show 306 + 1 = 307 by rfl, update, sp307]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp308 : spread 308 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a308 : acc 308 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 308 = 307 + 1 by rfl, acc_succ, a307]
  simp only [show 307 + 1 = 308 by rfl, update, sp308]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp309 : spread 309 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a309 : acc 309 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 309 = 308 + 1 by rfl, acc_succ, a308]
  simp only [show 308 + 1 = 309 by rfl, update, sp309]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp310 : spread 310 = some 9 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a310 : acc 310 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 310 = 309 + 1 by rfl, acc_succ, a309]
  simp only [show 309 + 1 = 310 by rfl, update, sp310]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp311 : spread 311 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a311 : acc 311 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 311 = 310 + 1 by rfl, acc_succ, a310]
  simp only [show 310 + 1 = 311 by rfl, update, sp311]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp312 : spread 312 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a312 : acc 312 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 312 = 311 + 1 by rfl, acc_succ, a311]
  simp only [show 311 + 1 = 312 by rfl, update, sp312]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp313 : spread 313 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a313 : acc 313 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 313 = 312 + 1 by rfl, acc_succ, a312]
  simp only [show 312 + 1 = 313 by rfl, update, sp313]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp314 : spread 314 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a314 : acc 314 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 314 = 313 + 1 by rfl, acc_succ, a313]
  simp only [show 313 + 1 = 314 by rfl, update, sp314]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp315 : spread 315 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a315 : acc 315 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 315 = 314 + 1 by rfl, acc_succ, a314]
  simp only [show 314 + 1 = 315 by rfl, update, sp315]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp316 : spread 316 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a316 : acc 316 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 316 = 315 + 1 by rfl, acc_succ, a315]
  simp only [show 315 + 1 = 316 by rfl, update, sp316]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp317 : spread 317 = some 11 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a317 : acc 317 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 317 = 316 + 1 by rfl, acc_succ, a316]
  simp only [show 316 + 1 = 317 by rfl, update, sp317]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp318 : spread 318 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a318 : acc 318 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 318 = 317 + 1 by rfl, acc_succ, a317]
  simp only [show 317 + 1 = 318 by rfl, update, sp318]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp319 : spread 319 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a319 : acc 319 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 319 = 318 + 1 by rfl, acc_succ, a318]
  simp only [show 318 + 1 = 319 by rfl, update, sp319]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp320 : spread 320 = some 16 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a320 : acc 320 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 320 = 319 + 1 by rfl, acc_succ, a319]
  simp only [show 319 + 1 = 320 by rfl, update, sp320]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp321 : spread 321 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a321 : acc 321 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 321 = 320 + 1 by rfl, acc_succ, a320]
  simp only [show 320 + 1 = 321 by rfl, update, sp321]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp322 : spread 322 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a322 : acc 322 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 322 = 321 + 1 by rfl, acc_succ, a321]
  simp only [show 321 + 1 = 322 by rfl, update, sp322]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp323 : spread 323 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a323 : acc 323 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 323 = 322 + 1 by rfl, acc_succ, a322]
  simp only [show 322 + 1 = 323 by rfl, update, sp323]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp324 : spread 324 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a324 : acc 324 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 324 = 323 + 1 by rfl, acc_succ, a323]
  simp only [show 323 + 1 = 324 by rfl, update, sp324]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp325 : spread 325 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a325 : acc 325 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 325 = 324 + 1 by rfl, acc_succ, a324]
  simp only [show 324 + 1 = 325 by rfl, update, sp325]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp326 : spread 326 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a326 : acc 326 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 326 = 325 + 1 by rfl, acc_succ, a325]
  simp only [show 325 + 1 = 326 by rfl, update, sp326]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp327 : spread 327 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a327 : acc 327 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 327 = 326 + 1 by rfl, acc_succ, a326]
  simp only [show 326 + 1 = 327 by rfl, update, sp327]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp328 : spread 328 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a328 : acc 328 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 328 = 327 + 1 by rfl, acc_succ, a327]
  simp only [show 327 + 1 = 328 by rfl, update, sp328]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp329 : spread 329 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a329 : acc 329 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 329 = 328 + 1 by rfl, acc_succ, a328]
  simp only [show 328 + 1 = 329 by rfl, update, sp329]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp330 : spread 330 = some 11 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a330 : acc 330 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 330 = 329 + 1 by rfl, acc_succ, a329]
  simp only [show 329 + 1 = 330 by rfl, update, sp330]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp331 : spread 331 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a331 : acc 331 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 331 = 330 + 1 by rfl, acc_succ, a330]
  simp only [show 330 + 1 = 331 by rfl, update, sp331]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp332 : spread 332 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a332 : acc 332 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 332 = 331 + 1 by rfl, acc_succ, a331]
  simp only [show 331 + 1 = 332 by rfl, update, sp332]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp333 : spread 333 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a333 : acc 333 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 333 = 332 + 1 by rfl, acc_succ, a332]
  simp only [show 332 + 1 = 333 by rfl, update, sp333]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp334 : spread 334 = some 12 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a334 : acc 334 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 334 = 333 + 1 by rfl, acc_succ, a333]
  simp only [show 333 + 1 = 334 by rfl, update, sp334]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp335 : spread 335 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a335 : acc 335 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 335 = 334 + 1 by rfl, acc_succ, a334]
  simp only [show 334 + 1 = 335 by rfl, update, sp335]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp336 : spread 336 = some 12 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a336 : acc 336 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 336 = 335 + 1 by rfl, acc_succ, a335]
  simp only [show 335 + 1 = 336 by rfl, update, sp336]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp337 : spread 337 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a337 : acc 337 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 337 = 336 + 1 by rfl, acc_succ, a336]
  simp only [show 336 + 1 = 337 by rfl, update, sp337]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp338 : spread 338 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a338 : acc 338 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 338 = 337 + 1 by rfl, acc_succ, a337]
  simp only [show 337 + 1 = 338 by rfl, update, sp338]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp339 : spread 339 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a339 : acc 339 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 339 = 338 + 1 by rfl, acc_succ, a338]
  simp only [show 338 + 1 = 339 by rfl, update, sp339]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp340 : spread 340 = some 14 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a340 : acc 340 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 340 = 339 + 1 by rfl, acc_succ, a339]
  simp only [show 339 + 1 = 340 by rfl, update, sp340]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp341 : spread 341 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a341 : acc 341 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 341 = 340 + 1 by rfl, acc_succ, a340]
  simp only [show 340 + 1 = 341 by rfl, update, sp341]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp342 : spread 342 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a342 : acc 342 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 342 = 341 + 1 by rfl, acc_succ, a341]
  simp only [show 341 + 1 = 342 by rfl, update, sp342]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp343 : spread 343 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a343 : acc 343 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 343 = 342 + 1 by rfl, acc_succ, a342]
  simp only [show 342 + 1 = 343 by rfl, update, sp343]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp344 : spread 344 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a344 : acc 344 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 344 = 343 + 1 by rfl, acc_succ, a343]
  simp only [show 343 + 1 = 344 by rfl, update, sp344]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp345 : spread 345 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a345 : acc 345 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 345 = 344 + 1 by rfl, acc_succ, a344]
  simp only [show 344 + 1 = 345 by rfl, update, sp345]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp346 : spread 346 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a346 : acc 346 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 346 = 345 + 1 by rfl, acc_succ, a345]
  simp only [show 345 + 1 = 346 by rfl, update, sp346]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp347 : spread 347 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a347 : acc 347 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 347 = 346 + 1 by rfl, acc_succ, a346]
  simp only [show 346 + 1 = 347 by rfl, update, sp347]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp348 : spread 348 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a348 : acc 348 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 348 = 347 + 1 by rfl, acc_succ, a347]
  simp only [show 347 + 1 = 348 by rfl, update, sp348]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp349 : spread 349 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a349 : acc 349 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 349 = 348 + 1 by rfl, acc_succ, a348]
  simp only [show 348 + 1 = 349 by rfl, update, sp349]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp350 : spread 350 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a350 : acc 350 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 350 = 349 + 1 by rfl, acc_succ, a349]
  simp only [show 349 + 1 = 350 by rfl, update, sp350]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp351 : spread 351 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a351 : acc 351 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 351 = 350 + 1 by rfl, acc_succ, a350]
  simp only [show 350 + 1 = 351 by rfl, update, sp351]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp352 : spread 352 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a352 : acc 352 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 352 = 351 + 1 by rfl, acc_succ, a351]
  simp only [show 351 + 1 = 352 by rfl, update, sp352]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp353 : spread 353 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a353 : acc 353 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 353 = 352 + 1 by rfl, acc_succ, a352]
  simp only [show 352 + 1 = 353 by rfl, update, sp353]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp354 : spread 354 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a354 : acc 354 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 354 = 353 + 1 by rfl, acc_succ, a353]
  simp only [show 353 + 1 = 354 by rfl, update, sp354]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp355 : spread 355 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a355 : acc 355 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 355 = 354 + 1 by rfl, acc_succ, a354]
  simp only [show 354 + 1 = 355 by rfl, update, sp355]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp356 : spread 356 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a356 : acc 356 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 356 = 355 + 1 by rfl, acc_succ, a355]
  simp only [show 355 + 1 = 356 by rfl, update, sp356]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp357 : spread 357 = some 15 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a357 : acc 357 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 357 = 356 + 1 by rfl, acc_succ, a356]
  simp only [show 356 + 1 = 357 by rfl, update, sp357]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp358 : spread 358 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a358 : acc 358 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 358 = 357 + 1 by rfl, acc_succ, a357]
  simp only [show 357 + 1 = 358 by rfl, update, sp358]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp359 : spread 359 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a359 : acc 359 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 359 = 358 + 1 by rfl, acc_succ, a358]
  simp only [show 358 + 1 = 359 by rfl, update, sp359]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp360 : spread 360 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a360 : acc 360 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 360 = 359 + 1 by rfl, acc_succ, a359]
  simp only [show 359 + 1 = 360 by rfl, update, sp360]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp361 : spread 361 = some 9 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a361 : acc 361 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 361 = 360 + 1 by rfl, acc_succ, a360]
  simp only [show 360 + 1 = 361 by rfl, update, sp361]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp362 : spread 362 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a362 : acc 362 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 362 = 361 + 1 by rfl, acc_succ, a361]
  simp only [show 361 + 1 = 362 by rfl, update, sp362]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp363 : spread 363 = some 0 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a363 : acc 363 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 363 = 362 + 1 by rfl, acc_succ, a362]
  simp only [show 362 + 1 = 363 by rfl, update, sp363]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp364 : spread 364 = some 16 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a364 : acc 364 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 364 = 363 + 1 by rfl, acc_succ, a363]
  simp only [show 363 + 1 = 364 by rfl, update, sp364]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp365 : spread 365 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a365 : acc 365 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 365 = 364 + 1 by rfl, acc_succ, a364]
  simp only [show 364 + 1 = 365 by rfl, update, sp365]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp366 : spread 366 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a366 : acc 366 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 366 = 365 + 1 by rfl, acc_succ, a365]
  simp only [show 365 + 1 = 366 by rfl, update, sp366]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp367 : spread 367 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a367 : acc 367 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 367 = 366 + 1 by rfl, acc_succ, a366]
  simp only [show 366 + 1 = 367 by rfl, update, sp367]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp368 : spread 368 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a368 : acc 368 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 368 = 367 + 1 by rfl, acc_succ, a367]
  simp only [show 367 + 1 = 368 by rfl, update, sp368]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp369 : spread 369 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a369 : acc 369 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 369 = 368 + 1 by rfl, acc_succ, a368]
  simp only [show 368 + 1 = 369 by rfl, update, sp369]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp370 : spread 370 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a370 : acc 370 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 370 = 369 + 1 by rfl, acc_succ, a369]
  simp only [show 369 + 1 = 370 by rfl, update, sp370]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp371 : spread 371 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a371 : acc 371 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 371 = 370 + 1 by rfl, acc_succ, a370]
  simp only [show 370 + 1 = 371 by rfl, update, sp371]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp372 : spread 372 = some 12 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a372 : acc 372 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 372 = 371 + 1 by rfl, acc_succ, a371]
  simp only [show 371 + 1 = 372 by rfl, update, sp372]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp373 : spread 373 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a373 : acc 373 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 373 = 372 + 1 by rfl, acc_succ, a372]
  simp only [show 372 + 1 = 373 by rfl, update, sp373]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp374 : spread 374 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a374 : acc 374 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 374 = 373 + 1 by rfl, acc_succ, a373]
  simp only [show 373 + 1 = 374 by rfl, update, sp374]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp375 : spread 375 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a375 : acc 375 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 375 = 374 + 1 by rfl, acc_succ, a374]
  simp only [show 374 + 1 = 375 by rfl, update, sp375]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp376 : spread 376 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a376 : acc 376 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 376 = 375 + 1 by rfl, acc_succ, a375]
  simp only [show 375 + 1 = 376 by rfl, update, sp376]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp377 : spread 377 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a377 : acc 377 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 377 = 376 + 1 by rfl, acc_succ, a376]
  simp only [show 376 + 1 = 377 by rfl, update, sp377]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp378 : spread 378 = some 12 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a378 : acc 378 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 378 = 377 + 1 by rfl, acc_succ, a377]
  simp only [show 377 + 1 = 378 by rfl, update, sp378]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp379 : spread 379 = some 14 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a379 : acc 379 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 379 = 378 + 1 by rfl, acc_succ, a378]
  simp only [show 378 + 1 = 379 by rfl, update, sp379]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp380 : spread 380 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a380 : acc 380 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 380 = 379 + 1 by rfl, acc_succ, a379]
  simp only [show 379 + 1 = 380 by rfl, update, sp380]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp381 : spread 381 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a381 : acc 381 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 381 = 380 + 1 by rfl, acc_succ, a380]
  simp only [show 380 + 1 = 381 by rfl, update, sp381]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp382 : spread 382 = some 9 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a382 : acc 382 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 382 = 381 + 1 by rfl, acc_succ, a381]
  simp only [show 381 + 1 = 382 by rfl, update, sp382]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp383 : spread 383 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a383 : acc 383 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 383 = 382 + 1 by rfl, acc_succ, a382]
  simp only [show 382 + 1 = 383 by rfl, update, sp383]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp384 : spread 384 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a384 : acc 384 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 384 = 383 + 1 by rfl, acc_succ, a383]
  simp only [show 383 + 1 = 384 by rfl, update, sp384]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp385 : spread 385 = some 11 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a385 : acc 385 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 385 = 384 + 1 by rfl, acc_succ, a384]
  simp only [show 384 + 1 = 385 by rfl, update, sp385]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp386 : spread 386 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a386 : acc 386 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 386 = 385 + 1 by rfl, acc_succ, a385]
  simp only [show 385 + 1 = 386 by rfl, update, sp386]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp387 : spread 387 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a387 : acc 387 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 387 = 386 + 1 by rfl, acc_succ, a386]
  simp only [show 386 + 1 = 387 by rfl, update, sp387]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp388 : spread 388 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a388 : acc 388 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 388 = 387 + 1 by rfl, acc_succ, a387]
  simp only [show 387 + 1 = 388 by rfl, update, sp388]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp389 : spread 389 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a389 : acc 389 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 389 = 388 + 1 by rfl, acc_succ, a388]
  simp only [show 388 + 1 = 389 by rfl, update, sp389]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp390 : spread 390 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a390 : acc 390 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 390 = 389 + 1 by rfl, acc_succ, a389]
  simp only [show 389 + 1 = 390 by rfl, update, sp390]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp391 : spread 391 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a391 : acc 391 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 391 = 390 + 1 by rfl, acc_succ, a390]
  simp only [show 390 + 1 = 391 by rfl, update, sp391]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp392 : spread 392 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a392 : acc 392 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 392 = 391 + 1 by rfl, acc_succ, a391]
  simp only [show 391 + 1 = 392 by rfl, update, sp392]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp393 : spread 393 = some 12 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a393 : acc 393 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 393 = 392 + 1 by rfl, acc_succ, a392]
  simp only [show 392 + 1 = 393 by rfl, update, sp393]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp394 : spread 394 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a394 : acc 394 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 394 = 393 + 1 by rfl, acc_succ, a393]
  simp only [show 393 + 1 = 394 by rfl, update, sp394]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp395 : spread 395 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a395 : acc 395 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 395 = 394 + 1 by rfl, acc_succ, a394]
  simp only [show 394 + 1 = 395 by rfl, update, sp395]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp396 : spread 396 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a396 : acc 396 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 396 = 395 + 1 by rfl, acc_succ, a395]
  simp only [show 395 + 1 = 396 by rfl, update, sp396]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp397 : spread 397 = some 15 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a397 : acc 397 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 397 = 396 + 1 by rfl, acc_succ, a396]
  simp only [show 396 + 1 = 397 by rfl, update, sp397]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp398 : spread 398 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a398 : acc 398 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 398 = 397 + 1 by rfl, acc_succ, a397]
  simp only [show 397 + 1 = 398 by rfl, update, sp398]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp399 : spread 399 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a399 : acc 399 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 399 = 398 + 1 by rfl, acc_succ, a398]
  simp only [show 398 + 1 = 399 by rfl, update, sp399]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp400 : spread 400 = some 16 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a400 : acc 400 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 400 = 399 + 1 by rfl, acc_succ, a399]
  simp only [show 399 + 1 = 400 by rfl, update, sp400]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp401 : spread 401 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a401 : acc 401 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 401 = 400 + 1 by rfl, acc_succ, a400]
  simp only [show 400 + 1 = 401 by rfl, update, sp401]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp402 : spread 402 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a402 : acc 402 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 402 = 401 + 1 by rfl, acc_succ, a401]
  simp only [show 401 + 1 = 402 by rfl, update, sp402]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp403 : spread 403 = some 12 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a403 : acc 403 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 403 = 402 + 1 by rfl, acc_succ, a402]
  simp only [show 402 + 1 = 403 by rfl, update, sp403]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp404 : spread 404 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a404 : acc 404 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 404 = 403 + 1 by rfl, acc_succ, a403]
  simp only [show 403 + 1 = 404 by rfl, update, sp404]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp405 : spread 405 = some 9 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a405 : acc 405 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 405 = 404 + 1 by rfl, acc_succ, a404]
  simp only [show 404 + 1 = 405 by rfl, update, sp405]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp406 : spread 406 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a406 : acc 406 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 406 = 405 + 1 by rfl, acc_succ, a405]
  simp only [show 405 + 1 = 406 by rfl, update, sp406]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp407 : spread 407 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a407 : acc 407 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 407 = 406 + 1 by rfl, acc_succ, a406]
  simp only [show 406 + 1 = 407 by rfl, update, sp407]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp408 : spread 408 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a408 : acc 408 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 408 = 407 + 1 by rfl, acc_succ, a407]
  simp only [show 407 + 1 = 408 by rfl, update, sp408]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp409 : spread 409 = some 1 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a409 : acc 409 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 409 = 408 + 1 by rfl, acc_succ, a408]
  simp only [show 408 + 1 = 409 by rfl, update, sp409]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp410 : spread 410 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a410 : acc 410 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 410 = 409 + 1 by rfl, acc_succ, a409]
  simp only [show 409 + 1 = 410 by rfl, update, sp410]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp411 : spread 411 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a411 : acc 411 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 411 = 410 + 1 by rfl, acc_succ, a410]
  simp only [show 410 + 1 = 411 by rfl, update, sp411]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp412 : spread 412 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a412 : acc 412 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 412 = 411 + 1 by rfl, acc_succ, a411]
  simp only [show 411 + 1 = 412 by rfl, update, sp412]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp413 : spread 413 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a413 : acc 413 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 413 = 412 + 1 by rfl, acc_succ, a412]
  simp only [show 412 + 1 = 413 by rfl, update, sp413]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp414 : spread 414 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a414 : acc 414 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 414 = 413 + 1 by rfl, acc_succ, a413]
  simp only [show 413 + 1 = 414 by rfl, update, sp414]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp415 : spread 415 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a415 : acc 415 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 415 = 414 + 1 by rfl, acc_succ, a414]
  simp only [show 414 + 1 = 415 by rfl, update, sp415]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp416 : spread 416 = some 12 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a416 : acc 416 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 416 = 415 + 1 by rfl, acc_succ, a415]
  simp only [show 415 + 1 = 416 by rfl, update, sp416]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp417 : spread 417 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a417 : acc 417 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 417 = 416 + 1 by rfl, acc_succ, a416]
  simp only [show 416 + 1 = 417 by rfl, update, sp417]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp418 : spread 418 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a418 : acc 418 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 418 = 417 + 1 by rfl, acc_succ, a417]
  simp only [show 417 + 1 = 418 by rfl, update, sp418]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp419 : spread 419 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a419 : acc 419 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 419 = 418 + 1 by rfl, acc_succ, a418]
  simp only [show 418 + 1 = 419 by rfl, update, sp419]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp420 : spread 420 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a420 : acc 420 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 420 = 419 + 1 by rfl, acc_succ, a419]
  simp only [show 419 + 1 = 420 by rfl, update, sp420]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp421 : spread 421 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a421 : acc 421 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 421 = 420 + 1 by rfl, acc_succ, a420]
  simp only [show 420 + 1 = 421 by rfl, update, sp421]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp422 : spread 422 = some 11 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a422 : acc 422 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 422 = 421 + 1 by rfl, acc_succ, a421]
  simp only [show 421 + 1 = 422 by rfl, update, sp422]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp423 : spread 423 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a423 : acc 423 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 423 = 422 + 1 by rfl, acc_succ, a422]
  simp only [show 422 + 1 = 423 by rfl, update, sp423]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp424 : spread 424 = some 12 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a424 : acc 424 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 424 = 423 + 1 by rfl, acc_succ, a423]
  simp only [show 423 + 1 = 424 by rfl, update, sp424]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp425 : spread 425 = some 5 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a425 : acc 425 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 425 = 424 + 1 by rfl, acc_succ, a424]
  simp only [show 424 + 1 = 425 by rfl, update, sp425]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp426 : spread 426 = some 9 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a426 : acc 426 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 426 = 425 + 1 by rfl, acc_succ, a425]
  simp only [show 425 + 1 = 426 by rfl, update, sp426]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp427 : spread 427 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a427 : acc 427 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 427 = 426 + 1 by rfl, acc_succ, a426]
  simp only [show 426 + 1 = 427 by rfl, update, sp427]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp428 : spread 428 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a428 : acc 428 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 428 = 427 + 1 by rfl, acc_succ, a427]
  simp only [show 427 + 1 = 428 by rfl, update, sp428]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp429 : spread 429 = some 6 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a429 : acc 429 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 429 = 428 + 1 by rfl, acc_succ, a428]
  simp only [show 428 + 1 = 429 by rfl, update, sp429]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp430 : spread 430 = some 9 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a430 : acc 430 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 430 = 429 + 1 by rfl, acc_succ, a429]
  simp only [show 429 + 1 = 430 by rfl, update, sp430]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp431 : spread 431 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a431 : acc 431 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 431 = 430 + 1 by rfl, acc_succ, a430]
  simp only [show 430 + 1 = 431 by rfl, update, sp431]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp432 : spread 432 = some 0 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a432 : acc 432 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 432 = 431 + 1 by rfl, acc_succ, a431]
  simp only [show 431 + 1 = 432 by rfl, update, sp432]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp433 : spread 433 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a433 : acc 433 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 433 = 432 + 1 by rfl, acc_succ, a432]
  simp only [show 432 + 1 = 433 by rfl, update, sp433]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp434 : spread 434 = some 2 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a434 : acc 434 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 434 = 433 + 1 by rfl, acc_succ, a433]
  simp only [show 433 + 1 = 434 by rfl, update, sp434]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp435 : spread 435 = some 12 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a435 : acc 435 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 435 = 434 + 1 by rfl, acc_succ, a434]
  simp only [show 434 + 1 = 435 by rfl, update, sp435]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp436 : spread 436 = some 10 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a436 : acc 436 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 436 = 435 + 1 by rfl, acc_succ, a435]
  simp only [show 435 + 1 = 436 by rfl, update, sp436]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp437 : spread 437 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a437 : acc 437 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 437 = 436 + 1 by rfl, acc_succ, a436]
  simp only [show 436 + 1 = 437 by rfl, update, sp437]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp438 : spread 438 = some 3 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a438 : acc 438 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 438 = 437 + 1 by rfl, acc_succ, a437]
  simp only [show 437 + 1 = 438 by rfl, update, sp438]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp439 : spread 439 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a439 : acc 439 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 439 = 438 + 1 by rfl, acc_succ, a438]
  simp only [show 438 + 1 = 439 by rfl, update, sp439]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp440 : spread 440 = some 4 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a440 : acc 440 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 440 = 439 + 1 by rfl, acc_succ, a439]
  simp only [show 439 + 1 = 440 by rfl, update, sp440]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp441 : spread 441 = some 7 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a441 : acc 441 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 441 = 440 + 1 by rfl, acc_succ, a440]
  simp only [show 440 + 1 = 441 by rfl, update, sp441]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp442 : spread 442 = some 14 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a442 : acc 442 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 442 = 441 + 1 by rfl, acc_succ, a441]
  simp only [show 441 + 1 = 442 by rfl, update, sp442]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp443 : spread 443 = some 8 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a443 : acc 443 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 443 = 442 + 1 by rfl, acc_succ, a442]
  simp only [show 442 + 1 = 443 by rfl, update, sp443]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp444 : spread 444 = none := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a444 : acc 444 = (16,#[1,4,10,16,37,58,64,130,148,232,256]) := by
  rw [show 444 = 443 + 1 by rfl, acc_succ, a443]
  simp only [show 443 + 1 = 444 by rfl, update, sp444]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sp445 : spread 445 = some 17 := by
  simp only [spread, Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals decide +kernel
private theorem a445 : acc 445 = (17,#[1,4,10,16,37,58,64,130,148,232,256,445]) := by
  rw [show 445 = 444 + 1 by rfl, acc_succ, a444]
  simp only [show 444 + 1 = 445 by rfl, update, sp445]
  all_goals decide +kernel

private def P (k : Nat) : Prop := k ∈ recordsThrough k ↔ k ∈ (#[1,4,10,16,37,58,64,130,148,232,256,445] : Array Nat)
private theorem p0 : ∀ k ≤ 0, P k := by
  intro k hk
  have : k = 0 := by omega
  subst k
  unfold P
  rw [rec_eq, acc_zero]
  all_goals decide +kernel

private theorem p1 : ∀ k ≤ 1, P k := by
  apply range_step 0 P p0
  change P 1
  unfold P
  rw [rec_eq,a1]
  all_goals decide +kernel

private theorem p2 : ∀ k ≤ 2, P k := by
  apply range_step 1 P p1
  change P 2
  unfold P
  rw [rec_eq,a2]
  all_goals decide +kernel

private theorem p3 : ∀ k ≤ 3, P k := by
  apply range_step 2 P p2
  change P 3
  unfold P
  rw [rec_eq,a3]
  all_goals decide +kernel

private theorem p4 : ∀ k ≤ 4, P k := by
  apply range_step 3 P p3
  change P 4
  unfold P
  rw [rec_eq,a4]
  all_goals decide +kernel

private theorem p5 : ∀ k ≤ 5, P k := by
  apply range_step 4 P p4
  change P 5
  unfold P
  rw [rec_eq,a5]
  all_goals decide +kernel

private theorem p6 : ∀ k ≤ 6, P k := by
  apply range_step 5 P p5
  change P 6
  unfold P
  rw [rec_eq,a6]
  all_goals decide +kernel

private theorem p7 : ∀ k ≤ 7, P k := by
  apply range_step 6 P p6
  change P 7
  unfold P
  rw [rec_eq,a7]
  all_goals decide +kernel

private theorem p8 : ∀ k ≤ 8, P k := by
  apply range_step 7 P p7
  change P 8
  unfold P
  rw [rec_eq,a8]
  all_goals decide +kernel

private theorem p9 : ∀ k ≤ 9, P k := by
  apply range_step 8 P p8
  change P 9
  unfold P
  rw [rec_eq,a9]
  all_goals decide +kernel

private theorem p10 : ∀ k ≤ 10, P k := by
  apply range_step 9 P p9
  change P 10
  unfold P
  rw [rec_eq,a10]
  all_goals decide +kernel

private theorem p11 : ∀ k ≤ 11, P k := by
  apply range_step 10 P p10
  change P 11
  unfold P
  rw [rec_eq,a11]
  all_goals decide +kernel

private theorem p12 : ∀ k ≤ 12, P k := by
  apply range_step 11 P p11
  change P 12
  unfold P
  rw [rec_eq,a12]
  all_goals decide +kernel

private theorem p13 : ∀ k ≤ 13, P k := by
  apply range_step 12 P p12
  change P 13
  unfold P
  rw [rec_eq,a13]
  all_goals decide +kernel

private theorem p14 : ∀ k ≤ 14, P k := by
  apply range_step 13 P p13
  change P 14
  unfold P
  rw [rec_eq,a14]
  all_goals decide +kernel

private theorem p15 : ∀ k ≤ 15, P k := by
  apply range_step 14 P p14
  change P 15
  unfold P
  rw [rec_eq,a15]
  all_goals decide +kernel

private theorem p16 : ∀ k ≤ 16, P k := by
  apply range_step 15 P p15
  change P 16
  unfold P
  rw [rec_eq,a16]
  all_goals decide +kernel

private theorem p17 : ∀ k ≤ 17, P k := by
  apply range_step 16 P p16
  change P 17
  unfold P
  rw [rec_eq,a17]
  all_goals decide +kernel

private theorem p18 : ∀ k ≤ 18, P k := by
  apply range_step 17 P p17
  change P 18
  unfold P
  rw [rec_eq,a18]
  all_goals decide +kernel

private theorem p19 : ∀ k ≤ 19, P k := by
  apply range_step 18 P p18
  change P 19
  unfold P
  rw [rec_eq,a19]
  all_goals decide +kernel

private theorem p20 : ∀ k ≤ 20, P k := by
  apply range_step 19 P p19
  change P 20
  unfold P
  rw [rec_eq,a20]
  all_goals decide +kernel

private theorem p21 : ∀ k ≤ 21, P k := by
  apply range_step 20 P p20
  change P 21
  unfold P
  rw [rec_eq,a21]
  all_goals decide +kernel

private theorem p22 : ∀ k ≤ 22, P k := by
  apply range_step 21 P p21
  change P 22
  unfold P
  rw [rec_eq,a22]
  all_goals decide +kernel

private theorem p23 : ∀ k ≤ 23, P k := by
  apply range_step 22 P p22
  change P 23
  unfold P
  rw [rec_eq,a23]
  all_goals decide +kernel

private theorem p24 : ∀ k ≤ 24, P k := by
  apply range_step 23 P p23
  change P 24
  unfold P
  rw [rec_eq,a24]
  all_goals decide +kernel

private theorem p25 : ∀ k ≤ 25, P k := by
  apply range_step 24 P p24
  change P 25
  unfold P
  rw [rec_eq,a25]
  all_goals decide +kernel

private theorem p26 : ∀ k ≤ 26, P k := by
  apply range_step 25 P p25
  change P 26
  unfold P
  rw [rec_eq,a26]
  all_goals decide +kernel

private theorem p27 : ∀ k ≤ 27, P k := by
  apply range_step 26 P p26
  change P 27
  unfold P
  rw [rec_eq,a27]
  all_goals decide +kernel

private theorem p28 : ∀ k ≤ 28, P k := by
  apply range_step 27 P p27
  change P 28
  unfold P
  rw [rec_eq,a28]
  all_goals decide +kernel

private theorem p29 : ∀ k ≤ 29, P k := by
  apply range_step 28 P p28
  change P 29
  unfold P
  rw [rec_eq,a29]
  all_goals decide +kernel

private theorem p30 : ∀ k ≤ 30, P k := by
  apply range_step 29 P p29
  change P 30
  unfold P
  rw [rec_eq,a30]
  all_goals decide +kernel

private theorem p31 : ∀ k ≤ 31, P k := by
  apply range_step 30 P p30
  change P 31
  unfold P
  rw [rec_eq,a31]
  all_goals decide +kernel

private theorem p32 : ∀ k ≤ 32, P k := by
  apply range_step 31 P p31
  change P 32
  unfold P
  rw [rec_eq,a32]
  all_goals decide +kernel

private theorem p33 : ∀ k ≤ 33, P k := by
  apply range_step 32 P p32
  change P 33
  unfold P
  rw [rec_eq,a33]
  all_goals decide +kernel

private theorem p34 : ∀ k ≤ 34, P k := by
  apply range_step 33 P p33
  change P 34
  unfold P
  rw [rec_eq,a34]
  all_goals decide +kernel

private theorem p35 : ∀ k ≤ 35, P k := by
  apply range_step 34 P p34
  change P 35
  unfold P
  rw [rec_eq,a35]
  all_goals decide +kernel

private theorem p36 : ∀ k ≤ 36, P k := by
  apply range_step 35 P p35
  change P 36
  unfold P
  rw [rec_eq,a36]
  all_goals decide +kernel

private theorem p37 : ∀ k ≤ 37, P k := by
  apply range_step 36 P p36
  change P 37
  unfold P
  rw [rec_eq,a37]
  all_goals decide +kernel

private theorem p38 : ∀ k ≤ 38, P k := by
  apply range_step 37 P p37
  change P 38
  unfold P
  rw [rec_eq,a38]
  all_goals decide +kernel

private theorem p39 : ∀ k ≤ 39, P k := by
  apply range_step 38 P p38
  change P 39
  unfold P
  rw [rec_eq,a39]
  all_goals decide +kernel

private theorem p40 : ∀ k ≤ 40, P k := by
  apply range_step 39 P p39
  change P 40
  unfold P
  rw [rec_eq,a40]
  all_goals decide +kernel

private theorem p41 : ∀ k ≤ 41, P k := by
  apply range_step 40 P p40
  change P 41
  unfold P
  rw [rec_eq,a41]
  all_goals decide +kernel

private theorem p42 : ∀ k ≤ 42, P k := by
  apply range_step 41 P p41
  change P 42
  unfold P
  rw [rec_eq,a42]
  all_goals decide +kernel

private theorem p43 : ∀ k ≤ 43, P k := by
  apply range_step 42 P p42
  change P 43
  unfold P
  rw [rec_eq,a43]
  all_goals decide +kernel

private theorem p44 : ∀ k ≤ 44, P k := by
  apply range_step 43 P p43
  change P 44
  unfold P
  rw [rec_eq,a44]
  all_goals decide +kernel

private theorem p45 : ∀ k ≤ 45, P k := by
  apply range_step 44 P p44
  change P 45
  unfold P
  rw [rec_eq,a45]
  all_goals decide +kernel

private theorem p46 : ∀ k ≤ 46, P k := by
  apply range_step 45 P p45
  change P 46
  unfold P
  rw [rec_eq,a46]
  all_goals decide +kernel

private theorem p47 : ∀ k ≤ 47, P k := by
  apply range_step 46 P p46
  change P 47
  unfold P
  rw [rec_eq,a47]
  all_goals decide +kernel

private theorem p48 : ∀ k ≤ 48, P k := by
  apply range_step 47 P p47
  change P 48
  unfold P
  rw [rec_eq,a48]
  all_goals decide +kernel

private theorem p49 : ∀ k ≤ 49, P k := by
  apply range_step 48 P p48
  change P 49
  unfold P
  rw [rec_eq,a49]
  all_goals decide +kernel

private theorem p50 : ∀ k ≤ 50, P k := by
  apply range_step 49 P p49
  change P 50
  unfold P
  rw [rec_eq,a50]
  all_goals decide +kernel

private theorem p51 : ∀ k ≤ 51, P k := by
  apply range_step 50 P p50
  change P 51
  unfold P
  rw [rec_eq,a51]
  all_goals decide +kernel

private theorem p52 : ∀ k ≤ 52, P k := by
  apply range_step 51 P p51
  change P 52
  unfold P
  rw [rec_eq,a52]
  all_goals decide +kernel

private theorem p53 : ∀ k ≤ 53, P k := by
  apply range_step 52 P p52
  change P 53
  unfold P
  rw [rec_eq,a53]
  all_goals decide +kernel

private theorem p54 : ∀ k ≤ 54, P k := by
  apply range_step 53 P p53
  change P 54
  unfold P
  rw [rec_eq,a54]
  all_goals decide +kernel

private theorem p55 : ∀ k ≤ 55, P k := by
  apply range_step 54 P p54
  change P 55
  unfold P
  rw [rec_eq,a55]
  all_goals decide +kernel

private theorem p56 : ∀ k ≤ 56, P k := by
  apply range_step 55 P p55
  change P 56
  unfold P
  rw [rec_eq,a56]
  all_goals decide +kernel

private theorem p57 : ∀ k ≤ 57, P k := by
  apply range_step 56 P p56
  change P 57
  unfold P
  rw [rec_eq,a57]
  all_goals decide +kernel

private theorem p58 : ∀ k ≤ 58, P k := by
  apply range_step 57 P p57
  change P 58
  unfold P
  rw [rec_eq,a58]
  all_goals decide +kernel

private theorem p59 : ∀ k ≤ 59, P k := by
  apply range_step 58 P p58
  change P 59
  unfold P
  rw [rec_eq,a59]
  all_goals decide +kernel

private theorem p60 : ∀ k ≤ 60, P k := by
  apply range_step 59 P p59
  change P 60
  unfold P
  rw [rec_eq,a60]
  all_goals decide +kernel

private theorem p61 : ∀ k ≤ 61, P k := by
  apply range_step 60 P p60
  change P 61
  unfold P
  rw [rec_eq,a61]
  all_goals decide +kernel

private theorem p62 : ∀ k ≤ 62, P k := by
  apply range_step 61 P p61
  change P 62
  unfold P
  rw [rec_eq,a62]
  all_goals decide +kernel

private theorem p63 : ∀ k ≤ 63, P k := by
  apply range_step 62 P p62
  change P 63
  unfold P
  rw [rec_eq,a63]
  all_goals decide +kernel

private theorem p64 : ∀ k ≤ 64, P k := by
  apply range_step 63 P p63
  change P 64
  unfold P
  rw [rec_eq,a64]
  all_goals decide +kernel

private theorem p65 : ∀ k ≤ 65, P k := by
  apply range_step 64 P p64
  change P 65
  unfold P
  rw [rec_eq,a65]
  all_goals decide +kernel

private theorem p66 : ∀ k ≤ 66, P k := by
  apply range_step 65 P p65
  change P 66
  unfold P
  rw [rec_eq,a66]
  all_goals decide +kernel

private theorem p67 : ∀ k ≤ 67, P k := by
  apply range_step 66 P p66
  change P 67
  unfold P
  rw [rec_eq,a67]
  all_goals decide +kernel

private theorem p68 : ∀ k ≤ 68, P k := by
  apply range_step 67 P p67
  change P 68
  unfold P
  rw [rec_eq,a68]
  all_goals decide +kernel

private theorem p69 : ∀ k ≤ 69, P k := by
  apply range_step 68 P p68
  change P 69
  unfold P
  rw [rec_eq,a69]
  all_goals decide +kernel

private theorem p70 : ∀ k ≤ 70, P k := by
  apply range_step 69 P p69
  change P 70
  unfold P
  rw [rec_eq,a70]
  all_goals decide +kernel

private theorem p71 : ∀ k ≤ 71, P k := by
  apply range_step 70 P p70
  change P 71
  unfold P
  rw [rec_eq,a71]
  all_goals decide +kernel

private theorem p72 : ∀ k ≤ 72, P k := by
  apply range_step 71 P p71
  change P 72
  unfold P
  rw [rec_eq,a72]
  all_goals decide +kernel

private theorem p73 : ∀ k ≤ 73, P k := by
  apply range_step 72 P p72
  change P 73
  unfold P
  rw [rec_eq,a73]
  all_goals decide +kernel

private theorem p74 : ∀ k ≤ 74, P k := by
  apply range_step 73 P p73
  change P 74
  unfold P
  rw [rec_eq,a74]
  all_goals decide +kernel

private theorem p75 : ∀ k ≤ 75, P k := by
  apply range_step 74 P p74
  change P 75
  unfold P
  rw [rec_eq,a75]
  all_goals decide +kernel

private theorem p76 : ∀ k ≤ 76, P k := by
  apply range_step 75 P p75
  change P 76
  unfold P
  rw [rec_eq,a76]
  all_goals decide +kernel

private theorem p77 : ∀ k ≤ 77, P k := by
  apply range_step 76 P p76
  change P 77
  unfold P
  rw [rec_eq,a77]
  all_goals decide +kernel

private theorem p78 : ∀ k ≤ 78, P k := by
  apply range_step 77 P p77
  change P 78
  unfold P
  rw [rec_eq,a78]
  all_goals decide +kernel

private theorem p79 : ∀ k ≤ 79, P k := by
  apply range_step 78 P p78
  change P 79
  unfold P
  rw [rec_eq,a79]
  all_goals decide +kernel

private theorem p80 : ∀ k ≤ 80, P k := by
  apply range_step 79 P p79
  change P 80
  unfold P
  rw [rec_eq,a80]
  all_goals decide +kernel

private theorem p81 : ∀ k ≤ 81, P k := by
  apply range_step 80 P p80
  change P 81
  unfold P
  rw [rec_eq,a81]
  all_goals decide +kernel

private theorem p82 : ∀ k ≤ 82, P k := by
  apply range_step 81 P p81
  change P 82
  unfold P
  rw [rec_eq,a82]
  all_goals decide +kernel

private theorem p83 : ∀ k ≤ 83, P k := by
  apply range_step 82 P p82
  change P 83
  unfold P
  rw [rec_eq,a83]
  all_goals decide +kernel

private theorem p84 : ∀ k ≤ 84, P k := by
  apply range_step 83 P p83
  change P 84
  unfold P
  rw [rec_eq,a84]
  all_goals decide +kernel

private theorem p85 : ∀ k ≤ 85, P k := by
  apply range_step 84 P p84
  change P 85
  unfold P
  rw [rec_eq,a85]
  all_goals decide +kernel

private theorem p86 : ∀ k ≤ 86, P k := by
  apply range_step 85 P p85
  change P 86
  unfold P
  rw [rec_eq,a86]
  all_goals decide +kernel

private theorem p87 : ∀ k ≤ 87, P k := by
  apply range_step 86 P p86
  change P 87
  unfold P
  rw [rec_eq,a87]
  all_goals decide +kernel

private theorem p88 : ∀ k ≤ 88, P k := by
  apply range_step 87 P p87
  change P 88
  unfold P
  rw [rec_eq,a88]
  all_goals decide +kernel

private theorem p89 : ∀ k ≤ 89, P k := by
  apply range_step 88 P p88
  change P 89
  unfold P
  rw [rec_eq,a89]
  all_goals decide +kernel

private theorem p90 : ∀ k ≤ 90, P k := by
  apply range_step 89 P p89
  change P 90
  unfold P
  rw [rec_eq,a90]
  all_goals decide +kernel

private theorem p91 : ∀ k ≤ 91, P k := by
  apply range_step 90 P p90
  change P 91
  unfold P
  rw [rec_eq,a91]
  all_goals decide +kernel

private theorem p92 : ∀ k ≤ 92, P k := by
  apply range_step 91 P p91
  change P 92
  unfold P
  rw [rec_eq,a92]
  all_goals decide +kernel

private theorem p93 : ∀ k ≤ 93, P k := by
  apply range_step 92 P p92
  change P 93
  unfold P
  rw [rec_eq,a93]
  all_goals decide +kernel

private theorem p94 : ∀ k ≤ 94, P k := by
  apply range_step 93 P p93
  change P 94
  unfold P
  rw [rec_eq,a94]
  all_goals decide +kernel

private theorem p95 : ∀ k ≤ 95, P k := by
  apply range_step 94 P p94
  change P 95
  unfold P
  rw [rec_eq,a95]
  all_goals decide +kernel

private theorem p96 : ∀ k ≤ 96, P k := by
  apply range_step 95 P p95
  change P 96
  unfold P
  rw [rec_eq,a96]
  all_goals decide +kernel

private theorem p97 : ∀ k ≤ 97, P k := by
  apply range_step 96 P p96
  change P 97
  unfold P
  rw [rec_eq,a97]
  all_goals decide +kernel

private theorem p98 : ∀ k ≤ 98, P k := by
  apply range_step 97 P p97
  change P 98
  unfold P
  rw [rec_eq,a98]
  all_goals decide +kernel

private theorem p99 : ∀ k ≤ 99, P k := by
  apply range_step 98 P p98
  change P 99
  unfold P
  rw [rec_eq,a99]
  all_goals decide +kernel

private theorem p100 : ∀ k ≤ 100, P k := by
  apply range_step 99 P p99
  change P 100
  unfold P
  rw [rec_eq,a100]
  all_goals decide +kernel

private theorem p101 : ∀ k ≤ 101, P k := by
  apply range_step 100 P p100
  change P 101
  unfold P
  rw [rec_eq,a101]
  all_goals decide +kernel

private theorem p102 : ∀ k ≤ 102, P k := by
  apply range_step 101 P p101
  change P 102
  unfold P
  rw [rec_eq,a102]
  all_goals decide +kernel

private theorem p103 : ∀ k ≤ 103, P k := by
  apply range_step 102 P p102
  change P 103
  unfold P
  rw [rec_eq,a103]
  all_goals decide +kernel

private theorem p104 : ∀ k ≤ 104, P k := by
  apply range_step 103 P p103
  change P 104
  unfold P
  rw [rec_eq,a104]
  all_goals decide +kernel

private theorem p105 : ∀ k ≤ 105, P k := by
  apply range_step 104 P p104
  change P 105
  unfold P
  rw [rec_eq,a105]
  all_goals decide +kernel

private theorem p106 : ∀ k ≤ 106, P k := by
  apply range_step 105 P p105
  change P 106
  unfold P
  rw [rec_eq,a106]
  all_goals decide +kernel

private theorem p107 : ∀ k ≤ 107, P k := by
  apply range_step 106 P p106
  change P 107
  unfold P
  rw [rec_eq,a107]
  all_goals decide +kernel

private theorem p108 : ∀ k ≤ 108, P k := by
  apply range_step 107 P p107
  change P 108
  unfold P
  rw [rec_eq,a108]
  all_goals decide +kernel

private theorem p109 : ∀ k ≤ 109, P k := by
  apply range_step 108 P p108
  change P 109
  unfold P
  rw [rec_eq,a109]
  all_goals decide +kernel

private theorem p110 : ∀ k ≤ 110, P k := by
  apply range_step 109 P p109
  change P 110
  unfold P
  rw [rec_eq,a110]
  all_goals decide +kernel

private theorem p111 : ∀ k ≤ 111, P k := by
  apply range_step 110 P p110
  change P 111
  unfold P
  rw [rec_eq,a111]
  all_goals decide +kernel

private theorem p112 : ∀ k ≤ 112, P k := by
  apply range_step 111 P p111
  change P 112
  unfold P
  rw [rec_eq,a112]
  all_goals decide +kernel

private theorem p113 : ∀ k ≤ 113, P k := by
  apply range_step 112 P p112
  change P 113
  unfold P
  rw [rec_eq,a113]
  all_goals decide +kernel

private theorem p114 : ∀ k ≤ 114, P k := by
  apply range_step 113 P p113
  change P 114
  unfold P
  rw [rec_eq,a114]
  all_goals decide +kernel

private theorem p115 : ∀ k ≤ 115, P k := by
  apply range_step 114 P p114
  change P 115
  unfold P
  rw [rec_eq,a115]
  all_goals decide +kernel

private theorem p116 : ∀ k ≤ 116, P k := by
  apply range_step 115 P p115
  change P 116
  unfold P
  rw [rec_eq,a116]
  all_goals decide +kernel

private theorem p117 : ∀ k ≤ 117, P k := by
  apply range_step 116 P p116
  change P 117
  unfold P
  rw [rec_eq,a117]
  all_goals decide +kernel

private theorem p118 : ∀ k ≤ 118, P k := by
  apply range_step 117 P p117
  change P 118
  unfold P
  rw [rec_eq,a118]
  all_goals decide +kernel

private theorem p119 : ∀ k ≤ 119, P k := by
  apply range_step 118 P p118
  change P 119
  unfold P
  rw [rec_eq,a119]
  all_goals decide +kernel

private theorem p120 : ∀ k ≤ 120, P k := by
  apply range_step 119 P p119
  change P 120
  unfold P
  rw [rec_eq,a120]
  all_goals decide +kernel

private theorem p121 : ∀ k ≤ 121, P k := by
  apply range_step 120 P p120
  change P 121
  unfold P
  rw [rec_eq,a121]
  all_goals decide +kernel

private theorem p122 : ∀ k ≤ 122, P k := by
  apply range_step 121 P p121
  change P 122
  unfold P
  rw [rec_eq,a122]
  all_goals decide +kernel

private theorem p123 : ∀ k ≤ 123, P k := by
  apply range_step 122 P p122
  change P 123
  unfold P
  rw [rec_eq,a123]
  all_goals decide +kernel

private theorem p124 : ∀ k ≤ 124, P k := by
  apply range_step 123 P p123
  change P 124
  unfold P
  rw [rec_eq,a124]
  all_goals decide +kernel

private theorem p125 : ∀ k ≤ 125, P k := by
  apply range_step 124 P p124
  change P 125
  unfold P
  rw [rec_eq,a125]
  all_goals decide +kernel

private theorem p126 : ∀ k ≤ 126, P k := by
  apply range_step 125 P p125
  change P 126
  unfold P
  rw [rec_eq,a126]
  all_goals decide +kernel

private theorem p127 : ∀ k ≤ 127, P k := by
  apply range_step 126 P p126
  change P 127
  unfold P
  rw [rec_eq,a127]
  all_goals decide +kernel

private theorem p128 : ∀ k ≤ 128, P k := by
  apply range_step 127 P p127
  change P 128
  unfold P
  rw [rec_eq,a128]
  all_goals decide +kernel

private theorem p129 : ∀ k ≤ 129, P k := by
  apply range_step 128 P p128
  change P 129
  unfold P
  rw [rec_eq,a129]
  all_goals decide +kernel

private theorem p130 : ∀ k ≤ 130, P k := by
  apply range_step 129 P p129
  change P 130
  unfold P
  rw [rec_eq,a130]
  all_goals decide +kernel

private theorem p131 : ∀ k ≤ 131, P k := by
  apply range_step 130 P p130
  change P 131
  unfold P
  rw [rec_eq,a131]
  all_goals decide +kernel

private theorem p132 : ∀ k ≤ 132, P k := by
  apply range_step 131 P p131
  change P 132
  unfold P
  rw [rec_eq,a132]
  all_goals decide +kernel

private theorem p133 : ∀ k ≤ 133, P k := by
  apply range_step 132 P p132
  change P 133
  unfold P
  rw [rec_eq,a133]
  all_goals decide +kernel

private theorem p134 : ∀ k ≤ 134, P k := by
  apply range_step 133 P p133
  change P 134
  unfold P
  rw [rec_eq,a134]
  all_goals decide +kernel

private theorem p135 : ∀ k ≤ 135, P k := by
  apply range_step 134 P p134
  change P 135
  unfold P
  rw [rec_eq,a135]
  all_goals decide +kernel

private theorem p136 : ∀ k ≤ 136, P k := by
  apply range_step 135 P p135
  change P 136
  unfold P
  rw [rec_eq,a136]
  all_goals decide +kernel

private theorem p137 : ∀ k ≤ 137, P k := by
  apply range_step 136 P p136
  change P 137
  unfold P
  rw [rec_eq,a137]
  all_goals decide +kernel

private theorem p138 : ∀ k ≤ 138, P k := by
  apply range_step 137 P p137
  change P 138
  unfold P
  rw [rec_eq,a138]
  all_goals decide +kernel

private theorem p139 : ∀ k ≤ 139, P k := by
  apply range_step 138 P p138
  change P 139
  unfold P
  rw [rec_eq,a139]
  all_goals decide +kernel

private theorem p140 : ∀ k ≤ 140, P k := by
  apply range_step 139 P p139
  change P 140
  unfold P
  rw [rec_eq,a140]
  all_goals decide +kernel

private theorem p141 : ∀ k ≤ 141, P k := by
  apply range_step 140 P p140
  change P 141
  unfold P
  rw [rec_eq,a141]
  all_goals decide +kernel

private theorem p142 : ∀ k ≤ 142, P k := by
  apply range_step 141 P p141
  change P 142
  unfold P
  rw [rec_eq,a142]
  all_goals decide +kernel

private theorem p143 : ∀ k ≤ 143, P k := by
  apply range_step 142 P p142
  change P 143
  unfold P
  rw [rec_eq,a143]
  all_goals decide +kernel

private theorem p144 : ∀ k ≤ 144, P k := by
  apply range_step 143 P p143
  change P 144
  unfold P
  rw [rec_eq,a144]
  all_goals decide +kernel

private theorem p145 : ∀ k ≤ 145, P k := by
  apply range_step 144 P p144
  change P 145
  unfold P
  rw [rec_eq,a145]
  all_goals decide +kernel

private theorem p146 : ∀ k ≤ 146, P k := by
  apply range_step 145 P p145
  change P 146
  unfold P
  rw [rec_eq,a146]
  all_goals decide +kernel

private theorem p147 : ∀ k ≤ 147, P k := by
  apply range_step 146 P p146
  change P 147
  unfold P
  rw [rec_eq,a147]
  all_goals decide +kernel

private theorem p148 : ∀ k ≤ 148, P k := by
  apply range_step 147 P p147
  change P 148
  unfold P
  rw [rec_eq,a148]
  all_goals decide +kernel

private theorem p149 : ∀ k ≤ 149, P k := by
  apply range_step 148 P p148
  change P 149
  unfold P
  rw [rec_eq,a149]
  all_goals decide +kernel

private theorem p150 : ∀ k ≤ 150, P k := by
  apply range_step 149 P p149
  change P 150
  unfold P
  rw [rec_eq,a150]
  all_goals decide +kernel

private theorem p151 : ∀ k ≤ 151, P k := by
  apply range_step 150 P p150
  change P 151
  unfold P
  rw [rec_eq,a151]
  all_goals decide +kernel

private theorem p152 : ∀ k ≤ 152, P k := by
  apply range_step 151 P p151
  change P 152
  unfold P
  rw [rec_eq,a152]
  all_goals decide +kernel

private theorem p153 : ∀ k ≤ 153, P k := by
  apply range_step 152 P p152
  change P 153
  unfold P
  rw [rec_eq,a153]
  all_goals decide +kernel

private theorem p154 : ∀ k ≤ 154, P k := by
  apply range_step 153 P p153
  change P 154
  unfold P
  rw [rec_eq,a154]
  all_goals decide +kernel

private theorem p155 : ∀ k ≤ 155, P k := by
  apply range_step 154 P p154
  change P 155
  unfold P
  rw [rec_eq,a155]
  all_goals decide +kernel

private theorem p156 : ∀ k ≤ 156, P k := by
  apply range_step 155 P p155
  change P 156
  unfold P
  rw [rec_eq,a156]
  all_goals decide +kernel

private theorem p157 : ∀ k ≤ 157, P k := by
  apply range_step 156 P p156
  change P 157
  unfold P
  rw [rec_eq,a157]
  all_goals decide +kernel

private theorem p158 : ∀ k ≤ 158, P k := by
  apply range_step 157 P p157
  change P 158
  unfold P
  rw [rec_eq,a158]
  all_goals decide +kernel

private theorem p159 : ∀ k ≤ 159, P k := by
  apply range_step 158 P p158
  change P 159
  unfold P
  rw [rec_eq,a159]
  all_goals decide +kernel

private theorem p160 : ∀ k ≤ 160, P k := by
  apply range_step 159 P p159
  change P 160
  unfold P
  rw [rec_eq,a160]
  all_goals decide +kernel

private theorem p161 : ∀ k ≤ 161, P k := by
  apply range_step 160 P p160
  change P 161
  unfold P
  rw [rec_eq,a161]
  all_goals decide +kernel

private theorem p162 : ∀ k ≤ 162, P k := by
  apply range_step 161 P p161
  change P 162
  unfold P
  rw [rec_eq,a162]
  all_goals decide +kernel

private theorem p163 : ∀ k ≤ 163, P k := by
  apply range_step 162 P p162
  change P 163
  unfold P
  rw [rec_eq,a163]
  all_goals decide +kernel

private theorem p164 : ∀ k ≤ 164, P k := by
  apply range_step 163 P p163
  change P 164
  unfold P
  rw [rec_eq,a164]
  all_goals decide +kernel

private theorem p165 : ∀ k ≤ 165, P k := by
  apply range_step 164 P p164
  change P 165
  unfold P
  rw [rec_eq,a165]
  all_goals decide +kernel

private theorem p166 : ∀ k ≤ 166, P k := by
  apply range_step 165 P p165
  change P 166
  unfold P
  rw [rec_eq,a166]
  all_goals decide +kernel

private theorem p167 : ∀ k ≤ 167, P k := by
  apply range_step 166 P p166
  change P 167
  unfold P
  rw [rec_eq,a167]
  all_goals decide +kernel

private theorem p168 : ∀ k ≤ 168, P k := by
  apply range_step 167 P p167
  change P 168
  unfold P
  rw [rec_eq,a168]
  all_goals decide +kernel

private theorem p169 : ∀ k ≤ 169, P k := by
  apply range_step 168 P p168
  change P 169
  unfold P
  rw [rec_eq,a169]
  all_goals decide +kernel

private theorem p170 : ∀ k ≤ 170, P k := by
  apply range_step 169 P p169
  change P 170
  unfold P
  rw [rec_eq,a170]
  all_goals decide +kernel

private theorem p171 : ∀ k ≤ 171, P k := by
  apply range_step 170 P p170
  change P 171
  unfold P
  rw [rec_eq,a171]
  all_goals decide +kernel

private theorem p172 : ∀ k ≤ 172, P k := by
  apply range_step 171 P p171
  change P 172
  unfold P
  rw [rec_eq,a172]
  all_goals decide +kernel

private theorem p173 : ∀ k ≤ 173, P k := by
  apply range_step 172 P p172
  change P 173
  unfold P
  rw [rec_eq,a173]
  all_goals decide +kernel

private theorem p174 : ∀ k ≤ 174, P k := by
  apply range_step 173 P p173
  change P 174
  unfold P
  rw [rec_eq,a174]
  all_goals decide +kernel

private theorem p175 : ∀ k ≤ 175, P k := by
  apply range_step 174 P p174
  change P 175
  unfold P
  rw [rec_eq,a175]
  all_goals decide +kernel

private theorem p176 : ∀ k ≤ 176, P k := by
  apply range_step 175 P p175
  change P 176
  unfold P
  rw [rec_eq,a176]
  all_goals decide +kernel

private theorem p177 : ∀ k ≤ 177, P k := by
  apply range_step 176 P p176
  change P 177
  unfold P
  rw [rec_eq,a177]
  all_goals decide +kernel

private theorem p178 : ∀ k ≤ 178, P k := by
  apply range_step 177 P p177
  change P 178
  unfold P
  rw [rec_eq,a178]
  all_goals decide +kernel

private theorem p179 : ∀ k ≤ 179, P k := by
  apply range_step 178 P p178
  change P 179
  unfold P
  rw [rec_eq,a179]
  all_goals decide +kernel

private theorem p180 : ∀ k ≤ 180, P k := by
  apply range_step 179 P p179
  change P 180
  unfold P
  rw [rec_eq,a180]
  all_goals decide +kernel

private theorem p181 : ∀ k ≤ 181, P k := by
  apply range_step 180 P p180
  change P 181
  unfold P
  rw [rec_eq,a181]
  all_goals decide +kernel

private theorem p182 : ∀ k ≤ 182, P k := by
  apply range_step 181 P p181
  change P 182
  unfold P
  rw [rec_eq,a182]
  all_goals decide +kernel

private theorem p183 : ∀ k ≤ 183, P k := by
  apply range_step 182 P p182
  change P 183
  unfold P
  rw [rec_eq,a183]
  all_goals decide +kernel

private theorem p184 : ∀ k ≤ 184, P k := by
  apply range_step 183 P p183
  change P 184
  unfold P
  rw [rec_eq,a184]
  all_goals decide +kernel

private theorem p185 : ∀ k ≤ 185, P k := by
  apply range_step 184 P p184
  change P 185
  unfold P
  rw [rec_eq,a185]
  all_goals decide +kernel

private theorem p186 : ∀ k ≤ 186, P k := by
  apply range_step 185 P p185
  change P 186
  unfold P
  rw [rec_eq,a186]
  all_goals decide +kernel

private theorem p187 : ∀ k ≤ 187, P k := by
  apply range_step 186 P p186
  change P 187
  unfold P
  rw [rec_eq,a187]
  all_goals decide +kernel

private theorem p188 : ∀ k ≤ 188, P k := by
  apply range_step 187 P p187
  change P 188
  unfold P
  rw [rec_eq,a188]
  all_goals decide +kernel

private theorem p189 : ∀ k ≤ 189, P k := by
  apply range_step 188 P p188
  change P 189
  unfold P
  rw [rec_eq,a189]
  all_goals decide +kernel

private theorem p190 : ∀ k ≤ 190, P k := by
  apply range_step 189 P p189
  change P 190
  unfold P
  rw [rec_eq,a190]
  all_goals decide +kernel

private theorem p191 : ∀ k ≤ 191, P k := by
  apply range_step 190 P p190
  change P 191
  unfold P
  rw [rec_eq,a191]
  all_goals decide +kernel

private theorem p192 : ∀ k ≤ 192, P k := by
  apply range_step 191 P p191
  change P 192
  unfold P
  rw [rec_eq,a192]
  all_goals decide +kernel

private theorem p193 : ∀ k ≤ 193, P k := by
  apply range_step 192 P p192
  change P 193
  unfold P
  rw [rec_eq,a193]
  all_goals decide +kernel

private theorem p194 : ∀ k ≤ 194, P k := by
  apply range_step 193 P p193
  change P 194
  unfold P
  rw [rec_eq,a194]
  all_goals decide +kernel

private theorem p195 : ∀ k ≤ 195, P k := by
  apply range_step 194 P p194
  change P 195
  unfold P
  rw [rec_eq,a195]
  all_goals decide +kernel

private theorem p196 : ∀ k ≤ 196, P k := by
  apply range_step 195 P p195
  change P 196
  unfold P
  rw [rec_eq,a196]
  all_goals decide +kernel

private theorem p197 : ∀ k ≤ 197, P k := by
  apply range_step 196 P p196
  change P 197
  unfold P
  rw [rec_eq,a197]
  all_goals decide +kernel

private theorem p198 : ∀ k ≤ 198, P k := by
  apply range_step 197 P p197
  change P 198
  unfold P
  rw [rec_eq,a198]
  all_goals decide +kernel

private theorem p199 : ∀ k ≤ 199, P k := by
  apply range_step 198 P p198
  change P 199
  unfold P
  rw [rec_eq,a199]
  all_goals decide +kernel

private theorem p200 : ∀ k ≤ 200, P k := by
  apply range_step 199 P p199
  change P 200
  unfold P
  rw [rec_eq,a200]
  all_goals decide +kernel

private theorem p201 : ∀ k ≤ 201, P k := by
  apply range_step 200 P p200
  change P 201
  unfold P
  rw [rec_eq,a201]
  all_goals decide +kernel

private theorem p202 : ∀ k ≤ 202, P k := by
  apply range_step 201 P p201
  change P 202
  unfold P
  rw [rec_eq,a202]
  all_goals decide +kernel

private theorem p203 : ∀ k ≤ 203, P k := by
  apply range_step 202 P p202
  change P 203
  unfold P
  rw [rec_eq,a203]
  all_goals decide +kernel

private theorem p204 : ∀ k ≤ 204, P k := by
  apply range_step 203 P p203
  change P 204
  unfold P
  rw [rec_eq,a204]
  all_goals decide +kernel

private theorem p205 : ∀ k ≤ 205, P k := by
  apply range_step 204 P p204
  change P 205
  unfold P
  rw [rec_eq,a205]
  all_goals decide +kernel

private theorem p206 : ∀ k ≤ 206, P k := by
  apply range_step 205 P p205
  change P 206
  unfold P
  rw [rec_eq,a206]
  all_goals decide +kernel

private theorem p207 : ∀ k ≤ 207, P k := by
  apply range_step 206 P p206
  change P 207
  unfold P
  rw [rec_eq,a207]
  all_goals decide +kernel

private theorem p208 : ∀ k ≤ 208, P k := by
  apply range_step 207 P p207
  change P 208
  unfold P
  rw [rec_eq,a208]
  all_goals decide +kernel

private theorem p209 : ∀ k ≤ 209, P k := by
  apply range_step 208 P p208
  change P 209
  unfold P
  rw [rec_eq,a209]
  all_goals decide +kernel

private theorem p210 : ∀ k ≤ 210, P k := by
  apply range_step 209 P p209
  change P 210
  unfold P
  rw [rec_eq,a210]
  all_goals decide +kernel

private theorem p211 : ∀ k ≤ 211, P k := by
  apply range_step 210 P p210
  change P 211
  unfold P
  rw [rec_eq,a211]
  all_goals decide +kernel

private theorem p212 : ∀ k ≤ 212, P k := by
  apply range_step 211 P p211
  change P 212
  unfold P
  rw [rec_eq,a212]
  all_goals decide +kernel

private theorem p213 : ∀ k ≤ 213, P k := by
  apply range_step 212 P p212
  change P 213
  unfold P
  rw [rec_eq,a213]
  all_goals decide +kernel

private theorem p214 : ∀ k ≤ 214, P k := by
  apply range_step 213 P p213
  change P 214
  unfold P
  rw [rec_eq,a214]
  all_goals decide +kernel

private theorem p215 : ∀ k ≤ 215, P k := by
  apply range_step 214 P p214
  change P 215
  unfold P
  rw [rec_eq,a215]
  all_goals decide +kernel

private theorem p216 : ∀ k ≤ 216, P k := by
  apply range_step 215 P p215
  change P 216
  unfold P
  rw [rec_eq,a216]
  all_goals decide +kernel

private theorem p217 : ∀ k ≤ 217, P k := by
  apply range_step 216 P p216
  change P 217
  unfold P
  rw [rec_eq,a217]
  all_goals decide +kernel

private theorem p218 : ∀ k ≤ 218, P k := by
  apply range_step 217 P p217
  change P 218
  unfold P
  rw [rec_eq,a218]
  all_goals decide +kernel

private theorem p219 : ∀ k ≤ 219, P k := by
  apply range_step 218 P p218
  change P 219
  unfold P
  rw [rec_eq,a219]
  all_goals decide +kernel

private theorem p220 : ∀ k ≤ 220, P k := by
  apply range_step 219 P p219
  change P 220
  unfold P
  rw [rec_eq,a220]
  all_goals decide +kernel

private theorem p221 : ∀ k ≤ 221, P k := by
  apply range_step 220 P p220
  change P 221
  unfold P
  rw [rec_eq,a221]
  all_goals decide +kernel

private theorem p222 : ∀ k ≤ 222, P k := by
  apply range_step 221 P p221
  change P 222
  unfold P
  rw [rec_eq,a222]
  all_goals decide +kernel

private theorem p223 : ∀ k ≤ 223, P k := by
  apply range_step 222 P p222
  change P 223
  unfold P
  rw [rec_eq,a223]
  all_goals decide +kernel

private theorem p224 : ∀ k ≤ 224, P k := by
  apply range_step 223 P p223
  change P 224
  unfold P
  rw [rec_eq,a224]
  all_goals decide +kernel

private theorem p225 : ∀ k ≤ 225, P k := by
  apply range_step 224 P p224
  change P 225
  unfold P
  rw [rec_eq,a225]
  all_goals decide +kernel

private theorem p226 : ∀ k ≤ 226, P k := by
  apply range_step 225 P p225
  change P 226
  unfold P
  rw [rec_eq,a226]
  all_goals decide +kernel

private theorem p227 : ∀ k ≤ 227, P k := by
  apply range_step 226 P p226
  change P 227
  unfold P
  rw [rec_eq,a227]
  all_goals decide +kernel

private theorem p228 : ∀ k ≤ 228, P k := by
  apply range_step 227 P p227
  change P 228
  unfold P
  rw [rec_eq,a228]
  all_goals decide +kernel

private theorem p229 : ∀ k ≤ 229, P k := by
  apply range_step 228 P p228
  change P 229
  unfold P
  rw [rec_eq,a229]
  all_goals decide +kernel

private theorem p230 : ∀ k ≤ 230, P k := by
  apply range_step 229 P p229
  change P 230
  unfold P
  rw [rec_eq,a230]
  all_goals decide +kernel

private theorem p231 : ∀ k ≤ 231, P k := by
  apply range_step 230 P p230
  change P 231
  unfold P
  rw [rec_eq,a231]
  all_goals decide +kernel

private theorem p232 : ∀ k ≤ 232, P k := by
  apply range_step 231 P p231
  change P 232
  unfold P
  rw [rec_eq,a232]
  all_goals decide +kernel

private theorem p233 : ∀ k ≤ 233, P k := by
  apply range_step 232 P p232
  change P 233
  unfold P
  rw [rec_eq,a233]
  all_goals decide +kernel

private theorem p234 : ∀ k ≤ 234, P k := by
  apply range_step 233 P p233
  change P 234
  unfold P
  rw [rec_eq,a234]
  all_goals decide +kernel

private theorem p235 : ∀ k ≤ 235, P k := by
  apply range_step 234 P p234
  change P 235
  unfold P
  rw [rec_eq,a235]
  all_goals decide +kernel

private theorem p236 : ∀ k ≤ 236, P k := by
  apply range_step 235 P p235
  change P 236
  unfold P
  rw [rec_eq,a236]
  all_goals decide +kernel

private theorem p237 : ∀ k ≤ 237, P k := by
  apply range_step 236 P p236
  change P 237
  unfold P
  rw [rec_eq,a237]
  all_goals decide +kernel

private theorem p238 : ∀ k ≤ 238, P k := by
  apply range_step 237 P p237
  change P 238
  unfold P
  rw [rec_eq,a238]
  all_goals decide +kernel

private theorem p239 : ∀ k ≤ 239, P k := by
  apply range_step 238 P p238
  change P 239
  unfold P
  rw [rec_eq,a239]
  all_goals decide +kernel

private theorem p240 : ∀ k ≤ 240, P k := by
  apply range_step 239 P p239
  change P 240
  unfold P
  rw [rec_eq,a240]
  all_goals decide +kernel

private theorem p241 : ∀ k ≤ 241, P k := by
  apply range_step 240 P p240
  change P 241
  unfold P
  rw [rec_eq,a241]
  all_goals decide +kernel

private theorem p242 : ∀ k ≤ 242, P k := by
  apply range_step 241 P p241
  change P 242
  unfold P
  rw [rec_eq,a242]
  all_goals decide +kernel

private theorem p243 : ∀ k ≤ 243, P k := by
  apply range_step 242 P p242
  change P 243
  unfold P
  rw [rec_eq,a243]
  all_goals decide +kernel

private theorem p244 : ∀ k ≤ 244, P k := by
  apply range_step 243 P p243
  change P 244
  unfold P
  rw [rec_eq,a244]
  all_goals decide +kernel

private theorem p245 : ∀ k ≤ 245, P k := by
  apply range_step 244 P p244
  change P 245
  unfold P
  rw [rec_eq,a245]
  all_goals decide +kernel

private theorem p246 : ∀ k ≤ 246, P k := by
  apply range_step 245 P p245
  change P 246
  unfold P
  rw [rec_eq,a246]
  all_goals decide +kernel

private theorem p247 : ∀ k ≤ 247, P k := by
  apply range_step 246 P p246
  change P 247
  unfold P
  rw [rec_eq,a247]
  all_goals decide +kernel

private theorem p248 : ∀ k ≤ 248, P k := by
  apply range_step 247 P p247
  change P 248
  unfold P
  rw [rec_eq,a248]
  all_goals decide +kernel

private theorem p249 : ∀ k ≤ 249, P k := by
  apply range_step 248 P p248
  change P 249
  unfold P
  rw [rec_eq,a249]
  all_goals decide +kernel

private theorem p250 : ∀ k ≤ 250, P k := by
  apply range_step 249 P p249
  change P 250
  unfold P
  rw [rec_eq,a250]
  all_goals decide +kernel

private theorem p251 : ∀ k ≤ 251, P k := by
  apply range_step 250 P p250
  change P 251
  unfold P
  rw [rec_eq,a251]
  all_goals decide +kernel

private theorem p252 : ∀ k ≤ 252, P k := by
  apply range_step 251 P p251
  change P 252
  unfold P
  rw [rec_eq,a252]
  all_goals decide +kernel

private theorem p253 : ∀ k ≤ 253, P k := by
  apply range_step 252 P p252
  change P 253
  unfold P
  rw [rec_eq,a253]
  all_goals decide +kernel

private theorem p254 : ∀ k ≤ 254, P k := by
  apply range_step 253 P p253
  change P 254
  unfold P
  rw [rec_eq,a254]
  all_goals decide +kernel

private theorem p255 : ∀ k ≤ 255, P k := by
  apply range_step 254 P p254
  change P 255
  unfold P
  rw [rec_eq,a255]
  all_goals decide +kernel

private theorem p256 : ∀ k ≤ 256, P k := by
  apply range_step 255 P p255
  change P 256
  unfold P
  rw [rec_eq,a256]
  all_goals decide +kernel

private theorem p257 : ∀ k ≤ 257, P k := by
  apply range_step 256 P p256
  change P 257
  unfold P
  rw [rec_eq,a257]
  all_goals decide +kernel

private theorem p258 : ∀ k ≤ 258, P k := by
  apply range_step 257 P p257
  change P 258
  unfold P
  rw [rec_eq,a258]
  all_goals decide +kernel

private theorem p259 : ∀ k ≤ 259, P k := by
  apply range_step 258 P p258
  change P 259
  unfold P
  rw [rec_eq,a259]
  all_goals decide +kernel

private theorem p260 : ∀ k ≤ 260, P k := by
  apply range_step 259 P p259
  change P 260
  unfold P
  rw [rec_eq,a260]
  all_goals decide +kernel

private theorem p261 : ∀ k ≤ 261, P k := by
  apply range_step 260 P p260
  change P 261
  unfold P
  rw [rec_eq,a261]
  all_goals decide +kernel

private theorem p262 : ∀ k ≤ 262, P k := by
  apply range_step 261 P p261
  change P 262
  unfold P
  rw [rec_eq,a262]
  all_goals decide +kernel

private theorem p263 : ∀ k ≤ 263, P k := by
  apply range_step 262 P p262
  change P 263
  unfold P
  rw [rec_eq,a263]
  all_goals decide +kernel

private theorem p264 : ∀ k ≤ 264, P k := by
  apply range_step 263 P p263
  change P 264
  unfold P
  rw [rec_eq,a264]
  all_goals decide +kernel

private theorem p265 : ∀ k ≤ 265, P k := by
  apply range_step 264 P p264
  change P 265
  unfold P
  rw [rec_eq,a265]
  all_goals decide +kernel

private theorem p266 : ∀ k ≤ 266, P k := by
  apply range_step 265 P p265
  change P 266
  unfold P
  rw [rec_eq,a266]
  all_goals decide +kernel

private theorem p267 : ∀ k ≤ 267, P k := by
  apply range_step 266 P p266
  change P 267
  unfold P
  rw [rec_eq,a267]
  all_goals decide +kernel

private theorem p268 : ∀ k ≤ 268, P k := by
  apply range_step 267 P p267
  change P 268
  unfold P
  rw [rec_eq,a268]
  all_goals decide +kernel

private theorem p269 : ∀ k ≤ 269, P k := by
  apply range_step 268 P p268
  change P 269
  unfold P
  rw [rec_eq,a269]
  all_goals decide +kernel

private theorem p270 : ∀ k ≤ 270, P k := by
  apply range_step 269 P p269
  change P 270
  unfold P
  rw [rec_eq,a270]
  all_goals decide +kernel

private theorem p271 : ∀ k ≤ 271, P k := by
  apply range_step 270 P p270
  change P 271
  unfold P
  rw [rec_eq,a271]
  all_goals decide +kernel

private theorem p272 : ∀ k ≤ 272, P k := by
  apply range_step 271 P p271
  change P 272
  unfold P
  rw [rec_eq,a272]
  all_goals decide +kernel

private theorem p273 : ∀ k ≤ 273, P k := by
  apply range_step 272 P p272
  change P 273
  unfold P
  rw [rec_eq,a273]
  all_goals decide +kernel

private theorem p274 : ∀ k ≤ 274, P k := by
  apply range_step 273 P p273
  change P 274
  unfold P
  rw [rec_eq,a274]
  all_goals decide +kernel

private theorem p275 : ∀ k ≤ 275, P k := by
  apply range_step 274 P p274
  change P 275
  unfold P
  rw [rec_eq,a275]
  all_goals decide +kernel

private theorem p276 : ∀ k ≤ 276, P k := by
  apply range_step 275 P p275
  change P 276
  unfold P
  rw [rec_eq,a276]
  all_goals decide +kernel

private theorem p277 : ∀ k ≤ 277, P k := by
  apply range_step 276 P p276
  change P 277
  unfold P
  rw [rec_eq,a277]
  all_goals decide +kernel

private theorem p278 : ∀ k ≤ 278, P k := by
  apply range_step 277 P p277
  change P 278
  unfold P
  rw [rec_eq,a278]
  all_goals decide +kernel

private theorem p279 : ∀ k ≤ 279, P k := by
  apply range_step 278 P p278
  change P 279
  unfold P
  rw [rec_eq,a279]
  all_goals decide +kernel

private theorem p280 : ∀ k ≤ 280, P k := by
  apply range_step 279 P p279
  change P 280
  unfold P
  rw [rec_eq,a280]
  all_goals decide +kernel

private theorem p281 : ∀ k ≤ 281, P k := by
  apply range_step 280 P p280
  change P 281
  unfold P
  rw [rec_eq,a281]
  all_goals decide +kernel

private theorem p282 : ∀ k ≤ 282, P k := by
  apply range_step 281 P p281
  change P 282
  unfold P
  rw [rec_eq,a282]
  all_goals decide +kernel

private theorem p283 : ∀ k ≤ 283, P k := by
  apply range_step 282 P p282
  change P 283
  unfold P
  rw [rec_eq,a283]
  all_goals decide +kernel

private theorem p284 : ∀ k ≤ 284, P k := by
  apply range_step 283 P p283
  change P 284
  unfold P
  rw [rec_eq,a284]
  all_goals decide +kernel

private theorem p285 : ∀ k ≤ 285, P k := by
  apply range_step 284 P p284
  change P 285
  unfold P
  rw [rec_eq,a285]
  all_goals decide +kernel

private theorem p286 : ∀ k ≤ 286, P k := by
  apply range_step 285 P p285
  change P 286
  unfold P
  rw [rec_eq,a286]
  all_goals decide +kernel

private theorem p287 : ∀ k ≤ 287, P k := by
  apply range_step 286 P p286
  change P 287
  unfold P
  rw [rec_eq,a287]
  all_goals decide +kernel

private theorem p288 : ∀ k ≤ 288, P k := by
  apply range_step 287 P p287
  change P 288
  unfold P
  rw [rec_eq,a288]
  all_goals decide +kernel

private theorem p289 : ∀ k ≤ 289, P k := by
  apply range_step 288 P p288
  change P 289
  unfold P
  rw [rec_eq,a289]
  all_goals decide +kernel

private theorem p290 : ∀ k ≤ 290, P k := by
  apply range_step 289 P p289
  change P 290
  unfold P
  rw [rec_eq,a290]
  all_goals decide +kernel

private theorem p291 : ∀ k ≤ 291, P k := by
  apply range_step 290 P p290
  change P 291
  unfold P
  rw [rec_eq,a291]
  all_goals decide +kernel

private theorem p292 : ∀ k ≤ 292, P k := by
  apply range_step 291 P p291
  change P 292
  unfold P
  rw [rec_eq,a292]
  all_goals decide +kernel

private theorem p293 : ∀ k ≤ 293, P k := by
  apply range_step 292 P p292
  change P 293
  unfold P
  rw [rec_eq,a293]
  all_goals decide +kernel

private theorem p294 : ∀ k ≤ 294, P k := by
  apply range_step 293 P p293
  change P 294
  unfold P
  rw [rec_eq,a294]
  all_goals decide +kernel

private theorem p295 : ∀ k ≤ 295, P k := by
  apply range_step 294 P p294
  change P 295
  unfold P
  rw [rec_eq,a295]
  all_goals decide +kernel

private theorem p296 : ∀ k ≤ 296, P k := by
  apply range_step 295 P p295
  change P 296
  unfold P
  rw [rec_eq,a296]
  all_goals decide +kernel

private theorem p297 : ∀ k ≤ 297, P k := by
  apply range_step 296 P p296
  change P 297
  unfold P
  rw [rec_eq,a297]
  all_goals decide +kernel

private theorem p298 : ∀ k ≤ 298, P k := by
  apply range_step 297 P p297
  change P 298
  unfold P
  rw [rec_eq,a298]
  all_goals decide +kernel

private theorem p299 : ∀ k ≤ 299, P k := by
  apply range_step 298 P p298
  change P 299
  unfold P
  rw [rec_eq,a299]
  all_goals decide +kernel

private theorem p300 : ∀ k ≤ 300, P k := by
  apply range_step 299 P p299
  change P 300
  unfold P
  rw [rec_eq,a300]
  all_goals decide +kernel

private theorem p301 : ∀ k ≤ 301, P k := by
  apply range_step 300 P p300
  change P 301
  unfold P
  rw [rec_eq,a301]
  all_goals decide +kernel

private theorem p302 : ∀ k ≤ 302, P k := by
  apply range_step 301 P p301
  change P 302
  unfold P
  rw [rec_eq,a302]
  all_goals decide +kernel

private theorem p303 : ∀ k ≤ 303, P k := by
  apply range_step 302 P p302
  change P 303
  unfold P
  rw [rec_eq,a303]
  all_goals decide +kernel

private theorem p304 : ∀ k ≤ 304, P k := by
  apply range_step 303 P p303
  change P 304
  unfold P
  rw [rec_eq,a304]
  all_goals decide +kernel

private theorem p305 : ∀ k ≤ 305, P k := by
  apply range_step 304 P p304
  change P 305
  unfold P
  rw [rec_eq,a305]
  all_goals decide +kernel

private theorem p306 : ∀ k ≤ 306, P k := by
  apply range_step 305 P p305
  change P 306
  unfold P
  rw [rec_eq,a306]
  all_goals decide +kernel

private theorem p307 : ∀ k ≤ 307, P k := by
  apply range_step 306 P p306
  change P 307
  unfold P
  rw [rec_eq,a307]
  all_goals decide +kernel

private theorem p308 : ∀ k ≤ 308, P k := by
  apply range_step 307 P p307
  change P 308
  unfold P
  rw [rec_eq,a308]
  all_goals decide +kernel

private theorem p309 : ∀ k ≤ 309, P k := by
  apply range_step 308 P p308
  change P 309
  unfold P
  rw [rec_eq,a309]
  all_goals decide +kernel

private theorem p310 : ∀ k ≤ 310, P k := by
  apply range_step 309 P p309
  change P 310
  unfold P
  rw [rec_eq,a310]
  all_goals decide +kernel

private theorem p311 : ∀ k ≤ 311, P k := by
  apply range_step 310 P p310
  change P 311
  unfold P
  rw [rec_eq,a311]
  all_goals decide +kernel

private theorem p312 : ∀ k ≤ 312, P k := by
  apply range_step 311 P p311
  change P 312
  unfold P
  rw [rec_eq,a312]
  all_goals decide +kernel

private theorem p313 : ∀ k ≤ 313, P k := by
  apply range_step 312 P p312
  change P 313
  unfold P
  rw [rec_eq,a313]
  all_goals decide +kernel

private theorem p314 : ∀ k ≤ 314, P k := by
  apply range_step 313 P p313
  change P 314
  unfold P
  rw [rec_eq,a314]
  all_goals decide +kernel

private theorem p315 : ∀ k ≤ 315, P k := by
  apply range_step 314 P p314
  change P 315
  unfold P
  rw [rec_eq,a315]
  all_goals decide +kernel

private theorem p316 : ∀ k ≤ 316, P k := by
  apply range_step 315 P p315
  change P 316
  unfold P
  rw [rec_eq,a316]
  all_goals decide +kernel

private theorem p317 : ∀ k ≤ 317, P k := by
  apply range_step 316 P p316
  change P 317
  unfold P
  rw [rec_eq,a317]
  all_goals decide +kernel

private theorem p318 : ∀ k ≤ 318, P k := by
  apply range_step 317 P p317
  change P 318
  unfold P
  rw [rec_eq,a318]
  all_goals decide +kernel

private theorem p319 : ∀ k ≤ 319, P k := by
  apply range_step 318 P p318
  change P 319
  unfold P
  rw [rec_eq,a319]
  all_goals decide +kernel

private theorem p320 : ∀ k ≤ 320, P k := by
  apply range_step 319 P p319
  change P 320
  unfold P
  rw [rec_eq,a320]
  all_goals decide +kernel

private theorem p321 : ∀ k ≤ 321, P k := by
  apply range_step 320 P p320
  change P 321
  unfold P
  rw [rec_eq,a321]
  all_goals decide +kernel

private theorem p322 : ∀ k ≤ 322, P k := by
  apply range_step 321 P p321
  change P 322
  unfold P
  rw [rec_eq,a322]
  all_goals decide +kernel

private theorem p323 : ∀ k ≤ 323, P k := by
  apply range_step 322 P p322
  change P 323
  unfold P
  rw [rec_eq,a323]
  all_goals decide +kernel

private theorem p324 : ∀ k ≤ 324, P k := by
  apply range_step 323 P p323
  change P 324
  unfold P
  rw [rec_eq,a324]
  all_goals decide +kernel

private theorem p325 : ∀ k ≤ 325, P k := by
  apply range_step 324 P p324
  change P 325
  unfold P
  rw [rec_eq,a325]
  all_goals decide +kernel

private theorem p326 : ∀ k ≤ 326, P k := by
  apply range_step 325 P p325
  change P 326
  unfold P
  rw [rec_eq,a326]
  all_goals decide +kernel

private theorem p327 : ∀ k ≤ 327, P k := by
  apply range_step 326 P p326
  change P 327
  unfold P
  rw [rec_eq,a327]
  all_goals decide +kernel

private theorem p328 : ∀ k ≤ 328, P k := by
  apply range_step 327 P p327
  change P 328
  unfold P
  rw [rec_eq,a328]
  all_goals decide +kernel

private theorem p329 : ∀ k ≤ 329, P k := by
  apply range_step 328 P p328
  change P 329
  unfold P
  rw [rec_eq,a329]
  all_goals decide +kernel

private theorem p330 : ∀ k ≤ 330, P k := by
  apply range_step 329 P p329
  change P 330
  unfold P
  rw [rec_eq,a330]
  all_goals decide +kernel

private theorem p331 : ∀ k ≤ 331, P k := by
  apply range_step 330 P p330
  change P 331
  unfold P
  rw [rec_eq,a331]
  all_goals decide +kernel

private theorem p332 : ∀ k ≤ 332, P k := by
  apply range_step 331 P p331
  change P 332
  unfold P
  rw [rec_eq,a332]
  all_goals decide +kernel

private theorem p333 : ∀ k ≤ 333, P k := by
  apply range_step 332 P p332
  change P 333
  unfold P
  rw [rec_eq,a333]
  all_goals decide +kernel

private theorem p334 : ∀ k ≤ 334, P k := by
  apply range_step 333 P p333
  change P 334
  unfold P
  rw [rec_eq,a334]
  all_goals decide +kernel

private theorem p335 : ∀ k ≤ 335, P k := by
  apply range_step 334 P p334
  change P 335
  unfold P
  rw [rec_eq,a335]
  all_goals decide +kernel

private theorem p336 : ∀ k ≤ 336, P k := by
  apply range_step 335 P p335
  change P 336
  unfold P
  rw [rec_eq,a336]
  all_goals decide +kernel

private theorem p337 : ∀ k ≤ 337, P k := by
  apply range_step 336 P p336
  change P 337
  unfold P
  rw [rec_eq,a337]
  all_goals decide +kernel

private theorem p338 : ∀ k ≤ 338, P k := by
  apply range_step 337 P p337
  change P 338
  unfold P
  rw [rec_eq,a338]
  all_goals decide +kernel

private theorem p339 : ∀ k ≤ 339, P k := by
  apply range_step 338 P p338
  change P 339
  unfold P
  rw [rec_eq,a339]
  all_goals decide +kernel

private theorem p340 : ∀ k ≤ 340, P k := by
  apply range_step 339 P p339
  change P 340
  unfold P
  rw [rec_eq,a340]
  all_goals decide +kernel

private theorem p341 : ∀ k ≤ 341, P k := by
  apply range_step 340 P p340
  change P 341
  unfold P
  rw [rec_eq,a341]
  all_goals decide +kernel

private theorem p342 : ∀ k ≤ 342, P k := by
  apply range_step 341 P p341
  change P 342
  unfold P
  rw [rec_eq,a342]
  all_goals decide +kernel

private theorem p343 : ∀ k ≤ 343, P k := by
  apply range_step 342 P p342
  change P 343
  unfold P
  rw [rec_eq,a343]
  all_goals decide +kernel

private theorem p344 : ∀ k ≤ 344, P k := by
  apply range_step 343 P p343
  change P 344
  unfold P
  rw [rec_eq,a344]
  all_goals decide +kernel

private theorem p345 : ∀ k ≤ 345, P k := by
  apply range_step 344 P p344
  change P 345
  unfold P
  rw [rec_eq,a345]
  all_goals decide +kernel

private theorem p346 : ∀ k ≤ 346, P k := by
  apply range_step 345 P p345
  change P 346
  unfold P
  rw [rec_eq,a346]
  all_goals decide +kernel

private theorem p347 : ∀ k ≤ 347, P k := by
  apply range_step 346 P p346
  change P 347
  unfold P
  rw [rec_eq,a347]
  all_goals decide +kernel

private theorem p348 : ∀ k ≤ 348, P k := by
  apply range_step 347 P p347
  change P 348
  unfold P
  rw [rec_eq,a348]
  all_goals decide +kernel

private theorem p349 : ∀ k ≤ 349, P k := by
  apply range_step 348 P p348
  change P 349
  unfold P
  rw [rec_eq,a349]
  all_goals decide +kernel

private theorem p350 : ∀ k ≤ 350, P k := by
  apply range_step 349 P p349
  change P 350
  unfold P
  rw [rec_eq,a350]
  all_goals decide +kernel

private theorem p351 : ∀ k ≤ 351, P k := by
  apply range_step 350 P p350
  change P 351
  unfold P
  rw [rec_eq,a351]
  all_goals decide +kernel

private theorem p352 : ∀ k ≤ 352, P k := by
  apply range_step 351 P p351
  change P 352
  unfold P
  rw [rec_eq,a352]
  all_goals decide +kernel

private theorem p353 : ∀ k ≤ 353, P k := by
  apply range_step 352 P p352
  change P 353
  unfold P
  rw [rec_eq,a353]
  all_goals decide +kernel

private theorem p354 : ∀ k ≤ 354, P k := by
  apply range_step 353 P p353
  change P 354
  unfold P
  rw [rec_eq,a354]
  all_goals decide +kernel

private theorem p355 : ∀ k ≤ 355, P k := by
  apply range_step 354 P p354
  change P 355
  unfold P
  rw [rec_eq,a355]
  all_goals decide +kernel

private theorem p356 : ∀ k ≤ 356, P k := by
  apply range_step 355 P p355
  change P 356
  unfold P
  rw [rec_eq,a356]
  all_goals decide +kernel

private theorem p357 : ∀ k ≤ 357, P k := by
  apply range_step 356 P p356
  change P 357
  unfold P
  rw [rec_eq,a357]
  all_goals decide +kernel

private theorem p358 : ∀ k ≤ 358, P k := by
  apply range_step 357 P p357
  change P 358
  unfold P
  rw [rec_eq,a358]
  all_goals decide +kernel

private theorem p359 : ∀ k ≤ 359, P k := by
  apply range_step 358 P p358
  change P 359
  unfold P
  rw [rec_eq,a359]
  all_goals decide +kernel

private theorem p360 : ∀ k ≤ 360, P k := by
  apply range_step 359 P p359
  change P 360
  unfold P
  rw [rec_eq,a360]
  all_goals decide +kernel

private theorem p361 : ∀ k ≤ 361, P k := by
  apply range_step 360 P p360
  change P 361
  unfold P
  rw [rec_eq,a361]
  all_goals decide +kernel

private theorem p362 : ∀ k ≤ 362, P k := by
  apply range_step 361 P p361
  change P 362
  unfold P
  rw [rec_eq,a362]
  all_goals decide +kernel

private theorem p363 : ∀ k ≤ 363, P k := by
  apply range_step 362 P p362
  change P 363
  unfold P
  rw [rec_eq,a363]
  all_goals decide +kernel

private theorem p364 : ∀ k ≤ 364, P k := by
  apply range_step 363 P p363
  change P 364
  unfold P
  rw [rec_eq,a364]
  all_goals decide +kernel

private theorem p365 : ∀ k ≤ 365, P k := by
  apply range_step 364 P p364
  change P 365
  unfold P
  rw [rec_eq,a365]
  all_goals decide +kernel

private theorem p366 : ∀ k ≤ 366, P k := by
  apply range_step 365 P p365
  change P 366
  unfold P
  rw [rec_eq,a366]
  all_goals decide +kernel

private theorem p367 : ∀ k ≤ 367, P k := by
  apply range_step 366 P p366
  change P 367
  unfold P
  rw [rec_eq,a367]
  all_goals decide +kernel

private theorem p368 : ∀ k ≤ 368, P k := by
  apply range_step 367 P p367
  change P 368
  unfold P
  rw [rec_eq,a368]
  all_goals decide +kernel

private theorem p369 : ∀ k ≤ 369, P k := by
  apply range_step 368 P p368
  change P 369
  unfold P
  rw [rec_eq,a369]
  all_goals decide +kernel

private theorem p370 : ∀ k ≤ 370, P k := by
  apply range_step 369 P p369
  change P 370
  unfold P
  rw [rec_eq,a370]
  all_goals decide +kernel

private theorem p371 : ∀ k ≤ 371, P k := by
  apply range_step 370 P p370
  change P 371
  unfold P
  rw [rec_eq,a371]
  all_goals decide +kernel

private theorem p372 : ∀ k ≤ 372, P k := by
  apply range_step 371 P p371
  change P 372
  unfold P
  rw [rec_eq,a372]
  all_goals decide +kernel

private theorem p373 : ∀ k ≤ 373, P k := by
  apply range_step 372 P p372
  change P 373
  unfold P
  rw [rec_eq,a373]
  all_goals decide +kernel

private theorem p374 : ∀ k ≤ 374, P k := by
  apply range_step 373 P p373
  change P 374
  unfold P
  rw [rec_eq,a374]
  all_goals decide +kernel

private theorem p375 : ∀ k ≤ 375, P k := by
  apply range_step 374 P p374
  change P 375
  unfold P
  rw [rec_eq,a375]
  all_goals decide +kernel

private theorem p376 : ∀ k ≤ 376, P k := by
  apply range_step 375 P p375
  change P 376
  unfold P
  rw [rec_eq,a376]
  all_goals decide +kernel

private theorem p377 : ∀ k ≤ 377, P k := by
  apply range_step 376 P p376
  change P 377
  unfold P
  rw [rec_eq,a377]
  all_goals decide +kernel

private theorem p378 : ∀ k ≤ 378, P k := by
  apply range_step 377 P p377
  change P 378
  unfold P
  rw [rec_eq,a378]
  all_goals decide +kernel

private theorem p379 : ∀ k ≤ 379, P k := by
  apply range_step 378 P p378
  change P 379
  unfold P
  rw [rec_eq,a379]
  all_goals decide +kernel

private theorem p380 : ∀ k ≤ 380, P k := by
  apply range_step 379 P p379
  change P 380
  unfold P
  rw [rec_eq,a380]
  all_goals decide +kernel

private theorem p381 : ∀ k ≤ 381, P k := by
  apply range_step 380 P p380
  change P 381
  unfold P
  rw [rec_eq,a381]
  all_goals decide +kernel

private theorem p382 : ∀ k ≤ 382, P k := by
  apply range_step 381 P p381
  change P 382
  unfold P
  rw [rec_eq,a382]
  all_goals decide +kernel

private theorem p383 : ∀ k ≤ 383, P k := by
  apply range_step 382 P p382
  change P 383
  unfold P
  rw [rec_eq,a383]
  all_goals decide +kernel

private theorem p384 : ∀ k ≤ 384, P k := by
  apply range_step 383 P p383
  change P 384
  unfold P
  rw [rec_eq,a384]
  all_goals decide +kernel

private theorem p385 : ∀ k ≤ 385, P k := by
  apply range_step 384 P p384
  change P 385
  unfold P
  rw [rec_eq,a385]
  all_goals decide +kernel

private theorem p386 : ∀ k ≤ 386, P k := by
  apply range_step 385 P p385
  change P 386
  unfold P
  rw [rec_eq,a386]
  all_goals decide +kernel

private theorem p387 : ∀ k ≤ 387, P k := by
  apply range_step 386 P p386
  change P 387
  unfold P
  rw [rec_eq,a387]
  all_goals decide +kernel

private theorem p388 : ∀ k ≤ 388, P k := by
  apply range_step 387 P p387
  change P 388
  unfold P
  rw [rec_eq,a388]
  all_goals decide +kernel

private theorem p389 : ∀ k ≤ 389, P k := by
  apply range_step 388 P p388
  change P 389
  unfold P
  rw [rec_eq,a389]
  all_goals decide +kernel

private theorem p390 : ∀ k ≤ 390, P k := by
  apply range_step 389 P p389
  change P 390
  unfold P
  rw [rec_eq,a390]
  all_goals decide +kernel

private theorem p391 : ∀ k ≤ 391, P k := by
  apply range_step 390 P p390
  change P 391
  unfold P
  rw [rec_eq,a391]
  all_goals decide +kernel

private theorem p392 : ∀ k ≤ 392, P k := by
  apply range_step 391 P p391
  change P 392
  unfold P
  rw [rec_eq,a392]
  all_goals decide +kernel

private theorem p393 : ∀ k ≤ 393, P k := by
  apply range_step 392 P p392
  change P 393
  unfold P
  rw [rec_eq,a393]
  all_goals decide +kernel

private theorem p394 : ∀ k ≤ 394, P k := by
  apply range_step 393 P p393
  change P 394
  unfold P
  rw [rec_eq,a394]
  all_goals decide +kernel

private theorem p395 : ∀ k ≤ 395, P k := by
  apply range_step 394 P p394
  change P 395
  unfold P
  rw [rec_eq,a395]
  all_goals decide +kernel

private theorem p396 : ∀ k ≤ 396, P k := by
  apply range_step 395 P p395
  change P 396
  unfold P
  rw [rec_eq,a396]
  all_goals decide +kernel

private theorem p397 : ∀ k ≤ 397, P k := by
  apply range_step 396 P p396
  change P 397
  unfold P
  rw [rec_eq,a397]
  all_goals decide +kernel

private theorem p398 : ∀ k ≤ 398, P k := by
  apply range_step 397 P p397
  change P 398
  unfold P
  rw [rec_eq,a398]
  all_goals decide +kernel

private theorem p399 : ∀ k ≤ 399, P k := by
  apply range_step 398 P p398
  change P 399
  unfold P
  rw [rec_eq,a399]
  all_goals decide +kernel

private theorem p400 : ∀ k ≤ 400, P k := by
  apply range_step 399 P p399
  change P 400
  unfold P
  rw [rec_eq,a400]
  all_goals decide +kernel

private theorem p401 : ∀ k ≤ 401, P k := by
  apply range_step 400 P p400
  change P 401
  unfold P
  rw [rec_eq,a401]
  all_goals decide +kernel

private theorem p402 : ∀ k ≤ 402, P k := by
  apply range_step 401 P p401
  change P 402
  unfold P
  rw [rec_eq,a402]
  all_goals decide +kernel

private theorem p403 : ∀ k ≤ 403, P k := by
  apply range_step 402 P p402
  change P 403
  unfold P
  rw [rec_eq,a403]
  all_goals decide +kernel

private theorem p404 : ∀ k ≤ 404, P k := by
  apply range_step 403 P p403
  change P 404
  unfold P
  rw [rec_eq,a404]
  all_goals decide +kernel

private theorem p405 : ∀ k ≤ 405, P k := by
  apply range_step 404 P p404
  change P 405
  unfold P
  rw [rec_eq,a405]
  all_goals decide +kernel

private theorem p406 : ∀ k ≤ 406, P k := by
  apply range_step 405 P p405
  change P 406
  unfold P
  rw [rec_eq,a406]
  all_goals decide +kernel

private theorem p407 : ∀ k ≤ 407, P k := by
  apply range_step 406 P p406
  change P 407
  unfold P
  rw [rec_eq,a407]
  all_goals decide +kernel

private theorem p408 : ∀ k ≤ 408, P k := by
  apply range_step 407 P p407
  change P 408
  unfold P
  rw [rec_eq,a408]
  all_goals decide +kernel

private theorem p409 : ∀ k ≤ 409, P k := by
  apply range_step 408 P p408
  change P 409
  unfold P
  rw [rec_eq,a409]
  all_goals decide +kernel

private theorem p410 : ∀ k ≤ 410, P k := by
  apply range_step 409 P p409
  change P 410
  unfold P
  rw [rec_eq,a410]
  all_goals decide +kernel

private theorem p411 : ∀ k ≤ 411, P k := by
  apply range_step 410 P p410
  change P 411
  unfold P
  rw [rec_eq,a411]
  all_goals decide +kernel

private theorem p412 : ∀ k ≤ 412, P k := by
  apply range_step 411 P p411
  change P 412
  unfold P
  rw [rec_eq,a412]
  all_goals decide +kernel

private theorem p413 : ∀ k ≤ 413, P k := by
  apply range_step 412 P p412
  change P 413
  unfold P
  rw [rec_eq,a413]
  all_goals decide +kernel

private theorem p414 : ∀ k ≤ 414, P k := by
  apply range_step 413 P p413
  change P 414
  unfold P
  rw [rec_eq,a414]
  all_goals decide +kernel

private theorem p415 : ∀ k ≤ 415, P k := by
  apply range_step 414 P p414
  change P 415
  unfold P
  rw [rec_eq,a415]
  all_goals decide +kernel

private theorem p416 : ∀ k ≤ 416, P k := by
  apply range_step 415 P p415
  change P 416
  unfold P
  rw [rec_eq,a416]
  all_goals decide +kernel

private theorem p417 : ∀ k ≤ 417, P k := by
  apply range_step 416 P p416
  change P 417
  unfold P
  rw [rec_eq,a417]
  all_goals decide +kernel

private theorem p418 : ∀ k ≤ 418, P k := by
  apply range_step 417 P p417
  change P 418
  unfold P
  rw [rec_eq,a418]
  all_goals decide +kernel

private theorem p419 : ∀ k ≤ 419, P k := by
  apply range_step 418 P p418
  change P 419
  unfold P
  rw [rec_eq,a419]
  all_goals decide +kernel

private theorem p420 : ∀ k ≤ 420, P k := by
  apply range_step 419 P p419
  change P 420
  unfold P
  rw [rec_eq,a420]
  all_goals decide +kernel

private theorem p421 : ∀ k ≤ 421, P k := by
  apply range_step 420 P p420
  change P 421
  unfold P
  rw [rec_eq,a421]
  all_goals decide +kernel

private theorem p422 : ∀ k ≤ 422, P k := by
  apply range_step 421 P p421
  change P 422
  unfold P
  rw [rec_eq,a422]
  all_goals decide +kernel

private theorem p423 : ∀ k ≤ 423, P k := by
  apply range_step 422 P p422
  change P 423
  unfold P
  rw [rec_eq,a423]
  all_goals decide +kernel

private theorem p424 : ∀ k ≤ 424, P k := by
  apply range_step 423 P p423
  change P 424
  unfold P
  rw [rec_eq,a424]
  all_goals decide +kernel

private theorem p425 : ∀ k ≤ 425, P k := by
  apply range_step 424 P p424
  change P 425
  unfold P
  rw [rec_eq,a425]
  all_goals decide +kernel

private theorem p426 : ∀ k ≤ 426, P k := by
  apply range_step 425 P p425
  change P 426
  unfold P
  rw [rec_eq,a426]
  all_goals decide +kernel

private theorem p427 : ∀ k ≤ 427, P k := by
  apply range_step 426 P p426
  change P 427
  unfold P
  rw [rec_eq,a427]
  all_goals decide +kernel

private theorem p428 : ∀ k ≤ 428, P k := by
  apply range_step 427 P p427
  change P 428
  unfold P
  rw [rec_eq,a428]
  all_goals decide +kernel

private theorem p429 : ∀ k ≤ 429, P k := by
  apply range_step 428 P p428
  change P 429
  unfold P
  rw [rec_eq,a429]
  all_goals decide +kernel

private theorem p430 : ∀ k ≤ 430, P k := by
  apply range_step 429 P p429
  change P 430
  unfold P
  rw [rec_eq,a430]
  all_goals decide +kernel

private theorem p431 : ∀ k ≤ 431, P k := by
  apply range_step 430 P p430
  change P 431
  unfold P
  rw [rec_eq,a431]
  all_goals decide +kernel

private theorem p432 : ∀ k ≤ 432, P k := by
  apply range_step 431 P p431
  change P 432
  unfold P
  rw [rec_eq,a432]
  all_goals decide +kernel

private theorem p433 : ∀ k ≤ 433, P k := by
  apply range_step 432 P p432
  change P 433
  unfold P
  rw [rec_eq,a433]
  all_goals decide +kernel

private theorem p434 : ∀ k ≤ 434, P k := by
  apply range_step 433 P p433
  change P 434
  unfold P
  rw [rec_eq,a434]
  all_goals decide +kernel

private theorem p435 : ∀ k ≤ 435, P k := by
  apply range_step 434 P p434
  change P 435
  unfold P
  rw [rec_eq,a435]
  all_goals decide +kernel

private theorem p436 : ∀ k ≤ 436, P k := by
  apply range_step 435 P p435
  change P 436
  unfold P
  rw [rec_eq,a436]
  all_goals decide +kernel

private theorem p437 : ∀ k ≤ 437, P k := by
  apply range_step 436 P p436
  change P 437
  unfold P
  rw [rec_eq,a437]
  all_goals decide +kernel

private theorem p438 : ∀ k ≤ 438, P k := by
  apply range_step 437 P p437
  change P 438
  unfold P
  rw [rec_eq,a438]
  all_goals decide +kernel

private theorem p439 : ∀ k ≤ 439, P k := by
  apply range_step 438 P p438
  change P 439
  unfold P
  rw [rec_eq,a439]
  all_goals decide +kernel

private theorem p440 : ∀ k ≤ 440, P k := by
  apply range_step 439 P p439
  change P 440
  unfold P
  rw [rec_eq,a440]
  all_goals decide +kernel

private theorem p441 : ∀ k ≤ 441, P k := by
  apply range_step 440 P p440
  change P 441
  unfold P
  rw [rec_eq,a441]
  all_goals decide +kernel

private theorem p442 : ∀ k ≤ 442, P k := by
  apply range_step 441 P p441
  change P 442
  unfold P
  rw [rec_eq,a442]
  all_goals decide +kernel

private theorem p443 : ∀ k ≤ 443, P k := by
  apply range_step 442 P p442
  change P 443
  unfold P
  rw [rec_eq,a443]
  all_goals decide +kernel

private theorem p444 : ∀ k ≤ 444, P k := by
  apply range_step 443 P p443
  change P 444
  unfold P
  rw [rec_eq,a444]
  all_goals decide +kernel

private theorem p445 : ∀ k ≤ 445, P k := by
  apply range_step 444 P p444
  change P 445
  unfold P
  rw [rec_eq,a445]
  all_goals decide +kernel

theorem full : ∀ k ≤ 445, k ∈ recordsThrough k ↔ k ∈ (#[1,4,10,16,37,58,64,130,148,232,256,445] : Array Nat) := p445
end RecordCertificate

theorem OMA.solution : OMA.R_oeis_a395008_R1.H1 := RecordCertificate.full
