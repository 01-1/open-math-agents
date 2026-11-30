import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1

/-!
Case `M 2 0 = ?B` or `?C` of the four-state tree enumeration. Every machine of the class is in one of
four situations: all eight transitions are defined (the one-state reader pair works); a guarded
segment repeats within 107 steps (excluded by hypothesis); it is one of the 5 listed tables;
or it has a FAR reader pair, given explicitly and checked by the kernel.

The table, position, guarded-segment and repetition machinery (everything up to
`findRepAux_sound`) and the shape of the tree walk come from the merged proof
`BusyBeaver.BB_4.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1` by @pageman, with certificates by
@hyprspacecoyote. The case split is the reduction by @zacb03. New here: the hypotheses are
joined with the negated FAR conclusion, so every leaf ends in `False`; leaf certificates are
reader pairs in the statement's own form; the advice is one packed number per root.
-/
-- Credit: @lorenzopi
namespace OMA.BB4C0BC

open Turing Turing.BusyBeaver

abbrev Symbol := Fin 2
abbrev State := Fin 4
abbrev Key := State × Symbol
abbrev Machine4 := Machine Symbol State

structure Move where
  state : State
  write : Symbol
  left : Bool
  deriving DecidableEq

structure Table where
  t00 : Option Move
  t01 : Option Move
  t10 : Option Move
  t11 : Option Move
  t20 : Option Move
  t21 : Option Move
  t30 : Option Move
  t31 : Option Move
  deriving DecidableEq

def Table.empty : Table := ⟨none, none, none, none, none, none, none, none⟩

def Table.get (tb : Table) (q : State) (a : Symbol) : Option Move :=
  match q.val, a.val with
  | 0, 0 => tb.t00
  | 0, _ => tb.t01
  | 1, 0 => tb.t10
  | 1, _ => tb.t11
  | 2, 0 => tb.t20
  | 2, _ => tb.t21
  | _, 0 => tb.t30
  | _, _ => tb.t31

def Table.set (tb : Table) (q : State) (a : Symbol) (m : Move) : Table :=
  match q.val, a.val with
  | 0, 0 => { tb with t00 := some m }
  | 0, _ => { tb with t01 := some m }
  | 1, 0 => { tb with t10 := some m }
  | 1, _ => { tb with t11 := some m }
  | 2, 0 => { tb with t20 := some m }
  | 2, _ => { tb with t21 := some m }
  | _, 0 => { tb with t30 := some m }
  | _, _ => { tb with t31 := some m }

def Move.flip (m : Move) : Move := { m with left := !m.left }

def Table.flip (tb : Table) : Table :=
  ⟨tb.t00.map Move.flip, tb.t01.map Move.flip,
   tb.t10.map Move.flip, tb.t11.map Move.flip,
   tb.t20.map Move.flip, tb.t21.map Move.flip,
   tb.t30.map Move.flip, tb.t31.map Move.flip⟩

theorem Table.get_set_self (tb : Table) (q : State) (a : Symbol) (m : Move) :
    (tb.set q a m).get q a = some m := by
  fin_cases q <;> fin_cases a <;> rfl

theorem Table.get_set_ne (tb : Table) {q q' : State} {a a' : Symbol} (m : Move)
    (h : (q', a') ≠ (q, a)) : (tb.set q a m).get q' a' = tb.get q' a' := by
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    first | rfl | exact absurd rfl h

theorem Table.get_flip (tb : Table) (q : State) (a : Symbol) :
    tb.flip.get q a = (tb.get q a).map Move.flip := by
  fin_cases q <;> fin_cases a <;> rfl

structure Position where
  state : State
  ls : List Symbol
  head : Symbol
  rs : List Symbol
  deriving DecidableEq

def startPos : Position := ⟨0, [], 0, []⟩

def push (a : Symbol) (xs : List Symbol) : List Symbol :=
  match a.val, xs with
  | 0, [] => []
  | _, xs => a :: xs

def symHead : List Symbol → Symbol
  | [] => 0
  | x :: _ => x

theorem symHead_eq_headI (xs : List Symbol) : symHead xs = xs.headI := by
  cases xs <;> rfl

def listEq : List Symbol → List Symbol → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x.val y.val && listEq xs ys
  | _, _ => false

theorem listEq_eq_true {xs ys : List Symbol} (h : listEq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [listEq] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [listEq] at h
    | cons y ys =>
      simp only [listEq, Bool.and_eq_true] at h
      rw [Fin.ext (Nat.eq_of_beq_eq_true h.1), ih h.2]

def Position.move (c : Position) (m : Move) : Position :=
  if m.left then ⟨m.state, c.ls.tail, symHead c.ls, push m.write c.rs⟩
  else ⟨m.state, push m.write c.ls, symHead c.rs, c.rs.tail⟩

def Position.flip (c : Position) : Position := ⟨c.state, c.rs, c.head, c.ls⟩

theorem flip_move (c : Position) (m : Move) :
    (c.move m).flip = c.flip.move m.flip := by
  cases m with | mk q a d => cases d <;> rfl

theorem mk_push (a : Symbol) (xs : List Symbol) :
    ListBlank.mk (push a xs) = (ListBlank.mk xs).cons a := by
  fin_cases a
  · cases xs with
    | nil => exact (ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))).symm
    | cons x xs => exact (ListBlank.cons_mk 0 (x :: xs)).symm
  · exact (ListBlank.cons_mk 1 xs).symm

def Position.view (c : Position) : Cfg Symbol State :=
  ⟨some c.state, ⟨c.head, ListBlank.mk c.ls, ListBlank.mk c.rs⟩⟩

theorem view_start : startPos.view = Machine.init [] := rfl

def Move.command (m : Move) : Option (Option State × Stmt Symbol) :=
  some (some m.state, Stmt.write m.write (if m.left then Dir.left else Dir.right))

def Matches (M : Machine4) (tb : Table) : Prop :=
  ∀ q a m, tb.get q a = some m → M q a = m.command

theorem matches_set {M : Machine4} {tb : Table} {q : State} {a : Symbol} {m : Move}
    (hm : Matches M tb) (h : M q a = m.command) : Matches M (tb.set q a m) := by
  intro q' a' m' hh
  by_cases e : (q', a') = (q, a)
  · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    rw [Table.get_set_self] at hh
    exact (Option.some.inj hh) ▸ h
  · rw [Table.get_set_ne tb m e] at hh
    exact hm q' a' m' hh

theorem step_move {M : Machine4} {tb : Table} (hm : Matches M tb) (c : Position) (m : Move)
    (h : tb.get c.state c.head = some m) :
    M.step c.view = some (c.move m).view := by
  have he := hm c.state c.head m h
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view, Machine.step, he, Move.command, Position.move,
      Tape.write, Tape.move, mk_push, symHead_eq_headI]

theorem multi_succ_front (M : Machine4) (c : Cfg Symbol State) (k : ℕ) :
    M.multiStep c (k + 1) = (M.step c).bind (fun c' => M.multiStep c' k) := by
  induction k with
  | zero => rw [Machine.multiStep_one]; cases M.step c <;> rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, ih]
    cases h : M.step c with
    | none => rfl
    | some d => simp [Machine.multiStep_succ]

-- ============================================================
-- Guarded repeatable-segment checker
-- ============================================================

def takePad : ℕ → List Symbol → List Symbol
  | 0, _ => []
  | k + 1, [] => 0 :: takePad k []
  | k + 1, x :: xs => x :: takePad k xs

theorem takePad_foldr_drop (k : ℕ) (xs : List Symbol) :
    (takePad k xs).foldr ListBlank.cons (ListBlank.mk (xs.drop k)) = ListBlank.mk xs := by
  induction k generalizing xs with
  | zero => simp [takePad]
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [takePad, List.foldr_cons, List.drop_nil]
      have h0 := ih []
      simp only [List.drop_nil] at h0
      rw [h0]
      exact ListBlank.cons_head_tail (ListBlank.mk [])
    | cons x xs =>
      simp only [takePad, List.foldr_cons, List.drop_succ_cons]
      rw [ih xs, ListBlank.cons_mk]

def runGuardedLeft (tb : Table) : ℕ → State → Symbol → List Symbol → List Symbol →
    Option (State × Symbol × List Symbol × List Symbol)
  | 0, q, a, near, rs => some (q, a, near, rs)
  | k + 1, q, a, near, rs =>
    match tb.get q a with
    | none => none
    | some m =>
      if m.left then
        match near with
        | [] => none
        | a' :: near' => runGuardedLeft tb k m.state a' near' (push m.write rs)
      else
        runGuardedLeft tb k m.state (symHead rs) (m.write :: near) rs.tail

def checkGuardedLeft (tb : Table) (p : ℕ) (q : State) (a : Symbol)
    (near rs : List Symbol) : Bool :=
  match runGuardedLeft tb p q a near rs with
  | none => false
  | some (q', a', near', rs') =>
    Nat.beq q'.val q.val && Nat.beq a'.val a.val && listEq rs' rs &&
      listEq (near'.take near.length) near && Nat.ble near.length near'.length

theorem runGuardedLeft_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (p : ℕ) (q : State) (a : Symbol) (near rs : List Symbol)
    {q' : State} {a' : Symbol} {near' rs' : List Symbol}
    (h : runGuardedLeft tb p q a near rs = some (q', a', near', rs'))
    (tail : ListBlank Symbol) :
    M.multiStep ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ p =
      some ⟨some q', ⟨a', near'.foldr ListBlank.cons tail, ListBlank.mk rs'⟩⟩ := by
  induction p generalizing q a near rs with
  | zero =>
    simp only [runGuardedLeft, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    cases ht : tb.get q a with
    | none => simp [ht] at h
    | some m =>
      simp only [ht] at h
      have hM := hm q a m ht
      rw [multi_succ_front]
      cases hd : m.left with
      | true =>
        simp only [hd, ↓reduceIte] at h
        cases near with
        | nil => simp at h
        | cons x xs =>
          simp only at h
          have hstep : M.step ⟨some q, ⟨a, (x :: xs).foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ =
              some ⟨some m.state, ⟨x, xs.foldr ListBlank.cons tail, ListBlank.mk (push m.write rs)⟩⟩ := by
            simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, mk_push]
          rw [hstep, Option.bind_some]
          exact ih m.state x xs (push m.write rs) h
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : M.step ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ =
            some ⟨some m.state, ⟨symHead rs, (m.write :: near).foldr ListBlank.cons tail, ListBlank.mk rs.tail⟩⟩ := by
          simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, symHead_eq_headI]
        rw [hstep, Option.bind_some]
        exact ih m.state (symHead rs) (m.write :: near) rs.tail h

theorem runGuardedRight_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (p : ℕ) (q : State) (a : Symbol) (near ls : List Symbol)
    {q' : State} {a' : Symbol} {near' ls' : List Symbol}
    (h : runGuardedLeft tb.flip p q a near ls = some (q', a', near', ls'))
    (tail : ListBlank Symbol) :
    M.multiStep ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q', ⟨a', ListBlank.mk ls', near'.foldr ListBlank.cons tail⟩⟩ := by
  induction p generalizing q a near ls with
  | zero =>
    simp only [runGuardedLeft, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    rw [Table.get_flip] at h
    cases ht : tb.get q a with
    | none => simp [ht] at h
    | some m =>
      simp only [ht, Option.map_some] at h
      have hM := hm q a m ht
      rw [multi_succ_front]
      cases hd : m.left with
      | false =>
        simp only [Move.flip, hd, Bool.not_false, ↓reduceIte] at h
        cases near with
        | nil => simp at h
        | cons x xs =>
          simp only at h
          have hstep : M.step ⟨some q, ⟨a, ListBlank.mk ls, (x :: xs).foldr ListBlank.cons tail⟩⟩ =
              some ⟨some m.state, ⟨x, ListBlank.mk (push m.write ls), xs.foldr ListBlank.cons tail⟩⟩ := by
            simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, mk_push]
          rw [hstep, Option.bind_some]
          exact ih m.state x xs (push m.write ls) h
      | true =>
        simp only [Move.flip, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : M.step ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ =
            some ⟨some m.state, ⟨symHead ls, ListBlank.mk ls.tail, (m.write :: near).foldr ListBlank.cons tail⟩⟩ := by
          simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, symHead_eq_headI]
        rw [hstep, Option.bind_some]
        exact ih m.state (symHead ls) (m.write :: near) ls.tail h

theorem foldr_append (xs ys : List Symbol) (tail : ListBlank Symbol) :
    (xs ++ ys).foldr ListBlank.cons tail = xs.foldr ListBlank.cons (ys.foldr ListBlank.cons tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem checkGuardedLeft_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    {p : ℕ} {q : State} {a : Symbol} {near rs : List Symbol}
    (h : checkGuardedLeft tb p q a near rs = true) (tail : ListBlank Symbol) :
    ∃ tail', M.multiStep ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ p =
      some ⟨some q, ⟨a, near.foldr ListBlank.cons tail', ListBlank.mk rs⟩⟩ := by
  unfold checkGuardedLeft at h
  cases hr : runGuardedLeft tb p q a near rs with
  | none => simp [hr] at h
  | some res =>
    rcases res with ⟨q', a', near', rs'⟩
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq, ha⟩, hrs⟩, htake⟩, _⟩ := h
    have hq' : q' = q := Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha' : a' = a := Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hrs' : rs' = rs := listEq_eq_true hrs
    have htake' : near'.take near.length = near := listEq_eq_true htake
    subst hq'; subst ha'; subst hrs'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail, ?_⟩
    rw [runGuardedLeft_sound hm p q' a' near rs' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs => rw [← List.take_append_drop near.length near']
    rw [htake']

theorem checkGuardedRight_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    {p : ℕ} {q : State} {a : Symbol} {near ls : List Symbol}
    (h : checkGuardedLeft tb.flip p q a near ls = true) (tail : ListBlank Symbol) :
    ∃ tail', M.multiStep ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail'⟩⟩ := by
  unfold checkGuardedLeft at h
  cases hr : runGuardedLeft tb.flip p q a near ls with
  | none => simp [hr] at h
  | some res =>
    rcases res with ⟨q', a', near', ls'⟩
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq, ha⟩, hls⟩, htake⟩, _⟩ := h
    have hq' : q' = q := Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha' : a' = a := Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hls' : ls' = ls := listEq_eq_true hls
    have htake' : near'.take near.length = near := listEq_eq_true htake
    subst hq'; subst ha'; subst hls'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail, ?_⟩
    rw [runGuardedRight_sound hm p q' a' near ls' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs => rw [← List.take_append_drop near.length near']
    rw [htake']

structure HistItem where
  step : ℕ
  pos : ℕ
  c : Position

def findRepAux (tb : Table) (cur : HistItem) (minp maxp : ℕ) : List HistItem → Bool
  | [] => false
  | hi :: rest =>
    let minp' := if Nat.ble minp hi.pos then minp else hi.pos
    let maxp' := if Nat.ble maxp hi.pos then hi.pos else maxp
    let ok :=
      if Nat.ble (hi.step + 1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val then
        let p := cur.step - hi.step
        let leftOk :=
          if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
            let dL := hi.pos - minp'
            let near := takePad dL hi.c.ls
            if listEq (takePad dL cur.c.ls) near then
              checkGuardedLeft tb p hi.c.state hi.c.head near hi.c.rs
            else false
          else false
        if leftOk then true
        else if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
          let dR := maxp' - hi.pos
          let near := takePad dR hi.c.rs
          if listEq (takePad dR cur.c.rs) near then
            checkGuardedLeft tb.flip p hi.c.state hi.c.head near hi.c.ls
          else false
        else false
      else false
    if ok then true else findRepAux tb cur minp' maxp' rest

def findRep (tb : Table) (cur : HistItem) (prev : List HistItem) : Bool :=
  findRepAux tb cur 1000 0 prev

def HistValid (M : Machine4) (hist : List HistItem) : Prop :=
  ∀ h ∈ hist, h.step ≤ 107 ∧ M.multiStep (Machine.init []) h.step = some h.c.view

def NoRepeatHyp (M : Machine4) : Prop :=
  ∀ (i p : ℕ) (q : State) (a : Symbol) (side : Bool)
      (near : List Symbol) (fixed : ListBlank Symbol), 0 < p → i + p ≤ 107 →
    let cfg := fun tail : ListBlank Symbol =>
      let free := near.foldr ListBlank.cons tail
      (⟨some q, if side then ⟨a, free, fixed⟩ else ⟨a, fixed, free⟩⟩ : Cfg Symbol State)
    (∃ tail, M.multiStep (Machine.init []) i = some (cfg tail)) →
    ¬ ∀ tail, ∃ tail', M.multiStep (cfg tail) p = some (cfg tail')

theorem findRepAux_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (hLoop : NoRepeatHyp M) {cur : HistItem} {prev : List HistItem}
    (hcur : cur.step ≤ 107) (hvalid : HistValid M prev)
    {minp maxp : ℕ} (h : findRepAux tb cur minp maxp prev = true) : False := by
  induction prev generalizing minp maxp with
  | nil => simp [findRepAux] at h
  | cons hi rest ih =>
    unfold findRepAux at h
    dsimp only at h
    set minp' := if Nat.ble minp hi.pos then minp else hi.pos
    set maxp' := if Nat.ble maxp hi.pos then hi.pos else maxp
    by_cases hcond : (Nat.ble (hi.step + 1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val) = true
    · simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq_true_eq] at hcond
      have ⟨hstep_hi, hrun_hi⟩ := hvalid hi (List.mem_cons_self ..)
      have hp_pos : 0 < cur.step - hi.step := by omega
      have hp_le : hi.step + (cur.step - hi.step) ≤ 107 := by omega
      by_cases hleft : (if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
          if listEq (takePad (hi.pos - minp') cur.c.ls) (takePad (hi.pos - minp') hi.c.ls) then
            checkGuardedLeft tb (cur.step - hi.step) hi.c.state hi.c.head (takePad (hi.pos - minp') hi.c.ls) hi.c.rs
          else false else false) = true
      · split at hleft
        · split at hleft
          · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head true
              (takePad (hi.pos - minp') hi.c.ls) (ListBlank.mk hi.c.rs)
              hp_pos hp_le
              ⟨ListBlank.mk (hi.c.ls.drop (hi.pos - minp')), by
                simpa [Position.view, takePad_foldr_drop] using hrun_hi⟩
              (checkGuardedLeft_sound hm hleft)
          · contradiction
        · contradiction
      · simp only [hleft, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hright : (if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
            if listEq (takePad (maxp' - hi.pos) cur.c.rs) (takePad (maxp' - hi.pos) hi.c.rs) then
              checkGuardedLeft tb.flip (cur.step - hi.step) hi.c.state hi.c.head (takePad (maxp' - hi.pos) hi.c.rs) hi.c.ls
            else false else false) = true
        · split at hright
          · split at hright
            · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head false
                (takePad (maxp' - hi.pos) hi.c.rs) (ListBlank.mk hi.c.ls)
                hp_pos hp_le
                ⟨ListBlank.mk (hi.c.rs.drop (maxp' - hi.pos)), by
                  simpa [Position.view, takePad_foldr_drop] using hrun_hi⟩
                (checkGuardedRight_sound hm hright)
            · contradiction
          · contradiction
        · simp only [hright, Bool.false_eq_true, ↓reduceIte] at h
          exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h


-- ============================================================
-- The step's hypotheses, with the FAR conclusion negated
-- ============================================================

/-- The encoding used by the step statement for its excluded machines. -/
def entry (z : ℕ) : Machine4 := fun r s =>
  let k := z / 17 ^ (2 * r.val + s.val) % 17
  if k = 16 then none
  else some (some (Fin.ofNat 4 (k / 4)),
    .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))

def listed : List ℕ :=
  [3268076724, 6734875946, 6734876082, 6734876116, 6746235074]

/-- The second disjunct of the step's conclusion: a FAR reader pair. -/
def FarConclusion (M : Machine4) : Prop :=
  ∃ (n m : ℕ) (x : Fin n) (y : Fin m) (L : Fin 2 → Fin n → Fin n)
      (R : Fin 2 → Fin m → Fin m) (S : Fin 4 → Fin 2 → Fin n → Fin m → Bool),
      L 0 x = x ∧ R 0 y = y ∧ S 0 0 x y = true ∧
      ∀ q a s t i j, S q a (L s i) (R t j) = true →
        ∃ r w d, M q a = some (some r, Stmt.write w d) ∧
          (match d with
           | .left => S r s i (R w (R t j))
           | .right => S r t (L w (L s i)) j) = true

def UsedHyp (M : Machine4) : Prop :=
  ∀ q a, (∃ i < 107, ∃ t : Tape Symbol,
      M.multiStep (Machine.init []) i = some ⟨some q, t⟩ ∧ t.head = a) ↔
      ∃ q' z, M q a = some (some q', z)

def GoodMachine (M : Machine4) : Prop :=
  (∃ q t, M.multiStep (Machine.init []) 107 = some ⟨some q, t⟩) ∧
  (∀ q a, M q a = none ∨ ∃ q' z, M q a = some (some q', z)) ∧
  UsedHyp M ∧
  NoRepeatHyp M ∧
  (∀ z ∈ listed, M ≠ entry z) ∧
  ¬ FarConclusion M

-- ============================================================
-- Leaf certificates
-- ============================================================

/-- Every transition is defined: the one-state reader pair accepting everything works. -/
def fullOK (tb : Table) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a => (tb.get q a).isSome

theorem far_of_full {M : Machine4} {tb : Table} (hm : Matches M tb) (h : fullOK tb = true) :
    FarConclusion M := by
  refine ⟨1, 1, 0, 0, fun _ _ => 0, fun _ _ => 0, fun _ _ _ _ => true, rfl, rfl, rfl, ?_⟩
  intro q a s t i j _
  have hq : (tb.get q a).isSome = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h q (List.mem_finRange q)) a (List.mem_finRange a)
  obtain ⟨⟨st, wr, lf⟩, hmv⟩ := Option.isSome_iff_exists.mp hq
  refine ⟨st, wr, if lf then Dir.left else Dir.right, hm q a _ hmv, ?_⟩
  cases lf <;> rfl

/-- A FAR reader pair, packed in one number. -/
structure FarData where
  n : ℕ
  m : ℕ
  lc : ℕ
  rc : ℕ
  sb : ℕ

def decodeFar (v : ℕ) : FarData :=
  let n := v % 16 + 1
  let v1 := v / 16
  let m := v1 % 64 + 1
  let v2 := v1 / 64
  let v3 := v2 / n ^ (2 * n)
  ⟨n, m, v2 % n ^ (2 * n), v3 % m ^ (2 * m), v3 / m ^ (2 * m)⟩

def FarData.L (d : FarData) (s i : ℕ) : ℕ := d.lc / d.n ^ (2 * i + s) % d.n
def FarData.R (d : FarData) (t j : ℕ) : ℕ := d.rc / d.m ^ (2 * j + t) % d.m
def FarData.S (d : FarData) (q a i j : ℕ) : Bool := d.sb.testBit (((q * 2 + a) * d.n + i) * d.m + j)

def FarData.stepOK (d : FarData) (tb : Table) (q : State) (a : Symbol) (s t i j : ℕ) : Bool :=
  !(d.S q.val a.val (d.L s i) (d.R t j)) ||
    match tb.get q a with
    | none => false
    | some mv =>
      if mv.left then d.S mv.state.val s i (d.R mv.write.val (d.R t j))
      else d.S mv.state.val t (d.L mv.write.val (d.L s i)) j

def FarData.ok (d : FarData) (tb : Table) : Bool :=
  Nat.beq (d.L 0 0) 0 && Nat.beq (d.R 0 0) 0 && d.S 0 0 0 0 &&
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    (List.range 2).all fun s => (List.range 2).all fun t =>
      (List.range d.n).all fun i => (List.range d.m).all fun j => d.stepOK tb q a s t i j

theorem far_of_ok {M : Machine4} {tb : Table} (hm : Matches M tb) {d : FarData}
    (hn : 0 < d.n) (hmpos : 0 < d.m) (h : d.ok tb = true) : FarConclusion M := by
  simp only [FarData.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hL0, hR0⟩, hS0⟩, hall⟩ := h
  refine ⟨d.n, d.m, ⟨0, hn⟩, ⟨0, hmpos⟩, fun s i => ⟨d.L s.val i.val, Nat.mod_lt _ hn⟩,
    fun t j => ⟨d.R t.val j.val, Nat.mod_lt _ hmpos⟩, fun q a i j => d.S q.val a.val i.val j.val,
    Fin.ext (Nat.eq_of_beq_eq_true hL0), Fin.ext (Nat.eq_of_beq_eq_true hR0), hS0, ?_⟩
  intro q a s t i j hS
  have hstep : d.stepOK tb q a s.val t.val i.val j.val = true :=
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hall q (List.mem_finRange q)) a (List.mem_finRange a))
      s.val (List.mem_range.mpr s.isLt)) t.val (List.mem_range.mpr t.isLt))
      i.val (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
  have hS' : d.S q.val a.val (d.L s.val i.val) (d.R t.val j.val) = true := hS
  simp only [FarData.stepOK, hS', Bool.not_true, Bool.false_or] at hstep
  cases hget : tb.get q a with
  | none => simp [hget] at hstep
  | some mv =>
    rw [hget] at hstep
    obtain ⟨st, wr, lf⟩ := mv
    refine ⟨st, wr, if lf then Dir.left else Dir.right, hm q a _ hget, ?_⟩
    cases lf <;> simpa using hstep

def farOK (tb : Table) (v : ℕ) : Bool := (decodeFar v).ok tb

theorem far_of_farOK {M : Machine4} {tb : Table} (hm : Matches M tb) {v : ℕ}
    (h : farOK tb v = true) : FarConclusion M :=
  far_of_ok hm (Nat.succ_pos _) (Nat.succ_pos _) h

/-- Slot code used by `entry`: 16 for an undefined transition. -/
def slotCode : Option Move → ℕ
  | none => 16
  | some m => 4 * m.state.val + 2 * m.write.val + (if m.left then 0 else 1)

/-- The machine value of a table slot. -/
def slotCmd : Option Move → Option (Option State × Stmt Symbol)
  | none => none
  | some m => m.command

theorem entry_slot (z : ℕ) (q : State) (a : Symbol) (o : Option Move)
    (h : z / 17 ^ (2 * q.val + a.val) % 17 = slotCode o) :
    entry z q a = slotCmd o := by
  unfold entry
  dsimp only
  rw [h]
  rcases o with _ | ⟨st, wr, lf⟩
  · rfl
  · fin_cases st <;> fin_cases wr <;> cases lf <;> rfl

def slotsMatch (tb : Table) (z : ℕ) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    Nat.beq (z / 17 ^ (2 * q.val + a.val) % 17) (slotCode (tb.get q a))

/-- The history lists every step below 107. -/
def covers (hist : List HistItem) : Bool :=
  (List.range 107).all fun i => hist.any fun h => Nat.beq h.step i

/-- Every slot read before step 107 is defined in the table. -/
def visitedDefined (tb : Table) (hist : List HistItem) : Bool :=
  hist.all fun h => !(Nat.blt h.step 107) || (tb.get h.c.state h.c.head).isSome

def listedOK (tb : Table) (hist : List HistItem) : Bool :=
  covers hist && visitedDefined tb hist && listed.any (slotsMatch tb)

theorem listed_contra {M : Machine4} {tb : Table} {hist : List HistItem} (hm : Matches M tb)
    (hG : GoodMachine M) (hv : HistValid M hist) (h : listedOK tb hist = true) : False := by
  simp only [listedOK, Bool.and_eq_true] at h
  obtain ⟨⟨hcov, hvis⟩, hz⟩ := h
  obtain ⟨z, hzmem, hzm⟩ := List.any_eq_true.mp hz
  apply hG.2.2.2.2.1 z hzmem
  funext q a
  have hslot := List.all_eq_true.mp (List.all_eq_true.mp hzm q (List.mem_finRange q)) a
    (List.mem_finRange a)
  rw [entry_slot z q a (tb.get q a) (Nat.eq_of_beq_eq_true hslot)]
  cases hget : tb.get q a with
  | some mv => exact hm q a mv hget
  | none =>
    show M q a = none
    rcases hG.2.1 q a with hnone | hsome
    · exact hnone
    · exfalso
      obtain ⟨i, hi, t, hrun, hhead⟩ := (hG.2.2.1 q a).mpr hsome
      obtain ⟨h, hmem, hstep⟩ :=
        List.any_eq_true.mp (List.all_eq_true.mp hcov i (List.mem_range.mpr hi))
      have hstep' : h.step = i := Nat.eq_of_beq_eq_true hstep
      have hrun' := (hv h hmem).2
      rw [hstep', hrun] at hrun'
      have hvd := List.all_eq_true.mp hvis h hmem
      have hlt : Nat.blt h.step 107 = true := by rw [hstep']; exact Nat.blt_eq.mpr hi
      rw [hlt] at hvd
      simp only [Position.view, Option.some.injEq, Cfg.mk.injEq] at hrun'
      obtain ⟨hq, ht⟩ := hrun'
      have ha : h.c.head = a := by rw [← hhead, ht]
      rw [← hq, ha, hget] at hvd
      simp at hvd

def leafOK (tb : Table) (hist : List HistItem) (v : ℕ) : Bool :=
  if Nat.beq v 0 then fullOK tb
  else if Nat.beq v 1 then listedOK tb hist
  else farOK tb (v - 2)

theorem leaf_contra {M : Machine4} {tb : Table} {hist : List HistItem} {v : ℕ}
    (hm : Matches M tb) (hG : GoodMachine M) (hv : HistValid M hist)
    (h : leafOK tb hist v = true) : False := by
  unfold leafOK at h
  split at h
  · exact hG.2.2.2.2.2 (far_of_full hm h)
  · split at h
    · exact listed_contra hm hG hv h
    · exact hG.2.2.2.2.2 (far_of_farOK hm h)

-- ============================================================
-- Advice-guided tree walk (adapted from the merged walk, without state symmetry)
-- ============================================================

def holes (tb : Table) : Finset Key :=
  Finset.univ.filter fun k => tb.get k.1 k.2 = none

theorem holes_set (tb : Table) (q : State) (a : Symbol) (m : Move) :
    holes (tb.set q a m) = (holes tb).erase (q, a) := by
  ext ⟨q', a'⟩
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases e : (q', a') = (q, a)
  · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    simp [Table.get_set_self]
  · simp [Table.get_set_ne tb m e, e]

theorem fullOK_of_card {tb : Table} (h : (holes tb).card = 0) : fullOK tb = true := by
  rw [Finset.card_eq_zero] at h
  refine List.all_eq_true.mpr fun q _ => List.all_eq_true.mpr fun a _ => ?_
  have hn : (q, a) ∉ holes tb := by rw [h]; exact Finset.notMem_empty _
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and] at hn
  exact Option.ne_none_iff_isSome.mp hn

def moves16 : List Move :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩,
   ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩,
   ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩,
   ⟨3, 0, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 1, true⟩]

theorem mem_moves16 (m : Move) : m ∈ moves16 := by
  obtain ⟨q, a, d⟩ := m
  fin_cases q <;> fin_cases a <;> cases d <;> simp [moves16]

inductive StepResult where
  | rep
  | done (cur : HistItem) (prev : List HistItem)
  | missing (q : State) (a : Symbol) (rem : ℕ) (cur : HistItem) (prev : List HistItem)

/-- `f n`, written so that kernel evaluation computes `n` once, before `f` uses it. Without it
the step and position of every history item stay unevaluated chains back to the start. -/
def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

def limitedStep (stop : ℕ) (tb : Table) : ℕ → HistItem → List HistItem → StepResult
  | 0, cur, prev => .done cur prev
  | rem + 1, cur, prev =>
    match tb.get cur.c.state cur.c.head with
    | none => .missing cur.c.state cur.c.head (rem + 1) cur prev
    | some m =>
      forceNat (cur.step + 1) fun nstep =>
      forceNat (if m.left then cur.pos - 1 else cur.pos + 1) fun npos =>
        if Nat.beq nstep stop && findRep tb ⟨nstep, npos, cur.c.move m⟩ (cur :: prev) then
          .rep
        else
          limitedStep stop tb rem ⟨nstep, npos, cur.c.move m⟩ (cur :: prev)

theorem limitedStep_sound (stop : ℕ) {M : Machine4} {tb : Table} (hm : Matches M tb)
    (hG : GoodMachine M) {rem : ℕ} {cur : HistItem} {prev : List HistItem}
    (hsum : cur.step + rem = 107) (hv : HistValid M (cur :: prev)) :
    match limitedStep stop tb rem cur prev with
    | .rep => False
    | .done cur' prev' => HistValid M (cur' :: prev')
    | .missing q a rem' cur' prev' =>
      tb.get q a = none ∧ cur'.c.state = q ∧ cur'.c.head = a ∧
      cur'.step + rem' = 107 ∧ 0 < rem' ∧ HistValid M (cur' :: prev') := by
  induction rem generalizing cur prev with
  | zero => simpa [limitedStep] using hv
  | succ rem ih =>
    unfold limitedStep
    cases ht : tb.get cur.c.state cur.c.head with
    | none =>
      exact ⟨ht, rfl, rfl, hsum, Nat.succ_pos _, hv⟩
    | some m =>
      simp only [ht, forceNat_eq]
      have ⟨_, hcur_run⟩ := hv cur (List.mem_cons_self ..)
      let ncur : HistItem := ⟨cur.step + 1, if m.left then cur.pos - 1 else cur.pos + 1, cur.c.move m⟩
      have hncur_run : M.multiStep (Machine.init []) (cur.step + 1) = some ncur.c.view := by
        rw [Machine.multiStep_succ, hcur_run]
        exact step_move hm cur.c m ht
      have hnv : HistValid M (ncur :: cur :: prev) := by
        intro h hh
        rcases List.mem_cons.mp hh with rfl | hh'
        · exact ⟨by dsimp [ncur]; omega, hncur_run⟩
        · exact hv h hh'
      by_cases hrep : (Nat.beq (cur.step + 1) stop && findRep tb ncur (cur :: prev)) = true
      · rw [if_pos hrep]
        simp only [Bool.and_eq_true] at hrep
        exact findRepAux_sound hm hG.2.2.2.1 (by dsimp [ncur]; omega) hv hrep.2
      · rw [if_neg hrep]
        exact ih (by dsimp [ncur]; omega) hnv

/-- Reads one number from the advice stream: 16-bit digits, a digit at least `2^15` announces
how many digits the next (large) number takes. -/
def next (s : ℕ) : ℕ × ℕ :=
  let d := s % 65536
  let s' := s / 65536
  if Nat.blt d 32768 then (d, s')
  else (s' % 65536 ^ (d - 32768), s' / 65536 ^ (d - 32768))

def checkMoves (f : Move → ℕ → Option ℕ) : List Move → ℕ → Option ℕ
  | [], s => some s
  | m :: ms, s =>
    match f m s with
    | none => none
    | some s' => checkMoves f ms s'

theorem checkMoves_each {f : Move → ℕ → Option ℕ} {ms : List Move}
    {a b : ℕ} (h : checkMoves f ms a = some b) {m : Move} (hm : m ∈ ms) :
    ∃ x y, f m x = some y := by
  induction ms generalizing a with
  | nil => simp at hm
  | cons head tail ih =>
    unfold checkMoves at h
    cases hh : f head a with
    | none => simp [hh] at h
    | some mid =>
      simp only [hh] at h
      rcases List.mem_cons.mp hm with rfl | ht
      · exact ⟨a, mid, hh⟩
      · exact ih h ht

/-- Advice per node: `0, v` closes the node with leaf certificate `v`; `s + 1` runs the
machine with a repetition check at step `s`, then branches on the next undefined slot or,
at step 107, reads a leaf certificate. -/
def gtree : ℕ → Table → ℕ → HistItem → List HistItem → ℕ → Option ℕ
  | 0, _, _, _, _, _ => none
  | f + 1, tb, rem, cur, prev, s0 =>
    forceNat s0 fun s =>
    if Nat.beq (next s).1 0 then
      if leafOK tb (cur :: prev) (next (next s).2).1 then some (next (next s).2).2 else none
    else
      match limitedStep ((next s).1 - 1) tb rem cur prev with
      | .rep => some (next s).2
      | .done cur' prev' =>
        if leafOK tb (cur' :: prev') (next (next s).2).1 then some (next (next s).2).2 else none
      | .missing q a rem' cur' prev' =>
        if Nat.beq f 0 then some (next s).2
        else checkMoves (fun m s' => gtree f (tb.set q a m) rem' cur' prev' s') moves16 (next s).2

theorem gtree_sound {f : ℕ} {tb : Table} {rem : ℕ} {cur : HistItem} {prev : List HistItem}
    {s s' : ℕ} (hCount : (holes tb).card ≤ f) (hCheck : gtree f tb rem cur prev s = some s') :
    ∀ M : Machine4, GoodMachine M → Matches M tb → cur.step + rem = 107 →
      HistValid M (cur :: prev) → False := by
  induction f generalizing tb rem cur prev s s' with
  | zero => simp [gtree] at hCheck
  | succ f ih =>
    intro M hG hm hsum hv
    unfold gtree at hCheck
    rw [forceNat_eq] at hCheck
    split at hCheck
    · split at hCheck
      · rename_i hleaf
        exact leaf_contra hm hG hv hleaf
      · simp at hCheck
    · have hstep := limitedStep_sound ((next s).1 - 1) hm hG hsum hv
      split at hCheck
      · rename_i hsl
        rw [hsl] at hstep
        exact hstep
      · rename_i cur' prev' hsl
        rw [hsl] at hstep
        split at hCheck
        · rename_i hleaf
          exact leaf_contra hm hG hstep hleaf
        · simp at hCheck
      · rename_i q a rem' cur' prev' hsl
        rw [hsl] at hstep
        obtain ⟨hnone, hq_eq, ha_eq, hsum', _, hv'⟩ := hstep
        have hcur'_run := (hv' cur' (List.mem_cons_self ..)).2
        have hM_def : ∃ q' z, M q a = some (some q', z) := by
          rcases hG.2.1 q a with hMnone | hMsome
          · have hnone_next : M.multiStep (Machine.init []) (cur'.step + 1) = none := by
              rw [Machine.multiStep_succ, hcur'_run]
              simp [Machine.step, Position.view, hq_eq, ha_eq, hMnone]
            have h107 := Machine.multiStep_eq_none_mono hnone_next (by omega : cur'.step + 1 ≤ 107)
            obtain ⟨q0, t0, hrun107⟩ := hG.1
            rw [h107] at hrun107
            contradiction
          · exact hMsome
        obtain ⟨q', ⟨w, d⟩, hMqa⟩ := hM_def
        let m : Move := ⟨q', w, match d with | .left => true | .right => false⟩
        have hm_cmd : M q a = m.command := by
          cases d <;> simpa [m, Move.command] using hMqa
        have hmem_hole : (q, a) ∈ holes tb := by simp [holes, hnone]
        split at hCheck
        · rename_i h0
          have h0' : f = 0 := Nat.eq_of_beq_eq_true h0
          have hcard : (holes (tb.set q a m)).card = 0 := by
            rw [holes_set, Finset.card_erase_of_mem hmem_hole]
            omega
          exact hG.2.2.2.2.2 (far_of_full (matches_set hm hm_cmd) (fullOK_of_card hcard))
        · obtain ⟨x, y, hxy⟩ := checkMoves_each hCheck (mem_moves16 m)
          have hcard_next : (holes (tb.set q a m)).card ≤ f := by
            rw [holes_set, Finset.card_erase_of_mem hmem_hole]
            omega
          exact ih hcard_next hxy M hG (matches_set hm hm_cmd) hsum' hv'

-- ============================================================
-- Roots: A0 = 0RB and B0 = 1LC are given, C0 = ?A is split four ways
-- ============================================================

def A0 : Move := ⟨1, 0, false⟩
def B0 : Move := ⟨2, 1, true⟩
def rootTable (c0 : Move) : Table := ((Table.empty.set 0 0 A0).set 1 0 B0).set 2 0 c0
def h0 : HistItem := ⟨0, 128, startPos⟩
def h1 : HistItem := ⟨1, 129, startPos.move A0⟩
def h2 : HistItem := ⟨2, 128, (startPos.move A0).move B0⟩

theorem root_matches {M : Machine4} {c0 : Move} (hA : M 0 0 = A0.command)
    (hB : M 1 0 = B0.command) (hC : M 2 0 = c0.command) : Matches M (rootTable c0) := by
  intro q a m h
  fin_cases q <;> fin_cases a <;>
    simp [rootTable, Table.set, Table.empty, Table.get] at h <;> subst h <;> assumption

theorem root_hist {M : Machine4} {c0 : Move} (hm : Matches M (rootTable c0)) :
    HistValid M [h2, h1, h0] := by
  have hrun1 : M.multiStep (Machine.init []) 1 = some h1.c.view := by
    rw [Machine.multiStep_one]
    exact step_move hm startPos A0 rfl
  have hrun2 : M.multiStep (Machine.init []) (1 + 1) = some h2.c.view := by
    rw [Machine.multiStep_succ, hrun1]
    exact step_move hm (startPos.move A0) B0 rfl
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl
  · exact ⟨by decide, hrun2⟩
  · exact ⟨by decide, hrun1⟩
  · exact ⟨by decide, rfl⟩

theorem root_holes (c0 : Move) : (holes (rootTable c0)).card ≤ 5 := by
  obtain ⟨q, a, d⟩ := c0
  fin_cases q <;> fin_cases a <;> cases d <;> decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_10L : gtree 5 (rootTable ⟨1, 0, true⟩) 105 h2 [h1, h0]
    0x4 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_10R : gtree 5 (rootTable ⟨1, 0, false⟩) 105 h2 [h1, h0]
    0x6000800080009000800080008000d00090008000a0009000a0008000a00080008000900010008000100010008000800090009000900080009000900090008000d000800080009000800080008000100080007000b000900100009000f000b000b000b000d000b00090009000100010001000100010007000700080008000e000a00080001000900010008000b0008000800090009000800090001000700080009000900090008000900090009000800010008000800090008000800080001000700010006000700080008000800070008000800080007000c0009000a0009000e000b0010000b000f000b00090009000e0001001000010001000700070008000700070007000100060008000b0012000b000800080009000900080009000800080009000100080001000100090008000a0010000a0008000900090009000800110008000800090008000800080001000900080008000900080007000d000e001f000e0011000b0015000b000d000b000b000b00010001000100010001000700070008000100010001000800080009000a00080001000800080009000900080009000100070008000a0001000a00080009000900090008000a0008000800090008000800080001000700010007000700090009000900070008000800080007000c000e000c000e000e000b0010000b000f000b000b000b000e0001001000010001000700070008000700070007000100060008000d000c000d000c04db47c7442280030001000e000f000e000f000c000f000c00010001000100010001000b000c000b000b000b0021000c000e000b000b000b000b000c0001000b00010001000f000c000c000c0011000e0013000e0013000c0013000c0011000100130001000100080009000e000b000e000a000a000b000a0009000b000900090001000900010009000100090009000e000b000e0009000a000a000a0009000b00090009000a00090009000900010008000800080008000900090001000a00010001000a0001000a0009000100090009000b0009000a00090001000800090001000100010009000a000a000a0009000100090009000a000900090009000100010006000600070008000a0013000a0008000100090001000800090008000800090008000800090001000800080009001000090008000900090009000800010008000800090008000800080001000800080001000100010008000a0009000a0008000100080008000900080008000900010008000800090001000900080009000900090008000100080008000900080008000800010008000700010001000100010001000b000b000b0001000100090009000100090001000900010007000700090007000800070001000600070008000800080007000800080008000700010001000b00010001000b0001000b000100010009000900010009000100090001000700070008000700070007000100010008000800080009000c000b000c000c000b000d000d000d000c000f000b000b000c0001000d0001000100080008000a000e000d0009000a0009000b000a0008000800010008000100080001000e000d000e000e000d000e000e000e000d0015000d000d000e000d000d000d000100090008000900090008000900090009000d000a0008000800090008000800080001000b000700070007000c000b000c000d000c0001000e0001000d000f000b000b000b000c000e000c0001000800080009000d0001000900010009000a000100080008000c0008000900080001000e000d000e000e000d000e000e000e000d0001000d000d000e000d000d000d000100090008000900090008000900090009000c000100080008000900080008000800010001000600080007000800080007000800080008000b000a0009000a0009048027c7442280030001000b3ebc781280020001000b00120009000900090001000100010001000100070007000800070007000700010006000c000f000d000d000b000c000b000c000b0012000b02e48ac405ab90328004000100010001000100010001000c0008000a000900080009000900090009000900080008000100080001000800010008000c0008000900090008000900090009000c00090008000800090008000800080001000c048027c7442280030001000c000b000a000b000b000b000a048027c7442280030001000a000a0001000a0001000a00010009000e3ebc781280020001000e000d000c000d000e000d000c3ebc781280020001000c000c0001000c0001000c00010009000d000e000d000d000b001c000b000d000b000e000b00848a6405ab90328004000100010001000100010001000700070007000d0001000c000b000a000b000c000b000a0001000a000a0001000a0001000a000100010008000100090008000900090009000100090008000800010008000900080001000e0001000e000d000c000d000d000d000c0001000c000c0001000c0001000c00010001000800090009000800090009000900010009000800080009000800080008000100010007000e00100010019d5d5407db900580040001000d0016000d000e000d0010000d008d4d5407df900580040001000100010001000d00010007000900090007000800080008000e000d000e001c000b0019000b000c000b0012000b048695b9442280030001000100010001000b0001000900070007000800070007000700010007000c0008000c00160010000e00100012000e0014000e0014000b0016000b00120001001400010001000c0009000c000a000a000b000c000b000b000900090009000a0001000c000100010009000c0009000c000c0009000a000a000a000b000b00090009000a000900090009000100090008000b000a0010000a02c6aacc07ab903280040001000c3ebc781280020001000c000c000a000e000a0001000100010001000100080008000c0009000c000b000a0001000c0001000b000900090009000a000a000c000a00010008000c0009000c000c0009000a000a000a000b000100090009000a000900090009000100080001000d000b00100010001000090038000e000d000b0014000b00010001000100010001000d0009000e00090009000a000a000a000a000900090009000100090001000900010016000a000c000a04e0493944048003000100093ffc7812800200010009000d000c0009000d0001000a0001000a0001000a0009000900090009000a000a000a00100009000c0009000a00090009000900010010048027c7442280030001000f0012000c000d3ffc781280020001000d000c048027c74422800300010b43f3f9782280030001000c00010001000100010001000a00010001000a000e000b00100010000d000e000d000f000a000a000c000a000100010001000100010008000a00080001000100010001000100090001000100010001000100010001000b0001000b000100010009000100090009000a000a000a000100090009000900010009000b000900010001000a0001000a00010001000900010001000900010001000900010001000a00010001000a0001000a0009000900090009000a000a000a00010009000c0009000a0009000900090001000100060006000c000f000e000e0001000100010001000b0001000b008c0d5547df900580040001000b000c000b000c0001000c0008000b000a00010009000100090009000100080008000800080009000800010009000c0008000a000a0008000900090009000c00010008000800090008000800080001000d0001000d000c0001000b0001000b000a0001000a000a000a000a000b000a0001000100080001000a00010009000a00090001000a0008000800080008000a00080001000f0001000f000e0001000d0001000d000c0001000c000c000c000c000e000c000100010008000a000a00080009000900090001000a0008000800090008000800080001000e000e000e000e0001000100010001000b000e000b0001000b0001000b00010001000700070007000c0334f108a40480030001000d000c0001000b0001000b000a0001000a000a000a000a000c000a00010008000f0334f108a40480030001000f000e0001000d0001000d000c0001000c000c000c000c000d000c0001000800010006000e0010000f019c1d555fdb900580040001000100010001000e000d0001000d008c0d5547df900580040001000d0016000d000d00010007000800080007000800080008000e000d000d0001000100010001000c000b0001000b0001000b0001000b000b000100010001000a00010001000b0001000b000100090009000900010009000100090001000700070008000700070007000100060001000600060006000600060007000700070006000b0013000b000e000b0011000c000b000b000b000b000b000c0001000b000c0001000c0009000a00090009000a000a000a0009000900090009000100090001000900010008000b0009000900090009000a000a000a0009000900090009000a00090009000900010008000a0009000a0008000b000a000a000a000a000b000b000b000a000a000a000a000b000a000a000a000100080008000900010009000100090009000a000a000a0009000900090009000b0009000a00090001000800010009000900090009000a000a000a0009000900090009000a00090009000900010001000600060007000600060006000100060006000600060006000700070007000a000b000a000a000a000b000b000b000a0016000c000c000c000c000e000d000e04802d794422800300010010015544cc07df900580040001000c000d0001000d00010001000a000a000b000a000a000a0001000c0010000f000b000b000c000c000c000b000b000b000b000c000b000b000b0001000e0009000a00090009000a000a000a000d000900090009000100090001000900010008000a0009000900090009000a000a000a000c000900090009000a0009000900090001000c3ffc780380020001000b000b000b000c000c000c000c000b000b000b000c000b000b000b0001000a000e0016000d000d000d000e000e000e000d000d000d000d000e000d000d000d0001000a001c0010000c000d000f001000120012000c00848a6405ab903280040001008c895407de903280040001000c001000010011000100010008000c895407df9032800400010008000c0001000b000b000b000c000c000c000d000b000b000b000c000b000b000b000100010009000100090009000a000a000a000100090009000900010009000a00090001000e0001000d000d000d000e000e000e000d000d000d000d000e000d000d000d0001000a0009000900090009000a000a000a0001000900090009000a000900090009000100010006000600070006000600060001000500060006000600050008000a000b0012000b0009000a0009000d0010000e000900090001000100010001000100080009000b000d000b04852939440480030001000a096864fc482280030001000d0012000e00090009000100010001000100010485293944048003000100120011001204852939440480030001000f048529394404800300013ffc7803800200010010000f04852939440480030001000f00010001000100010001000a000e000f000e02208ac405ab903280040001000a02208ae4056b903280040001000a0013000d000a000d0001000100010001000104852939440480030001001500140015048529394404800300010011048529394404800300013ffc78038002000100120011048529394404800300010011000100010001000100010008048529394404800300010014001a0016048529394404800300010011003000130011001104852939440480030001001100010001000100010001048529394404800300010010000f001004852939440480030001000d04852939440480030001000d000f000d04852939440480030001000d00010001000100010001000804852939440480030001001004852939440480030001001004852939440480030001000d04852939440480030001000d0016000d04852939440480030001000d000100010001000100010485293944048003000100010012001304852939440480030001000f0485293944048003000100010010000f04852939440480030001000f000100010001000100010001000100010001000900010009000d00010001000900090001000a000a000a000104852939440480030001000100130014048529394404800300010011048529394404800300010001001200110485293944048003000100110001000100010001000100090001000b0001000100010001000d00010001000900090001000a0001000a00010001000a000a000a000a04adb7c7442280030001000c04e04939440480030001000a04e0493944048003000104e04939440480030001000a02e88ac407ab9032800400010027f69137e1de9f88148005000100010027f69137e1dd3308148005000100010001000a0009000900090009000a000a000a000a00090009000900010009000100090001000a000a000a000a000a000b000b000b0011000a000a000a000b000a000a000a0001000e0009000c00090009000a000a000a0011000900090009000a00090009000900010008000904b2b939440480030001000a000c000a000a000b000a000b000b000a000a000a0001000a0001000a000100090009000800080008000100090001000b045298944c2280030001000100010001001200090009000900408ac6afab903280040001000a0a050660902280030001000a0001000800010001000100010009000a000a000a0011000900090009000a0009000900090001000800010008000d000b000d000b000c000b000d000b001604e04939440480030001000e000a0001000a0001000a00010008000a000b000b000b000a000b000b000b0010000a000a000a000b000a000a000a00010008000800090008048529394404800300010018000f3ffc780380020001000f001a00100015000f000f000f00190010001a000f00160001000800080485293944048003000100100675c3f9782280030001001004852939440480030001000f0675c3f8342280030001000f000f04852939440480030001000f000f00010010000100100001000900090008000900010009000a0009000904adb7c7442280030001000c0013000c001200090009000900010001000100010001000a0009000900090009000a000c000a000a0009000900090001000900010009000100090009000900090009000a000a000a0011000900090009000a000900090009000100090009000900090009000a000a000a000c000900090009000a0009000900090001000800090009000904529d7944228003000100080008000800090008000800080001000d17c7442280030001000902bc7812800200010009000e000700070007000e0001000e00010001000e000100010001000100010001000100010001000e000100010001000100010282aac627ab903280040001001208b226965822800300010010000f000e00ba73ceb9b5c488644280050001000e000e0001000100010001000e0001000e00010001000f0001000f00100001000e00010001000e0001000e00010001000100010001000f00120011001000808ae625ab903280040001000e00ba73ceb9b5c488644280050001000e000e000100110001000100121a4aa40480030001000d00121a4aa40480030001000d0016000d00121a4aa40480030001000d00121a4aa40480030001000f00121a4aa40480030001000f0001000100010001000101c1cddc8fdd900580040001000a0014000a00120009000900090001000900010001000100010009000100090009000a000a000a000a0009000900090001000900090009000100010001000100010009000a000a000a0011000900090009000a000900090009000100010009000100090009000a000a000a0001000900090009000a0009000900090001000800090009000900090008000800088ac6efab9032800300010008000900080001001000010010000100100010001100010001001000010001001100010010001000010001000100010001000888cd17fd903280040001001401388693882280030001001100110010000889dd17dd9032800400010010000100120010001200010010000100100001001000110011001100100010001000010011001000100010000100100001001000010010001400110011000888cd17fd9032800400010010000889dd17dd90328004000100100011001200100012000100121a4aa40480030001000f000d8592442280030001000f000f00121a4aa40480030001000f000f00121a4aa404800300010010000d8593882280030001001000010009000100090001000cd4cd57f5900580040001000a0014000a00120009000900090001000100120009000100010009000100090009000a000a000a000a0009000900090001000900090009000100090009000900090009000a000a000a0011000900090009000a000900090009000100090009000900090009000a000a000a000c000900090009000a00090009000900010008000900090009000d1e8aa422800300010008000800080009000800080008000100010005000500060005000500050001 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_11L : gtree 5 (rootTable ⟨1, 1, true⟩) 105 h2 [h1, h0]
    0x4 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_11R : gtree 5 (rootTable ⟨1, 1, false⟩) 105 h2 [h1, h0]
    0x700080007000700070008000a0008000e0009000b000b000b0009000a000902aacac407ab90328004000100010001000100010001000a000b000a000a000a000f000a000f000a000a000a000b000c0001000a00010001000800090009000e0008000b000a000b000800080008000b000a0001000800010001000700070007000800090008000a0008001400010001000100010009000a00092aaa800886c06c007ab9283380060001000b2aa2000884006c047ab9283380060001000900090001000700080009000e000c0008000100010001000800080008000b000a2aa2000884006e847ab928338006000100080009000100010008000800080008000a0009000d000904db47c7442280030001000c000c000c00150009001204db47c744228003000100010001000100010001000c000b000e000b04e1b007442280030001000c0010000c000e000b0010000e0001000100010001000100090009000f000d01cdddcc07dd903280040001000c000c000c001a000b000e000900010009000100090001000c000b000c000b000e000c0012000c0021000b3ffc781280020001000e000e0001001000010001000a000b000a000c000a04db47c7442280030001000c000e000c000d000a000e000c0001000100010001000100080008000a0009000f00090001000100010001000c0009000c000f000d000a000a000a0001000800090009000d000a0001000100010001001600010014000933b0800083c0f380ebab9015800600010009000a00090001000800010007000c0007000a0007000f0010000f3ffc78128002000100100013001200130011000f0011002600010001000100010001000a000b000a000a000a2bfc781280020001000a000b000a000a000a000b000c0001000a0001000100070007000a000a000900090009000d000a000d000900090009000b000c00010009000100010007000700090012001a001200200001000100010001000b0001000b001600100018000d000b00010007000b000c000c000c000b000100010001000b0001000b000b000b002f000b000b0001000100080008000800080008000c000b000e000b0010000c000e000c000d000b000d000e00010001000100010001000b000b000b000b000e000c000b000c0010000b000b000c000d0001001000010001000c000b000c000b000e000c000b000c0010000b0012000e000e0001001000010001000c000d000a000a000a000d000c000b000c000f000a0010000c000f0001000f0001000100080008000a00080008000800010006000700080008000c0008000c000c0008000c000e000c0008000800010008000100080001000c000e0008000d00080008000c000c000c000a000c000c0008000100080008000800010008000a000a000a0009000b0009000900090009000c000a0009000900090009000a000100090001000100090009000d0009001400090009000c000a0009000900090009000a000100090001000100070001000d0001000d0008000800010001000800080008000100010009000800090001000700010001000100010008000c000b00120008000a000800080001000800080008000100070001000a000b000a000a000a000b000a000a000a000a000a000b000c0001000a00010001000c000f000c0013000c0012000c0012000e000d000e000d00010001000100010001000a000d000a000b000a0012000a000a000a000a000a000a000c0001000a0001000100090009000d0009000d000900090009000b000d000b000b000b0089d8cc07fd903280040001000b000f000b000b000b000b000c0001000b00010001000c000d000c000c000c0001000c000c000c000c000c000c000c0001000c00010001000a0001000a0001000a000100010001000100010001000100010001000b000b000100090001000c00010001000a000b000a000b000a000a000a000100010001000a000b000100010008000d0008000d00080009000a00080008000800080009000a000100080001000100080008000c0008000c000c0008000c0014000c000a00080001000800010008000100080008000800080008000c000a000c0008000900080008000a000800080008000100080008000800080008000c000c000c0010000c00080008000a00080008000800010007000a0009000a0007000900070007000a0011000a0011000a0001000c000a000a000a000a000a000a0001000a000100010007000700070001000600060006000800090008000900080009000e000a000e000a000c000c000c0009000b0009000900010009000100090001000b000f000b000b000b000f000b000f000b000b000b000b000c0001000b000100010009000e000e000e0009000c000b000c0009000b00090009000a0009000900090001000800080008000800090009000a000a000a00010001000100010009000100090009000b0009000a0009000100080009000a000a000a00090001000100010009000100090009000a000900090009000100010009000b000b000f000b000b000100010001000b000b000b000b000b0011000b000d0001000900090009000a0001000a0012000b000d000d000d000a0001000a000100010001000100010001000c0001000c000c000c0011000c0011000c000c000c000c000c0001000c00010001000a0001000b0012000a000d000c000d000a000a000a000d000a0001000a0001000100090009000900090009000a000b000a00160001000100010001000a000d000a0012000b0011000b000b00010009000a000b00100010000a000100010001000a000a000a000d000a0011000a000b00010001000700080008000900080001000100010001000c000100080008000a00080008000800010008000c0008000a000800080001000100010001000100010008000c000800080008000100010009000100090008000b000a000b000800080008000100010008000800090001000d000b0001000b0010000b000e000b000d000a000d0001000b000a000b000a000100010001000100010008000b000a000b0008000a00080008000100080008000800010001000b0001000b000f000b0010000b0011000a00013ca66e41f7ae87a0c488dc96c8168008000100010001000a0011000a00010009000b0009000900090001000100010009000900090009000a00090009000a0001000b000a0001000a003345413542cae4682380050001000b000c000b0001000900010001000d0009001c7bc92f592d8308148005000100090001000900130009001000090001000100010009000900090009000a00090009000a00010007000b000d000b000b000b000100010001000b000b000b000b000b000b000b000b000100070008000700010006000800090008000900080001000100010008000800080009000a00090008000800010008000800090008000100010001000100010001000a0008000a0008000800080001000800080008000800080001000100010008000100080008000a000800080008000100080008000800080008000100010001000e000100080008000a00080008000800010007000d000b0001000b000f000b000d000b0001000a00010001000b000a000b000a00010001000b0001000b000a000b000a000b000a000a000a00010001000c000a000a00010001000b0001000b000f000b000a000b000f000a000f00010001000a0011000a000100070001000a0001000a000d000b000a000b001100090009000100010009000f0009000100070007000a000b000a000b000a000100010001000a000a000a000a000a000b000a000a0001000700070007000100010009000800090010000900080009000e000c000c000a000c000e000b0008000f000a000100010001000100080008000d000f000e000b000c000b000e000a00080008000100080001000800010009000d0009000900080008000a0008000e000f0008000d00110001000800010001000c0008000c00100008000b000e000b0012000a000a00080009000800080008000100080007000a000700090008000900110001000100010001000e000b0008000f000a000a000f000a0001000800080009000d0001000100010001000a000100080008000c0008000a0008000100090010000900090008000800010008000e00010008000d00150012000800120001000c0008000c0010000800010001000100010001000100080009000800080008000100010006000900070009000b0009000800090009000c000b000a000b000e00080008000b000a0001000100010001000b000a000b000a0010000b000e000b000e000a000d000a000100010001000100010009000d000900090008000b000a000b000e000a0008000800110008000800080001000e000a0010000a000c000b0010000b0015000a3ffc781280020001000a000c0001000e000100010008000b0009000d0009048027c7442280030001000b000c000b000b0009000e000900010001000100010001000a0007000900080009000c0001000100010001000e00080008000c000a0009000f0009000100070009000a000900090008000100010001000e000100080008000c0008000800080001000700010006000d000a0009000b000b0008000f000e000c000b0008000a00010001000100010001000d0008000b00090008000a0009000a000900090008000800010008000100080001000d000b0009000d00080008000c0008000c000b0008000c000d002200080015000100100008000c00090008000a000a000a000f0009000b000800090008000800080001000e048027c7442280030001000e000d000b000d000b04869007442280030001000b048027c7442280030001000b004000010001000100010001000a000a000a000e000a000b000b000e000e000e001200090009001000848a6405ab903280040001000100010001000100010007000a00070001000100090001000100080001000100010001000800010001000a0001000a000100010008000100090008000a0009000a000100090008000800010008000a000800010001000100090001000800080001000800010001000800010001000100080001000100010008000c00090008000a000a000a00010009000b0008000900080008000800010001000e000c0015000c000e000a0010000c000b000c000c000c000100010001000100010010000a0012000a000a000a000b000a000b000a000a000a0001000a0001000a0001000e000d0010000d000f000a0026000a000b04e1b5b9440480030001000c000e0001000b0001000b0001000c000a000a000a000a000a000a000a0017000a0013000a000b000a000a000a000100120480de0744228003000100140019000f000f000f04869007442280030001000f0480de074422800300010011002b00010001000100010001000a000e000a0011000c0013000c0014000e0014001a000b000b0010000b000100010001000100010009000c000900010001000100010001000a0001000100010001000c00010001000c0001000c00010001000a0001000a000a000a000b000a0001000a000a000a0001000a000e000a00010001000d0001000d000f000a0001000a00010001000c00010001000b000c000b0001000c000a000a000a000a000a000a000a0001000a0013000a000b000a000a000a00010001000c0009000c000d000b0008000c000c000c00080008000e000100010001000100010007000c000d000c000c0008000c000c000c000c000c00080008000f00080008000800010013000c0013000c000c000c000c000c0013000c000f000c000d000c000c000c000100100486900744228003000100100019000b0014000b000d000b04869007442280030001000b04869007442280030001000100010001000b0001000a000a000a001200090012002c000e000e000e00170009000d00100009000100090001000900010009000a00070001000100010001000100080001000c000100080008000c0001000900010009000100070001000a000100010008000c000100010001000100080008000c000800080008000100070001000a000c000a000b000a000a000a000b000a000b000a000a000a0001000a0001000a0001000a000c000a000a000a000a000a000a000a000e000a000a000a000b000a000a000a00010014000c0016000c001300170013000c000c0480de07442280030001000c000c0001000c0001000c0001000a0010000a00140010001600170012001800120014000d000f001800848e6405ab90328004000100010001000100010001000900140009000e000c000d000c000c0001000e000c000c0001000c000c0001000c0001000c00010001000a0001000a000a000a000b000a0001000a000a000a0001000a000b000a00010018000e001a000e000100010001000e000e0001000e000e0001000e0001000e0001000c000a000a000a000a000a000a000a0001000a000a000a000b000a000a000a00010001000d0008000d00120010001600100014000f000e000f0012000b0014000b00010001000100010001000b0009000a000a000b000c000c000c000e0009000e000900010001000100010001000c000b000c000b0011000c0010000c000e000b0010000b00010001000100010001001000090010000e000b000c000c000c000e000b000e000900010009000100090001000e000b000e000b000c000c0012000c0016000b001a000b000c0001000e000100010008000b000a0013000a03463939440480030001000c000e000c000c000a000e000a0001000100010001000100080008001100090013000b0001000100010001000e0009000e0009000d000a000a000a00010008000d0009000a00010001000100010001000e0001000e000900110009000a0009000100080001000d000b00100010001000090018000f000a000b000d000b00010001000100010001000e0009000f00090009000a000a000a000a00090009000900010009000100090001000d000a000d000a000c0009000c0009000a000f000e000d0001000a0001000a0001000a0009000900090009000a000a000a00130009000f0009000a00090009000900010010048027c744228003000100110014000d000e000d0013000d048027c74422800300010b43f3f9782280030001002300010001000100010001000a000c000a000d000b001100100010000e00100014000a000a000c000a000100010001000100010008000a00080001000100010001000100090001000100010001000100010001000b0001000b000100010009000100090009000a000a000a000100090009000900010009000c000900010001000a0001000a00010009000a000900010001000e00010001000a000a000a0001000a0009000900090009000a000a000a00010009000f0009000a0009000900090001000100060006000c000a001100120001000100010001000c00010008000a000d0008000d000f0001000d0008000f000a0001000100010001000900010008000800080008000900080001000c000d000d00160008000800010008000c00010008000c000d00110008000d0001000f0008000e000a000800010001000100010001000100080009000800080008000100010001000100010001000c000a000c000100010008000100010008000100010001000100080001000a0001000b000c000b0001000a0008000800080008000d0008000100010001000f000100080008000a000800010001000800010001000f0008000f000100010008000e000a0008000b000e000b0001000a000a000800090008000800080001000c000a0013001100010001000100010009000900100001000e000c000e000100010007000a0007000d2c04000886806aa27ab9283380060001001000130001000100010001000b0001000d001b000b000c000f0013000100080008000800010006000f00090009000a0001000100010001000c00080008140a29114b5a6d8eee8f1acb61f0967da8538009000100120008000d000f00010007000f000b000900090008000100010001000c000100080008000d0008000800080001000800010001000900010001000b000a000b000100080008000b0001000800010009000100010001000100010001000b000e000b0001000a000d000a000b000a000b000a000100010001000900090008000b000a000b0001000a000800080001000800080008000100010001000100010001000b0010000b0001000a000c0888d51555407df9283380060001000a0001000a0001000a000100100009000b000a00010001000100010009000100100009000e0009000e0009000100010001000100010001000b000c000b00010009000e000900010009000100090001000a00070012000b000d00190001000100010001000b0001000f0019000b0017000f000b000100070008000700010006000100070008000700070007000800130008000c0009000b000b000b000d000e000c001300010001000100080001000a000b000a000a000a000e000a000e000a000a000a000b000c0001000a000100010008000f000d000c0008000b000a000b0008000a000800080011000100080008000100070007000700090009000800130008001100010001000100010007887bc4d05a249476587e1a2c0416800800010001000f000d3933f4377841879e537d7c14284380080001000d3933f437784187a426c53c062843800800012eea800884006c047ab92833800600010009000800010007000800090009000900080001000100010008000100080008000b00b6295693ac4e563c14800500010008000800010001000800070007000700090008000900080008000b000a000b000800080008000a000b0001000800010001000c000a000d000a0010000b000e000b000d000a000d000b00010001000100010001000b0008000b000c0008000b000a000b0008000a00080008000d0008000800080001000b000a000b000a000f000b0010000b0011000a088afd39782280030001000b000d00010011000100010009000b0009000b000904e04939440480030001000b000c000b00200009000d000a0001000100010001000100090007000b0008000b00080008000100010001000800080008000b000b00090008000900010007000900080009000900080001000100010008000100080008000b00080008000800010007000100070007000700070007000f000c000a000a000b000b000d000b000f000c000b000b00010001000100010001000a000b000a000a000a000b000a000b000a000a000a000b000c0001000a00010001000b000b000b000a000a000b000a000b000a000a000a000b000d0001000a000100010007000a000a000900090009000b000a000b000900090009000a000b0001000900010001000700070009000c00070007000100070007000700070007000c000a000d000a000f000b000d000b0013000a000b000b00010001000100010001000a000a000a000a000a000b000a000b000a000a000a000b000c0001000a00010001000b000a000b000a000f000b000a000b000f000a000f000b000d00010011000100010007000d000900090009000d000b000a000b001100090009000a000b0001000f0001000100070007000900070007000700010006000a0009000a00091540088c8c0440007fd9283380060001000a000c000a000b0019000b0011000b0016002c001600260020000b0018000c001e000b001100010009000b0025000b000d000b000b000e000e0015000d000b000b000c00f9c058a1314aabec4280050001000b00f9c058a1314aabec42800500010001000d000b000b000b000e000b000c000b0019000b000d000b0001000b0001000b00010001000d0001000d002080c08794401037e248fc80d514fc7e2083c6105e306203a5fc0559ab305580100001000a00010001001b000c000a00010001000c001b000c0001000c0001000a0001000a000a000b000a000c000a000a000a0001000a000c000a00010001000100010001000a000a001a000a0001000e3ed1ba57c103081480050001000a000e00010001000a000100010001000100010001000a000a000a000a1540088c8c0cc0c07fd9283380060001000a000d000a0001000a000a000a00010001000a000b000a000a000a000b000a000a000a000a000a000c000c0001000a00010001000c000c000c000c000c000c000c000c000e000c000e000f000100100001000c0001000a000d000a000b000a0012000a000a000a000a000a000a000c0013000a000d000100090009000a0009000a000900090009000b000b000b000b000b000b000b000b000b000b000b000b000c0011000b000b0001000c0001000c000d000c0001000c000c000c000c000c000c000c0001000c000f0001000a0001000a0001000a000a0010000a0001000a0001001000010010000b000a000100090001000100010001000a000a000a000a000a000a000a000a00010010000a000a00010001000a000d000a000d0010000c000a000a0014000c000a0010000c00010012000100010009000a000b000a000b000a000a000a000a000e000a000a000e000c000d000a000d00010009000c000a0009000a001000090009000b000b000b000b000b000b000b000b000f000b000b000b000c000b000b000b0001000c000d000c000d000c000c000c000c0010000c000c0010000c000f000c000f0001000c0001000a0001000a000a000b000a0001000a0001000a0001000a000b000a0001000e0001000100010001000a000a000a000a000e000a000a000a0001000a000a000a0001000100060009000f0009000a0009000b000a0009000900090009000b000b00010009000100010008000900170009000a0009000e000a00090009000900090009000b015488cc0ffd9032800400010009000c000100080008000a0009000a000800080008000a000a000a000a000a000b000b000b000a000a000a000a000b000a000a000a0001000b0001000b000c000b0001000c000b000b000b000b000b000b0001000b000e0001000a0001000900010009000a000a000a000100090001000900010009000a00090001000800010001000100010009000a000a000a0009000900090009000100090009000900010001000600060009000900090009000900010001000c000c000d000d000f000d00010001000c000c00010001000100010001000c0001000c000c000c000d000c000d000c000c000c000c000c0001000c00010001000d0001000d000c000c000d000c000d000c000c000c000c000f0001000c000100010009000c0001000b000b000b000d000c000d000b000b000b000b000b0001000b000100010009000900090007887bc4d05a2de4f1944b0da8841680080001000f0019000f000f000100010001000f000f000f000f014140028fccc283ebfd9015800600010010000f0010000100090009000100060006000600010009000b0009000b04db47c744228003000100140034001404db47c74422800300010019001700190018001400160014000100010001000100010009000c000a000c0014000c000c000c00100009000b001300010001000100010001000c000d000c000b00110010000b00100013001a000b0017000d0001000100010001000a000c000a000c000e000c000b000c001400090009000b000e0001001000010001000f0010000f000e000e0014000f0014000e000e000e000f00100001000f000100010010000c0014000c000d000e0012000e02ec8ae405ab903280040001000c01cc89dc07dd9032800400010013000d0001000f000100010008000a00110009000a0015000a0001000100010001000e0009000b0011001e000a000a000a000100290e8f0002830cc1416bfd901580060001001b0e8ec002830cc1416bfd9015800600010001001a0001001a0ece0002838cc1416bfd9015800600010001001c001a0ecec00283ccc3c1ebfd901580060001001d001b001d0001000a000a000a000a000c000100010001001200090009000b000c000a000e000a00010001000600090008000900090008000c000b000c000b0013000c000e000c000f000b000d000d00010001000100010001000c000d000c000b0011000c000b000c0013000b000b000d000d0001000100010001000c000b000c000b000d000c000b000c0013000b000b000d000d0001000f00010001000f0010000f000e000e0012000f0012000e000e000e000f00100001000f00010001000b000a000b000a000c000c000b000c00c48a6405ab903280040001000a000a000c000c0001000e0001000100080008000b0008000800080001000600060010000c0023000c0010000a0012000c0012000f0013000c001100010014000100010014000a0018000a000a000a000b000a0021000a000a000a0001000a0001000a00010010000d0014000d000f000a001d000a00160013004d745fb7861f42d04280050001000e0010000b0011000b0001000c000a000a000a000a000a000a000a001a000a000d000a000b000a000a000a000100160480de07442280030001000e000e001000120017000e0014000d0014000d00110001001200010001000a0010000a000c000c000c000c000e000e001a00150019000b0012000b000f00010010000100010009000c000900010001000100010001000a0001000100010001000100010001000c0001000c00010001000a0001000a000a000a000b000a0001000a000a000a0001000a000c000a00010001000d0001000d000f000a0001000a00010001000100010010000b0011000b0001000c000a000a000a000a000a000a000a0001000a000d000a000b000a000a000a00010001000e000e000e001001cdddcc07dd903280040001000a000e000e00120013000a000c001600010001000100010010000c0010000a000a000a000c000a0013000a000a000a0001000a0001000a0001000e000f000e000e000a000a000e000a0012000e000a000e00100015000a001000010011000c0011000a000a000a000a000a0010000a000d000a000b000a000a000a0001000f04869007442280030001000f0014048690074422800300010012000d000e000e000d000e001500170001082fdd7dd0048003000100010001000a000c000a00143ffc78038002000100140012000e000e001200150011000b000b0012001600010010000100010009000e000900010001000100010001000a0001000100010001000a00010001000c0001000c00010001000c0001000a000a000a000b000a0001000a000a000a0001000a000c000a00010001000c00010001000a000a0001000a00010001000a000100010001000a000100010013000c000c000a000a000a000a000a0001000a000d000a000b000a000a000a00010001000a000c000a000b000a000a000a000b000a0025000a000a000a0001000a0001000a0001000a000c000a000a000a000a000a000a000a001e000a000a000a000b000a000a000a0001000e000c000c000c000c0014001d000c0018000c0018000c000d000c000c000c0001000a0012000a001c0017000e000e00100013001c00120017000d0015000d001100010012000100010009000e0009000f000c000c000c000c0001000c000c0001000c000c000c000d000c000c000c00010001000a0001000a000a000a000b000a0001000a000a000a0001000a000b000a00010010000e000e000e000e00010001000e0001000e0001000e000f000e000e000e0001000c000a000a000a000a000a000a000a0001000a000a000a000b000a000a000a00010001001000120010001401d4cccc07fd900580040001000e0012000e000d0014000d001c001b00010001000100010011000c0011000e00090010000e0010000f0009000f000f00010001000100010001001000140010001800130019001200605c90f7efc962d00680050001000d0012000d001e001f00170015001000010010000c0010000e000c000a000a0012000d00090009000f00110001000e000100010010000e0010001002c6aacc07ab9032800400010013000e000c000b000b000b001100130001082fdd7dd0048003000100010001000c0009000c00100010001000120017001400120018000c04802d79442280030001000c000e00170001001d000100010010000b0010000d000a000d000d000d000a000c000c000a000f000a000a000a000100080010000b0010000d000a001100110011000e0010000a000a000f000a000a000a00010011000e0011001000010001000c0017000f000b000b00110013000100010001000100010001000100010009000a0001000a00010009000100010001000a000a000a00010011001000110012000100010001000e000d000d000d00130015000100010001000100010001000100010001000a000a000a00010009000900010001000a0001000a00010001000c00100019000b000b000f0022000c0015000b0014000b000c000b000b000b0001000e0009001300090009000a000a000a001b00090009000900010009000100090001001d0014000f0b5f513578048003000101dc89cc07dd90328004000100130010001d0013000f000c3ffc7803800200010001db79a0b0c5a81a2a13b77bce7c1680080001000f0001000f0001000a0009000900090009000a000a000a0016000900090009000a0009000900090001000c048027c74422800300010015000b000b00130015000c0012000b0012000b000c000b000b000b0001000a000e000a001e001500140017001e00190014001f000e00848a6405ab903280040001000e0016001e00010026000100010008000c895407df9032800400010008000c0001000b000b000b0001000c000c0001000b000b000b000c000b000b000b000100010009000100090009000a000a000a000100090009000900010009000a00090001000e00010001000d000d00010001000e0001000d0001000d000e000d000d000d0001000a0009000900090009000a000a000a0001000900090009000a000900090009000100010009000b000a000b00090009000a000d000a000f0009000b0009000100090001000900010009000a000c000a000a0009000a000a000a000d000900090009000c0009000900090001000e3ffc780380020001000e048027c7442280030001048027c74422800300010013000e000c000b000b000b000b082fdd7dd004800300010001082fdd7dd00480030001000b0001000a0009000a000f3ffc780380020001000f082fdd397804800300010014001200120012000c00848a6405ab903280040001000c00848a6405ab903280040001082fdd7dd00480030001000100180001000100080008000a000c000e000c000c000b0001000c000c000f000b000b000b000e0001000b000b00010001000a000100090009000a000a000a00010009000b000900010009000a000900010010000100100001000100010001000e000d000d000d000d000100010001000d0001000a000c000a000a0009000a000a000a0001000900090009000c0009000900090001000100060007000600060006000100070009000a0011000a000800090008000d0009000b0009000e0001000100010001000100070008000a000c000a00080009000a000d0008000800080009000a000100080001000100070009000e000c000e00090009000b0009000900090009000a000b000100090001000100090007000700070007000800090001000100010001000800010008000d0009000100090001000b0001000900090001000700080001000b000100080001000a000d0008000800080009000a0001000800090001000100090009000900090009000b000b0009000900090009000a000b000100090001000100090008000800080008000a0009000a000b0009000800080001000800010008000100090009000900090009000d000b000b0009000a00090009000b000f000900090001000d0008000b00080008000a000a000a0010000900090008000a000800080008000100070009000c0009000c00090009000b0009000b000a000a000a00090001000900010009000100090008000800080007000100080001000b00080001000a00010008000800080009000a0009000800090001000700010001000100010008000a000a000a0008000900080008000a0008000800080001000700010007000c000a000c000a000b000f000d000b000900150009001b0001001100010009000100070009000a000a000a0009000f000b000b0009000a00090009000b00110009000900010007000c0011000e0011000b000b000d000b000b000c000b000b000d000d000b000d000100090007000700080007000700090001000100100001000d000d000f000d000d000e000d000d000f000d000d000f000100070009000100080009000800080008000c000a000c0008000800080009000a000100080001000100090008000800080008000a000c000a000f0009000900080001000800010008000100080008000800080008000a000a000a0008000900080008000a000800080008000100080008000800080008000a000a000a000d000900080008000a00080008000800010007000900090009000700080007000700090007000700070001000600090008000900060006000600070008000100010001000100080009000a00090008000800080009000a000800080001000100010008000100080008000a0009000a00010009000800080001000800080008000100010001000100010008000a000a000a0008000900080008000a000800080008000100010008000100080008000a000a000a0001000900090008000a000800080008000100070009000800090008000800080007000a00070008000700010006000800010008000100080009000a00090008000800080009000a000100080008000100010008000100080008000a0009000a00010009000900080001000800080008000100080008000800080008000a000a000a0008000900080008000a000800080008000100080008000800080008000a000a000a0001000900080008000a000800080008000100070009000900090007000800070007000900070007000700010001000b000b000b000b000d000c000e000c000e000c0013000d000e0001000f00010001000c000c000c000c000c000c000d0010000e000c000c000c0001000c0001000c0001000b001d000b0012000b0014000e000f000e000f000b001600180027000b000f00010015000c0011000c000c000c001c001000100011000c000c000d000c000c000c0001000b000b000b000e000d000f000d000b000e000c0012001000110001000f000100010009000b000b000b000e000d000f000d000b000e048695b9440480030001048695b9440480030001001700110001000f00010001000e001100130011000f000b000f000b001300100013001000010001000100010001000f000c000f000c0001000a0001000e000c000e00010001000d000b0012000e000e000d000e000d0001000a000b000c000b0001000d00010001000b000a000b000a0010000b000c000b000100010001000100010017000f0001000f000d0001000a000d004f001f0015001f00010001000b0001000b000f000d000100010001000a0001000a0010000b0011000b00010001000d000d000d000d000f000e0010000e0010000e0015000f00100001001100010001000b000a000a000a000a000a000b000a000c000a000a000a0001000a0001000a0001000d000d000d000d000d0010001000100012000f000d000d00120015000d000d00010025000a0013000a000a000a000a000a0014000a000a000a000b000a000a000a0001000900090015000b0015000b000b000b000b000b000c000b000b000b0001000b0001000b00010009000e000c000c000c000c000c000c000c000c000c000c000c0001000c0001000c00010009000900090001000a0001000c0012000100010001000b000a000b000a0010000b000c000b0001000900010001000100010010000a0001000a0001000a000a000a0001000a000c000a000100090001000b000b000b000b000d000c000e3ffc781280020001000e000c00133ffc781280020001000e0001000f00010001000e000c000a000c0019000d00110010000b000a000b000a00010001000100010001000b0014000b0010000b000e000e082fdd39782280030001000e000d000b000b00100021000b082fdd7dd0228003000100010010000c000d000c000f000d001200100010000a000d000a00100001001100010001000b04e1b5b9440480030001000b048695b9440480030001048695b9440480030001048695b9440480030001000d048695b9440480030001000e000c000b000e048695b944048003000101108d440fdf903280040001048695b944048003000101108d440fdf90328004000100010009000b0018000b0012000b002b000d048695b9440480030001000e000c000b000b00310047000b01108d540fd790328004000100010009000f000f0017000f001c00180013001000110012000f000f001200150021001a00210001000e000e0001000a0001000d000c11403333b3f0e280ebab90158006000100010001000d000b0016000b11403333b3f0e280ebab9015800600010013000e00130001000a0001000100010001000a001c00010001000d0001000a000d00270011000a00110001000a0001000d000f000d000a0012000c0017000c000b000a000b000a00010001000100010001000b000a000a000a000a000a000c000a0010000a000a000a0001000a0001000a0001000d000a000d000a0010000a0017000a001a000a000a000a0001000a0001000a0001001c000a0011000a000a000a000a000a0012000a000a000a000b000a000a000a0001000900090009000900120009000f0009000a0009000900090001000c0009000c000900090008000900080001000100010001000c000100010001000d000b001200010001000a000e0001000100010001000100010010000d0a250e06802280030001000c000b000a000b000a000a000100010001000100010001000100010001000f0001000f000d0001000a000d000100010015000100010001000100010001000f000d0014000c0014000a0011000a001000010011000100010010000900170010000f000c000f000c000d000b0015000b000100010001000100010012000b000c000b000b000a000b000a0001000a0001000100010001000a0001000a000a000a000b000a000c000a000a000a0001000a000a000a000100010001000100010010000a000b000a000c000a000a000a0001000a000c000a00010001000a0001000a000a000a000a000a0001000a000a000a000b000a000a000a000100090009000a0009000b000900090009000f0009000c000900010001000100010001000c00010011000f000d000b0016000b0001000a000e0001000100010001000100010012000d000e000b000b000a000b000a0001000c000a000c00010001000100010001000a000100110011000d0010000a000d00010011000a001100010001000100010001000f000d0016000b0010000a0010000a0010000c0011000c0001000e0009000a0009000f0012000e000e03fff81280020001000a000a000a000100010001000100010012000b000c000b000b000a000b000a000100010001000a00010001000a0001000a000a000a000b000a000c000a000a000a0001000a000a000a00010001000a0001000a0010000a000b000a000c000a000a000a0001000a0001000a00010001000a0001000a000a000a000a000a000e000a000a000a000b000a000a000a0001000900090009000900120009000f0009000a00090009000900010001000700090009000a00090008000c0008000d000b000b000b001600010001000100080001000700080009000900090008000c000a000d0008000c00080008000c000100080008000100070009000f000c000f00090009000b0009000900090009000c000d000100090001000100090007000700070007000a000b0001000100010001000800010008000d000b0001000b0001000d00010009000800010007000800090009000900080001000a000d0008000c00080008000c00010008000800010001000900090009000a00080008000c0008000800080008000d00010001000800010001000700090008000900090008000b000c000b0008000a00080008000100080008000800010007000b0009000b000a0009000b0009000b000c000a000c0009000100090001000900010010000b0012000b000b000b000b000b000e000b000b000b0001000b0001000b00010007000d000b000c000b000b000b000b000b0013000b0010000b0001000b0001000b0001000e00cddccc07fd903280040001000e0028000c00cddccc07fd903280040001000c000c000c000f000c00cddccc07fd9032800400010001000100010001000104e04939440480030001000a000f000a000a000b000a000b000d000a000a000a0001000a0001000a0001000e000d000e000d000c000c000c000c000c000c000c0011000100150001000c00010007000100010001000100080008000100080008000800080001000100090008000900010007000900080009000900080001000100010008000100080008000100080008000800010007000100070007000700070007000c000e000b000e000b000f0011000b000b0010000b000b0013000d000b001500010009000b0007000800070007000b0001000d000d000d000d001100150017000d0014000d000d0017000d000d000d000100070007000100070007000700070007000c000b000b000b000b000b000b000b0013000b000e000b000d000b000b000b0001000b000c000b000b000b000b000b000b000b000b000b000b000d000b000b000b0001000c000b000b000b000b000b000b000b0010000b000b000b000d000b000b000b00010007000b000a000a000a000a000b000b000b000f000a000a000a000d000a000a000a000100070007000d0001000d000d000d000d000d000d000d000d000d000d000d000d000d000d0001000700070007000100060009000800090006000800060006000a0006000600060001000b000e000b000e000c000b000e000c000d000b0015000d000e0001000e00010001000d000c0016000c000e000b0011000d000b000a000b000a00010001000100010001000b000a000b000b0013000f000e000f000d000d000a000d001300230017000e0001000a000c000e000c000f000b0012000d0011000a3ffc780380020001000a00100001001100010001000d000e0010001800100011000b0011000b001300100013001000010001000100010001000d0009000f000c000f000c000e0001000f0001000c00010010000e000d000b0017000e000e000d000e000d00010001000100010001000100010001000d000b000a000b000a0010000b000c000b0001000f000a000b000f0013000f0012000f000d0011000a000d0013001f0017001f0001000a0001000c0001000f00010001000d0011000a000d54cd57d7900580040001000a0010000b0011000b00010001000d000f000d000b00110012000c000b001300153ffc780380020001000e00010001000100010001000b000a000a000a000a000a000b000a000c000a000a000a0001000a0001000a0001000d000b000d000b000f0016000c000b000d00130012000b0001000b0001000b0001001a000a0011000a000a000a000a000a0014000a000a000a000b000a000a000a0001000900090019000b0019000b000b000b000b000b000c000b000b000b0001000b0001000b000100090010000c0017000c000c000c000c000c000c000c000c000c0001000c0001000c00010009000900090001000a0001000c00010001000100010011000a01408d548fdf903280040001000a0001000b0001000b000100090001000100010001000a000a0001000a0001000a000e000a000b000a000a000a000100090001000b0010000b000c000c001b000e000c000d000b3ffc781280020001000b000e0001000e00010001000f000c000f000c01588d4407df903280040001000f000f000b000e003a000b000b0001000b0001000b0001000b000a000b000b000a0017000e000e000d000d000a000d00100011000a00110001000b000c000c000c000b000f000b000b0010000b000b000b000c000b000b000b0001000d54cc07df9005800400010009000d0009000f00170014000f00140017001300100013000f000f000c000f00170010001b00110001000e000e000d54cd47df9005800400010001000d54cd47df9005800400010001000c000100120023000d000b000d54cd47df900580040001000b00270013000e00130001000a000f000a000b000f000a00010001001f000d000d54cd47df900580040001000a000d00230011000a00110001000a0001000d0011000d000a000e000c0015000c0011000a088afd39780480030001000a000f0001001000010001000b000a000a000a000a000a000c000a000f000a000a000a0001000a0001000a0001000d000a000d000a000a000a0015000a0023000a000e000a000b000a000a000a00010013000a000f000a000a000a000a000a000e000a000a000a000b000a000a000a00010009000900090009001c000e0014000e000e0018000e000e000e000e000e000e000f000e000e000e0001000900090009000a0009000900090001000b0009000e0009000d00088d5407df9032800300010008000c0001000100010001000d000b0013000b0011000a0a250e06800480030001000a000d000a000f000100010001000a0001000a000a000a000b000a000c000a000a000a0001000a000a000a00010001000100010001000a000a0010000a002a000a000e000a000b000a000a000a00010001000a0001000a000a000a000a000a0001000a000a000a000b000a000a000a000100090009000a0009000b000900090009000d0009000a00090001000d0001000100010001000d000b0013000b0011000a016c7f2ea80480030001000a000d0001000f000a00010001000a0001000a000a000a000b000a000c000a000a000a0001000a000a000a00010001000a0001000a000a000a0010000a001d000a000e000a000b000a000a000a00010001000a0001000a000a000a000a000a000e000a000a000a000b000a000a000a00010009000900090009000d000900090009000a0009000900090001000100060009000a00090009048529394404800300010009000c000a04852939440480030001048529394404800300010009048529394404800300010485293944048003000100010485293944048003000100010001000b000b000b000b000b000c000c000f000c000b000b000b0001000b0001000b0001000900170009000f00090013000c00150010001e000900140026000b0009000b0001000b000b000b000b000b000c000e000f000e000f000b000b0013000b000b000b000105b2016c801d31ac8b640010258efc34800800010008000c000d000c000c002d000c000c000c00350033000c04852939440480030001003b0001003300010001000a0010000a00100b6396b5780480030001000a000c000a0015000b000a000b000100010001000100010011000900080009000100100001001000266ac432254a0e702b7d1401954ff0142a10b468edc0ab1045800d00010005cba108ad2c4e7c434d87a14173ab90258009000100010001001b001000012a19bc651209597fbf9b2439b6beb51de0d364c0d85edd45fc36800e000100100005cba108ad2c4e7c434d87a14173ab9025800900010016003f001300010009000a0001000a0001000d00010001000b0009000100010005cba108ad2c4e7c43506c054173ab902580090001000a000a000a00010001000100130001000100130001001322802200b3b0d1406bab90158006000100016d364016c8334aa1d369b20d51ab9025800900010001001200016d364016c8334aa1d91e8b0d51ab90258009000100140013001400010001000a0001000a000b000d0001000105b2016c801d31ace6856c90258efc3480080001000900090001000b000a000d000a00010001000b000b000b000b04adb7c7442280030001000b000e000c04e0493944048003000104e04939440480030001000b02e88ac407ab9032800400010027f69137e1de9f88148005000100013280a200b330c0006bab90158006000100010001000a0009000900090009000a000a000a000a00090009000900010009000100090001000b000b000b000b000b000c000e000e0012000d000b000b000f0012000b000b000100170009000f00090009000a000a000a0011000900090009000a0009000900090001000800090011000a0011000a000a000b000a000b000b000a000a000a0001000a0001000a000100090009000800080008000100090001000b045298944c2280030001000100010001000b0009000e000900408ac6afab903280040001000a000a000a0001000800010001000a0001000c000a0001000a000a0009000e0009000c0009000a00090001000800010009000a00090009048529394404800300010009000c068f64fd442280030001048529394404800300010009000904852939440480030001000b00010485293944048003000100010001000d000b0009000b000b000d000d000f000b0009000d001000010001000100010001000900100009000d0009000a000c06789cf97822800300010010000b00090009000d001a00090675c43dd0228003000100010009000b0009000b000b000d000c000f3ffc780380020001000900090010000b0001000d0001000100080008000c000e000c000d000c0014000c000c0013000c000c0015000e0021000c0013000100080010000b04e04939440480030001000b000d000b011088cc07fd903280040001000c048529394404800300010012000b000b04852939440480030001000d000d000b000d00010008000b000d0001000d0011000d0001000e00010001000d000d0001000d000f000d000f00010001000f0012000f011089cc0fdd903280040001000d0011000d00140012001100100001000d0001000d00010008000d000f000d000f0014000d000e000d0016000d000d0010000d000d0016000d00010001000b000d000b000904adb7c7442280030001000c000f000c000b0009000e000900010001000100010001000a0009000900090009000a000c000a000a00090009000900010009000100090001000b0009000b0009000c000a000f000a000a0009000e00090001000900010009000100100009000d00090009000a000a000a000c000900090009000a0009000900090001000800090009000904529d794422800300010008000b000800090008000800080001000d17c74422800300010009000a000900090007000a00070009000100090001000100090001000100010001000900010001000100010009000100010001000100010282aac627ab903280040001000d08b226965822800300010010000b000900ba73ceb9b5c488644280050001000e00090001000100010001000900010009000100090001000e000100010001000900010001000b0009000b00010001000100010001000b000d08b22696582280030001001000808ae625ab90328004000100090009000e000b0001000d0001000100121a4aa40480030001000800121a4aa40480030001000b001100090008000900121a4aa40480030001000a0013000a0001000100010001000101c1cddc8fdd900580040001000a0018000a000b0009000e00090001000900010001000100010009000100090009000a000a000a000a000900090009000100090009000900010001000100010001000c000a000a000a000a0009000e00090001000900010009000100010009000100090009000a000a000a0001000900090009000a0009000900090001000800090009000900090008000800088ac6efab9032800300010008000a000800010009000100090001000100090001000a0001000900090001000b00010001000900010001000100010001000888cd17fd903280040001000d000a000a000b0009000889dd17dd90328004000100100001000b0009000b000100090001000900010009000a000100010001000100090009000100010009000100010009000100090001000b000d01388693882280030001000a000888cd17fd903280040001000900090010000b000b000d000b00010008000800140008001000121a4aa404800300010008000b00121a4aa4048003000100100008001000010001000100010001003ffeef75dd900580040001000a0011000a000b0009000e00090001000100010009000100010009000100090009000a000a000a000a000900090009000100090009000900010001000900010009000c000a000a000a000a0009000e0009000f0009000b0009000100010009000100090009000a000a000a000c000900090009000a00090009000900010008000900090009000d1e8aa422800300010008000b00080009000800080008000100010006000500070009000a0011000a0001000100010001000a000b000a000a000800090008000b000100070008000a000c000a0008000100010001000800080008000a000a00090008000b0001000700010001000100010009000b000b000b000a0001000a000a000800010008000b0001000a0001000a0001000a000f000a000f000a000a000a000c000c0001000a000a000100080001000900010008000b000a000b000800080008000a000a00010008000b00010007000700070009000900090010000c00100009000100010001000900090009000b000b000900090009000100070007000100090009000900090009000100010001000900090009000b000b000b00090009000100090008000800080001000100010001000b00010008000800080008000900080001000900090009000900090001000100010009000100090009000b000f000900090001000d0008000b000800080001000100010001000100010008000a000800080008000100010008000100090008000b000a000b000800080008000a000a0001000800010001000b000a000b000a0010000b000e000b000d000a000d000c000d000100010001000100010001000100010008000b000a000b0008000a00080008000a00080008000800010001000a0001000a000f000b0010000b0011000a01408d548fdf903280040001000c000c00010011000100010009000d000900010009045298944c2280030001000b000c000b000b0009000b000b000b00010001000100010009000700070007000a0009000a00090001000100010001000b0001000b000900090009000900090001000700010007000c000a000c000a0001000100010001000900010009001c000d0011000b0009000100070009000a000a000a00090001000100010009000100090009000b001100090009000100070001000100010001000b000b0001000b000b0001000b000b000d000d000b000d0001000a0001000a0001000a0001000a000b000a000a000a000c000c0001000a000a000100070007000a0001000900010009000d000a000d000900090009000b000b0001000900090001000700070009000900070009000100080009000800080008000100010001000800080008000a000a000a0008000a000100090008000800080001000100010001000a0001000a000800080008000a00080001000800080008000800080001000100010008000100080008000a000800080008000100080008000800080008000100010001000d000100080008000a00080008000800010007000b000a000b000a000f000b000d000b000c000a000c000c000d0001000100010001000100010001000a000a000b000a000b000a000a000a000c000c0001000a000100010001000a0001000a000f000b000a000b000f000a000f000c000c000100110001000100070001000900010009000d000b000a000b001100090009000b000b0001000f000100010007000700090007000700070001000600010001000100010008000800010001000800080008000a000a000d0008000d00010001000800010008000100010008000100010001000800080008000800010008000100010001000100010008000c000100010008000100080008000a0008000800080001000100080001000800080001000100010001000100010008000a00080008000800010008000a000a000a000900090009000700070007000c00070001000a0001000a0001000a0001000a000a000a000a000a000c000c000b000a000a00010001000100010001000a000100010001000c0001000c000c000a0001000a000f0001000a0001000a0001000a0001000a000a000a000a000a000a000c000c000a000c00010001000100010001000a0001000a0001000a000a000a000c000c0001000a000f00010009000d0009000d000900090009000b000b000d000900090001000800010008000100080001000a0008000800080008000a000a000d0008000d000100010008000100080001000100080001000a0001000a000800080008000100080001000800080008000800080001000a000c0008000900080008000a0008000800080001000800080008000800080001000100010001000100080008000a00080008000800010007000a0009000a0007000900070007000900070007000700010006000600060008000800070006000700010005000700090009000a00090001000100010001000900010009000e0008000e0008000800010007000800090009000900080001000100010008000100080008000a000e000800080001000700010001000100010009000b000b000b000900010009000100080001000800080001000a0001000a0001000a000e000a000e000a000a000a000b000c0001000a000a000100080001000d00010008000b000a000b0008000a00080008000a0001000800080001000700070007000800090009000f0010000f0009000100010001000900090009000a000b0009000900090001000700070001000900090009000a00080001000100010008000800080009000a00080008000800010007000900080009000900080001000100010008000100080008000a0008000800080001000700090001000900010008000b000a000b0008000800080009000a000800080008000100010001000100010010000b000e000b000d000a000d000b0001000a000d000a0001000b0008000b00010008000b000a000b0008000a00080008000a0008000800080001000b0001000b0001000f000b0010000b0011000a0002f2d4d495548f104280050001000b0015000a0011000a000100080001000100010001000c88cd57fd903280040001000b000c000b00180009000a000a00010009000b0009000100080007000d0009000d000c0001000100010001000a0001000a0009000900090009000900010007000700070001000700070007000700070001000100010001000b000b000d000b000b0001000b000100010001000a000a0001000a0001000a0001000a000b000a000b000a000a000a000b000c0001000a000a0001000b0001000b0001000a000b000a000b000a000a000a000b000c0001000a000a00010007000a0001000900010009000b000a000b000900090009000a000b0001000900090001000700070009000e000d000d000d000d000100010001000d0001000d000d000f000d000d000d0001000700070001000700070007000700070001000100010001000f000b000d000b0011000a0011000b0001000a000d000a0001000a0001000a0001000a000b000a000b000a000a000a000b000c000a000a000a0001000b0001000b0001000f000b000a000b000f000a000f000b0015000a0011000a00010007000d000100090001000d000b000a000b001100090009000a00110009000f00090001000700070009000700070007000100060001000100010001041e3062001037e248fc80d514fc7e2083e68d00879443a5fc0559ab3055800f0001000a00010001001b000c000a001022803333b3f0f3c0ebab901580060001000d0019000d00010001000100010001000a000a0001000a000c000a000a000a0001000a000a000a00010001000100010001000a000a0001000a00170001000a000e000c000c000a000c00010001000100010001000a000a000a000a00c08ccd57fd903280040001000a000d000a000c000a000a000a0001001386caa40480030001000a000c000a00180009000a000a000a0009000a00090001000a0001000a0001000a0001000a000a000a000a000a000b000c000b000a000a00010001000100010001000a000a0001000a000b000a000b0001000a0001000a000a0001000a0001000a0001000a0001000a000a000a000a000a000a000c0013000a000c00010001000100010001000a000a000a000a000a000a000a000a000c0001000a000a00010009000a0009000a000900090009000a000b000f000900090001000a0001000a000100100001000a000a0014000c000a00100014000d0012000d00010001000100010001000a000a0001000a0010000a000b000a0001000a000a000a0001000a0001000a0001000a000a000a000a000e000a000a000e000c000c000a000c00010001000100010001000a000a000a000a000e000a000a000a000c000a000a000a0001000c000a0009000a001000090009000a00100009000e000900010006000900010009000100090001000a0009000900090009000a000b00010009000a000100010001000100010009000a0001000a000a0009000a0009000a0009000900090001000900010009000100090001000a00090009000900090009000b00010009000b000100010001000100010009000a000a000a0009000900090009000b00090009000900010008000a0009000a0008000800080009000a0008000800080001000600060008000600060006000100050001 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_20L : gtree 5 (rootTable ⟨2, 0, true⟩) 105 h2 [h1, h0]
    0x4 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_20R : gtree 5 (rootTable ⟨2, 0, false⟩) 105 h2 [h1, h0]
    0x60008000800090008000700080007000800080008000d00090008000a00090008000800190008000900090001000800010001000b000b00110012000f000f000b000b0012000c000c000c0001000100010001000100080009000900090008000900090009000800090008000800090008000800080001000700080008000100010008000100090008000800010008000100010009000800090001000700080009000900090008000900090009000800090008000800010008000800080001000700010006000700080008000800070008000800080007000c000d000c000d000c000d000c000d000f0010000d000c0001000c0001000c0001000700070009000a000a000a0009000a000a000a000900010009000900090009000900090001000700070007000100060008000b0198d80407fa903280040001000b000800080009000800080009000b000b000b0009000a0009000a000a000d000a00090001000900010009000100080009000b000b000b0009000a000a000a0009001100090009000a0009000900090001000a00010001000f000a000a000b000a000a0001000a000b000a0001000a000100010009000b000a000b0009000a0009000a000100010001000900010009000a0009000100080009000b000b000b0009000a000a000a00090001000900090001000900090009000100010007000600060008000d000a000f00080009000900080008000800080009000a0001000800010001000f000d001200120012000b04e049394404800300010010000c000d000f000d000100010001000100010008000d000a000e00080009000900090008000900080008000c0008000800080001000d0012001b000d000d000e000e000e0017000d0018000d000e000d000d000d00010007000800070008000804852939440480030001000d002000110346e9c7442280030001000a04852939440480030001000d0015000b000a000b000100010001000100010008000700080001000a00010008000100090008000800080008000a000a0009000800090001000700080001000a000e00080009000900090008000900080008000a000800080008000100070001000600070008000800080007000800080008000704852939440480030001001209c65df978228003000100120346e9c7442280030001000f0011000f001a000f04852939440480030001000f0001000100010001000100070007000800070007000700010008000a0001000100010009000a0009000a0009000c0001000100010001000100090001000800090001000c000c0009000a000a000a0009001200090009000c00010009000900010008000a00010001000f000a000a000b000a000a000c000a000c000a0001000a00010001000900080008048529394404800300010001002a001604852939440480030001000c0485293944048003000100010019000c000c000c0001000100010001000100080009000800010001000100010009000a0009000a000900010010000e000a0010000a00090001000800090001000c000c0009000a000a000a0009001000090009000b001000090009000100010008000a0001000a000800090009000800080001000800010001000800080009000100080008000900100009000800090009000900080009000800080001000800080008000100080007000800070008000800010001000100080001000900080008000100080009000900080008000900010001000d0001000d0001000a0001000100010001000a000100010001000100010001000800090001000900080009000900090008000900080008000900080008000800010007000a00010160e8b9b004800300010001000a0001000b000a000a0001000a000b000a000a000a000d0001000700080007000100060007000800080008000700080008000800070001000d0001000d000c000d000c000d000f0001000d000c000c000c000c000c0001000700070009000a000a000a0009000a000a000a000900010009000900090009000900090001000700070007000100010008000800080009000a000700080007000d000c000d000c000c00110012000f000c0011000c000e000d0001000d0001000100080008000b000f000b000900080009000e000b0009000800010008000100080001000700090008000900090008000900090009000c000b0008000800090008000800080001000a0001000a000d00010001000a0009000100010009000a00090001000100010001000800080009000d000a0009000800090001000b0001000800010008000900080001000e000d000e000e000d000e000e000e000d000e000d000d0001000d000d000d000100090008000900090008000900090009000c000b00080008000100080008000800010001000600080007000800080007000800080008000d000c000d000c000c000e000d000c000c000e000c000d000d0001000d00010001000900070007000a0009000a000a0009000a000a000a00010001000900090009000900090009000100070007000700010006000b0008000a00090008000900080009000b0009000a000c000a0009000a0009000b000b0009000a000a0001000c000100010009000b0009000a000a0009000a000a000a000b000a00090009000a00090009000900010008000b0009000a0001000a0009000a0009000b0001000900010001000a000c000a00010008000b0009000a000a0009000a000a000a000b000a000900090001000900090009000100080001000700060007000d0010000d0016000c000f000c000f000c000d000c000d00010001000100010001000d0008000d001100090009000800090008000a0009000800010008000100080001000d000f000d001a000c0017000c0017000c0013000c0b606df978228003000100010013000100010001000d0008000d00110008000900090009000c000a0008000800010008000800080001000d000e000d0011000a000b000a000b000a000b000b000a0001000a0001000a0001000700080007000d0485c8b1442280030001000d0013000b04867ef1442280030001000b0014000b000d000b000d000100010001000100010011000b00110013000b000c000b000c000b000b000b000b0001000b0001000b0001000700080008000100080001000100010009000800090008000100090008000a0008000900080001000e0001000e0012000c000d000c000d000c000d000d000c0001000c0001000c0001000100080001000100080009000900090001000100080008000a00080008000800010001000d000d000d0017000e000f04e049394404800300010012001104e04939440480030001000e000f000100010001000100010009000e00090009000a0009000a0011000a00120012000e000a000d000a000f000b000b000b0001000100010001000100090013000a000b000a000d000b000a000b000f000a000b000a0001000a0001000a000100090001000a00010001000e000a0001000a00010001000100010001000b0001000b000100090001000a000b000a000d000b000a000b0001000a0001000a0001000a000b000a00010009000100080007000800080007000800080008000d0485df79442280030001000d000d000b000c000b000c000b000c000b0013000100010001000b0001000c000a000c000b000a000b000a000b000b000a000a000a0001000a0001000a000100070007000800070007000700010006000a0001000a0001000100010001000100010001000a000c000a00010001000a0001000100080001000100090009000800090001000a0001000800080008000900080001000a000a000a0001000a000e000c000a00010001000a0001000a10fd6c39944868716fd23bb34a56a7cda84480090001000a000c0001000100080001000100080009000900090001000a00080008000100080008000800010001000e00010001000a000b000a000b0001000b0001000a000a000a000b000a00010007000800070001000100010001000b0001000b00140001000100010001000b0001000b000d0001000100080001000a00010009000800090001000100090008000800080001000800010007000a0008000a000a0008000900090009000100010008000800090008000800080001000a0001000a000100010001000a0009000100010009000a0009000a0001000c00010008000100a1f72bc0d97328a8238005000100010001000c000d000c000d0001000d0001000c000c000c000d000c0001000800010006000e0010000f0140c6de2dfc5bd61967d85280060001000d000e000d000e0001000e000101cdda8e3165520f8570b8d68ca0e3e767bc84adc8c11c54800c0001000d0016000d000d00010007000800080007000800080008000e0001000d0017000b000c000b000c0001000c00010001000b0001000b000b0001000f000a000c000b000a000b000a000b0001000a0001000a0001000a000a000a00010007000700010009000a000a0009000a000a000a000100010009000900090009000900090001000700070007000100060001000600060006000600060007000700070006000700060006000800010001000a0001000a0001000b000a000a000a000a000a0001000f000a000b000100080008000800090009000900080009000800080008000100011117f191055868716fd23bb3579953863044800900010001001d5d55dfdb9005800400010001000f000e0017000e000e000e0011000f001d5d55dfdb900580040001000f0001000800080001000600060006000100060006000600060006000700070007000a0015000c000c000c000c0011000d000c0485c8b1442280030001000e0b605731782280030001000d000d0001000d00010001000a000a000a000b000b000b000a000b000a000a000c0001000c000c000c000d000d000d000c000d000c000c000c000c000c000c0001000a000a000a0001000b000b000b000b000b000c000b000c000e000b000c000b0001000b0001000b00010009000900090009000a000a000a000b000900090009000d000b000b000b000b000c000c000c000d000b000b000b000b000b000b000b0001000900090009000100060006000800010001000a00010001000a000b000a0001000a0001000a0001000b0001000b0001000800080008000900090009000c0001000c000c000c000d000d000d000c000d000c000c000c000c000c000c000100010001000b000b000b000c000c000c000d000b000b000b000b000b000b000b00010008000800080008000800080001000600060006000100050006000600060005000a000b000a000a000b000d000c000a000c000a000a000b000c0001000d00010001000b000b000b000b000b000c000b000c000d000b000b000b0001000b0001000b0001000a000f000a000d000a000a000c000a000c000a000a000c000c0001000a00010001000b000b000b000b000b000c000c000c000d000b000b000b000d000b000b000b0001000a0009000a0009000b00090009000b000c000b000c000c000b000c000b000d000b000b000b000c0001000e00010001000c0001000c000c000d0001000e000c000e000c000c000c000c0001000f00010001000a0001000b0001000a000b000a000b0001000a0001000a0001000a000b000a0001000c0001000100010001000a000b000b000b000c000a000a000a0001000a000a000a00010001000c000b000c0013000d000a000f000a000b000a0014000a000100010001000100010009000c000a000c000e000a000b000a000b000b000a000d000a0001000a0001000a000100090009000a0009000a0011000b0010000e000b000c000b000c000b000b000b000b0001000b0001000b000100090009000900010001000100010001000a0001000a0001000a0001000a0001000b0001000b000100090001000a0001000b000a000b000a000b0001000a000d000a0001000a000b000a000100090001000a000b000a000a000b0011000b000a000c000a000a000c000c0001000d00010001000b000a000a000a000a000b000a000b000e000a000c000a0001000a0001000a0001000a000a000a000a000a000b000b000b000c000a000a000a000c000a000a000a0001000a000a000a000a000a000b000b000b000c000a000a000a000c000a000a000a00010009000a000a000a000b000900090009000c000c000c000c000c000d000d000d000e000c000c000c000c000c000c000c00010009000900090001000c000e000c000e000f000b000d000b0011000d0012000d001400010011000100010009000c000b000c000c000b000c000c000c000d000b000b000b000e000b000b000b000100090009000a000a000a0013000e00130010000d000e000e000e000d000d000d000d0012000d000d000d0001000900090009000a00090009000900010008000900080009000b000800090008000a0001000a0001000b0001000c000a000c000a000a000c000c0001000d000a00010001000100010001000a000b000a000b000c000a000c000a000a000a0001000a0001000a0001000a0001000a000a000c000a000c000a000a000c000c000c000a000c00010001000100010001000a000b000b000b000c000a000a000a000c000a000a000a0001000a0009000a0009000b00090009000b000b000a000c000a00010008000a0001000a0001000b0001000b000a000c000a000a000b000f0001000d000a00010001000a0001000a000a000b000a000b000e000a000b000a0001000a000a000a0001000a000a000a000a000a000b000b000b000c000a000a000a000c000a000a000a0001000a000a000a000a000a000b000b000b000c000a000a000a000c000a000a000a00010009000a000a000a000b000900090009000b000900090009000100080001000500050008000a000a000b000a0009000a0009000a00090001000900090001000900010009000100080009000a000a000a0009000a000a000a0009001000090009000900090009000900010008000a000100010001000a000a000b000a000a0001000a000a000a000b000a000b0001000900080008000a0001000c0013000a0001000b000a000a000a000a000a000a0001000a000100010008000800080001000a0001000a0009000a0009000a0009000100090009000a0009000a0009000100080009000a000a000a0009000a000a000a0009000100090009000900090009000900010001000a000a000a000b000e0001000a0009000f000900090009000100010001000100010008000a0009000a000a0009000a000a000a000f000100090009000900090009000900010008000f0001000e000d000c000d000c000d000c0001000c000c0001000c0001000c00010009000800090010000a00100016000c000b000a000b000a0001000a000a0001000a0001000a000100010001000100010001000b0001000100010001000100010001000d0001000d00010008000800010001000a00010001000a000a000900010009000900090001000a0001000a0001000800010009000a000a0009000a000a000a000100010009000900090009000900090001000800010008000800080008000800090009000900080009000800080008000800080008000100080008000800080008000900090009000e000f000e000e000e000f000f000f000e000f000e000e000e000e000e000e0001000e0001000d000d000d000e000e000e000f000d000d000d000d000d000d000d000100080008000800080008000800010007000800080008000700100001001000010001001000010001000100010001000100010001000100100001000100010001000104584a944c228003000100140a250e068022800300010010001100100a217ec68022800300010010001000010001000100010010000100100001000100110013001100120001001000010001001000010010000100010001000100010011001400110010045850464c228003000100100a217ec68022800300010010001000010013000100010012ca944c2280030001000f0011000f001a000f00121a4aa40480030001000f00121a4aa404800300010011002a00609022800300010011000100070007000700070007000700010005000500050001 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_21L : gtree 5 (rootTable ⟨2, 1, true⟩) 105 h2 [h1, h0]
    0x4 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_21R : gtree 5 (rootTable ⟨2, 1, false⟩) 105 h2 [h1, h0]
    0x700080007000700070007000b000800070008000a0008000e0009000a0009000c0009048695b944048003000100090009000100010001000100010007000800090009000c00080008000c000c0008048695b944048003000100080009000900010008000100010009000a0009000900090009000d000a0009048695b94404800300010009000b000900010009000100010008000a000800140009000a0009000c0001000100010001000102a8c806c7ab9032800400010009000900010007000800090001000c00080008000c000c0008000100080001000102a8c806c7ab90328004000100080009000100010008000800080008000a000900080009000a0009001500090017000900193ffc78038002000104e0e8b1442280030001000d000a000a00010001000100010001000b00090009000d000d000b000a000b000a04ae6e07440480030001000c000a0009000100090001000900010008000a000900010009000100090001000100010001000100010001000a000a000a0001000800090009000d000a0016000a0014000a0001000c0001000900010009000a00090001000800010007000c0007000a00070198d80407fa9032800400010198d80407f650328004000100070007000b000d000b000e000b000d000b0012000c001a000c000d0001000100010001000100070007000900010009001000090480b0774404800300010480b07744048003000100090009002200090009000900010009000b00010001001e001600240010000a000a000a00010001000100090009001c00100009000100070001000a000a000a0009000a000a000a000900010009000900090001000900090001000100080008000800080008000900090009000c000d000c000f000c000c000c000c001000130010000d000d0001000100010001000100080008000a0001000a000a000a000b000b000b000e0014000a000a000a000a000a000a0001000800080008000100060006000c000c000c0012000c000c000c000c000c000d04e1b5b944048003000100140016000d0010000d0014000e000e000e000e000100110001000f0001000c000d0011000e0010000d000d0012000d000d048695b9440480030001000d000d000e0011000d000f0001000e000e000e0014000e000e000e000e000e0010000e000f000e0001000e00010001000d00d36dfe8ffc1ff320428005000100140012000d0010000d00140001000e0001000e00010001000e00010001000c000d00d36dfe8ffc1ff3204280050001000e0010000d000d0012000d000d0001000d000d00010001000d0001000100010008000a0008000a00080008000e0008000800090012000b00100009000a0009000a000a000f000a00090001000900010009000100080009000a000a000a0009000a000a000a0009001100090009000a0009000900090001000a000c000a000c000a000a0001000a000a0001000a000b000a0001000a000100010009000a000b000a0009000a0009000a000100010001000900010009000a0009000100080009000a000a000a0009000a000a000a00090001000900090001000900090009000100010006000700080008000d0008000d000900080009000d000d0008000800010008000100080001000b000f000b000b000b000b0012000b000b000b000b000d000d0001000b0001000100110008000d000800080009000900090018000d000b0008000900080008000800010009000b0009000900090009000e0009000900090009000a000b000100090001000100080009000b0009000d00090009000e0009000900090009000b0010000100090001000100080008000b000800070001000e000100010008000800010001000800080008000a000a00090008000900010007000100010001000100080009000900090008000100080008000a0008000800080001000700010006000800090008000900080008000f0009000800090008000800090001000800010001000800080009000804e0f9c7442280030001000900110009000a000d0008000800010008000100080001000800080008000800080009000900090008000d000800080009000800080008000100080008000800080008000900090009000e000d000800080009000800080008000100070008000800080007000a000a000a000a0013000f0011000a0015000f000a000f0011000100150001000100070007000800070007000700010009000100090009000900090001000a0009000a00090009000900010009000100010001000a00010001000a000a000d0001000a0001000a0001000a0011000a000b0001000900010009000e00090001000100090009000d00090009000900010009000c0001000c000c000c000c000c000d000d000d0012000f000c000c000c0001000c000c0001000800080001000d0001000d000d000d000d0001000d0001000d000d000d0011000d000f0001000a0001000a000e000a000a0001000a000a000c000a000c000a0001000a000100010008000100140001001404a98c4f6eb04ff6bb0684d1c04c788517230c1ef184e0756045800d00010007978688522453a135f5773342f7958c348009000100160001002300140113b71dd1f3008241713ed408d7984f68ce6e0d23ae0afc527a5c6764f0d8378010000100140005cd0d88b2de4e7c434d87a14173ab902580090001001c004f0017000100080009000800090001000100010001000a0001000a0009001c0010000e000a0010000a00090001000800010001000100010009000a000a000a0009000100090009000b0010000900090001000100070008000800090008000c0009000800090001000d00010008000a00080008000800010008000c0008000a0008000800090009000900010001000b0008000100080008000800010009000b0009000900090009000e00090009000100090001000100090009000a00010008000900130009001000090009000e00090009000100090001000100090009000b00010008000100090001000900080008000100010008000e0008000900090008000800090001000c0001000d0001000c000d000c000d0010000c000e000c000c000c000c000c00010001000100010001000800090009000900080001000800080009000800080008000100070001001700010015000a000a000f0001000a0005cd0d88b2de4e7c43507323c173ab902580090001000a000b000a000a000a000d000100070008000700010006000800090008000900080008000f0009000800010008000100010009000800080001000800080009000804e0b680a422800300010009001100090001000d00010008000a00080008000800010008000800080008000800090009000900080001000800080001000800080008000100080008000800080008000900090009000e0001000800080001000800080008000100070008000800080007000a000a000a000a000100010001000a00010001000a0001000100010001000100010007000700010001000100010009000a000a000a00090001000900090009000900090009000100070007000700010001000900080009001000080007001100070009000800090011000d000b000d0011000d000d0008000a0009000100010001000100080008000b000f000b000900080009000f000b000a0008000100080001000800010009000a0009000900080008000f0008000d000a0008000d0009000a0008000a0001000c0008000c00100008000900090009000a000b000b0008000900080008000800010009000800090001000d000b000d000100010001000800010001000a000f000a0001000800080009000d000a0009000800090001000b0001000800010008000a00080001000900100009000900080008000f00080001000a0008000d00010001000800010001000c0008000c00100008000900090009000a000b000b00080001000800080008000100010006000900070009000b00080008000b00080009000800090011000d000800140018000d000b000800090009000100010001000100090009000a000900090008000900090009000d000a000800080009000800080008000100070009000800090001000d000800010001000100010008000100010009000f0009000100070009000a0009000900080009000900090001000a0008000800010008000800080001000700010006000c0008000b00090008000900080009000c0009000c0011000d000900130009000c000b000a000a000100010001000100010009000a0009000a000a000c000a000f000a000c000a000a00090001000900010009000100080001000900010001000d00090013000900010001000100010001000a000a000a00010008000d0009000a000a000c000a000f000a0001000a0001000900010009000a0009000100080001000700060007000e000a000e0012000b000b0018000b000c00080008000f00010001000100010001000e0008000e001100090009000800090008000a0009000800010008000100080001000e0012000e001500080008000f0008000c000f0008000c000100180008000f0001001100080011001100080009000900090011000a0013000800010008000800080001000f000a000f001100090009000f0010000d000d000a000a00010001000100010001000700150347a00744048003000100150015000e000f0011000f000f000f000f00cddccc07fd903280040001000100010001000e00010007000f0485c8b1442280030001000f0016000c000f000c000f000c000e000c000e000100010001000100010012000b00120013000b000c000b000c000b000b000b000b0001000b0001000b00010008000800010001000100010001000100010001000100080008000a000a000a0001000a0001000100080001000100010009000800090008000100090008000c0008000a00080001000100010001000100080008000f00080001000100080001000a000a0008000a0001000100080001000100080009000900090001000100010008000a00080008000800010001000e000e000e001b000f000e04e1b5b9440480030001001d001204e1b5b9440480030001000f0011000100010001000100010009000f00090009000a0009000a0013000a000f00170011000a000d000a0010000b000c000b0001000100010001000100090015000a000f000a0010000b000a000b0010000a000c000a0001000a0001000a000100090001000a000f00010011000a0001000a00010001000100010001000b000c000b000100090001000a000f000a0010000b000a000b0001000a0001000a0001000a000c000a000100090001000900090009000a000b00080012000c000c00080008000a000b000100010001000100070009000b000900090008000900090009000c000a00080008000b0008000800080001000d000b000d000b000b000c000f000c0013000b000d000b0001000b0001000b0001000b0009000b000b0009000a000c000a000d000a000a0009000100090001000900010008000b0008000f0485df79442280030001000f0485df79442280030001000c048695b9442280030001000c0010000c000e000c000e00010001000100010001000d000a000d000b000a000b000a000b000b000a000a000a0001000a0001000a0001000800070009000100090001000100080012000c000100080008000a000a000900010009000100070009000a0009000900080009000900090001000100080008000a00080008000800010007000100060001000a00010001000b000b0001000b000100010008000100010008000d00010001000100080001000100090009000800090001000a0001000800080008000900080001000100010001000100080008000f0008000100010008000c00010001000800010001000100080001000100080009000900090001000a00010008000100080008000800010001000a0001000100090009000f00100001000100010001000d000c000a000a00010007000130333373c000e2806bab90158006000100010001000e000f0011000f0001000f00010001000f0027000f000e00010007000a0001000a00010001000100010001000100010008000a00090008000100010001000100080001000a000100090008000900010001000a000800080008000100080001000a000a000a000100080008000f000800010001000800010009000a0008000a0001000d0008000d000a0008000900090009000100010001000800090008000800080001000b0001000b0001000100010001000100010001000a000c000a000a00010010000100080008000800010006000f00090009000a000b000800170012000100010008000100010008000d000f00010007000f000b0009000900080009000900090001000a0008000800010008000800080001000800100009000b000a0009000a000c000a0001000a00010009000d0009000a000900010008000b0008000100010009000100010008000100010001000100080009000900080001000100010010000a000d000b000a000b000a000b0001000a0001000a0001000a000a000a00010001000a000900090008000900090009000100010008000800090008000800080001000700010001000b00010001000a0001001000010001000a000b000a000a0001000d0001000700080007000100060001000700080007000700070007000b000a00070008001000080020000b0009000b00090009000900093ffc780380020001000100010001000800010007000800100009000900080009000900090008000b00080008000900010008000800010009000a0009000900090009000d000e0009000b0009000a00090001000900010001000800130008001100010009000f0009000100090001000100012eea840880006c047ab9283380060001000900080001000700080009000900090008000900090009000800010008000800012eea840880006ec47ab92833800600010008000800010001000800070007000700090008000a00080009000800090008000800080010000a0008000e0008000900090001000800010001000d000c000c0015000c000d000c000d0010000c000e000c0001000c0001000c0001000900080009000900080009000900090008000b00080008000900080008000800010007000100080001000800080008000100010008000100080001000100090008000900010007000900080009000900080009000900090008000b00080008000100080008000800010007000100070007000700070007000800080008000700090007000700090001000900090009000a000a000a0009000b000900090009000e000900090001000c00070007000100070007000700070007000800080008000700090007000700090001000900090009000a000a000a0009000b00090009000900090009000900010007000700070001000600070007000700060009001704e1b5b9440480030001001700370017001b00170019001c04e1b5b9440480030001001a003a000100010001000100010009000a0009000d001200090009000900090009000b0001000b000e000b000f0014000b000b000b000b000b000b0001000b000d0001000101d4c8cc0ffd9032800400010154c8cc0ffd9032800400010019000f000c000c000c000b000b000b000b000b00010011000b000100090001000c000c000c000b000c000c000c000b000b000b000b000b0001000b000b00010001000600060009000100090009000900090001000c0009000a00090009000900010009000100010001000900090009000b000a000c000a00010001000900010001000100010009000100090009000900090009000a000a000a0009000b000900090009000100090009000100090009000900090009000a000a000a0009000b000900090009000100090009000100080009000900090008000b0001000b000c000b00010001000b000b000b000b000b000b000b000b000b00010008000800080001000e0001000e0292de3d411be3b01f3525bc7a8a22ed4206fc84ed92853f88e7daab1055800f0001000e000f00010017000e000e000e0011000f015cb6e3cc44be0837d1d80780060001000f000100080008000100060006000600010009000b0009000b0014000b000d000b000e0009000c0011000c000f0009000b00120012000d000a000a000100010001000100010008000a000a000a000a000c0009000a000b0012000d0009000a000a0001000e00010001000b0001000b00110001000f0011000f00120010000a000c000a00010001000100010009000a0001000a000e0009000b001100010001000100010001000a000a000a0001002900ccc80d57fd903280040001001b00ccc80d57fd9032800400010b5fd076a82280030001001a001c001a0001001c0001001a00010001001b00010001000a000a000a000a000c0009000a000b00120001000900010001000a000e000a00010001000600090008000900090008000900090009000e000a00080008000b000a000b000b000a000b000b000b0012000c000a000a000a0001000a000a000100080008000800010006000600070007000700100011001000100010001000170010001000180010001400110001001100010001000d000c0016000c000c000c001000110485c8b1442280030001000f000d000d0001000100010001000100100011001000100010001000150011001000120010001100110001001100010001000e000c0009000a0010000d000a000f000d000a000d000b0011000b0011000d000b000a0001000a0001000a000100090010000d000f000f000a000b000b000b000e000d000a000a000b000a000a000a000100130001001300120010000b000c001400110010000b000c000b0001001200010001000a0001000b000a000c000b0010000b0001000d0001000a0001000a000b000a0001000e00100001000f000f000a000b000b000b000e000d000a000a0001000a000a000a000100010012000b0012000b000b000c000b000c0018000b0012000b0001000b0001000b00010009000900090009000a000a000a00150009000900090001000b000b000b000b000c000c000c001d000b000b000b000b000b000b000b00010009000900090001000a000c000b000c000c000b000c000c000c0485df79442280030001000b000b000b000c000b000b000b0001000a000a0009000a000a000a000d000900090009000c000c000c000c000b000c000c000c0011000b000b000b000b000b000b000b000100090009000900010006000d0001000d0001000100010001000100010001000a000d000d000c0001000c000100010001000f00010001000a000b000a0001000a0001000a0001000b0001000b0001000d0001000d00010001000a0016000e00010001000a000d000d000b0001000b0001000800080009000900090001000100010012000e000b000c0014000f0012000b00100011000100100001000100010001000b000b000b000c000c000c0017000b000b000b000b000b000b000b0001000e0001000e000e000b000c000c000c000f000b000b000b000d000b000b000b00010008000800080008000800010006000600060001000600060007000600070009000a0011000a0009000b0009000b00080009000800100001000100010001000100070008000a000c000a00080008000c0009000800090008000b0009000100080001000100070007000c00120480de074404800300010011000c000c000c000d000c000c000c000c000d0001000c000100010008000700090010000c001600090009000c000a0009000900090009000a00010009000100010007000700080001000100010001000900010009000b0008000100080001000a0001000900090001000700080001000e00010008000800010009000800010008000b000900010008000900010001000900090009000900090009000e000a0009000b00090009000a00010009000100010009000800080008000b0009000800090008000c000900080001000800010008000100090009000900090009000a000a000a0009000b000900090001000f000900090001000d0008000b000800080009000900090017001c2bfc78038002000100080001000800080008000100080008000800080007000d000d000d000d000d000e000d000e000d000d000d000d0001000d0001000d0001000a0009000a0009000a000a000a000a0009000f00090009000100090001000900010007000100080001000100080008000f00090008000100080001000900090008000900010007000100010001000100080009000900090008000a0008000800010008000800080001000700010007000c000a000c000a0009000a0009000a000b0017000b01dcc8cc07fd9032800400010001001200010009000100070009000a000a000a0009000a000a000a0009001300090009000c00120009000900010007000c000c0480de07440480030001000c000b000b0012000b000b000d000b000b0001000f000b000f00010013000e0480de07440480030001000e000e000d000e0012000d000e0480de074404800300010012000100100001001100010007000700090007000700080001000100170001002800100022001000100154c8cc0ffd90328004000100180154c8cc0ffd903280040001000100100001001000010007000a0001000800090008000800080008000f0009000800260008000a00090001000800010001000900080008000800130009001000090008000c000a000800010008000100080001000800080008000800080009000900090008000a00080008000a000800080008000100080008000800080008000900090009000d001000080008000a0008000800080001000700080008000800070001000100070007000a000a000a000a000a000b000b000b00100015000a000a000a000a000a000a0001000700070007000100060006000b00070006000a000600070007000100010001000100080008000f000900080009000800090009000800080001000100010008000100080001000900080009000800010009000800010008000800080001000100010001000100080009000900090008000a0008000800010008000800080001000100080001000800080009000900090001000100010008000a000800080008000100080008000800080007000c00080007000900070008000700010006000800010008000100080008000f000900080009000800090009000100080008000100010008000100080001000900010009000800010009000800010008000800080001000800080008000800080009000900090008000a00080008000a0008000800080001000800080008000800080009000900090001000100080008000a0008000800080001000700080008000800070012d08aa4228003000100070007000900070007000700010001000b000b000b000b000c000b0010000d000d000c000b000c000d0001000e00010001000b000b000b000b000b000c000b000c000d000b000b000b0001000b0001000b0001000b0012000b000f000b0198d84407fb9032800400012bbc781280020001048695b9440480030001000d000e000b000b000d0019000b000e00010012000b000f000b000b000c000c000c000d000b000b000b0001000b000b000b0001000d000900130009000b000b000b000e000c000b00140010000d000f000b000b000c0001000e000100010009000b000b000b000c000c000b00140010000d000d000b000b000c0001000e00010001000e000c000e000c0011000b0019000b000f000b000d000b000100010001000100010001000a00010001000b000a00010001000c0001000a00010001000c000d000c0001000a0001000b0001000a000b000a000b0001000a0001000a0001000a000c000a00010001000100010001000a000a0013000a000c0011000a000c00010001000a000100010001000100010001000a000b000b000b0011000a000f000a0001000a000a000a00010001000d000b000d001e000d000a000f000a000b000a0017000a000100010001000100010009000d000a000d0011000a000b000a000b000b000a0010000a0001000a0001000a000100090009000a0009000a0012000b0011000e000b000c000b000c000b000b000b000b0001000b0001000b000100090009000900010001000100010001000a0001000a0001000a0001000a0001000b000c000b000100090001000a0001000b000a000b000a000b0001000a0010000a0001000a000c000a000100090001000b000b000b000b000c000b00100011000d000c000b000f000d0001000e00010001000b000a000a000a000a000b000a000b0011000a000f000a0001000a0001000a0001000b000b000b000b000b000c000c000c000d000e000b000b000d0013000b000b0001000f000a000d000a000a000b000b000b0011000a000f000a0001000a000a000a0001000c000a000f000a000b0011000b000f000b00150013000b000d0011000b000d000c0020000b000e00010009000b000b000b000b000b000c000c000c000d000f000b000b000c0015000b000b000100090001000a00010001000b000a00010001000c0001000a00010001000b000d000b000100090001000100010001000a000b000b000b000c000e000a000a0001000a000a000a000100090001000d000e000d0017000f000b0011000b0013000d000d000d000100010001000100010009000d000b000d000f0010000c0013000c000f000b000d000b0001000b0001000b000100090009000a000a000a0016000e00160010000d000e000e000e000d000d000d000d0012000d000d000d0001000900090009000a00090009000900010008000900080009000c0008000a00080001000100010001000b000a00010001000c0001000a000c000c000a000d000100010001000100010001000a000b000a000b000f000a000f000a000a000a0001000a00010001000100010001000a000a0013000a000c0001000a000c000c000c000a000c00010001000100010001000a000b000b000b0011000a000f000a000c000a000a000a0001000d000900130009000b0009000b000b000c000a000a000a000100080001000100010001000b000a00010001000c0001000a000b000f000a000d000100010001000a0001000a000a000b000a000b0011000a000e000a0001000a000a000a00010001000100010001000a000b000b000b000c0001000a000a000c000a000a000a00010001000a0001000a000a000b000b000b0011000a000f000a000c000a000a000a0001000c000a000f000a000d0009000a0009000f0009000a0009000100080001000700090009000a00090009000900090009000800090008000d000100010001000800010007000800090009000900080009000900090008000a000800080009000100080008000100070007000c000e0480de07440480030001000f000c000c000c000d000c000c000c000c000d0001000c000100010008000700090010000c000d00090009000c000a0009000900090009000a0001000900010001000700070008000100010001000100090009000900090008000900080001000a00010009000800010007000800090009000900080009000900090008000a00080008000900010008000800010001000900090009000a00080008000f00090008000800080008000100010008000100010007000900080009000900080009000900090008000a000800080009000800080008000100070008000800080008000b0009000b000c000a000a000a000a0009000f0009000900010009000100090001000b0007000700010001000a000100080008000f00090008000800080008000100090008000900010007000900080009000900080009000900090008000a00080008000900080008000800010007000100070007000700070007000800080008000700090007000700080001000d000d000d000d000e000e000e000d000f000d000d000e000d000d000d0001000700070001000700070007000700070008000800080007000900070007000800070007000700010006000700070007000600080006000600070006000600060001000500070009000a0011000a0001000b000100010001000100010001000800090008000b000100070008000a000c000a00080008000c00010008000100080001000100090008000b000100070007000c0012002adb596de3f4d30814800500010011000c000c000c0001000c0001000c00010001000c000c000c0001000a0001000b0001000a000a0001000e000a0001000a000b000a0001000a000f000100070001000100010001000b00010001000c0009000100090009000800010008000b000100070008000100090001000800080001000c0008000100080009000900010008000b000100090001000900010009000900010010000900010009000b00090001000900090001000900100001001000090009000c0001000900010009000100010009000900090001000700070001000900090009000900090009000e000100090001000900010001000b0009000900010009000800080008000b0009000800090001000c000100080008000800090008000100090009000900090009000a000a000a00090001000900090001000f000900090001000d0008000b000800080009000900090001000100010008000100080008000800010001000a0001000b000a000a000f000e000a04584a944c2280030001000a000b000a0001000a0001000100080001000100010001000a000b000b000b000a0a250e06802280030001000a000a000a0010000a000a000100080001000800010009000800080018000c0008000e0008000900090001000800010001000c0001000c0001000c000d000c000d0010000c000e000c000c000c0001000c00010001000100010001000800090009000900080a217ec68022800300010008000800090008000800080001000700070007000a0009000a00090001000a0001000a000100010001000900090009000900090001000700010007000c000a000c000a0009000a0009000a000100010001000100010001000b0009000100070009000a000a000a0009000a000a000a0009000100090009000100010009000900010007000c000c000e4a90b7a3f4d3081480050001000c000b000b0001000b000b0001000b000b00010001000b000100010013000e000e4a916de3f4d3081480050001000e0001000d000100010001000e00010012000d0001000e4a916de4d8a3081480050001000100010007000700010001000b0001000b000b00010012000b0001000b000d000b0001000b000b0001000700070009000a0009000100090001000100090009000100090009000900010009000b000100010001000100010001000a000a000a000d0012000d0009000900010001000900010007000c000a000a000a0009000a000a000a00090012000900090009000100090009000100010008000900080008000800080001000100080001000800010001000a0008000a0001000900080008000800010009000100090001000c0001000800080008000a000800010008000800080008000800090009000900080001000800080001000800080008000100080008000800080008000900090009000d0001000800080001000800080008000100070008000800080007000100010001000b0010000b000c000f00110010000b000c000b00010001000100010007000700010001000100010009000a000a000a000900120009000900090009000900090001000700070007000100060006000e0001000e0001000e000e000e000e000e0001000e000e000e000e000e0014000100010001000100010001000e000e001300010001000e0011000e000f001400100001000e0001000e0001000e00120014000e000e000f000e000e000e0010000e000e0001000e0001000e0001000e000e000e0013000e0001000e001000010015000e00100001000d000d0012000d000d001386caa40480030001000d000d000d0011000d000f0001000a0001000a0001000a000a0012000a000a0001000a000a000a000c000a000c00010001000a0001000a0001000b000a000b00010001000a000a000a000a000c000a0001000a000a000a000a000a000b000b000b000a000b000a000a000a000a000a000a0001000a000a000a000a000a000b000b000b00010001000a000a000a000a000a000a00010009000a000a000a00090011000900090009000900090009000100060001000100010001000800080001000100080008000800010001000e000800010001000100080001000800010009000800090001000100080008000800080001000800010001000100010001000800090009000900080001000800080001000800080008000100010008000100080008000900090009000100010001000800090008000800080001000a0008000b00080008000b0008000700070007000c0007000100060008000100080001000800080010000a000800010008000800090009000800090001000100080001000800010009000a0009000100010008000800080008000900080001000800080008000800080009000900090008000b00080008000900080008000800010008000800080008000800090009000900010001000800080009000800080008000100070008000800080007000f0007000700080007000700070001000900010009000100090009000d000a00090001000900090009000a0009000900010001000100010001000a000a0001000a00090001000100010009001300010009000100090001000900010009000c000f00090009000b000900090009000c8d54cffd9005800400010009000c000100010001000100010009000a000a000a0009000b000900090001001300090009000100080008000c000c0008001386caa4048003000100080009000800090008000b000100070006000700010005000700090009000a0009000900090009000900010009000100010008000e0008000800010007000800090009000900080009000900090008000a000800080001000e00080008000100070007000c000e0073d2b228a3af9d984280050001000f000c000c000c000d000c0001000c00010001000c000c000c000100080007000100010001000100090009000900090009000900090001000800010008000800010007000800010009000900080009000900090008000a00080008000900010008000800010009000100090001000900090001000a0009000b0009000a000900010009000900010009000f0001000f00090009000c000a000900010009000100010009000900090001000700070001000900090009000a00080008000f00090008000100080001000100080008000800010007000900080009000900080009000900090008000a000800080001000800080008000100070008000800080008000900010009000100080008000f00090008000e00080009000900080008000800010001000c00010012000c000d000c000d0010000c000e000c0001000c000c000c0001000900080009000900080009000900090008000a000800080009000800080008000100070001000900010001000a000a000a000a00010001000100090009000900090009000100070007000700010007000700070007000700080008000800070009000700070009000a000900090009000a000a000a0009000b0009000900090001000900090001000e000d000d000d000d000e000e000e000d000f000d000d0001000d000d000d0001000700070001000700070007000700070008000800080007000100120001001000100011001100110011001100110010000100100010001000010007000700090001000900090009000a000a000a000900150009000900090009000900090001000700070007000100060007000700070006000800060006000900010009000100090009000d000a00090001000900090009000a0009000900010001000900010009000a000a000a000a00010001000900010001000100090009000100090009000900090009000a000a000a0009000b000900090009000c8d54cffd90058004000100090009000100090009000900090009000a000a000a00090001000900090009000100090009000100080009000900090008000a0008000800080010000800080001000600060006000100050001 = some 0 := by
  decide +kernel

theorem step_proof :
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro M _ hA hB hC hRun hUsed hForm hLoop hNe
  by_contra hNot
  have hG : GoodMachine M := ⟨hRun, hForm, hUsed, hLoop, hNe, fun hf => hNot (Or.inr hf)⟩
  obtain ⟨q', w, d, hq, hz⟩ := hC
  rcases hq with rfl | rfl <;> fin_cases w <;> cases d
  · have hm := root_matches (M := M) (c0 := ⟨1, 0, true⟩) hA hB hz
    exact gtree_sound (root_holes _) root_10L M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨1, 0, false⟩) hA hB hz
    exact gtree_sound (root_holes _) root_10R M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨1, 1, true⟩) hA hB hz
    exact gtree_sound (root_holes _) root_11L M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨1, 1, false⟩) hA hB hz
    exact gtree_sound (root_holes _) root_11R M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨2, 0, true⟩) hA hB hz
    exact gtree_sound (root_holes _) root_20L M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨2, 0, false⟩) hA hB hz
    exact gtree_sound (root_holes _) root_20R M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨2, 1, true⟩) hA hB hz
    exact gtree_sound (root_holes _) root_21L M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨2, 1, false⟩) hA hB hz
    exact gtree_sound (root_holes _) root_21R M hG hm rfl (root_hist hm)

end OMA.BB4C0BC

theorem OMA.solution :
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 :=
  OMA.BB4C0BC.step_proof
