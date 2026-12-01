import OMAStatements.S_oeis_a221834

namespace OMA_oeis_a221834_Proof

open OMA.S_oeis_a221834

/-! ### Part 1: Fast verified evaluation of `a 9 = 111` -/

private def boxRow (k : Nat) : Nat → List Nat
  | 0 => [1, 0, 0, 0, 0, 0, 0, 0, 0]
  | s + 1 =>
    let prev := boxRow k s
    (List.range 9).map fun d =>
      ((List.range k).map fun j => if j ≤ d then prev.getD (d - j) 0 else 0).sum

private lemma boxRow_getD (k : Nat) :
    ∀ (s d : Nat), d < 9 → (boxRow k s).getD d 0 = boxCoeff k s d
  | 0, d, hd => by
    unfold boxRow boxCoeff
    match d with
    | 0 => rfl
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
    | d + 9 => omega
  | s + 1, d, hd => by
    simp only [boxRow, boxCoeff, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hd, Option.map_some, Option.getD_some]
    congr 1
    apply List.map_congr_left
    intro j _
    split
    · next hj => exact boxRow_getD k s (d - j) (by omega)
    · rfl

private lemma a_nine_eq : a 9 = 111 := by
  have h : a 9 = ((List.range 9).map fun j => (boxRow (j + 1) j).getD (8 - j) 0).sum := by
    unfold a
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    rw [List.mem_range] at hj
    have hsub : 9 - (j + 1) = 8 - j := by omega
    rw [hsub, boxRow_getD (j + 1) j (8 - j) (by omega)]
  rw [h]
  decide

/-! ### Part 2: 9-state automaton proof that `frozenCount 8 = 110` -/

private inductive St where
  | s1 | s2 | s3 | s4 | s5 | s6 | s9 | s10 | many
  deriving DecidableEq

private def child1 : St → St
  | .s1 => .s3
  | .s2 => .s4
  | .s3 => .many
  | .s4 => .s9
  | .s5 => .s3
  | .s6 => .s4
  | .s9 => .many
  | .s10 => .s9
  | .many => .many

private def child2 : St → St
  | .s1 => .s2
  | .s2 => .s2
  | .s3 => .s5
  | .s4 => .s6
  | .s5 => .s5
  | .s6 => .s6
  | .s9 => .s10
  | .s10 => .s10
  | .many => .many

private def isF : St → Bool
  | .s4 => false
  | .s10 => false
  | _ => true

private def classify : List Nat → St
  | [] => .many
  | p :: ps =>
    if ps.isEmpty then
      if p == 1 then .s1 else .s2
    else if 2 ≤ ps.count 1 then
      .many
    else if ps.count 1 == 1 then
      if ps.getLast? == some 1 then
        if p == 1 then .s3 else .s5
      else
        if p == 1 then .s9 else .s10
    else
      if p == 1 then .s4 else .s6

private lemma count_pos_of_getLast?_eq_some_one {ps : List Nat}
    (h : ps.getLast? = some 1) : 1 ≤ ps.count 1 := by
  cases ps with
  | nil => simp at h
  | cons a t =>
    have hmem : 1 ∈ a :: t := List.mem_of_getLast? h
    exact List.count_pos_iff.2 hmem

private lemma isFrozen_eq_isF (p : Nat) (ps : List Nat) :
    ((p :: ps).count 1 != 1 || (p :: ps).getLast? == some 1) = isF (classify (p :: ps)) := by
  cases ps with
  | nil =>
    by_cases hp : p = 1 <;> simp [classify, isF, hp]
  | cons q qs =>
    have hne : (q :: qs).isEmpty = false := rfl
    have hgl : (p :: q :: qs).getLast? = (q :: qs).getLast? := rfl
    have hcnt : (p :: q :: qs).count 1 = (if p = 1 then 1 else 0) + (q :: qs).count 1 := by
      simp [List.count_cons, Nat.add_comm]
    simp only [classify, hne, Bool.false_eq_true, ↓reduceIte, hgl, hcnt]
    by_cases h2 : 2 ≤ (q :: qs).count 1
    · have hge2 : (if p = 1 then 1 else 0) + (q :: qs).count 1 ≠ 1 := by omega
      simp [h2, isF, hge2]
    · by_cases h1 : (q :: qs).count 1 = 1
      · by_cases hgl1 : (q :: qs).getLast? = some 1 <;>
          by_cases hp : p = 1 <;>
          simp [h1, hgl1, hp, isF]
      · have h0 : (q :: qs).count 1 = 0 := by omega
        have hgl_ne : (q :: qs).getLast? ≠ some 1 := by
          intro heq
          have := count_pos_of_getLast?_eq_some_one heq
          omega
        by_cases hp : p = 1 <;> simp [h0, hgl_ne, hp, isF]

private lemma classify_child1 (p : Nat) (ps : List Nat) :
    classify (1 :: p :: ps) = child1 (classify (p :: ps)) := by
  cases ps with
  | nil =>
    by_cases hp : p = 1 <;> simp [classify, child1, hp]
  | cons q qs =>
    have hne1 : (p :: q :: qs).isEmpty = false := rfl
    have hne2 : (q :: qs).isEmpty = false := rfl
    have hgl : (p :: q :: qs).getLast? = (q :: qs).getLast? := rfl
    have hcnt : (p :: q :: qs).count 1 = (if p = 1 then 1 else 0) + (q :: qs).count 1 := by
      simp [List.count_cons, Nat.add_comm]
    simp only [classify, hne1, hne2, Bool.false_eq_true, ↓reduceIte, hgl, hcnt]
    by_cases h2 : 2 ≤ (q :: qs).count 1
    · have h2' : 2 ≤ (if p = 1 then 1 else 0) + (q :: qs).count 1 := by omega
      simp [h2, h2', child1]
    · by_cases h1 : (q :: qs).count 1 = 1
      · by_cases hp : p = 1
        · by_cases hgl1 : (q :: qs).getLast? = some 1 <;> simp [h1, hp, hgl1, child1]
        · by_cases hgl1 : (q :: qs).getLast? = some 1 <;> simp [h1, hp, hgl1, child1]
      · have h0 : (q :: qs).count 1 = 0 := by omega
        have hgl_ne : (q :: qs).getLast? ≠ some 1 := by
          intro heq
          have := count_pos_of_getLast?_eq_some_one heq
          omega
        by_cases hp : p = 1 <;> simp [h0, hp, hgl_ne, child1]

private lemma classify_child2 (p : Nat) (hp_pos : 1 ≤ p) (ps : List Nat) :
    classify ((p + 1) :: ps) = child2 (classify (p :: ps)) := by
  have hp0 : p ≠ 0 := by omega
  cases ps with
  | nil =>
    by_cases hp : p = 1 <;> simp [classify, child2, hp, hp0]
  | cons q qs =>
    have hne : (q :: qs).isEmpty = false := rfl
    simp only [classify, hne, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : 2 ≤ (q :: qs).count 1
    · simp [h2, child2]
    · by_cases h1 : (q :: qs).count 1 = 1
      · by_cases hgl1 : (q :: qs).getLast? = some 1 <;>
          by_cases hp : p = 1 <;>
          simp [h1, hgl1, hp, hp0, child2]
      · by_cases hp : p = 1 <;> simp [h2, h1, hp, hp0, child2]

private lemma compositions_nonempty_pos :
    ∀ (k : Nat) (parts : List Nat), parts ∈ compositions (k + 1) →
      ∃ p ps, parts = p :: ps ∧ 1 ≤ p
  | 0, parts, h => by
    simp only [compositions, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_singleton] at h
    exact ⟨1, [], h, Nat.le_refl 1⟩
  | k + 1, parts, h => by
    rw [compositions, List.mem_flatMap] at h
    rcases h with ⟨prev, hprev, hmem⟩
    rcases compositions_nonempty_pos k prev hprev with ⟨p, ps, rfl, hp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨1, p :: ps, rfl, Nat.le_refl 1⟩
    · exact ⟨p + 1, ps, rfl, by omega⟩

private structure Vec9 where
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v9 : Nat
  v10 : Nat
  vm : Nat

private def Vec9.get (v : Vec9) : St → Nat
  | .s1 => v.v1
  | .s2 => v.v2
  | .s3 => v.v3
  | .s4 => v.v4
  | .s5 => v.v5
  | .s6 => v.v6
  | .s9 => v.v9
  | .s10 => v.v10
  | .many => v.vm

private def stepVec (v : Vec9) : Vec9 where
  v1 := v.get (child1 .s1) + v.get (child2 .s1)
  v2 := v.get (child1 .s2) + v.get (child2 .s2)
  v3 := v.get (child1 .s3) + v.get (child2 .s3)
  v4 := v.get (child1 .s4) + v.get (child2 .s4)
  v5 := v.get (child1 .s5) + v.get (child2 .s5)
  v6 := v.get (child1 .s6) + v.get (child2 .s6)
  v9 := v.get (child1 .s9) + v.get (child2 .s9)
  v10 := v.get (child1 .s10) + v.get (child2 .s10)
  vm := v.get (child1 .many) + v.get (child2 .many)

private lemma stepVec_get (v : Vec9) (s : St) :
    (stepVec v).get s = v.get (child1 s) + v.get (child2 s) := by
  cases s <;> rfl

private def iterVec : Nat → Vec9 → Vec9
  | 0, v => v
  | k + 1, v => iterVec k (stepVec v)

private lemma sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma compositions_sum_vec :
    ∀ (k : Nat) (v : Vec9),
      ((compositions (k + 1)).map fun parts => v.get (classify parts)).sum =
        (iterVec k v).get .s1
  | 0, v => by
    simp [compositions, classify, iterVec, Vec9.get]
  | k + 1, v => by
    change (((compositions (k + 1)).flatMap fun parts =>
        match parts with
        | [] => [[1]]
        | p :: ps => [1 :: p :: ps, (p + 1) :: ps]).map fun parts => v.get (classify parts)).sum =
      (iterVec k (stepVec v)).get .s1
    rw [sum_map_flatMap, ← compositions_sum_vec k (stepVec v)]
    congr 1
    apply List.map_congr_left
    intro parts hparts
    rcases compositions_nonempty_pos k parts hparts with ⟨p, ps, rfl, hp⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [classify_child1 p ps, classify_child2 p hp ps, stepVec_get]

private def frozenVec : Vec9 where
  v1 := 1
  v2 := 1
  v3 := 1
  v4 := 0
  v5 := 1
  v6 := 1
  v9 := 1
  v10 := 0
  vm := 1

private lemma frozenVec_get (s : St) :
    frozenVec.get s = if isF s then 1 else 0 := by
  cases s <;> rfl

private lemma filter_length_eq_sum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map fun x => if p x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases h : p a <;> simp [h, ih, Nat.add_comm]

private lemma frozenCount_eq (k : Nat) :
    frozenCount (k + 1) = (iterVec k frozenVec).get .s1 := by
  unfold frozenCount
  rw [filter_length_eq_sum, ← compositions_sum_vec k frozenVec]
  congr 1
  apply List.map_congr_left
  intro parts hparts
  rcases compositions_nonempty_pos k parts hparts with ⟨p, ps, rfl, _⟩
  rw [isFrozen_eq_isF, frozenVec_get]

private lemma frozenCount_eight_eq : frozenCount 8 = 110 := by
  rw [frozenCount_eq 7]
  decide

end OMA_oeis_a221834_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221834.main) := by
  intro h
  have h8 := h 8 (by decide)
  rw [OMA_oeis_a221834_Proof.a_nine_eq, OMA_oeis_a221834_Proof.frozenCount_eight_eq] at h8
  exact absurd h8 (by decide)
