import OMAStatements.S_arxiv_2609_12983

open scoped BigOperators

namespace OMA.P_arxiv_2609_12983

open OMA.S_arxiv_2609_12983

/-! ### Section 1: Path encoding `RowE`, `altitude`, and `Rotation` -/

private def eastCount (w : List Step) : ℕ := w.count Step.east

private lemma northCount_nil : northCount [] = 0 := rfl
private lemma eastCount_nil : eastCount [] = 0 := rfl

private lemma northCount_cons_east (l : List Step) :
    northCount (Step.east :: l) = northCount l := by
  simp [northCount]

private lemma northCount_cons_north (l : List Step) :
    northCount (Step.north :: l) = northCount l + 1 := by
  simp [northCount]

private lemma eastCount_cons_east (l : List Step) :
    eastCount (Step.east :: l) = eastCount l + 1 := by
  simp [eastCount]

private lemma eastCount_cons_north (l : List Step) :
    eastCount (Step.north :: l) = eastCount l := by
  simp [eastCount]

private lemma northCount_append (u v : List Step) :
    northCount (u ++ v) = northCount u + northCount v := by
  simp [northCount, List.count_append]

private lemma eastCount_append (u v : List Step) :
    eastCount (u ++ v) = eastCount u + eastCount v := by
  simp [eastCount, List.count_append]

private lemma northCount_add_eastCount (w : List Step) :
    northCount w + eastCount w = w.length := by
  induction w with
  | nil => rfl
  | cons s l ih =>
    cases s <;> simp [northCount_cons_east, northCount_cons_north,
      eastCount_cons_east, eastCount_cons_north] <;> omega

private lemma northCount_replicate_east (c : ℕ) :
    northCount (List.replicate c Step.east) = 0 := by
  induction c with
  | zero => rfl
  | succ c ih => rw [List.replicate_succ, northCount_cons_east, ih]

private lemma eastCount_replicate_east (c : ℕ) :
    eastCount (List.replicate c Step.east) = c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [List.replicate_succ, eastCount_cons_east, ih]

private lemma northCount_take_mono (w : List Step) {i j : ℕ} (h : i ≤ j) :
    northCount (w.take i) ≤ northCount (w.take j) := by
  have htake : w.take j = w.take i ++ (w.drop i).take (j - i) := by
    have := List.take_add (l := w) (i := i) (j := j - i)
    rwa [Nat.add_sub_cancel' h] at this
  rw [htake, northCount_append]
  omega

private lemma northCount_take_le (w : List Step) (j : ℕ) :
    northCount (w.take j) ≤ northCount w := by
  have h1 : w = w.take j ++ w.drop j := (List.take_append_drop j w).symm
  conv_rhs => rw [h1, northCount_append]
  omega

private lemma eastAfter_nil (i : ℕ) : eastAfter [] i = 0 := by
  simp [eastAfter]

private lemma eastAfter_cons_east (l : List Step) (i : ℕ) :
    eastAfter (Step.east :: l) i = (if i = 0 then 1 else 0) + eastAfter l i := by
  unfold eastAfter
  rw [List.length_cons, Finset.range_add_one', Finset.filter_insert]
  have hmap : ((Finset.range l.length).map ⟨(· + 1), fun _ _ h => Nat.succ_inj.mp h⟩).filter
      (fun j => (Step.east :: l)[j]? = some Step.east ∧ northCount ((Step.east :: l).take j) = i) =
      ((Finset.range l.length).filter
        (fun j => l[j]? = some Step.east ∧ northCount (l.take j) = i)).map
        ⟨(· + 1), fun _ _ h => Nat.succ_inj.mp h⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, h1, h2⟩
      change (Step.east :: l)[a + 1]? = some Step.east at h1
      change northCount ((Step.east :: l).take (a + 1)) = i at h2
      refine ⟨a, ⟨ha, ?_, ?_⟩, rfl⟩
      · simpa using h1
      · simpa [northCount_cons_east] using h2
    · rintro ⟨a, ⟨ha, h1, h2⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ?_, ?_⟩
      · change (Step.east :: l)[a + 1]? = some Step.east; simpa using h1
      · change northCount ((Step.east :: l).take (a + 1)) = i; simpa [northCount_cons_east] using h2
  have hnot : 0 ∉ ((Finset.range l.length).map ⟨(· + 1), fun _ _ h => Nat.succ_inj.mp h⟩).filter
      (fun j => (Step.east :: l)[j]? = some Step.east ∧ northCount ((Step.east :: l).take j) = i) := by
    simp
  have h0 : ((Step.east :: l)[0]? = some Step.east ∧ northCount ((Step.east :: l).take 0) = i) ↔ i = 0 := by
    simp [northCount]; exact eq_comm
  by_cases hi : i = 0
  · rw [if_pos (h0.mpr hi), if_pos hi, Finset.card_insert_of_notMem hnot, hmap, Finset.card_map]
    omega
  · rw [if_neg (fun h => hi (h0.mp h)), if_neg hi, hmap, Finset.card_map]
    omega

private lemma eastAfter_cons_north (l : List Step) (i : ℕ) :
    eastAfter (Step.north :: l) i = match i with | 0 => 0 | k + 1 => eastAfter l k := by
  unfold eastAfter
  rw [List.length_cons, Finset.range_add_one', Finset.filter_insert]
  have h0 : ¬ ((Step.north :: l)[0]? = some Step.east ∧ northCount ((Step.north :: l).take 0) = i) := by
    simp
  rw [if_neg h0]
  cases i with
  | zero =>
    apply Finset.card_eq_zero.mpr
    ext j
    simp only [Finset.mem_filter, Finset.mem_map, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨a, _, rfl⟩ _ h2
    change northCount ((Step.north :: l).take (a + 1)) = 0 at h2
    rw [List.take_succ_cons, northCount_cons_north] at h2
    omega
  | succ k =>
    have hmap : ((Finset.range l.length).map ⟨(· + 1), fun _ _ h => Nat.succ_inj.mp h⟩).filter
        (fun j => (Step.north :: l)[j]? = some Step.east ∧ northCount ((Step.north :: l).take j) = k + 1) =
        ((Finset.range l.length).filter
          (fun j => l[j]? = some Step.east ∧ northCount (l.take j) = k)).map
          ⟨(· + 1), fun _ _ h => Nat.succ_inj.mp h⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, h1, h2⟩
        change (Step.north :: l)[a + 1]? = some Step.east at h1
        change northCount ((Step.north :: l).take (a + 1)) = k + 1 at h2
        refine ⟨a, ⟨ha, ?_, ?_⟩, rfl⟩
        · simpa using h1
        · simpa [northCount_cons_north] using h2
      · rintro ⟨a, ⟨ha, h1, h2⟩, rfl⟩
        refine ⟨⟨a, ha, rfl⟩, ?_, ?_⟩
        · change (Step.north :: l)[a + 1]? = some Step.east; simpa using h1
        · change northCount ((Step.north :: l).take (a + 1)) = k + 1; simpa [northCount_cons_north] using h2
    rw [hmap, Finset.card_map]

private lemma eastAfter_eq_zero_of_gt (w : List Step) {i : ℕ} (hi : northCount w < i) :
    eastAfter w i = 0 := by
  unfold eastAfter
  apply Finset.card_eq_zero.mpr
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
  intro _ _ h2
  have := northCount_take_le w j
  omega

private lemma eastAfter_append (u v : List Step) (i : ℕ) :
    eastAfter (u ++ v) i =
      eastAfter u i + if northCount u ≤ i then eastAfter v (i - northCount u) else 0 := by
  induction u generalizing i with
  | nil => simp [eastAfter_nil, northCount_nil]
  | cons s l ih =>
    cases s with
    | east =>
      rw [List.cons_append, eastAfter_cons_east, eastAfter_cons_east, northCount_cons_east, ih]
      omega
    | north =>
      rw [List.cons_append, eastAfter_cons_north, eastAfter_cons_north, northCount_cons_north]
      cases i with
      | zero => simp
      | succ k =>
        dsimp only
        rw [ih k]
        by_cases hk : northCount l ≤ k
        · rw [if_pos hk, if_pos (by omega)]
          have : k + 1 - (northCount l + 1) = k - northCount l := by omega
          rw [this]
        · rw [if_neg hk, if_neg (by omega)]

private lemma sum_eastAfter_eq_eastCount (w : List Step) :
    ∑ i ∈ Finset.range (northCount w + 1), eastAfter w i = eastCount w := by
  induction w with
  | nil => simp [northCount_nil, eastCount_nil, eastAfter_nil]
  | cons s l ih =>
    cases s with
    | east =>
      rw [northCount_cons_east, eastCount_cons_east]
      have hsum : ∑ i ∈ Finset.range (northCount l + 1), eastAfter (Step.east :: l) i =
          (∑ i ∈ Finset.range (northCount l + 1), if i = 0 then 1 else 0) +
          ∑ i ∈ Finset.range (northCount l + 1), eastAfter l i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => eastAfter_cons_east l i
      rw [hsum, ih, Finset.sum_ite_eq']
      simp; omega
    | north =>
      rw [northCount_cons_north, eastCount_cons_north, Finset.sum_range_succ']
      simp only [eastAfter_cons_north, add_zero]
      exact ih

/-- Build a path from a list of east-run lengths separated by north steps. -/
private def buildPath : List ℕ → List Step
  | [] => []
  | [c] => List.replicate c Step.east
  | c :: d :: cs => List.replicate c Step.east ++ Step.north :: buildPath (d :: cs)

/-- Extract the list of east-run lengths separated by north steps. -/
private def eastRuns : List Step → List ℕ
  | [] => [0]
  | Step.east :: l =>
    match eastRuns l with
    | c :: cs => (c + 1) :: cs
    | [] => [1]
  | Step.north :: l => 0 :: eastRuns l

private lemma eastRuns_length (w : List Step) : (eastRuns w).length = northCount w + 1 := by
  induction w with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | east =>
      rw [northCount_cons_east]; simp only [eastRuns]
      cases h : eastRuns l with
      | nil => rw [h] at ih; simp at ih
      | cons c cs => rw [h] at ih; simpa using ih
    | north =>
      rw [northCount_cons_north]; simp [eastRuns, ih]

private lemma buildPath_eastRuns (w : List Step) : buildPath (eastRuns w) = w := by
  induction w with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | east =>
      simp only [eastRuns]
      cases h : eastRuns l with
      | nil => have := eastRuns_length l; rw [h] at this; simp at this
      | cons c cs =>
        rw [h] at ih
        cases cs with
        | nil =>
          simp only [buildPath, List.replicate_succ] at ih ⊢
          rw [ih]
        | cons d ds =>
          simp only [buildPath, List.replicate_succ, List.cons_append] at ih ⊢
          rw [ih]
    | north =>
      simp only [eastRuns]
      cases h : eastRuns l with
      | nil => have := eastRuns_length l; rw [h] at this; simp at this
      | cons c cs =>
        rw [h] at ih
        simp only [buildPath, List.replicate_zero, List.nil_append]
        rw [ih]

private lemma eastRuns_replicate_east_append_north (c : ℕ) (l : List Step) :
    eastRuns (List.replicate c Step.east ++ Step.north :: l) = c :: eastRuns l := by
  induction c with
  | zero => simp [eastRuns]
  | succ c ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [eastRuns, ih]

private lemma eastRuns_replicate_east (c : ℕ) :
    eastRuns (List.replicate c Step.east) = [c] := by
  induction c with
  | zero => rfl
  | succ c ih => rw [List.replicate_succ]; simp [eastRuns, ih]

private lemma eastRuns_buildPath (c : ℕ) (cs : List ℕ) :
    eastRuns (buildPath (c :: cs)) = c :: cs := by
  induction cs generalizing c with
  | nil => exact eastRuns_replicate_east c
  | cons d ds ih =>
    simp only [buildPath]
    rw [eastRuns_replicate_east_append_north, ih d]

private lemma eastRuns_getD_eq_eastAfter (w : List Step) (i : ℕ) :
    (eastRuns w).getD i 0 = eastAfter w i := by
  induction w generalizing i with
  | nil =>
    cases i <;> simp [eastRuns, eastAfter_nil]
  | cons s l ih =>
    cases s with
    | east =>
      rw [eastAfter_cons_east]
      simp only [eastRuns]
      cases h : eastRuns l with
      | nil => have := eastRuns_length l; rw [h] at this; simp at this
      | cons c cs =>
        have ih' := ih i
        rw [h] at ih'
        cases i with
        | zero => simp at ih' ⊢; omega
        | succ k => simp at ih' ⊢; exact ih'
    | north =>
      rw [eastAfter_cons_north]
      simp only [eastRuns]
      cases i with
      | zero => simp
      | succ k => simpa using ih k

private lemma northCount_buildPath (c : ℕ) (cs : List ℕ) :
    northCount (buildPath (c :: cs)) = cs.length := by
  have h1 := eastRuns_length (buildPath (c :: cs))
  rw [eastRuns_buildPath] at h1
  simp at h1; omega

private lemma eastAfter_buildPath (c : ℕ) (cs : List ℕ) (i : ℕ) :
    eastAfter (buildPath (c :: cs)) i = (c :: cs).getD i 0 := by
  rw [← eastRuns_getD_eq_eastAfter, eastRuns_buildPath]

private lemma list_eq_of_eastAfter_eq {p q : List Step}
    (hn : northCount p = northCount q)
    (he : ∀ i ≤ northCount p, eastAfter p i = eastAfter q i) : p = q := by
  rw [← buildPath_eastRuns p, ← buildPath_eastRuns q]
  congr 1
  apply List.ext_getElem
  · rw [eastRuns_length, eastRuns_length, hn]
  · intro i h1 h2
    have hi : i ≤ northCount p := by rw [eastRuns_length] at h1; omega
    have hp := eastRuns_getD_eq_eastAfter p i
    have hq := eastRuns_getD_eq_eastAfter q i
    simp only [List.getD_eq_getElem?_getD, h1, h2, getElem?_pos, Option.getD_some] at hp hq
    have := he i hi
    omega

/-- Prefix-north characterization via cumulative east-step sums. -/
private lemma prefix_east_le_iff_take_north_ge {w p : List Step}
    (hn : northCount p = northCount w) (hlen : p.length = w.length) :
    (∀ j : ℕ, northCount (w.take j) ≤ northCount (p.take j)) ↔
      ∀ y ≤ northCount w,
        ∑ i ∈ Finset.range (y + 1), eastAfter p i ≤
          ∑ i ∈ Finset.range (y + 1), eastAfter w i := by
  have hpos : ∀ (u : List Step) (y : ℕ) (hy : y < northCount u),
      let idx := y + ∑ i ∈ Finset.range (y + 1), eastAfter u i
      idx < u.length ∧ u[idx]? = some Step.north ∧
      northCount (u.take idx) = y ∧ northCount (u.take (idx + 1)) = y + 1 := by
    intro u
    induction u with
    | nil => intro y hy; simp [northCount_nil] at hy
    | cons s l ih =>
      intro y hy
      cases s with
      | east =>
        rw [northCount_cons_east] at hy
        obtain ⟨h1, h2, h3, h4⟩ := ih y hy
        have hsum : ∑ i ∈ Finset.range (y + 1), eastAfter (Step.east :: l) i =
            1 + ∑ i ∈ Finset.range (y + 1), eastAfter l i := by
          have : ∑ i ∈ Finset.range (y + 1), eastAfter (Step.east :: l) i =
              (∑ i ∈ Finset.range (y + 1), if i = 0 then 1 else 0) +
              ∑ i ∈ Finset.range (y + 1), eastAfter l i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => eastAfter_cons_east l i
          rw [this, Finset.sum_ite_eq']; simp
        dsimp only
        rw [hsum]
        have hidx : y + (1 + ∑ i ∈ Finset.range (y + 1), eastAfter l i) =
            (y + ∑ i ∈ Finset.range (y + 1), eastAfter l i) + 1 := by omega
        rw [hidx]
        refine ⟨by simp; omega, by simpa using h2, ?_, ?_⟩
        · simpa [northCount_cons_east] using h3
        · simpa [northCount_cons_east] using h4
      | north =>
        rw [northCount_cons_north] at hy
        cases y with
        | zero =>
          have hsum : ∑ i ∈ Finset.range 1, eastAfter (Step.north :: l) i = 0 := by
            simp [eastAfter_cons_north]
          dsimp only
          rw [hsum]
          simp [northCount_cons_north, northCount_nil]
        | succ y' =>
          have hy' : y' < northCount l := by omega
          obtain ⟨h1, h2, h3, h4⟩ := ih y' hy'
          have hsum : ∑ i ∈ Finset.range (y' + 1 + 1), eastAfter (Step.north :: l) i =
              ∑ i ∈ Finset.range (y' + 1), eastAfter l i := by
            rw [Finset.sum_range_succ']
            simp [eastAfter_cons_north]
          dsimp only
          rw [hsum]
          have hidx : y' + 1 + ∑ i ∈ Finset.range (y' + 1), eastAfter l i =
              (y' + ∑ i ∈ Finset.range (y' + 1), eastAfter l i) + 1 := by omega
          rw [hidx]
          refine ⟨by simp; omega, by simpa using h2, ?_, ?_⟩
          · simpa [northCount_cons_north] using h3
          · simpa [northCount_cons_north] using h4
  have htake_ge_iff : ∀ (u : List Step) (j y : ℕ) (hy : y < northCount u),
      y + 1 ≤ northCount (u.take j) ↔
        y + ∑ i ∈ Finset.range (y + 1), eastAfter u i < j := by
    intro u j y hy
    obtain ⟨h1, h2, h3, h4⟩ := hpos u y hy
    set idx := y + ∑ i ∈ Finset.range (y + 1), eastAfter u i
    constructor
    · intro hle
      by_contra hnot
      have hj : j ≤ idx := by omega
      have := northCount_take_mono u hj
      omega
    · intro hlt
      have hj : idx + 1 ≤ j := by omega
      have := northCount_take_mono u hj
      omega
  constructor
  · intro htake y hy
    by_cases hlt : y < northCount w
    · have hltp : y < northCount p := by omega
      obtain ⟨_, _, _, hw4⟩ := hpos w y hlt
      set jw := y + ∑ i ∈ Finset.range (y + 1), eastAfter w i
      have hge : y + 1 ≤ northCount (p.take (jw + 1)) := by
        have := htake (jw + 1); omega
      have := (htake_ge_iff p (jw + 1) y hltp).mp hge
      omega
    · have hy_eq : y = northCount w := by omega
      subst hy_eq
      rw [sum_eastAfter_eq_eastCount w, ← hn, sum_eastAfter_eq_eastCount p]
      have hp := northCount_add_eastCount p
      have hw := northCount_add_eastCount w
      omega
  · intro hsum j
    by_contra hlt
    push Not at hlt
    set y := northCount (p.take j)
    have hyw : y < northCount w := by
      have := northCount_take_le w j; omega
    have hyp : y < northCount p := by omega
    have hw_ge : y + 1 ≤ northCount (w.take j) := by omega
    have hjw : y + ∑ i ∈ Finset.range (y + 1), eastAfter w i < j :=
      (htake_ge_iff w j y hyw).mp hw_ge
    have hle := hsum y (by omega)
    have hjp : y + ∑ i ∈ Finset.range (y + 1), eastAfter p i < j := by omega
    have hp_ge := (htake_ge_iff p j y hyp).mpr hjp
    omega

/-- Closed form of `altitude δ w`. -/
private lemma foldl_altitude_aux (δ : ℕ → ℕ) (w : List Step) (n0 : ℕ) (a0 : ℤ) :
    w.foldl (fun (s : ℕ × ℤ) t =>
      match t with
      | .east => (s.1, s.2 - 1)
      | .north => (s.1 + 1, s.2 + (δ (s.1 + 1) : ℤ))) (n0, a0) =
    (n0 + northCount w,
      a0 + (∑ j ∈ Finset.Icc (n0 + 1) (n0 + northCount w), (δ j : ℤ)) - (eastCount w : ℤ)) := by
  induction w generalizing n0 a0 with
  | nil => simp [northCount_nil, eastCount_nil]
  | cons s l ih =>
    cases s with
    | east =>
      simp only [List.foldl_cons, northCount_cons_east, eastCount_cons_east]
      rw [ih n0 (a0 - 1)]
      ext
      · rfl
      · simp; ring
    | north =>
      simp only [List.foldl_cons, northCount_cons_north, eastCount_cons_north]
      rw [ih (n0 + 1) (a0 + (δ (n0 + 1) : ℤ))]
      ext
      · dsimp; omega
      · dsimp
        have hIcc : Finset.Icc (n0 + 1) (n0 + (northCount l + 1)) =
            insert (n0 + 1) (Finset.Icc (n0 + 1 + 1) (n0 + 1 + northCount l)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : n0 + 1 ∉ Finset.Icc (n0 + 1 + 1) (n0 + 1 + northCount l) := by simp
        rw [hIcc, Finset.sum_insert hnot]
        ring

private lemma altitude_eq_sub (δ : ℕ → ℕ) (w : List Step) :
    altitude δ w =
      (∑ j ∈ Finset.Icc 1 (northCount w), (δ j : ℤ)) - (eastCount w : ℤ) := by
  unfold altitude
  rw [foldl_altitude_aux]
  simp

private lemma altitude_append_sub (δ : ℕ → ℕ) (u v : List Step) :
    altitude δ (u ++ v) - altitude δ u =
      (∑ j ∈ Finset.Icc (northCount u + 1) (northCount u + northCount v), (δ j : ℤ)) -
      (eastCount v : ℤ) := by
  rw [altitude_eq_sub, altitude_eq_sub, northCount_append, eastCount_append]
  have hsplit : Finset.Icc 1 (northCount u + northCount v) =
      Finset.Icc 1 (northCount u) ∪ Finset.Icc (northCount u + 1) (northCount u + northCount v) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (northCount u))
      (Finset.Icc (northCount u + 1) (northCount u + northCount v)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  push_cast; ring

/-- Row-east-count representation of `Dyck w`. -/
private structure RowE (w : List Step) where
  e : Fin (northCount w + 1) → ℕ
  sum_eq : ∑ y, e y = eastCount w
  prefix_le : ∀ y : Fin (northCount w + 1),
    ∑ i ∈ Finset.range (y.val + 1), (if h : i < northCount w + 1 then e ⟨i, h⟩ else 0) ≤
      ∑ i ∈ Finset.range (y.val + 1), eastAfter w i

private lemma RowE.ext_iff {w : List Step} {a b : RowE w} : a = b ↔ a.e = b.e := by
  cases a; cases b; simp

private def rowEAt {w : List Step} (r : RowE w) (i : ℕ) : ℕ :=
  if h : i < northCount w + 1 then r.e ⟨i, h⟩ else 0

private def dyckToRowE {w : List Step} (p : Dyck w) : RowE w where
  e y := eastAfter (List.ofFn p.1) y.val
  sum_eq := by
    have h1 := sum_eastAfter_eq_eastCount (List.ofFn p.1)
    rw [p.2.1] at h1
    rw [← Fin.sum_univ_eq_sum_range] at h1
    have hlen : (List.ofFn p.1).length = w.length := List.length_ofFn
    have hp := northCount_add_eastCount (List.ofFn p.1)
    have hw := northCount_add_eastCount w
    have hp2 := p.2.1
    omega
  prefix_le y := by
    have hlen : (List.ofFn p.1).length = w.length := List.length_ofFn
    have hiff := (prefix_east_le_iff_take_north_ge p.2.1 hlen).mp p.2.2 y.val (by omega)
    refine le_trans ?_ hiff
    apply le_of_eq
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < northCount w + 1 := by simp only [Finset.mem_range] at hi; omega
    simp [hi']

private def rowEToList {w : List Step} (r : RowE w) : List Step :=
  buildPath (List.ofFn r.e)

private lemma rowEToList_northCount {w : List Step} (r : RowE w) :
    northCount (rowEToList r) = northCount w := by
  unfold rowEToList
  cases h : List.ofFn r.e with
  | nil =>
    have := congrArg List.length h
    simp at this
  | cons c cs =>
    rw [northCount_buildPath]
    have := congrArg List.length h
    simp at this; omega

private lemma rowEToList_eastAfter {w : List Step} (r : RowE w) (i : ℕ) :
    eastAfter (rowEToList r) i = rowEAt r i := by
  unfold rowEToList
  cases h : List.ofFn r.e with
  | nil =>
    have := congrArg List.length h; simp at this
  | cons c cs =>
    rw [eastAfter_buildPath, ← h]
    unfold rowEAt
    by_cases hi : i < northCount w + 1
    · rw [dif_pos hi]
      have hlen : i < (List.ofFn r.e).length := by simp [hi]
      simp only [List.getD_eq_getElem?_getD, hlen, getElem?_pos, Option.getD_some, List.getElem_ofFn]
    · rw [dif_neg hi]
      have hlen : (List.ofFn r.e).length ≤ i := by simp; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]

private lemma rowEToList_length {w : List Step} (r : RowE w) :
    (rowEToList r).length = w.length := by
  have h1 := northCount_add_eastCount (rowEToList r)
  have h2 := northCount_add_eastCount w
  have hn := rowEToList_northCount r
  have he : eastCount (rowEToList r) = eastCount w := by
    rw [← sum_eastAfter_eq_eastCount, hn]
    have hsum : ∑ i ∈ Finset.range (northCount w + 1), eastAfter (rowEToList r) i =
        ∑ y : Fin (northCount w + 1), r.e y := by
      rw [show (∑ y : Fin (northCount w + 1), r.e y) =
          ∑ i ∈ Finset.range (northCount w + 1), rowEAt r i from by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun y _ => by simp [rowEAt, y.isLt]]
      exact Finset.sum_congr rfl fun i _ => rowEToList_eastAfter r i
    rw [hsum, r.sum_eq]
  omega

private def rowEToDyck {w : List Step} (r : RowE w) : Dyck w :=
  ⟨fun i => (rowEToList r)[i.val]'(by rw [rowEToList_length]; exact i.isLt), by
    have hof : List.ofFn (fun i : Fin w.length =>
        (rowEToList r)[i.val]'(by rw [rowEToList_length]; exact i.isLt)) = rowEToList r := by
      apply List.ext_getElem
      · simp [rowEToList_length]
      · intro i h1 h2; simp
    rw [hof]
    refine ⟨rowEToList_northCount r, ?_⟩
    rw [prefix_east_le_iff_take_north_ge (rowEToList_northCount r) (rowEToList_length r)]
    intro y hy
    have hpre := r.prefix_le ⟨y, by omega⟩
    refine le_trans (le_of_eq ?_) hpre
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [rowEToList_eastAfter]; rfl⟩

private def dyckEquivRowE (w : List Step) : Dyck w ≃ RowE w where
  toFun := dyckToRowE
  invFun := rowEToDyck
  left_inv p := by
    apply Subtype.ext
    have hof : List.ofFn (rowEToDyck (dyckToRowE p)).1 = List.ofFn p.1 := by
      have h1 : List.ofFn (rowEToDyck (dyckToRowE p)).1 = rowEToList (dyckToRowE p) := by
        apply List.ext_getElem
        · simp [rowEToList_length]
        · intro i h1 h2; simp [rowEToDyck]
      rw [h1]
      apply list_eq_of_eastAfter_eq
      · rw [rowEToList_northCount, p.2.1]
      · intro i hi
        rw [rowEToList_eastAfter]
        rw [rowEToList_northCount] at hi
        simp [rowEAt, dyckToRowE, Nat.lt_succ_of_le hi]
    funext i
    have := congrArg (fun l => l[i.val]?) hof
    simpa using this
  right_inv r := by
    rw [RowE.ext_iff]
    funext y
    have hof : List.ofFn (rowEToDyck r).1 = rowEToList r := by
      apply List.ext_getElem
      · simp [rowEToList_length]
      · intro i h1 h2; simp [rowEToDyck]
    change eastAfter (List.ofFn (rowEToDyck r).1) y.val = r.e y
    rw [hof, rowEToList_eastAfter]
    simp [rowEAt, y.isLt]

/-- Rotation on `RowE w`: at height `y < n` with `1 ≤ e y`, move 1 east step to `y + h`,
where `h ≥ 1` is least such that `∑_{j=1}^h δ(y+j) ≤ ∑_{j=1}^h e(y+j)`. -/
private def RowERot {w : List Step} (δ : ℕ → ℕ) (r r' : RowE w) : Prop :=
  ∃ (y h : ℕ), y + h ≤ northCount w ∧ 1 ≤ h ∧ 1 ≤ rowEAt r y ∧
    (∀ t : ℕ, 1 ≤ t → t < h →
      ∑ j ∈ Finset.Icc 1 t, rowEAt r (y + j) < ∑ j ∈ Finset.Icc 1 t, δ (y + j)) ∧
    (∑ j ∈ Finset.Icc 1 h, δ (y + j) ≤ ∑ j ∈ Finset.Icc 1 h, rowEAt r (y + j)) ∧
    (∀ z : Fin (northCount w + 1),
      r'.e z =
        if z.val = y then r.e z - 1
        else if z.val = y + h then r.e z + 1
        else r.e z)

private lemma natCast_sum_int {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ((∑ i ∈ s, f i : ℕ) : ℤ) = ∑ i ∈ s, (f i : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]

private lemma rotation_iff_rowERot {w : List Step} {δ : ℕ → ℕ}
    (p q : Dyck w) :
    Rotation δ (List.ofFn p.1) (List.ofFn q.1) ↔
      RowERot δ (dyckToRowE p) (dyckToRowE q) := by
  set lp := List.ofFn p.1
  set lq := List.ofFn q.1
  have hp_n : northCount lp = northCount w := p.2.1
  have hq_n : northCount lq = northCount w := q.2.1
  have h_east : ∀ (u : Dyck w) (i : ℕ), eastAfter (List.ofFn u.1) i = rowEAt (dyckToRowE u) i := by
    intro u i
    by_cases hi : i < northCount w + 1
    · simp [rowEAt, dyckToRowE, hi]
    · simp [rowEAt, hi]
      exact eastAfter_eq_zero_of_gt (List.ofFn u.1) (by rw [u.2.1]; omega)
  constructor
  · rintro ⟨a, b, c, hp_eq, hq_eq, halt_eq, halt_ne⟩
    set start := a ++ [Step.east]
    set seg := Step.north :: b
    set y := northCount a
    set h := northCount seg
    have hstart_n : northCount start = y := by
      simp [start, northCount_append, northCount_cons_east, northCount_nil, y]
    have hh1 : 1 ≤ h := by simp [h, seg, northCount_cons_north]
    have hyh : y + h ≤ northCount w := by
      have : northCount lp = y + h + northCount c := by
        rw [hp_eq, northCount_append, northCount_append, hstart_n]
      omega
    have he_p : ∀ i, eastAfter lp i =
        eastAfter a i + (if i = y then 1 else 0) +
        (if y ≤ i then eastAfter seg (i - y) else 0) +
        (if y + h ≤ i then eastAfter c (i - (y + h)) else 0) := by
      intro i
      rw [hp_eq, eastAfter_append, eastAfter_append, eastAfter_append, hstart_n, northCount_append, hstart_n]
      have h1 : (if y ≤ i then eastAfter [Step.east] (i - y) else 0) = if i = y then 1 else 0 := by
        by_cases hiy : i = y
        · subst hiy; simp [eastAfter_cons_east, eastAfter_nil]
        · by_cases hlt : y ≤ i
          · rw [if_pos hlt, if_neg hiy, eastAfter_cons_east, eastAfter_nil, if_neg (by omega)]
          · rw [if_neg hlt, if_neg hiy]
      dsimp only [y, h] at h1 ⊢
      rw [h1]
    have he_q : ∀ i, eastAfter lq i =
        eastAfter a i +
        (if y ≤ i then eastAfter seg (i - y) else 0) +
        (if i = y + h then 1 else 0) +
        (if y + h ≤ i then eastAfter c (i - (y + h)) else 0) := by
      intro i
      have hq' : lq = (a ++ seg) ++ ([Step.east] ++ c) := by
        rw [hq_eq]; simp [List.append_assoc]
      rw [hq', eastAfter_append, eastAfter_append, eastAfter_append, northCount_append]
      simp only [northCount_cons_east, northCount_nil, Nat.zero_le, ite_true, Nat.sub_zero]
      have h1 : (if y + h ≤ i then eastAfter [Step.east] (i - (y + h)) else 0) =
          if i = y + h then 1 else 0 := by
        by_cases hiy : i = y + h
        · subst hiy; simp [eastAfter_cons_east, eastAfter_nil]
        · by_cases hlt : y + h ≤ i
          · rw [if_pos hlt, if_neg hiy, eastAfter_cons_east, eastAfter_nil, if_neg (by omega)]
          · rw [if_neg hlt, if_neg hiy]
      dsimp only [y, h] at h1 ⊢
      by_cases hle : northCount a + northCount seg ≤ i
      · rw [if_pos hle] at h1
        simp only [if_pos hle, h1]; omega
      · rw [if_neg hle] at h1
        simp only [if_neg hle, ← h1]
    have hey_ge1 : 1 ≤ rowEAt (dyckToRowE p) y := by
      rw [← h_east p y, he_p y]; simp; omega
    -- Analyze altitude of start ++ seg.take k
    have hseg_alt : (∑ j ∈ Finset.Icc 1 h, (δ (y + j) : ℤ)) = (eastCount seg : ℤ) := by
      have hsub := altitude_append_sub δ start seg
      rw [halt_eq, sub_self, hstart_n] at hsub
      have hIcc : ∑ j ∈ Finset.Icc (y + 1) (y + h), (δ j : ℤ) =
          ∑ j ∈ Finset.Icc 1 h, (δ (y + j) : ℤ) := by
        refine Finset.sum_bij (fun j _ => j - y) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j1 h1 j2 h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨y + k, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro j hj; simp only [Finset.mem_Icc] at hj
          have : y + (j - y) = j := by omega
          rw [this]
      rw [hIcc] at hsub; linarith
    have hseg_alt_pos : ∀ k, 0 < k → k < seg.length →
        (0 : ℤ) < (∑ j ∈ Finset.Icc 1 (northCount (seg.take k)), (δ (y + j) : ℤ)) -
          (eastCount (seg.take k) : ℤ) := by
      intro k hk0 hklen
      -- By induction on k from 1 up to seg.length - 1: starts ≥ 0 at k=1 (seg[0]=N),
      -- changes by at most -1 per step, and is NEVER 0 on (0, seg.length)!
      induction k with
      | zero => omega
      | succ k ih =>
        have hsub : altitude δ (start ++ seg.take (k + 1)) - altitude δ start =
            (∑ j ∈ Finset.Icc 1 (northCount (seg.take (k + 1))), (δ (y + j) : ℤ)) -
            (eastCount (seg.take (k + 1)) : ℤ) := by
          rw [altitude_append_sub, hstart_n]
          congr 1
          refine Finset.sum_bij (fun j _ => j - y) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro j1 h1 j2 h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
          · intro r hr; simp only [Finset.mem_Icc] at hr
            exact ⟨y + r, by simp only [Finset.mem_Icc]; omega, by omega⟩
          · intro j hj; simp only [Finset.mem_Icc] at hj
            have : y + (j - y) = j := by omega
            rw [this]
        have hne0 : (∑ j ∈ Finset.Icc 1 (northCount (seg.take (k + 1))), (δ (y + j) : ℤ)) -
            (eastCount (seg.take (k + 1)) : ℤ) ≠ 0 := by
          rw [← hsub]
          exact sub_ne_zero.mpr (halt_ne (k + 1) (by omega) hklen)
        cases k with
        | zero =>
          simp only [List.take_succ_cons, List.take_zero, seg, northCount_cons_north,
            northCount_nil, eastCount_cons_north, eastCount_nil, Nat.cast_zero, sub_zero,
            Finset.Icc_self, Finset.sum_singleton] at hne0 ⊢
          have hnn : (0 : ℤ) ≤ (δ (y + 1) : ℤ) := by positivity
          omega
        | succ m =>
          have hprev := ih (by omega) (by omega)
          have htake : seg.take (m + 2) = seg.take (m + 1) ++ [seg[m + 1]'(by omega)] := by
            rw [List.take_succ_eq_append_getElem (by omega)]
          cases hs : seg[m + 1]'(by omega) with
          | east =>
            have hn' : northCount (seg.take (m + 2)) = northCount (seg.take (m + 1)) := by
              rw [htake, hs, northCount_append, northCount_cons_east, northCount_nil, add_zero]
            have he' : eastCount (seg.take (m + 2)) = eastCount (seg.take (m + 1)) + 1 := by
              rw [htake, hs, eastCount_append, eastCount_cons_east, eastCount_nil]
            rw [hn', he'] at hne0 ⊢
            push_cast at hne0 ⊢
            omega
          | north =>
            have hn' : northCount (seg.take (m + 2)) = northCount (seg.take (m + 1)) + 1 := by
              rw [htake, hs, northCount_append, northCount_cons_north, northCount_nil]
            have he' : eastCount (seg.take (m + 2)) = eastCount (seg.take (m + 1)) := by
              rw [htake, hs, eastCount_append, eastCount_cons_north, eastCount_nil, add_zero]
            rw [hn', he']
            have hIcc : Finset.Icc 1 (northCount (seg.take (m + 1)) + 1) =
                insert (northCount (seg.take (m + 1)) + 1)
                  (Finset.Icc 1 (northCount (seg.take (m + 1)))) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : northCount (seg.take (m + 1)) + 1 ∉
                Finset.Icc 1 (northCount (seg.take (m + 1))) := by simp
            rw [hIcc, Finset.sum_insert hnot]
            have hnn : (0 : ℤ) ≤ (δ (y + (northCount (seg.take (m + 1)) + 1)) : ℤ) := by positivity
            linarith
    -- Relate eastAfter lp (y + j) for 1 ≤ j ≤ h to eastAfter seg j!
    have he_mid : ∀ j, 1 ≤ j → j < h → rowEAt (dyckToRowE p) (y + j) = eastAfter seg j := by
      intro j hj1 hjh
      rw [← h_east p (y + j), he_p (y + j)]
      have ha0 : eastAfter a (y + j) = 0 := eastAfter_eq_zero_of_gt a (by omega)
      rw [ha0, if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      simp
    have he_top : eastAfter seg h ≤ rowEAt (dyckToRowE p) (y + h) := by
      rw [← h_east p (y + h), he_p (y + h)]
      rw [if_neg (by omega : y + h ≠ y), if_pos (by omega : y ≤ y + h),
        if_pos (le_refl (y + h)), show y + h - y = h by omega]
      omega
    have hseg_e0 : eastAfter seg 0 = 0 := by simp [seg, eastAfter_cons_north]
    have hseg_sum : ∑ j ∈ Finset.Icc 1 h, eastAfter seg j = eastCount seg := by
      have h1 := sum_eastAfter_eq_eastCount seg
      change ∑ j ∈ Finset.range (h + 1), eastAfter seg j = eastCount seg at h1
      rw [Finset.sum_range_succ', hseg_e0, add_zero] at h1
      have hbij : ∑ j ∈ Finset.Icc 1 h, eastAfter seg j =
          ∑ x ∈ Finset.range h, eastAfter seg (x + 1) := by
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
        · intro j1 h1 j2 h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨k + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro j hj; simp only [Finset.mem_Icc] at hj
          have : j - 1 + 1 = j := by omega
          rw [this]
      rw [hbij]; exact h1
    refine ⟨y, h, hyh, hh1, hey_ge1, ?_, ?_, ?_⟩
    · -- For 1 ≤ t < h: ∑_{j=1}^t e(y+j) < ∑_{j=1}^t δ(y+j)
      intro t ht1 hth
      -- Find the index k < seg.length right BEFORE the (t+1)-th north step of seg!
      -- At that prefix seg.take k: northCount = t and eastCount = ∑_{j=1}^t eastAfter seg j!
      have hpref : ∃ k, 0 < k ∧ k < seg.length ∧
          northCount (seg.take k) = t ∧ eastCount (seg.take k) = ∑ j ∈ Finset.Icc 1 t, eastAfter seg j := by
        -- Induct on any list u with t < northCount u and u starts with N!
        have aux : ∀ (u : List Step) (t : ℕ), 1 ≤ t → t < northCount u →
            ∃ k, 0 < k ∧ k < u.length ∧
              northCount (u.take k) = t ∧
              eastCount (u.take k) = ∑ j ∈ Finset.range (t + 1), eastAfter u j := by
          intro u
          induction u with
          | nil => intro t _ ht; simp [northCount_nil] at ht
          | cons s l ih =>
            intro t ht1 htn
            cases s with
            | east =>
              rw [northCount_cons_east] at htn
              obtain ⟨k, hk0, hkl, hkn, hke⟩ := ih t ht1 htn
              refine ⟨k + 1, by omega, by simp; omega, by simpa [northCount_cons_east] using hkn, ?_⟩
              simp only [List.take_succ_cons, eastCount_cons_east, hke]
              have : ∑ j ∈ Finset.range (t + 1), eastAfter (Step.east :: l) j =
                  (∑ j ∈ Finset.range (t + 1), if j = 0 then 1 else 0) +
                  ∑ j ∈ Finset.range (t + 1), eastAfter l j := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun j _ => eastAfter_cons_east l j
              rw [this, Finset.sum_ite_eq']; simp; omega
            | north =>
              rw [northCount_cons_north] at htn
              cases t with
              | zero => omega
              | succ t' =>
                cases t' with
                | zero =>
                  -- Find first north step in l (exists since 1 ≤ northCount l)!
                  have hl_n : 0 < northCount l := by omega
                  -- Take all leading east steps of l!
                  have aux0 : ∀ (l : List Step), 0 < northCount l →
                      ∃ m, m < l.length ∧ northCount (l.take m) = 0 ∧ eastCount (l.take m) = eastAfter l 0 := by
                    intro l
                    induction l with
                    | nil => intro h0; simp [northCount_nil] at h0
                    | cons s' l' ih' =>
                      intro h0
                      cases s' with
                      | north =>
                        exact ⟨0, by simp, rfl, by simp [eastCount_nil, eastAfter_cons_north]⟩
                      | east =>
                        rw [northCount_cons_east] at h0
                        obtain ⟨m, hml, hmn, hme⟩ := ih' h0
                        exact ⟨m + 1, by simp; omega, by simpa [northCount_cons_east] using hmn, by
                          simp [eastCount_cons_east, eastAfter_cons_east, hme]; omega⟩
                  obtain ⟨m, hml, hmn, hme⟩ := aux0 l hl_n
                  refine ⟨m + 1, by omega, by simp; omega, by
                    simp [northCount_cons_north, hmn], ?_⟩
                  simp only [List.take_succ_cons, eastCount_cons_north, hme]
                  rw [Finset.sum_range_succ', eastAfter_cons_north, add_zero]
                  simp [eastAfter_cons_north]
                | succ t'' =>
                  obtain ⟨k, hk0, hkl, hkn, hke⟩ := ih (t'' + 1) (by omega) (by omega)
                  refine ⟨k + 1, by omega, by simp; omega, by
                    simp [northCount_cons_north, hkn], ?_⟩
                  simp only [List.take_succ_cons, eastCount_cons_north, hke]
                  conv_rhs => rw [Finset.sum_range_succ']
                  simp only [eastAfter_cons_north, add_zero]
        obtain ⟨k, hk0, hkl, hkn, hke⟩ := aux seg t ht1 hth
        refine ⟨k, hk0, hkl, hkn, ?_⟩
        rw [hke, Finset.sum_range_succ', hseg_e0, add_zero]
        refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega
        · intro x1 _ x2 _ heq; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨j - 1, by simp only [Finset.mem_range]; omega, by omega⟩
        · intro x _; rfl
      obtain ⟨k, hk0, hkl, hkn, hke⟩ := hpref
      have hpos := hseg_alt_pos k hk0 hkl
      rw [hkn, hke] at hpos
      have hsum_eq : ∑ j ∈ Finset.Icc 1 t, rowEAt (dyckToRowE p) (y + j) =
          ∑ j ∈ Finset.Icc 1 t, eastAfter seg j :=
        Finset.sum_congr rfl fun j hj => he_mid j (Finset.mem_Icc.mp hj).1 (by
          have := (Finset.mem_Icc.mp hj).2; omega)
      rw [hsum_eq]
      have hpos' : ((∑ j ∈ Finset.Icc 1 t, eastAfter seg j : ℕ) : ℤ) <
          ((∑ j ∈ Finset.Icc 1 t, δ (y + j) : ℕ) : ℤ) := by
        rw [natCast_sum_int (f := fun j => δ (y + j))]
        linarith
      exact_mod_cast hpos'
    · -- At t = h: ∑_{j=1}^h δ(y+j) ≤ ∑_{j=1}^h e(y+j)
      have hcast : ∑ j ∈ Finset.Icc 1 h, δ (y + j) = eastCount seg := by
        have : ((∑ j ∈ Finset.Icc 1 h, δ (y + j) : ℕ) : ℤ) = (eastCount seg : ℤ) := by
          rw [natCast_sum_int]; exact hseg_alt
        exact_mod_cast this
      rw [hcast, ← hseg_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjh⟩
      by_cases heq : j = h
      · subst heq; exact he_top
      · rw [he_mid j hj1 (by omega)]
    · -- Coordinate update of dyckToRowE q
      intro z
      change eastAfter lq z.val = _
      have hpz := he_p z.val
      have hqz := he_q z.val
      change eastAfter lq z.val =
        if z.val = y then eastAfter lp z.val - 1
        else if z.val = y + h then eastAfter lp z.val + 1
        else eastAfter lp z.val
      by_cases h1 : z.val = y
      · rw [if_pos h1, h1]
        rw [h1, if_pos rfl] at hpz
        rw [h1, if_neg (by omega : y ≠ y + h)] at hqz
        omega
      · rw [if_neg h1]
        by_cases h2 : z.val = y + h
        · rw [if_pos h2, h2]
          rw [h2, if_neg (by omega : y + h ≠ y)] at hpz
          rw [h2, if_pos rfl] at hqz
          omega
        · rw [if_neg h2]
          rw [if_neg h1] at hpz
          rw [if_neg h2] at hqz
          omega
  · rintro ⟨y, h, hyh, hh1, hey1, hlt, hle, hupd⟩
    -- Build explicit decomposition lp = (a ++ [E]) ++ (N :: b) ++ c!
    set r := dyckToRowE p
    set r' := dyckToRowE q
    have hrem_nn : ∑ j ∈ Finset.Icc 1 (h - 1), rowEAt r (y + j) ≤
        ∑ j ∈ Finset.Icc 1 h, δ (y + j) := by
      cases h with
      | zero => omega
      | succ h' =>
        cases h' with
        | zero => simp
        | succ h'' =>
          have hlt' := hlt (h'' + 1) (by omega) (by omega)
          have hsub : ∑ j ∈ Finset.Icc 1 (h'' + 1), δ (y + j) ≤
              ∑ j ∈ Finset.Icc 1 (h'' + 1 + 1), δ (y + j) :=
            Finset.sum_le_sum_of_subset (by intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega)
          have hsub_eq : h'' + 1 + 1 - 1 = h'' + 1 := by omega
          rw [hsub_eq]
          omega
    set rem := (∑ j ∈ Finset.Icc 1 h, δ (y + j)) - ∑ j ∈ Finset.Icc 1 (h - 1), rowEAt r (y + j)
    have hrem_le : rem ≤ rowEAt r (y + h) := by
      have hsplit : ∑ j ∈ Finset.Icc 1 h, rowEAt r (y + j) =
          (∑ j ∈ Finset.Icc 1 (h - 1), rowEAt r (y + j)) + rowEAt r (y + h) := by
        have hIcc : Finset.Icc 1 h = insert h (Finset.Icc 1 (h - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : h ∉ Finset.Icc 1 (h - 1) := by simp; omega
        rw [hIcc, Finset.sum_insert hnot]; omega
      omega
    -- Construct a, b, c via buildPath!
    let aList : List ℕ := List.ofFn (fun i : Fin (y + 1) =>
      if i.val = y then rowEAt r y - 1 else rowEAt r i.val)
    let a : List Step := buildPath aList
    let bList : List ℕ := List.ofFn (fun j : Fin h =>
      if j.val + 1 = h then rem else rowEAt r (y + j.val + 1))
    let b : List Step := buildPath bList
    let cList : List ℕ := List.ofFn (fun j : Fin (northCount w - (y + h) + 1) =>
      if j.val = 0 then rowEAt r (y + h) - rem else rowEAt r (y + h + j.val))
    let c : List Step := buildPath cList
    have ha_n : northCount a = y := by
      cases hA : aList with
      | nil => have := congrArg List.length hA; simp [aList] at this
      | cons hd tl =>
        dsimp only [a]; rw [hA, northCount_buildPath]
        have := congrArg List.length hA; simp [aList] at this; omega
    have ha_e : ∀ i, eastAfter a i =
        if i < y then rowEAt r i else if i = y then rowEAt r y - 1 else 0 := by
      intro i
      cases hA : aList with
      | nil => have := congrArg List.length hA; simp [aList] at this
      | cons hd tl =>
        dsimp only [a]; rw [hA, eastAfter_buildPath, ← hA]
        by_cases hi : i < y + 1
        · have hlen : i < aList.length := by simp [aList, hi]
          simp only [List.getD_eq_getElem?_getD, hlen, getElem?_pos, Option.getD_some, aList,
            List.getElem_ofFn]
          by_cases hiy : i = y
          · rw [if_pos hiy, if_neg (by omega), if_pos hiy]
          · rw [if_neg hiy, if_pos (by omega)]
        · have hlen : aList.length ≤ i := by simp [aList]; omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
          rw [if_neg (by omega), if_neg (by omega)]
    have hb_n : northCount b = h - 1 := by
      cases hB : bList with
      | nil => have := congrArg List.length hB; simp [bList] at this; omega
      | cons hd tl =>
        dsimp only [b]; rw [hB, northCount_buildPath]
        have := congrArg List.length hB; simp [bList] at this; omega
    have hb_e : ∀ i, eastAfter b i =
        if i + 1 < h then rowEAt r (y + i + 1) else if i + 1 = h then rem else 0 := by
      intro i
      cases hB : bList with
      | nil => have := congrArg List.length hB; simp [bList] at this; omega
      | cons hd tl =>
        dsimp only [b]; rw [hB, eastAfter_buildPath, ← hB]
        by_cases hi : i < h
        · have hlen : i < bList.length := by simp [bList, hi]
          simp only [List.getD_eq_getElem?_getD, hlen, getElem?_pos, Option.getD_some, bList,
            List.getElem_ofFn]
          by_cases hih : i + 1 = h
          · rw [if_pos hih, if_neg (by omega), if_pos hih]
          · rw [if_neg hih, if_pos (by omega)]
        · have hlen : bList.length ≤ i := by simp [bList]; omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
          rw [if_neg (by omega), if_neg (by omega)]
    have hc_n : northCount c = northCount w - (y + h) := by
      cases hC : cList with
      | nil => have := congrArg List.length hC; simp [cList] at this
      | cons hd tl =>
        dsimp only [c]; rw [hC, northCount_buildPath]
        have := congrArg List.length hC; simp [cList] at this; omega
    have hc_e : ∀ i, eastAfter c i =
        if i = 0 then rowEAt r (y + h) - rem
        else if i ≤ northCount w - (y + h) then rowEAt r (y + h + i) else 0 := by
      intro i
      cases hC : cList with
      | nil => have := congrArg List.length hC; simp [cList] at this
      | cons hd tl =>
        dsimp only [c]; rw [hC, eastAfter_buildPath, ← hC]
        by_cases hi : i < northCount w - (y + h) + 1
        · have hlen : i < cList.length := by simp [cList, hi]
          simp only [List.getD_eq_getElem?_getD, hlen, getElem?_pos, Option.getD_some, cList,
            List.getElem_ofFn]
          by_cases hi0 : i = 0
          · rw [if_pos hi0, if_pos hi0]
          · rw [if_neg hi0, if_neg hi0, if_pos (by omega)]
        · have hlen : cList.length ≤ i := by simp [cList]; omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
          rw [if_neg (by omega), if_neg (by omega)]
    have hseg_n : northCount (Step.north :: b) = h := by
      rw [northCount_cons_north, hb_n]; omega
    have hseg_e : ∀ i, eastAfter (Step.north :: b) i =
        if i = 0 then 0 else if i < h then rowEAt r (y + i) else if i = h then rem else 0 := by
      intro i
      rw [eastAfter_cons_north]
      cases i with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [hb_e k]
        have : y + k + 1 = y + (k + 1) := by omega
        rw [this]
    refine ⟨a, b, c, ?_, ?_, ?_, ?_⟩
    · -- lp = (a ++ [E]) ++ (N :: b) ++ c
      apply list_eq_of_eastAfter_eq
      · rw [hp_n, northCount_append, northCount_append, northCount_append, ha_n, hseg_n, hc_n,
          northCount_cons_east, northCount_nil]; omega
      · intro i hi
        rw [h_east p i]
        rw [hp_n] at hi
        rw [eastAfter_append, eastAfter_append, eastAfter_append]
        simp only [northCount_append, ha_n, hseg_n, northCount_cons_east, northCount_nil, add_zero]
        have h1 : (if y ≤ i then eastAfter [Step.east] (i - y) else 0) = if i = y then 1 else 0 := by
          by_cases hiy : i = y
          · subst hiy; simp [eastAfter_cons_east, eastAfter_nil]
          · by_cases hlt : y ≤ i
            · rw [if_pos hlt, if_neg hiy, eastAfter_cons_east, eastAfter_nil, if_neg (by omega)]
            · rw [if_neg hlt, if_neg hiy]
        rw [ha_e i, h1, hseg_e (i - y), hc_e (i - (y + h))]
        change rowEAt r i = _
        by_cases hlt1 : i < y
        · rw [if_pos hlt1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
        · by_cases heq1 : i = y
          · subst heq1
            rw [if_neg (lt_irrefl i), if_pos rfl, if_pos rfl, if_pos (le_refl i),
              Nat.sub_self, if_pos rfl, if_neg (by omega : ¬ i + h ≤ i)]
            omega
          · by_cases hlt2 : i < y + h
            · have hsub1 : i - y ≠ 0 := by omega
              have hsub2 : i - y < h := by omega
              rw [if_neg hlt1, if_neg heq1, if_neg heq1,
                if_pos (by omega), if_neg hsub1, if_pos hsub2, if_neg (by omega)]
              have : y + (i - y) = i := by omega
              rw [this]; omega
            · by_cases heq2 : i = y + h
              · subst heq2
                rw [if_neg hlt1, if_neg heq1, if_neg heq1,
                  if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
                  if_pos (le_refl (y + h)), Nat.sub_self, if_pos rfl]
                omega
              · have hsub1 : i - y ≠ 0 := by omega
                have hsub2 : ¬ i - y < h := by omega
                have hsub3 : i - y ≠ h := by omega
                have hsub4 : i - (y + h) ≠ 0 := by omega
                have hsub5 : i - (y + h) ≤ northCount w - (y + h) := by omega
                rw [if_neg hlt1, if_neg heq1, if_neg heq1,
                  if_pos (by omega), if_neg hsub1, if_neg hsub2, if_neg hsub3,
                  if_pos (by omega), if_neg hsub4, if_pos hsub5]
                have : y + h + (i - (y + h)) = i := by omega
                rw [this]; omega
    · -- lq = a ++ (N :: b) ++ (E :: c)
      apply list_eq_of_eastAfter_eq
      · rw [hq_n, northCount_append, northCount_append, ha_n, hseg_n, northCount_cons_east, hc_n]; omega
      · intro i hi
        rw [hq_n] at hi
        have hqi : eastAfter lq i =
            if i = y then rowEAt r y - 1
            else if i = y + h then rowEAt r (y + h) + 1
            else rowEAt r i := by
          have hz := hupd ⟨i, by omega⟩
          change eastAfter lq i = _ at hz
          rw [hz]
          have hri : rowEAt r i = r.e ⟨i, Nat.lt_succ_of_le hi⟩ := by simp [rowEAt, Nat.lt_succ_of_le hi]
          by_cases h1 : i = y
          · subst h1; simp [hri]
          · by_cases h2 : i = y + h
            · subst h2; rw [if_neg h1, if_pos rfl, if_neg h1, if_pos rfl, hri]
            · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, hri]
        rw [hqi]
        have hq' : a ++ (Step.north :: b) ++ (Step.east :: c) =
            (a ++ (Step.north :: b)) ++ ([Step.east] ++ c) := by simp [List.append_assoc]
        rw [hq', eastAfter_append, eastAfter_append, eastAfter_append]
        simp only [northCount_append, ha_n, hseg_n, northCount_cons_east, northCount_nil,
          Nat.zero_le, ite_true, Nat.sub_zero]
        have h1 : (if y + h ≤ i then eastAfter [Step.east] (i - (y + h)) else 0) =
            if i = y + h then 1 else 0 := by
          by_cases hiy : i = y + h
          · subst hiy; simp [eastAfter_cons_east, eastAfter_nil]
          · by_cases hlt : y + h ≤ i
            · rw [if_pos hlt, if_neg hiy, eastAfter_cons_east, eastAfter_nil, if_neg (by omega)]
            · rw [if_neg hlt, if_neg hiy]
        rw [ha_e i, hseg_e (i - y), hc_e (i - (y + h))]
        by_cases hlt1 : i < y
        · rw [if_neg (by omega), if_neg (by omega), if_pos hlt1, if_neg (by omega), if_neg (by omega)]; simp
        · by_cases heq1 : i = y
          · subst heq1
            rw [if_pos rfl, if_neg (lt_irrefl i), if_pos rfl, if_pos (le_refl i),
              Nat.sub_self, if_pos rfl, if_neg (by omega : ¬ i + h ≤ i)]
            omega
          · by_cases hlt2 : i < y + h
            · have hsub1 : i - y ≠ 0 := by omega
              have hsub2 : i - y < h := by omega
              rw [if_neg heq1, if_neg (by omega), if_neg hlt1, if_neg heq1,
                if_pos (by omega), if_neg hsub1, if_pos hsub2, if_neg (by omega)]
              have : y + (i - y) = i := by omega
              rw [this]; omega
            · by_cases heq2 : i = y + h
              · subst heq2
                rw [if_pos (le_refl (y + h))] at h1
                rw [if_neg heq1, if_pos rfl, if_neg hlt1, if_neg heq1,
                  if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
                  if_pos (le_refl (y + h)), h1, if_pos rfl, Nat.sub_self, if_pos rfl]
                omega
              · have hsub1 : i - y ≠ 0 := by omega
                have hsub2 : ¬ i - y < h := by omega
                have hsub3 : i - y ≠ h := by omega
                have hsub4 : i - (y + h) ≠ 0 := by omega
                have hsub5 : i - (y + h) ≤ northCount w - (y + h) := by omega
                rw [if_pos (by omega : y + h ≤ i)] at h1
                rw [if_neg heq1, if_neg heq2, if_neg hlt1, if_neg heq1,
                  if_pos (by omega), if_neg hsub1, if_neg hsub2, if_neg hsub3,
                  if_pos (by omega), h1, if_neg heq2, if_neg hsub4, if_pos hsub5]
                have : y + h + (i - (y + h)) = i := by omega
                rw [this]; omega
    · -- altitude δ (start ++ seg) = altitude δ start
      have hsub := altitude_append_sub δ (a ++ [Step.east]) (Step.north :: b)
      have hsn : northCount (a ++ [Step.east]) = y := by
        simp [northCount_append, ha_n, northCount_cons_east, northCount_nil]
      rw [hsn, hseg_n] at hsub
      have hseg_ec : eastCount (Step.north :: b) = ∑ j ∈ Finset.Icc 1 h, δ (y + j) := by
        rw [← sum_eastAfter_eq_eastCount, hseg_n, Finset.sum_range_succ', hseg_e 0, if_pos rfl, add_zero]
        have hsum_eq : ∑ x ∈ Finset.range h, eastAfter (Step.north :: b) (x + 1) =
            (∑ j ∈ Finset.Icc 1 (h - 1), rowEAt r (y + j)) + rem := by
          cases h with
          | zero => omega
          | succ h' =>
            rw [Finset.sum_range_succ]
            have hlast : eastAfter (Step.north :: b) (h' + 1) = rem := by
              rw [hseg_e (h' + 1)]; simp
            rw [hlast]
            congr 1
            refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
            · intro x hx; simp only [Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega
            · intro x1 _ x2 _ heq; omega
            · intro j hj; simp only [Finset.mem_Icc] at hj
              exact ⟨j - 1, by simp only [Finset.mem_range]; omega, by omega⟩
            · intro x hx; simp only [Finset.mem_range] at hx
              rw [hseg_e (x + 1)]; simp [show x + 1 < h' + 1 by omega]
        rw [hsum_eq]; omega
      have hIcc : ∑ j ∈ Finset.Icc (y + 1) (y + h), (δ j : ℤ) =
          ∑ j ∈ Finset.Icc 1 h, (δ (y + j) : ℤ) := by
        refine Finset.sum_bij (fun j _ => j - y) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j1 h1 j2 h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨y + k, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro j hj; simp only [Finset.mem_Icc] at hj
          have : y + (j - y) = j := by omega
          rw [this]
      rw [hIcc, hseg_ec, natCast_sum_int] at hsub
      linarith
    · -- For 0 < i < seg.length: altitude ≠ altitude start
      intro i hi0 hilen
      have hsub := altitude_append_sub δ (a ++ [Step.east]) ((Step.north :: b).take i)
      have hsn : northCount (a ++ [Step.east]) = y := by
        simp [northCount_append, ha_n, northCount_cons_east, northCount_nil]
      rw [hsn] at hsub
      set seg := Step.north :: b
      set t := northCount (seg.take i)
      have ht1 : 1 ≤ t := by
        cases i with
        | zero => omega
        | succ i' => simp [t, seg, northCount_cons_north]
      have hth : t ≤ h := by
        have := northCount_take_le seg i; omega
      have he_le : eastCount (seg.take i) ≤ ∑ j ∈ Finset.Icc 1 t, eastAfter seg j := by
        rw [← sum_eastAfter_eq_eastCount (seg.take i)]
        have h0 : eastAfter (seg.take i) 0 = 0 := by
          cases i with
          | zero => omega
          | succ i' => simp [seg, eastAfter_cons_north]
        rw [Finset.sum_range_succ', h0, add_zero]
        have hbij : ∑ j ∈ Finset.Icc 1 t, eastAfter seg j =
            ∑ x ∈ Finset.range t, eastAfter seg (x + 1) := by
          refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
          · intro j1 h1 j2 h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
          · intro k hk; simp only [Finset.mem_range] at hk
            exact ⟨k + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
          · intro j hj; simp only [Finset.mem_Icc] at hj
            have : j - 1 + 1 = j := by omega
            rw [this]
        rw [hbij]
        refine Finset.sum_le_sum fun x _ => ?_
        have hsplit : seg = seg.take i ++ seg.drop i := (List.take_append_drop i seg).symm
        conv_rhs => rw [hsplit, eastAfter_append]
        omega
      have hstrict : eastCount (seg.take i) < ∑ j ∈ Finset.Icc 1 t, δ (y + j) := by
        by_cases htlt : t < h
        · have hsum_eq : ∑ j ∈ Finset.Icc 1 t, eastAfter seg j =
              ∑ j ∈ Finset.Icc 1 t, rowEAt r (y + j) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hjt⟩
            rw [hseg_e j, if_neg (by omega), if_pos (by omega)]
          have := hlt t ht1 htlt
          omega
        · have hteq : t = h := by omega
          -- Since i < seg.length and northCount (seg.take i) = h = northCount seg,
          -- seg.drop i is nonempty and has 0 north steps, hence ≥ 1 east step!
          have hdrop_len : 0 < (seg.drop i).length := by simp; omega
          have hdrop_n : northCount (seg.drop i) = 0 := by
            have : northCount seg = northCount (seg.take i) + northCount (seg.drop i) := by
              conv_lhs => rw [← List.take_append_drop i seg, northCount_append]
            omega
          have hdrop_e : 0 < eastCount (seg.drop i) := by
            have := northCount_add_eastCount (seg.drop i); omega
          have hseg_ec : eastCount seg = eastCount (seg.take i) + eastCount (seg.drop i) := by
            conv_lhs => rw [← List.take_append_drop i seg, eastCount_append]
          have hseg_ec' : eastCount seg = ∑ j ∈ Finset.Icc 1 h, δ (y + j) := by
            rw [← sum_eastAfter_eq_eastCount, hseg_n, Finset.sum_range_succ', hseg_e 0, if_pos rfl, add_zero]
            have hsum_eq : ∑ x ∈ Finset.range h, eastAfter seg (x + 1) =
                (∑ j ∈ Finset.Icc 1 (h - 1), rowEAt r (y + j)) + rem := by
              cases h with
              | zero => omega
              | succ h' =>
                rw [Finset.sum_range_succ]
                have hlast : eastAfter seg (h' + 1) = rem := by rw [hseg_e (h' + 1)]; simp
                rw [hlast]; congr 1
                refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
                · intro x hx; simp only [Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega
                · intro x1 _ x2 _ heq; omega
                · intro j hj; simp only [Finset.mem_Icc] at hj
                  exact ⟨j - 1, by simp only [Finset.mem_range]; omega, by omega⟩
                · intro x hx; simp only [Finset.mem_range] at hx
                  rw [hseg_e (x + 1)]; simp [show x + 1 < h' + 1 by omega]
            rw [hsum_eq]; omega
          rw [hteq]; omega
      have hIcc : ∑ j ∈ Finset.Icc (y + 1) (y + t), (δ j : ℤ) =
          ∑ j ∈ Finset.Icc 1 t, (δ (y + j) : ℤ) := by
        refine Finset.sum_bij (fun j _ => j - y) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j1 h1 j2 h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨y + k, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro j hj; simp only [Finset.mem_Icc] at hj
          have : y + (j - y) = j := by omega
          rw [this]
      rw [hIcc] at hsub
      intro heq_alt
      rw [heq_alt, sub_self] at hsub
      have hstr' : ((eastCount (seg.take i) : ℕ) : ℤ) < ((∑ j ∈ Finset.Icc 1 t, δ (y + j) : ℕ) : ℤ) := by
        exact_mod_cast hstrict
      rw [natCast_sum_int] at hstr'
      linarith

/-! ### Section 2: Bracket Vectors `BV w δ`, `BV ≃ RowE`, and `BVRot ↔ RowERot` -/

private def bvLen (w : List Step) : ℕ := eastCount w + northCount w + 1

private def xMin (w : List Step) (δ : ℕ → ℕ) (y : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc (y + 1) (northCount w), (eastAfter w i - δ i)

private def xMax (w : List Step) (δ : ℕ → ℕ) (y : ℕ) : ℕ :=
  eastCount w - ∑ i ∈ Finset.Icc (y + 1) (northCount w), δ i

private def posN (w : List Step) (δ : ℕ → ℕ) (y : ℕ) : ℕ :=
  xMax w δ y + y

private lemma sum_delta_le_eastCount {w : List Step} {δ : ℕ → ℕ}
    (hδ : IsIncrement w δ) (y : ℕ) :
    ∑ i ∈ Finset.Icc (y + 1) (northCount w), δ i ≤ eastCount w := by
  calc ∑ i ∈ Finset.Icc (y + 1) (northCount w), δ i
      ≤ ∑ i ∈ Finset.Icc (y + 1) (northCount w), eastAfter w i :=
        Finset.sum_le_sum fun i hi => hδ i (by simp only [Finset.mem_Icc] at hi; omega)
          (Finset.mem_Icc.mp hi).2
    _ ≤ ∑ i ∈ Finset.range (northCount w + 1), eastAfter w i :=
        Finset.sum_le_sum_of_subset (by intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega)
    _ = eastCount w := sum_eastAfter_eq_eastCount w

private lemma xMax_sub_xMin {w : List Step} {δ : ℕ → ℕ}
    (hδ : IsIncrement w δ) {y : ℕ} (hy : y ≤ northCount w) :
    xMin w δ y ≤ xMax w δ y ∧
      xMax w δ y - xMin w δ y = ∑ i ∈ Finset.range (y + 1), eastAfter w i := by
  have h1 : ∑ i ∈ Finset.Icc (y + 1) (northCount w), (eastAfter w i - δ i) +
      ∑ i ∈ Finset.Icc (y + 1) (northCount w), δ i =
      ∑ i ∈ Finset.Icc (y + 1) (northCount w), eastAfter w i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hδ i (by simp only [Finset.mem_Icc] at hi; omega) (Finset.mem_Icc.mp hi).2
    omega
  have h2 : ∑ i ∈ Finset.range (y + 1), eastAfter w i +
      ∑ i ∈ Finset.Icc (y + 1) (northCount w), eastAfter w i = eastCount w := by
    rw [← sum_eastAfter_eq_eastCount w, ← Finset.sum_union]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
    · rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  unfold xMin xMax
  omega

private lemma xMin_antitone (w : List Step) (δ : ℕ → ℕ) {y1 y2 : ℕ} (h : y1 ≤ y2) :
    xMin w δ y2 ≤ xMin w δ y1 :=
  Finset.sum_le_sum_of_subset (by intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega)

private lemma xMax_mono (w : List Step) (δ : ℕ → ℕ) {y1 y2 : ℕ} (h : y1 ≤ y2) :
    xMax w δ y1 ≤ xMax w δ y2 := by
  unfold xMax
  have : ∑ i ∈ Finset.Icc (y2 + 1) (northCount w), δ i ≤
      ∑ i ∈ Finset.Icc (y1 + 1) (northCount w), δ i :=
    Finset.sum_le_sum_of_subset (by intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega)
  omega

private lemma xMax_top (w : List Step) (δ : ℕ → ℕ) : xMax w δ (northCount w) = eastCount w := by
  unfold xMax
  have : Finset.Icc (northCount w + 1) (northCount w) = ∅ := by ext i; simp
  rw [this]; simp

private lemma xMin_top (w : List Step) (δ : ℕ → ℕ) : xMin w δ (northCount w) = 0 := by
  unfold xMin
  have : Finset.Icc (northCount w + 1) (northCount w) = ∅ := by ext i; simp
  rw [this]; simp

private lemma xMax_step {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {y1 y2 : ℕ} (h1 : y1 ≤ y2) (h2 : y2 ≤ northCount w) :
    xMax w δ y2 - xMax w δ y1 = ∑ i ∈ Finset.Icc (y1 + 1) y2, δ i := by
  have hle1 := sum_delta_le_eastCount hδ y1
  have hle2 := sum_delta_le_eastCount hδ y2
  have hsplit : Finset.Icc (y1 + 1) (northCount w) =
      Finset.Icc (y1 + 1) y2 ∪ Finset.Icc (y2 + 1) (northCount w) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (y1 + 1) y2) (Finset.Icc (y2 + 1) (northCount w)) := by
    rw [Finset.disjoint_left]; intro i a b; simp only [Finset.mem_Icc] at a b; omega
  unfold xMax
  rw [hsplit, Finset.sum_union hdisj] at hle1 ⊢
  omega

private lemma posN_strictMono (w : List Step) (δ : ℕ → ℕ) {y1 y2 : ℕ} (h : y1 < y2) :
    posN w δ y1 < posN w δ y2 := by
  unfold posN
  have := xMax_mono w δ (Nat.le_of_lt h)
  omega

private lemma posN_le_iff (w : List Step) (δ : ℕ → ℕ) {y1 y2 : ℕ} :
    posN w δ y1 ≤ posN w δ y2 ↔ y1 ≤ y2 := by
  constructor
  · intro h; by_contra hlt; have := posN_strictMono w δ (by omega : y2 < y1); omega
  · intro h; by_cases heq : y1 = y2
    · rw [heq]
    · exact Nat.le_of_lt (posN_strictMono w δ (by omega))

private lemma posN_lt_bvLen (w : List Step) (δ : ℕ → ℕ) {y : ℕ} (hy : y ≤ northCount w) :
    posN w δ y < bvLen w := by
  unfold posN bvLen xMax; omega

private lemma posN_top (w : List Step) (δ : ℕ → ℕ) :
    posN w δ (northCount w) = eastCount w + northCount w := by
  unfold posN; rw [xMax_top]

private def isFixed (w : List Step) (δ : ℕ → ℕ) (k : ℕ) : Bool :=
  decide (∃ y : Fin (northCount w + 1), posN w δ y.val = k)

private lemma isFixed_true_iff (w : List Step) (δ : ℕ → ℕ) (k : ℕ) :
    isFixed w δ k = true ↔ ∃ y ≤ northCount w, posN w δ y = k := by
  simp only [isFixed, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y.val, Nat.le_of_lt_succ y.isLt, hy⟩
  · rintro ⟨y, hy, h⟩; exact ⟨⟨y, Nat.lt_succ_of_le hy⟩, h⟩

private lemma isFixed_posN (w : List Step) (δ : ℕ → ℕ) {y : ℕ} (hy : y ≤ northCount w) :
    isFixed w δ (posN w δ y) = true :=
  (isFixed_true_iff w δ _).mpr ⟨y, hy, rfl⟩

private def colOf (w : List Step) (δ : ℕ → ℕ) (k : ℕ) : ℕ :=
  k + 1 - ((Finset.range (northCount w + 1)).filter (fun y => posN w δ y ≤ k)).card

private def colToIdx (w : List Step) (δ : ℕ → ℕ) (r : ℕ) : ℕ :=
  (r - 1) + ((Finset.range (northCount w + 1)).filter (fun y => xMax w δ y < r)).card

private lemma filter_xMax_lt_card (w : List Step) (δ : ℕ → ℕ) (r : ℕ) :
    ∀ y ≤ northCount w,
      (xMax w δ y < r ↔ y < ((Finset.range (northCount w + 1)).filter (fun z => xMax w δ z < r)).card) := by
  set S := (Finset.range (northCount w + 1)).filter (fun z => xMax w δ z < r)
  have hdown : ∀ a b, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨by omega, lt_of_le_of_lt (xMax_mono w δ hab) hb.2⟩
  have hS_eq : S = Finset.range S.card := by
    by_contra hne
    have hsub : ∃ m, m < S.card ∧ m ∉ S := by
      by_contra hall; push Not at hall
      have h1 : Finset.range S.card ⊆ S := fun m hm => hall m (Finset.mem_range.mp hm)
      exact hne (Finset.eq_of_subset_of_card_le h1 (by simp)).symm
    obtain ⟨m, hm1, hm2⟩ := hsub
    have hsub2 : S ⊆ Finset.range m := by
      intro x hx
      rw [Finset.mem_range]
      by_contra hge
      exact hm2 (hdown m x (by omega) hx)
    have := Finset.card_le_card hsub2
    simp at this; omega
  intro y hy
  have : y ∈ S ↔ y ∈ Finset.range S.card := by conv_lhs => rw [hS_eq]
  simpa [S, Nat.lt_succ_of_le hy] using this

private lemma colToIdx_spec (w : List Step) (δ : ℕ → ℕ) {r : ℕ}
    (hr1 : 1 ≤ r) (hrE : r ≤ eastCount w) :
    colToIdx w δ r < bvLen w ∧
    isFixed w δ (colToIdx w δ r) = false ∧
    colOf w δ (colToIdx w δ r) = r ∧
    (∀ y ≤ northCount w, colToIdx w δ r < posN w δ y ↔ r ≤ xMax w δ y) := by
  set c := ((Finset.range (northCount w + 1)).filter (fun z => xMax w δ z < r)).card
  have hc_le : c ≤ northCount w := by
    by_contra hgt
    have hlt : northCount w < c := by omega
    have := (filter_xMax_lt_card w δ r (northCount w) (le_refl _)).mpr hlt
    rw [xMax_top] at this; omega
  have hlt_iff : ∀ y ≤ northCount w, colToIdx w δ r < posN w δ y ↔ r ≤ xMax w δ y := by
    intro y hy
    have h1 := filter_xMax_lt_card w δ r y hy
    unfold colToIdx posN
    change r - 1 + c < xMax w δ y + y ↔ r ≤ xMax w δ y
    by_cases hxr : xMax w δ y < r
    · have hyc : y < c := h1.mp hxr
      constructor <;> intro h <;> omega
    · have hcy : c ≤ y := by
        by_contra hlt; exact hxr (h1.mpr (by omega))
      constructor <;> intro h <;> omega
  have hgt_iff : ∀ y ≤ northCount w, posN w δ y ≤ colToIdx w δ r ↔ xMax w δ y < r := by
    intro y hy
    have := hlt_iff y hy
    omega
  have hnotfix : isFixed w δ (colToIdx w δ r) = false := by
    rw [Bool.eq_false_iff]; intro hf
    obtain ⟨y, hy, heq⟩ := (isFixed_true_iff w δ _).mp hf
    have h1 := (hgt_iff y hy).mp (le_of_eq heq)
    have h2 : y < c := (filter_xMax_lt_card w δ r y hy).mp h1
    unfold colToIdx posN at heq
    change xMax w δ y + y = r - 1 + c at heq
    omega
  have hfilt : (Finset.range (northCount w + 1)).filter (fun y => posN w δ y ≤ colToIdx w δ r) =
      (Finset.range (northCount w + 1)).filter (fun y => xMax w δ y < r) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hy, h⟩; exact ⟨hy, (hgt_iff y (by omega)).mp h⟩
    · rintro ⟨hy, h⟩; exact ⟨hy, (hgt_iff y (by omega)).mpr h⟩
  have hcol : colOf w δ (colToIdx w δ r) = r := by
    unfold colOf; rw [hfilt]
    unfold colToIdx; change r - 1 + c + 1 - c = r; omega
  have hlt : colToIdx w δ r < bvLen w := by
    have := (hlt_iff (northCount w) (le_refl _)).mpr (by rw [xMax_top]; exact hrE)
    have := posN_lt_bvLen w δ (le_refl (northCount w))
    omega
  exact ⟨hlt, hnotfix, hcol, hlt_iff⟩

private lemma colToIdx_strictMono (w : List Step) (δ : ℕ → ℕ) {r1 r2 : ℕ}
    (hr1 : 1 ≤ r1) (h : r1 < r2) :
    colToIdx w δ r1 < colToIdx w δ r2 := by
  unfold colToIdx
  have hsub : (Finset.range (northCount w + 1)).filter (fun y => xMax w δ y < r1) ⊆
      (Finset.range (northCount w + 1)).filter (fun y => xMax w δ y < r2) := by
    intro y hy; simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
    exact ⟨hy.1, lt_trans hy.2 h⟩
  have := Finset.card_le_card hsub
  omega

private lemma colOf_movable_spec (w : List Step) (δ : ℕ → ℕ) {k : ℕ}
    (hk : k < bvLen w) (hm : isFixed w δ k = false) :
    1 ≤ colOf w δ k ∧ colOf w δ k ≤ eastCount w ∧ colToIdx w δ (colOf w δ k) = k := by
  set S := (Finset.range (northCount w + 1)).filter (fun y => posN w δ y ≤ k)
  have hdown : ∀ a b, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨by omega, le_trans ((posN_le_iff w δ).mpr hab) hb.2⟩
  have hS_eq : S = Finset.range S.card := by
    by_contra hne
    have hsub : ∃ m, m < S.card ∧ m ∉ S := by
      by_contra hall; push Not at hall
      have h1 : Finset.range S.card ⊆ S := fun m hm => hall m (Finset.mem_range.mp hm)
      exact hne (Finset.eq_of_subset_of_card_le h1 (by simp)).symm
    obtain ⟨m, hm1, hm2⟩ := hsub
    have hsub2 : S ⊆ Finset.range m := by
      intro x hx; rw [Finset.mem_range]; by_contra hge
      exact hm2 (hdown m x (by omega) hx)
    have := Finset.card_le_card hsub2; simp at this; omega
  have hcard_le : S.card ≤ northCount w := by
    by_contra hgt
    have hmem : northCount w ∈ S := by rw [hS_eq, Finset.mem_range]; omega
    have hle : posN w δ (northCount w) ≤ k := (Finset.mem_filter.mp hmem).2
    rw [posN_top] at hle
    have hlt_top : k < eastCount w + northCount w := by
      by_contra hge
      have heq : k = posN w δ (northCount w) := by rw [posN_top]; unfold bvLen at hk; omega
      have := isFixed_posN w δ (le_refl (northCount w))
      rw [← heq, hm] at this; simp at this
    omega
  have hcard_le_k : S.card ≤ k := by
    cases hc : S.card with
    | zero => omega
    | succ c' =>
      have hmem : c' ∈ S := by rw [hS_eq, Finset.mem_range]; omega
      have hle : posN w δ c' ≤ k := (Finset.mem_filter.mp hmem).2
      have hne : posN w δ c' ≠ k := by
        intro heq
        have := isFixed_posN w δ (show c' ≤ northCount w by omega)
        rw [heq, hm] at this; simp at this
      unfold posN at hle hne; omega
  set r := colOf w δ k
  have hr_eq : r = k + 1 - S.card := rfl
  have hr1 : 1 ≤ r := by omega
  have hrE : r ≤ eastCount w := by
    have hnot : S.card ∉ S := by rw [hS_eq]; simp
    have hlt : k < posN w δ S.card := by
      by_contra hle; push Not at hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
    unfold posN at hlt
    have := xMax_mono w δ hcard_le
    rw [xMax_top] at this; omega
  -- Show xMax y < r ↔ y < S.card for y ≤ northCount w
  have hfilt : (Finset.range (northCount w + 1)).filter (fun y => xMax w δ y < r) = S := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hy, hxr⟩
      by_contra hnot
      have hyge : S.card ≤ y := by
        rw [hS_eq, Finset.mem_range] at hnot; omega
      have h1 : k < posN w δ y := by
        by_contra hle; push Not at hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy, hle⟩)
      unfold posN at h1
      -- Wait: if y ≥ S.card, could xMax y < r = k + 1 - S.card?
      -- Check: k < xMax y + y. That alone doesn't contradict xMax y < k + 1 - S.card if y > S.card!
      -- Instead compare at y = S.card! Since xMax is mono, xMax S.card ≤ xMax y < r = k + 1 - S.card,
      -- so xMax S.card + S.card ≤ k, i.e. posN S.card ≤ k, contradicting S.card ∉ S!
      have hx_sc : xMax w δ S.card < r := lt_of_le_of_lt (xMax_mono w δ hyge) hxr
      have hpos_sc : posN w δ S.card ≤ k := by unfold posN; omega
      have hmem_sc : S.card ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpos_sc⟩
      have hsc_lt : S.card < S.card := Finset.mem_range.mp (Eq.mp (congrArg (S.card ∈ ·) hS_eq) hmem_sc)
      omega
    · intro hyS
      have hy : y < northCount w + 1 := (Finset.mem_range.mp (Finset.mem_filter.mp hyS).1)
      have hpos : posN w δ y ≤ k := (Finset.mem_filter.mp hyS).2
      have hne : posN w δ y ≠ k := by
        intro heq; have := isFixed_posN w δ (by omega : y ≤ northCount w)
        rw [heq, hm] at this; simp at this
      have hy_lt : y < S.card := Finset.mem_range.mp (Eq.mp (congrArg (y ∈ ·) hS_eq) hyS)
      have hc'_mem : S.card - 1 ∈ S :=
        Eq.mpr (congrArg (S.card - 1 ∈ ·) hS_eq) (Finset.mem_range.mpr (by omega))
      have hc'_pos : posN w δ (S.card - 1) ≤ k := (Finset.mem_filter.mp hc'_mem).2
      have hc'_ne : posN w δ (S.card - 1) ≠ k := by
        intro heq; have := isFixed_posN w δ (by omega : S.card - 1 ≤ northCount w)
        rw [heq, hm] at this; simp at this
      have hx_le : xMax w δ y ≤ xMax w δ (S.card - 1) := xMax_mono w δ (by omega)
      unfold posN at hc'_pos hc'_ne
      exact ⟨hy, by omega⟩
  refine ⟨hr1, hrE, ?_⟩
  unfold colToIdx
  rw [hfilt]; omega

private def bMin (w : List Step) (δ : ℕ → ℕ) (k : ℕ) : ℕ :=
  if h : ∃ y ≤ northCount w, posN w δ y = k then
    Nat.find h
  else
    let r := colOf w δ k
    if h2 : ∃ y ≤ northCount w, xMin w δ y < r ∧ r ≤ xMax w δ y then
      Nat.find h2
    else northCount w

private lemma bMin_posN (w : List Step) (δ : ℕ → ℕ) {y : ℕ} (hy : y ≤ northCount w) :
    bMin w δ (posN w δ y) = y := by
  unfold bMin
  have hex : ∃ z ≤ northCount w, posN w δ z = posN w δ y := ⟨y, hy, rfl⟩
  rw [dif_pos hex]
  have hspec := Nat.find_spec hex
  have hle := (posN_le_iff w δ).mp (le_of_eq hspec.2)
  have hge := (posN_le_iff w δ).mp (le_of_eq hspec.2.symm)
  omega

private lemma bMin_movable_le_iff (w : List Step) (δ : ℕ → ℕ) {k : ℕ}
    (hk : k < bvLen w) (hm : isFixed w δ k = false) {y : ℕ} (hy : y ≤ northCount w) :
    bMin w δ k ≤ y ↔ xMin w δ y < colOf w δ k ∧ colOf w δ k ≤ xMax w δ y := by
  obtain ⟨hr1, hrE, _⟩ := colOf_movable_spec w δ hk hm
  have hnotfix : ¬ ∃ z ≤ northCount w, posN w δ z = k := by
    intro h; have := (isFixed_true_iff w δ k).mpr h; rw [hm] at this; simp at this
  have hex : ∃ z ≤ northCount w, xMin w δ z < colOf w δ k ∧ colOf w δ k ≤ xMax w δ z :=
    ⟨northCount w, le_refl _, by rw [xMin_top]; omega, by rw [xMax_top]; exact hrE⟩
  unfold bMin
  rw [dif_neg hnotfix, dif_pos hex]
  constructor
  · intro hle
    have hs := Nat.find_spec hex
    exact ⟨lt_of_le_of_lt (xMin_antitone w δ hle) hs.2.1, le_trans hs.2.2 (xMax_mono w δ hle)⟩
  · rintro ⟨h1, h2⟩
    exact Nat.find_min' hex ⟨hy, h1, h2⟩

private lemma bMin_le_northCount (w : List Step) (δ : ℕ → ℕ) {k : ℕ} (hk : k < bvLen w) :
    bMin w δ k ≤ northCount w := by
  by_cases hf : isFixed w δ k = true
  · obtain ⟨y, hy, rfl⟩ := (isFixed_true_iff w δ k).mp hf
    rw [bMin_posN w δ hy]; exact hy
  · have hm : isFixed w δ k = false := by cases h : isFixed w δ k <;> simp_all
    rw [bMin_movable_le_iff w δ hk hm (le_refl _), xMin_top, xMax_top]
    obtain ⟨hr1, hrE, _⟩ := colOf_movable_spec w δ hk hm
    omega

/-- Valid bracket vectors for `(w, δ)`. -/
private structure BV (w : List Step) (δ : ℕ → ℕ) where
  val : Fin (bvLen w) → ℕ
  fixed : ∀ (y : ℕ) (hy : y ≤ northCount w), val ⟨posN w δ y, posN_lt_bvLen w δ hy⟩ = y
  lower : ∀ i : Fin (bvLen w), bMin w δ i.val ≤ val i
  upper : ∀ i : Fin (bvLen w), val i ≤ northCount w
  nest : ∀ i j : Fin (bvLen w), i.val < j.val → j.val < posN w δ (val i) → val j ≤ val i

private lemma BV.ext_iff {w : List Step} {δ : ℕ → ℕ} {a b : BV w δ} : a = b ↔ a.val = b.val := by
  cases a; cases b; simp

private instance {w : List Step} {δ : ℕ → ℕ} : DecidableEq (BV w δ) :=
  fun a b => decidable_of_iff (a.val = b.val) BV.ext_iff.symm

private lemma BV.lt_posN_of_movable {w : List Step} {δ : ℕ → ℕ} (b : BV w δ)
    {i : Fin (bvLen w)} (hm : isFixed w δ i.val = false) :
    i.val < posN w δ (b.val i) := by
  obtain ⟨hr1, hrE, hci⟩ := colOf_movable_spec w δ i.isLt hm
  have hbm : bMin w δ i.val ≤ b.val i := b.lower i
  have hxm := ((bMin_movable_le_iff w δ i.isLt hm (b.upper i)).mp hbm).2
  have hspec := (colToIdx_spec w δ hr1 hrE).2.2.2 (b.val i) (b.upper i)
  rw [hci] at hspec
  exact hspec.mpr hxm

private lemma BV.le_posN {w : List Step} {δ : ℕ → ℕ} (b : BV w δ) (i : Fin (bvLen w)) :
    i.val ≤ posN w δ (b.val i) := by
  by_cases hf : isFixed w δ i.val = true
  · obtain ⟨y, hy, heq⟩ := (isFixed_true_iff w δ i.val).mp hf
    have : b.val i = y := by
      have := b.fixed y hy
      convert this using 2; exact Fin.ext heq.symm
    rw [this, heq]
  · have hm : isFixed w δ i.val = false := by cases h : isFixed w δ i.val <;> simp_all
    exact Nat.le_of_lt (b.lt_posN_of_movable hm)

/-- Component-wise minimum of two valid bracket vectors is valid. -/
private def bvMin {w : List Step} {δ : ℕ → ℕ} (a b : BV w δ) : BV w δ where
  val i := min (a.val i) (b.val i)
  fixed y hy := by rw [a.fixed y hy, b.fixed y hy, min_self]
  lower i := le_min (a.lower i) (b.lower i)
  upper i := le_trans (min_le_left _ _) (a.upper i)
  nest i j hij hj := by
    rcases le_total (a.val i) (b.val i) with h | h
    · rw [min_eq_left h] at hj ⊢
      exact le_trans (min_le_left _ _) (a.nest i j hij hj)
    · rw [min_eq_right h] at hj ⊢
      exact le_trans (min_le_right _ _) (b.nest i j hij hj)

/-- Top bracket vector: all movable entries set to `northCount w`. -/
private def bvTop (w : List Step) (δ : ℕ → ℕ) : BV w δ where
  val i := if h : ∃ y ≤ northCount w, posN w δ y = i.val then Nat.find h else northCount w
  fixed y hy := by
    have hex : ∃ z ≤ northCount w, posN w δ z = posN w δ y := ⟨y, hy, rfl⟩
    rw [dif_pos hex]
    have hs := Nat.find_spec hex
    have h1 := (posN_le_iff w δ).mp (le_of_eq hs.2)
    have h2 := (posN_le_iff w δ).mp (le_of_eq hs.2.symm)
    omega
  lower i := by
    by_cases hex : ∃ y ≤ northCount w, posN w δ y = i.val
    · rw [dif_pos hex]
      have hs := Nat.find_spec hex
      have := bMin_posN w δ hs.1
      rw [hs.2] at this; rw [this]
    · rw [dif_neg hex]; exact bMin_le_northCount w δ i.isLt
  upper i := by
    by_cases hex : ∃ y ≤ northCount w, posN w δ y = i.val
    · rw [dif_pos hex]; exact (Nat.find_spec hex).1
    · rw [dif_neg hex]
  nest i j hij hj := by
    by_cases hex : ∃ y ≤ northCount w, posN w δ y = i.val
    · rw [dif_pos hex] at hj ⊢
      have hs := Nat.find_spec hex
      rw [hs.2] at hj; omega
    · rw [dif_neg hex]
      by_cases hexj : ∃ y ≤ northCount w, posN w δ y = j.val
      · rw [dif_pos hexj]; exact (Nat.find_spec hexj).1
      · rw [dif_neg hexj]

private def movableIndices (w : List Step) (δ : ℕ → ℕ) : Finset (Fin (bvLen w)) :=
  Finset.univ.filter fun i => isFixed w δ i.val = false

private lemma card_movableIndices (w : List Step) (δ : ℕ → ℕ) :
    (movableIndices w δ).card = eastCount w := by
  have hbij : (movableIndices w δ).card = (Finset.Icc 1 (eastCount w)).card := by
    refine Finset.card_bij (fun i _ => colOf w δ i.val) ?_ ?_ ?_
    · intro i hi
      simp only [movableIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨h1, h2, _⟩ := colOf_movable_spec w δ i.isLt hi
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    · intro i1 h1 i2 h2 heq
      simp only [movableIndices, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have c1 := (colOf_movable_spec w δ i1.isLt h1).2.2
      have c2 := (colOf_movable_spec w δ i2.isLt h2).2.2
      apply Fin.ext; rw [← c1, ← c2, heq]
    · intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrE⟩
      obtain ⟨hlt, hnf, hcol, _⟩ := colToIdx_spec w δ hr1 hrE
      exact ⟨⟨colToIdx w δ r, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnf⟩, hcol⟩
  rw [hbij]; simp

private lemma card_movable_bMin_le {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {y : ℕ} (hy : y ≤ northCount w) :
    ((movableIndices w δ).filter (fun i => bMin w δ i.val ≤ y)).card =
      ∑ i ∈ Finset.range (y + 1), eastAfter w i := by
  have hbij : ((movableIndices w δ).filter (fun i => bMin w δ i.val ≤ y)).card =
      (Finset.Icc (xMin w δ y + 1) (xMax w δ y)).card := by
    refine Finset.card_bij (fun i _ => colOf w δ i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, movableIndices, Finset.mem_univ, true_and] at hi
      have h := (bMin_movable_le_iff w δ i.isLt hi.1 hy).mp hi.2
      exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
    · intro i1 h1 i2 h2 heq
      simp only [Finset.mem_filter, movableIndices, Finset.mem_univ, true_and] at h1 h2
      have c1 := (colOf_movable_spec w δ i1.isLt h1.1).2.2
      have c2 := (colOf_movable_spec w δ i2.isLt h2.1).2.2
      apply Fin.ext; rw [← c1, ← c2, heq]
    · intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
      have hxm := xMax_mono w δ hy
      rw [xMax_top] at hxm
      obtain ⟨hlt, hnf, hcol, _⟩ := colToIdx_spec w δ (r := r) (by omega) (by omega)
      refine ⟨⟨colToIdx w δ r, hlt⟩, ?_, hcol⟩
      simp only [Finset.mem_filter, movableIndices, Finset.mem_univ, true_and]
      refine ⟨hnf, (bMin_movable_le_iff w δ hlt hnf hy).mpr ?_⟩
      rw [hcol]; exact ⟨by omega, hr2⟩
  rw [hbij, Nat.card_Icc]
  have ⟨h1, h2⟩ := xMax_sub_xMin hδ hy
  omega

private def bvToRowE {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ) (b : BV w δ) : RowE w where
  e y := ((movableIndices w δ).filter (fun i => b.val i = y.val)).card
  sum_eq := by
    rw [← card_movableIndices w δ]
    have hpart : (movableIndices w δ) =
        Finset.univ.biUnion (fun y : Fin (northCount w + 1) =>
          (movableIndices w δ).filter (fun i => b.val i = y.val)) := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hi; exact ⟨⟨b.val i, Nat.lt_succ_of_le (b.upper i)⟩, hi, rfl⟩
      · rintro ⟨_, hi, _⟩; exact hi
    conv_rhs => rw [hpart]
    rw [Finset.card_biUnion]
    intro y1 _ y2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (Fin.ext (h1.2.symm.trans h2.2))
  prefix_le y := by
    have hsum : ∑ i ∈ Finset.range (y.val + 1),
        (if h : i < northCount w + 1 then
          ((movableIndices w δ).filter (fun k => b.val k = i)).card else 0) =
        ((movableIndices w δ).filter (fun k => b.val k ≤ y.val)).card := by
      have hpart : (movableIndices w δ).filter (fun k => b.val k ≤ y.val) =
          (Finset.range (y.val + 1)).biUnion (fun i =>
            (movableIndices w δ).filter (fun k => b.val k = i)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro ⟨hk, hle⟩; exact ⟨b.val k, by omega, hk, rfl⟩
        · rintro ⟨i, hi, hk, heq⟩; exact ⟨hk, by omega⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < northCount w + 1 := by
          simp only [Finset.mem_range] at hi; omega
        simp [hi']
      · intro i1 _ i2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    rw [hsum, ← card_movable_bMin_le hδ (Nat.le_of_lt_succ y.isLt)]
    apply Finset.card_le_card
    intro k hk
    simp only [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, le_trans (b.lower k) hk.2⟩

/-- Take the `c` largest elements of a finset `S : Finset (Fin K)`. -/
private def takeLargest {K : ℕ} (S : Finset (Fin K)) (c : ℕ) : Finset (Fin K) :=
  ((S.sort (· ≥ ·)).take c).toFinset

private lemma takeLargest_subset {K : ℕ} (S : Finset (Fin K)) (c : ℕ) :
    takeLargest S c ⊆ S := by
  intro x hx
  unfold takeLargest at hx
  rw [List.mem_toFinset] at hx
  have := List.mem_of_mem_take hx
  exact (Finset.mem_sort (r := (· ≥ ·))).mp this

private lemma takeLargest_card {K : ℕ} (S : Finset (Fin K)) {c : ℕ} (hc : c ≤ S.card) :
    (takeLargest S c).card = c := by
  unfold takeLargest
  have hnd : ((S.sort (· ≥ ·)).take c).Nodup := (S.sort_nodup (· ≥ ·)).take
  rw [List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_sort, Nat.min_eq_left hc]

private lemma takeLargest_gt {K : ℕ} (S : Finset (Fin K)) (c : ℕ)
    {x y : Fin K} (hx : x ∈ S) (hy : y ∈ takeLargest S c) (hxy : y < x) :
    x ∈ takeLargest S c := by
  unfold takeLargest at hy ⊢
  rw [List.mem_toFinset] at hy ⊢
  set L := S.sort (· ≥ ·)
  have hsorted : L.Pairwise (· ≥ ·) := S.pairwise_sort (· ≥ ·)
  have hxL : x ∈ L := (Finset.mem_sort (r := (· ≥ ·))).mpr hx
  obtain ⟨ix, hix_lt, hix_eq⟩ := List.getElem_of_mem hxL
  obtain ⟨iy, hiy_lt, hiy_eq⟩ := List.getElem_of_mem hy
  have hiy_L : iy < L.length := lt_of_lt_of_le hiy_lt (by simp)
  have hiy_c : iy < c := lt_of_lt_of_le hiy_lt (by simp)
  have hiy_eq' : L[iy]'hiy_L = y := by simpa using hiy_eq
  have hix_lt_iy : ix < iy := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
    · rw [hix_eq] at hiy_eq'; exact ne_of_lt hxy hiy_eq'.symm
    · have := List.pairwise_iff_getElem.mp hsorted iy ix hiy_L hix_lt hlt
      rw [hix_eq, hiy_eq'] at this
      exact not_lt_of_ge this hxy
  have hix_take : ix < (L.take c).length := by simp; omega
  have hmem : (L.take c)[ix]'hix_take ∈ L.take c := List.getElem_mem hix_take
  simpa [hix_eq] using hmem

/-- Greedy bottom-to-top construction of a bracket vector from `r : RowE w`. -/
private def greedyFill {w : List Step} (δ : ℕ → ℕ) (r : RowE w) :
    ℕ → Finset (Fin (bvLen w)) × (Fin (bvLen w) → ℕ)
  | 0 =>
    let B0 := (movableIndices w δ).filter (fun i => bMin w δ i.val ≤ 0)
    let C0 := takeLargest B0 (rowEAt r 0)
    (C0, fun i => if i ∈ C0 then 0 else (bvTop w δ).val i)
  | y + 1 =>
    let prev := greedyFill δ r y
    let By := ((movableIndices w δ).filter (fun i => bMin w δ i.val ≤ y + 1)) \ prev.1
    let Cy := takeLargest By (rowEAt r (y + 1))
    (prev.1 ∪ Cy, fun i => if i ∈ Cy then y + 1 else prev.2 i)

private lemma greedyFill_inv {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ) (r : RowE w) :
    ∀ y ≤ northCount w,
      let (A, v) := greedyFill δ r y
      A ⊆ (movableIndices w δ).filter (fun i => bMin w δ i.val ≤ y) ∧
      A.card = ∑ i ∈ Finset.range (y + 1), rowEAt r i ∧
      (∀ i ∈ A, bMin w δ i.val ≤ v i ∧ v i ≤ y) ∧
      (∀ i ∉ A, v i = (bvTop w δ).val i) ∧
      (∀ z ≤ y, ((movableIndices w δ).filter (fun i => i ∈ A ∧ v i = z)).card = rowEAt r z) ∧
      (∀ i ∈ A, ∀ j : Fin (bvLen w), i.val < j.val → j.val < posN w δ (v i) →
        (j ∈ A → v j ≤ v i) ∧ (isFixed w δ j.val = false → j ∈ A)) := by
  intro y
  induction y with
  | zero =>
    intro hy0
    dsimp only [greedyFill]
    set B0 := (movableIndices w δ).filter (fun i => bMin w δ i.val ≤ 0)
    set C0 := takeLargest B0 (rowEAt r 0)
    have hB0_card : B0.card = eastAfter w 0 := by
      have := card_movable_bMin_le hδ (Nat.zero_le (northCount w))
      simpa [B0] using this
    have hc0_le : rowEAt r 0 ≤ B0.card := by
      rw [hB0_card]
      have := r.prefix_le ⟨0, Nat.zero_lt_succ _⟩
      simpa [rowEAt] using this
    have hC0_sub : C0 ⊆ B0 := takeLargest_subset B0 _
    have hC0_card : C0.card = rowEAt r 0 := takeLargest_card B0 hc0_le
    refine ⟨hC0_sub, by simpa using hC0_card, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hbi := (Finset.mem_filter.mp (hC0_sub hi)).2
      simp [hi, hbi]
    · intro i hi; simp [hi]
    · intro z hz
      have hz0 : z = 0 := by omega
      subst hz0
      have heq : (movableIndices w δ).filter (fun i => i ∈ C0 ∧ (if i ∈ C0 then 0 else (bvTop w δ).val i) = 0) = C0 := by
        ext i; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨_, hi, _⟩; exact hi
        · intro hi; exact ⟨(Finset.mem_filter.mp (hC0_sub hi)).1, hi, by simp [hi]⟩
      rw [heq, hC0_card]
    · intro i hi j hij hj
      simp only [if_pos hi] at hj ⊢
      refine ⟨fun hjA => by simp [hjA], fun hjm => ?_⟩
      -- j is movable, i < j < posN 0, and i ∈ C0 ⊆ B0.
      -- Since i ∈ B0, xMin 0 < colOf i < colOf j ≤ xMax 0, so j ∈ B0!
      have hiB := hC0_sub hi
      simp only [B0, Finset.mem_filter, movableIndices, Finset.mem_univ, true_and] at hiB
      obtain ⟨hri1, hriE, hci⟩ := colOf_movable_spec w δ i.isLt hiB.1
      obtain ⟨hrj1, hrjE, hcj⟩ := colOf_movable_spec w δ j.isLt hjm
      have hcol_lt : colOf w δ i.val < colOf w δ j.val := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
        · have : i.val = j.val := by rw [← hci, ← hcj, heq]
          omega
        · have := colToIdx_strictMono w δ hrj1 hlt
          rw [hci, hcj] at this; omega
      have hxm_i : xMin w δ 0 < colOf w δ i.val :=
        ((bMin_movable_le_iff w δ i.isLt hiB.1 (Nat.zero_le _)).mp hiB.2).1
      have hxm_j : colOf w δ j.val ≤ xMax w δ 0 := by
        have := (colToIdx_spec w δ hrj1 hrjE).2.2.2 0 (Nat.zero_le _)
        rw [hcj] at this; exact this.mp hj
      have hjB : j ∈ B0 := by
        simp only [B0, Finset.mem_filter, movableIndices, Finset.mem_univ, true_and]
        exact ⟨hjm, (bMin_movable_le_iff w δ j.isLt hjm (Nat.zero_le _)).mpr ⟨by omega, hxm_j⟩⟩
      exact takeLargest_gt B0 (rowEAt r 0) hjB hi hij
  | succ y ih =>
    intro hy1
    obtain ⟨hA_sub, hA_card, hA_bounds, hA_out, hA_cnt, hA_nest⟩ := ih (by omega)
    dsimp only [greedyFill]
    set A := (greedyFill δ r y).1
    set v := (greedyFill δ r y).2
    set Ball := (movableIndices w δ).filter (fun i => bMin w δ i.val ≤ y + 1)
    set By := Ball \ A
    set Cy := takeLargest By (rowEAt r (y + 1))
    have hA_sub_Ball : A ⊆ Ball := by
      intro i hi
      have h := Finset.mem_filter.mp (hA_sub hi)
      exact Finset.mem_filter.mpr ⟨h.1, by omega⟩
    have hBy_card : By.card + A.card = Ball.card := Finset.card_sdiff_add_card_eq_card hA_sub_Ball
    have hBall_card : Ball.card = ∑ i ∈ Finset.range (y + 2), eastAfter w i :=
      card_movable_bMin_le hδ hy1
    have hpre := r.prefix_le ⟨y + 1, by omega⟩
    have hsum_step : ∑ i ∈ Finset.range (y + 2), rowEAt r i =
        (∑ i ∈ Finset.range (y + 1), rowEAt r i) + rowEAt r (y + 1) := Finset.sum_range_succ _ _
    have hcy_le : rowEAt r (y + 1) ≤ By.card := by
      have : ∑ i ∈ Finset.range (y + 2), rowEAt r i ≤ ∑ i ∈ Finset.range (y + 2), eastAfter w i := hpre
      omega
    have hCy_sub : Cy ⊆ By := takeLargest_subset By _
    have hCy_card : Cy.card = rowEAt r (y + 1) := takeLargest_card By hcy_le
    have hdisj : Disjoint A Cy := by
      rw [Finset.disjoint_right]; intro i hi
      exact (Finset.mem_sdiff.mp (hCy_sub hi)).2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.union_subset hA_sub_Ball (Finset.Subset.trans hCy_sub Finset.sdiff_subset)
    · rw [Finset.card_union_of_disjoint hdisj, hA_card, hCy_card, hsum_step]
    · intro i hi
      rcases Finset.mem_union.mp hi with hiA | hiC
      · have hnotC : i ∉ Cy := fun h => Finset.disjoint_left.mp hdisj hiA h
        rw [if_neg hnotC]
        have := hA_bounds i hiA; omega
      · rw [if_pos hiC]
        have hbi := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hCy_sub hiC)).1).2
        exact ⟨hbi, le_refl _⟩
    · intro i hi
      simp only [Finset.mem_union, not_or] at hi
      rw [if_neg hi.2]; exact hA_out i hi.1
    · intro z hz
      by_cases hzeq : z = y + 1
      · subst hzeq
        have heq : (movableIndices w δ).filter (fun i => i ∈ A ∪ Cy ∧ (if i ∈ Cy then y + 1 else v i) = y + 1) = Cy := by
          ext i; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨_, hiA | hiC, hv⟩
            · have hnotC : i ∉ Cy := fun h => Finset.disjoint_left.mp hdisj hiA h
              rw [if_neg hnotC] at hv
              have := (hA_bounds i hiA).2; omega
            · exact hiC
          · intro hiC
            exact ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp (hCy_sub hiC)).1).1, Or.inr hiC, by simp [hiC]⟩
        rw [heq, hCy_card]
      · have hzle : z ≤ y := by omega
        have heq : (movableIndices w δ).filter (fun i => i ∈ A ∪ Cy ∧ (if i ∈ Cy then y + 1 else v i) = z) =
            (movableIndices w δ).filter (fun i => i ∈ A ∧ v i = z) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hm, hiA | hiC, hv⟩
            · have hnotC : i ∉ Cy := fun h => Finset.disjoint_left.mp hdisj hiA h
              rw [if_neg hnotC] at hv; exact ⟨hm, hiA, hv⟩
            · rw [if_pos hiC] at hv; omega
          · rintro ⟨hm, hiA, hv⟩
            have hnotC : i ∉ Cy := fun h => Finset.disjoint_left.mp hdisj hiA h
            exact ⟨hm, Or.inl hiA, by rw [if_neg hnotC]; exact hv⟩
        rw [heq]; exact hA_cnt z hzle
    · intro i hi j hij hj
      rcases Finset.mem_union.mp hi with hiA | hiC
      · have hnotC : i ∉ Cy := fun h => Finset.disjoint_left.mp hdisj hiA h
        rw [if_neg hnotC] at hj ⊢
        obtain ⟨h1, h2⟩ := hA_nest i hiA j hij hj
        refine ⟨fun hjU => ?_, fun hjm => Finset.mem_union_left _ (h2 hjm)⟩
        have hjA : j ∈ A := by
          rcases Finset.mem_union.mp hjU with h | h
          · exact h
          · exact h2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hCy_sub h)).1).1).2
        have hjnotC : j ∉ Cy := fun h => Finset.disjoint_left.mp hdisj hjA h
        rw [if_neg hjnotC]; exact h1 hjA
      · rw [if_pos hiC] at hj ⊢
        refine ⟨fun hjU => ?_, fun hjm => ?_⟩
        · rcases Finset.mem_union.mp hjU with hjA | hjC
          · have hjnotC : j ∉ Cy := fun h => Finset.disjoint_left.mp hdisj hjA h
            rw [if_neg hjnotC]; have := (hA_bounds j hjA).2; omega
          · rw [if_pos hjC]
        · by_cases hjA : j ∈ A
          · exact Finset.mem_union_left _ hjA
          · refine Finset.mem_union_right _ ?_
            have hiBall := (Finset.mem_sdiff.mp (hCy_sub hiC)).1
            simp only [Ball, Finset.mem_filter, movableIndices, Finset.mem_univ, true_and] at hiBall
            obtain ⟨hri1, hriE, hci⟩ := colOf_movable_spec w δ i.isLt hiBall.1
            obtain ⟨hrj1, hrjE, hcj⟩ := colOf_movable_spec w δ j.isLt hjm
            have hcol_lt : colOf w δ i.val < colOf w δ j.val := by
              by_contra hge
              rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
              · have : i.val = j.val := by rw [← hci, ← hcj, heq]
                omega
              · have := colToIdx_strictMono w δ hrj1 hlt; rw [hci, hcj] at this; omega
            have hxm_i : xMin w δ (y + 1) < colOf w δ i.val :=
              ((bMin_movable_le_iff w δ i.isLt hiBall.1 hy1).mp hiBall.2).1
            have hxm_j : colOf w δ j.val ≤ xMax w δ (y + 1) := by
              have := (colToIdx_spec w δ hrj1 hrjE).2.2.2 (y + 1) hy1
              rw [hcj] at this; exact this.mp hj
            have hjBy : j ∈ By := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩,
               (bMin_movable_le_iff w δ j.isLt hjm hy1).mpr ⟨by omega, hxm_j⟩⟩, hjA⟩
            exact takeLargest_gt By (rowEAt r (y + 1)) hjBy hiC hij

private def rowEToBV {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ) (r : RowE w) : BV w δ :=
  let res := greedyFill δ r (northCount w)
  have hinv := greedyFill_inv hδ r (northCount w) (le_refl _)
  have hA_eq : res.1 = movableIndices w δ := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi; exact (Finset.mem_filter.mp (hinv.1 hi)).1
    · rw [card_movableIndices, hinv.2.1]
      have hsum : ∑ i ∈ Finset.range (northCount w + 1), rowEAt r i = ∑ y, r.e y := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun y _ => by simp [rowEAt, y.isLt]
      rw [hsum, r.sum_eq]
  { val := res.2
    fixed := fun y hy => by
      have hnot : ⟨posN w δ y, posN_lt_bvLen w δ hy⟩ ∉ res.1 := by
        rw [hA_eq]; simp [movableIndices, isFixed_posN w δ hy]
      rw [hinv.2.2.2.1 _ hnot]
      exact (bvTop w δ).fixed y hy
    lower := fun i => by
      by_cases hi : i ∈ res.1
      · exact (hinv.2.2.1 i hi).1
      · rw [hinv.2.2.2.1 i hi]; exact (bvTop w δ).lower i
    upper := fun i => by
      by_cases hi : i ∈ res.1
      · exact (hinv.2.2.1 i hi).2
      · rw [hinv.2.2.2.1 i hi]; exact (bvTop w δ).upper i
    nest := fun i j hij hj => by
      by_cases hi : i ∈ res.1
      · by_cases hjA : j ∈ res.1
        · exact (hinv.2.2.2.2.2 i hi j hij hj).1 hjA
        · -- j is fixed!
          have hfix : isFixed w δ j.val = true := by
            by_contra hnf
            have hjm : isFixed w δ j.val = false := by cases h : isFixed w δ j.val <;> simp_all
            exact hjA ((hinv.2.2.2.2.2 i hi j hij hj).2 hjm)
          obtain ⟨y, hy, heq⟩ := (isFixed_true_iff w δ j.val).mp hfix
          rw [hinv.2.2.2.1 j hjA]
          have htop : (bvTop w δ).val j = y := by
            have := (bvTop w δ).fixed y hy
            convert this using 2; exact Fin.ext heq.symm
          rw [htop]
          rw [← heq] at hj
          have := (posN_le_iff w δ).mp (Nat.le_of_lt hj)
          omega
      · rw [hinv.2.2.2.1 i hi] at hj
        have hfix : isFixed w δ i.val = true := by
          rw [hA_eq] at hi; simp [movableIndices] at hi; exact hi
        obtain ⟨y, hy, heq⟩ := (isFixed_true_iff w δ i.val).mp hfix
        have htop : (bvTop w δ).val i = y := by
          have := (bvTop w δ).fixed y hy
          convert this using 2; exact Fin.ext heq.symm
        rw [htop, heq] at hj; omega }

private lemma bvToRowE_rowEToBV {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ) (r : RowE w) :
    bvToRowE hδ (rowEToBV hδ r) = r := by
  rw [RowE.ext_iff]; funext y
  have hinv := greedyFill_inv hδ r (northCount w) (le_refl _)
  have hA_eq : (greedyFill δ r (northCount w)).1 = movableIndices w δ := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi; exact (Finset.mem_filter.mp (hinv.1 hi)).1
    · rw [card_movableIndices, hinv.2.1]
      have hsum : ∑ i ∈ Finset.range (northCount w + 1), rowEAt r i = ∑ z, r.e z := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun z _ => by simp [rowEAt, z.isLt]
      rw [hsum, r.sum_eq]
  have hc := hinv.2.2.2.2.1 y.val (Nat.le_of_lt_succ y.isLt)
  have hval : (rowEToBV hδ r).val = (greedyFill δ r (northCount w)).2 := rfl
  have heq : (movableIndices w δ).filter (fun i => (rowEToBV hδ r).val i = y.val) =
      (movableIndices w δ).filter (fun i => i ∈ (greedyFill δ r (northCount w)).1 ∧
        (greedyFill δ r (northCount w)).2 i = y.val) := by
    ext i; simp only [Finset.mem_filter, hA_eq, hval]
    tauto
  change ((movableIndices w δ).filter (fun i => (rowEToBV hδ r).val i = y.val)).card = r.e y
  rw [heq, hc]; simp [rowEAt, y.isLt]

private lemma rowEToBV_bvToRowE {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ) (b : BV w δ) :
    rowEToBV hδ (bvToRowE hδ b) = b := by
  -- Prove by induction on y that greedyFill δ (bvToRowE hδ b) y agrees with b on {i | b.val i ≤ y}!
  have hstep : ∀ y ≤ northCount w,
      (greedyFill δ (bvToRowE hδ b) y).1 =
        (movableIndices w δ).filter (fun i => b.val i ≤ y) ∧
      ∀ i ∈ (greedyFill δ (bvToRowE hδ b) y).1,
        (greedyFill δ (bvToRowE hδ b) y).2 i = b.val i := by
    intro y
    induction y with
    | zero =>
      intro _
      dsimp only [greedyFill]
      set B0 := (movableIndices w δ).filter (fun i => bMin w δ i.val ≤ 0)
      set T0 := (movableIndices w δ).filter (fun i => b.val i = 0)
      have hT0_sub : T0 ⊆ B0 := by
        intro i hi; simp only [T0, B0, Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, by have := b.lower i; omega⟩
      have hT0_card : T0.card = rowEAt (bvToRowE hδ b) 0 := by
        rw [rowEAt, dif_pos (Nat.zero_lt_succ _)]; rfl
      have hC0_eq : takeLargest B0 (rowEAt (bvToRowE hδ b) 0) = T0 := by
        -- Both are subsets of B0 of equal cardinality, and T0 is upward-closed in B0!
        have hup : ∀ x ∈ B0, ∀ z ∈ T0, z < x → x ∈ T0 := by
          intro x hx z hz hzx
          simp only [T0, B0, Finset.mem_filter, movableIndices, Finset.mem_univ, true_and] at hx hz ⊢
          refine ⟨hx.1, ?_⟩
          have hxm := ((bMin_movable_le_iff w δ x.isLt hx.1 (Nat.zero_le _)).mp hx.2).2
          obtain ⟨hr1, hrE, hcx⟩ := colOf_movable_spec w δ x.isLt hx.1
          have hxlt : x.val < posN w δ 0 := by
            have := (colToIdx_spec w δ hr1 hrE).2.2.2 0 (Nat.zero_le _)
            rw [hcx] at this; exact this.mpr hxm
          have := b.nest z x hzx (by rw [hz.2]; exact hxlt)
          omega
        have hC_card : (takeLargest B0 (rowEAt (bvToRowE hδ b) 0)).card = T0.card := by
          rw [takeLargest_card B0 (by rw [← hT0_card]; exact Finset.card_le_card hT0_sub), hT0_card]
        by_contra hne
        have hnot1 : ¬ T0 ⊆ takeLargest B0 (rowEAt (bvToRowE hδ b) 0) := fun h =>
          hne (Finset.eq_of_subset_of_card_le h (le_of_eq hC_card)).symm
        have hnot2 : ¬ takeLargest B0 (rowEAt (bvToRowE hδ b) 0) ⊆ T0 := fun h =>
          hne (Finset.eq_of_subset_of_card_le h (le_of_eq hC_card.symm))
        rw [Finset.not_subset] at hnot1 hnot2
        obtain ⟨z, hzT, hzC⟩ := hnot1
        obtain ⟨x, hxC, hxT⟩ := hnot2
        rcases lt_trichotomy x z with hlt | rfl | hgt
        · exact hzC (takeLargest_gt B0 _ (hT0_sub hzT) hxC hlt)
        · exact hxT hzT
        · exact hxT (hup x (takeLargest_subset B0 _ hxC) z hzT hgt)
      have hT0_le : T0 = (movableIndices w δ).filter (fun i => b.val i ≤ 0) := by
        ext i; simp [T0]
      refine ⟨hC0_eq.trans hT0_le, fun i hi => ?_⟩
      rw [if_pos hi]; rw [hC0_eq] at hi; exact (Finset.mem_filter.mp hi).2.symm
    | succ y ih =>
      intro hy1
      obtain ⟨hA_eq, hA_val⟩ := ih (by omega)
      dsimp only [greedyFill]
      set A := (greedyFill δ (bvToRowE hδ b) y).1
      set v := (greedyFill δ (bvToRowE hδ b) y).2
      set By := ((movableIndices w δ).filter (fun i => bMin w δ i.val ≤ y + 1)) \ A
      set Ty := (movableIndices w δ).filter (fun i => b.val i = y + 1)
      have hTy_sub : Ty ⊆ By := by
        intro i hi
        simp only [Ty, By, Finset.mem_sdiff, Finset.mem_filter, hA_eq] at hi ⊢
        exact ⟨⟨hi.1, by have := b.lower i; omega⟩, fun h => by omega⟩
      have hTy_card : Ty.card = rowEAt (bvToRowE hδ b) (y + 1) := by
        simp [Ty, rowEAt, bvToRowE, Nat.lt_succ_of_le hy1]
      have hCy_eq : takeLargest By (rowEAt (bvToRowE hδ b) (y + 1)) = Ty := by
        have hup : ∀ x ∈ By, ∀ z ∈ Ty, z < x → x ∈ Ty := by
          intro x hx z hz hzx
          simp only [Ty, By, Finset.mem_sdiff, Finset.mem_filter, hA_eq,
            movableIndices, Finset.mem_univ, true_and] at hx hz ⊢
          refine ⟨hx.1.1, ?_⟩
          have hxm := ((bMin_movable_le_iff w δ x.isLt hx.1.1 hy1).mp hx.1.2).2
          obtain ⟨hr1, hrE, hcx⟩ := colOf_movable_spec w δ x.isLt hx.1.1
          have hxlt : x.val < posN w δ (y + 1) := by
            have := (colToIdx_spec w δ hr1 hrE).2.2.2 (y + 1) hy1
            rw [hcx] at this; exact this.mpr hxm
          have hle := b.nest z x hzx (by rw [hz.2]; exact hxlt)
          have hgt : ¬ b.val x ≤ y := fun h => hx.2 ⟨hx.1.1, h⟩
          omega
        have hC_card : (takeLargest By (rowEAt (bvToRowE hδ b) (y + 1))).card = Ty.card := by
          rw [takeLargest_card By (by rw [← hTy_card]; exact Finset.card_le_card hTy_sub), hTy_card]
        by_contra hne
        have hnot1 : ¬ Ty ⊆ takeLargest By (rowEAt (bvToRowE hδ b) (y + 1)) := fun h =>
          hne (Finset.eq_of_subset_of_card_le h (le_of_eq hC_card)).symm
        have hnot2 : ¬ takeLargest By (rowEAt (bvToRowE hδ b) (y + 1)) ⊆ Ty := fun h =>
          hne (Finset.eq_of_subset_of_card_le h (le_of_eq hC_card.symm))
        rw [Finset.not_subset] at hnot1 hnot2
        obtain ⟨z, hzT, hzC⟩ := hnot1
        obtain ⟨x, hxC, hxT⟩ := hnot2
        rcases lt_trichotomy x z with hlt | rfl | hgt
        · exact hzC (takeLargest_gt By _ (hTy_sub hzT) hxC hlt)
        · exact hxT hzT
        · exact hxT (hup x (takeLargest_subset By _ hxC) z hzT hgt)
      refine ⟨?_, ?_⟩
      · rw [hA_eq, hCy_eq]
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Ty]
        constructor
        · rintro (⟨hm, hle⟩ | ⟨hm, heq⟩) <;> exact ⟨hm, by omega⟩
        · rintro ⟨hm, hle⟩
          by_cases heq : b.val i = y + 1
          · exact Or.inr ⟨hm, heq⟩
          · exact Or.inl ⟨hm, by omega⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with hiA | hiC
        · have hnotC : i ∉ takeLargest By (rowEAt (bvToRowE hδ b) (y + 1)) := by
            rw [hCy_eq]; rw [hA_eq] at hiA
            simp only [Ty, Finset.mem_filter] at hiA ⊢; intro h; omega
          rw [if_neg hnotC]; exact hA_val i hiA
        · rw [if_pos hiC]; rw [hCy_eq] at hiC; exact (Finset.mem_filter.mp hiC).2.symm
  rw [BV.ext_iff]; funext i
  by_cases hm : isFixed w δ i.val = false
  · obtain ⟨hA_eq, hA_val⟩ := hstep (northCount w) (le_refl _)
    have hiA : i ∈ (greedyFill δ (bvToRowE hδ b) (northCount w)).1 := by
      rw [hA_eq]; exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, b.upper i⟩
    exact hA_val i hiA
  · have hf : isFixed w δ i.val = true := by cases h : isFixed w δ i.val <;> simp_all
    obtain ⟨y, hy, heq⟩ := (isFixed_true_iff w δ i.val).mp hf
    have h1 := (rowEToBV hδ (bvToRowE hδ b)).fixed y hy
    have h2 := b.fixed y hy
    have hi_eq : i = ⟨posN w δ y, posN_lt_bvLen w δ hy⟩ := Fin.ext heq.symm
    rw [hi_eq, h1, h2]

private def bvEquivRowE {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ) :
    BV w δ ≃ RowE w where
  toFun := bvToRowE hδ
  invFun := rowEToBV hδ
  left_inv := rowEToBV_bvToRowE hδ
  right_inv := bvToRowE_rowEToBV hδ

/-! ### Section 3: `BVRot`, `AltLE ↔ (≤)`, `Covers`, and Canonical Box Labels `JBox` -/

/-- Boxes of `F_{δ, w}` indexed directly as `(k, y)` with `k` movable and `bMin k ≤ y < n`. -/
private def IsBox (w : List Step) (δ : ℕ → ℕ) (k : Fin (bvLen w)) (y : ℕ) : Prop :=
  isFixed w δ k.val = false ∧ bMin w δ k.val ≤ y ∧ y < northCount w

private instance {w : List Step} {δ : ℕ → ℕ} (k : Fin (bvLen w)) (y : ℕ) :
    Decidable (IsBox w δ k y) := by unfold IsBox; infer_instance

/-- First index `j > k` with `b.val j > y`, given `y < northCount w`. -/
private def firstGt {w : List Step} {δ : ℕ → ℕ} (b : BV w δ)
    (k : Fin (bvLen w)) (y : ℕ) : Fin (bvLen w) :=
  if h : ∃ j : ℕ, ∃ hj : j < bvLen w, k.val < j ∧ y < b.val ⟨j, hj⟩ then
    ⟨Nat.find h, (Nat.find_spec h).1⟩
  else ⟨posN w δ (northCount w), posN_lt_bvLen w δ (le_refl _)⟩

private lemma firstGt_spec {w : List Step} {δ : ℕ → ℕ} (b : BV w δ)
    {k : Fin (bvLen w)} (hm : isFixed w δ k.val = false)
    {y : ℕ} (hy : y < northCount w) :
    let j0 := firstGt b k y
    k.val < j0.val ∧ y < b.val j0 ∧
    ∀ j : Fin (bvLen w), k.val < j.val → j.val < j0.val → b.val j ≤ y := by
  have htop_lt : k.val < posN w δ (northCount w) := by
    have := b.lt_posN_of_movable hm
    have := (posN_le_iff w δ).mpr (b.upper k)
    omega
  have hex : ∃ j : ℕ, ∃ hj : j < bvLen w, k.val < j ∧ y < b.val ⟨j, hj⟩ :=
    ⟨posN w δ (northCount w), posN_lt_bvLen w δ (le_refl _), htop_lt, by
      rw [b.fixed (northCount w) (le_refl _)]; exact hy⟩
  have heq : firstGt b k y = ⟨Nat.find hex, (Nat.find_spec hex).1⟩ := by
    unfold firstGt; rw [dif_pos hex]
  dsimp only; rw [heq]
  have hs := Nat.find_spec hex
  refine ⟨hs.2.1, hs.2.2, fun j hj1 hj2 => ?_⟩
  by_contra hgt; push Not at hgt
  exact Nat.find_min hex hj2 ⟨j.isLt, hj1, hgt⟩

/-- Single right rotation at `(k, y)` on `BV w δ`. -/
private def BVRotAt {w : List Step} {δ : ℕ → ℕ}
    (k : Fin (bvLen w)) (y : ℕ) (b b' : BV w δ) : Prop :=
  IsBox w δ k y ∧ b.val k = y ∧ (∀ i : Fin (bvLen w), i.val < k.val → b.val i ≠ y) ∧
  ∀ i : Fin (bvLen w), b'.val i = if i = k then b.val (firstGt b k y) else b.val i

/-- Raising `b.val k` from `y` to `b.val (firstGt b k y)` produces a valid `BV w δ`
whenever `b.val k = y` and `∀ i < k, b.val i ≠ y`. -/
private def bvRaise {w : List Step} {δ : ℕ → ℕ} (b : BV w δ)
    {k : Fin (bvLen w)} {y : ℕ} (hbox : IsBox w δ k y)
    (hbk : b.val k = y) (hfirst : ∀ i : Fin (bvLen w), i.val < k.val → b.val i ≠ y) :
    BV w δ :=
  let j0 := firstGt b k y
  let c := b.val j0
  have hspec := firstGt_spec b hbox.1 hbox.2.2
  { val := fun i => if i = k then c else b.val i
    fixed := fun z hz => by
      have hne : (⟨posN w δ z, posN_lt_bvLen w δ hz⟩ : Fin (bvLen w)) ≠ k := by
        intro h
        have := isFixed_posN w δ hz
        have heq : posN w δ z = k.val := congrArg Fin.val h
        rw [heq, hbox.1] at this; simp at this
      rw [if_neg hne]; exact b.fixed z hz
    lower := fun i => by
      by_cases hi : i = k
      · subst hi; rw [if_pos rfl]
        have hlt_c : y < c := hspec.2.1
        exact le_trans (b.lower i) (by omega)
      · rw [if_neg hi]; exact b.lower i
    upper := fun i => by
      by_cases hi : i = k
      · rw [if_pos hi]; exact b.upper j0
      · rw [if_neg hi]; exact b.upper i
    nest := fun i j hij hj => by
      by_cases hi : i = k
      · subst hi; rw [if_pos rfl] at hj ⊢
        have hjk : j ≠ i := Fin.ne_of_gt hij
        rw [if_neg hjk]
        rcases lt_trichotomy j.val j0.val with hlt | heq | hgt
        · have h1 := hspec.2.2 j hij hlt
          have h2 : y < c := hspec.2.1
          omega
        · have : j = j0 := Fin.ext heq; rw [this]
        · exact b.nest j0 j hgt hj
      · rw [if_neg hi] at hj ⊢
        by_cases hjk : j = k
        · subst hjk; rw [if_pos rfl]
          -- i < j < posN (b.val i), so b.val j ≤ b.val i. Since b.val i ≠ y = b.val j, y < b.val i!
          have hle_bi : y ≤ b.val i := by rw [← hbk]; exact b.nest i j hij hj
          have hne_bi : b.val i ≠ y := hfirst i hij
          have hlt_bi : y < b.val i := by omega
          -- Since posN (b.val i) > k and b.val (posN (b.val i)) = b.val i > y, j0 ≤ posN (b.val i)!
          have hj0_le : j0.val ≤ posN w δ (b.val i) := by
            by_contra hgt; push Not at hgt
            have := hspec.2.2 ⟨posN w δ (b.val i), posN_lt_bvLen w δ (b.upper i)⟩ hj hgt
            rw [b.fixed (b.val i) (b.upper i)] at this; omega
          rcases eq_or_lt_of_le hj0_le with heq | hlt
          · have : j0 = ⟨posN w δ (b.val i), posN_lt_bvLen w δ (b.upper i)⟩ := Fin.ext heq
            dsimp only [c]; rw [this, b.fixed (b.val i) (b.upper i)]
          · exact b.nest i j0 (lt_trans hij hspec.1) hlt
        · rw [if_neg hjk]; exact b.nest i j hij hj }

private lemma sum_Icc_shift (f : ℕ → ℕ) (y t : ℕ) :
    ∑ j ∈ Finset.Icc (y + 1) (y + t), f j = ∑ j ∈ Finset.Icc 1 t, f (y + j) := by
  refine Finset.sum_bij (fun j _ => j - y) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j1 h1 j2 h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk
    exact ⟨y + k, by simp only [Finset.mem_Icc]; omega, by omega⟩
  · intro j hj; simp only [Finset.mem_Icc] at hj
    have : y + (j - y) = j := by omega
    rw [this]

private lemma bvRot_iff_rowERot {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    (b b' : BV w δ) :
    (∃ k y, BVRotAt k y b b') ↔ RowERot δ (bvToRowE hδ b) (bvToRowE hδ b') := by
  set r := bvToRowE hδ b
  set r' := bvToRowE hδ b'
  have hr_at : ∀ y, rowEAt r y = ((movableIndices w δ).filter (fun i => b.val i = y)).card := by
    intro y; by_cases hy : y < northCount w + 1
    · simp [rowEAt, r, bvToRowE, hy]
    · simp only [rowEAt, dif_neg hy]
      symm; apply Finset.card_eq_zero.mpr; ext i
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _; have := b.upper i; omega
  have hmov_interval : ∀ y1 y2, y1 ≤ y2 → y2 ≤ northCount w →
      ((movableIndices w δ).filter (fun m => posN w δ y1 < m.val ∧ m.val < posN w δ y2)).card =
        ∑ j ∈ Finset.Icc (y1 + 1) y2, δ j := by
    intro y1 y2 h12 h2n
    have hbij : ((movableIndices w δ).filter (fun m => posN w δ y1 < m.val ∧ m.val < posN w δ y2)).card =
        (Finset.Icc (xMax w δ y1 + 1) (xMax w δ y2)).card := by
      refine Finset.card_bij (fun m _ => colOf w δ m.val) ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, movableIndices, Finset.mem_univ, true_and] at hm
        obtain ⟨hr1, hrE, hcm⟩ := colOf_movable_spec w δ m.isLt hm.1
        have hlt1 := (colToIdx_spec w δ hr1 hrE).2.2.2 y1 (by omega)
        have hlt2 := (colToIdx_spec w δ hr1 hrE).2.2.2 y2 h2n
        rw [hcm] at hlt1 hlt2
        have hnot1 : ¬ colOf w δ m.val ≤ xMax w δ y1 := fun h => by have := hlt1.mpr h; omega
        exact Finset.mem_Icc.mpr ⟨by omega, hlt2.mp hm.2.2⟩
      · intro m1 h1 m2 h2 heq
        simp only [Finset.mem_filter, movableIndices, Finset.mem_univ, true_and] at h1 h2
        apply Fin.ext
        rw [← (colOf_movable_spec w δ m1.isLt h1.1).2.2,
            ← (colOf_movable_spec w δ m2.isLt h2.1).2.2, heq]
      · intro col hcol
        rcases Finset.mem_Icc.mp hcol with ⟨hc1, hc2⟩
        have hxm := xMax_mono w δ h2n; rw [xMax_top] at hxm
        obtain ⟨hlt, hnf, hcc, hiff⟩ := colToIdx_spec w δ (r := col) (by omega) (by omega)
        refine ⟨⟨colToIdx w δ col, hlt⟩, ?_, hcc⟩
        simp only [Finset.mem_filter, movableIndices, Finset.mem_univ, true_and]
        refine ⟨hnf, ?_, (hiff y2 h2n).mpr hc2⟩
        by_contra hle; push Not at hle
        have hne : colToIdx w δ col ≠ posN w δ y1 := by
          intro h; have := isFixed_posN w δ (by omega : y1 ≤ northCount w)
          rw [← h, hnf] at this; simp at this
        have := (hiff y1 (by omega)).mp (by omega); omega
    rw [hbij, Nat.card_Icc, Nat.add_sub_add_right, xMax_step hδ h12 h2n]
  have hsum_range : ∀ a c_hi, a ≤ c_hi → c_hi ≤ northCount w →
      ∑ j ∈ Finset.Icc 1 (c_hi - a), rowEAt r (a + j) =
        ((movableIndices w δ).filter (fun m => a < b.val m ∧ b.val m ≤ c_hi)).card := by
    intro a c_hi hac hcn
    have hpart : (movableIndices w δ).filter (fun m => a < b.val m ∧ b.val m ≤ c_hi) =
        (Finset.Icc 1 (c_hi - a)).biUnion (fun j =>
          (movableIndices w δ).filter (fun m => b.val m = a + j)) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨hm, h1, h2⟩; exact ⟨b.val m - a, ⟨by omega, by omega⟩, hm, by omega⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, hm, heq⟩; exact ⟨hm, by omega, by omega⟩
    rw [hpart, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun j _ => hr_at (a + j)
    · intro j1 _ j2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
  constructor
  · rintro ⟨k, y, hbox, hbk, hfirst, hupd⟩
    set j0 := firstGt b k y
    set c := b.val j0
    have hspec := firstGt_spec b hbox.1 hbox.2.2
    have hyc : y < c := hspec.2.1
    have hcn : c ≤ northCount w := b.upper j0
    set h := c - y
    have hyh : y + h = c := by omega
    have hj0_gt_posNy : posN w δ y < j0.val := by
      have hk_lt := b.lt_posN_of_movable hbox.1
      rw [hbk] at hk_lt
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have : j0 = ⟨posN w δ y, posN_lt_bvLen w δ (by omega)⟩ := Fin.ext heq
        dsimp only [c] at hyc; rw [this, b.fixed y (by omega)] at hyc; omega
      · have := b.nest k j0 hspec.1 (by rw [hbk]; exact hlt)
        omega
    refine ⟨y, h, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · rw [hr_at y]
      exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbox.1⟩, hbk⟩⟩
    · -- For 1 ≤ t < h: ∑_{j=1}^t rowEAt r (y+j) < ∑_{j=1}^t δ(y+j)
      intro t ht1 hth
      have hyt : y + t < c := by omega
      have hsub_eq : y + t - y = t := by omega
      have h1 := hsum_range y (y + t) (by omega) (by omega)
      rw [hsub_eq] at h1
      rw [h1, ← sum_Icc_shift δ y t, ← hmov_interval y (y + t) (by omega) (by omega)]
      -- Show {m movable | y < b m ≤ y+t} ⊂ {m movable | posN y < m < posN (y+t)}, missing j0!
      have hj0_lt_posNyt : j0.val < posN w δ (y + t) := by
        have hk_lt : k.val < posN w δ (y + t) := lt_trans (b.lt_posN_of_movable hbox.1)
          (by rw [hbk]; exact posN_strictMono w δ (by omega))
        have hj0_le : j0.val ≤ posN w δ (y + t) := by
          by_contra hgt; push Not at hgt
          have := hspec.2.2 ⟨posN w δ (y + t), posN_lt_bvLen w δ (by omega)⟩ hk_lt hgt
          rw [b.fixed (y + t) (by omega)] at this; omega
        rcases eq_or_lt_of_le hj0_le with heq | hlt
        · exfalso
          have : j0 = ⟨posN w δ (y + t), posN_lt_bvLen w δ (by omega)⟩ := Fin.ext heq
          dsimp only [c] at hyt; rw [this, b.fixed (y + t) (by omega)] at hyt; omega
        · exact hlt
      have hj0_mov : isFixed w δ j0.val = false := by
        by_contra hnf
        have hf : isFixed w δ j0.val = true := by cases hf' : isFixed w δ j0.val <;> simp_all
        obtain ⟨z, hz, heq⟩ := (isFixed_true_iff w δ j0.val).mp hf
        have hzc : c = z := by
          have := b.fixed z hz
          dsimp only [c]; convert this using 2; exact Fin.ext heq.symm
        have := posN_strictMono w δ (show y + t < z by omega)
        omega
      refine Finset.card_lt_card ⟨?_, ?_⟩
      · intro m hm
        simp only [Finset.mem_filter] at hm ⊢
        refine ⟨hm.1, ?_, ?_⟩
        · -- Show posN y < m.val
          by_contra hle; push Not at hle
          have hm_ne_k : m ≠ k := fun h => by subst h; omega
          have hm_lt_k : m.val < k.val := by
            by_contra hge
            have hkm : k.val < m.val := by omega
            rcases eq_or_lt_of_le hle with heq | hlt
            · have hm_fix := isFixed_posN w δ (by omega : y ≤ northCount w)
              have hm_m := (Finset.mem_filter.mp hm.1).2
              rw [← heq, hm_m] at hm_fix; simp at hm_fix
            · have := b.nest k m hkm (by rw [hbk]; exact hlt); omega
          -- Now m < k < j0 < posN (y + t) ≤ posN (b m)? Wait: what if b m < y + t?
          -- Still: posN (b m) has b(posN(b m)) = b m > y, so j0 ≤ posN(b m)!
          -- Since b j0 = c > y + t ≥ b m, j0 < posN (b m)!
          have hk_lt_pm : k.val < posN w δ (b.val m) := lt_trans (b.lt_posN_of_movable hbox.1)
            (by rw [hbk]; exact posN_strictMono w δ hm.2.1)
          have hj0_le_pm : j0.val ≤ posN w δ (b.val m) := by
            by_contra hgt; push Not at hgt
            have := hspec.2.2 ⟨posN w δ (b.val m), posN_lt_bvLen w δ (b.upper m)⟩ hk_lt_pm hgt
            rw [b.fixed (b.val m) (b.upper m)] at this; omega
          have hj0_lt_pm : j0.val < posN w δ (b.val m) := by
            rcases eq_or_lt_of_le hj0_le_pm with heq | hlt
            · exfalso
              have : j0 = ⟨posN w δ (b.val m), posN_lt_bvLen w δ (b.upper m)⟩ := Fin.ext heq
              dsimp only [c] at hyt; rw [this, b.fixed (b.val m) (b.upper m)] at hyt; omega
            · exact hlt
          have := b.nest m j0 (lt_trans hm_lt_k hspec.1) hj0_lt_pm
          omega
        · have hm_m := (Finset.mem_filter.mp hm.1).2
          exact lt_of_lt_of_le (b.lt_posN_of_movable hm_m) ((posN_le_iff w δ).mpr hm.2.2)
      · intro hsub
        have hj0_in : j0 ∈ (movableIndices w δ).filter (fun m => posN w δ y < m.val ∧ m.val < posN w δ (y + t)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_mov⟩,
            hj0_gt_posNy, hj0_lt_posNyt⟩
        have := Finset.mem_filter.mp (hsub hj0_in)
        dsimp only [c] at hyt; omega
    · -- At t = h: ∑_{j=1}^h δ(y+j) ≤ ∑_{j=1}^h rowEAt r (y+j)
      have h1 := hsum_range y c (by omega) hcn
      rw [h1, ← sum_Icc_shift δ y h, hyh, ← hmov_interval y c (by omega) hcn]
      apply Finset.card_le_card
      intro m hm
      simp only [Finset.mem_filter] at hm ⊢
      refine ⟨hm.1, ?_, ?_⟩
      · by_contra hle; push Not at hle
        have hm_m := (Finset.mem_filter.mp hm.1).2
        have := b.lt_posN_of_movable hm_m
        have := (posN_le_iff w δ).mpr hle
        omega
      · by_contra hgt; push Not at hgt
        rcases lt_trichotomy m.val j0.val with hlt | heq | hgt'
        · have hkm : k.val < m.val := by
            have := b.lt_posN_of_movable hbox.1; rw [hbk] at this; omega
          have := hspec.2.2 m hkm hlt; omega
        · have : m = j0 := Fin.ext heq; rw [this] at hgt; dsimp only [c] at hgt; omega
        · exact absurd (b.nest j0 m hgt' hm.2.2) (by omega)
    · -- Update of bvToRowE
      intro z
      change ((movableIndices w δ).filter (fun i => b'.val i = z.val)).card =
        if z.val = y then ((movableIndices w δ).filter (fun i => b.val i = z.val)).card - 1
        else if z.val = y + h then ((movableIndices w δ).filter (fun i => b.val i = z.val)).card + 1
        else ((movableIndices w δ).filter (fun i => b.val i = z.val)).card
      have hk_mov : k ∈ movableIndices w δ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbox.1⟩
      by_cases hz1 : z.val = y
      · rw [if_pos hz1]
        have hset : (movableIndices w δ).filter (fun i => b'.val i = z.val) =
            ((movableIndices w δ).filter (fun i => b.val i = z.val)).erase k := by
          ext i; simp only [Finset.mem_filter, Finset.mem_erase, hupd]
          by_cases hik : i = k
          · subst hik; simp only [ite_true, ne_eq, not_true_eq_false, false_and, iff_false]
            intro h; have h1 : y < b.val (firstGt b i y) := hyc; omega
          · simp [hik]
        rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hk_mov, by omega⟩)]
      · rw [if_neg hz1]
        by_cases hz2 : z.val = y + h
        · rw [if_pos hz2]
          have hset : (movableIndices w δ).filter (fun i => b'.val i = z.val) =
              insert k ((movableIndices w δ).filter (fun i => b.val i = z.val)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_insert, hupd]
            by_cases hik : i = k
            · subst hik; simp [hk_mov, hz2, hyh, c]
            · simp [hik]
          have hnot : k ∉ (movableIndices w δ).filter (fun i => b.val i = z.val) := by
            simp only [Finset.mem_filter]; intro h; omega
          rw [hset, Finset.card_insert_of_notMem hnot]
        · rw [if_neg hz2]
          congr 1; ext i; simp only [Finset.mem_filter, hupd]
          by_cases hik : i = k
          · subst hik; simp only [ite_true]
            have h1 : b.val (firstGt b i y) = y + h := hyh.symm
            constructor <;> intro h <;> omega
          · simp [hik]
  · -- Backward: RowERot → ∃ k y, BVRotAt k y b b'
    rintro ⟨y, h, hyh, hh1, hey1, hlt, hle, hupd⟩
    -- Take the MINIMUM movable index k with b.val k = y!
    have hne : ((movableIndices w δ).filter (fun i => b.val i = y)).Nonempty := by
      rw [← Finset.card_pos, ← hr_at y]; exact hey1
    set k := ((movableIndices w δ).filter (fun i => b.val i = y)).min' hne
    have hk_mem' : k ∈ (movableIndices w δ).filter (fun i => b.val i = y) := Finset.min'_mem _ hne
    have hk_mov_bool : isFixed w δ k.val = false :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hk_mem').1).2
    have hbk_eq : b.val k = y := (Finset.mem_filter.mp hk_mem').2
    have hfirst : ∀ i : Fin (bvLen w), i.val < k.val → b.val i ≠ y := by
      intro i hik heq
      by_cases hf : isFixed w δ i.val = true
      · obtain ⟨z, hz, hz_eq⟩ := (isFixed_true_iff w δ i.val).mp hf
        have hzy : z = y := by
          have := b.fixed z hz
          have hi_eq : i = ⟨posN w δ z, posN_lt_bvLen w δ hz⟩ := Fin.ext hz_eq.symm
          rw [hi_eq, this] at heq; exact heq
        subst hzy
        have := b.lt_posN_of_movable hk_mov_bool
        rw [hbk_eq, hz_eq] at this; omega
      · have hm : isFixed w δ i.val = false := by cases h' : isFixed w δ i.val <;> simp_all
        have hi_in : i ∈ (movableIndices w δ).filter (fun j => b.val j = y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, heq⟩
        have := Finset.min'_le _ i hi_in
        exact absurd hik (not_lt_of_ge this)
    have hbox : IsBox w δ k y := ⟨hk_mov_bool, le_trans (b.lower k) (le_of_eq hbk_eq), by omega⟩
    let b2 := bvRaise b hbox hbk_eq hfirst
    have hrot2 : BVRotAt k y b b2 := ⟨hbox, hbk_eq, hfirst, fun _ => rfl⟩
    have hspec := firstGt_spec b hbox.1 hbox.2.2
    set j0 := firstGt b k y
    set c := b.val j0
    have hmov_lt : ∀ t, 1 ≤ t → t < c - y →
        ∑ j ∈ Finset.Icc 1 t, rowEAt r (y + j) < ∑ j ∈ Finset.Icc 1 t, δ (y + j) := by
      intro t ht1 htt
      have hyt : y + t < c := by omega
      have hcn : c ≤ northCount w := b.upper j0
      have h1 := hsum_range y (y + t) (by omega) (by omega)
      have hsub_eq : y + t - y = t := by omega
      rw [hsub_eq] at h1
      rw [h1, ← sum_Icc_shift δ y t, ← hmov_interval y (y + t) (by omega) (by omega)]
      have hj0_gt_posNy : posN w δ y < j0.val := by
        have hk_lt := b.lt_posN_of_movable hbox.1; rw [hbk_eq] at hk_lt
        by_contra hle'; push Not at hle'
        rcases eq_or_lt_of_le hle' with heq | hlt'
        · have : j0 = ⟨posN w δ y, posN_lt_bvLen w δ (by omega)⟩ := Fin.ext heq
          dsimp only [c] at hyt; rw [this, b.fixed y (by omega)] at hyt; omega
        · have := b.nest k j0 hspec.1 (by rw [hbk_eq]; exact hlt'); omega
      have hj0_lt_posNyt : j0.val < posN w δ (y + t) := by
        have hk_lt : k.val < posN w δ (y + t) := lt_trans (b.lt_posN_of_movable hbox.1)
          (by rw [hbk_eq]; exact posN_strictMono w δ (by omega))
        have hj0_le : j0.val ≤ posN w δ (y + t) := by
          by_contra hgt; push Not at hgt
          have := hspec.2.2 ⟨posN w δ (y + t), posN_lt_bvLen w δ (by omega)⟩ hk_lt hgt
          rw [b.fixed (y + t) (by omega)] at this; omega
        rcases eq_or_lt_of_le hj0_le with heq | hlt'
        · exfalso; have : j0 = ⟨posN w δ (y + t), posN_lt_bvLen w δ (by omega)⟩ := Fin.ext heq
          dsimp only [c] at hyt; rw [this, b.fixed (y + t) (by omega)] at hyt; omega
        · exact hlt'
      have hj0_mov : isFixed w δ j0.val = false := by
        by_contra hnf
        have hf : isFixed w δ j0.val = true := by cases hf' : isFixed w δ j0.val <;> simp_all
        obtain ⟨z, hz, heq⟩ := (isFixed_true_iff w δ j0.val).mp hf
        have hzc : c = z := by
          have := b.fixed z hz; dsimp only [c]; convert this using 2; exact Fin.ext heq.symm
        have := posN_strictMono w δ (show y + t < z by omega); omega
      refine Finset.card_lt_card ⟨?_, ?_⟩
      · intro m hm; simp only [Finset.mem_filter] at hm ⊢
        refine ⟨hm.1, ?_, lt_of_lt_of_le (b.lt_posN_of_movable (Finset.mem_filter.mp hm.1).2)
          ((posN_le_iff w δ).mpr hm.2.2)⟩
        by_contra hle'; push Not at hle'
        have hm_lt_k : m.val < k.val := by
          by_contra hge
          have hkm : k.val < m.val := by
            have : m ≠ k := fun h' => by subst h'; omega
            omega
          rcases eq_or_lt_of_le hle' with heq | hlt'
          · have hm_fix := isFixed_posN w δ (by omega : y ≤ northCount w)
            rw [← heq, (Finset.mem_filter.mp hm.1).2] at hm_fix; simp at hm_fix
          · have := b.nest k m hkm (by rw [hbk_eq]; exact hlt'); omega
        have hk_lt_pm : k.val < posN w δ (b.val m) := lt_trans (b.lt_posN_of_movable hbox.1)
          (by rw [hbk_eq]; exact posN_strictMono w δ hm.2.1)
        have hj0_le_pm : j0.val ≤ posN w δ (b.val m) := by
          by_contra hgt; push Not at hgt
          have := hspec.2.2 ⟨posN w δ (b.val m), posN_lt_bvLen w δ (b.upper m)⟩ hk_lt_pm hgt
          rw [b.fixed (b.val m) (b.upper m)] at this; omega
        have hj0_lt_pm : j0.val < posN w δ (b.val m) := by
          rcases eq_or_lt_of_le hj0_le_pm with heq | hlt'
          · exfalso; have : j0 = ⟨posN w δ (b.val m), posN_lt_bvLen w δ (b.upper m)⟩ := Fin.ext heq
            dsimp only [c] at hyt; rw [this, b.fixed (b.val m) (b.upper m)] at hyt; omega
          · exact hlt'
        have := b.nest m j0 (lt_trans hm_lt_k hspec.1) hj0_lt_pm; omega
      · intro hsub
        have hj0_in : j0 ∈ (movableIndices w δ).filter (fun m => posN w δ y < m.val ∧ m.val < posN w δ (y + t)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_mov⟩,
            hj0_gt_posNy, hj0_lt_posNyt⟩
        have := Finset.mem_filter.mp (hsub hj0_in); dsimp only [c] at hyt; omega
    have hmov_ge : ∑ j ∈ Finset.Icc 1 (c - y), δ (y + j) ≤
        ∑ j ∈ Finset.Icc 1 (c - y), rowEAt r (y + j) := by
      have h1 := hsum_range y c (by omega) (b.upper j0)
      have hyc_eq : y + (c - y) = c := by have := hspec.2.1; omega
      rw [h1, ← sum_Icc_shift δ y (c - y), hyc_eq, ← hmov_interval y c (by omega) (b.upper j0)]
      apply Finset.card_le_card
      intro m hm; simp only [Finset.mem_filter] at hm ⊢
      refine ⟨hm.1, ?_, ?_⟩
      · by_contra hle'; push Not at hle'
        have := b.lt_posN_of_movable (Finset.mem_filter.mp hm.1).2
        have := (posN_le_iff w δ).mpr hle'; omega
      · by_contra hgt; push Not at hgt
        rcases lt_trichotomy m.val j0.val with hlt' | heq | hgt'
        · have hkm : k.val < m.val := by
            have := b.lt_posN_of_movable hbox.1; rw [hbk_eq] at this; omega
          have := hspec.2.2 m hkm hlt'; omega
        · have : m = j0 := Fin.ext heq; rw [this] at hgt; dsimp only [c] at hgt; omega
        · exact absurd (b.nest j0 m hgt' hm.2.2) (by omega)
    have hc_eq : c = y + h := by
      by_contra hne_c
      rcases lt_or_gt_of_ne hne_c with hlt_c | hgt_c
      · have := hlt (c - y) (by have := hspec.2.1; omega) (by omega); omega
      · have := hmov_lt h hh1 (by omega); omega
    -- Now bvToRowE hδ b2 = bvToRowE hδ b', hence b2 = b'!
    have hb2_eq : b2 = b' := by
      apply (bvEquivRowE hδ).injective
      change bvToRowE hδ b2 = r'
      rw [RowE.ext_iff]; funext z
      rw [hupd z]
      change ((movableIndices w δ).filter (fun i => b2.val i = z.val)).card =
        if z.val = y then ((movableIndices w δ).filter (fun i => b.val i = z.val)).card - 1
        else if z.val = y + h then ((movableIndices w δ).filter (fun i => b.val i = z.val)).card + 1
        else ((movableIndices w δ).filter (fun i => b.val i = z.val)).card
      have hk_mov : k ∈ movableIndices w δ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbox.1⟩
      have hb2_val : ∀ i, b2.val i = if i = k then b.val j0 else b.val i := fun _ => rfl
      have hbj0_eq : b.val j0 = y + h := hc_eq
      by_cases hz1 : z.val = y
      · rw [if_pos hz1]
        have hset : (movableIndices w δ).filter (fun i => b2.val i = z.val) =
            ((movableIndices w δ).filter (fun i => b.val i = z.val)).erase k := by
          ext i; simp only [Finset.mem_filter, Finset.mem_erase, hb2_val]
          by_cases hik : i = k
          · subst hik; simp only [ite_true, ne_eq, not_true_eq_false, false_and, iff_false]
            intro h; omega
          · simp [hik]
        rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hk_mov, by omega⟩)]
      · rw [if_neg hz1]
        by_cases hz2 : z.val = y + h
        · rw [if_pos hz2]
          have hset : (movableIndices w δ).filter (fun i => b2.val i = z.val) =
              insert k ((movableIndices w δ).filter (fun i => b.val i = z.val)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_insert, hb2_val]
            by_cases hik : i = k
            · subst hik; simp [hk_mov, hz2, hbj0_eq]
            · simp [hik]
          have hnot : k ∉ (movableIndices w δ).filter (fun i => b.val i = z.val) := by
            simp only [Finset.mem_filter]; intro h; omega
          rw [hset, Finset.card_insert_of_notMem hnot]
        · rw [if_neg hz2]
          congr 1; ext i; simp only [Finset.mem_filter, hb2_val]
          by_cases hik : i = k
          · subst hik; simp only [ite_true]
            constructor <;> intro h <;> omega
          · simp [hik]
    rw [← hb2_eq]; exact ⟨k, y, hrot2⟩

/-- Component-wise order on `BV w δ` equals `Relation.ReflTransGen (∃ k y, BVRotAt k y)`. -/
private def bvLE {w : List Step} {δ : ℕ → ℕ} (a b : BV w δ) : Prop :=
  ∀ i : Fin (bvLen w), a.val i ≤ b.val i

private lemma bvLE_iff_reflTransGen {w : List Step} {δ : ℕ → ℕ} (a b : BV w δ) :
    bvLE a b ↔ Relation.ReflTransGen (fun x y : BV w δ => ∃ k y0, BVRotAt k y0 x y) a b := by
  constructor
  · -- Induct on ∑ i, (b.val i - a.val i)
    intro hab
    generalize hd : (∑ i : Fin (bvLen w), (b.val i - a.val i)) = d
    induction d using Nat.strong_induction_on generalizing a with
    | h d ih =>
      by_cases heq : a = b
      · subst heq; exact Relation.ReflTransGen.refl
      · -- Pick the FIRST index k where a.val k < b.val k!
        have hex : ∃ i : ℕ, ∃ hi : i < bvLen w, a.val ⟨i, hi⟩ < b.val ⟨i, hi⟩ := by
          by_contra hall; push Not at hall
          apply heq; rw [BV.ext_iff]; funext i
          exact le_antisymm (hab i) (hall i.val i.isLt)
        set kVal := Nat.find hex
        have hk_spec := Nat.find_spec hex
        set k : Fin (bvLen w) := ⟨kVal, hk_spec.1⟩
        have hlt_k : a.val k < b.val k := hk_spec.2
        have hagree : ∀ i : Fin (bvLen w), i.val < k.val → a.val i = b.val i := by
          intro i hik
          have hnot : ¬ a.val i < b.val i := fun h => Nat.find_min hex hik ⟨i.isLt, h⟩
          exact le_antisymm (hab i) (not_lt.mp hnot)
        have hkm : isFixed w δ k.val = false := by
          by_contra hnf
          have hf : isFixed w δ k.val = true := by cases h : isFixed w δ k.val <;> simp_all
          obtain ⟨z, hz, heqz⟩ := (isFixed_true_iff w δ k.val).mp hf
          have h1 := a.fixed z hz; have h2 := b.fixed z hz
          have hk_eq : k = ⟨posN w δ z, posN_lt_bvLen w δ hz⟩ := Fin.ext heqz.symm
          rw [hk_eq, h1, h2] at hlt_k; omega
        set y := a.val k
        have hy_lt : y < northCount w := lt_of_lt_of_le hlt_k (b.upper k)
        have hfirst : ∀ i : Fin (bvLen w), i.val < k.val → a.val i ≠ y := by
          intro i hik heq_y
          have hbi : b.val i = y := by rw [← hagree i hik, heq_y]
          have hk_lt : k.val < posN w δ (b.val i) := by
            rw [hbi]; exact b.lt_posN_of_movable hkm |> fun h =>
              lt_of_lt_of_le (a.lt_posN_of_movable hkm) (by rfl)
          have := b.nest i k hik hk_lt
          omega
        have hbox : IsBox w δ k y := ⟨hkm, a.lower k, hy_lt⟩
        set a' := bvRaise a hbox rfl hfirst
        have hspec := firstGt_spec a hkm hy_lt
        set j0 := firstGt a k y
        -- Fact A: a.val j0 ≤ b.val k!
        have hc_le : a.val j0 ≤ b.val k := by
          have hk_lt_pm : k.val < posN w δ (b.val k) := b.lt_posN_of_movable hkm
          have hj0_le : j0.val ≤ posN w δ (b.val k) := by
            by_contra hgt; push Not at hgt
            have := hspec.2.2 ⟨posN w δ (b.val k), posN_lt_bvLen w δ (b.upper k)⟩ hk_lt_pm hgt
            rw [a.fixed (b.val k) (b.upper k)] at this; omega
          rcases eq_or_lt_of_le hj0_le with heq_j | hlt_j
          · have : j0 = ⟨posN w δ (b.val k), posN_lt_bvLen w δ (b.upper k)⟩ := Fin.ext heq_j
            rw [this, a.fixed (b.val k) (b.upper k)]
          · exact le_trans (hab j0) (b.nest k j0 hspec.1 hlt_j)
        have ha'_val : ∀ i, a'.val i = if i = k then a.val j0 else a.val i := fun _ => rfl
        have hlt_j0 : a.val k < a.val j0 := hspec.2.1
        have ha'_le : bvLE a' b := by
          intro i; rw [ha'_val i]
          by_cases hik : i = k
          · subst hik; rw [if_pos rfl]; exact hc_le
          · rw [if_neg hik]; exact hab i
        have hd_lt : ∑ i : Fin (bvLen w), (b.val i - a'.val i) < d := by
          rw [← hd]
          refine Finset.sum_lt_sum (fun i _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
          · rw [ha'_val i]
            by_cases hik : i = k
            · subst hik; rw [if_pos rfl]; omega
            · rw [if_neg hik]
          · rw [ha'_val k, if_pos rfl]; omega
        exact Relation.ReflTransGen.head ⟨k, y, hbox, rfl, hfirst, fun _ => rfl⟩
          (ih _ hd_lt a' ha'_le rfl)
  · intro hrt
    induction hrt with
    | refl => intro i; exact le_refl _
    | @tail b1 c1 _ hstep ih =>
      rcases hstep with ⟨k, y, hbox, hbk, _, hupd⟩
      intro i
      refine le_trans (ih i) ?_
      rw [hupd i]
      by_cases hik : i = k
      · subst hik; rw [if_pos rfl]
        have := (firstGt_spec b1 hbox.1 hbox.2.2).2.1
        omega
      · rw [if_neg hik]

private lemma bvCovers_iff_bvRot {w : List Step} {δ : ℕ → ℕ} (a b : BV w δ) :
    (bvLE a b ∧ a ≠ b ∧ ∀ z : BV w δ, bvLE a z → a ≠ z → ¬ (bvLE z b ∧ z ≠ b)) ↔
      ∃ k y, BVRotAt k y a b := by
  constructor
  · rintro ⟨hab, hne, hcov⟩
    have hrt := (bvLE_iff_reflTransGen a b).mp hab
    cases Relation.ReflTransGen.cases_head hrt with
    | inl heq => exact False.elim (hne heq)
    | inr hstep_rest =>
      rcases hstep_rest with ⟨c, hstep, hrest⟩
      have hac : bvLE a c := (bvLE_iff_reflTransGen a c).mpr (Relation.ReflTransGen.single hstep)
      have hcb : bvLE c b := (bvLE_iff_reflTransGen c b).mpr hrest
      have hac_ne : a ≠ c := by
        rcases hstep with ⟨k, y, hbox, hbk, _, hupd⟩
        intro heq; subst heq
        have h1 := hupd k; rw [if_pos rfl] at h1
        have h2 : y < a.val (firstGt a k y) := (firstGt_spec a hbox.1 hbox.2.2).2.1
        omega
      have hcb_eq : c = b := by
        by_contra hne_cb
        exact hcov c hac hac_ne ⟨hcb, hne_cb⟩
      subst hcb_eq; exact hstep
  · rintro ⟨k, y, hbox, hbk, hfirst, hupd⟩
    have hspec := firstGt_spec a hbox.1 hbox.2.2
    have hlt_fg : y < a.val (firstGt a k y) := hspec.2.1
    have hab : bvLE a b := (bvLE_iff_reflTransGen a b).mpr
      (Relation.ReflTransGen.single ⟨k, y, hbox, hbk, hfirst, hupd⟩)
    have hne : a ≠ b := by
      intro heq; subst heq
      have h1 := hupd k; rw [if_pos rfl] at h1; omega
    refine ⟨hab, hne, ?_⟩
    intro z haz haz_ne ⟨hzb, hzb_ne⟩
    -- z agrees with a everywhere except k, and y < z.val k < a.val (firstGt a k y)!
    have hzk_gt : y < z.val k := by
      by_contra hle; push Not at hle
      apply haz_ne; rw [BV.ext_iff]; funext i
      by_cases hik : i = k
      · subst hik; have := haz i; omega
      · have h1 := haz i; have h2 := hzb i; rw [hupd i, if_neg hik] at h2; omega
    have hzk_lt : z.val k < a.val (firstGt a k y) := by
      by_contra hge; push Not at hge
      apply hzb_ne; rw [BV.ext_iff]; funext i
      by_cases hik : i = k
      · subst hik; have h1 := hzb i; have h2 := hupd i; rw [if_pos rfl] at h2; omega
      · have h1 := haz i; have h2 := hzb i; rw [hupd i, if_neg hik] at h2 ⊢; omega
    -- At j0 = firstGt a k y: z.val j0 = a.val j0 (since j0 ≠ k)!
    set j0 := firstGt a k y
    have hj0_ne : j0 ≠ k := Fin.ne_of_gt hspec.1
    have hzj0 : z.val j0 = a.val j0 := by
      have h1 := haz j0; have h2 := hzb j0; rw [hupd j0, if_neg hj0_ne] at h2; omega
    have hk_lt_pz : k.val < posN w δ (z.val k) := z.lt_posN_of_movable hbox.1
    have hj0_le_pz : j0.val ≤ posN w δ (z.val k) := by
      by_contra hgt; push Not at hgt
      have := hspec.2.2 ⟨posN w δ (z.val k), posN_lt_bvLen w δ (z.upper k)⟩ hk_lt_pz hgt
      rw [a.fixed (z.val k) (z.upper k)] at this; omega
    rcases eq_or_lt_of_le hj0_le_pz with heq | hlt
    · have : j0 = ⟨posN w δ (z.val k), posN_lt_bvLen w δ (z.upper k)⟩ := Fin.ext heq
      rw [this, a.fixed (z.val k) (z.upper k)] at hzk_lt; omega
    · have := z.nest k j0 hspec.1 hlt
      rw [hzj0] at this; omega

private noncomputable instance bvFintype {w : List Step} {δ : ℕ → ℕ} : Fintype (BV w δ) :=
  Fintype.ofInjective (fun b : BV w δ => fun i => (⟨b.val i, Nat.lt_succ_of_le (b.upper i)⟩ : Fin (northCount w + 1)))
    (fun _ _ h => BV.ext_iff.mpr (funext fun i => congrArg Fin.val (congrFun h i)))

private lemma bvMin_comm {w : List Step} {δ : ℕ → ℕ} (a b : BV w δ) : bvMin a b = bvMin b a := by
  rw [BV.ext_iff]; funext i; exact min_comm _ _

private lemma bvMin_assoc {w : List Step} {δ : ℕ → ℕ} (a b c : BV w δ) :
    bvMin (bvMin a b) c = bvMin a (bvMin b c) := by
  rw [BV.ext_iff]; funext i; exact min_assoc _ _ _

private lemma bvMin_idem {w : List Step} {δ : ℕ → ℕ} (a : BV w δ) : bvMin a a = a := by
  rw [BV.ext_iff]; funext i; exact min_self _

/-- Canonical join-irreducible `BV` for box `(k, y)`: componentwise minimum of `{z | y + 1 ≤ z.val k}`. -/
private noncomputable def JBox {w : List Step} {δ : ℕ → ℕ}
    (k : Fin (bvLen w)) (y : ℕ) (_hbox : IsBox w δ k y) : BV w δ :=
  letI : Std.Commutative (@bvMin w δ) := ⟨bvMin_comm⟩
  letI : Std.Associative (@bvMin w δ) := ⟨bvMin_assoc⟩
  (Finset.univ.filter fun z : BV w δ => y + 1 ≤ z.val k).fold bvMin (bvTop w δ) id

private lemma JBox_spec {w : List Step} {δ : ℕ → ℕ}
    {k : Fin (bvLen w)} {y : ℕ} (hbox : IsBox w δ k y) :
    y + 1 ≤ (JBox k y hbox).val k ∧
    ∀ z : BV w δ, y + 1 ≤ z.val k → bvLE (JBox k y hbox) z := by
  let _ : Std.Commutative (@bvMin w δ) := ⟨bvMin_comm⟩
  let _ : Std.Associative (@bvMin w δ) := ⟨bvMin_assoc⟩
  have htop_ge : y + 1 ≤ (bvTop w δ).val k := by
    have hnot : ¬ ∃ z ≤ northCount w, posN w δ z = k.val := by
      intro h; have := (isFixed_true_iff w δ k.val).mpr h; rw [hbox.1] at this; simp at this
    dsimp only [bvTop]; rw [dif_neg hnot]; exact hbox.2.2
  have hfold : ∀ (S : Finset (BV w δ)),
      (∀ z ∈ S, y + 1 ≤ z.val k) →
      y + 1 ≤ (S.fold bvMin (bvTop w δ) id).val k ∧
      ∀ z ∈ S, bvLE (S.fold bvMin (bvTop w δ) id) z := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨htop_ge, fun z hz => False.elim (Finset.notMem_empty z hz)⟩
    | @insert a S ha ih =>
      intro hall
      rw [Finset.fold_insert ha]
      obtain ⟨hge, hle⟩ := ih (fun z hz => hall z (Finset.mem_insert_of_mem hz))
      have ha_ge := hall a (Finset.mem_insert_self a S)
      refine ⟨le_min ha_ge hge, fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hzS
      · intro i; exact min_le_left _ _
      · intro i; exact le_trans (min_le_right _ _) (hle z hzS i)
  unfold JBox
  have hres := hfold (Finset.univ.filter fun z : BV w δ => y + 1 ≤ z.val k)
    (fun z hz => (Finset.mem_filter.mp hz).2)
  exact ⟨hres.1, fun z hz => hres.2 z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)⟩

private lemma bvLabel_iff_JBox {w : List Step} {δ : ℕ → ℕ}
    {a b : BV w δ} {k : Fin (bvLen w)} {y : ℕ} (hrot : BVRotAt k y a b) :
    (bvLE (JBox k y hrot.1) b ∧ ¬ bvLE (JBox k y hrot.1) a) ∧
    ∀ z : BV w δ, bvLE z b → ¬ bvLE z a → bvLE (JBox k y hrot.1) z := by
  obtain ⟨hbox, hbk, _, hupd⟩ := hrot
  obtain ⟨hJ_ge, hJ_min⟩ := JBox_spec hbox
  have hspec := firstGt_spec a hbox.1 hbox.2.2
  have hb_ge : y + 1 ≤ b.val k := by rw [hupd k, if_pos rfl]; have := hspec.2.1; omega
  refine ⟨⟨hJ_min b hb_ge, fun hle => by have := hle k; omega⟩, ?_⟩
  intro z hzb hza
  apply hJ_min z
  by_contra hlt; push Not at hlt
  apply hza; intro i
  by_cases hik : i = k
  · subst hik; omega
  · have := hzb i; rw [hupd i, if_neg hik] at this; exact this

/-! ### Section 4: Slow-Motion Rowmotion (`bvToggle`, `bvRow`) & Degree Identities -/

private def IsAscent {w : List Step} {δ : ℕ → ℕ} (b : BV w δ)
    (k : Fin (bvLen w)) (y : ℕ) : Prop :=
  IsBox w δ k y ∧ b.val k = y ∧ ∀ i : Fin (bvLen w), i.val < k.val → b.val i ≠ y

private def IsDescent {w : List Step} {δ : ℕ → ℕ} (b : BV w δ)
    (k : Fin (bvLen w)) (y : ℕ) : Prop :=
  IsBox w δ k y ∧ y < b.val k ∧
  (∀ i : Fin (bvLen w), i.val < k.val → b.val i ≠ y) ∧
  (∀ j : Fin (bvLen w), k.val < j.val → j.val < posN w δ y → b.val j ≤ y) ∧
  b.val (firstGt b k y) = b.val k

private instance {w : List Step} {δ : ℕ → ℕ} (b : BV w δ) (k : Fin (bvLen w)) (y : ℕ) :
    Decidable (IsAscent b k y) := by unfold IsAscent; infer_instance

private instance {w : List Step} {δ : ℕ → ℕ} (b : BV w δ) (k : Fin (bvLen w)) (y : ℕ) :
    Decidable (IsDescent b k y) := by unfold IsDescent; infer_instance

private lemma firstGt_congr {w : List Step} {δ : ℕ → ℕ} (a b : BV w δ)
    (k : Fin (bvLen w)) (y : ℕ)
    (hagree : ∀ j : Fin (bvLen w), k.val < j.val → a.val j = b.val j) :
    firstGt a k y = firstGt b k y := by
  have heq : (∃ j : ℕ, ∃ hj : j < bvLen w, k.val < j ∧ y < a.val ⟨j, hj⟩) ↔
      (∃ j : ℕ, ∃ hj : j < bvLen w, k.val < j ∧ y < b.val ⟨j, hj⟩) := by
    constructor <;> rintro ⟨j, hj, hkj, hlt⟩
    · exact ⟨j, hj, hkj, by rw [← hagree ⟨j, hj⟩ hkj]; exact hlt⟩
    · exact ⟨j, hj, hkj, by rw [hagree ⟨j, hj⟩ hkj]; exact hlt⟩
  unfold firstGt
  by_cases ha : ∃ j : ℕ, ∃ hj : j < bvLen w, k.val < j ∧ y < a.val ⟨j, hj⟩
  · have hb := heq.mp ha
    rw [dif_pos ha, dif_pos hb]
    apply Fin.ext
    dsimp only
    have hle1 : Nat.find ha ≤ Nat.find hb := by
      have hs := Nat.find_spec hb
      exact Nat.find_min' ha ⟨hs.1, hs.2.1, by rw [hagree ⟨Nat.find hb, hs.1⟩ hs.2.1]; exact hs.2.2⟩
    have hle2 : Nat.find hb ≤ Nat.find ha := by
      have hs := Nat.find_spec ha
      exact Nat.find_min' hb ⟨hs.1, hs.2.1, by rw [← hagree ⟨Nat.find ha, hs.1⟩ hs.2.1]; exact hs.2.2⟩
    omega
  · have hb : ¬ ∃ j : ℕ, ∃ hj : j < bvLen w, k.val < j ∧ y < b.val ⟨j, hj⟩ :=
      fun h => ha (heq.mpr h)
    rw [dif_neg ha, dif_neg hb]

private lemma isBox_lt_posN {w : List Step} {δ : ℕ → ℕ}
    {k : Fin (bvLen w)} {y : ℕ} (hbox : IsBox w δ k y) :
    k.val < posN w δ y := by
  obtain ⟨hr1, hrE, hck⟩ := colOf_movable_spec w δ k.isLt hbox.1
  have hxm := ((bMin_movable_le_iff w δ k.isLt hbox.1 (Nat.le_of_lt hbox.2.2)).mp hbox.2.1).2
  have hspec := (colToIdx_spec w δ hr1 hrE).2.2.2 y (Nat.le_of_lt hbox.2.2)
  rw [hck] at hspec
  exact hspec.mpr hxm

private def bvLower {w : List Step} {δ : ℕ → ℕ} (b : BV w δ)
    {k : Fin (bvLen w)} {y : ℕ} (hdesc : IsDescent b k y) : BV w δ where
  val i := if i = k then y else b.val i
  fixed z hz := by
    have hne : (⟨posN w δ z, posN_lt_bvLen w δ hz⟩ : Fin (bvLen w)) ≠ k := by
      intro h
      have h1 := isFixed_posN w δ hz
      have h2 : posN w δ z = k.val := congrArg Fin.val h
      rw [h2, hdesc.1.1] at h1; simp at h1
    rw [if_neg hne]; exact b.fixed z hz
  lower i := by
    by_cases hi : i = k
    · subst hi; rw [if_pos rfl]; exact hdesc.1.2.1
    · rw [if_neg hi]; exact b.lower i
  upper i := by
    by_cases hi : i = k
    · subst hi; rw [if_pos rfl]; exact Nat.le_of_lt hdesc.1.2.2
    · rw [if_neg hi]; exact b.upper i
  nest i j hij hj := by
    by_cases hi : i = k
    · subst hi; rw [if_pos rfl] at hj ⊢
      rw [if_neg (Fin.ne_of_gt hij)]
      exact hdesc.2.2.2.1 j hij hj
    · rw [if_neg hi] at hj ⊢
      have hle := b.nest i j hij hj
      by_cases hjk : j = k
      · subst hjk; rw [if_pos rfl]; have := hdesc.2.1; omega
      · rw [if_neg hjk]; exact hle

private lemma isAscent_iff_exists_bvRot {w : List Step} {δ : ℕ → ℕ}
    (b : BV w δ) (k : Fin (bvLen w)) (y : ℕ) :
    IsAscent b k y ↔ ∃ b' : BV w δ, BVRotAt k y b b' := by
  constructor
  · rintro ⟨hbox, hbk, hfirst⟩
    exact ⟨bvRaise b hbox hbk hfirst, hbox, hbk, hfirst, fun _ => rfl⟩
  · rintro ⟨_, hbox, hbk, hfirst, _⟩
    exact ⟨hbox, hbk, hfirst⟩

private lemma isDescent_iff_exists_bvRot {w : List Step} {δ : ℕ → ℕ}
    (b : BV w δ) (k : Fin (bvLen w)) (y : ℕ) :
    IsDescent b k y ↔ ∃ a : BV w δ, BVRotAt k y a b := by
  constructor
  · intro hdesc
    refine ⟨bvLower b hdesc, hdesc.1, by simp [bvLower], ?_, ?_⟩
    · intro i hik
      change (if i = k then y else b.val i) ≠ y
      rw [if_neg (Fin.ne_of_lt hik)]
      exact hdesc.2.2.1 i hik
    · intro i
      have hfg : firstGt (bvLower b hdesc) k y = firstGt b k y :=
        firstGt_congr _ _ k y fun j hkj => by
          change (if j = k then y else b.val j) = b.val j
          rw [if_neg (Fin.ne_of_gt hkj)]
      have hfg_ne : firstGt b k y ≠ k := Fin.ne_of_gt (firstGt_spec b hdesc.1.1 hdesc.1.2.2).1
      rw [hfg]
      by_cases hik : i = k
      · subst hik; rw [if_pos rfl]
        change b.val i = if firstGt b i y = i then y else b.val (firstGt b i y)
        rw [if_neg hfg_ne, hdesc.2.2.2.2]
      · rw [if_neg hik]
        change b.val i = if i = k then y else b.val i
        rw [if_neg hik]
  · rintro ⟨a, hbox, hak, hfirst, hupd⟩
    have hfg : firstGt b k y = firstGt a k y :=
      firstGt_congr b a k y fun j hkj => by rw [hupd j, if_neg (Fin.ne_of_gt hkj)]
    have hspec := firstGt_spec a hbox.1 hbox.2.2
    have hbk : b.val k = a.val (firstGt a k y) := by rw [hupd k, if_pos rfl]
    refine ⟨hbox, by have := hspec.2.1; omega, ?_, ?_, ?_⟩
    · intro i hik; rw [hupd i, if_neg (Fin.ne_of_lt hik)]; exact hfirst i hik
    · intro j hkj hj; rw [hupd j, if_neg (Fin.ne_of_gt hkj), ← hak]
      exact a.nest k j hkj (by rw [hak]; exact hj)
    · rw [hfg, hupd (firstGt a k y), if_neg (Fin.ne_of_gt hspec.1), hbk]

private lemma bvRot_unique_right {w : List Step} {δ : ℕ → ℕ}
    {k : Fin (bvLen w)} {y : ℕ} {a b₁ b₂ : BV w δ}
    (h1 : BVRotAt k y a b₁) (h2 : BVRotAt k y a b₂) : b₁ = b₂ := by
  rw [BV.ext_iff]; funext i; rw [h1.2.2.2 i, h2.2.2.2 i]

private lemma bvRot_unique_left {w : List Step} {δ : ℕ → ℕ}
    {k : Fin (bvLen w)} {y : ℕ} {a₁ a₂ b : BV w δ}
    (h1 : BVRotAt k y a₁ b) (h2 : BVRotAt k y a₂ b) : a₁ = a₂ := by
  rw [BV.ext_iff]; funext i
  by_cases hik : i = k
  · subst hik; rw [h1.2.1, h2.2.1]
  · have hb1 := h1.2.2.2 i; have hb2 := h2.2.2.2 i
    rw [if_neg hik] at hb1 hb2; omega

private lemma bvRot_unique_box {w : List Step} {δ : ℕ → ℕ}
    {k₁ k₂ : Fin (bvLen w)} {y₁ y₂ : ℕ} {a b : BV w δ}
    (h1 : BVRotAt k₁ y₁ a b) (h2 : BVRotAt k₂ y₂ a b) : k₁ = k₂ ∧ y₁ = y₂ := by
  have hk : k₁ = k₂ := by
    by_contra hne
    have h1k := h1.2.2.2 k₁; rw [if_pos rfl] at h1k
    have h2k := h2.2.2.2 k₁; rw [if_neg hne] at h2k
    have hlt := (firstGt_spec a h1.1.1 h1.1.2.2).2.1
    have := h1.2.1; omega
  subst hk
  exact ⟨rfl, h1.2.1.symm.trans h2.2.1⟩

private def bvToggleFun (w : List Step) (δ : ℕ → ℕ)
    (k : Fin (bvLen w)) (y : ℕ) (b : BV w δ) : BV w δ :=
  if ha : IsAscent b k y then
    bvRaise b ha.1 ha.2.1 ha.2.2
  else if hd : IsDescent b k y then
    bvLower b hd
  else b

private lemma bvToggleFun_of_ascent {w : List Step} {δ : ℕ → ℕ}
    {b : BV w δ} {k : Fin (bvLen w)} {y : ℕ} (ha : IsAscent b k y) :
    BVRotAt k y b (bvToggleFun w δ k y b) := by
  unfold bvToggleFun; rw [dif_pos ha]; exact ⟨ha.1, ha.2.1, ha.2.2, fun _ => rfl⟩

private lemma bvToggleFun_of_descent {w : List Step} {δ : ℕ → ℕ}
    {b : BV w δ} {k : Fin (bvLen w)} {y : ℕ} (hd : IsDescent b k y) :
    BVRotAt k y (bvToggleFun w δ k y b) b := by
  have hna : ¬ IsAscent b k y := fun ha => by have := hd.2.1; have := ha.2.1; omega
  unfold bvToggleFun; rw [dif_neg hna, dif_pos hd]
  obtain ⟨a, hrot⟩ := (isDescent_iff_exists_bvRot b k y).mp hd
  have heq : bvLower b hd = a := by
    rw [BV.ext_iff]; funext i
    by_cases hik : i = k
    · subst hik; change (if i = i then y else b.val i) = a.val i; rw [if_pos rfl]; exact hrot.2.1.symm
    · change (if i = k then y else b.val i) = a.val i
      rw [if_neg hik, hrot.2.2.2 i, if_neg hik]
  rw [heq]; exact hrot

private lemma bvToggleFun_of_neither {w : List Step} {δ : ℕ → ℕ}
    {b : BV w δ} {k : Fin (bvLen w)} {y : ℕ}
    (hna : ¬ IsAscent b k y) (hnd : ¬ IsDescent b k y) :
    bvToggleFun w δ k y b = b := by
  unfold bvToggleFun; rw [dif_neg hna, dif_neg hnd]

private lemma bvToggleFun_invol (w : List Step) (δ : ℕ → ℕ)
    (k : Fin (bvLen w)) (y : ℕ) (b : BV w δ) :
    bvToggleFun w δ k y (bvToggleFun w δ k y b) = b := by
  by_cases ha : IsAscent b k y
  · have hrot := bvToggleFun_of_ascent ha
    have hd : IsDescent (bvToggleFun w δ k y b) k y :=
      (isDescent_iff_exists_bvRot _ k y).mpr ⟨b, hrot⟩
    have hrot2 := bvToggleFun_of_descent hd
    exact bvRot_unique_left hrot2 hrot
  · by_cases hd : IsDescent b k y
    · have hrot := bvToggleFun_of_descent hd
      have ha' : IsAscent (bvToggleFun w δ k y b) k y :=
        (isAscent_iff_exists_bvRot _ k y).mpr ⟨b, hrot⟩
      have hrot2 := bvToggleFun_of_ascent ha'
      exact bvRot_unique_right hrot2 hrot
    · rw [bvToggleFun_of_neither ha hd, bvToggleFun_of_neither ha hd]

private lemma bvToggleFun_descent_iff (w : List Step) (δ : ℕ → ℕ)
    (k : Fin (bvLen w)) (y : ℕ) (b : BV w δ) :
    IsDescent (bvToggleFun w δ k y b) k y ↔ IsAscent b k y := by
  constructor
  · intro hd
    have hrot := bvToggleFun_of_descent hd
    rw [bvToggleFun_invol] at hrot
    exact (isAscent_iff_exists_bvRot b k y).mpr ⟨_, hrot⟩
  · intro ha
    exact (isDescent_iff_exists_bvRot _ k y).mpr ⟨b, bvToggleFun_of_ascent ha⟩

/-- Lexicographic order on boxes `(k, y)`: smaller `y`, or equal `y` and smaller `k`. -/
private def boxLt {w : List Step} (p q : Fin (bvLen w) × ℕ) : Prop :=
  p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1.val < q.1.val)

private lemma bvRot_preserves_higher_descent {w : List Step} {δ : ℕ → ℕ}
    {k k' : Fin (bvLen w)} {y y' : ℕ} {a b : BV w δ}
    (hrot : BVRotAt k y a b) (hlt : boxLt (k, y) (k', y')) :
    IsDescent a k' y' ↔ IsDescent b k' y' := by
  obtain ⟨hbox, hak, hfirst, hupd⟩ := hrot
  have hspec := firstGt_spec a hbox.1 hbox.2.2
  set j0 := firstGt a k y
  have hbk_eq : b.val k = a.val j0 := by rw [hupd k, if_pos rfl]
  have haj0_gt : y < a.val j0 := hspec.2.1
  rcases hlt with hy_lt | ⟨rfl, hk_lt⟩
  · -- Case y < y'
    rcases lt_trichotomy k.val k'.val with hkk' | hkk' | hk'k
    · -- Subcase k < k', y < y'
      have hne_k : k' ≠ k := Fin.ne_of_gt hkk'
      have hfg_eq : firstGt a k' y' = firstGt b k' y' :=
        firstGt_congr a b k' y' fun j hj => by
          rw [hupd j, if_neg (Fin.ne_of_gt (lt_trans hkk' hj))]
      have hbk' : b.val k' = a.val k' := by rw [hupd k', if_neg hne_k]
      constructor
      · rintro ⟨hbox', hgt', hfirst', hnest', hfg'⟩
        refine ⟨hbox', by omega, ?_, ?_, ?_⟩
        · intro i hik'
          by_cases hik : i = k
          · subst hik; rw [hbk_eq]; intro heq_y'
            -- a.val j0 = y' < a.val k', so j0 ≤ k', and j0 ≠ k' → j0 < k', contradicting hfirst'!
            have hj0_le : j0.val ≤ k'.val := by
              by_contra hgt; push Not at hgt
              have := hspec.2.2 k' hkk' hgt; omega
            rcases eq_or_lt_of_le hj0_le with heq | hlt
            · have : j0 = k' := Fin.ext heq; rw [this] at heq_y'; omega
            · exact hfirst' j0 hlt heq_y'
          · rw [hupd i, if_neg hik]; exact hfirst' i hik'
        · intro j hk'j hj
          rw [hupd j, if_neg (Fin.ne_of_gt (lt_trans hkk' hk'j))]
          exact hnest' j hk'j hj
        · rw [← hfg_eq, hupd (firstGt a k' y'),
            if_neg (Fin.ne_of_gt (lt_trans hkk' (firstGt_spec a hbox'.1 hbox'.2.2).1)), hbk', hfg']
      · rintro ⟨hbox', hgt', hfirst', hnest', hfg'⟩
        refine ⟨hbox', by omega, ?_, ?_, ?_⟩
        · intro i hik'
          by_cases hik : i = k
          · subst hik; omega
          · have := hfirst' i hik'; rw [hupd i, if_neg hik] at this; exact this
        · intro j hk'j hj
          have := hnest' j hk'j hj
          rw [hupd j, if_neg (Fin.ne_of_gt (lt_trans hkk' hk'j))] at this; exact this
        · have h1 := hfg'
          rw [← hfg_eq, hupd (firstGt a k' y'),
            if_neg (Fin.ne_of_gt (lt_trans hkk' (firstGt_spec a hbox'.1 hbox'.2.2).1)), hbk'] at h1
          exact h1
    · -- Subcase k = k', y < y': BOTH sides are false!
      have hk_eq : k = k' := Fin.ext hkk'
      subst hk_eq
      constructor
      · intro ha; have := ha.2.1; omega
      · intro hb
        -- y' < b.val k = a.val j0. Since k < posN y < posN y' and a[posN y'] = y' > y, j0 ≤ posN y'!
        have hlt_py' : k.val < posN w δ y' := isBox_lt_posN hb.1
        have hj0_le : j0.val ≤ posN w δ y' := by
          by_contra hgt; push Not at hgt
          have := hspec.2.2 ⟨posN w δ y', posN_lt_bvLen w δ (Nat.le_of_lt hb.1.2.2)⟩ hlt_py' hgt
          rw [a.fixed y' (Nat.le_of_lt hb.1.2.2)] at this; omega
        have hj0_lt : j0.val < posN w δ y' := by
          rcases eq_or_lt_of_le hj0_le with heq | hlt
          · exfalso
            have : j0 = ⟨posN w δ y', posN_lt_bvLen w δ (Nat.le_of_lt hb.1.2.2)⟩ := Fin.ext heq
            have h1 := hb.2.1; rw [hbk_eq, this, a.fixed y' (Nat.le_of_lt hb.1.2.2)] at h1; omega
          · exact hlt
        have hbj0 : b.val j0 = a.val j0 := by rw [hupd j0, if_neg (Fin.ne_of_gt hspec.1)]
        have hle := hb.2.2.2.1 j0 hspec.1 hj0_lt
        have := hb.2.1; omega
    · -- Subcase k' < k, y < y'
      have hne_k : k' ≠ k := Fin.ne_of_lt hk'k
      have hbk' : b.val k' = a.val k' := by rw [hupd k', if_neg hne_k]
      -- First prove: b.val (firstGt b k' y') = a.val (firstGt a k' y') (assuming IsBox k' y')!
      have hfg_val : ∀ (hbox' : IsBox w δ k' y'),
          b.val (firstGt b k' y') = a.val (firstGt a k' y') := by
        intro hbox'
        set ga := firstGt a k' y'
        set gb := firstGt b k' y'
        have hsa := firstGt_spec a hbox'.1 hbox'.2.2
        have hsb := firstGt_spec b hbox'.1 hbox'.2.2
        have hsa_gt : y' < a.val ga := hsa.2.1
        have hsb_gt : y' < b.val gb := hsb.2.1
        rcases lt_trichotomy ga.val k.val with hlt_k | heq_k | hgt_k
        · -- ga < k: a and b agree on (k', ga], so gb = ga!
          have hgb_le : gb.val ≤ ga.val := by
            by_contra hgt; push Not at hgt
            have h1 := hsb.2.2 ga hsa.1 hgt
            rw [hupd ga, if_neg (Fin.ne_of_lt hlt_k)] at h1; omega
          have hga_le : ga.val ≤ gb.val := by
            by_contra hgt; push Not at hgt
            have h1 := hsa.2.2 gb hsb.1 hgt
            have h2 : b.val gb = a.val gb := by
              rw [hupd gb, if_neg (Fin.ne_of_lt (lt_trans hgt hlt_k))]
            omega
          have heq : gb = ga := Fin.ext (by omega)
          rw [heq, hupd ga, if_neg (Fin.ne_of_lt hlt_k)]
        · -- ga = k impossible since a.val k = y < y' < a.val ga!
          have hga_k : ga = k := Fin.ext heq_k
          rw [hga_k] at hsa_gt; omega
        · -- k < ga
          by_cases hc_le : a.val j0 ≤ y'
          · -- b.val k = a.val j0 ≤ y', so gb = ga!
            have hgb_le : gb.val ≤ ga.val := by
              by_contra hgt; push Not at hgt
              have h1 := hsb.2.2 ga hsa.1 hgt
              rw [hupd ga, if_neg (Fin.ne_of_gt hgt_k)] at h1; omega
            have hga_le : ga.val ≤ gb.val := by
              by_contra hgt; push Not at hgt
              have h1 := hsa.2.2 gb hsb.1 hgt
              by_cases hgbk : gb = k
              · rw [hgbk, hbk_eq] at hsb_gt; omega
              · rw [hupd gb, if_neg hgbk] at hsb_gt; omega
            have heq : gb = ga := Fin.ext (by omega)
            rw [heq, hupd ga, if_neg (Fin.ne_of_gt hgt_k)]
          · -- y' < a.val j0 = b.val k, so gb = k AND ga = j0!
            have hgb_eq : gb = k := by
              apply Fin.ext
              have hle1 : gb.val ≤ k.val := by
                by_contra hgt; push Not at hgt
                have h1 := hsb.2.2 k hk'k hgt; rw [hbk_eq] at h1; omega
              have hle2 : k.val ≤ gb.val := by
                by_contra hlt; push Not at hlt
                have h1 := hsa.2.2 gb hsb.1 (lt_trans hlt hgt_k)
                have h2 := hsb_gt; rw [hupd gb, if_neg (Fin.ne_of_lt hlt)] at h2; omega
              omega
            have hga_eq : ga = j0 := by
              apply Fin.ext
              have hle1 : ga.val ≤ j0.val := by
                by_contra hgt; push Not at hgt
                have h1 := hsa.2.2 j0 (lt_trans hk'k hspec.1) hgt; omega
              have hle2 : j0.val ≤ ga.val := by
                by_contra hlt; push Not at hlt
                have h1 := hspec.2.2 ga hgt_k hlt; omega
              omega
            rw [hgb_eq, hga_eq, hbk_eq]
      constructor
      · rintro ⟨hbox', hgt', hfirst', hnest', hfg'⟩
        refine ⟨hbox', by omega, ?_, ?_, ?_⟩
        · intro i hik'; rw [hupd i, if_neg (Fin.ne_of_lt (lt_trans hik' hk'k))]; exact hfirst' i hik'
        · intro j hk'j hj
          by_cases hjk : j = k
          · subst hjk; rw [hbk_eq]
            have hj0_le : j0.val ≤ posN w δ y' := by
              by_contra hgt; push Not at hgt
              have := hspec.2.2 ⟨posN w δ y', posN_lt_bvLen w δ (Nat.le_of_lt hbox'.2.2)⟩ hj hgt
              rw [a.fixed y' (Nat.le_of_lt hbox'.2.2)] at this; omega
            rcases eq_or_lt_of_le hj0_le with heq | hlt
            · have : j0 = ⟨posN w δ y', posN_lt_bvLen w δ (Nat.le_of_lt hbox'.2.2)⟩ := Fin.ext heq
              rw [this, a.fixed y' (Nat.le_of_lt hbox'.2.2)]
            · exact hnest' j0 (lt_trans hk'j hspec.1) hlt
          · rw [hupd j, if_neg hjk]; exact hnest' j hk'j hj
        · rw [hfg_val hbox', hbk', hfg']
      · rintro ⟨hbox', hgt', hfirst', hnest', hfg'⟩
        refine ⟨hbox', by omega, ?_, ?_, ?_⟩
        · intro i hik'
          have := hfirst' i hik'
          rw [hupd i, if_neg (Fin.ne_of_lt (lt_trans hik' hk'k))] at this; exact this
        · intro j hk'j hj
          by_cases hjk : j = k
          · subst hjk; omega
          · have := hnest' j hk'j hj; rw [hupd j, if_neg hjk] at this; exact this
        · rw [← hfg_val hbox', ← hbk', hfg']
  · -- Case y' = y and k < k': BOTH sides are false!
    have hlt_a : ∀ (hb : IsBox w δ k' y), a.val k' ≤ y := fun hb => by
      rw [← hak]; exact a.nest k k' hk_lt (by rw [hak]; exact isBox_lt_posN hb)
    constructor
    · intro ha; have := hlt_a ha.1; have := ha.2.1; omega
    · intro hb
      have h1 := hlt_a hb.1
      have h2 := hb.2.1
      rw [hupd k', if_neg (Fin.ne_of_gt hk_lt)] at h2; omega

private lemma bvRot_preserves_lower_ascent {w : List Step} {δ : ℕ → ℕ}
    {k k' : Fin (bvLen w)} {y y' : ℕ} {a b : BV w δ}
    (hrot : BVRotAt k y a b) (hlt : boxLt (k', y') (k, y)) :
    IsAscent a k' y' ↔ IsAscent b k' y' := by
  obtain ⟨hbox, hak, hfirst, hupd⟩ := hrot
  have hbk_gt : y < b.val k := by
    rw [hupd k, if_pos rfl]; exact (firstGt_spec a hbox.1 hbox.2.2).2.1
  rcases hlt with hy_lt | ⟨rfl, hk_lt⟩
  · -- y' < y: neither a.val k nor b.val k equals y'!
    have hiff : ∀ i : Fin (bvLen w), a.val i = y' ↔ b.val i = y' := by
      intro i
      by_cases hik : i = k
      · subst hik; constructor <;> intro h <;> omega
      · rw [hupd i, if_neg hik]
    unfold IsAscent
    constructor
    · rintro ⟨hb', heq, hf⟩
      exact ⟨hb', (hiff k').mp heq, fun i hi h => hf i hi ((hiff i).mpr h)⟩
    · rintro ⟨hb', heq, hf⟩
      exact ⟨hb', (hiff k').mpr heq, fun i hi h => hf i hi ((hiff i).mp h)⟩
  · -- y' = y and k' < k: both false since a.val k' ≠ y and b.val k' = a.val k' ≠ y!
    have hne := hfirst k' hk_lt
    have hbk' : b.val k' = a.val k' := by rw [hupd k', if_neg (Fin.ne_of_lt hk_lt)]
    constructor
    · intro ha; exact False.elim (hne ha.2.1)
    · intro hb; exact False.elim (hne (hbk'.symm.trans hb.2.1))

private lemma bvToggleFun_preserves_higher_descent {w : List Step} {δ : ℕ → ℕ}
    {k k' : Fin (bvLen w)} {y y' : ℕ} (b : BV w δ)
    (hlt : boxLt (k, y) (k', y')) :
    IsDescent (bvToggleFun w δ k y b) k' y' ↔ IsDescent b k' y' := by
  by_cases ha : IsAscent b k y
  · exact (bvRot_preserves_higher_descent (bvToggleFun_of_ascent ha) hlt).symm
  · by_cases hd : IsDescent b k y
    · exact bvRot_preserves_higher_descent (bvToggleFun_of_descent hd) hlt
    · rw [bvToggleFun_of_neither ha hd]

private lemma bvToggleFun_preserves_lower_ascent {w : List Step} {δ : ℕ → ℕ}
    {k k' : Fin (bvLen w)} {y y' : ℕ} (b : BV w δ)
    (hlt : boxLt (k', y') (k, y)) :
    IsAscent (bvToggleFun w δ k y b) k' y' ↔ IsAscent b k' y' := by
  by_cases ha : IsAscent b k y
  · exact (bvRot_preserves_lower_ascent (bvToggleFun_of_ascent ha) hlt).symm
  · by_cases hd : IsDescent b k y
    · exact bvRot_preserves_lower_ascent (bvToggleFun_of_descent hd) hlt
    · rw [bvToggleFun_of_neither ha hd]

private def bvToggleListFun (w : List Step) (δ : ℕ → ℕ)
    (L : List (Fin (bvLen w) × ℕ)) (b : BV w δ) : BV w δ :=
  L.foldl (fun cur p => bvToggleFun w δ p.1 p.2 cur) b

private lemma bvToggleListFun_nil (w : List Step) (δ : ℕ → ℕ) (b : BV w δ) :
    bvToggleListFun w δ [] b = b := rfl

private lemma bvToggleListFun_cons (w : List Step) (δ : ℕ → ℕ)
    (p : Fin (bvLen w) × ℕ) (L : List (Fin (bvLen w) × ℕ)) (b : BV w δ) :
    bvToggleListFun w δ (p :: L) b = bvToggleListFun w δ L (bvToggleFun w δ p.1 p.2 b) := rfl

private lemma bvToggleListFun_append (w : List Step) (δ : ℕ → ℕ)
    (L₁ L₂ : List (Fin (bvLen w) × ℕ)) (b : BV w δ) :
    bvToggleListFun w δ (L₁ ++ L₂) b = bvToggleListFun w δ L₂ (bvToggleListFun w δ L₁ b) :=
  List.foldl_append

private lemma bvToggleListFun_reverse_cancel (w : List Step) (δ : ℕ → ℕ)
    (L : List (Fin (bvLen w) × ℕ)) (b : BV w δ) :
    bvToggleListFun w δ L.reverse (bvToggleListFun w δ L b) = b := by
  induction L generalizing b with
  | nil => rfl
  | cons p L ih =>
    rw [List.reverse_cons, bvToggleListFun_append, bvToggleListFun_cons w δ p L, ih,
      bvToggleListFun_cons, bvToggleListFun_nil, bvToggleFun_invol]

private def bvToggleList (w : List Step) (δ : ℕ → ℕ)
    (L : List (Fin (bvLen w) × ℕ)) : Equiv.Perm (BV w δ) where
  toFun := bvToggleListFun w δ L
  invFun := bvToggleListFun w δ L.reverse
  left_inv := bvToggleListFun_reverse_cancel w δ L
  right_inv b := by
    have := bvToggleListFun_reverse_cancel w δ L.reverse b
    rwa [List.reverse_reverse] at this

/-- Reading-order invariant for toggling any strictly `boxLt`-decreasing list `L` of boxes. -/
private lemma bvToggleListFun_inv {w : List Step} {δ : ℕ → ℕ}
    (L : List (Fin (bvLen w) × ℕ)) (hsort : L.Pairwise (fun p q => boxLt q p))
    (b0 : BV w δ) :
    (∀ p ∈ L, IsDescent (bvToggleListFun w δ L b0) p.1 p.2 ↔ IsAscent b0 p.1 p.2) ∧
    (∀ q : Fin (bvLen w) × ℕ, (∀ p ∈ L, boxLt q p) →
      (IsAscent (bvToggleListFun w δ L b0) q.1 q.2 ↔ IsAscent b0 q.1 q.2)) ∧
    (∀ q : Fin (bvLen w) × ℕ, (∀ p ∈ L, boxLt p q) →
      (IsDescent (bvToggleListFun w δ L b0) q.1 q.2 ↔ IsDescent b0 q.1 q.2)) := by
  induction L generalizing b0 with
  | nil =>
    simp only [bvToggleListFun_nil]
    exact ⟨fun _ h => by simp at h, fun _ _ => trivial, fun _ _ => trivial⟩
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hsort
    obtain ⟨hhd, htl⟩ := hsort
    set b1 := bvToggleFun w δ hd.1 hd.2 b0
    obtain ⟨ih_in, ih_lo, ih_hi⟩ := ih htl b1
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [bvToggleListFun_cons]
      rcases List.mem_cons.mp hp with rfl | hptl
      · rw [ih_hi p hhd]
        exact bvToggleFun_descent_iff w δ p.1 p.2 b0
      · rw [ih_in p hptl]
        exact bvToggleFun_preserves_lower_ascent b0 (hhd p hptl)
    · intro q hq
      rw [bvToggleListFun_cons, ih_lo q (fun p hp => hq p (List.mem_cons_of_mem hd hp))]
      exact bvToggleFun_preserves_lower_ascent b0 (hq hd List.mem_cons_self)
    · intro q hq
      rw [bvToggleListFun_cons, ih_hi q (fun p hp => hq p (List.mem_cons_of_mem hd hp))]
      exact bvToggleFun_preserves_higher_descent b0 (hq hd List.mem_cons_self)

private def rowBoxes (w : List Step) (δ : ℕ → ℕ) (y : ℕ) : List (Fin (bvLen w) × ℕ) :=
  ((List.finRange (bvLen w)).reverse.filter (fun k => decide (IsBox w δ k y))).map (fun k => (k, y))

private def boxesInRange (w : List Step) (δ : ℕ → ℕ) (lo hi : ℕ) : List (Fin (bvLen w) × ℕ) :=
  ((List.range (hi - lo)).reverse.map (fun d => lo + d)).flatMap (rowBoxes w δ)

private def boxOrder (w : List Step) (δ : ℕ → ℕ) : List (Fin (bvLen w) × ℕ) :=
  boxesInRange w δ 0 (northCount w)

private def bvRow (w : List Step) (δ : ℕ → ℕ) : Equiv.Perm (BV w δ) :=
  bvToggleList w δ (boxOrder w δ)

private lemma mem_rowBoxes_iff (w : List Step) (δ : ℕ → ℕ) (y : ℕ) (p : Fin (bvLen w) × ℕ) :
    p ∈ rowBoxes w δ y ↔ p.2 = y ∧ IsBox w δ p.1 y := by
  unfold rowBoxes
  simp only [List.mem_map, List.mem_filter, List.mem_reverse, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨rfl, hk⟩
  · rintro ⟨h2, hb⟩; exact ⟨p.1, hb, Prod.ext rfl h2.symm⟩

private lemma mem_boxesInRange_iff (w : List Step) (δ : ℕ → ℕ) (lo hi : ℕ)
    (p : Fin (bvLen w) × ℕ) :
    p ∈ boxesInRange w δ lo hi ↔ lo ≤ p.2 ∧ p.2 < hi ∧ IsBox w δ p.1 p.2 := by
  unfold boxesInRange
  simp only [List.mem_flatMap, List.mem_map, List.mem_reverse, List.mem_range, mem_rowBoxes_iff]
  constructor
  · rintro ⟨y, ⟨d, hd, rfl⟩, h2, hb⟩
    rw [h2]
    exact ⟨by omega, by omega, hb⟩
  · rintro ⟨hlo, hhi, hb⟩
    exact ⟨p.2, ⟨p.2 - lo, by omega, by omega⟩, rfl, hb⟩

private lemma boxesInRange_split (w : List Step) (δ : ℕ → ℕ) {lo mid hi : ℕ}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    boxesInRange w δ lo hi = boxesInRange w δ mid hi ++ boxesInRange w δ lo mid := by
  unfold boxesInRange
  rw [← List.flatMap_append]
  congr 1
  have hrange : List.range (hi - lo) = List.range (mid - lo) ++ (List.range (hi - mid)).map (fun d => (mid - lo) + d) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_range]
      by_cases him : i < mid - lo
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  rw [hrange, List.reverse_append, List.map_append]
  congr 1
  rw [List.map_reverse, List.map_map, List.map_reverse]
  congr 1
  apply List.map_congr_left
  intro d _; dsimp only [Function.comp_apply]; omega

private lemma pairwise_rowBoxes (w : List Step) (δ : ℕ → ℕ) (y : ℕ) :
    (rowBoxes w δ y).Pairwise (fun p q => boxLt q p) := by
  unfold rowBoxes
  rw [List.pairwise_map]
  have hrev : (List.finRange (bvLen w)).reverse.Pairwise (fun a b => b.val < a.val) := by
    rw [List.pairwise_reverse]
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [hij]
  exact (hrev.filter _).imp fun h => Or.inr ⟨rfl, h⟩

private lemma pairwise_boxesInRange (w : List Step) (δ : ℕ → ℕ) (lo hi : ℕ) :
    (boxesInRange w δ lo hi).Pairwise (fun p q => boxLt q p) := by
  unfold boxesInRange
  rw [List.pairwise_flatMap]
  refine ⟨fun y _ => pairwise_rowBoxes w δ y, ?_⟩
  have hrev : ((List.range (hi - lo)).reverse.map (fun d => lo + d)).Pairwise (fun a b => b < a) := by
    rw [List.pairwise_map]
    rw [List.pairwise_reverse]
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range]; omega
  refine hrev.imp_of_mem ?_
  intro a b _ _ hab p hp q hq
  rw [mem_rowBoxes_iff] at hp hq
  exact Or.inl (by omega)

private lemma bvRow_descent_iff_ascent {w : List Step} {δ : ℕ → ℕ}
    (b : BV w δ) (k : Fin (bvLen w)) (y : ℕ) :
    IsDescent (bvRow w δ b) k y ↔ IsAscent b k y := by
  by_cases hbox : IsBox w δ k y
  · have hmem : (k, y) ∈ boxOrder w δ :=
      (mem_boxesInRange_iff w δ 0 (northCount w) (k, y)).mpr ⟨Nat.zero_le _, hbox.2.2, hbox⟩
    exact (bvToggleListFun_inv (boxOrder w δ) (pairwise_boxesInRange w δ 0 (northCount w)) b).1 (k, y) hmem
  · constructor <;> intro h <;> exact False.elim (hbox h.1)

private noncomputable def bvUpDegree {w : List Step} {δ : ℕ → ℕ} (b : BV w δ) : ℕ := by
  classical
  exact (Finset.univ.filter fun b' : BV w δ => ∃ k y, BVRotAt k y b b').card

private noncomputable def bvDownDegree {w : List Step} {δ : ℕ → ℕ} (b : BV w δ) : ℕ := by
  classical
  exact (Finset.univ.filter fun a : BV w δ => ∃ k y, BVRotAt k y a b).card

private lemma bvUpDegree_eq_card_vals {w : List Step} {δ : ℕ → ℕ} (b : BV w δ) :
    bvUpDegree b = ((Finset.range (northCount w)).filter
      (fun y => ∃ i ∈ movableIndices w δ, b.val i = y)).card := by
  classical
  unfold bvUpDegree
  refine Finset.card_bij
    (fun b' hb' =>
      let h : ∃ k y, BVRotAt k y b b' := (Finset.mem_filter.mp hb').2
      (Classical.choose (Classical.choose_spec h)))
    ?_ ?_ ?_
  · intro b' hb'
    have h := (Finset.mem_filter.mp hb').2
    set k := Classical.choose h
    set y := Classical.choose (Classical.choose_spec h)
    have hrot : BVRotAt k y b b' := Classical.choose_spec (Classical.choose_spec h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrot.1.2.2,
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrot.1.1⟩, hrot.2.1⟩⟩
  · intro b1 hb1 b2 hb2 heq
    have h1 := (Finset.mem_filter.mp hb1).2
    have h2 := (Finset.mem_filter.mp hb2).2
    set k1 := Classical.choose h1
    set y1 := Classical.choose (Classical.choose_spec h1)
    have hrot1 : BVRotAt k1 y1 b b1 := Classical.choose_spec (Classical.choose_spec h1)
    set k2 := Classical.choose h2
    set y2 := Classical.choose (Classical.choose_spec h2)
    have hrot2 : BVRotAt k2 y2 b b2 := Classical.choose_spec (Classical.choose_spec h2)
    have hk_eq : k1 = k2 := by
      rcases lt_trichotomy k1.val k2.val with hlt | hEq | hgt
      · exfalso; exact hrot2.2.2.1 k1 hlt (hrot1.2.1.trans heq)
      · exact Fin.ext hEq
      · exfalso; exact hrot1.2.2.1 k2 hgt (hrot2.2.1.trans heq.symm)
    rw [hk_eq, heq] at hrot1
    exact bvRot_unique_right hrot1 hrot2
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨hy_lt, i0, hi0_mov, hi0_val⟩ := hy
    have hne : ((movableIndices w δ).filter (fun i => b.val i = y)).Nonempty :=
      ⟨i0, Finset.mem_filter.mpr ⟨hi0_mov, hi0_val⟩⟩
    set k := ((movableIndices w δ).filter (fun i => b.val i = y)).min' hne
    have hk_mem := Finset.min'_mem _ hne
    have hk_mov : isFixed w δ k.val = false :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hk_mem).1).2
    have hbk : b.val k = y := (Finset.mem_filter.mp hk_mem).2
    have hfirst : ∀ i : Fin (bvLen w), i.val < k.val → b.val i ≠ y := by
      intro i hik heq
      by_cases hf : isFixed w δ i.val = true
      · obtain ⟨z, hz, hz_eq⟩ := (isFixed_true_iff w δ i.val).mp hf
        have hzy : z = y := by
          have hi_eq : i = ⟨posN w δ z, posN_lt_bvLen w δ hz⟩ := Fin.ext hz_eq.symm
          rw [hi_eq, b.fixed z hz] at heq; exact heq
        subst hzy
        have := b.lt_posN_of_movable hk_mov
        rw [hbk, hz_eq] at this; omega
      · have hm : isFixed w δ i.val = false := by cases h' : isFixed w δ i.val <;> simp_all
        have hi_in : i ∈ (movableIndices w δ).filter (fun j => b.val j = y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, heq⟩
        exact absurd hik (not_lt_of_ge (Finset.min'_le _ i hi_in))
    have hbox : IsBox w δ k y := ⟨hk_mov, le_trans (b.lower k) (le_of_eq hbk), hy_lt⟩
    let b' := bvRaise b hbox hbk hfirst
    have hrot : BVRotAt k y b b' := ⟨hbox, hbk, hfirst, fun _ => rfl⟩
    have hb'_in : b' ∈ Finset.univ.filter fun x : BV w δ => ∃ k' y', BVRotAt k' y' b x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, y, hrot⟩⟩
    refine ⟨b', hb'_in, ?_⟩
    dsimp only
    have h := (Finset.mem_filter.mp hb'_in).2
    have hrot' : BVRotAt (Classical.choose h) (Classical.choose (Classical.choose_spec h)) b b' :=
      Classical.choose_spec (Classical.choose_spec h)
    exact (bvRot_unique_box hrot' hrot).2

private lemma bvDownDegree_eq_bvUpDegree_symm {w : List Step} {δ : ℕ → ℕ} (b : BV w δ) :
    bvDownDegree b = bvUpDegree ((bvRow w δ).symm b) := by
  classical
  set a0 := (bvRow w δ).symm b
  have hb_eq : bvRow w δ a0 = b := (bvRow w δ).apply_symm_apply b
  unfold bvDownDegree bvUpDegree
  refine Finset.card_bij
    (fun a ha =>
      let h : ∃ k y, BVRotAt k y a b := (Finset.mem_filter.mp ha).2
      let k := Classical.choose h
      let y := Classical.choose (Classical.choose_spec h)
      bvToggleFun w δ k y a0)
    ?_ ?_ ?_
  · intro a ha
    have h := (Finset.mem_filter.mp ha).2
    set k := Classical.choose h
    set y := Classical.choose (Classical.choose_spec h)
    have hrot : BVRotAt k y a b := Classical.choose_spec (Classical.choose_spec h)
    have hdesc : IsDescent b k y := (isDescent_iff_exists_bvRot b k y).mpr ⟨a, hrot⟩
    rw [← hb_eq] at hdesc
    have hasc : IsAscent a0 k y := (bvRow_descent_iff_ascent a0 k y).mp hdesc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, y, bvToggleFun_of_ascent hasc⟩⟩
  · intro a1 ha1 a2 ha2 heq
    have h1 := (Finset.mem_filter.mp ha1).2
    have h2 := (Finset.mem_filter.mp ha2).2
    set k1 := Classical.choose h1
    set y1 := Classical.choose (Classical.choose_spec h1)
    have hrot1 : BVRotAt k1 y1 a1 b := Classical.choose_spec (Classical.choose_spec h1)
    set k2 := Classical.choose h2
    set y2 := Classical.choose (Classical.choose_spec h2)
    have hrot2 : BVRotAt k2 y2 a2 b := Classical.choose_spec (Classical.choose_spec h2)
    have hasc1 : IsAscent a0 k1 y1 :=
      (bvRow_descent_iff_ascent a0 k1 y1).mp (hb_eq.symm ▸ (isDescent_iff_exists_bvRot b k1 y1).mpr ⟨a1, hrot1⟩)
    have hasc2 : IsAscent a0 k2 y2 :=
      (bvRow_descent_iff_ascent a0 k2 y2).mp (hb_eq.symm ▸ (isDescent_iff_exists_bvRot b k2 y2).mpr ⟨a2, hrot2⟩)
    have hr1 := bvToggleFun_of_ascent hasc1
    have hr2 := bvToggleFun_of_ascent hasc2
    dsimp only at heq
    rw [heq] at hr1
    obtain ⟨hk_eq, hy_eq⟩ := bvRot_unique_box hr1 hr2
    rw [hk_eq, hy_eq] at hrot1
    exact bvRot_unique_left hrot1 hrot2
  · intro b' hb'
    have h := (Finset.mem_filter.mp hb').2
    obtain ⟨k, y, hrot⟩ := h
    have hasc : IsAscent a0 k y := (isAscent_iff_exists_bvRot a0 k y).mpr ⟨b', hrot⟩
    have hdesc : IsDescent b k y := by
      rw [← hb_eq]; exact (bvRow_descent_iff_ascent a0 k y).mpr hasc
    let a := bvToggleFun w δ k y b
    have hrota : BVRotAt k y a b := bvToggleFun_of_descent hdesc
    have ha_in : a ∈ Finset.univ.filter fun x : BV w δ => ∃ k' y', BVRotAt k' y' x b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, y, hrota⟩⟩
    refine ⟨a, ha_in, ?_⟩
    dsimp only
    have h' := (Finset.mem_filter.mp ha_in).2
    have hrota' : BVRotAt (Classical.choose h') (Classical.choose (Classical.choose_spec h')) a b :=
      Classical.choose_spec (Classical.choose_spec h')
    obtain ⟨hk_eq, hy_eq⟩ := bvRot_unique_box hrota' hrota
    have hcongr : bvToggleFun w δ (Classical.choose h') (Classical.choose (Classical.choose_spec h')) a0 =
        bvToggleFun w δ k y a0 := by
      have hfn : ∀ (k1 k2 : Fin (bvLen w)) (y1 y2 : ℕ), k1 = k2 → y1 = y2 →
          bvToggleFun w δ k1 y1 a0 = bvToggleFun w δ k2 y2 a0 :=
        fun _ _ _ _ h1 h2 => by subst h1; subst h2; rfl
      exact hfn _ _ _ _ hk_eq hy_eq
    rw [hcongr]
    exact bvRot_unique_right (bvToggleFun_of_ascent hasc) hrot

/-! ### Section 5A: Upper Sub-Structure, `LUpper`, `distRow`, and `tauUp` -/

private def decDelta (δ : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  fun i => if i = k then δ k - 1 else δ i

private lemma isIncrement_decDelta {w : List Step} {δ : ℕ → ℕ}
    (hδ : IsIncrement w δ) (k : ℕ) :
    IsIncrement w (decDelta δ k) := by
  intro i hi1 hin
  unfold decDelta
  split_ifs with h
  · subst h; have := hδ i hi1 hin; omega
  · exact hδ i hi1 hin

private lemma xMin_dec_ge {w : List Step} {δ : ℕ → ℕ} {k y : ℕ} (hky : k ≤ y) :
    xMin w (decDelta δ k) y = xMin w δ y := by
  unfold xMin decDelta
  refine Finset.sum_congr rfl fun i hi => ?_
  have := (Finset.mem_Icc.mp hi).1
  rw [if_neg (by omega)]

private lemma xMax_dec_ge {w : List Step} {δ : ℕ → ℕ} {k y : ℕ} (hky : k ≤ y) :
    xMax w (decDelta δ k) y = xMax w δ y := by
  unfold xMax decDelta
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have := (Finset.mem_Icc.mp hi).1
  rw [if_neg (by omega)]

private lemma posN_dec_ge {w : List Step} {δ : ℕ → ℕ} {k y : ℕ} (hky : k ≤ y) :
    posN w (decDelta δ k) y = posN w δ y := by
  unfold posN; rw [xMax_dec_ge hky]

private lemma xMax_eq_eastCount_of_tail_zero {w : List Step} {δ : ℕ → ℕ} {k : ℕ}
    (htail : ∀ i, k < i → i ≤ northCount w → δ i = 0) {y : ℕ} (hky : k ≤ y) :
    xMax w δ y = eastCount w := by
  unfold xMax
  have h0 : ∑ i ∈ Finset.Icc (y + 1) (northCount w), δ i = 0 :=
    Finset.sum_eq_zero fun i hi => htail i (by have := (Finset.mem_Icc.mp hi).1; omega)
      (Finset.mem_Icc.mp hi).2
  rw [h0, Nat.sub_zero]

private lemma posN_eq_eastCount_add_of_tail_zero {w : List Step} {δ : ℕ → ℕ} {k : ℕ}
    (htail : ∀ i, k < i → i ≤ northCount w → δ i = 0) {y : ℕ} (hky : k ≤ y) :
    posN w δ y = eastCount w + y := by
  unfold posN; rw [xMax_eq_eastCount_of_tail_zero htail hky]

private lemma xMin_dec_lt {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k y : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k) (hyk : y < k) :
    xMin w (decDelta δ k) y = xMin w δ y + 1 := by
  unfold xMin
  have hk_mem : k ∈ Finset.Icc (y + 1) (northCount w) := Finset.mem_Icc.mpr ⟨by omega, hkn⟩
  rw [← Finset.add_sum_erase _ _ hk_mem, ← Finset.add_sum_erase _ _ hk_mem]
  have hrest : ∑ i ∈ (Finset.Icc (y + 1) (northCount w)).erase k, (eastAfter w i - decDelta δ k i) =
      ∑ i ∈ (Finset.Icc (y + 1) (northCount w)).erase k, (eastAfter w i - δ i) :=
    Finset.sum_congr rfl fun i hi => by
      have hne : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [decDelta, hne]
  rw [hrest]
  have hle : δ k ≤ eastAfter w k := hδ k hk1 hkn
  simp only [decDelta, ite_true]
  omega

private lemma xMax_dec_lt {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k y : ℕ} (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k) (hyk : y < k) :
    xMax w (decDelta δ k) y = xMax w δ y + 1 := by
  unfold xMax
  have hk_mem : k ∈ Finset.Icc (y + 1) (northCount w) := Finset.mem_Icc.mpr ⟨by omega, hkn⟩
  have hle := sum_delta_le_eastCount hδ y
  have hsum : ∑ i ∈ Finset.Icc (y + 1) (northCount w), decDelta δ k i + 1 =
      ∑ i ∈ Finset.Icc (y + 1) (northCount w), δ i := by
    rw [← Finset.add_sum_erase _ _ hk_mem, ← Finset.add_sum_erase _ _ hk_mem]
    have hrest : ∑ i ∈ (Finset.Icc (y + 1) (northCount w)).erase k, decDelta δ k i =
        ∑ i ∈ (Finset.Icc (y + 1) (northCount w)).erase k, δ i :=
      Finset.sum_congr rfl fun i hi => by simp [decDelta, (Finset.mem_erase.mp hi).1]
    rw [hrest]; simp only [decDelta, ite_true]; omega
  omega

private lemma posN_dec_lt {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k y : ℕ} (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k) (hyk : y < k) :
    posN w (decDelta δ k) y = posN w δ y + 1 := by
  unfold posN; rw [xMax_dec_lt hδ hkn hδk hyk]; omega

private lemma movable_lt_posN_k_of_tail_zero {w : List Step} {δ : ℕ → ℕ} {k : ℕ}
    (_hkn : k ≤ northCount w) (htail : ∀ i, k < i → i ≤ northCount w → δ i = 0)
    {i : ℕ} (hi : i < bvLen w) (hm : isFixed w δ i = false) :
    i < posN w δ k := by
  by_contra hge; push Not at hge
  have hpk := posN_eq_eastCount_add_of_tail_zero htail (le_refl k)
  unfold bvLen at hi
  set y := i - eastCount w
  have hy_ge : k ≤ y := by omega
  have hy_le : y ≤ northCount w := by omega
  have hpy : posN w δ y = i := by
    rw [posN_eq_eastCount_add_of_tail_zero htail hy_ge]; omega
  have hf := isFixed_posN w δ hy_le
  rw [hpy, hm] at hf; simp at hf

/-- Universal upper lower bound `LUpper w δ k t`: minimum `y ≥ k` with `xMin w δ y < t + 1`. -/
private def LUpper (w : List Step) (δ : ℕ → ℕ) (k t : ℕ) : ℕ :=
  max k (Nat.find (⟨northCount w, le_refl _, by rw [xMin_top]; omega⟩ :
    ∃ y ≤ northCount w, xMin w δ y < t + 1))

private lemma LUpper_le_iff {w : List Step} {δ : ℕ → ℕ} {k t y : ℕ}
    (hky : k ≤ y) (hyn : y ≤ northCount w) :
    LUpper w δ k t ≤ y ↔ xMin w δ y < t + 1 := by
  have hex : ∃ z ≤ northCount w, xMin w δ z < t + 1 :=
    ⟨northCount w, le_refl _, by rw [xMin_top]; omega⟩
  unfold LUpper
  rw [max_le_iff]
  constructor
  · rintro ⟨_, hle⟩
    have hs := Nat.find_spec hex
    exact lt_of_le_of_lt (xMin_antitone w δ hle) hs.2
  · intro hlt
    exact ⟨hky, Nat.find_min' hex ⟨hyn, hlt⟩⟩

private lemma LUpper_ge_k (w : List Step) (δ : ℕ → ℕ) (k t : ℕ) :
    k ≤ LUpper w δ k t := le_max_left _ _

private lemma LUpper_le_northCount (w : List Step) (δ : ℕ → ℕ) {k : ℕ} (hkn : k ≤ northCount w) (t : ℕ) :
    LUpper w δ k t ≤ northCount w := by
  rw [LUpper_le_iff hkn (le_refl _), xMin_top]; omega

private lemma LUpper_antitone (w : List Step) (δ : ℕ → ℕ) {k : ℕ} (hkn : k ≤ northCount w)
    {t1 t2 : ℕ} (h : t1 ≤ t2) :
    LUpper w δ k t2 ≤ LUpper w δ k t1 := by
  have hle1 : LUpper w δ k t1 ≤ northCount w := LUpper_le_northCount w δ hkn t1
  have hge1 : k ≤ LUpper w δ k t1 := LUpper_ge_k w δ k t1
  rw [LUpper_le_iff hge1 hle1]
  have := (LUpper_le_iff hge1 hle1).mp (le_refl _)
  omega

private lemma LUpper_eq_k_of_ge (w : List Step) (δ : ℕ → ℕ) {k : ℕ} (hkn : k ≤ northCount w)
    {t : ℕ} (ht : xMin w δ k ≤ t) :
    LUpper w δ k t = k :=
  le_antisymm ((LUpper_le_iff (le_refl k) hkn).mpr (by omega)) (LUpper_ge_k w δ k t)

private lemma LUpper_decDelta (w : List Step) (δ : ℕ → ℕ) {k : ℕ} (hkn : k ≤ northCount w) (t : ℕ) :
    LUpper w (decDelta δ k) k t = LUpper w δ k t := by
  apply le_antisymm
  · rw [LUpper_le_iff (LUpper_ge_k w δ k t) (LUpper_le_northCount w δ hkn t),
      xMin_dec_ge (LUpper_ge_k w δ k t)]
    exact (LUpper_le_iff (LUpper_ge_k w δ k t) (LUpper_le_northCount w δ hkn t)).mp (le_refl _)
  · rw [LUpper_le_iff (LUpper_ge_k w (decDelta δ k) k t) (LUpper_le_northCount w (decDelta δ k) hkn t),
      ← xMin_dec_ge (LUpper_ge_k w (decDelta δ k) k t)]
    exact (LUpper_le_iff (LUpper_ge_k w (decDelta δ k) k t)
      (LUpper_le_northCount w (decDelta δ k) hkn t)).mp (le_refl _)

/-- Sorted list of movable indices `i` with `b.val i ≥ k`. -/
private def upperIdxs (w : List Step) (δ : ℕ → ℕ) (k : ℕ) (b : BV w δ) : List (Fin (bvLen w)) :=
  (List.finRange (bvLen w)).filter (fun i => isFixed w δ i.val = false ∧ k ≤ b.val i)

/-- Sequence of values of `b` on `upperIdxs w δ k b`. -/
private def upperSeq (w : List Step) (δ : ℕ → ℕ) (k : ℕ) (b : BV w δ) : List ℕ :=
  (upperIdxs w δ k b).map b.val

private lemma mem_upperIdxs_iff {w : List Step} {δ : ℕ → ℕ} {k : ℕ} {b : BV w δ}
    {i : Fin (bvLen w)} :
    i ∈ upperIdxs w δ k b ↔ isFixed w δ i.val = false ∧ k ≤ b.val i := by
  simp [upperIdxs]

private lemma upperIdxs_pairwise_lt {w : List Step} {δ : ℕ → ℕ} (k : ℕ) (b : BV w δ) :
    (upperIdxs w δ k b).Pairwise (· < ·) := by
  unfold upperIdxs
  apply List.Pairwise.filter
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

private lemma upperIdxs_nodup {w : List Step} {δ : ℕ → ℕ} (k : ℕ) (b : BV w δ) :
    (upperIdxs w δ k b).Nodup :=
  (upperIdxs_pairwise_lt k b).imp fun h => ne_of_lt h

private lemma upperIdxs_colOf_strictMono {w : List Step} {δ : ℕ → ℕ} (k : ℕ) (b : BV w δ)
    {t1 t2 : ℕ} (h12 : t1 < t2) (ht2 : t2 < (upperIdxs w δ k b).length) :
    colOf w δ ((upperIdxs w δ k b)[t1]'(lt_trans h12 ht2)).val <
      colOf w δ ((upperIdxs w δ k b)[t2]'ht2).val := by
  set i1 := (upperIdxs w δ k b)[t1]'(lt_trans h12 ht2)
  set i2 := (upperIdxs w δ k b)[t2]'ht2
  have hlt : i1 < i2 := List.pairwise_iff_getElem.mp (upperIdxs_pairwise_lt k b) t1 t2 _ ht2 h12
  have hm1 : isFixed w δ i1.val = false := (mem_upperIdxs_iff.mp (List.getElem_mem _)).1
  have hm2 : isFixed w δ i2.val = false := (mem_upperIdxs_iff.mp (List.getElem_mem _)).1
  obtain ⟨h11, _, hc1⟩ := colOf_movable_spec w δ i1.isLt hm1
  obtain ⟨h21, _, hc2⟩ := colOf_movable_spec w δ i2.isLt hm2
  by_contra hge
  rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
  · have : i1.val = i2.val := by rw [← hc1, ← hc2, heq]
    have : i1 = i2 := Fin.ext this
    exact ne_of_lt hlt this
  · have := colToIdx_strictMono w δ h21 hgt
    rw [hc1, hc2] at this
    exact not_lt_of_gt hlt this

private lemma upperIdxs_colOf_ge {w : List Step} {δ : ℕ → ℕ} (k : ℕ) (b : BV w δ)
    {t : ℕ} (ht : t < (upperIdxs w δ k b).length) :
    t + 1 ≤ colOf w δ ((upperIdxs w δ k b)[t]'ht).val := by
  induction t with
  | zero =>
    have hm : isFixed w δ ((upperIdxs w δ k b)[0]'ht).val = false :=
      (mem_upperIdxs_iff.mp (List.getElem_mem _)).1
    exact (colOf_movable_spec w δ ((upperIdxs w δ k b)[0]'ht).isLt hm).1
  | succ t ih =>
    have hprev := ih (by omega)
    have hlt := upperIdxs_colOf_strictMono k b (show t < t + 1 by omega) ht
    change t + 1 + 1 ≤ colOf w δ ((upperIdxs w δ k b)[t + 1]'ht).val
    omega

private lemma upperIdxs_bMin_eq_LUpper {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hkn : k ≤ northCount w)
    (htail : ∀ i, k < i → i ≤ northCount w → δ i = 0)
    (b : BV w δ) {t : ℕ} (ht : t < (upperIdxs w δ k b).length) :
    max k (bMin w δ ((upperIdxs w δ k b)[t]'ht).val) = LUpper w δ k t := by
  set U := upperIdxs w δ k b
  set i := U[t]'ht
  have hi_mem : i ∈ U := List.getElem_mem ht
  have hi_mov : isFixed w δ i.val = false := (mem_upperIdxs_iff.mp hi_mem).1
  obtain ⟨hr1, hrE, hci⟩ := colOf_movable_spec w δ i.isLt hi_mov
  -- Show for every r ∈ {1, ..., xMin w δ k}, colToIdx w δ r ∈ U!
  have hlow_in : ∀ r, 1 ≤ r → r ≤ xMin w δ k →
      ∃ hi' : colToIdx w δ r < bvLen w, (⟨colToIdx w δ r, hi'⟩ : Fin (bvLen w)) ∈ U := by
    intro r hr1' hr_le
    have hrE' : r ≤ eastCount w := by
      have ⟨h1, _⟩ := xMax_sub_xMin hδ hkn
      have h2 := xMax_eq_eastCount_of_tail_zero htail (le_refl k)
      omega
    obtain ⟨hlt, hnf, hcol, _⟩ := colToIdx_spec w δ hr1' hrE'
    refine ⟨hlt, mem_upperIdxs_iff.mpr ⟨hnf, ?_⟩⟩
    by_contra hlt_k; push Not at hlt_k
    set j : Fin (bvLen w) := ⟨colToIdx w δ r, hlt⟩
    have hbm := (bMin_movable_le_iff w δ hlt hnf (b.upper j)).mp (b.lower j)
    have hxm := xMin_antitone w δ (Nat.le_of_lt hlt_k)
    rw [hcol] at hbm; omega
  -- Case split on t < xMin w δ k vs xMin w δ k ≤ t!
  by_cases htx : t < xMin w δ k
  · -- Show colOf i = t + 1!
    have hcol_ge : t + 1 ≤ colOf w δ i.val := upperIdxs_colOf_ge k b ht
    have hcol_le : colOf w δ i.val ≤ t + 1 := by
      by_contra hgt; push Not at hgt
      -- Then all r ∈ {1, ..., t + 1} give distinct elements of U strictly < i!
      -- So there are ≥ t + 1 elements of U with index < t, impossible!
      have hsub : (Finset.Icc 1 (t + 1)).card ≤ (Finset.range t).card := by
        refine Finset.card_le_card_of_injOn
          (fun r =>
            if hr : 1 ≤ r ∧ r ≤ t + 1 then
              let h := hlow_in r hr.1 (by omega)
              U.idxOf ⟨colToIdx w δ r, h.1⟩
            else 0)
          ?_ ?_
        · intro r hr
          simp only [Finset.mem_coe, Finset.mem_Icc] at hr
          simp only [Finset.mem_coe, Finset.mem_range, hr, and_self, ↓reduceDIte]
          set j : Fin (bvLen w) := ⟨colToIdx w δ r, (hlow_in r hr.1 (by omega)).1⟩
          have hjU : j ∈ U := (hlow_in r hr.1 (by omega)).2
          have hidx_lt : U.idxOf j < U.length := List.idxOf_lt_length_of_mem hjU
          have hget : U[U.idxOf j]'hidx_lt = j := List.getElem_idxOf hidx_lt
          by_contra hge_t; push Not at hge_t
          rcases eq_or_lt_of_le hge_t with heq | hlt_t
          · have hji : j = i := by rw [← hget]; simp only [i, heq]
            have hrE' : r ≤ eastCount w := by
              have ⟨h1, _⟩ := xMax_sub_xMin hδ hkn
              have h2 := xMax_eq_eastCount_of_tail_zero htail (le_refl k)
              omega
            have hcj := (colToIdx_spec w δ hr.1 hrE').2.2.1
            have : r = colOf w δ i.val := by rw [← hcj]; exact congrArg (colOf w δ) (congrArg Fin.val hji)
            omega
          · have hlt_col := upperIdxs_colOf_strictMono k b hlt_t hidx_lt
            rw [hget] at hlt_col
            have hrE' : r ≤ eastCount w := by
              have ⟨h1, _⟩ := xMax_sub_xMin hδ hkn
              have h2 := xMax_eq_eastCount_of_tail_zero htail (le_refl k)
              omega
            have hcj := (colToIdx_spec w δ hr.1 hrE').2.2.1
            change colOf w δ i.val < colOf w δ (colToIdx w δ r) at hlt_col
            rw [hcj] at hlt_col; omega
        · intro r1 hr1' r2 hr2' heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at hr1' hr2'
          simp only [hr1', hr2', and_self, ↓reduceDIte] at heq
          set j1 : Fin (bvLen w) := ⟨colToIdx w δ r1, (hlow_in r1 hr1'.1 (by omega)).1⟩
          set j2 : Fin (bvLen w) := ⟨colToIdx w δ r2, (hlow_in r2 hr2'.1 (by omega)).1⟩
          have hj1U : j1 ∈ U := (hlow_in r1 hr1'.1 (by omega)).2
          have hj2U : j2 ∈ U := (hlow_in r2 hr2'.1 (by omega)).2
          have hidx1 : U.idxOf j1 < U.length := List.idxOf_lt_length_of_mem hj1U
          have hidx2 : U.idxOf j2 < U.length := List.idxOf_lt_length_of_mem hj2U
          have hjeq : j1 = j2 := by
            rw [← List.getElem_idxOf hidx1, ← List.getElem_idxOf hidx2]
            congr 1
          have hr1E : r1 ≤ eastCount w := by
            have ⟨h1, _⟩ := xMax_sub_xMin hδ hkn; have h2 := xMax_eq_eastCount_of_tail_zero htail (le_refl k); omega
          have hr2E : r2 ≤ eastCount w := by
            have ⟨h1, _⟩ := xMax_sub_xMin hδ hkn; have h2 := xMax_eq_eastCount_of_tail_zero htail (le_refl k); omega
          have c1 := (colToIdx_spec w δ hr1'.1 hr1E).2.2.1
          have c2 := (colToIdx_spec w δ hr2'.1 hr2E).2.2.1
          have hv : colToIdx w δ r1 = colToIdx w δ r2 := congrArg Fin.val hjeq
          rw [← c1, ← c2, hv]
      simp at hsub
    have hcol_eq : colOf w δ i.val = t + 1 := by omega
    apply le_antisymm
    · rw [max_le_iff]
      refine ⟨LUpper_ge_k w δ k t, ?_⟩
      rw [bMin_movable_le_iff w δ i.isLt hi_mov (LUpper_le_northCount w δ hkn t), hcol_eq,
        xMax_eq_eastCount_of_tail_zero htail (LUpper_ge_k w δ k t)]
      exact ⟨(LUpper_le_iff (LUpper_ge_k w δ k t) (LUpper_le_northCount w δ hkn t)).mp (le_refl _),
        by omega⟩
    · have hle_n : max k (bMin w δ i.val) ≤ northCount w :=
        max_le hkn (bMin_le_northCount w δ i.isLt)
      rw [LUpper_le_iff (le_max_left _ _) hle_n, ← hcol_eq]
      exact ((bMin_movable_le_iff w δ i.isLt hi_mov hle_n).mp (le_max_right _ _)).1
  · -- xMin w δ k ≤ t: colOf i ≥ t + 1 > xMin w δ k, so bMin i ≤ k and LUpper = k!
    have hcol_ge : t + 1 ≤ colOf w δ i.val := upperIdxs_colOf_ge k b ht
    have hbm_le : bMin w δ i.val ≤ k := by
      rw [bMin_movable_le_iff w δ i.isLt hi_mov hkn,
        xMax_eq_eastCount_of_tail_zero htail (le_refl k)]
      exact ⟨by omega, hrE⟩
    rw [max_eq_left hbm_le, LUpper_eq_k_of_ge w δ hkn (by omega)]

private lemma upperSeq_pairwise_ge {w : List Step} {δ : ℕ → ℕ} {k : ℕ}
    (hkn : k ≤ northCount w) (htail : ∀ i, k < i → i ≤ northCount w → δ i = 0)
    (b : BV w δ) :
    (upperSeq w δ k b).Pairwise (· ≥ ·) := by
  unfold upperSeq
  rw [List.pairwise_map]
  refine (upperIdxs_pairwise_lt k b).imp_of_mem ?_
  intro i j hi hj hij
  have hbi : k ≤ b.val i := (mem_upperIdxs_iff.mp hi).2
  have hj_mov : isFixed w δ j.val = false := (mem_upperIdxs_iff.mp hj).1
  have hj_lt_pk : j.val < posN w δ k := movable_lt_posN_k_of_tail_zero hkn htail j.isLt hj_mov
  have hj_lt_pi : j.val < posN w δ (b.val i) :=
    lt_of_lt_of_le hj_lt_pk ((posN_le_iff w δ).mpr hbi)
  exact b.nest i j hij hj_lt_pi

private lemma upperSeq_bounds {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hkn : k ≤ northCount w)
    (htail : ∀ i, k < i → i ≤ northCount w → δ i = 0)
    (b : BV w δ) {t : ℕ} (ht : t < (upperSeq w δ k b).length) :
    LUpper w δ k t ≤ (upperSeq w δ k b)[t]'ht ∧ (upperSeq w δ k b)[t]'ht ≤ northCount w := by
  have ht' : t < (upperIdxs w δ k b).length := by simpa [upperSeq] using ht
  have hge_k : k ≤ b.val ((upperIdxs w δ k b)[t]'ht') := (mem_upperIdxs_iff.mp (List.getElem_mem ht')).2
  have hbm := upperIdxs_bMin_eq_LUpper hδ hkn htail b ht'
  have hlow := b.lower ((upperIdxs w δ k b)[t]'ht')
  have hup := b.upper ((upperIdxs w δ k b)[t]'ht')
  simp only [upperSeq, List.getElem_map]
  exact ⟨by rw [← hbm]; exact max_le hge_k hlow, hup⟩

private lemma bv_eq_of_lower_and_upperSeq {w : List Step} {δ : ℕ → ℕ} {k : ℕ}
    {a b : BV w δ}
    (hlow : ∀ i : Fin (bvLen w), (a.val i < k ↔ b.val i < k) ∧ (a.val i < k → a.val i = b.val i))
    (hup : upperSeq w δ k a = upperSeq w δ k b) :
    a = b := by
  have hidxs : upperIdxs w δ k a = upperIdxs w δ k b := by
    unfold upperIdxs
    apply List.filter_congr
    intro i _
    have := (hlow i).1
    simp only [decide_eq_decide]
    exact and_congr_right fun _ => by omega
  rw [BV.ext_iff]; funext i
  by_cases hlt : a.val i < k
  · exact (hlow i).2 hlt
  · by_cases hf : isFixed w δ i.val = true
    · obtain ⟨z, hz, heq⟩ := (isFixed_true_iff w δ i.val).mp hf
      have hi_eq : i = ⟨posN w δ z, posN_lt_bvLen w δ hz⟩ := Fin.ext heq.symm
      rw [hi_eq, a.fixed z hz, b.fixed z hz]
    · have hm : isFixed w δ i.val = false := by cases h : isFixed w δ i.val <;> simp_all
      have hiA : i ∈ upperIdxs w δ k a := mem_upperIdxs_iff.mpr ⟨hm, by omega⟩
      set t := (upperIdxs w δ k a).idxOf i
      have htA : t < (upperIdxs w δ k a).length := List.idxOf_lt_length_of_mem hiA
      have htB : t < (upperIdxs w δ k b).length := by rw [← hidxs]; exact htA
      have hgetA : (upperIdxs w δ k a)[t]'htA = i := List.getElem_idxOf htA
      have hgetB : (upperIdxs w δ k b)[t]'htB = i := by
        have : (upperIdxs w δ k b)[t]'htB = (upperIdxs w δ k a)[t]'htA := by simp only [hidxs]
        rw [this, hgetA]
      have hseq := congrArg (fun l => l[t]?) hup
      simp only [upperSeq, List.getElem?_map, List.getElem?_eq_getElem htA,
        List.getElem?_eq_getElem htB, Option.map_some, Option.some.injEq, hgetA, hgetB] at hseq
      exact hseq

private lemma eq_of_pairwise_ge_of_count_eq {u v : List ℕ}
    (hu : u.Pairwise (· ≥ ·)) (hv : v.Pairwise (· ≥ ·))
    (hcnt : ∀ y : ℕ, u.count y = v.count y) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b bs =>
      have := hcnt b; simp at this
  | cons a as ih =>
    cases v with
    | nil =>
      have := hcnt a; simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at hu hv
      have hab : a = b := by
        apply le_antisymm
        · by_contra hgt; push Not at hgt
          have hcb : (b :: bs).count a = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · omega
            · have := hv.1 a hmem'; omega
          have hca := hcnt a
          rw [hcb, List.count_cons_self] at hca; omega
        · by_contra hgt; push Not at hgt
          have hca : (a :: as).count b = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · omega
            · have := hu.1 b hmem'; omega
          have hcb := hcnt b
          rw [hca, List.count_cons_self] at hcb; omega
      subst hab
      congr 1
      apply ih hu.2 hv.2
      intro y
      have := hcnt y
      simp only [List.count_cons] at this
      omega

/-- Closed-form distributive rowmotion on weakly decreasing sequences bounded by `L` and `n`. -/
private def isListAsc (n : ℕ) (u : List ℕ) (r : ℕ) : Bool :=
  if hr : r < u.length then
    decide (u[r] < n ∧ (r = 0 ∨ u[r] < u[r - 1]'(by omega)))
  else false

private def distRowAt (L : ℕ → ℕ) (n : ℕ) (u : List ℕ) (t : ℕ) : ℕ :=
  ((Finset.Ico t u.length).filter (fun r => isListAsc n u r = true)).sup
    (fun r => u.getD r 0 + 1) ⊔ L t

private def distRow (L : ℕ → ℕ) (n : ℕ) (u : List ℕ) : List ℕ :=
  (List.range u.length).map (distRowAt L n u)

private lemma distRow_length (L : ℕ → ℕ) (n : ℕ) (u : List ℕ) :
    (distRow L n u).length = u.length := by simp [distRow]

private lemma distRow_getElem (L : ℕ → ℕ) (n : ℕ) (u : List ℕ) {t : ℕ}
    (ht : t < (distRow L n u).length) :
    (distRow L n u)[t]'ht = distRowAt L n u t := by
  simp [distRow]

private lemma distRowAt_le_iff (L : ℕ → ℕ) (n : ℕ) (u : List ℕ) (t y : ℕ) :
    distRowAt L n u t ≤ y ↔
      L t ≤ y ∧ ∀ r, t ≤ r → r < u.length → isListAsc n u r = true → u.getD r 0 + 1 ≤ y := by
  unfold distRowAt
  rw [sup_le_iff, Finset.sup_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun r htr hr hasc => h1 r (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨htr, hr⟩, hasc⟩)⟩
  · rintro ⟨hL, hall⟩
    refine ⟨fun r hr => ?_, hL⟩
    rcases Finset.mem_filter.mp hr with ⟨hIco, hasc⟩
    rcases Finset.mem_Ico.mp hIco with ⟨htr, hrlt⟩
    exact hall r htr hrlt hasc

private lemma distRow_spec {L : ℕ → ℕ} {k n : ℕ} {u : List ℕ}
    (hL_anti : ∀ t1 t2, t1 ≤ t2 → L t2 ≤ L t1)
    (hL_le : ∀ t, L t ≤ n)
    (hu_anti : u.Pairwise (· ≥ ·))
    (_hu_bounds : ∀ t (ht : t < u.length), L t ≤ u[t]'ht ∧ u[t]'ht ≤ n) :
    (distRow L n u).Pairwise (· ≥ ·) ∧
    (∀ t (ht : t < (distRow L n u).length), L t ≤ (distRow L n u)[t]'ht ∧ (distRow L n u)[t]'ht ≤ n) ∧
    (∀ t (ht : t < u.length) (y : ℕ), k ≤ y → y < n →
      ((L t ≤ y ∧ distRowAt L n u t = y + 1 ∧
        (∀ _ht1 : t + 1 < u.length, distRowAt L n u (t + 1) ≤ y)) ↔
       (L t ≤ y ∧ u[t]'ht = y ∧ (t = 0 ∨ y < u[t - 1]'(by omega))))) := by
  have hgetD : ∀ r (hr : r < u.length), u.getD r 0 = u[r]'hr := fun r hr => by
    simp [List.getD_eq_getElem?_getD, hr]
  have hanti_elem : ∀ a b (ha : a < u.length) (hb : b < u.length), a ≤ b → u[b]'hb ≤ u[a]'ha := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_refl _
    · exact List.pairwise_iff_getElem.mp hu_anti a b ha hb hlt
  have hanti_dr : ∀ t1 t2, t1 ≤ t2 → distRowAt L n u t2 ≤ distRowAt L n u t1 := by
    intro t1 t2 h12
    rw [distRowAt_le_iff]
    have hself := (distRowAt_le_iff L n u t1 (distRowAt L n u t1)).mp (le_refl _)
    exact ⟨le_trans (hL_anti t1 t2 h12) hself.1,
      fun r htr hr hasc => hself.2 r (le_trans h12 htr) hr hasc⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro t1 t2 h1 h2 h12
    rw [distRow_getElem, distRow_getElem]
    exact hanti_dr t1 t2 (Nat.le_of_lt h12)
  · intro t ht
    rw [distRow_getElem]
    refine ⟨le_sup_right, ?_⟩
    rw [distRowAt_le_iff]
    refine ⟨hL_le t, fun r _ hr hasc => ?_⟩
    rw [hgetD r hr]
    unfold isListAsc at hasc
    rw [dif_pos hr, decide_eq_true_eq] at hasc
    omega
  · intro t ht y _ hyn
    constructor
    · rintro ⟨hLy, heq, hnext⟩
      -- Since distRowAt L n u t = y + 1 > y ≥ L t, there MUST exist r ≥ t with isListAsc n u r = true and u[r] + 1 = y + 1!
      have hex : ∃ r, t ≤ r ∧ r < u.length ∧ isListAsc n u r = true ∧ u.getD r 0 + 1 = y + 1 := by
        by_contra hno; push Not at hno
        have hle_y : distRowAt L n u t ≤ y := by
          rw [distRowAt_le_iff]
          refine ⟨hLy, fun r htr hr hasc => ?_⟩
          have hle1 : u.getD r 0 + 1 ≤ y + 1 := by
            have := (distRowAt_le_iff L n u t (y + 1)).mp (le_of_eq heq)
            exact this.2 r htr hr hasc
          have hne := hno r htr hr hasc
          omega
        omega
      obtain ⟨r, htr, hr, hasc, hval⟩ := hex
      -- Could r > t? If r ≥ t + 1, then distRowAt L n u (t + 1) ≥ u[r] + 1 = y + 1, contradicting hnext!
      have hrt : r = t := by
        by_contra hne
        have hgt : t + 1 ≤ r := by omega
        have ht1 : t + 1 < u.length := by omega
        have hle1 := hnext ht1
        have hle2 := ((distRowAt_le_iff L n u (t + 1) y).mp hle1).2 r hgt hr hasc
        omega
      subst hrt
      rw [hgetD r hr] at hval
      unfold isListAsc at hasc
      rw [dif_pos hr, decide_eq_true_eq] at hasc
      refine ⟨hLy, by omega, ?_⟩
      rcases hasc.2 with h0 | hlt
      · exact Or.inl h0
      · exact Or.inr (by omega)
    · rintro ⟨hLy, hut, hstep⟩
      have hasc_t : isListAsc n u t = true := by
        unfold isListAsc; rw [dif_pos ht, decide_eq_true_eq]
        refine ⟨by omega, ?_⟩
        rcases hstep with h0 | hlt
        · exact Or.inl h0
        · exact Or.inr (by omega)
      refine ⟨hLy, ?_, ?_⟩
      · apply le_antisymm
        · rw [distRowAt_le_iff]
          refine ⟨by omega, fun r htr hr _ => ?_⟩
          rw [hgetD r hr]
          have := hanti_elem t r ht hr htr
          omega
        · have hge := (distRowAt_le_iff L n u t (distRowAt L n u t)).mp (le_refl _)
          have := hge.2 t (le_refl t) ht hasc_t
          rw [hgetD t ht] at this
          omega
      · intro ht1
        rw [distRowAt_le_iff]
        refine ⟨le_trans (hL_anti t (t + 1) (Nat.le_succ t)) hLy, fun r htr hr hasc_r => ?_⟩
        rw [hgetD r hr]
        unfold isListAsc at hasc_r
        rw [dif_pos hr, decide_eq_true_eq] at hasc_r
        rcases hasc_r.2 with h0 | hlt
        · omega
        · have h1 := hanti_elem t (r - 1) ht (by omega) (by omega)
          omega

private lemma antitone_unique_of_descents {L : ℕ → ℕ} {k n : ℕ} {v1 v2 : List ℕ}
    (hlen : v1.length = v2.length)
    (hL_ge : ∀ t, k ≤ L t)
    (h1_anti : v1.Pairwise (· ≥ ·)) (h2_anti : v2.Pairwise (· ≥ ·))
    (h1_b : ∀ t (ht : t < v1.length), L t ≤ v1[t]'ht ∧ v1[t]'ht ≤ n)
    (h2_b : ∀ t (ht : t < v2.length), L t ≤ v2[t]'ht ∧ v2[t]'ht ≤ n)
    (hdesc : ∀ t (h1 : t < v1.length) (h2 : t < v2.length) (y : ℕ), k ≤ y → y < n →
      ((L t ≤ y ∧ v1[t]'h1 = y + 1 ∧ (∀ ht1 : t + 1 < v1.length, v1[t + 1]'ht1 ≤ y)) ↔
       (L t ≤ y ∧ v2[t]'h2 = y + 1 ∧ (∀ ht1 : t + 1 < v2.length, v2[t + 1]'ht1 ≤ y)))) :
    v1 = v2 := by
  apply List.ext_getElem hlen
  intro t h1 h2
  -- Backward induction on d = v1.length - 1 - t!
  suffices hall : ∀ d t (h1 : t < v1.length) (h2 : t < v2.length), v1.length - 1 - t ≤ d →
      v1[t]'h1 = v2[t]'h2 from hall (v1.length - 1 - t) t h1 h2 (le_refl _)
  intro d
  induction d with
  | zero =>
    intro t h1 h2 hd
    have hlast : ¬ t + 1 < v1.length := by omega
    have hlast2 : ¬ t + 1 < v2.length := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- v1[t] < v2[t], so y = v2[t] - 1 is a descent of v2!
      set y := v2[t]'h2 - 1
      have h1b := h1_b t h1; have h2b := h2_b t h2
      have hLk := hL_ge t
      have hd2 : L t ≤ y ∧ v2[t]'h2 = y + 1 ∧ (∀ ht1 : t + 1 < v2.length, v2[t + 1]'ht1 ≤ y) :=
        ⟨by omega, by omega, fun ht1 => False.elim (hlast2 ht1)⟩
      have hd1 := (hdesc t h1 h2 y (by omega) (by omega)).mpr hd2
      omega
    · set y := v1[t]'h1 - 1
      have h1b := h1_b t h1; have h2b := h2_b t h2
      have hLk := hL_ge t
      have hd1 : L t ≤ y ∧ v1[t]'h1 = y + 1 ∧ (∀ ht1 : t + 1 < v1.length, v1[t + 1]'ht1 ≤ y) :=
        ⟨by omega, by omega, fun ht1 => False.elim (hlast ht1)⟩
      have hd2 := (hdesc t h1 h2 y (by omega) (by omega)).mp hd1
      omega
  | succ d ih =>
    intro t h1 h2 hd
    by_cases hlast : t + 1 < v1.length
    · have hlast2 : t + 1 < v2.length := by omega
      have hnext_eq : v1[t + 1]'hlast = v2[t + 1]'hlast2 := ih (t + 1) hlast hlast2 (by omega)
      have h1_ge : v1[t + 1]'hlast ≤ v1[t]'h1 :=
        List.pairwise_iff_getElem.mp h1_anti t (t + 1) h1 hlast (Nat.lt_succ_self t)
      have h2_ge : v2[t + 1]'hlast2 ≤ v2[t]'h2 :=
        List.pairwise_iff_getElem.mp h2_anti t (t + 1) h2 hlast2 (Nat.lt_succ_self t)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · set y := v2[t]'h2 - 1
        have h1b := h1_b t h1; have h2b := h2_b t h2; have hLk := hL_ge t
        have hd2 : L t ≤ y ∧ v2[t]'h2 = y + 1 ∧ (∀ ht1 : t + 1 < v2.length, v2[t + 1]'ht1 ≤ y) :=
          ⟨by omega, by omega, fun _ => by omega⟩
        have hd1 := (hdesc t h1 h2 y (by omega) (by omega)).mpr hd2
        omega
      · set y := v1[t]'h1 - 1
        have h1b := h1_b t h1; have h2b := h2_b t h2; have hLk := hL_ge t
        have hd1 : L t ≤ y ∧ v1[t]'h1 = y + 1 ∧ (∀ ht1 : t + 1 < v1.length, v1[t + 1]'ht1 ≤ y) :=
          ⟨by omega, by omega, fun _ => by omega⟩
        have hd2 := (hdesc t h1 h2 y (by omega) (by omega)).mp hd1
        omega
    · have hlast2 : ¬ t + 1 < v2.length := by omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · set y := v2[t]'h2 - 1
        have h1b := h1_b t h1; have h2b := h2_b t h2; have hLk := hL_ge t
        have hd2 : L t ≤ y ∧ v2[t]'h2 = y + 1 ∧ (∀ ht1 : t + 1 < v2.length, v2[t + 1]'ht1 ≤ y) :=
          ⟨by omega, by omega, fun ht1 => False.elim (hlast2 ht1)⟩
        have hd1 := (hdesc t h1 h2 y (by omega) (by omega)).mpr hd2
        omega
      · set y := v1[t]'h1 - 1
        have h1b := h1_b t h1; have h2b := h2_b t h2; have hLk := hL_ge t
        have hd1 : L t ≤ y ∧ v1[t]'h1 = y + 1 ∧ (∀ ht1 : t + 1 < v1.length, v1[t + 1]'ht1 ≤ y) :=
          ⟨by omega, by omega, fun ht1 => False.elim (hlast ht1)⟩
        have hd2 := (hdesc t h1 h2 y (by omega) (by omega)).mp hd1
        omega

/-- Upper-part toggle composition `tauUp w δ k` (boxes with `k ≤ y < n`). -/
private def tauUp (w : List Step) (δ : ℕ → ℕ) (k : ℕ) : Equiv.Perm (BV w δ) :=
  bvToggleList w δ (boxesInRange w δ k (northCount w))

/-- Lower-part toggle composition `tauDn w δ k` (boxes with `0 ≤ y < k`). -/
private def tauDn (w : List Step) (δ : ℕ → ℕ) (k : ℕ) : Equiv.Perm (BV w δ) :=
  bvToggleList w δ (boxesInRange w δ 0 k)

private lemma bvRow_eq_tauDn_comp_tauUp (w : List Step) (δ : ℕ → ℕ) {k : ℕ}
    (hkn : k ≤ northCount w) (b : BV w δ) :
    bvRow w δ b = tauDn w δ k (tauUp w δ k b) := by
  change bvToggleListFun w δ (boxOrder w δ) b =
    bvToggleListFun w δ (boxesInRange w δ 0 k) (bvToggleListFun w δ (boxesInRange w δ k (northCount w)) b)
  unfold boxOrder
  rw [boxesInRange_split w δ (Nat.zero_le k) hkn, bvToggleListFun_append]

private lemma tauUp_preserves_lt {w : List Step} {δ : ℕ → ℕ} (k : ℕ) (b : BV w δ)
    (i : Fin (bvLen w)) :
    ((tauUp w δ k b).val i < k ↔ b.val i < k) ∧
    (b.val i < k → (tauUp w δ k b).val i = b.val i) := by
  have hgen : ∀ (L : List (Fin (bvLen w) × ℕ)) (b0 : BV w δ),
      (∀ p ∈ L, k ≤ p.2) →
      ((bvToggleListFun w δ L b0).val i < k ↔ b0.val i < k) ∧
      (b0.val i < k → (bvToggleListFun w δ L b0).val i = b0.val i) := by
    intro L
    induction L with
    | nil => intro b0 _; exact ⟨Iff.rfl, fun _ => rfl⟩
    | cons p tl ih =>
      intro b0 hall
      have hkp : k ≤ p.2 := hall p List.mem_cons_self
      have h1 : ((bvToggleFun w δ p.1 p.2 b0).val i < k ↔ b0.val i < k) ∧
          (b0.val i < k → (bvToggleFun w δ p.1 p.2 b0).val i = b0.val i) := by
        by_cases ha : IsAscent b0 p.1 p.2
        · have hrot := bvToggleFun_of_ascent ha
          rw [hrot.2.2.2 i]
          by_cases hip : i = p.1
          · subst hip; rw [if_pos rfl]
            have hlt := (firstGt_spec b0 ha.1.1 ha.1.2.2).2.1
            have := ha.2.1; exact ⟨by constructor <;> intro <;> omega, fun h => by omega⟩
          · rw [if_neg hip]; exact ⟨Iff.rfl, fun _ => rfl⟩
        · by_cases hd : IsDescent b0 p.1 p.2
          · have hrot := bvToggleFun_of_descent hd
            have hupd := hrot.2.2.2 i
            by_cases hip : i = p.1
            · subst hip; rw [if_pos rfl] at hupd
              have hlt := (firstGt_spec (bvToggleFun w δ p.1 p.2 b0) hd.1.1 hd.1.2.2).2.1
              have := hrot.2.1; exact ⟨by constructor <;> intro <;> omega, fun h => by omega⟩
            · rw [if_neg hip] at hupd; rw [← hupd]; exact ⟨Iff.rfl, fun _ => rfl⟩
          · rw [bvToggleFun_of_neither ha hd]; exact ⟨Iff.rfl, fun _ => rfl⟩
      have h2 := ih (bvToggleFun w δ p.1 p.2 b0) (fun q hq => hall q (List.mem_cons_of_mem p hq))
      rw [bvToggleListFun_cons]
      exact ⟨h2.1.trans h1.1, fun hlt => (h2.2 (h1.1.mpr hlt)).trans (h1.2 hlt)⟩
  exact hgen _ b fun p hp => ((mem_boxesInRange_iff w δ k (northCount w) p).mp hp).1

private lemma upperIdxs_tauUp {w : List Step} {δ : ℕ → ℕ} (k : ℕ) (b : BV w δ) :
    upperIdxs w δ k (tauUp w δ k b) = upperIdxs w δ k b := by
  unfold upperIdxs
  apply List.filter_congr
  intro i _
  have := (tauUp_preserves_lt k b i).1
  simp only [decide_eq_decide]
  exact and_congr_right fun _ => by omega

private lemma upperSeq_tauUp_eq_distRow {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hkn : k ≤ northCount w)
    (htail : ∀ i, k < i → i ≤ northCount w → δ i = 0) (b : BV w δ) :
    upperSeq w δ k (tauUp w δ k b) = distRow (LUpper w δ k) (northCount w) (upperSeq w δ k b) := by
  set b' := tauUp w δ k b
  set U := upperIdxs w δ k b
  have hU' : upperIdxs w δ k b' = U := upperIdxs_tauUp k b
  set u := upperSeq w δ k b
  set v := upperSeq w δ k b'
  set d := distRow (LUpper w δ k) (northCount w) u
  have hlen_u : u.length = U.length := List.length_map _
  have hlen_v : v.length = U.length := by simp [v, upperSeq, hU']
  have hlen_vd : v.length = d.length := by rw [distRow_length, hlen_u, hlen_v]
  have hu_anti : u.Pairwise (· ≥ ·) := upperSeq_pairwise_ge hkn htail b
  have hv_anti : v.Pairwise (· ≥ ·) := upperSeq_pairwise_ge hkn htail b'
  have hds := distRow_spec
    (L := LUpper w δ k) (k := k) (n := northCount w) (u := u)
    (fun t1 t2 h => LUpper_antitone w δ hkn h)
    (fun t => LUpper_le_northCount w δ hkn t)
    hu_anti
    (fun t ht => upperSeq_bounds hδ hkn htail b ht)
  -- Characterize IsAscent b (U[t]) y and IsDescent b' (U[t]) y for k ≤ y < n!
  have hasc_iff : ∀ t (ht : t < U.length) (y : ℕ), k ≤ y → y < northCount w →
      (IsAscent b (U[t]'ht) y ↔
        LUpper w δ k t ≤ y ∧ u[t]'(by omega) = y ∧ (t = 0 ∨ y < u[t - 1]'(by omega))) := by
    intro t ht y hky hyn
    set idx := U[t]'ht
    have hidx_mov : isFixed w δ idx.val = false := (mem_upperIdxs_iff.mp (List.getElem_mem ht)).1
    have hbm_eq : max k (bMin w δ idx.val) = LUpper w δ k t := upperIdxs_bMin_eq_LUpper hδ hkn htail b ht
    have hu_t : u[t]'(by omega) = b.val idx := List.getElem_map _
    constructor
    · rintro ⟨hbox, hval, hfirst⟩
      refine ⟨by have := hbox.2.1; omega, by rw [hu_t, hval], ?_⟩
      by_cases ht0 : t = 0
      · exact Or.inl ht0
      · right
        have ht1 : t - 1 < U.length := by omega
        set idx1 := U[t - 1]'ht1
        have hlt_idx : idx1.val < idx.val :=
          List.pairwise_iff_getElem.mp (upperIdxs_pairwise_lt k b) (t - 1) t ht1 ht (by omega)
        have hne : b.val idx1 ≠ y := hfirst idx1 hlt_idx
        have hge : u[t]'(by omega) ≤ u[t - 1]'(by omega) :=
          List.pairwise_iff_getElem.mp hu_anti (t - 1) t (by omega) (by omega) (by omega)
        have hu_t1 : u[t - 1]'(by omega) = b.val idx1 := List.getElem_map _
        omega
    · rintro ⟨hLy, hut, hstep⟩
      have hbox : IsBox w δ idx y := ⟨hidx_mov, by omega, hyn⟩
      refine ⟨hbox, by rw [← hu_t, hut], ?_⟩
      intro i hi heq
      have hi_mov : isFixed w δ i.val = false := by
        by_contra hnf
        have hf : isFixed w δ i.val = true := by cases h' : isFixed w δ i.val <;> simp_all
        obtain ⟨z, hz, hzeq⟩ := (isFixed_true_iff w δ i.val).mp hf
        have hzy : z = y := by
          have hi_eq : i = ⟨posN w δ z, posN_lt_bvLen w δ hz⟩ := Fin.ext hzeq.symm
          rw [hi_eq, b.fixed z hz] at heq; exact heq
        subst hzy
        have := isBox_lt_posN hbox; omega
      have hiU : i ∈ U := mem_upperIdxs_iff.mpr ⟨hi_mov, by omega⟩
      set s := U.idxOf i
      have hs : s < U.length := List.idxOf_lt_length_of_mem hiU
      have hget_s : U[s]'hs = i := List.getElem_idxOf hs
      have hst : s < t := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with hEq | hgt
        · have hi_eq : i = idx := by rw [← hget_s]; simp only [idx, hEq]
          rw [hi_eq] at hi; exact lt_irrefl _ hi
        · have := List.pairwise_iff_getElem.mp (upperIdxs_pairwise_lt k b) t s ht hs hgt
          rw [hget_s] at this; exact not_lt_of_gt hi this
      rcases hstep with rfl | hlt
      · omega
      · have hs_le : s ≤ t - 1 := by omega
        have hanti : u[t - 1]'(by omega) ≤ u[s]'(by omega) := by
          rcases eq_or_lt_of_le hs_le with heq' | hlt'
          · simp only [heq', le_refl]
          · exact List.pairwise_iff_getElem.mp hu_anti s (t - 1) (by omega) (by omega) hlt'
        have hu_s : u[s]'(by omega) = b.val i := by
          simp only [u, upperSeq, List.getElem_map]
          exact congrArg b.val hget_s
        omega
  have hdesc_iff : ∀ t (ht : t < U.length) (y : ℕ), k ≤ y → y < northCount w →
      (IsDescent b' (U[t]'ht) y ↔
        LUpper w δ k t ≤ y ∧ v[t]'(by omega) = y + 1 ∧
        (∀ ht1 : t + 1 < U.length, v[t + 1]'(by omega) ≤ y)) := by
    intro t ht y hky hyn
    set idx := U[t]'ht
    have hidx_mov : isFixed w δ idx.val = false := (mem_upperIdxs_iff.mp (List.getElem_mem ht)).1
    have hbm_eq : max k (bMin w δ idx.val) = LUpper w δ k t := upperIdxs_bMin_eq_LUpper hδ hkn htail b ht
    have hv_t : v[t]'(by omega) = b'.val idx := by
      have hU_get : (upperIdxs w δ k b')[t]'(by rw [hU']; exact ht) = idx := by simp only [hU', idx]
      simp only [v, upperSeq, List.getElem_map, hU_get]
    have hfg_y1 : (∀ j : Fin (bvLen w), idx.val < j.val → j.val < posN w δ y → b'.val j ≤ y) →
        b'.val (firstGt b' idx y) = y + 1 := by
      intro hnest
      have hspec := firstGt_spec b' hidx_mov hyn
      have hspec_gt : y < b'.val (firstGt b' idx y) := hspec.2.1
      have hpy : posN w δ y = eastCount w + y := posN_eq_eastCount_add_of_tail_zero htail hky
      have hpy1 : posN w δ (y + 1) = eastCount w + (y + 1) :=
        posN_eq_eastCount_add_of_tail_zero htail (by omega)
      have hidx_lt_py : idx.val < posN w δ y :=
        lt_of_lt_of_le (movable_lt_posN_k_of_tail_zero hkn htail idx.isLt hidx_mov)
          ((posN_le_iff w δ).mpr hky)
      have hidx_lt_py1 : idx.val < posN w δ (y + 1) := by omega
      have hfg_eq : firstGt b' idx y = ⟨posN w δ (y + 1), posN_lt_bvLen w δ hyn⟩ := by
        apply Fin.ext
        change (firstGt b' idx y).val = posN w δ (y + 1)
        have hle : (firstGt b' idx y).val ≤ posN w δ (y + 1) := by
          by_contra hgt; push Not at hgt
          have h1 := hspec.2.2 ⟨posN w δ (y + 1), posN_lt_bvLen w δ hyn⟩ hidx_lt_py1 hgt
          rw [b'.fixed (y + 1) hyn] at h1; omega
        have hge : posN w δ (y + 1) ≤ (firstGt b' idx y).val := by
          by_contra hlt; push Not at hlt
          have hle_py : (firstGt b' idx y).val ≤ posN w δ y := by omega
          rcases eq_or_lt_of_le hle_py with heq | hlt'
          · have hfg_py : firstGt b' idx y = ⟨posN w δ y, posN_lt_bvLen w δ (Nat.le_of_lt hyn)⟩ := Fin.ext heq
            rw [hfg_py, b'.fixed y (Nat.le_of_lt hyn)] at hspec_gt; omega
          · have h1 := hnest (firstGt b' idx y) hspec.1 hlt'
            omega
        omega
      rw [hfg_eq, b'.fixed (y + 1) hyn]
    constructor
    · rintro ⟨hbox, hgt, _, hnest, hfg⟩
      have hval : b'.val idx = y + 1 := by rw [← hfg, hfg_y1 hnest]
      refine ⟨by have := hbox.2.1; omega, by rw [hv_t, hval], ?_⟩
      intro ht1
      set idx1 := U[t + 1]'ht1
      have hidx1_mov : isFixed w δ idx1.val = false := (mem_upperIdxs_iff.mp (List.getElem_mem ht1)).1
      have hlt_idx : idx.val < idx1.val :=
        List.pairwise_iff_getElem.mp (upperIdxs_pairwise_lt k b) t (t + 1) ht ht1 (Nat.lt_succ_self t)
      have hlt_py : idx1.val < posN w δ y :=
        lt_of_lt_of_le (movable_lt_posN_k_of_tail_zero hkn htail idx1.isLt hidx1_mov)
          ((posN_le_iff w δ).mpr hky)
      have hv_t1 : v[t + 1]'(by omega) = b'.val idx1 := by
        have hU_get : (upperIdxs w δ k b')[t + 1]'(by rw [hU']; exact ht1) = idx1 := by simp only [hU', idx1]
        simp only [v, upperSeq, List.getElem_map, hU_get]
      rw [hv_t1]; exact hnest idx1 hlt_idx hlt_py
    · rintro ⟨hLy, hvt, hnext⟩
      have hbox : IsBox w δ idx y := ⟨hidx_mov, by omega, hyn⟩
      have hval : b'.val idx = y + 1 := by rw [← hv_t, hvt]
      have hnest : ∀ j : Fin (bvLen w), idx.val < j.val → j.val < posN w δ y → b'.val j ≤ y := by
        intro j hij hj
        by_cases hjlt : b'.val j < k
        · omega
        · by_cases hf : isFixed w δ j.val = true
          · obtain ⟨z, hz, hzeq⟩ := (isFixed_true_iff w δ j.val).mp hf
            have hj_eq : j = ⟨posN w δ z, posN_lt_bvLen w δ hz⟩ := Fin.ext hzeq.symm
            rw [hj_eq, b'.fixed z hz]
            have hpos_lt : posN w δ z < posN w δ y := by rw [hzeq]; exact hj
            have := (posN_le_iff w δ).mp (Nat.le_of_lt hpos_lt)
            omega
          · have hjm : isFixed w δ j.val = false := by cases h' : isFixed w δ j.val <;> simp_all
            have hjU : j ∈ U := by rw [← hU']; exact mem_upperIdxs_iff.mpr ⟨hjm, by omega⟩
            set s := U.idxOf j
            have hs : s < U.length := List.idxOf_lt_length_of_mem hjU
            have hget_s : U[s]'hs = j := List.getElem_idxOf hs
            have hts : t < s := by
              by_contra hle
              rcases eq_or_lt_of_le (not_lt.mp hle) with hEq | hlt'
              · have hj_eq : j = idx := by rw [← hget_s]; simp only [idx, hEq]
                rw [hj_eq] at hij; exact lt_irrefl _ hij
              · have := List.pairwise_iff_getElem.mp (upperIdxs_pairwise_lt k b) s t hs ht hlt'
                rw [hget_s] at this; exact not_lt_of_gt hij this
            have ht1 : t + 1 < U.length := by omega
            have hv_s : v[s]'(by omega) = b'.val j := by
              have hU_get : (upperIdxs w δ k b')[s]'(by rw [hU']; exact hs) = j := by
                simp only [hU', hget_s]
              simp only [v, upperSeq, List.getElem_map, hU_get]
            have hle_s : v[s]'(by omega) ≤ v[t + 1]'(by omega) := by
              rcases eq_or_lt_of_le (show t + 1 ≤ s by omega) with heq' | hlt'
              · simp only [← heq', le_refl]
              · exact List.pairwise_iff_getElem.mp hv_anti (t + 1) s (by omega) (by omega) hlt'
            have := hnext ht1
            omega
      refine ⟨hbox, by omega, ?_, hnest, by rw [hfg_y1 hnest, hval]⟩
      intro i hik heq
      have hi_mov : isFixed w δ i.val = false := by
        by_contra hnf
        have hf : isFixed w δ i.val = true := by cases h' : isFixed w δ i.val <;> simp_all
        obtain ⟨z, hz, hzeq⟩ := (isFixed_true_iff w δ i.val).mp hf
        have hzy : z = y := by
          have hi_eq : i = ⟨posN w δ z, posN_lt_bvLen w δ hz⟩ := Fin.ext hzeq.symm
          rw [hi_eq, b'.fixed z hz] at heq; exact heq
        subst hzy
        have := isBox_lt_posN hbox; omega
      have hiU : i ∈ U := by rw [← hU']; exact mem_upperIdxs_iff.mpr ⟨hi_mov, by omega⟩
      set s := U.idxOf i
      have hs : s < U.length := List.idxOf_lt_length_of_mem hiU
      have hget_s : U[s]'hs = i := List.getElem_idxOf hs
      have hst : s < t := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with hEq | hgt
        · have hi_eq : i = idx := by rw [← hget_s]; simp only [idx, hEq]
          rw [hi_eq] at hik; exact lt_irrefl _ hik
        · have := List.pairwise_iff_getElem.mp (upperIdxs_pairwise_lt k b) t s ht hs hgt
          rw [hget_s] at this; exact not_lt_of_gt hik this
      have hv_s : v[s]'(by omega) = b'.val i := by
        have hU_get : (upperIdxs w δ k b')[s]'(by rw [hU']; exact hs) = i := by
          simp only [hU', hget_s]
        simp only [v, upperSeq, List.getElem_map, hU_get]
      have hge := List.pairwise_iff_getElem.mp hv_anti s t (by omega) (by omega) hst
      omega
  -- Apply antitone_unique_of_descents to v and d!
  apply antitone_unique_of_descents hlen_vd (fun t => LUpper_ge_k w δ k t)
    hv_anti hds.1
    (fun t ht => upperSeq_bounds hδ hkn htail b' ht) hds.2.1
  intro t hv_lt hd_lt y hky hyn
  have htU : t < U.length := by omega
  have h1 := (hdesc_iff t htU y hky hyn).symm
  have h2 := hasc_iff t htU y hky hyn
  have h3 := (hds.2.2 t (by omega) y hky hyn).symm
  -- By bvToggleListFun_inv on boxesInRange w δ k n: IsDescent b' (U[t]) y ↔ IsAscent b (U[t]) y!
  have htau : IsDescent b' (U[t]'htU) y ↔ IsAscent b (U[t]'htU) y := by
    by_cases hbox : IsBox w δ (U[t]'htU) y
    · have hmem : (U[t]'htU, y) ∈ boxesInRange w δ k (northCount w) :=
        (mem_boxesInRange_iff w δ k (northCount w) _).mpr ⟨hky, hyn, hbox⟩
      exact (bvToggleListFun_inv (boxesInRange w δ k (northCount w))
        (pairwise_boxesInRange w δ k (northCount w)) b).1 _ hmem
    · constructor <;> intro h <;> exact False.elim (hbox h.1)
  have hconv : (LUpper w δ k t ≤ y ∧ d[t]'hd_lt = y + 1 ∧
        (∀ ht1 : t + 1 < d.length, d[t + 1]'ht1 ≤ y)) ↔
      (LUpper w δ k t ≤ y ∧ distRowAt (LUpper w δ k) (northCount w) u t = y + 1 ∧
        (∀ ht1 : t + 1 < u.length, distRowAt (LUpper w δ k) (northCount w) u (t + 1) ≤ y)) := by
    simp only [d, distRow_getElem, distRow_length]
  have hconv_v : (LUpper w δ k t ≤ y ∧ v[t]'hv_lt = y + 1 ∧
        (∀ ht1 : t + 1 < v.length, v[t + 1]'ht1 ≤ y)) ↔
      (LUpper w δ k t ≤ y ∧ v[t]'(by omega) = y + 1 ∧
        (∀ ht1 : t + 1 < U.length, v[t + 1]'(by omega) ≤ y)) := by
    constructor <;> rintro ⟨h1', h2', h3'⟩ <;> exact ⟨h1', h2', fun ht1 => h3' (by omega)⟩
  exact hconv_v.trans (h1.trans (htau.trans (h2.trans (h3.trans hconv.symm))))

/-- The Golden Duplication Lemma on `distRow`: duplicating `u[t₀]` at `t₀` (where `L t = k`
for all `t ≥ t₀`) inserts `(if t₀ + 1 < s then (distRow L n u)[t₀ + 1] else k)` at index `t₀ + 1`. -/
private def insertAt {α : Type*} (t : ℕ) (x : α) (l : List α) : List α :=
  l.take t ++ [x] ++ l.drop t

private lemma insertAt_length {α : Type*} (t : ℕ) (x : α) (l : List α) (ht : t ≤ l.length) :
    (insertAt t x l).length = l.length + 1 := by
  unfold insertAt; simp; omega

private lemma insertAt_getElem {α : Type*} (t : ℕ) (x : α) (l : List α) (ht : t ≤ l.length)
    {r : ℕ} (hr : r < (insertAt t x l).length) :
    (insertAt t x l)[r]'hr =
      if h1 : r < t then l[r]'(by omega)
      else if h2 : r = t then x
      else l[r - 1]'(by have := insertAt_length t x l ht; omega) := by
  have hlen := insertAt_length t x l ht
  have htk : (l.take t).length = t := by simp [Nat.min_eq_left ht]
  have hEq : insertAt t x l = l.take t ++ (x :: l.drop t) := by
    simp [insertAt]
  have hget : (insertAt t x l)[r]'hr = (l.take t ++ (x :: l.drop t))[r]'(by rw [← hEq]; exact hr) := by
    simp only [hEq]
  rw [hget]
  by_cases h1 : r < t
  · rw [dif_pos h1, List.getElem_append_left (by omega), List.getElem_take]
  · rw [dif_neg h1]
    by_cases h2 : r = t
    · subst h2; rw [dif_pos rfl, List.getElem_append_right (by omega)]
      simp [htk]
    · rw [dif_neg h2, List.getElem_append_right (by omega)]
      have hsub : r - (l.take t).length = (r - 1 - t) + 1 := by omega
      simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
      congr 1; omega

private lemma distRow_dup {L : ℕ → ℕ} {k n : ℕ} {u : List ℕ} {t0 : ℕ}
    (ht0 : t0 < u.length)
    (hL_tail : ∀ t, t0 ≤ t → L t = k) :
    distRow L n (insertAt t0 (u[t0]'ht0) u) =
      insertAt (t0 + 1)
        (if h : t0 + 1 < u.length then (distRow L n u)[t0 + 1]'(by rw [distRow_length]; exact h) else k)
        (distRow L n u) := by
  set u' := insertAt t0 (u[t0]'ht0) u
  have hu'_len : u'.length = u.length + 1 := insertAt_length t0 _ u (Nat.le_of_lt ht0)
  have hu'_get : ∀ r (hr : r < u'.length), u'[r]'hr =
      if h1 : r < t0 then u[r]'(by omega)
      else if r = t0 then u[t0]'ht0
      else u[r - 1]'(by omega) := fun r hr => insertAt_getElem t0 _ u (Nat.le_of_lt ht0) hr
  have hasc_lt : ∀ r, r ≤ t0 → isListAsc n u' r = isListAsc n u r := by
    intro r hr
    unfold isListAsc
    rw [dif_pos (by omega : r < u'.length), dif_pos (by omega : r < u.length)]
    have hcur : u'[r]'(by omega) = u[r]'(by omega) := by
      rw [hu'_get r (by omega)]
      by_cases h1 : r < t0
      · rw [dif_pos h1]
      · rw [dif_neg h1, if_pos (by omega)]; congr 1; omega
    by_cases hr0 : r = 0
    · subst hr0; simp [hcur]
    · have hprev : u'[r - 1]'(by omega) = u[r - 1]'(by omega) := by
        rw [hu'_get (r - 1) (by omega), dif_pos (by omega)]
      simp [hcur, hprev, hr0]
  have hasc_t01 : isListAsc n u' (t0 + 1) = false := by
    unfold isListAsc
    rw [dif_pos (by omega : t0 + 1 < u'.length), decide_eq_false_iff_not]
    have h1 : u'[t0 + 1]'(by omega) = u[t0]'ht0 := by
      rw [hu'_get (t0 + 1) (by omega), dif_neg (by omega), if_neg (by omega)]
      congr 1
    have h2 : u'[t0]'(by omega) = u[t0]'ht0 := by
      rw [hu'_get t0 (by omega), dif_neg (by omega), if_pos rfl]
    simp only [Nat.add_sub_cancel, h1, h2]
    omega
  have hasc_gt : ∀ r, t0 + 1 ≤ r → r < u.length → isListAsc n u' (r + 1) = isListAsc n u r := by
    intro r hr1 hr2
    unfold isListAsc
    rw [dif_pos (by omega : r + 1 < u'.length), dif_pos hr2]
    have hcur : u'[r + 1]'(by omega) = u[r]'hr2 := by
      rw [hu'_get (r + 1) (by omega), dif_neg (by omega), if_neg (by omega)]
      simp
    have hprev : u'[r]'(by omega) = u[r - 1]'(by omega) := by
      rw [hu'_get r (by omega), dif_neg (by omega), if_neg (by omega)]
    simp only [Nat.add_sub_cancel, hcur, hprev]
    have hne2 : r ≠ 0 := by omega
    simp [hne2]
  have hgetD_u' : ∀ r (hr : r < u'.length), u'.getD r 0 = u'[r]'hr := fun r hr => by
    simp [List.getD_eq_getElem?_getD, hr]
  have hgetD_u : ∀ r (hr : r < u.length), u.getD r 0 = u[r]'hr := fun r hr => by
    simp [List.getD_eq_getElem?_getD, hr]
  have hval_le : ∀ r (hr : r ≤ t0), u'.getD r 0 = u.getD r 0 := by
    intro r hr
    rw [hgetD_u' r (by omega), hgetD_u r (by omega), hu'_get r (by omega)]
    by_cases h1 : r < t0
    · rw [dif_pos h1]
    · rw [dif_neg h1, if_pos (by omega)]; congr 1; omega
  have hval_gt : ∀ r (hr1 : t0 + 1 ≤ r) (hr2 : r < u.length), u'.getD (r + 1) 0 = u.getD r 0 := by
    intro r hr1 hr2
    rw [hgetD_u' (r + 1) (by omega), hgetD_u r hr2, hu'_get (r + 1) (by omega),
      dif_neg (by omega), if_neg (by omega)]
    simp
  apply List.ext_getElem
  · rw [distRow_length, hu'_len, insertAt_length (t0 + 1) _ _ (by rw [distRow_length]; omega), distRow_length]
  · intro t ht1 ht2
    rw [distRow_getElem, insertAt_getElem (t0 + 1) _ _ (by rw [distRow_length]; omega)]
    by_cases h1 : t < t0 + 1
    · rw [dif_pos h1, distRow_getElem]
      apply le_antisymm
      · rw [distRowAt_le_iff]
        have hself := (distRowAt_le_iff L n u t (distRowAt L n u t)).mp (le_refl _)
        refine ⟨hself.1, fun r htr hr hasc => ?_⟩
        by_cases hrt0 : r ≤ t0
        · rw [hval_le r hrt0]; exact hself.2 r htr (by omega) (by rw [← hasc_lt r hrt0]; exact hasc)
        · by_cases hrt1 : r = t0 + 1
          · subst hrt1; rw [hasc_t01] at hasc; simp at hasc
          · have hr' : t0 + 1 ≤ r - 1 := by omega
            have hreq : r = (r - 1) + 1 := by omega
            rw [hreq] at hasc ⊢
            rw [hval_gt (r - 1) hr' (by omega)]
            exact hself.2 (r - 1) (by omega) (by omega) (by rw [← hasc_gt (r - 1) hr' (by omega)]; exact hasc)
      · rw [distRowAt_le_iff]
        have hself := (distRowAt_le_iff L n u' t (distRowAt L n u' t)).mp (le_refl _)
        refine ⟨hself.1, fun r htr hr hasc => ?_⟩
        by_cases hrt0 : r ≤ t0
        · rw [← hval_le r hrt0]; exact hself.2 r htr (by omega) (by rw [hasc_lt r hrt0]; exact hasc)
        · rw [← hval_gt r (by omega) hr]
          exact hself.2 (r + 1) (by omega) (by omega) (by rw [hasc_gt r (by omega) hr]; exact hasc)
    · rw [dif_neg h1]
      by_cases h2 : t = t0 + 1
      · subst h2; rw [dif_pos rfl]
        by_cases hlt_s : t0 + 1 < u.length
        · rw [dif_pos hlt_s, distRow_getElem]
          apply le_antisymm
          · rw [distRowAt_le_iff]
            have hself := (distRowAt_le_iff L n u (t0 + 1) (distRowAt L n u (t0 + 1))).mp (le_refl _)
            refine ⟨hself.1, fun r htr hr hasc => ?_⟩
            by_cases hrt1 : r = t0 + 1
            · subst hrt1; rw [hasc_t01] at hasc; simp at hasc
            · have hr' : t0 + 1 ≤ r - 1 := by omega
              have hreq : r = (r - 1) + 1 := by omega
              rw [hreq] at hasc ⊢
              rw [hval_gt (r - 1) hr' (by omega)]
              exact hself.2 (r - 1) hr' (by omega) (by rw [← hasc_gt (r - 1) hr' (by omega)]; exact hasc)
          · rw [distRowAt_le_iff]
            have hself := (distRowAt_le_iff L n u' (t0 + 1) (distRowAt L n u' (t0 + 1))).mp (le_refl _)
            refine ⟨hself.1, fun r htr hr hasc => ?_⟩
            rw [← hval_gt r htr hr]
            exact hself.2 (r + 1) (by omega) (by omega) (by rw [hasc_gt r htr hr]; exact hasc)
        · rw [dif_neg hlt_s]
          apply le_antisymm
          · rw [distRowAt_le_iff]
            refine ⟨le_of_eq (hL_tail (t0 + 1) (by omega)), fun r htr hr hasc => ?_⟩
            have hreq : r = t0 + 1 := by omega
            subst hreq; rw [hasc_t01] at hasc; simp at hasc
          · rw [← hL_tail (t0 + 1) (by omega)]; exact le_sup_right
      · rw [dif_neg h2, distRow_getElem]
        have hLt_eq : L t = L (t - 1) := by
          rw [hL_tail t (by omega), hL_tail (t - 1) (by omega)]
        apply le_antisymm
        · rw [distRowAt_le_iff]
          have hself := (distRowAt_le_iff L n u (t - 1) (distRowAt L n u (t - 1))).mp (le_refl _)
          refine ⟨by rw [hLt_eq]; exact hself.1, fun r htr hr hasc => ?_⟩
          have hr' : t0 + 1 ≤ r - 1 := by omega
          have hreq : r = (r - 1) + 1 := by omega
          rw [hreq] at hasc ⊢
          rw [hval_gt (r - 1) hr' (by omega)]
          exact hself.2 (r - 1) (by omega) (by omega) (by rw [← hasc_gt (r - 1) hr' (by omega)]; exact hasc)
        · rw [distRowAt_le_iff]
          have hself := (distRowAt_le_iff L n u' t (distRowAt L n u' t)).mp (le_refl _)
          refine ⟨by rw [← hLt_eq]; exact hself.1, fun r htr hr hasc => ?_⟩
          rw [← hval_gt r (by omega) hr]
          exact hself.2 (r + 1) (by omega) (by omega) (by rw [hasc_gt r (by omega) hr]; exact hasc)

/-! ### Section 5B: Single-Step Decrement `δ → decDelta δ k`, `bvFlush`, `phi`, and Intertwining -/

section SingleStep

private def piv (w : List Step) (δ : ℕ → ℕ) (k : ℕ) : ℕ :=
  posN w δ (k - 1) + 1

private lemma tail_zero_dec {w : List Step} {δ : ℕ → ℕ} {k : ℕ}
    (htail : ∀ i, k < i → i ≤ northCount w → δ i = 0) :
    ∀ i, k < i → i ≤ northCount w → decDelta δ k i = 0 := by
  intro i hi1 hi2
  unfold decDelta
  rw [if_neg (by omega)]
  exact htail i hi1 hi2

private lemma piv_eq_posN_dec {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k) :
    piv w δ k = posN w (decDelta δ k) (k - 1) := by
  unfold piv
  exact (posN_dec_lt hδ hkn hδk (by omega)).symm

private lemma piv_lt_posN_k {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k) :
    piv w δ k < posN w δ k := by
  have hstep := xMax_step hδ (show k - 1 ≤ k by omega) hkn
  have hIcc : Finset.Icc (k - 1 + 1) k = {k} := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [hIcc, Finset.sum_singleton] at hstep
  have hmono := xMax_mono w δ (show k - 1 ≤ k by omega)
  unfold piv posN
  omega

private lemma piv_lt_bvLen {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k) :
    piv w δ k < bvLen w :=
  lt_trans (piv_lt_posN_k hδ hk1 hkn hδk) (posN_lt_bvLen w δ hkn)

private lemma isFixed_piv_false {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k) :
    isFixed w δ (piv w δ k) = false := by
  rw [Bool.eq_false_iff]; intro hf
  obtain ⟨z, hz, heq⟩ := (isFixed_true_iff w δ _).mp hf
  have hlt1 : posN w δ (k - 1) < posN w δ z := by unfold piv at heq; omega
  have hlt2 : posN w δ z < posN w δ k := by rw [heq]; exact piv_lt_posN_k hδ hk1 hkn hδk
  have h1 := (posN_le_iff w δ).mp (Nat.le_of_lt hlt1)
  have h2 := (posN_le_iff w δ).mp (Nat.le_of_lt hlt2)
  have hne1 : z ≠ k - 1 := fun h => by rw [h] at hlt1; exact lt_irrefl _ hlt1
  have hne2 : z ≠ k := fun h => by rw [h] at hlt2; exact lt_irrefl _ hlt2
  omega

private lemma isFixed_zero_dec_false {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k) :
    isFixed w (decDelta δ k) 0 = false := by
  rw [Bool.eq_false_iff]; intro hf
  obtain ⟨z, _, heq⟩ := (isFixed_true_iff w (decDelta δ k) 0).mp hf
  have h0 : 0 < posN w (decDelta δ k) 0 := by
    rw [posN_dec_lt hδ hkn hδk (by omega)]; omega
  have hle : posN w (decDelta δ k) 0 ≤ posN w (decDelta δ k) z :=
    (posN_le_iff w (decDelta δ k)).mpr (Nat.zero_le z)
  omega

private lemma isFixed_dec_shift_lt {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k)
    {i : ℕ} (hi : i < piv w δ k) :
    isFixed w (decDelta δ k) (i + 1) = isFixed w δ i := by
  apply Bool.eq_iff_iff.mpr
  rw [isFixed_true_iff, isFixed_true_iff]
  constructor
  · rintro ⟨z, hz, heq⟩
    by_cases hzk : z < k
    · rw [posN_dec_lt hδ hkn hδk hzk] at heq
      exact ⟨z, hz, by omega⟩
    · rw [posN_dec_ge (by omega : k ≤ z)] at heq
      have hge := (posN_le_iff w δ).mpr (show k ≤ z by omega)
      have hpiv := piv_lt_posN_k hδ hk1 hkn hδk
      omega
  · rintro ⟨z, hz, heq⟩
    have hzk : z < k := by
      by_contra hge; push Not at hge
      have := (posN_le_iff w δ).mpr hge
      have hpiv := piv_lt_posN_k hδ hk1 hkn hδk
      omega
    exact ⟨z, hz, by rw [posN_dec_lt hδ hkn hδk hzk, heq]⟩

private lemma isFixed_dec_gt {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k)
    {j : ℕ} (hj : piv w δ k < j) :
    isFixed w (decDelta δ k) j = isFixed w δ j := by
  apply Bool.eq_iff_iff.mpr
  rw [isFixed_true_iff, isFixed_true_iff]
  constructor
  · rintro ⟨z, hz, heq⟩
    have hzk : k ≤ z := by
      by_contra hlt; push Not at hlt
      have hle : posN w (decDelta δ k) z ≤ posN w (decDelta δ k) (k - 1) :=
        (posN_le_iff w (decDelta δ k)).mpr (by omega)
      rw [← piv_eq_posN_dec hδ hk1 hkn hδk] at hle
      omega
    exact ⟨z, hz, by rw [← posN_dec_ge hzk]; exact heq⟩
  · rintro ⟨z, hz, heq⟩
    have hzk : k ≤ z := by
      by_contra hlt; push Not at hlt
      have hle : posN w δ z ≤ posN w δ (k - 1) := (posN_le_iff w δ).mpr (by omega)
      unfold piv at hj; omega
    exact ⟨z, hz, by rw [posN_dec_ge hzk]; exact heq⟩

private lemma colOf_dec_shift_lt {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k)
    {i : ℕ} (hi : i < piv w δ k) (hm : isFixed w δ i = false) :
    colOf w (decDelta δ k) (i + 1) = colOf w δ i + 1 := by
  have hfilt : (Finset.range (northCount w + 1)).filter (fun y => posN w (decDelta δ k) y ≤ i + 1) =
      (Finset.range (northCount w + 1)).filter (fun y => posN w δ y ≤ i) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun _ => ?_
    by_cases hyk : y < k
    · rw [posN_dec_lt hδ hkn hδk hyk]; omega
    · rw [posN_dec_ge (by omega : k ≤ y)]
      have hge := (posN_le_iff w δ).mpr (show k ≤ y by omega)
      have hpiv := piv_lt_posN_k hδ hk1 hkn hδk
      constructor <;> intro <;> omega
  have hi_lt : i < bvLen w := lt_trans hi (piv_lt_bvLen hδ hk1 hkn hδk)
  have hr1 : 1 ≤ colOf w δ i := (colOf_movable_spec w δ hi_lt hm).1
  unfold colOf at hr1 ⊢
  rw [hfilt]
  omega

private lemma bMin_dec_shift_lt_iff {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k)
    {i : ℕ} (hi : i < piv w δ k) (hm : isFixed w δ i = false)
    {y : ℕ} (hyk : y < k) :
    bMin w (decDelta δ k) (i + 1) ≤ y ↔ bMin w δ i ≤ y := by
  have hi_lt : i < bvLen w := lt_trans hi (piv_lt_bvLen hδ hk1 hkn hδk)
  have hi1_lt : i + 1 < bvLen w := by have := piv_lt_bvLen hδ hk1 hkn hδk; omega
  have hm1 : isFixed w (decDelta δ k) (i + 1) = false := by
    rw [isFixed_dec_shift_lt hδ hk1 hkn hδk hi]; exact hm
  rw [bMin_movable_le_iff w (decDelta δ k) hi1_lt hm1 (by omega),
    bMin_movable_le_iff w δ hi_lt hm (by omega),
    xMin_dec_lt hδ hk1 hkn hδk hyk, xMax_dec_lt hδ hkn hδk hyk,
    colOf_dec_shift_lt hδ hk1 hkn hδk hi hm]
  omega

private lemma lt_piv_of_bMin_lt {w : List Step} {δ : ℕ → ℕ} {k : ℕ} (hkn : k ≤ northCount w)
    {i : Fin (bvLen w)} (hm : isFixed w δ i.val = false)
    (hbm : bMin w δ i.val < k) : i.val < piv w δ k := by
  have hbox : IsBox w δ i (k - 1) := ⟨hm, by omega, by omega⟩
  have := isBox_lt_posN hbox
  unfold piv; omega

private lemma dec_pos_and_lt_piv_of_bMin_lt {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k)
    {j : Fin (bvLen w)} (hm : isFixed w (decDelta δ k) j.val = false)
    (hbm : bMin w (decDelta δ k) j.val < k) :
    0 < j.val ∧ j.val < piv w δ k := by
  have hbox : IsBox w (decDelta δ k) j (k - 1) := ⟨hm, by omega, by omega⟩
  have hlt_piv : j.val < piv w δ k := by
    rw [piv_eq_posN_dec hδ hk1 hkn hδk]
    exact isBox_lt_posN hbox
  have hpos : 0 < j.val := by
    by_contra h0
    have hj0 : j.val = 0 := by omega
    have hcol0 : colOf w (decDelta δ k) 0 = 1 := by
      unfold colOf
      have hfilt : (Finset.range (northCount w + 1)).filter (fun y => posN w (decDelta δ k) y ≤ 0) = ∅ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
        intro _
        have h1 : 0 < posN w (decDelta δ k) 0 := by rw [posN_dec_lt hδ hkn hδk (by omega)]; omega
        have h2 := (posN_le_iff w (decDelta δ k)).mpr (Nat.zero_le y)
        omega
      rw [hfilt]; simp
    have hxm := ((bMin_movable_le_iff w (decDelta δ k) j.isLt hm (by omega : k - 1 ≤ northCount w)).mp
      (by omega : bMin w (decDelta δ k) j.val ≤ k - 1)).1
    rw [hj0, hcol0, xMin_dec_lt hδ hk1 hkn hδk (by omega)] at hxm
    omega
  exact ⟨hpos, hlt_piv⟩

private lemma bMin_piv_ge_k {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k) :
    k ≤ bMin w δ (piv w δ k) := by
  by_contra hlt; push Not at hlt
  have := lt_piv_of_bMin_lt hkn (i := ⟨piv w δ k, piv_lt_bvLen hδ hk1 hkn hδk⟩)
    (isFixed_piv_false hδ hk1 hkn hδk) hlt
  exact lt_irrefl _ this

private lemma bMin_gt_piv_ge_k {w : List Step} {δ : ℕ → ℕ} {k : ℕ} (hkn : k ≤ northCount w)
    {j : Fin (bvLen w)} (hj : piv w δ k < j.val)
    (hm : isFixed w δ j.val = false) : k ≤ bMin w δ j.val := by
  by_contra hlt; push Not at hlt
  have := lt_piv_of_bMin_lt hkn hm hlt
  omega

private lemma bMin_zero_dec_ge_k {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k) :
    k ≤ bMin w (decDelta δ k) 0 := by
  by_contra hlt; push Not at hlt
  have h0lt : 0 < bvLen w := by unfold bvLen; omega
  have := (dec_pos_and_lt_piv_of_bMin_lt hδ hk1 hkn hδk (j := ⟨0, h0lt⟩)
    (isFixed_zero_dec_false hδ hk1 hkn hδk) hlt).1
  exact lt_irrefl _ this

private lemma bMin_gt_piv_dec_ge_k {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k)
    {j : Fin (bvLen w)} (hj : piv w δ k < j.val)
    (hm : isFixed w (decDelta δ k) j.val = false) : k ≤ bMin w (decDelta δ k) j.val := by
  by_contra hlt; push Not at hlt
  have := (dec_pos_and_lt_piv_of_bMin_lt hδ hk1 hkn hδk hm hlt).2
  omega

/-- Flushing bijection `BV w δ ≃ BV w (decDelta δ k)` via `RowE w`. -/
private def bvFlush {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ) (k : ℕ) :
    BV w δ ≃ BV w (decDelta δ k) :=
  (bvEquivRowE hδ).trans (bvEquivRowE (isIncrement_decDelta hδ k)).symm

private lemma bvToRowE_bvFlush {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ) (k : ℕ)
    (b : BV w δ) :
    bvToRowE (isIncrement_decDelta hδ k) (bvFlush hδ k b) = bvToRowE hδ b :=
  bvToRowE_rowEToBV (isIncrement_decDelta hδ k) (bvToRowE hδ b)

/-- Shifting a set of indices `< piv` by `+1` commutes with `takeLargest`. -/
private def shiftSet {w : List Step} {δ : ℕ → ℕ} {k : ℕ} (_hpiv : piv w δ k < bvLen w)
    (S : Finset (Fin (bvLen w))) :
    Finset (Fin (bvLen w)) :=
  Finset.univ.filter fun j => ∃ i ∈ S, i.val + 1 = j.val

private lemma mem_shiftSet_iff {w : List Step} {δ : ℕ → ℕ} {k : ℕ} (hpiv : piv w δ k < bvLen w)
    {S : Finset (Fin (bvLen w))} {j : Fin (bvLen w)} :
    j ∈ shiftSet hpiv S ↔ ∃ i ∈ S, i.val + 1 = j.val := by
  simp [shiftSet]

private lemma shiftSet_card {w : List Step} {δ : ℕ → ℕ} {k : ℕ} (hpiv : piv w δ k < bvLen w)
    {S : Finset (Fin (bvLen w))} (hS : ∀ i ∈ S, i.val < piv w δ k) :
    (shiftSet hpiv S).card = S.card := by
  refine Finset.card_bij (fun j hj => ⟨j.val - 1, by omega⟩) ?_ ?_ ?_
  · intro j hj
    obtain ⟨i, hi, heq⟩ := (mem_shiftSet_iff hpiv).mp hj
    have : (⟨j.val - 1, by omega⟩ : Fin (bvLen w)) = i := Fin.ext (by dsimp only; omega)
    rw [this]; exact hi
  · intro j1 h1 j2 h2 heq
    obtain ⟨i1, _, heq1⟩ := (mem_shiftSet_iff hpiv).mp h1
    obtain ⟨i2, _, heq2⟩ := (mem_shiftSet_iff hpiv).mp h2
    have hv : j1.val - 1 = j2.val - 1 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro i hi
    have hi_piv := hS i hi
    exact ⟨⟨i.val + 1, by omega⟩, (mem_shiftSet_iff hpiv).mpr ⟨i, hi, rfl⟩, Fin.ext (by simp)⟩

private lemma takeLargest_shiftSet {w : List Step} {δ : ℕ → ℕ} {k : ℕ} (hpiv : piv w δ k < bvLen w)
    {B : Finset (Fin (bvLen w))} (hB : ∀ i ∈ B, i.val < piv w δ k) {c : ℕ} (hc : c ≤ B.card) :
    takeLargest (shiftSet hpiv B) c = shiftSet hpiv (takeLargest B c) := by
  set T := shiftSet hpiv (takeLargest B c)
  set B' := shiftSet hpiv B
  have hT_sub : T ⊆ B' := by
    intro j hj
    obtain ⟨i, hi, heq⟩ := (mem_shiftSet_iff hpiv).mp hj
    exact (mem_shiftSet_iff hpiv).mpr ⟨i, takeLargest_subset B c hi, heq⟩
  have hT_card : T.card = c := by
    rw [shiftSet_card hpiv (fun i hi => hB i (takeLargest_subset B c hi)), takeLargest_card B hc]
  have hC_card : (takeLargest B' c).card = T.card := by
    rw [takeLargest_card B' (by rw [shiftSet_card hpiv hB]; exact hc), hT_card]
  have hup : ∀ x ∈ B', ∀ z ∈ T, z < x → x ∈ T := by
    intro x hx z hz hzx
    obtain ⟨ix, hix, hxeq⟩ := (mem_shiftSet_iff hpiv).mp hx
    obtain ⟨iz, hiz, hzeq⟩ := (mem_shiftSet_iff hpiv).mp hz
    have hlt : iz < ix := by change iz.val < ix.val; change z.val < x.val at hzx; omega
    exact (mem_shiftSet_iff hpiv).mpr ⟨ix, takeLargest_gt B c hix hiz hlt, hxeq⟩
  by_contra hne
  have hnot1 : ¬ T ⊆ takeLargest B' c := fun h =>
    hne (Finset.eq_of_subset_of_card_le h (le_of_eq hC_card)).symm
  have hnot2 : ¬ takeLargest B' c ⊆ T := fun h =>
    hne (Finset.eq_of_subset_of_card_le h (le_of_eq hC_card.symm))
  rw [Finset.not_subset] at hnot1 hnot2
  obtain ⟨z, hzT, hzC⟩ := hnot1
  obtain ⟨x, hxC, hxT⟩ := hnot2
  rcases lt_trichotomy x z with hlt | rfl | hgt
  · exact hzC (takeLargest_gt B' c (hT_sub hzT) hxC hlt)
  · exact hxT hzT
  · exact hxT (hup x (takeLargest_subset B' c hxC) z hzT hgt)

private lemma bvFlush_lower_shift {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k) (b : BV w δ) :
    (∀ i : Fin (bvLen w), ∀ hi : i.val < piv w δ k,
      ((bvFlush hδ k b).val ⟨i.val + 1, by have := piv_lt_bvLen hδ hk1 hkn hδk; omega⟩ < k ↔ b.val i < k) ∧
      (b.val i < k → (bvFlush hδ k b).val ⟨i.val + 1, by have := piv_lt_bvLen hδ hk1 hkn hδk; omega⟩ = b.val i)) ∧
    k ≤ (bvFlush hδ k b).val ⟨0, by unfold bvLen; omega⟩ ∧
    (bvFlush hδ k b).val ⟨piv w δ k, piv_lt_bvLen hδ hk1 hkn hδk⟩ = k - 1 ∧
    (∀ j : Fin (bvLen w), piv w δ k < j.val → k ≤ (bvFlush hδ k b).val j) := by
  set r := bvToRowE hδ b
  set b' := bvFlush hδ k b
  have hpiv_lt : piv w δ k < bvLen w := piv_lt_bvLen hδ hk1 hkn hδk
  have hstep_y : ∀ y, y < k →
      (greedyFill (decDelta δ k) r y).1 = shiftSet hpiv_lt (greedyFill δ r y).1 ∧
      ∀ i : Fin (bvLen w), ∀ hi : i.val < piv w δ k,
        i ∈ (greedyFill δ r y).1 →
          (greedyFill (decDelta δ k) r y).2 ⟨i.val + 1, by omega⟩ = (greedyFill δ r y).2 i := by
    intro y
    induction y with
    | zero =>
      intro hyk
      dsimp only [greedyFill]
      set B0 := (movableIndices w δ).filter (fun i => bMin w δ i.val ≤ 0)
      set B0' := (movableIndices w (decDelta δ k)).filter (fun j => bMin w (decDelta δ k) j.val ≤ 0)
      have hB0_lt : ∀ i ∈ B0, i.val < piv w δ k := fun i hi => by
        simp only [B0, Finset.mem_filter, movableIndices, Finset.mem_univ, true_and] at hi
        exact lt_piv_of_bMin_lt hkn hi.1 (by omega)
      have hB0'_eq : B0' = shiftSet hpiv_lt B0 := by
        ext j; simp only [B0', mem_shiftSet_iff, B0, Finset.mem_filter, movableIndices,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hm, hbm⟩
          obtain ⟨hpos, hlt_p⟩ := dec_pos_and_lt_piv_of_bMin_lt hδ hk1 hkn hδk hm (by omega)
          refine ⟨⟨j.val - 1, by omega⟩, ⟨?_, ?_⟩, by dsimp only; omega⟩
          · have h1 := isFixed_dec_shift_lt hδ hk1 hkn hδk (i := j.val - 1) (by omega)
            have hsub : j.val - 1 + 1 = j.val := by omega
            rw [hsub] at h1; rw [← h1]; exact hm
          · have hm0 : isFixed w δ (j.val - 1) = false := by
              have h1 := isFixed_dec_shift_lt hδ hk1 hkn hδk (i := j.val - 1) (by omega)
              have hsub : j.val - 1 + 1 = j.val := by omega
              rw [hsub] at h1; rw [← h1]; exact hm
            have h2 := bMin_dec_shift_lt_iff hδ hk1 hkn hδk (i := j.val - 1) (by omega) hm0 hyk
            have hsub : j.val - 1 + 1 = j.val := by omega
            rw [hsub] at h2; exact h2.mp hbm
        · rintro ⟨i, ⟨hm, hbm⟩, heq⟩
          have hip : i.val < piv w δ k := lt_piv_of_bMin_lt hkn hm (by omega)
          have h1 := isFixed_dec_shift_lt hδ hk1 hkn hδk hip
          have h2 := bMin_dec_shift_lt_iff hδ hk1 hkn hδk hip hm hyk
          rw [heq] at h1 h2
          exact ⟨h1.trans hm, h2.mpr hbm⟩
      have hc0_le : rowEAt r 0 ≤ B0.card := by
        have h1 := card_movable_bMin_le hδ (Nat.zero_le (northCount w))
        have h2 := r.prefix_le ⟨0, Nat.zero_lt_succ _⟩
        simpa [B0, rowEAt] using h2.trans (le_of_eq h1.symm)
      have hC0' : takeLargest B0' (rowEAt r 0) = shiftSet hpiv_lt (takeLargest B0 (rowEAt r 0)) := by
        rw [hB0'_eq]; exact takeLargest_shiftSet hpiv_lt hB0_lt hc0_le
      refine ⟨hC0', fun i hi hiC => ?_⟩
      have hi1 : (⟨i.val + 1, by omega⟩ : Fin (bvLen w)) ∈ takeLargest B0' (rowEAt r 0) := by
        rw [hC0']; exact (mem_shiftSet_iff hpiv_lt).mpr ⟨i, hiC, rfl⟩
      rw [if_pos hi1, if_pos hiC]
    | succ y ih =>
      intro hy1k
      obtain ⟨hA_eq, hA_val⟩ := ih (by omega)
      dsimp only [greedyFill]
      set A := (greedyFill δ r y).1
      set A' := (greedyFill (decDelta δ k) r y).1
      set Ball := (movableIndices w δ).filter (fun i => bMin w δ i.val ≤ y + 1)
      set Ball' := (movableIndices w (decDelta δ k)).filter (fun j => bMin w (decDelta δ k) j.val ≤ y + 1)
      set By := Ball \ A
      set By' := Ball' \ A'
      have hBall_lt : ∀ i ∈ Ball, i.val < piv w δ k := fun i hi => by
        simp only [Ball, Finset.mem_filter, movableIndices, Finset.mem_univ, true_and] at hi
        exact lt_piv_of_bMin_lt hkn hi.1 (by omega)
      have hBall'_eq : Ball' = shiftSet hpiv_lt Ball := by
        ext j; simp only [Ball', mem_shiftSet_iff, Ball, Finset.mem_filter, movableIndices,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hm, hbm⟩
          obtain ⟨hpos, hlt_p⟩ := dec_pos_and_lt_piv_of_bMin_lt hδ hk1 hkn hδk hm (by omega)
          have hm0 : isFixed w δ (j.val - 1) = false := by
            have h1 := isFixed_dec_shift_lt hδ hk1 hkn hδk (i := j.val - 1) (by omega)
            have hsub : j.val - 1 + 1 = j.val := by omega
            rw [hsub] at h1; rw [← h1]; exact hm
          have h2 := bMin_dec_shift_lt_iff hδ hk1 hkn hδk (i := j.val - 1) (by omega) hm0 hy1k
          have hsub : j.val - 1 + 1 = j.val := by omega
          rw [hsub] at h2
          exact ⟨⟨j.val - 1, by omega⟩, ⟨hm0, h2.mp hbm⟩, by omega⟩
        · rintro ⟨i, ⟨hm, hbm⟩, heq⟩
          have hip : i.val < piv w δ k := lt_piv_of_bMin_lt hkn hm (by omega)
          have h1 := isFixed_dec_shift_lt hδ hk1 hkn hδk hip
          have h2 := bMin_dec_shift_lt_iff hδ hk1 hkn hδk hip hm hy1k
          rw [heq] at h1 h2
          exact ⟨h1.trans hm, h2.mpr hbm⟩
      have hBy'_eq : By' = shiftSet hpiv_lt By := by
        ext j; simp only [By', By, Finset.mem_sdiff, hBall'_eq, hA_eq, mem_shiftSet_iff]
        constructor
        · rintro ⟨⟨i, hiB, heq⟩, hnotA⟩
          refine ⟨i, ⟨hiB, fun hiA => hnotA ⟨i, hiA, heq⟩⟩, heq⟩
        · rintro ⟨i, ⟨hiB, hiNotA⟩, heq⟩
          refine ⟨⟨i, hiB, heq⟩, ?_⟩
          rintro ⟨i2, hi2A, heq2⟩
          have : i2 = i := Fin.ext (by omega)
          rw [this] at hi2A; exact hiNotA hi2A
      have hBy_lt : ∀ i ∈ By, i.val < piv w δ k := fun i hi => hBall_lt i (Finset.mem_sdiff.mp hi).1
      have hinv := greedyFill_inv hδ r y (by omega)
      have hA_sub_Ball : A ⊆ Ball := fun i hi => by
        have h := Finset.mem_filter.mp (hinv.1 hi)
        exact Finset.mem_filter.mpr ⟨h.1, by omega⟩
      have hBy_card : By.card + A.card = Ball.card := Finset.card_sdiff_add_card_eq_card hA_sub_Ball
      have hBall_card : Ball.card = ∑ i ∈ Finset.range (y + 2), eastAfter w i :=
        card_movable_bMin_le hδ (by omega)
      have hpre := r.prefix_le ⟨y + 1, by omega⟩
      have hsum_step : ∑ i ∈ Finset.range (y + 2), rowEAt r i =
          (∑ i ∈ Finset.range (y + 1), rowEAt r i) + rowEAt r (y + 1) := Finset.sum_range_succ _ _
      have hcy_le : rowEAt r (y + 1) ≤ By.card := by
        have h1 : A.card = ∑ i ∈ Finset.range (y + 1), rowEAt r i := hinv.2.1
        have h2 : ∑ i ∈ Finset.range (y + 2), rowEAt r i ≤ ∑ i ∈ Finset.range (y + 2), eastAfter w i := hpre
        omega
      have hCy' : takeLargest By' (rowEAt r (y + 1)) = shiftSet hpiv_lt (takeLargest By (rowEAt r (y + 1))) := by
        rw [hBy'_eq]; exact takeLargest_shiftSet hpiv_lt hBy_lt hcy_le
      refine ⟨?_, ?_⟩
      · rw [hA_eq, hCy']
        ext j; simp only [Finset.mem_union, mem_shiftSet_iff]
        constructor
        · rintro (⟨i, hi, heq⟩ | ⟨i, hi, heq⟩)
          · exact ⟨i, Or.inl hi, heq⟩
          · exact ⟨i, Or.inr hi, heq⟩
        · rintro ⟨i, hi1 | hi2, heq⟩
          · exact Or.inl ⟨i, hi1, heq⟩
          · exact Or.inr ⟨i, hi2, heq⟩
      · intro i hi hiU
        by_cases hiC : i ∈ takeLargest By (rowEAt r (y + 1))
        · have hiC' : (⟨i.val + 1, by omega⟩ : Fin (bvLen w)) ∈ takeLargest By' (rowEAt r (y + 1)) := by
            rw [hCy']; exact (mem_shiftSet_iff hpiv_lt).mpr ⟨i, hiC, rfl⟩
          rw [if_pos hiC', if_pos hiC]
        · have hiA : i ∈ A := by rcases Finset.mem_union.mp hiU with h | h <;> [exact h; exact absurd h hiC]
          have hiC' : (⟨i.val + 1, by omega⟩ : Fin (bvLen w)) ∉ takeLargest By' (rowEAt r (y + 1)) := by
            rw [hCy', mem_shiftSet_iff]; rintro ⟨i2, hi2, heq⟩
            have : i2 = i := Fin.ext (by dsimp only at heq; omega)
            rw [this] at hi2; exact hiC hi2
          rw [if_neg hiC', if_neg hiC]
          exact hA_val i hi hiA
  -- Also relate greedyFill at y = k - 1 to the final rowEToBV values!
  have hmono_fill : ∀ (δ₀ : ℕ → ℕ) (hδ₀ : IsIncrement w δ₀) (r₀ : RowE w) (y1 y2 : ℕ),
      y1 ≤ y2 → y2 ≤ northCount w →
      ∀ j : Fin (bvLen w),
        (j ∈ (greedyFill δ₀ r₀ y1).1 →
          j ∈ (greedyFill δ₀ r₀ y2).1 ∧ (greedyFill δ₀ r₀ y2).2 j = (greedyFill δ₀ r₀ y1).2 j) ∧
        (j ∉ (greedyFill δ₀ r₀ y1).1 → j ∈ (greedyFill δ₀ r₀ y2).1 →
          y1 < (greedyFill δ₀ r₀ y2).2 j) := by
    intro δ₀ hδ₀ r₀ y1 y2 h12 h2n
    induction y2 with
    | zero =>
      have hy1 : y1 = 0 := by omega
      subst hy1; intro j; exact ⟨fun h => ⟨h, rfl⟩, fun h1 h2 => False.elim (h1 h2)⟩
    | succ y2 ih =>
      by_cases heq : y1 = y2 + 1
      · subst heq; intro j; exact ⟨fun h => ⟨h, rfl⟩, fun h1 h2 => False.elim (h1 h2)⟩
      · have ih' := ih (by omega) (by omega)
        intro j
        dsimp only [greedyFill]
        set A := (greedyFill δ₀ r₀ y2).1
        set Cy := takeLargest (((movableIndices w δ₀).filter (fun i => bMin w δ₀ i.val ≤ y2 + 1)) \ A)
          (rowEAt r₀ (y2 + 1))
        have hdisj : Disjoint A Cy := by
          rw [Finset.disjoint_right]; intro x hx
          exact (Finset.mem_sdiff.mp (takeLargest_subset _ _ hx)).2
        refine ⟨fun hj1 => ?_, fun hj1 hjU => ?_⟩
        · obtain ⟨hjA, hval⟩ := (ih' j).1 hj1
          have hnotC : j ∉ Cy := fun h => Finset.disjoint_left.mp hdisj hjA h
          exact ⟨Finset.mem_union_left _ hjA, by rw [if_neg hnotC, hval]⟩
        · rcases Finset.mem_union.mp hjU with hjA | hjC
          · have hnotC : j ∉ Cy := fun h => Finset.disjoint_left.mp hdisj hjA h
            rw [if_neg hnotC]; exact (ih' j).2 hj1 hjA
          · rw [if_pos hjC]; omega
  obtain ⟨hA_km1, hval_km1⟩ := hstep_y (k - 1) (by omega)
  have hinv_δ := greedyFill_inv hδ r (k - 1) (by omega)
  have hinv_δ' := greedyFill_inv (isIncrement_decDelta hδ k) r (k - 1) (by omega)
  have hb_eq_fill : rowEToBV hδ r = b := rowEToBV_bvToRowE hδ b
  have hA_top_δ : (greedyFill δ r (northCount w)).1 = movableIndices w δ := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; exact (Finset.mem_filter.mp ((greedyFill_inv hδ r (northCount w) (le_refl _)).1 hx)).1
    · rw [card_movableIndices, (greedyFill_inv hδ r (northCount w) (le_refl _)).2.1]
      have hsum : ∑ i ∈ Finset.range (northCount w + 1), rowEAt r i = ∑ y, r.e y := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun y _ => by simp [rowEAt, y.isLt]
      rw [hsum, r.sum_eq]
  have hA_top_δ' : (greedyFill (decDelta δ k) r (northCount w)).1 = movableIndices w (decDelta δ k) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact (Finset.mem_filter.mp ((greedyFill_inv (isIncrement_decDelta hδ k) r (northCount w) (le_refl _)).1 hx)).1
    · rw [card_movableIndices, (greedyFill_inv (isIncrement_decDelta hδ k) r (northCount w) (le_refl _)).2.1]
      have hsum : ∑ i ∈ Finset.range (northCount w + 1), rowEAt r i = ∑ y, r.e y := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun y _ => by simp [rowEAt, y.isLt]
      rw [hsum, r.sum_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    set i' : Fin (bvLen w) := ⟨i.val + 1, by omega⟩
    by_cases hf : isFixed w δ i.val = true
    · obtain ⟨z, hz, hzeq⟩ := (isFixed_true_iff w δ i.val).mp hf
      have hzk : z < k := by
        by_contra hge; push Not at hge
        have := (posN_le_iff w δ).mpr hge
        have hpiv := piv_lt_posN_k hδ hk1 hkn hδk; omega
      have hi_eq : i = ⟨posN w δ z, posN_lt_bvLen w δ hz⟩ := Fin.ext hzeq.symm
      have hi'_eq : i' = ⟨posN w (decDelta δ k) z, posN_lt_bvLen w (decDelta δ k) hz⟩ :=
        Fin.ext (by dsimp only [i']; rw [posN_dec_lt hδ hkn hδk hzk, hzeq])
      have hbi : b.val i = z := by rw [hi_eq, b.fixed z hz]
      have hbi' : b'.val i' = z := by rw [hi'_eq, b'.fixed z hz]
      exact ⟨by rw [hbi, hbi'], fun _ => by rw [hbi, hbi']⟩
    · have hm : isFixed w δ i.val = false := by cases h' : isFixed w δ i.val <;> simp_all
      have hm' : isFixed w (decDelta δ k) i'.val = false := by
        dsimp only [i']; rw [isFixed_dec_shift_lt hδ hk1 hkn hδk hi]; exact hm
      have hb_val : b.val i = (greedyFill δ r (northCount w)).2 i := by
        rw [← hb_eq_fill]; rfl
      have hb'_val : b'.val i' = (greedyFill (decDelta δ k) r (northCount w)).2 i' := rfl
      have hmi : i ∈ (greedyFill δ r (northCount w)).1 := by
        rw [hA_top_δ]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
      have hmi' : i' ∈ (greedyFill (decDelta δ k) r (northCount w)).1 := by
        rw [hA_top_δ']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩
      have hm_km1 := hmono_fill δ hδ r (k - 1) (northCount w) (by omega) (le_refl _) i
      have hm'_km1 := hmono_fill (decDelta δ k) (isIncrement_decDelta hδ k) r (k - 1) (northCount w) (by omega) (le_refl _) i'
      have hiff_mem : i' ∈ (greedyFill (decDelta δ k) r (k - 1)).1 ↔ i ∈ (greedyFill δ r (k - 1)).1 := by
        rw [hA_km1, mem_shiftSet_iff]
        constructor
        · rintro ⟨i2, hi2, heq⟩; have : i2 = i := Fin.ext (by dsimp only [i'] at heq; omega); rwa [← this]
        · intro hi1; exact ⟨i, hi1, rfl⟩
      by_cases hiA : i ∈ (greedyFill δ r (k - 1)).1
      · have hiA' := hiff_mem.mpr hiA
        have h1 : b.val i = (greedyFill δ r (k - 1)).2 i := by rw [hb_val, (hm_km1.1 hiA).2]
        have h2 : b'.val i' = (greedyFill (decDelta δ k) r (k - 1)).2 i' := by rw [hb'_val, (hm'_km1.1 hiA').2]
        have h3 : (greedyFill (decDelta δ k) r (k - 1)).2 i' = (greedyFill δ r (k - 1)).2 i :=
          hval_km1 i hi hiA
        have hlt : b.val i < k := by rw [h1]; have := (hinv_δ.2.2.1 i hiA).2; omega
        exact ⟨by rw [h2, h3, ← h1], fun _ => by rw [h2, h3, ← h1]⟩
      · have hiA' : i' ∉ (greedyFill (decDelta δ k) r (k - 1)).1 := fun h => hiA (hiff_mem.mp h)
        have hge1 : k - 1 < b.val i := by rw [hb_val]; exact hm_km1.2 hiA hmi
        have hge2 : k - 1 < b'.val i' := by rw [hb'_val]; exact hm'_km1.2 hiA' hmi'
        exact ⟨by constructor <;> intro <;> omega, fun h => by omega⟩
  · exact le_trans (bMin_zero_dec_ge_k hδ hk1 hkn hδk) (b'.lower ⟨0, by unfold bvLen; omega⟩)
  · have hfix := b'.fixed (k - 1) (by omega)
    have heq : (⟨piv w δ k, hpiv_lt⟩ : Fin (bvLen w)) =
        ⟨posN w (decDelta δ k) (k - 1), posN_lt_bvLen w (decDelta δ k) (by omega)⟩ :=
      Fin.ext (piv_eq_posN_dec hδ hk1 hkn hδk)
    rw [heq, hfix]
  · intro j hj
    by_cases hf : isFixed w (decDelta δ k) j.val = true
    · obtain ⟨z, hz, hzeq⟩ := (isFixed_true_iff w (decDelta δ k) j.val).mp hf
      have hj_eq : j = ⟨posN w (decDelta δ k) z, posN_lt_bvLen w (decDelta δ k) hz⟩ := Fin.ext hzeq.symm
      rw [hj_eq, b'.fixed z hz]
      by_contra hlt; push Not at hlt
      have hle : posN w (decDelta δ k) z ≤ posN w (decDelta δ k) (k - 1) :=
        (posN_le_iff w (decDelta δ k)).mpr (by omega)
      rw [← piv_eq_posN_dec hδ hk1 hkn hδk] at hle; omega
    · have hm : isFixed w (decDelta δ k) j.val = false := by
        cases h' : isFixed w (decDelta δ k) j.val <;> simp_all
      exact le_trans (bMin_gt_piv_dec_ge_k hδ hk1 hkn hδk hj hm) (b'.lower j)

private lemma upperSeq_bvFlush {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hkn : k ≤ northCount w)
    (htail : ∀ i, k < i → i ≤ northCount w → δ i = 0) (b : BV w δ) :
    upperSeq w (decDelta δ k) k (bvFlush hδ k b) = upperSeq w δ k b := by
  have hδ' := isIncrement_decDelta hδ k
  have htail' := tail_zero_dec (δ := δ) (k := k) htail
  apply eq_of_pairwise_ge_of_count_eq
    (upperSeq_pairwise_ge hkn htail' (bvFlush hδ k b))
    (upperSeq_pairwise_ge hkn htail b)
  intro y
  have hcnt_eq : ∀ (δ₀ : ℕ → ℕ) (hδ₀ : IsIncrement w δ₀) (x : BV w δ₀),
      (upperSeq w δ₀ k x).count y =
        if k ≤ y ∧ y ≤ northCount w then rowEAt (bvToRowE hδ₀ x) y else 0 := by
    intro δ₀ hδ₀ x
    have hcount_map : (upperSeq w δ₀ k x).count y =
        ((upperIdxs w δ₀ k x).filter (fun i => decide (x.val i = y))).length := by
      unfold upperSeq
      rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
      rfl
    rw [hcount_map]
    by_cases hy : k ≤ y ∧ y ≤ northCount w
    · rw [if_pos hy]
      have hnd : ((upperIdxs w δ₀ k x).filter (fun i => decide (x.val i = y))).Nodup :=
        (upperIdxs_nodup k x).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      have hset : ((upperIdxs w δ₀ k x).filter (fun i => decide (x.val i = y))).toFinset =
          (movableIndices w δ₀).filter (fun i => x.val i = y) := by
        ext i; simp only [List.mem_toFinset, List.mem_filter, mem_upperIdxs_iff, decide_eq_true_eq,
          Finset.mem_filter, movableIndices, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hm, _⟩, heq⟩; exact ⟨hm, heq⟩
        · rintro ⟨hm, heq⟩; exact ⟨⟨hm, by omega⟩, heq⟩
      rw [hset]
      simp [rowEAt, bvToRowE, Nat.lt_succ_of_le hy.2]
    · rw [if_neg hy]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro i hi
      simp only [mem_upperIdxs_iff] at hi
      simp only [decide_eq_true_eq]
      have := x.upper i; omega
  rw [hcnt_eq _ hδ' (bvFlush hδ k b), hcnt_eq _ hδ b, bvToRowE_bvFlush hδ k b]

/-- The intertwining bijection `phi = bvFlush ∘ tauUp : BV w δ ≃ BV w (decDelta δ k)`. -/
private def phi {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ) (k : ℕ) :
    BV w δ ≃ BV w (decDelta δ k) :=
  (tauUp w δ k).trans (bvFlush hδ k)

private lemma phi_lower_shift {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k) (b : BV w δ) :
    (∀ i : Fin (bvLen w), ∀ hi : i.val < piv w δ k,
      ((phi hδ k b).val ⟨i.val + 1, by have := piv_lt_bvLen hδ hk1 hkn hδk; omega⟩ < k ↔ b.val i < k) ∧
      (b.val i < k → (phi hδ k b).val ⟨i.val + 1, by have := piv_lt_bvLen hδ hk1 hkn hδk; omega⟩ = b.val i)) ∧
    k ≤ (phi hδ k b).val ⟨0, by unfold bvLen; omega⟩ ∧
    (phi hδ k b).val ⟨piv w δ k, piv_lt_bvLen hδ hk1 hkn hδk⟩ = k - 1 ∧
    (∀ j : Fin (bvLen w), piv w δ k < j.val → k ≤ (phi hδ k b).val j) := by
  have h1 := bvFlush_lower_shift hδ hk1 hkn hδk (tauUp w δ k b)
  refine ⟨fun i hi => ?_, h1.2.1, h1.2.2.1, h1.2.2.2⟩
  have h2 := h1.1 i hi
  have h3 := tauUp_preserves_lt k b i
  exact ⟨h2.1.trans h3.1, fun hlt => (h2.2 (h3.1.mpr hlt)).trans (h3.2 hlt)⟩

private lemma phi_upperSeq {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hkn : k ≤ northCount w)
    (htail : ∀ i, k < i → i ≤ northCount w → δ i = 0) (b : BV w δ) :
    upperSeq w (decDelta δ k) k (phi hδ k b) =
      distRow (LUpper w δ k) (northCount w) (upperSeq w δ k b) := by
  change upperSeq w (decDelta δ k) k (bvFlush hδ k (tauUp w δ k b)) = _
  rw [upperSeq_bvFlush hδ hkn htail (tauUp w δ k b),
    upperSeq_tauUp_eq_distRow hδ hkn htail b]

private lemma phi_eq_tauUp_bvFlush {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k)
    (htail : ∀ i, k < i → i ≤ northCount w → δ i = 0) (b : BV w δ) :
    phi hδ k b = tauUp w (decDelta δ k) k (bvFlush hδ k b) := by
  have hδ' := isIncrement_decDelta hδ k
  have htail' := tail_zero_dec (δ := δ) (k := k) htail
  apply bv_eq_of_lower_and_upperSeq (k := k)
  · intro j
    have hfl := bvFlush_lower_shift hδ hk1 hkn hδk b
    have hph := phi_lower_shift hδ hk1 hkn hδk b
    have htu := tauUp_preserves_lt k (bvFlush hδ k b) j
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by unfold bvLen; omega⟩ := Fin.ext hj0
      rw [hj_eq] at htu ⊢
      have h1 := hph.2.1; have h2 := hfl.2.1
      exact ⟨by constructor <;> intro h <;> [omega; exact absurd (htu.1.mp h) (by omega)], fun h => by omega⟩
    · by_cases hjp : j.val < piv w δ k
      · set i : Fin (bvLen w) := ⟨j.val - 1, by have := piv_lt_bvLen hδ hk1 hkn hδk; omega⟩
        have hi_lt : i.val < piv w δ k := by dsimp only [i]; omega
        have hj_eq : j = ⟨i.val + 1, by have := piv_lt_bvLen hδ hk1 hkn hδk; omega⟩ :=
          Fin.ext (by dsimp only [i]; omega)
        have h1 := hph.1 i hi_lt
        have h2 := hfl.1 i hi_lt
        rw [hj_eq] at htu ⊢
        exact ⟨h1.1.trans (h2.1.symm.trans htu.1.symm),
          fun hlt => by rw [h1.2 (h1.1.mp hlt), htu.2 (h2.1.mpr (h1.1.mp hlt)), h2.2 (h1.1.mp hlt)]⟩
      · by_cases hjeq : j.val = piv w δ k
        · have hj_eq : j = ⟨piv w δ k, piv_lt_bvLen hδ hk1 hkn hδk⟩ := Fin.ext hjeq
          rw [hj_eq] at htu ⊢
          rw [hph.2.2.1, htu.2 (by rw [hfl.2.2.1]; omega), hfl.2.2.1]
          exact ⟨Iff.rfl, fun _ => rfl⟩
        · have h1 := hph.2.2.2 j (by omega)
          have h2 := hfl.2.2.2 j (by omega)
          exact ⟨by constructor <;> intro h <;> [omega; exact absurd (htu.1.mp h) (by omega)], fun h => by omega⟩
  · rw [phi_upperSeq hδ hkn htail b,
      upperSeq_tauUp_eq_distRow hδ' hkn htail' (bvFlush hδ k b),
      upperSeq_bvFlush hδ hkn htail b]
    have hL : LUpper w (decDelta δ k) k = LUpper w δ k := funext fun t => LUpper_decDelta w δ hkn t
    rw [hL]

/-- Helper: inserting a single element into a strictly increasing `Fin` list preserves sorting. -/
private lemma upperIdxs_insert_one {w : List Step} {δ₀ : ℕ → ℕ} {k : ℕ}
    {a b : BV w δ₀} {i : Fin (bvLen w)}
    (hm : isFixed w δ₀ i.val = false)
    (hai : a.val i < k) (hbi : k ≤ b.val i)
    (hother : ∀ j : Fin (bvLen w), j ≠ i → b.val j = a.val j) :
    let U := upperIdxs w δ₀ k a
    let t := (U.filter (fun m => decide (m.val < i.val))).length
    t ≤ U.length ∧
    upperIdxs w δ₀ k b = insertAt t i U ∧
    (∀ s (hs : s < t), (U[s]'(lt_of_lt_of_le hs (List.length_filter_le _ _))).val < i.val) ∧
    (∀ s (hs : s < U.length), t ≤ s → i.val < (U[s]'hs).val) := by
  set U := upperIdxs w δ₀ k a
  set V := upperIdxs w δ₀ k b
  set t := (U.filter (fun m => decide (m.val < i.val))).length
  have hU_sort : U.Pairwise (· < ·) := upperIdxs_pairwise_lt k a
  have hV_sort : V.Pairwise (· < ·) := upperIdxs_pairwise_lt k b
  have ht_le : t ≤ U.length := List.length_filter_le _ _
  have hi_notU : i ∉ U := fun h => by have := (mem_upperIdxs_iff.mp h).2; omega
  have hU_split : U = U.filter (fun m => decide (m.val < i.val)) ++
      U.filter (fun m => decide (i.val < m.val)) := by
    have haux : ∀ (L : List (Fin (bvLen w))), L.Pairwise (· < ·) → i ∉ L →
        L = L.filter (fun m => decide (m.val < i.val)) ++ L.filter (fun m => decide (i.val < m.val)) := by
      intro L
      induction L with
      | nil => intro _ _; rfl
      | cons hd tl ih =>
        intro hp hnot
        rw [List.pairwise_cons] at hp
        have hne : hd ≠ i := fun h => hnot (h ▸ List.mem_cons_self)
        have hnot_tl : i ∉ tl := fun h => hnot (List.mem_cons_of_mem hd h)
        by_cases hlt : hd.val < i.val
        · have hnotgt : ¬ i.val < hd.val := by omega
          simp only [List.filter_cons, hlt, decide_true, hnotgt, decide_false]
          exact congrArg (hd :: ·) (ih hp.2 hnot_tl)
        · have hgt : i.val < hd.val := by
            have : hd.val ≠ i.val := fun h => hne (Fin.ext h)
            omega
          have htl_gt : ∀ m ∈ tl, i.val < m.val := fun m hm => lt_trans hgt (hp.1 m hm)
          have htl_lt_nil : tl.filter (fun m => decide (m.val < i.val)) = [] := by
            rw [List.filter_eq_nil_iff]; intro m hm; simp only [decide_eq_true_eq]
            have := htl_gt m hm; omega
          have htl_gt_all : tl.filter (fun m => decide (i.val < m.val)) = tl := by
            rw [List.filter_eq_self]; intro m hm; simp only [decide_eq_true_eq]
            exact htl_gt m hm
          rw [List.filter_cons, List.filter_cons, if_neg (by simp [hlt]), if_pos (by simp [hgt]),
            htl_lt_nil, htl_gt_all, List.nil_append]
    exact haux U hU_sort hi_notU
  have htake : U.take t = U.filter (fun m => decide (m.val < i.val)) := by
    conv_lhs => rw [hU_split]
    rw [List.take_left]
  have hdrop : U.drop t = U.filter (fun m => decide (i.val < m.val)) := by
    conv_lhs => rw [hU_split]
    rw [List.drop_left]
  have hlt_part : ∀ s (hs : s < t), (U[s]'(lt_of_lt_of_le hs ht_le)).val < i.val := by
    intro s hs
    have hmem : (U.take t)[s]'(by rw [htake]; exact hs) ∈ U.take t := List.getElem_mem _
    rw [List.getElem_take] at hmem
    have hmem' : U[s]'(lt_of_lt_of_le hs ht_le) ∈ U.filter (fun m => decide (m.val < i.val)) :=
      htake ▸ hmem
    exact decide_eq_true_eq.mp (List.mem_filter.mp hmem').2
  have hgt_part : ∀ s (hs : s < U.length), t ≤ s → i.val < (U[s]'hs).val := by
    intro s hs hts
    have hs' : s - t < (U.drop t).length := by simp; omega
    have hmem : (U.drop t)[s - t]'hs' ∈ U.filter (fun m => decide (i.val < m.val)) := by
      rw [← hdrop]; exact List.getElem_mem _
    rw [List.getElem_drop] at hmem
    have hsub : t + (s - t) = s := by omega
    simp only [hsub] at hmem
    exact decide_eq_true_eq.mp (List.mem_filter.mp hmem).2
  -- Show insertAt t i U is strictly sorted and has exact same elements as V!
  have hins_sort : (insertAt t i U).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro r1 r2 h1 h2 h12
    rw [insertAt_getElem t i U ht_le h1, insertAt_getElem t i U ht_le h2]
    by_cases ha1 : r1 < t
    · rw [dif_pos ha1]
      by_cases ha2 : r2 < t
      · rw [dif_pos ha2]; exact List.pairwise_iff_getElem.mp hU_sort r1 r2 (by omega) (by omega) h12
      · rw [dif_neg ha2]
        by_cases ha2e : r2 = t
        · rw [dif_pos ha2e]; exact hlt_part r1 ha1
        · rw [dif_neg ha2e]
          exact lt_trans (hlt_part r1 ha1) (hgt_part (r2 - 1) (by have := insertAt_length t i U ht_le; omega) (by omega))
    · rw [dif_neg ha1]
      by_cases ha1e : r1 = t
      · rw [dif_pos ha1e, dif_neg (by omega), dif_neg (by omega)]
        exact hgt_part (r2 - 1) (by have := insertAt_length t i U ht_le; omega) (by omega)
      · rw [dif_neg ha1e, dif_neg (by omega), dif_neg (by omega)]
        exact List.pairwise_iff_getElem.mp hU_sort (r1 - 1) (r2 - 1)
          (by have := insertAt_length t i U ht_le; omega)
          (by have := insertAt_length t i U ht_le; omega) (by omega)
  have hmem_iff : ∀ j : Fin (bvLen w), j ∈ V ↔ j ∈ insertAt t i U := by
    intro j
    have hins_mem : j ∈ insertAt t i U ↔ j = i ∨ j ∈ U := by
      unfold insertAt
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inr (List.mem_of_mem_take h)
        · exact Or.inl rfl
        · exact Or.inr (List.mem_of_mem_drop h)
      · rintro (rfl | hjU)
        · exact Or.inl (Or.inr rfl)
        · rw [← List.take_append_drop t U] at hjU
          rcases List.mem_append.mp hjU with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
    rw [hins_mem, mem_upperIdxs_iff, mem_upperIdxs_iff]
    by_cases hji : j = i
    · subst hji; simp [hm, hbi]
    · rw [hother j hji]; simp [hji]
  -- Two strictly increasing lists of Fin (bvLen w) with the same membership are equal!
  have heq_list : V = insertAt t i U := by
    have haux : ∀ (L1 L2 : List (Fin (bvLen w))), L1.Pairwise (· < ·) → L2.Pairwise (· < ·) →
        (∀ x, x ∈ L1 ↔ x ∈ L2) → L1 = L2 := by
      intro L1
      induction L1 with
      | nil =>
        intro L2 _ _ hiff
        cases L2 with
        | nil => rfl
        | cons x xs => exfalso; exact absurd ((hiff x).mpr List.mem_cons_self) (by simp)
      | cons a as ih =>
        intro L2 h1 h2 hiff
        cases L2 with
        | nil => exfalso; exact absurd ((hiff a).mp List.mem_cons_self) (by simp)
        | cons b bs =>
          rw [List.pairwise_cons] at h1 h2
          have hab : a = b := by
            have ha_in : a ∈ b :: bs := (hiff a).mp List.mem_cons_self
            have hb_in : b ∈ a :: as := (hiff b).mpr List.mem_cons_self
            rcases List.mem_cons.mp ha_in with rfl | ha_bs
            · rfl
            · rcases List.mem_cons.mp hb_in with rfl | hb_as
              · rfl
              · exact absurd (lt_trans (h1.1 b hb_as) (h2.1 a ha_bs)) (lt_irrefl _)
          subst hab
          congr 1
          apply ih bs h1.2 h2.2
          intro x
          have hne_a : x ∈ as → x ≠ a := fun hx h => absurd (h ▸ h1.1 x hx) (lt_irrefl _)
          have hne_b : x ∈ bs → x ≠ a := fun hx h => absurd (h ▸ h2.1 x hx) (lt_irrefl _)
          constructor
          · intro hx
            rcases List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem a hx)) with rfl | h
            · exact absurd rfl (hne_a hx)
            · exact h
          · intro hx
            rcases List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem a hx)) with rfl | h
            · exact absurd rfl (hne_b hx)
            · exact h
    exact haux V (insertAt t i U) hV_sort hins_sort hmem_iff
  exact ⟨ht_le, heq_list, hlt_part, hgt_part⟩

/-- Forward single lower-rotation preservation under `phi`. -/
private lemma phi_lower_rot {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k)
    (htail : ∀ i, k < i → i ≤ northCount w → δ i = 0)
    {i : Fin (bvLen w)} {y : ℕ} {a b : BV w δ}
    (hyk : y < k) (hrot : BVRotAt i y a b) :
    let i' : Fin (bvLen w) := ⟨i.val + 1, by
      have := lt_piv_of_bMin_lt hkn hrot.1.1 (lt_of_le_of_lt hrot.1.2.1 hyk)
      have := piv_lt_bvLen hδ hk1 hkn hδk; omega⟩
    BVRotAt i' y (phi hδ k a) (phi hδ k b) := by
  obtain ⟨hbox, hai, hfirst, hupd⟩ := hrot
  have hi_piv : i.val < piv w δ k := lt_piv_of_bMin_lt hkn hbox.1 (lt_of_le_of_lt hbox.2.1 hyk)
  have hpiv_lt : piv w δ k < bvLen w := piv_lt_bvLen hδ hk1 hkn hδk
  set i' : Fin (bvLen w) := ⟨i.val + 1, by omega⟩
  have hδ' := isIncrement_decDelta hδ k
  have htail' := tail_zero_dec (δ := δ) (k := k) htail
  have hbox' : IsBox w (decDelta δ k) i' y :=
    ⟨by dsimp only [i']; rw [isFixed_dec_shift_lt hδ hk1 hkn hδk hi_piv]; exact hbox.1,
     by dsimp only [i']; rw [bMin_dec_shift_lt_iff hδ hk1 hkn hδk hi_piv hbox.1 hyk]; exact hbox.2.1,
     by omega⟩
  have hpa := phi_lower_shift hδ hk1 hkn hδk a
  have hpb := phi_lower_shift hδ hk1 hkn hδk b
  have hpai' : (phi hδ k a).val i' = y := (hpa.1 i hi_piv).2 (by omega) |>.trans hai
  have hfirst' : ∀ j : Fin (bvLen w), j.val < i'.val → (phi hδ k a).val j ≠ y := by
    intro j hj
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by unfold bvLen; omega⟩ := Fin.ext hj0
      rw [hj_eq]; have := hpa.2.1; omega
    · set m : Fin (bvLen w) := ⟨j.val - 1, by omega⟩
      have hm_piv : m.val < piv w δ k := by dsimp only [m, i'] at hj ⊢; omega
      have hj_eq : j = ⟨m.val + 1, by omega⟩ := Fin.ext (by dsimp only [m]; omega)
      rw [hj_eq]
      by_cases ham : a.val m < k
      · rw [(hpa.1 m hm_piv).2 ham]
        exact hfirst m (by dsimp only [m, i'] at hj ⊢; omega)
      · have hge : ¬ (phi hδ k a).val ⟨m.val + 1, by omega⟩ < k := fun h => ham ((hpa.1 m hm_piv).1.mp h)
        omega
  have hasc' : IsAscent (phi hδ k a) i' y := ⟨hbox', hpai', hfirst'⟩
  set btgt := bvToggleFun w (decDelta δ k) i' y (phi hδ k a)
  have hrot_tgt : BVRotAt i' y (phi hδ k a) btgt := bvToggleFun_of_ascent hasc'
  suffices hEq : btgt = phi hδ k b by rw [← hEq]; exact hrot_tgt
  -- Now compare btgt and phi hδ k b via bv_eq_of_lower_and_upperSeq!
  set j0 := firstGt a i y
  set c := a.val j0
  have hspec := firstGt_spec a hbox.1 hbox.2.2
  have hspec_gt : y < c := hspec.2.1
  have hbi : b.val i = c := by rw [hupd i, if_pos rfl]
  by_cases hck : c < k
  · -- Case 1: c < k (stays below threshold k!)
    have hj0_lt_piv : j0.val < piv w δ k := by
      -- Since posN (k - 1) = piv - 1 has value k - 1 ≥ c > y? Wait: if y = k - 1, c < k impossible!
      have hy_lt : y < k - 1 := by omega
      have hi_lt_pkm1 : i.val < posN w δ (k - 1) := by
        have := isBox_lt_posN hbox
        have := posN_strictMono w δ hy_lt; omega
      have hj0_le : j0.val ≤ posN w δ (k - 1) := by
        by_contra hgt; push Not at hgt
        have := hspec.2.2 ⟨posN w δ (k - 1), posN_lt_bvLen w δ (by omega)⟩ hi_lt_pkm1 hgt
        rw [a.fixed (k - 1) (by omega)] at this; omega
      unfold piv; omega
    -- Show firstGt (phi a) i' y = ⟨j0.val + 1, _⟩!
    set j0' : Fin (bvLen w) := ⟨j0.val + 1, by omega⟩
    have hfg' : firstGt (phi hδ k a) i' y = j0' := by
      have hsp' := firstGt_spec (phi hδ k a) hbox'.1 hbox'.2.2
      apply Fin.ext
      have hle : (firstGt (phi hδ k a) i' y).val ≤ j0'.val := by
        by_contra hgt; push Not at hgt
        have h1 := hsp'.2.2 j0' (by dsimp only [i', j0']; have := hspec.1; omega) hgt
        have h2 : (phi hδ k a).val j0' = c := (hpa.1 j0 hj0_lt_piv).2 hck
        omega
      have hge : j0'.val ≤ (firstGt (phi hδ k a) i' y).val := by
        by_contra hlt; push Not at hlt
        set g := firstGt (phi hδ k a) i' y
        set m : Fin (bvLen w) := ⟨g.val - 1, by omega⟩
        have hm_piv : m.val < piv w δ k := by dsimp only [m, j0'] at hlt ⊢; omega
        have hg_eq : g = ⟨m.val + 1, by omega⟩ := Fin.ext (by dsimp only [m, i'] at hsp' ⊢; omega)
        have hma : a.val m ≤ y := hspec.2.2 m (by dsimp only [m, i'] at hsp' ⊢; omega)
          (by dsimp only [m, j0'] at hlt ⊢; omega)
        have hpg : (phi hδ k a).val g = a.val m := by rw [hg_eq]; exact (hpa.1 m hm_piv).2 (by omega)
        have := hsp'.2.1; omega
      omega
    have hbtgt_i' : btgt.val i' = c := by
      rw [hrot_tgt.2.2.2 i', if_pos rfl, hfg']
      exact (hpa.1 j0 hj0_lt_piv).2 hck
    apply bv_eq_of_lower_and_upperSeq (k := k)
    · intro j
      by_cases hji' : j = i'
      · subst hji'
        have hpb_i' : (phi hδ k b).val i' = c := by rw [(hpb.1 i hi_piv).2 (by omega), hbi]
        rw [hbtgt_i', hpb_i']
        exact ⟨Iff.rfl, fun _ => rfl⟩
      · rw [hrot_tgt.2.2.2 j, if_neg hji']
        by_cases hj0 : j.val = 0
        · have hj_eq : j = ⟨0, by unfold bvLen; omega⟩ := Fin.ext hj0
          rw [hj_eq]; have := hpa.2.1; have := hpb.2.1
          exact ⟨by constructor <;> intro <;> omega, fun h => by omega⟩
        · by_cases hjp : j.val < piv w δ k
          · set m : Fin (bvLen w) := ⟨j.val - 1, by omega⟩
            have hm_piv : m.val < piv w δ k := by dsimp only [m]; omega
            have hj_eq : j = ⟨m.val + 1, by omega⟩ := Fin.ext (by dsimp only [m]; omega)
            have hmi : m ≠ i := fun h => hji' (Fin.ext (by
              have hv := congrArg Fin.val h; dsimp only [m, i'] at hv ⊢; omega))
            have hbm : b.val m = a.val m := by rw [hupd m, if_neg hmi]
            rw [hj_eq]
            have h1 := hpa.1 m hm_piv; have h2 := hpb.1 m hm_piv
            exact ⟨h1.1.trans (by rw [← hbm]; exact h2.1.symm),
              fun hlt => by rw [h1.2 (h1.1.mp hlt), h2.2 (by rw [hbm]; exact h1.1.mp hlt), hbm]⟩
          · by_cases hjeq : j.val = piv w δ k
            · have hj_eq : j = ⟨piv w δ k, hpiv_lt⟩ := Fin.ext hjeq
              rw [hj_eq, hpa.2.2.1, hpb.2.2.1]; exact ⟨Iff.rfl, fun _ => rfl⟩
            · have := hpa.2.2.2 j (by omega); have := hpb.2.2.2 j (by omega)
              exact ⟨by constructor <;> intro <;> omega, fun h => by omega⟩
    · -- upperSeq btgt = upperSeq (phi a) = distRow (upperSeq a) = distRow (upperSeq b) = upperSeq (phi b)!
      have hUa_b : upperSeq w δ k b = upperSeq w δ k a := by
        have hidxs : upperIdxs w δ k b = upperIdxs w δ k a := by
          unfold upperIdxs; apply List.filter_congr; intro m _
          by_cases hmi : m = i
          · subst hmi; simp only [decide_eq_decide]
            exact and_congr_right fun _ => by constructor <;> intro <;> omega
          · rw [hupd m, if_neg hmi]
        unfold upperSeq; rw [hidxs]
        apply List.map_congr_left; intro m hm
        have hmi : m ≠ i := fun h => by rw [h] at hm; have := (mem_upperIdxs_iff.mp hm).2; omega
        rw [hupd m, if_neg hmi]
      have hUtgt : upperSeq w (decDelta δ k) k btgt = upperSeq w (decDelta δ k) k (phi hδ k a) := by
        have hidxs : upperIdxs w (decDelta δ k) k btgt = upperIdxs w (decDelta δ k) k (phi hδ k a) := by
          unfold upperIdxs; apply List.filter_congr; intro m _
          by_cases hmi : m = i'
          · subst hmi; simp only [decide_eq_decide]
            exact and_congr_right fun _ => by constructor <;> intro <;> omega
          · rw [hrot_tgt.2.2.2 m, if_neg hmi]
        unfold upperSeq; rw [hidxs]
        apply List.map_congr_left; intro m hm
        have hmi : m ≠ i' := fun h => by rw [h] at hm; have := (mem_upperIdxs_iff.mp hm).2; omega
        rw [hrot_tgt.2.2.2 m, if_neg hmi]
      rw [hUtgt, phi_upperSeq hδ hkn htail a, phi_upperSeq hδ hkn htail b, hUa_b]
  · -- Case 2: k ≤ c (crosses threshold k!)
    push Not at hck
    have hpiv_mov : isFixed w δ (piv w δ k) = false := isFixed_piv_false hδ hk1 hkn hδk
    have hapiv_ge : k ≤ a.val ⟨piv w δ k, hpiv_lt⟩ :=
      le_trans (bMin_piv_ge_k hδ hk1 hkn hδk) (a.lower ⟨piv w δ k, hpiv_lt⟩)
    have hj0_le_piv : j0.val ≤ piv w δ k := by
      by_contra hgt; push Not at hgt
      have := hspec.2.2 ⟨piv w δ k, hpiv_lt⟩ hi_piv hgt
      omega
    have hj0_mov : isFixed w δ j0.val = false := by
      by_contra hnf
      have hf : isFixed w δ j0.val = true := by cases h' : isFixed w δ j0.val <;> simp_all
      obtain ⟨z, hz, hzeq⟩ := (isFixed_true_iff w δ j0.val).mp hf
      have hzj : a.val j0 = z := by
        have : j0 = ⟨posN w δ z, posN_lt_bvLen w δ hz⟩ := Fin.ext hzeq.symm
        rw [this, a.fixed z hz]
      have hzk : k ≤ z := by dsimp only [c] at hck; omega
      have hge := (posN_le_iff w δ).mpr hzk
      have hpiv_pk := piv_lt_posN_k hδ hk1 hkn hδk
      omega
    set U := upperIdxs w δ k a
    set u := upperSeq w δ k a
    have hj0_inU : j0 ∈ U := mem_upperIdxs_iff.mpr ⟨hj0_mov, hck⟩
    have hbi_ge_k : k ≤ b.val i := by rw [hbi]; exact hck
    have hins_a := upperIdxs_insert_one (a := a) (b := b) hbox.1 (by omega) hbi_ge_k
      (fun m hm => by rw [hupd m, if_neg hm])
    set t0 := (U.filter (fun m => decide (m.val < i.val))).length
    have ht0_le : t0 ≤ U.length := hins_a.1
    have hUb_eq : upperIdxs w δ k b = insertAt t0 i U := hins_a.2.1
    -- Show U[t0] = j0 (so t0 < U.length)!
    have ht0_lt : t0 < U.length := by
      have hj0_idx := List.idxOf_lt_length_of_mem hj0_inU
      by_contra hge
      have hteq : t0 = U.length := by omega
      have hlt_t0 : U.idxOf j0 < t0 := by omega
      have := hins_a.2.2.1 (U.idxOf j0) hlt_t0
      rw [List.getElem_idxOf hj0_idx] at this
      have := hspec.1; omega
    have hU_t0 : U[t0]'ht0_lt = j0 := by
      have hj0_idx := List.idxOf_lt_length_of_mem hj0_inU
      have hget_j0 : U[U.idxOf j0]'hj0_idx = j0 := List.getElem_idxOf hj0_idx
      have hge_t0 : t0 ≤ U.idxOf j0 := by
        by_contra hlt; push Not at hlt
        have := hins_a.2.2.1 (U.idxOf j0) hlt
        rw [hget_j0] at this; have := hspec.1; omega
      have hle_t0 : U.idxOf j0 ≤ t0 := by
        by_contra hgt; push Not at hgt
        have hlt_j0 : (U[t0]'ht0_lt).val < j0.val := by
          rw [← hget_j0]
          exact List.pairwise_iff_getElem.mp (upperIdxs_pairwise_lt k a) t0 (U.idxOf j0) ht0_lt hj0_idx hgt
        have hgt_i : i.val < (U[t0]'ht0_lt).val := hins_a.2.2.2 t0 ht0_lt (le_refl t0)
        have hle_y := hspec.2.2 (U[t0]'ht0_lt) hgt_i hlt_j0
        have hge_k : k ≤ a.val (U[t0]'ht0_lt) := (mem_upperIdxs_iff.mp (List.getElem_mem ht0_lt)).2
        omega
      have heq_idx : t0 = U.idxOf j0 := by omega
      rw [← hget_j0]; simp only [heq_idx]
    -- Show xMin w δ k ≤ t0 (so LUpper w δ k t = k for all t ≥ t0)!
    have ht0_ge_xMin : xMin w δ k ≤ t0 := by
      by_contra hlt; push Not at hlt
      -- Then colOf j0 = colOf U[t0] ≤ xMin w δ k < colOf i, contradicting i < j0!
      have hcol_i : xMin w δ k < colOf w δ i.val := by
        have hbm := ((bMin_movable_le_iff w δ i.isLt hbox.1 (by omega : y ≤ northCount w)).mp hbox.2.1).1
        have hxm := xMin_antitone w δ (Nat.le_of_lt hyk)
        omega
      -- Every r ∈ {1, ..., xMin w δ k} has colToIdx r < i (since r ≤ xMin w δ k < colOf i) and belongs to U!
      have hsub : (Finset.Icc 1 (xMin w δ k)).card ≤ t0 := by
        -- Map r ↦ index in U.filter (< i)
        have hlow : ∀ r, 1 ≤ r → r ≤ xMin w δ k →
            ∃ hlt' : colToIdx w δ r < bvLen w, (⟨colToIdx w δ r, hlt'⟩ : Fin (bvLen w)) ∈
              U.filter (fun m => decide (m.val < i.val)) := by
          intro r hr1 hrle
          have hrE : r ≤ eastCount w := by
            have ⟨h1, _⟩ := xMax_sub_xMin hδ hkn
            have h2 := xMax_eq_eastCount_of_tail_zero htail (le_refl k); omega
          obtain ⟨hlt', hnf, hcol, _⟩ := colToIdx_spec w δ hr1 hrE
          have hci := (colOf_movable_spec w δ i.isLt hbox.1).2.2
          have hlt_i : colToIdx w δ r < i.val := by
            rw [← hci]; exact colToIdx_strictMono w δ hr1 (by omega)
          refine ⟨hlt', List.mem_filter.mpr ⟨mem_upperIdxs_iff.mpr ⟨hnf, ?_⟩, decide_eq_true_eq.mpr hlt_i⟩⟩
          by_contra hlt_k; push Not at hlt_k
          set m : Fin (bvLen w) := ⟨colToIdx w δ r, hlt'⟩
          have hbm := (bMin_movable_le_iff w δ hlt' hnf (a.upper m)).mp (a.lower m)
          have hxm := xMin_antitone w δ (Nat.le_of_lt hlt_k)
          rw [hcol] at hbm; omega
        have hcard_f : (U.filter (fun m => decide (m.val < i.val))).toFinset.card = t0 :=
          List.toFinset_card_of_nodup ((upperIdxs_nodup k a).filter _)
        rw [← hcard_f]
        refine Finset.card_le_card_of_injOn
          (fun r =>
            if hr : 1 ≤ r ∧ r ≤ xMin w δ k then
              ⟨colToIdx w δ r, (hlow r hr.1 hr.2).1⟩
            else i)
          ?_ ?_
        · intro r hr
          simp only [Finset.mem_coe, Finset.mem_Icc] at hr
          simp only [Finset.mem_coe, List.mem_toFinset, hr, and_self, ↓reduceDIte]
          exact (hlow r hr.1 hr.2).2
        · intro r1 h1 r2 h2 heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at h1 h2
          simp only [h1, h2, and_self, ↓reduceDIte] at heq
          have hr1E : r1 ≤ eastCount w := by
            have ⟨h1', _⟩ := xMax_sub_xMin hδ hkn; have h2' := xMax_eq_eastCount_of_tail_zero htail (le_refl k); omega
          have hr2E : r2 ≤ eastCount w := by
            have ⟨h1', _⟩ := xMax_sub_xMin hδ hkn; have h2' := xMax_eq_eastCount_of_tail_zero htail (le_refl k); omega
          have c1 := (colToIdx_spec w δ h1.1 hr1E).2.2.1
          have c2 := (colToIdx_spec w δ h2.1 hr2E).2.2.1
          have hv : colToIdx w δ r1 = colToIdx w δ r2 := congrArg Fin.val heq
          rw [← c1, ← c2, hv]
      simp at hsub; omega
    -- Deduce upperSeq w δ k b = insertAt t0 u[t0] u!
    have hlen_u : u.length = U.length := List.length_map _
    have hu_t0 : u[t0]'(by rw [hlen_u]; exact ht0_lt) = c := by
      simp only [u, upperSeq, List.getElem_map]
      exact congrArg a.val hU_t0
    have hub_eq : upperSeq w δ k b = insertAt t0 (u[t0]'(by rw [hlen_u]; exact ht0_lt)) u := by
      unfold upperSeq
      rw [hUb_eq]
      apply List.ext_getElem
      · rw [List.length_map, insertAt_length t0 i U ht0_le,
          insertAt_length t0 _ u (by rw [hlen_u]; exact ht0_le), hlen_u]
      · intro r h1 h2
        rw [List.getElem_map, insertAt_getElem t0 i U ht0_le (by simpa using h1),
          insertAt_getElem t0 _ u (by rw [hlen_u]; exact ht0_le) h2]
        by_cases hr1 : r < t0
        · rw [dif_pos hr1, dif_pos hr1]
          have hne : U[r]'(by omega) ≠ i := Fin.ne_of_lt (hins_a.2.2.1 r hr1)
          rw [hupd _, if_neg hne]; simp only [u, upperSeq, List.getElem_map]; rfl
        · rw [dif_neg hr1, dif_neg hr1]
          by_cases hr2 : r = t0
          · rw [dif_pos hr2, dif_pos hr2, hbi, hu_t0]
          · rw [dif_neg hr2, dif_neg hr2]
            have hr1_lt : r - 1 < U.length := by
              rw [List.length_map, insertAt_length t0 i U ht0_le] at h1; omega
            have hr1_ge : t0 ≤ r - 1 := by omega
            have hne : U[r - 1]'hr1_lt ≠ i := Fin.ne_of_gt (hins_a.2.2.2 (r - 1) hr1_lt hr1_ge)
            rw [hupd _, if_neg hne]; simp only [u, upperSeq, List.getElem_map]; rfl
    -- Now examine U' = upperIdxs w (decDelta δ k) k (phi a) and v = upperSeq w (decDelta δ k) k (phi a)!
    set U' := upperIdxs w (decDelta δ k) k (phi hδ k a)
    set v := upperSeq w (decDelta δ k) k (phi hδ k a)
    have hlen_v : v.length = U'.length := List.length_map _
    have hlen_U' : U'.length = U.length := by
      have h1 : v.length = u.length := by
        rw [show v = distRow (LUpper w δ k) (northCount w) u from phi_upperSeq hδ hkn htail a, distRow_length]
      omega
    -- Count how many elements of U' are strictly < i' (= i + 1)!
    -- They are EXACTLY ⟨0, _⟩ plus ⟨m + 1, _⟩ for m ∈ U with m < i, so EXACTLY t0 + 1 elements!
    have hU'_lt_card : (U'.filter (fun m => decide (m.val < i'.val))).length = t0 + 1 := by
      have hnd1 : (U'.filter (fun m => decide (m.val < i'.val))).Nodup := (upperIdxs_nodup k (phi hδ k a)).filter _
      have hnd2 : (U.filter (fun m => decide (m.val < i.val))).Nodup := (upperIdxs_nodup k a).filter _
      rw [← List.toFinset_card_of_nodup hnd1]
      have hset : (U'.filter (fun m => decide (m.val < i'.val))).toFinset =
          insert ⟨0, by unfold bvLen; omega⟩ (shiftSet hpiv_lt (U.filter (fun m => decide (m.val < i.val))).toFinset) := by
        ext j
        simp only [U', U, List.mem_toFinset, List.mem_filter, mem_upperIdxs_iff, decide_eq_true_eq,
          Finset.mem_insert, mem_shiftSet_iff]
        constructor
        · rintro ⟨⟨hm', hge'⟩, hjlt⟩
          by_cases hj0 : j.val = 0
          · exact Or.inl (Fin.ext hj0)
          · right
            set m : Fin (bvLen w) := ⟨j.val - 1, by omega⟩
            have hm_piv : m.val < piv w δ k := by dsimp only [m, i'] at hjlt ⊢; omega
            have hj_eq : j = ⟨m.val + 1, by omega⟩ := Fin.ext (by dsimp only [m]; omega)
            have hm : isFixed w δ m.val = false := by
              have h1 := isFixed_dec_shift_lt hδ hk1 hkn hδk hm_piv
              have hsub : m.val + 1 = j.val := by dsimp only [m]; omega
              rw [hsub] at h1; rw [← h1]; exact hm'
            have ham : k ≤ a.val m := by
              by_contra hlt; push Not at hlt
              have := (hpa.1 m hm_piv).1.mpr hlt
              rw [← hj_eq] at this; omega
            exact ⟨m, ⟨⟨hm, ham⟩, by dsimp only [m, i'] at hjlt ⊢; omega⟩, by dsimp only [m]; omega⟩
        · rintro (rfl | ⟨m, ⟨⟨hm, ham⟩, hmlt⟩, heq⟩)
          · exact ⟨⟨isFixed_zero_dec_false hδ hk1 hkn hδk, hpa.2.1⟩, by dsimp only [i']; omega⟩
          · have hm_piv : m.val < piv w δ k := lt_trans hmlt hi_piv
            have hj_eq : j = ⟨m.val + 1, by omega⟩ := Fin.ext heq.symm
            have hm' : isFixed w (decDelta δ k) j.val = false := by
              rw [← heq, isFixed_dec_shift_lt hδ hk1 hkn hδk hm_piv]; exact hm
            have hge' : k ≤ (phi hδ k a).val j := by
              by_contra hlt; push Not at hlt
              rw [hj_eq] at hlt
              have := (hpa.1 m hm_piv).1.mp hlt; omega
            exact ⟨⟨hm', hge'⟩, by dsimp only [i']; omega⟩
      have hnot0 : (⟨0, by unfold bvLen; omega⟩ : Fin (bvLen w)) ∉
          shiftSet hpiv_lt (U.filter (fun m => decide (m.val < i.val))).toFinset := by
        rw [mem_shiftSet_iff]; rintro ⟨_, _, heq⟩; simp at heq
      rw [hset, Finset.card_insert_of_notMem hnot0, shiftSet_card hpiv_lt (fun m hm => by
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hm; exact lt_trans hm.2 hi_piv),
        List.toFinset_card_of_nodup hnd2]
    -- Compute (phi a).val (firstGt (phi a) i' y)!
    have hbtgt_i' : btgt.val i' =
        if h : t0 + 1 < U.length then v[t0 + 1]'(by omega) else k := by
      rw [hrot_tgt.2.2.2 i', if_pos rfl]
      have hsp' := firstGt_spec (phi hδ k a) hbox'.1 hbox'.2.2
      rcases lt_or_eq_of_le hj0_le_piv with hj0_lt | hj0_eq
      · -- Subcase 2a: j0 < piv, so piv ∈ U has index > t0, hence t0 + 1 < U.length,
        -- and firstGt (phi a) i' y = ⟨j0.val + 1, _⟩ = U'[t0 + 1]!
        have hpiv_inU : (⟨piv w δ k, hpiv_lt⟩ : Fin (bvLen w)) ∈ U :=
          mem_upperIdxs_iff.mpr ⟨hpiv_mov, hapiv_ge⟩
        have ht01_lt : t0 + 1 < U.length := by
          have hpidx := List.idxOf_lt_length_of_mem hpiv_inU
          have hgt : t0 < U.idxOf ⟨piv w δ k, hpiv_lt⟩ := by
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with heq | hlt
            · have : U[t0]'ht0_lt = ⟨piv w δ k, hpiv_lt⟩ := by
                rw [← List.getElem_idxOf hpidx]; simp only [heq]
              rw [hU_t0] at this; have := congrArg Fin.val this; dsimp at this; omega
            · have := List.pairwise_iff_getElem.mp (upperIdxs_pairwise_lt k a)
                (U.idxOf ⟨piv w δ k, hpiv_lt⟩) t0 hpidx ht0_lt hlt
              rw [List.getElem_idxOf hpidx, hU_t0] at this; exact not_lt_of_gt hj0_lt this
          omega
        rw [dif_pos ht01_lt]
        set j0' : Fin (bvLen w) := ⟨j0.val + 1, by omega⟩
        have hj0'_inU' : j0' ∈ U' := by
          refine mem_upperIdxs_iff.mpr ⟨by dsimp only [j0']; rw [isFixed_dec_shift_lt hδ hk1 hkn hδk hj0_lt]; exact hj0_mov, ?_⟩
          by_contra hlt; push Not at hlt
          have := (hpa.1 j0 hj0_lt).1.mp hlt; dsimp only [c] at hck; omega
        have hfg'_eq : firstGt (phi hδ k a) i' y = j0' := by
          apply Fin.ext
          have hle : (firstGt (phi hδ k a) i' y).val ≤ j0'.val := by
            by_contra hgt; push Not at hgt
            have h1 := hsp'.2.2 j0' (by dsimp only [i', j0']; have := hspec.1; omega) hgt
            have h2 : k ≤ (phi hδ k a).val j0' := (mem_upperIdxs_iff.mp hj0'_inU').2
            omega
          have hge : j0'.val ≤ (firstGt (phi hδ k a) i' y).val := by
            by_contra hlt; push Not at hlt
            set g := firstGt (phi hδ k a) i' y
            set m : Fin (bvLen w) := ⟨g.val - 1, by omega⟩
            have hm_piv : m.val < piv w δ k := by dsimp only [m, j0'] at hlt ⊢; omega
            have hg_eq : g = ⟨m.val + 1, by omega⟩ := Fin.ext (by dsimp only [m, i'] at hsp' ⊢; omega)
            have hma : a.val m ≤ y := hspec.2.2 m (by dsimp only [m, i'] at hsp' ⊢; omega)
              (by dsimp only [m, j0'] at hlt ⊢; omega)
            have hpg : (phi hδ k a).val g = a.val m := by rw [hg_eq]; exact (hpa.1 m hm_piv).2 (by omega)
            have := hsp'.2.1; omega
          omega
        -- Show U'[t0 + 1] = j0'!
        have hU'_t01 : U'[t0 + 1]'(by omega) = j0' := by
          have hj0'_idx := List.idxOf_lt_length_of_mem hj0'_inU'
          have hget := List.getElem_idxOf hj0'_idx
          -- Count elements of U' strictly < j0': every m' ∈ U' with m' < j0' must have m' < i'!
          have hfilt_eq : U'.filter (fun m => decide (m.val < j0'.val)) =
              U'.filter (fun m => decide (m.val < i'.val)) := by
            apply List.filter_congr; intro m hm
            simp only [decide_eq_decide]
            constructor
            · intro hlt
              by_contra hge; push Not at hge
              have hne : m ≠ i' := fun h => by rw [h] at hm; have := (mem_upperIdxs_iff.mp hm).2; omega
              have hgt : i'.val < m.val := by
                have : m.val ≠ i'.val := fun h => hne (Fin.ext h)
                omega
              set m0 : Fin (bvLen w) := ⟨m.val - 1, by omega⟩
              have hm0_piv : m0.val < piv w δ k := by dsimp only [m0, j0'] at hlt ⊢; omega
              have hm_eq : m = ⟨m0.val + 1, by omega⟩ := Fin.ext (by dsimp only [m0, i'] at hgt ⊢; omega)
              have hma : a.val m0 ≤ y := hspec.2.2 m0 (by dsimp only [m0, i'] at hgt ⊢; omega)
                (by dsimp only [m0, j0'] at hlt ⊢; omega)
              have hpm : (phi hδ k a).val m < k := by rw [hm_eq]; exact (hpa.1 m0 hm0_piv).1.mpr (by omega)
              have := (mem_upperIdxs_iff.mp hm).2; omega
            · intro hlt; dsimp only [i', j0'] at hlt ⊢; have := hspec.1; omega
          -- In any strictly sorted list, idxOf x = (filter (< x)).length!
          have hidx_eq : U'.idxOf j0' = (U'.filter (fun m => decide (m.val < j0'.val))).length := by
            have haux : ∀ (L : List (Fin (bvLen w))) (x : Fin (bvLen w)), L.Pairwise (· < ·) → x ∈ L →
                L.idxOf x = (L.filter (fun m => decide (m.val < x.val))).length := by
              intro L x
              induction L with
              | nil => intro _ hx; simp at hx
              | cons hd tl ih =>
                intro hp hx
                rw [List.pairwise_cons] at hp
                rcases List.mem_cons.mp hx with rfl | hxtl
                · have htl_nil : tl.filter (fun m => decide (m.val < x.val)) = [] := by
                    rw [List.filter_eq_nil_iff]; intro m hm; simp only [decide_eq_true_eq]
                    have := hp.1 m hm; exact not_lt_of_gt this
                  rw [List.idxOf_cons_self, List.filter_cons, if_neg (by simp), htl_nil]; rfl
                · have hlt : hd.val < x.val := hp.1 x hxtl
                  have hne : hd ≠ x := Fin.ne_of_lt hlt
                  rw [List.idxOf_cons_ne _ (by simp [hne]), List.filter_cons,
                    if_pos (decide_eq_true_eq.mpr hlt), List.length_cons, ih hp.2 hxtl]
            exact haux U' j0' (upperIdxs_pairwise_lt k (phi hδ k a)) hj0'_inU'
          have heq_t : t0 + 1 = U'.idxOf j0' := by rw [hidx_eq, hfilt_eq, hU'_lt_card]
          rw [← hget]; simp only [heq_t]
        rw [hfg'_eq, ← hU'_t01]
        simp only [v, upperSeq, List.getElem_map]; rfl
      · -- Subcase 2b: j0 = piv! First show y = k - 1!
        have hy_km1 : y = k - 1 := by
          by_contra hne
          have hy_lt : y < k - 1 := by omega
          have hi_lt_pkm1 : i.val < posN w δ (k - 1) :=
            lt_trans (isBox_lt_posN hbox) (posN_strictMono w δ hy_lt)
          have hle := hspec.2.2 ⟨posN w δ (k - 1), posN_lt_bvLen w δ (by omega)⟩ hi_lt_pkm1
            (by change posN w δ (k - 1) < j0.val; unfold piv at hj0_eq; omega)
          rw [a.fixed (k - 1) (by omega)] at hle; omega
        -- Every index in (i', piv) has (phi a) ≤ y, and (phi a)[piv] = k - 1 = y!
        have hle_piv : ∀ g : Fin (bvLen w), i'.val < g.val → g.val ≤ piv w δ k → (phi hδ k a).val g ≤ y := by
          intro g hgi hgp
          rcases eq_or_lt_of_le hgp with heq | hlt
          · have : g = ⟨piv w δ k, hpiv_lt⟩ := Fin.ext heq
            rw [this, hpa.2.2.1]; omega
          · set m : Fin (bvLen w) := ⟨g.val - 1, by omega⟩
            have hm_piv : m.val < piv w δ k := by dsimp only [m]; omega
            have hg_eq : g = ⟨m.val + 1, by omega⟩ := Fin.ext (by dsimp only [m, i'] at hgi ⊢; omega)
            have hma : a.val m ≤ y := hspec.2.2 m (by dsimp only [m, i'] at hgi ⊢; omega)
              (by dsimp only [m]; omega)
            rw [hg_eq, (hpa.1 m hm_piv).2 (by omega)]; exact hma
        -- So firstGt (phi a) i' y = ⟨piv + 1, _⟩ (since piv + 1 ≤ posN δ' k and (phi a)[piv + 1] ≥ k > y)!
        have hpiv1_le : piv w δ k + 1 ≤ posN w (decDelta δ k) k := by
          rw [posN_dec_ge (le_refl k)]; have := piv_lt_posN_k hδ hk1 hkn hδk; omega
        have hpiv1_lt : piv w δ k + 1 < bvLen w :=
          lt_of_le_of_lt hpiv1_le (posN_lt_bvLen w (decDelta δ k) hkn)
        have hpiv1_ge_k : k ≤ (phi hδ k a).val ⟨piv w δ k + 1, hpiv1_lt⟩ :=
          hpa.2.2.2 ⟨piv w δ k + 1, hpiv1_lt⟩ (by dsimp only; omega)
        have hfg'_eq : firstGt (phi hδ k a) i' y = ⟨piv w δ k + 1, hpiv1_lt⟩ := by
          apply Fin.ext
          change (firstGt (phi hδ k a) i' y).val = piv w δ k + 1
          have hle : (firstGt (phi hδ k a) i' y).val ≤ piv w δ k + 1 := by
            by_contra hgt; push Not at hgt
            have h1 := hsp'.2.2 ⟨piv w δ k + 1, hpiv1_lt⟩ (by dsimp only [i']; omega) hgt
            omega
          have hge : piv w δ k + 1 ≤ (firstGt (phi hδ k a) i' y).val := by
            by_contra hlt; push Not at hlt
            have h1 := hle_piv (firstGt (phi hδ k a) i' y) hsp'.1 (by omega)
            have := hsp'.2.1; omega
          omega
        rw [hfg'_eq]
        -- Check whether piv + 1 < posN δ' k (iff t0 + 1 < U.length)!
        -- Note: every j ∈ (piv, posN δ k) is movable in BOTH δ and δ', and in U AND U'!
        have hgt_piv_all : ∀ j : Fin (bvLen w), piv w δ k < j.val → j.val < posN w δ k →
            isFixed w δ j.val = false ∧ isFixed w (decDelta δ k) j.val = false := by
          intro j hj1 hj2
          have hm : isFixed w δ j.val = false := by
            rw [Bool.eq_false_iff]; intro hf
            obtain ⟨z, _, heq⟩ := (isFixed_true_iff w δ j.val).mp hf
            have h1 : posN w δ (k - 1) < posN w δ z := by unfold piv at hj1; omega
            have h2 : posN w δ z < posN w δ k := by rw [heq]; exact hj2
            have := (posN_le_iff w δ).mp (Nat.le_of_lt h1)
            have := (posN_le_iff w δ).mp (Nat.le_of_lt h2)
            have hne1 : z ≠ k - 1 := fun h => by rw [h] at h1; exact lt_irrefl _ h1
            have hne2 : z ≠ k := fun h => by rw [h] at h2; exact lt_irrefl _ h2
            omega
          exact ⟨hm, by rw [isFixed_dec_gt hδ hk1 hkn hδk hj1]; exact hm⟩
        by_cases hlast : piv w δ k + 1 < posN w δ k
        · -- piv + 1 is movable in δ and δ', so piv + 1 ∈ U (index > t0) and piv + 1 = U'[t0 + 1]!
          have ⟨hm_p1, hm'_p1⟩ := hgt_piv_all ⟨piv w δ k + 1, hpiv1_lt⟩ (by dsimp only; omega) hlast
          have hp1_inU : (⟨piv w δ k + 1, hpiv1_lt⟩ : Fin (bvLen w)) ∈ U :=
            mem_upperIdxs_iff.mpr ⟨hm_p1, le_trans (bMin_gt_piv_ge_k hkn (by dsimp only; omega) hm_p1) (a.lower _)⟩
          have ht01_lt : t0 + 1 < U.length := by
            have hpidx := List.idxOf_lt_length_of_mem hp1_inU
            have hgt : t0 < U.idxOf ⟨piv w δ k + 1, hpiv1_lt⟩ := by
              by_contra hle; push Not at hle
              rcases eq_or_lt_of_le hle with heq | hlt
              · have : U[t0]'ht0_lt = ⟨piv w δ k + 1, hpiv1_lt⟩ := by
                  rw [← List.getElem_idxOf hpidx]; simp only [heq]
                rw [hU_t0] at this; have := congrArg Fin.val this; dsimp at this; omega
              · have := List.pairwise_iff_getElem.mp (upperIdxs_pairwise_lt k a)
                  (U.idxOf ⟨piv w δ k + 1, hpiv1_lt⟩) t0 hpidx ht0_lt hlt
                rw [List.getElem_idxOf hpidx, hU_t0] at this
                have : piv w δ k + 1 < j0.val := this; omega
            omega
          rw [dif_pos ht01_lt]
          have hp1_inU' : (⟨piv w δ k + 1, hpiv1_lt⟩ : Fin (bvLen w)) ∈ U' :=
            mem_upperIdxs_iff.mpr ⟨hm'_p1, hpiv1_ge_k⟩
          have hU'_t01 : U'[t0 + 1]'(by omega) = ⟨piv w δ k + 1, hpiv1_lt⟩ := by
            have hpidx := List.idxOf_lt_length_of_mem hp1_inU'
            have hget := List.getElem_idxOf hpidx
            have hfilt_eq : U'.filter (fun m => decide (m.val < piv w δ k + 1)) =
                U'.filter (fun m => decide (m.val < i'.val)) := by
              apply List.filter_congr; intro m hm
              simp only [decide_eq_decide]
              constructor
              · intro hlt
                by_contra hge; push Not at hge
                have hne : m ≠ i' := fun h => by rw [h] at hm; have := (mem_upperIdxs_iff.mp hm).2; omega
                have hgt : i'.val < m.val := by
                  have : m.val ≠ i'.val := fun h => hne (Fin.ext h); omega
                have hle_y := hle_piv m hgt (by omega)
                have := (mem_upperIdxs_iff.mp hm).2; omega
              · intro hlt; dsimp only [i'] at hlt; omega
            have hidx_eq : U'.idxOf ⟨piv w δ k + 1, hpiv1_lt⟩ =
                (U'.filter (fun m => decide (m.val < piv w δ k + 1))).length := by
              have haux : ∀ (L : List (Fin (bvLen w))) (x : Fin (bvLen w)), L.Pairwise (· < ·) → x ∈ L →
                  L.idxOf x = (L.filter (fun m => decide (m.val < x.val))).length := by
                intro L x; induction L with
                | nil => intro _ hx; simp at hx
                | cons hd tl ih =>
                  intro hp hx; rw [List.pairwise_cons] at hp
                  rcases List.mem_cons.mp hx with rfl | hxtl
                  · have htl_nil : tl.filter (fun m => decide (m.val < x.val)) = [] := by
                      rw [List.filter_eq_nil_iff]; intro m hm; simp only [decide_eq_true_eq]
                      exact not_lt_of_gt (hp.1 m hm)
                    rw [List.idxOf_cons_self, List.filter_cons, if_neg (by simp), htl_nil]; rfl
                  · have hlt : hd.val < x.val := hp.1 x hxtl
                    have hne : hd ≠ x := Fin.ne_of_lt hlt
                    rw [List.idxOf_cons_ne _ (by simp [hne]), List.filter_cons,
                      if_pos (decide_eq_true_eq.mpr hlt), List.length_cons, ih hp.2 hxtl]
              exact haux U' ⟨piv w δ k + 1, hpiv1_lt⟩ (upperIdxs_pairwise_lt k (phi hδ k a)) hp1_inU'
            have heq_t : t0 + 1 = U'.idxOf ⟨piv w δ k + 1, hpiv1_lt⟩ := by rw [hidx_eq, hfilt_eq, hU'_lt_card]
            rw [← hget]; simp only [heq_t]
          rw [← hU'_t01]; simp only [v, upperSeq, List.getElem_map]; rfl
        · -- piv + 1 = posN δ k = posN δ' k! So no element of U is > piv, hence t0 + 1 = U.length!
          have hp1_eq : piv w δ k + 1 = posN w (decDelta δ k) k := by
            rw [posN_dec_ge (le_refl k)] at hpiv1_le ⊢; omega
          have hnot_lt : ¬ t0 + 1 < U.length := by
            intro ht01
            have hgt := List.pairwise_iff_getElem.mp (upperIdxs_pairwise_lt k a) t0 (t0 + 1) ht0_lt ht01 (Nat.lt_succ_self t0)
            rw [hU_t0] at hgt
            have hmov := (mem_upperIdxs_iff.mp (List.getElem_mem ht01)).1
            have hlt_pk := movable_lt_posN_k_of_tail_zero hkn htail (U[t0 + 1]'ht01).isLt hmov
            have hgt_v : j0.val < (U[t0 + 1]'ht01).val := hgt
            omega
          rw [dif_neg hnot_lt]
          have hfin_eq : (⟨piv w δ k + 1, hpiv1_lt⟩ : Fin (bvLen w)) =
              ⟨posN w (decDelta δ k) k, posN_lt_bvLen w (decDelta δ k) hkn⟩ := Fin.ext hp1_eq
          rw [hfin_eq, (phi hδ k a).fixed k hkn]
    -- Show btgt.val i' ≥ k!
    have hbtgt_ge_k : k ≤ btgt.val i' := by
      rw [hbtgt_i']
      split_ifs with h
      · have ht01_U' : t0 + 1 < U'.length := by omega
        simp only [v, upperSeq, List.getElem_map]
        exact (mem_upperIdxs_iff.mp (List.getElem_mem ht01_U')).2
      · exact le_refl k
    -- Now apply bv_eq_of_lower_and_upperSeq to btgt and phi b!
    apply bv_eq_of_lower_and_upperSeq (k := k)
    · intro j
      by_cases hji' : j = i'
      · subst hji'
        have hpb_ge : k ≤ (phi hδ k b).val i' := by
          by_contra hlt; push Not at hlt
          have := (hpb.1 i hi_piv).1.mp hlt; omega
        exact ⟨by constructor <;> intro <;> omega, fun h => by omega⟩
      · rw [hrot_tgt.2.2.2 j, if_neg hji']
        by_cases hj0 : j.val = 0
        · have hj_eq : j = ⟨0, by unfold bvLen; omega⟩ := Fin.ext hj0
          rw [hj_eq]; have := hpa.2.1; have := hpb.2.1
          exact ⟨by constructor <;> intro <;> omega, fun h => by omega⟩
        · by_cases hjp : j.val < piv w δ k
          · set m : Fin (bvLen w) := ⟨j.val - 1, by omega⟩
            have hm_piv : m.val < piv w δ k := by dsimp only [m]; omega
            have hj_eq : j = ⟨m.val + 1, by omega⟩ := Fin.ext (by dsimp only [m]; omega)
            have hmi : m ≠ i := fun h => hji' (Fin.ext (by
              have hv := congrArg Fin.val h; dsimp only [m, i'] at hv ⊢; omega))
            have hbm : b.val m = a.val m := by rw [hupd m, if_neg hmi]
            rw [hj_eq]
            have h1 := hpa.1 m hm_piv; have h2 := hpb.1 m hm_piv
            exact ⟨h1.1.trans (by rw [← hbm]; exact h2.1.symm),
              fun hlt => by rw [h1.2 (h1.1.mp hlt), h2.2 (by rw [hbm]; exact h1.1.mp hlt), hbm]⟩
          · by_cases hjeq : j.val = piv w δ k
            · have hj_eq : j = ⟨piv w δ k, hpiv_lt⟩ := Fin.ext hjeq
              rw [hj_eq, hpa.2.2.1, hpb.2.2.1]; exact ⟨Iff.rfl, fun _ => rfl⟩
            · have := hpa.2.2.2 j (by omega); have := hpb.2.2.2 j (by omega)
              exact ⟨by constructor <;> intro <;> omega, fun h => by omega⟩
    · -- upperSeq btgt = insertAt (t0 + 1) (btgt.val i') v = distRow L n (insertAt t0 u[t0] u) = upperSeq (phi b)!
      have hins_tgt := upperIdxs_insert_one (a := phi hδ k a) (b := btgt) hbox'.1 (by omega) hbtgt_ge_k
        (fun m hm => by rw [hrot_tgt.2.2.2 m, if_neg hm])
      have hUtgt_eq : upperIdxs w (decDelta δ k) k btgt = insertAt (t0 + 1) i' U' := by
        rw [hins_tgt.2.1, hU'_lt_card]
      have hv_tgt : upperSeq w (decDelta δ k) k btgt = insertAt (t0 + 1) (btgt.val i') v := by
        unfold upperSeq
        rw [hUtgt_eq]
        have ht01_le : t0 + 1 ≤ U'.length := by rw [← hU'_lt_card]; exact hins_tgt.1
        apply List.ext_getElem
        · rw [List.length_map, insertAt_length (t0 + 1) i' U' ht01_le,
            insertAt_length (t0 + 1) _ v (by rw [hlen_v]; exact ht01_le), hlen_v]
        · intro r h1 h2
          rw [List.getElem_map, insertAt_getElem (t0 + 1) i' U' ht01_le (by simpa using h1),
            insertAt_getElem (t0 + 1) _ v (by rw [hlen_v]; exact ht01_le) h2]
          by_cases hr1 : r < t0 + 1
          · rw [dif_pos hr1, dif_pos hr1]
            have hne : U'[r]'(by omega) ≠ i' :=
              Fin.ne_of_lt (hins_tgt.2.2.1 r (by rw [hU'_lt_card]; exact hr1))
            rw [hrot_tgt.2.2.2 _, if_neg hne]; simp only [v, upperSeq, List.getElem_map]; rfl
          · rw [dif_neg hr1, dif_neg hr1]
            by_cases hr2 : r = t0 + 1
            · rw [dif_pos hr2, dif_pos hr2]
            · rw [dif_neg hr2, dif_neg hr2]
              have hr1_lt : r - 1 < U'.length := by
                rw [List.length_map, insertAt_length (t0 + 1) i' U' ht01_le] at h1; omega
              have hr1_ge : (U'.filter (fun m => decide (m.val < i'.val))).length ≤ r - 1 := by
                rw [hU'_lt_card]; omega
              have hne : U'[r - 1]'hr1_lt ≠ i' :=
                Fin.ne_of_gt (hins_tgt.2.2.2 (r - 1) hr1_lt hr1_ge)
              rw [hrot_tgt.2.2.2 _, if_neg hne]; simp only [v, upperSeq, List.getElem_map]; rfl
      rw [hv_tgt, hbtgt_i', phi_upperSeq hδ hkn htail b, hub_eq]
      have hv_eq : v = distRow (LUpper w δ k) (northCount w) u := phi_upperSeq hδ hkn htail a
      have hdup := distRow_dup (L := LUpper w δ k) (k := k) (n := northCount w)
        (u := u) (t0 := t0) (by rw [hlen_u]; exact ht0_lt)
        (fun t ht => LUpper_eq_k_of_ge w δ hkn (le_trans ht0_ge_xMin ht))
      rw [hdup]
      simp only [hv_eq, hlen_u]

private lemma phi_lower_ascent_iff {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k)
    {i : Fin (bvLen w)} {y : ℕ} (hyk : y < k)
    (hi : i.val < piv w δ k) (b : BV w δ) :
    let i' : Fin (bvLen w) := ⟨i.val + 1, by have := piv_lt_bvLen hδ hk1 hkn hδk; omega⟩
    IsAscent (phi hδ k b) i' y ↔ IsAscent b i y := by
  have hpiv_lt := piv_lt_bvLen hδ hk1 hkn hδk
  set i' : Fin (bvLen w) := ⟨i.val + 1, by omega⟩
  have hpb := phi_lower_shift hδ hk1 hkn hδk b
  constructor
  · rintro ⟨hbox', hval', hfirst'⟩
    have hm : isFixed w δ i.val = false := by
      have h1 := isFixed_dec_shift_lt hδ hk1 hkn hδk hi
      rw [← h1]; exact hbox'.1
    have hbox : IsBox w δ i y :=
      ⟨hm, (bMin_dec_shift_lt_iff hδ hk1 hkn hδk hi hm hyk).mp hbox'.2.1, by omega⟩
    have hbi_lt : b.val i < k := (hpb.1 i hi).1.mp (by rw [hval']; exact hyk)
    have hbi : b.val i = y := ((hpb.1 i hi).2 hbi_lt).symm.trans hval'
    refine ⟨hbox, hbi, fun m hm_lt heq => ?_⟩
    have hm_piv : m.val < piv w δ k := lt_trans hm_lt hi
    have hm'_val : (phi hδ k b).val ⟨m.val + 1, by omega⟩ = y :=
      ((hpb.1 m hm_piv).2 (by omega)).trans heq
    exact hfirst' ⟨m.val + 1, by omega⟩ (by dsimp only [i']; omega) hm'_val
  · rintro ⟨hbox, hval, hfirst⟩
    have hbox' : IsBox w (decDelta δ k) i' y :=
      ⟨by dsimp only [i']; rw [isFixed_dec_shift_lt hδ hk1 hkn hδk hi]; exact hbox.1,
       by dsimp only [i']; rw [bMin_dec_shift_lt_iff hδ hk1 hkn hδk hi hbox.1 hyk]; exact hbox.2.1,
       by omega⟩
    have hval' : (phi hδ k b).val i' = y := ((hpb.1 i hi).2 (by omega)).trans hval
    refine ⟨hbox', hval', fun j hj => ?_⟩
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by unfold bvLen; omega⟩ := Fin.ext hj0
      rw [hj_eq]; have := hpb.2.1; omega
    · set m : Fin (bvLen w) := ⟨j.val - 1, by omega⟩
      have hm_piv : m.val < piv w δ k := by dsimp only [m, i'] at hj ⊢; omega
      have hj_eq : j = ⟨m.val + 1, by omega⟩ := Fin.ext (by dsimp only [m]; omega)
      rw [hj_eq]
      by_cases hbm : b.val m < k
      · rw [(hpb.1 m hm_piv).2 hbm]
        exact hfirst m (by dsimp only [m, i'] at hj ⊢; omega)
      · have hge : ¬ (phi hδ k b).val ⟨m.val + 1, by omega⟩ < k := fun h => hbm ((hpb.1 m hm_piv).1.mp h)
        omega

/-- Every single lower toggle commutes with `phi`! -/
private lemma phi_comm_lower_toggle {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k)
    (htail : ∀ i, k < i → i ≤ northCount w → δ i = 0)
    {i : Fin (bvLen w)} {y : ℕ} (hyk : y < k)
    (hi : i.val < piv w δ k) (b : BV w δ) :
    let i' : Fin (bvLen w) := ⟨i.val + 1, by have := piv_lt_bvLen hδ hk1 hkn hδk; omega⟩
    bvToggleFun w (decDelta δ k) i' y (phi hδ k b) = phi hδ k (bvToggleFun w δ i y b) := by
  have hpiv_lt := piv_lt_bvLen hδ hk1 hkn hδk
  set i' : Fin (bvLen w) := ⟨i.val + 1, by omega⟩
  by_cases ha : IsAscent b i y
  · have hrot := bvToggleFun_of_ascent ha
    have hrot' := phi_lower_rot hδ hk1 hkn hδk htail hyk hrot
    have ha' : IsAscent (phi hδ k b) i' y := (isAscent_iff_exists_bvRot _ _ _).mpr ⟨_, hrot'⟩
    exact bvRot_unique_right (bvToggleFun_of_ascent ha') hrot'
  · by_cases hd : IsDescent b i y
    · have hrot := bvToggleFun_of_descent hd
      have hrot' := phi_lower_rot hδ hk1 hkn hδk htail hyk hrot
      have hd' : IsDescent (phi hδ k b) i' y := (isDescent_iff_exists_bvRot _ _ _).mpr ⟨_, hrot'⟩
      exact bvRot_unique_left (bvToggleFun_of_descent hd') hrot'
    · have ha' : ¬ IsAscent (phi hδ k b) i' y :=
        fun h => ha ((phi_lower_ascent_iff hδ hk1 hkn hδk hyk hi b).mp h)
      have hd' : ¬ IsDescent (phi hδ k b) i' y := by
        intro hdesc'
        set x := bvToggleFun w (decDelta δ k) i' y (phi hδ k b)
        have hrotx : BVRotAt i' y x (phi hδ k b) := bvToggleFun_of_descent hdesc'
        set a := (phi hδ k).symm x
        have hxa : phi hδ k a = x := (phi hδ k).apply_symm_apply x
        have ha_asc' : IsAscent (phi hδ k a) i' y := by
          rw [hxa]; exact (isAscent_iff_exists_bvRot _ _ _).mpr ⟨_, hrotx⟩
        have ha_asc : IsAscent a i y := (phi_lower_ascent_iff hδ hk1 hkn hδk hyk hi a).mp ha_asc'
        have hrot_a := bvToggleFun_of_ascent ha_asc
        have hrot_a' := phi_lower_rot hδ hk1 hkn hδk htail hyk hrot_a
        rw [← hxa] at hrotx
        have hphi_eq : phi hδ k (bvToggleFun w δ i y a) = phi hδ k b :=
          bvRot_unique_right hrot_a' hrotx
        have hbeq : bvToggleFun w δ i y a = b := (phi hδ k).injective hphi_eq
        rw [hbeq] at hrot_a
        exact hd ((isDescent_iff_exists_bvRot b i y).mpr ⟨a, hrot_a⟩)
      dsimp only
      rw [bvToggleFun_of_neither ha hd, bvToggleFun_of_neither ha' hd']

private lemma phi_comm_tauDn {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k)
    (htail : ∀ i, k < i → i ≤ northCount w → δ i = 0) (b : BV w δ) :
    tauDn w (decDelta δ k) k (phi hδ k b) = phi hδ k (tauDn w δ k b) := by
  have hpiv_lt := piv_lt_bvLen hδ hk1 hkn hδk
  -- Relate rowBoxes w (decDelta δ k) y and rowBoxes w δ y for y < k!
  have hrow_map : ∀ y, y < k →
      rowBoxes w (decDelta δ k) y =
        (rowBoxes w δ y).map (fun p => (⟨(p.1.val + 1) % bvLen w, Nat.mod_lt _ (by unfold bvLen; omega)⟩, p.2)) := by
    intro y hyk
    -- Both are strictly decreasing in k.val and have exact matching elements!
    have hsort1 := pairwise_rowBoxes w (decDelta δ k) y
    have hsort2 : ((rowBoxes w δ y).map (fun p =>
        (⟨(p.1.val + 1) % bvLen w, Nat.mod_lt _ (by unfold bvLen; omega)⟩, p.2))).Pairwise
        (fun p q => boxLt q p) := by
      rw [List.pairwise_map]
      refine (pairwise_rowBoxes w δ y).imp_of_mem ?_
      intro p q hp hq hlt
      rw [mem_rowBoxes_iff] at hp hq
      have hp_piv := lt_piv_of_bMin_lt hkn hp.2.1 (lt_of_le_of_lt hp.2.2.1 hyk)
      have hq_piv := lt_piv_of_bMin_lt hkn hq.2.1 (lt_of_le_of_lt hq.2.2.1 hyk)
      rcases hlt with h1 | ⟨h1, h2⟩
      · omega
      · refine Or.inr ⟨h1, ?_⟩
        change (q.1.val + 1) % bvLen w < (p.1.val + 1) % bvLen w
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    -- Two strictly decreasing lists in boxLt with the same membership are equal!
    have heq_of_mem : ∀ (L1 L2 : List (Fin (bvLen w) × ℕ)),
        L1.Pairwise (fun p q => boxLt q p) → L2.Pairwise (fun p q => boxLt q p) →
        (∀ p, p ∈ L1 ↔ p ∈ L2) → L1 = L2 := by
      have hboxLt_irrefl : ∀ p : Fin (bvLen w) × ℕ, ¬ boxLt p p := fun p h => by
        rcases h with h1 | ⟨_, h2⟩ <;> omega
      have hboxLt_trans : ∀ p q r : Fin (bvLen w) × ℕ, boxLt p q → boxLt q r → boxLt p r := by
        intro p q r h1 h2
        rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
        · exact Or.inl (lt_trans h1 h2)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, lt_trans h1b h2b⟩
      intro L1
      induction L1 with
      | nil =>
        intro L2 _ _ hiff; cases L2 with
        | nil => rfl
        | cons x _ => exfalso; exact absurd ((hiff x).mpr List.mem_cons_self) (by simp)
      | cons a as ih =>
        intro L2 h1 h2 hiff; cases L2 with
        | nil => exfalso; exact absurd ((hiff a).mp List.mem_cons_self) (by simp)
        | cons b bs =>
          rw [List.pairwise_cons] at h1 h2
          have hab : a = b := by
            rcases List.mem_cons.mp ((hiff a).mp List.mem_cons_self) with rfl | ha_bs
            · rfl
            · rcases List.mem_cons.mp ((hiff b).mpr List.mem_cons_self) with rfl | hb_as
              · rfl
              · exact absurd (hboxLt_trans a b a (h2.1 a ha_bs) (h1.1 b hb_as)) (hboxLt_irrefl a)
          subst hab; congr 1
          apply ih bs h1.2 h2.2
          intro x
          constructor
          · intro hx
            rcases List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem a hx)) with rfl | h
            · exact absurd (h1.1 x hx) (hboxLt_irrefl x)
            · exact h
          · intro hx
            rcases List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem a hx)) with rfl | h
            · exact absurd (h2.1 x hx) (hboxLt_irrefl x)
            · exact h
    apply heq_of_mem _ _ hsort1 hsort2
    intro p
    rw [mem_rowBoxes_iff, List.mem_map]
    constructor
    · rintro ⟨rfl, hbox'⟩
      obtain ⟨hpos, hlt_p⟩ := dec_pos_and_lt_piv_of_bMin_lt hδ hk1 hkn hδk hbox'.1
        (lt_of_le_of_lt hbox'.2.1 hyk)
      set m : Fin (bvLen w) := ⟨p.1.val - 1, by omega⟩
      have hm_piv : m.val < piv w δ k := by dsimp only [m]; omega
      have hm : isFixed w δ m.val = false := by
        have h1 := isFixed_dec_shift_lt hδ hk1 hkn hδk hm_piv
        have hsub : m.val + 1 = p.1.val := by dsimp only [m]; omega
        rw [hsub] at h1; rw [← h1]; exact hbox'.1
      have hbm : bMin w δ m.val ≤ p.2 := by
        have h2 := bMin_dec_shift_lt_iff hδ hk1 hkn hδk hm_piv hm hyk
        have hsub : m.val + 1 = p.1.val := by dsimp only [m]; omega
        rw [hsub] at h2; exact h2.mp hbox'.2.1
      refine ⟨(m, p.2), (mem_rowBoxes_iff w δ p.2 (m, p.2)).mpr ⟨rfl, hm, hbm, by omega⟩, ?_⟩
      apply Prod.ext
      · apply Fin.ext; dsimp only [m]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rfl
    · rintro ⟨q, hq, rfl⟩
      rw [mem_rowBoxes_iff] at hq
      obtain ⟨rfl, hbox⟩ := hq
      have hq_piv := lt_piv_of_bMin_lt hkn hbox.1 (lt_of_le_of_lt hbox.2.1 hyk)
      refine ⟨rfl, ?_, ?_, by omega⟩
      · dsimp only; rw [Nat.mod_eq_of_lt (by omega), isFixed_dec_shift_lt hδ hk1 hkn hδk hq_piv]; exact hbox.1
      · dsimp only; rw [Nat.mod_eq_of_lt (by omega), bMin_dec_shift_lt_iff hδ hk1 hkn hδk hq_piv hbox.1 hyk]
        exact hbox.2.1
  have hboxes_map : boxesInRange w (decDelta δ k) 0 k =
      (boxesInRange w δ 0 k).map (fun p => (⟨(p.1.val + 1) % bvLen w, Nat.mod_lt _ (by unfold bvLen; omega)⟩, p.2)) := by
    unfold boxesInRange
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro y hy
    simp only [List.mem_map, List.mem_reverse, List.mem_range] at hy
    obtain ⟨d, hd, rfl⟩ := hy
    exact hrow_map (0 + d) (by omega)
  change bvToggleListFun w (decDelta δ k) (boxesInRange w (decDelta δ k) 0 k) (phi hδ k b) =
    phi hδ k (bvToggleListFun w δ (boxesInRange w δ 0 k) b)
  rw [hboxes_map]
  have hfold : ∀ (L : List (Fin (bvLen w) × ℕ)) (b0 : BV w δ),
      (∀ p ∈ L, p.2 < k ∧ p.1.val < piv w δ k) →
      bvToggleListFun w (decDelta δ k)
        (L.map (fun p => (⟨(p.1.val + 1) % bvLen w, Nat.mod_lt _ (by unfold bvLen; omega)⟩, p.2)))
        (phi hδ k b0) =
      phi hδ k (bvToggleListFun w δ L b0) := by
    intro L
    induction L with
    | nil => intro b0 _; rfl
    | cons p tl ih =>
      intro b0 hall
      obtain ⟨hyk, hp_piv⟩ := hall p List.mem_cons_self
      rw [List.map_cons, bvToggleListFun_cons, bvToggleListFun_cons]
      have hfin : (⟨(p.1.val + 1) % bvLen w, Nat.mod_lt _ (by unfold bvLen; omega)⟩ : Fin (bvLen w)) =
          ⟨p.1.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hfin, phi_comm_lower_toggle hδ hk1 hkn hδk htail hyk hp_piv b0]
      exact ih _ (fun q hq => hall q (List.mem_cons_of_mem p hq))
  apply hfold
  intro p hp
  obtain ⟨_, hyk, hbox⟩ := (mem_boxesInRange_iff w δ 0 k p).mp hp
  exact ⟨hyk, lt_piv_of_bMin_lt hkn hbox.1 (lt_of_le_of_lt hbox.2.1 hyk)⟩

/-- Main single-step intertwining theorem: `bvRow (decDelta δ k) ∘ phi = phi ∘ bvRow δ`. -/
private lemma phi_comm_bvRow {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k)
    (htail : ∀ i, k < i → i ≤ northCount w → δ i = 0) (b : BV w δ) :
    bvRow w (decDelta δ k) (phi hδ k b) = phi hδ k (bvRow w δ b) := by
  rw [bvRow_eq_tauDn_comp_tauUp w (decDelta δ k) hkn,
    bvRow_eq_tauDn_comp_tauUp w δ hkn]
  change tauDn w (decDelta δ k) k (tauUp w (decDelta δ k) k (bvFlush hδ k (tauUp w δ k b))) = _
  rw [← phi_eq_tauUp_bvFlush hδ hk1 hkn hδk htail (tauUp w δ k b),
    phi_comm_tauDn hδ hk1 hkn hδk htail (tauUp w δ k b)]

/-- Split `bvUpDegree` into lower (`< k`) and upper (`k ≤ y < n`) distinct movable values. -/
private def udegDown (w : List Step) (δ : ℕ → ℕ) (k : ℕ) (b : BV w δ) : ℕ :=
  ((Finset.range k).filter (fun y => ∃ i ∈ movableIndices w δ, b.val i = y)).card

private def udegUp (w : List Step) (δ : ℕ → ℕ) (k : ℕ) (b : BV w δ) : ℕ :=
  ((Finset.Ico k (northCount w)).filter (fun y => ∃ i ∈ movableIndices w δ, b.val i = y)).card

private lemma bvUpDegree_split (w : List Step) (δ : ℕ → ℕ) {k : ℕ}
    (hkn : k ≤ northCount w) (b : BV w δ) :
    bvUpDegree b = udegDown w δ k b + udegUp w δ k b := by
  rw [bvUpDegree_eq_card_vals]
  unfold udegDown udegUp
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hy, hex⟩; by_cases h : y < k <;> [exact Or.inl ⟨h, hex⟩; exact Or.inr ⟨⟨by omega, hy⟩, hex⟩]
    · rintro (⟨h, hex⟩ | ⟨⟨_, hy⟩, hex⟩) <;> exact ⟨by omega, hex⟩
  · rw [Finset.disjoint_left]; intro y h1 h2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega

private lemma udegDown_phi {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k) (b : BV w δ) :
    udegDown w (decDelta δ k) k (phi hδ k b) = udegDown w δ k b := by
  have hpiv_lt := piv_lt_bvLen hδ hk1 hkn hδk
  have hpb := phi_lower_shift hδ hk1 hkn hδk b
  unfold udegDown
  congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hyk => ?_
  constructor
  · rintro ⟨j, hj_mov, hj_val⟩
    have hm' : isFixed w (decDelta δ k) j.val = false := (Finset.mem_filter.mp hj_mov).2
    have hbm' : bMin w (decDelta δ k) j.val < k := lt_of_le_of_lt ((phi hδ k b).lower j) (by omega)
    obtain ⟨hpos, hlt_p⟩ := dec_pos_and_lt_piv_of_bMin_lt hδ hk1 hkn hδk hm' hbm'
    set i : Fin (bvLen w) := ⟨j.val - 1, by omega⟩
    have hi_piv : i.val < piv w δ k := by dsimp only [i]; omega
    have hj_eq : j = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    have hm : isFixed w δ i.val = false := by
      have h1 := isFixed_dec_shift_lt hδ hk1 hkn hδk hi_piv
      have hsub : i.val + 1 = j.val := by dsimp only [i]; omega
      rw [hsub] at h1; rw [← h1]; exact hm'
    have hbi_lt : b.val i < k := (hpb.1 i hi_piv).1.mp (by rw [← hj_eq, hj_val]; exact hyk)
    have hbi : b.val i = y := ((hpb.1 i hi_piv).2 hbi_lt).symm.trans (by rw [← hj_eq]; exact hj_val)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, hbi⟩
  · rintro ⟨i, hi_mov, hi_val⟩
    have hm : isFixed w δ i.val = false := (Finset.mem_filter.mp hi_mov).2
    have hi_piv : i.val < piv w δ k :=
      lt_piv_of_bMin_lt hkn hm (lt_of_le_of_lt (b.lower i) (by omega))
    set j : Fin (bvLen w) := ⟨i.val + 1, by omega⟩
    have hm' : isFixed w (decDelta δ k) j.val = false := by
      dsimp only [j]; rw [isFixed_dec_shift_lt hδ hk1 hkn hδk hi_piv]; exact hm
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, ((hpb.1 i hi_piv).2 (by omega)).trans hi_val⟩

private lemma udegUp_tauDn {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k) (b : BV w δ) :
    udegUp w δ k (tauDn w δ k b) = udegUp w δ k b := by
  have hpiv_lt := piv_lt_bvLen hδ hk1 hkn hδk
  have hpiv_mov : isFixed w δ (piv w δ k) = false := isFixed_piv_false hδ hk1 hkn hδk
  have hrot_pres : ∀ {i : Fin (bvLen w)} {y : ℕ} {a b' : BV w δ},
      y < k → BVRotAt i y a b' → udegUp w δ k b' = udegUp w δ k a := by
    intro i y a b' hyk hrot
    obtain ⟨hbox, hai, _, hupd⟩ := hrot
    have hi_piv := lt_piv_of_bMin_lt hkn hbox.1 (lt_of_le_of_lt hbox.2.1 hyk)
    set j0 := firstGt a i y
    have hspec := firstGt_spec a hbox.1 hbox.2.2
    unfold udegUp; congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine and_congr_right fun hz => ?_
    constructor
    · rintro ⟨m, hm_mov, hm_val⟩
      by_cases hmi : m = i
      · subst hmi
        rw [hupd m, if_pos rfl] at hm_val
        -- Show j0 is movable in δ! Since a[piv] ≥ k > y, j0 ≤ piv, and any fixed < piv has val < k ≤ z!
        have hapiv : k ≤ a.val ⟨piv w δ k, hpiv_lt⟩ :=
          le_trans (bMin_piv_ge_k hδ hk1 hkn hδk) (a.lower ⟨piv w δ k, hpiv_lt⟩)
        have hj0_le : j0.val ≤ piv w δ k := by
          by_contra hgt; push Not at hgt
          have := hspec.2.2 ⟨piv w δ k, hpiv_lt⟩ hi_piv hgt; omega
        have hj0_mov : isFixed w δ j0.val = false := by
          by_contra hnf
          have hf : isFixed w δ j0.val = true := by cases h' : isFixed w δ j0.val <;> simp_all
          obtain ⟨z0, hz0, heq⟩ := (isFixed_true_iff w δ j0.val).mp hf
          have hval0 : a.val j0 = z0 := by
            have : j0 = ⟨posN w δ z0, posN_lt_bvLen w δ hz0⟩ := Fin.ext heq.symm
            rw [this, a.fixed z0 hz0]
          have hge := (posN_le_iff w δ).mpr (show k ≤ z0 by omega)
          have hpiv_pk := piv_lt_posN_k hδ hk1 hkn hδk; omega
        exact ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_mov⟩, hm_val⟩
      · rw [hupd m, if_neg hmi] at hm_val
        exact ⟨m, hm_mov, hm_val⟩
    · rintro ⟨m, hm_mov, hm_val⟩
      have hmi : m ≠ i := fun h => by subst h; omega
      exact ⟨m, hm_mov, by rw [hupd m, if_neg hmi]; exact hm_val⟩
  have hfold : ∀ (L : List (Fin (bvLen w) × ℕ)) (b0 : BV w δ),
      (∀ p ∈ L, p.2 < k) → udegUp w δ k (bvToggleListFun w δ L b0) = udegUp w δ k b0 := by
    intro L
    induction L with
    | nil => intro b0 _; rfl
    | cons p tl ih =>
      intro b0 hall
      have hyk := hall p List.mem_cons_self
      rw [bvToggleListFun_cons, ih _ (fun q hq => hall q (List.mem_cons_of_mem p hq))]
      by_cases ha : IsAscent b0 p.1 p.2
      · exact hrot_pres hyk (bvToggleFun_of_ascent ha)
      · by_cases hd : IsDescent b0 p.1 p.2
        · exact (hrot_pres hyk (bvToggleFun_of_descent hd)).symm
        · rw [bvToggleFun_of_neither ha hd]
  exact hfold (boxesInRange w δ 0 k) b fun p hp => ((mem_boxesInRange_iff w δ 0 k p).mp hp).2.1

private lemma udegUp_bvFlush {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ) {k : ℕ}
    (b : BV w δ) :
    udegUp w (decDelta δ k) k (bvFlush hδ k b) = udegUp w δ k b := by
  have hrow := bvToRowE_bvFlush hδ k b
  unfold udegUp; congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_Ico]
  refine and_congr_right fun hy => ?_
  have hcard : ((movableIndices w (decDelta δ k)).filter (fun i => (bvFlush hδ k b).val i = y)).card =
      ((movableIndices w δ).filter (fun i => b.val i = y)).card := by
    have h1 := congrArg (fun r : RowE w => r.e ⟨y, by omega⟩) hrow
    exact h1
  have hiff : ∀ (δ₀ : ℕ → ℕ) (x : BV w δ₀),
      (∃ i ∈ movableIndices w δ₀, x.val i = y) ↔
        0 < ((movableIndices w δ₀).filter (fun i => x.val i = y)).card := by
    intro δ₀ x
    rw [Finset.card_pos]
    constructor
    · rintro ⟨i, hi, hv⟩; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hv⟩⟩
    · rintro ⟨i, hi⟩; exact ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  rw [hiff, hiff, hcard]

private lemma udegUp_phi {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k) (b : BV w δ) :
    udegUp w (decDelta δ k) k (phi hδ k b) = udegUp w δ k (bvRow w δ b) := by
  change udegUp w (decDelta δ k) k (bvFlush hδ k (tauUp w δ k b)) = _
  rw [udegUp_bvFlush hδ (tauUp w δ k b),
    bvRow_eq_tauDn_comp_tauUp w δ hkn b,
    udegUp_tauDn hδ hk1 hkn hδk (tauUp w δ k b)]

end SingleStep

/-! ### Section 6: Orbit-Sum Invariance & Induction down to `δ = 0` -/

private lemma orbit_image_perm {α : Type} [Fintype α] [DecidableEq α] (r : Equiv.Perm α) (x : α) :
    (orbit r x).image r = orbit r x := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    obtain ⟨m, rfl⟩ := hz
    exact ⟨m + 1, by rw [Function.iterate_succ_apply']⟩
  · rw [Finset.card_image_of_injective _ r.injective]

private lemma orbit_sum_comp_perm {α : Type} [Fintype α] (r : Equiv.Perm α) (x : α) (f : α → ℕ) :
    ∑ y ∈ orbit r x, f (r y) = ∑ y ∈ orbit r x, f y := by
  classical
  conv_rhs => rw [← orbit_image_perm r x]
  rw [Finset.sum_image (fun a _ b _ h => r.injective h)]

private lemma orbit_sum_comp_perm_symm {α : Type} [Fintype α] (r : Equiv.Perm α) (x : α) (f : α → ℕ) :
    ∑ y ∈ orbit r x, f (r.symm y) = ∑ y ∈ orbit r x, f y := by
  have h := orbit_sum_comp_perm r x (fun z => f (r.symm z))
  simp only [Equiv.symm_apply_apply] at h
  exact h.symm

private lemma orbit_map_equiv {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {r1 : Equiv.Perm α} {r2 : Equiv.Perm β} (e : α ≃ β)
    (hcomm : ∀ x, e (r1 x) = r2 (e x)) (x : α) :
    (orbit r1 x).image e = orbit r2 (e x) := by
  classical
  have hiter : ∀ m : ℕ, e ((r1^[m]) x) = (r2^[m]) (e x) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm, ih]
  ext y
  simp only [Finset.mem_image, orbit, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨m, rfl⟩, rfl⟩
    exact ⟨m, (hiter m).symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨(r1^[m]) x, ⟨m, rfl⟩, hiter m⟩

private lemma orbit_sum_transport {α β : Type} [Fintype α] [Fintype β]
    {r1 : Equiv.Perm α} {r2 : Equiv.Perm β} (e : α ≃ β)
    (hcomm : ∀ x, e (r1 x) = r2 (e x)) (x : α) (f : β → ℕ) :
    ∑ y ∈ orbit r1 x, f (e y) = ∑ z ∈ orbit r2 (e x), f z := by
  classical
  rw [← orbit_map_equiv e hcomm x, Finset.sum_image (fun a _ b _ h => e.injective h)]

private lemma phi_orbit_downDegree_sum {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ northCount w) (hδk : 1 ≤ δ k)
    (htail : ∀ i, k < i → i ≤ northCount w → δ i = 0) (x : BV w δ) :
    (∑ y ∈ orbit (bvRow w δ) x, bvDownDegree y) =
      ∑ y ∈ orbit (bvRow w δ) x, bvDownDegree (phi hδ k y) := by
  have hcomm := phi_comm_bvRow hδ hk1 hkn hδk htail
  have hcomm_symm : ∀ y : BV w δ, (bvRow w (decDelta δ k)).symm (phi hδ k y) =
      phi hδ k ((bvRow w δ).symm y) := by
    intro y
    apply (bvRow w (decDelta δ k)).injective
    rw [Equiv.apply_symm_apply, hcomm, Equiv.apply_symm_apply]
  calc ∑ y ∈ orbit (bvRow w δ) x, bvDownDegree y
      = ∑ y ∈ orbit (bvRow w δ) x, bvUpDegree ((bvRow w δ).symm y) :=
        Finset.sum_congr rfl fun y _ => bvDownDegree_eq_bvUpDegree_symm y
    _ = ∑ y ∈ orbit (bvRow w δ) x, bvUpDegree y :=
        orbit_sum_comp_perm_symm (bvRow w δ) x bvUpDegree
    _ = ∑ y ∈ orbit (bvRow w δ) x, (udegDown w δ k y + udegUp w δ k y) :=
        Finset.sum_congr rfl fun y _ => bvUpDegree_split w δ hkn y
    _ = (∑ y ∈ orbit (bvRow w δ) x, udegDown w δ k y) +
        (∑ y ∈ orbit (bvRow w δ) x, udegUp w δ k y) := Finset.sum_add_distrib
    _ = (∑ y ∈ orbit (bvRow w δ) x, udegDown w δ k y) +
        (∑ y ∈ orbit (bvRow w δ) x, udegUp w δ k (bvRow w δ y)) := by
        rw [orbit_sum_comp_perm (bvRow w δ) x (udegUp w δ k)]
    _ = (∑ y ∈ orbit (bvRow w δ) x, udegDown w (decDelta δ k) k (phi hδ k y)) +
        (∑ y ∈ orbit (bvRow w δ) x, udegUp w (decDelta δ k) k (phi hδ k y)) := by
        congr 1
        · exact Finset.sum_congr rfl fun y _ => (udegDown_phi hδ hk1 hkn hδk y).symm
        · exact Finset.sum_congr rfl fun y _ => (udegUp_phi hδ hk1 hkn hδk y).symm
    _ = ∑ y ∈ orbit (bvRow w δ) x, (udegDown w (decDelta δ k) k (phi hδ k y) +
          udegUp w (decDelta δ k) k (phi hδ k y)) := Finset.sum_add_distrib.symm
    _ = ∑ y ∈ orbit (bvRow w δ) x, bvUpDegree (phi hδ k y) :=
        Finset.sum_congr rfl fun y _ => (bvUpDegree_split w (decDelta δ k) hkn (phi hδ k y)).symm
    _ = ∑ y ∈ orbit (bvRow w δ) x, bvUpDegree (phi hδ k ((bvRow w δ).symm y)) :=
        (orbit_sum_comp_perm_symm (bvRow w δ) x (fun z => bvUpDegree (phi hδ k z))).symm
    _ = ∑ y ∈ orbit (bvRow w δ) x, bvUpDegree ((bvRow w (decDelta δ k)).symm (phi hδ k y)) :=
        Finset.sum_congr rfl fun y _ => by rw [hcomm_symm y]
    _ = ∑ y ∈ orbit (bvRow w δ) x, bvDownDegree (phi hδ k y) :=
        Finset.sum_congr rfl fun y _ => (bvDownDegree_eq_bvUpDegree_symm (phi hδ k y)).symm

/-- Congruence of `BV w δ₁ ≃ BV w δ₂` when `δ₁` and `δ₂` agree on `{1, ..., northCount w}`. -/
private lemma bv_congr_of_eq_on_Icc {w : List Step} {δ₁ δ₂ : ℕ → ℕ}
    (heq : ∀ i, 1 ≤ i → i ≤ northCount w → δ₁ i = δ₂ i) :
    ∃ e : BV w δ₁ ≃ BV w δ₂,
      (∀ b, e (bvRow w δ₁ b) = bvRow w δ₂ (e b)) ∧
      (∀ b, bvDownDegree (e b) = bvDownDegree b) := by
  have hxMin : ∀ y, xMin w δ₁ y = xMin w δ₂ y := fun y => by
    unfold xMin; refine Finset.sum_congr rfl fun i hi => ?_
    rw [heq i (by have := (Finset.mem_Icc.mp hi).1; omega) (Finset.mem_Icc.mp hi).2]
  have hxMax : ∀ y, xMax w δ₁ y = xMax w δ₂ y := fun y => by
    unfold xMax; congr 1; refine Finset.sum_congr rfl fun i hi => ?_
    rw [heq i (by have := (Finset.mem_Icc.mp hi).1; omega) (Finset.mem_Icc.mp hi).2]
  have hposN : ∀ y, posN w δ₁ y = posN w δ₂ y := fun y => by unfold posN; rw [hxMax y]
  have hfix : ∀ i, isFixed w δ₁ i = isFixed w δ₂ i := fun i => by
    unfold isFixed; simp only [hposN]
  have hcol : ∀ i, colOf w δ₁ i = colOf w δ₂ i := fun i => by
    unfold colOf; simp only [hposN]
  have hbMin : ∀ i, bMin w δ₁ i = bMin w δ₂ i := fun i => by
    unfold bMin; simp only [hposN, hcol, hxMin, hxMax]
  let toF : BV w δ₁ → BV w δ₂ := fun b =>
    { val := b.val
      fixed := fun y hy => by have := b.fixed y hy; convert this using 2; exact Fin.ext (hposN y).symm
      lower := fun i => by rw [← hbMin i.val]; exact b.lower i
      upper := b.upper
      nest := fun i j hij hj => b.nest i j hij (by rw [hposN]; exact hj) }
  let invF : BV w δ₂ → BV w δ₁ := fun b =>
    { val := b.val
      fixed := fun y hy => by have := b.fixed y hy; convert this using 2; exact Fin.ext (hposN y)
      lower := fun i => by rw [hbMin i.val]; exact b.lower i
      upper := b.upper
      nest := fun i j hij hj => b.nest i j hij (by rw [← hposN]; exact hj) }
  let e : BV w δ₁ ≃ BV w δ₂ :=
    { toFun := toF, invFun := invF,
      left_inv := fun b => BV.ext_iff.mpr rfl,
      right_inv := fun b => BV.ext_iff.mpr rfl }
  have hbox_iff : ∀ k y, IsBox w δ₁ k y ↔ IsBox w δ₂ k y := fun k y => by
    unfold IsBox; rw [hfix, hbMin]
  have hfg : ∀ b k y, firstGt (e b) k y = firstGt b k y := fun b k y => by
    unfold firstGt; simp only [hposN]; rfl
  have hrot_iff : ∀ a b k y, BVRotAt k y a b ↔ BVRotAt k y (e a) (e b) := fun a b k y => by
    unfold BVRotAt; rw [hbox_iff, hfg]; rfl
  have hasc_iff : ∀ b k y, IsAscent (e b) k y ↔ IsAscent b k y := fun b k y => by
    unfold IsAscent; rw [hbox_iff]; rfl
  have hdesc_iff : ∀ b k y, IsDescent (e b) k y ↔ IsDescent b k y := fun b k y => by
    unfold IsDescent; rw [hbox_iff, hposN, hfg]; rfl
  have htog : ∀ k y b, e (bvToggleFun w δ₁ k y b) = bvToggleFun w δ₂ k y (e b) := by
    intro k y b
    by_cases ha : IsAscent b k y
    · have ha' := (hasc_iff b k y).mpr ha
      rw [BV.ext_iff]; funext i
      change (bvToggleFun w δ₁ k y b).val i = (bvToggleFun w δ₂ k y (e b)).val i
      rw [(bvToggleFun_of_ascent ha).2.2.2 i, (bvToggleFun_of_ascent ha').2.2.2 i, hfg]; rfl
    · by_cases hd : IsDescent b k y
      · have hd' := (hdesc_iff b k y).mpr hd
        have hr1 := (hrot_iff _ b k y).mp (bvToggleFun_of_descent hd)
        exact bvRot_unique_left hr1 (bvToggleFun_of_descent hd')
      · have ha' : ¬ IsAscent (e b) k y := fun h => ha ((hasc_iff b k y).mp h)
        have hd' : ¬ IsDescent (e b) k y := fun h => hd ((hdesc_iff b k y).mp h)
        rw [bvToggleFun_of_neither ha hd, bvToggleFun_of_neither ha' hd']
  have hboxOrder : boxOrder w δ₁ = boxOrder w δ₂ := by
    unfold boxOrder boxesInRange rowBoxes
    congr 1; funext y; congr 1
    apply List.filter_congr; intro k _; simp only [decide_eq_decide]; exact hbox_iff k y
  refine ⟨e, ?_, ?_⟩
  · intro b
    change e (bvToggleListFun w δ₁ (boxOrder w δ₁) b) = bvToggleListFun w δ₂ (boxOrder w δ₂) (e b)
    rw [hboxOrder]
    have hfold : ∀ (L : List (Fin (bvLen w) × ℕ)) (b0 : BV w δ₁),
        e (bvToggleListFun w δ₁ L b0) = bvToggleListFun w δ₂ L (e b0) := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons p tl ih => intro b0; rw [bvToggleListFun_cons, bvToggleListFun_cons, ih, htog]
    exact hfold (boxOrder w δ₂) b
  · intro b
    classical
    unfold bvDownDegree
    refine Finset.card_bij (fun a _ => e.symm a) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      obtain ⟨k, y, hrot⟩ := ha
      refine ⟨k, y, (hrot_iff (e.symm a) b k y).mpr ?_⟩
      simpa using hrot
    · intro a1 _ a2 _ h; exact e.symm.injective h
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨k, y, hrot⟩ := ha
      exact ⟨e a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, y, (hrot_iff a b k y).mp hrot⟩⟩,
        e.symm_apply_apply a⟩

/-- Induction on `∑_{i=1}^n δ i`: every valid `δ` intertwines with `δ = 0`. -/
private lemma bv_equiv_zero {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ) :
    ∃ g : BV w δ ≃ BV w (fun _ => 0),
      (∀ b, g (bvRow w δ b) = bvRow w (fun _ => 0) (g b)) ∧
      (∀ x, (∑ y ∈ orbit (bvRow w δ) x, bvDownDegree y) =
        ∑ y ∈ orbit (bvRow w δ) x, bvDownDegree (g y)) := by
  generalize hS : (∑ i ∈ Finset.Icc 1 (northCount w), δ i) = S
  induction S using Nat.strong_induction_on generalizing δ with
  | h S ih =>
    by_cases hS0 : S = 0
    · subst hS0
      have hall0 : ∀ i, 1 ≤ i → i ≤ northCount w → δ i = 0 := by
        intro i hi1 hin
        have hmem : i ∈ Finset.Icc 1 (northCount w) := Finset.mem_Icc.mpr ⟨hi1, hin⟩
        exact (Finset.sum_eq_zero_iff.mp hS) i hmem
      obtain ⟨e, hcomm, hddeg⟩ := bv_congr_of_eq_on_Icc (w := w) (δ₁ := δ) (δ₂ := fun _ => 0) hall0
      exact ⟨e, hcomm, fun x => Finset.sum_congr rfl fun y _ => (hddeg y).symm⟩
    · -- S > 0: pick maximum k ∈ Icc 1 n with δ k > 0!
      have hne : ((Finset.Icc 1 (northCount w)).filter (fun i => 0 < δ i)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : ∑ i ∈ Finset.Icc 1 (northCount w), δ i = 0 :=
          Finset.sum_eq_zero fun i hi => by
            by_contra hpos
            have : i ∈ (Finset.Icc 1 (northCount w)).filter (fun i => 0 < δ i) :=
              Finset.mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero hpos⟩
            rw [hemp] at this; exact Finset.notMem_empty i this
        omega
      set k := ((Finset.Icc 1 (northCount w)).filter (fun i => 0 < δ i)).max' hne
      have hk_mem := Finset.max'_mem _ hne
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1).1
      have hkn : k ≤ northCount w := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1).2
      have hδk : 1 ≤ δ k := (Finset.mem_filter.mp hk_mem).2
      have htail : ∀ i, k < i → i ≤ northCount w → δ i = 0 := by
        intro i hik hin
        by_contra hpos
        have hi_in : i ∈ (Finset.Icc 1 (northCount w)).filter (fun i => 0 < δ i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hin⟩, Nat.pos_of_ne_zero hpos⟩
        have := Finset.le_max' _ i hi_in
        omega
      have hδ' : IsIncrement w (decDelta δ k) := isIncrement_decDelta hδ k
      have hS'_lt : (∑ i ∈ Finset.Icc 1 (northCount w), decDelta δ k i) < S := by
        have hk_in : k ∈ Finset.Icc 1 (northCount w) := Finset.mem_Icc.mpr ⟨hk1, hkn⟩
        rw [← hS, ← Finset.add_sum_erase _ _ hk_in, ← Finset.add_sum_erase _ _ hk_in]
        have hrest : ∑ i ∈ (Finset.Icc 1 (northCount w)).erase k, decDelta δ k i =
            ∑ i ∈ (Finset.Icc 1 (northCount w)).erase k, δ i :=
          Finset.sum_congr rfl fun i hi => by simp [decDelta, (Finset.mem_erase.mp hi).1]
        rw [hrest]; simp only [decDelta, ite_true]; omega
      obtain ⟨g', hg'_comm, hg'_sum⟩ := ih _ hS'_lt hδ' rfl
      let g := (phi hδ k).trans g'
      refine ⟨g, fun b => ?_, fun x => ?_⟩
      · change g' (phi hδ k (bvRow w δ b)) = bvRow w (fun _ => 0) (g' (phi hδ k b))
        rw [← phi_comm_bvRow hδ hk1 hkn hδk htail b, hg'_comm]
      · have hcomm_phi := phi_comm_bvRow hδ hk1 hkn hδk htail
        calc ∑ y ∈ orbit (bvRow w δ) x, bvDownDegree y
            = ∑ y ∈ orbit (bvRow w δ) x, bvDownDegree (phi hδ k y) :=
              phi_orbit_downDegree_sum hδ hk1 hkn hδk htail x
          _ = ∑ z ∈ orbit (bvRow w (decDelta δ k)) (phi hδ k x), bvDownDegree z :=
              orbit_sum_transport (phi hδ k) (fun b => (hcomm_phi b).symm) x bvDownDegree
          _ = ∑ z ∈ orbit (bvRow w (decDelta δ k)) (phi hδ k x), bvDownDegree (g' z) :=
              hg'_sum (phi hδ k x)
          _ = ∑ y ∈ orbit (bvRow w δ) x, bvDownDegree (g' (phi hδ k y)) :=
              (orbit_sum_transport (phi hδ k) (fun b => (hcomm_phi b).symm) x (fun z => bvDownDegree (g' z))).symm

private lemma bv_equiv_any {w : List Step} {δ₁ δ₂ : ℕ → ℕ}
    (hδ₁ : IsIncrement w δ₁) (hδ₂ : IsIncrement w δ₂) :
    ∃ F : BV w δ₁ ≃ BV w δ₂,
      (∀ b, F (bvRow w δ₁ b) = bvRow w δ₂ (F b)) ∧
      (∀ x, (∑ y ∈ orbit (bvRow w δ₁) x, bvDownDegree y) =
        ∑ y ∈ orbit (bvRow w δ₁) x, bvDownDegree (F y)) := by
  obtain ⟨g₁, h1c, h1s⟩ := bv_equiv_zero hδ₁
  obtain ⟨g₂, h2c, h2s⟩ := bv_equiv_zero hδ₂
  let F : BV w δ₁ ≃ BV w δ₂ := g₁.trans g₂.symm
  have hFc : ∀ b, F (bvRow w δ₁ b) = bvRow w δ₂ (F b) := by
    intro b
    change g₂.symm (g₁ (bvRow w δ₁ b)) = bvRow w δ₂ (g₂.symm (g₁ b))
    apply g₂.injective
    rw [Equiv.apply_symm_apply, h1c, h2c, Equiv.apply_symm_apply]
  refine ⟨F, hFc, fun x => ?_⟩
  calc ∑ y ∈ orbit (bvRow w δ₁) x, bvDownDegree y
      = ∑ y ∈ orbit (bvRow w δ₁) x, bvDownDegree (g₁ y) := h1s x
    _ = ∑ u ∈ orbit (bvRow w (fun _ => 0)) (g₁ x), bvDownDegree u :=
        orbit_sum_transport g₁ h1c x bvDownDegree
    _ = ∑ u ∈ orbit (bvRow w (fun _ => 0)) (g₂ (F x)), bvDownDegree u := by
        simp [F]
    _ = ∑ z ∈ orbit (bvRow w δ₂) (F x), bvDownDegree (g₂ z) :=
        (orbit_sum_transport g₂ h2c (F x) bvDownDegree).symm
    _ = ∑ z ∈ orbit (bvRow w δ₂) (F x), bvDownDegree z := (h2s (F x)).symm
    _ = ∑ y ∈ orbit (bvRow w δ₁) x, bvDownDegree (F y) :=
        (orbit_sum_transport F hFc x bvDownDegree).symm

/-! ### Section 7: Transport to Arbitrary Lattice Implementations `L₁, L₂` & `main_proof` -/

private lemma reflTransGen_map_equiv {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (e : α ≃ β) (hiff : ∀ a b, R a b ↔ S (e a) (e b)) {a b : α} :
    Relation.ReflTransGen R a b ↔ Relation.ReflTransGen S (e a) (e b) := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ((hiff _ _).mp hstep)
  · intro h
    generalize h1 : e a = x at h
    generalize h2 : e b = y at h
    induction h generalizing a b with
    | refl =>
      have : a = b := e.injective (h1.trans h2.symm)
      subst this; exact Relation.ReflTransGen.refl
    | @tail y0 z0 _ hstep ih =>
      have hprev := ih h1 (e.apply_symm_apply y0)
      have hst : R (e.symm y0) b := (hiff _ _).mpr (by rw [e.apply_symm_apply, h2]; exact hstep)
      exact Relation.ReflTransGen.tail hprev hst

private lemma lattice_transport {w : List Step} {δ : ℕ → ℕ} (hδ : IsIncrement w δ)
    (L : Type) [Fintype L] [Lattice L] (e : L ≃ Dyck w)
    (hord : ∀ a b : L, a ≤ b ↔ AltLE δ (e a) (e b)) :
    let toBV : L ≃ BV w δ := e.trans ((dyckEquivRowE w).trans (bvEquivRowE hδ).symm)
    let r : Equiv.Perm L := toBV.symm.permCongr (bvRow w δ)
    (∀ x : L, toBV (r x) = bvRow w δ (toBV x)) ∧
    IsRowmotion r ∧
    (∀ x : L, downDegree x = bvDownDegree (toBV x)) := by
  set toBV : L ≃ BV w δ := e.trans ((dyckEquivRowE w).trans (bvEquivRowE hδ).symm)
  set r : Equiv.Perm L := toBV.symm.permCongr (bvRow w δ)
  have hr_comm : ∀ x : L, toBV (r x) = bvRow w δ (toBV x) := by
    intro x; simp [r, Equiv.permCongr_apply]
  have hle_iff : ∀ a b : L, a ≤ b ↔ bvLE (toBV a) (toBV b) := by
    intro a b
    rw [hord a b, AltLE]
    have h1 := reflTransGen_map_equiv (dyckEquivRowE w) (fun x y => rotation_iff_rowERot (δ := δ) x y)
      (a := e a) (b := e b)
    have h2 := reflTransGen_map_equiv (R := RowERot δ)
      (S := fun x y : BV w δ => ∃ k y0, BVRotAt k y0 x y) (bvEquivRowE hδ).symm
      (fun x y => by
        have h := (bvRot_iff_rowERot hδ ((bvEquivRowE hδ).symm x) ((bvEquivRowE hδ).symm y)).symm
        change RowERot δ (bvToRowE hδ (rowEToBV hδ x)) (bvToRowE hδ (rowEToBV hδ y)) ↔ _ at h
        rwa [bvToRowE_rowEToBV hδ x, bvToRowE_rowEToBV hδ y] at h)
      (a := dyckEquivRowE w (e a)) (b := dyckEquivRowE w (e b))
    exact h1.trans (h2.trans (bvLE_iff_reflTransGen (toBV a) (toBV b)).symm)
  have hlt_iff : ∀ a b : L, a < b ↔ bvLE (toBV a) (toBV b) ∧ toBV a ≠ toBV b := by
    intro a b
    rw [lt_iff_le_and_ne, hle_iff, ne_eq, ne_eq, toBV.injective.eq_iff]
  have hcov_iff : ∀ a b : L, Covers a b ↔ ∃ k y, BVRotAt k y (toBV a) (toBV b) := by
    intro a b
    rw [Covers, ← bvCovers_iff_bvRot (toBV a) (toBV b), hlt_iff, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro h z haz haz_ne ⟨hzb, hzb_ne⟩
      exact h (toBV.symm z) ((hlt_iff a _).mpr (by simpa using ⟨haz, haz_ne⟩))
        ((hlt_iff _ b).mpr (by simpa using ⟨hzb, hzb_ne⟩))
    · intro h z haz hzb
      obtain ⟨h1, h2⟩ := (hlt_iff a z).mp haz
      obtain ⟨h3, h4⟩ := (hlt_iff z b).mp hzb
      exact h (toBV z) h1 h2 ⟨h3, h4⟩
  have hlabel_iff : ∀ a b j : L,
      Label a b j ↔ ∃ k y, ∃ (hrot : BVRotAt k y (toBV a) (toBV b)), toBV j = JBox k y hrot.1 := by
    intro a b j
    constructor
    · rintro ⟨hcov, hj_mem, hj_min⟩
      obtain ⟨k, y, hrot⟩ := (hcov_iff a b).mp hcov
      refine ⟨k, y, hrot, ?_⟩
      obtain ⟨⟨hJb, hJa⟩, hJmin⟩ := bvLabel_iff_JBox hrot
      have hjb : bvLE (toBV j) (toBV b) := (hle_iff j b).mp (by rw [← hj_mem]; exact le_sup_left)
      have hja : ¬ bvLE (toBV j) (toBV a) := fun h => by
        have h1 : j ≤ a := (hle_iff j a).mpr h
        have h2 : j ⊔ a = a := sup_eq_right.mpr h1
        have h3 : a = b := h2.symm.trans hj_mem
        exact ne_of_lt hcov.1 h3
      have hle1 : bvLE (JBox k y hrot.1) (toBV j) := hJmin (toBV j) hjb hja
      -- Also toBV.symm (JBox ...) ∈ {z | z ⊔ a = b}, so j ≤ toBV.symm (JBox ...)!
      set j0 := toBV.symm (JBox k y hrot.1)
      have hj0_le_b : j0 ≤ b := (hle_iff j0 b).mpr (by simpa [j0] using hJb)
      have hj0_not_a : ¬ j0 ≤ a := fun h => hJa (by simpa [j0] using (hle_iff j0 a).mp h)
      have hj0_sup : j0 ⊔ a = b := by
        have hle_b : j0 ⊔ a ≤ b := sup_le hj0_le_b (le_of_lt hcov.1)
        have hne_a : a < j0 ⊔ a := lt_of_le_of_ne le_sup_right fun heq =>
          hj0_not_a (le_trans le_sup_left (le_of_eq heq.symm))
        exact le_antisymm hle_b (by by_contra hnot; exact hcov.2 (j0 ⊔ a) hne_a (lt_of_le_of_ne hle_b (fun h => hnot (le_of_eq h.symm))))
      have hle2 : bvLE (toBV j) (JBox k y hrot.1) := by
        have := (hle_iff j j0).mp (hj_min hj0_sup)
        simpa [j0] using this
      rw [BV.ext_iff]; funext i; exact le_antisymm (hle2 i) (hle1 i)
    · rintro ⟨k, y, hrot, hj_eq⟩
      have hcov : Covers a b := (hcov_iff a b).mpr ⟨k, y, hrot⟩
      obtain ⟨⟨hJb, hJa⟩, hJmin⟩ := bvLabel_iff_JBox hrot
      have hj_le_b : j ≤ b := (hle_iff j b).mpr (hj_eq.symm ▸ hJb)
      have hj_not_a : ¬ j ≤ a := fun h => hJa (hj_eq ▸ (hle_iff j a).mp h)
      have hj_sup : j ⊔ a = b := by
        have hle_b : j ⊔ a ≤ b := sup_le hj_le_b (le_of_lt hcov.1)
        have hne_a : a < j ⊔ a := lt_of_le_of_ne le_sup_right fun heq =>
          hj_not_a (le_trans le_sup_left (le_of_eq heq.symm))
        exact le_antisymm hle_b (by by_contra hnot; exact hcov.2 (j ⊔ a) hne_a (lt_of_le_of_ne hle_b (fun h => hnot (le_of_eq h.symm))))
      refine ⟨hcov, hj_sup, fun z hz => ?_⟩
      have hzb : bvLE (toBV z) (toBV b) := (hle_iff z b).mp (by rw [← hz]; exact le_sup_left)
      have hza : ¬ bvLE (toBV z) (toBV a) := fun h => by
        have h1 : z ≤ a := (hle_iff z a).mpr h
        exact ne_of_lt hcov.1 ((sup_eq_right.mpr h1).symm.trans hz)
      exact (hle_iff j z).mpr (hj_eq.symm ▸ hJmin (toBV z) hzb hza)
  refine ⟨hr_comm, ?_, ?_⟩
  · -- IsRowmotion r
    intro x j
    constructor
    · rintro ⟨y, hlab⟩
      obtain ⟨k, y0, hrot, hj_eq⟩ := (hlabel_iff x y j).mp hlab
      have hasc : IsAscent (toBV x) k y0 := (isAscent_iff_exists_bvRot (toBV x) k y0).mpr ⟨toBV y, hrot⟩
      have hdesc : IsDescent (toBV (r x)) k y0 := by
        rw [hr_comm]; exact (bvRow_descent_iff_ascent (toBV x) k y0).mpr hasc
      obtain ⟨a, hrot_a⟩ := (isDescent_iff_exists_bvRot (toBV (r x)) k y0).mp hdesc
      refine ⟨toBV.symm a, (hlabel_iff (toBV.symm a) (r x) j).mpr ?_⟩
      exact ⟨k, y0, by simpa using hrot_a, hj_eq⟩
    · rintro ⟨y, hlab⟩
      obtain ⟨k, y0, hrot, hj_eq⟩ := (hlabel_iff y (r x) j).mp hlab
      have hdesc : IsDescent (bvRow w δ (toBV x)) k y0 := by
        rw [← hr_comm]; exact (isDescent_iff_exists_bvRot (toBV (r x)) k y0).mpr ⟨toBV y, hrot⟩
      have hasc : IsAscent (toBV x) k y0 := (bvRow_descent_iff_ascent (toBV x) k y0).mp hdesc
      obtain ⟨b, hrot_b⟩ := (isAscent_iff_exists_bvRot (toBV x) k y0).mp hasc
      refine ⟨toBV.symm b, (hlabel_iff x (toBV.symm b) j).mpr ?_⟩
      exact ⟨k, y0, by simpa using hrot_b, hj_eq⟩
  · -- downDegree x = bvDownDegree (toBV x)
    intro x
    classical
    unfold downDegree bvDownDegree
    have hset_eq : {y : L | Covers y x} = ((Finset.univ.filter fun y : L => Covers y x) : Set L) := by
      ext y; simp
    rw [hset_eq, Set.ncard_coe_finset]
    refine Finset.card_bij (fun y _ => toBV y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact (hcov_iff y x).mp hy
    · intro y1 _ y2 _ h; exact toBV.injective h
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨toBV.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcov_iff _ x).mpr ?_⟩, toBV.apply_symm_apply a⟩
      simpa using ha

theorem main_proof :
    ∀ (w : List Step) (δ₁ δ₂ : ℕ → ℕ), IsIncrement w δ₁ → IsIncrement w δ₂ →
      ∀ (L₁ L₂ : Type) [Fintype L₁] [Fintype L₂] [Lattice L₁] [Lattice L₂]
        (e₁ : L₁ ≃ Dyck w) (e₂ : L₂ ≃ Dyck w),
        (∀ a b : L₁, a ≤ b ↔ AltLE δ₁ (e₁ a) (e₁ b)) →
        (∀ a b : L₂, a ≤ b ↔ AltLE δ₂ (e₂ a) (e₂ b)) →
        ∃ (r₁ : Equiv.Perm L₁) (r₂ : Equiv.Perm L₂) (f : L₁ ≃ L₂),
          IsRowmotion r₁ ∧ IsRowmotion r₂ ∧
          (∀ x : L₁, f (r₁ x) = r₂ (f x)) ∧
          ∀ x : L₁, (∑ y ∈ orbit r₁ x, downDegree y) =
            ∑ y ∈ orbit r₁ x, downDegree (f y) := by
  intro w δ₁ δ₂ hδ₁ hδ₂ L₁ L₂ _ _ _ _ e₁ e₂ h₁ h₂
  obtain ⟨h1c, h1row, h1deg⟩ := lattice_transport hδ₁ L₁ e₁ h₁
  obtain ⟨h2c, h2row, h2deg⟩ := lattice_transport hδ₂ L₂ e₂ h₂
  set toBV₁ : L₁ ≃ BV w δ₁ := e₁.trans ((dyckEquivRowE w).trans (bvEquivRowE hδ₁).symm)
  set toBV₂ : L₂ ≃ BV w δ₂ := e₂.trans ((dyckEquivRowE w).trans (bvEquivRowE hδ₂).symm)
  set r₁ : Equiv.Perm L₁ := toBV₁.symm.permCongr (bvRow w δ₁)
  set r₂ : Equiv.Perm L₂ := toBV₂.symm.permCongr (bvRow w δ₂)
  obtain ⟨F, hFc, hFs⟩ := bv_equiv_any hδ₁ hδ₂
  let f : L₁ ≃ L₂ := toBV₁.trans (F.trans toBV₂.symm)
  have hf_toBV : ∀ x : L₁, toBV₂ (f x) = F (toBV₁ x) := fun x => by simp [f]
  refine ⟨r₁, r₂, f, h1row, h2row, ?_, ?_⟩
  · intro x
    apply toBV₂.injective
    rw [hf_toBV, h1c, h2c, hf_toBV, hFc]
  · intro x
    calc ∑ y ∈ orbit r₁ x, downDegree y
        = ∑ y ∈ orbit r₁ x, bvDownDegree (toBV₁ y) := Finset.sum_congr rfl fun y _ => h1deg y
      _ = ∑ z ∈ orbit (bvRow w δ₁) (toBV₁ x), bvDownDegree z :=
          orbit_sum_transport toBV₁ h1c x bvDownDegree
      _ = ∑ z ∈ orbit (bvRow w δ₁) (toBV₁ x), bvDownDegree (F z) := hFs (toBV₁ x)
      _ = ∑ y ∈ orbit r₁ x, bvDownDegree (F (toBV₁ y)) :=
          (orbit_sum_transport toBV₁ h1c x (fun z => bvDownDegree (F z))).symm
      _ = ∑ y ∈ orbit r₁ x, downDegree (f y) :=
          Finset.sum_congr rfl fun y _ => by rw [h2deg (f y), hf_toBV y]

end OMA.P_arxiv_2609_12983

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_12983.main :=
  OMA.P_arxiv_2609_12983.main_proof
