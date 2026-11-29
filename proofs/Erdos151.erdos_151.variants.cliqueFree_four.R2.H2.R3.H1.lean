import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3

/-!
The witnesses, base intervals and disjoint-union argument follow @volcase's
Left to Solve note #168829 on Erdős Problem 151 (four-clique-free variant).

The 39- and 46-vertex matrices are Geoffrey Exoo's constructions, published at
https://cs.indstate.edu/ge/RAMSEY/r3.10.39 and
https://cs.indstate.edu/ge/RAMSEY/r3.11.46.
The 52-vertex matrix is distributed under the Apache License, Version 2.0,
in the Google Research Ramsey number bounds dataset at commit
0d94f8c4d92678ce5f7a0eacae725f79174cfb03. Small Ramsey Numbers attributes
the numerical bound R(3,12) ≥ 53 to M. Kolodyazhny.
https://github.com/google-research/google-research/tree/0d94f8c4d92678ce5f7a0eacae725f79174cfb03/ramsey_number_bounds
https://www.apache.org/licenses/LICENSE-2.0
-/

open Finset SimpleGraph

namespace OMA.RamseyQuarter

private def edge (rows : Array ℕ) (v w : ℕ) : Bool := (rows.getD v 0).testBit w

private theorem card_le_length {s : Finset ℕ} {pool : List ℕ}
    (hs : ∀ v ∈ s, v ∈ pool) : s.card ≤ pool.length :=
  (card_le_card (t := pool.toFinset) (fun v hv => List.mem_toFinset.mpr (hs v hv))).trans
    (List.toFinset_card_le _)

/-- Count the parts of a greedy partition into singleton vertices and adjacent pairs. -/
private def cover (rows : Array ℕ) : ℕ → List ℕ → ℕ
  | 0, pool => pool.length
  | _ + 1, [] => 0
  | fuel + 1, v :: pool =>
    1 + cover rows fuel (match pool.find? (edge rows v) with
      | none => pool
      | some w => pool.erase w)

private theorem cover_sound (rows : Array ℕ) (fuel : ℕ) (pool : List ℕ) (s : Finset ℕ)
    (hsub : ∀ v ∈ s, v ∈ pool)
    (hind : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → edge rows v w = false) :
    s.card ≤ cover rows fuel pool := by
  induction fuel generalizing pool s with
  | zero => exact card_le_length hsub
  | succ fuel ih =>
      cases pool with
      | nil => exact card_le_length hsub
      | cons v pool =>
          simp only [cover]
          have remove_one (x : ℕ) : s.card ≤ (s.erase x).card + 1 := by
            by_cases hx : x ∈ s
            · rw [card_erase_of_mem hx]
              omega
            · simp [erase_eq_of_notMem hx]
          have erased_independent (x : ℕ) :
              ∀ u ∈ s.erase x, ∀ w ∈ s.erase x, u ≠ w → edge rows u w = false :=
            fun u hu w hw hne => hind u (mem_of_mem_erase hu) w (mem_of_mem_erase hw) hne
          split
          · have h := ih pool (s.erase v) (fun u hu => by
                have hmem := mem_erase.mp hu
                simpa [hmem.1] using hsub u hmem.2) (erased_independent v)
            have hc := remove_one v
            omega
          · rename_i w hw
            have he : edge rows v w = true := List.find?_some hw
            by_cases hv : v ∈ s
            · have h := ih (pool.erase w) (s.erase v) (fun u hu => by
                  have hmem := mem_erase.mp hu
                  have hu' : u ∈ pool := by simpa [hmem.1] using hsub u hmem.2
                  have hne : u ≠ w := by
                    intro e
                    subst u
                    have := hind v hv w hmem.2 (Ne.symm hmem.1)
                    simp [he] at this
                  exact (List.mem_erase_of_ne hne).mpr hu') (erased_independent v)
              have hc := remove_one v
              omega
            · have h := ih (pool.erase w) (s.erase w) (fun u hu => by
                  have hmem := mem_erase.mp hu
                  have hne : u ≠ v := fun e => hv (e ▸ hmem.2)
                  have hu' : u ∈ pool := by simpa [hne] using hsub u hmem.2
                  exact (List.mem_erase_of_ne hmem.1).mpr hu') (erased_independent w)
              have hc := remove_one w
              omega

/-- Exclude an independent set of the requested size by branching on the first candidate. -/
private def excludes (rows : Array ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, pool, need => decide (pool.length < need)
  | _ + 1, [], need => decide (0 < need)
  | fuel + 1, v :: pool, need =>
    if cover rows (pool.length + 1) (v :: pool) < need then true
    else if need = 0 then false
    else excludes rows fuel (pool.filter fun w => !edge rows v w) (need - 1) &&
      excludes rows fuel pool need

private theorem excludes_sound (rows : Array ℕ) (fuel : ℕ) (pool : List ℕ) (need : ℕ)
    (h : excludes rows fuel pool need = true) (s : Finset ℕ)
    (hsub : ∀ v ∈ s, v ∈ pool)
    (hind : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → edge rows v w = false) : s.card < need := by
  induction fuel generalizing pool need s with
  | zero =>
      have hlen : pool.length < need := of_decide_eq_true h
      exact (card_le_length hsub).trans_lt hlen
  | succ fuel ih =>
      cases pool with
      | nil =>
          have hpos : 0 < need := of_decide_eq_true h
          exact (card_le_length hsub).trans_lt hpos
      | cons v pool =>
          simp only [excludes] at h
          split at h
          · exact (cover_sound rows (pool.length + 1) (v :: pool) s hsub hind).trans_lt ‹_›
          · split at h
            · contradiction
            · obtain ⟨htake, hskip⟩ := Bool.and_eq_true_iff.mp h
              by_cases hv : v ∈ s
              · have hs := ih _ _ htake (s.erase v) (fun w hw => by
                  have hw' := mem_erase.mp hw
                  refine List.mem_filter.mpr ⟨?_, by simp [hind v hv w hw'.2 (Ne.symm hw'.1)]⟩
                  simpa [hw'.1] using hsub w hw'.2)
                  (fun w hw t ht hne => hind w (mem_of_mem_erase hw) t (mem_of_mem_erase ht) hne)
                rw [card_erase_of_mem hv] at hs
                omega
              · exact ih _ _ hskip s (fun w hw => by
                  have hne : w ≠ v := fun e => hv (e ▸ hw)
                  simpa [hne] using hsub w hw) hind

private inductive Search where
  | closed
  | branch (v : Nat) (take skip : Search)

/-- Decode preorder branches from six-bit words. The word 63 ends a branch. -/
private def decodeSearch : Nat → Nat → Search × Nat
  | 0, code => (.closed, code)
  | fuel + 1, code =>
    let tag := code % 64
    let rest := code / 64
    if tag = 63 then (.closed, rest)
    else
      let (take, afterTake) := decodeSearch fuel rest
      let (skip, afterSkip) := decodeSearch fuel afterTake
      (.branch tag take skip, afterSkip)

private def checkSearch (rows : Array Nat) : Search → List Nat → Nat → Bool
  | .closed, pool, need => decide (cover rows pool.length pool < need)
  | .branch v take skip, pool, need =>
    decide (0 < need) &&
      checkSearch rows take ((pool.erase v).filter fun w => !edge rows v w) (need - 1) &&
      checkSearch rows skip (pool.erase v) need
private theorem checkSearch_branch (rows : Array Nat) (v need : Nat) (pool : List Nat)
    (take skip : Search) (hpos : 0 < need)
    (ht : checkSearch rows take ((pool.erase v).filter fun w => !edge rows v w) (need - 1) = true)
    (hs : checkSearch rows skip (pool.erase v) need = true) :
    checkSearch rows (.branch v take skip) pool need = true := by
  simp [checkSearch, hpos, ht, hs]

private theorem checkSearch_sound (rows : Array ℕ) (cert : Search) (pool : List ℕ) (need : ℕ)
    (h : checkSearch rows cert pool need = true) (s : Finset ℕ)
    (hsub : ∀ v ∈ s, v ∈ pool)
    (hind : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → edge rows v w = false) : s.card < need := by
  induction cert generalizing pool need s with
  | closed =>
      have hcover : cover rows pool.length pool < need := of_decide_eq_true h
      exact (cover_sound rows pool.length pool s hsub hind).trans_lt hcover
  | branch v take skip iht ihs =>
      simp only [checkSearch, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hpos, htake⟩, hskip⟩ := h
      by_cases hv : v ∈ s
      · have hs := iht _ _ htake (s.erase v) (fun w hw => by
          obtain ⟨hne, hw'⟩ := mem_erase.mp hw
          exact List.mem_filter.mpr
            ⟨(List.mem_erase_of_ne hne).mpr (hsub w hw'), by simp [hind v hv w hw' hne.symm]⟩)
          (fun w hw t ht hne => hind w (mem_of_mem_erase hw) t (mem_of_mem_erase ht) hne)
        rw [card_erase_of_mem hv] at hs
        omega
      · exact ihs _ _ hskip s (fun w hw => by
          have hne : w ≠ v := fun e => hv (e ▸ hw)
          exact (List.mem_erase_of_ne hne).mpr (hsub w hw)) hind

private def TriangleFree {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v w⦄, G.Adj u v → G.Adj u w → G.Adj v w → False

private theorem cliqueFree_of_triangleFree {V : Type} {G : SimpleGraph V}
    (h : TriangleFree G) : G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := is3Clique_iff.mp hs
  exact h huv huw hvw

private def HasWitness (n bound : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), TriangleFree G ∧
    ∀ s : Finset (Fin n), G.IsIndepSet s → s.card ≤ bound

private theorem independent_comap {V W : Type} {G : SimpleGraph W} (f : V ↪ W)
    {s : Finset V} (hs : (G.comap f).IsIndepSet s) : G.IsIndepSet (s.map f) := by
  intro u hu v hv hne
  change u ∈ s.map f at hu
  change v ∈ s.map f at hv
  obtain ⟨u', hu', rfl⟩ := mem_map.mp hu
  obtain ⟨v', hv', rfl⟩ := mem_map.mp hv
  exact hs hu' hv' (fun e => hne (congrArg f e))

private theorem witness_restrict {n m b : ℕ} (h : HasWitness m b) (hn : n ≤ m) :
    HasWitness n b := by
  obtain ⟨G, hG, hb⟩ := h
  let f := Fin.castLEEmb hn
  refine ⟨G.comap f, ?_, fun s hs => ?_⟩
  · intro u v w huv huw hvw
    exact hG huv huw hvw
  · simpa only [card_map] using hb _ (independent_comap f hs)

private theorem witness_sum {m n a b : ℕ} (hm : HasWitness m a) (hn : HasWitness n b) :
    HasWitness (m + n) (a + b) := by
  obtain ⟨G, hG, ha⟩ := hm
  obtain ⟨H, hH, hb⟩ := hn
  let e : Fin (m + n) ↪ Fin m ⊕ Fin n := finSumFinEquiv.symm.toEmbedding
  have ht : TriangleFree (G ⊕g H) := by
    rintro (u | u) (v | v) (w | w) huv huw hvw
    all_goals first | exact hG huv huw hvw | exact hH huv huw hvw | contradiction
  refine ⟨(G ⊕g H).comap e, ?_, fun s hs => ?_⟩
  · intro u v w huv huw hvw
    exact ht huv huw hvw
  · let t := s.map e
    have hi : (G ⊕g H).IsIndepSet t := independent_comap e hs
    have hl : G.IsIndepSet t.toLeft := by
      intro u hu v hv hne
      exact hi (mem_toLeft.mp hu) (mem_toLeft.mp hv) (fun he => hne (Sum.inl.inj he))
    have hr : H.IsIndepSet t.toRight := by
      intro u hu v hv hne
      exact hi (mem_toRight.mp hu) (mem_toRight.mp hv) (fun he => hne (Sum.inr.inj he))
    calc
      s.card = t.card := (card_map e).symm
      _ = t.toLeft.card + t.toRight.card := card_toLeft_add_card_toRight.symm
      _ ≤ a + b := Nat.add_le_add (ha _ hl) (hb _ hr)

private theorem H_le_of_witness {n b : ℕ} (hw : HasWitness n b) : Erdos151.H n ≤ b := by
  obtain ⟨G, ht, hb⟩ := hw
  unfold Erdos151.H
  apply csSup_le
  · refine ⟨0, ?_⟩
    intro F _
    exact ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩
  · intro k hk
    obtain ⟨s, hs⟩ := hk G (cliqueFree_of_triangleFree ht)
    exact hs.card_eq ▸ hb s hs.isIndepSet

private def symmetric (rows : Array ℕ) (n : ℕ) : Bool :=
  (List.range n).all fun v => !(edge rows v v) &&
    (List.range n).all fun w => edge rows v w == edge rows w v

private def noTriangle (rows : Array ℕ) (n : ℕ) : Bool :=
  (List.range n).all fun v => (List.range n).all fun w =>
    !(edge rows v w) || ((rows.getD v 0 &&& rows.getD w 0) == 0)

private theorem checked_witness (rows : Array ℕ) (n bound : ℕ)
    (hsym : symmetric rows n = true) (htri : noTriangle rows n = true)
    (hbound : ∀ t : Finset ℕ, (∀ v ∈ t, v ∈ List.range n) →
      (∀ v ∈ t, ∀ w ∈ t, v ≠ w → edge rows v w = false) → t.card < bound + 1) :
    HasWitness n bound := by
  have rowSym (v : Fin n) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hsym v.val (List.mem_range.mpr v.isLt))
  let G : SimpleGraph (Fin n) :=
    { Adj := fun v w => edge rows v.val w.val = true
      symm := ⟨fun v w hvw => by
        have eq := beq_iff_eq.mp (List.all_eq_true.mp (rowSym v).2 w.val (List.mem_range.mpr w.isLt))
        exact eq ▸ hvw⟩
      loopless := ⟨fun v hv => by simpa [hv] using (rowSym v).1⟩ }
  refine ⟨G, ?_, ?_⟩
  · intro v w t hvw hvt hwt
    change edge rows v.val w.val = true at hvw
    change edge rows v.val t.val = true at hvt
    change edge rows w.val t.val = true at hwt
    have h := List.all_eq_true.mp (List.all_eq_true.mp htri v.val
      (List.mem_range.mpr v.isLt)) w.val (List.mem_range.mpr w.isLt)
    simp only [hvw, Bool.not_true, Bool.false_or, beq_iff_eq] at h
    have hbit := congrArg (fun z : ℕ => z.testBit t.val) h
    rw [Nat.testBit_and, Nat.zero_testBit] at hbit
    change (edge rows v.val t.val && edge rows w.val t.val) = false at hbit
    simp [hvt, hwt] at hbit
  · intro s hs
    let t := s.map Fin.valEmbedding
    have hsub : ∀ v ∈ t, v ∈ List.range n := by
      intro v hv
      obtain ⟨u, _, rfl⟩ := mem_map.mp hv
      exact List.mem_range.mpr u.isLt
    have ht : ∀ v ∈ t, ∀ w ∈ t, v ≠ w → edge rows v w = false := by
      intro v hv w hw hne
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hw
      exact Bool.eq_false_iff.mpr (hs hu hz (fun he => hne (congrArg Fin.val he)))
    have hcard := hbound t hsub ht
    change (s.map Fin.valEmbedding).card < bound + 1 at hcard
    simpa only [card_map, Nat.lt_succ_iff] using hcard

private theorem one : HasWitness 1 1 := by
  refine ⟨⊥, ?_, fun s _ => ?_⟩
  · intro u v w huv
    exact huv.elim
  · simpa using s.card_le_univ

private theorem witnesses_all (w39 : HasWitness 39 9) (w46 : HasWitness 46 10)
    (w52 : HasWitness 52 11) (w4 : HasWitness 4 2) (w8 : HasWitness 8 3)
    (w13 : HasWitness 13 4) (w35 : HasWitness 35 8) :
    ∀ n : ℕ, 10 ≤ Erdos151.H n → 4 * Erdos151.H n ≤ n := by
  have w32 : HasWitness 32 8 := witness_restrict w35 (by decide)
  have hlarge : ∀ n : ℕ, 40 ≤ n → HasWitness n (n / 4) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have weaken {a b : ℕ} (w : HasWitness n a) (h : a ≤ b) : HasWitness n b := by
        obtain ⟨G, ht, hb⟩ := w
        exact ⟨G, ht, fun s hs => (hb s hs).trans h⟩
      by_cases h46 : n ≤ 46
      · exact weaken (witness_restrict w46 h46) (by omega)
      by_cases h52 : n ≤ 52
      · exact weaken (witness_restrict w52 h52) (by omega)
      by_cases h56 : n ≤ 56
      · exact weaken (witness_restrict (witness_sum w52 w4) h56) (by omega)
      by_cases h60 : n ≤ 60
      · exact weaken (witness_restrict (witness_sum w52 w8) h60) (by omega)
      by_cases h65 : n ≤ 65
      · exact weaken (witness_restrict (witness_sum w52 w13) h65) (by omega)
      by_cases h70 : n ≤ 70
      · exact weaken (witness_restrict (witness_sum w35 w35) h70) (by omega)
      by_cases h71 : n ≤ 71
      · exact weaken (witness_restrict (witness_sum (witness_sum w35 w35) one) h71) (by omega)
      have w := witness_sum (ih (n - 32) (by omega) (by omega)) w32
      rwa [show n - 32 + 32 = n by omega, show (n - 32) / 4 + 8 = n / 4 by omega] at w
  intro n hn
  have h40 : 40 ≤ n := by
    by_contra! h
    have := H_le_of_witness (witness_restrict w39 (show n ≤ 39 by omega))
    omega
  have := H_le_of_witness (hlarge n h40)
  omega

private def rows4 : Array ℕ := #[2, 5, 10, 4]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem witness4 : HasWitness 4 2 :=
  checked_witness rows4 4 2 (by decide +kernel) (by decide +kernel)
    (excludes_sound rows4 4 (List.range 4) 3 (by decide +kernel))

private def rows8 : Array ℕ := #[146, 37, 74, 148, 41, 82, 164, 73]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem witness8 : HasWitness 8 3 :=
  checked_witness rows8 8 3 (by decide +kernel) (by decide +kernel)
    (excludes_sound rows8 8 (List.range 8) 4 (by decide +kernel))

private def rows13 : Array ℕ := #[4386, 581, 1162, 2324, 4648, 1105, 2210, 4420, 649, 1298, 2596, 5192, 2193]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem witness13 : HasWitness 13 4 :=
  checked_witness rows13 13 4 (by decide +kernel) (by decide +kernel)
    (excludes_sound rows13 13 (List.range 13) 5 (by decide +kernel))

private def rows35 : Array ℕ := #[17465673858, 571609349, 1143218698, 2286437396, 4572874792, 9145749584, 18291499168,
  2223259969, 4446519938, 8893039876, 17786079752, 1212421137, 2424842274, 4849684548,
  9699369096, 19398738192, 4437738017, 8875476034, 17750952068, 1142165769, 2284331538,
  4568663076, 9137326152, 18274652304, 2189566241, 4379132482, 8758264964, 17516529928,
  673321489, 1346642978, 2693285956, 5386571912, 10773143824, 21546287648, 8732836929]

private def guide35tt : Search := (decodeSearch 52 0x3ffd1fcefff448fff45ffff7ff205fff23f7d6fff87f184).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide35ttValid : checkSearch rows35 guide35tt [4, 5, 6, 8, 10, 12, 14, 15, 17, 20, 22, 23, 25, 27, 29, 31, 32, 33] 7 = true :=
  by decide +kernel

private def guide35ts : Search := (decodeSearch 52 0x3ffd2fff48cfff309fff33f4bffdd243fff33ffcc27f48ffff23f0ff3c6fff4bf194fff3ff33ffcf1bffc650afff6ff7ff6bffdf245fff7bffde6ff17ffc52a0fff6bffda33f27f83ffcafd9516fff5bffd653ffd623ffc817ffc8fff206fff20c2bffc6fca10e).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide35tsValid : checkSearch rows35 guide35ts [3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33] 8 = true :=
  by decide +kernel

private def guide35t : Search := .branch 2 guide35tt guide35ts

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide35tValid : checkSearch rows35 guide35t [2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33] 8 = true :=
  checkSearch_branch rows35 2 8 [2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33] guide35tt guide35ts (by decide)
    guide35ttValid guide35tsValid

private def guide35st : Search := (decodeSearch 52 0x3ffdbfff6d9fd0fff43ffd02bf6ceffffd038cfe2fff6ff89ffff33ffcc67f6ff7d6fff3bf33f5bffd67d1fff8bffe233f5bffcc448fff2bffca1fffc76fffdb3fffca205fff8bffe27fffca3bffc747ffcafe123ffc8184).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide35stValid : checkSearch rows35 guide35st [4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 27, 28, 29, 31, 32, 33, 34] 8 = true :=
  by decide +kernel

private def guide35sst : Search := (decodeSearch 52 0x3ffd0fff40cfff321fff27f598fff87ffe17c1fff33f75afff87ffe1312fff4bffd2fdb33ffcc44efff4bf33f38afff77ffcc87f4bffd23bffce288fff27f6bffe133f2bffca206).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide35sstValid : checkSearch rows35 guide35sst [1, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34] 8 = true :=
  by decide +kernel

private def guide35ssst : Search := (decodeSearch 52 0x3ffd2fff48efff7dcfdafff703fff3bf4bf0d0fff43ffd0394fff53f43ffd038cfff7ff53f43ffd030afff3bf33ffcc288).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide35ssstValid : checkSearch rows35 guide35ssst [1, 3, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 23, 24, 26, 27, 28, 29, 31, 32, 33] 8 = true :=
  by decide +kernel

private def guide35ssss : Search := (decodeSearch 52 0x3ffe2fc3fff8bf0c1fe1fe0fff85efff7dcfff75afff73f6ff698fff6bf67f616fff63f5ff87f594fff57f87ffdc7ff5bf512fff77f6bffdafd85bf53f490fff6ff63ffd8fd653f4bffd240efff67f5bffd6fd44bffd243f87ffd2fff49038cfff87f67f5fffd9fd753ffd4fd243ffd07fffd03bffd0fff40e30afff53ffd447f7bf17f4bffd2fd15bffd0fd23bffd2fff48e33ffd7fcefff38c288).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide35ssssValid : checkSearch rows35 guide35ssss [1, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] 9 = true :=
  by decide +kernel

private def guide35sss : Search := .branch 6 guide35ssst guide35ssss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide35sssValid : checkSearch rows35 guide35sss [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] 9 = true :=
  checkSearch_branch rows35 6 9 [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] guide35ssst guide35ssss (by decide)
    guide35ssstValid guide35ssssValid

private def guide35ss : Search := .branch 4 guide35sst guide35sss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide35ssValid : checkSearch rows35 guide35ss [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] 9 = true :=
  checkSearch_branch rows35 4 9 [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] guide35sst guide35sss (by decide)
    guide35sstValid guide35sssValid

private def guide35s : Search := .branch 2 guide35st guide35ss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide35sValid : checkSearch rows35 guide35s [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] 9 = true :=
  checkSearch_branch rows35 2 9 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] guide35st guide35ss (by decide)
    guide35stValid guide35ssValid

private def guide35 : Search := .branch 0 guide35t guide35s

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide35Valid : checkSearch rows35 guide35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] 9 = true :=
  checkSearch_branch rows35 0 9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] guide35t guide35s (by decide)
    guide35tValid guide35sValid

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem witness35 : HasWitness 35 8 :=
  checked_witness rows35 35 8 (by decide +kernel) (by decide +kernel)
    (checkSearch_sound rows35 guide35 (List.range 35) 9 guide35Valid)

private def rows39 : Array ℕ := #[8665465938, 17330931845, 138782314762, 2686722580, 347926446121, 17718973008, 69831237793,
  2223522114, 279323903620, 146298439976, 71408568577, 4336948738, 283551803428, 154754240584,
  1344545936, 17450993921, 70334452226, 2189762596, 279257432136, 8725496976, 279259390468,
  77448921128, 429775717440, 70351194241, 139629695234, 9210824784, 154787909761, 35771654402,
  71542292996, 38965150760, 294347948100, 5654054024, 148714555664, 55870755329, 78454497314,
  490297360384, 51818595408, 38742794756, 35438989584]

private def guide39tt : Search := (decodeSearch 52 0x3ffd2fff48ffe1fddfff41bfff4bf6cbfff27f77f6ff87f3c7fff27f8fffc9696).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide39ttValid : checkSearch rows39 guide39tt [6, 7, 9, 10, 11, 13, 15, 16, 18, 21, 22, 23, 24, 26, 27, 29, 31, 33, 34, 35] 8 = true :=
  by decide +kernel

private def guide39tst : Search := (decodeSearch 52 0x3ffcbfddfff77f2dbfff74ffff3cafff5ff2a1).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide39tstValid : checkSearch rows39 guide39tst [9, 10, 11, 14, 15, 16, 19, 21, 23, 24, 26, 27, 29, 31, 32, 33, 34, 35, 38] 8 = true :=
  by decide +kernel

private def guide39tss : Search := (decodeSearch 52 0x3ffd0fff40bfff43ffd02dbfc9fff43ffd02fffcb8ff247fff2fffcb1e2fff5bf37ffe21ddfff77f41afff27f77ffc9fdd1ff655fff57ffdb43f152fff1fffc777f48ffff37f17f3fffc56fffdbfcffc5497fff1ff4bffc7fd243ffd25e1fff6fffdb4bffd23fffd217ffc56bffc7fd284a).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide39tssValid : checkSearch rows39 guide39tss [0, 5, 7, 9, 10, 11, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 36, 38] 9 = true :=
  by decide +kernel

private def guide39ts : Search := .branch 6 guide39tst guide39tss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide39tsValid : checkSearch rows39 guide39ts [0, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 36, 38] 9 = true :=
  checkSearch_branch rows39 6 9 [0, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 36, 38] guide39tst guide39tss (by decide)
    guide39tstValid guide39tssValid

private def guide39t : Search := .branch 4 guide39tt guide39ts

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide39tValid : checkSearch rows39 guide39t [0, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 36, 38] 9 = true :=
  checkSearch_branch rows39 4 9 [0, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 36, 38] guide39tt guide39ts (by decide)
    guide39ttValid guide39tsValid

private def guide39st : Search := (decodeSearch 52 0x3ffdefff79dfff77f44ffff75afff7bf68bfff5ff3ff28dfff77ffdd1bf47ffddfd1889fff3ff37f247fff47f33ffd127ffcdfccfc91d6fff2bf47f27f1ff5bffd6fff591fc62dbfff27f57f2bf73ffc91bffc9fdd8bffc9fc6fe2fca6d8ffffca6ff1fffc737f6bffc6fe1fdb610).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide39stValid : checkSearch rows39 guide39st [1, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37] 9 = true :=
  by decide +kernel

private def guide39sst : Search := (decodeSearch 52 0x3ffc3fd1fff7c1fe1fff054fff54cfff87f53f30afff3bffce320fff53f31dfff77f47ffd1fc333f2bf81bfff2bf87ffca6fffd3fd5758fff83f8ff7ff6bffda77f60ffff77ffdd3ff63ffcc2bffdf6c9).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide39sstValid : checkSearch rows39 guide39sst [1, 3, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 38] 9 = true :=
  by decide +kernel

private def guide39ssst : Search := (decodeSearch 52 0x3ffcdfff363fff37ffcd8c0fdffd9fff03f7ff655fff77f54cfff33f67ffccfd957f987fff1fffc767f7e2fff8bf67f7dbfff03f57f6ff892fff33f8bf4bffd26ff68afff2bffca8bf4bf6d7).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide39ssstValid : checkSearch rows39 guide39ssst [0, 1, 7, 10, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 38] 9 = true :=
  by decide +kernel

private def guide39ssss : Search := (decodeSearch 52 0x3ffe1fff85efcbfff87f2c7fff2ff203fff2ff03f211fff17f0ff441fff0fffc303f47ffc3fd12fffcb1e3fff2ff753fff03ffc07ff67ffddfd14fffddfd1066fff9bf67f8ff1fffc7fe34a2fff17f07f9bffc1fe685cfff1ff9bf73f6fffc7fdb8a0fff03ffc07bffc0fff01e77f4fffc7fcf8ff8bf718fff0fffc36ff1ff9bffd2fc787f4fffc7fdbfe163ffc7fdb810fff2ff4bffcbfd243ffd023ffcb9bf87f7fffe607ffc7fe6fc177ffd83cdfff2fffcdfff34177ffcd23f7fffc1fe1fc873ffdf41afff17f07ffc5fc14bf9bffd287ffd2fff0cc6fffd2fff0ccfff0e33fffccfff31bfcf83ffcf6bffd2fcf357fff33ffcc1fffcc83ffcbfff2c7fe07bffe607ffe6fc177ffe6fe0fc147ffcbfdefd1fdd6bffcdfdefdafdd615fff8bf6fffdb47ffd1fc19bffdbfd187ffe043ffc1fd1fe6fff49057ffc5fe1fcffdefd563ffc1fdefcffe1fff3d837ffd5fd068a).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide39ssssValid : checkSearch rows39 guide39ssss [0, 1, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] 10 = true :=
  by decide +kernel

private def guide39sss : Search := .branch 9 guide39ssst guide39ssss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide39sssValid : checkSearch rows39 guide39sss [0, 1, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] 10 = true :=
  checkSearch_branch rows39 9 10 [0, 1, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] guide39ssst guide39ssss (by decide)
    guide39ssstValid guide39ssssValid

private def guide39ss : Search := .branch 6 guide39sst guide39sss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide39ssValid : checkSearch rows39 guide39ss [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] 10 = true :=
  checkSearch_branch rows39 6 10 [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] guide39sst guide39sss (by decide)
    guide39sstValid guide39sssValid

private def guide39s : Search := .branch 4 guide39st guide39ss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide39sValid : checkSearch rows39 guide39s [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] 10 = true :=
  checkSearch_branch rows39 4 10 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] guide39st guide39ss (by decide)
    guide39stValid guide39ssValid

private def guide39 : Search := .branch 2 guide39t guide39s

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide39Valid : checkSearch rows39 guide39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] 10 = true :=
  checkSearch_branch rows39 2 10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] guide39t guide39s (by decide)
    guide39tValid guide39sValid

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem witness39 : HasWitness 39 9 :=
  checked_witness rows39 39 9 (by decide +kernel) (by decide +kernel)
    (checkSearch_sound rows39 guide39 (List.range 39) 10 guide39Valid)

private def rows46 : Array ℕ := #[11683385853442, 275457048785, 6608915021848, 601295461540, 10449924002822, 2336533725960,
  24192494355458, 45093264424970, 4975753728032, 17592465502241, 35193129861209, 3588722130952,
  2406256493336, 13489569792512, 1409026101349, 8796519137544, 9931307615266, 121333909680,
  53957741289474, 1546259530564, 21990304059393, 1475388408320, 101470208032, 48395825728002,
  35880727257152, 18764796003590, 9346691629088, 2886226453632, 85966572176, 23125265743874,
  4832047173, 35356177082692, 4433520101520, 34383072644, 2336745464072, 2214593249288,
  13744204025856, 22009711431713, 52776560781314, 17661123625241, 573393040, 35236045920357,
  210999714116, 17660981125265, 9758737433152, 2476074075264]

private def guide46tt : Search := (decodeSearch 52 0x3ffedfffb5cfff70dfffb7f363fff615fff63f984fff37f57ffe611dfff8d2fff63f77f48bfff1bf9bf4bffe6747).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46ttValid : checkSearch rows46 guide46tt [2, 3, 4, 6, 7, 11, 13, 16, 17, 18, 21, 22, 23, 24, 26, 27, 28, 29, 32, 35, 36, 38, 40, 44, 45] 9 = true :=
  by decide +kernel

private def guide46tst : Search := (decodeSearch 52 0x3ffe3fff8dbfff1ffb3ffc78d5fff6fffc7542fff3ff1eafff6fffc7a9afff17f57ffc5fd5098ffffc71bffc70bffc2616fff1bffc65bffd6092).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46tstValid : checkSearch rows46 guide46tst [2, 4, 5, 6, 7, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 26, 27, 29, 34, 35, 36, 42, 44, 45] 9 = true :=
  by decide +kernel

private def guide46tsst : Search := (decodeSearch 52 0x3ffd6fff584fff587fff1c6fff1ff13ffc7fc4185ffffc71bf123fff8ff1a2fff1fffc717f882).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46tsstValid : checkSearch rows46 guide46tsst [2, 3, 4, 5, 6, 7, 12, 16, 17, 19, 21, 22, 23, 24, 25, 27, 28, 29, 31, 34, 35, 38, 42] 9 = true :=
  by decide +kernel

private def guide46tsss : Search := (decodeSearch 52 0x3ffc6fff185fddfff17f757fffb3f5c4fff13ffc45d3fff13ffc46bfa0dfffb7f77f37ffcd4c3fff1bffc65ff37ffc6fedfcd0d9fffb7f77f37ffcd67ffcd4d1fff6bfa3ffd347ffe6fe80eafff37ffcd0fffcdfff34367ffc31bffc39bffc3fff0e6a9cfff93f5fffe4fd74fffd373ffd3fff4e4fff4d717ffc5118fff17f77ffc5fdd5fffc5fdd37ffe6fff35d47ffe673ffc5fdc602fff3ff1bf13f5fffc673f37f663fff37ffcd17ffcdfff34513ffcdfff34477f7fffcd67f63ffd84fffd3a87fff43ffd01bffd0fd7fc60fffd0fc337f67ffd9fd7fc6fcd13ffc6fc4feafd91d6fffabffea17f8fffe3fc563ffff146fdd1fffc5fff158fff1bffc617f747095).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46tsssValid : checkSearch rows46 guide46tsss [2, 3, 4, 5, 6, 7, 12, 13, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 40, 42, 44, 45] 10 = true :=
  by decide +kernel

private def guide46tss : Search := .branch 18 guide46tsst guide46tsss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46tssValid : checkSearch rows46 guide46tss [2, 3, 4, 5, 6, 7, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 40, 42, 44, 45] 10 = true :=
  checkSearch_branch rows46 18 10 [2, 3, 4, 5, 6, 7, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 40, 42, 44, 45] guide46tsst guide46tsss (by decide)
    guide46tsstValid guide46tsssValid

private def guide46ts : Search := .branch 11 guide46tst guide46tss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46tsValid : checkSearch rows46 guide46ts [2, 3, 4, 5, 6, 7, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 40, 42, 44, 45] 10 = true :=
  checkSearch_branch rows46 11 10 [2, 3, 4, 5, 6, 7, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 40, 42, 44, 45] guide46tst guide46tss (by decide)
    guide46tstValid guide46tssValid

private def guide46t : Search := .branch 8 guide46tt guide46ts

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46tValid : checkSearch rows46 guide46t [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 40, 42, 44, 45] 10 = true :=
  checkSearch_branch rows46 8 10 [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 40, 42, 44, 45] guide46tt guide46ts (by decide)
    guide46ttValid guide46tsValid

private def guide46stt : Search := (decodeSearch 52 0x3ffddfc7fff77f1e2fff77ffdd37ffcd1ccfff77ffdd32dfff1ff8bfb5afff68bfff77ffdd2bf6bf2ff1c9fff1fffc737ffc7fe633ffcc5d0fff2fffcb17ffcb301fff2ff5ff1ff42c).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46sttValid : checkSearch rows46 guide46stt [1, 5, 6, 7, 9, 10, 11, 12, 13, 16, 20, 23, 26, 29, 32, 34, 35, 36, 37, 38, 39, 40, 44, 45] 9 = true :=
  by decide +kernel

private def guide46stst : Search := (decodeSearch 52 0x3ffcdfcafd7fff37f2bf5d5fff57ffd537ffd52bffd55c5fff37f2bf17f5e4fff37f2bffcdfca93ffcdfca14bffffd7910fff2fffcb2bf422fff17ffd0887).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46ststValid : checkSearch rows46 guide46stst [1, 5, 7, 8, 10, 11, 12, 13, 16, 17, 21, 22, 23, 24, 26, 27, 28, 32, 34, 35, 36, 40, 45] 9 = true :=
  by decide +kernel

private def guide46stss : Search := (decodeSearch 52 0x3ffedfffb63fffb56fff47ffd1295fffb7ffed77f54cfff47f312fff77ffdd37ffddb7f57f485fff77ffdd23f57f4bffd247ffd5fd259bfff47f83ffe033ffe0fff5546fffd5fff55b141fff53f17ffd4fc507ffc5fff157818fff37f2bffcdfca33ffcdfca17ffccfc507ffd6fff1416fffc560bfff8ff5bffd14bffe3fd62bf2fffd1fff45bfff6cb07ffd1fff452fcb609fff2ff77ffcbfdd2bffca17ffddfff74afc59bffcb63ffddfc5fd85e4fff77ffdd33f2fffddfff74cfcb2bffcbfff2cafff2fffcb28c07ffcb63ffd84a2fff5bf47ffd6fd1b7ffd6fd11bffc68bffc633ffd8fcafe2fc6fcc2fffd6fd1fff5bf446fccfcb37ffd6fd1fff5bf458fcc5daffffd623ffc857f6fffc8fdb4bffc8fdbfda2fffd6fe7fd2fcb27ffd793ffcbfd563ffd2890fff43ffd027ffc9fff25093ffc96bffd4fd2fff53f48bfd0fd563ffdafd833ffd8fd0fccfda8bffd5fcbfff57f2d8fff2ff1a4fcd147).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46stssValid : checkSearch rows46 guide46stss [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 32, 34, 35, 36, 37, 38, 39, 40, 43, 45] 10 = true :=
  by decide +kernel

private def guide46sts : Search := .branch 44 guide46stst guide46stss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46stsValid : checkSearch rows46 guide46sts [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 32, 34, 35, 36, 37, 38, 39, 40, 43, 44, 45] 10 = true :=
  checkSearch_branch rows46 44 10 [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 32, 34, 35, 36, 37, 38, 39, 40, 43, 44, 45] guide46stst guide46stss (by decide)
    guide46ststValid guide46stssValid

private def guide46st : Search := .branch 15 guide46stt guide46sts

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46stValid : checkSearch rows46 guide46st [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 32, 34, 35, 36, 37, 38, 39, 40, 43, 44, 45] 10 = true :=
  checkSearch_branch rows46 15 10 [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 32, 34, 35, 36, 37, 38, 39, 40, 43, 44, 45] guide46stt guide46sts (by decide)
    guide46sttValid guide46stsValid

private def guide46sstt : Search := (decodeSearch 52 0x3ffe4fe3fddfff8c6fff195fcbfff3ff8ff2d9fff1bf93fb07fff844).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46ssttValid : checkSearch rows46 guide46sstt [1, 4, 6, 7, 10, 11, 12, 15, 19, 20, 21, 23, 25, 28, 29, 32, 33, 35, 36, 39, 40, 44, 45] 9 = true :=
  by decide +kernel

private def guide46ssts : Search := (decodeSearch 52 0x3ffccfddfc6fff33f1bf766fff33f1a1fff1bf9bf844fff33f11ffff33ffcc2fffcc8fffc418ffff4ff2ff77ffe333ffcc57ffc4fff115187fff3fffcf33f1fffcffc71bffc613ffc48fffdefff184557fff4fffd333ffd3fff4cc1fffc777ffe35fffccfc7fdd57ffd3fff4ccfdd3fffccfddfff33f74f2cafff4fffd333ffcc57ffcc2fffd3fff4ccfff30bfff3151fffd3fcbfd513ffd5fd3fccfff57f4c45d8fff3fffcf2bf7ff73f5fffd786cfff33ffcc87fb7fb3ffedfd43fffd85fffd71a8fff4ff87ffd36fffdb77f2ffb7ffcbfff2c71a4fff8fffd363ffe3fff4d853ffd3fff4d42bffe3fff8d43fffe7fff63f294fff50f2fffcffcafdffe193ffe7fff63f294541fff9bffe63fffcffff3c12bffe6fff04a93ffcab3ffe463ffecffffd33185fffcffe4fd71a0).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46sstsValid : checkSearch rows46 guide46ssts [1, 4, 6, 7, 10, 11, 12, 15, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 42, 43, 44, 45] 10 = true :=
  by decide +kernel

private def guide46sst : Search := .branch 13 guide46sstt guide46ssts

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46sstValid : checkSearch rows46 guide46sst [1, 4, 6, 7, 10, 11, 12, 13, 15, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 42, 43, 44, 45] 10 = true :=
  checkSearch_branch rows46 13 10 [1, 4, 6, 7, 10, 11, 12, 13, 15, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 42, 43, 44, 45] guide46sstt guide46ssts (by decide)
    guide46ssttValid guide46sstsValid

private def guide46ssst : Search := (decodeSearch 52 0x3ffcdfff34cfdbfff0ff6d6fff33f6d5fff0ff5bffc357f6d0fff5fffd75bffd757ffd637ffdb408fff6ff43ffd7fd0312fff43ffd023f5bffd4489fff33fa3ffccfe85fffd723ffccfc837f263fff5ff37ffcd844fff37ffcd13f8fffe331afff43ffd0fff40837ffcd33f68bfffa3ffe85fffe837f8fffd0fff40d2e4fff8fffe393f43f2fffe3fcb6bffda13ffc44a2fff6bffda5fffda37ffcd13ffcd8fffcd67ffcdfff359fe333ffdafcc2cffff37ffcd23ffc9fe26bffcd5bffd0fff40857ffcffe2fda307).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46ssstValid : checkSearch rows46 guide46ssst [3, 4, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 45] 10 = true :=
  by decide +kernel

private def guide46ssss : Search := (decodeSearch 52 0x3ffd4fffabffeaa53fff4d1fff53ffea4fffd344afffabffea2bf466fff53ffd42bffd4b5cfff47ffd12bffd19bf708fff73ffc9fed47ffd19a7fff2bf93ffd1fff466fff47ffd138a6a5fff6ff4fffdbfedfd393ffd3fe42bf23ffca89dfff27ffc9b7ffc98bf9bf77ffdd23f9ff950fff87ffe147ffc877ffff63f2914fffc8fecfd8fff61343ffdefd3fff4d09d7fff73ffdc2bf9bf97f9fffe5fe743ffd0fe75d6fff97ffd8fff60efc353ffd1fff44e23ffc8fc377ffc8fd4fdd6fffc8fc3fd8fd65fffd1fff443fddfff47f75bfff63f47f0d74fffc8fddfe7fe5fd7fd343ffddfd0892fff27ffc9a7f9bf53f77ffd0fdd4bffdafff42dfec23ffd4fff508fff21dfff2125fffd0fff417fd297ffe5fd7584fff9ff43ffe7fd0b7f47ffd0fc497ffd1fff46dfe573ffdbfff6d0fff6ffb445bffd3fff4d1fff4d0fff4fffd3404fff1165d9fff77f6ff53ffd3fdb43ffd1fd023ffd0fd3fea13ffc8fd4fff204fff21063ffd6fff4d0fff47f408fff43f4c4fff47f4185fffd1fff44efff47ffd1398fff63f47ffd8fd1393fea2bffd8fd4fff47ffd1b48fff23f51b07ffc8fff210fff204fff117fff23f5cab15fff07ffc1abffc16fffeafdb57ffc9fff26ab7ffc1fed8bffc8fff22dfe56bffc8fedfd4fe5fd513ffd5fff54afe2fc4b3ffc4fff12593ffd4fc4fd5fd2fe75fffdbfd4fff6ff509fc4fff122fd7663fffb7fabfb3ffea4fffc9fe7fe6fe543ffc9fe6fd4fff42513ffedfd3fca77ffddfdafd3fff4d0fff43f4c4fff43f12c5fffd0fff426fe5fff4fffd341767ffeafc4fecfd7fd98cffff47f3bffce0fffcab3ffce23ffca6bffd3fff4cffc8fe743ffff23f0d7fecfd057ffd5fff56dfcefe7fd05bffd3fd4fc8fd5fd613ffd0fcefc4fd6fcf67ffcffc4fd98cdfff9fffe78fffe75bffca4fffd35ff43ffe6fff4d7fe33fffd6fe3fd7fcf67ffcffd3fd0fd937ffd7fcffcdfff3ff34a77ffe7fd9fcdfd7fff610fff37f5ff29d57ffd7fff5d6fff63f5fffd8fd757f58afff2bf5e3fff8e248cfff53ffd407ffd463ffc1fd84fffd4fd32bffd4fd313ffc1fc497ffedfc423ffc4fe5fff24afc877ffd6fe5fff258fc843ffe5fcafddfff77f293fff23f95093ffc4fff29dfd03fffc8fff20afff40fb3ffc8fff210fcffff5bf20afff4256bffd0fe7fff29dfff053fff59937ffff63f4c1fecfcafddfcffcdfff3fffcf2bf35a30bfff43ffd02ff2bffcbfff2ca97ffcb93ffd0fff40b63ffd3fff4d0fff4fffd3424fff4fffd348afd85fffc4fe4fd8fff13f93f6178fffff2fffcb2a5fe3fff7ff63f4176bffcbfe3fdafff2ff8d8fff63ffd83bffd82cafff2975bffc4fd8fff13f617fff13ffc45d3fff5d0fff2fffcb29d57ffd4fd2fff53f48efff53f48bfff2d5fff2fffcb550fff57f2dd23ffd7fe3fff5fffd7416fff5ff8d5fff2fffcb408b3ffcbfff2e4fff2cafff2fffcb288fff2ff2bf22cfff663fff2fffcb9ff8ff296fff2ff2bf8da37ffcbfe3fff2d8fd5fff56cfff2bfb16ffffcf2dafcd307).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46ssssValid : checkSearch rows46 guide46ssss [1, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] 11 = true :=
  by decide +kernel

private def guide46sss : Search := .branch 6 guide46ssst guide46ssss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46sssValid : checkSearch rows46 guide46sss [1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] 11 = true :=
  checkSearch_branch rows46 6 11 [1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] guide46ssst guide46ssss (by decide)
    guide46ssstValid guide46ssssValid

private def guide46ss : Search := .branch 5 guide46sst guide46sss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46ssValid : checkSearch rows46 guide46ss [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] 11 = true :=
  checkSearch_branch rows46 5 11 [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] guide46sst guide46sss (by decide)
    guide46sstValid guide46sssValid

private def guide46s : Search := .branch 2 guide46st guide46ss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46sValid : checkSearch rows46 guide46s [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] 11 = true :=
  checkSearch_branch rows46 2 11 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] guide46st guide46ss (by decide)
    guide46stValid guide46ssValid

private def guide46 : Search := .branch 0 guide46t guide46s

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide46Valid : checkSearch rows46 guide46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] 11 = true :=
  checkSearch_branch rows46 0 11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] guide46t guide46s (by decide)
    guide46tValid guide46sValid

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem witness46 : HasWitness 46 10 :=
  checked_witness rows46 46 10 (by decide +kernel) (by decide +kernel)
    (checkSearch_sound rows46 guide46 (List.range 46) 11 guide46Valid)

private def rows52 : Array ℕ := #[44017215603840, 90164472848640, 4400659583488, 290293904098304, 582788038264832,
  1161177761715200, 2322356060299264, 145510543392769, 612571054082, 400508388356,
  148030347018793, 2328164340858896, 152729039667236, 6409199550530, 1128889273417740,
  658951196639496, 51267212673536, 384004989665312, 767460223486272, 1254544981889544,
  2509227402731776, 2854343191581186, 3141304720557190, 1990667412703237, 2990783296831502,
  3729685175607317, 2815033772425251, 1407941820317783, 1214995247464588, 175990923985232,
  2322306005476024, 141012368949621, 1649302045418, 291370667345360, 582741296950184,
  285873308455761, 290271623441056, 580543247899712, 1161086493702784, 2322172995532032,
  140750646585344, 17189688338, 34362600580, 1125977221959689, 2251954710282258, 275439747105,
  551133284418, 1408477097628800, 140849337991176, 154717683728, 149808904421408, 18143140382784]

private def guide52tt : Search := (decodeSearch 52 0x3ffe7fddff2fd1fe1fff853fffae3fff47f8fffce850fff1bfb7fafffed842fff3bffce87f27f705fff1bf73f3bf27ffd017ffc6fc5080fff17f43f3bffce03ffd1fc026ffff17f27f1bffc6fc503fbfffff182b7ffff180fed33f7c3).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52ttValid : checkSearch rows52 guide52tt [0, 2, 3, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 19, 20, 25, 28, 29, 30, 31, 33, 35, 39, 43, 45, 47, 48, 49, 50] 10 = true :=
  by decide +kernel

private def guide52tst : Search := (decodeSearch 52 0x3ffc6fff185fe7fff1bffc617f9cffff17ffc53d9fff1bf9ff653fff4f1fff647fff9ff67f1fffc7c5ffff9bf67f8bf4ff3ddfffa3ffe867f1ffc7f7fffc7fcf74afffc7f9bf17fbe3fff77f4fffdd3fffcfbff8defffb7ffc51bfbfffef782).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52tstValid : checkSearch rows52 guide52tst [2, 4, 5, 6, 7, 9, 10, 14, 15, 19, 23, 25, 28, 29, 30, 31, 34, 35, 37, 38, 39, 40, 42, 45, 47, 48, 49, 51] 10 = true :=
  by decide +kernel

private def guide52tsst : Search := (decodeSearch 52 0x3ffd7fff010fc5fff146fff5ff183fff17f1bf731fff0fffc31bfc6dfff17f0d9fffc7f66afff03f73ffc0fdc3ffb7fa9efff13fb4efff0ff03ffc01bfc7ffcf67ffc0389).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52tsstValid : checkSearch rows52 guide52tsst [0, 2, 3, 4, 5, 6, 9, 14, 15, 16, 17, 19, 23, 25, 28, 30, 33, 34, 35, 36, 37, 38, 39, 42, 45, 49, 51] 10 = true :=
  by decide +kernel

private def guide52tsss : Search := (decodeSearch 52 0x3ffe4fff3bffce286fff3bffce2bffcefff38a184fff1bf102fff1bf113fff4bf127fff321fff3bf4bf33ffcefcc13ffccff1cff29cfff0bffc213f73ffc21bffc6fc49cffff7bf73f1bfc7ffc6fc4ff19d1fff3ff87ffe13adfff93f87f73ffe4fe1fdc4bf9fffedfe73ff45ffff9bf2bffca77ffdd4fffd347ffccfe1fd143ffd3fddfd03d9fff47ffcaff37fffdffff43f29167ffff43f2993fffd9fff64fb63fff4bffd23bffd2abf13fa3ffcefe1fd943ffe8fea1bffe19bffcefd9fff3864fffed8d7ffffc2b7f9ff13ffc44fffed3bffce1bffd367ffff653fc65c7fff4bffd247ffd21fffd1fc75fffd9fd743ffc7fed0bf9bffff0a61bffe7fe613ffff304fd1fff47f306003fff13ffc047ffc0fc43fffe673ffff0d1fff0ff444fcf5ffff0fe3fddfd74fffd7fd31e5fff97ffe51fffe1b7ffd4fc047ffccfc0fed3fffd4fd1fcf13fff173ffff3edfffb47fff3ffb7f1c43bffc3fe85fffcffc7fd1fc3fd71bffcefc7fcffff1ff3dd649fff4fffc343ffd3fff0d013f3bffcefff38427ffe5fc9fce1fffd0fff421fcefc93fffc3fff0eafff0c9fff24f1bffcefff389ff1fff27f3c673ffd0fc7fffa86fff43f1ff1835fffd0fc7fd3fdcfff40f67ffc7fff1e5fff1d9fd7fff43f5ff64f8c5).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52tsssValid : checkSearch rows52 guide52tsss [0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 48, 49, 50, 51] 11 = true :=
  by decide +kernel

private def guide52tss : Search := .branch 47 guide52tsst guide52tsss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52tssValid : checkSearch rows52 guide52tss [0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 47, 48, 49, 50, 51] 11 = true :=
  checkSearch_branch rows52 47 11 [0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 47, 48, 49, 50, 51] guide52tsst guide52tsss (by decide)
    guide52tsstValid guide52tsssValid

private def guide52ts : Search := .branch 43 guide52tst guide52tss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52tsValid : checkSearch rows52 guide52ts [0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51] 11 = true :=
  checkSearch_branch rows52 43 11 [0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51] guide52tst guide52tss (by decide)
    guide52tstValid guide52tssValid

private def guide52t : Search := .branch 11 guide52tt guide52ts

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52tValid : checkSearch rows52 guide52t [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51] 11 = true :=
  checkSearch_branch rows52 11 11 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51] guide52tt guide52ts (by decide)
    guide52ttValid guide52tsValid

private def guide52stt : Search := (decodeSearch 52 0x3ffe3fff8d3fff8d4fcffff3e7fff3ff9ff521fff53f291fff47f84dfff53f47f9c7fff43ffd03fffd01ffcfffff40fff38ffbbf37f845ffffd517f9ff53ffd413ffd41fffff404ff3fc747ffc0fd1fc4343fff2bffca93fbbfff083f37ffcd0da).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52sttValid : checkSearch rows52 guide52stt [0, 3, 4, 5, 7, 10, 13, 15, 16, 17, 19, 20, 21, 26, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 46, 48, 50, 51] 10 = true :=
  by decide +kernel

private def guide52stst : Search := (decodeSearch 52 0x3ffe3fff8d3fcbfe1fff291fff8ff84ffff447fff845ffffd517f2fffcb1bf1ff443fff47f3ff1ff17ffd1fc7fc50c4fff8bf47f93ffe413ffc40da).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52ststValid : checkSearch rows52 guide52stst [0, 3, 4, 5, 6, 7, 10, 11, 15, 16, 17, 19, 21, 26, 29, 30, 33, 34, 35, 36, 38, 39, 40, 44, 48, 49, 50] 10 = true :=
  by decide +kernel

private def guide52stss : Search := (decodeSearch 52 0x3ffe6fff93ffe457f986feffff93f8fffe4fe357fbff9a7fe2fff225fff1bfbff9c4fff97f8bf100fff2bf8bf13fbff033ffffc81bffc613fcffc7f8ff293fff13ffc403ffff206fff1844ff8ffcffc7fff3ff1291fff13fcfffc4ff3bffff14fffd38ffff1fe3450fff97ffe58ff6bf57f2bf47ffd113ffc44fffe3fec43fff1fec00dfff97ffca57f13f9ffff1fe747ffc4fd11bffc4fe7fc64fffc4fd3fd1fc6407fff97f6bffe5fda37fbff57ffff687fd547f9ff13ffffc68fecfe703ffc443ffc0fd01bffe5fe7fc6fff1bf9c4983fff03ffc04fffd3fff4c037ffd3fcd97ffd31fffc0fe5fe2fd3fc79fffe6fff9a5fe70ddfff1ff47ffd11bffc6bfffd19fffe74fffc7fc6fef43ffc7fe777ffc6fd0fdd0fffc6fe7fff9ddfc300bfff4ffbff9ff2ff7bffde77ffc7fc4fff12f43ffc4fd3feffd01bffdefcbfff10600ffff97f57ffe5fd537ffe5fd5fff97f54d23ffe5fd5fff97f54dfc80ff43ffe503ffff97f540fd0bfffd5fff548feffd0fc04fffc3fff4c0fef9fffc3fc02fffc7fc31bffc7fc3fff0c6fff0e713ffc4fc0fc63c5fff97ffe503f9ff77f8bf7bffdefc0fc347ffe2fdefddfc3fd143ffdefddfff7504fffe5fff95dfff940fd1fd0fff41337ffc3fc0fff0ddfff0d0fff9d32fffdefcbfff7bf2edfe73fffe5fd3fe7fcbfcf161).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52stssValid : checkSearch rows52 guide52stss [0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 19, 21, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51] 11 = true :=
  by decide +kernel

private def guide52sts : Search := .branch 20 guide52stst guide52stss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52stsValid : checkSearch rows52 guide52sts [0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 19, 20, 21, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51] 11 = true :=
  checkSearch_branch rows52 20 11 [0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 19, 20, 21, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51] guide52stst guide52stss (by decide)
    guide52ststValid guide52stssValid

private def guide52st : Search := .branch 18 guide52stt guide52sts

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52stValid : checkSearch rows52 guide52st [0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51] 11 = true :=
  checkSearch_branch rows52 18 11 [0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51] guide52stt guide52sts (by decide)
    guide52sttValid guide52stsValid

private def guide52sstt : Search := (decodeSearch 52 0x3ffff028fffa15fd0fff407fff03f57f43f1c6fffa3f57f43f1ff185fffa3fb7f1ff167fff5fffd757f43f1ff154fff5bf57f4bf43f1bf9ff526).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52ssttValid : checkSearch rows52 guide52sstt [0, 5, 6, 7, 8, 9, 12, 13, 16, 17, 18, 20, 21, 22, 23, 26, 36, 37, 38, 39, 40, 42, 45, 46, 47, 50, 51] 10 = true :=
  by decide +kernel

private def guide52ssts : Search := (decodeSearch 52 0x3ffe5fff94dfff949fdafd6fd1fff97f6bffe5fda37f5bffdafd6448fffabf217fff5ff5bf44cfff97ffe5fda8fffe35e8fff23f5ffa3ffe88d9fff97f6bffe5fda23ffdafff68847ffd133f5ff647fff47f27f97ffc9fff265a3ffe51e7fff97ffe587ffe5abffcdfc733ffcc5bffd6fc79fffd6fff58cfff30765dfff5bffd68fffe36bf37f47ffd11fffc9fd1fc79d2fff97ffe58ff5bffe5fd623ffe5fe3a3ffe8fff58867ffe8fd95fffe5fff948fd9fff6571fffe8fe5fc79fffe8fc7fe7485fff67f5ff17f37f1fffcdfc747fcbffe8fc7fc59fffe8fe7fff9c54bffe7fd9755ffffd217f93ffe45ff5bf57ffd623ffccfe167ffd9fd547ffc8ff1fff23fc51ff3bd0fff47ffd137ffcd6bffcd5bffd1fdafd633fbfffd623ffdd57ffd5fc8fef43ffe7fc9fff9ff247fff27f1c814bfff97ffe5bff93ffe45bffe5fff945fd623ffe5fd6fff97f58837f57ffd6fe4fd5fcd4bffd243ffd2fd047ffff489fd6fff48dfff27f5bf348fd133ffd1fd0ffffc9148fcc2c0fff5bf8ff6bffe34bf47f2fffd21fffd243ffd6fd2fd0fd1fcb03ffff407fd1fcbfc057ffd6fff589fc0fd2fff5bf4aa17ffe3fd0fc7fd5fc55d4fff97ffe577ffe5fff95d03f5bffd643ffe5fd6fd023ffe8fff5bf40867ffe5fff95dfff43f74057ffe8fe5fd59fffe8fd9fd55fffd6fff590fd5fff5bf43f540fe74bffd6fff590fff5bf400fd5fd2fd7526ffffc0a3ffd1fcb53ffd4fff02857ffd4fd51fffef43ffe8fd5fd4fd0fff23f40717ffd5fd0fc7fc55fffd6fd5fd4fd0fd7986).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52sstsValid : checkSearch rows52 guide52ssts [0, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51] 11 = true :=
  by decide +kernel

private def guide52sst : Search := .branch 4 guide52sstt guide52ssts

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52sstValid : checkSearch rows52 guide52sst [0, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51] 11 = true :=
  checkSearch_branch rows52 4 11 [0, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51] guide52sstt guide52ssts (by decide)
    guide52ssttValid guide52sstsValid

private def guide52ssst : Search := (decodeSearch 52 0x3ffd5fff548fff57ffd53ebfff03f5bf4aafff20afffaffff0abffc8286fff03ffc057f43f2bffc01a8fff23ffc857ffc843fa3ffd3fc8fdc2bffca1a4fffabf23f2bffd5fff548fca93ffe41bfa1afff73f6bffd05bffd6fda37ffd6fda3fffcf18cfff5bffd633ffcc23ffd6fc843fcff37fff3fcd2bffcaff33fffcf1b2fff5bf03ffc073ffc03fffd6fd0fcffca3bffc0fff0244fffe8154fffcbf6bffda3ffafffd6fcffff5bf3c0ff21bffc6bfffe8fffa1aff2509fff43ffd037ffd023ffc8cbffc86bffc833ffd0fff40dfd5fd3fc82bffc8fccfff23f300ff21bffff33f70053ffd4251fff27fcfffc9ff33fffcf33ffcf43ffcf3bffd0fcf17ffcefc9fc51bffcefc9fc553ffd44fffff193fc8ff3fc9fe5447fff97f37ffcefcdfcc27ffcdfc9cbffc9ff23fffce1fffc7fff8bf3f21bffcefff3a2fff3bffce24ffc6bfffc9fc7fc647ffe8fc692dfff57ffe8fd517ffd6fd5fff5bf5469bffc5fcffc9aff4ffbfffeffff19393ffeffc947ffff193fd11fffd1fc7b67).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52ssstValid : checkSearch rows52 guide52ssst [0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 32, 34, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 48, 50, 51] 11 = true :=
  by decide +kernel

private def guide52ssss : Search := (decodeSearch 52 0x3ffc8fd8fccfff63f31cfff2bffca23ffcab7ffca73ffd8fc8fdc319fff73ffcafe6664fff9bf73f67f922fff73ffd8fccfca67f89afff8bffe277ffc8632fff73f6fffdb63ffe4fe29bf765fff97f8bffe26bffddfdafe2663fff33f9bf8bffccfe267f3bffe6fe273ffdbfe6fdc961fff2bffca23f63f3bffcafe49bf67ffd98fffe3fd9857fff8bffe26bffe263f67ffdafd8fd933ffcc73ffe35fffd7fe5ff223ffc8396fff23ffc8cbfa7f63f73f6bf97ffe5fff29a8fffe5fccfcefdc87ffe3fe15fffd7fc8fdcfce58dfff73f6bffdc5bffd6fe3fff72197ffd6fe3fff721fd95fffe3cfffdcfdafff73f696fdefd98bffdcfd9fd7fe2fd63bffc8fdafff86cfd6fffb3f58e36fffffccfe267fbff5fffd7fcc5bffd7fd623ffc8cbffd7ff263ffd6fc8feffff297fd837ffcdc10fff63f5fffd7fe8fd843ffd7fff5d02bf8bffe2fd897ffd6fe577ffe5cbffddfd7fd0fca37ffd0fff2bf40dc15fff5ff3bf2bfafffd7fd023f5bffd6a7f77ffc8febfe9fdd57ffe3fd6fd0fddfcafff29537ffebfd5fffaff562fff89d97ffcdfe9fe563ffcdfd0fff422fd5fe5c13fffcbfa3ffe843ffd7fd0fe833f63ffe83bf2bffcaff2fd8fe537ffe5fcdc3ffcdfcaff073ffcafff2bf730fcdfff3636bffdafcdff057ffcdfff34afff37f29cfff718fff28eff04d2fff23ffc85bf3bfbfffe4fef8bfff073ffdc63fff0fddfd84fffd8fd6fd3feffdc37fff0fddfd8fffbcd97ffd8fd6fff63f5a5fff63f5bf94dfff33f35cffffd8fd643f353fff43f4e44bffe4fe2fff912fff93f225a3ffe5fe4fe2fd3fff5bf93f4d2fff43f4ff48dfff97f8bf36f540fff4ff5bffd623ffd3fc87bffde6bffd3fff4ff5c867ffff4f38bfff1fcd33fff1fffcc8fd3fcd2bffcdfccfff37f331fff34afff588cbfff1fccfcafff588fff5bf23f33f28dff243ffd7fe2fff210fff40dfff34afff37f2b257ffcdfff34cff2fff37fc8afff37f293fff37f33ffcdfcc2bfc90fff43ffd037ffcd2bfc954bffd6ff2fdefd0fe2fff43f355fd2fffc7f37f20c011fff5ff4ff43f87f5bffd6cbf97ffd3fd0fca47ffd0fca8fffdcfd3fd1fe37bffccfcaff0fdefff78eb7ffe3fff47f5bf8de6bffddfe3fdeffffe379aafffebfd8fd3fddfd067ffdefff79afff791fff43f297febfff45957ffd5fff54dff3fff37fcd0fff34ebfffd8fd6fff63f593fe5fdcfdefff33f791fff7bf455fff7bf56f00ffff67ffd977ffddcbffff35dff25bffddfd9fff6563fffdafff699fd6fcf8fffd6fccfff5bf319fff5bffd634efff35cfcf87ffd9fd6fff67f58ffff5bf3e3fe14fffccfff319fcffff64afff67f588fff2bf3d347ffff34cffffcd30afff358fcfff2fff2bf651fff37f47fc88fff3f043ffcdfff361ffffcd216fff37ffcd23ffcdad3fff4fffd337f58efff37f210fff3bffcd40fbfffcdfddfff210ffffcd68afff43ffd037f291fff6bffcdfca44ffff47f232ffffda3f057ffe1fd3fdcfcffeffff3ffbd5fff57f3ff31100bfff33ffcc23ffc8cbffccfc8ff263ffd8fcdfc897ffe503ffe587ffd8fc073ffddff2fff721fc02fffccfdcfcb6bffc8fc0fdcfff2ff03f73f20e5bffdcfe5fc0fd6fcbfff73f5bf2dabfffcefccfcbfff3affd6fe1fff33f2ff87f59d67ffcefcdfccfff3affd9fd6fff6615fffd8fdafff617fd6fd9fffceffc03fffdbfd7fff6ff5e8fff37fc3f73f3da4bffff2ff308fff233ff2fff23fcb1fff3ff300fd2449fffaff9bf8bfbff97ffe56bffda5bffe6fff7f173ffdafeffdcfd627ffdafe5fe2fdcfe6c3ffd9fd6fff97f5a6fdc63ffdafd6fdcff0fd82ffff1fdcfff87f5bf709fff26ffcb03ffd9fd6fe4fc0feffff00b57ffe3fe1feffd5fc03fffcbfc0ff0ff1fff57f03fc644fffcbfff2d5fff57ffd53fffd52d3fff2c0fff4ffcbf031fc947ffdafe3fcffe1fdcfff93f8d3fff57f4ff011fff03f73f87f4494a7fff9bf87ffff60c67ffe65bffe1fd9fd643ffc0fe6fd093ffe6fe1fd0fe44bffccfc0ff1ff073ffe4fff912fdc2bffe4fff4bf90a4fffd0fff419fff4bffd243fc8a3ffff1fe7fd9fdcfd3fff73f4ca2fffd0fcafd3fd2fff4bf43f28ffff4ff28b8fffd9fff64ffff00b57ffd5fff552fff48afff4a3fff67ffd930ffff93ffd2fe429cfff33f70b6bffd2fff495fff57f493fff57ffd54cbfff73f4ff2cafff2d0fff43ffd02ccfff33ffcc2c0fff33f03147ffd0fd8fd5fe6fcefff3a8fff6aa5fffd9fcffd2fff668ffffd9a1afd1fff47fa17254fff23ffc8cbffc8a7ffe963ffd8fc8fff63f232fff63f2292fffcbfff2ca6bffd8fc8fff63f229fda67ffdafff68bfff6998fffcbfe3fd943ffd9fff663fff67f8d05fffcbfe3fff2ff8d0fd9fff35757ffdafd9fd7fe3fd0fd53fffddfff6a3fd7fd5fff54f97ffd0fff40ffff6bf5fffdafd73ccfff5fffd73c9fff3ce4bffd7fcffe5fd5fff552fff3ff49047ffdafff3bf412fff4a3fff495fd7fff2ff27fc5153ffcffd7fff3d1fff465fff392ffffcb47fc544fffdafff699fd8fd4fd5fffb4ffff565fd1fd3fd29c7fff5bf8bffc873ffe2fff21c03ffc0fe2fff01cc3ffdc53ffc8febff0fd44fffdcfff700ff0fd3fd4c7ffc0fe2fff013feffd63bffc0ff1fd4fff03f5bf50e2ffff1feffcb43ffe2fff89cfe4fff8bf73f91a2bffc8fff20bfff23f2f1fff93f590fe2fff93f88acbffe4fff922fd9fdcfdafff03f43f396fff5bf68b33ffe4fd9fdcfff67f70cfcbfff93f70afff2effff2bfaffbe2fffbff88eb7ffd4ff2fffca2fff890fccfff8bf57f4cafff8ad47fff0fd0fccfff73f300fff00efff43f3affedfff3ab3fffd4fcefff23f73f380fff03f396fff3bf02ffffacffff3ff33f03f51127ffd4fceffffc838afe8fffbd0fff40ffff43f3ccfff211fff47f3edfffa3ffe853f4495fffcafff27fc54fccfff551fff57facffff47f3d0fff3cefff47ffc8fd1417fff47f9ffa531c6fff1fffc797ffe537ffe5fcd03ffe5bfffc0fef57ffcefc0fef4fffef43ffeffffbeafffbc967ffc7fe8fd9fff649fff63f66a5fffeafd9fffa97fff67f5c95bffe5fd5fff97f54dfefffffd51d3fd0fd9fff657fff67f5d68fffe5fc9fff259fff67f25787ffc0fff010fcdfff43f370fffc13fff5d5fc7fffa234bffd9fff655feffd6fff67fc53fe3fe1fff27f87f8d2fff97ffe527f4879fffc9fff265fff256fff3bf58dfff27f358fff27f600fff270fff27faff63fc27fffc3f9d273ffeffffbe7fd6fff9ff5bfbd5fff540fffbd0fff03f9ff421fff43ffd01e32fffe1fd6fd2fff87f5bf490fd3fcbfff2d5fff487fffa3f4a3fff2dcfff27f1d753ffff37f2d5fd0fff27f947fff559fff557fff57f42ffff67f3bfbff5ebfffbff97ffd7ae3fff43f1ff8f33fffc0fd6fff03f593fd4fff03f528ffffc0a3f515fffa10fff53ffd44ff3bf407fffa3ffe8fd427f1d7fff57fbff43ffd0fcefeffc900f185).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52ssssValid : checkSearch rows52 guide52ssss [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] 12 = true :=
  by decide +kernel

private def guide52sss : Search := .branch 4 guide52ssst guide52ssss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52sssValid : checkSearch rows52 guide52sss [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] 12 = true :=
  checkSearch_branch rows52 4 12 [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] guide52ssst guide52ssss (by decide)
    guide52ssstValid guide52ssssValid

private def guide52ss : Search := .branch 3 guide52sst guide52sss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52ssValid : checkSearch rows52 guide52ss [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] 12 = true :=
  checkSearch_branch rows52 3 12 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] guide52sst guide52sss (by decide)
    guide52sstValid guide52sssValid

private def guide52s : Search := .branch 2 guide52st guide52ss

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52sValid : checkSearch rows52 guide52s [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] 12 = true :=
  checkSearch_branch rows52 2 12 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] guide52st guide52ss (by decide)
    guide52stValid guide52ssValid

private def guide52 : Search := .branch 1 guide52t guide52s

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem guide52Valid : checkSearch rows52 guide52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] 12 = true :=
  checkSearch_branch rows52 1 12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] guide52t guide52s (by decide)
    guide52tValid guide52sValid

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem witness52 : HasWitness 52 11 :=
  checked_witness rows52 52 11 (by decide +kernel) (by decide +kernel)
    (checkSearch_sound rows52 guide52 (List.range 52) 12 guide52Valid)

end OMA.RamseyQuarter

open OMA.RamseyQuarter in
theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3.H1 :=
  witnesses_all witness39 witness46 witness52 witness4 witness8 witness13 witness35
