import OMAStatements.S_oeis_a354387

/-!
# Ford's two arch-counting conjectures

Exterior splitting enumerates the connected matchings over a rainbow and over
a rainbow whose central pair is replaced by two short arches. A reversible
operation deletes the second short upper arch and rotates the remaining
boundary, identifying the two enumerations at consecutive sizes. Grouping
the short upper arches by their parent row proves the triangular sum.

Source: Roger Ford, OEIS A354387 and A339179.
Credit: @lozeio
-/

namespace OMA.FordCounting

open OMA.S_oeis_a354387 OMA.S_oeis_a354387.Forest

private theorem roots_fromRoots (s : List Forest) : (fromRoots s).roots = s := by
  induction s with
  | nil => rfl
  | cons t s ih => simp [fromRoots, roots, ih]

private theorem fromRoots_roots (t : Forest) : fromRoots t.roots = t := by
  induction t with
  | nil => rfl
  | node t r _ ihr => simp [roots, fromRoots, ihr]

private theorem child_injective : Function.Injective Cut.child := by
  rintro ⟨l, t, r⟩ ⟨l', t', r'⟩ h
  change fromRoots l :: (t.roots ++ [fromRoots r]) =
    fromRoots l' :: (t'.roots ++ [fromRoots r']) at h
  obtain ⟨hl, hr⟩ := List.cons.inj h
  have hl' := congrArg roots hl
  simp only [roots_fromRoots] at hl'
  have hrev := congrArg List.reverse hr
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.cons.injEq, List.reverse_inj] at hrev
  obtain ⟨hr', ht'⟩ := hrev
  have hrs := congrArg roots hr'
  have hts := congrArg fromRoots ht'
  simp only [roots_fromRoots] at hrs
  simp only [fromRoots_roots] at hts
  subst_vars
  rfl

private theorem parent_of_cut {s : List Forest} {c : Cut} (h : c ∈ cuts s) : c.parent = s := by
  induction s generalizing c with
  | nil => simp [cuts] at h
  | cons t s ih =>
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      simpa [Cut.parent] using congrArg (List.cons t) (ih hb)

private theorem cuts_nodup (s : List Forest) : (cuts s).Nodup := by
  induction s with
  | nil => simp [cuts]
  | cons t s ih =>
    rw [cuts, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨⟨l, m, r⟩, _, he⟩ := List.mem_map.mp h
      cases he
    · apply List.Nodup.map _ ih
      rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
      simpa only [Cut.mk.injEq, List.cons.injEq, true_and] using h

private theorem next_nodup {ss : List (List Forest)} (h : ss.Nodup) :
    (ss.flatMap (fun s => (cuts s).map Cut.child)).Nodup := by
  rw [List.nodup_flatMap]
  constructor
  · exact fun s _ => List.Nodup.map child_injective (cuts_nodup s)
  · apply h.imp
    intro s t hst
    apply List.disjoint_left.mpr
    intro child hs ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
    obtain ⟨b, hb, he⟩ := List.mem_map.mp ht
    have he' := child_injective he
    subst b
    exact hst ((parent_of_cut ha).symm.trans (parent_of_cut hb))

private theorem generations_nodup (n : ℕ) : (layouts n).Nodup ∧ (doubled n).Nodup := by
  induction n with
  | zero => simp [layouts, doubled]
  | succ n ih => exact ⟨next_nodup ih.1, next_nodup ih.2⟩

-- The largest root count seen in any subtree, including the subtree itself.
private theorem exists_root_bound :
    ∃ b : Forest → ℕ, b .nil = 0 ∧
    ∀ t r, b (.node t r) = max ((roots r).length + 1) (max (b t) (b r)) := by
  let b : Forest → ℕ := Forest.rec 0 (fun _ r bt br => max ((roots r).length + 1) (max bt br))
  exact ⟨b, rfl, fun _ _ => rfl⟩

private theorem root_bounds (b : Forest → ℕ) (b0 : b .nil = 0)
    (bn : ∀ t r, b (.node t r) = max ((roots r).length + 1) (max (b t) (b r)))
    (t : Forest) : t.roots.length ≤ b t ∧ ∀ u ∈ t.roots, b u ≤ b t := by
  induction t with
  | nil => simp [roots, b0]
  | node t r _ ihr =>
    simp only [roots, List.length_cons, bn, List.mem_cons, forall_eq_or_imp]
    exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      fun u hu => le_trans (ihr.2 u hu) (le_trans (le_max_right _ _) (le_max_right _ _))⟩

private theorem fromRoots_bound (b : Forest → ℕ) (b0 : b .nil = 0)
    (bn : ∀ t r, b (.node t r) = max ((roots r).length + 1) (max (b t) (b r)))
    (cap : ℕ) (s : List Forest) (hlen : 2 * s.length ≤ cap)
    (hmem : ∀ u ∈ s, 2 * b u ≤ cap) : 2 * b (fromRoots s) ≤ cap := by
  induction s with
  | nil => simp [fromRoots, b0]
  | cons t s ih =>
    have hh := hmem t (by simp)
    simp only [List.length_cons] at hlen
    have ht := ih (by omega)
      (fun u hu => hmem u (by simp [hu]))
    simp only [fromRoots, bn, roots_fromRoots]
    omega

private theorem layouts_bound (n : ℕ) (s : List Forest) (hs : s ∈ layouts n) :
    2 * s.length ≤ n + 3 := by
  obtain ⟨b, b0, bn⟩ := exists_root_bound
  suffices ∀ k, ∀ row ∈ layouts k, 2 * row.length ≤ k + 3 ∧ ∀ t ∈ row, 2 * b t ≤ k by
    exact (this n s hs).1
  intro k
  induction k with
  | zero =>
    intro row h
    simp only [layouts, List.mem_singleton] at h
    subst row
    simp [b0]
  | succ k ih =>
    intro out hout
    obtain ⟨row, hrow, hout⟩ := List.mem_flatMap.mp hout
    obtain ⟨⟨l, t, r⟩, hcut, rfl⟩ := List.mem_map.mp hout
    obtain ⟨hlen, hmem⟩ := ih row hrow
    have hp := parent_of_cut hcut
    change l ++ t :: r = row at hp
    subst row
    have hm := hmem t (by simp)
    have hb := root_bounds b b0 bn t
    simp only [List.length_append, List.length_cons] at hlen
    have hl : 2 * b (fromRoots l) ≤ k + 1 := fromRoots_bound b b0 bn _ l (by omega)
      (fun u hu => Nat.le_succ_of_le (hmem u (List.mem_append_left _ hu)))
    have hr : 2 * b (fromRoots r) ≤ k + 1 := fromRoots_bound b b0 bn _ r (by omega)
      (fun u hu => Nat.le_succ_of_le (hmem u (by simp [hu])))
    constructor
    · simp only [Cut.child, List.length_cons, List.length_append, List.length_nil]
      omega
    · intro u hu
      simp only [Cut.child, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | hu | rfl
      · exact hl
      · have := hb.2 u hu
        omega
      · exact hr

private theorem short_child (c : Cut) : secondShort c.child = firstShort c.left := by
  cases c
  simp [Cut.child, secondShort, roots_fromRoots]

private theorem length_cuts (s : List Forest) : (cuts s).length = s.length := by
  induction s with
  | nil => rfl
  | cons t s ih => simp [cuts, ih]

private theorem count_short_cuts (s : List Forest) :
    ((cuts s).filter (fun c => secondShort c.child == 1)).length =
      firstShort s * (s.length - 1) := by
  cases s with
  | nil => simp [cuts, firstShort]
  | cons t s =>
    simp only [cuts, short_child, firstShort, List.filter_cons, List.length_cons,
      Nat.add_sub_cancel, beq_iff_eq]
    cases t with
    | nil =>
      simp [rootLeaf, List.filter_map, Function.comp_def, length_cuts]
    | node t r =>
      simp [rootLeaf, List.filter_map, Function.comp_def]

private theorem count_short_rows (ss : List (List Forest)) :
    ((((ss.flatMap fun s => (cuts s).map Cut.child).filter
      (fun t => secondShort t == 1)).length : ℕ) : ℤ) =
    (ss.map (fun s => (firstShort s : ℤ) * ((s.length - 1 : ℕ) : ℤ))).sum := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, Nat.cast_add,
      List.map_cons, List.sum_cons, ih, add_left_inj]
    have h := congrArg (fun n : ℕ => (n : ℤ)) (count_short_cuts s)
    simpa [List.filter_map, Function.comp_def] using h

private theorem grouped_count (B : ℕ) (ss : List (List Forest))
    (hlen : ∀ s ∈ ss, s.length ≤ B) :
    (ss.map (fun s => (firstShort s : ℤ) * ((s.length - 1 : ℕ) : ℤ))).sum =
      ∑ k ∈ Finset.Icc 2 B, firstByGroups ss k * ((k - 1 : ℕ) : ℤ) := by
  induction ss with
  | nil => simp [firstByGroups]
  | cons s ss ih =>
    have hs := hlen s (by simp)
    have ht := ih (fun r hr => hlen r (by simp [hr]))
    have groupl (k : ℕ) : firstByGroups (s :: ss) k =
        (if s.length = k then (firstShort s : ℤ) else 0) + firstByGroups ss k := by
      simp [firstByGroups]
    simp only [List.map_cons, List.sum_cons, groupl, add_mul, Finset.sum_add_distrib, ← ht,
      add_left_inj]
    by_cases h2 : 2 ≤ s.length
    · have hm : s.length ∈ Finset.Icc 2 B := Finset.mem_Icc.mpr ⟨h2, hs⟩
      simp [ite_mul, hm]
    · have hz : s.length - 1 = 0 := by omega
      have he : ∀ k ∈ Finset.Icc 2 B, s.length ≠ k := by
        intro k hk
        have := (Finset.mem_Icc.mp hk).1
        omega
      rw [hz, Nat.cast_zero, mul_zero, Finset.sum_eq_zero]
      intro k hk
      simp [he k hk]

private theorem ford_count (m : ℕ) :
    ((((layouts (m+2)).filter (fun t => secondShort t == 1)).length : ℕ) : ℤ) =
      ∑ k ∈ Finset.Icc 2 ((m+4)/2), fordTriangle (m+2) k * ((k-1 : ℕ) : ℤ) := by
  have hlen (s : List Forest) (hs : s ∈ layouts (m+1)) : s.length ≤ (m+4)/2 := by
    have := layouts_bound (m+1) s hs
    omega
  exact (count_short_rows (layouts (m+1))).trans (grouped_count _ _ hlen)


/-- The exterior splitting algorithm enumerates the connected rainbow matchings. -/
def H1 : Prop :=
  ∀ n s o, s ∈ layouts n ↔ Forest.weight s = n + 1 ∧ connectedAt s o

/-- The doubled seed enumerates upper matchings connected over the two
central short lower arcs. -/
def H2 : Prop :=
  ∀ m s, s ∈ doubled m ↔ Forest.weight s = m + 2 ∧ connectedWith twoShort s 0

/-- Removing the second short upper arch, joining its two lower partners,
and rotating by minus (M−1) gives this bijection, where M = m+2. -/
def H3 : Prop :=
  ∀ m : ℕ, Nonempty
    ({s : List Forest // Forest.weight s = m + 2 ∧ connectedWith twoShort s 0} ≃
     {s : List Forest // Forest.weight s = m + 3 ∧ connectedAt s 0 ∧ secondShort s = 1})

theorem doubled_count (h₁ : H1) (h₂ : H2) (h₃ : H3) (m : ℕ) :
    (doubled m).length = ((layouts (m+2)).filter (fun t => secondShort t == 1)).length := by
  classical
  let d := (doubled m).toFinset
  let f := ((layouts (m+2)).filter (fun t => secondShort t == 1)).toFinset
  let ed : ↥d ≃ {s : List Forest // Forest.weight s = m+2 ∧ connectedWith twoShort s 0} :=
    Equiv.subtypeEquivRight fun s => by simpa [d] using h₂ m s
  let ef : ↥f ≃ {s : List Forest // Forest.weight s = m+3 ∧ connectedAt s 0 ∧ secondShort s = 1} :=
    Equiv.subtypeEquivRight fun s => by
      change s ∈ ((layouts (m+2)).filter (fun t => secondShort t == 1)).toFinset ↔ _
      simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq, h₁ (m+2) s 0]
      tauto
  have hd := (generations_nodup m).2
  have hf := (generations_nodup (m+2)).1.filter (fun t => secondShort t == 1)
  calc
    (doubled m).length = d.card := (List.toFinset_card_of_nodup hd).symm
    _ = f.card := by
      simpa using Fintype.card_congr ((ed.trans (Classical.choice (h₃ m))).trans ef.symm)
    _ = _ := List.toFinset_card_of_nodup hf

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a354387.main := by
  intro hconn hdouble hbijection
  have hc := doubled_count hconn hdouble hbijection
  refine ⟨generations_nodup, hconn, hc, fun m => ?_⟩
  rw [hc m]
  exact ford_count m

end OMA.FordCounting

namespace OMA.FordGeometry

open OMA.S_oeis_a354387 OMA.S_oeis_a354387.Forest

abbrev Within (I : ℕ → Prop) (E : Set (ℕ × ℕ)) : Prop :=
  ∀ x y, I x → I y → Path E x y

private theorem path_map {E F : Set (ℕ × ℕ)} (f : ℕ → ℕ)
    (hedge : ∀ x y, (x,y) ∈ E → Path F (f x) (f y))
    {x y : ℕ} (h : Path E x y) : Path F (f x) (f y) := by
  induction h with
  | rel x y e => exact hedge x y e
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- Replacing a single edge by a path through two fresh vertices preserves connectivity. -/
theorem contract (I : ℕ → Prop) (E : Set (ℕ × ℕ)) {L R a b : ℕ}
    (hL : ¬ I L) (hR : ¬ I R) (hne : L ≠ R) (ha : I a) (hb : I b)
    (support : ∀ x y, (x,y) ∈ E → I x ∧ I y) :
    Within (fun x => I x ∨ x = L ∨ x = R) (E ∪ {(L,a), (b,R), (L,R)}) ↔
      Within I (E ∪ {(a,b)}) := by
  classical
  let f (x : ℕ) := if x = L then a else if x = R then b else x
  have fi (x : ℕ) (hx : I x) : f x = x := by
    have hxl : x ≠ L := fun h => hL (h ▸ hx)
    have hxr : x ≠ R := fun h => hR (h ▸ hx)
    simp [f, hxl, hxr]
  have fl : f L = a := by simp [f]
  have fr : f R = b := by simp [f, Ne.symm hne]
  let small := E ∪ {(a,b)}
  let large := E ∪ {(L,a), (b,R), (L,R)}
  have la : Path large L a := .rel _ _ (by simp [large])
  have br : Path large b R := .rel _ _ (by simp [large])
  have lr : Path large L R := .rel _ _ (by simp [large])
  have ab : Path small a b := .rel _ _ (by simp [small])
  have lift (x y : ℕ) (he : (x,y) ∈ small) : Path large x y := by
    rcases he with he | he
    · exact .rel _ _ (Or.inl he)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact .trans _ _ _ (.symm _ _ la) (.trans _ _ _ lr (.symm _ _ br))
  have drop (x y : ℕ) (he : (x,y) ∈ large) : Path small (f x) (f y) := by
    simp only [large, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at he
    rcases he with he | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [fi x (support x y he).1, fi y (support x y he).2]
      exact .rel _ _ (Or.inl he)
    · rw [fl, fi _ ha]; exact .refl _
    · rw [fi _ hb, fr]; exact .refl _
    · rw [fl, fr]; exact ab
  have link (x : ℕ) (hx : I x ∨ x = L ∨ x = R) : I (f x) ∧ Path large x (f x) := by
    rcases hx with hx | rfl | rfl
    · rw [fi x hx]; exact ⟨hx, .refl _⟩
    · rw [fl]; exact ⟨ha, la⟩
    · rw [fr]; exact ⟨hb, .symm _ _ br⟩
  constructor
  · intro h x y hx hy
    have hh := path_map f drop (h x y (.inl hx) (.inl hy))
    simpa only [fi x hx, fi y hy] using hh
  · intro h x y hx hy
    have hx' := link x hx
    have hy' := link y hy
    have mid := path_map id lift (h (f x) (f y) hx'.1 hy'.1)
    exact .trans _ _ _ hx'.2 (.trans _ _ _ mid (.symm _ _ hy'.2))

private theorem roots_fromRoots (s : List Forest) : (fromRoots s).roots = s := by
  induction s with
  | nil => rfl
  | cons t s ih => simp [fromRoots, roots, ih]

private theorem fromRoots_roots (t : Forest) : fromRoots t.roots = t := by
  induction t with
  | nil => rfl
  | node t r _ ihr => simp [roots, fromRoots, ihr]

@[simp] private theorem weight_nil : weight [] = 0 := rfl
@[simp] private theorem weight_cons (t : Forest) (s : List Forest) :
    weight (t :: s) = t.size + 1 + weight s := rfl

@[simp] private theorem weight_append (s r : List Forest) : weight (s ++ r) = weight s + weight r := by
  simp [weight]

@[simp] private theorem size_fromRoots (s : List Forest) : (fromRoots s).size = weight s := by
  induction s with
  | nil => rfl
  | cons t s ih => simp only [fromRoots, size, ih, weight_cons]; omega

@[simp] private theorem weight_roots (t : Forest) : weight t.roots = t.size := by
  rw [← size_fromRoots, fromRoots_roots]

@[simp] private theorem edges_nil (o : ℕ) : edges [] o = ∅ := rfl
private theorem edges_cons (t : Forest) (s : List Forest) (o : ℕ) :
    edges (t :: s) o =
    {(o, o + 2*t.size + 1)} ∪ topEdges t (o+1) ∪ edges s (o + 2*t.size + 2) := rfl

@[simp] private theorem edges_roots (t : Forest) (o : ℕ) : edges t.roots o = topEdges t o := by
  simp [edges, fromRoots_roots]

@[simp] private theorem top_fromRoots (s : List Forest) (o : ℕ) :
    topEdges (fromRoots s) o = edges s o := rfl

private theorem edges_append (s r : List Forest) (o : ℕ) :
    edges (s ++ r) o = edges s o ∪ edges r (o + 2 * weight s) := by
  induction s generalizing o with
  | nil => simp
  | cons t s ih =>
    simp only [List.cons_append, edges_cons, ih, weight_cons]
    rw [show o + 2*t.size + 2 + 2*weight s = o + 2*(t.size+1+weight s) by ring]
    ac_rfl

private theorem top_support (t : Forest) (o : ℕ) {x y : ℕ} (h : (x,y) ∈ topEdges t o) :
    o ≤ x ∧ x < y ∧ y < o + 2*t.size := by
  induction t generalizing o with
  | nil => simp [topEdges] at h
  | node t r iht ihr =>
    simp only [topEdges, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq] at h
    simp only [size]
    rcases h with (⟨rfl,rfl⟩ | ht) | hr
    · omega
    · have := iht _ ht
      omega
    · have := ihr _ hr
      omega

private theorem edges_support {s : List Forest} {o x y : ℕ} (h : (x,y) ∈ edges s o) :
    interval o (weight s) x ∧ interval o (weight s) y := by
  have hh := top_support (fromRoots s) o h
  rw [size_fromRoots] at hh
  dsimp [interval]
  omega

@[simp] private theorem cut_weight (c : Cut) : weight c.child = weight c.parent + 1 := by
  cases c with
  | mk l t r => simp [Cut.child, Cut.parent]; omega

private theorem cut_edges (c : Cut) (o : ℕ) :
    ∃ a b : ℕ, ∃ E : Set (ℕ × ℕ),
      edges c.child o = E ∪ {(o,a), (b,o+2*weight c.parent+1)} ∧
      edges c.parent (o+1) = E ∪ {(a,b)} := by
  rcases c with ⟨l,t,r⟩
  let a := o + 2 * weight l + 1
  let b := a + 2 * t.size + 1
  let E := edges l (o + 1) ∪ topEdges t (a + 1) ∪ edges r (b + 1)
  refine ⟨a,b,E,?_,?_⟩
  · simp only [Cut.child, Cut.parent, edges_cons, edges_append, edges_nil, edges_roots,
      top_fromRoots, size_fromRoots, weight_append, weight_cons, weight_roots, Set.union_empty,
      a,b,E]
    ring_nf
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · simp only [Cut.parent, edges_append, edges_cons, a,b,E]
    ring_nf
    ext z
    simp only [Set.mem_union, Set.mem_singleton_iff]
    tauto
abbrev Template := ℕ → ℕ → Set (ℕ × ℕ)

private theorem rainbow_outer (o k : ℕ) :
    rainbow o (k+1) = rainbow (o+1) k ∪ {(o,o+2*k+1)} := by
  ext ⟨x,y⟩
  simp only [rainbow, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

private theorem twoShort_outer (o k : ℕ) (hk : 2 ≤ k) :
    twoShort o (k+1) = twoShort (o+1) k ∪ {(o,o+2*k+1)} := by
  ext ⟨x,y⟩
  simp only [twoShort, rainbow, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

private theorem rainbow_support {o k x y : ℕ} (h : (x,y) ∈ rainbow o k) :
    interval o k x ∧ interval o k y := by
  simp only [rainbow, Set.mem_ofPred_eq, interval] at *
  omega

private theorem twoShort_support {o k x y : ℕ} (h : (x,y) ∈ twoShort o k) :
    interval o k x ∧ interval o k y := by
  simp only [twoShort, rainbow, Set.mem_ofPred_eq, interval] at *
  omega

private theorem outer_interval (o k : ℕ) :
    interval o (k+1) = fun x => interval (o+1) k x ∨ x=o ∨ x=o+2*k+1 := by
  funext x
  apply propext
  dsimp [interval]
  omega

private theorem cut_connected (T : Template) (c : Cut) (o : ℕ)
    (houter : T o (weight c.parent + 1) =
      T (o+1) (weight c.parent) ∪ {(o,o+2*weight c.parent+1)})
    (hsupp : ∀ x y, (x,y) ∈ T (o+1) (weight c.parent) →
      interval (o+1) (weight c.parent) x ∧ interval (o+1) (weight c.parent) y) :
    connectedWith T c.child o ↔ connectedWith T c.parent (o+1) := by
  obtain ⟨a,b,E,hbig,hsmall⟩ := cut_edges c o
  have hin : (a,b) ∈ edges c.parent (o+1) := by rw [hsmall]; simp
  have hab := edges_support hin
  have supp (x y : ℕ) (h : (x,y) ∈ E ∪ T (o+1) (weight c.parent)) :
      interval (o+1) (weight c.parent) x ∧ interval (o+1) (weight c.parent) y := by
    rcases h with h | h
    · apply edges_support
      rw [hsmall]
      exact Or.inl h
    · exact hsupp x y h
  change Within (interval o (weight c.child)) _ ↔ Within (interval (o+1) (weight c.parent)) _
  rw [cut_weight, outer_interval, hbig, hsmall, houter]
  have hc := contract (interval (o+1) (weight c.parent)) (E ∪ T (o+1) (weight c.parent))
    (L := o) (R := o+2*weight c.parent+1) (by simp [interval])
    (by dsimp [interval]; omega) (by omega) hab.1 hab.2 supp
  have h1 : (E ∪ {(o,a), (b,o+2*weight c.parent+1)}) ∪
      (T (o+1) (weight c.parent) ∪ {(o,o+2*weight c.parent+1)}) =
      (E ∪ T (o+1) (weight c.parent)) ∪ {(o,a), (b,o+2*weight c.parent+1), (o,o+2*weight c.parent+1)} := by
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have h2 : (E ∪ {(a,b)}) ∪ T (o+1) (weight c.parent) = (E ∪ T (o+1) (weight c.parent)) ∪ {(a,b)} := by
    ac_rfl
  rw [h1,h2]
  exact hc

private theorem path_invariant {E : Set (ℕ × ℕ)} (P : ℕ → Prop)
    (hedge : ∀ x y, (x,y) ∈ E → (P x ↔ P y))
    {x y : ℕ} (h : Path E x y) : P x ↔ P y := by
  induction h with
  | rel x y e => exact hedge x y e
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private theorem singleton_disconnected (T : Template) (t : Forest) (o : ℕ) (ht : 1 ≤ t.size)
    (houter : T o (t.size+1) = T (o+1) t.size ∪ {(o,o+2*t.size+1)})
    (hsupp : ∀ x y, (x,y) ∈ T (o+1) t.size → interval (o+1) t.size x ∧ interval (o+1) t.size y) :
    ¬ connectedWith T [t] o := by
  let R := o+2*t.size+1
  let P (x : ℕ) := x = o ∨ x = R
  have hedge (x y : ℕ) (h : (x,y) ∈ edges [t] o ∪ T o (weight [t])) : P x ↔ P y := by
    simp only [weight_cons, weight_nil, Nat.add_zero, houter, edges_cons, edges_nil,
      Set.union_empty, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with (⟨rfl,rfl⟩ | h) | (h | ⟨rfl,rfl⟩)
    · simp [P, R]
    · have := top_support t (o+1) h
      dsimp [P,R]; omega
    · have := hsupp x y h
      dsimp [P,R,interval] at *
      omega
    · simp [P,R]
  intro hconn
  have hp := hconn o (o+1) (by simp [interval]) (by simp [interval]; omega)
  have bad := (path_invariant P hedge hp).mp (Or.inl rfl)
  dsimp [P,R] at bad
  omega
private theorem cut_mem_parent (c : Cut) : c ∈ cuts c.parent := by
  rcases c with ⟨l, t, r⟩
  induction l with
  | nil => simp [cuts, Cut.parent]
  | cons u l ih =>
    change { left := u::l, middle := t, right := r } ∈ cuts (u :: (l ++ t :: r))
    rw [cuts]
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨⟨l, t, r⟩, ih, rfl⟩

private theorem parent_of_cut {s : List Forest} {c : Cut} (h : c ∈ cuts s) : c.parent = s := by
  induction s generalizing c with
  | nil => simp [cuts] at h
  | cons t s ih =>
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      simpa [Cut.parent] using congrArg (List.cons t) (ih hb)

private theorem cut_of_length {s : List Forest} (hs : 2 ≤ s.length) : ∃ c : Cut, c.child = s := by
  cases s with
  | nil => simp at hs
  | cons u rest =>
    have hr : rest ≠ [] := by rintro rfl; simp at hs
    refine ⟨⟨u.roots, fromRoots rest.dropLast, (rest.getLast hr).roots⟩, ?_⟩
    simp [Cut.child, fromRoots_roots, roots_fromRoots]
    exact List.dropLast_concat_getLast hr

private theorem enumerate (T : Template) (rows : ℕ → List (List Forest)) (k₀ : ℕ)
    (hk₀ : 1 ≤ k₀)
    (next : ∀ n, rows (n+1) = (rows n).flatMap fun row => (cuts row).map Cut.child)
    (layer : ∀ o k, k₀ ≤ k → T o (k+1) = T (o+1) k ∪ {(o,o+2*k+1)})
    (supp : ∀ o k x y, (x,y) ∈ T o k → interval o k x ∧ interval o k y)
    (base : ∀ s o, s ∈ rows 0 ↔ weight s = k₀ ∧ connectedWith T s o) :
    ∀ n s o, s ∈ rows n ↔ weight s = n + k₀ ∧ connectedWith T s o := by
  intro n
  induction n with
  | zero => simpa using base
  | succ n ih =>
    intro s o
    constructor
    · intro h
      rw [next] at h
      obtain ⟨row, hrow, hout⟩ := List.mem_flatMap.mp h
      obtain ⟨c, hcut, rfl⟩ := List.mem_map.mp hout
      obtain rfl := (parent_of_cut hcut).symm
      obtain ⟨hw, hc⟩ := (ih _ (o+1)).mp hrow
      exact ⟨by rw [cut_weight,hw]; omega,
        (cut_connected T c o (layer o _ (by omega)) (supp _ _)).mpr hc⟩
    · rintro ⟨hw, hc⟩
      have hlen : 2 ≤ s.length := by
        cases s with
        | nil => simp at hw; omega
        | cons t r =>
          cases r with
          | nil =>
            simp only [weight_cons, weight_nil, Nat.add_zero] at hw
            exact False.elim (singleton_disconnected T t o (by omega)
              (layer o _ (by omega)) (supp _ _) hc)
          | cons u r => simp
      obtain ⟨c, rfl⟩ := cut_of_length hlen
      rw [cut_weight] at hw
      have hrow : c.parent ∈ rows n := (ih _ (o+1)).mpr ⟨by omega,
        (cut_connected T c o (layer o _ (by omega)) (supp _ _)).mp hc⟩
      rw [next]
      exact List.mem_flatMap.mpr ⟨c.parent, hrow, List.mem_map.mpr ⟨c, cut_mem_parent c, rfl⟩⟩

private theorem size_zero {t : Forest} (h : t.size = 0) : t = .nil := by
  cases t with
  | nil => rfl
  | node t r => simp [size] at h

private theorem size_one {t : Forest} (h : t.size = 1) : t = .node .nil .nil := by
  cases t with
  | nil => simp [size] at h
  | node t r =>
    simp only [size] at h
    rw [size_zero (by omega : t.size = 0), size_zero (by omega : r.size = 0)]

private theorem weight_zero {s : List Forest} (h : weight s = 0) : s = [] := by
  cases s with
  | nil => rfl
  | cons t r => simp at h

private theorem weight_one {s : List Forest} (h : weight s = 1) : s = [.nil] := by
  cases s with
  | nil => simp at h
  | cons t r =>
    rw [weight_cons] at h
    rw [size_zero (by omega : t.size = 0), weight_zero (by omega : weight r = 0)]

private theorem weight_two {s : List Forest} (h : weight s = 2) :
    s = [.nil, .nil] ∨ s = [.node .nil .nil] := by
  cases s with
  | nil => simp at h
  | cons t r =>
    rw [weight_cons] at h
    by_cases h0 : weight r = 0
    · right
      rw [weight_zero h0, size_one (by omega : t.size = 1)]
    · left
      rw [weight_one (by omega : weight r = 1), size_zero (by omega : t.size = 0)]
private theorem single_connected (o : ℕ) : connectedWith rainbow [.nil] o := by
  let E := edges [.nil] o ∪ rainbow o (weight [.nil])
  have he : Path E o (o+1) := .rel _ _ (by simp [E, edges, fromRoots, topEdges, size])
  have hs (x : ℕ) (hx : interval o (weight [.nil]) x) : Path E o x := by
    simp only [weight_cons, weight_nil, size, interval] at hx
    rcases (by omega : x=o ∨ x=o+1) with rfl | rfl
    · exact .refl _
    · exact he
  intro x y hx hy
  exact .trans _ _ _ (.symm _ _ (hs x hx)) (hs y hy)

private theorem nested_connected (o : ℕ) : connectedWith twoShort [.node .nil .nil] o := by
  let E := edges [.node .nil .nil] o ∪ twoShort o (weight [.node .nil .nil])
  have h01 : Path E o (o+1) := .rel _ _ (by
    right; simp [twoShort, weight, size])
  have h12 : Path E (o+1) (o+2) := .rel _ _ (by
    left; simp [edges, fromRoots, topEdges, size])
  have h03 : Path E o (o+3) := .rel _ _ (by
    left; simp [edges, fromRoots, topEdges, size])
  have hs (x : ℕ) (hx : interval o (weight [.node .nil .nil]) x) : Path E o x := by
    simp only [weight_cons, weight_nil, size, interval] at hx
    rcases (by omega : x=o ∨ x=o+1 ∨ x=o+2 ∨ x=o+3) with rfl | rfl | rfl | rfl
    · exact .refl _
    · exact h01
    · exact .trans _ _ _ h01 h12
    · exact h03
  intro x y hx hy
  exact .trans _ _ _ (.symm _ _ (hs x hx)) (hs y hy)

private theorem adjacent_disconnected (o : ℕ) : ¬ connectedWith twoShort [.nil,.nil] o := by
  intro hc
  let P (x : ℕ) := x=o ∨ x=o+1
  have hedge (x y : ℕ) (h : (x,y) ∈ edges [.nil,.nil] o ∪ twoShort o (weight [.nil,.nil])) :
      P x ↔ P y := by
    simp [edges, fromRoots, topEdges, size, weight, twoShort, rainbow] at h
    dsimp [P]
    omega
  have hp := hc o (o+2) (by simp [interval, size]) (by simp [interval,size])
  have hbad := (path_invariant P hedge hp).mp (Or.inl rfl)
  dsimp [P] at hbad
  omega

theorem ordinary_enumeration (n : ℕ) (s : List Forest) (o : ℕ) :
    s ∈ layouts n ↔ weight s = n+1 ∧ connectedAt s o := by
  apply enumerate rainbow layouts 1 (by decide) (fun _ => rfl) (fun o k _ => rainbow_outer o k)
    (fun _ _ _ _ => rainbow_support) _ n s o
  intro s o
  constructor
  · simp only [layouts, List.mem_singleton]
    rintro rfl
    exact ⟨rfl, single_connected o⟩
  · intro h
    rw [weight_one h.1]
    simp [layouts]

theorem doubled_enumeration (n : ℕ) (s : List Forest) (o : ℕ) :
    s ∈ doubled n ↔ weight s = n+2 ∧ connectedWith twoShort s o := by
  apply enumerate twoShort doubled 2 (by decide) (fun _ => rfl) twoShort_outer
    (fun _ _ _ _ => twoShort_support) _ n s o
  intro s o
  constructor
  · simp only [doubled, List.mem_singleton]
    rintro rfl
    exact ⟨rfl, nested_connected o⟩
  · rintro ⟨hw,hc⟩
    rcases weight_two hw with rfl | rfl
    · exact False.elim (adjacent_disconnected o hc)
    · simp [doubled]

/-- Orientations of matching edges are irrelevant to the path relation. -/
abbrev Link (E : Set (ℕ × ℕ)) (x y : ℕ) := (x,y) ∈ E ∨ (y,x) ∈ E

abbrev MapsEdges (f : ℕ → ℕ) (E F : Set (ℕ × ℕ)) := ∀ x y, (x,y) ∈ E → Link F (f x) (f y)

private theorem within_surj {I J : ℕ → Prop} {E F : Set (ℕ × ℕ)} (f : ℕ → ℕ)
    (hm : MapsEdges f E F) (hs : ∀ y, J y → ∃ x, I x ∧ f x = y) :
    Within I E → Within J F := by
  intro h x y hx hy
  obtain ⟨a,ha,rfl⟩ := hs x hx
  obtain ⟨b,hb,rfl⟩ := hs y hy
  apply path_map f _ (h a b ha hb)
  intro u v he
  rcases hm u v he with h | h
  · exact .rel _ _ h
  · exact .symm _ _ (.rel _ _ h)

private theorem maps_union {f : ℕ → ℕ} {A B C D : Set (ℕ × ℕ)}
    (h : MapsEdges f A C) (g : MapsEdges f B D) : MapsEdges f (A∪B) (C∪D) := by
  intro x y hxy
  rcases hxy with hxy | hxy
  · rcases h x y hxy with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
  · rcases g x y hxy with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

def mapEdgeSet (f : ℕ → ℕ) (E : Set (ℕ × ℕ)) : Set (ℕ × ℕ) :=
  (fun p => (f p.1, f p.2)) '' E

@[simp] private theorem mapEdge_union (f : ℕ → ℕ) (A B : Set (ℕ × ℕ)) :
    mapEdgeSet f (A∪B) = mapEdgeSet f A ∪ mapEdgeSet f B := Set.image_union ..

private theorem top_shift (t : Forest) (o d : ℕ) :
    mapEdgeSet (fun x => x+d) (topEdges t o) = topEdges t (o+d) := by
  induction t generalizing o with
  | nil => simp [topEdges, mapEdgeSet]
  | node t r iht ihr =>
    simp only [topEdges, mapEdge_union, iht, ihr]
    simp only [mapEdgeSet, Set.image_singleton]
    ring_nf

private theorem edges_shift (s : List Forest) (o d : ℕ) :
    mapEdgeSet (fun x => x+d) (edges s o) = edges s (o+d) := top_shift _ _ _

def rotL : List Forest → List Forest
  | [] => []
  | u :: r => u.roots ++ [fromRoots r]

def rotR (s : List Forest) : List Forest :=
  if h : s = [] then [] else fromRoots s.dropLast :: (s.getLast h).roots

@[simp] private theorem weight_rotL (s : List Forest) : weight (rotL s) = weight s := by
  cases s <;> simp [rotL] <;> omega

@[simp] private theorem rotR_rotL (s : List Forest) : rotR (rotL s) = s := by
  cases s with
  | nil => simp [rotL,rotR]
  | cons u r => simp [rotL,rotR,fromRoots_roots,roots_fromRoots]

@[simp] private theorem rotL_rotR (s : List Forest) : rotL (rotR s) = s := by
  by_cases h : s = []
  · simp [h,rotL,rotR]
  · simp [rotR,h,rotL,roots_fromRoots,fromRoots_roots]
    exact List.dropLast_concat_getLast h

@[simp] private theorem weight_rotR (s : List Forest) : weight (rotR s) = weight s := by
  exact (weight_rotL (rotR s)).symm.trans (congrArg weight (rotL_rotR s))

def rotPointL (M x : ℕ) : ℕ := if x = 0 then 2*M-1 else x-1
def rotPointR (M x : ℕ) : ℕ := if x + 1 = 2*M then 0 else x+1

private theorem rotPoint_inverses {M : ℕ} (hM : 0 < M) {x : ℕ} (hx : x < 2*M) :
    rotPointL M (rotPointR M x) = x ∧ rotPointR M (rotPointL M x) = x ∧
    rotPointL M x < 2*M ∧ rotPointR M x < 2*M := by
  have e1 : 2*M-1+1=2*M := by omega
  have e2 : 1 ≠ 2*M := by omega
  by_cases h0 : x=0
  · subst x
    simp [rotPointL, rotPointR, e1, e2] <;> omega
  · have e3 : x-1+1 ≠ 2*M := by omega
    by_cases hlast : x+1=2*M
    · simp [rotPointL,rotPointR,h0,hlast,e3,e1] <;> omega
    · simp [rotPointL,rotPointR,h0,hlast,e3,e1] <;> omega

private theorem rotation_decomp (s : List Forest) (hs : s ≠ []) :
    ∃ a : ℕ, ∃ E : Set (ℕ × ℕ),
      a < 2*weight s-1 ∧
      (∀ x y, (x,y) ∈ E → x < 2*weight s-1 ∧ y < 2*weight s-1) ∧
      edges s 0 = mapEdgeSet (fun x => x+1) E ∪ {(0,a+1)} ∧
      edges (rotL s) 0 = E ∪ {(a,2*weight s-1)} := by
  cases s with
  | nil => contradiction
  | cons t r =>
    let a := 2*t.size
    let E := topEdges t 0 ∪ edges r (a+1)
    refine ⟨a,E,?_,?_,?_,?_⟩
    · dsimp [a]; omega
    · intro x y h
      rw [weight_cons]
      rcases h with h | h
      · have := top_support t 0 h
        omega
      · have hh := edges_support h
        dsimp [interval,a] at hh
        omega
    · simp only [E, mapEdge_union, top_shift, top_fromRoots, edges_cons, Nat.zero_add, a]
      ring_nf
      ac_rfl
    · simp only [rotL, edges_append, edges_roots, weight_roots, Nat.zero_add, edges_cons,
        edges_nil, Set.union_empty, top_fromRoots, size_fromRoots, weight_cons,a,E]
      rw [show 2*(t.size+1+weight r)-1 = 2*t.size+2*weight r+1 by omega]
      ac_rfl

private theorem maps_rotation (s : List Forest) (hs : s ≠ []) :
    MapsEdges (rotPointL (weight s)) (edges s 0) (edges (rotL s) 0) ∧
    MapsEdges (rotPointR (weight s)) (edges (rotL s) 0) (edges s 0) := by
  obtain ⟨a,E,ha,hE,hOld,hNew⟩ := rotation_decomp s hs
  rw [hOld,hNew]
  constructor
  · intro x y h
    rcases h with h | h
    · obtain ⟨⟨u,v⟩,h,eq⟩ := h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      left; left
      simpa [rotPointL] using h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      right; right; simp [rotPointL]
  · intro x y h
    rcases h with h | h
    · have hh := hE x y h
      have hx : x+1 ≠ 2*weight s := by omega
      have hy : y+1 ≠ 2*weight s := by omega
      left; left
      exact ⟨(x,y),h,by simp [rotPointR,hx,hy]⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      right; right
      have h1 : x+1 ≠ 2*weight s := by omega
      have h2 : 2*weight s-1+1 = 2*weight s := by omega
      simp [rotPointR,h1,h2]

abbrev Paired (s l : List Forest) :=
  Within (interval 0 (weight s)) (edges s 0 ∪ edges l 0)

private theorem paired_rotate (s l : List Forest) (hs : 0 < weight s) (hw : weight l = weight s) :
    Paired (rotL s) (rotL l) ↔ Paired s l := by
  have hs' : s ≠ [] := by rintro rfl; simp at hs
  have hl' : l ≠ [] := by rintro rfl; simp at hw; omega
  obtain ⟨sL,sR⟩ := maps_rotation s hs'
  obtain ⟨lL,lR⟩ := maps_rotation l hl'
  rw [hw] at lL lR
  dsimp [Paired]
  rw [weight_rotL]
  constructor
  · apply within_surj _ (maps_union sR lR)
    intro x hx
    have h := rotPoint_inverses (x:=x) hs (by simpa using hx.2)
    exact ⟨rotPointL (weight s) x, ⟨Nat.zero_le _, by simpa using h.2.2.1⟩, h.2.1⟩
  · apply within_surj _ (maps_union sL lL)
    intro x hx
    have h := rotPoint_inverses (x:=x) hs (by simpa using hx.2)
    exact ⟨rotPointR (weight s) x, ⟨Nat.zero_le _, by simpa using h.2.2.2⟩, h.1⟩

private theorem paired_iter (s l : List Forest) (k : ℕ) (hs : 0 < weight s) (hw : weight l = weight s) :
    Paired (rotL^[k] s) (rotL^[k] l) ↔ Paired s l := by
  induction k generalizing s l with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact (ih _ _ (by simpa using hs) (by simpa using hw)).trans (paired_rotate s l hs hw)

def wrap (s : List Forest) : List Forest := [fromRoots s]

def chain : ℕ → List Forest
  | 0 => []
  | n+1 => wrap (chain n)

def shortLower (m : ℕ) : List Forest := wrap^[m] [.nil,.nil]
def preLower (m : ℕ) : List Forest := wrap (chain m ++ [.nil])

@[simp] private theorem weight_wrap (s : List Forest) : weight (wrap s) = weight s + 1 := by
  simp [wrap]

@[simp] private theorem weight_chain (n : ℕ) : weight (chain n) = n := by
  induction n <;> simp [chain, *]

@[simp] private theorem weight_wraps (s : List Forest) (n : ℕ) :
    weight (wrap^[n] s) = weight s + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', weight_wrap, ih]; omega

@[simp] private theorem weight_shortLower (m : ℕ) : weight (shortLower m) = m+2 := by
  simp [shortLower, size]; omega

@[simp] private theorem weight_preLower (m : ℕ) : weight (preLower m) = m+2 := by
  simp [preLower, size]

private theorem edges_wrap (s : List Forest) (o : ℕ) :
    edges (wrap s) o = {(o,o+2*weight s+1)} ∪ edges s (o+1) := by
  simp [wrap,edges_cons]

private theorem edges_chain (m o : ℕ) : edges (chain m) o = rainbow o m := by
  induction m generalizing o with
  | zero =>
    ext ⟨x,y⟩
    simp [chain,rainbow]
    omega
  | succ m ih =>
    rw [chain,edges_wrap,weight_chain,ih,rainbow_outer]
    exact Set.union_comm _ _

private theorem edges_shortLower (m o : ℕ) : edges (shortLower m) o = twoShort o (m+2) := by
  induction m generalizing o with
  | zero =>
    ext ⟨x,y⟩
    simp [shortLower,edges,fromRoots,topEdges,size,twoShort,rainbow]
    omega
  | succ m ih =>
    rw [show shortLower (m+1) = wrap (shortLower m) from Function.iterate_succ_apply' wrap m _]
    change edges (wrap (shortLower m)) o = twoShort o ((m+2)+1)
    rw [edges_wrap, weight_shortLower, ih,twoShort_outer o (m+2) (by omega)]
    exact Set.union_comm _ _

private theorem rotate_chain (k : ℕ) (s : List Forest) :
    rotL^[k] (chain k ++ s) = wrap^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    simpa only [chain,wrap,List.singleton_append,rotL,roots_fromRoots] using ih (wrap s)

private theorem rotate_preLower (m : ℕ) : rotL^[m+1] (preLower m) = shortLower m := by
  rw [Function.iterate_succ_apply]
  simpa [preLower,shortLower,wrap,rotL,roots_fromRoots,List.append_assoc,fromRoots] using
    rotate_chain m [.nil,.nil]

private def lowerCore (m : ℕ) : Set (ℕ × ℕ) := {(0,2*m+3)} ∪ rainbow 1 m

private theorem edges_preLower (m : ℕ) :
    edges (preLower m) 0 = lowerCore m ∪ {(2*m+1,2*m+2)} := by
  simp only [preLower,edges_wrap,weight_append,weight_chain,weight_cons,weight_nil,size,
    edges_append,edges_chain,edges_cons,topEdges,edges_nil,Set.union_empty, Nat.zero_add,
    lowerCore]
  ring_nf
  ac_rfl

private theorem insert_form (t : Forest) (r : List Forest) :
    secondShort (.node .nil t :: r) = 1 := by
  rfl

private theorem short_form {s : List Forest} (h : secondShort s = 1) :
    ∃ t r, s = .node .nil t :: r := by
  cases s with
  | nil => simp [secondShort] at h
  | cons u r =>
    cases u with
    | nil => simp [secondShort,roots,firstShort] at h
    | node c t =>
      cases c with
      | nil => exact ⟨t,r,rfl⟩
      | node c d => simp [secondShort,roots,firstShort,rootLeaf] at h

def insertShort : List Forest → List Forest
  | [] => []
  | t::r => .node .nil t :: r

def removeShort : List Forest → List Forest
  | .node .nil t :: r => t::r
  | _ => []

private theorem insert_remove {s : List Forest} (h : secondShort s = 1) :
    insertShort (removeShort s) = s := by
  obtain ⟨t,r,rfl⟩ := short_form h
  rfl

private theorem remove_insert (s : List Forest) : removeShort (insertShort s) = s := by
  cases s <;> rfl

private theorem weight_insert {s : List Forest} (h : s ≠ []) :
    weight (insertShort s) = weight s+1 := by
  cases s <;> simp_all [insertShort,size] <;> omega

/-- Put back positions 1 and 2, leaving the first boundary position fixed. -/
private def gap (x : ℕ) : ℕ := if x = 0 then 0 else x+2
private def ungap (x : ℕ) : ℕ := x-2

@[simp] private theorem ungap_gap (x : ℕ) : ungap (gap x) = x := by
  by_cases h : x = 0 <;> simp [gap,ungap,h]

@[simp] private theorem mapEdge_singleton (f : ℕ → ℕ) (a b : ℕ) :
    mapEdgeSet f {(a,b)} = {(f a,f b)} := Set.image_singleton

private theorem map_gap_pos {E : Set (ℕ × ℕ)}
    (hp : ∀ x y, (x,y) ∈ E → 0 < x ∧ 0 < y) :
    mapEdgeSet gap E = mapEdgeSet (fun x => x+2) E := by
  apply Set.image_congr
  rintro ⟨x,y⟩ he
  obtain ⟨hx,hy⟩ := hp x y he
  simp [gap, Nat.ne_of_gt hx, Nat.ne_of_gt hy]

private theorem gap_top (t : Forest) (o : ℕ) (ho : 0 < o) :
    mapEdgeSet gap (topEdges t o) = topEdges t (o+2) := by
  rw [map_gap_pos, top_shift]
  intro x y h
  have := top_support t o h
  omega

private theorem gap_edges (s : List Forest) (o : ℕ) (ho : 0 < o) :
    mapEdgeSet gap (edges s o) = edges s (o+2) := gap_top _ _ ho

private theorem gap_insert (s : List Forest) (hs : s ≠ []) :
    edges (insertShort s) 0 = mapEdgeSet gap (edges s 0) ∪ {(1,2)} := by
  cases s with
  | nil => contradiction
  | cons t r =>
    simp only [insertShort, edges_cons,Nat.zero_add, mapEdge_union, mapEdge_singleton,
      gap_top t 1 (by decide), gap_edges r (2 * size t + 2) (by omega), topEdges, size, Set.union_empty]
    simp only [gap, Nat.add_eq_zero_iff, Nat.reduceEqDiff, and_false, ↓reduceIte]
    ring_nf
    ac_rfl

private theorem gap_core (m : ℕ) :
    mapEdgeSet gap (lowerCore m) = {(0,2*m+5)} ∪ rainbow 3 m := by
  rw [lowerCore, mapEdge_union, mapEdge_singleton, ← edges_chain m 1, gap_edges _ _ (by decide), edges_chain]
  simp [gap]

private theorem rainbow_expanded (m : ℕ) :
    rainbow 0 (m+3) = mapEdgeSet gap (lowerCore m) ∪ {(1,2*m+4),(2,2*m+3)} := by
  rw [gap_core]
  ext ⟨x,y⟩
  simp only [rainbow,Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

private theorem within_map {I : ℕ → Prop} {E : Set (ℕ × ℕ)} (f g : ℕ → ℕ)
    (hgf : Function.LeftInverse g f) :
    Within (fun y => ∃ x, I x ∧ f x = y) (mapEdgeSet f E) ↔ Within I E := by
  constructor
  · apply within_surj g
    · intro a b he
      obtain ⟨⟨x,y⟩,h,eq⟩ := he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      left
      simpa only [hgf x, hgf y] using h
    · intro x hx
      exact ⟨f x, ⟨x,hx,rfl⟩, hgf x⟩
  · apply within_surj f
    · intro a b h
      exact Or.inl ⟨(a,b),h,rfl⟩
    · exact fun _ hy => hy

private theorem within_links {I : ℕ → Prop} {E F : Set (ℕ × ℕ)}
    (h : ∀ x y, Link E x y ↔ Link F x y) : Within I E ↔ Within I F := by
  constructor
  · exact within_surj id (fun x y he => (h x y).mp (Or.inl he)) (fun y hy => ⟨y,hy,rfl⟩)
  · exact within_surj id (fun x y he => (h x y).mpr (Or.inl he)) (fun y hy => ⟨y,hy,rfl⟩)

private theorem gap_image (m y : ℕ) :
    (∃ x, interval 0 (m+2) x ∧ gap x = y) ↔ y=0 ∨ (3 ≤ y ∧ y < 2*m+6) := by
  constructor
  · rintro ⟨x,h,rfl⟩
    dsimp [gap,interval] at *
    split_ifs <;> omega
  · rintro (rfl | ⟨hy1,hy2⟩)
    · exact ⟨0, by simp [interval], by simp [gap]⟩
    · refine ⟨y-2,?_,?_⟩
      · dsimp [interval]; omega
      · dsimp [gap]; split_ifs <;> omega

private theorem surgery (m : ℕ) (s : List Forest) (hw : weight s = m+2) :
    connectedAt (insertShort s) 0 ↔ Paired s (preLower m) := by
  have hs : s ≠ [] := by rintro rfl; simp at hw
  let J := interval 0 (m+2)
  let I : ℕ → Prop := fun y => ∃ x, J x ∧ gap x = y
  let S := edges s 0 ∪ lowerCore m
  let E := mapEdgeSet gap S
  have hI (y : ℕ) : I y ↔ y=0 ∨ (3≤y ∧ y<2*m+6) := gap_image m y
  have hInt : interval 0 (m+3) = (fun y => I y ∨ y=1 ∨ y=2) := by
    funext y
    apply propext
    rw [hI]
    dsimp [interval]; omega
  have hsup (x y : ℕ) (h : (x,y) ∈ E) : I x ∧ I y := by
    obtain ⟨⟨u,v⟩, he, eq⟩ := h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have huv : J u ∧ J v := by
      rcases he with ht | hl
      · simpa only [hw,J] using edges_support ht
      · have hc : (u,v) ∈ edges (preLower m) 0 := by rw [edges_preLower]; exact Or.inl hl
        simpa only [weight_preLower,J] using edges_support hc
    exact ⟨⟨u,huv.1,rfl⟩,⟨v,huv.2,rfl⟩⟩
  have hc := contract I E (L:=1) (R:=2) (a:=2*m+4) (b:=2*m+3)
    (by rw [hI]; omega) (by rw [hI]; omega) (by decide)
    (by rw [hI]; omega) (by rw [hI]; omega) hsup
  have hold : edges (insertShort s) 0 ∪ rainbow 0 (weight (insertShort s)) =
      E ∪ {(1,2*m+4),(2,2*m+3),(1,2)} := by
    rw [gap_insert _ hs, weight_insert hs, hw, rainbow_expanded]
    dsimp [E,S]; rw [mapEdge_union]
    ext z
    simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
  have hnew : mapEdgeSet gap (edges s 0 ∪ edges (preLower m) 0) = E ∪ {(2*m+3,2*m+4)} := by
    rw [edges_preLower, ← Set.union_assoc, mapEdge_union, mapEdge_singleton]
    simp only [gap, Nat.add_eq_zero_iff, Nat.reduceEqDiff, and_false, ↓reduceIte]
    rfl
  change Within (interval 0 (weight (insertShort s))) _ ↔ Within (interval 0 (weight s)) _
  rw [hold, weight_insert hs, hw, hInt]
  change _ ↔ Within J _
  rw [← within_map (I:=J) (E:=edges s 0 ∪ edges (preLower m) 0) gap ungap ungap_gap, hnew]
  exact Iff.trans (within_links (by
    intro x y
    simp only [Link,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
    tauto)) (hc.trans (within_links (by
      intro x y
      simp only [Link,Set.mem_union,Set.mem_singleton_iff,Prod.mk.injEq]
      tauto)))

@[simp] private theorem iter_lr (k : ℕ) (s : List Forest) :
    rotL^[k] (rotR^[k] s) = s :=
  Function.LeftInverse.iterate rotL_rotR k s

@[simp] private theorem iter_rl (k : ℕ) (s : List Forest) :
    rotR^[k] (rotL^[k] s) = s :=
  Function.LeftInverse.iterate rotR_rotL k s

@[simp] private theorem weight_rotLs (k : ℕ) (s : List Forest) :
    weight (rotL^[k] s) = weight s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', weight_rotL, ih]

@[simp] private theorem weight_rotRs (k : ℕ) (s : List Forest) :
    weight (rotR^[k] s) = weight s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', weight_rotR, ih]

private theorem moved (m : ℕ) (s : List Forest) (hw : weight s = m+2) :
    connectedAt (insertShort s) 0 ↔ connectedWith twoShort (rotL^[m+1] s) 0 := by
  apply (surgery m s hw).trans
  apply (paired_iter s (preLower m) (m+1) (by omega) (by simpa using hw.symm)).symm.trans
  rw [rotate_preLower]
  unfold Paired connectedWith Within
  rw [edges_shortLower, weight_rotLs, hw]

private theorem inserted_short {s : List Forest} (hs : s ≠ []) :
    secondShort (insertShort s) = 1 := by
  cases s with
  | nil => contradiction
  | cons t r => exact insert_form t r

private theorem removed_weight (m : ℕ) (t : List Forest)
    (hw : weight t = m+3) (hf : secondShort t = 1) :
    weight (removeShort t) = m+2 := by
  obtain ⟨u,r,rfl⟩ := short_form hf
  change weight (u::r) = _
  simp only [weight_cons,size] at *
  omega

/-- Rotate the two short lower arches into position, then insert the short upper arch. -/
theorem ford_bijection (m : ℕ) : Nonempty
    ({s : List Forest // weight s = m+2 ∧ connectedWith twoShort s 0} ≃
     {s : List Forest // weight s = m+3 ∧ connectedAt s 0 ∧ secondShort s = 1}) := by
  refine ⟨{
    toFun := fun a => ⟨insertShort (rotR^[m+1] a.val), ?_⟩
    invFun := fun b => ⟨rotL^[m+1] (removeShort b.val), ?_⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · have hw : weight (rotR^[m+1] a.val) = m+2 := by simp [a.property.1]
    have hs : rotR^[m+1] a.val ≠ [] := by
      intro he
      rw [he, weight_nil] at hw
      omega
    refine ⟨by rw [weight_insert hs, hw], (moved m _ hw).mpr ?_, inserted_short hs⟩
    simpa only [iter_lr] using a.property.2
  · have hw := removed_weight m b.val b.property.1 b.property.2.2
    refine ⟨by simpa only [weight_rotLs] using hw, (moved m _ hw).mp ?_⟩
    simpa only [insert_remove b.property.2.2] using b.property.2.1
  · intro a
    apply Subtype.ext
    exact (congrArg (rotL^[m+1]) (remove_insert _)).trans (iter_lr _ _)
  · intro b
    apply Subtype.ext
    exact (congrArg insertShort (iter_rl _ _)).trans (insert_remove b.property.2.2)


end OMA.FordGeometry

theorem OMA.solution : type_of% @OMA.S_oeis_a354387.main :=
  OMA.FordCounting.main OMA.FordGeometry.ordinary_enumeration
    (fun n s => OMA.FordGeometry.doubled_enumeration n s 0) OMA.FordGeometry.ford_bijection
