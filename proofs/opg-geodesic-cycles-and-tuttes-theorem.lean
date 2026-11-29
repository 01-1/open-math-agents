import OMAStatements.S_opg_geodesic_cycles_and_tuttes_theorem
import Mathlib

-- Problem: Geodesic cycles and Tutte's theorem (Open Problem Garden).
-- Upstream: formal-conjectures statements/opg-geodesic-cycles-and-tuttes-theorem.lean:0 (declaration OMA.S_opg_geodesic_cycles_and_tuttes_theorem.main)
-- Credit: @npnelson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
A disproof. The graph is `K4` (vertices `cv 0 .. cv 3`) with a vertex `ap i` of degree three
placed in each face (`ap i` is joined to every `cv j` with `j ≠ i`). It is 3-connected, its
peripheral cycles are the twelve triangles `ap i, cv j, cv k`, and for every positive length
function some cycle is geodesic without being one of those triangles.

Tool: for a weight `χ` on the edges with values in `ZMod 2`, a shortest closed walk of odd
`χ`-weight is a geodesic cycle (a shortcut would split it into two shorter closed walks, one of
them odd).

Argument: suppose every geodesic cycle is peripheral. No triangle of `K4` is peripheral, so none
is geodesic, so each has an edge `e` joined by a walk shorter than `e`. Two different edges `e`
of `K4` arise. For such an edge, a shortest closed walk through `e` an odd number of times is a
face at `e`, so one of the two faces at `e` has its two spokes shorter than `e`; hence the other
face at `e` is longer than the 4-cycle `Z e` formed by the four spokes at `e`. Take the edge
with the shorter `Z`, and a weight `χ` that is odd exactly on the long face at each of the two
edges. `Z` is odd, so a shortest odd closed walk is a geodesic cycle no longer than `Z`, while
the only odd peripheral cycles are longer than `Z`.
-/

namespace GeoTutteProof

open SimpleGraph OMA.S_opg_geodesic_cycles_and_tuttes_theorem

section General

variable {V : Type} {G : SimpleGraph V}

/-- Sum of a weight over the edges of a walk. -/
def wsum {M : Type} [AddCommMonoid M] (f : Sym2 V → M) {u v : V} (p : G.Walk u v) : M :=
  (p.edges.map f).sum

theorem wsum_nil {M : Type} [AddCommMonoid M] (f : Sym2 V → M) (u : V) :
    wsum f (Walk.nil : G.Walk u u) = 0 := rfl

theorem wsum_cons {M : Type} [AddCommMonoid M] (f : Sym2 V → M) {u v w : V} (h : G.Adj u v)
    (p : G.Walk v w) : wsum f (Walk.cons h p) = f s(u, v) + wsum f p := by simp [wsum]

theorem wsum_append {M : Type} [AddCommMonoid M] (f : Sym2 V → M) {u v w : V} (p : G.Walk u v)
    (q : G.Walk v w) : wsum f (p.append q) = wsum f p + wsum f q := by
  simp [wsum, Walk.edges_append]

theorem wsum_reverse {M : Type} [AddCommMonoid M] (f : Sym2 V → M) {u v : V} (p : G.Walk u v) :
    wsum f p.reverse = wsum f p := by
  simp [wsum, Walk.edges_reverse, List.sum_reverse]

theorem wsum_nonneg {ℓ : Sym2 V → ℝ} (hpos : ∀ e ∈ G.edgeSet, 0 < ℓ e) {u v : V}
    (p : G.Walk u v) : 0 ≤ wsum ℓ p := by
  induction p with
  | nil => simp [wsum]
  | cons h p ih =>
    rw [wsum_cons]
    have := hpos _ ((SimpleGraph.mem_edgeSet G).mpr h)
    linarith

theorem le_wsum_of_mem {ℓ : Sym2 V → ℝ} (hpos : ∀ e ∈ G.edgeSet, 0 < ℓ e) {u v : V}
    (p : G.Walk u v) {e : Sym2 V} (he : e ∈ p.edges) : ℓ e ≤ wsum ℓ p := by
  induction p with
  | nil => simp at he
  | cons h p ih =>
    rw [wsum_cons]
    rw [Walk.edges_cons, List.mem_cons] at he
    have h1 := hpos _ ((SimpleGraph.mem_edgeSet G).mpr h)
    have h2 := wsum_nonneg hpos p
    rcases he with rfl | he
    · linarith
    · have := ih he
      linarith

theorem split_dup : ∀ {u v : V} (p : G.Walk u v), ¬ p.support.Nodup →
    ∃ (x : V) (q1 : G.Walk u x) (c : G.Walk x x) (q2 : G.Walk x v),
      p = q1.append (c.append q2) ∧ 0 < c.length := by
  intro u v p
  induction p with
  | nil => intro h; simp at h
  | cons h p ih =>
    intro hnd
    rw [Walk.support_cons, List.nodup_cons, not_and_or, not_not] at hnd
    rcases hnd with hmem | hnd
    · obtain ⟨a, b, rfl⟩ := Walk.mem_support_iff_exists_append.mp hmem
      exact ⟨_, Walk.nil, Walk.cons h a, b, by simp, by simp⟩
    · obtain ⟨x, q1, c, q2, rfl, hc⟩ := ih hnd
      exact ⟨x, Walk.cons h q1, c, q2, by simp, hc⟩

theorem path_edge {u v : V} (h : G.Adj v u) (q : G.Walk u v) (hq : q.support.Nodup)
    (he : s(v, u) ∈ q.edges) : q.edges = [s(u, v)] := by
  cases q with
  | nil => simp at he
  | cons h' q' =>
    rw [Walk.support_cons, List.nodup_cons] at hq
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd h1 h.ne
      · subst h1
        cases q' with
        | nil => simp
        | cons h'' r =>
          exfalso
          rw [Walk.support_cons, List.nodup_cons] at hq
          exact hq.2.1 r.end_mem_support
    · exact absurd (Walk.snd_mem_support_of_mem_edges q' he) hq.1

theorem odd_cycle {ℓ : Sym2 V → ℝ} (hpos : ∀ e ∈ G.edgeSet, 0 < ℓ e) (χ : Sym2 V → ZMod 2) :
    ∀ (n : ℕ) {v : V} (W : G.Walk v v), W.length ≤ n → wsum χ W ≠ 0 →
      ∃ (u : V) (C : G.Walk u u), C.IsCycle ∧ wsum χ C ≠ 0 ∧ wsum ℓ C ≤ wsum ℓ W := by
  intro n
  induction n with
  | zero =>
    intro v W hW hodd
    cases W with
    | nil => simp [wsum] at hodd
    | cons h q => simp at hW
  | succ n ih =>
    intro v W hW hodd
    cases W with
    | nil => simp [wsum] at hodd
    | @cons _ w _ h q =>
      rw [Walk.length_cons] at hW
      by_cases hq : q.support.Nodup
      · by_cases he : s(v, w) ∈ q.edges
        · exfalso
          apply hodd
          have h2 : wsum χ q = χ s(w, v) := by
            unfold wsum
            rw [path_edge h q hq he]
            simp
          rw [wsum_cons, h2, Sym2.eq_swap]
          exact CharTwo.add_self_eq_zero _
        · exact ⟨_, _, (Walk.cons_isCycle_iff q h).mpr ⟨(Walk.isPath_def q).mpr hq, he⟩, hodd,
            le_rfl⟩
      · obtain ⟨x, q1, c, q2, rfl, hc⟩ := split_dup q hq
        simp only [Walk.length_append] at hW
        have hh := hpos _ ((SimpleGraph.mem_edgeSet G).mpr h)
        have n1 := wsum_nonneg hpos q1
        have n2 := wsum_nonneg hpos q2
        have n3 := wsum_nonneg hpos c
        by_cases hcz : wsum χ c = 0
        · have hodd' : wsum χ (Walk.cons h (q1.append q2)) ≠ 0 := by
            intro h0
            apply hodd
            rw [wsum_cons, wsum_append] at h0
            rw [wsum_cons, wsum_append, wsum_append, hcz, zero_add]
            exact h0
          obtain ⟨u, C, hC, hCo, hCl⟩ := ih (Walk.cons h (q1.append q2))
            (by simp only [Walk.length_cons, Walk.length_append]; omega) hodd'
          refine ⟨u, C, hC, hCo, hCl.trans ?_⟩
          rw [wsum_cons, wsum_cons, wsum_append, wsum_append, wsum_append]
          linarith
        · obtain ⟨u, C, hC, hCo, hCl⟩ := ih c (by omega) hcz
          refine ⟨u, C, hC, hCo, hCl.trans ?_⟩
          rw [wsum_cons, wsum_append, wsum_append]
          linarith

theorem exists_min [Fintype V] [DecidableEq V] {ℓ : Sym2 V → ℝ}
    (hpos : ∀ e ∈ G.edgeSet, 0 < ℓ e) (χ : Sym2 V → ZMod 2) {v0 : V} (W0 : G.Walk v0 v0)
    (h0 : wsum χ W0 ≠ 0) :
    ∃ (v : V) (C : G.Walk v v), C.IsCycle ∧ wsum χ C ≠ 0 ∧ wsum ℓ C ≤ wsum ℓ W0 ∧
      ∀ (u : V) (W : G.Walk u u), wsum χ W ≠ 0 → wsum ℓ C ≤ wsum ℓ W := by
  let R : Set ℝ := {x | ∃ (v : V) (C : G.Walk v v), C.IsCycle ∧ wsum χ C ≠ 0 ∧ wsum ℓ C = x}
  have hfin : R.Finite := by
    apply (Set.finite_range (fun A : Finset (Sym2 V) => ∑ e ∈ A, ℓ e)).subset
    rintro x ⟨v, C, hC, -, rfl⟩
    exact ⟨C.edges.toFinset, List.sum_toFinset ℓ hC.isCircuit.isTrail.edges_nodup⟩
  have hne : R.Nonempty := by
    obtain ⟨u, C, hC, hCo, -⟩ := odd_cycle hpos χ W0.length W0 le_rfl h0
    exact ⟨_, u, C, hC, hCo, rfl⟩
  obtain ⟨x, ⟨v, C, hC, hCo, rfl⟩, hmin⟩ := Set.exists_min_image R id hfin hne
  have key : ∀ (u : V) (W : G.Walk u u), wsum χ W ≠ 0 → wsum ℓ C ≤ wsum ℓ W := by
    intro u W hW
    obtain ⟨u', C', hC', hCo', hl⟩ := odd_cycle hpos χ W.length W le_rfl hW
    exact (hmin _ ⟨u', C', hC', hCo', rfl⟩).trans hl
  exact ⟨v, C, hC, hCo, key _ W0 h0, key⟩

theorem wsum_eq_sum (ℓ : Sym2 V → ℝ) : ∀ {u v : V} (W : G.Walk u v),
    wsum ℓ W = ∑ k ∈ Finset.range W.length, ℓ s(W.getVert k, W.getVert (k + 1)) := by
  intro u v W
  induction W with
  | nil => simp [wsum]
  | cons h q ih =>
    rw [wsum_cons, Walk.length_cons, Finset.sum_range_succ', ih]
    simp only [Walk.getVert_cons_succ, Walk.getVert_zero]
    ring

theorem split2 (ℓ : Sym2 V → ℝ) : ∀ {u v : V} (W : G.Walk u v) (j : ℕ), j ≤ W.length →
    ∃ (B : G.Walk u (W.getVert j)) (Cc : G.Walk (W.getVert j) v), W = B.append Cc ∧
      wsum ℓ B = ∑ k ∈ Finset.range j, ℓ s(W.getVert k, W.getVert (k + 1)) := by
  intro u v W
  induction W with
  | nil =>
    intro j hj
    have h1 : j = 0 := by simpa using hj
    subst h1
    exact ⟨Walk.nil, Walk.nil, rfl, by rw [Finset.range_zero, Finset.sum_empty]; rfl⟩
  | cons h q ih =>
    intro j hj
    cases j with
    | zero =>
      exact ⟨Walk.nil, Walk.cons h q, rfl, by rw [Finset.range_zero, Finset.sum_empty]; rfl⟩
    | succ j =>
      obtain ⟨B, Cc, hq, hB⟩ := ih j (by simpa using hj)
      refine ⟨Walk.cons h B, Cc, congrArg (Walk.cons h) hq, (wsum_cons ℓ h B).trans ?_⟩
      rw [hB, Finset.sum_range_succ']
      simp only [Walk.getVert_cons_succ, Walk.getVert_zero]
      ring

theorem split3 (ℓ : Sym2 V → ℝ) : ∀ {u v : V} (W : G.Walk u v) (i j : ℕ), i ≤ j →
    j ≤ W.length →
    ∃ (A : G.Walk u (W.getVert i)) (B : G.Walk (W.getVert i) (W.getVert j))
      (Cc : G.Walk (W.getVert j) v), W = A.append (B.append Cc) ∧
      wsum ℓ B = ∑ k ∈ Finset.Ico i j, ℓ s(W.getVert k, W.getVert (k + 1)) := by
  intro u v W
  induction W with
  | nil =>
    intro i j hij hj
    have h1 : j = 0 := by simpa using hj
    subst h1
    have h2 : i = 0 := by omega
    subst h2
    exact ⟨Walk.nil, Walk.nil, Walk.nil, rfl, by rw [Finset.Ico_self, Finset.sum_empty]; rfl⟩
  | cons h q ih =>
    intro i j hij hj
    cases i with
    | zero =>
      obtain ⟨B, Cc, hW, hB⟩ := split2 ℓ (Walk.cons h q) j hj
      exact ⟨Walk.nil, B, Cc, hW, hB.trans (by rw [Finset.range_eq_Ico])⟩
    | succ i =>
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨A, B, Cc, hq, hB⟩ := ih i j (by omega) (by simpa using hj)
      refine ⟨Walk.cons h A, B, Cc, congrArg (Walk.cons h) hq, hB.trans ?_⟩
      rw [← Finset.sum_Ico_add' _ i j 1]
      simp only [Walk.getVert_cons_succ]

theorem geo_of_min {ℓ : Sym2 V → ℝ} (χ : Sym2 V → ZMod 2) {v : V} (C : G.Walk v v)
    (hodd : wsum χ C ≠ 0)
    (hmin : ∀ (u : V) (W : G.Walk u u), wsum χ W ≠ 0 → wsum ℓ C ≤ wsum ℓ W) :
    Geodesic ℓ C := by
  intro i j hij hj p
  by_contra hlt
  rw [not_le, lt_min_iff] at hlt
  obtain ⟨A, B, Cc, hC, hB⟩ := split3 ℓ C i j hij.le hj.le
  have htot : arc ℓ C 0 C.length = wsum ℓ C := by
    rw [wsum_eq_sum, Finset.range_eq_Ico]
    rfl
  have hB' : arc ℓ C i j = wsum ℓ B := hB.symm
  have hl : wsum ℓ C = wsum ℓ A + (wsum ℓ B + wsum ℓ Cc) := by
    have := congrArg (fun W => wsum ℓ W) hC
    simpa [wsum_append] using this
  have hx : wsum χ C = wsum χ A + (wsum χ B + wsum χ Cc) := by
    have := congrArg (fun W => wsum χ W) hC
    simpa [wsum_append] using this
  have hp1 : (p.edges.map ℓ).sum = wsum ℓ p := rfl
  rw [hp1, htot, hB'] at hlt
  by_cases h1 : wsum χ (B.append p.reverse) = 0
  · have h2 : wsum χ (Cc.append (A.append p)) ≠ 0 := by
      intro h2
      apply hodd
      rw [wsum_append, wsum_reverse] at h1
      rw [wsum_append, wsum_append] at h2
      have e1 : wsum χ B = wsum χ p := by
        have := CharTwo.add_self_eq_zero (wsum χ p)
        linear_combination h1 - this
      rw [hx, e1]
      linear_combination h2
    have := hmin _ _ h2
    rw [wsum_append, wsum_append] at this
    linarith [hlt.1]
  · have := hmin _ _ h1
    rw [wsum_append, wsum_reverse] at this
    linarith [hlt.2]

end General

/-! ### The graph -/

/-- The four vertices of `K4`. -/
def cv (x : Fin 4) : Fin 8 := Fin.castLE (by decide) x

/-- The vertex placed in the face of `K4` opposite to `cv x`. -/
def ap (x : Fin 4) : Fin 8 := Fin.natAdd 4 x

/-- `K4` with a vertex of degree three in each face. -/
def G8 : SimpleGraph (Fin 8) where
  Adj a b := (a.val < 4 ∧ b.val < 4 ∧ a ≠ b) ∨ (a.val < 4 ∧ 4 ≤ b.val ∧ b.val ≠ a.val + 4) ∨
    (4 ≤ a.val ∧ b.val < 4 ∧ a.val ≠ b.val + 4)
  symm := ⟨fun a b => by revert a b; decide⟩
  loopless := ⟨fun a => by revert a; decide⟩

instance : DecidableRel G8.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val < 4 ∧ b.val < 4 ∧ a ≠ b) ∨
    (a.val < 4 ∧ 4 ≤ b.val ∧ b.val ≠ a.val + 4) ∨ (4 ≤ a.val ∧ b.val < 4 ∧ a.val ≠ b.val + 4)))

/-- The smaller of the two indices different from `i` and `l`. -/
def lo (i l : Fin 4) : Fin 4 := if 0 ≠ i ∧ 0 ≠ l then 0 else if 1 ≠ i ∧ 1 ≠ l then 1 else 2

/-- The larger of the two indices different from `i` and `l`. -/
def hi (i l : Fin 4) : Fin 4 := if 3 ≠ i ∧ 3 ≠ l then 3 else if 2 ≠ i ∧ 2 ≠ l then 2 else 1

/-- The edge of `K4` avoiding `cv i` and `cv l`. -/
def ce (i l : Fin 4) : Sym2 (Fin 8) := s(cv (lo i l), cv (hi i l))

/-- First spoke of the face `(i, l)`. -/
def s1 (i l : Fin 4) : Sym2 (Fin 8) := s(ap i, cv (lo i l))

/-- Second spoke of the face `(i, l)`. -/
def s2 (i l : Fin 4) : Sym2 (Fin 8) := s(ap i, cv (hi i l))

/-- The edges of the face `(i, l)`: the triangle on `ap i` and the edge `ce i l`. -/
def faceL (i l : Fin 4) : List (Sym2 (Fin 8)) := [ce i l, s1 i l, s2 i l]

/-- The vertices of the face `(i, l)`. -/
def faceV (i l : Fin 4) : Finset (Fin 8) := {ap i, cv (lo i l), cv (hi i l)}

/-- The triangle of `K4` avoiding `cv m`. -/
def coreV (m : Fin 4) : Finset (Fin 8) := Finset.univ.filter (fun v : Fin 8 => v.val < 4 ∧ v ≠ cv m)

/-- Edges crossed by a path in the dual graph from the face `(0, 1)` to the face `(i, l)`. -/
def pth : Fin 4 → Fin 4 → List (Sym2 (Fin 8))
  | 0, 2 => [s(cv 3, ap 0)]
  | 0, 3 => [s(cv 2, ap 0)]
  | 1, 0 => [s(cv 2, cv 3)]
  | 1, 2 => [s(cv 2, cv 3), s(cv 3, ap 1)]
  | 1, 3 => [s(cv 2, cv 3), s(cv 2, ap 1)]
  | 2, 0 => [s(cv 3, ap 0), s(cv 1, cv 3)]
  | 2, 1 => [s(cv 2, cv 3), s(cv 3, ap 1), s(cv 0, cv 3)]
  | 2, 3 => [s(cv 3, ap 0), s(cv 1, cv 3), s(cv 1, ap 2)]
  | 3, 0 => [s(cv 2, ap 0), s(cv 1, cv 2)]
  | 3, 1 => [s(cv 2, cv 3), s(cv 2, ap 1), s(cv 0, cv 2)]
  | 3, 2 => [s(cv 2, ap 0), s(cv 1, cv 2), s(cv 1, ap 3)]
  | _, _ => []

/-- A weight that is odd exactly on the faces `(0, 1)` and `(i, l)`. -/
def chi (i l : Fin 4) (e : Sym2 (Fin 8)) : ZMod 2 := if e ∈ pth i l then 1 else 0

/-- A weight that is odd exactly on the faces `(i, l)` and `(i', l')`. -/
def chi2 (i l i' l' : Fin 4) (e : Sym2 (Fin 8)) : ZMod 2 := chi i l e + chi i' l' e

/-! ### Finite facts about the graph -/

theorem adj_cc : ∀ x y : Fin 4, x ≠ y → G8.Adj (cv x) (cv y) := by decide

theorem adj_face : ∀ i l : Fin 4, i ≠ l →
    G8.Adj (cv (lo i l)) (ap i) ∧ G8.Adj (ap i) (cv (hi i l)) ∧ G8.Adj (cv (hi i l)) (ap l) ∧
      G8.Adj (ap l) (cv (lo i l)) ∧ G8.Adj (cv (hi i l)) (cv (lo i l)) := by decide

theorem ce_comm : ∀ i l : Fin 4, ce l i = ce i l := by decide

theorem quad_edges : ∀ i l : Fin 4, s(cv (lo i l), ap i) = s1 i l ∧
    s(ap i, cv (hi i l)) = s2 i l ∧ s(cv (hi i l), ap l) = s2 l i ∧
      s(ap l, cv (lo i l)) = s1 l i := by decide

theorem faceL_nodup : ∀ i l : Fin 4, i ≠ l → (faceL i l).Nodup := by decide

theorem face_edges : ∀ i l : Fin 4, i ≠ l → ∀ x y : Fin 8, G8.Adj x y → x ∈ faceV i l →
    y ∈ faceV i l → s(x, y) ∈ faceL i l := by decide

theorem face_of_edge : ∀ i l i' l' : Fin 4, i ≠ l → i' ≠ l' → ce i l ∈ faceL i' l' →
    (i' = i ∧ l' = l) ∨ (i' = l ∧ l' = i) := by decide

theorem core_aux : ∀ m : Fin 4, ap m ∉ coreV m ∧ cv m ∉ coreV m ∧ ap m ≠ cv m ∧
    ∀ w : Fin 8, G8.Adj (ap m) w → w ∈ coreV m := by decide

theorem tri_aux : ∀ x y z : Fin 4, x ≠ y → y ≠ z → z ≠ x →
    [cv y, cv z, cv x].Nodup ∧ s(cv x, cv y) ∉ [s(cv y, cv z), s(cv z, cv x)] ∧
    ∃ m : Fin 4, cv m ≠ cv x ∧ cv m ≠ cv y ∧ cv m ≠ cv z ∧ ap m ≠ cv x ∧ ap m ≠ cv y ∧
      ap m ≠ cv z ∧ ap m ≠ cv m ∧
      ∀ w : Fin 8, G8.Adj (ap m) w → w = cv x ∨ w = cv y ∨ w = cv z := by decide

theorem quad_par : ∀ i l i' l' : Fin 4, i ≠ l → i' ≠ l' →
    ¬((i' = i ∧ l' = l) ∨ (i' = l ∧ l' = i)) →
    chi2 l i l' i' s(cv (lo i l), ap i) + (chi2 l i l' i' s(ap i, cv (hi i l)) +
      (chi2 l i l' i' s(cv (hi i l), ap l) + (chi2 l i l' i' s(ap l, cv (lo i l)) + 0))) ≠ 0 := by
  decide

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem face_par : ∀ i l i' l' i2 l2 : Fin 4, i ≠ l → i' ≠ l' → i2 ≠ l2 →
    chi2 l i l' i' (ce i2 l2) + (chi2 l i l' i' (s1 i2 l2) + chi2 l i l' i' (s2 i2 l2)) ≠ 0 →
    (i2 = l ∧ l2 = i) ∨ (i2 = l' ∧ l2 = i') := by decide +kernel

set_option maxRecDepth 100000 in
theorem conn_aux : ∀ S : Finset (Fin 8), S.card ≤ 2 → ∀ x, x ∉ S → ∀ y, y ∉ S →
    x = y ∨ G8.Adj x y ∨ (∃ z, z ∉ S ∧ G8.Adj x z ∧ G8.Adj z y) ∨
      ∃ z, z ∉ S ∧ ∃ w, w ∉ S ∧ G8.Adj x z ∧ G8.Adj z w ∧ G8.Adj w y := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls : ∀ S : Finset (Fin 8), S.Nonempty →
    (∀ v ∈ S, (S.filter (fun u => G8.Adj v u)).card = 2) →
    (∃ i l : Fin 4, i ≠ l ∧ S = faceV i l) ∨ ∃ m : Fin 4, S = coreV m := by
  decide +kernel

/-! ### Connectivity and peripheral cycles -/

theorem three_conn : ThreeConnected G8 := by
  refine ⟨by simp, fun S hS => ?_⟩
  have hne : ∃ x, x ∉ S := by
    by_contra h
    have h' : ∀ x, x ∈ S := fun x => by_contra fun hx => h ⟨x, hx⟩
    rw [Finset.eq_univ_iff_forall.mpr h'] at hS
    simp at hS
  obtain ⟨x0, hx0⟩ := hne
  have hpre : (G8.induce {x | x ∉ S}).Preconnected := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rcases conn_aux S hS x hx y hy with h | h | ⟨z, hz, h1, h2⟩ | ⟨z, hz, w, hw, h1, h2, h3⟩
    · subst h
      exact Reachable.refl _
    · exact (show (G8.induce {x | x ∉ S}).Adj ⟨x, hx⟩ ⟨y, hy⟩ from h).reachable
    · exact (show (G8.induce {x | x ∉ S}).Adj ⟨x, hx⟩ ⟨z, hz⟩ from h1).reachable.trans
        (show (G8.induce {x | x ∉ S}).Adj ⟨z, hz⟩ ⟨y, hy⟩ from h2).reachable
    · exact ((show (G8.induce {x | x ∉ S}).Adj ⟨x, hx⟩ ⟨z, hz⟩ from h1).reachable.trans
        (show (G8.induce {x | x ∉ S}).Adj ⟨z, hz⟩ ⟨w, hw⟩ from h2).reachable).trans
        (show (G8.induce {x | x ∉ S}).Adj ⟨w, hw⟩ ⟨y, hy⟩ from h3).reachable
  have hn : Nonempty {x | x ∉ S} := ⟨⟨x0, hx0⟩⟩
  exact ⟨hpre⟩

theorem face_sum {M : Type} [AddCommMonoid M] (f : Sym2 (Fin 8) → M) {v : Fin 8}
    (C : G8.Walk v v) (i l : Fin 4) (h : C.edges.Perm (faceL i l)) :
    wsum f C = f (ce i l) + (f (s1 i l) + f (s2 i l)) := by
  unfold wsum
  rw [(h.map f).sum_eq]
  simp [faceL]

theorem periph_face {v : Fin 8} (C : G8.Walk v v) (hc : C.IsCycle) (hP : Peripheral G8 C) :
    ∃ i l : Fin 4, i ≠ l ∧ C.edges.Perm (faceL i l) := by
  obtain ⟨hind, hpre⟩ := hP
  have hreg : ∀ x ∈ C.support.toFinset,
      ((C.support.toFinset).filter (fun u => G8.Adj x u)).card = 2 := by
    intro x hx
    rw [List.mem_toFinset] at hx
    have h2 := hc.ncard_neighborSet_toSubgraph_eq_two hx
    have hset : C.toSubgraph.neighborSet x =
        ↑((C.support.toFinset).filter (fun u => G8.Adj x u)) := by
      ext u
      simp only [Subgraph.mem_neighborSet, Walk.adj_toSubgraph_iff_mem_edges, Finset.coe_filter,
        List.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨Walk.snd_mem_support_of_mem_edges C h, Walk.adj_of_mem_edges C h⟩
      · rintro ⟨hu, hadj⟩
        exact hind x hx u hu hadj
    rw [hset, Set.ncard_coe_finset] at h2
    exact h2
  have hne : (C.support.toFinset).Nonempty := ⟨v, by simp⟩
  rcases cls _ hne hreg with ⟨i, l, hil, hS⟩ | ⟨m, hS⟩
  · refine ⟨i, l, hil, ?_⟩
    have hsub : C.edges ⊆ faceL i l := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a ∈ faceV i l := by
          rw [← hS, List.mem_toFinset]
          exact Walk.fst_mem_support_of_mem_edges C he
        have hb : b ∈ faceV i l := by
          rw [← hS, List.mem_toFinset]
          exact Walk.snd_mem_support_of_mem_edges C he
        exact face_edges i l hil a b (Walk.adj_of_mem_edges C he) ha hb
    have hsp : C.edges.Subperm (faceL i l) := hc.isCircuit.isTrail.edges_nodup.subperm hsub
    apply hsp.perm_of_length_le
    have h3 := hc.three_le_length
    rw [Walk.length_edges]
    simpa [faceL] using h3
  · exfalso
    obtain ⟨h1, h2, h3, hnb⟩ := core_aux m
    have ha : ap m ∈ {x | x ∉ C.support} := fun h => h1 (hS ▸ List.mem_toFinset.mpr h)
    have hcm : cv m ∈ {x | x ∉ C.support} := fun h => h2 (hS ▸ List.mem_toFinset.mpr h)
    obtain ⟨w⟩ := hpre ⟨ap m, ha⟩ ⟨cv m, hcm⟩
    obtain ⟨u, hadj, -, -⟩ := Walk.exists_eq_cons_of_ne
      (fun h => h3 (congrArg Subtype.val h)) w
    have hu := hnb u.val hadj
    rw [← hS, List.mem_toFinset] at hu
    exact u.2 hu

/-! ### The triangles of `K4` -/

/-- The triangle of `K4` on `cv x`, `cv y`, `cv z`, as a closed walk. -/
def tri (x y z : Fin 4) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) : G8.Walk (cv x) (cv x) :=
  Walk.cons (adj_cc x y hxy) (Walk.cons (adj_cc y z hyz) (Walk.cons (adj_cc z x hzx) Walk.nil))

theorem tri_isCycle (x y z : Fin 4) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    (tri x y z hxy hyz hzx).IsCycle := by
  obtain ⟨h1, h2, -⟩ := tri_aux x y z hxy hyz hzx
  unfold tri
  rw [Walk.cons_isCycle_iff]
  refine ⟨(Walk.isPath_def _).mpr ?_, ?_⟩
  · simpa using h1
  · simpa using h2

theorem tri_not_periph (x y z : Fin 4) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    ¬ Peripheral G8 (tri x y z hxy hyz hzx) := by
  rintro ⟨-, hpre⟩
  obtain ⟨-, -, m, h1, h2, h3, h4, h5, h6, h7, hnb⟩ := tri_aux x y z hxy hyz hzx
  have hsupp : ∀ w, w ∈ (tri x y z hxy hyz hzx).support ↔ w = cv x ∨ w = cv y ∨ w = cv z := by
    intro w
    simp only [tri, Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
      or_false]
    tauto
  have ha : ap m ∈ {v | v ∉ (tri x y z hxy hyz hzx).support} := by
    intro h
    rcases (hsupp _).mp h with h | h | h
    · exact h4 h
    · exact h5 h
    · exact h6 h
  have hc : cv m ∈ {v | v ∉ (tri x y z hxy hyz hzx).support} := by
    intro h
    rcases (hsupp _).mp h with h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
  obtain ⟨w⟩ := hpre ⟨ap m, ha⟩ ⟨cv m, hc⟩
  obtain ⟨u, hadj, -, -⟩ := Walk.exists_eq_cons_of_ne
    (fun h => h7 (congrArg Subtype.val h)) w
  exact u.2 ((hsupp _).mpr (hnb u.val hadj))

/-- Some walk from `x` to `y` is shorter than the edge `x y`. -/
def Under (ℓ : Sym2 (Fin 8) → ℝ) (x y : Fin 8) : Prop :=
  ∃ p : G8.Walk x y, wsum ℓ p < ℓ s(x, y)

theorem tri_arcs (ℓ : Sym2 (Fin 8) → ℝ) (x y z : Fin 4) (hxy : x ≠ y) (hyz : y ≠ z)
    (hzx : z ≠ x) :
    arc ℓ (tri x y z hxy hyz hzx) 0 1 = ℓ s(cv x, cv y) ∧
    arc ℓ (tri x y z hxy hyz hzx) 1 2 = ℓ s(cv y, cv z) ∧
    arc ℓ (tri x y z hxy hyz hzx) 0 (tri x y z hxy hyz hzx).length -
      arc ℓ (tri x y z hxy hyz hzx) 0 2 = ℓ s(cv x, cv z) := by
  have hl : (tri x y z hxy hyz hzx).length = 3 := rfl
  rw [hl]
  refine ⟨?_, ?_, ?_⟩
  · simp [arc, tri]
  · simp [arc, tri]
  · simp [arc, Finset.sum_range_succ, tri, Sym2.eq_swap]

theorem tri_under {ℓ : Sym2 (Fin 8) → ℝ}
    (hno : ∀ (v : Fin 8) (C : G8.Walk v v), C.IsCycle → Geodesic ℓ C → Peripheral G8 C)
    (x y z : Fin 4) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    Under ℓ (cv x) (cv y) ∨ Under ℓ (cv y) (cv z) ∨ Under ℓ (cv x) (cv z) := by
  have hg : ¬ Geodesic ℓ (tri x y z hxy hyz hzx) := fun hg =>
    tri_not_periph x y z hxy hyz hzx (hno _ _ (tri_isCycle x y z hxy hyz hzx) hg)
  obtain ⟨a1, a2, a3⟩ := tri_arcs ℓ x y z hxy hyz hzx
  simp only [Geodesic, not_forall, not_le] at hg
  obtain ⟨i, j, hij, hj, p, hp⟩ := hg
  have hl : (tri x y z hxy hyz hzx).length = 3 := rfl
  rw [hl] at hj
  rw [lt_min_iff] at hp
  have hcase : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨p, by rw [← a1]; exact hp.1⟩
  · exact Or.inr (Or.inr ⟨p, by rw [← a3]; exact hp.2⟩)
  · exact Or.inr (Or.inl ⟨p, by rw [← a2]; exact hp.1⟩)

/-! ### The main argument -/

/-- Total length of the two spokes of the face `(i, l)`. -/
def sp (ℓ : Sym2 (Fin 8) → ℝ) (i l : Fin 4) : ℝ := ℓ (s1 i l) + ℓ (s2 i l)

/-- The two spokes of the face `(i, l)` are together shorter than its edge of `K4`. -/
def Short (ℓ : Sym2 (Fin 8) → ℝ) (i l : Fin 4) : Prop := sp ℓ i l < ℓ (ce i l)

theorem step3 {ℓ : Sym2 (Fin 8) → ℝ} (hpos : ∀ e ∈ G8.edgeSet, 0 < ℓ e)
    (hno : ∀ (v : Fin 8) (C : G8.Walk v v), C.IsCycle → Geodesic ℓ C → Peripheral G8 C)
    (i l : Fin 4) (hil : i ≠ l) (hu : Under ℓ (cv (lo i l)) (cv (hi i l))) :
    Short ℓ i l ∨ Short ℓ l i := by
  obtain ⟨p, hp⟩ := hu
  have hp' : wsum ℓ p < ℓ (ce i l) := hp
  obtain ⟨-, -, -, -, a5⟩ := adj_face i l hil
  have hnot : ce i l ∉ p.edges := fun h => absurd (le_wsum_of_mem hpos p h) (not_le.mpr hp')
  have hp0 : wsum (fun e => if e = ce i l then (1 : ZMod 2) else 0) p = 0 := by
    unfold wsum
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have hne : e ≠ ce i l := fun h => hnot (h ▸ he)
    simp [hne]
  have hsw : s(cv (hi i l), cv (lo i l)) = ce i l := Sym2.eq_swap
  have hW : wsum (fun e => if e = ce i l then (1 : ZMod 2) else 0) (Walk.cons a5 p) ≠ 0 := by
    rw [wsum_cons, hp0, add_zero, hsw]
    simp
  obtain ⟨v, C, hC, hCo, hCl, hmin⟩ := exists_min hpos _ (Walk.cons a5 p) hW
  have hper := hno v C hC (geo_of_min _ C hCo hmin)
  obtain ⟨i', l', hil', hperm⟩ := periph_face C hC hper
  have hmem : ce i l ∈ faceL i' l' := by
    by_contra hmem
    apply hCo
    unfold wsum
    rw [(hperm.map _).sum_eq]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have hne : e ≠ ce i l := fun h => hmem (h ▸ he)
    simp [hne]
  have hlen := face_sum ℓ C i' l' hperm
  rw [wsum_cons, hsw, hlen] at hCl
  rcases face_of_edge i l i' l' hil hil' hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1 h2
    left
    unfold Short sp
    linarith
  · subst h1 h2
    right
    unfold Short sp
    rw [ce_comm] at hCl hp'
    linarith

theorem step4a {ℓ : Sym2 (Fin 8) → ℝ} (hpos : ∀ e ∈ G8.edgeSet, 0 < ℓ e)
    (hno : ∀ (v : Fin 8) (C : G8.Walk v v), C.IsCycle → Geodesic ℓ C → Peripheral G8 C)
    (i l i' l' : Fin 4) (hil : i ≠ l) (hil' : i' ≠ l')
    (hne : ¬((i' = i ∧ l' = l) ∨ (i' = l ∧ l' = i))) (S1 : Short ℓ i l) (S2 : Short ℓ i' l')
    (hZ : sp ℓ i l + sp ℓ l i ≤ sp ℓ i' l' + sp ℓ l' i') : False := by
  obtain ⟨a1, a2, a3, a4, -⟩ := adj_face i l hil
  obtain ⟨q1, q2, q3, q4⟩ := quad_edges i l
  have hW : wsum (chi2 l i l' i')
      (Walk.cons a1 (Walk.cons a2 (Walk.cons a3 (Walk.cons a4 Walk.nil)))) ≠ 0 := by
    simp only [wsum_cons, wsum_nil]
    exact quad_par i l i' l' hil hil' hne
  have hWl : wsum ℓ (Walk.cons a1 (Walk.cons a2 (Walk.cons a3 (Walk.cons a4 Walk.nil)))) =
      sp ℓ i l + sp ℓ l i := by
    simp only [wsum_cons, wsum_nil]
    rw [q1, q2, q3, q4]
    unfold sp
    ring
  obtain ⟨v, C, hC, hCo, hCl, hmin⟩ := exists_min hpos (chi2 l i l' i') _ hW
  have hper := hno v C hC (geo_of_min _ C hCo hmin)
  obtain ⟨i2, l2, hil2, hperm⟩ := periph_face C hC hper
  have hlen := face_sum ℓ C i2 l2 hperm
  rw [face_sum (chi2 l i l' i') C i2 l2 hperm] at hCo
  rw [hWl, hlen] at hCl
  unfold Short at S1 S2
  rcases face_par i l i' l' i2 l2 hil hil' hil2 hCo with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1 h2
    rw [ce_comm] at hCl
    unfold sp at hCl S1
    linarith
  · subst h1 h2
    rw [ce_comm] at hCl
    unfold sp at hCl S2 hZ
    linarith

theorem step4 {ℓ : Sym2 (Fin 8) → ℝ} (hpos : ∀ e ∈ G8.edgeSet, 0 < ℓ e)
    (hno : ∀ (v : Fin 8) (C : G8.Walk v v), C.IsCycle → Geodesic ℓ C → Peripheral G8 C)
    (i l i' l' : Fin 4) (hil : i ≠ l) (hil' : i' ≠ l')
    (hne : ¬((i' = i ∧ l' = l) ∨ (i' = l ∧ l' = i))) (S1 : Short ℓ i l) (S2 : Short ℓ i' l') :
    False := by
  rcases le_total (sp ℓ i l + sp ℓ l i) (sp ℓ i' l' + sp ℓ l' i') with h | h
  · exact step4a hpos hno i l i' l' hil hil' hne S1 S2 h
  · refine step4a hpos hno i' l' i l hil' hil (fun h' => hne ?_) S2 S1 h
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩

theorem main_lemma (ℓ : Sym2 (Fin 8) → ℝ) (hpos : ∀ e ∈ G8.edgeSet, 0 < ℓ e) :
    ∃ (v : Fin 8) (C : G8.Walk v v), C.IsCycle ∧ Geodesic ℓ C ∧ ¬ Peripheral G8 C := by
  by_contra hcon
  have hno : ∀ (v : Fin 8) (C : G8.Walk v v), C.IsCycle → Geodesic ℓ C → Peripheral G8 C :=
    fun v C hC hg => by_contra fun hp => hcon ⟨v, C, hC, hg, hp⟩
  have key : ∃ i l i' l' : Fin 4, i ≠ l ∧ i' ≠ l' ∧
      ¬((i' = i ∧ l' = l) ∨ (i' = l ∧ l' = i)) ∧
      Under ℓ (cv (lo i l)) (cv (hi i l)) ∧ Under ℓ (cv (lo i' l')) (cv (hi i' l')) := by
    rcases tri_under hno 0 1 2 (by decide) (by decide) (by decide) with h | h | h
    · rcases tri_under hno 0 2 3 (by decide) (by decide) (by decide) with h' | h' | h'
      · exact ⟨2, 3, 1, 3, by decide, by decide, by decide, h, h'⟩
      · exact ⟨2, 3, 0, 1, by decide, by decide, by decide, h, h'⟩
      · exact ⟨2, 3, 1, 2, by decide, by decide, by decide, h, h'⟩
    · rcases tri_under hno 0 1 3 (by decide) (by decide) (by decide) with h' | h' | h'
      · exact ⟨0, 3, 2, 3, by decide, by decide, by decide, h, h'⟩
      · exact ⟨0, 3, 0, 2, by decide, by decide, by decide, h, h'⟩
      · exact ⟨0, 3, 1, 2, by decide, by decide, by decide, h, h'⟩
    · rcases tri_under hno 0 1 3 (by decide) (by decide) (by decide) with h' | h' | h'
      · exact ⟨1, 3, 2, 3, by decide, by decide, by decide, h, h'⟩
      · exact ⟨1, 3, 0, 2, by decide, by decide, by decide, h, h'⟩
      · exact ⟨1, 3, 1, 2, by decide, by decide, by decide, h, h'⟩
  obtain ⟨i, l, i', l', hil, hil', hne, hu, hu'⟩ := key
  rcases step3 hpos hno i l hil hu with S1 | S1 <;>
    rcases step3 hpos hno i' l' hil' hu' with S2 | S2
  · exact step4 hpos hno i l i' l' hil hil' hne S1 S2
  · exact step4 hpos hno i l l' i' hil hil'.symm (fun h => hne (by tauto)) S1 S2
  · exact step4 hpos hno l i i' l' hil.symm hil' (fun h => hne (by tauto)) S1 S2
  · exact step4 hpos hno l i l' i' hil.symm hil'.symm (fun h => hne (by tauto)) S1 S2

end GeoTutteProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_geodesic_cycles_and_tuttes_theorem.main) := by
  intro H
  obtain ⟨ℓ, hpos, hall⟩ := H (Fin 8) GeoTutteProof.G8 GeoTutteProof.three_conn
  obtain ⟨v, C, hC, hg, hp⟩ := GeoTutteProof.main_lemma ℓ hpos
  exact hp (hall v C hC hg)
