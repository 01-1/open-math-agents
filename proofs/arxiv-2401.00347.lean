import OMAStatements.S_arxiv_2401_00347

/-!
Proof of Conjecture 2 from Ghanbari, Hartman, Jelinek, Pokorna, Samal and Valtr
(arXiv:2401.00347): every connected betweenness-uniform graph with common betweenness
strictly below 1 has a complement that is a disjoint union of stars of equal size.
-/

namespace OMA.P_arxiv_2401_00347

open SimpleGraph OMA.S_arxiv_2401_00347
open scoped BigOperators

section Helpers

variable {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]

/-- Vertices close to an edge `e`: adjacent to at least one endpoint of `e`. -/
def closeVerts (e : Sym2 (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x => ∃ u ∈ e, H.Adj x u

/-- Edges of `H` close to a vertex `x`. -/
def closeEdges (x : Fin n) : Finset (Sym2 (Fin n)) :=
  H.edgeFinset.filter fun e => x ∈ closeVerts H e

/-- Weight of an edge `e` in `H`. -/
def edgeWeight (e : Sym2 (Fin n)) : ℚ :=
  ((n : ℚ) - (closeVerts H e).card)⁻¹

/-- Co-betweenness of a vertex `x` in `H`. -/
def coB (x : Fin n) : ℚ :=
  ∑ e ∈ closeEdges H x, edgeWeight H e

/-- Edges of `H` with both endpoints in `W`. -/
def edgesIn (W : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  H.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ W

lemma mem_closeVerts_pair {v w x : Fin n} :
    x ∈ closeVerts H s(v, w) ↔ H.Adj x v ∨ H.Adj x w := by
  simp [closeVerts, Sym2.mem_iff]

lemma closeVerts_pair_eq_union {v w : Fin n} :
    closeVerts H s(v, w) = H.neighborFinset v ∪ H.neighborFinset w := by
  ext x
  simp [mem_closeVerts_pair, mem_neighborFinset, adj_comm]

lemma mem_closeEdges {x : Fin n} {e : Sym2 (Fin n)} :
    e ∈ closeEdges H x ↔ e ∈ H.edgeFinset ∧ x ∈ closeVerts H e := by
  simp [closeEdges]

lemma mem_closeEdges_pair {x v w : Fin n} :
    s(v, w) ∈ closeEdges H x ↔ H.Adj v w ∧ (H.Adj x v ∨ H.Adj x w) := by
  simp [mem_closeEdges, mem_closeVerts_pair]

lemma card_closeVerts_le_add_deg {v w : Fin n} :
    (closeVerts H s(v, w)).card ≤ H.degree v + H.degree w := by
  rw [closeVerts_pair_eq_union]
  exact (Finset.card_union_le _ _).trans (by simp [card_neighborFinset_eq_degree])

lemma closeEdges_subset_edgesIn {W : Finset (Fin n)}
    (hW : ∀ a ∈ W, ∀ b, H.Adj a b → b ∈ W) {x : Fin n} (hx : x ∈ W) :
    closeEdges H x ⊆ edgesIn H W := by
  intro e he
  rw [mem_closeEdges] at he
  rcases he with ⟨heE, hxC⟩
  rw [edgesIn, Finset.mem_filter]
  refine ⟨heE, ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_closeVerts_pair] at hxC
    rw [mem_edgeFinset] at heE
    intro u hu
    rw [Sym2.mem_iff] at hu
    rcases hxC with hxa | hxb
    · have ha : a ∈ W := hW x hx a hxa
      rcases hu with h | h
      · exact h ▸ ha
      · exact h ▸ hW a ha b heE
    · have hb : b ∈ W := hW x hx b hxb
      rcases hu with h | h
      · exact h ▸ hW b hb a heE.symm
      · exact h ▸ hb

lemma closeVerts_subset_of_closed {W : Finset (Fin n)}
    (hW : ∀ a ∈ W, ∀ b, H.Adj a b → b ∈ W) {e : Sym2 (Fin n)} (he : e ∈ edgesIn H W) :
    closeVerts H e ⊆ W := by
  intro x hx
  rw [edgesIn, Finset.mem_filter] at he
  rw [closeVerts, Finset.mem_filter] at hx
  rcases hx.2 with ⟨u, hu, hxu⟩
  exact hW u (he.2 u hu) x hxu.symm

lemma sum_coB_eq_sum_edges {W : Finset (Fin n)}
    (hW : ∀ a ∈ W, ∀ b, H.Adj a b → b ∈ W) :
    ∑ x ∈ W, coB H x =
      ∑ e ∈ edgesIn H W, ((closeVerts H e).card : ℚ) * edgeWeight H e := by
  have h1 : ∀ x ∈ W, coB H x =
      ∑ e ∈ edgesIn H W, if x ∈ closeVerts H e then edgeWeight H e else 0 := by
    intro x hx
    rw [coB, ← Finset.sum_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter, mem_closeEdges]
    constructor
    · intro ⟨heE, hxC⟩
      have heW := closeEdges_subset_edgesIn H hW hx ((mem_closeEdges H).mpr ⟨heE, hxC⟩)
      exact ⟨heW, hxC⟩
    · intro ⟨heW, hxC⟩
      rw [edgesIn, Finset.mem_filter] at heW
      exact ⟨heW.1, hxC⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have hsub := closeVerts_subset_of_closed H hW he
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]

lemma sum_card_closeEdges_eq_sum_card_closeVerts {W : Finset (Fin n)}
    (hW : ∀ a ∈ W, ∀ b, H.Adj a b → b ∈ W) :
    ∑ x ∈ W, (closeEdges H x).card = ∑ e ∈ edgesIn H W, (closeVerts H e).card := by
  have h1 : ∀ x ∈ W, (closeEdges H x).card =
      ∑ e ∈ edgesIn H W, if x ∈ closeVerts H e then 1 else 0 := by
    intro x hx
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext e
    simp only [Finset.mem_filter, mem_closeEdges]
    constructor
    · intro ⟨heE, hxC⟩
      exact ⟨closeEdges_subset_edgesIn H hW hx ((mem_closeEdges H).mpr ⟨heE, hxC⟩), hxC⟩
    · intro ⟨heW, hxC⟩
      rw [edgesIn, Finset.mem_filter] at heW
      exact ⟨heW.1, hxC⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.sum_boole, Nat.cast_id]
  have hsub := closeVerts_subset_of_closed H hW he
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]

lemma sum_deg_eq_twice_edgesIn {W : Finset (Fin n)}
    (hW : ∀ a ∈ W, ∀ b, H.Adj a b → b ∈ W) :
    ∑ x ∈ W, H.degree x = 2 * (edgesIn H W).card := by
  have h1 : ∑ x ∈ W, H.degree x =
      ∑ x ∈ W, ∑ e ∈ edgesIn H W, if x ∈ e then 1 else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_boole, Nat.cast_id, ← card_incidenceFinset_eq_degree]
    refine Finset.card_bij (fun e _ => e) ?_ ?_ ?_
    · intro e he
      rw [mem_incidenceFinset] at he
      rcases he with ⟨heE, hxe⟩
      rw [Finset.mem_filter, edgesIn, Finset.mem_filter]
      refine ⟨⟨mem_edgeFinset.mpr heE, ?_⟩, hxe⟩
      induction e using Sym2.ind with
      | _ a b =>
        intro u hu
        have hab : H.Adj a b := heE
        rw [Sym2.mem_iff] at hxe hu
        rcases hxe with h1 | h1
        · rcases hu with h2 | h2
          · exact h2 ▸ h1 ▸ hx
          · exact h2 ▸ hW x hx b (h1 ▸ hab)
        · rcases hu with h2 | h2
          · exact h2 ▸ hW x hx a (h1 ▸ hab.symm)
          · exact h2 ▸ h1 ▸ hx
    · intro _ _ _ _ h; exact h
    · intro e he
      rw [Finset.mem_filter, edgesIn, Finset.mem_filter] at he
      exact ⟨e, (mem_incidenceFinset H x e).mpr ⟨mem_edgeFinset.mp he.1.1, he.2⟩, rfl⟩
  rw [h1, Finset.sum_comm]
  have h2 : ∀ e ∈ edgesIn H W, (∑ x ∈ W, if x ∈ e then 1 else 0) = 2 := by
    intro e he
    rw [edgesIn, Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := H.ne_of_adj (mem_edgeFinset.mp he.1)
      have ha : a ∈ W := he.2 a (Sym2.mem_mk_left a b)
      have hb : b ∈ W := he.2 b (Sym2.mem_mk_right a b)
      rw [Finset.sum_boole, Nat.cast_id]
      have hset : W.filter (fun x => x ∈ s(a, b)) = {a, b} := by
        ext x
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl) <;> simp [ha, hb]
      rw [hset, Finset.card_pair hab]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

lemma edgeWeight_pos {e : Sym2 (Fin n)} (hlt : (closeVerts H e).card < n) :
    0 < edgeWeight H e := by
  rw [edgeWeight, inv_pos, sub_pos]
  exact_mod_cast hlt

lemma closeEdges_eq_of_subset
    (hCloseLt : ∀ e ∈ H.edgeFinset, (closeVerts H e).card < n)
    (hCoB : ∀ x y, coB H x = coB H y)
    {x y : Fin n} (hsub : closeEdges H x ⊆ closeEdges H y) :
    closeEdges H x = closeEdges H y := by
  by_contra hne
  have hss : closeEdges H x ⊂ closeEdges H y := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  obtain ⟨e₀, he₀y, he₀x⟩ := Finset.exists_of_ssubset hss
  have hlt : coB H x < coB H y := by
    rw [coB, coB]
    exact Finset.sum_lt_sum_of_subset hsub he₀y he₀x
      (edgeWeight_pos H (hCloseLt e₀ ((mem_closeEdges H).mp he₀y).1))
      (fun e he _ => (edgeWeight_pos H (hCloseLt e ((mem_closeEdges H).mp he).1)).le)
  exact hlt.ne (hCoB x y)

end Helpers

section BetweennessToCompl

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- Number of internal vertices of a shortest walk between `v` and `w`. -/
private lemma card_internal_of_dist {v w : Fin n} (p : G.Walk v w)
    (hp : p.length = G.dist v w) :
    (Finset.univ.filter fun x => x ∈ p.support ∧ x ≠ v ∧ x ≠ w).card = G.dist v w - 1 := by
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  have hnodup : p.support.Nodup := hpath.support_nodup
  by_cases hvw : v = w
  · subst hvw
    have hlen : p.length = 0 := by rw [hp, dist_self]
    cases p with
    | nil => simp
    | cons _ _ => simp at hlen
  · have hlen_supp : p.support.length = p.length + 1 := Walk.length_support p
    have hsub : ({v, w} : Finset (Fin n)) ⊆ p.support.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hx ⊢
      rcases hx with rfl | rfl
      · exact Walk.start_mem_support p
      · exact Walk.end_mem_support p
    have hfilt : (Finset.univ.filter fun x => x ∈ p.support ∧ x ≠ v ∧ x ≠ w) =
        p.support.toFinset \ {v, w} := by
      ext x
      simp
    rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      List.toFinset_card_of_nodup hnodup, hlen_supp, Finset.card_pair hvw, hp]
    omega

/-- Double-counting internal vertices over all shortest `v`-`w` walks. -/
private lemma sum_sigmaThrough (v w : Fin n) :
    ∑ x : Fin n, sigmaThrough G v w x = (G.dist v w - 1) * sigma G v w := by
  simp only [sigmaThrough, sigma]
  have h1 : ∀ x : Fin n,
      ((G.finsetWalkLength (G.dist v w) v w).filter
        (fun p => x ∈ p.support ∧ x ≠ v ∧ x ≠ w)).card =
      ∑ p ∈ G.finsetWalkLength (G.dist v w) v w,
        if x ∈ p.support ∧ x ≠ v ∧ x ≠ w then 1 else 0 := fun x => by
    rw [Finset.sum_boole, Nat.cast_id]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ p ∈ G.finsetWalkLength (G.dist v w) v w,
      (∑ x : Fin n, if x ∈ p.support ∧ x ≠ v ∧ x ≠ w then 1 else 0) = G.dist v w - 1 := by
    intro p hp
    rw [Finset.sum_boole, Nat.cast_id]
    exact card_internal_of_dist G p (G.mem_finsetWalkLength_iff.mp hp)
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sigma_pos_of_connected (hconn : G.Connected) (v w : Fin n) :
    0 < sigma G v w := by
  rw [sigma, Finset.card_pos]
  obtain ⟨p, hp⟩ := (hconn v w).exists_walk_length_eq_dist
  exact ⟨p, G.mem_finsetWalkLength_iff.mpr hp⟩

/-- Sum of betweenness over all vertices equals sum of `dist(v,w) - 1` over unordered pairs. -/
private lemma sum_betweenness_eq (hconn : G.Connected) :
    ∑ x : Fin n, betweenness G x =
      ∑ v : Fin n, ∑ w : Fin n, if v < w then ((G.dist v w - 1 : ℕ) : ℚ) else 0 := by
  simp only [betweenness]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs with hlt
  · rw [← Finset.sum_div, ← Nat.cast_sum, sum_sigmaThrough]
    have hpos : (sigma G v w : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (sigma_pos_of_connected G hconn v w).ne'
    push_cast
    exact mul_div_cancel_right₀ _ hpos
  · simp

/-- Reindex a sum over unordered pairs `v < w` in `H.Adj` to a sum over `H.edgeFinset`. -/
private lemma sum_lt_adj_eq_sum_edgeFinset {M : Type*} [AddCommMonoid M]
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (f : Sym2 (Fin n) → M) :
    (∑ v : Fin n, ∑ w : Fin n, if v < w ∧ H.Adj v w then f s(v, w) else 0) =
      ∑ e ∈ H.edgeFinset, f e := by
  have h1 : (∑ v : Fin n, ∑ w : Fin n, if v < w ∧ H.Adj v w then f s(v, w) else 0) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2),
        f s(p.1, p.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [h1]
  refine Finset.sum_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact mem_edgeFinset.mpr hp.2.2
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_filter] at hp₁ hp₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have := hp₁.2.1
      have := hp₂.2.1
      omega
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := mem_edgeFinset.mp he
      have hne : a ≠ b := H.ne_of_adj hab
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, hab⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hgt, hab.symm⟩, Sym2.eq_swap⟩

/-- Lemma 1 (density): `#E(Gᶜ) ≤ ∑ x, betweenness G x`, hence `#E(Gᶜ) < n` for a `LowBUG`. -/
private lemma card_compl_edges_le_sum_betweenness [DecidableRel Gᶜ.Adj] (hconn : G.Connected) :
    (Gᶜ.edgeFinset.card : ℚ) ≤ ∑ x : Fin n, betweenness G x := by
  rw [sum_betweenness_eq G hconn]
  have hcard : (Gᶜ.edgeFinset.card : ℚ) =
      ∑ v : Fin n, ∑ w : Fin n, if v < w ∧ Gᶜ.Adj v w then (1 : ℚ) else 0 := by
    rw [sum_lt_adj_eq_sum_edgeFinset Gᶜ (fun _ => (1 : ℚ)), Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
  by_cases hlt : v < w
  · by_cases hadj : Gᶜ.Adj v w
    · simp only [hlt, hadj, and_self, ↓reduceIte]
      have hne : v ≠ w := hlt.ne
      have hng : ¬ G.Adj v w := (compl_adj G v w).mp hadj |>.2
      have hpos : 0 < G.dist v w := (hconn v w).pos_dist_of_ne hne
      have hne1 : G.dist v w ≠ 1 := by
        intro h1
        exact hng (G.dist_eq_one_iff_adj.mp h1)
      have hge2 : 2 ≤ G.dist v w := by omega
      have : (1 : ℕ) ≤ G.dist v w - 1 := by omega
      exact_mod_cast this
    · simp only [hlt, hadj, and_false, ↓reduceIte]
      positivity
  · simp [hlt]

private lemma card_compl_edges_lt_n [DecidableRel Gᶜ.Adj] (hLow : LowBUG G) :
    Gᶜ.edgeFinset.card < n := by
  have hle := card_compl_edges_le_sum_betweenness G hLow.1
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    obtain ⟨v⟩ := hLow.1.nonempty
    exact ⟨v, Finset.mem_univ v⟩
  have hlt : ∑ x : Fin n, betweenness G x < ∑ _x : Fin n, (1 : ℚ) :=
    Finset.sum_lt_sum_of_nonempty hne fun x _ => hLow.2.2 x
  have h1 : (∑ _x : Fin n, (1 : ℚ)) = (n : ℚ) := by simp
  rw [h1] at hlt
  exact_mod_cast hle.trans_lt hlt

omit [DecidableRel G.Adj] in
/-- If a shortest walk `p` has an internal vertex `a`, its predecessor and successor on `p`
are distinct non-adjacent neighbors of `a`. -/
private lemma exists_nonadj_neighbors_of_mem_internal {v w a : Fin n} (p : G.Walk v w)
    (hp : p.length = G.dist v w) (ha : a ∈ p.support) (hav : a ≠ v) (haw : a ≠ w) :
    ∃ x y : Fin n, x ≠ y ∧ G.Adj x a ∧ G.Adj a y ∧ ¬ G.Adj x y := by
  induction p with
  | nil =>
    simp at ha
    exact absurd ha hav
  | @cons u u' w' huu' q ih =>
    have hq_dist : q.length = G.dist u' w' := by
      have hle : G.dist u' w' ≤ q.length := G.dist_le q
      obtain ⟨r, hr⟩ := Reachable.exists_walk_length_eq_dist (G := G) (u := u') (v := w') ⟨q⟩
      have h1 : G.dist u w' ≤ (Walk.cons huu' r).length := G.dist_le (Walk.cons huu' r)
      simp only [Walk.length_cons] at hp h1
      omega
    simp only [Walk.support_cons, List.mem_cons] at ha
    rcases ha with rfl | haq
    · exact absurd rfl hav
    · by_cases hau' : a = u'
      · subst hau'
        cases q with
        | nil => exact absurd rfl haw
        | @cons _ z _ haz r =>
          refine ⟨u, z, ?_, huu', haz, ?_⟩
          · intro huz
            subst huz
            have hpath := (Walk.cons huu' (Walk.cons haz r)).isPath_of_length_eq_dist hp
            have hnd := hpath.support_nodup
            simp at hnd
          · intro huz
            have hshort : G.dist u w' ≤ (Walk.cons huz r).length := G.dist_le (Walk.cons huz r)
            simp only [Walk.length_cons] at hp hshort
            omega
      · exact ih hq_dist haq hau' haw

/-- Theorem `thm-diam3`: in a `LowBUG`, every non-edge of `G` has distance 2 in `G`. -/
private lemma dist_eq_two_of_compl_adj [DecidableRel Gᶜ.Adj] (hLow : LowBUG G)
    {a b : Fin n} (hab : Gᶜ.Adj a b) : G.dist a b = 2 := by
  have hne : a ≠ b := Gᶜ.ne_of_adj hab
  have hng : ¬ G.Adj a b := (compl_adj G a b).mp hab |>.2
  have hge2 : 2 ≤ G.dist a b := by
    have hpos : 0 < G.dist a b := (hLow.1 a b).pos_dist_of_ne hne
    have hne1 : G.dist a b ≠ 1 := fun h1 => hng (G.dist_eq_one_iff_adj.mp h1)
    omega
  by_contra hne2
  have hge3 : 3 ≤ G.dist a b := by omega
  have hcov : ∀ c : Fin n, c ≠ a → c ≠ b → Gᶜ.Adj a c ∨ Gᶜ.Adj b c := by
    intro c hca hcb
    by_contra h
    push Not at h
    have hac : G.Adj a c := by
      have := mt (compl_adj G a c).mpr h.1
      push Not at this
      exact this hca.symm
    have hcb_g : G.Adj c b := by
      have := mt (compl_adj G b c).mpr h.2
      push Not at this
      exact (this hcb.symm).symm
    have hd2 : G.dist a b ≤ 2 := G.dist_le (Walk.cons hac (Walk.cons hcb_g Walk.nil))
    omega
  let f : Fin n → Sym2 (Fin n) := fun c =>
    if c = b then s(a, b) else if Gᶜ.Adj a c then s(a, c) else s(b, c)
  have hf_mem : ∀ c ∈ Finset.univ.erase a, f c ∈ Gᶜ.edgeFinset := by
    intro c hc
    have hca : c ≠ a := (Finset.mem_erase.mp hc).1
    simp only [f]
    split_ifs with hcb hac
    · exact mem_edgeFinset.mpr hab
    · exact mem_edgeFinset.mpr hac
    · exact mem_edgeFinset.mpr ((hcov c hca hcb).resolve_left hac)
  have hf_inj : Set.InjOn f (Finset.univ.erase a : Set (Fin n)) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have hc₁a : c₁ ≠ a := (Finset.mem_erase.mp hc₁).1
    have hc₂a : c₂ ≠ a := (Finset.mem_erase.mp hc₂).1
    have hmem_c : ∀ c, c ≠ a → c ≠ b → c ∈ f c ∧ ∀ u ∈ f c, u = a ∨ u = b ∨ u = c := by
      intro c hca hcb
      simp only [f, hcb, ↓reduceIte]
      split_ifs <;> simp [Sym2.mem_iff]
    by_cases h1 : c₁ = b <;> by_cases h2 : c₂ = b
    · rw [h1, h2]
    · exfalso
      simp only [f, h1, ↓reduceIte] at heq
      have hc2_in : c₂ ∈ s(a, b) := heq ▸ (hmem_c c₂ hc₂a h2).1
      rw [Sym2.mem_iff] at hc2_in
      rcases hc2_in with rfl | rfl <;> contradiction
    · exfalso
      simp only [f, h2, ↓reduceIte] at heq
      have hc1_in : c₁ ∈ s(a, b) := heq.symm ▸ (hmem_c c₁ hc₁a h1).1
      rw [Sym2.mem_iff] at hc1_in
      rcases hc1_in with rfl | rfl <;> contradiction
    · have hc1_in : c₁ ∈ f c₂ := heq ▸ (hmem_c c₁ hc₁a h1).1
      rcases (hmem_c c₂ hc₂a h2).2 c₁ hc1_in with rfl | rfl | rfl
      · exact absurd rfl hc₁a
      · exact absurd rfl h1
      · rfl
  have hsub_img : (Finset.univ.erase a).image f ⊆ Gᶜ.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨c, hc, rfl⟩
    exact hf_mem c hc
  have hcard_img : ((Finset.univ.erase a).image f).card = n - 1 := by
    rw [Finset.card_image_of_injOn hf_inj, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
  have hlt_n := card_compl_edges_lt_n G hLow
  have hle_img : n - 1 ≤ Gᶜ.edgeFinset.card := hcard_img ▸ Finset.card_le_card hsub_img
  have heq_img : (Finset.univ.erase a).image f = Gᶜ.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub_img (by omega)
  have hno_other : ∀ x y : Fin n, x ≠ a → x ≠ b → y ≠ a → y ≠ b → ¬ Gᶜ.Adj x y := by
    intro x y hxa hxb hya hyb hxy
    have hmem : s(x, y) ∈ (Finset.univ.erase a).image f :=
      heq_img.symm ▸ (mem_edgeFinset (G := Gᶜ)).mpr hxy
    rcases Finset.mem_image.mp hmem with ⟨c, _, hfc⟩
    have ha_or_b : a ∈ f c ∨ b ∈ f c := by
      simp only [f]
      split_ifs <;> simp [Sym2.mem_iff]
    rw [hfc] at ha_or_b
    rcases ha_or_b with ha' | hb'
    · rw [Sym2.mem_iff] at ha'
      rcases ha' with h | h
      · exact hxa h.symm
      · exact hya h.symm
    · rw [Sym2.mem_iff] at hb'
      rcases hb' with h | h
      · exact hxb h.symm
      · exact hyb h.symm
  have hst0 : ∀ v w : Fin n, sigmaThrough G v w a = 0 := by
    intro v w
    rw [sigmaThrough, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨ha, hav, haw⟩
    have hplen : p.length = G.dist v w := G.mem_finsetWalkLength_iff.mp hp
    obtain ⟨x, y, hxy, hxa, hay, hnxy⟩ :=
      exists_nonadj_neighbors_of_mem_internal G p hplen ha hav haw
    have hxa' : x ≠ a := G.ne_of_adj hxa
    have hya' : y ≠ a := (G.ne_of_adj hay).symm
    have hxb' : x ≠ b := fun h => hng (h ▸ hxa.symm)
    have hyb' : y ≠ b := fun h => hng (h ▸ hay)
    have hcomp : Gᶜ.Adj x y := (compl_adj G x y).mpr ⟨hxy, hnxy⟩
    exact hno_other x y hxa' hxb' hya' hyb' hcomp
  have hba0 : betweenness G a = 0 := by
    simp [betweenness, hst0]
  have hsum0 : ∑ x : Fin n, betweenness G x = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hLow.2.1 x a, hba0]
  have hle := card_compl_edges_le_sum_betweenness G hLow.1
  rw [hsum0] at hle
  have hpos : (0 : ℚ) < (Gᶜ.edgeFinset.card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨s(a, b), (mem_edgeFinset (G := Gᶜ)).mpr hab⟩
  linarith

/-- For a non-edge `v, w` at distance 2 in `G`, shortest walks correspond to vertices outside `closeVerts Gᶜ s(v, w)`. -/
private lemma sigma_and_sigmaThrough_of_dist_two [DecidableRel Gᶜ.Adj]
    {v w : Fin n} (hvw : Gᶜ.Adj v w) (hd : G.dist v w = 2) :
    sigma G v w = n - (closeVerts Gᶜ s(v, w)).card ∧
    ∀ x : Fin n, sigmaThrough G v w x = if x ∈ closeVerts Gᶜ s(v, w) then 0 else 1 := by
  have hmem_iff : ∀ x : Fin n, x ∉ closeVerts Gᶜ s(v, w) ↔ G.Adj v x ∧ G.Adj x w := by
    intro x
    rw [mem_closeVerts_pair]
    push Not
    constructor
    · intro ⟨hxv, hxw⟩
      have hne1 : v ≠ x := fun h => hxw (h ▸ hvw)
      have hne2 : x ≠ w := fun h => hxv (h ▸ hvw.symm)
      have hg1 : G.Adj v x := by
        have := mt (compl_adj G x v).mpr hxv
        push Not at this
        exact (this hne1.symm).symm
      have hg2 : G.Adj x w := by
        have := mt (compl_adj G x w).mpr hxw
        push Not at this
        exact this hne2
      exact ⟨hg1, hg2⟩
    · intro ⟨hg1, hg2⟩
      exact ⟨fun h => ((compl_adj G x v).mp h).2 hg1.symm,
             fun h => ((compl_adj G x w).mp h).2 hg2⟩
  have hwalk_mid : ∀ p : G.Walk v w, p.length = 2 →
      ∃ (x : Fin n) (h1 : G.Adj v x) (h2 : G.Adj x w), p = Walk.cons h1 (Walk.cons h2 Walk.nil) := by
    intro p hp
    cases p with
    | nil => simp at hp
    | @cons _ x _ h1 q =>
      cases q with
      | nil => simp at hp
      | @cons _ y _ h2 r =>
        cases r with
        | nil => exact ⟨x, h1, h2, rfl⟩
        | cons _ _ => simp at hp
  have hsigma : sigma G v w = (Finset.univ \ closeVerts Gᶜ s(v, w)).card := by
    rw [sigma, hd]
    refine Finset.card_bij (fun p _ => p.getVert 1) ?_ ?_ ?_
    · intro p hp
      obtain ⟨x, h1, h2, rfl⟩ := hwalk_mid p (G.mem_finsetWalkLength_iff.mp hp)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (hmem_iff x).mpr ⟨h1, h2⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨x₁, h11, h12, rfl⟩ := hwalk_mid p₁ (G.mem_finsetWalkLength_iff.mp hp₁)
      obtain ⟨x₂, h21, h22, rfl⟩ := hwalk_mid p₂ (G.mem_finsetWalkLength_iff.mp hp₂)
      simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at heq
      subst heq
      rfl
    · intro x hx
      obtain ⟨h1, h2⟩ := (hmem_iff x).mp (Finset.mem_sdiff.mp hx).2
      exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
        G.mem_finsetWalkLength_iff.mpr rfl, rfl⟩
  constructor
  · rw [hsigma, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  · intro x
    rw [sigmaThrough, hd]
    by_cases hx : x ∈ closeVerts Gᶜ s(v, w)
    · simp only [hx, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp ⟨hmem, hxv, hxw⟩
      obtain ⟨y, h1, h2, rfl⟩ := hwalk_mid p (G.mem_finsetWalkLength_iff.mp hp)
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hxv rfl
      · exact ((hmem_iff x).mpr ⟨h1, h2⟩) hx
      · exact hxw rfl
    · simp only [hx, ↓reduceIte]
      obtain ⟨h1, h2⟩ := (hmem_iff x).mp hx
      have hxv : x ≠ v := (G.ne_of_adj h1).symm
      have hxw : x ≠ w := G.ne_of_adj h2
      have hfilt : (G.finsetWalkLength 2 v w).filter (fun p => x ∈ p.support ∧ x ≠ v ∧ x ≠ w) =
          {Walk.cons h1 (Walk.cons h2 Walk.nil)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton, G.mem_finsetWalkLength_iff]
        constructor
        · intro ⟨hlen, hmem, _, _⟩
          obtain ⟨y, h1', h2', rfl⟩ := hwalk_mid p hlen
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact absurd rfl hxv
          · rfl
          · exact absurd rfl hxw
        · rintro rfl
          exact ⟨rfl, by simp, hxv, hxw⟩
      rw [hfilt, Finset.card_singleton]

/-- Lemma `lem-weight` and Corollary `cor-weight`: in a `LowBUG`, `coB Gᶜ` is constant and
every edge of `Gᶜ` is close to fewer than `n` vertices. -/
private lemma lowBUG_to_coBUG [DecidableRel Gᶜ.Adj] (hLow : LowBUG G) :
    Gᶜ.edgeFinset.card < n ∧
    (∀ e ∈ Gᶜ.edgeFinset, (closeVerts Gᶜ e).card < n) ∧
    (∀ x y : Fin n, coB Gᶜ x = coB Gᶜ y) := by
  have hEdge : Gᶜ.edgeFinset.card < n := card_compl_edges_lt_n G hLow
  have hCloseLt : ∀ e ∈ Gᶜ.edgeFinset, (closeVerts Gᶜ e).card < n := by
    intro e he
    induction e using Sym2.ind with
    | _ v w =>
      have hvw : Gᶜ.Adj v w := mem_edgeFinset.mp he
      have hd : G.dist v w = 2 := dist_eq_two_of_compl_adj G hLow hvw
      have hpos : 0 < sigma G v w := sigma_pos_of_connected G hLow.1 v w
      have hsig := (sigma_and_sigmaThrough_of_dist_two G hvw hd).1
      omega
  have hBetw : ∀ x : Fin n,
      betweenness G x = (∑ e ∈ Gᶜ.edgeFinset, edgeWeight Gᶜ e) - coB Gᶜ x := by
    intro x
    have h1 : betweenness G x =
        ∑ v : Fin n, ∑ w : Fin n,
          if v < w ∧ Gᶜ.Adj v w then
            (if x ∈ closeVerts Gᶜ s(v, w) then 0 else edgeWeight Gᶜ s(v, w))
          else 0 := by
      simp only [betweenness]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      by_cases hlt : v < w
      · by_cases hvw : Gᶜ.Adj v w
        · simp only [hlt, hvw, and_self, ↓reduceIte]
          have hd := dist_eq_two_of_compl_adj G hLow hvw
          obtain ⟨hsig, hst⟩ := sigma_and_sigmaThrough_of_dist_two G hvw hd
          have hcl := hCloseLt s(v, w) ((mem_edgeFinset (G := Gᶜ)).mpr hvw)
          rw [hst x, hsig]
          split_ifs
          · simp
          · rw [edgeWeight, Nat.cast_one, one_div, Nat.cast_sub hcl.le]
        · simp only [hlt, hvw, and_false, ↓reduceIte]
          have hne : v ≠ w := hlt.ne
          have hadj : G.Adj v w := by
            have := mt (compl_adj G v w).mpr hvw
            push Not at this
            exact this hne
          have hd1 : G.dist v w = 1 := G.dist_eq_one_iff_adj.mpr hadj
          have hst0 : sigmaThrough G v w x = 0 := by
            rw [sigmaThrough, hd1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro p hp ⟨hmem, hxv, hxw⟩
            have hlen : p.length = 1 := G.mem_finsetWalkLength_iff.mp hp
            cases p with
            | nil => simp at hlen
            | cons _ q =>
              cases q with
              | nil =>
                simp at hmem
                rcases hmem with rfl | rfl
                · exact hxv rfl
                · exact hxw rfl
              | cons _ _ => simp at hlen
          simp [hst0]
      · simp [hlt]
    have hsplit : (∑ e ∈ Gᶜ.edgeFinset, if x ∈ closeVerts Gᶜ e then (0 : ℚ) else edgeWeight Gᶜ e) =
        ∑ e ∈ Gᶜ.edgeFinset.filter (fun e => ¬ x ∈ closeVerts Gᶜ e), edgeWeight Gᶜ e := by
      rw [← Finset.sum_filter_not_add_sum_filter Gᶜ.edgeFinset (fun e => x ∈ closeVerts Gᶜ e)]
      have h0 : (∑ e ∈ Gᶜ.edgeFinset.filter (fun e => x ∈ closeVerts Gᶜ e),
          if x ∈ closeVerts Gᶜ e then (0 : ℚ) else edgeWeight Gᶜ e) = 0 :=
        Finset.sum_eq_zero fun e he => by simp [(Finset.mem_filter.mp he).2]
      have hrest : (∑ e ∈ Gᶜ.edgeFinset.filter (fun e => ¬ x ∈ closeVerts Gᶜ e),
          if x ∈ closeVerts Gᶜ e then (0 : ℚ) else edgeWeight Gᶜ e) =
          ∑ e ∈ Gᶜ.edgeFinset.filter (fun e => ¬ x ∈ closeVerts Gᶜ e), edgeWeight Gᶜ e :=
        Finset.sum_congr rfl fun e he => by simp [(Finset.mem_filter.mp he).2]
      rw [h0, add_zero, hrest]
    rw [h1, sum_lt_adj_eq_sum_edgeFinset Gᶜ (fun e => if x ∈ closeVerts Gᶜ e then 0 else edgeWeight Gᶜ e),
      hsplit, coB, closeEdges]
    have htot := Finset.sum_filter_add_sum_filter_not Gᶜ.edgeFinset
      (fun e => x ∈ closeVerts Gᶜ e) (edgeWeight Gᶜ)
    linarith
  refine ⟨hEdge, hCloseLt, fun x y => ?_⟩
  have hxy := hLow.2.1 x y
  rw [hBetw x, hBetw y] at hxy
  linarith

end BetweennessToCompl

section CoBUGStructure

variable {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]

/-- A graph with fewer edges than vertices has a vertex of degree at most 1. -/
private lemma exists_deg_le_one (hEdge : H.edgeFinset.card < n) :
    ∃ x : Fin n, H.degree x ≤ 1 := by
  by_contra h
  push Not at h
  have hsum : ∑ v : Fin n, 2 ≤ ∑ v : Fin n, H.degree v :=
    Finset.sum_le_sum fun v _ => h v
  rw [H.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  omega

/-- If some vertex has degree 0, then `H` has no edges and is an equal star union (`l = 0`). -/
private lemma equalStarUnion_of_exists_deg_zero
    (hCloseLt : ∀ e ∈ H.edgeFinset, (closeVerts H e).card < n)
    (hCoB : ∀ x y, coB H x = coB H y)
    {x₀ : Fin n} (hdeg0 : H.degree x₀ = 0) :
    EqualStarUnion H := by
  have hce0 : closeEdges H x₀ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_closeEdges, closeVerts, Finset.mem_filter] at he
    rcases he.2.2 with ⟨u, _, hxu⟩
    have := (H.mem_neighborFinset x₀ u).mpr hxu
    have hpos : 0 < H.degree x₀ := by
      rw [← H.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, this⟩
    omega
  have hcoB0 : ∀ x, coB H x = 0 := fun x => by
    rw [hCoB x x₀, coB, hce0, Finset.sum_empty]
  have hnoEdge : ∀ u v, ¬ H.Adj u v := by
    intro u v huv
    have hmem : s(u, v) ∈ closeEdges H u := (mem_closeEdges_pair H).mpr ⟨huv, Or.inr huv⟩
    have hpos : 0 < coB H u := by
      rw [coB]
      exact Finset.sum_pos' (fun e he => (edgeWeight_pos H (hCloseLt _ ((mem_closeEdges H).mp he).1)).le)
        ⟨s(u, v), hmem, edgeWeight_pos H (hCloseLt _ ((mem_edgeFinset (G := H)).mpr huv))⟩
    linarith [hcoB0 u]
  refine ⟨0, fun K => ?_⟩
  induction K using ConnectedComponent.ind with
  | _ c =>
    have hsupp : (H.connectedComponentMk c).supp = {c} := by
      ext u
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_singleton_iff]
      constructor
      · intro hr
        obtain ⟨p⟩ := hr
        cases p with
        | nil => rfl
        | cons h _ => exact absurd h (hnoEdge _ _)
      · intro h
        rw [h]
    refine ⟨c, by simp [hsupp], by simp [hsupp], ?_⟩
    intro u hu v hv
    rw [hsupp] at hu hv
    simp only [Set.mem_singleton_iff] at hu hv
    subst hu; subst hv
    simp

omit [DecidableRel H.Adj] in
/-- Helper via induction on walk starting at `c`. -/
private lemma reachable_from_star_center {c u : Fin n}
    (hleaf : ∀ v, H.Adj c v → ∀ w, H.Adj v w → w = c)
    (hr : H.Reachable c u) : u = c ∨ H.Adj c u := by
  obtain ⟨p⟩ := hr
  have haux : ∀ {a b : Fin n} (q : H.Walk a b),
      (a = c ∨ H.Adj c a) → (b = c ∨ H.Adj c b) := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy r ih =>
      intro hx
      apply ih
      rcases hx with rfl | hcx
      · exact Or.inr hxy
      · exact Or.inl (hleaf x hcx y hxy)
  exact haux p (Or.inl rfl)

/-- A component containing a vertex of degree 1 is a star `K_{1, l}` with `coB = l / (n - (l + 1))`. -/
private lemma star_of_deg_one
    (hCloseLt : ∀ e ∈ H.edgeFinset, (closeVerts H e).card < n)
    (hCoB : ∀ x y, coB H x = coB H y)
    {x : Fin n} (hdeg1 : H.degree x = 1) :
    ∃ c : Fin n, H.Adj x c ∧ 1 ≤ H.degree c ∧
      StarComponent H (H.degree c) (H.connectedComponentMk c) ∧
      H.degree c + 1 < n ∧
      (∀ z : Fin n, coB H z = (H.degree c : ℚ) / ((n : ℚ) - (H.degree c + 1))) := by
  have hcard1 : (H.neighborFinset x).card = 1 := by
    rw [card_neighborFinset_eq_degree, hdeg1]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard1
  have hxc : H.Adj x c := (mem_neighborFinset H x c).mp (hc_eq ▸ Finset.mem_singleton_self c)
  have hx_uniq : ∀ u, H.Adj x u ↔ u = c := fun u => by
    rw [← mem_neighborFinset, hc_eq, Finset.mem_singleton]
  have hsub : closeEdges H x ⊆ closeEdges H c := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_closeEdges_pair] at he ⊢
      refine ⟨he.1, ?_⟩
      rcases he.2 with hxu | hxv
      · rw [hx_uniq] at hxu; subst hxu; exact Or.inr he.1
      · rw [hx_uniq] at hxv; subst hxv; exact Or.inl he.1.symm
  have heq_ce : closeEdges H x = closeEdges H c := closeEdges_eq_of_subset H hCloseLt hCoB hsub
  have hleaf : ∀ u, H.Adj c u → ∀ w, H.Adj u w → w = c := by
    intro u hcu w huw
    have hmem : s(u, w) ∈ closeEdges H c := (mem_closeEdges_pair H).mpr ⟨huw, Or.inl hcu⟩
    rw [← heq_ce, mem_closeEdges_pair] at hmem
    rcases hmem.2 with hxu | hxw
    · rw [hx_uniq] at hxu
      subst hxu
      exact absurd hcu (H.loopless.irrefl u)
    · exact (hx_uniq w).mp hxw
  have hsupp : (H.connectedComponentMk c).supp = insert c (H.neighborFinset c : Set (Fin n)) := by
    ext u
    simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_insert_iff,
      Finset.mem_coe, mem_neighborFinset]
    constructor
    · intro hr
      exact reachable_from_star_center H hleaf hr.symm
    · rintro (h | hcu)
      · rw [h]
      · exact hcu.symm.reachable
  have hc_not_mem : c ∉ H.neighborFinset c :=
    fun h => H.loopless.irrefl c ((mem_neighborFinset H c c).mp h)
  have hncard : (H.connectedComponentMk c).supp.ncard = H.degree c + 1 := by
    rw [hsupp, ← Finset.coe_insert, Set.ncard_coe_finset, Finset.card_insert_of_notMem hc_not_mem,
      card_neighborFinset_eq_degree]
  have hstar : StarComponent H (H.degree c) (H.connectedComponentMk c) := by
    refine ⟨c, by simp [hsupp], hncard, ?_⟩
    intro u hu v hv
    rw [hsupp] at hu hv
    simp only [Set.mem_insert_iff, Finset.mem_coe, mem_neighborFinset] at hu hv
    constructor
    · intro huv
      refine ⟨H.ne_of_adj huv, ?_⟩
      rcases hu with rfl | hcu
      · exact Or.inl rfl
      · exact Or.inr (hleaf u hcu v huv)
    · rintro ⟨hne, rfl | rfl⟩
      · exact hv.resolve_left hne.symm
      · exact (hu.resolve_left hne).symm
  have hdeg_pos : 1 ≤ H.degree c := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset H c x).mpr hxc.symm⟩
  have hcv_edge : ∀ u, H.Adj c u → closeVerts H s(c, u) = insert c (H.neighborFinset c) := by
    intro u hcu
    ext y
    rw [mem_closeVerts_pair, Finset.mem_insert, mem_neighborFinset]
    constructor
    · rintro (hyc | hyu)
      · exact Or.inr hyc.symm
      · exact Or.inl (hleaf u hcu y hyu.symm)
    · rintro (rfl | hcy)
      · exact Or.inr hcu
      · exact Or.inl hcy.symm
  have hlt_n : H.degree c + 1 < n := by
    have h1 := hCloseLt s(c, x) ((mem_edgeFinset (G := H)).mpr hxc.symm)
    rw [hcv_edge x hxc.symm, Finset.card_insert_of_notMem hc_not_mem, card_neighborFinset_eq_degree] at h1
    exact h1
  have hcoB_x : coB H x = (H.degree c : ℚ) / ((n : ℚ) - (H.degree c + 1)) := by
    have hce_x : closeEdges H x = (H.neighborFinset c).image (fun u => s(c, u)) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_closeEdges_pair, Finset.mem_image, mem_neighborFinset]
        constructor
        · intro ⟨huv, h⟩
          rcases h with hxu | hxv
          · rw [hx_uniq] at hxu; subst hxu; exact ⟨v, huv, rfl⟩
          · rw [hx_uniq] at hxv; subst hxv; exact ⟨u, huv.symm, Sym2.eq_swap⟩
        · rintro ⟨w, hcw, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hcw, Or.inl hxc⟩
          · exact ⟨hcw.symm, Or.inr hxc⟩
    rw [coB, hce_x]
    have hinj : Set.InjOn (fun u => s(c, u)) (H.neighborFinset c : Set (Fin n)) := by
      intro u₁ _ u₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl
    rw [Finset.sum_image hinj]
    have hterm : ∀ u ∈ H.neighborFinset c, edgeWeight H s(c, u) = ((n : ℚ) - (H.degree c + 1))⁻¹ := by
      intro u hu
      rw [edgeWeight, hcv_edge u ((mem_neighborFinset H c u).mp hu),
        Finset.card_insert_of_notMem hc_not_mem, card_neighborFinset_eq_degree]
      push_cast; rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_neighborFinset_eq_degree,
      nsmul_eq_mul, div_eq_mul_inv]
  exact ⟨c, hxc, hdeg_pos, hstar, hlt_n, fun z => (hCoB z x).trans hcoB_x⟩

/-- Every star component `K_{1, l}` has `l` edges and `l + 1` vertices. -/
private lemma starComponent_card_edges {l : ℕ} {K : H.ConnectedComponent}
    (hK : StarComponent H l K) {W : Finset (Fin n)}
    (hW_mem : ∀ v, v ∈ W ↔ H.connectedComponentMk v = K) :
    W.card = l + 1 ∧ (edgesIn H W).card = l := by
  rcases hK with ⟨c, hcK, hncard, hadj⟩
  have hW_coe : (W : Set (Fin n)) = K.supp := by
    ext v
    simp [hW_mem, ConnectedComponent.mem_supp_iff]
  have hWcard : W.card = l + 1 := by
    rw [← Set.ncard_coe_finset, hW_coe, hncard]
  have hcW : c ∈ W := by
    rw [← Finset.mem_coe, hW_coe]; exact hcK
  have hedge_eq : edgesIn H W = (W.erase c).image (fun u => s(c, u)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [edgesIn, Finset.mem_filter, mem_edgeFinset, Sym2.mem_iff, Finset.mem_image,
        Finset.mem_erase]
      constructor
      · intro ⟨huv, hmem⟩
        have hu : u ∈ K.supp := by rw [← hW_coe, Finset.mem_coe]; exact hmem u (Or.inl rfl)
        have hv : v ∈ K.supp := by rw [← hW_coe, Finset.mem_coe]; exact hmem v (Or.inr rfl)
        obtain ⟨hne, h⟩ := (hadj u hu v hv).mp huv
        rcases h with rfl | rfl
        · exact ⟨v, ⟨hne.symm, hmem v (Or.inr rfl)⟩, rfl⟩
        · exact ⟨u, ⟨hne, hmem u (Or.inl rfl)⟩, Sym2.eq_swap⟩
      · rintro ⟨w, ⟨hwc, hwW⟩, heq⟩
        have hwK : w ∈ K.supp := by rw [← hW_coe, Finset.mem_coe]; exact hwW
        have hcw : H.Adj c w := (hadj c hcK w hwK).mpr ⟨hwc.symm, Or.inl rfl⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hcw, fun a ha => by rcases ha with h | h <;> rw [h] <;> assumption⟩
        · exact ⟨hcw.symm, fun a ha => by rcases ha with h | h <;> rw [h] <;> assumption⟩
  have hinj : Set.InjOn (fun u => s(c, u)) ((W.erase c) : Set (Fin n)) := by
    intro u₁ _ u₂ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rfl
  refine ⟨hWcard, ?_⟩
  rw [hedge_eq, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hcW, hWcard]
  omega

/-- If `K` is a component with a vertex of degree 1, then it is a `StarComponent H l K` for the
unique `l` determined by `coB`. -/
private lemma starComponent_eq_l_of_deg_one
    (hCloseLt : ∀ e ∈ H.edgeFinset, (closeVerts H e).card < n)
    (hCoB : ∀ x y, coB H x = coB H y)
    {l : ℕ} (hl_lt : l + 1 < n)
    (hcoB_l : ∀ z, coB H z = (l : ℚ) / ((n : ℚ) - (l + 1)))
    {x : Fin n} (hdeg1 : H.degree x = 1) :
    StarComponent H l (H.connectedComponentMk x) := by
  obtain ⟨c, hxc, _, hstar, hlt_c, hcoB_c⟩ := star_of_deg_one H hCloseLt hCoB hdeg1
  have heq_rat : (H.degree c : ℚ) / ((n : ℚ) - (H.degree c + 1)) = (l : ℚ) / ((n : ℚ) - (l + 1)) := by
    rw [← hcoB_c x, hcoB_l x]
  have hd1 : ((n : ℚ) - (H.degree c + 1)) ≠ 0 := by
    have : (H.degree c + 1 : ℚ) < n := by exact_mod_cast hlt_c
    linarith
  have hd2 : ((n : ℚ) - (l + 1)) ≠ 0 := by
    have : (l + 1 : ℚ) < n := by exact_mod_cast hl_lt
    linarith
  have hcross : (H.degree c : ℚ) * ((n : ℚ) - (l + 1)) = (l : ℚ) * ((n : ℚ) - (H.degree c + 1)) :=
    (div_eq_div_iff hd1 hd2).mp heq_rat
  have hdeg_eq : H.degree c = l := by
    have hn_pos : (1 : ℚ) < n := by
      have : (l + 1 : ℚ) < n := by exact_mod_cast hl_lt
      have : (0 : ℚ) ≤ l := Nat.cast_nonneg l
      linarith
    have hdiff : ((H.degree c : ℚ) - l) * ((n : ℚ) - 1) = 0 := by linarith
    have hne : (n : ℚ) - 1 ≠ 0 := by linarith
    have : (H.degree c : ℚ) = l := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne)
    exact_mod_cast this
  have hcomp_eq : H.connectedComponentMk x = H.connectedComponentMk c :=
    ConnectedComponent.eq.mpr hxc.reachable
  rw [hcomp_eq, ← hdeg_eq]
  exact hstar

/-- Partitioning `V` into star components `K_{1, l}` and the remaining vertices `U`:
every union of components `W ⊆ U` satisfies `n ≥ (e_W - v_W + 1)(l + 1) + v_W`. -/
private lemma excess_lower_bound_n
    (hEdge : H.edgeFinset.card < n)
    {l : ℕ}
    {U : Finset (Fin n)}
    (hU_mem : ∀ v, v ∈ U ↔ ¬ StarComponent H l (H.connectedComponentMk v))
    (hU_deg : ∀ v ∈ U, 2 ≤ H.degree v)
    {W : Finset (Fin n)}
    (hWU : W ⊆ U)
    (hW_closed : ∀ a ∈ W, ∀ b, H.Adj a b → b ∈ W) :
    ((edgesIn H W).card - W.card + 1) * (l + 1) + W.card ≤ n ∧ W.card ≤ (edgesIn H W).card := by
  classical
  have hU_closed : ∀ a ∈ U, ∀ b, H.Adj a b → b ∈ U := by
    intro a ha b hab
    rw [hU_mem] at ha ⊢
    have hcomp : H.connectedComponentMk a = H.connectedComponentMk b :=
      ConnectedComponent.eq.mpr hab.reachable
    rwa [← hcomp]
  have hUdiff_closed : ∀ a ∈ U \ W, ∀ b, H.Adj a b → b ∈ U \ W := by
    intro a ha b hab
    rw [Finset.mem_sdiff] at ha ⊢
    refine ⟨hU_closed a ha.1 b hab, fun hbW => ha.2 (hW_closed b hbW a hab.symm)⟩
  have hW_ege : W.card ≤ (edgesIn H W).card := by
    have hsum := sum_deg_eq_twice_edgesIn H hW_closed
    have h2 : 2 * W.card ≤ ∑ x ∈ W, H.degree x := by
      calc 2 * W.card = ∑ _x ∈ W, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ W, H.degree x := Finset.sum_le_sum fun x hx => hU_deg x (hWU hx)
    omega
  have hUdiff_ege : (U \ W).card ≤ (edgesIn H (U \ W)).card := by
    have hsum := sum_deg_eq_twice_edgesIn H hUdiff_closed
    have h2 : 2 * (U \ W).card ≤ ∑ x ∈ U \ W, H.degree x := by
      calc 2 * (U \ W).card = ∑ _x ∈ U \ W, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ U \ W, H.degree x := Finset.sum_le_sum fun x hx => hU_deg x (Finset.mem_sdiff.mp hx).1
    omega
  let S_comps : Finset H.ConnectedComponent :=
    Finset.univ.filter fun K => StarComponent H l K
  have hV_part : (Finset.univ \ U).card = S_comps.card * (l + 1) := by
    have hbi : Finset.univ \ U = S_comps.biUnion (fun K => Finset.univ.filter fun v => H.connectedComponentMk v = K) := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hU_mem, not_not,
        Finset.mem_biUnion, Finset.mem_filter, S_comps]
      constructor
      · intro h; exact ⟨H.connectedComponentMk v, h, rfl⟩
      · rintro ⟨K, hK, rfl⟩; exact hK
    rw [hbi, Finset.card_biUnion]
    · have hc : ∀ K ∈ S_comps, (Finset.univ.filter fun v => H.connectedComponentMk v = K).card = l + 1 := by
        intro K hK
        exact (starComponent_card_edges H (Finset.mem_filter.mp hK).2 (fun v => by simp)).1
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    · intro K₁ _ K₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  have hn_eq : n = S_comps.card * (l + 1) + U.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    rw [hV_part, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  have hE_part : H.edgeFinset.card = S_comps.card * l + (edgesIn H U).card := by
    have hdisj : Disjoint (S_comps.biUnion fun K => edgesIn H (Finset.univ.filter fun v => H.connectedComponentMk v = K)) (edgesIn H U) := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_biUnion.mp he₁ with ⟨K, hK, heK⟩
      induction e using Sym2.ind with
      | _ a b =>
        rw [edgesIn, Finset.mem_filter] at heK he₂
        have haK : H.connectedComponentMk a = K := (Finset.mem_filter.mp (heK.2 a (Sym2.mem_mk_left a b))).2
        have haU : a ∈ U := he₂.2 a (Sym2.mem_mk_left a b)
        exact (hU_mem a).mp haU (haK ▸ (Finset.mem_filter.mp hK).2)
    have hunion : (S_comps.biUnion fun K => edgesIn H (Finset.univ.filter fun v => H.connectedComponentMk v = K)) ∪ edgesIn H U = H.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_union, Finset.mem_biUnion, edgesIn, Finset.mem_filter,
          Finset.mem_univ, true_and, S_comps]
        constructor
        · rintro (⟨_, _, he, _⟩ | ⟨he, _⟩) <;> exact he
        · intro he
          have hab : H.Adj a b := mem_edgeFinset.mp he
          have hcomp : H.connectedComponentMk a = H.connectedComponentMk b :=
            ConnectedComponent.eq.mpr hab.reachable
          by_cases hst : StarComponent H l (H.connectedComponentMk a)
          · left
            refine ⟨H.connectedComponentMk a, hst, he, ?_⟩
            intro u hu
            rw [Sym2.mem_iff] at hu
            rcases hu with h | h
            · rw [h]
            · rw [h]; exact hcomp.symm
          · right
            refine ⟨he, ?_⟩
            intro u hu
            rw [Sym2.mem_iff] at hu
            rcases hu with h | h
            · rw [h]; exact (hU_mem a).mpr hst
            · rw [h]; exact (hU_mem b).mpr (hcomp ▸ hst)
    rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion]
    · have hc : ∀ K ∈ S_comps, (edgesIn H (Finset.univ.filter fun v => H.connectedComponentMk v = K)).card = l := by
        intro K hK
        exact (starComponent_card_edges H (Finset.mem_filter.mp hK).2 (fun v => by simp)).2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    · intro K₁ _ K₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      induction e using Sym2.ind with
      | _ a b =>
        rw [edgesIn, Finset.mem_filter] at he₁ he₂
        have h1 := (Finset.mem_filter.mp (he₁.2 a (Sym2.mem_mk_left a b))).2
        have h2 := (Finset.mem_filter.mp (he₂.2 a (Sym2.mem_mk_left a b))).2
        exact hne (h1.symm.trans h2)
  have hEU_split : (edgesIn H U).card = (edgesIn H W).card + (edgesIn H (U \ W)).card := by
    have hdisj : Disjoint (edgesIn H W) (edgesIn H (U \ W)) := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      induction e using Sym2.ind with
      | _ a b =>
        rw [edgesIn, Finset.mem_filter] at he₁ he₂
        exact (Finset.mem_sdiff.mp (he₂.2 a (Sym2.mem_mk_left a b))).2 (he₁.2 a (Sym2.mem_mk_left a b))
    have hunion : edgesIn H W ∪ edgesIn H (U \ W) = edgesIn H U := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_union, edgesIn, Finset.mem_filter, Sym2.mem_iff]
        constructor
        · rintro (⟨he, h⟩ | ⟨he, h⟩)
          · exact ⟨he, fun u hu => hWU (h u hu)⟩
          · exact ⟨he, fun u hu => (Finset.mem_sdiff.mp (h u hu)).1⟩
        · intro ⟨he, h⟩
          have haU : a ∈ U := h a (Or.inl rfl)
          have hbU : b ∈ U := h b (Or.inr rfl)
          have hab : H.Adj a b := mem_edgeFinset.mp he
          by_cases haW : a ∈ W
          · left
            refine ⟨he, fun u hu => ?_⟩
            rcases hu with h1 | h1
            · exact h1 ▸ haW
            · exact h1 ▸ hW_closed a haW b hab
          · right
            refine ⟨he, fun u hu => ?_⟩
            rcases hu with h1 | h1
            · exact h1 ▸ Finset.mem_sdiff.mpr ⟨haU, haW⟩
            · exact h1 ▸ Finset.mem_sdiff.mpr ⟨hbU, fun hbW => haW (hW_closed b hbW a hab.symm)⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hU_card_split : U.card = W.card + (U \ W).card := by
    have := Finset.card_sdiff_add_card_eq_card hWU
    omega
  have hS_mul : S_comps.card * (l + 1) = S_comps.card * l + S_comps.card := by ring
  have hK_ge : (edgesIn H W).card - W.card + 1 ≤ S_comps.card := by omega
  refine ⟨?_, hW_ege⟩
  have hmul : ((edgesIn H W).card - W.card + 1) * (l + 1) ≤ S_comps.card * (l + 1) :=
    Nat.mul_le_mul_right (l + 1) hK_ge
  omega

/-- Key Jensen-type contradiction: no nonempty closed subset `W ⊆ U` can have
`m_W ≥ l + 1` and `t_W < l + 1`. -/
private lemma jensen_contradiction
    (hCloseLt : ∀ e ∈ H.edgeFinset, (closeVerts H e).card < n)
    {l : ℕ} (hl_pos : 1 ≤ l) (hl_lt : l + 1 < n)
    (hcoB_l : ∀ z, coB H z = (l : ℚ) / ((n : ℚ) - (l + 1)))
    {W : Finset (Fin n)} (hW_ne : W.Nonempty)
    (hW_closed : ∀ a ∈ W, ∀ b, H.Adj a b → b ∈ W)
    (hW_ege : W.card ≤ (edgesIn H W).card)
    (hn_lb : ((edgesIn H W).card - W.card + 1) * (l + 1) + W.card ≤ n)
    (hm_ge : ((l : ℚ) + 1) * (W.card : ℚ) ≤ (∑ e ∈ edgesIn H W, ((closeVerts H e).card : ℚ)))
    (ht_lt : (∑ e ∈ edgesIn H W, ((closeVerts H e).card : ℚ)) < ((l : ℚ) + 1) * ((edgesIn H W).card : ℚ)) :
    False := by
  set S : ℚ := ∑ e ∈ edgesIn H W, ((closeVerts H e).card : ℚ)
  set v : ℚ := (W.card : ℚ)
  set eW : ℚ := ((edgesIn H W).card : ℚ)
  have hv_pos : 0 < v := Nat.cast_pos.mpr hW_ne.card_pos
  have heW_ge_v : v ≤ eW := Nat.cast_le.mpr hW_ege
  have heW_pos : 0 < eW := hv_pos.trans_le heW_ge_v
  set m : ℚ := S / v
  set t : ℚ := S / eW
  have hm_ge1 : (l : ℚ) + 1 ≤ m := by
    rw [le_div_iff₀ hv_pos]; exact hm_ge
  have ht_lt1 : t < (l : ℚ) + 1 := by
    rw [div_lt_iff₀ heW_pos]; exact ht_lt
  have hS_le_ev : S ≤ eW * v := by
    calc S = ∑ e ∈ edgesIn H W, ((closeVerts H e).card : ℚ) := rfl
      _ ≤ ∑ _e ∈ edgesIn H W, v := Finset.sum_le_sum fun e he =>
            Nat.cast_le.mpr (Finset.card_le_card (closeVerts_subset_of_closed H hW_closed he))
      _ = eW * v := by rw [Finset.sum_const, nsmul_eq_mul]
  have ht_le_v : t ≤ v := by
    rw [div_le_iff₀ heW_pos]; linarith
  have ht_pos : 0 < t := by
    have hS_pos : 0 < S := by
      have : (0 : ℚ) < ((l : ℚ) + 1) * v := by positivity
      linarith
    exact div_pos hS_pos heW_pos
  have hn_gt_l1 : (l : ℚ) + 1 < (n : ℚ) := by exact_mod_cast hl_lt
  have hnt_pos : 0 < (n : ℚ) - t := by linarith
  have hnl_pos : 0 < (n : ℚ) - ((l : ℚ) + 1) := by linarith
  have hjensen : eW * (t / ((n : ℚ) - t)) ≤
      ∑ e ∈ edgesIn H W, ((closeVerts H e).card : ℚ) * edgeWeight H e := by
    have hpt : ∀ e ∈ edgesIn H W,
        t / ((n : ℚ) - t) + ((n : ℚ) / ((n : ℚ) - t) ^ 2) * (((closeVerts H e).card : ℚ) - t) ≤
          ((closeVerts H e).card : ℚ) * edgeWeight H e := by
      intro e he
      set y : ℚ := ((closeVerts H e).card : ℚ)
      have hny_pos : 0 < (n : ℚ) - y := by
        have hlt := hCloseLt e (Finset.mem_filter.mp he).1
        have hy_lt : y < (n : ℚ) := Nat.cast_lt.mpr hlt
        linarith
      have hn_pos : (0 : ℚ) < (n : ℚ) := by linarith
      rw [edgeWeight, ← div_eq_mul_inv]
      have hdiff : y / ((n : ℚ) - y) -
          (t / ((n : ℚ) - t) + ((n : ℚ) / ((n : ℚ) - t) ^ 2) * (y - t)) =
          (n : ℚ) * (y - t) ^ 2 / (((n : ℚ) - y) * ((n : ℚ) - t) ^ 2) := by
        field_simp
        ring
      have hnn : 0 ≤ (n : ℚ) * (y - t) ^ 2 / (((n : ℚ) - y) * ((n : ℚ) - t) ^ 2) := by positivity
      linarith
    have hsum := Finset.sum_le_sum hpt
    have hzero : ∑ e ∈ edgesIn H W, (((closeVerts H e).card : ℚ) - t) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      change S - eW * (S / eW) = 0
      rw [mul_div_cancel₀ _ heW_pos.ne', sub_self]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul] at hsum
    exact hsum
  have hsum_coB : ∑ e ∈ edgesIn H W, ((closeVerts H e).card : ℚ) * edgeWeight H e =
      v * ((l : ℚ) / ((n : ℚ) - ((l : ℚ) + 1))) := by
    rw [← sum_coB_eq_sum_edges H hW_closed]
    have hc : ∀ x ∈ W, coB H x = (l : ℚ) / ((n : ℚ) - ((l : ℚ) + 1)) := fun x _ => hcoB_l x
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  have h_et_eq_vm : eW * t = v * m := by
    simp only [t, m]
    rw [mul_div_cancel₀ _ heW_pos.ne', mul_div_cancel₀ _ hv_pos.ne']
  have hrat : m / ((n : ℚ) - t) ≤ (l : ℚ) / ((n : ℚ) - ((l : ℚ) + 1)) := by
    have h1 : v * (m / ((n : ℚ) - t)) ≤ v * ((l : ℚ) / ((n : ℚ) - ((l : ℚ) + 1))) := by
      calc v * (m / ((n : ℚ) - t)) = (v * m) / ((n : ℚ) - t) := by ring
        _ = (eW * t) / ((n : ℚ) - t) := by rw [h_et_eq_vm]
        _ = eW * (t / ((n : ℚ) - t)) := by ring
        _ ≤ ∑ e ∈ edgesIn H W, ((closeVerts H e).card : ℚ) * edgeWeight H e := hjensen
        _ = v * ((l : ℚ) / ((n : ℚ) - ((l : ℚ) + 1))) := hsum_coB
    exact le_of_mul_le_mul_left h1 hv_pos
  have hcross : m * ((n : ℚ) - ((l : ℚ) + 1)) ≤ (l : ℚ) * ((n : ℚ) - t) :=
    (div_le_div_iff₀ hnt_pos hnl_pos).mp hrat
  have hn_lb_q : (eW - v + 1) * ((l : ℚ) + 1) + v ≤ (n : ℚ) := by
    have hcast : (((((edgesIn H W).card - W.card + 1) * (l + 1) + W.card : ℕ) : ℚ)) ≤ (n : ℚ) := by
      exact_mod_cast hn_lb
    push_cast at hcast
    rw [Nat.cast_sub hW_ege] at hcast
    exact hcast
  have hev_ge_mt : m - t ≤ eW - v := by
    have h1 : (eW - v) * t = v * (m - t) := by linarith [h_et_eq_vm]
    have hmt_pos : 0 < m - t := by linarith
    have h2 : t * (m - t) ≤ v * (m - t) := mul_le_mul_of_nonneg_right ht_le_v hmt_pos.le
    nlinarith
  have hn_lb2 : (m - t + 1) * ((l : ℚ) + 1) + t ≤ (n : ℚ) := by
    have : (m - t) * ((l : ℚ) + 1) ≤ (eW - v) * ((l : ℚ) + 1) :=
      mul_le_mul_of_nonneg_right hev_ge_mt (by positivity)
    linarith
  have hl_ge1 : (1 : ℚ) ≤ (l : ℚ) := by exact_mod_cast hl_pos
  nlinarith

/-- Case A excluded: there exists an edge in `U` with at least `l + 1` close vertices. -/
private lemma exists_large_closeVerts_edge
    (hCloseLt : ∀ e ∈ H.edgeFinset, (closeVerts H e).card < n)
    {l : ℕ} (hl_pos : 1 ≤ l) (hl_lt : l + 1 < n)
    (hcoB_l : ∀ z, coB H z = (l : ℚ) / ((n : ℚ) - (l + 1)))
    {U : Finset (Fin n)} (hU_ne : U.Nonempty)
    (hU_closed : ∀ a ∈ U, ∀ b, H.Adj a b → b ∈ U)
    (hU_ege : U.card ≤ (edgesIn H U).card)
    (hn_lb : ((edgesIn H U).card - U.card + 1) * (l + 1) + U.card ≤ n) :
    ∃ e ∈ edgesIn H U, l + 1 ≤ (closeVerts H e).card := by
  by_contra h
  push Not at h
  have hle_l : ∀ e ∈ edgesIn H U, (closeVerts H e).card ≤ l := fun e he => Nat.lt_succ_iff.mp (h e he)
  have hce_ge : ∀ x ∈ U, l + 1 ≤ (closeEdges H x).card := by
    intro x hx
    by_contra hlt
    push Not at hlt
    have hle : (closeEdges H x).card ≤ l := Nat.lt_succ_iff.mp hlt
    have hnl_pos : (0 : ℚ) < (n : ℚ) - (l : ℚ) := by
      have : (l + 1 : ℚ) < n := by exact_mod_cast hl_lt
      linarith
    have hcoB_ub : coB H x ≤ (l : ℚ) / ((n : ℚ) - (l : ℚ)) := by
      rw [coB]
      have hpt : ∀ e ∈ closeEdges H x, edgeWeight H e ≤ ((n : ℚ) - (l : ℚ))⁻¹ := by
        intro e he
        have heU := closeEdges_subset_edgesIn H hU_closed hx he
        have hcv : ((closeVerts H e).card : ℚ) ≤ (l : ℚ) := by exact_mod_cast hle_l e heU
        rw [edgeWeight]
        exact inv_anti₀ hnl_pos (by linarith)
      calc ∑ e ∈ closeEdges H x, edgeWeight H e
          ≤ ∑ _e ∈ closeEdges H x, ((n : ℚ) - (l : ℚ))⁻¹ := Finset.sum_le_sum hpt
        _ = ((closeEdges H x).card : ℚ) * ((n : ℚ) - (l : ℚ))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (l : ℚ) * ((n : ℚ) - (l : ℚ))⁻¹ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (inv_nonneg.mpr hnl_pos.le)
        _ = (l : ℚ) / ((n : ℚ) - (l : ℚ)) := by rw [div_eq_mul_inv]
    rw [hcoB_l x] at hcoB_ub
    have h1 : (0 : ℚ) < (n : ℚ) - ((l : ℚ) + 1) := by
      have : (l + 1 : ℚ) < n := by exact_mod_cast hl_lt
      linarith
    have hl_p : (0 : ℚ) < (l : ℚ) := by exact_mod_cast hl_pos
    have hcross := (div_le_div_iff₀ h1 hnl_pos).mp hcoB_ub
    nlinarith
  have hm_ge : ((l : ℚ) + 1) * (U.card : ℚ) ≤ ∑ e ∈ edgesIn H U, ((closeVerts H e).card : ℚ) := by
    have hsum_nat := sum_card_closeEdges_eq_sum_card_closeVerts H hU_closed
    have hsum_q : (∑ x ∈ U, ((closeEdges H x).card : ℚ)) =
        ∑ e ∈ edgesIn H U, ((closeVerts H e).card : ℚ) := by
      exact_mod_cast hsum_nat
    rw [← hsum_q]
    calc ((l : ℚ) + 1) * (U.card : ℚ)
        = ∑ _x ∈ U, ((l : ℚ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ U, ((closeEdges H x).card : ℚ) := Finset.sum_le_sum fun x hx => by
            exact_mod_cast hce_ge x hx
  have ht_lt : (∑ e ∈ edgesIn H U, ((closeVerts H e).card : ℚ)) < ((l : ℚ) + 1) * ((edgesIn H U).card : ℚ) := by
    have hEU_ne : (edgesIn H U).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hU_ne.card_pos hU_ege)
    calc ∑ e ∈ edgesIn H U, ((closeVerts H e).card : ℚ)
        < ∑ _e ∈ edgesIn H U, ((l : ℚ) + 1) := Finset.sum_lt_sum_of_nonempty hEU_ne fun e he => by
            have : (closeVerts H e).card < l + 1 := h e he
            exact_mod_cast this
      _ = ((l : ℚ) + 1) * ((edgesIn H U).card : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact jensen_contradiction H hCloseLt hl_pos hl_lt hcoB_l hU_ne hU_closed hU_ege hn_lb hm_ge ht_lt

/-- Structure of a component containing a degree-2 vertex in a triangle: it is `K_{1, 1, k}`
with every edge close to all `k + 2` vertices and every vertex close to all `2k + 1` edges. -/
private lemma deg2_triangle_component_structure
    (hCloseLt : ∀ e ∈ H.edgeFinset, (closeVerts H e).card < n)
    (hCoB : ∀ x y, coB H x = coB H y)
    {U : Finset (Fin n)}
    (hU_closed : ∀ a ∈ U, ∀ b, H.Adj a b → b ∈ U)
    (hU_deg : ∀ v ∈ U, 2 ≤ H.degree v)
    {w y z : Fin n} (hw : w ∈ U) (hdeg2 : H.degree w = 2)
    (hwy : H.Adj w y) (hwz : H.Adj w z) (hyz : H.Adj y z) :
    ∃ (W : Finset (Fin n)) (k : ℕ),
      1 ≤ k ∧ w ∈ W ∧ W ⊆ U ∧ (∀ a ∈ W, ∀ b, H.Adj a b → b ∈ W) ∧
      W.card = k + 2 ∧ (edgesIn H W).card = 2 * k + 1 ∧
      (∀ e ∈ edgesIn H W, closeVerts H e = W) ∧
      coB H w = ((2 * k + 1 : ℕ) : ℚ) / ((n : ℚ) - ((k + 2 : ℕ) : ℚ)) ∧
      k + 2 < n := by
  have hyz_ne : y ≠ z := H.ne_of_adj hyz
  have hNw : H.neighborFinset w = {y, z} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h
      · exact h ▸ (mem_neighborFinset H w y).mpr hwy
      · exact h ▸ (mem_neighborFinset H w z).mpr hwz
    · rw [Finset.card_pair hyz_ne, card_neighborFinset_eq_degree, hdeg2]
  have hmem_Nw : ∀ u, H.Adj w u → u = y ∨ u = z := fun u hwu => by
    have := (mem_neighborFinset H w u).mpr hwu
    rw [hNw, Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  have hce_wy : closeEdges H w = closeEdges H y := by
    refine closeEdges_eq_of_subset H hCloseLt hCoB fun e he => ?_
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_closeEdges_pair] at he ⊢
      refine ⟨he.1, ?_⟩
      rcases he.2 with hwa | hwb
      · rcases hmem_Nw a hwa with rfl | rfl
        · exact Or.inr he.1
        · exact Or.inl hyz
      · rcases hmem_Nw b hwb with rfl | rfl
        · exact Or.inl he.1.symm
        · exact Or.inr hyz
  have hce_wz : closeEdges H w = closeEdges H z := by
    refine closeEdges_eq_of_subset H hCloseLt hCoB fun e he => ?_
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_closeEdges_pair] at he ⊢
      refine ⟨he.1, ?_⟩
      rcases he.2 with hwa | hwb
      · rcases hmem_Nw a hwa with rfl | rfl
        · exact Or.inl hyz.symm
        · exact Or.inr he.1
      · rcases hmem_Nw b hwb with rfl | rfl
        · exact Or.inr hyz.symm
        · exact Or.inl he.1.symm
  have hq_adj : ∀ q : Fin n, (H.Adj y q ∨ H.Adj z q) → q ≠ y → q ≠ z →
      ∀ r : Fin n, H.Adj q r → r = y ∨ r = z := by
    intro q hq hqy hqz r hqr
    have hmem : s(q, r) ∈ closeEdges H w := by
      rcases hq with hyq | hzq
      · rw [hce_wy]; exact (mem_closeEdges_pair H).mpr ⟨hqr, Or.inl hyq⟩
      · rw [hce_wz]; exact (mem_closeEdges_pair H).mpr ⟨hqr, Or.inl hzq⟩
    rw [mem_closeEdges_pair] at hmem
    rcases hmem.2 with hwq | hwr
    · rcases hmem_Nw q hwq with rfl | rfl <;> contradiction
    · exact hmem_Nw r hwr
  have hyU : y ∈ U := hU_closed w hw y hwy
  have hzU : z ∈ U := hU_closed w hw z hwz
  have hq_both : ∀ q : Fin n, (H.Adj y q ∨ H.Adj z q) → q ≠ y → q ≠ z →
      H.Adj y q ∧ H.Adj z q := by
    intro q hq hqy hqz
    have hqU : q ∈ U := by
      rcases hq with hyq | hzq
      · exact hU_closed y hyU q hyq
      · exact hU_closed z hzU q hzq
    have hsub : H.neighborFinset q ⊆ {y, z} := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hq_adj q hq hqy hqz r ((mem_neighborFinset H q r).mp hr)
    have heq : H.neighborFinset q = {y, z} := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_pair hyz_ne, card_neighborFinset_eq_degree]
      exact hU_deg q hqU
    exact ⟨((mem_neighborFinset H q y).mp (heq ▸ Finset.mem_insert_self y {z})).symm,
           ((mem_neighborFinset H q z).mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z))).symm⟩
  let K : Finset (Fin n) := (H.neighborFinset y).erase z
  let W : Finset (Fin n) := insert y (insert z K)
  have hy_not_K : y ∉ K :=
    fun h => H.loopless.irrefl y ((mem_neighborFinset H y y).mp (Finset.mem_of_mem_erase h))
  have hz_not_K : z ∉ K := Finset.notMem_erase z _
  have hwK : w ∈ K := Finset.mem_erase.mpr ⟨H.ne_of_adj hwz, (mem_neighborFinset H y w).mpr hwy.symm⟩
  have hK_pos : 1 ≤ K.card := Finset.card_pos.mpr ⟨w, hwK⟩
  have hW_card : W.card = K.card + 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hz_not_K]
    simp [Finset.mem_insert, hyz_ne, hy_not_K]
  have hW_closed : ∀ a ∈ W, ∀ b, H.Adj a b → b ∈ W := by
    intro a ha b hab
    simp only [W, Finset.mem_insert] at ha ⊢
    rcases ha with h1 | h1 | haK
    · rw [h1] at hab
      by_cases hbz : b = z
      · exact Or.inr (Or.inl hbz)
      · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hbz, (mem_neighborFinset H y b).mpr hab⟩))
    · rw [h1] at hab
      by_cases hby : b = y
      · exact Or.inl hby
      · have hbz : b ≠ z := (H.ne_of_adj hab).symm
        have hyb := (hq_both b (Or.inr hab) hby hbz).1
        exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hbz, (mem_neighborFinset H y b).mpr hyb⟩))
    · have hay : H.Adj y a := (mem_neighborFinset H y a).mp (Finset.mem_of_mem_erase haK)
      have haz : a ≠ z := (Finset.mem_erase.mp haK).1
      rcases hq_adj a (Or.inl hay) (H.ne_of_adj hay).symm haz b hab with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have hWU : W ⊆ U := by
    intro a ha
    simp only [W, Finset.mem_insert] at ha
    rcases ha with rfl | rfl | haK
    · exact hyU
    · exact hzU
    · exact hU_closed y hyU a ((mem_neighborFinset H y a).mp (Finset.mem_of_mem_erase haK))
  have hEW_card : (edgesIn H W).card = 2 * K.card + 1 := by
    have hW_deg_sum : ∑ x ∈ W, H.degree x = 4 * K.card + 2 := by
      rw [Finset.sum_insert (by simp [Finset.mem_insert, hyz_ne, hy_not_K]),
        Finset.sum_insert hz_not_K]
      have hdy : H.degree y = K.card + 1 := by
        have hzNy : z ∈ H.neighborFinset y := (mem_neighborFinset H y z).mpr hyz
        have h1 := Finset.card_erase_add_one hzNy
        rw [card_neighborFinset_eq_degree] at h1
        change K.card + 1 = H.degree y at h1
        omega
      have hdz : H.degree z = K.card + 1 := by
        rw [← card_neighborFinset_eq_degree]
        have hNz : H.neighborFinset z = insert y K := by
          ext q
          simp only [mem_neighborFinset, Finset.mem_insert, K, Finset.mem_erase]
          constructor
          · intro hzq
            by_cases hqy : q = y
            · exact Or.inl hqy
            · have hqz : q ≠ z := (H.ne_of_adj hzq).symm
              exact Or.inr ⟨hqz, (hq_both q (Or.inr hzq) hqy hqz).1⟩
          · rintro (rfl | ⟨hqz, hyq⟩)
            · exact hyz.symm
            · exact (hq_both q (Or.inl hyq) (H.ne_of_adj hyq).symm hqz).2
        rw [hNz, Finset.card_insert_of_notMem hy_not_K]
      have hdK : ∀ q ∈ K, H.degree q = 2 := by
        intro q hq
        have hqz : q ≠ z := (Finset.mem_erase.mp hq).1
        have hyq : H.Adj y q := (mem_neighborFinset H y q).mp (Finset.mem_of_mem_erase hq)
        have hsub : H.neighborFinset q ⊆ {y, z} := by
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hq_adj q (Or.inl hyq) (H.ne_of_adj hyq).symm hqz r ((mem_neighborFinset H q r).mp hr)
        have hge := hU_deg q (hU_closed y hyU q hyq)
        have hle : H.degree q ≤ 2 := by
          rw [← card_neighborFinset_eq_degree]
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_pair hyz_ne])
        omega
      rw [hdy, hdz, Finset.sum_congr rfl hdK, Finset.sum_const, smul_eq_mul]
      omega
    have h2 := sum_deg_eq_twice_edgesIn H hW_closed
    omega
  have hcv_W : ∀ e ∈ edgesIn H W, closeVerts H e = W := by
    intro e he
    refine Finset.eq_of_subset_of_card_le (closeVerts_subset_of_closed H hW_closed he) ?_
    refine Finset.card_le_card fun x hx => ?_
    induction e using Sym2.ind with
    | _ a b =>
      rw [edgesIn, Finset.mem_filter] at he
      have hab : H.Adj a b := mem_edgeFinset.mp he.1
      have haW : a ∈ W := he.2 a (Sym2.mem_mk_left a b)
      have hor : a = y ∨ a = z ∨ b = y ∨ b = z := by
        simp only [W, Finset.mem_insert] at haW
        rcases haW with h1 | h1 | haK
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · have hay : H.Adj y a := (mem_neighborFinset H y a).mp (Finset.mem_of_mem_erase haK)
          have haz : a ≠ z := (Finset.mem_erase.mp haK).1
          rcases hq_adj a (Or.inl hay) (H.ne_of_adj hay).symm haz b hab with h2 | h2
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h2))
      rw [mem_closeVerts_pair]
      simp only [W, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxK
      · rcases hor with rfl | rfl | rfl | rfl
        · exact Or.inr hab
        · exact Or.inl hyz
        · exact Or.inl hab.symm
        · exact Or.inr hyz
      · rcases hor with rfl | rfl | rfl | rfl
        · exact Or.inl hyz.symm
        · exact Or.inr hab
        · exact Or.inr hyz.symm
        · exact Or.inl hab.symm
      · have hyx : H.Adj y x := (mem_neighborFinset H y x).mp (Finset.mem_of_mem_erase hxK)
        have hxz : x ≠ z := (Finset.mem_erase.mp hxK).1
        have hzx : H.Adj z x := (hq_both x (Or.inl hyx) (H.ne_of_adj hyx).symm hxz).2
        rcases hor with rfl | rfl | rfl | rfl
        · exact Or.inl hyx.symm
        · exact Or.inl hzx.symm
        · exact Or.inr hyx.symm
        · exact Or.inr hzx.symm
  have hwW : w ∈ W := by simp [W, hwK]
  have hce_w_eq : closeEdges H w = edgesIn H W := by
    refine Finset.eq_of_subset_of_card_le (closeEdges_subset_edgesIn H hW_closed hwW) ?_
    refine Finset.card_le_card fun e he => ?_
    rw [mem_closeEdges]
    exact ⟨(Finset.mem_filter.mp he).1, by rw [hcv_W e he]; exact hwW⟩
  have hcoB_w : coB H w = ((2 * K.card + 1 : ℕ) : ℚ) / ((n : ℚ) - ((K.card + 2 : ℕ) : ℚ)) := by
    rw [coB, hce_w_eq]
    have ht : ∀ e ∈ edgesIn H W, edgeWeight H e = ((n : ℚ) - ((K.card + 2 : ℕ) : ℚ))⁻¹ := by
      intro e he
      rw [edgeWeight, hcv_W e he, hW_card]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, hEW_card, nsmul_eq_mul, div_eq_mul_inv]
  have hk_lt_n : K.card + 2 < n := by
    have hlt := hCloseLt s(y, z) ((mem_edgeFinset (G := H)).mpr hyz)
    have heW : s(y, z) ∈ edgesIn H W := by
      rw [edgesIn, Finset.mem_filter]
      refine ⟨(mem_edgeFinset (G := H)).mpr hyz, fun u hu => ?_⟩
      rw [Sym2.mem_iff] at hu
      rcases hu with h | h <;> rw [h] <;> simp [W]
    rw [hcv_W s(y, z) heW, hW_card] at hlt
    exact hlt
  exact ⟨W, K.card, hK_pos, hwW, hWU, hW_closed, hW_card, hEW_card, hcv_W, hcoB_w, hk_lt_n⟩

/-- No vertex of degree 2 in `U` can lie in a triangle. -/
private lemma no_deg2_triangle
    (hEdge : H.edgeFinset.card < n)
    (hCloseLt : ∀ e ∈ H.edgeFinset, (closeVerts H e).card < n)
    (hCoB : ∀ x y, coB H x = coB H y)
    {l : ℕ} (hl_pos : 1 ≤ l) (hl_lt : l + 1 < n)
    (hcoB_l : ∀ z, coB H z = (l : ℚ) / ((n : ℚ) - (l + 1)))
    {U : Finset (Fin n)}
    (hU_mem : ∀ v, v ∈ U ↔ ¬ StarComponent H l (H.connectedComponentMk v))
    (hU_closed : ∀ a ∈ U, ∀ b, H.Adj a b → b ∈ U)
    (hU_deg : ∀ v ∈ U, 2 ≤ H.degree v)
    {w y z : Fin n} (hw : w ∈ U) (hdeg2 : H.degree w = 2)
    (hwy : H.Adj w y) (hwz : H.Adj w z) :
    ¬ H.Adj y z := by
  intro hyz
  obtain ⟨W, k, hk_pos, hwW, hWU, hW_closed, hW_card, hEW_card, hcv_W, hcoB_w, hk_lt_n⟩ :=
    deg2_triangle_component_structure H hCloseLt hCoB hU_closed hU_deg hw hdeg2 hwy hwz hyz
  obtain ⟨hn_lb, hW_ege⟩ := excess_lower_bound_n H hEdge hU_mem hU_deg hWU hW_closed
  have hW_ne : W.Nonempty := ⟨w, hwW⟩
  have heq_rat : ((2 * k + 1 : ℕ) : ℚ) / ((n : ℚ) - ((k + 2 : ℕ) : ℚ)) =
      (l : ℚ) / ((n : ℚ) - ((l : ℚ) + 1)) := by
    rw [← hcoB_w, hcoB_l w]
  have hd1 : (0 : ℚ) < (n : ℚ) - ((k + 2 : ℕ) : ℚ) := by
    have : ((k + 2 : ℕ) : ℚ) < n := Nat.cast_lt.mpr hk_lt_n
    linarith
  have hd2 : (0 : ℚ) < (n : ℚ) - ((l : ℚ) + 1) := by
    have : (l + 1 : ℚ) < n := by exact_mod_cast hl_lt
    linarith
  have hcross : ((2 * k + 1 : ℕ) : ℚ) * ((n : ℚ) - ((l : ℚ) + 1)) =
      (l : ℚ) * ((n : ℚ) - ((k + 2 : ℕ) : ℚ)) :=
    (div_eq_div_iff hd1.ne' hd2.ne').mp heq_rat
  by_cases hk1 : k = 1
  · subst hk1
    rw [hW_card, hEW_card] at hn_lb
    have hn_ge5 : 5 ≤ n := by omega
    have hn_ge5q : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn_ge5
    have h3 : (3 - (l : ℚ)) * (n : ℚ) = 3 := by push_cast at hcross; linarith
    rcases le_or_gt l 2 with hl2 | hl3
    · have : (1 : ℚ) ≤ 3 - (l : ℚ) := by
        have : (l : ℚ) ≤ 2 := by exact_mod_cast hl2
        linarith
      nlinarith
    · have : 3 - (l : ℚ) ≤ 0 := by
        have : (3 : ℚ) ≤ (l : ℚ) := by exact_mod_cast hl3
        linarith
      nlinarith
  · have hk2 : 2 ≤ k := by omega
    have hm_gt_l : l + 1 ≤ 2 * k + 1 := by
      by_contra hle
      push Not at hle
      have h1 : (2 * k + 1 : ℚ) ≤ (l : ℚ) := by exact_mod_cast Nat.lt_succ_iff.mp hle
      have h2 : (k + 2 : ℚ) < (2 * k + 1 : ℚ) := by
        have : k + 2 < 2 * k + 1 := by omega
        exact_mod_cast this
      push_cast at hcross
      nlinarith
    have ht_lt_l1 : k + 2 < l + 1 := by
      by_contra hge
      push Not at hge
      have h1 : (l + 1 : ℚ) ≤ (k + 2 : ℚ) := by exact_mod_cast hge
      have h2 : (l : ℚ) < (2 * k + 1 : ℚ) := by
        have : l < 2 * k + 1 := by omega
        exact_mod_cast this
      push_cast at hcross
      nlinarith
    have hsum_cv : ∑ e ∈ edgesIn H W, ((closeVerts H e).card : ℚ) =
        ((2 * k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ) := by
      have ht : ∀ e ∈ edgesIn H W, ((closeVerts H e).card : ℚ) = ((k + 2 : ℕ) : ℚ) := by
        intro e he; rw [hcv_W e he, hW_card]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, hEW_card, nsmul_eq_mul]
    have hm_ge : ((l : ℚ) + 1) * (W.card : ℚ) ≤ ∑ e ∈ edgesIn H W, ((closeVerts H e).card : ℚ) := by
      rw [hsum_cv, hW_card]
      have h1 : ((l : ℚ) + 1) ≤ ((2 * k + 1 : ℕ) : ℚ) := by exact_mod_cast hm_gt_l
      have h2 : (0 : ℚ) ≤ ((k + 2 : ℕ) : ℚ) := by positivity
      nlinarith
    have ht_lt : ∑ e ∈ edgesIn H W, ((closeVerts H e).card : ℚ) < ((l : ℚ) + 1) * ((edgesIn H W).card : ℚ) := by
      rw [hsum_cv, hEW_card]
      have h1 : ((k + 2 : ℕ) : ℚ) < ((l : ℚ) + 1) := by exact_mod_cast ht_lt_l1
      have h2 : (0 : ℚ) < ((2 * k + 1 : ℕ) : ℚ) := by positivity
      nlinarith
    exact jensen_contradiction H hCloseLt hl_pos hl_lt hcoB_l hW_ne hW_closed hW_ege hn_lb hm_ge ht_lt

/-- Lemma `lem-close-2deg`: every vertex `x ∈ U` satisfies `2 * deg(x) ≤ |closeEdges x|`. -/
private lemma two_mul_deg_le_card_closeEdges
    {U : Finset (Fin n)}
    (hU_closed : ∀ a ∈ U, ∀ b, H.Adj a b → b ∈ U)
    (hU_deg : ∀ v ∈ U, 2 ≤ H.degree v)
    (hno_tri : ∀ w ∈ U, H.degree w = 2 → ∀ y z, H.Adj w y → H.Adj w z → ¬ H.Adj y z)
    {x : Fin n} (hx : x ∈ U) :
    2 * H.degree x ≤ (closeEdges H x).card := by
  let N := H.neighborFinset x
  let A : Finset (Sym2 (Fin n)) := N.image (fun w => s(x, w))
  let B : Finset (Sym2 (Fin n)) := (closeEdges H x).filter (fun e => x ∉ e)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    rcases Finset.mem_image.mp heA with ⟨w, _, rfl⟩
    exact (Finset.mem_filter.mp heB).2 (Sym2.mem_mk_left x w)
  have hsub : A ∪ B ⊆ closeEdges H x := by
    intro e he
    rcases Finset.mem_union.mp he with heA | heB
    · rcases Finset.mem_image.mp heA with ⟨w, hw, rfl⟩
      have hxw := (mem_neighborFinset H x w).mp hw
      exact (mem_closeEdges_pair H).mpr ⟨hxw, Or.inr hxw⟩
    · exact (Finset.mem_filter.mp heB).1
  have hA_card : A.card = H.degree x := by
    have hinj : Set.InjOn (fun w => s(x, w)) (N : Set (Fin n)) := by
      intro w₁ _ w₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl
    rw [Finset.card_image_of_injOn hinj, card_neighborFinset_eq_degree]
  have hB_ge : 2 * N.card ≤ 2 * B.card := by
    let wt : Fin n → Sym2 (Fin n) → ℕ := fun w e =>
      if w ∈ e then (if (N.filter fun z => z ∈ e).card = 1 then 2 else 1) else 0
    have hsum_e : ∀ e ∈ B, (∑ w ∈ N, wt w e) ≤ 2 := by
      intro e _
      have hcard_le2 : (N.filter fun z => z ∈ e).card ≤ 2 := by
        induction e using Sym2.ind with
        | _ a b =>
          have hsub2 : N.filter (fun z => z ∈ s(a, b)) ⊆ {a, b} := by
            intro z hz
            simpa [Sym2.mem_iff] using (Finset.mem_filter.mp hz).2
          exact (Finset.card_le_card hsub2).trans Finset.card_le_two
      have h1 : (∑ w ∈ N, wt w e) =
          (N.filter fun z => z ∈ e).card * (if (N.filter fun z => z ∈ e).card = 1 then 2 else 1) := by
        simp only [wt]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [h1]
      split_ifs <;> omega
    have hsum_w : ∀ w ∈ N, 2 ≤ ∑ e ∈ B, wt w e := by
      intro w hw
      have hxw : H.Adj x w := (mem_neighborFinset H x w).mp hw
      have hwU : w ∈ U := hU_closed x hx w hxw
      let Nw' := (H.neighborFinset w).erase x
      have hsub_img : Nw'.image (fun z => s(w, z)) ⊆ B := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨z, hz, rfl⟩
        have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
        have hwz : H.Adj w z := (mem_neighborFinset H w z).mp (Finset.mem_of_mem_erase hz)
        rw [Finset.mem_filter, mem_closeEdges_pair]
        exact ⟨⟨hwz, Or.inl hxw⟩, by simp [Sym2.mem_iff, H.ne_of_adj hxw, hzx.symm]⟩
      have hsum_ge : ∑ e ∈ Nw'.image (fun z => s(w, z)), wt w e ≤ ∑ e ∈ B, wt w e :=
        Finset.sum_le_sum_of_subset hsub_img
      have hinj : Set.InjOn (fun z => s(w, z)) (Nw' : Set (Fin n)) := by
        intro z₁ _ z₂ _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
        · exact h
        · rfl
      rw [Finset.sum_image hinj] at hsum_ge
      have hNw'_eq : Nw'.card + 1 = H.degree w := by
        have hxNw : x ∈ H.neighborFinset w := (mem_neighborFinset H w x).mpr hxw.symm
        have h1 := Finset.card_erase_add_one hxNw
        rw [card_neighborFinset_eq_degree] at h1
        exact h1
      have hdw2 := hU_deg w hwU
      by_cases h2 : 2 ≤ Nw'.card
      · have hpt : ∀ z ∈ Nw', 1 ≤ wt w s(w, z) := by
          intro z _
          simp only [wt, Sym2.mem_mk_left, ↓reduceIte]
          split_ifs <;> omega
        have := Finset.sum_le_sum hpt
        rw [Finset.sum_const, smul_eq_mul, mul_one] at this
        omega
      · have hNw'1 : Nw'.card = 1 := by omega
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hNw'1
        have hz_mem : z ∈ Nw' := hz_eq ▸ Finset.mem_singleton_self z
        have hwz : H.Adj w z := (mem_neighborFinset H w z).mp (Finset.mem_of_mem_erase hz_mem)
        have hdegw2 : H.degree w = 2 := by omega
        have hz_not_N : z ∉ N := fun hzN =>
          hno_tri w hwU hdegw2 x z hxw.symm hwz ((mem_neighborFinset H x z).mp hzN)
        have hfilt1 : (N.filter fun u => u ∈ s(w, z)) = {w} := by
          ext u
          simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨huN, rfl | rfl⟩
            · rfl
            · exact absurd huN hz_not_N
          · rintro rfl
            exact ⟨hw, Or.inl rfl⟩
        have hwt2 : wt w s(w, z) = 2 := by
          simp only [wt, Sym2.mem_mk_left, ↓reduceIte]
          rw [hfilt1]
          simp
        rw [hz_eq, Finset.sum_singleton, hwt2] at hsum_ge
        exact hsum_ge
    calc 2 * N.card = ∑ _w ∈ N, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ N, ∑ e ∈ B, wt w e := Finset.sum_le_sum hsum_w
      _ = ∑ e ∈ B, ∑ w ∈ N, wt w e := Finset.sum_comm
      _ ≤ ∑ _e ∈ B, 2 := Finset.sum_le_sum hsum_e
      _ = 2 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h1 : A.card + B.card ≤ (closeEdges H x).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  rw [hA_card] at h1
  rw [card_neighborFinset_eq_degree] at hB_ge
  omega

/-- Every edge in `U` has at least 4 close vertices. -/
private lemma four_le_card_closeVerts
    {U : Finset (Fin n)}
    (hU_deg : ∀ v ∈ U, 2 ≤ H.degree v)
    (hno_tri : ∀ w ∈ U, H.degree w = 2 → ∀ y z, H.Adj w y → H.Adj w z → ¬ H.Adj y z)
    {e : Sym2 (Fin n)} (he : e ∈ edgesIn H U) :
    4 ≤ (closeVerts H e).card := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgesIn, Finset.mem_filter] at he
    have huv : H.Adj u v := mem_edgeFinset.mp he.1
    have huU : u ∈ U := he.2 u (Sym2.mem_mk_left u v)
    have hvU : v ∈ U := he.2 v (Sym2.mem_mk_right u v)
    rw [closeVerts_pair_eq_union]
    have hu_in_Nv : u ∈ H.neighborFinset v := (mem_neighborFinset H v u).mpr huv.symm
    have hu_not_Nu : u ∉ H.neighborFinset u :=
      fun h => H.loopless.irrefl u ((mem_neighborFinset H u u).mp h)
    have hv_in_Nu : v ∈ H.neighborFinset u := (mem_neighborFinset H u v).mpr huv
    have hv_not_Nv : v ∉ H.neighborFinset v :=
      fun h => H.loopless.irrefl v ((mem_neighborFinset H v v).mp h)
    by_cases hdu3 : 3 ≤ H.degree u
    · have hsub : insert u (H.neighborFinset u) ⊆ H.neighborFinset u ∪ H.neighborFinset v := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_union_right _ hu_in_Nv
        · exact Finset.mem_union_left _ hx'
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hu_not_Nu, card_neighborFinset_eq_degree] at hcard
      omega
    · by_cases hdv3 : 3 ≤ H.degree v
      · have hsub : insert v (H.neighborFinset v) ⊆ H.neighborFinset u ∪ H.neighborFinset v := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_union_left _ hv_in_Nu
          · exact Finset.mem_union_right _ hx'
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hv_not_Nv, card_neighborFinset_eq_degree] at hcard
        omega
      · have hdu2 : H.degree u = 2 := by have := hU_deg u huU; omega
        have hdv2 : H.degree v = 2 := by have := hU_deg v hvU; omega
        have hdisj : Disjoint (H.neighborFinset u) (H.neighborFinset v) := by
          rw [Finset.disjoint_left]
          intro w hwu hwv
          exact hno_tri u huU hdu2 v w huv ((mem_neighborFinset H u w).mp hwu)
            ((mem_neighborFinset H v w).mp hwv)
        rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_eq_degree,
          card_neighborFinset_eq_degree, hdu2, hdv2]

/-- Subcase B2 (`c = l + 1`, `d ≥ 3`): tight edge counting around `u` forces a degree-2 triangle
or an edge with 3 endpoints. -/
private lemma case_B2_contradiction
    {U : Finset (Fin n)}
    (hU_closed : ∀ a ∈ U, ∀ b, H.Adj a b → b ∈ U)
    (hU_deg : ∀ v ∈ U, 2 ≤ H.degree v)
    (hno_tri : ∀ w ∈ U, H.degree w = 2 → ∀ y z, H.Adj w y → H.Adj w z → ¬ H.Adj y z)
    {u v : Fin n} (huU : u ∈ U) (huv : H.Adj u v)
    {d : ℕ} (hd3 : 3 ≤ d) (hdu : H.degree u = d) (hdv : H.degree v = d)
    (hcu_eq : (closeEdges H u).card = 2 * d)
    (hdisj_uv : Disjoint (H.neighborFinset u) (H.neighborFinset v)) :
    False := by
  have huv_ne : u ≠ v := H.ne_of_adj huv
  let E1 : Finset (Sym2 (Fin n)) := (H.neighborFinset u).image (fun w => s(u, w))
  let E2 : Finset (Sym2 (Fin n)) := ((H.neighborFinset v).erase u).image (fun z => s(v, z))
  have hE1_sub : E1 ⊆ closeEdges H u := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
    have huw := (mem_neighborFinset H u w).mp hw
    exact (mem_closeEdges_pair H).mpr ⟨huw, Or.inr huw⟩
  have hE2_sub : E2 ⊆ closeEdges H u := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨z, hz, rfl⟩
    have hvz := (mem_neighborFinset H v z).mp (Finset.mem_of_mem_erase hz)
    exact (mem_closeEdges_pair H).mpr ⟨hvz, Or.inl huv⟩
  have hE1_E2_disj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨w, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨z, hz, heq⟩
    have hzu : z ≠ u := (Finset.mem_erase.mp hz).1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hvu, _⟩ | ⟨_, hzu'⟩
    · exact huv_ne hvu.symm
    · exact hzu hzu'
  have hE1_card : E1.card = d := by
    have hinj : Set.InjOn (fun w => s(u, w)) (H.neighborFinset u : Set (Fin n)) := by
      intro a _ b _ heq; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩; exact h; rfl
    rw [Finset.card_image_of_injOn hinj, card_neighborFinset_eq_degree, hdu]
  have hE2_card : E2.card = d - 1 := by
    have hinj : Set.InjOn (fun z => s(v, z)) (((H.neighborFinset v).erase u) : Set (Fin n)) := by
      intro a _ b _ heq; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩; exact h; rfl
    have huNv : u ∈ H.neighborFinset v := (mem_neighborFinset H v u).mpr huv.symm
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem huNv,
      card_neighborFinset_eq_degree, hdv]
  let R : Finset (Sym2 (Fin n)) := closeEdges H u \ (E1 ∪ E2)
  have hR_le1 : R.card ≤ 1 := by
    have hsub : E1 ∪ E2 ⊆ closeEdges H u := Finset.union_subset hE1_sub hE2_sub
    have h1 : R.card + (E1 ∪ E2).card = (closeEdges H u).card :=
      Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint hE1_E2_disj, hE1_card, hE2_card, hcu_eq] at h1
    omega
  let Nu' : Finset (Fin n) := (H.neighborFinset u).erase v
  have hvNu : v ∈ H.neighborFinset u := (mem_neighborFinset H u v).mpr huv
  have hNu'_card : Nu'.card = d - 1 := by
    rw [Finset.card_erase_of_mem hvNu, card_neighborFinset_eq_degree, hdu]
  have hNu'_edge_in_R : ∀ w ∈ Nu', ∃ z : Fin n, H.Adj w z ∧ z ≠ u ∧ s(w, z) ∈ R := by
    intro w hw
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have huw : H.Adj u w := (mem_neighborFinset H u w).mp (Finset.mem_of_mem_erase hw)
    have hwU : w ∈ U := hU_closed u huU w huw
    have hdw : 2 ≤ H.degree w := hU_deg w hwU
    have hne_er : ((H.neighborFinset w).erase u).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have huNw : u ∈ H.neighborFinset w := (mem_neighborFinset H w u).mpr huw.symm
      have h1 := Finset.card_erase_add_one huNw
      rw [hemp, Finset.card_empty, card_neighborFinset_eq_degree] at h1
      omega
    obtain ⟨z, hz⟩ := hne_er
    have hzu : z ≠ u := (Finset.mem_erase.mp hz).1
    have hwz : H.Adj w z := (mem_neighborFinset H w z).mp (Finset.mem_of_mem_erase hz)
    have hzv : z ≠ v := by
      intro hzv'
      rw [hzv'] at hwz
      exact Finset.disjoint_left.mp hdisj_uv ((mem_neighborFinset H u w).mpr huw)
        ((mem_neighborFinset H v w).mpr hwz.symm)
    refine ⟨z, hwz, hzu, Finset.mem_sdiff.mpr ⟨(mem_closeEdges_pair H).mpr ⟨hwz, Or.inl huw⟩, ?_⟩⟩
    rw [Finset.mem_union]
    push Not
    constructor
    · intro hE1
      rcases Finset.mem_image.mp hE1 with ⟨a, _, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨huw', _⟩ | ⟨huz', _⟩
      · exact H.ne_of_adj huw huw'
      · exact hzu huz'.symm
    · intro hE2
      rcases Finset.mem_image.mp hE2 with ⟨a, _, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hvw', _⟩ | ⟨hvz', _⟩
      · exact hwv hvw'.symm
      · exact hzv hvz'.symm
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < Nu'.card)
  obtain ⟨z₀, _, _, heR⟩ := hNu'_edge_in_R w₀ hw₀
  have hR1 : R.card = 1 := by
    have := Finset.card_pos.mpr ⟨s(w₀, z₀), heR⟩
    omega
  obtain ⟨estar, hR_eq⟩ := Finset.card_eq_one.mp hR1
  have hNu'_in_estar : ∀ w ∈ Nu', w ∈ estar := by
    intro w hw
    obtain ⟨z, _, _, hew⟩ := hNu'_edge_in_R w hw
    rw [hR_eq, Finset.mem_singleton] at hew
    rw [← hew]
    exact Sym2.mem_mk_left w z
  induction estar using Sym2.ind with
  | _ a b =>
    have hsub_ab : Nu' ⊆ {a, b} := by
      intro w hw
      simpa [Sym2.mem_iff] using hNu'_in_estar w hw
    have hNu'_le2 : Nu'.card ≤ 2 := (Finset.card_le_card hsub_ab).trans Finset.card_le_two
    have hNu'_eq2 : Nu'.card = 2 := by omega
    have hab_ne : a ≠ b := by
      intro hab
      subst hab
      have h1 : ({a, a} : Finset (Fin n)).card = 1 := by simp
      have := (Finset.card_le_card hsub_ab).trans_eq h1
      omega
    have hNu'_eq_ab : Nu' = {a, b} :=
      Finset.eq_of_subset_of_card_le hsub_ab (by rw [Finset.card_pair hab_ne, hNu'_eq2])
    have haNu' : a ∈ Nu' := hNu'_eq_ab ▸ Finset.mem_insert_self a {b}
    have hbNu' : b ∈ Nu' := hNu'_eq_ab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hua : H.Adj u a := (mem_neighborFinset H u a).mp (Finset.mem_of_mem_erase haNu')
    have hub : H.Adj u b := (mem_neighborFinset H u b).mp (Finset.mem_of_mem_erase hbNu')
    have haU : a ∈ U := hU_closed u huU a hua
    have hNa_sub : H.neighborFinset a ⊆ {u, b} := by
      intro r hr
      have har : H.Adj a r := (mem_neighborFinset H a r).mp hr
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hru : r = u
      · exact Or.inl hru
      · have hmem : s(a, r) ∈ closeEdges H u := (mem_closeEdges_pair H).mpr ⟨har, Or.inl hua⟩
        have hnot1 : s(a, r) ∉ E1 := by
          intro h1
          rcases Finset.mem_image.mp h1 with ⟨w, _, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1', _⟩ | ⟨h2', _⟩
          · exact H.ne_of_adj hua h1'
          · exact hru h2'.symm
        have hnot2 : s(a, r) ∉ E2 := by
          intro h2
          rcases Finset.mem_image.mp h2 with ⟨w, _, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1', _⟩ | ⟨h2', _⟩
          · exact (Finset.mem_erase.mp haNu').1 h1'.symm
          · exact Finset.disjoint_left.mp hdisj_uv ((mem_neighborFinset H u a).mpr hua)
              ((mem_neighborFinset H v a).mpr (h2' ▸ har.symm))
        have hmemR : s(a, r) ∈ R := Finset.mem_sdiff.mpr ⟨hmem, by simp [hnot1, hnot2]⟩
        rw [hR_eq, Finset.mem_singleton, Sym2.eq_iff] at hmemR
        rcases hmemR with ⟨_, rfl⟩ | ⟨h1', _⟩
        · exact Or.inr rfl
        · exact absurd h1' hab_ne
    have hda_le2 : H.degree a ≤ 2 := by
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hNa_sub).trans Finset.card_le_two
    have hda2 : H.degree a = 2 := by have := hU_deg a haU; omega
    have hub_ne : u ≠ b := H.ne_of_adj hub
    have hNa_eq : H.neighborFinset a = {u, b} :=
      Finset.eq_of_subset_of_card_le hNa_sub
        (by rw [Finset.card_pair hub_ne, card_neighborFinset_eq_degree, hda2])
    have hab_adj : H.Adj a b := (mem_neighborFinset H a b).mp
      (hNa_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    exact hno_tri a haU hda2 u b hua.symm hab_adj hub

/-- Final contradiction for Case B: an edge `e₀ = s(u, v)` with `|closeVerts e₀| ≥ l + 1` cannot exist. -/
private lemma case_B_contradiction
    (hEdge : H.edgeFinset.card < n)
    (hCloseLt : ∀ e ∈ H.edgeFinset, (closeVerts H e).card < n)
    (hCoB : ∀ x y, coB H x = coB H y)
    {l : ℕ} (hl_pos : 1 ≤ l) (hl_lt : l + 1 < n)
    (hcoB_l : ∀ z, coB H z = (l : ℚ) / ((n : ℚ) - (l + 1)))
    {U : Finset (Fin n)} (hU_ne : U.Nonempty)
    (hU_mem : ∀ v, v ∈ U ↔ ¬ StarComponent H l (H.connectedComponentMk v))
    (hU_closed : ∀ a ∈ U, ∀ b, H.Adj a b → b ∈ U)
    (hU_deg : ∀ v ∈ U, 2 ≤ H.degree v)
    (hn_lb : ((edgesIn H U).card - U.card + 1) * (l + 1) + U.card ≤ n)
    (hU_ege : U.card ≤ (edgesIn H U).card)
    {e₀ : Sym2 (Fin n)} (he₀ : e₀ ∈ edgesIn H U) (he₀_ge : l + 1 ≤ (closeVerts H e₀).card) :
    False := by
  have hno_tri : ∀ w ∈ U, H.degree w = 2 → ∀ y z, H.Adj w y → H.Adj w z → ¬ H.Adj y z :=
    fun w hw hdeg2 y z hwy hwz =>
      no_deg2_triangle H hEdge hCloseLt hCoB hl_pos hl_lt hcoB_l hU_mem hU_closed hU_deg hw hdeg2 hwy hwz
  have h2deg : ∀ x ∈ U, 2 * H.degree x ≤ (closeEdges H x).card :=
    fun x hx => two_mul_deg_le_card_closeEdges H hU_closed hU_deg hno_tri hx
  have h4cv : ∀ e ∈ edgesIn H U, 4 ≤ (closeVerts H e).card :=
    fun e he => four_le_card_closeVerts H hU_deg hno_tri he
  induction e₀ using Sym2.ind with
  | _ u v =>
    rw [edgesIn, Finset.mem_filter] at he₀
    have huv : H.Adj u v := mem_edgeFinset.mp he₀.1
    have huU : u ∈ U := he₀.2 u (Sym2.mem_mk_left u v)
    have hvU : v ∈ U := he₀.2 v (Sym2.mem_mk_right u v)
    have huv_ne : u ≠ v := H.ne_of_adj huv
    have hdeg_uv : l + 1 ≤ H.degree u + H.degree v :=
      he₀_ge.trans (card_closeVerts_le_add_deg H)
    have hU_ge_l1 : l + 1 ≤ U.card :=
      he₀_ge.trans (Finset.card_le_card (closeVerts_subset_of_closed H hU_closed (Finset.mem_filter.mpr he₀)))
    have h2n_ge : (l + 1) * (l + 1) ≤ 2 * n := by
      have hsum_deg := sum_deg_eq_twice_edgesIn H hU_closed
      have hpair_sub : ({u, v} : Finset (Fin n)) ⊆ U := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum_ex : (H.degree u - 2) + (H.degree v - 2) ≤ ∑ x ∈ U, (H.degree x - 2) := by
        have h1 := Finset.sum_le_sum_of_subset (f := fun x => H.degree x - 2) hpair_sub
        rw [Finset.sum_pair huv_ne] at h1
        exact h1
      have hsum_ex_eq : ∑ x ∈ U, (H.degree x - 2) = 2 * ((edgesIn H U).card - U.card) := by
        have hadd : ∑ x ∈ U, (H.degree x - 2) + 2 * U.card = ∑ x ∈ U, H.degree x := by
          calc ∑ x ∈ U, (H.degree x - 2) + 2 * U.card
              = ∑ x ∈ U, (H.degree x - 2) + ∑ _x ∈ U, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ = ∑ x ∈ U, (H.degree x - 2 + 2) := (Finset.sum_add_distrib).symm
            _ = ∑ x ∈ U, H.degree x := Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (hU_deg x hx)
        omega
      have hdu2 := hU_deg u huU
      have hdv2 := hU_deg v hvU
      have h2ex_ge : l - 1 ≤ 2 * ((edgesIn H U).card - U.card + 1) := by omega
      have hmul1 : (l - 1) * (l + 1) ≤ 2 * ((edgesIn H U).card - U.card + 1) * (l + 1) :=
        Nat.mul_le_mul_right (l + 1) h2ex_ge
      have hmul_assoc : 2 * ((edgesIn H U).card - U.card + 1) * (l + 1) =
          2 * (((edgesIn H U).card - U.card + 1) * (l + 1)) := by ring
      have hmul2 : (l - 1) * (l + 1) + 2 * (l + 1) = (l + 1) * (l + 1) := by
        have : l - 1 + 2 = l + 1 := by omega
        calc (l - 1) * (l + 1) + 2 * (l + 1) = (l - 1 + 2) * (l + 1) := (Nat.add_mul _ _ _).symm
          _ = (l + 1) * (l + 1) := by rw [this]
      omega
    obtain ⟨xstar, hxstar_mem, hxstar_max⟩ :=
      Finset.exists_max_image U (fun x => (closeEdges H x).card) hU_ne
    set c : ℕ := (closeEdges H xstar).card
    have hc_ge : l + 1 ≤ c := by
      have hcu : (closeEdges H u).card ≤ c := hxstar_max u huU
      have hcv : (closeEdges H v).card ≤ c := hxstar_max v hvU
      have h2u := h2deg u huU
      have h2v := h2deg v hvU
      omega
    have h4_lt_n : 4 < n := by
      have hcv4 := h4cv s(u, v) (Finset.mem_filter.mpr he₀)
      have hlt := hCloseLt s(u, v) he₀.1
      omega
    have hcl_ineq : (n : ℚ) * ((c : ℚ) - (l : ℚ)) ≤ (c : ℚ) * ((l : ℚ) + 1) - 4 * (l : ℚ) := by
      have hcoB_lb : (c : ℚ) / ((n : ℚ) - 4) ≤ coB H xstar := by
        rw [coB]
        have hpt : ∀ e ∈ closeEdges H xstar, ((n : ℚ) - 4)⁻¹ ≤ edgeWeight H e := by
          intro e he
          have heU := closeEdges_subset_edgesIn H hU_closed hxstar_mem he
          have h4e : (4 : ℚ) ≤ ((closeVerts H e).card : ℚ) := by exact_mod_cast h4cv e heU
          have hpos : 0 < (n : ℚ) - ((closeVerts H e).card : ℚ) := by
            have : ((closeVerts H e).card : ℚ) < n := by
              exact_mod_cast hCloseLt e ((mem_closeEdges H).mp he).1
            linarith
          rw [edgeWeight]
          exact inv_anti₀ hpos (by linarith)
        calc (c : ℚ) / ((n : ℚ) - 4)
            = (c : ℚ) * ((n : ℚ) - 4)⁻¹ := by rw [div_eq_mul_inv]
          _ = ∑ _e ∈ closeEdges H xstar, ((n : ℚ) - 4)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ e ∈ closeEdges H xstar, edgeWeight H e := Finset.sum_le_sum hpt
      rw [hcoB_l xstar] at hcoB_lb
      have h1 : (0 : ℚ) < (n : ℚ) - 4 := by
        have h4q : (4 : ℚ) < n := by exact_mod_cast h4_lt_n
        linarith
      have h2 : (0 : ℚ) < (n : ℚ) - ((l : ℚ) + 1) := by
        have hlq : (l + 1 : ℚ) < n := by exact_mod_cast hl_lt
        linarith
      have hcross := (div_le_div_iff₀ h1 h2).mp hcoB_lb
      linarith
    by_cases hc2 : l + 2 ≤ c
    · have hc2q : (l : ℚ) + 2 ≤ (c : ℚ) := by exact_mod_cast hc2
      have h2nq : ((l : ℚ) + 1) * ((l : ℚ) + 1) ≤ 2 * (n : ℚ) := by exact_mod_cast h2n_ge
      have hl1q : (1 : ℚ) ≤ (l : ℚ) := by exact_mod_cast hl_pos
      have hn_gt_l1 : (l : ℚ) + 1 < (n : ℚ) := by exact_mod_cast hl_lt
      by_cases hl3 : l ≤ 3
      · have hl3q : (l : ℚ) ≤ 3 := by exact_mod_cast hl3
        nlinarith
      · have hl4q : (4 : ℚ) ≤ (l : ℚ) := by
          have : 4 ≤ l := by omega
          exact_mod_cast this
        nlinarith
    · have hc_eq : c = l + 1 := by omega
      have hcu_le : (closeEdges H u).card ≤ l + 1 := hc_eq ▸ hxstar_max u huU
      have hcv_le : (closeEdges H v).card ≤ l + 1 := hc_eq ▸ hxstar_max v hvU
      have h2u := h2deg u huU
      have h2v := h2deg v hvU
      set d : ℕ := H.degree u
      have hdv_eq : H.degree v = d := by omega
      have hl_eq : l + 1 = 2 * d := by omega
      have hcu_eq : (closeEdges H u).card = 2 * d := by omega
      have hdu2 : 2 ≤ d := hU_deg u huU
      by_cases hd2 : d = 2
      · have hl3 : l = 3 := by omega
        have hc4 : c = 4 := by omega
        rw [hl3, hc4] at hcl_ineq
        have : (4 : ℚ) < (n : ℚ) := by exact_mod_cast h4_lt_n
        push_cast at hcl_ineq
        linarith
      · have hd3 : 3 ≤ d := by omega
        have hdisj_uv : Disjoint (H.neighborFinset u) (H.neighborFinset v) := by
          have hcv_card : (H.neighborFinset u ∪ H.neighborFinset v).card = 2 * d := by
            rw [← closeVerts_pair_eq_union]
            have hle := card_closeVerts_le_add_deg H (v := u) (w := v)
            omega
          have hiu := Finset.card_union_add_card_inter (H.neighborFinset u) (H.neighborFinset v)
          rw [hcv_card, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hdv_eq] at hiu
          exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
        exact case_B2_contradiction H hU_closed hU_deg hno_tri huU huv hd3 rfl hdv_eq hcu_eq hdisj_uv

/-- Main coBUG theorem: any `H` satisfying the coBUG hypotheses is an `EqualStarUnion`. -/
private lemma equalStarUnion_of_coBUG
    (hEdge : H.edgeFinset.card < n)
    (hCloseLt : ∀ e ∈ H.edgeFinset, (closeVerts H e).card < n)
    (hCoB : ∀ x y, coB H x = coB H y) :
    EqualStarUnion H := by
  classical
  obtain ⟨x₀, hdeg_x₀⟩ := exists_deg_le_one H hEdge
  by_cases hdeg0 : H.degree x₀ = 0
  · exact equalStarUnion_of_exists_deg_zero H hCloseLt hCoB hdeg0
  · have hdeg1 : H.degree x₀ = 1 := by omega
    obtain ⟨c₀, _, hl_pos, _, hl_lt, hcoB_l⟩ := star_of_deg_one H hCloseLt hCoB hdeg1
    set l := H.degree c₀
    by_cases hall : ∀ K : H.ConnectedComponent, StarComponent H l K
    · exact ⟨l, hall⟩
    · exfalso
      let U : Finset (Fin n) := Finset.univ.filter fun v => ¬ StarComponent H l (H.connectedComponentMk v)
      have hU_mem : ∀ v, v ∈ U ↔ ¬ StarComponent H l (H.connectedComponentMk v) := by
        intro v; simp [U]
      have hU_ne : U.Nonempty := by
        push Not at hall
        obtain ⟨K, hK⟩ := hall
        obtain ⟨v, rfl⟩ := K.exists_rep
        exact ⟨v, (hU_mem v).mpr hK⟩
      have hU_closed : ∀ a ∈ U, ∀ b, H.Adj a b → b ∈ U := by
        intro a ha b hab
        rw [hU_mem] at ha ⊢
        have hcomp : H.connectedComponentMk a = H.connectedComponentMk b :=
          ConnectedComponent.eq.mpr hab.reachable
        rwa [← hcomp]
      have hU_deg : ∀ v ∈ U, 2 ≤ H.degree v := by
        intro v hv
        by_contra hlt
        push Not at hlt
        by_cases h0 : H.degree v = 0
        · have hcoB_pos : 0 < coB H v := by
            rw [hcoB_l v]
            have h1 : (0 : ℚ) < (l : ℚ) := by exact_mod_cast hl_pos
            have h2 : (0 : ℚ) < (n : ℚ) - ((l : ℚ) + 1) := by
              have : (l + 1 : ℚ) < n := by exact_mod_cast hl_lt
              linarith
            exact div_pos h1 h2
          have hce0 : closeEdges H v = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e he
            rw [mem_closeEdges, closeVerts, Finset.mem_filter] at he
            rcases he.2.2 with ⟨u, _, hvu⟩
            have hpos : 0 < H.degree v := by
              rw [← card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset H v u).mpr hvu⟩
            omega
          rw [coB, hce0, Finset.sum_empty] at hcoB_pos
          exact hcoB_pos.false
        · have h1 : H.degree v = 1 := by omega
          exact (hU_mem v).mp hv (starComponent_eq_l_of_deg_one H hCloseLt hCoB hl_lt hcoB_l h1)
      obtain ⟨hn_lb, hU_ege⟩ := excess_lower_bound_n H hEdge hU_mem hU_deg (Finset.Subset.refl U) hU_closed
      obtain ⟨e₀, he₀, he₀_ge⟩ :=
        exists_large_closeVerts_edge H hCloseLt hl_pos hl_lt hcoB_l hU_ne hU_closed hU_ege hn_lb
      exact case_B_contradiction H hEdge hCloseLt hCoB hl_pos hl_lt hcoB_l hU_ne hU_mem hU_closed
        hU_deg hn_lb hU_ege he₀ he₀_ge

end CoBUGStructure

end OMA.P_arxiv_2401_00347

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_00347.main := by
  intro n G _ hLow
  classical
  obtain ⟨hEdge, hCloseLt, hCoB⟩ := OMA.P_arxiv_2401_00347.lowBUG_to_coBUG G hLow
  exact OMA.P_arxiv_2401_00347.equalStarUnion_of_coBUG Gᶜ hEdge hCloseLt hCoB
