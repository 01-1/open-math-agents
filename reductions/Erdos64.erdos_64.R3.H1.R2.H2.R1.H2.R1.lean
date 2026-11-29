import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1

/-!
# Bipartite sides at uncovered edges of Erdős–Gyárfás

A vertex-minimum biconnected counterexample has no bipartite proper side
at an uncovered edge. More generally, an odd terminal path and unique
attachments to a bipartite side C give a biconnected graph on fewer than
|C| vertices, of minimum degree at least three. Deleting a distinguished vertex
from this nonbipartite graph leaves a connected bipartite graph. Every even
cycle lifts at unchanged length into C.

Choose a connected interior region. If there are only two attachment
vertices, one occurs at each exit. Their colors are opposite. Removing them
leaves a nonempty, strictly smaller region to which the argument applies.
With at least three attachments the two exits can be identified. On splitting
the identified vertex, the only alternative to a lifted cycle would be an
even port-to-port path. The ports have opposite colors.

For the bounded parent step the auxiliary block has at most 64 vertices.
The high-degree exceptional-vertex case also occurs without an order bound
in PR #31338. At a cubic exceptional vertex a single edge meets every odd
cycle and avoids every even cycle. Its deletion gives a bipartite graph
whose two possible degree deficits are in the same color class.

This builds on foldRegionDetour and splitCycleAtPorts from the ancestor
reduction. The published computational bounds of Ducoffe and Dumitru
(arXiv:2609.28594) give context for the remaining finite questions.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1

open SimpleGraph
open scoped Classical
open OMA.R_Erdos64_erdos_64_R3_H1_R2 (chooseConnectedRegion componentSeesBoth
  splitCycleAtPorts trimTerminalPath bankTopologyUncovered allBankDetour deleteCycleEdge)

/-- In a bicolored region with two opposite-colored exits, find a connected
subregion having at least three distinct attachment vertices. If the current
subregion has only two, their colors are again opposite and they become the
next exits. The interior degree bound prevents the region from becoming empty. -/
theorem findThickRegion {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (block : ∀ (z : V) (S : Set V), z ∈ S → (∃ u ∈ S, u ≠ z) → (∃ v, v ∉ S) →
      ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, G.Adj u v)
    {B : Set V} (c : (G.induce B).Coloring Bool)
    (P : Set V) (pb : P ⊆ B) (live : P.Nonempty) (floor : ∀ u ∈ P, 3 ≤ G.degree u)
    {x y : B} (opp : c x ≠ c y) (xp : x.val ∉ P) (yp : y.val ∉ P)
    (closed : ∀ u ∈ P, ∀ v, G.Adj u v → v ∈ P ∨ v = x.val ∨ v = y.val) :
    ∃ (s t : B) (R : Set V), R ⊆ P ∧ s.val ∉ R ∧ t.val ∉ R ∧ c s ≠ c t ∧
      (G.induce R).Connected ∧ (∀ u ∈ R, ∀ v, G.Adj u v → v ∈ R ∨ v = s.val ∨ v = t.val) ∧
      3 ≤ {u | u ∈ R ∧ (G.Adj s.val u ∨ G.Adj t.val u)}.ncard := by
  classical
  induction P using (measure (fun S : Set V => S.ncard)).wf.induction generalizing x y with
  | h P ih =>
    obtain ⟨R, rl, rp, conn, br⟩ := chooseConnectedRegion G P live closed
    let ports := {u | u ∈ R ∧ (G.Adj x.val u ∨ G.Adj y.val u)}
    by_cases many : 3 ≤ ports.ncard
    · exact ⟨x, y, R, rp, fun h => xp (rp h), fun h => yp (rp h), opp, conn, br, many⟩
    obtain ⟨w, wr⟩ := rl
    have xy : x.val ≠ y.val := fun e => opp (congrArg c (Subtype.ext e))
    obtain ⟨⟨u, _, xu⟩, v, _, yv⟩ := componentSeesBoth block xy R ⟨w, wr⟩
      (fun h => xp (rp h)) (fun h => yp (rp h)) br
    let U : B := ⟨u.val, pb (rp u.property)⟩
    let W : B := ⟨v.val, pb (rp v.property)⟩
    have split {i : R} (xi : G.Adj x.val i.val) (yi : G.Adj y.val i.val) : False := by
      let I : B := ⟨i.val, pb (rp i.property)⟩
      have a := c.valid (show (G.induce B).Adj x I from xi)
      have b := c.valid (show (G.induce B).Adj y I from yi)
      exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False) _ _ _ opp a b
    have uv : u.val ≠ v.val := fun e => split (i := v) (e ▸ xu) yv
    have opposite : c U ≠ c W := by
      have a := c.valid (show (G.induce B).Adj x U from xu)
      have b := c.valid (show (G.induce B).Adj y W from yv)
      exact (by decide : ∀ a b u v : Bool, a ≠ b → a ≠ u → b ≠ v → u ≠ v) _ _ _ _ opp a b
    have um : u.val ∈ ports := ⟨u.property, Or.inl xu⟩
    have vm : v.val ∈ ports := ⟨v.property, Or.inr yv⟩
    have only {i : V} (h : i ∈ ports) : i = u.val ∨ i = v.val := by
      by_contra! no
      exact many ((Set.two_lt_ncard_iff (s := ports)).mpr ⟨i, u.val, v.val, h, um, vm, no.1, no.2, uv⟩)
    let T := {i | i ∈ R ∧ i ≠ u.val ∧ i ≠ v.val}
    have sub : T ⊆ P := fun _ h => rp h.1
    have small : T ⊂ P := ⟨sub, fun h => (h (rp u.property)).2.1 rfl⟩
    have nonempty : T.Nonempty := by
      by_contra empty
      have inc : G.neighborFinset u.val ⊆ {x.val, v.val} := by
        intro j hj
        have edge := (G.mem_neighborFinset ..).mp hj
        rcases br _ u.property j edge with jr | jx | jy
        · by_cases jv : j = v.val
          · simp [jv]
          · exact (empty ⟨j, jr, edge.ne.symm, jv⟩).elim
        · simp [jx]
        · exact (split (i := u) xu (jy ▸ edge.symm)).elim
      have bound := Finset.card_le_card inc
      have two := Finset.card_insert_le x.val ({v.val} : Finset V)
      simp only [Finset.card_singleton] at two
      rw [card_neighborFinset_eq_degree] at bound
      have three := floor u.val (rp u.property)
      omega
    have bt (i) (hi : i ∈ T) (j) (edge : G.Adj i j) : j ∈ T ∨ j = U.val ∨ j = W.val := by
      rcases br i hi.1 j edge with jr | jx | jy
      · by_cases ju : j = u.val
        · exact .inr (.inl ju)
        by_cases jv : j = v.val
        · exact .inr (.inr jv)
        · exact .inl ⟨jr, ju, jv⟩
      · exact ((only ⟨hi.1, .inl (jx ▸ edge.symm)⟩).elim hi.2.1 hi.2.2).elim
      · exact ((only ⟨hi.1, .inr (jy ▸ edge.symm)⟩).elim hi.2.1 hi.2.2).elim
    obtain ⟨s, t, S, st, h⟩ := ih T (show T.ncard < P.ncard from Set.ncard_lt_ncard small)
      (sub.trans pb) nonempty (fun i hi => floor i (sub hi)) opposite (fun h => h.2.1 rfl) (fun h => h.2.2 rfl) bt
    exact ⟨s, t, S, st.trans sub, h⟩

/-- Every even cycle in the folded graph lifts at the same length into the
original colored side. Deleting the identified vertex recovers the connected
bipartite interior. The map and the degree argument follow foldRegionDetour. -/
theorem foldEvenCore {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (block : ∀ (z : V) (S : Set V), z ∈ S → (∃ u ∈ S, u ≠ z) → (∃ v, v ∉ S) →
      ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, G.Adj u v)
    {B : Set V} (χ : (G.induce B).Coloring Bool) {x y : V} (xb : x ∈ B) (yb : y ∈ B)
    (opp : χ ⟨x, xb⟩ ≠ χ ⟨y, yb⟩)
    (R : Set V) (rb : R ⊆ B) (xr : x ∉ R) (yr : y ∉ R) (conn : (G.induce R).Connected)
    (bound : ∀ u ∈ R, ∀ v, G.Adj u v → v ∈ R ∨ v = x ∨ v = y)
    (deg : ∀ u ∈ R, 3 ≤ G.degree u)
    (many : 3 ≤ {u | u ∈ R ∧ (G.Adj x u ∨ G.Adj y u)}.ncard) :
    ∃ (W : Type) (_ : Fintype W) (K : SimpleGraph W) (_ : DecidableRel K.Adj) (z : W),
      Fintype.card W = R.ncard + 1 ∧ 3 ≤ K.minDegree ∧
      (∀ (t : W) (S : Set W), t ∈ S → (∃ u ∈ S, u ≠ t) → (∃ v, v ∉ S) →
        ∃ u ∈ S, u ≠ t ∧ ∃ v ∉ S, K.Adj u v) ∧
      (K.induce {i | i ≠ z}).Connected ∧ (K.induce {i | i ≠ z}).Colorable 2 ∧ ¬ K.Colorable 2 ∧
      ∀ {w : W} (p : K.Walk w w), p.IsCycle → Even p.length →
        ∃ (i : B) (q : (G.induce B).Walk i i), q.IsCycle ∧ q.length = p.length := by
  classical
  have xy : x ≠ y := fun e => opp (congrArg χ (Subtype.ext e))
  have split (u : V) (ur : u ∈ R) (xu : G.Adj x u) (yu : G.Adj y u) : False := by
    let i : B := ⟨u, rb ur⟩
    have a := χ.valid (show (G.induce B).Adj ⟨x, xb⟩ i from xu)
    have b := χ.valid (show (G.induce B).Adj ⟨y, yb⟩ i from yu)
    exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False) _ _ _ opp a b
  let U := insert x R
  let z : U := ⟨x, Or.inl rfl⟩
  let π (v : V) : U := if h : v ∈ R then ⟨v, Or.inr h⟩ else z
  have inside (v : V) (hv : v ∈ R) : (π v).val = v := by simp [π, hv]
  have outside (v : V) (hv : v ∉ R) : π v = z := dif_neg hv
  have inv (t : U) : π t.val = t := by
    rcases t.property with e | h
    · exact (outside _ (e ▸ xr)).trans (Subtype.ext e.symm)
    · exact Subtype.ext (inside _ h)
  have isolated {u : V} {t : U} (eq : π u = t) (tz : t ≠ z) : u = t.val := by
    by_cases ur : u ∈ R
    · exact (inside u ur).symm.trans (congrArg Subtype.val eq)
    · exact (tz (eq.symm.trans (outside u ur))).elim
  have region {t : U} (tz : t ≠ z) : t.val ∈ R := t.property.resolve_left (fun e => tz (Subtype.ext e))
  let K := G.map π
  let : DecidableRel K.Adj := fun _ _ => Classical.propDecidable _
  have maps {u v : V} (e : G.Adj u v) (ne : π u ≠ π v) : K.Adj (π u) (π v) :=
    SimpleGraph.map_adj_apply' e ne
  have leaf (u : V) (m : u ∈ R) : π u ≠ z := by
    intro e
    have ux : u = x := (inside u m).symm.trans (congrArg Subtype.val e)
    exact xr (ux ▸ m)
  have bounds (t : U) : 3 ≤ K.degree t := by
    by_cases tz : t = z
    · subst t
      let A := {u | u ∈ R ∧ (G.Adj x u ∨ G.Adj y u)}
      have count := Finset.card_le_card_of_injOn (s := A.toFinset) (t := K.neighborFinset z) π (by
        intro u hu
        have mem := Set.mem_toFinset.mp hu
        have ne := (leaf u mem.1).symm
        apply (K.mem_neighborFinset ..).mpr
        rcases mem.2 with e | e
        · rw [← outside x xr] at ne ⊢
          exact maps e ne
        · rw [← outside y yr] at ne ⊢
          exact maps e ne) (by
        intro i hi j hj eq
        exact (inside i (Set.mem_toFinset.mp hi).1).symm.trans
          ((congrArg Subtype.val eq).trans (inside j (Set.mem_toFinset.mp hj).1)))
      rw [← Set.ncard_eq_toFinset_card', card_neighborFinset_eq_degree] at count
      exact many.trans count
    · have rt := region tz
      have border (v) (e : G.Adj t.val v) (vR : v ∉ R) : v = x ∨ v = y :=
        (bound _ rt v e).resolve_left vR
      have inj {i j : V} (ei : G.Adj t.val i) (ej : G.Adj t.val j) (eq : π i = π j) : i = j := by
        by_cases ir : i ∈ R
        · have jr : j ∈ R := by by_contra h; exact leaf i ir (eq.trans (outside j h))
          exact (inside i ir).symm.trans ((congrArg Subtype.val eq).trans (inside j jr))
        · have jr : j ∉ R := fun h => leaf j h (eq.symm.trans (outside i ir))
          rcases border i ei ir with rfl | rfl <;> rcases border j ej jr with rfl | rfl
          · rfl
          · exact (split _ rt ei.symm ej.symm).elim
          · exact (split _ rt ej.symm ei.symm).elim
          · rfl
      have count := Finset.card_le_card_of_injOn (s := G.neighborFinset t.val)
        (t := K.neighborFinset t) π (by
          intro u hu
          have e := (G.mem_neighborFinset ..).mp hu
          apply (K.mem_neighborFinset ..).mpr
          rw [← inv t]
          apply maps e
          intro eq
          exact e.ne (isolated (eq.symm.trans (inv t)) tz).symm) (by
          intro i hi j hj eq
          exact inj ((G.mem_neighborFinset ..).mp hi) ((G.mem_neighborFinset ..).mp hj) eq)
      exact (deg _ rt).trans (by simpa only [card_neighborFinset_eq_degree] using count)
  have blockK (t : U) (S : Set U) (ht : t ∈ S) (inn : ∃ u ∈ S, u ≠ t) (out : ∃ v, v ∉ S) :
      ∃ u ∈ S, u ≠ t ∧ ∃ v ∉ S, K.Adj u v := by
    obtain ⟨i, hi, it⟩ := inn
    obtain ⟨j, hj⟩ := out
    let T := {v : V | π v ∈ S}
    have mem (u : U) : u.val ∈ T ↔ u ∈ S := by simp [T, inv]
    by_cases tz : t = z
    · subst t
      have ir : i.val ∈ R := region it
      have jr : j.val ∈ R := region (fun e => hj (e ▸ ht))
      obtain ⟨p⟩ := conn.preconnected (⟨i.val, ir⟩ : R) ⟨j.val, jr⟩
      obtain ⟨d, _, h₁, h₂⟩ := p.exists_boundary_dart {u : R | u.val ∈ T} ((mem i).mpr hi) (fun h => hj ((mem j).mp h))
      exact ⟨π d.fst.val, h₁, leaf _ d.fst.property, π d.snd.val, h₂,
        maps d.adj (fun eq => h₂ (show π d.snd.val ∈ S from eq ▸ h₁))⟩
    · obtain ⟨u, hu, ut, v, hv, uv⟩ := block t.val T ((mem t).mpr ht)
        ⟨i.val, (mem i).mpr hi, fun e => it (Subtype.ext e)⟩ ⟨j.val, fun h => hj ((mem j).mp h)⟩
      exact ⟨π u, hu, fun eq => ut (isolated eq tz), π v, hv, maps uv (fun eq => hv (show π v ∈ S from eq ▸ (hu : π u ∈ S)))⟩
  have yu : y ∉ U := fun h => h.elim xy.symm yr
  let : Nonempty U := ⟨z⟩
  let D := {i : U | i ≠ z}
  let into : G.induce R →g K.induce D :=
    ⟨fun i => ⟨π i.val, leaf i.val i.property⟩, by
      intro i j e
      exact maps e (fun eq => e.ne (Subtype.ext ((inside _ i.property).symm.trans
        ((congrArg Subtype.val eq).trans (inside _ j.property)))))⟩
  have interior {u v : U} (uz : u ≠ z) (vz : v ≠ z) : K.Adj u v → G.Adj u.val v.val := by
    rintro ⟨_, i, j, e, iu, jv⟩
    simpa only [isolated iu uz, isolated jv vz] using e
  let back : K.induce D →g G.induce B :=
    ⟨fun i => ⟨i.val.val, rb (region i.property)⟩, fun {i j} e => interior i.property j.property e⟩
  have nonbip : ¬ K.Colorable 2 := by
    intro bip
    let κ := K.recolorOfEquiv finTwoEquiv bip.some
    obtain ⟨i₀⟩ := conn.nonempty
    obtain ⟨⟨i, _, xi⟩, j, _, yj⟩ := componentSeesBoth block xy R i₀ xr yr bound
    obtain ⟨walk⟩ := conn.preconnected i j
    let inc : G.induce R →g G.induce B := ⟨fun u => ⟨u.val, rb u.property⟩, fun e => e⟩
    let toK := ((Embedding.induce (G := K) D).toHom).comp into
    have a := χ.valid (show (G.induce B).Adj ⟨x, xb⟩ (inc i) from xi)
    have b := χ.valid (show (G.induce B).Adj ⟨y, yb⟩ (inc j) from yj)
    have diff : χ (inc i) ≠ χ (inc j) :=
      (by decide : ∀ a b u v : Bool, a ≠ b → a ≠ u → b ≠ v → u ≠ v) _ _ _ _ opp a b
    have zi : K.Adj z (toK i) := by
      change K.Adj z (π i.val)
      rw [← outside x xr]
      exact maps xi (by rw [outside x xr]; exact (leaf _ i.property).symm)
    have zj : K.Adj z (toK j) := by
      change K.Adj z (π j.val)
      rw [← outside y yr]
      exact maps yj (by rw [outside y yr]; exact (leaf _ j.property).symm)
    have same : κ (toK i) = κ (toK j) :=
      (by decide : ∀ z a b : Bool, z ≠ a → z ≠ b → a = b) _ _ _ (κ.valid zi) (κ.valid zj)
    have even := (κ.even_length_iff_congr (walk.map toK)).mpr (Bool.eq_iff_iff.mp same)
    apply diff
    apply Bool.eq_iff_iff.mpr
    apply (χ.even_length_iff_congr (walk.map inc)).mp
    simpa only [Walk.length_map] using even
  refine ⟨U, inferInstance, K, inferInstance, z, ?_, K.le_minDegree_of_forall_le_degree 3 bounds,
    blockK, conn.map into ?_, ⟨((G.induce B).recolorOfEquiv finTwoEquiv.symm χ).comp back⟩, nonbip, ?_⟩
  · rw [Set.fintypeCard_eq_ncard, Set.ncard_insert_of_notMem xr]
  · intro i
    exact ⟨⟨i.val.val, region i.property⟩, Subtype.ext (inv i.val)⟩
  · intro w p hp ev
    let f : U ↪ B := ⟨fun t => ⟨t.val, (Set.insert_subset xb rb) t.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun i : B => i.val) h)⟩
    apply (splitCycleAtPorts (G.induce B) K f z (y := ⟨y, yb⟩)
      (fun t e => yu ((show t.val = y from congrArg (fun i : B => i.val) e) ▸ t.property)) {i | i.val ∈ R}
      (fun _ h => region h) (fun _ _ uz vz e => interior uz vz e) (by
        rintro u ⟨zu, i, j, e, iz, ju⟩
        have eq := isolated ju (Ne.symm zu)
        have ir : i ∉ R := fun h => leaf i h iz
        change G.Adj x u.val ∨ G.Adj y u.val
        rcases (bound u.val (region zu.symm) i (eq ▸ e.symm)).resolve_left ir with h | h
        · exact Or.inl (by simpa only [h, eq] using e)
        · exact Or.inr (by simpa only [h, eq] using e)) p hp).resolve_right
    rintro ⟨r, _, lr, _⟩
    exact opp (Bool.eq_iff_iff.mpr ((χ.even_length_iff_congr r).mp (lr ▸ ev)))

/-- A bipartite side with unique attachments and an odd terminal path with
at least one interior vertex contains all even cycle lengths of a smaller block.
The bound is local in the size of the side, even if the ambient graph is large. -/
theorem oddBankCore {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (block : ∀ (z : V) (S : Set V), z ∈ S → (∃ u ∈ S, u ≠ z) → (∃ v, v ∉ S) →
      ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, G.Adj u v)
    {a b : V} (C : Set V) {x y : C}
    (uniqueX : ∀ u : C, G.Adj a u.val → u = x) (uniqueY : ∀ u : C, G.Adj b u.val → u = y)
    (bip : (G.induce C).Colorable 2)
    (bound : ∀ i ∈ C, ∀ j, G.Adj i j → j ∈ C ∨ j = a ∨ j = b)
    (floor : ∀ i ∈ C, 3 ≤ G.degree i) (p : G.Walk a b) (hp : p.IsPath)
    (long : 2 ≤ p.length) (odd : ¬ Even p.length)
    (inside : ∀ u ∈ p.support, u ≠ a → u ≠ b → u ∈ C) :
    ∃ (W : Type) (_ : Fintype W) (K : SimpleGraph W) (_ : DecidableRel K.Adj) (z : W),
      Fintype.card W + 1 ≤ C.ncard ∧ 3 ≤ K.minDegree ∧
      (∀ (t : W) (S : Set W), t ∈ S → (∃ u ∈ S, u ≠ t) → (∃ v, v ∉ S) →
        ∃ u ∈ S, u ≠ t ∧ ∃ v ∉ S, K.Adj u v) ∧
      (K.induce {i | i ≠ z}).Connected ∧ (K.induce {i | i ≠ z}).Colorable 2 ∧ ¬ K.Colorable 2 ∧
      ∀ {w : W} (q : K.Walk w w), q.IsCycle → Even q.length →
        ∃ (v : C) (r : (G.induce C).Walk v v), r.IsCycle ∧ r.length = q.length := by
  classical
  obtain ⟨r, _, lr⟩ := trimTerminalPath C uniqueX uniqueY p hp long inside
  let c := (G.induce C).recolorOfEquiv finTwoEquiv bip.some
  have opposite : c x ≠ c y := by
    intro eq
    exact odd (lr ▸ ((c.even_length_iff_congr r).mpr (Bool.eq_iff_iff.mp eq)).add even_two)
  have xy : x.val ≠ y.val := fun e => opposite (congrArg c (Subtype.ext e))
  let P := {i : V | i ∈ C ∧ i ≠ x.val ∧ i ≠ y.val}
  have xp : x.val ∉ P := fun h => h.2.1 rfl
  have yp : y.val ∉ P := fun h => h.2.2 rfl
  have allC : insert x.val (insert y.val P) = C := by
    ext i
    by_cases hx : i = x.val
    · subst i
      simp [x.property]
    by_cases hy : i = y.val
    · subst i
      simp [y.property]
    · simp [P, hx, hy]
  have count := congrArg Set.ncard allC
  rw [Set.ncard_insert_of_notMem (fun h => h.elim xy xp), Set.ncard_insert_of_notMem yp] at count
  have live : P.Nonempty := by
    by_contra empty
    have inc : G.neighborFinset x.val ⊆ {a, y.val} := by
      intro i hi
      have edge := (G.mem_neighborFinset ..).mp hi
      rcases bound x.val x.property i edge with here | atA | atB
      · by_cases iy : i = y.val
        · simp [iy]
        · exact (empty ⟨i, here, edge.ne.symm, iy⟩).elim
      · simp [atA]
      · exact (xy (congrArg Subtype.val (uniqueY x (atB ▸ edge.symm)))).elim
    have lower := Finset.card_le_card inc
    have upper := Finset.card_insert_le a ({y.val} : Finset V)
    simp only [card_neighborFinset_eq_degree, Finset.card_singleton] at lower upper
    have := floor x.val x.property
    omega
  have boundP (i : V) (hi : i ∈ P) (j : V) (ij : G.Adj i j) : j ∈ P ∨ j = x.val ∨ j = y.val := by
    rcases bound i hi.1 j ij with jc | rfl | rfl
    · by_cases jx : j = x.val
      · exact Or.inr (Or.inl jx)
      by_cases jy : j = y.val
      · exact Or.inr (Or.inr jy)
      · exact Or.inl ⟨jc, jx, jy⟩
    · exact (hi.2.1 (congrArg Subtype.val (uniqueX ⟨i, hi.1⟩ ij.symm))).elim
    · exact (hi.2.2 (congrArg Subtype.val (uniqueY ⟨i, hi.1⟩ ij.symm))).elim
  obtain ⟨s, t, R, sub, sr, tr, st, conn, br, many⟩ := findThickRegion block c P (fun _ h => h.1) live
    (fun i h => floor i h.1) opposite xp yp boundP
  obtain ⟨W, fi, K, dec, z, size, rest⟩ := foldEvenCore G block c s.property t.property st R
    (fun _ h => (sub h).1) sr tr conn br (fun i h => floor i (sub h).1) many
  have cap := Set.ncard_le_ncard sub
  exact ⟨W, fi, K, dec, z, by omega, rest⟩

/-- A dyadic cycle in an auxiliary graph with an even-cycle lift into an
induced subgraph gives a dyadic cycle in the ambient graph. -/
theorem liftDyadicCycle {V W : Type} {G : SimpleGraph V} {K : SimpleGraph W} {C : Set V}
    (lift : ∀ {w : W} (q : K.Walk w w), q.IsCycle → Even q.length →
      ∃ (v : C) (r : (G.induce C).Walk v v), r.IsCycle ∧ r.length = q.length)
    (witness : ∃ (k : ℕ) (w : W) (q : K.Walk w w), 2 ≤ k ∧ q.IsCycle ∧ q.length = 2 ^ k) :
    ∃ (k : ℕ) (v : V) (p : G.Walk v v), 2 ≤ k ∧ p.IsCycle ∧ p.length = 2 ^ k := by
  obtain ⟨k, w, q, hk, hq, lq⟩ := witness
  obtain ⟨v, r, hr, lr⟩ := lift q hq (lq ▸ even_two.pow_of_ne_zero (by omega))
  let inc := (Embedding.induce (G := G) C).toHom
  exact ⟨k, v.val, r.map inc, hk, hr.map (f := inc) Subtype.val_injective, (r.length_map inc).trans (lr.trans lq)⟩

/-- Every proper side at an uncovered edge of a vertex-minimum biconnected
counterexample is nonbipartite. No paths on the opposite side or size cap
are needed. -/
theorem uncoveredBankNotBipartite {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (block : ∀ (z : V) (S : Set V), z ∈ S → (∃ u ∈ S, u ≠ z) → (∃ v, v ∉ S) →
      ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, G.Adj u v)
    {a b : V} (ab : G.Adj a b) (C : Set V) (ne : C.Nonempty) (ca : a ∉ C) (cb : b ∉ C)
    (bound : ∀ i ∈ C, ∀ j, G.Adj i j → j ∈ C ∨ j = a ∨ j = b)
    (floor : ∀ i ∈ C, 3 ≤ G.degree i) (proper : C.ncard + 2 < Fintype.card V)
    (absent : ¬ ∃ (k : ℕ) (v : V) (p : G.Walk v v), 2 ≤ k ∧ p.IsCycle ∧ p.length = 2 ^ k)
    (uncov : ¬ ∃ (k : ℕ) (v : V) (p : G.Walk v v),
      1 ≤ k ∧ p.IsCycle ∧ p.length = 2 ^ k + 1 ∧ s(a, b) ∈ p.edges)
    (smaller : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree →
      (∀ (z : W) (S : Set W), z ∈ S → (∃ u ∈ S, u ≠ z) → (∃ v, v ∉ S) →
        ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, K.Adj u v) →
      ∃ (k : ℕ) (v : W) (p : K.Walk v v), 2 ≤ k ∧ p.IsCycle ∧ p.length = 2 ^ k) :
    ¬ (G.induce C).Colorable 2 := by
  intro bip
  obtain ⟨_, ⟨x, _, ux⟩, y, _, uy⟩ := bankTopologyUncovered G smaller absent block ab C ne ca cb bound floor proper uncov
  obtain ⟨j, p, hj, hp, lp, inside⟩ := allBankDetour G block ab C ne ca cb bound (fun i => floor i i.property)
    proper absent uncov smaller
  have power : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
  have even : Even (2 ^ j : ℕ) := even_two.pow_of_ne_zero (by omega)
  have odd : ¬ Even p.length := by simpa only [lp, Nat.even_add_one, not_not] using even
  obtain ⟨W, fi, K, dec, _, size, low, bk, _, _, _, lift⟩ := oddBankCore G block C ux uy bip bound floor p hp
    (by omega) odd inside
  exact absent (liftDyadicCycle lift (smaller W K (by omega) low bk))

/-- In a finite regular graph an independent set occupying at least half the
vertices gives a bipartition. Each edge at the independent side crosses the
cut. An edge inside its complement would make the cut degree sum strictly
smaller on the independent side than the capacity of the complement. -/
theorem regularColorableOfLargeIndependent {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (reg : ∀ v, G.degree v = d) (A : Finset V)
    (ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (size : Fintype.card V ≤ 2 * A.card) :
    G.Colorable 2 := by
  classical
  let B := Aᶜ
  let H := G.between (A : Set V) (B : Set V)
  have sub : H ≤ G := between_le
  have hA (u : V) (hu : u ∈ A) : H.degree u = G.degree u := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp only [mem_neighborFinset]
    exact ⟨fun e => sub e, fun e => ⟨e, .inl ⟨hu, Finset.mem_compl.mpr (fun hv => ind u hu v hv e)⟩⟩⟩
  have bip : H.IsBipartiteWith (A : Set V) (B : Set V) :=
    between_isBipartiteWith (Set.disjoint_left.mpr (fun _ ha hb => (Finset.mem_compl.mp hb) ha))
  have balance := isBipartiteWith_sum_degrees_eq (s := A) (t := B) bip
  have total : (∑ u ∈ A, H.degree u) = A.card * d := by
    rw [Finset.sum_congr rfl (fun i hi => (hA i hi).trans (reg i))]
    simp
  have cards : B.card ≤ A.card := by
    have count := Finset.card_compl_add_card A
    change Aᶜ.card ≤ A.card
    omega
  have indB (u : V) (hu : u ∈ B) (v : V) (hv : v ∈ B) (edge : G.Adj u v) : False := by
    have miss : ¬ H.Adj u v := by
      rintro ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
      · exact (Finset.mem_compl.mp hu) h
      · exact (Finset.mem_compl.mp hv) h
    have loss : H.degree u < G.degree u := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      apply Finset.card_lt_card
      refine ⟨fun i hi => (G.mem_neighborFinset ..).mpr (sub ((H.mem_neighborFinset ..).mp hi)), ?_⟩
      exact fun h => miss ((H.mem_neighborFinset ..).mp (h ((G.mem_neighborFinset ..).mpr edge)))
    have less := Finset.sum_lt_sum (s := B) (fun i _ => (show H.degree i ≤ G.degree i from H.degree_le_of_le sub))
      ⟨u, hu, loss⟩
    have sumG : (∑ u ∈ B, G.degree u) = B.card * d := by simp [reg]
    rw [sumG, ← balance, total] at less
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right d cards)) less
  refine ⟨Coloring.mk (fun u => if u ∈ A then (0 : Fin 2) else 1) ?_⟩
  intro u v e
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · exact (ind u hu v hv e).elim
  · simp [hu, hv]
  · simp [hu, hv]
  · exact (indB u (Finset.mem_compl.mpr hu) v (Finset.mem_compl.mpr hv) e).elim

/-- A finite nonbipartite regular graph that becomes bipartite on deleting
one vertex has odd order and even degree. In particular, such a graph cannot
be cubic. No connectivity assumption is needed. -/
theorem regularPuncturedParity {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (puncture : (G.induce {i | i ≠ z}).Colorable 2) (bad : ¬ G.Colorable 2)
    {d : ℕ} (reg : ∀ v, G.degree v = d) : Odd (Fintype.card V) ∧ Even d := by
  classical
  let D := {i : V | i ≠ z}
  let χ := (G.induce D).recolorOfEquiv finTwoEquiv puncture.some
  let L := Finset.univ.filter (fun i : D => χ i = false)
  let e : D ↪ V := Function.Embedding.subtype _
  have bound (T : Finset D) (color : Bool) (mono : ∀ i ∈ T, χ i = color) :
      2 * T.card < Fintype.card V := by
    by_contra! big
    apply bad
    apply regularColorableOfLargeIndependent G reg (T.map e) _ (by simpa using big)
    rintro u hu v hv uv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
    exact (χ.valid (show (G.induce D).Adj i j from uv)) ((mono i hi).trans (mono j hj).symm)
  have left := bound L false (by simp [L])
  have right := bound Lᶜ true (by
    intro u hu
    have nf : χ u ≠ false := fun h => (Finset.mem_compl.mp hu) (by simp [L, h])
    simpa only [Bool.not_eq_false] using nf)
  have total := Finset.card_compl_add_card L
  have cardD : Fintype.card D = Fintype.card V - 1 := by
    exact (Fintype.card_subtype_compl (fun i : V => i = z)).trans (by rw [Fintype.card_subtype_eq])
  have order : Odd (Fintype.card V) := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨n, hn⟩
    omega
  have hand := G.sum_degrees_eq_twice_card_edges
  have even : Even (Fintype.card V * d) := ⟨G.edgeFinset.card, by simpa [reg, two_mul] using hand⟩
  exact ⟨order, (Nat.even_mul.mp even).resolve_left (Nat.not_even_iff_odd.mpr order)⟩

/-- A single edge joining equally colored vertices of its bicolored deletion
belongs to no even simple cycle. The ambient graph can be infinite. -/
theorem evenCycleAvoidsSameColorEdge {V : Type*} {K : SimpleGraph V} {z t : V}
    (color : (K.deleteEdges {s(z, t)}).Coloring Bool) (same : color z = color t)
    {w : V} (p : K.Walk w w) (hp : p.IsCycle) (even : Even p.length) : s(z, t) ∉ p.edges := by
  intro used
  obtain ⟨r, _, len, avoid⟩ := deleteCycleEdge p hp used
  let q := r.toDeleteEdge (s(z, t)) avoid
  have parity := (color.even_length_iff_congr q).mpr (Bool.eq_iff_iff.mp same)
  have lq : q.length = r.length := Walk.length_transfer ..
  rw [lq] at parity
  rw [← len, Nat.even_add_one] at even
  exact even parity

/-- For every even length the monochromatic edge can be added or removed
without changing whether a cycle of that length exists. -/
theorem evenCycleLengthDeleteIff {V : Type*} (K : SimpleGraph V) {z t : V}
    (color : (K.deleteEdges {s(z, t)}).Coloring Bool) (same : color z = color t)
    {n : ℕ} (even : Even n) :
    (∃ (w : V) (p : K.Walk w w), p.IsCycle ∧ p.length = n) ↔
      ∃ (w : V) (q : (K.deleteEdges {s(z, t)}).Walk w w), q.IsCycle ∧ q.length = n := by
  constructor
  · rintro ⟨w, p, hp, len⟩
    have miss := evenCycleAvoidsSameColorEdge color same p hp (len ▸ even)
    exact ⟨w, p.toDeleteEdge _ miss, hp.transfer _, (Walk.length_transfer ..).trans len⟩
  · rintro ⟨w, q, hq, len⟩
    let inc : K.deleteEdges {s(z, t)} →g K := .ofLE (K.deleteEdges_le _)
    exact ⟨w, q.map inc, hq.map (f := inc) (fun _ _ h => h), (q.length_map inc).trans len⟩

/-- In a nonbipartite graph, if deleting a cubic vertex permits a bicoloring,
one can instead delete just one incident edge. Its ends get the same color
and every even simple cycle avoids that edge. -/
theorem cubicApexEdge {V : Type*} [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (z : V) (deg : K.degree z = 3) (puncture : (K.induce {i | i ≠ z}).Colorable 2)
    (bad : ¬ K.Colorable 2) :
    ∃ t, K.Adj z t ∧
      (∃ c : (K.deleteEdges {s(z, t)}).Coloring Bool, c z = c t) ∧
      ∀ (w : V) (p : K.Walk w w), p.IsCycle → Even p.length → s(z, t) ∉ p.edges := by
  classical
  let D := {i : V | i ≠ z}
  let χ := (K.induce D).recolorOfEquiv finTwoEquiv puncture.some
  let f (i : V) := if h : i ≠ z then χ ⟨i, h⟩ else false
  let N := K.neighborFinset z
  have size : N.card = 3 := deg
  obtain ⟨i, j, k, _, _, _, hs⟩ := Finset.card_eq_three.mp size
  have pick (a b t : V) (cover : N = {a, b, t}) (eq : f a = f b) :
      ∃ t ∈ N, ∃ m : Bool, ∀ u ∈ N, u ≠ t → f u = m := by
    refine ⟨t, by simp [cover], f b, ?_⟩
    intro u hu ut
    simp only [cover, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | h
    · exact eq
    · rfl
    · exact (ut h).elim
  obtain ⟨t, tn, m, major⟩ : ∃ t ∈ N, ∃ m : Bool, ∀ u ∈ N, u ≠ t → f u = m := by
    rcases (by decide : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c) (f i) (f j) (f k) with h | h | h
    · exact pick i j k hs h
    · exact pick i k j (by ext; simp [hs, or_comm]) h
    · exact pick j k i (by ext; simp [hs, or_left_comm, or_comm]) h
  have zt := (K.mem_neighborFinset z t).mp tn
  let J := K.deleteEdges {s(z, t)}
  let c (i : V) := if i = z then !m else f i
  have atZ {v : V} (edge : J.Adj z v) : c z ≠ c v := by
    obtain ⟨e, keep⟩ := deleteEdges_adj.mp edge
    have vt : v ≠ t := fun h => keep (h ▸ Set.mem_singleton _)
    have eq := major v ((K.mem_neighborFinset ..).mpr e) vt
    simp [c, e.ne.symm, eq]
  have valid {u v : V} (edge : J.Adj u v) : c u ≠ c v := by
    by_cases uz : u = z
    · subst u
      exact atZ edge
    by_cases vz : v = z
    · subst v
      exact (atZ edge.symm).symm
    have real := (deleteEdges_adj.mp edge).1
    simpa only [c, if_neg uz, if_neg vz, f, dif_pos uz, dif_pos vz] using
      χ.valid (show (K.induce D).Adj ⟨u, uz⟩ ⟨v, vz⟩ from real)
  let color : J.Coloring Bool := Coloring.mk c valid
  have same : color z = color t := by
    change c z = c t
    by_contra diff
    apply bad
    refine ⟨K.recolorOfEquiv finTwoEquiv.symm (Coloring.mk c ?_)⟩
    intro u v uv
    by_cases eq : s(u, v) = s(z, t)
    · rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact diff
      · exact Ne.symm diff
    · exact valid (deleteEdges_adj.mpr ⟨uv, eq⟩)
  exact ⟨t, zt, ⟨color, same⟩, fun _ p hp even => evenCycleAvoidsSameColorEdge color same p hp even⟩

/-- Exact local effect on degrees of deleting one edge. -/
theorem singleEdgeDegrees {V : Type*} [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj]
    {z t : V} (zt : K.Adj z t) :
    let J := K.deleteEdges {s(z, t)}
    J.degree z + 1 = K.degree z ∧ J.degree t + 1 = K.degree t ∧
      ∀ v, v ≠ z → v ≠ t → J.degree v = K.degree v := by
  classical
  let J := K.deleteEdges {s(z, t)}
  have ends (a b : V) (ab : K.Adj a b) (key : s(a, b) = s(z, t)) :
      J.degree a + 1 = K.degree a := by
    have eq : J.neighborFinset a = (K.neighborFinset a).erase b := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_erase, J, deleteEdges_adj, Set.mem_singleton_iff, ← key]
      simp [ab.ne, and_comm]
    change (J.neighborFinset a).card + 1 = (K.neighborFinset a).card
    rw [eq, Finset.card_erase_add_one ((K.mem_neighborFinset ..).mpr ab)]
  refine ⟨ends z t zt rfl, ends t z zt.symm Sym2.eq_swap, ?_⟩
  intro v vz vt
  change (J.neighborFinset v).card = (K.neighborFinset v).card
  congr 1
  ext u
  simp [J, deleteEdges_adj, vz, vt]

/-- The exceptional vertex has degree at least four. Deleting it gives a
connected bipartite graph, and the entire auxiliary block has order at most 64. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj] (z : W),
    Fintype.card W ≤ 64 → 3 ≤ K.minDegree →
    (∀ (t : W) (S : Set W), t ∈ S → (∃ u ∈ S, u ≠ t) → (∃ v, v ∉ S) →
      ∃ u ∈ S, u ≠ t ∧ ∃ v ∉ S, K.Adj u v) →
    ¬ K.Colorable 2 → (K.induce {i | i ≠ z}).Connected → (K.induce {i | i ≠ z}).Colorable 2 →
    4 ≤ K.degree z → ∃ (k : ℕ) (v : W) (q : K.Walk v v), 2 ≤ k ∧ q.IsCycle ∧ q.length = 2 ^ k

/-- In the cubic-apex case, one edge deletion gives a genuinely bipartite
graph. The only possible degree-two vertices are in the same color class.
Deleting the first one leaves a connected graph. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj] (s t : W),
    Fintype.card W ≤ 64 → s ≠ t → J.degree s = 2 → 2 ≤ J.degree t →
    (∀ v, v ≠ s → v ≠ t → 3 ≤ J.degree v) →
    (J.induce {i | i ≠ s}).Connected → (∃ c : J.Coloring Bool, c s = c t) →
    (3 ≤ J.degree t ∨ ∃ v, v ≠ s ∧ v ≠ t ∧ 4 ≤ J.degree v) →
    ∃ (k : ℕ) (v : W) (q : J.Walk v v), 2 ≤ k ∧ q.IsCycle ∧ q.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1.H2 := by
  intro high cubic V G finite dec a b C D
  dsimp only
  intro floor block _ _ _ _ _ closed _ bip ux uy _ _ _ _ _ cap _ _ path
  obtain ⟨x, _, first⟩ := ux
  obtain ⟨y, _, last⟩ := uy
  obtain ⟨p, hp, len, inside, _⟩ := path
  obtain ⟨W, fi, K, dK, z, size, low, bk, conn, color, bad, lift⟩ :=
    oddBankCore G block C first last bip closed (fun i _ => floor.trans (G.minDegree_le_degree i))
      p hp (by omega) (by rw [len]; decide) inside
  have small : Fintype.card W ≤ 64 := by omega
  apply liftDyadicCycle lift
  by_cases hz : 4 ≤ K.degree z
  · exact high W K z small low bk bad conn color hz
  have three : K.degree z = 3 := by have := low.trans (K.minDegree_le_degree z); omega
  have irregular : ∃ v, v ≠ z ∧ 4 ≤ K.degree v := by
    by_contra! no
    have reg (v : W) : K.degree v = 3 := by
      by_cases eq : v = z
      · exact eq ▸ three
      · have := no v eq
        have := low.trans (K.minDegree_le_degree v)
        omega
    exact (by decide : ¬ Even (3 : ℕ)) (regularPuncturedParity K z color bad reg).2
  classical
  obtain ⟨t, zt, mono, _⟩ := cubicApexEdge K z three color bad
  let J := K.deleteEdges {s(z, t)}
  have sub : J ≤ K := K.deleteEdges_le _
  obtain ⟨dz, dt, unchanged⟩ := singleEdgeDegrees K zt
  change J.degree z + 1 = K.degree z at dz
  change J.degree t + 1 = K.degree t at dt
  have same : J.induce {i | i ≠ z} = K.induce {i | i ≠ z} := by
    ext i j
    apply Iff.intro (fun e => sub e)
    intro e
    apply deleteEdges_adj.mpr
    refine ⟨e, fun eq => ?_⟩
    rcases Sym2.eq_iff.mp eq with h | h
    · exact i.property h.1
    · exact j.property h.2
  have floorT := low.trans (K.minDegree_le_degree t)
  have extra : 3 ≤ J.degree t ∨ ∃ v, v ≠ z ∧ v ≠ t ∧ 4 ≤ J.degree v := by
    obtain ⟨v, vz, highV⟩ := irregular
    by_cases vt : v = t
    · subst v
      exact .inl (by omega)
    · exact .inr ⟨v, vz, vt, (unchanged v vz vt).symm ▸ highV⟩
  obtain ⟨k, v, q, hk, hq, lq⟩ := cubic W J z t small zt.ne (by omega) (by omega)
    (fun v vz vt => (unchanged v vz vt).symm ▸ low.trans (K.minDegree_le_degree v))
    (same ▸ conn) mono extra
  let inc : J →g K := .ofLE sub
  exact ⟨k, v, q.map inc, hk, hq.map (f := inc) (fun _ _ e => e), (q.length_map inc).trans lq⟩

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1
