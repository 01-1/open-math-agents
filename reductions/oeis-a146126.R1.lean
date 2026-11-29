import OMAStatements.S_oeis_a146126

/-!
# The window-sum-five arrays of Hardin

This reduction uses bounded radius-two connected components of the occupied binary cells.
Its two inputs are the polynomiality of the separated placement count from width thirteen and fourteen finite
evaluations. A proof of both inputs with executable checks is available at
https://github.com/Mapika/open-math-agents/tree/6623b45d87044837635cdaaac5919bac710692d3/research/nine-windows-sum-five.
The earlier A146125 certificate by sobrien032 (upstream PR 44773) handles a related board
with a different window and uses axis compression. This proof uses the nine windows
of A146126 and separates occupied cells at Manhattan distance greater than two.
The six values from widths 13 through 18 force the fifth-degree coefficient to vanish.
The quartic was conjectured by Václav Kotěšovec in 2012 and the series and recurrence by
Colin Barker in 2018.
-/

namespace SquareWindows
open OMA.S_oeis_a146126

private abbrev Point (n : ℕ) := Fin n × Fin n
private def window (n r c : ℕ) : Finset (Point n) :=
  Finset.univ.filter fun p => r ≤ p.1.val ∧ p.1.val < r+(n-2) ∧
    c ≤ p.2.val ∧ p.2.val < c+(n-2)

private theorem shared_axis {n : ℕ} (hn : 4 ≤ n) (u v : Fin n)
    (h : u.val ≤ v.val+1 ∧ v.val ≤ u.val+1) :
    ∃ r ≤ 2, r ≤ u.val ∧ u.val < r+(n-2) ∧ r ≤ v.val ∧ v.val < r+(n-2) := by
  refine ⟨min 2 (min u.val v.val), by omega, ?_⟩
  have := u.isLt
  have := v.isLt
  omega

theorem shared_window {n : ℕ} (hn : 4 ≤ n) {p q : Point n} (h : Adj p q) :
    ∃ r ≤ 2, ∃ c ≤ 2, p ∈ window n r c ∧ q ∈ window n r c := by
  have hb : (p.1.val ≤ q.1.val + 1 ∧ q.1.val ≤ p.1.val + 1) ∧
      (p.2.val ≤ q.2.val + 1 ∧ q.2.val ≤ p.2.val + 1) := by
    rcases h with ⟨he, hw|hw⟩ | ⟨he,hw|hw⟩ <;> simp only [he] <;> omega
  obtain ⟨r,hr,hru,hru',hrv,hrv'⟩ := shared_axis hn _ _ hb.1
  obtain ⟨c,hc,hcu,hcu',hcv,hcv'⟩ := shared_axis hn _ _ hb.2
  exact ⟨r,hr,c,hc,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hru,hru',hcu,hcu'⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrv,hrv',hcv,hcv'⟩⟩

private def valid {n : ℕ} (x : Fin n → Fin n → ℕ) : Prop :=
  (∀ i j, IsSquare (x i j)) ∧ BlockSums (n-2) 5 x ∧
    ∀ p : Point n, ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2

theorem binary {n : ℕ} (hn : 4 ≤ n) {x : Fin n → Fin n → ℕ} (hx : valid x)
    (p : Point n) : x p.1 p.2 ≤ 1 := by
  obtain ⟨q,ha,he⟩ := hx.2.2 p
  obtain ⟨r,hr,c,hc,hp,hq⟩ := shared_window hn ha
  have hne : p ≠ q := by
    rintro rfl
    rcases ha with ⟨_, h|h⟩ | ⟨_,h|h⟩ <;> omega
  have inc : ({p,q} : Finset (Point n)) ⊆ window n r c := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl|rfl <;> assumption
  have bound := Finset.sum_le_sum_of_subset (f := fun t : Point n => x t.1 t.2) inc
  rw [Finset.sum_pair hne] at bound
  have tot : ∑ t ∈ window n r c, x t.1 t.2 = 5 := hx.2.1 r c (by omega) (by omega)
  rw [tot, he] at bound
  obtain ⟨y,hy⟩ := hx.1 p.1 p.2
  by_cases h : y ≤ 1
  · interval_cases y <;> omega
  · have := Nat.mul_le_mul (show 2 ≤ y by omega) (show 2 ≤ y by omega)
    omega

private def validMask {n : ℕ} (s : Finset (Point n)) : Prop :=
  (∀ r ≤ 2, ∀ c ≤ 2, ((window n r c) ∩ s).card = 5) ∧
    ∀ p, ∃ q, Adj p q ∧ (q ∈ s ↔ p ∈ s)

private def marked {n : ℕ} (x : Fin n → Fin n → ℕ) := Finset.univ.filter fun p : Point n => x p.1 p.2 = 1
private def board {n : ℕ} (s : Finset (Point n)) (i j : Fin n) : ℕ := if (i,j) ∈ s then 1 else 0

private theorem sum_board {n : ℕ} (s : Finset (Point n)) (r c : ℕ) :
    ∑ t ∈ window n r c, board s t.1 t.2 = ((window n r c) ∩ s).card := by
  simp [board]

private theorem board_marked {n : ℕ} (hn : 4 ≤ n) {x : Fin n → Fin n → ℕ} (hx : valid x) :
    board (marked x) = x := by
  funext i j
  have h : x i j ≤ 1 := binary hn hx (i,j)
  simp only [board,marked,Finset.mem_filter,Finset.mem_univ,true_and]
  split <;> omega

theorem valid_board {n : ℕ} (hn : 4 ≤ n) (s : Finset (Point n)) : valid (board s) ↔ validMask s := by
  have biff (p q : Point n) : board s q.1 q.2 = board s p.1 p.2 ↔ (q ∈ s ↔ p ∈ s) := by
    simp only [board,Prod.mk.eta]
    split_ifs <;> simp_all
  constructor
  · intro h
    refine ⟨fun r hr c hc => ?_, ?_⟩
    · rw [← sum_board]
      exact h.2.1 r c (by omega) (by omega)
    · intro p
      obtain ⟨q,hd,he⟩ := h.2.2 p
      exact ⟨q,hd,(biff _ _).mp he⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      unfold board
      split <;> simp
    · intro r c hr hc
      exact (sum_board s r c).trans (h.1 _ (by omega) _ (by omega))
    · intro p
      obtain ⟨q,hd,he⟩ := h.2 p
      exact ⟨q,hd,(biff _ _).mpr he⟩

theorem source_binary_count {n : ℕ} (hn : 4 ≤ n) :
    a n = Nat.card {s : Finset (Point n) // validMask s} := by
  apply Nat.card_congr
  change {x : Fin n → Fin n → ℕ // valid x} ≃ _
  exact {
    toFun := fun ⟨x,hx⟩ => ⟨marked x,(valid_board hn _).mp ((board_marked hn hx).symm ▸ hx)⟩
    invFun := fun ⟨s,hs⟩ => ⟨board s,(valid_board hn _).mpr hs⟩
    left_inv := fun ⟨_,hx⟩ => Subtype.ext (board_marked hn hx)
    right_inv := fun ⟨s,_⟩ => Subtype.ext (by ext p; simp [marked,board])
  }
end SquareWindows


namespace SquareWindows

private theorem axis_set {n : ℕ} (hn : 13 ≤ n) (s : Finset (Point n)) (hs : s.Nonempty)
    (coord : Point n → Fin n) (bound : ∀ p ∈ s, ∀ q ∈ s, (coord p).val ≤ (coord q).val+10) :
    ∃ r ≤ 2, ∀ p ∈ s, r ≤ (coord p).val ∧ (coord p).val < r+(n-2) := by
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image s (fun p => (coord p).val) hs
  refine ⟨min 2 (coord u).val, by omega, ?_⟩
  intro p hp
  have := hmin _ hp
  have := bound p hp u hu
  have := (coord p).isLt
  omega

theorem local_card {n : ℕ} (hn : 13 ≤ n) {s : Finset (Point n)} (hs : validMask s)
    {c : Finset (Point n)} (hc : c ⊆ s) (b : ∀ p ∈ c, ∀ q ∈ c,
      p.1.val ≤ q.1.val+10 ∧ p.2.val ≤ q.2.val+10) : c.card ≤ 5 := by
  rcases c.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨r,hr,hr'⟩ := axis_set hn c hne Prod.fst (fun p hp q hq => (b p hp q hq).1)
  obtain ⟨t,ht,ht'⟩ := axis_set hn c hne Prod.snd (fun p hp q hq => (b p hp q hq).2)
  have incl : c ⊆ window n r t ∩ s := by
    intro p hp
    have h1 := hr' p hp
    have h2 := ht' p hp
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1.1,h1.2,h2⟩, hc hp⟩
  exact (Finset.card_le_card incl).trans (hs.1 r hr t ht).le

/-- A distance-two step implies these four coordinate bounds. -/
private def Near {n : ℕ} (p q : Point n) : Prop :=
  p.1.val ≤ q.1.val+2 ∧ q.1.val ≤ p.1.val+2 ∧
  p.2.val ≤ q.2.val+2 ∧ q.2.val ≤ p.2.val+2

/-- Connected growth, with one point added beside the existing group at each stage. -/
private inductive Grown (n : ℕ) : Finset (Point n) → Prop
  | one (p : Point n) : Grown n {p}
  | add {c : Finset (Point n)} {q : Point n} (g : Grown n c) (new_point : q ∉ c)
      (linked : ∃ p ∈ c, Near p q) : Grown n (insert q c)

private theorem spread {n : ℕ} {c : Finset (Point n)} (g : Grown n c) :
    ∀ p ∈ c, ∀ q ∈ c, p.1.val ≤ q.1.val+2*(c.card-1) ∧ p.2.val ≤ q.2.val+2*(c.card-1) := by
  induction g with
  | one => simp
  | @add c z g hz hl ih =>
    obtain ⟨u,hu,hu1,hu2,hu3,hu4⟩ := hl
    have ce : 0 < c.card := Finset.card_pos.mpr ⟨_,hu⟩
    rw [Finset.card_insert_of_notMem hz]
    intro p hp q hq
    simp only [Finset.mem_insert] at hp hq
    rcases hp with rfl|hp <;> rcases hq with rfl|hq
    · omega
    · have := ih u hu q hq
      omega
    · have := ih p hp u hu
      omega
    · have := ih p hp q hq
      omega

theorem cluster_card {n : ℕ} (hn : 13 ≤ n) {s : Finset (Point n)} (hs : validMask s)
    {c : Finset (Point n)} (g : Grown n c) (hc : c ⊆ s) : c.card ≤ 5 := by
  induction g with
  | one => simp
  | @add c q g hq hl ih =>
    have prev : c.card ≤ 5 := ih (fun p hp => hc (Finset.mem_insert_of_mem hp))
    have lim : (insert q c).card ≤ 6 := by rw [Finset.card_insert_of_notMem hq]; omega
    apply local_card hn hs hc
    intro p hp z hz
    have := spread (Grown.add g hq hl) p hp z hz
    omega

end SquareWindows


namespace SquareWindows
open OMA.S_oeis_a146126

private theorem adj_sym {n : ℕ} {p q : Point n} (h : Adj p q) : Adj q p := by
  rcases h with ⟨h,k⟩ | ⟨h,k⟩
  · exact Or.inl ⟨h.symm,k.symm⟩
  · exact Or.inr ⟨h.symm,k.symm⟩

/-- Manhattan distance at most two without introducing integer coordinates. -/
private def linked {n : ℕ} (p q : Point n) : Prop :=
  p = q ∨ Adj p q ∨ ∃ z, Adj p z ∧ Adj z q

private theorem linked_sym {n : ℕ} {p q : Point n} (h : linked p q) : linked q p := by
  rcases h with rfl|h|⟨z,h1,h2⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (adj_sym h))
  · exact Or.inr (Or.inr ⟨z,adj_sym h2,adj_sym h1⟩)

private theorem adj_bounds {n : ℕ} {p q : Point n} (h : Adj p q) :
    p.1.val ≤ q.1.val+1 ∧ q.1.val ≤ p.1.val+1 ∧
    p.2.val ≤ q.2.val+1 ∧ q.2.val ≤ p.2.val+1 := by
  rcases h with ⟨he,hw|hw⟩ | ⟨he,hw|hw⟩ <;> simp only [he] <;> omega

private theorem linked_near {n : ℕ} {p q : Point n} (h : linked p q) : Near p q := by
  unfold Near
  rcases h with rfl|h|⟨z,h1,h2⟩
  · omega
  · have := adj_bounds h
    omega
  · have := adj_bounds h1
    have := adj_bounds h2
    omega

private inductive Connected {n : ℕ} : Finset (Point n) → Prop
  | one (p : Point n) : Connected {p}
  | add {c : Finset (Point n)} {q : Point n} (g : Connected c) (fresh : q ∉ c)
      (link : ∃ p ∈ c, linked p q) : Connected (insert q c)

theorem Connected.grown {n : ℕ} {c : Finset (Point n)} (h : Connected c) : Grown n c := by
  induction h with
  | one p => exact .one p
  | add _ fresh link ih =>
    obtain ⟨p,hp,h⟩ := link
    exact .add ih fresh ⟨p,hp,linked_near h⟩

private def closedInside {n : ℕ} (s c : Finset (Point n)) : Prop :=
  ∀ p ∈ c, ∀ q ∈ s, linked p q → q ∈ c

private def component {n : ℕ} (s c : Finset (Point n)) : Prop :=
  c ⊆ s ∧ Connected c ∧ closedInside s c

private theorem extend {n : ℕ} {s c : Finset (Point n)} (hc : c ⊆ s) (h : Connected c) :
    ∃ d, c ⊆ d ∧ component s d := by
  classical
  by_cases done : closedInside s c
  · exact ⟨c,Finset.Subset.rfl,hc,h,done⟩
  · unfold closedInside at done
    push Not at done
    obtain ⟨p,hp,q,hqs,link,fresh⟩ := done
    have grow := Connected.add h fresh ⟨p,hp,link⟩
    have sub : insert q c ⊆ s := Finset.insert_subset hqs hc
    obtain ⟨d,inc,hd⟩ := extend sub grow
    exact ⟨d,Finset.Subset.trans (Finset.subset_insert _ _) inc,hd⟩
termination_by s.card - c.card
decreasing_by
  have hlt := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem fresh] at hlt ⊢
  omega

theorem exists_component {n : ℕ} {s : Finset (Point n)} {p : Point n} (hp : p ∈ s) :
    ∃ d, p ∈ d ∧ component s d := by
  obtain ⟨d,hd,h⟩ := extend (Finset.singleton_subset_iff.mpr hp) (Connected.one p)
  exact ⟨d,hd (Finset.mem_singleton_self p),h⟩

private theorem connected_in_closed {n : ℕ} {s c d : Finset (Point n)}
    (hc : Connected c) (hs : c ⊆ s) (hd : closedInside s d) :
    ∀ z ∈ c, z ∈ d → c ⊆ d := by
  induction hc with
  | one p => simp
  | @add c q g fresh link ih =>
    obtain ⟨u,hu,hl⟩ := link
    have sc : c ⊆ s := (Finset.subset_insert _ _).trans hs
    have sq : q ∈ s := hs (Finset.mem_insert_self _ _)
    intro z hz hzd
    have prev : c ⊆ d := by
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ih sc u hu (hd _ hzd _ (sc hu) (linked_sym hl))
      · exact ih sc z hz hzd
    exact Finset.insert_subset (hd u (prev hu) q sq hl) prev

theorem component_unique {n : ℕ} {s c d : Finset (Point n)} (hc : component s c)
    (hd : component s d) {p : Point n} (hpc : p ∈ c) (hpd : p ∈ d) : c = d :=
  Finset.Subset.antisymm (connected_in_closed hc.2.1 hc.1 hd.2.2 p hpc hpd)
    (connected_in_closed hd.2.1 hd.1 hc.2.2 p hpd hpc)

private def goodNeighbours {n : ℕ} (s : Finset (Point n)) : Prop :=
  ∀ p, ∃ q, Adj p q ∧ (q ∈ s ↔ p ∈ s)

theorem component_good {n : ℕ} {s c : Finset (Point n)} (hs : goodNeighbours s)
    (hc : component s c) : goodNeighbours c := by
  intro p
  obtain ⟨q,hq,he⟩ := hs p
  refine ⟨q,hq,?_,?_⟩
  · intro h
    exact hc.2.2 q h p (he.mp (hc.1 h)) (Or.inr (Or.inl (adj_sym hq)))
  · intro h
    exact hc.2.2 p h q (he.mpr (hc.1 h)) (Or.inr (Or.inl hq))

end SquareWindows


namespace SquareWindows
open OMA.S_oeis_a146126

private noncomputable def components {n : ℕ} (s : Finset (Point n)) : Finset (Finset (Point n)) := by
  classical
  exact s.powerset.filter (component s)

theorem mem_components {n : ℕ} {s c : Finset (Point n)} : c ∈ components s ↔ component s c := by
  classical
  simp only [components, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

private def occupied {n : ℕ} (F : Finset (Finset (Point n))) := F.biUnion id

theorem mem_occupied {n : ℕ} {F : Finset (Finset (Point n))} {p : Point n} :
    p ∈ occupied F ↔ ∃ c ∈ F, p ∈ c := Finset.mem_biUnion

theorem occupied_components {n : ℕ} (s : Finset (Point n)) : occupied (components s) = s := by
  ext p
  rw [mem_occupied]
  constructor
  · rintro ⟨c,hc,hp⟩
    exact (mem_components.mp hc).1 hp
  · intro hp
    obtain ⟨c,hpc,hc⟩ := exists_component hp
    exact ⟨c,mem_components.mpr hc,hpc⟩

private def separated {n : ℕ} (F : Finset (Finset (Point n))) : Prop :=
  ∀ c ∈ F, ∀ d ∈ F, ∀ p ∈ c, ∀ q ∈ d, linked p q → c = d

theorem components_separated {n : ℕ} (s : Finset (Point n)) : separated (components s) := by
  intro c hc d hd p hp q hq hl
  have cc := mem_components.mp hc
  have cd := mem_components.mp hd
  exact component_unique cc cd (cc.2.2 p hp q (cd.1 hq) hl) hq

private theorem connected_nonempty {n : ℕ} {c : Finset (Point n)} (h : Connected c) : c.Nonempty := by
  cases h with
  | one p => exact ⟨p,by simp⟩
  | add _ _ _ => exact ⟨_,Finset.mem_insert_self _ _⟩

private theorem component_of_family {n : ℕ} {F : Finset (Finset (Point n))}
    (sep : separated F) {c} (hc : c ∈ F) (con : Connected c) : component (occupied F) c := by
  refine ⟨fun p hp => mem_occupied.mpr ⟨c,hc,hp⟩,con,?_⟩
  intro p hp q hq hl
  obtain ⟨d,hd,hqd⟩ := mem_occupied.mp hq
  exact (sep c hc d hd p hp q hqd hl) ▸ hqd

theorem components_occupied {n : ℕ} {F : Finset (Finset (Point n))}
    (sep : separated F) (con : ∀ c ∈ F, Connected c) : components (occupied F) = F := by
  ext c
  rw [mem_components]
  constructor
  · intro hc
    obtain ⟨p,hp⟩ := connected_nonempty hc.2.1
    obtain ⟨d,hd,hpd⟩ := mem_occupied.mp (hc.1 hp)
    exact (component_unique hc (component_of_family sep hd (con d hd)) hp hpd) ▸ hd
  · intro hc
    exact component_of_family sep hc (con c hc)

private theorem has_neighbour {n : ℕ} (hn : 2 ≤ n) (p : Point n) : ∃ q, Adj p q := by
  have hi := p.1.isLt
  by_cases hz : p.1.val = 0
  · exact ⟨(⟨1,by omega⟩,p.2),Or.inr ⟨rfl,Or.inl (by simp [hz])⟩⟩
  · exact ⟨(⟨p.1.val-1,by omega⟩,p.2),Or.inr ⟨rfl,Or.inr (by change p.1.val-1+1 = p.1.val; omega)⟩⟩

private theorem adjacent_sym {n : ℕ} {p q : Point n} (h : Adj p q) : Adj q p := by
  rcases h with ⟨h,k⟩ | ⟨h,k⟩
  · exact Or.inl ⟨h.symm,k.symm⟩
  · exact Or.inr ⟨h.symm,k.symm⟩

theorem occupied_good {n : ℕ} (hn : 2 ≤ n) {F : Finset (Finset (Point n))}
    (sep : separated F) (good : ∀ c ∈ F, goodNeighbours c) : goodNeighbours (occupied F) := by
  classical
  intro p
  by_cases hp : p ∈ occupied F
  · obtain ⟨c,hc,hpc⟩ := mem_occupied.mp hp
    obtain ⟨q,hq,he⟩ := good c hc p
    exact ⟨q,hq,iff_of_true (mem_occupied.mpr ⟨c,hc,he.mpr hpc⟩) hp⟩
  · obtain ⟨u,hu⟩ := has_neighbour hn p
    by_cases hm : u ∈ occupied F
    · obtain ⟨c,hc,huc⟩ := mem_occupied.mp hm
      obtain ⟨q,hq,he⟩ := good c hc p
      have hqc : q ∉ c := fun h => hp (mem_occupied.mpr ⟨c,hc,he.mp h⟩)
      refine ⟨q,hq,iff_of_false ?_ hp⟩
      intro h
      obtain ⟨d,hd,hqd⟩ := mem_occupied.mp h
      have same := sep c hc d hd u huc q hqd (Or.inr (Or.inr ⟨p,adjacent_sym hu,hq⟩))
      exact hqc (same ▸ hqd)
    · exact ⟨u,hu,iff_of_false hm hp⟩

private def legalFamily {n : ℕ} (F : Finset (Finset (Point n))) : Prop :=
  (∀ c ∈ F, Connected c ∧ c.card ≤ 5 ∧ goodNeighbours c) ∧ separated F ∧
    ∀ r ≤ 2, ∀ t ≤ 2, ((window n r t) ∩ occupied F).card = 5

theorem valid_iff_family {n : ℕ} (hn : 13 ≤ n) {s : Finset (Point n)} :
    validMask s ↔ legalFamily (components s) := by
  rw [legalFamily,occupied_components]
  constructor
  · intro hs
    refine ⟨?_,components_separated _,hs.1⟩
    intro c hc
    have h := mem_components.mp hc
    exact ⟨h.2.1,cluster_card hn hs h.2.1.grown h.1,component_good hs.2 h⟩
  · rintro ⟨hg,hsep,hw⟩
    refine ⟨hw,?_⟩
    rw [←occupied_components s]
    exact occupied_good (by omega) hsep (fun c hc => (hg c hc).2.2)

theorem legal_occupied {n : ℕ} (hn : 13 ≤ n) {F : Finset (Finset (Point n))}
    (hF : legalFamily F) : validMask (occupied F) := by
  exact ⟨hF.2.2,occupied_good (by omega) hF.2.1 (fun c hc => (hF.1 c hc).2.2)⟩

private noncomputable def familyEquiv {n : ℕ} (hn : 13 ≤ n) :
    {s : Finset (Point n) // validMask s} ≃ {F : Finset (Finset (Point n)) // legalFamily F} where
  toFun s := ⟨components s.val,(valid_iff_family hn).mp s.property⟩
  invFun F := ⟨occupied F.val,legal_occupied hn F.property⟩
  left_inv s := Subtype.ext (occupied_components s.val)
  right_inv F := Subtype.ext (components_occupied F.property.2.1 (fun c hc => (F.property.1 c hc).1))

theorem source_family_count {n : ℕ} (hn : 13 ≤ n) :
    a n = Nat.card {F : Finset (Finset (Point n)) // legalFamily F} :=
  (source_binary_count (by omega)).trans (Nat.card_congr (familyEquiv hn))

end SquareWindows


namespace SquareWindows

/-- The exponent of one window in the product of the placement monomials. -/
theorem additive_exponent {n : ℕ} {F : Finset (Finset (Point n))} (sep : separated F)
    (w : Finset (Point n)) : ((occupied F) ∩ w).card = ∑ c ∈ F, (c ∩ w).card := by
  classical
  unfold occupied
  rw [Finset.biUnion_inter]
  apply Finset.card_biUnion
  intro c hc d hd ne
  apply Finset.disjoint_left.mpr
  intro p hpc hpd
  have hl : linked p p := Or.inl rfl
  exact ne (sep c hc d hd p (Finset.mem_inter.mp hpc).1 p (Finset.mem_inter.mp hpd).1 hl)

/-- An intrinsic finite cut condition for distance-two connectivity. -/
private def cutConnected {n : ℕ} (c : Finset (Point n)) : Prop :=
  c.Nonempty ∧ ∀ d : Finset (Point n), d.Nonempty → d ⊆ c →
    (∀ p ∈ d, ∀ q ∈ c, linked p q → q ∈ d) → d = c

theorem connected_iff_cut {n : ℕ} {c : Finset (Point n)} : Connected c ↔ cutConnected c := by
  constructor
  · intro h
    refine ⟨connected_nonempty h,?_⟩
    intro d hd sub closed
    obtain ⟨p,hp⟩ := hd
    exact Finset.Subset.antisymm sub (connected_in_closed h Finset.Subset.rfl closed p (sub hp) hp)
  · rintro ⟨⟨p,hp⟩,cut⟩
    obtain ⟨d,hd,comp⟩ := exists_component hp
    have same := cut d ⟨p,hd⟩ comp.1 comp.2.2
    exact same ▸ comp.2.1

private def admissible {n : ℕ} (F : Finset (Finset (Point n))) : Prop :=
  (∀ c ∈ F, cutConnected c ∧ c.card ≤ 5 ∧ goodNeighbours c) ∧ separated F ∧
  ∀ r ≤ 2, ∀ t ≤ 2, (∑ c ∈ F, (c ∩ window n r t).card) = 5

theorem legal_iff_admissible {n : ℕ} {F : Finset (Finset (Point n))} :
    legalFamily F ↔ admissible F := by
  simp only [admissible,←connected_iff_cut]
  constructor
  · rintro ⟨c,sep,h⟩
    refine ⟨c,sep,fun r hr t ht => ?_⟩
    rw [← additive_exponent sep,Finset.inter_comm]
    exact h r hr t ht
  · rintro ⟨c,sep,h⟩
    refine ⟨c,sep,fun r hr t ht => ?_⟩
    rw [Finset.inter_comm,additive_exponent sep]
    exact h r hr t ht

theorem source_admissible_count {n : ℕ} (hn : 13 ≤ n) :
    OMA.S_oeis_a146126.a n = Nat.card {F : Finset (Finset (Point n)) // admissible F} :=
  (source_family_count hn).trans (Nat.card_congr (Equiv.subtypeEquivRight fun _ => legal_iff_admissible))

end SquareWindows


namespace SquareWindows

private theorem corner_four : (window 4 0 0).card = 4 := by decide

theorem count_four : OMA.S_oeis_a146126.a 4 = 0 := by
  rw [source_binary_count (by decide : 4 ≤ 4)]
  let _ : IsEmpty {s : Finset (Point 4) // validMask s} := ⟨fun s => by
    have w := s.property.1 0 (by decide) 0 (by decide)
    have b := Finset.card_le_card (Finset.inter_subset_left (s₁ := window 4 0 0) (s₂ := s.val))
    rw [corner_four,w] at b
    omega⟩
  simp

end SquareWindows


namespace SquareWindows

/-- The number of occupied cells on row i in the horizontal interval starting at c. -/
private def rowSlice {n : ℕ} (s : Finset (Point n)) (i c : ℕ) : Finset (Point n) :=
  s.filter fun p => p.1.val = i ∧ c ≤ p.2.val ∧ p.2.val < c+(n-2)

theorem shift_balance {n : ℕ} (hn : 3 ≤ n) (s : Finset (Point n)) (r c : ℕ) :
    ((window n (r+1) c) ∩ s).card + (rowSlice s r c).card =
    ((window n r c) ∩ s).card + (rowSlice s (r+(n-2)) c).card := by
  classical
  let mid := s.filter fun p => r < p.1.val ∧ p.1.val < r+(n-2) ∧
    c ≤ p.2.val ∧ p.2.val < c+(n-2)
  have left : window n r c ∩ s = mid ∪ rowSlice s r c := by
    ext p
    simp only [mid,rowSlice,window,Finset.mem_inter,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    grind
  have right : window n (r+1) c ∩ s = mid ∪ rowSlice s (r+(n-2)) c := by
    ext p
    simp only [mid,rowSlice,window,Finset.mem_inter,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    grind
  have dis1 : Disjoint mid (rowSlice s r c) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [mid,rowSlice,Finset.mem_filter] at hp hq
    omega
  have dis2 : Disjoint mid (rowSlice s (r+(n-2)) c) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [mid,rowSlice,Finset.mem_filter] at hp hq
    omega
  rw [left,right,Finset.card_union_of_disjoint dis1,Finset.card_union_of_disjoint dis2]
  omega

private def rowChecks {n : ℕ} (s : Finset (Point n)) : Prop :=
  (∀ c ≤ 2, (window n 0 c ∩ s).card = 5 ∧
    ∀ r < 2, (rowSlice s r c).card = (rowSlice s (r+(n-2)) c).card) ∧ goodNeighbours s

theorem valid_iff_rowChecks {n : ℕ} (hn : 3 ≤ n) (s : Finset (Point n)) :
    validMask s ↔ rowChecks s := by
  constructor
  · rintro ⟨hw,hg⟩
    refine ⟨fun c hc => ⟨hw 0 (by decide) c hc,?_⟩,hg⟩
    intro r hr
    have h := shift_balance hn s r c
    rw [hw (r+1) (by omega) c hc,hw r (by omega) c hc] at h
    omega
  · rintro ⟨hc,hg⟩
    refine ⟨?_,hg⟩
    intro r hr c hcol
    obtain ⟨h0,hs⟩ := hc c hcol
    induction r with
    | zero => exact h0
    | succ r ih =>
      have h := shift_balance hn s r c
      rw [ih (by omega),hs r (by omega)] at h
      omega

theorem source_row_count {n : ℕ} (hn : 4 ≤ n) :
    OMA.S_oeis_a146126.a n = Nat.card {s : Finset (Point n) // rowChecks s} :=
  (source_binary_count hn).trans (Nat.card_congr (Equiv.subtypeEquivRight fun s =>
    valid_iff_rowChecks (by omega) s))

end SquareWindows


namespace OMA.R_oeis_a146126_R1
open OMA.S_oeis_a146126 SquareWindows PowerSeries

/-- Counts obtained by the finite binary-board enumeration at widths five through eighteen. -/
private def initial : ℕ → ℕ
  | 5 => 235
  | 6 => 9716
  | 7 => 43201
  | 8 => 125064
  | 9 => 290427
  | 10 => 583948
  | 11 => 1060251
  | 12 => 1783944
  | 13 => 2829619
  | 14 => 4281852
  | 15 => 6235203
  | 16 => 8794216
  | 17 => 12073419
  | 18 => 16197324
  | _ => 0

/-- From width thirteen on, the count of pairwise separated, individually permitted
connected groups with five occupied cells per window is polynomial of degree at most five. -/
def H1 : Prop := ∃ c₅ c₄ c₃ c₂ c₁ c₀ : ℚ, ∀ n : ℕ, 13 ≤ n →
  let P := Fin n × Fin n
  let near : P → P → Prop := fun p q => p=q ∨ Adj p q ∨ ∃ z, Adj p z ∧ Adj z q
  let connected (c : Finset P) := c.Nonempty ∧ ∀ d : Finset P, d.Nonempty → d ⊆ c →
    (∀ p ∈ d, ∀ q ∈ c, near p q → q ∈ d) → d = c
  let good (c : Finset P) := ∀ p, ∃ q, Adj p q ∧ (q ∈ c ↔ p ∈ c)
  let w (r t : ℕ) := Finset.univ.filter fun p : P => r ≤ p.1.val ∧ p.1.val < r+(n-2) ∧
    t ≤ p.2.val ∧ p.2.val < t+(n-2)
  ((Nat.card {F : Finset (Finset P) //
    (∀ c ∈ F, connected c ∧ c.card ≤ 5 ∧ good c) ∧
    (∀ c ∈ F, ∀ d ∈ F, ∀ p ∈ c, ∀ q ∈ d, near p q → c=d) ∧
    ∀ r ≤ 2, ∀ t ≤ 2, (∑ c ∈ F, (c ∩ w r t).card) = 5} : ℕ) : ℚ) =
    c₅*n^5 + c₄*n^4 + c₃*n^3 + c₂*n^2 + c₁*n + c₀

/-- Fourteen finite row enumerations. Check the top window in each column position
and match the weights of the first two rows to their two bottom partners. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 18 →
  let P := Fin n × Fin n
  let w (r t : ℕ) := Finset.univ.filter fun p : P => r ≤ p.1.val ∧ p.1.val < r+(n-2) ∧
    t ≤ p.2.val ∧ p.2.val < t+(n-2)
  let row (s : Finset P) (i t : ℕ) := s.filter fun p =>
    p.1.val=i ∧ t ≤ p.2.val ∧ p.2.val < t+(n-2)
  Nat.card {s : Finset P // (∀ t ≤ 2, (w 0 t ∩ s).card=5 ∧
    ∀ i < 2, (row s i t).card = (row s (i+(n-2)) t).card) ∧
    ∀ p, ∃ q, Adj p q ∧ (q ∈ s ↔ p ∈ s)} =
    ([235,9716,43201,125064,290427,583948,1060251,1783944,2829619,4281852,6235203,8794216,12073419,16197324] : List ℕ).getD (n-5) 0

section


theorem small (h : H2) {n : ℕ} (lower : 4 ≤ n) (upper : n ≤ 18) : a n = initial n := by
  by_cases eq : n = 4
  · subst n
    exact count_four
  · have hl : 5 ≤ n := by omega
    have table := h n hl upper
    rw [source_row_count lower]
    exact table.trans (by interval_cases n <;> rfl)

private def quartic (x : ℚ) : ℚ := 416*x^4 - 6704*x^3 + 42495*x^2 - 127724*x + 155688

theorem quartic_count (h1 : H1) (h2 : H2) {n : ℕ} (hn : 8≤n) : (a n : ℚ) = quartic n := by
  obtain ⟨c₅,c₄,c₃,c₂,c₁,c₀,h⟩ := h1
  have p (m : ℕ) (hm : 13 ≤ m) :
      (a m : ℚ) = c₅*m^5+c₄*m^4+c₃*m^3+c₂*m^2+c₁*m+c₀ := by
    rw [source_admissible_count hm]
    exact h m hm
  have rows (m : ℕ) (hl : 13 ≤ m) (hu : m ≤ 18) :
      (initial m : ℚ) = c₅*m^5+c₄*m^4+c₃*m^3+c₂*m^2+c₁*m+c₀ := by
    rw [←small h2 (by omega) hu]
    exact p m hl
  have q₁ := rows 13 (by decide) (by decide)
  have q₂ := rows 14 (by decide) (by decide)
  have q₃ := rows 15 (by decide) (by decide)
  have q₄ := rows 16 (by decide) (by decide)
  have q₅ := rows 17 (by decide) (by decide)
  have q₆ := rows 18 (by decide) (by decide)
  norm_num [initial] at q₁ q₂ q₃ q₄ q₅ q₆
  have a₀ : c₀ = 155688 := by
    linear_combination (-8568 / 1 : ℚ) * q₁ + (39780 / 1 : ℚ) * q₂ + (-74256 / 1 : ℚ) * q₃ + (69615 / 1 : ℚ) * q₄ + (-32760 / 1 : ℚ) * q₅ + (6188 / 1 : ℚ) * q₆
  have a₁ : c₁ = -127724 := by
    linear_combination (26987 / 10 : ℚ) * q₁ + (-50993 / 4 : ℚ) * q₂ + (72451 / 3 : ℚ) * q₃ + (-22931 / 1 : ℚ) * q₄ + (21823 / 2 : ℚ) * q₅ + (-124877 / 60 : ℚ) * q₆
  have a₂ : c₂ = 42495 := by
    linear_combination (-1018 / 3 : ℚ) * q₁ + (39089 / 24 : ℚ) * q₂ + (-3130 / 1 : ℚ) * q₃ + (36127 / 12 : ℚ) * q₄ + (-4348 / 3 : ℚ) * q₅ + (2235 / 8 : ℚ) * q₆
  have a₃ : c₃ = -6704 := by
    linear_combination (511 / 24 : ℚ) * q₁ + (-2489 / 24 : ℚ) * q₂ + (2425 / 12 : ℚ) * q₃ + (-2363 / 12 : ℚ) * q₄ + (2303 / 24 : ℚ) * q₅ + (-449 / 24 : ℚ) * q₆
  have a₄ : c₄ = 416 := by
    linear_combination (-2 / 3 : ℚ) * q₁ + (79 / 24 : ℚ) * q₂ + (-13 / 2 : ℚ) * q₃ + (77 / 12 : ℚ) * q₄ + (-19 / 6 : ℚ) * q₅ + (5 / 8 : ℚ) * q₆
  have a₅ : c₅ = 0 := by
    linear_combination (1 / 120 : ℚ) * q₁ + (-1 / 24 : ℚ) * q₂ + (1 / 12 : ℚ) * q₃ + (-1 / 12 : ℚ) * q₄ + (1 / 24 : ℚ) * q₅ + (-1 / 120 : ℚ) * q₆
  by_cases hl : 13 ≤ n
  · rw [p n hl,a₅,a₄,a₃,a₂,a₁,a₀]
    unfold quartic
    ring
  · have hsmall := small h2 (n:=n) (by omega) (by omega)
    rw [hsmall]
    interval_cases n <;> norm_num [quartic,initial]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a146126.main := by
  intro h1 h2
  have step (k : ℕ) : (a (k+13) : ℚ) = 5*a (k+12) - 10*a (k+11) + 10*a (k+10)
      - 5*a (k+9) + a (k+8) := by
    rw [quartic_count h1 h2 (by omega : 8≤k+13),quartic_count h1 h2 (by omega : 8≤k+12),
      quartic_count h1 h2 (by omega : 8≤k+11),quartic_count h1 h2 (by omega : 8≤k+10),
      quartic_count h1 h2 (by omega : 8≤k+9),quartic_count h1 h2 (by omega : 8≤k+8)]
    push_cast
    unfold quartic
    ring
  constructor
  · let F : PowerSeries ℚ := mk (fun n => if n < 4 then 0 else (a n : ℚ))
    change F * _ = _
    have denom : F * (1-X)^5 = F - C (5:ℚ)*(F*X^1) + C (10:ℚ)*(F*X^2)
        - C (10:ℚ)*(F*X^3) + C (5:ℚ)*(F*X^4) - C (1:ℚ)*(F*X^5) := by
      simp only [map_ofNat,map_one]
      ring
    have num : 235*(X:PowerSeries ℚ)^5 + 8541*X^6 - 3029*X^7 + 3869*X^8 + 1132*X^9 - 1212*X^10 + 430*X^11 + 18*X^12 =
        C (235:ℚ)*X^5 + C (8541:ℚ)*X^6 - C (3029:ℚ)*X^7 + C (3869:ℚ)*X^8 + C (1132:ℚ)*X^9 - C (1212:ℚ)*X^10 + C (430:ℚ)*X^11 + C (18:ℚ)*X^12 := by
      simp only [map_ofNat]
    rw [denom,num]
    ext n
    simp only [map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',F,coeff_mk]
    by_cases hn : n ≤ 12
    · interval_cases n <;> norm_num [small h2 (by decide : 4≤4) (by decide : 4≤18),
        small h2 (by decide : 4≤5) (by decide : 5≤18),
        small h2 (by decide : 4≤6) (by decide : 6≤18),
        small h2 (by decide : 4≤7) (by decide : 7≤18),
        small h2 (by decide : 4≤8) (by decide : 8≤18),
        small h2 (by decide : 4≤9) (by decide : 9≤18),
        small h2 (by decide : 4≤10) (by decide : 10≤18),
        small h2 (by decide : 4≤11) (by decide : 11≤18),
        small h2 (by decide : 4≤12) (by decide : 12≤18), initial]
    · obtain ⟨k,rfl⟩ : ∃ k, n=k+13 := ⟨n-13,by omega⟩
      simp
      simp only [if_neg (by omega : ¬ k+13<4),if_neg (by omega : ¬ k+12<4),
        if_neg (by omega : ¬ k+11<4),if_neg (by omega : ¬ k+10<4),
        if_neg (by omega : ¬ k+9<4),if_neg (by omega : ¬ k+8<4)]
      linarith only [step k]
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+13 := ⟨n-13,by omega⟩
    simp
    exact_mod_cast step k

end

end OMA.R_oeis_a146126_R1
