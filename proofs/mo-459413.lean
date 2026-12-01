import OMAStatements.S_mo_459413

namespace OMA.X_mo_459413

open OMA.S_mo_459413

universe u

theorem extend {V : Type u} (G : SimpleGraph V) (t : Set V) (ht : G.IsClique t) :
    ∃ m, t ⊆ m ∧ Maximal G.IsClique m := by
  obtain ⟨m, htm, hm⟩ := zorn_subset_nonempty {s : Set V | G.IsClique s} (fun c hc hch _ => by
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro x hx y hy hxy
    obtain ⟨s1, hs1, hx1⟩ := Set.mem_sUnion.mp hx
    obtain ⟨s2, hs2, hy2⟩ := Set.mem_sUnion.mp hy
    rcases hch.total hs1 hs2 with h | h
    · exact hc hs2 (h hx1) hy2 hxy
    · exact hc hs1 hx1 (h hy2) hxy) t ht
  exact ⟨m, htm, hm⟩

theorem part1 {V : Type u} (G : SimpleGraph V) : UniformMaximalCliques G ↔ WellCovered Gᶜ := by
  have e : Gᶜ.IsIndepSet = G.IsClique := funext fun s => propext (SimpleGraph.isIndepSet_compl G)
  unfold UniformMaximalCliques WellCovered
  rw [e]
  constructor
  · intro h s hs t ht
    obtain ⟨m, htm, hm⟩ := extend G t ht
    exact (Cardinal.mk_le_mk_of_subset htm).trans (h m s hm hs).le
  · intro h s t hs ht
    exact le_antisymm (h t ht s hs.1) (h s hs t ht.1)

theorem mk_pair {V : Type u} (a b : V) (hab : a ≠ b) : Cardinal.mk ({a, b} : Set V) = 2 := by
  rw [Cardinal.mk_insert (by simpa using hab), Cardinal.mk_singleton, one_add_one_eq_two]

theorem triangle {V : Type u} (G : SimpleGraph V) (hG : G.CliqueFree 3) (s : Set V)
    (hs : G.IsClique s) (a b c : V) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : False := by
  classical
  exact hG {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hs ha hb hab, hs ha hc hac, hs hb hc hbc⟩)

theorem part2 {V : Type u} (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    UniformMaximalCliques G ↔ G = ⊥ ∨ ∀ v : V, ¬ G.IsIsolated v := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨hne, v, hv⟩ := hc
    obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne
    have m1 : Maximal G.IsClique ({a, b} : Set V) := by
      refine ⟨SimpleGraph.isClique_pair.mpr fun _ => hab, fun t ht hsub x hx => ?_⟩
      by_contra hxn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxn
      exact triangle G hG t ht a b x (hsub (by simp)) (hsub (by simp)) hx hab.ne
        (Ne.symm hxn.1) (Ne.symm hxn.2)
    have m2 : Maximal G.IsClique ({v} : Set V) := by
      refine ⟨SimpleGraph.isClique_singleton _, fun t ht hsub x hx => ?_⟩
      by_contra hxn
      have hvt : v ∈ t := hsub rfl
      exact hv x (ht hvt hx (fun e => hxn (by rw [Set.mem_singleton_iff, e])))
    have := h _ _ m1 m2
    rw [mk_pair a b hab.ne, Cardinal.mk_singleton] at this
    exact Cardinal.one_lt_two.ne' this
  · rintro (hbot | hiso)
    · intro s t hs ht
      by_cases hV : Nonempty V
      · have one : ∀ r : Set V, Maximal G.IsClique r → Cardinal.mk r = 1 := by
          intro r hr
          rw [Cardinal.mk_le_one_iff_set_subsingleton.mpr ?_ |>.antisymm ?_]
          · intro x hx y hy
            by_contra hxy
            have := hr.1 hx hy hxy
            rw [hbot] at this
            exact this
          · obtain ⟨x⟩ := hV
            by_cases hr0 : r.Nonempty
            · exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr hr0.to_subtype)
            · exfalso
              rw [Set.not_nonempty_iff_eq_empty] at hr0
              have := hr.2 (y := {x}) (SimpleGraph.isClique_singleton _)
                (by rw [hr0]; exact Set.empty_subset _) rfl
              rw [hr0] at this
              exact this
        rw [one s hs, one t ht]
      · rw [not_nonempty_iff] at hV
        rw [Set.eq_empty_of_isEmpty s, Set.eq_empty_of_isEmpty t]
    · intro s t hs ht
      by_cases hV : Nonempty V
      swap
      · rw [not_nonempty_iff] at hV
        rw [Set.eq_empty_of_isEmpty s, Set.eq_empty_of_isEmpty t]
      have two : ∀ r : Set V, Maximal G.IsClique r → ∃ a b, a ≠ b ∧ r = {a, b} := by
        intro r hr
        obtain ⟨a, ha⟩ : r.Nonempty := by
          by_contra hr0
          rw [Set.not_nonempty_iff_eq_empty] at hr0
          obtain ⟨x⟩ := hV
          have := hr.2 (y := {x}) (SimpleGraph.isClique_singleton _)
            (by rw [hr0]; exact Set.empty_subset _) rfl
          rw [hr0] at this
          exact this
        obtain ⟨b, hab⟩ : ∃ b, G.Adj a b := by
          by_contra hn
          push Not at hn
          exact hiso a hn
        obtain ⟨c, hc, hca⟩ : ∃ c ∈ r, c ≠ a := by
          by_contra hn
          push Not at hn
          have hsub : r ⊆ {a, b} := fun x hx => by rw [hn x hx]; exact Set.mem_insert _ _
          have hb := hr.2 (SimpleGraph.isClique_pair.mpr fun _ => hab) hsub (Set.mem_insert_of_mem _ rfl)
          exact hab.ne (hn b hb).symm
        refine ⟨a, c, hca.symm, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
        · by_contra hxn
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxn
          exact triangle G hG r hr.1 a c x ha hc hx hca.symm (Ne.symm hxn.1) (Ne.symm hxn.2)
        · rcases hx with rfl | hx
          · exact ha
          · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hc
      obtain ⟨a, b, hab, rfl⟩ := two s hs
      obtain ⟨c, d, hcd, rfl⟩ := two t ht
      rw [mk_pair a b hab, mk_pair c d hcd]

def prism : SimpleGraph (Fin 3 × Fin 2) where
  Adj v w := v ≠ w ∧ (v.2 = w.2 ∨ v.1 = w.1)
  symm := ⟨fun v w h => ⟨h.1.symm, h.2.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩⟩
  loopless := ⟨fun v h => h.1 rfl⟩

instance : DecidableRel prism.Adj := fun v w =>
  inferInstanceAs (Decidable (v ≠ w ∧ (v.2 = w.2 ∨ v.1 = w.1)))

def sh (d : Fin 3 × Fin 2) (x : Fin 3 × Fin 2) : Fin 3 × Fin 2 := (x.1 + d.1, x.2 + d.2)

def ush (d : Fin 3 × Fin 2) (x : Fin 3 × Fin 2) : Fin 3 × Fin 2 := (x.1 - d.1, x.2 - d.2)

theorem sh_left : ∀ d x, ush d (sh d x) = x := by decide

theorem sh_right : ∀ d x, sh d (ush d x) = x := by decide

theorem sh_adj : ∀ d x y, prism.Adj (sh d x) (sh d y) ↔ prism.Adj x y := by decide

theorem sh_hit : ∀ v w : Fin 3 × Fin 2, sh (w.1 - v.1, w.2 - v.2) v = w := by decide

def shIso (d : Fin 3 × Fin 2) : prism ≃g prism where
  toFun := sh d
  invFun := ush d
  left_inv := sh_left d
  right_inv := sh_right d
  map_rel_iff' := sh_adj d _ _

theorem deg : ∀ v, Nat.card (prism.neighborSet v) = 3 := by
  intro v
  rw [Nat.card_eq_fintype_card]
  revert v
  decide

def layer : Set (Fin 3 × Fin 2) := {x | x.2 = 0}
def rung : Set (Fin 3 × Fin 2) := {x | x.1 = 0}

instance : DecidablePred (· ∈ layer) := fun x => inferInstanceAs (Decidable (x.2 = 0))
instance : DecidablePred (· ∈ rung) := fun x => inferInstanceAs (Decidable (x.1 = 0))

theorem succ_ne3 : ∀ i : Fin 3, i ≠ i + 1 := by decide
theorem succ_ne2 : ∀ i : Fin 2, i ≠ i + 1 := by decide
theorem ne_zero2 : ∀ i : Fin 2, i ≠ 0 → i + 1 = 0 := by decide

theorem layer_max : Maximal prism.IsClique layer := by
  refine ⟨fun x hx y hy hxy => ⟨hxy, Or.inl (hx.trans hy.symm)⟩, fun y hy hsub x hx => ?_⟩
  by_contra hxn
  have hz : ((x.1 + 1, 0) : Fin 3 × Fin 2) ∈ y := hsub (show (0 : Fin 2) = 0 from rfl)
  have hne : x ≠ (x.1 + 1, 0) := fun e => hxn (by rw [e]; rfl)
  have := hy hx hz hne
  rcases this.2 with e | e
  · exact hxn e
  · exact succ_ne3 x.1 e

theorem rung_max : Maximal prism.IsClique rung := by
  refine ⟨fun x hx y hy hxy => ⟨hxy, Or.inr (hx.trans hy.symm)⟩, fun y hy hsub x hx => ?_⟩
  by_contra hxn
  have hz : ((0, x.2 + 1) : Fin 3 × Fin 2) ∈ y := hsub (show (0 : Fin 3) = 0 from rfl)
  have hne : x ≠ (0, x.2 + 1) := fun e => hxn (by rw [e]; rfl)
  have := hy hx hz hne
  rcases this.2 with e | e
  · exact succ_ne2 x.2 e
  · exact hxn e

theorem card_ne : Fintype.card layer ≠ Fintype.card rung := by decide

end OMA.X_mo_459413

open OMA.X_mo_459413 in
theorem OMA.solution : type_of% @OMA.S_mo_459413.main := by
  refine ⟨fun V G => ⟨part1 G, part2 G⟩, prism, deg, fun v w => ⟨shIso _, sh_hit v w⟩, ?_⟩
  intro h
  have := h layer rung layer_max rung_max
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_inj] at this
  exact card_ne this
