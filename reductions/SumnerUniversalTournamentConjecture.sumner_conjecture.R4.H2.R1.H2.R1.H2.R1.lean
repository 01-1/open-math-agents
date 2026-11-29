import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
Reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2.R1.H2.R1.H2.R1: class-aware
induction for unbalanced tournaments. Credit: @Stefano299. `leaf_nbr_not_leaf` is copied from
R4.H2.R1.H2.R1; `embeds_induced_forest_of_ih` and `embeds_rev` come from R4.

R4.H2.R1.H2.R1.H2 is the open core of Sumner's conjecture with the induction hypothesis, for
tournaments with every out-degree at most `n + 1` and one below `n - 4`, where neither the vertex split nor the leaf matching of
R4.H2.R1.H2.R1 applies.

**Class-aware induction (proved here, `ca_embed`, `ca_embed_dual`).** Let the tree have `k` leaves,
`k⁻` of them in-leaves, and let `Lo` be the set of tournament vertices of in-degree at least `n - 1`.
If `|Lo| ≥ 2(n - k) - 2` and every out-degree is at least `n - 1 - k⁻`, the tree embeds. Proof:
delete the leaves and embed the rest, on `n - k` vertices, inside `Lo` by the induction hypothesis.
Every parent then has at least `(n - 1) - (n - k - 1) = k` free in-neighbours, so a set of leaves
with an in-leaf passes Hall's condition. A set of out-leaves has at most `k - k⁻` elements, and
every parent has at least `(n - 1 - k⁻) - (n - k - 1) = k - k⁻` free out-neighbours. The dual
(vertices of out-degree at least `n - 1`, in-degrees at least `n - 1 - k⁺`) follows by reversal.

**Coverage (brute force, not part of the proof).** With the vertex split and the leaf matching
of R4.H2.R1.H2.R1, this covers every unbalanced core orientation at `n ≤ 12`, including the
family with degree set {8, 9, 19} at `n = 12`.

**H1**: the same with neither class-aware embedding applicable and at least 7 leaves.
**H2**: the same with at most 6 leaves (so `n ≤ 14`).
The near-regular hypothesis of the core is implied by the unbalanced degree condition and is
dropped; the heart-4 condition stays dropped.
-/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4

def H1 : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
  (∀ m, 2 ≤ m → m < n →
  ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
  Fintype.card W = m → IsOrientedTree D →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
  Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
  ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
  Fintype.card W = n → IsOrientedTree D →
  ∀ L : Finset W, (∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1) →
  4 < L.card → n + 4 ≤ 3 * L.card → 5 ≤ n - L.card → 7 ≤ L.card →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
  Fintype.card V = 2 * n - 2 → G.IsTournament →
  (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
  (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
  (¬ ∃ t : W, ∃ v : V, ∃ ρ : W → ℤ, (∀ w, ρ w = 0 ↔ w = t) ∧
  (∀ x y, D.Adj x y → (x = t → 0 < ρ y) ∧ (y = t → ρ x < 0) ∧ (x ≠ t → y ≠ t → ρ x = ρ y)) ∧
  ∀ i : ℤ, (0 < i → #{w | 0 < ρ w ∧ ρ w < i} + 2 * #{w | ρ w = i} ≤ #{u | G.Adj v u} + 2 ∧
  #{w | 0 < ρ w ∧ ρ w ≤ i} ≤ #{u | G.Adj v u}) ∧
  (i < 0 → #{w | i < ρ w ∧ ρ w < 0} + 2 * #{w | ρ w = i} ≤ #{u | G.Adj u v} + 2 ∧
  #{w | i ≤ ρ w ∧ ρ w < 0} ≤ #{u | G.Adj u v})) →
  (¬ ∃ q : W, ∃ ap am : ℕ,
  (∀ x : V, n ≤ #{u | G.Adj x u} + 1 + ap ∧ n ≤ #{u | G.Adj u x} + 1 + am) ∧ ap ≤ L.card ∧
  am ≤ L.card ∧ ((am ≤ #{l ∈ L | D.Adj q l} ∧ ap ≤ #{l ∈ L | D.Adj q l} + #{l ∈ L | ∃ z, D.Adj l z}) ∨
  (ap ≤ #{l ∈ L | D.Adj l q} ∧ am ≤ #{l ∈ L | D.Adj l q} + #{l ∈ L | ∃ z, D.Adj z l}))) →
  (2 * (n - L.card) ≤ #{v | n ≤ #{u | G.Adj u v} + 1} + 2 →
    ∃ x : V, #{u | G.Adj x u} + 1 + #{l ∈ L | ∃ z, D.Adj l z} < n) →
  (2 * (n - L.card) ≤ #{v | n ≤ #{u | G.Adj v u} + 1} + 2 →
    ∃ x : V, #{u | G.Adj u x} + 1 + #{l ∈ L | ∃ z, D.Adj z l} < n) →
  (∀ x : V, #{u | G.Adj x u} ≤ n + 1) → (∃ x : V, #{u | G.Adj x u} + 4 < n) →
  Embeds D G

def H2 : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
  (∀ m, 2 ≤ m → m < n →
  ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
  Fintype.card W = m → IsOrientedTree D →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
  Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
  ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
  Fintype.card W = n → IsOrientedTree D →
  ∀ L : Finset W, (∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1) →
  4 < L.card → n + 4 ≤ 3 * L.card → 5 ≤ n - L.card → L.card ≤ 6 →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
  Fintype.card V = 2 * n - 2 → G.IsTournament →
  (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
  (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
  (¬ ∃ t : W, ∃ v : V, ∃ ρ : W → ℤ, (∀ w, ρ w = 0 ↔ w = t) ∧
  (∀ x y, D.Adj x y → (x = t → 0 < ρ y) ∧ (y = t → ρ x < 0) ∧ (x ≠ t → y ≠ t → ρ x = ρ y)) ∧
  ∀ i : ℤ, (0 < i → #{w | 0 < ρ w ∧ ρ w < i} + 2 * #{w | ρ w = i} ≤ #{u | G.Adj v u} + 2 ∧
  #{w | 0 < ρ w ∧ ρ w ≤ i} ≤ #{u | G.Adj v u}) ∧
  (i < 0 → #{w | i < ρ w ∧ ρ w < 0} + 2 * #{w | ρ w = i} ≤ #{u | G.Adj u v} + 2 ∧
  #{w | i ≤ ρ w ∧ ρ w < 0} ≤ #{u | G.Adj u v})) →
  (¬ ∃ q : W, ∃ ap am : ℕ,
  (∀ x : V, n ≤ #{u | G.Adj x u} + 1 + ap ∧ n ≤ #{u | G.Adj u x} + 1 + am) ∧ ap ≤ L.card ∧
  am ≤ L.card ∧ ((am ≤ #{l ∈ L | D.Adj q l} ∧ ap ≤ #{l ∈ L | D.Adj q l} + #{l ∈ L | ∃ z, D.Adj l z}) ∨
  (ap ≤ #{l ∈ L | D.Adj l q} ∧ am ≤ #{l ∈ L | D.Adj l q} + #{l ∈ L | ∃ z, D.Adj z l}))) →
  (2 * (n - L.card) ≤ #{v | n ≤ #{u | G.Adj u v} + 1} + 2 →
    ∃ x : V, #{u | G.Adj x u} + 1 + #{l ∈ L | ∃ z, D.Adj l z} < n) →
  (2 * (n - L.card) ≤ #{v | n ≤ #{u | G.Adj v u} + 1} + 2 →
    ∃ x : V, #{u | G.Adj u x} + 1 + #{l ∈ L | ∃ z, D.Adj z l} < n) →
  (∀ x : V, #{u | G.Adj x u} ≤ n + 1) → (∃ x : V, #{u | G.Adj x u} + 4 < n) →
  Embeds D G

lemma leaf_nbr_not_leaf {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hD : IsOrientedTree D) (hn : 3 ≤ Fintype.card W) (l p : W)
    (hl : #{z | D.Adj l z ∨ D.Adj z l} = 1) (hlp : D.Adj l p ∨ D.Adj p l) :
    #{z | D.Adj p z ∨ D.Adj z p} ≠ 1 := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  intro hp
  have hTadj : ∀ u v, T.Adj u v → (D.Adj u v ∨ D.Adj v u) := by
    intro u v h
    by_cases h' : D.Adj u v
    · exact Or.inl h'
    · exact Or.inr (not_not.mp ((hO.2 u v h).not.mp h'))
  have huniq : ∀ a b, #{z | D.Adj a z ∨ D.Adj z a} = 1 → (D.Adj a b ∨ D.Adj b a) →
      ∀ z, (D.Adj a z ∨ D.Adj z a) → z = b := by
    intro a b ha hab z hz
    obtain ⟨c, hc⟩ := card_eq_one.mp ha
    have h1 : z ∈ ({c} : Finset W) := hc ▸ mem_filter.mpr ⟨mem_univ _, hz⟩
    have h2 : b ∈ ({c} : Finset W) := hc ▸ mem_filter.mpr ⟨mem_univ _, hab⟩
    rw [mem_singleton] at h1 h2; rw [h1, h2]
  have hclosed : ∀ u v (w : T.Walk u v), (u = l ∨ u = p) → (v = l ∨ v = p) := by
    intro u v w
    induction w with
    | nil => exact id
    | @cons a b c h w ih =>
      intro hu; apply ih
      rcases hu with rfl | rfl
      · exact Or.inr (huniq a p hl hlp b (hTadj _ _ h))
      · exact Or.inl (huniq a l hp hlp.symm b (hTadj _ _ h))
  have hne : ((univ : Finset W) \ {l, p}).Nonempty := by
    rw [← card_pos]
    have := card_le_two (a := l) (b := p)
    have h3 := le_card_sdiff ({l, p} : Finset W) (univ : Finset W)
    rw [card_univ] at h3
    omega
  obtain ⟨w, hw⟩ := hne
  obtain ⟨wk⟩ := hT.connected.preconnected l w
  have := hclosed l w wk (Or.inl rfl)
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and] at hw
  exact hw this


theorem ca_embed {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (L : Finset W) (hL : ∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1)
    (hk1 : 1 ≤ L.card) (hk2 : L.card + 2 ≤ n)
    (hLo : 2 * (n - L.card) ≤ #{v | n ≤ #{u | G.Adj u v} + 1} + 2)
    (hdel : ∀ x : V, n ≤ #{u | G.Adj x u} + 1 + #{l ∈ L | ∃ z, D.Adj l z}) :
    Embeds D G := by
  classical
  have hleaf : ∀ l ∈ L, ∃ p, (D.Adj l p ∨ D.Adj p l) ∧ p ∉ L ∧
      ∀ z, (D.Adj l z ∨ D.Adj z l) → z = p := by
    intro l hl
    have hl' := (hL l).mp hl
    obtain ⟨a, ha⟩ := card_eq_one.mp hl'
    have hamem : a ∈ ({z | D.Adj l z ∨ D.Adj z l} : Finset W) := by rw [ha]; exact mem_singleton_self a
    have hadj : D.Adj l a ∨ D.Adj a l := (mem_filter.mp hamem).2
    refine ⟨a, hadj, fun haL => leaf_nbr_not_leaf D hD (by omega) l a hl' hadj ((hL a).mp haL), ?_⟩
    intro z hz
    have : z ∈ ({z | D.Adj l z ∨ D.Adj z l} : Finset W) := mem_filter.mpr ⟨mem_univ _, hz⟩
    rw [ha, mem_singleton] at this; exact this
  choose! par hpar using hleaf
  obtain ⟨T, hT, hO⟩ := id hD
  have hnotboth : ∀ u v, D.Adj u v → ¬ D.Adj v u := fun u v h => (hO.2 u v (hO.1 u v h)).mp h
  obtain ⟨A, hAdef⟩ : ∃ A : Finset W, A = Lᶜ := ⟨_, rfl⟩
  have hmemA : ∀ w, w ∈ A ↔ w ∉ L := by intro w; rw [hAdef, mem_compl]
  have hAL : A.card + L.card = n := by
    rw [hAdef, card_compl, hW]; have := card_le_univ L; rw [hW] at this; omega
  obtain ⟨Lo, hLodef⟩ : ∃ Lo : Finset V, Lo = ({v | n ≤ #{u | G.Adj u v} + 1} : Finset V) := ⟨_, rfl⟩
  have hmemLo : ∀ v ∈ Lo, n ≤ #{u | G.Adj u v} + 1 := by
    intro v hv; rw [hLodef, mem_filter] at hv; exact hv.2
  rw [← hLodef] at hLo
  obtain ⟨f0, hf0⟩ := embeds_induced_forest_of_ih ih hD (A := A) (by omega) (by omega) hG
    (U := Lo) (by omega) (by omega)
  let f : A → V := fun a => (f0 a).1
  have hfinj : Function.Injective f := fun a b h => hf0 (Subtype.ext h)
  have hfLo : ∀ a, f a ∈ Lo := fun a => (f0 a).2
  have fadj : ∀ a b : A, D.Adj a.1 b.1 → G.Adj (f a) (f b) := fun a b h => f0.map_adj' h
  obtain ⟨P, hPdef⟩ : ∃ P : Finset V, P = univ.filter (fun y => ∀ a : A, f a ≠ y) := ⟨_, rfl⟩
  obtain ⟨Im, hImdef⟩ : ∃ Im : Finset V, Im = univ.image (fun a : A => f a) := ⟨_, rfl⟩
  have hImc : Im.card = A.card := by
    rw [hImdef, card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]
  have hmemIm : ∀ a : A, f a ∈ Im := fun a => by rw [hImdef]; exact mem_image.mpr ⟨a, mem_univ _, rfl⟩
  have hmemP : ∀ y, y ∈ P ↔ ∀ a : A, f a ≠ y := by intro y; rw [hPdef]; simp
  have hcover_out : ∀ a : A, ({y | G.Adj (f a) y} : Finset V) ⊆
      P.filter (fun y => G.Adj (f a) y) ∪ Im.erase (f a) := by
    intro a y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    by_cases hP : ∀ b : A, f b ≠ y
    · exact mem_union_left _ (mem_filter.mpr ⟨(hmemP y).mpr hP, hy⟩)
    · push Not at hP; obtain ⟨b, hb'⟩ := hP
      refine mem_union_right _ (mem_erase.mpr ⟨?_, ?_⟩)
      · intro e; rw [e] at hy; exact hG.1 _ hy
      · rw [← hb']; exact hmemIm b
  have hcover_in : ∀ a : A, ({y | G.Adj y (f a)} : Finset V) ⊆
      P.filter (fun y => G.Adj y (f a)) ∪ Im.erase (f a) := by
    intro a y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    by_cases hP : ∀ b : A, f b ≠ y
    · exact mem_union_left _ (mem_filter.mpr ⟨(hmemP y).mpr hP, hy⟩)
    · push Not at hP; obtain ⟨b, hb'⟩ := hP
      refine mem_union_right _ (mem_erase.mpr ⟨?_, ?_⟩)
      · intro e; rw [e] at hy; exact hG.1 _ hy
      · rw [← hb']; exact hmemIm b
  have hbound_out : ∀ a : A, #{y | G.Adj (f a) y} ≤ (P.filter (fun y => G.Adj (f a) y)).card + (A.card - 1) := by
    intro a
    have h1 := card_le_card (hcover_out a)
    have h2 := card_union_le (P.filter (fun y => G.Adj (f a) y)) (Im.erase (f a))
    rw [card_erase_of_mem (hmemIm a), hImc] at h2
    omega
  have hbound_in : ∀ a : A, #{y | G.Adj y (f a)} ≤ (P.filter (fun y => G.Adj y (f a))).card + (A.card - 1) := by
    intro a
    have h1 := card_le_card (hcover_in a)
    have h2 := card_union_le (P.filter (fun y => G.Adj y (f a))) (Im.erase (f a))
    rw [card_erase_of_mem (hmemIm a), hImc] at h2
    omega
  have hsplitk : #{l ∈ L | ∃ z, D.Adj z l} + #{l ∈ L | ∃ z, D.Adj l z} = L.card := by
    have e := card_filter_add_card_filter_not (s := L) (fun l => ∃ z, D.Adj z l)
    have : L.filter (fun l => ¬ ∃ z, D.Adj z l) = L.filter (fun l => ∃ z, D.Adj l z) := by
      apply filter_congr; intro l hl
      constructor
      · intro h
        rcases (hpar l hl).1 with h1 | h1
        · exact ⟨_, h1⟩
        · exact absurd ⟨_, h1⟩ h
      · rintro ⟨z, hz⟩ ⟨z', hz'⟩
        have e1 := (hpar l hl).2.2 z (Or.inl hz)
        have e2 := (hpar l hl).2.2 z' (Or.inr hz')
        rw [e1] at hz; rw [e2] at hz'
        exact hnotboth _ _ hz hz'
    rw [this] at e; exact e
  have hparA : ∀ l : L, par l.1 ∈ A := fun l => (hmemA _).mpr (hpar l.1 l.2).2.1
  let pa : L → A := fun l => ⟨par l.1, hparA l⟩
  let t : L → Finset V := fun l => if D.Adj (par l.1) l.1 then P.filter (fun y => G.Adj (f (pa l)) y)
    else P.filter (fun y => G.Adj y (f (pa l)))
  have hcardsub : ∀ (s : Finset L) (p : W → Prop) [DecidablePred p], (∀ l ∈ s, p l.1) →
      s.card ≤ (L.filter p).card := by
    intro s p _ hp
    have := card_le_card (show s.map (Function.Embedding.subtype _) ⊆ L.filter p from by
      intro w hw
      obtain ⟨l, hl, rfl⟩ := mem_map.mp hw
      exact mem_filter.mpr ⟨l.2, hp l hl⟩)
    rwa [card_map] at this
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
    · simp
    have hsL : s.card ≤ L.card := by have := card_le_univ s; rwa [Fintype.card_coe] at this
    by_cases hin : ∃ l ∈ s, ¬ D.Adj (par l.1) l.1
    · obtain ⟨l1, hl1, hlo⟩ := hin
      have h1 := card_le_card (subset_biUnion_of_mem t hl1)
      have ht : t l1 = P.filter (fun y => G.Adj y (f (pa l1))) := if_neg hlo
      rw [ht] at h1
      have h2 := hbound_in (pa l1)
      have h3 := hmemLo _ (hfLo (pa l1))
      omega
    · push Not at hin
      have hs : s.card ≤ #{l ∈ L | ∃ z, D.Adj z l} := hcardsub s _ (fun l hl => ⟨_, hin l hl⟩)
      have h1 := card_le_card (subset_biUnion_of_mem t hl)
      have ht : t l = P.filter (fun y => G.Adj (f (pa l)) y) := if_pos (hin l hl)
      rw [ht] at h1
      have h2 := hbound_out (pa l)
      have h3 := hdel (f (pa l))
      omega)
  have hgP : ∀ l, g l ∈ P := by
    intro l; have := hg_mem l
    by_cases ho : D.Adj (par l.1) l.1
    · have ht : t l = P.filter (fun y => G.Adj (f (pa l)) y) := if_pos ho
      rw [ht] at this; exact (mem_filter.mp this).1
    · have ht : t l = P.filter (fun y => G.Adj y (f (pa l))) := if_neg ho
      rw [ht] at this; exact (mem_filter.mp this).1
  have hgadj : ∀ l : L, (D.Adj (par l.1) l.1 → G.Adj (f (pa l)) (g l)) ∧
      (¬ D.Adj (par l.1) l.1 → G.Adj (g l) (f (pa l))) := by
    intro l
    have := hg_mem l
    by_cases ho : D.Adj (par l.1) l.1
    · have ht : t l = P.filter (fun y => G.Adj (f (pa l)) y) := if_pos ho
      rw [ht] at this
      exact ⟨fun _ => (mem_filter.mp this).2, fun h => absurd ho h⟩
    · have ht : t l = P.filter (fun y => G.Adj y (f (pa l))) := if_neg ho
      rw [ht] at this
      exact ⟨fun h => absurd h ho, fun _ => (mem_filter.mp this).2⟩
  let F : W → V := fun w => if hw : w ∈ L then g ⟨w, hw⟩ else f ⟨w, (hmemA w).mpr hw⟩
  refine ⟨⟨F, fun {u v} huv => ?_⟩, fun u v huv => ?_⟩
  · by_cases hu : u ∈ L
    · have hv : v = par u := (hpar u hu).2.2 v (Or.inl huv)
      have hvL : v ∉ L := hv ▸ (hpar u hu).2.1
      have hno : ¬ D.Adj (par u) u := by rw [← hv]; exact hnotboth u v huv
      have hpa : (⟨v, (hmemA v).mpr hvL⟩ : A) = pa ⟨u, hu⟩ := Subtype.ext hv
      simp only [F, hu, hvL, dif_pos, dif_neg, not_false_eq_true]
      rw [hpa]
      exact (hgadj ⟨u, hu⟩).2 hno
    · by_cases hv : v ∈ L
      · have hu' : u = par v := (hpar v hv).2.2 u (Or.inr huv)
        have hyes : D.Adj (par v) v := by rw [← hu']; exact huv
        have hpa : (⟨u, (hmemA u).mpr hu⟩ : A) = pa ⟨v, hv⟩ := Subtype.ext hu'
        simp only [F, hu, hv, dif_pos, dif_neg, not_false_eq_true]
        rw [hpa]
        exact (hgadj ⟨v, hv⟩).1 hyes
      · simp only [F, hu, hv, dif_neg, not_false_eq_true]
        exact fadj ⟨u, (hmemA u).mpr hu⟩ ⟨v, (hmemA v).mpr hv⟩ huv
  · change F u = F v at huv
    by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
    · simp only [F, hu, hv, dif_pos] at huv
      exact congrArg Subtype.val (hg_inj huv)
    · exfalso; simp only [F, hu, hv, dif_pos, dif_neg, not_false_eq_true] at huv
      exact (hmemP _).mp (hgP ⟨u, hu⟩) ⟨v, (hmemA v).mpr hv⟩ huv.symm
    · exfalso; simp only [F, hu, hv, dif_pos, dif_neg, not_false_eq_true] at huv
      exact (hmemP _).mp (hgP ⟨v, hv⟩) ⟨u, (hmemA u).mpr hu⟩ huv
    · simp only [F, hu, hv, dif_neg, not_false_eq_true] at huv
      exact congrArg Subtype.val (hfinj huv)

theorem ca_embed_dual {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (L : Finset W) (hL : ∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1)
    (hk1 : 1 ≤ L.card) (hk2 : L.card + 2 ≤ n)
    (hHi : 2 * (n - L.card) ≤ #{v | n ≤ #{u | G.Adj v u} + 1} + 2)
    (hdel : ∀ x : V, n ≤ #{u | G.Adj u x} + 1 + #{l ∈ L | ∃ z, D.Adj z l}) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := id hD
  let D' : Digraph W := ⟨fun u v => D.Adj v u⟩
  let G' : Digraph V := ⟨fun u v => G.Adj v u⟩
  letI : DecidableRel D'.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
  letI : DecidableRel G'.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
  have hD' : IsOrientedTree D' :=
    ⟨T, hT, fun u v h => (hO.1 v u h).symm, fun u v h => hO.2 v u h.symm⟩
  have hG' : G'.IsTournament := ⟨fun v => hG.1 v, fun u v huv => hG.2 v u (Ne.symm huv)⟩
  refine embeds_rev (ca_embed ih D' hW hD' G' hV hG' L (fun w => ?_) hk1 hk2 hHi hdel)
  rw [hL w]
  have : (univ.filter fun z => D'.Adj w z ∨ D'.Adj z w) = univ.filter fun z => D.Adj w z ∨ D.Adj z w :=
    filter_congr (fun z _ => or_comm)
  rw [this]

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1.H2 := by
  intro hH1 hH2 n hn ih W _ _ D _ hW hD hk hk3 hint V _ _ G _ hV hG h2S _ hns hres hhi hlo
  classical
  obtain ⟨L0, hL0⟩ : ∃ L0 : Finset W, L0 = ({w | #{z | D.Adj w z ∨ D.Adj z w} = 1} : Finset W) :=
    ⟨_, rfl⟩
  have hmem0 : ∀ w, w ∈ L0 ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1 := by intro w; rw [hL0]; simp
  have hlh := hres L0 hmem0
  rw [← hL0] at hk hk3 hint
  by_cases hc1 : 2 * (n - L0.card) ≤ #{v | n ≤ #{u | G.Adj u v} + 1} + 2 ∧
      ∀ x : V, n ≤ #{u | G.Adj x u} + 1 + #{l ∈ L0 | ∃ z, D.Adj l z}
  · exact ca_embed ih D hW hD G hV hG L0 hmem0 (by omega) (by omega) hc1.1 hc1.2
  by_cases hc2 : 2 * (n - L0.card) ≤ #{v | n ≤ #{u | G.Adj v u} + 1} + 2 ∧
      ∀ x : V, n ≤ #{u | G.Adj u x} + 1 + #{l ∈ L0 | ∃ z, D.Adj z l}
  · exact ca_embed_dual ih D hW hD G hV hG L0 hmem0 (by omega) (by omega) hc2.1 hc2.2
  have e1 : 2 * (n - L0.card) ≤ #{v | n ≤ #{u | G.Adj u v} + 1} + 2 →
      ∃ x : V, #{u | G.Adj x u} + 1 + #{l ∈ L0 | ∃ z, D.Adj l z} < n := by
    intro h; by_contra hne; push Not at hne; exact hc1 ⟨h, hne⟩
  have e2 : 2 * (n - L0.card) ≤ #{v | n ≤ #{u | G.Adj v u} + 1} + 2 →
      ∃ x : V, #{u | G.Adj u x} + 1 + #{l ∈ L0 | ∃ z, D.Adj z l} < n := by
    intro h; by_contra hne; push Not at hne; exact hc2 ⟨h, hne⟩
  by_cases h7 : 7 ≤ L0.card
  · exact hH1 n hn ih D hW hD L0 hmem0 hk hk3 hint h7 G hV hG h2S hns hlh e1 e2 hhi hlo
  · exact hH2 n hn ih D hW hD L0 hmem0 hk hk3 hint (by omega) G hV hG h2S hns hlh e1 e2 hhi hlo

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H2_R1
