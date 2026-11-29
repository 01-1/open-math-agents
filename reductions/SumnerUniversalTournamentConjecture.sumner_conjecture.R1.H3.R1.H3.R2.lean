import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1

/-!
Reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3.R2 of step
SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3.
Credit: @Stefano299

Directed-path hearts. Call an oriented tree a *path-heart tree* if it has a directed path
`u 0 → u 1 → ⋯ → u h` such that every vertex off the path lies in `A` (in-degree one) or in `B`
(out-degree one), with no arc between `A` and `B` (so `A` hangs off the path as out-branchings and
`B` feeds into it as in-branchings), and every path vertex has a neighbour off the path.
This is the Heart condition of R1 / R1.H3.R1 with a heart of *any* size, provided the heart is a
directed path.

Proved here, unconditionally (`path_heart_branch : H1`, theorem `embeds_path_heart`): every
path-heart tree on `n` vertices embeds in every tournament on `2n - 2` vertices. Proof: put the
path on consecutive vertices of a median order (consecutive vertices of a median order are joined
forward), embed the out-forest `path ∪ A` greedily to the right and the in-forest `path ∪ B`
greedily to the left (`greedy_right_interval` / `greedy_left_interval` of R1). The two intervals
fit in `2n - 2` vertices because sinks(path ∪ A) + sources(path ∪ B) ≤ n: a path vertex cannot be
both, since it has a neighbour off the path.

This covers trees of the open core R1.H3.R1.H3 (heart order ≥ 5), e.g. n = 10, k = 5: the
directed path u0 → u1 → u2 → u3 → u4 with u0 → l0, l1 → u1, u2 → l2, l3 → u3, l4 → u4 has no heart
of order ≤ 4 (checked by brute force) but is a path-heart tree.

Remaining step: H2 = R1.H3.R1.H3 restricted to trees that are not path-heart trees.
-/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R2

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1

def H1 : Prop :=
  ∀ (n : ℕ) {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
    Fintype.card W = n → IsOrientedTree D →
    (∃ h : ℕ, ∃ u : Fin (h + 1) → W, Function.Injective u ∧
      (∀ i : Fin h, D.Adj (u i.castSucc) (u i.succ)) ∧
      ∃ A : Finset W, (∀ i, u i ∉ A) ∧
        (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
        (∀ y : W, (∀ i, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
        (∀ x ∈ A, ∀ y : W, (∀ i, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x) ∧
        (∀ i, ∃ z : W, (∀ j, z ≠ u j) ∧ (D.Adj (u i) z ∨ D.Adj z (u i)))) →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
      Fintype.card V = 2 * n - 2 → G.IsTournament → Embeds D G

def H2 : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ (∃ h : ℕ, ∃ u : Fin (h + 1) → W, Function.Injective u ∧
        (∀ i : Fin h, D.Adj (u i.castSucc) (u i.succ)) ∧
        ∃ A : Finset W, (∀ i, u i ∉ A) ∧
          (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
          (∀ y : W, (∀ i, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
          (∀ x ∈ A, ∀ y : W, (∀ i, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x) ∧
          (∀ i, ∃ z : W, (∀ j, z ≠ u j) ∧ (D.Adj (u i) z ∨ D.Adj z (u i))))) →
      (¬ ∃ (u : Fin 4 → W), Function.Injective u ∧
        (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
        ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
          (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
          (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
          (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)) →
      4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        Embeds D G

lemma induce_reach_path {W : Type*} {T : SimpleGraph W} {S : Finset W}
    {h : ℕ} (u : Fin (h + 1) → W) (huS : ∀ i, u i ∈ S)
    (hadj : ∀ i : Fin h, T.Adj (u i.castSucc) (u i.succ)) :
    ∀ i : Fin (h + 1), (T.induce (S : Set W)).Reachable ⟨u 0, huS 0⟩ ⟨u i, huS i⟩ := by
  intro i
  induction i using Fin.induction with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ j ih =>
    refine ih.trans (SimpleGraph.Adj.reachable ?_)
    simpa using hadj j

lemma indeg_eq_one_of_lb {X : Type*} [Fintype X] [DecidableEq X] {T : SimpleGraph X}
    [DecidableRel T.Adj] (hT : T.IsTree) {D : Digraph X} [DecidableRel D.Adj]
    (hO : D.IsOrientation T) (r : X)
    (hlb : ∀ x, x ≠ r → 1 ≤ (Finset.univ.filter (fun z : X => D.Adj z x)).card) :
    ∀ x, x ≠ r → (Finset.univ.filter (fun z : X => D.Adj z x)).card = 1 := by
  intro x hx
  have hsum := sum_indeg_eq_card_sub_one hT hO
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at hsum
  have hle : ∑ y ∈ Finset.univ.erase r, (1 : ℕ) ≤
      ∑ y ∈ Finset.univ.erase r, (Finset.univ.filter (fun z : X => D.Adj z y)).card :=
    Finset.sum_le_sum (fun y hy => hlb y (Finset.ne_of_mem_erase hy))
  have hcard : ∑ y ∈ Finset.univ.erase r, (1 : ℕ) = Fintype.card X - 1 := by
    simp [Finset.card_erase_of_mem]
  have heq : ∑ y ∈ Finset.univ.erase r, (1 : ℕ) =
      ∑ y ∈ Finset.univ.erase r, (Finset.univ.filter (fun z : X => D.Adj z y)).card := by
    omega
  have := (Finset.sum_eq_sum_iff_of_le (fun y hy => hlb y (Finset.ne_of_mem_erase hy))).mp heq x
    (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)
  omega

/-- **Directed-path hearts.** Let `u 0 → u 1 → ⋯ → u h` be a directed path in an oriented tree `D`
such that every vertex off the path lies either in `A` (in-degree one) or in `B` (out-degree one),
with no arc between `A` and `B`, and every path vertex has a neighbour off the path. Then `D`
embeds in every tournament on `2n - 2` vertices: put the path on consecutive vertices of a median
order, grow the out-forest `path ∪ A` greedily to the right and the in-forest `path ∪ B` greedily
to the left. -/
theorem embeds_path_heart {n : ℕ}
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (h : ℕ) (u : Fin (h + 1) → W) (hu_inj : Function.Injective u)
    (hpath : ∀ i : Fin h, D.Adj (u i.castSucc) (u i.succ))
    (A : Finset W) (huA : ∀ i, u i ∉ A)
    (hAin : ∀ x ∈ A, (Finset.univ.filter (fun z : W => D.Adj z x)).card = 1)
    (hBout : ∀ y : W, (∀ i, y ≠ u i) → y ∉ A →
      (Finset.univ.filter (fun z : W => D.Adj y z)).card = 1)
    (hnocross : ∀ x ∈ A, ∀ y : W, (∀ i, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)
    (hoff : ∀ i, ∃ z : W, (∀ j, z ≠ u j) ∧ (D.Adj (u i) z ∨ D.Adj z (u i))) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  obtain ⟨σ, hR, hL⟩ := exists_median_order G hG
  let U : Finset W := Finset.univ.image u
  have hmemU : ∀ w, w ∈ U ↔ ∃ i, u i = w := by intro w; simp [U]
  have huU : ∀ i, u i ∈ U := fun i => Finset.mem_image_of_mem u (Finset.mem_univ i)
  let Splus : Finset W := U ∪ A
  let Sminus : Finset W := Aᶜ
  have hu_plus : ∀ i, u i ∈ Splus := fun i => Finset.mem_union_left _ (huU i)
  have hu_minus : ∀ i, u i ∈ Sminus := fun i => Finset.mem_compl.mpr (huA i)
  have hnotU : ∀ w, w ∉ U → ∀ i, w ≠ u i := fun w hw i hi => hw (hi ▸ huU i)
  have hnotSplus : ∀ y, y ∉ Splus → (∀ i, y ≠ u i) ∧ y ∉ A := by
    intro y hy
    exact ⟨fun i hi => hy (hi ▸ hu_plus i), fun hA => hy (Finset.mem_union_right _ hA)⟩
  have hT_nocross : ∀ x ∈ A, ∀ y ∉ Splus, ¬ T.Adj x y := by
    intro x hx y hy hTxy
    obtain ⟨hyu, hyA⟩ := hnotSplus y hy
    rcases adj_or_rev_of_isOrientation hO hTxy with h1 | h1
    · exact (hnocross x hx y hyu hyA).1 h1
    · exact (hnocross x hx y hyu hyA).2 h1
  have hTpath : ∀ i : Fin h, T.Adj (u i.castSucc) (u i.succ) := fun i => hO.1 _ _ (hpath i)
  have hT_plus : (T.induce (Splus : Set W)).IsTree := by
    refine isTree_induce_of_connected_gate hT (H := U) (S := Splus) Finset.subset_union_left
      (r := u 0) (huU 0) ?_ ?_
    · intro w hw
      obtain ⟨i, rfl⟩ := (hmemU w).mp hw
      exact induce_reach_path u hu_plus hTpath i
    · intro x hx hxU y hy
      have hxA : x ∈ A := by
        rcases Finset.mem_union.mp hx with h1 | h1
        · exact absurd h1 hxU
        · exact h1
      exact hT_nocross x hxA y hy
  have hUsub : U ⊆ Sminus := by
    intro w hw
    obtain ⟨i, rfl⟩ := (hmemU w).mp hw
    exact hu_minus i
  have hT_minus : (T.induce (Sminus : Set W)).IsTree := by
    refine isTree_induce_of_connected_gate hT (H := U) (S := Sminus) hUsub
      (r := u 0) (huU 0) ?_ ?_
    · intro w hw
      obtain ⟨i, rfl⟩ := (hmemU w).mp hw
      exact induce_reach_path u hu_minus hTpath i
    · intro x hx hxU y hy hTxy
      have hyA : y ∈ A := by simpa [Sminus] using hy
      have hxA : x ∉ A := Finset.mem_compl.mp hx
      rcases adj_or_rev_of_isOrientation hO hTxy with h1 | h1
      · exact (hnocross y hyA x (hnotU x hxU) hxA).2 h1
      · exact (hnocross y hyA x (hnotU x hxU) hxA).1 h1
  let Dplus : Digraph Splus := ⟨fun x y => D.Adj x.1 y.1⟩
  let Drev : Digraph Sminus := ⟨fun x y => D.Adj y.1 x.1⟩
  have hO_plus : Dplus.IsOrientation (T.induce (Splus : Set W)) :=
    ⟨fun x y h => hO.1 x.1 y.1 h, fun x y h => hO.2 x.1 y.1 h⟩
  have hO_rev : Drev.IsOrientation (T.induce (Sminus : Set W)) :=
    ⟨fun x y h => (hO.1 y.1 x.1 h).symm, fun x y h => hO.2 y.1 x.1 h.symm⟩
  have hin_plus : ∀ x : Splus, x ≠ ⟨u 0, hu_plus 0⟩ →
      (Finset.univ.filter (fun z : Splus => Dplus.Adj z x)).card = 1 := by
    refine indeg_eq_one_of_lb hT_plus hO_plus _ ?_
    intro x hx
    rcases Finset.mem_union.mp x.2 with hxU | hxA
    · obtain ⟨i, hi⟩ := (hmemU x.1).mp hxU
      have hi0 : i ≠ 0 := by
        rintro rfl
        exact hx (Subtype.ext hi.symm)
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
      exact Finset.one_le_card.mpr ⟨⟨u j.castSucc, hu_plus _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          show D.Adj (u j.castSucc) x.1
          rw [← hi]; exact hpath j⟩⟩
    · have hc := hAin x.1 hxA
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
        0 < (Finset.univ.filter (fun z : W => D.Adj z x.1)).card)
      have hDzx : D.Adj z x.1 := (Finset.mem_filter.mp hz).2
      have hzS : z ∈ Splus := by
        by_contra hznot
        exact hT_nocross x.1 hxA z hznot (hO.1 z x.1 hDzx).symm
      exact Finset.one_le_card.mpr ⟨⟨z, hzS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDzx⟩⟩
  have hin_minus : ∀ x : Sminus, x ≠ ⟨u (Fin.last h), hu_minus _⟩ →
      (Finset.univ.filter (fun z : Sminus => Drev.Adj z x)).card = 1 := by
    refine indeg_eq_one_of_lb hT_minus hO_rev _ ?_
    intro x hx
    by_cases hxU : x.1 ∈ U
    · obtain ⟨i, hi⟩ := (hmemU x.1).mp hxU
      have hil : i ≠ Fin.last h := by
        rintro rfl
        exact hx (Subtype.ext hi.symm)
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hil
      exact Finset.one_le_card.mpr ⟨⟨u j.succ, hu_minus _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          show D.Adj x.1 (u j.succ)
          rw [← hi]; exact hpath j⟩⟩
    · have hxA : x.1 ∉ A := Finset.mem_compl.mp x.2
      have hc := hBout x.1 (hnotU _ hxU) hxA
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
        0 < (Finset.univ.filter (fun z : W => D.Adj x.1 z)).card)
      have hDxz : D.Adj x.1 z := (Finset.mem_filter.mp hz).2
      have hzS : z ∈ Sminus := by
        refine Finset.mem_compl.mpr (fun hzA => ?_)
        exact (hnocross z hzA x.1 (hnotU _ hxU) hxA).2 hDxz
      exact Finset.one_le_card.mpr ⟨⟨z, hzS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDxz⟩⟩
  obtain ⟨hr_noin_p, huniq_p, hrank_p⟩ :=
    out_arborescence_rank_and_root hT_plus hO_plus _ hin_plus
  obtain ⟨hr_noin_m, huniq_m, hrank_m⟩ :=
    out_arborescence_rank_and_root hT_minus hO_rev _ hin_minus
  -- path arcs
  let isP : W → W → Prop := fun a b => ∃ i : Fin h, a = u i.castSucc ∧ b = u i.succ
  have hisP_U : ∀ a b, isP a b → b ∈ U := by
    rintro a b ⟨i, -, rfl⟩; exact huU _
  have hisP_U' : ∀ a b, isP a b → a ∈ U := by
    rintro a b ⟨i, rfl, -⟩; exact huU _
  let Dp : Digraph Splus := ⟨fun x y => D.Adj x.1 y.1 ∧ ¬ isP x.1 y.1⟩
  let Dm : Digraph Sminus := ⟨fun x y => D.Adj x.1 y.1 ∧ ¬ isP x.1 y.1⟩
  -- a path vertex has no out-arc inside Sminus except along the path
  have hout_m : ∀ (i : Fin (h + 1)) (z : W), z ∈ Sminus → D.Adj (u i) z → isP (u i) z := by
    intro i z hz hDz
    induction i using Fin.lastCases with
    | last => exact absurd hDz (hr_noin_m ⟨z, hz⟩)
    | cast k =>
      have := huniq_m ⟨u k.castSucc, hu_minus _⟩ ⟨z, hz⟩ ⟨u k.succ, hu_minus _⟩ hDz (hpath k)
      exact ⟨k, rfl, congrArg Subtype.val this⟩
  -- a path vertex has no in-arc inside Splus except along the path
  have hin_p : ∀ (i : Fin (h + 1)) (z : W), z ∈ Splus → D.Adj z (u i) → isP z (u i) := by
    intro i z hz hDz
    induction i using Fin.cases with
    | zero => exact absurd hDz (hr_noin_p ⟨z, hz⟩)
    | succ k =>
      have := huniq_p ⟨u k.succ, hu_plus _⟩ ⟨z, hz⟩ ⟨u k.castSucc, hu_plus _⟩ hDz (hpath k)
      exact ⟨k, congrArg Subtype.val this, rfl⟩
  let Kp := Finset.univ.filter (fun w : Splus => ∀ y : Splus, ¬ Dp.Adj w y)
  let Km := Finset.univ.filter (fun w : Sminus => ∀ y : Sminus, ¬ Dm.Adj y w)
  have hKsum : Kp.card + Km.card ≤ n := by
    have hdisj : Disjoint (Kp.map (Function.Embedding.subtype _))
        (Km.map (Function.Embedding.subtype _)) := by
      rw [Finset.disjoint_left]
      intro w hwp hwm
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hwp
      obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hwm
      simp only [Function.Embedding.coe_subtype] at hyx
      have hxA : x.1 ∉ A := by rw [← hyx]; exact Finset.mem_compl.mp y.2
      have hxU : x.1 ∈ U := by
        rcases Finset.mem_union.mp x.2 with h1 | h1
        · exact h1
        · exact absurd h1 hxA
      obtain ⟨i, hi⟩ := (hmemU _).mp hxU
      obtain ⟨z, hzU, hz⟩ := hoff i
      have hzU' : z ∉ U := fun hz' => by
        obtain ⟨j, rfl⟩ := (hmemU z).mp hz'
        exact hzU j rfl
      rcases hz with hz | hz
      · by_cases hzA : z ∈ A
        · have hzS : z ∈ Splus := Finset.mem_union_right _ hzA
          refine (Finset.mem_filter.mp hx).2 ⟨z, hzS⟩ ⟨?_, fun hp => hzU' (hisP_U _ _ hp)⟩
          show D.Adj x.1 z
          rw [← hi]; exact hz
        · exact hzU' (hisP_U _ _ (hout_m i z (Finset.mem_compl.mpr hzA) hz))
      · by_cases hzA : z ∈ A
        · exact hzU' (hisP_U' _ _ (hin_p i z (Finset.mem_union_right _ hzA) hz))
        · have hzS : z ∈ Sminus := Finset.mem_compl.mpr hzA
          refine (Finset.mem_filter.mp hy).2 ⟨z, hzS⟩ ⟨?_, fun hp => hzU' (hisP_U' _ _ hp)⟩
          show D.Adj z y.1
          rw [hyx, ← hi]; exact hz
    have hcu := Finset.card_union_of_disjoint hdisj
    have hle := Finset.card_le_univ (Kp.map (Function.Embedding.subtype _) ∪
      Km.map (Function.Embedding.subtype _))
    rw [hcu, Finset.card_map, Finset.card_map, hW] at hle
    exact hle
  have hKp_pos : 1 ≤ Kp.card := by
    obtain ⟨w, _, hwmax⟩ := Finset.exists_max_image (Finset.univ : Finset Splus)
      (fun x => (T.induce (Splus : Set W)).dist ⟨u 0, hu_plus 0⟩ x)
      ⟨⟨u 0, hu_plus 0⟩, Finset.mem_univ _⟩
    refine Finset.one_le_card.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => ?_⟩⟩
    have := hrank_p w y hy.1; have := hwmax y (Finset.mem_univ _); omega
  have hKm_pos : 1 ≤ Km.card := by
    obtain ⟨w, _, hwmax⟩ := Finset.exists_max_image (Finset.univ : Finset Sminus)
      (fun x => (T.induce (Sminus : Set W)).dist ⟨u (Fin.last h), hu_minus _⟩ x)
      ⟨⟨u (Fin.last h), hu_minus _⟩, Finset.mem_univ _⟩
    refine Finset.one_le_card.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => ?_⟩⟩
    have := hrank_m w y hy.1; have := hwmax y (Finset.mem_univ _); omega
  -- cardinalities
  have hUcard : U.card = h + 1 := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
  have hUA : Disjoint U A := by
    rw [Finset.disjoint_left]
    intro w hw hwA
    obtain ⟨i, rfl⟩ := (hmemU w).mp hw
    exact huA i hwA
  have hSp_card : Fintype.card Splus = h + 1 + A.card := by
    rw [Fintype.card_coe, Finset.card_union_of_disjoint hUA, hUcard]
  have hSm_card : Fintype.card Sminus + A.card = n := by
    rw [Fintype.card_coe, Finset.card_compl, ← hW]
    have := Finset.card_le_univ A
    omega
  have hSm_ge : h + 1 ≤ Fintype.card Sminus := by
    rw [Fintype.card_coe, ← hUcard]; exact Finset.card_le_card hUsub
  obtain ⟨lenL, hlenL⟩ : ∃ l : ℕ, l = Fintype.card Sminus + Km.card - 1 := ⟨_, rfl⟩
  obtain ⟨lo, hlo⟩ : ∃ l : ℕ, l = lenL - (h + 1) := ⟨_, rfl⟩
  have hlenL_ge : h + 1 ≤ lenL := by omega
  have hlenL_le : lenL ≤ Fintype.card V := by omega
  -- right embedding of the out-forest `path ∪ A`
  let roots_p : Fin (h + 1) → Splus := fun j => ⟨u j, hu_plus j⟩
  obtain ⟨fp, hfp_inj, hfp_rng, hfp_adj, hfp_root⟩ := greedy_right_interval Dp
    ⟨fun x => (T.induce (Splus : Set W)).dist ⟨u 0, hu_plus 0⟩ x, fun x y h => hrank_p x y h.1⟩
    (fun w z1 z2 h1 h2 => huniq_p w z1 z2 h1.1 h2.1)
    G hR lo (Fintype.card V - lo) (by omega) roots_p
    (fun a b hab => hu_inj (congrArg Subtype.val hab))
    (fun w => by
      constructor
      · intro hno
        by_contra hnot
        have hwU : w.1 ∉ U := fun hwU => by
          obtain ⟨i, hi⟩ := (hmemU _).mp hwU
          exact hnot ⟨i, Subtype.ext hi⟩
        have hw0 : w ≠ ⟨u 0, hu_plus 0⟩ := fun h0 => hwU (by rw [h0]; exact huU 0)
        have hc := hin_plus w hw0
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
          0 < (Finset.univ.filter (fun z : Splus => Dplus.Adj z w)).card)
        exact hno z ⟨(Finset.mem_filter.mp hz).2, fun hp => hwU (hisP_U _ _ hp)⟩
      · rintro ⟨j, rfl⟩ z hz
        exact hz.2 (hin_p j z.1 z.2 hz.1))
    (by omega) 0 (Nat.zero_le _) (fun j hj => absurd hj (Nat.not_lt_zero _))
    (by
      rw [hSp_card]
      change h + 1 + A.card + Kp.card ≤ Fintype.card V - lo + 1 + 0
      omega)
  -- left embedding of the in-forest `path ∪ B`
  let roots_m : Fin (h + 1) → Sminus := fun j => ⟨u (Fin.rev j), hu_minus _⟩
  obtain ⟨fm, hfm_inj, hfm_rng, hfm_adj, hfm_root⟩ := greedy_left_interval Dm
    ⟨fun x => (T.induce (Sminus : Set W)).dist ⟨u (Fin.last h), hu_minus _⟩ x,
      fun x y h => hrank_m y x h.1⟩
    (fun w z1 z2 h1 h2 => huniq_m w z1 z2 h1.1 h2.1)
    G hL (lenL - 1) lenL (by omega) (by omega) roots_m
    (fun a b hab => Fin.rev_injective (hu_inj (congrArg Subtype.val hab)))
    (fun w => by
      constructor
      · intro hno
        by_contra hnot
        have hwU : w.1 ∉ U := fun hwU => by
          obtain ⟨i, hi⟩ := (hmemU _).mp hwU
          exact hnot ⟨Fin.rev i, Subtype.ext (by simp [roots_m, hi])⟩
        have hwl : w ≠ ⟨u (Fin.last h), hu_minus _⟩ := fun h0 => hwU (by rw [h0]; exact huU _)
        have hc := hin_minus w hwl
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
          0 < (Finset.univ.filter (fun z : Sminus => Drev.Adj z w)).card)
        exact hno z ⟨(Finset.mem_filter.mp hz).2, fun hp => hwU (hisP_U' _ _ hp)⟩
      · rintro ⟨j, rfl⟩ z hz
        exact hz.2 (hout_m (Fin.rev j) z.1 z.2 hz.1))
    (by omega) 0 (Nat.zero_le _) (fun j hj => absurd hj (Nat.not_lt_zero _))
    (by
      change Fintype.card Sminus + Km.card ≤ lenL + 1 + 0
      omega)
  have hfp_u : ∀ i, (fp ⟨u i, hu_plus i⟩).val = lo + i.val := by
    intro i
    have := hfp_root i
    simp only [roots_p] at this
    rw [this]
  have hfm_u : ∀ i, (fm ⟨u i, hu_minus i⟩).val = lo + i.val := by
    intro i
    have := hfm_root (Fin.rev i)
    simp only [roots_m, Fin.rev_rev] at this
    rw [this]
    simp only [Fin.val_rev]
    omega
  -- glue
  let idx : W → Fin (Fintype.card V) := fun w =>
    if hw : w ∈ Splus then fp ⟨w, hw⟩
    else fm ⟨w, Finset.mem_compl.mpr (fun hwA => hw (Finset.mem_union_right _ hwA))⟩
  have hidx_u : ∀ i, (idx (u i)).val = lo + i.val := by
    intro i
    simp only [idx, hu_plus i, ↓reduceDIte]
    exact hfp_u i
  have hidx_minus : ∀ w (hw : w ∈ Sminus), idx w = fm ⟨w, hw⟩ := by
    intro w hw
    by_cases hwp : w ∈ Splus
    · have hwU : w ∈ U := by
        rcases Finset.mem_union.mp hwp with h1 | h1
        · exact h1
        · exact absurd h1 (Finset.mem_compl.mp hw)
      obtain ⟨i, rfl⟩ := (hmemU w).mp hwU
      apply Fin.ext
      rw [hidx_u i, hfm_u i]
    · simp only [idx, hwp, ↓reduceDIte]
  refine ⟨⟨fun w => σ (idx w), ?_⟩, ?_⟩
  · intro x y hDxy
    by_cases hP : isP x y
    · obtain ⟨i, rfl, rfl⟩ := hP
      have e1 : idx (u i.castSucc) = ⟨lo + i.val, by omega⟩ :=
        Fin.ext (by rw [hidx_u, Fin.val_castSucc])
      have e2 : idx (u i.succ) = ⟨lo + i.val + 1, by omega⟩ :=
        Fin.ext (by rw [hidx_u, Fin.val_succ]; show lo + (i.val + 1) = lo + i.val + 1; omega)
      show G.Adj (σ (idx (u i.castSucc))) (σ (idx (u i.succ)))
      rw [e1, e2]
      have hi_lt := i.isLt
      exact median_adj_succ hR ⟨lo + i.val, by omega⟩ (by show lo + i.val + 1 < Fintype.card V; omega)
    · by_cases hxA : x ∈ A
      · have hxS : x ∈ Splus := Finset.mem_union_right _ hxA
        have hyS : y ∈ Splus := by
          by_contra hynot; exact hT_nocross x hxA y hynot (hO.1 x y hDxy)
        show G.Adj (σ (idx x)) (σ (idx y))
        simp only [idx, hxS, hyS, ↓reduceDIte]
        exact hfp_adj ⟨x, hxS⟩ ⟨y, hyS⟩ ⟨hDxy, hP⟩
      · by_cases hyA : y ∈ A
        · have hyS : y ∈ Splus := Finset.mem_union_right _ hyA
          have hxS : x ∈ Splus := by
            by_contra hxnot; exact hT_nocross y hyA x hxnot (hO.1 x y hDxy).symm
          show G.Adj (σ (idx x)) (σ (idx y))
          simp only [idx, hxS, hyS, ↓reduceDIte]
          exact hfp_adj ⟨x, hxS⟩ ⟨y, hyS⟩ ⟨hDxy, hP⟩
        · have hxm : x ∈ Sminus := Finset.mem_compl.mpr hxA
          have hym : y ∈ Sminus := Finset.mem_compl.mpr hyA
          show G.Adj (σ (idx x)) (σ (idx y))
          rw [hidx_minus x hxm, hidx_minus y hym]
          exact hfm_adj ⟨x, hxm⟩ ⟨y, hym⟩ ⟨hDxy, hP⟩
  · -- injectivity
    have hcross : ∀ x y : W, x ∈ Splus → y ∉ Splus → idx x ≠ idx y := by
      intro x y hx hy hxy
      have hym : y ∈ Sminus :=
        Finset.mem_compl.mpr (fun h => hy (Finset.mem_union_right _ h))
      have h1 := (hfp_rng ⟨x, hx⟩).1
      have h2 := (hfm_rng ⟨y, hym⟩).2
      have hxv : idx x = fp ⟨x, hx⟩ := by simp only [idx, hx, ↓reduceDIte]
      rw [hidx_minus y hym, hxv] at hxy
      have hval := congrArg Fin.val hxy
      let i : Fin (h + 1) := ⟨(fm ⟨y, hym⟩).val - lo, by omega⟩
      have hfi : fm ⟨y, hym⟩ = fm ⟨u i, hu_minus i⟩ := by
        apply Fin.ext
        rw [hfm_u i]
        simp only [i]
        omega
      have hyu : y = u i := congrArg Subtype.val (hfm_inj hfi)
      exact hy (hyu ▸ hu_plus i)
    intro x y hEq
    have hi : idx x = idx y := σ.injective hEq
    by_cases hx : x ∈ Splus <;> by_cases hy : y ∈ Splus
    · simp only [idx, hx, hy, ↓reduceDIte] at hi
      exact congrArg Subtype.val (hfp_inj hi)
    · exact absurd hi (hcross x y hx hy)
    · exact absurd hi.symm (hcross y x hy hx)
    · have hxm : x ∈ Sminus :=
        Finset.mem_compl.mpr (fun h => hx (Finset.mem_union_right _ h))
      have hym : y ∈ Sminus :=
        Finset.mem_compl.mpr (fun h => hy (Finset.mem_union_right _ h))
      rw [hidx_minus x hxm, hidx_minus y hym] at hi
      exact congrArg Subtype.val (hfm_inj hi)

theorem path_heart_branch : H1 := by
  intro n W _ _ D _ hW hD hP V _ _ G _ hV hG
  obtain ⟨h, u, hu_inj, hpath, A, huA, hAin, hBout, hnocross, hoff⟩ := hP
  exact embeds_path_heart D hW hD G hV hG h u hu_inj hpath A huA hAin hBout hnocross hoff

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1.H3 := by
  intro h1 h2 n hn W _ _ D _ hW hD hnoH4 hk1 hk2 hk3 V _ _ G _ hV hG h2s hex
  by_cases hP : (∃ h : ℕ, ∃ u : Fin (h + 1) → W, Function.Injective u ∧
      (∀ i : Fin h, D.Adj (u i.castSucc) (u i.succ)) ∧
      ∃ A : Finset W, (∀ i, u i ∉ A) ∧
        (∀ x ∈ A, (Finset.univ.filter (fun z : W => D.Adj z x)).card = 1) ∧
        (∀ y : W, (∀ i, y ≠ u i) → y ∉ A →
          (Finset.univ.filter (fun z : W => D.Adj y z)).card = 1) ∧
        (∀ x ∈ A, ∀ y : W, (∀ i, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x) ∧
        (∀ i, ∃ z : W, (∀ j, z ≠ u j) ∧ (D.Adj (u i) z ∨ D.Adj z (u i))))
  · exact h1 n D hW hD hP G hV hG
  · exact h2 n hn D hW hD hP hnoH4 hk1 hk2 hk3 G hV hG h2s hex

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R2
