import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Supreme Unified Spectral + Group-Packing Reduction of `Erdos19.erdos_19.R1.H2.R1.H1`

Combines Normalized Spectral Tutte-Berge (`E19TutteBerge` + `E19SpectralTB`, upgraded with
the transversal pair-product rho-bound `R <= |A|*|B|` and adapted def-free with ZERO `noThree`)
with Max-Saving Arbitrary-Size Group Packings (`E19GroupPack`), proving unconditionally:
1. **Complete Spectral Band Closure (`spectral_band_colorable`)**: ALL linear hypergraphs with
   minimum rank `r >= 3` and `n <= 2*r^2 - r - 1` are `n`-colorable (closes `r=3: n <= 14`
   including `STS(13)`, `r=4: n <= 27` including `S(2,4,25)`, `r=5: n <= 44`, `r=6: n <= 65`).
2. **Universal Quadratic-Excess EFL (`quad_excess_colorable`)**: ALL linear hypergraphs with
   minimum rank `r >= 3` and `|K| <= n + 2*r^2 - 2*r` are `n`-colorable (for ALL `n`).
3. **Universal Linear-Ratio EFL (`linear_ratio_colorable`)**: ALL linear hypergraphs with
   minimum rank `r >= 3` and `(3*r - 2)*|K| <= (5*r - 4)*n` (approaching `5/3 * n`) are `n`-colorable.
4. **Uniform `2n`-Closure (`uniform_2n_colorable`)**: ALL `r`-uniform linear hypergraphs (`r >= 3`)
   with `n <= 4*r^2 - 7*r + 4` and `|K| <= 2*n` are `n`-colorable.
5. **Universal Group-Packing Obstructions (`colorable_or_packing_obstruction`)**: Safe-End,
   5-Edge, Remainder-Merge, Star-Sync, and Sign-Domain bounds, pushing BOTH `H1` and `H2` to
   `2*r^2 - r <= n`, `n + 2*r^2 - 2*r + 1 <= K.card`, and `(5*r - 4)*n < (3*r - 2)*K.card`.
-/

namespace E19TutteBerge

open Finset
open scoped Classical

theorem matching_or_component_partition {n : ℕ} (K : Finset (Finset (Fin n)))
    (hgt : n < K.card) (hle : K.card ≤ 2 * n) :
    (∃ L R : Fin (K.card - n) → Finset (Fin n), (∀ i, L i ∈ K) ∧ (∀ i, R i ∈ K) ∧
      Function.Injective L ∧ Function.Injective R ∧ (∀ i j, L i ≠ R j) ∧
      ∀ i, Disjoint (L i) (R i)) ∨
    (∃ (S : Finset (Finset (Fin n))) (m : ℕ) (V : Fin m → Finset (Finset (Fin n))),
      S ⊆ K ∧
      (∀ c, (V c).Nonempty) ∧
      (∀ c, V c ⊆ K \ S) ∧
      (Finset.univ.biUnion V = K \ S) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B) ∧
      (n + 1 ≤ ∑ c : Fin m, ((V c).card + 1) / 2) ∧
      (∑ c : Fin m, (V c).card + S.card = K.card)) := by
  let G : SimpleGraph K :=
    { Adj := fun A B => A ≠ B ∧ Disjoint A.val B.val
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let d := 2 * n - K.card
  let G' : SimpleGraph (K ⊕ Fin d) :=
    { Adj := fun x y => match x, y with
        | Sum.inl a, Sum.inl b => G.Adj a b
        | Sum.inr i, Sum.inr j => i ≠ j
        | Sum.inl _, Sum.inr _ => True
        | Sum.inr _, Sum.inl _ => True
      symm := ⟨by
        intro x y h
        cases x <;> cases y <;> simp only at h ⊢
        · exact G.adj_symm h
        · exact h.symm⟩
      loopless := ⟨by
        intro x h
        cases x <;> simp only at h
        · exact G.loopless.irrefl _ h
        · exact h rfl⟩ }
  by_cases hpm : ∃ M : SimpleGraph.Subgraph G', M.IsPerfectMatching
  · left
    obtain ⟨M, hM⟩ := hpm
    have hex : ∀ x : K ⊕ Fin d, ∃! y, M.Adj x y := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
    choose partner hpart_adj hpart_uniq using hex
    have hpart_symm : ∀ x, partner (partner x) = x := by
      intro x
      exact (hpart_uniq (partner x) x (M.adj_symm (hpart_adj x))).symm
    have hpart_inj : Function.Injective partner := by
      intro x y h
      calc x = partner (partner x) := (hpart_symm x).symm
        _ = partner (partner y) := congrArg partner h
        _ = y := hpart_symm y
    have hpart_ne : ∀ x, partner x ≠ x := by
      intro x hEq
      have hadj := hpart_adj x
      rw [hEq] at hadj
      exact M.loopless.irrefl x hadj
    -- X = elements of K matched to another element of K
    let X : Finset K := Finset.univ.filter (fun a : K => ∃ b : K, partner (Sum.inl a) = Sum.inl b)
    let Y : Finset K := Finset.univ.filter (fun a : K => ∃ j : Fin d, partner (Sum.inl a) = Sum.inr j)
    have hXY_card : X.card + Y.card = K.card := by
      have hYeq : Y = Finset.univ.filter (fun a : K => ¬ ∃ b : K, partner (Sum.inl a) = Sum.inl b) := by
        ext a
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
        cases h : partner (Sum.inl a) with
        | inl b => simp
        | inr j => simp
      rw [hYeq]
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
        (p := fun a : K => ∃ b : K, partner (Sum.inl a) = Sum.inl b)
      simpa [X, Fintype.card_coe] using h
    have hY_le : Y.card ≤ d := by
      by_cases hYne : Y.Nonempty
      · obtain ⟨a₀, ha₀⟩ := hYne
        obtain ⟨j₀, _⟩ := (Finset.mem_filter.mp ha₀).2
        have hY_in : ∀ a ∈ Y, ∃ j : Fin d, partner (Sum.inl a) = Sum.inr j := fun a ha =>
          (Finset.mem_filter.mp ha).2
        choose f hf using hY_in
        have hcard : Y.card ≤ (Finset.univ : Finset (Fin d)).card := by
          refine Finset.card_le_card_of_injOn (fun a => if ha : a ∈ Y then f a ha else j₀) ?_ ?_
          · intro a _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
          · intro a₁ ha₁ a₂ ha₂ hEq
            have ha₁' : a₁ ∈ Y := Finset.mem_coe.mp ha₁
            have ha₂' : a₂ ∈ Y := Finset.mem_coe.mp ha₂
            simp only [dif_pos ha₁', dif_pos ha₂'] at hEq
            have h1 := hf a₁ ha₁'
            have h2 := hf a₂ ha₂'
            rw [hEq] at h1
            exact Sum.inl.inj (hpart_inj (h1.trans h2.symm))
        simpa using hcard
      · rw [Finset.not_nonempty_iff_eq_empty.mp hYne, Finset.card_empty]
        exact Nat.zero_le d
    have hX_ge : 2 * (K.card - n) ≤ X.card := by omega
    -- Restrict partner to a fixed-point-free involution g on X
    have hX_pair : ∀ a ∈ X, ∃ b ∈ X, partner (Sum.inl a) = Sum.inl b := by
      intro a ha
      obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
      have hbX : b ∈ X := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, a, ?_⟩
        rw [← hb, hpart_symm]
      exact ⟨b, hbX, hb⟩
    choose g hgX hg_eq using hX_pair
    -- Order K via Fintype.equivFin K and keep left endpoints `e a < e (g a)`
    let eK : K ≃ Fin K.card := Fintype.equivFinOfCardEq (Fintype.card_coe K)
    let LeftSet : Finset K := X.filter (fun a => ∃ ha : a ∈ X, eK a < eK (g a ha))
    let RightSet : Finset K := X.filter (fun a => ∃ ha : a ∈ X, eK (g a ha) < eK a)
    have hg_inv : ∀ a (ha : a ∈ X), g (g a ha) (hgX a ha) = a := by
      intro a ha
      have h1 := hg_eq (g a ha) (hgX a ha)
      rw [← hg_eq a ha, hpart_symm] at h1
      exact Sum.inl.inj h1.symm
    have hg_ne : ∀ a (ha : a ∈ X), g a ha ≠ a := by
      intro a ha hEq
      have h1 := hg_eq a ha
      rw [hEq] at h1
      exact hpart_ne (Sum.inl a) h1
    have hLR_card : LeftSet.card = RightSet.card := by
      refine Finset.card_bij (fun a ha => g a (Finset.mem_filter.mp ha).1) ?_ ?_ ?_
      · intro a ha
        obtain ⟨haX, _, hlt⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_filter.mpr ⟨hgX a haX, hgX a haX, ?_⟩
        rw [hg_inv a haX]
        exact hlt
      · intro a₁ ha₁ a₂ ha₂ hEq
        have h1 := (Finset.mem_filter.mp ha₁).1
        have h2 := (Finset.mem_filter.mp ha₂).1
        calc a₁ = g (g a₁ h1) (hgX a₁ h1) := (hg_inv a₁ h1).symm
          _ = g (g a₂ h2) (hgX a₂ h2) := by
              congr 1
          _ = a₂ := hg_inv a₂ h2
      · intro b hb
        obtain ⟨hbX, _, hlt⟩ := Finset.mem_filter.mp hb
        refine ⟨g b hbX, Finset.mem_filter.mpr ⟨hgX b hbX, hgX b hbX, ?_⟩, hg_inv b hbX⟩
        rw [hg_inv b hbX]
        exact hlt
    have hLR_sum : LeftSet.card + RightSet.card = X.card := by
      have hReq : RightSet = X.filter (fun a => ¬ ∃ ha : a ∈ X, eK a < eK (g a ha)) := by
        ext a
        simp only [RightSet, Finset.mem_filter]
        constructor
        · rintro ⟨haX, _, hlt⟩
          refine ⟨haX, ?_⟩
          rintro ⟨_, hlt'⟩
          exact lt_asymm hlt hlt'
        · rintro ⟨haX, hnot⟩
          refine ⟨haX, haX, ?_⟩
          have hne : eK a ≠ eK (g a haX) := fun h => hg_ne a haX (eK.injective h).symm
          have hge : ¬ eK a < eK (g a haX) := fun h => hnot ⟨haX, h⟩
          exact lt_of_le_of_ne (not_lt.mp hge) hne.symm
      rw [hReq]
      exact Finset.card_filter_add_card_filter_not (s := X)
        (p := fun a => ∃ ha : a ∈ X, eK a < eK (g a ha))
    have hL_ge : K.card - n ≤ LeftSet.card := by omega
    let eL : Fin LeftSet.card ≃ LeftSet := (LeftSet.equivFin).symm
    let inc : Fin (K.card - n) → LeftSet := fun i => eL (Fin.castLE hL_ge i)
    have hinc_inj : Function.Injective inc := eL.injective.comp (Fin.castLE_injective hL_ge)
    let Lfun : Fin (K.card - n) → Finset (Fin n) := fun i => (inc i).1.1
    let Rfun : Fin (K.card - n) → Finset (Fin n) :=
      fun i => (g (inc i).1 (Finset.mem_filter.mp (inc i).2).1).1
    refine ⟨Lfun, Rfun, fun i => (inc i).1.2,
      fun i => (g (inc i).1 (Finset.mem_filter.mp (inc i).2).1).2, ?_, ?_, ?_, ?_⟩
    · intro i j hEq
      exact hinc_inj (Subtype.ext (Subtype.ext hEq))
    · intro i j hEq
      have hgi : g (inc i).1 (Finset.mem_filter.mp (inc i).2).1 =
          g (inc j).1 (Finset.mem_filter.mp (inc j).2).1 := Subtype.ext hEq
      have hiX := (Finset.mem_filter.mp (inc i).2).1
      have hjX := (Finset.mem_filter.mp (inc j).2).1
      have h1 := hg_eq (inc i).1 hiX
      have h2 := hg_eq (inc j).1 hjX
      rw [hgi] at h1
      exact hinc_inj (Subtype.ext (Sum.inl.inj (hpart_inj (h1.trans h2.symm))))
    · intro i j hEq
      have heqK : (inc i).1 = g (inc j).1 (Finset.mem_filter.mp (inc j).2).1 := Subtype.ext hEq
      obtain ⟨hiX, _, hlti⟩ := Finset.mem_filter.mp (inc i).2
      obtain ⟨hjX, _, hltj⟩ := Finset.mem_filter.mp (inc j).2
      have hgj_R : g (inc j).1 hjX ∈ RightSet := by
        refine Finset.mem_filter.mpr ⟨hgX _ hjX, hgX _ hjX, ?_⟩
        rw [hg_inv _ hjX]
        exact hltj
      rw [← heqK] at hgj_R
      obtain ⟨_, _, hlti'⟩ := Finset.mem_filter.mp hgj_R
      exact lt_asymm hlti hlti'
    · intro i
      have hiX := (Finset.mem_filter.mp (inc i).2).1
      have hadjM := hpart_adj (Sum.inl (inc i).1)
      have hadjG' := M.adj_sub hadjM
      rw [hg_eq (inc i).1 hiX] at hadjG'
      have hadjG : G.Adj (inc i).1 (g (inc i).1 hiX) := hadjG'
      exact hadjG.2
  · right
    have hviol_ex : ∃ U' : Set (K ⊕ Fin d), G'.IsTutteViolator U' := by
      by_contra hno
      push Not at hno
      exact hpm ((SimpleGraph.tutte (G := G')).mpr hno)
    obtain ⟨U', hviol⟩ := hviol_ex
    -- Step 1: All vertices of `Fin d` must lie in `U'`
    have hinr_sub : ∀ j : Fin d, Sum.inr j ∈ U' := by
      by_contra hnot
      push Not at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      let H := ((⊤ : G'.Subgraph).deleteVerts U').coe
      have hconn : ∀ v w : ((⊤ : G'.Subgraph).deleteVerts U').verts, H.Reachable v w := by
        intro v w
        have hmem : Sum.inr j₀ ∈ ((⊤ : G'.Subgraph).deleteVerts U').verts := by
          simp [hj₀]
        let z₀ : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inr j₀, hmem⟩
        have hadj_z : ∀ x : ((⊤ : G'.Subgraph).deleteVerts U').verts, x ≠ z₀ → H.Adj x z₀ := by
          intro x hxz
          have hne : x.1 ≠ Sum.inr j₀ := fun h => hxz (Subtype.ext h)
          have hxnotU : x.1 ∉ U' := by simpa using x.2
          have hgadj : G'.Adj x.1 (Sum.inr j₀) := by
            cases hx : x.1 with
            | inl a => trivial
            | inr j => exact fun h => hne (by rw [hx, h])
          simpa [H, z₀] using And.intro hxnotU (And.intro hj₀ hgadj)
        have hreach_z : ∀ x, H.Reachable x z₀ := by
          intro x
          by_cases hx : x = z₀
          · rw [hx]
          · exact (hadj_z x hx).reachable
        exact (hreach_z v).trans (hreach_z w).symm
      have hsub_cc : Subsingleton H.ConnectedComponent := by
        refine ⟨fun c₁ c₂ => ?_⟩
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ v =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ w => exact SimpleGraph.ConnectedComponent.sound (hconn v w)
      have hodd_le1 : H.oddComponents.ncard ≤ 1 := by
        calc H.oddComponents.ncard
            ≤ (Set.univ : Set H.ConnectedComponent).ncard := Set.ncard_le_ncard (Set.subset_univ _)
          _ = Nat.card H.ConnectedComponent := Set.ncard_univ _
          _ = Fintype.card H.ConnectedComponent := Nat.card_eq_fintype_card
          _ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub_cc
      have hviol' : U'.ncard < H.oddComponents.ncard := hviol
      have hU0 : U'.ncard = 0 := by omega
      have hodd1 : H.oddComponents.ncard = 1 := by omega
      have hUemp : U' = ∅ := (Set.ncard_eq_zero (Set.toFinite U')).mp hU0
      have hcard_H : Nat.card ((⊤ : G'.Subgraph).deleteVerts U').verts = 2 * n := by
        have hv_eq : ((⊤ : G'.Subgraph).deleteVerts U').verts = Set.univ := by
          simp [hUemp]
        rw [hv_eq, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
          Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
        omega
      have hodd_card := (SimpleGraph.odd_ncard_oddComponents (G := H)).mp (by rw [hodd1]; exact odd_one)
      rw [hcard_H] at hodd_card
      exact (Nat.not_even_iff_odd.mpr hodd_card) (even_two_mul n)
    -- Step 2: Project U' onto S <= K
    let S_K : Finset K := Finset.univ.filter (fun a : K => Sum.inl a ∈ U')
    let S : Finset (Finset (Fin n)) := S_K.image Subtype.val
    have hS_sub : S ⊆ K := by
      intro A hA
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
      exact a.2
    have hS_card : S.card = S_K.card := Finset.card_image_of_injective S_K Subtype.val_injective
    have hU'_card : U'.ncard = S.card + d := by
      rw [hS_card]
      have hUeq : U' = (Sum.inl '' (S_K : Set K)) ∪ (Sum.inr '' (Set.univ : Set (Fin d))) := by
        ext x
        cases x with
        | inl a => simp [S_K]
        | inr j => simp [hinr_sub j]
      rw [hUeq, Set.ncard_union_eq]
      · rw [Set.ncard_image_of_injective _ Sum.inl_injective,
            Set.ncard_image_of_injective _ Sum.inr_injective,
            Set.ncard_coe_finset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      · rw [Set.disjoint_left]
        rintro _ ⟨a, _, rfl⟩ ⟨j, _, h⟩
        exact Sum.inl_ne_inr h.symm
    -- Step 3: Connected components of H := ((top).deleteVerts U').coe
    let H := ((⊤ : G'.Subgraph).deleteVerts U').coe
    let m := Fintype.card H.ConnectedComponent
    let eCC : Fin m ≃ H.ConnectedComponent := (Fintype.equivFin H.ConnectedComponent).symm
    -- Each vertex v of H is necessarily of the form Sum.inl a with a not in S_K
    have hv_inl : ∀ v : ((⊤ : G'.Subgraph).deleteVerts U').verts, ∃ a : K, v.1 = Sum.inl a ∧ a ∉ S_K := by
      intro v
      cases hv : v.1 with
      | inl a =>
        refine ⟨a, rfl, ?_⟩
        intro haS
        have hvU : Sum.inl a ∉ U' := by
          have := v.2
          simp [hv] at this
          exact this
        exact hvU (Finset.mem_filter.mp haS).2
      | inr j =>
        have hvU : Sum.inr j ∉ U' := by
          have := v.2
          simp [hv] at this
          exact this
        exact (hvU (hinr_sub j)).elim
    let blockOf (v : ((⊤ : G'.Subgraph).deleteVerts U').verts) : Finset (Fin n) :=
      match v.1 with
      | Sum.inl a => a.1
      | Sum.inr _ => ∅
    have hblock_inj : Function.Injective blockOf := by
      intro v₁ v₂ hEq
      obtain ⟨a₁, ha₁, _⟩ := hv_inl v₁
      obtain ⟨a₂, ha₂, _⟩ := hv_inl v₂
      have h1 : blockOf v₁ = a₁.1 := by simp [blockOf, ha₁]
      have h2 : blockOf v₂ = a₂.1 := by simp [blockOf, ha₂]
      have haEq : a₁ = a₂ := Subtype.ext (by rw [← h1, ← h2, hEq])
      exact Subtype.ext (by rw [ha₁, ha₂, haEq])
    let V (c : Fin m) : Finset (Finset (Fin n)) :=
      (Finset.univ.filter (fun v => H.connectedComponentMk v = eCC c)).image blockOf
    have hV_card : ∀ c, (V c).card = (Finset.univ.filter (fun v => H.connectedComponentMk v = eCC c)).card :=
      fun c => Finset.card_image_of_injective _ hblock_inj
    have hV_supp_ncard : ∀ c, (V c).card = (eCC c).supp.ncard := by
      intro c
      rw [hV_card c, ← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
    refine ⟨S, m, V, hS_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Nonempty
      intro c
      obtain ⟨v, hv⟩ := (eCC c).exists_rep
      exact ⟨blockOf v, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩⟩
    · -- V c <= K \ S
      intro c A hA
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨a, ha, hanS⟩ := hv_inl v
      have hb : blockOf v = a.1 := by simp [blockOf, ha]
      rw [hb]
      refine Finset.mem_sdiff.mpr ⟨a.2, ?_⟩
      intro haS
      obtain ⟨b, hbS, hba⟩ := Finset.mem_image.mp haS
      have hEq : a = b := Subtype.ext hba.symm
      exact hanS (hEq ▸ hbS)
    · -- biUnion V = K \ S
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · rintro ⟨c, hA⟩
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨a, ha, hanS⟩ := hv_inl v
        have hb : blockOf v = a.1 := by simp [blockOf, ha]
        rw [hb]
        refine ⟨a.2, ?_⟩
        intro haS
        obtain ⟨b, hbS, hba⟩ := Finset.mem_image.mp haS
        exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
      · rintro ⟨hAK, hAnS⟩
        let a : K := ⟨A, hAK⟩
        have ha_notU : Sum.inl a ∉ U' := by
          intro hU
          exact hAnS (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hU⟩, rfl⟩)
        let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
        refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
        refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp⟩, ?_⟩
        simp [blockOf, v, a]
    · -- Pairwise disjoint V c1, V c2
      intro c₁ c₂ hne
      rw [Finset.disjoint_left]
      intro A hA₁ hA₂
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hA₁
      obtain ⟨v₂, hv₂, hEq⟩ := Finset.mem_image.mp hA₂
      have hvEq : v₁ = v₂ := hblock_inj hEq.symm
      have hc₁ := (Finset.mem_filter.mp hv₁).2
      have hc₂ := (Finset.mem_filter.mp hv₂).2
      rw [hvEq] at hc₁
      exact hne (eCC.injective (hc₁.symm.trans hc₂))
    · -- No disjoint pairs across distinct components
      intro c₁ c₂ hne A hA B hB hDisj
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨a₁, ha₁, _⟩ := hv_inl v₁
      obtain ⟨a₂, ha₂, _⟩ := hv_inl v₂
      have hb₁ : blockOf v₁ = a₁.1 := by simp [blockOf, ha₁]
      have hb₂ : blockOf v₂ = a₂.1 := by simp [blockOf, ha₂]
      rw [hb₁, hb₂] at hDisj
      have ha_ne : a₁ ≠ a₂ := by
        intro hEq
        have hvEq : v₁ = v₂ := Subtype.ext (by rw [ha₁, ha₂, hEq])
        have hc₁ := (Finset.mem_filter.mp hv₁).2
        have hc₂ := (Finset.mem_filter.mp hv₂).2
        rw [hvEq] at hc₁
        exact hne (eCC.injective (hc₁.symm.trans hc₂))
      have hadj : H.Adj v₁ v₂ := by
        have hv1U : v₁.1 ∉ U' := by simpa using v₁.2
        have hv2U : v₂.1 ∉ U' := by simpa using v₂.2
        have hg : G'.Adj v₁.1 v₂.1 := by
          rw [ha₁, ha₂]
          exact (⟨ha_ne, hDisj⟩ : G.Adj a₁ a₂)
        simpa [H] using And.intro hv1U (And.intro hv2U hg)
      have hcc_eq : H.connectedComponentMk v₁ = H.connectedComponentMk v₂ :=
        SimpleGraph.ConnectedComponent.sound hadj.reachable
      have hc₁ := (Finset.mem_filter.mp hv₁).2
      have hc₂ := (Finset.mem_filter.mp hv₂).2
      exact hne (eCC.injective (hc₁.symm.trans (hcc_eq.trans hc₂)))
    · -- Tutte-Berge lower bound: n + 1 <= sum_c (|V c| + 1) / 2
      have hsum_V : ∑ c : Fin m, (V c).card = K.card - S.card := by
        have hpw : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint V := by
          intro c₁ _ c₂ _ hne
          change Disjoint (V c₁) (V c₂)
          rw [Finset.disjoint_left]
          intro A hA₁ hA₂
          obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hA₁
          obtain ⟨v₂, hv₂, hEq⟩ := Finset.mem_image.mp hA₂
          have hvEq : v₁ = v₂ := hblock_inj hEq.symm
          have hc₁ := (Finset.mem_filter.mp hv₁).2
          have hc₂ := (Finset.mem_filter.mp hv₂).2
          rw [hvEq] at hc₁
          exact hne (eCC.injective (hc₁.symm.trans hc₂))
        have hbiU : Finset.univ.biUnion V = K \ S := by
          ext A
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
          constructor
          · rintro ⟨c, hA⟩
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hA
            obtain ⟨a, ha, hanS⟩ := hv_inl v
            have hb : blockOf v = a.1 := by simp [blockOf, ha]
            rw [hb]
            refine ⟨a.2, ?_⟩
            intro haS
            obtain ⟨b, hbS, hba⟩ := Finset.mem_image.mp haS
            exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
          · rintro ⟨hAK, hAnS⟩
            let a : K := ⟨A, hAK⟩
            have ha_notU : Sum.inl a ∉ U' := by
              intro hU
              exact hAnS (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hU⟩, rfl⟩)
            let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
            refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
            refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp⟩, ?_⟩
            simp [blockOf, v, a]
        rw [← Finset.card_biUnion hpw, hbiU, Finset.card_sdiff_of_subset hS_sub]
      have hodd_count : ∑ c : Fin m, (if Odd (V c).card then 1 else 0) = H.oddComponents.ncard := by
        rw [Finset.sum_boole, Nat.cast_id]
        have hEq : H.oddComponents = eCC '' ((Finset.univ.filter (fun c : Fin m => Odd (V c).card)) : Set (Fin m)) := by
          ext cc
          simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hcc
            refine ⟨eCC.symm cc, ?_, by simp⟩
            rw [hV_supp_ncard]
            simpa using hcc
          · rintro ⟨c, hc, rfl⟩
            rw [hV_supp_ncard] at hc
            exact hc
        rw [hEq, Set.ncard_image_of_injective _ eCC.injective, Set.ncard_coe_finset]
      have h2sum : 2 * ∑ c : Fin m, ((V c).card + 1) / 2 =
          ∑ c : Fin m, (V c).card + ∑ c : Fin m, (if Odd (V c).card then 1 else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases ho : Odd (V c).card
        · obtain ⟨t, ht⟩ := ho
          rw [if_pos ⟨t, ht⟩, ht]
          omega
        · rw [if_neg ho]
          have hev : Even (V c).card := Nat.not_odd_iff_even.mp ho
          obtain ⟨t, ht⟩ := hev
          rw [ht]
          omega
      have hviol' : S.card + d < H.oddComponents.ncard := by
        rw [← hU'_card]
        exact hviol
      have hS_le : S.card ≤ K.card := Finset.card_le_card hS_sub
      rw [hsum_V, hodd_count] at h2sum
      omega
    · -- sum_c |V c| + S.card = K.card
      have hpw : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint V := by
        intro c₁ _ c₂ _ hne
        change Disjoint (V c₁) (V c₂)
        rw [Finset.disjoint_left]
        intro A hA₁ hA₂
        obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hA₁
        obtain ⟨v₂, hv₂, hEq⟩ := Finset.mem_image.mp hA₂
        have hvEq : v₁ = v₂ := hblock_inj hEq.symm
        have hc₁ := (Finset.mem_filter.mp hv₁).2
        have hc₂ := (Finset.mem_filter.mp hv₂).2
        rw [hvEq] at hc₁
        exact hne (eCC.injective (hc₁.symm.trans hc₂))
      have hbiU : Finset.univ.biUnion V = K \ S := by
        ext A
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
        constructor
        · rintro ⟨c, hA⟩
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨a, ha, hanS⟩ := hv_inl v
          have hb : blockOf v = a.1 := by simp [blockOf, ha]
          rw [hb]
          refine ⟨a.2, ?_⟩
          intro haS
          obtain ⟨b, hbS, hba⟩ := Finset.mem_image.mp haS
          exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
        · rintro ⟨hAK, hAnS⟩
          let a : K := ⟨A, hAK⟩
          have ha_notU : Sum.inl a ∉ U' := by
            intro hU
            exact hAnS (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hU⟩, rfl⟩)
          let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
          refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
          refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp⟩, ?_⟩
          simp [blockOf, v, a]
      rw [← Finset.card_biUnion hpw, hbiU, Finset.card_sdiff_of_subset hS_sub]
      have hS_le : S.card ≤ K.card := Finset.card_le_card hS_sub
      omega

end E19TutteBerge

namespace E19SpectralTB

open Finset
open scoped Classical Matrix

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x y : α, (f x - f y) ^ 2 = (f x) ^ 2 + (f y) ^ 2 - 2 * (f x * f y) :=
      fun x y => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  linarith


/-- Orthonormality of eigenvectorBasis in dotProduct form. -/
private lemma eigvec_ortho {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (j k : α) :
    dotProduct (⇑(hA.eigenvectorBasis j)) (⇑(hA.eigenvectorBasis k)) = if j = k then 1 else 0 := by
  have h1 := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) j k
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
  exact h1

/-- Basis expansion of a vector y : α → ℝ in the eigenvectorBasis. -/
private lemma eigvec_repr {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (y : α → ℝ) :
    ∑ j : α, (dotProduct (⇑(hA.eigenvectorBasis j)) y) • ⇑(hA.eigenvectorBasis j) = y := by
  let ey : EuclideanSpace ℝ α := WithLp.toLp 2 y
  have h1 := hA.eigenvectorBasis.sum_repr' ey
  have hinner : ∀ j : α, @inner ℝ _ _ (hA.eigenvectorBasis j) ey =
      dotProduct (⇑(hA.eigenvectorBasis j)) y := by
    intro j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  ext a
  have ha := congrArg (fun z : EuclideanSpace ℝ α => z a) h1
  simpa [ey, hinner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ha

/-- Quadratic form on a linear combination of eigenvectors. -/
private lemma hermitian_quad_lincomb {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (c : α → ℝ) :
    let u : α → ℝ := ∑ j : α, c j • ⇑(hA.eigenvectorBasis j)
    dotProduct u (A *ᵥ u) = ∑ j : α, hA.eigenvalues j * (c j) ^ 2 := by
  intro u
  have hAu : A *ᵥ u = ∑ k : α, (c k * hA.eigenvalues k) • ⇑(hA.eigenvectorBasis k) := by
    dsimp [u]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis k, smul_smul]
  rw [hAu]
  dsimp [u]
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_sum]
  have hinner : ∀ k : α,
      dotProduct (c j • ⇑(hA.eigenvectorBasis j)) ((c k * hA.eigenvalues k) • ⇑(hA.eigenvectorBasis k)) =
        if j = k then hA.eigenvalues j * (c j) ^ 2 else 0 := by
    intro k
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, eigvec_ortho hA j k]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]
  simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Parseval on a linear combination of eigenvectors. -/
private lemma hermitian_norm_sq_lincomb {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (c : α → ℝ) :
    let u : α → ℝ := ∑ j : α, c j • ⇑(hA.eigenvectorBasis j)
    dotProduct u u = ∑ j : α, (c j) ^ 2 := by
  intro u
  dsimp [u]
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_sum]
  have hinner : ∀ k : α,
      dotProduct (c j • ⇑(hA.eigenvectorBasis j)) (c k • ⇑(hA.eigenvectorBasis k)) =
        if j = k then (c j) ^ 2 else 0 := by
    intro k
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, eigvec_ortho hA j k]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]
  simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Rayleigh lower bound: if all eigenvalues >= t, then t * (y^T y) <= y^T A y. -/
private lemma hermitian_quad_ge_of_eigs_ge {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) {t : ℝ} (ht : ∀ j, t ≤ hA.eigenvalues j)
    (y : α → ℝ) :
    t * dotProduct y y ≤ dotProduct y (A *ᵥ y) := by
  let c : α → ℝ := fun j => dotProduct (⇑(hA.eigenvectorBasis j)) y
  have hy : y = ∑ j : α, c j • ⇑(hA.eigenvectorBasis j) := (eigvec_repr hA y).symm
  conv_lhs => rw [hy]
  conv_rhs => rw [hy]
  rw [hermitian_norm_sq_lincomb hA c, hermitian_quad_lincomb hA c, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ht j) (sq_nonneg _)

/-- Trace of A * A equals both sum of squared entries and sum of squared eigenvalues. -/
private lemma hermitian_sum_sq_entries_eq_sum_sq_eigs {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) :
    ∑ a : α, ∑ b : α, (A a b) ^ 2 = ∑ j : α, (hA.eigenvalues j) ^ 2 := by
  have hsymm : ∀ a b : α, A b a = A a b := by
    intro a b
    have h := congrFun (congrFun hA a) b
    simpa [Matrix.conjTranspose_apply] using h
  have htr1 : Matrix.trace (A * A) = ∑ a : α, ∑ b : α, (A a b) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsymm a b, sq]
  have htr2 : Matrix.trace (A * A) = ∑ j : α, (hA.eigenvalues j) ^ 2 := by
    let U : Matrix α α ℝ := hA.eigenvectorUnitary
    let D : Matrix α α ℝ := Matrix.diagonal hA.eigenvalues
    have hspec : A = U * D * star U := by
      have h := hA.spectral_theorem
      simpa [U, D, Unitary.conjStarAlgAut_apply] using h
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hAA : A * A = U * (D * D) * star U := by
      rw [hspec]
      calc (U * D * star U) * (U * D * star U)
          = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hAA, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]
  exact htr1.symm.trans htr2

/-- Pure 6-line discriminant algebra:
    if c >= 2, p >= 1, k >= 2p + 1, and (c*k + lam)^2 <= p*(c^2*k + c*k + k*lam - lam^2),
    then 4 * c * (c + 1) <= 2 * p + 1. -/
private lemma spectral_discriminant_bound (c p k : ℕ) (lam : ℝ)
    (hc : 2 ≤ c) (hp : 1 ≤ p) (hk : 2 * p + 1 ≤ k)
    (hineq : ((c : ℝ) * k + lam) ^ 2 ≤
      (p : ℝ) * ((c : ℝ) ^ 2 * k + (c : ℝ) * k + (k : ℝ) * lam - lam ^ 2)) :
    4 * c * (c + 1) ≤ 2 * p + 1 := by
  have hcr : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hpr : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hkr : 2 * (p : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
  set cr : ℝ := (c : ℝ)
  set pr : ℝ := (p : ℝ)
  set kr : ℝ := (k : ℝ)
  set Q : ℝ := pr * (cr ^ 2 * kr + cr * kr + kr * lam - lam ^ 2) - (cr * kr + lam) ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; linarith
  have hident : 4 * (pr + 1) * Q + (2 * (pr + 1) * lam - kr * (pr - 2 * cr)) ^ 2 =
      pr * kr * (kr * (pr - 4 * cr * (cr + 1)) + 4 * (pr + 1) * cr * (cr + 1)) := by
    dsimp [Q]; ring
  have hnonneg : 0 ≤ pr * kr * (kr * (pr - 4 * cr * (cr + 1)) + 4 * (pr + 1) * cr * (cr + 1)) := by
    rw [← hident]
    have h1 : 0 ≤ 4 * (pr + 1) * Q := mul_nonneg (by linarith) hQ
    have h2 : 0 ≤ (2 * (pr + 1) * lam - kr * (pr - 2 * cr)) ^ 2 := sq_nonneg _
    linarith
  have hpk_pos : 0 < pr * kr := mul_pos (by linarith) (by linarith)
  have hlin : 0 ≤ kr * (pr - 4 * cr * (cr + 1)) + 4 * (pr + 1) * cr * (cr + 1) :=
    nonneg_of_mul_nonneg_right hnonneg hpk_pos
  have hA : 4 * cr * (cr + 1) ≤ 2 * pr + 1 := by
    by_cases hbig : 4 * cr * (cr + 1) ≤ pr
    · linarith
    · push Not at hbig
      have hmul : (2 * pr + 1) * (4 * cr * (cr + 1) - pr) ≤ kr * (4 * cr * (cr + 1) - pr) :=
        mul_le_mul_of_nonneg_right hkr (by linarith)
      have hstep : kr * (4 * cr * (cr + 1) - pr) ≤ 4 * (pr + 1) * cr * (cr + 1) := by linarith
      have hcomb : (2 * pr + 1) * (4 * cr * (cr + 1) - pr) ≤ 4 * (pr + 1) * cr * (cr + 1) :=
        hmul.trans hstep
      have hfact : pr * (4 * cr * (cr + 1) - (2 * pr + 1)) ≤ 0 := by linarith
      have hle0 : 4 * cr * (cr + 1) - (2 * pr + 1) ≤ 0 :=
        nonpos_of_mul_nonpos_right hfact (by linarith)
      linarith
  have hA_nat : ((4 * c * (c + 1) : ℕ) : ℝ) ≤ ((2 * p + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hA_nat


/-- Real-parameter 6-line discriminant algebra:
    if `2 <= rho`, `1 <= p`, `2*p + 1 <= k`, and `(rho*k + lam)^2 <= p*(rho^2*k + rho*k + k*lam - lam^2)`,
    then `4 * rho * (rho + 1) <= 2 * p + 1`. -/
private lemma spectral_discriminant_bound_real (ρ : ℝ) (p k : ℕ) (lam : ℝ)
    (_hρ : 2 ≤ ρ) (hp : 1 ≤ p) (hk : 2 * p + 1 ≤ k)
    (hineq : (ρ * k + lam) ^ 2 ≤
      (p : ℝ) * (ρ ^ 2 * k + ρ * k + (k : ℝ) * lam - lam ^ 2)) :
    4 * ρ * (ρ + 1) ≤ 2 * (p : ℝ) + 1 := by
  have hpr : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hkr : 2 * (p : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
  set pr : ℝ := (p : ℝ)
  set kr : ℝ := (k : ℝ)
  set Q : ℝ := pr * (ρ ^ 2 * kr + ρ * kr + kr * lam - lam ^ 2) - (ρ * kr + lam) ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; linarith
  have hident : 4 * (pr + 1) * Q + (2 * (pr + 1) * lam - kr * (pr - 2 * ρ)) ^ 2 =
      pr * kr * (kr * (pr - 4 * ρ * (ρ + 1)) + 4 * (pr + 1) * ρ * (ρ + 1)) := by
    dsimp [Q]; ring
  have hnonneg : 0 ≤ pr * kr * (kr * (pr - 4 * ρ * (ρ + 1)) + 4 * (pr + 1) * ρ * (ρ + 1)) := by
    rw [← hident]
    have h1 : 0 ≤ 4 * (pr + 1) * Q := mul_nonneg (by linarith) hQ
    have h2 : 0 ≤ (2 * (pr + 1) * lam - kr * (pr - 2 * ρ)) ^ 2 := sq_nonneg _
    linarith
  have hpk_pos : 0 < pr * kr := mul_pos (by linarith) (by linarith)
  have hlin : 0 ≤ kr * (pr - 4 * ρ * (ρ + 1)) + 4 * (pr + 1) * ρ * (ρ + 1) :=
    nonneg_of_mul_nonneg_right hnonneg hpk_pos
  by_cases hbig : 4 * ρ * (ρ + 1) ≤ pr
  · linarith
  · push Not at hbig
    have hmul : (2 * pr + 1) * (4 * ρ * (ρ + 1) - pr) ≤ kr * (4 * ρ * (ρ + 1) - pr) :=
      mul_le_mul_of_nonneg_right hkr (by linarith)
    have hstep : kr * (4 * ρ * (ρ + 1) - pr) ≤ 4 * (pr + 1) * ρ * (ρ + 1) := by linarith
    have hcomb : (2 * pr + 1) * (4 * ρ * (ρ + 1) - pr) ≤ 4 * (pr + 1) * ρ * (ρ + 1) :=
      hmul.trans hstep
    have hfact : pr * (4 * ρ * (ρ + 1) - (2 * pr + 1)) ≤ 0 := by linarith
    have hle0 : 4 * ρ * (ρ + 1) - (2 * pr + 1) ≤ 0 :=
      nonpos_of_mul_nonpos_right hfact (by linarith)
    linarith

set_option maxHeartbeats 2500000 in
theorem spectral_tutte_berge_bound {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hK2n : K.card ≤ 2 * n)
    (S : Finset (Finset (Fin n))) (m : ℕ) (V : Fin m → Finset (Finset (Fin n)))
    (hV_ne : ∀ c, (V c).Nonempty)
    (hV_sub : ∀ c, V c ⊆ K \ S)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B)
    (hTB : n + 1 ≤ ∑ c : Fin m, ((V c).card + 1) / 2)
    (hSum : ∑ c : Fin m, (V c).card + S.card = K.card) :
    ∃ (c₀ : Fin m) (p : ℕ),
      2 * r * r - 2 * r ≤ p ∧
      (∑ c ∈ Finset.univ.erase c₀, (V c).card) + p ≤ n ∧
      1 ≤ ∑ c ∈ Finset.univ.erase c₀, (V c).card ∧
      2 * p + 1 ≤ (V c₀).card ∧
      n + 1 ≤ ((V c₀).card + 1) / 2 + ∑ c ∈ Finset.univ.erase c₀, (V c).card ∧
      (V c₀).card + (∑ c ∈ Finset.univ.erase c₀, (V c).card) + S.card = K.card ∧
      4 * (r - 1) * (∑ c ∈ Finset.univ.erase c₀, (V c).card) ≤ 2 * r * p + r := by
  let S_mat (C : Finset (Finset (Fin n))) : Matrix C C ℝ := fun A B =>
    if A = B then (A.1.card : ℝ) - 1
    else if Disjoint A.1 B.1 then -1
    else 0
  let M_mat (C : Finset (Finset (Fin n))) : Matrix C C ℝ := fun A B =>
    S_mat C A B / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
  let scaleVec (C : Finset (Finset (Fin n))) (y : C → ℝ) : C → ℝ :=
    fun A => y A / Real.sqrt ((A.1.card : ℝ) - 1)

  have M_mat_isHermitian (C : Finset (Finset (Fin n))) :
      (M_mat C).IsHermitian := by
    ext A B
    rw [Matrix.conjTranspose_apply, star_trivial]
    dsimp [M_mat, S_mat]
    by_cases hAB : A = B
    · subst hAB; simp
    · have hBA : B ≠ A := Ne.symm hAB
      simp only [hAB, hBA, ite_false]
      by_cases hd : Disjoint A.1 B.1
      · simp [hd, hd.symm, mul_comm]
      · have hd' : ¬ Disjoint B.1 A.1 := fun h => hd h.symm
        simp [hd, hd']


  have scaleVec_quad_eq (C : Finset (Finset (Fin n))) (y : C → ℝ) :
      dotProduct (scaleVec C y) (S_mat C *ᵥ scaleVec C y) = dotProduct y (M_mat C *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, scaleVec, M_mat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    ring


  have quad_abs_le_S_mat (C : Finset (Finset (Fin n))) (v : C → ℝ) :
      dotProduct (fun A => |v A|) (S_mat C *ᵥ fun A => |v A|) ≤ dotProduct v (S_mat C *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_
    by_cases hAB : A = B
    · subst hAB
      have h1 : |v A| * (S_mat C A A * |v A|) = S_mat C A A * |v A| ^ 2 := by ring
      have h2 : v A * (S_mat C A A * v A) = S_mat C A A * (v A) ^ 2 := by ring
      rw [h1, h2, sq_abs]
    · have hS_le0 : S_mat C A B ≤ 0 := by
        dsimp [S_mat]
        rw [if_neg hAB]
        split_ifs <;> norm_num
      have habs : v A * v B ≤ |v A| * |v B| := by
        rw [← abs_mul]
        exact le_abs_self _
      have h1 : |v A| * (S_mat C A B * |v B|) = S_mat C A B * (|v A| * |v B|) := by ring
      have h2 : v A * (S_mat C A B * v B) = S_mat C A B * (v A * v B) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonpos_left habs hS_le0


  have component_M_identities (hr : 3 ≤ r) (C : Finset (Finset (Fin n)))
      (hsize : ∀ A ∈ C, r ≤ A.card) :
      let hM := M_mat_isHermitian C
      let W₁ : ℝ := ∑ A : C, ∑ B : C,
        if A ≠ B ∧ Disjoint A.1 B.1 then
          1 / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
        else 0
      let W₂ : ℝ := ∑ A : C, ∑ B : C,
        if A ≠ B ∧ Disjoint A.1 B.1 then
          1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
        else 0
      (∑ j : C, hM.eigenvalues j = (C.card : ℝ)) ∧
      (∑ j : C, (hM.eigenvalues j) ^ 2 = (C.card : ℝ) + W₂) ∧
      (dotProduct (fun _ : C => (1 : ℝ)) (M_mat C *ᵥ fun _ : C => (1 : ℝ)) = (C.card : ℝ) - W₁) ∧
      (((r - 1 : ℕ) : ℝ) * W₂ ≤ W₁) := by
    intro hM W₁ W₂
    have hd_ge : ∀ A : C, ((r - 1 : ℕ) : ℝ) ≤ (A.1.card : ℝ) - 1 := by
      intro A
      have h1 : r ≤ A.1.card := hsize A.1 A.2
      have h2 : (r : ℝ) ≤ (A.1.card : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp; linarith
    have hd_pos : ∀ A : C, 0 < (A.1.card : ℝ) - 1 := by
      intro A
      have h1 := hd_ge A
      have h2 : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r - 1 by omega)
      linarith
    have hdiag1 : ∀ A : C, M_mat C A A = 1 := by
      intro A
      dsimp [M_mat, S_mat]
      rw [if_pos rfl, Real.mul_self_sqrt (hd_pos A).le, div_self (hd_pos A).ne']
    refine ⟨?_, ?_, ?_, ?_⟩
    · have htr : Matrix.trace (M_mat C) = ∑ j : C, hM.eigenvalues j := by
        simpa using hM.trace_eq_sum_eigenvalues
      rw [← htr]
      simp only [Matrix.trace, Matrix.diag, hdiag1, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_univ, Fintype.card_coe]
    · rw [← hermitian_sum_sq_entries_eq_sum_sq_eigs hM]
      have hterm : ∀ A B : C, (M_mat C A B) ^ 2 = (if A = B then (1 : ℝ) else 0) +
          (if A ≠ B ∧ Disjoint A.1 B.1 then
            1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
          else 0) := by
        intro A B
        by_cases hAB : A = B
        · subst hAB; rw [hdiag1 A]; simp
        · rw [if_neg hAB, zero_add]
          dsimp [M_mat, S_mat]
          rw [if_neg hAB]
          by_cases hd : Disjoint A.1 B.1
          · rw [if_pos hd, if_pos ⟨hAB, hd⟩]
            simp only [div_pow, neg_sq, one_pow, mul_pow,
              Real.sq_sqrt (hd_pos A).le, Real.sq_sqrt (hd_pos B).le]
          · rw [if_neg hd, if_neg (fun h => hd h.2)]
            simp
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_coe]
      rfl
    · have hterm : ∀ A B : C, M_mat C A B = (if A = B then (1 : ℝ) else 0) -
          (if A ≠ B ∧ Disjoint A.1 B.1 then
            1 / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
          else 0) := by
        intro A B
        by_cases hAB : A = B
        · subst hAB; rw [hdiag1 A]; simp
        · rw [if_neg hAB, zero_sub]
          dsimp [M_mat, S_mat]
          rw [if_neg hAB]
          by_cases hd : Disjoint A.1 B.1
          · rw [if_pos hd, if_pos ⟨hAB, hd⟩, neg_div]
          · rw [if_neg hd, if_neg (fun h => hd h.2)]
            simp
      simp only [dotProduct, Matrix.mulVec, one_mul, mul_one, hterm, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_coe]
      rfl
    · dsimp [W₁, W₂]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun B _ => ?_
      by_cases h : A ≠ B ∧ Disjoint A.1 B.1
      · rw [if_pos h, if_pos h]
        have hc_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r - 1 by omega)
        set cr : ℝ := ((r - 1 : ℕ) : ℝ)
        have hAc : cr ≤ (A.1.card : ℝ) - 1 := hd_ge A
        have hBc : cr ≤ (B.1.card : ℝ) - 1 := hd_ge B
        have hsA : 0 < Real.sqrt ((A.1.card : ℝ) - 1) := Real.sqrt_pos.mpr (hd_pos A)
        have hsB : 0 < Real.sqrt ((B.1.card : ℝ) - 1) := Real.sqrt_pos.mpr (hd_pos B)
        have hs_pos : 0 < Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1) :=
          mul_pos hsA hsB
        have hprod_ge : cr ≤ Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1) := by
          have hsq : cr ^ 2 ≤ ((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1) := by nlinarith
          have hsr := Real.sqrt_le_sqrt hsq
          rw [Real.sqrt_sq hc_pos.le, Real.sqrt_mul (hd_pos A).le] at hsr
          exact hsr
        have hden : ((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1) =
            (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (hd_pos A).le, Real.sq_sqrt (hd_pos B).le]
        rw [hden, mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hs_pos) hs_pos]
        nlinarith
      · rw [if_neg h, if_neg h, mul_zero]


  have case0_pos_ge (hr : 3 ≤ r) (C : Finset (Finset (Fin n)))
      (hCne : C.Nonempty) (hsize : ∀ A ∈ C, r ≤ A.card)
      (heig_ge0 : ∀ j : C, 0 ≤ (M_mat_isHermitian C).eigenvalues j) :
      (C.card + 1) / 2 ≤ (Finset.univ.filter (fun j : C => 0 < (M_mat_isHermitian C).eigenvalues j)).card := by
    set hM := M_mat_isHermitian C
    set posSet : Finset C := Finset.univ.filter (fun j : C => 0 < hM.eigenvalues j)
    obtain ⟨htr1_all, htr2_all, h1M1, hW2_le⟩ := component_M_identities hr C hsize
    set W₁ : ℝ := ∑ A : C, ∑ B : C,
      if A ≠ B ∧ Disjoint A.1 B.1 then
        1 / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
      else 0
    set W₂ : ℝ := ∑ A : C, ∑ B : C,
      if A ≠ B ∧ Disjoint A.1 B.1 then
        1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
      else 0
    have hray : 0 ≤ (C.card : ℝ) - W₁ := by
      rw [← h1M1]
      have h := hermitian_quad_ge_of_eigs_ge hM heig_ge0 (fun _ : C => (1 : ℝ))
      simpa using h
    have h2W2 : 2 * W₂ ≤ W₁ := by
      have hcr2 : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r - 1 by omega)
      have hW2_nn : 0 ≤ W₂ := Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ => by
        split_ifs
        · have hA : (1 : ℝ) ≤ (A.1.card : ℝ) := by exact_mod_cast (show 1 ≤ A.1.card by have := hsize A.1 A.2; omega)
          have hB : (1 : ℝ) ≤ (B.1.card : ℝ) := by exact_mod_cast (show 1 ≤ B.1.card by have := hsize B.1 B.2; omega)
          exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
        · exact le_rfl
      nlinarith
    have htr1 : ∑ j ∈ posSet, hM.eigenvalues j = (C.card : ℝ) := by
      rw [← htr1_all]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjn => ?_
      simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjn
      linarith [heig_ge0 j]
    have htr2 : ∑ j ∈ posSet, (hM.eigenvalues j) ^ 2 = (C.card : ℝ) + W₂ := by
      rw [← htr2_all]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjn => ?_
      simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjn
      have h0 : hM.eigenvalues j = 0 := le_antisymm hjn (heig_ge0 j)
      simp [h0]
    have hcs := sq_sum_le_card_mul_sum_sq posSet hM.eigenvalues
    rw [htr1, htr2] at hcs
    have hk_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hCne
    have h32 : 2 * (C.card : ℝ) ≤ 3 * (posSet.card : ℝ) := by nlinarith
    have h32_nat : 2 * C.card ≤ 3 * posSet.card := by exact_mod_cast h32
    have hk1 : 1 ≤ C.card := Finset.card_pos.mpr hCne
    omega

  have case1_disc_ge (hr : 3 ≤ r) (C : Finset (Finset (Fin n)))
      (hsize : ∀ A ∈ C, r ≤ A.card)
      (j₀ : C)
      (hj₀_neg : (M_mat_isHermitian C).eigenvalues j₀ < 0)
      (hother_nn : ∀ j : C, j ≠ j₀ → 0 ≤ (M_mat_isHermitian C).eigenvalues j)
      (hk_ge : 2 * (Finset.univ.filter (fun j : C => 0 < (M_mat_isHermitian C).eigenvalues j)).card + 1 ≤ C.card) :
      2 * r * r - 2 * r ≤ (Finset.univ.filter (fun j : C => 0 < (M_mat_isHermitian C).eigenvalues j)).card := by
    set hM := M_mat_isHermitian C
    set posSet : Finset C := Finset.univ.filter (fun j : C => 0 < hM.eigenvalues j)
    set p : ℕ := posSet.card
    set k : ℕ := C.card
    set μ₁ : ℝ := -hM.eigenvalues j₀
    have hμ₁_pos : 0 < μ₁ := by dsimp [μ₁]; linarith
    obtain ⟨htr1_all, htr2_all, h1M1, hW2_le⟩ := component_M_identities hr C hsize
    set W₁ : ℝ := ∑ A : C, ∑ B : C,
      if A ≠ B ∧ Disjoint A.1 B.1 then
        1 / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
      else 0
    set W₂ : ℝ := ∑ A : C, ∑ B : C,
      if A ≠ B ∧ Disjoint A.1 B.1 then
        1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
      else 0
    have heig_ge : ∀ j : C, -μ₁ ≤ hM.eigenvalues j := by
      intro j
      by_cases hj : j = j₀
      · subst hj; dsimp [μ₁]; linarith
      · linarith [hother_nn j hj]
    have hray : -μ₁ * (k : ℝ) ≤ (k : ℝ) - W₁ := by
      rw [← h1M1]
      have h := hermitian_quad_ge_of_eigs_ge hM heig_ge (fun _ : C => (1 : ℝ))
      have h11 : dotProduct (fun _ : C => (1 : ℝ)) (fun _ : C => (1 : ℝ)) = (k : ℝ) := by
        simp [dotProduct, k]
      rwa [h11] at h
    have hW1_le : W₁ ≤ (k : ℝ) + (k : ℝ) * μ₁ := by linarith
    have hpos_sub : posSet ⊆ Finset.univ.erase j₀ := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨fun hEq => ?_, Finset.mem_univ j⟩
      subst hEq
      have := (Finset.mem_filter.mp hj).2
      linarith
    have htr1 : ∑ j ∈ posSet, hM.eigenvalues j = (k : ℝ) + μ₁ := by
      have hsplit : ∑ j : C, hM.eigenvalues j =
          hM.eigenvalues j₀ + ∑ j ∈ Finset.univ.erase j₀, hM.eigenvalues j :=
        (Finset.add_sum_erase Finset.univ hM.eigenvalues (Finset.mem_univ j₀)).symm
      have heq : ∑ j ∈ Finset.univ.erase j₀, hM.eigenvalues j = ∑ j ∈ posSet, hM.eigenvalues j := by
        symm
        refine Finset.sum_subset hpos_sub fun j hj hjn => ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjn
        linarith [hother_nn j hne]
      rw [heq] at hsplit
      dsimp [μ₁]; linarith
    have htr2 : ∑ j ∈ posSet, (hM.eigenvalues j) ^ 2 = (k : ℝ) + W₂ - μ₁ ^ 2 := by
      have hsplit : ∑ j : C, (hM.eigenvalues j) ^ 2 =
          (hM.eigenvalues j₀) ^ 2 + ∑ j ∈ Finset.univ.erase j₀, (hM.eigenvalues j) ^ 2 :=
        (Finset.add_sum_erase Finset.univ (fun j => (hM.eigenvalues j) ^ 2) (Finset.mem_univ j₀)).symm
      have heq : ∑ j ∈ Finset.univ.erase j₀, (hM.eigenvalues j) ^ 2 =
          ∑ j ∈ posSet, (hM.eigenvalues j) ^ 2 := by
        symm
        refine Finset.sum_subset hpos_sub fun j hj hjn => ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjn
        have h0 : hM.eigenvalues j = 0 := le_antisymm hjn (hother_nn j hne)
        simp [h0]
      rw [heq] at hsplit
      have hsq : (hM.eigenvalues j₀) ^ 2 = μ₁ ^ 2 := by dsimp [μ₁]; ring
      linarith
    have hp_ge1 : 1 ≤ p := by
      by_contra hp0
      have hpe : posSet = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hpe, Finset.sum_empty] at htr1
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hcs := sq_sum_le_card_mul_sum_sq posSet hM.eigenvalues
    rw [htr1, htr2] at hcs
    let c_nat : ℕ := r - 1
    have hc_ge2 : 2 ≤ c_nat := by omega
    let lam : ℝ := (c_nat : ℝ) * μ₁
    have hineq : ((c_nat : ℝ) * k + lam) ^ 2 ≤
        (p : ℝ) * ((c_nat : ℝ) ^ 2 * k + (c_nat : ℝ) * k + (k : ℝ) * lam - lam ^ 2) := by
      have hc_pos : (0 : ℝ) < (c_nat : ℝ) := by exact_mod_cast (show 0 < c_nat by omega)
      have hcs_mul : (c_nat : ℝ) ^ 2 * ((k : ℝ) + μ₁) ^ 2 ≤
          (c_nat : ℝ) ^ 2 * ((p : ℝ) * ((k : ℝ) + W₂ - μ₁ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      have hw_bound : (c_nat : ℝ) ^ 2 * W₂ ≤ (c_nat : ℝ) * (k : ℝ) + (k : ℝ) * lam := by
        have h1 : (c_nat : ℝ) * ((c_nat : ℝ) * W₂) ≤ (c_nat : ℝ) * W₁ :=
          mul_le_mul_of_nonneg_left hW2_le hc_pos.le
        have h2 : (c_nat : ℝ) * W₁ ≤ (c_nat : ℝ) * ((k : ℝ) + (k : ℝ) * μ₁) :=
          mul_le_mul_of_nonneg_left hW1_le hc_pos.le
        dsimp [lam]; nlinarith
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hlhs : ((c_nat : ℝ) * k + lam) ^ 2 = (c_nat : ℝ) ^ 2 * ((k : ℝ) + μ₁) ^ 2 := by
        dsimp [lam]; ring
      have hrhs_diff :
          (p : ℝ) * ((c_nat : ℝ) ^ 2 * k + (c_nat : ℝ) * k + (k : ℝ) * lam - lam ^ 2) -
          (c_nat : ℝ) ^ 2 * ((p : ℝ) * ((k : ℝ) + W₂ - μ₁ ^ 2)) =
          (p : ℝ) * ((c_nat : ℝ) * (k : ℝ) + (k : ℝ) * lam - (c_nat : ℝ) ^ 2 * W₂) := by
        dsimp [lam]; ring
      nlinarith
    have hdisc := spectral_discriminant_bound c_nat p k lam hc_ge2 hp_ge1 hk_ge hineq
    have hc_eq : c_nat + 1 = r := by dsimp [c_nat]; omega
    rw [hc_eq] at hdisc
    have h2rr : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
    have h4eq : 4 * (r - 1) * r = 2 * (2 * r * r - 2 * r) := by
      zify [h2rr, (show 1 ≤ r by omega)]; ring
    dsimp [c_nat] at hdisc
    omega


  have gram_identity {K : Finset (Finset (Fin n))}
      (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
      {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
      (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
      (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
      (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B)
      (x : (c : Fin m) → V c → ℝ) :
      ∑ i : Fin n, (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) ^ 2 =
        (∑ c : Fin m, ∑ A : V c, x c A) ^ 2 +
          ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) := by
    have hinter_eq : ∀ (c₁ : Fin m) (A : V c₁) (c₂ : Fin m) (B : V c₂),
        (∑ i : Fin n, (if i ∈ A.1 then (1 : ℝ) else 0) * (if i ∈ B.1 then (1 : ℝ) else 0)) =
          1 + (if h : c₁ = c₂ then S_mat (V c₁) A (h ▸ B) else 0) := by
      intro c₁ A c₂ B
      have hcard_inter :
          (∑ i : Fin n, (if i ∈ A.1 then (1 : ℝ) else 0) * (if i ∈ B.1 then (1 : ℝ) else 0)) =
            ((A.1 ∩ B.1).card : ℝ) := by
        have h1 : ∀ i : Fin n,
            (if i ∈ A.1 then (1 : ℝ) else 0) * (if i ∈ B.1 then (1 : ℝ) else 0) =
              if i ∈ A.1 ∩ B.1 then 1 else 0 := by
          intro i
          by_cases h1 : i ∈ A.1 <;> by_cases h2 : i ∈ B.1 <;> simp [h1, h2]
        simp_rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hcard_inter]
      by_cases hc : c₁ = c₂
      · subst hc
        simp only [S_mat]
        by_cases hAB : A = B
        · subst hAB; simp
        · simp only [hAB, ite_false]
          by_cases hd : Disjoint A.1 B.1
          · simp [hd, Finset.disjoint_iff_inter_eq_empty.mp hd]
          · simp only [hd, ite_false]
            have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
            have hle1 : (A.1 ∩ B.1).card ≤ 1 := hlin A.1 (hVK c₁ A.1 A.2) B.1 (hVK c₁ B.1 B.2) hne
            have hge1 : 1 ≤ (A.1 ∩ B.1).card :=
              Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hd)
            have h1 : (A.1 ∩ B.1).card = 1 := by omega
            simp [h1]
      · simp only [dif_neg hc, add_zero]
        have hne : A.1 ≠ B.1 := fun hEq =>
          Finset.disjoint_left.mp (hV_disj c₁ c₂ hc) A.2 (hEq ▸ B.2)
        have hnd : ¬ Disjoint A.1 B.1 := hV_meet c₁ c₂ hc A.1 A.2 B.1 B.2
        have hle1 : (A.1 ∩ B.1).card ≤ 1 := hlin A.1 (hVK c₁ A.1 A.2) B.1 (hVK c₂ B.1 B.2) hne
        have hge1 : 1 ≤ (A.1 ∩ B.1).card :=
          Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd)
        have h1 : (A.1 ∩ B.1).card = 1 := by omega
        simp [h1]
    -- Expand LHS using sigma type for clean double-sum exchange
    let I := Σ c : Fin m, V c
    let xv (p : I) : ℝ := x p.1 p.2
    have hL : ∑ i : Fin n, (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) ^ 2 =
        ∑ p : I, ∑ q : I, xv p * xv q *
          (∑ i : Fin n, (if i ∈ p.2.1 then (1 : ℝ) else 0) * (if i ∈ q.2.1 then (1 : ℝ) else 0)) := by
      have hflat : ∀ i : Fin n, (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) =
          ∑ p : I, xv p * (if i ∈ p.2.1 then 1 else 0) :=
        fun i => (Fintype.sum_sigma (fun p : I => xv p * (if i ∈ p.2.1 then (1 : ℝ) else 0))).symm
      simp_rw [hflat, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hL]
    have hinner : ∀ p q : I,
        xv p * xv q *
          (∑ i : Fin n, (if i ∈ p.2.1 then (1 : ℝ) else 0) * (if i ∈ q.2.1 then (1 : ℝ) else 0)) =
        xv p * xv q + xv p * xv q * (if h : p.1 = q.1 then S_mat (V p.1) p.2 (h ▸ q.2) else 0) := by
      intro p q
      rw [hinter_eq p.1 p.2 q.1 q.2, mul_add, mul_one]
    simp_rw [hinner, Finset.sum_add_distrib]
    congr 1
    · have hsum_flat : (∑ c : Fin m, ∑ A : V c, x c A) = ∑ p : I, xv p :=
        (Fintype.sum_sigma xv).symm
      rw [hsum_flat, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Fintype.sum_sigma]
      have hcollapse : ∀ c₂ : Fin m,
          (∑ B : V c₂, xv ⟨c₁, A⟩ * xv ⟨c₂, B⟩ *
            (if h : c₁ = c₂ then S_mat (V c₁) A (h ▸ B) else 0)) =
            if c₂ = c₁ then ∑ B : V c₁, x c₁ A * (S_mat (V c₁) A B * x c₁ B) else 0 := by
        intro c₂
        by_cases hc : c₂ = c₁
        · subst c₂
          simp only [ite_true, ↓reduceDIte, xv]
          refine Finset.sum_congr rfl fun B _ => by ring
        · have hc' : c₁ ≠ c₂ := Ne.symm hc
          rw [if_neg hc]
          refine Finset.sum_eq_zero fun B _ => ?_
          rw [dif_neg hc', mul_zero]
      rw [Finset.sum_congr rfl fun c₂ _ => hcollapse c₂]
      rw [Finset.sum_ite_eq' Finset.univ c₁]
      simp only [Finset.mem_univ, ite_true]


  have sum_pos_eigs_le_n {K : Finset (Finset (Fin n))}
      (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
      {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
      (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
      (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
      (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B) :
      ∑ c : Fin m, (Finset.univ.filter (fun j : V c => 0 < (M_mat_isHermitian (V c)).eigenvalues j)).card ≤ n := by
    let posSet (c : Fin m) : Finset (V c) :=
      Finset.univ.filter (fun j : V c => 0 < (M_mat_isHermitian (V c)).eigenvalues j)
    let Idx := Σ c : Fin m, {j : V c // j ∈ posSet c}
    let Tvec (idx : Idx) (i : Fin n) : ℝ :=
      ∑ A : V idx.1,
        scaleVec (V idx.1) (⇑((M_mat_isHermitian (V idx.1)).eigenvectorBasis idx.2.1)) A *
          (if i ∈ A.1 then 1 else 0)
    have hli : LinearIndependent ℝ Tvec := by
      rw [Fintype.linearIndependent_iff]
      intro g hrel
      let coeff (c : Fin m) (j : V c) : ℝ :=
        if hj : j ∈ posSet c then g ⟨c, ⟨j, hj⟩⟩ else 0
      let y (c : Fin m) : V c → ℝ :=
        ∑ j : V c, coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)
      let x (c : Fin m) : V c → ℝ := scaleVec (V c) (y c)
      have hinc_eq : ∀ i : Fin n,
          (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) =
            ∑ idx : Idx, g idx * Tvec idx i := by
        intro i
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp_rw [Tvec, Finset.mul_sum]
        have hcomm :
            (∑ j : {j : V c // j ∈ posSet c}, ∑ A : V c,
              g ⟨c, j⟩ * (scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j.1)) A *
                (if i ∈ A.1 then 1 else 0))) =
            ∑ A : V c, ∑ j : {j : V c // j ∈ posSet c},
              g ⟨c, j⟩ * (scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j.1)) A *
                (if i ∈ A.1 then 1 else 0)) := Finset.sum_comm
        rw [hcomm]
        refine Finset.sum_congr rfl fun A _ => ?_
        have hxA : x c A = ∑ j : {j : V c // j ∈ posSet c},
            g ⟨c, j⟩ * scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j.1)) A := by
          dsimp [x, scaleVec, y]
          rw [Finset.sum_apply, Finset.sum_div]
          have hsub_eq : ∑ j : V c, (coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)) A /
              Real.sqrt ((A.1.card : ℝ) - 1) =
              ∑ j ∈ posSet c, (coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)) A /
                Real.sqrt ((A.1.card : ℝ) - 1) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjn => ?_
            simp [coeff, hjn]
          change (∑ j : V c, (coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)) A /
              Real.sqrt ((A.1.card : ℝ) - 1)) = _
          rw [hsub_eq, ← Finset.sum_coe_sort (posSet c)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [coeff, j.2, dif_pos, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
        rw [hxA, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hinc0 : ∀ i : Fin n, ∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0) = 0 := by
        intro i
        rw [hinc_eq i]
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hrel i
      have hgr := gram_identity hlin V hVK hV_disj hV_meet x
      simp only [hinc0, sq, mul_zero, Finset.sum_const_zero] at hgr
      have hsum_quad : ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) =
          ∑ c : Fin m, ∑ j : V c, (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [scaleVec_quad_eq (V c) (y c)]
        exact hermitian_quad_lincomb (M_mat_isHermitian (V c)) (coeff c)
      have hterm_nn : ∀ c : Fin m, ∀ j : V c,
          0 ≤ (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 := by
        intro c j
        by_cases hj : j ∈ posSet c
        · exact mul_nonneg ((Finset.mem_filter.mp hj).2).le (sq_nonneg _)
        · simp [coeff, hj]
      have hsum0 : ∑ c : Fin m, ∑ j : V c, (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 = 0 := by
        have hnn : 0 ≤ ∑ c : Fin m, ∑ j : V c, (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 :=
          Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun j _ => hterm_nn c j
        have hsq : 0 ≤ (∑ c : Fin m, ∑ A : V c, x c A) * (∑ c : Fin m, ∑ A : V c, x c A) :=
          mul_self_nonneg _
        rw [hsum_quad] at hgr
        linarith
      intro idx
      rcases idx with ⟨c, ⟨j, hj⟩⟩
      have hc0 : ∑ j' : V c, (M_mat_isHermitian (V c)).eigenvalues j' * (coeff c j') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun c' _ =>
          Finset.sum_nonneg fun j' _ => hterm_nn c' j').mp hsum0 c (Finset.mem_univ c)
      have hj0 : (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hterm_nn c j').mp hc0 j (Finset.mem_univ j)
      have heig : 0 < (M_mat_isHermitian (V c)).eigenvalues j := (Finset.mem_filter.mp hj).2
      have hcj0 : coeff c j = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hj0).resolve_left heig.ne')
      simpa [coeff, hj] using hcj0
    have hcard := hli.fintype_card_le_finrank
    simpa only [Idx, Fintype.card_sigma, Fintype.card_coe, Module.finrank_fin_fun] using hcard


  have sum_neg_eigs_le_one {K : Finset (Finset (Fin n))}
      (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
      {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
      (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
      (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
      (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B) :
      ∑ c : Fin m, (Finset.univ.filter (fun j : V c => (M_mat_isHermitian (V c)).eigenvalues j < 0)).card ≤ 1 := by
    let negSet (c : Fin m) : Finset (V c) :=
      Finset.univ.filter (fun j : V c => (M_mat_isHermitian (V c)).eigenvalues j < 0)
    have hpsd : ∀ x : (c : Fin m) → V c → ℝ,
        0 ≤ (∑ c : Fin m, ∑ A : V c, x c A) ^ 2 +
              ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) := by
      intro x
      rw [← gram_identity hlin V hVK hV_disj hV_meet x]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_contra hgt1
    push Not at hgt1
    let NegIdx := Σ c : Fin m, {j : V c // j ∈ negSet c}
    have hcard_gt : 1 < Fintype.card NegIdx := by
      have hEq : Fintype.card NegIdx = ∑ c : Fin m, (negSet c).card := by
        simp [NegIdx, Fintype.card_sigma, Fintype.card_coe]
      rw [hEq]
      exact hgt1
    obtain ⟨idx₁, idx₂, hne⟩ := Fintype.exists_pair_of_one_lt_card hcard_gt
    rcases idx₁ with ⟨c₁, ⟨j₁, hj₁⟩⟩
    rcases idx₂ with ⟨c₂, ⟨j₂, hj₂⟩⟩
    have hlam₁ : (M_mat_isHermitian (V c₁)).eigenvalues j₁ < 0 := (Finset.mem_filter.mp hj₁).2
    have hlam₂ : (M_mat_isHermitian (V c₂)).eigenvalues j₂ < 0 := (Finset.mem_filter.mp hj₂).2
    let v₁ : V c₁ → ℝ := scaleVec (V c₁) (⇑((M_mat_isHermitian (V c₁)).eigenvectorBasis j₁))
    let v₂ : V c₂ → ℝ := scaleVec (V c₂) (⇑((M_mat_isHermitian (V c₂)).eigenvectorBasis j₂))
    let s₁ : ℝ := ∑ A : V c₁, v₁ A
    let s₂ : ℝ := ∑ A : V c₂, v₂ A
    -- Choose (α, β) ≠ (0, 0) with α*s₁ + β*s₂ = 0
    have hex_ab : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ α * s₁ + β * s₂ = 0 := by
      by_cases hs : s₁ = 0 ∧ s₂ = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hs.1, hs.2]⟩
      · refine ⟨s₂, -s₁, ?_, by ring⟩
        by_contra hboth
        push Not at hboth
        exact hs ⟨by linarith, hboth.1⟩
    obtain ⟨α, β, hab, hzero⟩ := hex_ab
    by_cases hc : c₁ = c₂
    · subst hc
      have hjne : j₁ ≠ j₂ := by
        intro hEq; subst hEq; exact hne rfl
      let coeff : V c₁ → ℝ := fun j => (if j = j₁ then α else 0) + (if j = j₂ then β else 0)
      let x : (c : Fin m) → V c → ℝ := fun c =>
        if h : c = c₁ then h ▸ scaleVec (V c₁) (∑ j : V c₁, coeff j • ⇑((M_mat_isHermitian (V c₁)).eigenvectorBasis j)) else 0
      have hvec_eq : scaleVec (V c₁) (∑ j : V c₁, coeff j • ⇑((M_mat_isHermitian (V c₁)).eigenvectorBasis j)) =
          fun A => α * v₁ A + β * v₂ A := by
        ext A
        dsimp [scaleVec, v₁, v₂, coeff]
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, add_mul, ite_mul, zero_mul,
          Finset.sum_add_distrib, Finset.sum_ite_eq', ite_true, Finset.mem_attach]
        ring
      have hx_sum : ∑ c : Fin m, ∑ A : V c, x c A = 0 := by
        rw [Finset.sum_eq_single c₁ (fun c _ hnc => by simp [x, hnc]) (fun h => (h (Finset.mem_univ _)).elim)]
        simp only [x, dif_pos rfl, hvec_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
        exact hzero
      have hx_quad : ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) < 0 := by
        rw [Finset.sum_eq_single c₁ (fun c _ hnc => by simp [x, hnc]) (fun h => (h (Finset.mem_univ _)).elim)]
        simp only [x, dif_pos rfl]
        rw [scaleVec_quad_eq, hermitian_quad_lincomb]
        have hterm : ∀ j : V c₁, (M_mat_isHermitian (V c₁)).eigenvalues j * (coeff j) ^ 2 =
            (if j = j₁ then (M_mat_isHermitian (V c₁)).eigenvalues j₁ * α ^ 2 else 0) +
            (if j = j₂ then (M_mat_isHermitian (V c₁)).eigenvalues j₂ * β ^ 2 else 0) := by
          intro j
          by_cases h1 : j = j₁
          · subst h1; simp [coeff, hjne]
          · by_cases h2 : j = j₂
            · subst h2; simp [coeff, h1]
            · simp [coeff, h1, h2]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rcases hab with ha | hb
        · have h1 := mul_neg_of_neg_of_pos hlam₁ (sq_pos_of_ne_zero ha)
          have h2 := mul_nonpos_of_nonpos_of_nonneg hlam₂.le (sq_nonneg β)
          linarith
        · have h1 := mul_nonpos_of_nonpos_of_nonneg hlam₁.le (sq_nonneg α)
          have h2 := mul_neg_of_neg_of_pos hlam₂ (sq_pos_of_ne_zero hb)
          linarith
      have hbad := hpsd x
      rw [hx_sum] at hbad
      linarith
    · -- Distinct components c1 != c2
      let x : (c : Fin m) → V c → ℝ := fun c =>
        if h1 : c = c₁ then h1 ▸ (α • v₁)
        else if h2 : c = c₂ then h2 ▸ (β • v₂)
        else 0
      have hx_sum : ∑ c : Fin m, ∑ A : V c, x c A = 0 := by
        have hterm : ∀ c : Fin m, (∑ A : V c, x c A) =
            (if c = c₁ then α * s₁ else 0) + (if c = c₂ then β * s₂ else 0) := by
          intro c
          by_cases h1 : c = c₁
          · subst h1; simp [x, hc, s₁, ← Finset.mul_sum]
          · by_cases h2 : c = c₂
            · subst h2; simp [x, h1, s₂, ← Finset.mul_sum]
            · simp [x, h1, h2]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact hzero
      have hquad_v : ∀ (c : Fin m) (j : V c),
          dotProduct (scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)))
            (S_mat (V c) *ᵥ scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j))) =
          (M_mat_isHermitian (V c)).eigenvalues j := by
        intro c j
        rw [scaleVec_quad_eq, (M_mat_isHermitian (V c)).mulVec_eigenvectorBasis j,
          dotProduct_smul, eigvec_ortho (M_mat_isHermitian (V c)) j j]
        simp
      have hx_quad : ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) < 0 := by
        have hterm : ∀ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) =
            (if c = c₁ then (M_mat_isHermitian (V c₁)).eigenvalues j₁ * α ^ 2 else 0) +
            (if c = c₂ then (M_mat_isHermitian (V c₂)).eigenvalues j₂ * β ^ 2 else 0) := by
          intro c
          by_cases h1 : c = c₁
          · subst c
            simp only [ite_true, if_neg hc, add_zero, x, dif_pos rfl]
            rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hquad_v c₁ j₁]
            simp only [smul_eq_mul]; ring
          · by_cases h2 : c = c₂
            · subst c
              simp only [if_neg h1, ite_true, zero_add, x, dif_neg h1, ↓reduceDIte]
              rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hquad_v c₂ j₂]
              simp only [smul_eq_mul]; ring
            · simp [x, h1, h2]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rcases hab with ha | hb
        · have h1 := mul_neg_of_neg_of_pos hlam₁ (sq_pos_of_ne_zero ha)
          have h2 := mul_nonpos_of_nonpos_of_nonneg hlam₂.le (sq_nonneg β)
          linarith
        · have h1 := mul_nonpos_of_nonpos_of_nonneg hlam₁.le (sq_nonneg α)
          have h2 := mul_neg_of_neg_of_pos hlam₂ (sq_pos_of_ne_zero hb)
          linarith
      have hbad := hpsd x
      rw [hx_sum] at hbad
      linarith


  have other_component_strictly_pos (hr : 3 ≤ r) {K : Finset (Finset (Fin n))}
      (hsize : ∀ A ∈ K, r ≤ A.card)
      (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
      {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
      (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
      (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
      (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B)
      (c₀ : Fin m) (j₀ : V c₀)
      (hj₀_neg : (M_mat_isHermitian (V c₀)).eigenvalues j₀ < 0)
      (c : Fin m) (hcne : c ≠ c₀)
      (hc_nn : ∀ j : V c, 0 ≤ (M_mat_isHermitian (V c)).eigenvalues j) :
      ∀ j : V c, 0 < (M_mat_isHermitian (V c)).eigenvalues j := by
    have hd_pos : ∀ (c' : Fin m) (A : V c'), 0 < (A.1.card : ℝ) - 1 := by
      intro c' A
      have h1 : (r : ℝ) ≤ (A.1.card : ℝ) := by exact_mod_cast hsize A.1 (hVK c' A.1 A.2)
      have h2 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hpsd : ∀ x : (c' : Fin m) → V c' → ℝ,
        0 ≤ (∑ c' : Fin m, ∑ A : V c', x c' A) ^ 2 +
              ∑ c' : Fin m, dotProduct (x c') (S_mat (V c') *ᵥ x c') := by
      intro x
      rw [← gram_identity hlin V hVK hV_disj hV_meet x]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    intro j
    by_contra hle0
    push Not at hle0
    have heq0 : (M_mat_isHermitian (V c)).eigenvalues j = 0 := le_antisymm hle0 (hc_nn j)
    let z : V c → ℝ := scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j))
    let w : V c₀ → ℝ := scaleVec (V c₀) (⇑((M_mat_isHermitian (V c₀)).eigenvectorBasis j₀))
    let az : V c → ℝ := fun A => |z A|
    let aw : V c₀ → ℝ := fun A => |w A|
    have hz_quad : dotProduct z (S_mat (V c) *ᵥ z) = 0 := by
      rw [scaleVec_quad_eq, (M_mat_isHermitian (V c)).mulVec_eigenvectorBasis j, heq0,
        zero_smul, dotProduct_zero]
    have hw_quad : dotProduct w (S_mat (V c₀) *ᵥ w) < 0 := by
      rw [scaleVec_quad_eq, (M_mat_isHermitian (V c₀)).mulVec_eigenvectorBasis j₀,
        dotProduct_smul, eigvec_ortho (M_mat_isHermitian (V c₀)) j₀ j₀]
      simpa using hj₀_neg
    have haz_quad : dotProduct az (S_mat (V c) *ᵥ az) ≤ 0 := (quad_abs_le_S_mat (V c) z).trans hz_quad.le
    have haw_quad : dotProduct aw (S_mat (V c₀) *ᵥ aw) < 0 :=
      lt_of_le_of_lt (quad_abs_le_S_mat (V c₀) w) hw_quad
    have hsum_pos : ∀ (c' : Fin m) (j' : V c'),
        0 < ∑ A : V c', |scaleVec (V c') (⇑((M_mat_isHermitian (V c')).eigenvectorBasis j')) A| := by
      intro c' j'
      have hnz : ∃ A : V c', scaleVec (V c') (⇑((M_mat_isHermitian (V c')).eigenvectorBasis j')) A ≠ 0 := by
        by_contra hall0
        push Not at hall0
        have hortho := eigvec_ortho (M_mat_isHermitian (V c')) j' j'
        have hb0 : ∀ A : V c', ⇑((M_mat_isHermitian (V c')).eigenvectorBasis j') A = 0 := by
          intro A
          have hA := hall0 A
          dsimp [scaleVec] at hA
          exact (div_eq_zero_iff.mp hA).resolve_right (Real.sqrt_pos.mpr (hd_pos c' A)).ne'
        simp [dotProduct, hb0] at hortho
      obtain ⟨A, hA⟩ := hnz
      exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨A, Finset.mem_univ A, abs_pos.mpr hA⟩
    let Saz : ℝ := ∑ A : V c, az A
    let Saw : ℝ := ∑ A : V c₀, aw A
    have hSaz_pos : 0 < Saz := hsum_pos c j
    let u : (c' : Fin m) → V c' → ℝ := fun c' =>
      if h1 : c' = c₀ then h1 ▸ (Saz • aw)
      else if h2 : c' = c then h2 ▸ ((-Saw) • az)
      else 0
    have hu_sum0 : ∑ c' : Fin m, ∑ A : V c', u c' A = 0 := by
      have hterm : ∀ c' : Fin m, (∑ A : V c', u c' A) =
          (if c' = c₀ then Saz * Saw else 0) + (if c' = c then (-Saw) * Saz else 0) := by
        intro c'
        by_cases h1 : c' = c₀
        · subst c'
          simp only [ite_true, if_neg hcne.symm, add_zero, u, dif_pos rfl, Pi.smul_apply, smul_eq_mul,
            ← Finset.mul_sum]
          rfl
        · by_cases h2 : c' = c
          · subst c'
            simp only [if_neg h1, ite_true, zero_add, u, dif_neg h1, ↓reduceDIte, Pi.smul_apply,
              smul_eq_mul, ← Finset.mul_sum]
            rfl
          · simp [u, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hu_quad_neg : ∑ c' : Fin m, dotProduct (u c') (S_mat (V c') *ᵥ u c') < 0 := by
      have hterm : ∀ c' : Fin m, dotProduct (u c') (S_mat (V c') *ᵥ u c') =
          (if c' = c₀ then Saz ^ 2 * dotProduct aw (S_mat (V c₀) *ᵥ aw) else 0) +
          (if c' = c then Saw ^ 2 * dotProduct az (S_mat (V c) *ᵥ az) else 0) := by
        intro c'
        by_cases h1 : c' = c₀
        · subst c'
          simp only [ite_true, if_neg hcne.symm, add_zero, u, dif_pos rfl]
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
          simp only [smul_eq_mul]; ring
        · by_cases h2 : c' = c
          · subst c'
            simp only [if_neg h1, ite_true, zero_add, u, dif_neg h1, ↓reduceDIte]
            rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
            simp only [smul_eq_mul]; ring
          · simp [u, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have h1 := mul_neg_of_pos_of_neg (sq_pos_of_pos hSaz_pos) haw_quad
      have h2 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg Saw) haz_quad
      linarith
    have hbad := hpsd u
    rw [hu_sum0] at hbad
    linarith



  have case1_disc_ge_rho (C : Finset (Finset (Fin n)))
      (hsizeC : ∀ A ∈ C, r ≤ A.card)
      (ρ : ℝ) (hρ2 : 2 ≤ ρ)
      (hρ_pair : ∀ A B : C, A ≠ B → Disjoint A.1 B.1 →
        ρ ^ 2 ≤ ((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
      (j₀ : C)
      (hj₀_neg : (M_mat_isHermitian C).eigenvalues j₀ < 0)
      (hother_nn : ∀ j : C, j ≠ j₀ → 0 ≤ (M_mat_isHermitian C).eigenvalues j)
      (hk_ge : 2 * (Finset.univ.filter (fun j : C => 0 < (M_mat_isHermitian C).eigenvalues j)).card + 1 ≤ C.card) :
      4 * ρ * (ρ + 1) ≤
        2 * ((Finset.univ.filter (fun j : C => 0 < (M_mat_isHermitian C).eigenvalues j)).card : ℝ) + 1 := by
    set hM := M_mat_isHermitian C
    set posSet : Finset C := Finset.univ.filter (fun j : C => 0 < hM.eigenvalues j)
    set p : ℕ := posSet.card
    set k : ℕ := C.card
    set μ₁ : ℝ := -hM.eigenvalues j₀
    have hμ₁_pos : 0 < μ₁ := by dsimp [μ₁]; linarith
    obtain ⟨htr1_all, htr2_all, h1M1, _⟩ := component_M_identities hr C hsizeC
    set W₁ : ℝ := ∑ A : C, ∑ B : C,
      if A ≠ B ∧ Disjoint A.1 B.1 then
        1 / (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1))
      else 0
    set W₂ : ℝ := ∑ A : C, ∑ B : C,
      if A ≠ B ∧ Disjoint A.1 B.1 then
        1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
      else 0
    have hd_pos : ∀ A : C, 0 < (A.1.card : ℝ) - 1 := by
      intro A
      have h1 : (r : ℝ) ≤ (A.1.card : ℝ) := by exact_mod_cast hsizeC A.1 A.2
      have h2 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hW2_rho : ρ * W₂ ≤ W₁ := by
      dsimp [W₁, W₂]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun B _ => ?_
      by_cases h : A ≠ B ∧ Disjoint A.1 B.1
      · rw [if_pos h, if_pos h]
        have hsA : 0 < Real.sqrt ((A.1.card : ℝ) - 1) := Real.sqrt_pos.mpr (hd_pos A)
        have hsB : 0 < Real.sqrt ((B.1.card : ℝ) - 1) := Real.sqrt_pos.mpr (hd_pos B)
        have hs_pos : 0 < Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1) :=
          mul_pos hsA hsB
        have hsq := hρ_pair A B h.1 h.2
        have hsr := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ ρ), Real.sqrt_mul (hd_pos A).le] at hsr
        have hden : ((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1) =
            (Real.sqrt ((A.1.card : ℝ) - 1) * Real.sqrt ((B.1.card : ℝ) - 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (hd_pos A).le, Real.sq_sqrt (hd_pos B).le]
        rw [hden, mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hs_pos) hs_pos]
        nlinarith only [hs_pos, hsr]
      · rw [if_neg h, if_neg h, mul_zero]
    have heig_ge : ∀ j : C, -μ₁ ≤ hM.eigenvalues j := by
      intro j
      by_cases hj : j = j₀
      · subst hj; dsimp [μ₁]; linarith
      · linarith [hother_nn j hj]
    have hray : -μ₁ * (k : ℝ) ≤ (k : ℝ) - W₁ := by
      rw [← h1M1]
      have h := hermitian_quad_ge_of_eigs_ge hM heig_ge (fun _ : C => (1 : ℝ))
      have h11 : dotProduct (fun _ : C => (1 : ℝ)) (fun _ : C => (1 : ℝ)) = (k : ℝ) := by
        simp [dotProduct, k]
      rwa [h11] at h
    have hW1_le : W₁ ≤ (k : ℝ) + (k : ℝ) * μ₁ := by linarith
    have hpos_sub : posSet ⊆ Finset.univ.erase j₀ := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨fun hEq => ?_, Finset.mem_univ j⟩
      subst hEq
      have := (Finset.mem_filter.mp hj).2
      linarith
    have htr1 : ∑ j ∈ posSet, hM.eigenvalues j = (k : ℝ) + μ₁ := by
      have hsplit : ∑ j : C, hM.eigenvalues j =
          hM.eigenvalues j₀ + ∑ j ∈ Finset.univ.erase j₀, hM.eigenvalues j :=
        (Finset.add_sum_erase Finset.univ hM.eigenvalues (Finset.mem_univ j₀)).symm
      have heq : ∑ j ∈ Finset.univ.erase j₀, hM.eigenvalues j = ∑ j ∈ posSet, hM.eigenvalues j := by
        symm
        refine Finset.sum_subset hpos_sub fun j hj hjn => ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjn
        linarith [hother_nn j hne]
      rw [heq] at hsplit
      dsimp [μ₁]; linarith
    have htr2 : ∑ j ∈ posSet, (hM.eigenvalues j) ^ 2 = (k : ℝ) + W₂ - μ₁ ^ 2 := by
      have hsplit : ∑ j : C, (hM.eigenvalues j) ^ 2 =
          (hM.eigenvalues j₀) ^ 2 + ∑ j ∈ Finset.univ.erase j₀, (hM.eigenvalues j) ^ 2 :=
        (Finset.add_sum_erase Finset.univ (fun j => (hM.eigenvalues j) ^ 2) (Finset.mem_univ j₀)).symm
      have heq : ∑ j ∈ Finset.univ.erase j₀, (hM.eigenvalues j) ^ 2 =
          ∑ j ∈ posSet, (hM.eigenvalues j) ^ 2 := by
        symm
        refine Finset.sum_subset hpos_sub fun j hj hjn => ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjn
        have h0 : hM.eigenvalues j = 0 := le_antisymm hjn (hother_nn j hne)
        simp [h0]
      rw [heq] at hsplit
      have hsq : (hM.eigenvalues j₀) ^ 2 = μ₁ ^ 2 := by dsimp [μ₁]; ring
      linarith
    have hp_ge1 : 1 ≤ p := by
      by_contra hp0
      have hpe : posSet = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hpe, Finset.sum_empty] at htr1
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hcs := sq_sum_le_card_mul_sum_sq posSet hM.eigenvalues
    rw [htr1, htr2] at hcs
    let lam : ℝ := ρ * μ₁
    have hineq : (ρ * k + lam) ^ 2 ≤
        (p : ℝ) * (ρ ^ 2 * k + ρ * k + (k : ℝ) * lam - lam ^ 2) := by
      have hcs_mul : ρ ^ 2 * ((k : ℝ) + μ₁) ^ 2 ≤
          ρ ^ 2 * ((p : ℝ) * ((k : ℝ) + W₂ - μ₁ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      have hw_bound : ρ ^ 2 * W₂ ≤ ρ * (k : ℝ) + (k : ℝ) * lam := by
        have h1 : ρ * (ρ * W₂) ≤ ρ * W₁ := mul_le_mul_of_nonneg_left hW2_rho (by linarith)
        have h2 : ρ * W₁ ≤ ρ * ((k : ℝ) + (k : ℝ) * μ₁) :=
          mul_le_mul_of_nonneg_left hW1_le (by linarith)
        dsimp [lam]; nlinarith only [h1, h2]
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hlhs : (ρ * k + lam) ^ 2 = ρ ^ 2 * ((k : ℝ) + μ₁) ^ 2 := by dsimp [lam]; ring
      have hrhs_diff :
          (p : ℝ) * (ρ ^ 2 * k + ρ * k + (k : ℝ) * lam - lam ^ 2) -
          ρ ^ 2 * ((p : ℝ) * ((k : ℝ) + W₂ - μ₁ ^ 2)) =
          (p : ℝ) * (ρ * (k : ℝ) + (k : ℝ) * lam - ρ ^ 2 * W₂) := by
        dsimp [lam]; ring
      nlinarith only [hcs_mul, hw_bound, hp_nn, hlhs, hrhs_diff]
    exact spectral_discriminant_bound_real ρ p k lam hρ2 hp_ge1 hk_ge hineq

  have hVK : ∀ c, ∀ A ∈ V c, A ∈ K := fun c A hA => (Finset.mem_sdiff.mp (hV_sub c hA)).1
  let posSet (c : Fin m) : Finset (V c) :=
    Finset.univ.filter (fun j : V c => 0 < (M_mat_isHermitian (V c)).eigenvalues j)
  let negSet (c : Fin m) : Finset (V c) :=
    Finset.univ.filter (fun j : V c => (M_mat_isHermitian (V c)).eigenvalues j < 0)
  have hsum_pos_le : ∑ c : Fin m, (posSet c).card ≤ n :=
    sum_pos_eigs_le_n hlin V hVK hV_disj hV_meet
  have hsum_neg_le : ∑ c : Fin m, (negSet c).card ≤ 1 :=
    sum_neg_eigs_le_one hlin V hVK hV_disj hV_meet
  -- Exclude Case 0 (all negSet empty)
  have hex_neg : ∃ c₀ : Fin m, (negSet c₀).card = 1 := by
    by_contra hno
    have hall0 : ∀ c : Fin m, (negSet c).card = 0 := by
      intro c
      have hle : (negSet c).card ≤ 1 :=
        (Finset.single_le_sum (f := fun c' => (negSet c').card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans hsum_neg_le
      have hne1 : (negSet c).card ≠ 1 := fun h => hno ⟨c, h⟩
      omega
    have hcontra : n + 1 ≤ n := by
      calc n + 1 ≤ ∑ c : Fin m, ((V c).card + 1) / 2 := hTB
        _ ≤ ∑ c : Fin m, (posSet c).card := by
            refine Finset.sum_le_sum fun c _ => case0_pos_ge hr (V c) (hV_ne c)
              (fun A hA => hsize A (hVK c A hA)) fun j => ?_
            by_contra hlt
            push Not at hlt
            have hjmem : j ∈ negSet c := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
            have hpos := Finset.card_pos.mpr ⟨j, hjmem⟩
            have := hall0 c
            omega
        _ ≤ n := hsum_pos_le
    omega
  obtain ⟨c₀, hc₀_neg1⟩ := hex_neg
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hc₀_neg1
  have hj₀_neg : (M_mat_isHermitian (V c₀)).eigenvalues j₀ < 0 :=
    (Finset.mem_filter.mp (by rw [hj₀_eq]; simp : j₀ ∈ negSet c₀)).2
  have hother_neg0 : ∀ c : Fin m, c ≠ c₀ → (negSet c).card = 0 := by
    intro c hcne
    have htwo : (negSet c₀).card + (negSet c).card ≤ ∑ c' : Fin m, (negSet c').card := by
      have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun c' => (negSet c').card)
        (Finset.subset_univ ({c₀, c} : Finset (Fin m)))
        (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hcne.symm] at hs
      exact hs
    omega
  have hother_pos : ∀ c : Fin m, c ≠ c₀ → (posSet c).card = (V c).card := by
    intro c hcne
    have hc_nn : ∀ j : V c, 0 ≤ (M_mat_isHermitian (V c)).eigenvalues j := by
      intro j
      by_contra hlt
      push Not at hlt
      have hjmem : j ∈ negSet c := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
      have hpos := Finset.card_pos.mpr ⟨j, hjmem⟩
      have := hother_neg0 c hcne
      omega
    have hall := other_component_strictly_pos hr hsize hlin V hVK hV_disj hV_meet c₀ j₀ hj₀_neg c hcne hc_nn
    have hfilt : posSet c = Finset.univ := by ext j; simp [posSet, hall j]
    rw [hfilt, Finset.card_univ, Fintype.card_coe]
  let k : ℕ := (V c₀).card
  let R : ℕ := ∑ c ∈ Finset.univ.erase c₀, (V c).card
  let p : ℕ := (posSet c₀).card
  have hRp_le : R + p ≤ n := by
    have hsplit : ∑ c : Fin m, (posSet c).card =
        (posSet c₀).card + ∑ c ∈ Finset.univ.erase c₀, (posSet c).card :=
      (Finset.add_sum_erase Finset.univ (fun c => (posSet c).card) (Finset.mem_univ c₀)).symm
    have hrest : ∑ c ∈ Finset.univ.erase c₀, (posSet c).card = R :=
      Finset.sum_congr rfl fun c hc => hother_pos c (Finset.mem_erase.mp hc).1
    dsimp [p]
    omega
  have hkRS : k + R + S.card = K.card := by
    have hsplit : ∑ c : Fin m, (V c).card =
        (V c₀).card + ∑ c ∈ Finset.univ.erase c₀, (V c).card :=
      (Finset.add_sum_erase Finset.univ (fun c => (V c).card) (Finset.mem_univ c₀)).symm
    dsimp [k, R]
    omega
  have hTB_split : n + 1 ≤ (k + 1) / 2 + R := by
    have hsplit : ∑ c : Fin m, ((V c).card + 1) / 2 =
        ((V c₀).card + 1) / 2 + ∑ c ∈ Finset.univ.erase c₀, ((V c).card + 1) / 2 :=
      (Finset.add_sum_erase Finset.univ (fun c => ((V c).card + 1) / 2) (Finset.mem_univ c₀)).symm
    have hrest : ∑ c ∈ Finset.univ.erase c₀, ((V c).card + 1) / 2 ≤ R := by
      refine Finset.sum_le_sum fun c _ => ?_
      have := Finset.card_pos.mpr (hV_ne c)
      omega
    dsimp [k]
    omega
  have hR_ge1 : 1 ≤ R := by omega
  have hk_ge : 2 * p + 1 ≤ k := by omega
  have hp_ge : 2 * r * r - 2 * r ≤ p := by
    refine case1_disc_ge hr (V c₀) (fun A hA => hsize A (hVK c₀ A hA)) j₀ hj₀_neg ?_ hk_ge
    intro j hjne
    have hnot : j ∉ negSet c₀ := by rw [hj₀_eq]; simp [hjne]
    simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact hnot

  -- Upgraded rho-bound (Agent 10 H1-3): every disjoint pair A ⊥ B in V c₀ satisfies R ≤ |A| * |B|
  have hAB_ge_R : ∀ A B : V c₀, Disjoint A.1 B.1 → R ≤ A.1.card * B.1.card := by
    intro A B hAB
    let Wout : Finset (Finset (Fin n)) := (Finset.univ.erase c₀).biUnion V
    have hWout_card : Wout.card = R :=
      Finset.card_biUnion fun c₁ _ c₂ _ hne => hV_disj c₁ c₂ hne
    have hWout_K : ∀ X ∈ Wout, X ∈ K := fun X hX => by
      obtain ⟨c, _, hXc⟩ := Finset.mem_biUnion.mp hX
      exact hVK c X hXc
    have hmeetA : ∀ X : Wout, (A.1 ∩ X.1).Nonempty := fun X => by
      obtain ⟨c, hcer, hXc⟩ := Finset.mem_biUnion.mp X.2
      exact Finset.not_disjoint_iff_nonempty_inter.mp
        (hV_meet c₀ c (Finset.mem_erase.mp hcer).1.symm A.1 A.2 X.1 hXc)
    have hmeetB : ∀ X : Wout, (B.1 ∩ X.1).Nonempty := fun X => by
      obtain ⟨c, hcer, hXc⟩ := Finset.mem_biUnion.mp X.2
      exact Finset.not_disjoint_iff_nonempty_inter.mp
        (hV_meet c₀ c (Finset.mem_erase.mp hcer).1.symm B.1 B.2 X.1 hXc)
    choose u hu using hmeetA
    choose v hv using hmeetB
    let φ : Wout → (A.1 ×ˢ B.1 : Finset (Fin n × Fin n)) := fun X =>
      ⟨(u X, v X), Finset.mem_product.mpr ⟨(Finset.mem_inter.mp (hu X)).1, (Finset.mem_inter.mp (hv X)).1⟩⟩
    have hφ_inj : Function.Injective φ := by
      intro X Y hXY
      by_contra hne
      have hval := congrArg Subtype.val hXY
      have hu_eq : u X = u Y := congrArg Prod.fst hval
      have hv_eq : v X = v Y := congrArg Prod.snd hval
      have huv_ne : u X ≠ v X := fun eq =>
        Finset.disjoint_left.mp hAB (Finset.mem_inter.mp (hu X)).1 (eq ▸ (Finset.mem_inter.mp (hv X)).1)
      have hpair : ({u X, v X} : Finset (Fin n)) ⊆ X.1 ∩ Y.1 :=
        Finset.insert_subset
          (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hu X)).2, hu_eq ▸ (Finset.mem_inter.mp (hu Y)).2⟩)
          (Finset.singleton_subset_iff.mpr
            (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hv X)).2, hv_eq ▸ (Finset.mem_inter.mp (hv Y)).2⟩))
      have hle := (Finset.card_le_card hpair).trans
        (hlin X.1 (hWout_K X.1 X.2) Y.1 (hWout_K Y.1 Y.2) (fun eq => hne (Subtype.ext eq)))
      rw [Finset.card_pair huv_ne] at hle
      omega
    have hle := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_coe, Fintype.card_coe, hWout_card, Finset.card_product] at hle
    exact hle
  let ρ_sq : ℝ := max (((r : ℝ) - 1) ^ 2) (((r : ℝ) - 1) / (r : ℝ) * (R : ℝ) - ((r : ℝ) - 1))
  let ρ : ℝ := Real.sqrt ρ_sq
  have hr3_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hρ_sq_ge_r1 : ((r : ℝ) - 1) ^ 2 ≤ ρ_sq := le_max_left _ _
  have hρ_sq_ge_R : ((r : ℝ) - 1) / (r : ℝ) * (R : ℝ) - ((r : ℝ) - 1) ≤ ρ_sq := le_max_right _ _
  have hρ_sq_nn : 0 ≤ ρ_sq := le_trans (sq_nonneg _) hρ_sq_ge_r1
  have hρ_ge_r1 : (r : ℝ) - 1 ≤ ρ := by
    have h1 := Real.sqrt_le_sqrt hρ_sq_ge_r1
    rwa [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (r : ℝ) - 1)] at h1
  have hρ2 : 2 ≤ ρ := by linarith
  have hρ_pair : ∀ A B : V c₀, A ≠ B → Disjoint A.1 B.1 →
      ρ ^ 2 ≤ ((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1) := by
    intro A B _ hAB
    rw [Real.sq_sqrt hρ_sq_nn]
    have ha : (r : ℝ) ≤ (A.1.card : ℝ) := by exact_mod_cast hsize A.1 (hVK c₀ A.1 A.2)
    have hb : (r : ℝ) ≤ (B.1.card : ℝ) := by exact_mod_cast hsize B.1 (hVK c₀ B.1 B.2)
    have hRle : (R : ℝ) ≤ (A.1.card : ℝ) * (B.1.card : ℝ) := by
      exact_mod_cast hAB_ge_R A B hAB
    refine max_le ?_ ?_
    · nlinarith only [ha, hb, hr3_real]
    · have hid : (r : ℝ) * (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1)) -
          ((r : ℝ) - 1) * ((A.1.card : ℝ) * (B.1.card : ℝ)) + (r : ℝ) * ((r : ℝ) - 1) =
          ((A.1.card : ℝ) - (r : ℝ)) * ((B.1.card : ℝ) - (r : ℝ)) := by ring
      have hge0 : 0 ≤ ((A.1.card : ℝ) - (r : ℝ)) * ((B.1.card : ℝ) - (r : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      have hmul : ((r : ℝ) - 1) * (R : ℝ) - (r : ℝ) * ((r : ℝ) - 1) ≤
          (r : ℝ) * (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1)) := by
        nlinarith only [hid, hge0, hRle, hr3_real]
      have hdiv := (div_le_iff₀ hr_pos).mpr (by linarith : ((r : ℝ) - 1) * (R : ℝ) - (r : ℝ) * ((r : ℝ) - 1) ≤
        (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1)) * (r : ℝ))
      have hlhs_eq : (((r : ℝ) - 1) * (R : ℝ) - (r : ℝ) * ((r : ℝ) - 1)) / (r : ℝ) =
          ((r : ℝ) - 1) / (r : ℝ) * (R : ℝ) - ((r : ℝ) - 1) := by
        rw [sub_div, mul_div_right_comm, mul_div_cancel_left₀ _ hr_pos.ne']
      linarith
  have hdisc_rho : 4 * ρ * (ρ + 1) ≤ 2 * (p : ℝ) + 1 := by
    refine case1_disc_ge_rho (V c₀) (fun A hA => hsize A (hVK c₀ A hA)) ρ hρ2 hρ_pair j₀ hj₀_neg ?_ hk_ge
    intro j hjne
    have hnot : j ∉ negSet c₀ := by rw [hj₀_eq]; simp [hjne]
    simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact hnot
  have hRp_ratio : 4 * (r - 1) * R ≤ 2 * r * p + r := by
    have hsq_eq : ρ ^ 2 = ρ_sq := Real.sq_sqrt hρ_sq_nn
    have h1 : 4 * (((r : ℝ) - 1) / (r : ℝ) * (R : ℝ)) ≤ 2 * (p : ℝ) + 1 := by
      have hexp : 4 * ρ * (ρ + 1) = 4 * ρ ^ 2 + 4 * ρ := by ring
      have hmid : 4 * (((r : ℝ) - 1) / (r : ℝ) * (R : ℝ)) ≤ 4 * ρ ^ 2 + 4 * ρ := by
        linarith only [hρ_sq_ge_R, hρ_ge_r1, hsq_eq]
      linarith only [hmid, hdisc_rho, hexp]
    have h2 : 4 * ((r : ℝ) - 1) * (R : ℝ) ≤ (2 * (p : ℝ) + 1) * (r : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hr_pos.le
      have hlhs : 4 * (((r : ℝ) - 1) / (r : ℝ) * (R : ℝ)) * (r : ℝ) = 4 * ((r : ℝ) - 1) * (R : ℝ) := by
        calc 4 * (((r : ℝ) - 1) / (r : ℝ) * (R : ℝ)) * (r : ℝ)
            = 4 * (((r : ℝ) - 1) / (r : ℝ) * (r : ℝ)) * (R : ℝ) := by ring
          _ = 4 * ((r : ℝ) - 1) * (R : ℝ) := by rw [div_mul_cancel₀ _ hr_pos.ne']
      linarith only [hmul, hlhs]
    have h3 : ((4 * (r - 1) * R : ℕ) : ℝ) ≤ ((2 * r * p + r : ℕ) : ℝ) := by
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have hrhs : (2 * (p : ℝ) + 1) * (r : ℝ) = 2 * (r : ℝ) * (p : ℝ) + (r : ℝ) := by ring
      linarith only [h2, hrhs]
    exact_mod_cast h3
  exact ⟨c₀, p, hp_ge, hRp_le, hR_ge1, hk_ge, hTB_split, hkRS, hRp_ratio⟩

end E19SpectralTB

section

open Finset
open scoped Classical

namespace E19GroupPack

lemma biUnion_subset_K {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) :
    G.biUnion id ⊆ K := by
  intro A hA
  obtain ⟨g, hg, hAg⟩ := mem_biUnion.mp hA
  exact (hG1 g hg).1 hAg

lemma biUnion_card_eq_sum {n : ℕ} {G : Finset (Finset (Finset (Fin n)))}
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂) :
    (G.biUnion id).card = ∑ g ∈ G, g.card :=
  card_biUnion fun g₁ hg₁ g₂ hg₂ hne => hG2 g₁ hg₁ g₂ hg₂ hne

lemma two_mul_card_le_biUnion {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂) :
    2 * G.card ≤ (G.biUnion id).card := by
  rw [biUnion_card_eq_sum hG2]
  calc 2 * G.card = ∑ _g ∈ G, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ g ∈ G, g.card := sum_le_sum fun g hg => (hG1 g hg).2.1

lemma card_le_K_card {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂) :
    G.card ≤ K.card := by
  have h1 := two_mul_card_le_biUnion hG1 hG2
  have h2 := card_le_card (biUnion_subset_K hG1)
  omega

lemma card_K_eq_U_add_G_add_saving {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂) :
    K.card = (K \ G.biUnion id).card + G.card + ((G.biUnion id).card - G.card) := by
  have hsub := biUnion_subset_K hG1
  have h2 := two_mul_card_le_biUnion hG1 hG2
  have hsdiff := card_sdiff_of_subset hsub
  have hle := card_le_card hsub
  omega

lemma score_lt_of_saving_lt {n : ℕ} {K : Finset (Finset (Fin n))}
    {G G' : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (hlt : (G.biUnion id).card - G.card < (G'.biUnion id).card - G'.card) :
    (K.card + 1) * ((G.biUnion id).card - G.card) + G.card <
      (K.card + 1) * ((G'.biUnion id).card - G'.card) + G'.card := by
  have hle := card_le_K_card hG1 hG2
  have h1 : (K.card + 1) * (((G.biUnion id).card - G.card) + 1) ≤
      (K.card + 1) * ((G'.biUnion id).card - G'.card) :=
    Nat.mul_le_mul_left _ hlt
  rw [Nat.mul_succ] at h1
  omega

lemma color_of_packing {n : ℕ} (K : Finset (Finset (Fin n)))
    (G : Finset (Finset (Finset (Fin n))))
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hbound : (K \ G.biUnion id).card + G.card ≤ n) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  apply E19PairColor.color_of_groups K (fun g : G => g.val)
  · intro g A hA B hB hne
    exact (hG1 g.val g.property).2.2 A hA B hB hne
  · have hbi : (univ : Finset G).biUnion (fun g : G => g.val) = G.biUnion id := by
      ext A
      simp [mem_biUnion, Subtype.exists]
    rw [hbi, Fintype.card_coe]
    exact hbound

lemma exists_max_packing {n : ℕ} (K : Finset (Finset (Fin n))) :
    ∃ G : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
      (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
      ∀ G' : Finset (Finset (Finset (Fin n))),
        (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) →
        (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) →
        (K.card + 1) * ((G'.biUnion id).card - G'.card) + G'.card ≤
          (K.card + 1) * ((G.biUnion id).card - G.card) + G.card := by
  let ok (H : Finset (Finset (Finset (Fin n)))) : Prop :=
    (∀ g ∈ H, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
    (∀ g₁ ∈ H, ∀ g₂ ∈ H, g₁ ≠ g₂ → Disjoint g₁ g₂)
  let C := K.powerset.powerset.filter ok
  have hempty : (∅ : Finset (Finset (Finset (Fin n)))) ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩
    exact ⟨fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩
  obtain ⟨G, hG, hmax⟩ := exists_max_image C (fun H => (K.card + 1) * ((H.biUnion id).card - H.card) + H.card) ⟨∅, hempty⟩
  obtain ⟨hG1, hG2⟩ := (mem_filter.mp hG).2
  refine ⟨G, hG1, hG2, fun G' hG'1 hG'2 => ?_⟩
  apply hmax G'
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_, hG'1, hG'2⟩
  intro g hg
  exact mem_powerset.mpr (hG'1 g hg).1

lemma add_group_saving_lt {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (M : Finset (Finset (Fin n))) (hMK : M ⊆ K) (hMcard : 2 ≤ M.card)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hMfresh : Disjoint M (G.biUnion id)) :
    (∀ g ∈ insert M G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
    (∀ g₁ ∈ insert M G, ∀ g₂ ∈ insert M G, g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
    (G.biUnion id).card - G.card < ((insert M G).biUnion id).card - (insert M G).card := by
  have hMnot : M ∉ G := by
    intro hM
    obtain ⟨A, hA⟩ := card_pos.mp (by omega : 0 < M.card)
    exact disjoint_left.mp hMfresh hA (mem_biUnion.mpr ⟨M, hM, hA⟩)
  have hdisjG : ∀ g ∈ G, Disjoint M g := fun g hg =>
    disjoint_left.mpr fun A hAM hAg =>
      disjoint_left.mp hMfresh hAM (mem_biUnion.mpr ⟨g, hg, hAg⟩)
  have hP1 : ∀ g ∈ insert M G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B := by
    intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · exact ⟨hMK, hMcard, hMdisj⟩
    · exact hG1 g hg
  have hP2 : ∀ g₁ ∈ insert M G, ∀ g₂ ∈ insert M G, g₁ ≠ g₂ → Disjoint g₁ g₂ := by
    intro g₁ hg₁ g₂ hg₂ hne
    rcases mem_insert.mp hg₁ with h1 | hg₁' <;> rcases mem_insert.mp hg₂ with h2 | hg₂'
    · exact (hne (h1.trans h2.symm)).elim
    · rw [h1]; exact hdisjG g₂ hg₂'
    · rw [h2]; exact (hdisjG g₁ hg₁').symm
    · exact hG2 g₁ hg₁' g₂ hg₂' hne
  refine ⟨hP1, hP2, ?_⟩
  have h1 := biUnion_card_eq_sum hG2
  have h2 := biUnion_card_eq_sum hP2
  rw [sum_insert hMnot] at h2
  have h3 := card_insert_of_notMem hMnot
  have h4 := two_mul_card_le_biUnion hG1 hG2
  omega

lemma absorb_saving_lt {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    {g : Finset (Finset (Fin n))} (hg : g ∈ G)
    {x : Finset (Fin n)} (hxU : x ∈ K \ G.biUnion id)
    (hdis : ∀ A ∈ g, Disjoint A x) :
    let G' := insert (insert x g) (G.erase g)
    (∀ h ∈ G', h ⊆ K ∧ 2 ≤ h.card ∧ ∀ A ∈ h, ∀ B ∈ h, A ≠ B → Disjoint A B) ∧
    (∀ h₁ ∈ G', ∀ h₂ ∈ G', h₁ ≠ h₂ → Disjoint h₁ h₂) ∧
    (G.biUnion id).card - G.card < (G'.biUnion id).card - G'.card := by
  intro G'
  obtain ⟨hxK, hxnot⟩ := mem_sdiff.mp hxU
  have hxnotg : x ∉ g := fun hx => hxnot (mem_biUnion.mpr ⟨g, hg, hx⟩)
  have hxg_not : insert x g ∉ G.erase g := by
    intro hm
    exact hxnot (mem_biUnion.mpr ⟨insert x g, mem_of_mem_erase hm, mem_insert_self x g⟩)
  have hdisj_other : ∀ h ∈ G.erase g, Disjoint (insert x g) h := by
    intro h hh
    obtain ⟨hne, hhG⟩ := mem_erase.mp hh
    refine disjoint_left.mpr fun A hA1 hA2 => ?_
    rcases mem_insert.mp hA1 with rfl | hAg
    · exact hxnot (mem_biUnion.mpr ⟨h, hhG, hA2⟩)
    · exact disjoint_left.mp (hG2 g hg h hhG hne.symm) hAg hA2
  have hP1 : ∀ h ∈ G', h ⊆ K ∧ 2 ≤ h.card ∧ ∀ A ∈ h, ∀ B ∈ h, A ≠ B → Disjoint A B := by
    intro h hh
    rcases mem_insert.mp hh with rfl | hh
    · refine ⟨insert_subset hxK (hG1 g hg).1, ?_, ?_⟩
      · rw [card_insert_of_notMem hxnotg]; have := (hG1 g hg).2.1; omega
      · intro A hA B hB hne
        rcases mem_insert.mp hA with h1 | hA' <;> rcases mem_insert.mp hB with h2 | hB'
        · exact (hne (h1.trans h2.symm)).elim
        · rw [h1]; exact (hdis B hB').symm
        · rw [h2]; exact hdis A hA'
        · exact (hG1 g hg).2.2 A hA' B hB' hne
    · exact hG1 h (mem_of_mem_erase hh)
  have hP2 : ∀ h₁ ∈ G', ∀ h₂ ∈ G', h₁ ≠ h₂ → Disjoint h₁ h₂ := by
    intro h₁ hh₁ h₂ hh₂ hne
    rcases mem_insert.mp hh₁ with h1 | hh₁' <;> rcases mem_insert.mp hh₂ with h2 | hh₂'
    · exact (hne (h1.trans h2.symm)).elim
    · rw [h1]; exact hdisj_other h₂ hh₂'
    · rw [h2]; exact (hdisj_other h₁ hh₁').symm
    · exact hG2 h₁ (mem_of_mem_erase hh₁') h₂ (mem_of_mem_erase hh₂') hne
  refine ⟨hP1, hP2, ?_⟩
  have h1 := biUnion_card_eq_sum hG2
  have h2 := biUnion_card_eq_sum hP2
  have hcardG' : G'.card = G.card := by
    dsimp [G']; rw [card_insert_of_notMem hxg_not, card_erase_add_one hg]
  have hsum : (∑ h ∈ G', h.card) = (∑ h ∈ G, h.card) + 1 := by
    dsimp [G']
    rw [sum_insert hxg_not, card_insert_of_notMem hxnotg]
    have hadd := add_sum_erase G (fun h => h.card) hg
    omega
  have h4 := two_mul_card_le_biUnion hG1 hG2
  omega

lemma replace_groups {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (old new : Finset (Finset (Finset (Fin n))))
    (hold : old ⊆ G)
    (hnew1 : ∀ g ∈ new, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hnew2 : ∀ g₁ ∈ new, ∀ g₂ ∈ new, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (hsep : ∀ g ∈ new, ∀ h ∈ G \ old, Disjoint g h) :
    let G' := new ∪ (G \ old)
    (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
    (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
    (G'.biUnion id).card + (old.biUnion id).card = (G.biUnion id).card + (new.biUnion id).card ∧
    G'.card + old.card = G.card + new.card := by
  intro G'
  have hdisj : Disjoint new (G \ old) := by
    refine disjoint_left.mpr fun g hg1 hg2 => ?_
    have hge : g = ∅ := disjoint_self.mp (hsep g hg1 g hg2)
    have hc := (hnew1 g hg1).2.1
    rw [hge, card_empty] at hc
    omega
  have hP1 : ∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B := by
    intro g hg
    rcases mem_union.mp hg with hg | hg
    · exact hnew1 g hg
    · exact hG1 g (mem_sdiff.mp hg).1
  have hP2 : ∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂ := by
    intro g₁ hg₁ g₂ hg₂ hne
    rcases mem_union.mp hg₁ with hg₁ | hg₁ <;> rcases mem_union.mp hg₂ with hg₂ | hg₂
    · exact hnew2 g₁ hg₁ g₂ hg₂ hne
    · exact hsep g₁ hg₁ g₂ hg₂
    · exact (hsep g₂ hg₂ g₁ hg₁).symm
    · exact hG2 g₁ (mem_sdiff.mp hg₁).1 g₂ (mem_sdiff.mp hg₂).1 hne
  have hold2 : ∀ g₁ ∈ old, ∀ g₂ ∈ old, g₁ ≠ g₂ → Disjoint g₁ g₂ :=
    fun a ha b hb => hG2 a (hold ha) b (hold hb)
  have hrem2 : ∀ g₁ ∈ G \ old, ∀ g₂ ∈ G \ old, g₁ ≠ g₂ → Disjoint g₁ g₂ :=
    fun a ha b hb => hG2 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
  have hGsplit : (G.biUnion id).card = (old.biUnion id).card + ((G \ old).biUnion id).card := by
    rw [biUnion_card_eq_sum hG2, biUnion_card_eq_sum hold2, biUnion_card_eq_sum hrem2]
    have hs := sum_sdiff (f := fun g : Finset (Finset (Fin n)) => g.card) hold
    omega
  have hG'split : (G'.biUnion id).card = (new.biUnion id).card + ((G \ old).biUnion id).card := by
    have h1 := biUnion_card_eq_sum hP2
    dsimp [G'] at h1 ⊢
    rw [h1, sum_union hdisj, biUnion_card_eq_sum hnew2, biUnion_card_eq_sum hrem2]
  have hcard : G'.card + old.card = G.card + new.card := by
    dsimp [G']
    rw [card_union_of_disjoint hdisj, card_sdiff_of_subset hold]
    have := card_le_card hold
    omega
  exact ⟨hP1, hP2, by omega, hcard⟩

set_option maxHeartbeats 400000 in
lemma no_double_split {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (hmax : ∀ G' : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) →
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) →
      (K.card + 1) * ((G'.biUnion id).card - G'.card) + G'.card ≤
        (K.card + 1) * ((G.biUnion id).card - G.card) + G.card)
    {g : Finset (Finset (Fin n))} (hg : g ∈ G)
    {A B x y : Finset (Fin n)} (hA : A ∈ g) (hB : B ∈ g) (hAB : A ≠ B)
    (hxU : x ∈ K \ G.biUnion id) (hyU : y ∈ K \ G.biUnion id) (hxy : x ≠ y)
    (hAx : Disjoint A x) (hBy : Disjoint B y) : False := by
  obtain ⟨hxK, hxnot⟩ := mem_sdiff.mp hxU
  obtain ⟨hyK, hynot⟩ := mem_sdiff.mp hyU
  have hAK : A ∈ K := (hG1 g hg).1 hA
  have hBK : B ∈ K := (hG1 g hg).1 hB
  have hAxne : A ≠ x := fun h => hxnot (mem_biUnion.mpr ⟨g, hg, h ▸ hA⟩)
  have hByne : B ≠ y := fun h => hynot (mem_biUnion.mpr ⟨g, hg, h ▸ hB⟩)
  have hAyne : A ≠ y := fun h => hynot (mem_biUnion.mpr ⟨g, hg, h ▸ hA⟩)
  have hBxne : B ≠ x := fun h => hxnot (mem_biUnion.mpr ⟨g, hg, h ▸ hB⟩)
  let p₁ : Finset (Finset (Fin n)) := {A, x}
  let p₂ : Finset (Finset (Fin n)) := {B, y}
  have hp1_card : p₁.card = 2 := card_pair hAxne
  have hp2_card : p₂.card = 2 := card_pair hByne
  have hp12 : Disjoint p₁ p₂ := by
    simp only [p₁, p₂, disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or]
    exact ⟨⟨hAB, hAyne⟩, ⟨Ne.symm hBxne, hxy⟩⟩
  have hp12_ne : p₁ ≠ p₂ := fun h => by
    have he : p₂ = ∅ := disjoint_self.mp (h ▸ hp12); rw [he, card_empty] at hp2_card; omega
  have hp1_val : p₁ ⊆ K ∧ 2 ≤ p₁.card ∧ ∀ X ∈ p₁, ∀ Y ∈ p₁, X ≠ Y → Disjoint X Y := by
    refine ⟨insert_subset hAK (singleton_subset_iff.mpr hxK), by omega, fun X hX Y hY hne => ?_⟩
    simp only [p₁, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact (hne rfl).elim
    · exact hAx
    · exact hAx.symm
    · exact (hne rfl).elim
  have hp2_val : p₂ ⊆ K ∧ 2 ≤ p₂.card ∧ ∀ X ∈ p₂, ∀ Y ∈ p₂, X ≠ Y → Disjoint X Y := by
    refine ⟨insert_subset hBK (singleton_subset_iff.mpr hyK), by omega, fun X hX Y hY hne => ?_⟩
    simp only [p₂, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact (hne rfl).elim
    · exact hBy
    · exact hBy.symm
    · exact (hne rfl).elim
  have hp_sep : ∀ p, (p = p₁ ∨ p = p₂) → ∀ h ∈ G \ {g}, Disjoint p h := by
    intro p hp h hh
    obtain ⟨hhG, hhg⟩ := mem_sdiff.mp hh
    have hne : g ≠ h := fun eq => hhg (mem_singleton.mpr eq.symm)
    refine disjoint_left.mpr fun Z hZp hZh => ?_
    rcases hp with rfl | rfl
    · rcases mem_insert.mp hZp with rfl | hZx
      · exact disjoint_left.mp (hG2 g hg h hhG hne) hA hZh
      · rw [mem_singleton.mp hZx] at hZh; exact hxnot (mem_biUnion.mpr ⟨h, hhG, hZh⟩)
    · rcases mem_insert.mp hZp with rfl | hZy
      · exact disjoint_left.mp (hG2 g hg h hhG hne) hB hZh
      · rw [mem_singleton.mp hZy] at hZh; exact hynot (mem_biUnion.mpr ⟨h, hhG, hZh⟩)
  let rem := (g.erase A).erase B
  have hrem_card : rem.card = g.card - 2 := by
    have hB' : B ∈ g.erase A := mem_erase.mpr ⟨hAB.symm, hB⟩
    rw [card_erase_of_mem hB', card_erase_of_mem hA]; omega
  have hrem_sub : rem ⊆ g := (erase_subset B _).trans (erase_subset A g)
  have hrem_p1 : Disjoint rem p₁ := by
    refine disjoint_left.mpr fun Z hZr hZp => ?_
    simp only [p₁, mem_insert, mem_singleton] at hZp
    rcases hZp with rfl | rfl
    · exact (mem_erase.mp (mem_of_mem_erase hZr)).1 rfl
    · exact hxnot (mem_biUnion.mpr ⟨g, hg, hrem_sub hZr⟩)
  have hrem_p2 : Disjoint rem p₂ := by
    refine disjoint_left.mpr fun Z hZr hZp => ?_
    simp only [p₂, mem_insert, mem_singleton] at hZp
    rcases hZp with rfl | rfl
    · exact (mem_erase.mp hZr).1 rfl
    · exact hynot (mem_biUnion.mpr ⟨g, hg, hrem_sub hZr⟩)
  by_cases hsmall : g.card ≤ 3
  · let new : Finset (Finset (Finset (Fin n))) := {p₁, p₂}
    have hnew1 : ∀ p ∈ new, p ⊆ K ∧ 2 ≤ p.card ∧ ∀ X ∈ p, ∀ Y ∈ p, X ≠ Y → Disjoint X Y := by
      intro p hp; rcases mem_insert.mp hp with rfl | hp
      · exact hp1_val
      · rw [mem_singleton.mp hp]; exact hp2_val
    have hnew2 : ∀ q₁ ∈ new, ∀ q₂ ∈ new, q₁ ≠ q₂ → Disjoint q₁ q₂ := by
      intro q₁ hq₁ q₂ hq₂ hne
      simp only [new, mem_insert, mem_singleton] at hq₁ hq₂
      rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl
      · exact (hne rfl).elim
      · exact hp12
      · exact hp12.symm
      · exact (hne rfl).elim
    have hrep := replace_groups hG1 hG2 {g} new (singleton_subset_iff.mpr hg) hnew1 hnew2
      (fun p hp => hp_sep p (by simpa [new] using hp))
    have hnew_card : new.card = 2 := card_pair hp12_ne
    have hnew_bi : (new.biUnion id).card = 4 := by
      rw [biUnion_card_eq_sum hnew2]; dsimp [new]; rw [sum_pair hp12_ne, hp1_card, hp2_card]
    have hold_bi : (({g} : Finset (Finset (Finset (Fin n)))).biUnion id).card = g.card := by simp
    have hG2b := two_mul_card_le_biUnion hG1 hG2
    have hG'2b := two_mul_card_le_biUnion hrep.1 hrep.2.1
    have hle := hmax _ hrep.1 hrep.2.1
    have hg2 := (hG1 g hg).2.1
    have hbiEq := hrep.2.2.1
    have hcEq := hrep.2.2.2
    rw [hnew_bi, hold_bi] at hbiEq
    rw [hnew_card, card_singleton] at hcEq
    by_cases h2 : g.card = 2
    · have hsav : (G.biUnion id).card - G.card < ((new ∪ G \ {g}).biUnion id).card - (new ∪ G \ {g}).card := by omega
      have hsc := score_lt_of_saving_lt hG1 hG2 hsav
      omega
    · have h3 : g.card = 3 := by omega
      have hsav : (G.biUnion id).card - G.card = ((new ∪ G \ {g}).biUnion id).card - (new ∪ G \ {g}).card := by omega
      rw [hsav] at hle
      omega
  · have hrem2 : 2 ≤ rem.card := by omega
    have hrem_ne1 : rem ≠ p₁ := fun h => by
      have he : p₁ = ∅ := disjoint_self.mp (h ▸ hrem_p1); rw [he, card_empty] at hp1_card; omega
    have hrem_ne2 : rem ≠ p₂ := fun h => by
      have he : p₂ = ∅ := disjoint_self.mp (h ▸ hrem_p2); rw [he, card_empty] at hp2_card; omega
    let new : Finset (Finset (Finset (Fin n))) := {rem, p₁, p₂}
    have hrem_val : rem ⊆ K ∧ 2 ≤ rem.card ∧ ∀ X ∈ rem, ∀ Y ∈ rem, X ≠ Y → Disjoint X Y :=
      ⟨hrem_sub.trans (hG1 g hg).1, hrem2, fun X hX Y hY hne =>
        (hG1 g hg).2.2 X (hrem_sub hX) Y (hrem_sub hY) hne⟩
    have hnew1 : ∀ p ∈ new, p ⊆ K ∧ 2 ≤ p.card ∧ ∀ X ∈ p, ∀ Y ∈ p, X ≠ Y → Disjoint X Y := by
      intro p hp; simp only [new, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hrem_val
      · exact hp1_val
      · exact hp2_val
    have hnew2 : ∀ q₁ ∈ new, ∀ q₂ ∈ new, q₁ ≠ q₂ → Disjoint q₁ q₂ := by
      intro q₁ hq₁ q₂ hq₂ hne; simp only [new, mem_insert, mem_singleton] at hq₁ hq₂
      rcases hq₁ with rfl | rfl | rfl <;> rcases hq₂ with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact hrem_p1
      · exact hrem_p2
      · exact hrem_p1.symm
      · exact (hne rfl).elim
      · exact hp12
      · exact hrem_p2.symm
      · exact hp12.symm
      · exact (hne rfl).elim
    have hsep_new : ∀ p ∈ new, ∀ h ∈ G \ {g}, Disjoint p h := by
      intro p hp h hh; simp only [new, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · obtain ⟨hhG, hhg⟩ := mem_sdiff.mp hh
        have hne : g ≠ h := fun eq => hhg (mem_singleton.mpr eq.symm)
        exact disjoint_left.mpr fun Z hZr hZh => disjoint_left.mp (hG2 g hg h hhG hne) (hrem_sub hZr) hZh
      · exact hp_sep p₁ (Or.inl rfl) h hh
      · exact hp_sep p₂ (Or.inr rfl) h hh
    have hrep := replace_groups hG1 hG2 {g} new (singleton_subset_iff.mpr hg) hnew1 hnew2 hsep_new
    have hnew_card : new.card = 3 := by
      dsimp [new]; rw [card_insert_of_notMem (by simp [hrem_ne1, hrem_ne2]), card_pair hp12_ne]
    have hnew_bi : (new.biUnion id).card = g.card + 2 := by
      rw [biUnion_card_eq_sum hnew2]; dsimp [new]
      rw [sum_insert (by simp [hrem_ne1, hrem_ne2]), sum_pair hp12_ne, hp1_card, hp2_card, hrem_card]
      omega
    have hold_bi : (({g} : Finset (Finset (Finset (Fin n)))).biUnion id).card = g.card := by simp
    have hG2b := two_mul_card_le_biUnion hG1 hG2
    have hG'2b := two_mul_card_le_biUnion hrep.1 hrep.2.1
    have hle := hmax _ hrep.1 hrep.2.1
    have hbiEq := hrep.2.2.1
    have hcEq := hrep.2.2.2
    rw [hnew_bi, hold_bi] at hbiEq
    rw [hnew_card, card_singleton] at hcEq
    have hsav : (G.biUnion id).card - G.card = ((new ∪ G \ {g}).biUnion id).card - (new ∪ G \ {g}).card := by omega
    rw [hsav] at hle
    omega

theorem safe_end_exists {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (hmax : ∀ G' : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) →
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) →
      (K.card + 1) * ((G'.biUnion id).card - G'.card) + G'.card ≤
        (K.card + 1) * ((G.biUnion id).card - G.card) + G.card)
    {g : Finset (Finset (Fin n))} (hg : g ∈ G) :
    ∃ L ∈ g, ∀ x ∈ K \ G.biUnion id, ¬ Disjoint L x := by
  by_contra! hall
  obtain ⟨A₀, hA₀⟩ := card_pos.mp (by have := (hG1 g hg).2.1; omega : 0 < g.card)
  obtain ⟨x₀, hx₀U, hA₀x₀⟩ := hall A₀ hA₀
  have hsame : ∀ B ∈ g, Disjoint B x₀ := by
    intro B hB
    by_cases hBA : B = A₀
    · exact hBA ▸ hA₀x₀
    · obtain ⟨y, hyU, hBy⟩ := hall B hB
      by_cases hyx : y = x₀
      · exact hyx ▸ hBy
      · exact (no_double_split hG1 hG2 hmax hg hA₀ hB (Ne.symm hBA) hx₀U hyU (Ne.symm hyx) hA₀x₀ hBy).elim
  obtain ⟨hP1, hP2, hsav'⟩ := absorb_saving_lt hG1 hG2 hg hx₀U hsame
  exact (hmax _ hP1 hP2).not_gt (score_lt_of_saving_lt hG1 hG2 hsav')

theorem U_intersecting {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (hmax : ∀ G' : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) →
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) →
      (K.card + 1) * ((G'.biUnion id).card - G'.card) + G'.card ≤
        (K.card + 1) * ((G.biUnion id).card - G.card) + G.card)
    {x y : Finset (Fin n)} (hx : x ∈ K \ G.biUnion id) (hy : y ∈ K \ G.biUnion id) (hxy : x ≠ y) :
    ¬ Disjoint x y := by
  intro hdis
  obtain ⟨hxK, hxnot⟩ := mem_sdiff.mp hx
  obtain ⟨hyK, hynot⟩ := mem_sdiff.mp hy
  have hfresh : Disjoint ({x, y} : Finset (Finset (Fin n))) (G.biUnion id) := by
    simp only [disjoint_insert_left, disjoint_singleton_left]
    exact ⟨hxnot, hynot⟩
  obtain ⟨hP1, hP2, hsav'⟩ := add_group_saving_lt hG1 hG2 {x, y}
    (insert_subset hxK (singleton_subset_iff.mpr hyK)) (by rw [card_pair hxy])
    (fun A hA B hB hne => by
      simp only [mem_insert, mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact (hne rfl).elim
      · exact hdis
      · exact hdis.symm
      · exact (hne rfl).elim)
    hfresh
  exact (hmax _ hP1 hP2).not_gt (score_lt_of_saving_lt hG1 hG2 hsav')

set_option maxHeartbeats 400000 in
theorem no_augment5 {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (hmax : ∀ G' : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) →
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) →
      (K.card + 1) * ((G'.biUnion id).card - G'.card) + G'.card ≤
        (K.card + 1) * ((G.biUnion id).card - G.card) + G.card)
    {g₁ g₂ : Finset (Finset (Fin n))} (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) (hgne : g₁ ≠ g₂)
    {L₁ L₂ x y : Finset (Fin n)} (hL₁ : L₁ ∈ g₁) (hL₂ : L₂ ∈ g₂)
    (hxU : x ∈ K \ G.biUnion id) (hyU : y ∈ K \ G.biUnion id) (hxy : x ≠ y)
    (hLdis : Disjoint L₁ L₂)
    (hxR₁ : ∀ A ∈ g₁.erase L₁, Disjoint x A)
    (hyR₂ : ∀ B ∈ g₂.erase L₂, Disjoint y B) : False := by
  obtain ⟨hxK, hxnot⟩ := mem_sdiff.mp hxU
  obtain ⟨hyK, hynot⟩ := mem_sdiff.mp hyU
  have hL₁K : L₁ ∈ K := (hG1 g₁ hg₁).1 hL₁
  have hL₂K : L₂ ∈ K := (hG1 g₂ hg₂).1 hL₂
  have hLne : L₁ ≠ L₂ := fun h => disjoint_left.mp (hG2 g₁ hg₁ g₂ hg₂ hgne) hL₁ (h ▸ hL₂)
  let R₁ := g₁.erase L₁
  let R₂ := g₂.erase L₂
  let q₀ : Finset (Finset (Fin n)) := {L₁, L₂}
  let q₁ : Finset (Finset (Fin n)) := insert x R₁
  let q₂ : Finset (Finset (Fin n)) := insert y R₂
  have hxR1not : x ∉ R₁ := fun h => hxnot (mem_biUnion.mpr ⟨g₁, hg₁, mem_of_mem_erase h⟩)
  have hyR2not : y ∉ R₂ := fun h => hynot (mem_biUnion.mpr ⟨g₂, hg₂, mem_of_mem_erase h⟩)
  have hq0_card : q₀.card = 2 := card_pair hLne
  have hq1_card : q₁.card = g₁.card := by
    dsimp [q₁, R₁]; rw [card_insert_of_notMem hxR1not, card_erase_add_one hL₁]
  have hq2_card : q₂.card = g₂.card := by
    dsimp [q₂, R₂]; rw [card_insert_of_notMem hyR2not, card_erase_add_one hL₂]
  have hq01 : Disjoint q₀ q₁ := by
    refine disjoint_left.mpr fun Z hZ0 hZ1 => ?_
    simp only [q₀, mem_insert, mem_singleton] at hZ0
    rcases mem_insert.mp hZ1 with rfl | hZR1
    · rcases hZ0 with rfl | rfl
      · exact hxnot (mem_biUnion.mpr ⟨g₁, hg₁, hL₁⟩)
      · exact hxnot (mem_biUnion.mpr ⟨g₂, hg₂, hL₂⟩)
    · rcases hZ0 with rfl | rfl
      · exact (mem_erase.mp hZR1).1 rfl
      · exact disjoint_left.mp (hG2 g₁ hg₁ g₂ hg₂ hgne) (mem_of_mem_erase hZR1) hL₂
  have hq02 : Disjoint q₀ q₂ := by
    refine disjoint_left.mpr fun Z hZ0 hZ2 => ?_
    simp only [q₀, mem_insert, mem_singleton] at hZ0
    rcases mem_insert.mp hZ2 with rfl | hZR2
    · rcases hZ0 with rfl | rfl
      · exact hynot (mem_biUnion.mpr ⟨g₁, hg₁, hL₁⟩)
      · exact hynot (mem_biUnion.mpr ⟨g₂, hg₂, hL₂⟩)
    · rcases hZ0 with rfl | rfl
      · exact disjoint_left.mp (hG2 g₁ hg₁ g₂ hg₂ hgne) hL₁ (mem_of_mem_erase hZR2)
      · exact (mem_erase.mp hZR2).1 rfl
  have hq12 : Disjoint q₁ q₂ := by
    refine disjoint_left.mpr fun Z hZ1 hZ2 => ?_
    rcases mem_insert.mp hZ1 with rfl | hZ1 <;> rcases mem_insert.mp hZ2 with rfl | hZ2
    · exact hxy rfl
    · exact hxnot (mem_biUnion.mpr ⟨g₂, hg₂, mem_of_mem_erase hZ2⟩)
    · exact hynot (mem_biUnion.mpr ⟨g₁, hg₁, mem_of_mem_erase hZ1⟩)
    · exact disjoint_left.mp (hG2 g₁ hg₁ g₂ hg₂ hgne) (mem_of_mem_erase hZ1) (mem_of_mem_erase hZ2)
  have hne01 : q₀ ≠ q₁ := fun h => by
    have he : q₀ = ∅ := disjoint_self.mp (h.symm ▸ hq01); rw [he, card_empty] at hq0_card; omega
  have hne02 : q₀ ≠ q₂ := fun h => by
    have he : q₀ = ∅ := disjoint_self.mp (h.symm ▸ hq02); rw [he, card_empty] at hq0_card; omega
  have hne12 : q₁ ≠ q₂ := fun h => by
    have he : q₁ = ∅ := disjoint_self.mp (h.symm ▸ hq12); have := (hG1 g₁ hg₁).2.1; rw [he, card_empty] at hq1_card; omega
  have hq0_val : q₀ ⊆ K ∧ 2 ≤ q₀.card ∧ ∀ A ∈ q₀, ∀ B ∈ q₀, A ≠ B → Disjoint A B := by
    refine ⟨insert_subset hL₁K (singleton_subset_iff.mpr hL₂K), by omega, fun A hA B hB hne => ?_⟩
    simp only [q₀, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact (hne rfl).elim
    · exact hLdis
    · exact hLdis.symm
    · exact (hne rfl).elim
  have hq1_val : q₁ ⊆ K ∧ 2 ≤ q₁.card ∧ ∀ A ∈ q₁, ∀ B ∈ q₁, A ≠ B → Disjoint A B := by
    refine ⟨insert_subset hxK ((erase_subset L₁ g₁).trans (hG1 g₁ hg₁).1),
      by rw [hq1_card]; exact (hG1 g₁ hg₁).2.1, fun A hA B hB hne => ?_⟩
    rcases mem_insert.mp hA with h1 | hA' <;> rcases mem_insert.mp hB with h2 | hB'
    · exact (hne (h1.trans h2.symm)).elim
    · rw [h1]; exact hxR₁ B hB'
    · rw [h2]; exact (hxR₁ A hA').symm
    · exact (hG1 g₁ hg₁).2.2 A (mem_of_mem_erase hA') B (mem_of_mem_erase hB') hne
  have hq2_val : q₂ ⊆ K ∧ 2 ≤ q₂.card ∧ ∀ A ∈ q₂, ∀ B ∈ q₂, A ≠ B → Disjoint A B := by
    refine ⟨insert_subset hyK ((erase_subset L₂ g₂).trans (hG1 g₂ hg₂).1),
      by rw [hq2_card]; exact (hG1 g₂ hg₂).2.1, fun A hA B hB hne => ?_⟩
    rcases mem_insert.mp hA with h1 | hA' <;> rcases mem_insert.mp hB with h2 | hB'
    · exact (hne (h1.trans h2.symm)).elim
    · rw [h1]; exact hyR₂ B hB'
    · rw [h2]; exact (hyR₂ A hA').symm
    · exact (hG1 g₂ hg₂).2.2 A (mem_of_mem_erase hA') B (mem_of_mem_erase hB') hne
  let old : Finset (Finset (Finset (Fin n))) := {g₁, g₂}
  let new : Finset (Finset (Finset (Fin n))) := {q₀, q₁, q₂}
  have hnew1 : ∀ q ∈ new, q ⊆ K ∧ 2 ≤ q.card ∧ ∀ A ∈ q, ∀ B ∈ q, A ≠ B → Disjoint A B := by
    intro q hq; simp only [new, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact hq0_val
    · exact hq1_val
    · exact hq2_val
  have hnew2 : ∀ a ∈ new, ∀ b ∈ new, a ≠ b → Disjoint a b := by
    intro a ha b hb hne; simp only [new, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hq01
    · exact hq02
    · exact hq01.symm
    · exact (hne rfl).elim
    · exact hq12
    · exact hq02.symm
    · exact hq12.symm
    · exact (hne rfl).elim
  have hold_sub : old ⊆ G := insert_subset hg₁ (singleton_subset_iff.mpr hg₂)
  have hsep : ∀ q ∈ new, ∀ h ∈ G \ old, Disjoint q h := by
    intro q hq h hh
    obtain ⟨hhG, hhold⟩ := mem_sdiff.mp hh
    have hne1 : g₁ ≠ h := fun eq => hhold (by simp [old, eq])
    have hne2 : g₂ ≠ h := fun eq => hhold (by simp [old, eq])
    simp only [new, mem_insert, mem_singleton] at hq
    refine disjoint_left.mpr fun Z hZq hZh => ?_
    rcases hq with rfl | rfl | rfl
    · simp only [q₀, mem_insert, mem_singleton] at hZq
      rcases hZq with rfl | rfl
      · exact disjoint_left.mp (hG2 g₁ hg₁ h hhG hne1) hL₁ hZh
      · exact disjoint_left.mp (hG2 g₂ hg₂ h hhG hne2) hL₂ hZh
    · rcases mem_insert.mp hZq with rfl | hZq
      · exact hxnot (mem_biUnion.mpr ⟨h, hhG, hZh⟩)
      · exact disjoint_left.mp (hG2 g₁ hg₁ h hhG hne1) (mem_of_mem_erase hZq) hZh
    · rcases mem_insert.mp hZq with rfl | hZq
      · exact hynot (mem_biUnion.mpr ⟨h, hhG, hZh⟩)
      · exact disjoint_left.mp (hG2 g₂ hg₂ h hhG hne2) (mem_of_mem_erase hZq) hZh
  have hrep := replace_groups hG1 hG2 old new hold_sub hnew1 hnew2 hsep
  have hold2 : ∀ a ∈ old, ∀ b ∈ old, a ≠ b → Disjoint a b :=
    fun a ha b hb => hG2 a (hold_sub ha) b (hold_sub hb)
  have hold_bi : (old.biUnion id).card = g₁.card + g₂.card := by
    rw [biUnion_card_eq_sum hold2]; dsimp [old]; rw [sum_pair hgne]
  have hnew_bi : (new.biUnion id).card = 2 + g₁.card + g₂.card := by
    rw [biUnion_card_eq_sum hnew2]; dsimp [new]
    rw [sum_insert (by simp [hne01, hne02]), sum_pair hne12, hq0_card, hq1_card, hq2_card]
    omega
  have hold_card : old.card = 2 := card_pair hgne
  have hnew_card : new.card = 3 := by
    dsimp [new]; rw [card_insert_of_notMem (by simp [hne01, hne02]), card_pair hne12]
  have hG2b := two_mul_card_le_biUnion hG1 hG2
  have hG'2b := two_mul_card_le_biUnion hrep.1 hrep.2.1
  have hbiEq := hrep.2.2.1
  have hcEq := hrep.2.2.2
  rw [hold_bi, hnew_bi] at hbiEq
  rw [hold_card, hnew_card] at hcEq
  have hsav : (G.biUnion id).card - G.card < ((new ∪ G \ old).biUnion id).card - (new ∪ G \ old).card := by omega
  exact (hmax _ hrep.1 hrep.2.1).not_gt (score_lt_of_saving_lt hG1 hG2 hsav)

set_option maxHeartbeats 400000 in
theorem no_merge_remainders {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (hmax : ∀ G' : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) →
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) →
      (K.card + 1) * ((G'.biUnion id).card - G'.card) + G'.card ≤
        (K.card + 1) * ((G.biUnion id).card - G.card) + G.card)
    {g₁ g₂ : Finset (Finset (Fin n))} (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) (hgne : g₁ ≠ g₂)
    {L₁ L₂ x : Finset (Fin n)} (hL₁ : L₁ ∈ g₁) (hL₂ : L₂ ∈ g₂)
    (hxU : x ∈ K \ G.biUnion id) (hLdis : Disjoint L₁ L₂)
    (hxR₁ : ∀ A ∈ g₁.erase L₁, Disjoint x A)
    (hxR₂ : ∀ B ∈ g₂.erase L₂, Disjoint x B) :
    ∃ A ∈ g₁.erase L₁, ∃ B ∈ g₂.erase L₂, ¬ Disjoint A B := by
  by_contra! hdisR
  obtain ⟨hxK, hxnot⟩ := mem_sdiff.mp hxU
  have hL₁K : L₁ ∈ K := (hG1 g₁ hg₁).1 hL₁
  have hL₂K : L₂ ∈ K := (hG1 g₂ hg₂).1 hL₂
  have hLne : L₁ ≠ L₂ := fun h => disjoint_left.mp (hG2 g₁ hg₁ g₂ hg₂ hgne) hL₁ (h ▸ hL₂)
  let R₁ := g₁.erase L₁
  let R₂ := g₂.erase L₂
  let q₀ : Finset (Finset (Fin n)) := {L₁, L₂}
  let q₁ : Finset (Finset (Fin n)) := insert x (R₁ ∪ R₂)
  have hR12 : Disjoint R₁ R₂ :=
    disjoint_left.mpr fun Z h1 h2 =>
      disjoint_left.mp (hG2 g₁ hg₁ g₂ hg₂ hgne) (mem_of_mem_erase h1) (mem_of_mem_erase h2)
  have hxnotR : x ∉ R₁ ∪ R₂ := by
    intro h
    rcases mem_union.mp h with h | h
    · exact hxnot (mem_biUnion.mpr ⟨g₁, hg₁, mem_of_mem_erase h⟩)
    · exact hxnot (mem_biUnion.mpr ⟨g₂, hg₂, mem_of_mem_erase h⟩)
  have hq0_card : q₀.card = 2 := card_pair hLne
  have hq1_card : q₁.card = g₁.card + g₂.card - 1 := by
    dsimp [q₁, R₁, R₂]
    rw [card_insert_of_notMem hxnotR, card_union_of_disjoint hR12,
      card_erase_of_mem hL₁, card_erase_of_mem hL₂]
    have := (hG1 g₁ hg₁).2.1; have := (hG1 g₂ hg₂).2.1; omega
  have hq01 : Disjoint q₀ q₁ := by
    refine disjoint_left.mpr fun Z hZ0 hZ1 => ?_
    simp only [q₀, mem_insert, mem_singleton] at hZ0
    rcases mem_insert.mp hZ1 with rfl | hZ1
    · rcases hZ0 with rfl | rfl
      · exact hxnot (mem_biUnion.mpr ⟨g₁, hg₁, hL₁⟩)
      · exact hxnot (mem_biUnion.mpr ⟨g₂, hg₂, hL₂⟩)
    · rcases mem_union.mp hZ1 with hZ1' | hZ1' <;> rcases hZ0 with h0 | h0
      · rw [h0] at hZ1'; exact (mem_erase.mp hZ1').1 rfl
      · rw [h0] at hZ1'; exact disjoint_left.mp (hG2 g₁ hg₁ g₂ hg₂ hgne) (mem_of_mem_erase hZ1') hL₂
      · rw [h0] at hZ1'; exact disjoint_left.mp (hG2 g₁ hg₁ g₂ hg₂ hgne) hL₁ (mem_of_mem_erase hZ1')
      · rw [h0] at hZ1'; exact (mem_erase.mp hZ1').1 rfl
  have hne01 : q₀ ≠ q₁ := fun h => by
    have he : q₀ = ∅ := disjoint_self.mp (h.symm ▸ hq01); rw [he, card_empty] at hq0_card; omega
  have hq0_val : q₀ ⊆ K ∧ 2 ≤ q₀.card ∧ ∀ A ∈ q₀, ∀ B ∈ q₀, A ≠ B → Disjoint A B := by
    refine ⟨insert_subset hL₁K (singleton_subset_iff.mpr hL₂K), by omega, fun A hA B hB hne => ?_⟩
    simp only [q₀, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact (hne rfl).elim
    · exact hLdis
    · exact hLdis.symm
    · exact (hne rfl).elim
  have hq1_val : q₁ ⊆ K ∧ 2 ≤ q₁.card ∧ ∀ A ∈ q₁, ∀ B ∈ q₁, A ≠ B → Disjoint A B := by
    refine ⟨insert_subset hxK (union_subset ((erase_subset _ _).trans (hG1 g₁ hg₁).1)
        ((erase_subset _ _).trans (hG1 g₂ hg₂).1)), ?_, fun A hA B hB hne => ?_⟩
    · have := (hG1 g₁ hg₁).2.1; have := (hG1 g₂ hg₂).2.1; omega
    · rcases mem_insert.mp hA with h1 | hA' <;> rcases mem_insert.mp hB with h2 | hB'
      · exact (hne (h1.trans h2.symm)).elim
      · rw [h1]; rcases mem_union.mp hB' with hB'' | hB''
        · exact hxR₁ B hB''
        · exact hxR₂ B hB''
      · rw [h2]; rcases mem_union.mp hA' with hA'' | hA''
        · exact (hxR₁ A hA'').symm
        · exact (hxR₂ A hA'').symm
      · rcases mem_union.mp hA' with hA'' | hA'' <;> rcases mem_union.mp hB' with hB'' | hB''
        · exact (hG1 g₁ hg₁).2.2 A (mem_of_mem_erase hA'') B (mem_of_mem_erase hB'') hne
        · exact hdisR A hA'' B hB''
        · exact (hdisR B hB'' A hA'').symm
        · exact (hG1 g₂ hg₂).2.2 A (mem_of_mem_erase hA'') B (mem_of_mem_erase hB'') hne
  let old : Finset (Finset (Finset (Fin n))) := {g₁, g₂}
  let new : Finset (Finset (Finset (Fin n))) := {q₀, q₁}
  have hnew1 : ∀ q ∈ new, q ⊆ K ∧ 2 ≤ q.card ∧ ∀ A ∈ q, ∀ B ∈ q, A ≠ B → Disjoint A B := by
    intro q hq; simp only [new, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hq0_val
    · exact hq1_val
  have hnew2 : ∀ a ∈ new, ∀ b ∈ new, a ≠ b → Disjoint a b := by
    intro a ha b hb hne; simp only [new, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hne rfl).elim
    · exact hq01
    · exact hq01.symm
    · exact (hne rfl).elim
  have hold_sub : old ⊆ G := insert_subset hg₁ (singleton_subset_iff.mpr hg₂)
  have hsep : ∀ q ∈ new, ∀ h ∈ G \ old, Disjoint q h := by
    intro q hq h hh
    obtain ⟨hhG, hhold⟩ := mem_sdiff.mp hh
    have hne1 : g₁ ≠ h := fun eq => hhold (by simp [old, eq])
    have hne2 : g₂ ≠ h := fun eq => hhold (by simp [old, eq])
    simp only [new, mem_insert, mem_singleton] at hq
    refine disjoint_left.mpr fun Z hZq hZh => ?_
    rcases hq with rfl | rfl
    · simp only [q₀, mem_insert, mem_singleton] at hZq
      rcases hZq with rfl | rfl
      · exact disjoint_left.mp (hG2 g₁ hg₁ h hhG hne1) hL₁ hZh
      · exact disjoint_left.mp (hG2 g₂ hg₂ h hhG hne2) hL₂ hZh
    · rcases mem_insert.mp hZq with rfl | hZq
      · exact hxnot (mem_biUnion.mpr ⟨h, hhG, hZh⟩)
      · rcases mem_union.mp hZq with hZq | hZq
        · exact disjoint_left.mp (hG2 g₁ hg₁ h hhG hne1) (mem_of_mem_erase hZq) hZh
        · exact disjoint_left.mp (hG2 g₂ hg₂ h hhG hne2) (mem_of_mem_erase hZq) hZh
  have hrep := replace_groups hG1 hG2 old new hold_sub hnew1 hnew2 hsep
  have hold2 : ∀ a ∈ old, ∀ b ∈ old, a ≠ b → Disjoint a b :=
    fun a ha b hb => hG2 a (hold_sub ha) b (hold_sub hb)
  have hold_bi : (old.biUnion id).card = g₁.card + g₂.card := by
    rw [biUnion_card_eq_sum hold2]; dsimp [old]; rw [sum_pair hgne]
  have hnew_bi : (new.biUnion id).card = g₁.card + g₂.card + 1 := by
    rw [biUnion_card_eq_sum hnew2]; dsimp [new]
    rw [sum_pair hne01, hq0_card, hq1_card]
    have := (hG1 g₁ hg₁).2.1; have := (hG1 g₂ hg₂).2.1; omega
  have hold_card : old.card = 2 := card_pair hgne
  have hnew_card : new.card = 2 := card_pair hne01
  have hG2b := two_mul_card_le_biUnion hG1 hG2
  have hG'2b := two_mul_card_le_biUnion hrep.1 hrep.2.1
  have hbiEq := hrep.2.2.1
  have hcEq := hrep.2.2.2
  rw [hold_bi, hnew_bi] at hbiEq
  rw [hold_card, hnew_card] at hcEq
  have hsav : (G.biUnion id).card - G.card < ((new ∪ G \ old).biUnion id).card - (new ∪ G \ old).card := by omega
  exact (hmax _ hrep.1 hrep.2.1).not_gt (score_lt_of_saving_lt hG1 hG2 hsav)

theorem incidence_dependence {n k : ℕ} (U : Finset (Finset (Fin n)))
    (L : Fin k → Finset (Fin n)) (injL : Function.Injective L)
    (disjUL : ∀ i, L i ∉ U) (hbig : n < U.card + k) :
    (∃ g : (U ∪ univ.image L : Finset _) → ℝ, (∃ A, g A ≠ 0) ∧ (∑ A, g A) = 0 ∧
      ∀ x : Fin n, ∑ B, g B * (if x ∈ B.val then (1 : ℝ) else 0) = 0) ∨
    (U.card + k = n + 1 ∧
      (¬ ∃ w : Fin n → ℝ, ∀ A ∈ U ∪ univ.image L, ∑ x ∈ A, w x = 1) ∧
      ∃ g : (U ∪ univ.image L : Finset _) → ℝ, (∃ A, g A ≠ 0) ∧ 0 < (∑ A, g A) ∧
        ∀ x : Fin n, ∑ B, g B * (if x ∈ B.val then (1 : ℝ) else 0) = 0) := by
  let W := U ∪ univ.image L
  have hdisj : Disjoint U (univ.image L) := by
    refine disjoint_left.mpr fun A hAU hAV => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp hAV
    exact disjUL i hAU
  have hWcard : W.card = U.card + k := by
    dsimp [W]
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ injL, card_univ, Fintype.card_fin]
  let Φ : (W → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun g x => ∑ B : W, g B * (if x ∈ B.val then (1 : ℝ) else 0)
      map_add' := fun g₁ g₂ => by ext x; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c g => by ext x; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
  let Ψ : (W → ℝ) →ₗ[ℝ] ((Fin n → ℝ) × ℝ) :=
    { toFun := fun g => (Φ g, ∑ B : W, g B)
      map_add' := fun g₁ g₂ => by ext <;> simp [Φ.map_add, Finset.sum_add_distrib]
      map_smul' := fun c g => by ext <;> simp [Φ.map_smul, Finset.mul_sum] }
  by_cases hgt : n + 1 < U.card + k
  · left
    have hrank : Module.finrank ℝ ((Fin n → ℝ) × ℝ) < Module.finrank ℝ (W → ℝ) := by
      simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
        Fintype.card_coe, Fintype.card_fin]
      omega
    have hnotinj : ¬ Function.Injective Ψ := fun hinj =>
      hrank.not_ge (LinearMap.finrank_le_finrank_of_injective hinj)
    rw [injective_iff_map_eq_zero] at hnotinj
    push Not at hnotinj
    obtain ⟨g, hΨ0, hgnz⟩ := hnotinj
    have hΦ0 : Φ g = 0 := congrArg Prod.fst hΨ0
    have hsum0 : ∑ B : W, g B = 0 := congrArg Prod.snd hΨ0
    have hex : ∃ A : W, g A ≠ 0 := by
      by_contra! hall
      exact hgnz (funext hall)
    exact ⟨g, hex, hsum0, fun x => congrFun hΦ0 x⟩
  · have heq : U.card + k = n + 1 := by omega
    have hrank : Module.finrank ℝ (Fin n → ℝ) < Module.finrank ℝ (W → ℝ) := by
      simp only [Module.finrank_pi, Fintype.card_coe, Fintype.card_fin]
      omega
    have hnotinj : ¬ Function.Injective Φ := fun hinj =>
      hrank.not_ge (LinearMap.finrank_le_finrank_of_injective hinj)
    rw [injective_iff_map_eq_zero] at hnotinj
    push Not at hnotinj
    obtain ⟨g, hΦ0, hgnz⟩ := hnotinj
    have hex : ∃ A : W, g A ≠ 0 := by
      by_contra! hall
      exact hgnz (funext hall)
    have hcol : ∀ x : Fin n, ∑ B : W, g B * (if x ∈ B.val then (1 : ℝ) else 0) = 0 :=
      fun x => congrFun hΦ0 x
    by_cases hsum : (∑ B : W, g B) = 0
    · exact Or.inl ⟨g, hex, hsum, hcol⟩
    · have hnoW : ¬ ∃ w : Fin n → ℝ, ∀ A ∈ W, ∑ x ∈ A, w x = 1 := by
        rintro ⟨w, hw⟩
        apply hsum
        calc ∑ B : W, g B = ∑ B : W, g B * (∑ x ∈ B.val, w x) := by
              refine sum_congr rfl fun B _ => ?_
              rw [hw B.val B.property, mul_one]
          _ = ∑ B : W, ∑ x : Fin n, g B * (if x ∈ B.val then (1 : ℝ) else 0) * w x := by
              refine sum_congr rfl fun B _ => ?_
              rw [Finset.mul_sum]
              have : ∑ x : Fin n, g B * (if x ∈ B.val then (1 : ℝ) else 0) * w x =
                  ∑ x : Fin n, if x ∈ B.val then g B * w x else 0 := by
                refine sum_congr rfl fun x _ => ?_; split_ifs <;> ring
              rw [this, Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ x : Fin n, (∑ B : W, g B * (if x ∈ B.val then (1 : ℝ) else 0)) * w x := by
              rw [Finset.sum_comm]
              refine sum_congr rfl fun x _ => by rw [Finset.sum_mul]
          _ = 0 := by simp only [hcol, zero_mul, sum_const_zero]
      rcases lt_or_gt_of_ne hsum with hneg | hpos
      · refine Or.inr ⟨heq, hnoW, fun B => -g B, ?_, ?_, ?_⟩
        · obtain ⟨A, hA⟩ := hex; exact ⟨A, neg_ne_zero.mpr hA⟩
        · rw [sum_neg_distrib]; linarith
        · intro x; simp only [neg_mul, sum_neg_distrib]; rw [hcol x, neg_zero]
      · exact Or.inr ⟨heq, hnoW, g, hex, hpos, hcol⟩

lemma row_equations {n k : ℕ} (U : Finset (Finset (Fin n)))
    (L : Fin k → Finset (Fin n)) (injL : Function.Injective L)
    (_disjUL : ∀ i, L i ∉ U)
    (hsize : ∀ A ∈ U ∪ univ.image L, 2 ≤ A.card)
    (linear : ∀ A ∈ U ∪ univ.image L, ∀ B ∈ U ∪ univ.image L, A ≠ B → (A ∩ B).card ≤ 1)
    (umeet : ∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty)
    (lmeet : ∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty)
    (g : (U ∪ univ.image L : Finset _) → ℝ)
    (hcol : ∀ x : Fin n, ∑ B, g B * (if x ∈ B.val then (1 : ℝ) else 0) = 0) :
    let W := U ∪ univ.image L
    let T := ∑ B : W, g B
    (∀ A : W, A.val ∈ U → T + ((A.val.card : ℝ) - 1) * g A = 0) ∧
    (∀ i : Fin k, let Li : W := ⟨L i, mem_union_right U (mem_image_of_mem L (mem_univ i))⟩
      T + (((L i).card : ℝ) - 1) * g Li =
        ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i) (L j)),
          g ⟨L j, mem_union_right U (mem_image_of_mem L (mem_univ j))⟩) := by
  intro W T
  have hinner (A : W) : ∑ B : W, g B * ((A.val ∩ B.val).card : ℝ) = 0 := by
    have h1 : ∀ B : W, ((A.val ∩ B.val).card : ℝ) = ∑ x ∈ A.val, (if x ∈ B.val then (1 : ℝ) else 0) := by
      intro B
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => hcol x
  have hcard1 {A B : W} (hne : A ≠ B) (hmeet : (A.val ∩ B.val).Nonempty) :
      ((A.val ∩ B.val).card : ℝ) = 1 := by
    have hpos := Finset.card_pos.mpr hmeet
    have hle := linear A.val A.property B.val B.property (fun h => hne (Subtype.ext h))
    have : (A.val ∩ B.val).card = 1 := by omega
    exact_mod_cast this
  constructor
  · intro A hAU
    have hsum := hinner A
    have hterm (B : W) : g B * ((A.val ∩ B.val).card : ℝ) =
        g B + (if B = A then ((A.val.card : ℝ) - 1) * g A else 0) := by
      by_cases hBA : B = A
      · subst hBA; rw [inter_self]; simp; ring
      · have hne : A ≠ B := fun h => hBA h.symm
        have hmeet : (A.val ∩ B.val).Nonempty := by
          rcases mem_union.mp B.property with hBU | hBV
          · exact umeet A.val hAU B.val hBU (fun h => hne (Subtype.ext h))
          · obtain ⟨j, _, hj⟩ := mem_image.mp hBV
            rw [← hj, inter_comm]
            exact lmeet j A.val hAU
        rw [hcard1 hne hmeet, mul_one, if_neg hBA, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib] at hsum
    simpa [T] using hsum
  · intro i
    let Li : W := ⟨L i, mem_union_right U (mem_image_of_mem L (mem_univ i))⟩
    have hsum := hinner Li
    have hnotd_self : ¬ Disjoint (L i) (L i) := by
      intro hd
      have he : L i = ∅ := disjoint_self.mp hd
      have h2 := hsize (L i) Li.property
      rw [he, card_empty] at h2
      omega
    have hterm (B : W) : g B * ((L i ∩ B.val).card : ℝ) =
        g B + (if B = Li then (((L i).card : ℝ) - 1) * g Li else 0) -
          (if Disjoint (L i) B.val then g B else 0) := by
      by_cases hBL : B = Li
      · subst hBL; rw [if_pos rfl, if_neg hnotd_self, inter_self]; ring
      · by_cases hd : Disjoint (L i) B.val
        · rw [Finset.disjoint_iff_inter_eq_empty.mp hd, card_empty]
          simp [hBL, hd]
        · have hmeet : (L i ∩ B.val).Nonempty := not_disjoint_iff_nonempty_inter.mp hd
          rw [hcard1 (fun h => hBL h.symm) hmeet]
          simp [hBL, hd]
    dsimp only [Li] at hsum
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
    have hite : (∑ B : W, if B = Li then (((L i).card : ℝ) - 1) * g Li else 0) =
        (((L i).card : ℝ) - 1) * g Li := by simp
    have hdisj_sum : (∑ B : W, if Disjoint (L i) B.val then g B else 0) =
        ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i) (L j)),
          g ⟨L j, mem_union_right U (mem_image_of_mem L (mem_univ j))⟩ := by
      rw [← Finset.sum_filter]
      let f : Fin k → W := fun j => ⟨L j, mem_union_right U (mem_image_of_mem L (mem_univ j))⟩
      symm
      refine Finset.sum_nbij f ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
      · intro a _ b _ hab
        exact injL (congrArg Subtype.val hab)
      · intro B hB
        have hdisB : Disjoint (L i) B.val := (mem_filter.mp hB).2
        have hBV : B.val ∈ univ.image L := by
          rcases mem_union.mp B.property with hBU | hBV
          · exact ((lmeet i B.val hBU).not_disjoint hdisB).elim
          · exact hBV
        obtain ⟨j, _, hj⟩ := mem_image.mp hBV
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj ▸ hdisB⟩, Subtype.ext hj⟩
    rw [hite, hdisj_sum] at hsum
    change T + (((L i).card : ℝ) - 1) * g Li - _ = 0 at hsum
    linarith

lemma positive_star_of_row_eq {n r k : ℕ} (hr : 3 ≤ r)
    (L : Fin k → Finset (Fin n)) (hsizeL : ∀ i, r ≤ (L i).card)
    (f : Fin k → ℝ) (T : ℝ) (hT : 0 ≤ T) (hposEx : ∃ i, 0 < f i)
    (hrow : ∀ i : Fin k, T + (((L i).card : ℝ) - 1) * f i =
      ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i) (L j)), f j) :
    let P := univ.filter (fun i : Fin k => 0 < f i)
    ∃ (S : Finset (Fin k)) (i₀ : Fin k),
      i₀ ∈ S ∧ S ⊆ P ∧ (∀ j ∈ S, j ≠ i₀ → Disjoint (L i₀) (L j)) ∧
      r ≤ S.card ∧ (0 < T → r + 1 ≤ S.card) := by
  intro P
  have hPne : P.Nonempty := by
    obtain ⟨i, hi⟩ := hposEx
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i₀, hi₀P, hmax⟩ := exists_max_image P f hPne
  have hf0 : 0 < f i₀ := (mem_filter.mp hi₀P).2
  let N := P.filter (fun j : Fin k => Disjoint (L i₀) (L j))
  let S := insert i₀ N
  have hi0notN : i₀ ∉ N := by
    intro h
    have hd : Disjoint (L i₀) (L i₀) := (mem_filter.mp h).2
    have he : L i₀ = ∅ := disjoint_self.mp hd
    have := hsizeL i₀
    rw [he, card_empty] at this
    omega
  have hSsub : S ⊆ P := insert_subset hi₀P (filter_subset _ P)
  have hScard : S.card = N.card + 1 := card_insert_of_notMem hi0notN
  have hsum_le : ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i₀) (L j)), f j ≤
      (N.card : ℝ) * f i₀ := by
    have hsplit : ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i₀) (L j)), f j ≤
        ∑ j ∈ N, f j := by
      have hNsub : N ⊆ univ.filter (fun j : Fin k => Disjoint (L i₀) (L j)) := by
        intro j hj
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
      rw [← sum_sdiff hNsub]
      have hnonpos : ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i₀) (L j)) \ N, f j ≤ 0 := by
        refine sum_nonpos fun j hj => ?_
        obtain ⟨hj1, hj2⟩ := mem_sdiff.mp hj
        have hd := (mem_filter.mp hj1).2
        by_contra! hpos
        exact hj2 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpos⟩, hd⟩)
      linarith
    calc ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i₀) (L j)), f j
        ≤ ∑ j ∈ N, f j := hsplit
      _ ≤ ∑ _j ∈ N, f i₀ := sum_le_sum fun j hj => hmax j (mem_filter.mp hj).1
      _ = (N.card : ℝ) * f i₀ := by simp
  have hrow0 := hrow i₀
  have hrle : (r : ℝ) - 1 ≤ ((L i₀).card : ℝ) - 1 := by
    have : (r : ℝ) ≤ (L i₀).card := by exact_mod_cast hsizeL i₀
    linarith
  have hmul_le : ((r : ℝ) - 1) * f i₀ ≤ (((L i₀).card : ℝ) - 1) * f i₀ :=
    mul_le_mul_of_nonneg_right hrle hf0.le
  have hNge : r - 1 ≤ N.card := by
    have hreal : ((r : ℝ) - 1) * f i₀ ≤ (N.card : ℝ) * f i₀ := by linarith
    have hcancel : (r : ℝ) - 1 ≤ (N.card : ℝ) := le_of_mul_le_mul_right hreal hf0
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    exact_mod_cast (hcast.symm ▸ hcancel)
  refine ⟨S, i₀, mem_insert_self _ _, hSsub, ?_, by omega, ?_⟩
  · intro j hj hne
    rcases mem_insert.mp hj with rfl | hjN
    · exact (hne rfl).elim
    · exact (mem_filter.mp hjN).2
  · intro hTpos
    have hstrict : ((r : ℝ) - 1) * f i₀ < (N.card : ℝ) * f i₀ := by linarith
    have hcancel : (r : ℝ) - 1 < (N.card : ℝ) := lt_of_mul_lt_mul_right hstrict hf0.le
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hnat : r - 1 < N.card := by exact_mod_cast (hcast.symm ▸ hcancel)
    omega

/-- Star synchronization / dead-remainder dichotomy derived directly from `no_augment5` and `no_merge_remainders`. -/
theorem star_sync {n k : ℕ} (L : Fin k → Finset (Fin n)) (R : Fin k → Finset (Finset (Fin n)))
    (U : Finset (Finset (Fin n)))
    (hno5 : ∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (∀ A ∈ R i, Disjoint x A) → ∃ B ∈ R j, ¬ Disjoint y B)
    (hnomerge : ∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U,
      (∀ A ∈ R i, Disjoint x A) → (∀ B ∈ R j, Disjoint x B) →
      ∃ A ∈ R i, ∃ B ∈ R j, ¬ Disjoint A B)
    (S : Finset (Fin k)) (i₀ : Fin k) (hi₀ : i₀ ∈ S) (hScard : 2 ≤ S.card)
    (hstar : ∀ j ∈ S, j ≠ i₀ → Disjoint (L i₀) (L j)) :
    (∃ a ∈ S, ∀ x ∈ U, ∃ B ∈ R a, ¬ Disjoint x B) ∨
    (∃ x ∈ U,
      (∀ a ∈ S, (∀ B ∈ R a, Disjoint x B) ∧ (∀ y ∈ U, y ≠ x → ∃ B ∈ R a, ¬ Disjoint y B)) ∧
      (∀ j ∈ S, j ≠ i₀ → ∃ A ∈ R i₀, ∃ B ∈ R j, ¬ Disjoint A B)) := by
  by_cases hdead : ∃ a ∈ S, ∀ x ∈ U, ∃ B ∈ R a, ¬ Disjoint x B
  · exact Or.inl hdead
  · right
    push Not at hdead
    obtain ⟨x, hxU, hxfree0⟩ := hdead i₀ hi₀
    have hother_ex : ∃ j₁ ∈ S, j₁ ≠ i₀ := by
      have hne : (S.erase i₀).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi₀]; omega)
      obtain ⟨j₁, hj₁⟩ := hne
      exact ⟨j₁, mem_of_mem_erase hj₁, (mem_erase.mp hj₁).1⟩
    obtain ⟨j₁, hj₁S, hj₁ne⟩ := hother_ex
    have huniq_other : ∀ j ∈ S, j ≠ i₀ → ∀ y ∈ U, (∀ B ∈ R j, Disjoint y B) → y = x := by
      intro j hjS hjne y hyU hyfree
      by_contra hyx
      obtain ⟨B, hBR, hnotd⟩ := hno5 i₀ j hjne.symm (hstar j hjS hjne) x hxU y hyU (Ne.symm hyx) hxfree0
      exact hnotd (hyfree B hBR)
    obtain ⟨x₁, hx₁U, hx₁free⟩ := hdead j₁ hj₁S
    have hx₁eq : x₁ = x := huniq_other j₁ hj₁S hj₁ne x₁ hx₁U hx₁free
    have huniq0 : ∀ y ∈ U, (∀ A ∈ R i₀, Disjoint y A) → y = x := by
      intro y hyU hyfree
      by_contra hyx
      obtain ⟨B, hBR, hnotd⟩ := hno5 i₀ j₁ hj₁ne.symm (hstar j₁ hj₁S hj₁ne) y hyU x₁ hx₁U (by rw [hx₁eq]; exact hyx) hyfree
      exact hnotd (hx₁free B hBR)
    refine ⟨x, hxU, ?_, ?_⟩
    · intro a haS
      by_cases ha0 : a = i₀
      · subst ha0
        refine ⟨hxfree0, fun y hyU hyx => ?_⟩
        by_contra! hall
        exact hyx (huniq0 y hyU hall)
      · obtain ⟨xa, hxaU, hxafree⟩ := hdead a haS
        have hxaeq : xa = x := huniq_other a haS ha0 xa hxaU hxafree
        refine ⟨hxaeq ▸ hxafree, fun y hyU hyx => ?_⟩
        by_contra! hall
        exact hyx (huniq_other a haS ha0 y hyU hall)
    · intro j hjS hjne
      obtain ⟨xj, hxjU, hxjfree⟩ := hdead j hjS
      have hxjeq : xj = x := huniq_other j hjS hjne xj hxjU hxjfree
      exact hnomerge i₀ j hjne.symm (hstar j hjS hjne) x hxU hxfree0 (hxjeq ▸ hxjfree)

lemma sum_deg_eq_sum_card {n : ℕ} (K : Finset (Finset (Fin n))) :
    ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card = ∑ A ∈ K, A.card := by
  have h1 : ∀ v : Fin n, (K.filter (fun A => v ∈ A)).card = ∑ A ∈ K, if v ∈ A then 1 else 0 :=
    fun v => by simp [Finset.sum_boole]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp

lemma local_packing_sum {n : ℕ} (K : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) (v : Fin n) :
    ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) ≤ n - 1 := by
  let F := K.filter (fun A => v ∈ A)
  have hdis : (F : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase v) := by
    intro A hA B hB hAB
    obtain ⟨hAK, hvA⟩ := mem_filter.mp hA
    obtain ⟨hBK, hvB⟩ := mem_filter.mp hB
    refine disjoint_left.mpr fun y hyA hyB => ?_
    have hyv : y ≠ v := (mem_erase.mp hyA).1
    have hboth : ({v, y} : Finset (Fin n)) ⊆ A ∩ B :=
      insert_subset (mem_inter.mpr ⟨hvA, hvB⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_of_mem_erase hyA, mem_of_mem_erase hyB⟩))
    have hle := (card_le_card hboth).trans (hlin A hAK B hBK hAB)
    rw [card_pair hyv.symm] at hle
    omega
  have hsub : F.biUnion (fun A => A.erase v) ⊆ (univ : Finset (Fin n)).erase v := by
    intro y hy
    obtain ⟨A, _, hyA⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp hyA).1, mem_univ _⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hdis, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hcard
  have heq : ∑ A ∈ F, (A.erase v).card = ∑ A ∈ F, (A.card - 1) :=
    sum_congr rfl fun A hA => card_erase_of_mem (mem_filter.mp hA).2
  dsimp only [F] at hcard heq
  omega

set_option maxHeartbeats 400000 in
/-- Bottom-band cardinality bound: at `n = r^2 + r - 1` (`3 ≤ r`), EVERY linear hypergraph `K`
with all supports of size at least `r` satisfies `K.card ≤ n + 2 * r`. -/
theorem bottom_band_card_le {n r : ℕ} (hr : 3 ≤ r) (hn : n = r * r + r - 1)
    (K : Finset (Finset (Fin n))) (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    K.card ≤ n + 2 * r := by
  let deg (v : Fin n) := (K.filter (fun A => v ∈ A)).card
  have hsum_deg : ∑ v : Fin n, deg v = ∑ A ∈ K, A.card := sum_deg_eq_sum_card K
  have hdeg_local (v : Fin n) : ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) ≤ n - 1 :=
    local_packing_sum K hlin v
  have hn_id : n - 1 = (r + 2) * (r - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
    zify [show 1 ≤ (3 + m) * (3 + m) + (3 + m) by nlinarith,
          show 1 ≤ n by omega, show 1 ≤ 3 + m by omega] at hn ⊢
    rw [hn]; ring
  have hdeg_ub (v : Fin n) : deg v ≤ r + 2 := by
    have h1 := hdeg_local v
    have h2 : deg v * (r - 1) ≤ ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) := by
      calc deg v * (r - 1) = ∑ _A ∈ K.filter (fun A => v ∈ A), (r - 1) := by simp [deg]
        _ ≤ ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) :=
          sum_le_sum fun A hA => by have := hsize A (mem_filter.mp hA).1; omega
    have h3 : deg v * (r - 1) ≤ (r + 2) * (r - 1) := by omega
    exact Nat.le_of_mul_le_mul_right h3 (by omega : 0 < r - 1)
  have hprod_id : n * (r + 2) = r * (r * r + 3 * r) + (r - 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
    zify [show 1 ≤ (3 + m) * (3 + m) + (3 + m) by nlinarith, show 2 ≤ 3 + m by omega] at hn ⊢
    rw [hn]; ring
  by_cases hnonunif : ∃ B ∈ K, r + 1 ≤ B.card
  · obtain ⟨B, hBK, hBcard⟩ := hnonunif
    have hdeg_on_B (v : Fin n) (hv : v ∈ B) : deg v ≤ r + 1 := by
      have h1 := hdeg_local v
      have hBmem : B ∈ K.filter (fun A => v ∈ A) := mem_filter.mpr ⟨hBK, hv⟩
      rw [← add_sum_erase _ _ hBmem] at h1
      have h2 : (deg v - 1) * (r - 1) ≤ ∑ A ∈ (K.filter (fun A => v ∈ A)).erase B, (A.card - 1) := by
        calc (deg v - 1) * (r - 1) = ∑ _A ∈ (K.filter (fun A => v ∈ A)).erase B, (r - 1) := by
              rw [sum_const, smul_eq_mul, card_erase_of_mem hBmem]
          _ ≤ ∑ A ∈ (K.filter (fun A => v ∈ A)).erase B, (A.card - 1) :=
              sum_le_sum fun A hA => by have := hsize A (mem_filter.mp (mem_of_mem_erase hA)).1; omega
      have h3 : (deg v - 1) * (r - 1) + r ≤ (r + 2) * (r - 1) := by omega
      have h4 : (deg v - 1) * (r - 1) < (r + 1) * (r - 1) := by
        have hstep : (r + 1) * (r - 1) + (r - 1) = (r + 2) * (r - 1) := by ring
        omega
      have h5 : deg v - 1 < r + 1 := Nat.lt_of_mul_lt_mul_right h4
      omega
    have hsum_ub : ∑ v : Fin n, deg v + B.card ≤ n * (r + 2) := by
      have hsplit : ∑ v : Fin n, deg v = (∑ v ∈ B, deg v) + (∑ v ∈ univ \ B, deg v) := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ B)]
      have hBsum : ∑ v ∈ B, deg v ≤ B.card * (r + 1) := by
        calc ∑ v ∈ B, deg v ≤ ∑ _v ∈ B, (r + 1) := sum_le_sum hdeg_on_B
          _ = B.card * (r + 1) := by simp
      have hCsum : ∑ v ∈ univ \ B, deg v ≤ (n - B.card) * (r + 2) := by
        calc ∑ v ∈ univ \ B, deg v ≤ ∑ _v ∈ univ \ B, (r + 2) := sum_le_sum fun v _ => hdeg_ub v
          _ = (univ \ B).card * (r + 2) := by simp
          _ = (n - B.card) * (r + 2) := by rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin]
      have hBn : B.card ≤ n := by simpa using card_le_univ B
      have halg : B.card * (r + 1) + (n - B.card) * (r + 2) + B.card = n * (r + 2) := by
        zify [hBn]; ring
      omega
    have hsum_lb : r * K.card + (B.card - r) ≤ ∑ A ∈ K, A.card := by
      rw [← add_sum_erase _ _ hBK]
      have h1 : (K.card - 1) * r ≤ ∑ A ∈ K.erase B, A.card := by
        calc (K.card - 1) * r = ∑ _A ∈ K.erase B, r := by rw [sum_const, smul_eq_mul, card_erase_of_mem hBK]
          _ ≤ ∑ A ∈ K.erase B, A.card := sum_le_sum fun A hA => hsize A (mem_of_mem_erase hA)
      have hK1 : 1 ≤ K.card := card_pos.mpr ⟨B, hBK⟩
      have halg : r * K.card + (B.card - r) = B.card + (K.card - 1) * r := by
        zify [hK1, show r ≤ B.card by omega]; ring
      omega
    have hstrict : r * K.card < r * (r * r + 3 * r) := by
      have : r * K.card + (2 * B.card - r) ≤ n * (r + 2) := by omega
      omega
    have hlt : K.card < r * r + 3 * r := Nat.lt_of_mul_lt_mul_left hstrict
    have heq : n + 2 * r = r * r + 3 * r - 1 := by omega
    omega
  · push Not at hnonunif
    have hunif : ∀ A ∈ K, A.card = r := fun A hA => by
      have h1 := hsize A hA; have h2 := hnonunif A hA; omega
    by_contra! hbig
    have hKge : r * r + 3 * r ≤ K.card := by omega
    have hsum_eq : ∑ v : Fin n, deg v = r * K.card := by
      rw [hsum_deg]
      calc ∑ A ∈ K, A.card = ∑ _A ∈ K, r := sum_congr rfl hunif
        _ = r * K.card := by simp [Nat.mul_comm]
    let S := (univ : Finset (Fin n)).filter (fun v => deg v ≤ r + 1)
    have hS_ub : S.card ≤ r - 2 := by
      have h1 : S.card + ∑ v : Fin n, deg v ≤ n * (r + 2) := by
        have hdef : ∑ v : Fin n, (r + 2 - deg v) + ∑ v : Fin n, deg v = n * (r + 2) := by
          rw [← sum_add_distrib]
          calc ∑ v : Fin n, (r + 2 - deg v + deg v) = ∑ _v : Fin n, (r + 2) :=
                sum_congr rfl fun v _ => Nat.sub_add_cancel (hdeg_ub v)
            _ = n * (r + 2) := by simp
        have hSle : S.card ≤ ∑ v : Fin n, (r + 2 - deg v) := by
          calc S.card = ∑ _v ∈ S, 1 := by simp
            _ ≤ ∑ v ∈ S, (r + 2 - deg v) := sum_le_sum fun v hv => by
                have := (mem_filter.mp hv).2; omega
            _ ≤ ∑ v : Fin n, (r + 2 - deg v) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        omega
      have h2 : r * (r * r + 3 * r) ≤ r * K.card := Nat.mul_le_mul_left r hKge
      omega
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hall : ∀ v : Fin n, deg v = r + 2 := fun v => by
        have hle := hdeg_ub v
        have hnot : v ∉ S := by rw [hempty]; exact notMem_empty v
        have : ¬ deg v ≤ r + 1 := fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
        omega
      have htot : ∑ v : Fin n, deg v = n * (r + 2) := by
        calc ∑ v : Fin n, deg v = ∑ _v : Fin n, (r + 2) := sum_congr rfl fun v _ => hall v
          _ = n * (r + 2) := by simp
      have hdiv : r ∣ r - 2 := by
        have : r * K.card = r * (r * r + 3 * r) + (r - 2) := by omega
        refine ⟨K.card - (r * r + 3 * r), ?_⟩
        have hsub : r * (K.card - (r * r + 3 * r)) = r * K.card - r * (r * r + 3 * r) :=
          Nat.mul_sub_left_distrib r K.card (r * r + 3 * r)
        omega
      have hle_div := Nat.le_of_dvd (by omega : 0 < r - 2) hdiv
      omega
    obtain ⟨u, huS⟩ := hSne
    have hdu : deg u ≤ r + 1 := (mem_filter.mp huS).2
    let cov (v : Fin n) := (K.filter (fun A => v ∈ A)).biUnion (fun A => A.erase v)
    have hcov_card_le (v : Fin n) : (cov v).card ≤ deg v * (r - 1) := by
      calc (cov v).card ≤ ∑ A ∈ K.filter (fun A => v ∈ A), (A.erase v).card := card_biUnion_le
        _ = ∑ _A ∈ K.filter (fun A => v ∈ A), (r - 1) := sum_congr rfl fun A hA => by
            rw [card_erase_of_mem (mem_filter.mp hA).2, hunif A (mem_filter.mp hA).1]
        _ = deg v * (r - 1) := by simp [deg]
    have hcov_full (v : Fin n) (hv : deg v = r + 2) : cov v = (univ : Finset (Fin n)).erase v := by
      let F := K.filter (fun A => v ∈ A)
      have hdis : (F : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase v) := by
        intro A hA B hB hAB
        obtain ⟨hAK, hvA⟩ := mem_filter.mp hA
        obtain ⟨hBK, hvB⟩ := mem_filter.mp hB
        refine disjoint_left.mpr fun y hyA hyB => ?_
        have hyv : y ≠ v := (mem_erase.mp hyA).1
        have hboth : ({v, y} : Finset (Fin n)) ⊆ A ∩ B :=
          insert_subset (mem_inter.mpr ⟨hvA, hvB⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_of_mem_erase hyA, mem_of_mem_erase hyB⟩))
        have hle := (card_le_card hboth).trans (hlin A hAK B hBK hAB)
        rw [card_pair hyv.symm] at hle
        omega
      have hsub : cov v ⊆ (univ : Finset (Fin n)).erase v := by
        intro y hy
        obtain ⟨A, _, hyA⟩ := mem_biUnion.mp hy
        exact mem_erase.mpr ⟨(mem_erase.mp hyA).1, mem_univ _⟩
      apply eq_of_subset_of_card_le hsub
      rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
      dsimp [cov]
      rw [card_biUnion hdis]
      have hsumF : ∑ A ∈ F, (A.erase v).card = (r + 2) * (r - 1) := by
        calc ∑ A ∈ F, (A.erase v).card = ∑ _A ∈ F, (r - 1) := sum_congr rfl fun A hA => by
              rw [card_erase_of_mem (mem_filter.mp hA).2, hunif A (mem_filter.mp hA).1]
          _ = deg v * (r - 1) := by simp [F, deg]
          _ = (r + 2) * (r - 1) := by rw [hv]
      omega
    let miss := (univ : Finset (Fin n)).erase u \ cov u
    have hmiss_sub : miss ⊆ S.erase u := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_sdiff.mp hw
      have hwu : w ≠ u := (mem_erase.mp hw1).1
      refine mem_erase.mpr ⟨hwu, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      by_contra! hgt
      have hdw : deg w = r + 2 := by have := hdeg_ub w; omega
      have hu_in : u ∈ cov w := by
        rw [hcov_full w hdw]
        exact mem_erase.mpr ⟨hwu.symm, mem_univ _⟩
      obtain ⟨A, hAF, huA⟩ := mem_biUnion.mp hu_in
      obtain ⟨hAK, hwA⟩ := mem_filter.mp hAF
      exact hw2 (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨hAK, mem_of_mem_erase huA⟩, mem_erase.mpr ⟨hwu, hwA⟩⟩)
    have hmiss_card : r - 1 ≤ miss.card := by
      have h2 : ((univ : Finset (Fin n)).erase u).card - (cov u).card ≤ miss.card :=
        le_card_sdiff (cov u) ((univ : Finset (Fin n)).erase u)
      rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin] at h2
      have h3 := (hcov_card_le u).trans (Nat.mul_le_mul_right (r - 1) hdu)
      have h4 : (r + 1) * (r - 1) + (r - 1) = (r + 2) * (r - 1) := by ring
      omega
    have hSge : r ≤ S.card := by
      have hle := card_le_card hmiss_sub
      rw [card_erase_of_mem huS] at hle
      have : 1 ≤ S.card := card_pos.mpr ⟨u, huS⟩
      omega
    omega

set_option maxHeartbeats 600000 in
/-- Universal Branch-1 incidence-sum lower bound (`r * (n + 2 * r + 2) ≤ ∑ A ∈ K, A.card`) and
elimination of both the bottom band (`n = r^2 + r - 1`) and second band (`n = r^2 + r`). -/
theorem branch1_incidence_and_n_bounds {n r k : ℕ} (hr : 3 ≤ r)
    (K : Finset (Finset (Fin n))) (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (L : Fin k → Finset (Fin n)) (U : Finset (Finset (Fin n)))
    (hLK : ∀ i, L i ∈ K) (hinjL : Function.Injective L)
    (hUK : U ⊆ K) (hLnotU : ∀ i, L i ∉ U)
    (hUmeet : ∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty)
    (hLmeet' : ∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty)
    (hKge : n + 1 + k ≤ K.card)
    (hnoW : ¬ ∃ w : Fin n → ℝ, ∀ A ∈ U ∪ univ.image L, ∑ x ∈ A, w x = 1)
    (g : (U ∪ univ.image L : Finset _) → ℝ)
    (hsumPos : 0 < ∑ B, g B)
    (hcol0 : ∀ x : Fin n, ∑ B, g B * (if x ∈ B.val then (1 : ℝ) else 0) = 0) :
    r * (n + 2 * r + 2) ≤ (∑ A ∈ K, A.card) ∧ n ≠ r * r + r - 1 ∧ n ≠ r * r + r := by
  let W : Finset (Finset (Fin n)) := U ∪ univ.image L
  have hWsub : W ⊆ K := union_subset hUK (by
    intro A hA; obtain ⟨i, _, rfl⟩ := mem_image.mp hA; exact hLK i)
  have hWsize : ∀ A ∈ W, 2 ≤ A.card := fun A hA => by have := size A (hWsub hA); omega
  have hWlin : ∀ A ∈ W, ∀ B ∈ W, A ≠ B → (A ∩ B).card ≤ 1 :=
    fun A hA B hB => linear A (hWsub hA) B (hWsub hB)
  let T : ℝ := ∑ B : W, g B
  let h : W → ℝ := fun B => g B / T
  have hTne : T ≠ 0 := hsumPos.ne'
  have hh_sum : ∑ B : W, h B = 1 := by
    change (∑ B : W, g B / T) = 1
    rw [← Finset.sum_div]
    exact div_self hTne
  have hh_col : ∀ x : Fin n, ∑ B : W, h B * (if x ∈ B.val then (1 : ℝ) else 0) = 0 := by
    intro x
    change (∑ B : W, g B / T * (if x ∈ B.val then (1 : ℝ) else 0)) = 0
    have : (∑ B : W, g B / T * (if x ∈ B.val then (1 : ℝ) else 0)) =
        (∑ B : W, g B * (if x ∈ B.val then (1 : ℝ) else 0)) / T := by
      rw [Finset.sum_div]
      refine sum_congr rfl fun B _ => by ring
    rw [this, hcol0 x, zero_div]
  obtain ⟨hrowU, hrowV⟩ := row_equations U L hinjL hLnotU hWsize hWlin hUmeet hLmeet' h hh_col
  let Li (i : Fin k) : W := ⟨L i, mem_union_right U (mem_image_of_mem L (mem_univ i))⟩
  let f : Fin k → ℝ := fun i => h (Li i)
  have hhU_eq : ∀ A : W, A.val ∈ U → h A = -((1 : ℝ) / ((A.val.card : ℝ) - 1)) := by
    intro A hAU
    have hrA := hrowU A hAU
    rw [hh_sum] at hrA
    have hw : (0 : ℝ) < (A.val.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ A.val.card := by exact_mod_cast hWsize A.val A.property
      linarith
    field_simp [hw.ne']
    linarith
  have hsum_card : ∑ B : W, (B.val.card : ℝ) * h B = 0 := by
    have h1 : ∀ B : W, (B.val.card : ℝ) * h B = ∑ x : Fin n, h B * (if x ∈ B.val then (1 : ℝ) else 0) := by
      intro B
      rw [← Finset.mul_sum, Finset.sum_boole]
      simp [mul_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun x _ => hh_col x
  have hdefect_eq : ∑ B : W, ((B.val.card : ℝ) - r) * (-h B) = (r : ℝ) := by
    have hsub : ∑ B : W, ((B.val.card : ℝ) - r) * h B = -(r : ℝ) := by
      calc ∑ B : W, ((B.val.card : ℝ) - r) * h B
          = (∑ B : W, (B.val.card : ℝ) * h B) - (r : ℝ) * (∑ B : W, h B) := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = -(r : ℝ) := by rw [hsum_card, hh_sum]; ring
    have hneg : ∑ B : W, ((B.val.card : ℝ) - r) * (-h B) = -(∑ B : W, ((B.val.card : ℝ) - r) * h B) := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]
    linarith
  have hsplit_defect :
      (∑ A ∈ U, ((A.card : ℝ) - r) / ((A.card : ℝ) - 1)) +
      (∑ i : Fin k, (((L i).card : ℝ) - r) * (-f i)) = (r : ℝ) := by
    have hsplit : ∑ B : W, ((B.val.card : ℝ) - r) * (-h B) =
        (∑ B ∈ (univ : Finset W).filter (fun B => B.val ∈ U), ((B.val.card : ℝ) - r) * (-h B)) +
        (∑ B ∈ (univ : Finset W).filter (fun B => B.val ∉ U), ((B.val.card : ℝ) - r) * (-h B)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hpartU : ∑ B ∈ (univ : Finset W).filter (fun B => B.val ∈ U), ((B.val.card : ℝ) - r) * (-h B) =
        ∑ A ∈ U, ((A.card : ℝ) - r) / ((A.card : ℝ) - 1) := by
      refine Finset.sum_nbij (fun B => B.val) ?_ ?_ ?_ ?_
      · intro B hB; exact (mem_filter.mp hB).2
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro A hA
        exact ⟨⟨A, mem_union_left _ hA⟩, mem_filter.mpr ⟨mem_univ _, hA⟩, rfl⟩
      · intro B hB
        rw [hhU_eq B (mem_filter.mp hB).2]; ring
    have hpartL : ∑ B ∈ (univ : Finset W).filter (fun B => B.val ∉ U), ((B.val.card : ℝ) - r) * (-h B) =
        ∑ i : Fin k, (((L i).card : ℝ) - r) * (-f i) := by
      symm
      refine Finset.sum_nbij Li ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i _; exact mem_filter.mpr ⟨mem_univ _, hLnotU i⟩
      · intro a _ b _ hab; exact hinjL (congrArg Subtype.val hab)
      · intro B hB
        have hnotU : B.val ∉ U := (mem_filter.mp hB).2
        have hBV : B.val ∈ univ.image L := (mem_union.mp B.property).resolve_left hnotU
        obtain ⟨i, _, hi⟩ := mem_image.mp hBV
        exact ⟨i, mem_univ _, Subtype.ext hi⟩
    linarith
  have hfpos : ∃ i : Fin k, 0 < f i := by
    by_contra! hall
    have hle0 : (1 : ℝ) ≤ 0 := by
      rw [← hh_sum]
      refine sum_nonpos fun B _ => ?_
      by_cases hBU : B.val ∈ U
      · rw [hhU_eq B hBU]
        have hw : (0 : ℝ) < (B.val.card : ℝ) - 1 := by
          have : (2 : ℝ) ≤ B.val.card := by exact_mod_cast hWsize B.val B.property
          linarith
        have : 0 < (1 : ℝ) / ((B.val.card : ℝ) - 1) := div_pos one_pos hw
        linarith
      · have hBV : B.val ∈ univ.image L := (mem_union.mp B.property).resolve_left hBU
        obtain ⟨i, _, hi⟩ := mem_image.mp hBV
        have hBeq : B = Li i := Subtype.ext hi.symm
        rw [hBeq]
        exact hall i
    linarith
  have hfrow (i : Fin k) : (1 : ℝ) + (((L i).card : ℝ) - 1) * f i =
      ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i) (L j)), f j := by
    have hrV := hrowV i; rw [hh_sum] at hrV; exact hrV
  let P := univ.filter (fun i : Fin k => 0 < f i)
  let Q := univ.filter (fun i : Fin k => f i < 0)
  obtain ⟨SP, _, _, hSPsub, _, _, hSPcard1⟩ :=
    positive_star_of_row_eq hr L (fun i => size (L i) (hLK i)) f 1 zero_le_one hfpos hfrow
  have hPge : r + 1 ≤ P.card := (hSPcard1 zero_lt_one).trans (card_le_card hSPsub)
  have hPQdisj : Disjoint P Q := by
    refine disjoint_left.mpr fun i hiP hiQ => ?_
    have h1 : 0 < f i := (mem_filter.mp hiP).2
    have h2 : f i < 0 := (mem_filter.mp hiQ).2
    linarith
  have hk_ge_pq : r + 1 + Q.card ≤ k := by
    have h1 : P.card + Q.card = (P ∪ Q).card := (card_union_of_disjoint hPQdisj).symm
    have h2 : (P ∪ Q).card ≤ k := by simpa using card_le_univ (P ∪ Q)
    omega
  have hK_ge_q : n + r + 2 + Q.card ≤ K.card := by omega
  have hsum_K_decomp : ∑ A ∈ K, A.card = r * K.card + ∑ A ∈ K, (A.card - r) := by
    have h1 : ∑ A ∈ K, A.card = ∑ A ∈ K, (r + (A.card - r)) :=
      sum_congr rfl fun A hA => (Nat.add_sub_of_le (size A hA)).symm
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hnonunif : ∃ A ∈ K, r + 1 ≤ A.card := by
    by_contra! hall
    apply hnoW
    refine ⟨fun _ => ((r : ℝ))⁻¹, fun A hA => ?_⟩
    have hAcard : A.card = r := by
      have h1 := size A (hWsub hA); have h2 := hall A (hWsub hA); omega
    rw [sum_const, nsmul_eq_mul, hAcard]
    exact mul_inv_cancel₀ (by positivity : (r : ℝ) ≠ 0)
  let M_U : ℕ := ∑ A ∈ U, (A.card - r)
  let M_Q : ℕ := ∑ i ∈ Q, ((L i).card - r)
  have hM_le_K : M_U + M_Q ≤ ∑ A ∈ K, (A.card - r) := by
    have hLQsub : Q.image L ⊆ K := fun A hA => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hA; exact hLK i
    have hULQdisj : Disjoint U (Q.image L) := by
      refine disjoint_left.mpr fun A hAU hAL => ?_
      obtain ⟨i, _, rfl⟩ := mem_image.mp hAL
      exact hLnotU i hAU
    have hMQeq : M_Q = ∑ A ∈ Q.image L, (A.card - r) := by
      dsimp [M_Q]
      rw [sum_image (fun a _ b _ hab => hinjL hab)]
    rw [hMQeq, ← sum_union hULQdisj]
    exact sum_le_sum_of_subset_of_nonneg (union_subset hUK hLQsub) (fun _ _ _ => Nat.zero_le _)
  have hq_le_branch : Q.card < r →
      (r : ℝ) ≤ (M_U : ℝ) / (r : ℝ) + (M_Q : ℝ) / ((r : ℝ) - (Q.card : ℝ)) ∧
      r * (r - Q.card) ≤ M_U + M_Q := by
    intro hqlt
    have hrq_pos : (0 : ℝ) < (r : ℝ) - (Q.card : ℝ) := by
      have : (Q.card : ℝ) < (r : ℝ) := by exact_mod_cast hqlt
      linarith
    have hneg_ub : ∀ i ∈ Q, -f i ≤ 1 / ((r : ℝ) - (Q.card : ℝ)) := by
      intro i hiQ
      obtain ⟨j₀, hj₀Q, hmaxQ⟩ := exists_max_image Q (fun j => -f j) ⟨i, hiQ⟩
      let m := -f j₀
      have hmpos : 0 < m := by
        have : f j₀ < 0 := (mem_filter.mp hj₀Q).2
        linarith
      have hrowj := hfrow j₀
      have hrhs_le : ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L j₀) (L j)), (-f j) ≤
          ((Q.card : ℝ) - 1) * m := by
        let D := univ.filter (fun j : Fin k => Disjoint (L j₀) (L j))
        have hDQsub : D ∩ Q ⊆ Q.erase j₀ := by
          intro j hj
          obtain ⟨hjD, hjQ⟩ := mem_inter.mp hj
          have hd : Disjoint (L j₀) (L j) := (mem_filter.mp hjD).2
          have hne : j ≠ j₀ := by
            rintro rfl
            have he : L j = ∅ := disjoint_self.mp hd
            have := size (L j) (hLK j)
            rw [he, card_empty] at this
            omega
          exact mem_erase.mpr ⟨hne, hjQ⟩
        have hsplitD : ∑ j ∈ D, (-f j) ≤ ∑ j ∈ D ∩ Q, (-f j) := by
          have hsub : D ∩ Q ⊆ D := inter_subset_left
          rw [← sum_sdiff hsub]
          have hnp : ∑ j ∈ D \ (D ∩ Q), (-f j) ≤ 0 := by
            refine sum_nonpos fun j hj => ?_
            obtain ⟨hjD, hjnot⟩ := mem_sdiff.mp hj
            have : j ∉ Q := fun hQ => hjnot (mem_inter.mpr ⟨hjD, hQ⟩)
            have hge0 : 0 ≤ f j := by
              by_contra! hlt0
              exact this (mem_filter.mpr ⟨mem_univ _, hlt0⟩)
            linarith
          linarith
        calc ∑ j ∈ D, (-f j) ≤ ∑ j ∈ D ∩ Q, (-f j) := hsplitD
          _ ≤ ∑ _j ∈ D ∩ Q, m := sum_le_sum fun j hj => hmaxQ j (mem_inter.mp hj).2
          _ = ((D ∩ Q).card : ℝ) * m := by simp
          _ ≤ ((Q.erase j₀).card : ℝ) * m := by
              have hcl : ((D ∩ Q).card : ℝ) ≤ ((Q.erase j₀).card : ℝ) := by
                exact_mod_cast card_le_card hDQsub
              exact mul_le_mul_of_nonneg_right hcl hmpos.le
          _ = ((Q.card : ℝ) - 1) * m := by
              rw [card_erase_of_mem hj₀Q]
              have hq1 : 1 ≤ Q.card := card_pos.mpr ⟨j₀, hj₀Q⟩
              rw [Nat.cast_sub hq1, Nat.cast_one]
      have hsum_neg : ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L j₀) (L j)), (-f j) =
          -(∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L j₀) (L j)), f j) := by
        rw [Finset.sum_neg_distrib]
      have hrle : (r : ℝ) - 1 ≤ ((L j₀).card : ℝ) - 1 := by
        have : (r : ℝ) ≤ (L j₀).card := by exact_mod_cast size (L j₀) (hLK j₀)
        linarith
      have hmul_le : ((r : ℝ) - 1) * m ≤ (((L j₀).card : ℝ) - 1) * m :=
        mul_le_mul_of_nonneg_right hrle hmpos.le
      have h1 : ((r : ℝ) - (Q.card : ℝ)) * m ≤ 1 := by linarith
      have hm_le : m ≤ 1 / ((r : ℝ) - (Q.card : ℝ)) := (le_div_iff₀ hrq_pos).mpr (by linarith)
      exact (hmaxQ i hiQ).trans hm_le
    have hU_bound : ∑ A ∈ U, ((A.card : ℝ) - r) / ((A.card : ℝ) - 1) ≤ (M_U : ℝ) / (r : ℝ) := by
      have hcast : (M_U : ℝ) / (r : ℝ) = ∑ A ∈ U, (((A.card - r : ℕ) : ℝ) / (r : ℝ)) := by
        dsimp [M_U]; rw [Nat.cast_sum, Finset.sum_div]
      rw [hcast]
      refine sum_le_sum fun A hA => ?_
      have hAr : r ≤ A.card := size A (hUK hA)
      rw [Nat.cast_sub hAr]
      by_cases heq : A.card = r
      · rw [heq]; simp
      · have hge1 : (r : ℝ) ≤ (A.card : ℝ) - 1 := by
          have : r + 1 ≤ A.card := by omega
          have : (r : ℝ) + 1 ≤ (A.card : ℝ) := by exact_mod_cast this
          linarith
        have hnum : (0 : ℝ) ≤ (A.card : ℝ) - (r : ℝ) := by linarith
        have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
        exact div_le_div_of_nonneg_left hnum hrpos hge1
    have hL_bound : ∑ i : Fin k, (((L i).card : ℝ) - r) * (-f i) ≤
        (M_Q : ℝ) / ((r : ℝ) - (Q.card : ℝ)) := by
      have hsplitL : ∑ i : Fin k, (((L i).card : ℝ) - r) * (-f i) ≤
          ∑ i ∈ Q, (((L i).card : ℝ) - r) * (-f i) := by
        have hsub : Q ⊆ univ := subset_univ Q
        rw [← sum_sdiff hsub]
        have hnp : ∑ i ∈ univ \ Q, (((L i).card : ℝ) - r) * (-f i) ≤ 0 := by
          refine sum_nonpos fun i hi => ?_
          have hnotQ : i ∉ Q := (mem_sdiff.mp hi).2
          have hge0 : 0 ≤ f i := by
            by_contra! hlt0; exact hnotQ (mem_filter.mpr ⟨mem_univ _, hlt0⟩)
          have hnum : (0 : ℝ) ≤ ((L i).card : ℝ) - r := by
            have : (r : ℝ) ≤ (L i).card := by exact_mod_cast size (L i) (hLK i)
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos hnum (by linarith)
        linarith
      have hcast : (M_Q : ℝ) / ((r : ℝ) - (Q.card : ℝ)) =
          ∑ i ∈ Q, ((((L i).card - r : ℕ) : ℝ) / ((r : ℝ) - (Q.card : ℝ))) := by
        dsimp [M_Q]; rw [Nat.cast_sum, Finset.sum_div]
      rw [hcast]
      refine hsplitL.trans (sum_le_sum fun i hi => ?_)
      have hLr : r ≤ (L i).card := size (L i) (hLK i)
      rw [Nat.cast_sub hLr]
      have hnum : (0 : ℝ) ≤ ((L i).card : ℝ) - r := by
        have : (r : ℝ) ≤ (L i).card := by exact_mod_cast hLr
        linarith
      calc (((L i).card : ℝ) - r) * (-f i)
          ≤ (((L i).card : ℝ) - r) * (1 / ((r : ℝ) - (Q.card : ℝ))) :=
            mul_le_mul_of_nonneg_left (hneg_ub i hi) hnum
        _ = (((L i).card : ℝ) - r) / ((r : ℝ) - (Q.card : ℝ)) := by ring
    have hmain_real : (r : ℝ) ≤ (M_U : ℝ) / (r : ℝ) + (M_Q : ℝ) / ((r : ℝ) - (Q.card : ℝ)) := by
      linarith
    have hMU_le : (M_U : ℝ) / (r : ℝ) ≤ (M_U : ℝ) / ((r : ℝ) - (Q.card : ℝ)) := by
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg M_U) hrq_pos (by linarith [Nat.cast_nonneg (α := ℝ) Q.card])
    have hcomb : (r : ℝ) ≤ ((M_U : ℝ) + (M_Q : ℝ)) / ((r : ℝ) - (Q.card : ℝ)) := by
      rw [add_div]; linarith
    have hmul : (r : ℝ) * ((r : ℝ) - (Q.card : ℝ)) ≤ (M_U : ℝ) + (M_Q : ℝ) :=
      (le_div_iff₀ hrq_pos).mp hcomb
    have hnat : r * (r - Q.card) ≤ M_U + M_Q := by
      have hcast : ((r * (r - Q.card) : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - (Q.card : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_sub hqlt.le]
      exact_mod_cast (by rw [hcast]; exact_mod_cast hmul : ((r * (r - Q.card) : ℕ) : ℝ) ≤ ((M_U + M_Q : ℕ) : ℝ))
    exact ⟨hmain_real, hnat⟩
  have hinc_lb : r * (n + 2 * r + 2) ≤ ∑ A ∈ K, A.card := by
    by_cases hqlt : Q.card < r
    · have hM := (hq_le_branch hqlt).2
      have h1 : r * (n + r + 2 + Q.card) ≤ r * K.card := Nat.mul_le_mul_left r hK_ge_q
      have halg : r * (n + 2 * r + 2) = r * (n + r + 2 + Q.card) + r * (r - Q.card) := by
        zify [hqlt.le]; ring
      omega
    · have hKbig : n + 2 * r + 2 ≤ K.card := by omega
      have h1 : r * (n + 2 * r + 2) ≤ r * K.card := Nat.mul_le_mul_left r hKbig
      omega
  refine ⟨hinc_lb, ?_, ?_⟩
  · -- Eliminate bottom band n = r^2 + r - 1
    intro hn
    let deg (v : Fin n) := (K.filter (fun A => v ∈ A)).card
    have hsum_deg : ∑ v : Fin n, deg v = ∑ A ∈ K, A.card := sum_deg_eq_sum_card K
    have hn_id : n - 1 = (r + 2) * (r - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
      zify [show 1 ≤ (3 + m) * (3 + m) + (3 + m) by nlinarith,
            show 1 ≤ n by omega, show 1 ≤ 3 + m by omega] at hn ⊢
      rw [hn]; ring
    have hdeg_ub (v : Fin n) : deg v ≤ r + 2 := by
      have h1 := local_packing_sum K linear v
      have h2 : deg v * (r - 1) ≤ ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) := by
        calc deg v * (r - 1) = ∑ _A ∈ K.filter (fun A => v ∈ A), (r - 1) := by simp [deg]
          _ ≤ ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) :=
            sum_le_sum fun A hA => by have := size A (mem_filter.mp hA).1; omega
      have h3 : deg v * (r - 1) ≤ (r + 2) * (r - 1) := by omega
      exact Nat.le_of_mul_le_mul_right h3 (by omega : 0 < r - 1)
    have htot_ub : ∑ A ∈ K, A.card ≤ n * (r + 2) := by
      rw [← hsum_deg]
      calc ∑ v : Fin n, deg v ≤ ∑ _v : Fin n, (r + 2) := sum_le_sum fun v _ => hdeg_ub v
        _ = n * (r + 2) := by simp
    have hgap : n * (r + 2) < r * (n + 2 * r + 2) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
      zify [show 1 ≤ (3 + m) * (3 + m) + (3 + m) by nlinarith] at hn ⊢
      rw [hn]; nlinarith
    omega
  · -- Eliminate second band n = r^2 + r
    intro hn
    let deg (v : Fin n) := (K.filter (fun A => v ∈ A)).card
    have hsum_deg : ∑ v : Fin n, deg v = ∑ A ∈ K, A.card := sum_deg_eq_sum_card K
    have hn_id : n - 1 = (r + 2) * (r - 1) + 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
      zify [show 1 ≤ n by omega, show 1 ≤ 3 + m by omega] at hn ⊢
      rw [hn]; ring
    have hdeg_ub (v : Fin n) : deg v ≤ r + 2 := by
      have h1 := local_packing_sum K linear v
      have h2 : deg v * (r - 1) ≤ ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) := by
        calc deg v * (r - 1) = ∑ _A ∈ K.filter (fun A => v ∈ A), (r - 1) := by simp [deg]
          _ ≤ ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) :=
            sum_le_sum fun A hA => by have := size A (mem_filter.mp hA).1; omega
      have h3 : deg v * (r - 1) < (r + 3) * (r - 1) := by
        have hstep : (r + 3) * (r - 1) = (r + 2) * (r - 1) + (r - 1) := by ring
        omega
      have h4 : deg v < r + 3 := Nat.lt_of_mul_lt_mul_right h3
      omega
    have htot_ub : ∑ A ∈ K, A.card ≤ n * (r + 2) := by
      rw [← hsum_deg]
      calc ∑ v : Fin n, deg v ≤ ∑ _v : Fin n, (r + 2) := sum_le_sum fun v _ => hdeg_ub v
        _ = n * (r + 2) := by simp
    have hprod_eq : n * (r + 2) = r * (n + 2 * r + 2) := by
      rw [hn]; ring
    by_cases hqlt : Q.card < r
    · have hsum_eq : ∑ v : Fin n, deg v = n * (r + 2) := by omega
      have hall_deg : ∀ v : Fin n, deg v = r + 2 := by
        intro v
        by_contra hne
        have hlt : deg v < r + 2 := lt_of_le_of_ne (hdeg_ub v) hne
        have hrest : ∑ u ∈ univ.erase v, deg u ≤ (n - 1) * (r + 2) := by
          calc ∑ u ∈ univ.erase v, deg u ≤ ∑ _u ∈ univ.erase v, (r + 2) := sum_le_sum fun u _ => hdeg_ub u
            _ = (univ.erase v).card * (r + 2) := by simp
            _ = (n - 1) * (r + 2) := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
        have htot := add_sum_erase (univ : Finset (Fin n)) deg (mem_univ v)
        have h1 : 1 ≤ n := by omega
        have halg : (r + 2) + (n - 1) * (r + 2) = n * (r + 2) := by zify [h1]; ring
        omega
      have hv_excess (v : Fin n) : ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - r) ≤ 1 := by
        have h1 := local_packing_sum K linear v
        have h2 : ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) =
            (∑ A ∈ K.filter (fun A => v ∈ A), (A.card - r)) + deg v * (r - 1) := by
          have hcongr : ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) =
              ∑ A ∈ K.filter (fun A => v ∈ A), ((A.card - r) + (r - 1)) :=
            sum_congr rfl fun A hA => by have := size A (mem_filter.mp hA).1; omega
          rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        rw [hall_deg v] at h2
        omega
      have hcard_le_r1 : ∀ A ∈ K, A.card - r ≤ 1 := by
        intro A hAK
        obtain ⟨v, hvA⟩ := card_pos.mp (by have := size A hAK; omega : 0 < A.card)
        have hmem : A ∈ K.filter (fun B => v ∈ B) := mem_filter.mpr ⟨hAK, hvA⟩
        exact (single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans (hv_excess v)
      have hbig_disj : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → r + 1 ≤ A.card → r + 1 ≤ B.card → Disjoint A B := by
        intro A hAK B hBK hne hA1 hB1
        refine disjoint_left.mpr fun v hvA hvB => ?_
        have hAm : A ∈ K.filter (fun C => v ∈ C) := mem_filter.mpr ⟨hAK, hvA⟩
        have hBm : B ∈ K.filter (fun C => v ∈ C) := mem_filter.mpr ⟨hBK, hvB⟩
        have hpair : ({A, B} : Finset (Finset (Fin n))) ⊆ K.filter (fun C => v ∈ C) :=
          insert_subset hAm (singleton_subset_iff.mpr hBm)
        have hle := sum_le_sum_of_subset_of_nonneg (f := fun C : Finset (Fin n) => C.card - r)
          hpair (fun _ _ _ => Nat.zero_le _)
        rw [sum_pair hne] at hle
        have := hv_excess v
        omega
      let Ubig := U.filter (fun A => r + 1 ≤ A.card)
      have hUbig_card : Ubig.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun A hA B hB => ?_
        by_contra hne
        obtain ⟨hAU, hA1⟩ := mem_filter.mp hA
        obtain ⟨hBU, hB1⟩ := mem_filter.mp hB
        exact (hUmeet A hAU B hBU hne).not_disjoint (hbig_disj A (hUK hAU) B (hUK hBU) hne hA1 hB1)
      have hMU_le1 : M_U ≤ 1 := by
        dsimp [M_U]
        have hsplitU : ∑ A ∈ U, (A.card - r) = ∑ A ∈ Ubig, (A.card - r) := by
          rw [← sum_sdiff (filter_subset (fun A => r + 1 ≤ A.card) U)]
          have h0 : ∑ A ∈ U \ Ubig, (A.card - r) = 0 := by
            refine sum_eq_zero fun A hA => ?_
            obtain ⟨hAU, hnot⟩ := mem_sdiff.mp hA
            have hlt : ¬ r + 1 ≤ A.card := fun h => hnot (mem_filter.mpr ⟨hAU, h⟩)
            have := size A (hUK hAU)
            omega
          dsimp only [Ubig] at h0 ⊢
          omega
        rw [hsplitU]
        calc ∑ A ∈ Ubig, (A.card - r) ≤ ∑ _A ∈ Ubig, 1 := sum_le_sum fun A hA => hcard_le_r1 A (hUK (mem_filter.mp hA).1)
          _ = Ubig.card := by simp
          _ ≤ 1 := hUbig_card
      have hMQ_leq : M_Q ≤ Q.card := by
        dsimp [M_Q]
        calc ∑ i ∈ Q, ((L i).card - r) ≤ ∑ _i ∈ Q, 1 := sum_le_sum fun i _ => hcard_le_r1 (L i) (hLK i)
          _ = Q.card := by simp
      have hreal := (hq_le_branch hqlt).1
      have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
      have hrq_ge1 : (1 : ℝ) ≤ (r : ℝ) - (Q.card : ℝ) := by
        have : Q.card + 1 ≤ r := hqlt
        have : (Q.card : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
        linarith
      have hterm1 : (M_U : ℝ) / (r : ℝ) ≤ 1 / (r : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hMU_le1) hrpos.le
      have hterm2 : (M_Q : ℝ) / ((r : ℝ) - (Q.card : ℝ)) ≤ (Q.card : ℝ) := by
        calc (M_Q : ℝ) / ((r : ℝ) - (Q.card : ℝ))
            ≤ (Q.card : ℝ) / ((r : ℝ) - (Q.card : ℝ)) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hMQ_leq) (by linarith)
          _ ≤ (Q.card : ℝ) / 1 :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg Q.card) zero_lt_one hrq_ge1
          _ = (Q.card : ℝ) := div_one _
      have h1r_lt1 : (1 : ℝ) / (r : ℝ) < 1 := by
        rw [div_lt_one hrpos]
        have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      have hq_le_r1 : (Q.card : ℝ) ≤ (r : ℝ) - 1 := by
        have : Q.card + 1 ≤ r := hqlt
        have : (Q.card : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
        linarith
      linarith
    · -- r ≤ Q.card: K.card ≥ n + 2*r + 2 and non-uniform forces strictly > r*(n+2*r+2)
      obtain ⟨B, hBK, hBcard⟩ := hnonunif
      have h1 : 1 ≤ ∑ A ∈ K, (A.card - r) :=
        (show 1 ≤ B.card - r by omega).trans
          (single_le_sum (f := fun A : Finset (Fin n) => A.card - r) (fun _ _ => Nat.zero_le _) hBK)
      have hKbig : n + 2 * r + 2 ≤ K.card := by omega
      have h2 : r * (n + 2 * r + 2) ≤ r * K.card := Nat.mul_le_mul_left r hKbig
      omega

set_option maxHeartbeats 500000 in
/-- Master packing-obstruction dichotomy for linear hypergraphs with minimum rank `r ≥ 3`
(no criticality or disjoint-triple assumption required). -/
theorem colorable_or_packing_obstruction {n r : ℕ} (hr : 3 ≤ r) (K : Finset (Finset (Fin n)))
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    (∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) ∨
    (∃ (G : Finset (Finset (Finset (Fin n)))),
      (∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
      (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
      (∀ G' : Finset (Finset (Finset (Fin n))),
        (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) →
        (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) →
        (K.card + 1) * ((G'.biUnion id).card - G'.card) + G'.card ≤
          (K.card + 1) * ((G.biUnion id).card - G.card) + G.card) ∧
      ∃ (k : ℕ) (L : Fin k → Finset (Fin n)) (R : Fin k → Finset (Finset (Fin n)))
        (U : Finset (Finset (Fin n))),
        (∀ i, L i ∈ K) ∧ (∀ i, R i ⊆ K) ∧ (∀ i, 1 ≤ (R i).card) ∧ (∀ i, L i ∉ R i) ∧
        (∀ i, ∀ A ∈ insert (L i) (R i), ∀ B ∈ insert (L i) (R i), A ≠ B → Disjoint A B) ∧
        (∀ i j, i ≠ j → Disjoint (insert (L i) (R i)) (insert (L j) (R j))) ∧
        Function.Injective L ∧ U ⊆ K ∧ (∀ i, Disjoint (insert (L i) (R i)) U) ∧
        (∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty) ∧ (∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty) ∧
        (G.biUnion id).card - G.card = (∑ i : Fin k, (R i).card) ∧
        K.card = U.card + k + (∑ i : Fin k, (R i).card) ∧
        (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
          (∀ A ∈ R i, Disjoint x A) → ∃ B ∈ R j, ¬ Disjoint y B) ∧
        (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U,
          (∀ A ∈ R i, Disjoint x A) → (∀ B ∈ R j, Disjoint x B) →
          ∃ A ∈ R i, ∃ B ∈ R j, ¬ Disjoint A B) ∧
        ((n + r + 2 ≤ K.card ∧ r * (n + 2 * r + 2) ≤ (∑ A ∈ K, A.card) ∧
          n ≠ r * r + r - 1 ∧ n ≠ r * r + r ∧ U.card + k = n + 1 ∧ r + 1 ≤ k ∧
          (¬ ∃ w : Fin n → ℝ, ∀ A ∈ U ∪ univ.image L, ∑ x ∈ A, w x = 1) ∧
          (∃ (S : Finset (Fin k)) (i₀ : Fin k), i₀ ∈ S ∧ r + 1 ≤ S.card ∧
            ∀ j ∈ S, j ≠ i₀ → Disjoint (L i₀) (L j))) ∨
         (n + 2 * r + 1 ≤ K.card ∧ n < U.card + k ∧ 2 * r ≤ k ∧
          (∃ g : Fin k → ℝ, (∃ i, g i ≠ 0) ∧ (∑ i, g i) = 0 ∧
            ∀ x : Fin n, ∑ i, g i * (if x ∈ L i then (1 : ℝ) else 0) = 0)))) := by
  obtain ⟨G, hG1, hG2, hmax⟩ := exists_max_packing K
  let U := K \ G.biUnion id
  by_cases hcol : U.card + G.card ≤ n
  · exact Or.inl (color_of_packing K G hG1 hcol)
  · right
    have hbig : n < U.card + G.card := by omega
    let k := G.card
    let enumG : Fin k ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
    have safe (i : Fin k) : ∃ A ∈ (enumG i).val, ∀ x ∈ U, ¬ Disjoint A x :=
      safe_end_exists hG1 hG2 hmax (enumG i).property
    choose L hL hLmeet using safe
    let R (i : Fin k) : Finset (Finset (Fin n)) := (enumG i).val.erase (L i)
    have hGeq (i : Fin k) : insert (L i) (R i) = (enumG i).val := insert_erase (hL i)
    have hLK (i : Fin k) : L i ∈ K := (hG1 _ (enumG i).property).1 (hL i)
    have hRK (i : Fin k) : R i ⊆ K := (erase_subset _ _).trans (hG1 _ (enumG i).property).1
    have hRcard (i : Fin k) : 1 ≤ (R i).card := by
      dsimp [R]; rw [card_erase_of_mem (hL i)]; have := (hG1 _ (enumG i).property).2.1; omega
    have hLnotR (i : Fin k) : L i ∉ R i := notMem_erase (L i) _
    have hdisj_in (i : Fin k) : ∀ A ∈ insert (L i) (R i), ∀ B ∈ insert (L i) (R i), A ≠ B → Disjoint A B := by
      rw [hGeq i]; exact (hG1 _ (enumG i).property).2.2
    have hgne {i j : Fin k} (hij : i ≠ j) : (enumG i).val ≠ (enumG j).val :=
      fun eq => hij (enumG.injective (Subtype.ext eq))
    have hdisj_out (i j : Fin k) (hij : i ≠ j) : Disjoint (insert (L i) (R i)) (insert (L j) (R j)) := by
      rw [hGeq i, hGeq j]
      exact hG2 _ (enumG i).property _ (enumG j).property (hgne hij)
    have hinjL : Function.Injective L := by
      intro i j hij
      by_contra hne
      exact disjoint_left.mp (hdisj_out i j hne) (mem_insert_self _ _) (hij ▸ mem_insert_self _ _)
    have hUK : U ⊆ K := sdiff_subset
    have hdisjU (i : Fin k) : Disjoint (insert (L i) (R i)) U := by
      rw [hGeq i]
      refine disjoint_left.mpr fun A hAg hAU => (mem_sdiff.mp hAU).2 (mem_biUnion.mpr ⟨_, (enumG i).property, hAg⟩)
    have hLnotU (i : Fin k) : L i ∉ U := fun h => disjoint_left.mp (hdisjU i) (mem_insert_self _ _) h
    have hUmeet : ∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty := fun A hA B hB hne =>
      not_disjoint_iff_nonempty_inter.mp (U_intersecting hG1 hG2 hmax hA hB hne)
    have hLmeet' : ∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty := fun i A hA =>
      not_disjoint_iff_nonempty_inter.mp (hLmeet i A hA)
    have hsav_eq : (G.biUnion id).card - G.card = ∑ i : Fin k, (R i).card := by
      have hbi := biUnion_card_eq_sum hG2
      have hsumG : ∑ g ∈ G, g.card = ∑ i : Fin k, ((R i).card + 1) := by
        rw [← Finset.sum_coe_sort G (fun g => g.card)]
        rw [← Equiv.sum_comp enumG (fun g : G => g.val.card)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hGeq i, card_insert_of_notMem (hLnotR i)]
      rw [Finset.sum_add_distrib] at hsumG
      have hconst : ∑ _i : Fin k, (1 : ℕ) = k := by simp
      rw [hconst] at hsumG
      dsimp [k] at *
      omega
    have hKeq : K.card = U.card + k + ∑ i : Fin k, (R i).card := by
      rw [← hsav_eq]
      exact card_K_eq_U_add_G_add_saving hG1 hG2
    have hksav : k ≤ ∑ i : Fin k, (R i).card := by
      have h2 := two_mul_card_le_biUnion hG1 hG2
      dsimp [k] at *
      omega
    have hno5 : ∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
        (∀ A ∈ R i, Disjoint x A) → ∃ B ∈ R j, ¬ Disjoint y B := by
      intro i j hij hLdis x hxU y hyU hxy hxR
      by_contra! hyR
      exact no_augment5 hG1 hG2 hmax (enumG i).property (enumG j).property (hgne hij)
        (hL i) (hL j) hxU hyU hxy hLdis hxR hyR
    have hnomerge : ∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U,
        (∀ A ∈ R i, Disjoint x A) → (∀ B ∈ R j, Disjoint x B) →
        ∃ A ∈ R i, ∃ B ∈ R j, ¬ Disjoint A B := fun i j hij hLdis x hxU hxR1 hxR2 =>
      no_merge_remainders hG1 hG2 hmax (enumG i).property (enumG j).property (hgne hij)
        (hL i) (hL j) hxU hLdis hxR1 hxR2
    have hWsub : U ∪ univ.image L ⊆ K := union_subset hUK (by intro A hA; obtain ⟨i, _, rfl⟩ := mem_image.mp hA; exact hLK i)
    have hWsize : ∀ A ∈ U ∪ univ.image L, 2 ≤ A.card := fun A hA => by have := size A (hWsub hA); omega
    have hWlin : ∀ A ∈ U ∪ univ.image L, ∀ B ∈ U ∪ univ.image L, A ≠ B → (A ∩ B).card ≤ 1 :=
      fun A hA B hB => linear A (hWsub hA) B (hWsub hB)
    refine ⟨G, hG1, hG2, hmax, k, L, R, U, hLK, hRK, hRcard, hLnotR, hdisj_in, hdisj_out,
      hinjL, hUK, hdisjU, hUmeet, hLmeet', hsav_eq, hKeq, hno5, hnomerge, ?_⟩
    have hdep := incidence_dependence U L hinjL hLnotU hbig
    rcases hdep with ⟨g, hgnz, hsum0, hcol0⟩ | ⟨hdef1, hnoW, g, hgnz, hsumPos, hcol0⟩
    · right
      obtain ⟨hrowU, hrowV⟩ := row_equations U L hinjL hLnotU hWsize hWlin hUmeet hLmeet' g hcol0
      let Li (i : Fin k) : (U ∪ univ.image L : Finset _) := ⟨L i, mem_union_right U (mem_image_of_mem L (mem_univ i))⟩
      have hgU0 : ∀ A : (U ∪ univ.image L : Finset _), A.val ∈ U → g A = 0 := by
        intro A hAU
        have hrA := hrowU A hAU
        rw [hsum0, zero_add] at hrA
        have hw : (0 : ℝ) < (A.val.card : ℝ) - 1 := by
          have : (2 : ℝ) ≤ A.val.card := by exact_mod_cast hWsize A.val A.property
          linarith
        exact (mul_eq_zero.mp hrA).resolve_left hw.ne'
      let f : Fin k → ℝ := fun i => g (Li i)
      have hfsum0 : ∑ i : Fin k, f i = 0 := by
        have hsplit : ∑ B : (U ∪ univ.image L : Finset _), g B =
            (∑ B ∈ (univ : Finset (U ∪ univ.image L : Finset _)).filter (fun B => B.val ∈ U), g B) +
            (∑ B ∈ (univ : Finset (U ∪ univ.image L : Finset _)).filter (fun B => B.val ∉ U), g B) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        have h1 : ∑ B ∈ (univ : Finset (U ∪ univ.image L : Finset _)).filter (fun B => B.val ∈ U), g B = 0 :=
          sum_eq_zero fun B hB => hgU0 B (mem_filter.mp hB).2
        have h2 : ∑ B ∈ (univ : Finset (U ∪ univ.image L : Finset _)).filter (fun B => B.val ∉ U), g B = ∑ i : Fin k, f i := by
          symm
          refine Finset.sum_nbij Li ?_ ?_ ?_ (fun _ _ => rfl)
          · intro i _; exact mem_filter.mpr ⟨mem_univ _, hLnotU i⟩
          · intro a _ b _ hab; exact hinjL (congrArg Subtype.val hab)
          · intro B hB
            have hnotU : B.val ∉ U := (mem_filter.mp hB).2
            have hBV : B.val ∈ univ.image L := (mem_union.mp B.property).resolve_left hnotU
            obtain ⟨i, _, hi⟩ := mem_image.mp hBV
            exact ⟨i, mem_univ _, Subtype.ext hi⟩
        linarith
      have hfcol0 : ∀ x : Fin n, ∑ i : Fin k, f i * (if x ∈ L i then (1 : ℝ) else 0) = 0 := by
        intro x
        have hcx := hcol0 x
        have hsplit : ∑ B : (U ∪ univ.image L : Finset _), g B * (if x ∈ B.val then (1 : ℝ) else 0) =
            (∑ B ∈ (univ : Finset (U ∪ univ.image L : Finset _)).filter (fun B => B.val ∈ U),
              g B * (if x ∈ B.val then (1 : ℝ) else 0)) +
            (∑ B ∈ (univ : Finset (U ∪ univ.image L : Finset _)).filter (fun B => B.val ∉ U),
              g B * (if x ∈ B.val then (1 : ℝ) else 0)) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        have h1 : ∑ B ∈ (univ : Finset (U ∪ univ.image L : Finset _)).filter (fun B => B.val ∈ U),
            g B * (if x ∈ B.val then (1 : ℝ) else 0) = 0 :=
          sum_eq_zero fun B hB => by rw [hgU0 B (mem_filter.mp hB).2, zero_mul]
        have h2 : ∑ B ∈ (univ : Finset (U ∪ univ.image L : Finset _)).filter (fun B => B.val ∉ U),
            g B * (if x ∈ B.val then (1 : ℝ) else 0) = ∑ i : Fin k, f i * (if x ∈ L i then (1 : ℝ) else 0) := by
          symm
          refine Finset.sum_nbij Li ?_ ?_ ?_ (fun _ _ => rfl)
          · intro i _; exact mem_filter.mpr ⟨mem_univ _, hLnotU i⟩
          · intro a _ b _ hab; exact hinjL (congrArg Subtype.val hab)
          · intro B hB
            have hnotU : B.val ∉ U := (mem_filter.mp hB).2
            have hBV : B.val ∈ univ.image L := (mem_union.mp B.property).resolve_left hnotU
            obtain ⟨i, _, hi⟩ := mem_image.mp hBV
            exact ⟨i, mem_univ _, Subtype.ext hi⟩
        linarith
      have hfnz : ∃ i : Fin k, f i ≠ 0 := by
        obtain ⟨A, hA⟩ := hgnz
        have hnotU : A.val ∉ U := fun hAU => hA (hgU0 A hAU)
        have hAV : A.val ∈ univ.image L := (mem_union.mp A.property).resolve_left hnotU
        obtain ⟨i, _, hi⟩ := mem_image.mp hAV
        have hAeq : A = Li i := Subtype.ext hi.symm
        exact ⟨i, by change g (Li i) ≠ 0; rwa [← hAeq]⟩
      have hfpos : ∃ i : Fin k, 0 < f i := by
        by_contra! hall
        obtain ⟨i, hi⟩ := hfnz
        have hlt : f i < 0 := lt_of_le_of_ne (hall i) hi
        have hle : ∑ j ∈ univ.erase i, f j ≤ 0 := sum_nonpos fun j _ => hall j
        rw [← add_sum_erase _ _ (mem_univ i)] at hfsum0
        linarith
      have hfneg : ∃ i : Fin k, 0 < -f i := by
        by_contra! hall
        obtain ⟨i, hi⟩ := hfnz
        have hgt : 0 < f i := lt_of_le_of_ne (by linarith [hall i]) hi.symm
        have hge : 0 ≤ ∑ j ∈ univ.erase i, f j := sum_nonneg fun j _ => by linarith [hall j]
        rw [← add_sum_erase _ _ (mem_univ i)] at hfsum0
        linarith
      have hfrow (i : Fin k) : (0 : ℝ) + (((L i).card : ℝ) - 1) * f i =
          ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i) (L j)), f j := by
        have hrV := hrowV i; rw [hsum0] at hrV; exact hrV
      have hnfrow (i : Fin k) : (0 : ℝ) + (((L i).card : ℝ) - 1) * (-f i) =
          ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i) (L j)), (-f j) := by
        have := hfrow i; rw [Finset.sum_neg_distrib]; linarith
      obtain ⟨SP, _, _, hSPsub, _, hSPcard, _⟩ :=
        positive_star_of_row_eq hr L (fun i => size (L i) (hLK i)) f 0 le_rfl hfpos hfrow
      obtain ⟨SQ, _, _, hSQsub, _, hSQcard, _⟩ :=
        positive_star_of_row_eq hr L (fun i => size (L i) (hLK i)) (fun i => -f i) 0 le_rfl hfneg hnfrow
      have hPQdisj : Disjoint SP SQ := by
        refine disjoint_left.mpr fun a haP haQ => ?_
        have h1 : 0 < f a := (mem_filter.mp (hSPsub haP)).2
        have h2 : 0 < -f a := (mem_filter.mp (hSQsub haQ)).2
        linarith
      have h2rk : 2 * r ≤ k := by
        have h1 : SP.card + SQ.card = (SP ∪ SQ).card := (card_union_of_disjoint hPQdisj).symm
        have h2 : (SP ∪ SQ).card ≤ k := by simpa using card_le_univ (SP ∪ SQ)
        omega
      exact ⟨by omega, hbig, h2rk, f, hfnz, hfsum0, hfcol0⟩
    · left
      obtain ⟨hrowU, hrowV⟩ := row_equations U L hinjL hLnotU hWsize hWlin hUmeet hLmeet' g hcol0
      let Li (i : Fin k) : (U ∪ univ.image L : Finset _) := ⟨L i, mem_union_right U (mem_image_of_mem L (mem_univ i))⟩
      let T : ℝ := ∑ B : (U ∪ univ.image L : Finset _), g B
      let f : Fin k → ℝ := fun i => g (Li i)
      have hgUneg : ∀ A : (U ∪ univ.image L : Finset _), A.val ∈ U → g A < 0 := by
        intro A hAU
        have hrA := hrowU A hAU
        have hw : (0 : ℝ) < (A.val.card : ℝ) - 1 := by
          have : (2 : ℝ) ≤ A.val.card := by exact_mod_cast hWsize A.val A.property
          linarith
        by_contra! hge
        have : 0 ≤ ((A.val.card : ℝ) - 1) * g A := mul_nonneg hw.le hge
        linarith
      have hfpos : ∃ i : Fin k, 0 < f i := by
        by_contra! hall
        have hle0 : T ≤ 0 := by
          dsimp [T]
          refine sum_nonpos fun B _ => ?_
          by_cases hBU : B.val ∈ U
          · exact (hgUneg B hBU).le
          · have hBV : B.val ∈ univ.image L := (mem_union.mp B.property).resolve_left hBU
            obtain ⟨i, _, hi⟩ := mem_image.mp hBV
            have hBeq : B = Li i := Subtype.ext hi.symm
            rw [hBeq]
            exact hall i
        linarith
      have hfrow (i : Fin k) : T + (((L i).card : ℝ) - 1) * f i =
          ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i) (L j)), f j := hrowV i
      obtain ⟨SP, i₀, hi₀SP, _, hSPstar, _, hSPcard1⟩ :=
        positive_star_of_row_eq hr L (fun i => size (L i) (hLK i)) f T hsumPos.le hfpos hfrow
      have hSPcard : r + 1 ≤ SP.card := hSPcard1 hsumPos
      have hkge : r + 1 ≤ k := hSPcard.trans (by simpa using card_le_univ SP)
      obtain ⟨hinc, hne1, hne2⟩ := branch1_incidence_and_n_bounds hr K size linear L U hLK hinjL hUK
        hLnotU hUmeet hLmeet' (by omega) hnoW g hsumPos hcol0
      exact ⟨by omega, hinc, hne1, hne2, hdef1, hkge, hnoW, SP, i₀, hi₀SP, hSPcard, hSPstar⟩

/-- Unconditional EFL for all linear hypergraphs with minimum rank `r ≥ 3` and `|K| ≤ n + r + 1`. -/
theorem colorable_of_card_le {n r : ℕ} (hr : 3 ≤ r) (K : Finset (Finset (Fin n)))
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : K.card ≤ n + r + 1) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  rcases colorable_or_packing_obstruction hr K size linear with hcol | hobs
  · exact hcol
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbr⟩ := hobs
    rcases hbr with ⟨hK1, _⟩ | ⟨hK2, _⟩ <;> omega

/-- Unconditional EFL for all linear hypergraphs with minimum rank `r ≥ 3` and
total incidence sum `∑ A ∈ K, A.card ≤ r * (n + 2 * r)`. -/
theorem incidence_sum_colorable {n r : ℕ} (hr : 3 ≤ r) (K : Finset (Finset (Fin n)))
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hsum : ∑ A ∈ K, A.card ≤ r * (n + 2 * r)) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  rcases colorable_or_packing_obstruction hr K size linear with hcol | hobs
  · exact hcol
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbr⟩ := hobs
    rcases hbr with ⟨_, hinc, _⟩ | ⟨hK2, _⟩
    · have : r * (n + 2 * r) < r * (n + 2 * r + 2) := by nlinarith
      omega
    · have h1 : r * (n + 2 * r + 1) ≤ ∑ A ∈ K, A.card := by
        calc r * (n + 2 * r + 1) ≤ r * K.card := Nat.mul_le_mul_left r hK2
          _ = ∑ _A ∈ K, r := by simp [Nat.mul_comm]
          _ ≤ ∑ A ∈ K, A.card := sum_le_sum size
      have : r * (n + 2 * r) < r * (n + 2 * r + 1) := by nlinarith
      omega

/-- Unconditional EFL for all unit-weightable linear hypergraphs with minimum rank `r ≥ 3`
and `|K| ≤ n + 2 * r`. -/
theorem unit_weight_colorable_of_card_le {n r : ℕ} (hr : 3 ≤ r) (K : Finset (Finset (Fin n)))
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hwt : ∃ w : Fin n → ℝ, ∀ A ∈ K, ∑ x ∈ A, w x = 1)
    (hcard : K.card ≤ n + 2 * r) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  rcases colorable_or_packing_obstruction hr K size linear with hcol | hobs
  · exact hcol
  · obtain ⟨_, _, _, _, _, L, _, U, hLK, _, _, _, _, _, _, hUK, _, _, _, _, _, _, _, hbr⟩ := hobs
    rcases hbr with ⟨_, _, _, _, _, _, hnoW, _⟩ | ⟨hK2, _⟩
    · obtain ⟨w, hw⟩ := hwt
      exfalso
      apply hnoW
      refine ⟨w, fun A hA => hw A ?_⟩
      rcases mem_union.mp hA with hAU | hAL
      · exact hUK hAU
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hAL
        exact hLK i
    · omega

/-- Unconditional EFL for all `r`-uniform linear hypergraphs (`r ≥ 3`) with `|K| ≤ n + 2 * r`. -/
theorem uniform_colorable_of_card_le {n r : ℕ} (hr : 3 ≤ r) (K : Finset (Finset (Fin n)))
    (unif : ∀ A ∈ K, A.card = r)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : K.card ≤ n + 2 * r) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  refine unit_weight_colorable_of_card_le hr K (fun A hA => (unif A hA).ge) linear ?_ hcard
  refine ⟨fun _ => ((r : ℝ))⁻¹, fun A hA => ?_⟩
  rw [sum_const, nsmul_eq_mul, unif A hA]
  exact mul_inv_cancel₀ (by positivity : (r : ℝ) ≠ 0)

/-- Unconditional EFL for ALL linear hypergraphs (uniform AND non-uniform!) with minimum rank
`r ≥ 3` on the bottom band `n = r^2 + r - 1` (no criticality or disjoint-triple hypothesis). -/
theorem bottom_band_all_colorable {n r : ℕ} (hr : 3 ≤ r) (hn : n = r * r + r - 1)
    (K : Finset (Finset (Fin n)))
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  rcases colorable_or_packing_obstruction hr K size linear with hcol | hobs
  · exact hcol
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbr⟩ := hobs
    rcases hbr with ⟨_, _, hne1, _⟩ | ⟨hK2, _⟩
    · exact (hne1 hn).elim
    · have hbot := bottom_band_card_le hr hn K size linear
      omega

/-- Unconditional EFL for ALL `r`-uniform linear hypergraphs (`r ≥ 3`) on `n = r^2 + r - 1`. -/
theorem bottom_band_uniform_colorable {n r : ℕ} (hr : 3 ≤ r) (hn : n = r * r + r - 1)
    (K : Finset (Finset (Fin n)))
    (unif : ∀ A ∈ K, A.card = r)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  bottom_band_all_colorable hr hn K (fun A hA => (unif A hA).ge) linear

/-- Unconditional EFL for ALL linear hypergraphs (uniform AND non-uniform!) with minimum rank
`r ≥ 3` on the second band `n = r^2 + r` and `|K| ≤ n + 2 * r`. -/
theorem second_band_card_le_colorable {n r : ℕ} (hr : 3 ≤ r) (hn : n = r * r + r)
    (K : Finset (Finset (Fin n)))
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : K.card ≤ n + 2 * r) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  rcases colorable_or_packing_obstruction hr K size linear with hcol | hobs
  · exact hcol
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbr⟩ := hobs
    rcases hbr with ⟨_, _, _, hne2, _⟩ | ⟨hK2, _⟩
    · exact (hne2 hn).elim
    · omega


/-- Helper: a matching of `K.card - n` disjoint pairs in `K` yields a proper `n`-coloring of `K`. -/
lemma color_of_pair_matching {n : ℕ} (K : Finset (Finset (Fin n)))
    (L R : Fin (K.card - n) → Finset (Fin n))
    (hLK : ∀ i, L i ∈ K) (hRK : ∀ i, R i ∈ K)
    (hinjL : Function.Injective L) (hinjR : Function.Injective R)
    (hsep : ∀ i j, L i ≠ R j) (hdisj : ∀ i, Disjoint (L i) (R i)) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let g : Fin (K.card - n) → Finset (Finset (Fin n)) := fun i => {L i, R i}
  apply E19PairColor.color_of_groups K g
  · intro i A hA B hB hne
    simp only [g, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact (hne rfl).elim
    · exact hdisj i
    · exact (hdisj i).symm
    · exact (hne rfl).elim
  · have hg_sub : (univ : Finset (Fin (K.card - n))).biUnion g ⊆ K := by
      intro A hA
      obtain ⟨i, _, hAi⟩ := mem_biUnion.mp hA
      simp only [g, mem_insert, mem_singleton] at hAi
      rcases hAi with rfl | rfl
      · exact hLK i
      · exact hRK i
    have hg_disj : ((univ : Finset (Fin (K.card - n))) : Set (Fin (K.card - n))).PairwiseDisjoint g := by
      intro i _ j _ hij
      refine disjoint_left.mpr fun A hAi hAj => ?_
      simp only [g, mem_insert, mem_singleton] at hAi hAj
      rcases hAi with rfl | rfl <;> rcases hAj with hEq | hEq
      · exact hij (hinjL hEq)
      · exact hsep i j hEq
      · exact hsep j i hEq.symm
      · exact hij (hinjR hEq)
    have hbi_card : ((univ : Finset (Fin (K.card - n))).biUnion g).card = 2 * (K.card - n) := by
      rw [card_biUnion hg_disj]
      calc ∑ i : Fin (K.card - n), (g i).card = ∑ _i : Fin (K.card - n), 2 :=
            sum_congr rfl fun i _ => card_pair (hsep i i)
        _ = 2 * (K.card - n) := by simp [Nat.mul_comm]
    rw [card_sdiff_of_subset hg_sub, hbi_card, Fintype.card_fin]
    have hle : 2 * (K.card - n) ≤ K.card := by
      rw [← hbi_card]; exact card_le_card hg_sub
    omega

/-- Helper: intersection degree bound `(r - 1) * deg_{L(K)}(A₀) ≤ |A₀| * (n - |A₀|)`. -/
lemma ldeg_mul_le {n r : ℕ} (K : Finset (Finset (Fin n)))
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {A₀ : Finset (Fin n)} (hA₀ : A₀ ∈ K) :
    ((K.erase A₀).filter (fun B => (A₀ ∩ B).Nonempty)).card * (r - 1) ≤
      A₀.card * (n - A₀.card) := by
  have hcover : (K.erase A₀).filter (fun B => (A₀ ∩ B).Nonempty) ⊆
      A₀.biUnion (fun v => (K.erase A₀).filter (fun B => v ∈ B)) := by
    intro B hB
    obtain ⟨hBe, v, hv⟩ := mem_filter.mp hB
    obtain ⟨hvA, hvB⟩ := mem_inter.mp hv
    exact mem_biUnion.mpr ⟨v, hvA, mem_filter.mpr ⟨hBe, hvB⟩⟩
  have hdeg_le : ((K.erase A₀).filter (fun B => (A₀ ∩ B).Nonempty)).card ≤
      ∑ v ∈ A₀, ((K.erase A₀).filter (fun B => v ∈ B)).card :=
    (card_le_card hcover).trans card_biUnion_le
  have hpt : ∀ v ∈ A₀, ((K.erase A₀).filter (fun B => v ∈ B)).card * (r - 1) ≤ n - A₀.card := by
    intro v hvA
    have hloc := local_packing_sum K linear v
    have hmem : A₀ ∈ K.filter (fun B => v ∈ B) := mem_filter.mpr ⟨hA₀, hvA⟩
    have her : (K.filter (fun B => v ∈ B)).erase A₀ = (K.erase A₀).filter (fun B => v ∈ B) := by
      ext B; simp [and_left_comm, and_comm]
    rw [← add_sum_erase _ _ hmem, her] at hloc
    have hlo : ((K.erase A₀).filter (fun B => v ∈ B)).card * (r - 1) ≤
        ∑ B ∈ (K.erase A₀).filter (fun B => v ∈ B), (B.card - 1) := by
      calc ((K.erase A₀).filter (fun B => v ∈ B)).card * (r - 1)
          = ∑ _B ∈ (K.erase A₀).filter (fun B => v ∈ B), (r - 1) := by simp
        _ ≤ ∑ B ∈ (K.erase A₀).filter (fun B => v ∈ B), (B.card - 1) :=
            sum_le_sum fun B hB => by
              have hBK : B ∈ K := mem_of_mem_erase (mem_filter.mp hB).1
              have := size B hBK; omega
    have hAn : A₀.card ≤ n := by simpa using card_le_univ A₀
    have hA1 : 1 ≤ A₀.card := card_pos.mpr ⟨v, hvA⟩
    omega
  calc ((K.erase A₀).filter (fun B => (A₀ ∩ B).Nonempty)).card * (r - 1)
      ≤ (∑ v ∈ A₀, ((K.erase A₀).filter (fun B => v ∈ B)).card) * (r - 1) :=
        Nat.mul_le_mul_right _ hdeg_le
    _ = ∑ v ∈ A₀, ((K.erase A₀).filter (fun B => v ∈ B)).card * (r - 1) := sum_mul _ _ _
    _ ≤ ∑ _v ∈ A₀, (n - A₀.card) := sum_le_sum hpt
    _ = A₀.card * (n - A₀.card) := by simp

/-- Wave 4 Theorem A (Universal Quadratic-Excess EFL): EVERY linear hypergraph `K` on `Fin n`
with minimum rank `r ≥ 3` and `K.card ≤ n + 2 * r * r - 2 * r` is properly `n`-colorable
(by disjoint pairs alone — no `noThree`, no criticality, no uniformity required!). -/
theorem quad_excess_colorable {n r : ℕ} (hr : 3 ≤ r) (K : Finset (Finset (Fin n)))
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : K.card ≤ n + 2 * r * r - 2 * r) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  by_cases hKn : K.card ≤ n
  · exact color_of_packing K ∅ (fun _ h => (notMem_empty _ h).elim) (by simpa using hKn)
  · push Not at hKn
    have hK2n : K.card ≤ 2 * n := by
      by_cases hn_big : 2 * r * r - 2 * r ≤ n
      · omega
      · have hneK : K.Nonempty := card_pos.mp (by omega)
        obtain ⟨A₀, hA₀⟩ := hneK
        have hr_le_n : r ≤ n := (size A₀ hA₀).trans (by simpa using card_le_univ A₀)
        have hdeg_ub (v : Fin n) : (K.filter (fun A => v ∈ A)).card ≤ 2 * r := by
          have h1 := local_packing_sum K linear v
          have h2 : (K.filter (fun A => v ∈ A)).card * (r - 1) ≤
              ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) := by
            calc (K.filter (fun A => v ∈ A)).card * (r - 1)
                = ∑ _A ∈ K.filter (fun A => v ∈ A), (r - 1) := by simp
              _ ≤ ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) :=
                  sum_le_sum fun A hA => by have := size A (mem_filter.mp hA).1; omega
          have h3 : n - 1 < (2 * r + 1) * (r - 1) := by
            have h1' : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
            have h2' : 1 ≤ r := by omega
            have h3' : 1 ≤ n := by omega
            zify [h1', h2', h3'] at hn_big ⊢
            nlinarith only [hn_big, hr]
          have h4 : (K.filter (fun A => v ∈ A)).card * (r - 1) < (2 * r + 1) * (r - 1) := by omega
          have h5 : (K.filter (fun A => v ∈ A)).card < 2 * r + 1 := Nat.lt_of_mul_lt_mul_right h4
          omega
        have hsum_ub : r * K.card ≤ 2 * r * n := by
          calc r * K.card = ∑ _A ∈ K, r := by simp [Nat.mul_comm]
            _ ≤ ∑ A ∈ K, A.card := sum_le_sum size
            _ = ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card := (sum_deg_eq_sum_card K).symm
            _ ≤ ∑ _v : Fin n, (2 * r) := sum_le_sum fun v _ => hdeg_ub v
            _ = 2 * r * n := by simp; ring
        have hmul : K.card * r ≤ (2 * n) * r := by linarith
        exact Nat.le_of_mul_le_mul_right hmul (by omega : 0 < r)
    rcases E19TutteBerge.matching_or_component_partition K hKn hK2n with
      ⟨L, R, hLK, hRK, hinjL, hinjR, hsep, hdisj⟩ |
      ⟨S, m, V, _hSsub, hV_ne, hV_sub, _hV_un, hV_disj, hV_meet, hTB, hSum⟩
    · exact color_of_pair_matching K L R hLK hRK hinjL hinjR hsep hdisj
    · exfalso
      obtain ⟨c₀, p, hp_ge, hRp_le, _hR_ge1, _hk_ge, hTB_split, hkRS, _⟩ :=
        E19SpectralTB.spectral_tutte_berge_bound K hr size linear hK2n S m V
          hV_ne hV_sub hV_disj hV_meet hTB hSum
      have h2r_le : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
      omega

/-- Wave 4 Theorem B (Complete Spectral Band Closure `n ≤ 2r^2 - r - 1`): EVERY linear
hypergraph `K` on `Fin n` with minimum rank `r ≥ 3` and `n ≤ 2 * r * r - r - 1` is properly
`n`-colorable (by disjoint pairs alone — closing ALL `r = 3, n ≤ 14` [incl. `STS(13)`],
ALL `r = 4, n ≤ 27` [incl. `S(2, 4, 25)`], ALL `r = 5, n ≤ 44`, etc., with NO `noThree`!). -/
theorem spectral_band_colorable {n r : ℕ} (hr : 3 ≤ r) (hn : n ≤ 2 * r * r - r - 1)
    (K : Finset (Finset (Fin n)))
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  by_cases hKn : K.card ≤ n
  · exact color_of_packing K ∅ (fun _ h => (notMem_empty _ h).elim) (by simpa using hKn)
  · push Not at hKn
    have hneK : K.Nonempty := card_pos.mp (by omega)
    obtain ⟨A_wit, hA_wit⟩ := hneK
    have hr_le_n : r ≤ n := (size A_wit hA_wit).trans (by simpa using card_le_univ A_wit)
    have hdeg_ub (v : Fin n) : (K.filter (fun A => v ∈ A)).card ≤ 2 * r := by
      have h1 := local_packing_sum K linear v
      have h2 : (K.filter (fun A => v ∈ A)).card * (r - 1) ≤
          ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) := by
        calc (K.filter (fun A => v ∈ A)).card * (r - 1)
            = ∑ _A ∈ K.filter (fun A => v ∈ A), (r - 1) := by simp
          _ ≤ ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) :=
              sum_le_sum fun A hA => by have := size A (mem_filter.mp hA).1; omega
      have h3 : n - 1 < (2 * r + 1) * (r - 1) := by
        have h1' : r ≤ 2 * r * r := by nlinarith only [hr]
        have h1'' : 1 ≤ 2 * r * r - r := by
          have : r + 1 ≤ 2 * r * r := by nlinarith only [hr]
          omega
        have h2' : 1 ≤ r := by omega
        have h3' : 1 ≤ n := by omega
        zify [h1', h1'', h2', h3'] at hn ⊢
        nlinarith only [hn, hr]
      have h4 : (K.filter (fun A => v ∈ A)).card * (r - 1) < (2 * r + 1) * (r - 1) := by omega
      have h5 : (K.filter (fun A => v ∈ A)).card < 2 * r + 1 := Nat.lt_of_mul_lt_mul_right h4
      omega
    have hsum_card_ub : ∑ A ∈ K, A.card ≤ 2 * r * n := by
      rw [← sum_deg_eq_sum_card K]
      calc ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card ≤ ∑ _v : Fin n, (2 * r) :=
            sum_le_sum fun v _ => hdeg_ub v
        _ = 2 * r * n := by simp; ring
    have hK2n : K.card ≤ 2 * n := by
      have h1 : K.card * r ≤ 2 * n * r := by
        calc K.card * r = ∑ _A ∈ K, r := by simp
          _ ≤ ∑ A ∈ K, A.card := sum_le_sum size
          _ ≤ 2 * r * n := hsum_card_ub
          _ = 2 * n * r := by ring
      exact Nat.le_of_mul_le_mul_right h1 (by omega : 0 < r)
    rcases E19TutteBerge.matching_or_component_partition K hKn hK2n with
      ⟨L, R, hLK, hRK, hinjL, hinjR, hsep, hdisj⟩ |
      ⟨S, m, V, _hSsub, hV_ne, hV_sub, _hV_un, hV_disj, hV_meet, hTB, hSum⟩
    · exact color_of_pair_matching K L R hLK hRK hinjL hinjR hsep hdisj
    · exfalso
      obtain ⟨c₀, p, hp_ge, hRp_le, hR_ge1, hk_ge, hTB_split, hkRS, _⟩ :=
        E19SpectralTB.spectral_tutte_berge_bound K hr size linear hK2n S m V
          hV_ne hV_sub hV_disj hV_meet hTB hSum
      let Wout : Finset (Finset (Fin n)) := (univ.erase c₀).biUnion V
      have hWout_sub : Wout ⊆ K := by
        intro A hA
        obtain ⟨c, _, hAc⟩ := mem_biUnion.mp hA
        exact (mem_sdiff.mp (hV_sub c hAc)).1
      have hWout_card : Wout.card = ∑ c ∈ univ.erase c₀, (V c).card := by
        refine card_biUnion fun c₁ _ c₂ _ hne => hV_disj c₁ c₂ hne
      have hWout_ne : Wout.Nonempty := card_pos.mp (by omega)
      obtain ⟨A₀, hA₀W, hA₀min⟩ := exists_min_image Wout card hWout_ne
      have hA₀K : A₀ ∈ K := hWout_sub hA₀W
      obtain ⟨c₁, hc₁er, hA₀c₁⟩ := mem_biUnion.mp hA₀W
      have hc₁ne : c₁ ≠ c₀ := (mem_erase.mp hc₁er).1
      have hsum_excess_ub : ∑ A ∈ K, (A.card - r) + r * K.card = ∑ A ∈ K, A.card := by
        have h1 : ∑ A ∈ K, A.card = ∑ A ∈ K, ((A.card - r) + r) :=
          sum_congr rfl fun A hA => (Nat.sub_add_cancel (size A hA)).symm
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have hK_plus_R : 2 * n + 1 ≤ K.card + Wout.card := by omega
      have ha_le : A₀.card ≤ 2 * r - 1 := by
        have h1 : Wout.card * (A₀.card - r) ≤ ∑ A ∈ Wout, (A.card - r) := by
          calc Wout.card * (A₀.card - r) = ∑ _A ∈ Wout, (A₀.card - r) := by simp
            _ ≤ ∑ A ∈ Wout, (A.card - r) := sum_le_sum fun A hA => by have := hA₀min A hA; omega
        have h2 : ∑ A ∈ Wout, (A.card - r) ≤ ∑ A ∈ K, (A.card - r) :=
          sum_le_sum_of_subset_of_nonneg hWout_sub fun _ _ _ => Nat.zero_le _
        have h3 : r * (2 * n + 1) ≤ r * (K.card + Wout.card) := Nat.mul_le_mul_left r hK_plus_R
        have h4 : Wout.card * (A₀.card - r) < Wout.card * r := by
          nlinarith only [hr, h1, h2, h3, hsum_excess_ub, hsum_card_ub]
        have h5 : A₀.card - r < r := Nat.lt_of_mul_lt_mul_left h4
        omega
      have hVc0_sub : V c₀ ⊆ (K.erase A₀).filter (fun B => (A₀ ∩ B).Nonempty) := by
        intro B hB
        have hBK : B ∈ K := (mem_sdiff.mp (hV_sub c₀ hB)).1
        have hBne : B ≠ A₀ := fun eq =>
          disjoint_left.mp (hV_disj c₁ c₀ hc₁ne) hA₀c₁ (eq ▸ hB)
        have hmeet : (A₀ ∩ B).Nonempty :=
          not_disjoint_iff_nonempty_inter.mp (hV_meet c₁ c₀ hc₁ne A₀ hA₀c₁ B hB)
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hBne, hBK⟩, hmeet⟩
      have hk_le_ldeg : (V c₀).card ≤ ((K.erase A₀).filter (fun B => (A₀ ∩ B).Nonempty)).card :=
        card_le_card hVc0_sub
      have hldeg := ldeg_mul_le K size linear hA₀K
      have hk_mul : (V c₀).card * (r - 1) ≤ A₀.card * (n - A₀.card) :=
        (Nat.mul_le_mul_right _ hk_le_ldeg).trans hldeg
      have hA₀_le_n : A₀.card ≤ n := by simpa using card_le_univ A₀
      have h1' : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
      have h2' : r ≤ 2 * r * r := by nlinarith only [hr]
      have h2'' : 1 ≤ 2 * r * r - r := by
        have : r + 1 ≤ 2 * r * r := by nlinarith only [hr]
        omega
      have h3' : 1 ≤ r := by omega
      have h4' : 1 ≤ 2 * r := by omega
      zify [h1', h2', h2'', h3', h4', hA₀_le_n] at hr hn hp_ge hk_ge ha_le hk_mul
      have hA0_nn : (0 : ℤ) ≤ (A₀.card : ℤ) := Nat.cast_nonneg _
      have hquad : (A₀.card : ℤ) * ((n : ℤ) - (A₀.card : ℤ)) ≤
          (2 * (r : ℤ) - 1) * (2 * (r : ℤ) * (r : ℤ) - 3 * (r : ℤ)) := by
        have hstep1 : (A₀.card : ℤ) * ((n : ℤ) - (A₀.card : ℤ)) ≤
            (A₀.card : ℤ) * ((2 * (r : ℤ) * (r : ℤ) - (r : ℤ) - 1) - (A₀.card : ℤ)) := by
          nlinarith only [hn, hA0_nn]
        have hstep2 : (A₀.card : ℤ) * ((2 * (r : ℤ) * (r : ℤ) - (r : ℤ) - 1) - (A₀.card : ℤ)) ≤
            (2 * (r : ℤ) - 1) * (2 * (r : ℤ) * (r : ℤ) - 3 * (r : ℤ)) := by
          have hdiff : (2 * (r : ℤ) - 1) * (2 * (r : ℤ) * (r : ℤ) - 3 * (r : ℤ)) -
              (A₀.card : ℤ) * ((2 * (r : ℤ) * (r : ℤ) - (r : ℤ) - 1) - (A₀.card : ℤ)) =
              ((2 * (r : ℤ) - 1) - (A₀.card : ℤ)) *
                ((2 * (r : ℤ) * (r : ℤ) - 3 * (r : ℤ)) - (A₀.card : ℤ)) := by ring
          have hf1 : 0 ≤ (2 * (r : ℤ) - 1) - (A₀.card : ℤ) := by linarith only [ha_le]
          have hf2 : 0 ≤ (2 * (r : ℤ) * (r : ℤ) - 3 * (r : ℤ)) - (A₀.card : ℤ) := by
            nlinarith only [hr, ha_le]
          nlinarith only [hdiff, hf1, hf2]
        linarith only [hstep1, hstep2]
      have hlow : (4 * (r : ℤ) * (r : ℤ) - 4 * (r : ℤ) + 1) * ((r : ℤ) - 1) ≤
          ((V c₀).card : ℤ) * ((r : ℤ) - 1) := by
        nlinarith only [hr, hp_ge, hk_ge]
      nlinarith only [hr, hlow, hk_mul, hquad]

/-- Wave 4 Theorem C (`r`-Uniform `|K| ≤ 2n` Closure up to `n ≤ 4r^2 - 7r + 4`):
EVERY `r`-uniform linear hypergraph (`r ≥ 3`) with `n ≤ 4 * r * r - 7 * r + 4` and `K.card ≤ 2 * n`
is properly `n`-colorable (e.g. `r = 3, n ≤ 19`; `r = 4, n ≤ 40`; `r = 5, n ≤ 69`). -/
theorem uniform_2n_colorable {n r : ℕ} (hr : 3 ≤ r) (hn : n ≤ 4 * r * r - 7 * r + 4)
    (K : Finset (Finset (Fin n)))
    (unif : ∀ A ∈ K, A.card = r)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hK2n : K.card ≤ 2 * n) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have size : ∀ A ∈ K, r ≤ A.card := fun A hA => (unif A hA).ge
  by_cases hKn : K.card ≤ n
  · exact color_of_packing K ∅ (fun _ h => (notMem_empty _ h).elim) (by simpa using hKn)
  · push Not at hKn
    rcases E19TutteBerge.matching_or_component_partition K hKn hK2n with
      ⟨L, R, hLK, hRK, hinjL, hinjR, hsep, hdisj⟩ |
      ⟨S, m, V, _hSsub, hV_ne, hV_sub, _hV_un, hV_disj, hV_meet, hTB, hSum⟩
    · exact color_of_pair_matching K L R hLK hRK hinjL hinjR hsep hdisj
    · exfalso
      obtain ⟨c₀, p, hp_ge, _hRp_le, hR_ge1, hk_ge, _hTB_split, _hkRS, _⟩ :=
        E19SpectralTB.spectral_tutte_berge_bound K hr size linear hK2n S m V
          hV_ne hV_sub hV_disj hV_meet hTB hSum
      let Wout : Finset (Finset (Fin n)) := (univ.erase c₀).biUnion V
      have hWout_card : Wout.card = ∑ c ∈ univ.erase c₀, (V c).card :=
        card_biUnion fun c₁ _ c₂ _ hne => hV_disj c₁ c₂ hne
      obtain ⟨A₀, hA₀W⟩ := card_pos.mp (by omega : 0 < Wout.card)
      obtain ⟨c₁, hc₁er, hA₀c₁⟩ := mem_biUnion.mp hA₀W
      have hc₁ne : c₁ ≠ c₀ := (mem_erase.mp hc₁er).1
      have hA₀K : A₀ ∈ K := (mem_sdiff.mp (hV_sub c₁ hA₀c₁)).1
      have hVc0_sub : V c₀ ⊆ (K.erase A₀).filter (fun B => (A₀ ∩ B).Nonempty) := by
        intro B hB
        have hBK : B ∈ K := (mem_sdiff.mp (hV_sub c₀ hB)).1
        have hBne : B ≠ A₀ := fun eq =>
          disjoint_left.mp (hV_disj c₁ c₀ hc₁ne) hA₀c₁ (eq ▸ hB)
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hBne, hBK⟩,
          not_disjoint_iff_nonempty_inter.mp (hV_meet c₁ c₀ hc₁ne A₀ hA₀c₁ B hB)⟩
      have hldeg := ldeg_mul_le K size linear hA₀K
      rw [unif A₀ hA₀K] at hldeg
      have hk_mul : (V c₀).card * (r - 1) ≤ r * (n - r) :=
        (Nat.mul_le_mul_right _ (card_le_card hVc0_sub)).trans hldeg
      have hr_le_n : r ≤ n := by rw [← unif A₀ hA₀K]; simpa using card_le_univ A₀
      have h1' : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
      have h2' : 7 * r ≤ 4 * r * r := by nlinarith only [hr]
      have h3' : 1 ≤ r := by omega
      zify [h1', h2', h3', hr_le_n] at hr hn hp_ge hk_ge hk_mul
      have hlow : (4 * (r : ℤ) * (r : ℤ) - 4 * (r : ℤ) + 1) * ((r : ℤ) - 1) ≤
          ((V c₀).card : ℤ) * ((r : ℤ) - 1) := by
        nlinarith only [hr, hp_ge, hk_ge]
      nlinarith only [hr, hn, hlow, hk_mul]

/-- Wave 4 Theorem D (Universal Linear-Ratio Pair-Coloring `(3r - 2) * |K| ≤ (5r - 4) * n`,
Agent 10's Theorem H1-3): EVERY linear hypergraph `K` on `Fin n` with minimum rank `r ≥ 3`
and `(3 * r - 2) * K.card ≤ (5 * r - 4) * n` is properly `n`-colorable by pairs alone
(approaching `5/3 * n` for ALL `n` and ALL `r ≥ 3`, NO `noThree` or criticality required!). -/
theorem linear_ratio_colorable {n r : ℕ} (hr : 3 ≤ r) (K : Finset (Finset (Fin n)))
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hratio : (3 * r - 2) * K.card ≤ (5 * r - 4) * n) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  by_cases hKn : K.card ≤ n
  · exact color_of_packing K ∅ (fun _ h => (notMem_empty _ h).elim) (by simpa using hKn)
  · push Not at hKn
    have hK2n : K.card ≤ 2 * n := by
      have h1 : (3 * r - 2) * K.card ≤ (3 * r - 2) * (2 * n) := by
        have hstep : 5 * r - 4 ≤ (3 * r - 2) * 2 := by omega
        calc (3 * r - 2) * K.card ≤ (5 * r - 4) * n := hratio
          _ ≤ ((3 * r - 2) * 2) * n := Nat.mul_le_mul_right n hstep
          _ = (3 * r - 2) * (2 * n) := by ring
      exact Nat.le_of_mul_le_mul_left h1 (by omega : 0 < 3 * r - 2)
    rcases E19TutteBerge.matching_or_component_partition K hKn hK2n with
      ⟨L, R, hLK, hRK, hinjL, hinjR, hsep, hdisj⟩ |
      ⟨S, m, V, _hSsub, hV_ne, hV_sub, _hV_un, hV_disj, hV_meet, hTB, hSum⟩
    · exact color_of_pair_matching K L R hLK hRK hinjL hinjR hsep hdisj
    · exfalso
      obtain ⟨c₀, p, _hp_ge, hRp_le, _hR_ge1, _hk_ge, hTB_split, hkRS, hRp_ratio⟩ :=
        E19SpectralTB.spectral_tutte_berge_bound K hr size linear hK2n S m V
          hV_ne hV_sub hV_disj hV_meet hTB hSum
      set R := ∑ c ∈ univ.erase c₀, (V c).card
      have hK_plus_R : 2 * n + 1 ≤ K.card + R := by omega
      have h1' : 1 ≤ r := by omega
      have h2' : 2 ≤ 3 * r := by omega
      have h3' : 4 ≤ 5 * r := by omega
      zify [h1', h2', h3'] at hr hratio hRp_le hRp_ratio hK_plus_R
      have hR_ub : 2 * (3 * (r : ℤ) - 2) * (R : ℤ) ≤ 2 * (r : ℤ) * (n : ℤ) + (r : ℤ) := by
        nlinarith only [hr, hRp_le, hRp_ratio]
      have hKR_mul : 2 * (3 * (r : ℤ) - 2) * (2 * (n : ℤ) + 1) ≤
          2 * (3 * (r : ℤ) - 2) * (K.card : ℤ) + 2 * (3 * (r : ℤ) - 2) * (R : ℤ) := by
        nlinarith only [hr, hK_plus_R]
      nlinarith only [hr, hratio, hR_ub, hKR_mul]

end E19GroupPack

end

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1

/-- Branch 1 (Deficiency 1, non-unit-weightable, positive star of size `≥ r + 1`,
`2*r^2 - r ≤ n`, `n + 2*r^2 - 2*r + 1 ≤ K.card`, `(5*r - 4)*n < (3*r - 2)*K.card`):
Unconditionally closes ALL `n ≤ 2*r^2 - r - 1`, ALL `|K| ≤ n + 2*r^2 - 2*r`, and ALL
`(3*r - 2)*|K| ≤ (5*r - 4)*n`. -/
def H1 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3 ≤ r → 2*r*r-r ≤ n →
    n ≤ r*((n-r)/(r-1)) → (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
    (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
    n + 2 * r * r - 2 * r + 1 ≤ K.card → (5 * r - 4) * n < (3 * r - 2) * K.card →
    ∀ (k : ℕ) (L : Fin k → Finset (Fin n)) (R : Fin k → Finset (Finset (Fin n)))
      (U : Finset (Finset (Fin n))),
    (∀ i, L i ∈ K) → (∀ i, R i ⊆ K) → (∀ i, 1 ≤ (R i).card) → (∀ i, L i ∉ R i) →
    (∀ i, ∀ A ∈ insert (L i) (R i), ∀ B ∈ insert (L i) (R i), A ≠ B → Disjoint A B) →
    (∀ i j, i ≠ j → Disjoint (insert (L i) (R i)) (insert (L j) (R j))) →
    Function.Injective L → U ⊆ K → (∀ i, Disjoint (insert (L i) (R i)) U) →
    (∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty) → (∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty) →
    K.card = U.card + k + (∑ i : Fin k, (R i).card) →
    U.card + k = n + 1 → r + 1 ≤ k →
    (¬ ∃ w : Fin n → ℝ, ∀ A ∈ U ∪ univ.image L, ∑ x ∈ A, w x = 1) →
    (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (∀ A ∈ R i, Disjoint x A) → ∃ B ∈ R j, ¬ Disjoint y B) →
    (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U,
      (∀ A ∈ R i, Disjoint x A) → (∀ B ∈ R j, Disjoint x B) →
      ∃ A ∈ R i, ∃ B ∈ R j, ¬ Disjoint A B) →
    (∃ (S : Finset (Fin k)) (i₀ : Fin k), i₀ ∈ S ∧ r + 1 ≤ S.card ∧
      ∀ j ∈ S, j ≠ i₀ → Disjoint (L i₀) (L j)) →
    ∃ G' : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
      (∑ i : Fin k, (R i).card) < (G'.biUnion id).card - G'.card

/-- Branch 2 (Zero-mass incidence dependence on `image L`, `2*r ≤ k`,
`2*r^2 - r ≤ n`, `n + 2*r^2 - 2*r + 1 ≤ K.card`, `(5*r - 4)*n < (3*r - 2)*K.card`):
Unconditionally closes ALL `n ≤ 2*r^2 - r - 1`, ALL `|K| ≤ n + 2*r^2 - 2*r`, and ALL
`(3*r - 2)*|K| ≤ (5*r - 4)*n`. -/
def H2 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3 ≤ r → 2*r*r-r ≤ n →
    n ≤ r*((n-r)/(r-1)) → (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
    (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
    n + 2 * r * r - 2 * r + 1 ≤ K.card → (5 * r - 4) * n < (3 * r - 2) * K.card →
    ∀ (k : ℕ) (L : Fin k → Finset (Fin n)) (R : Fin k → Finset (Finset (Fin n)))
      (U : Finset (Finset (Fin n))),
    (∀ i, L i ∈ K) → (∀ i, R i ⊆ K) → (∀ i, 1 ≤ (R i).card) → (∀ i, L i ∉ R i) →
    (∀ i, ∀ A ∈ insert (L i) (R i), ∀ B ∈ insert (L i) (R i), A ≠ B → Disjoint A B) →
    (∀ i j, i ≠ j → Disjoint (insert (L i) (R i)) (insert (L j) (R j))) →
    Function.Injective L → U ⊆ K → (∀ i, Disjoint (insert (L i) (R i)) U) →
    (∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty) → (∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty) →
    K.card = U.card + k + (∑ i : Fin k, (R i).card) →
    n < U.card + k → 2 * r ≤ k →
    (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (∀ A ∈ R i, Disjoint x A) → ∃ B ∈ R j, ¬ Disjoint y B) →
    (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U,
      (∀ A ∈ R i, Disjoint x A) → (∀ B ∈ R j, Disjoint x B) →
      ∃ A ∈ R i, ∃ B ∈ R j, ¬ Disjoint A B) →
    (∃ g : Fin k → ℝ, (∃ i, g i ≠ 0) ∧ (∑ i, g i) = 0 ∧
      ∀ x : Fin n, ∑ i, g i * (if x ∈ L i then (1 : ℝ) else 0) = 0) →
    ∃ G' : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
      (∑ i : Fin k, (R i).card) < (G'.biUnion id).card - G'.card

section

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H2_R1.H1 := by
  intro branch1 branch2 n r K hr _gap pack witness size linear degree _ _ _ three _
  by_cases hn_band : n ≤ 2 * r * r - r - 1
  · exact E19GroupPack.spectral_band_colorable hr hn_band K size linear
  · have hn_ge : 2 * r * r - r ≤ n := by omega
    by_cases hK_quad : K.card ≤ n + 2 * r * r - 2 * r
    · exact E19GroupPack.quad_excess_colorable hr K size linear hK_quad
    · have hK_big : n + 2 * r * r - 2 * r + 1 ≤ K.card := by omega
      by_cases hK_ratio : (3 * r - 2) * K.card ≤ (5 * r - 4) * n
      · exact E19GroupPack.linear_ratio_colorable hr K size linear hK_ratio
      · have hK_ratio_gt : (5 * r - 4) * n < (3 * r - 2) * K.card := by omega
        rcases E19GroupPack.colorable_or_packing_obstruction hr K size linear with hcol | hobs
        · exact hcol
        · obtain ⟨G, hG1, hG2, hmax, k, L, R, U, hLK, hRK, hRcard, hLnotR, hdisj_in, hdisj_out,
            hinjL, hUK, hdisjU, hUmeet, hLmeet', hsav_eq, hKeq, hno5, hnomerge, hbr⟩ := hobs
          rcases hbr with ⟨_, _, _, _, hdef1, hkge, hnoW, hstar⟩ | ⟨_, hbig, h2rk, hzero⟩
          · obtain ⟨G', hG'1, hG'2, hsav'⟩ := branch1 n r K hr hn_ge pack witness size linear degree three
              hK_big hK_ratio_gt k L R U hLK hRK hRcard hLnotR hdisj_in hdisj_out hinjL hUK hdisjU hUmeet hLmeet'
              hKeq hdef1 hkge hnoW hno5 hnomerge hstar
            have hsav_lt : (G.biUnion id).card - G.card < (G'.biUnion id).card - G'.card := by omega
            exact ((hmax G' hG'1 hG'2).not_gt (E19GroupPack.score_lt_of_saving_lt hG1 hG2 hsav_lt)).elim
          · obtain ⟨G', hG'1, hG'2, hsav'⟩ := branch2 n r K hr hn_ge pack witness size linear degree three
              hK_big hK_ratio_gt k L R U hLK hRK hRcard hLnotR hdisj_in hdisj_out hinjL hUK hdisjU hUmeet hLmeet'
              hKeq hbig h2rk hno5 hnomerge hzero
            have hsav_lt : (G.biUnion id).card - G.card < (G'.biUnion id).card - G'.card := by omega
            exact ((hmax G' hG'1 hG'2).not_gt (E19GroupPack.score_lt_of_saving_lt hG1 hG2 hsav_lt)).elim

end

end OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1
