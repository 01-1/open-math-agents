import OMAStatements.S_mo_155630

open SimpleGraph Finset

section Helpers

private lemma fin_val_one (n : ℕ) : ((1 : Fin (n + 3)) : ℕ) = 1 := by
  simp

private lemma fin_val_neg_one (n : ℕ) : (-(1 : Fin (n + 3))).val = n + 2 := by
  rw [Fin.val_neg, fin_val_one]
  split_ifs with h
  · exfalso
    have := congr_arg Fin.val h
    simp at this
  · omega

private lemma fin_three_add_one_add_one_ne_zero (n : ℕ) :
    (1 : Fin (n + 3)) + 1 ≠ 0 := by
  intro h
  have hval := congr_arg Fin.val h
  rw [Fin.val_add, fin_val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma fin_three_add_one_ne_zero (n : ℕ) : (1 : Fin (n + 3)) ≠ 0 := by
  intro h
  have hval := congr_arg Fin.val h
  rw [fin_val_one, Fin.val_zero] at hval
  omega

private lemma sym2_succ_eq_iff {n : ℕ} (a x : Fin (n + 3)) :
    s(a, a + 1) = s(x, x + 1) ↔ a = x := by
  constructor
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨h1, h2⟩
    · rfl
    · exfalso
      have hx : x = x + 1 + 1 := by rw [← h1, ← h2]
      have h20 : (1 : Fin (n + 3)) + 1 = 0 := by
        calc
          (1 : Fin (n + 3)) + 1 = (x + 1 + 1) - x := by abel
          _ = x - x := by rw [← hx]
          _ = 0 := sub_self x
      exact fin_three_add_one_add_one_ne_zero n h20
  · rintro rfl; rfl

private lemma cycleGraph_adj_succ_or {n : ℕ} {a b : Fin (n + 3)}
    (h : (cycleGraph (n + 3)).Adj a b) : b = a + 1 ∨ a = b + 1 := by
  rw [cycleGraph_adj] at h
  rcases h with h | h
  · right
    rw [sub_eq_iff_eq_add] at h
    rw [h]; abel
  · left
    rw [sub_eq_iff_eq_add] at h
    rw [h]; abel

private lemma edge_eq_succ {n : ℕ} {e : Sym2 (Fin (n + 3))}
    (he : e ∈ (cycleGraph (n + 3)).edgeFinset) :
    ∃ a : Fin (n + 3), e = s(a, a + 1) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    rcases cycleGraph_adj_succ_or he with rfl | rfl
    · exact ⟨u, rfl⟩
    · exact ⟨v, Sym2.eq_swap⟩

private lemma cycleGraph_edgeFinset_card (n : ℕ) :
    (cycleGraph (n + 3)).edgeFinset.card = n + 3 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (cycleGraph (n + 3))
  have hdeg : ∀ v : Fin (n + 3), (cycleGraph (n + 3)).degree v = 2 :=
    fun _ => cycleGraph_degree_three_le
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private lemma cycleGraph_twoConn (n : ℕ) :
    OMA.S_mo_155630.TwoConn (cycleGraph (n + 3)) := by
  refine ⟨cycleGraph_connected, fun v => ?_⟩
  have hv1 : v + 1 ∈ ({v}ᶜ : Set (Fin (n + 3))) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have : (1 : Fin (n + 3)) = 0 := by
      calc
        (1 : Fin (n + 3)) = (v + 1) - v := by abel
        _ = v - v := by rw [h]
        _ = 0 := sub_self v
    exact fin_three_add_one_ne_zero n this
  let Gv := (cycleGraph (n + 3)).induce ({v}ᶜ : Set (Fin (n + 3)))
  let v0 : ({v}ᶜ : Set (Fin (n + 3))) := ⟨v + 1, hv1⟩
  have hmem : ∀ (k : ℕ) (hk : k ≤ n + 1),
      v + 1 + ⟨k, by omega⟩ ∈ ({v}ᶜ : Set (Fin (n + 3))) := by
    intro k hk h
    simp only [Set.mem_singleton_iff] at h
    have h1k : (1 : Fin (n + 3)) + ⟨k, by omega⟩ = 0 := by
      calc
        (1 : Fin (n + 3)) + ⟨k, by omega⟩ = (v + 1 + ⟨k, by omega⟩) - v := by abel
        _ = v - v := by rw [h]
        _ = 0 := sub_self v
    have hval := congr_arg Fin.val h1k
    rw [Fin.val_add, fin_val_one, Fin.val_mk, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hreach_k : ∀ k : ℕ, (hk : k ≤ n + 1) →
      Gv.Reachable v0 ⟨v + 1 + ⟨k, by omega⟩, hmem k hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have heq : (⟨v + 1 + ⟨0, by omega⟩, hmem 0 hk⟩ : ({v}ᶜ : Set (Fin (n + 3)))) = v0 := by
        ext1
        show v + 1 + (0 : Fin (n + 3)) = v + 1
        rw [add_zero]
      rw [heq]
    | succ k ih =>
      intro hk
      have hk' : k ≤ n + 1 := Nat.le_of_succ_le hk
      have hadj : Gv.Adj ⟨v + 1 + ⟨k, by omega⟩, hmem k hk'⟩
          ⟨v + 1 + ⟨k + 1, by omega⟩, hmem (k + 1) hk⟩ := by
        change (cycleGraph (n + 3)).Adj (v + 1 + ⟨k, by omega⟩) (v + 1 + ⟨k + 1, by omega⟩)
        rw [cycleGraph_adj]
        right
        have hsucc : (⟨k + 1, by omega⟩ : Fin (n + 3)) = ⟨k, by omega⟩ + 1 := by
          ext1
          rw [Fin.val_add, fin_val_one, Fin.val_mk, Fin.val_mk, Nat.mod_eq_of_lt (by omega)]
        rw [hsucc]
        abel
      exact (ih hk').trans (SimpleGraph.Adj.reachable hadj)
  have hreach_v0 : ∀ z : ({v}ᶜ : Set (Fin (n + 3))), Gv.Reachable v0 z := by
    intro z
    have hzne : z.1 ≠ v := z.2
    have hdiff_ne : z.1 - (v + 1) ≠ -(1 : Fin (n + 3)) := by
      intro h
      apply hzne
      calc
        z.1 = (z.1 - (v + 1)) + (v + 1) := by abel
        _ = -1 + (v + 1) := by rw [h]
        _ = v := by abel
    let k : ℕ := (z.1 - (v + 1)).val
    have hk_lt : k < n + 3 := (z.1 - (v + 1)).isLt
    have hk_ne : k ≠ n + 2 := by
      intro hk
      apply hdiff_ne
      ext1
      change k = (-(1 : Fin (n + 3))).val
      rw [hk, fin_val_neg_one]
    have hk_le : k ≤ n + 1 := by omega
    have hz_eq : z = ⟨v + 1 + ⟨k, by omega⟩, hmem k hk_le⟩ := by
      ext1
      change z.1 = v + 1 + ⟨k, by omega⟩
      have hfin : (⟨k, by omega⟩ : Fin (n + 3)) = z.1 - (v + 1) := by ext1; rfl
      rw [hfin]
      abel
    rw [hz_eq]
    exact hreach_k k hk_le
  exact { preconnected := fun x y => (hreach_v0 x).symm.trans (hreach_v0 y), nonempty := ⟨v0⟩ }

private lemma rank_succ_of_ne {n : ℕ} (x a : Fin (n + 3)) (hax : a ≠ x) :
    (a + 1 - (x + 1)).val = (a - (x + 1)).val + 1 ∧ (a - (x + 1)).val < n + 2 := by
  have hne : a - (x + 1) ≠ -(1 : Fin (n + 3)) := by
    intro h
    apply hax
    calc
      a = (a - (x + 1)) + (x + 1) := by abel
      _ = -1 + (x + 1) := by rw [h]
      _ = x := by abel
  have hlt : (a - (x + 1)).val < n + 3 := (a - (x + 1)).isLt
  have hne_val : (a - (x + 1)).val ≠ n + 2 := by
    intro h
    apply hne
    ext1
    rw [h, fin_val_neg_one]
  have hlt2 : (a - (x + 1)).val < n + 2 := by omega
  refine ⟨?_, hlt2⟩
  have heq : a + 1 - (x + 1) = (a - (x + 1)) + 1 := by abel
  rw [heq, Fin.val_add, fin_val_one, Nat.mod_eq_of_lt (by omega)]

private lemma not_reachable_of_missing_two {n : ℕ} (S : Finset (Sym2 (Fin (n + 3))))
    (hSE : S ⊆ (cycleGraph (n + 3)).edgeFinset)
    (x c : Fin (n + 3)) (hcx : c ≠ x)
    (hxS : s(x, x + 1) ∉ S) (hcS : s(c, c + 1) ∉ S) :
    ¬ (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Reachable x (x + 1) := by
  let k : ℕ := (c - (x + 1)).val
  have hk : k < n + 2 := (rank_succ_of_ne x c hcx).2
  have hadj_cut : ∀ a b : Fin (n + 3),
      (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Adj a b →
      ((a - (x + 1)).val ≤ k ↔ (b - (x + 1)).val ≤ k) := by
    have step : ∀ p q : Fin (n + 3), s(p, q) ∈ S → q = p + 1 →
        ((p - (x + 1)).val ≤ k ↔ (q - (x + 1)).val ≤ k) := by
      intro p q hpq hpq_succ
      subst hpq_succ
      have hpx : p ≠ x := by
        rintro rfl
        exact hxS hpq
      have hpc : p ≠ c := by
        rintro rfl
        exact hcS hpq
      have hrank := (rank_succ_of_ne x p hpx).1
      have hne_k : (p - (x + 1)).val ≠ k := by
        intro heq
        apply hpc
        have h1 : p - (x + 1) = c - (x + 1) := by ext1; exact heq
        calc
          p = (p - (x + 1)) + (x + 1) := by abel
          _ = (c - (x + 1)) + (x + 1) := by rw [h1]
          _ = c := by abel
      rw [hrank]
      omega
    intro a b hab
    rw [fromEdgeSet_adj] at hab
    rcases hab with ⟨hsS, _⟩
    have hadj : (cycleGraph (n + 3)).Adj a b := by
      rw [← mem_edgeSet, ← mem_edgeFinset]
      exact hSE hsS
    rcases cycleGraph_adj_succ_or hadj with hba | hab'
    · exact step a b hsS hba
    · rw [Sym2.eq_swap] at hsS
      exact (step b a hsS hab').symm
  have hreach_cut : ∀ a b : Fin (n + 3),
      (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Reachable a b →
      ((a - (x + 1)).val ≤ k ↔ (b - (x + 1)).val ≤ k) := by
    intro a b hreach
    obtain ⟨w⟩ := hreach
    induction w with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (hadj_cut _ _ hadj).trans ih
  intro hreach
  have hiff := hreach_cut x (x + 1) hreach
  have hx1_rank : ((x + 1) - (x + 1)).val = 0 := by simp
  have hx_rank : (x - (x + 1)).val = n + 2 := by
    have : x - (x + 1) = -(1 : Fin (n + 3)) := by abel
    rw [this, fin_val_neg_one]
  rw [hx1_rank, hx_rank] at hiff
  omega

private lemma reachable_erase_succ {n : ℕ} (x : Fin (n + 3)) :
    (fromEdgeSet (((cycleGraph (n + 3)).edgeFinset.erase s(x, x + 1)) :
      Set (Sym2 (Fin (n + 3))))).Reachable x (x + 1) := by
  let S := (cycleGraph (n + 3)).edgeFinset.erase s(x, x + 1)
  let G := fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))
  have hwalk : ∀ m : ℕ, (hm : m ≤ n + 2) → G.Reachable (x + 1) (x + 1 + ⟨m, by omega⟩) := by
    intro m
    induction m with
    | zero =>
      intro _
      have heq : x + 1 + (⟨0, by omega⟩ : Fin (n + 3)) = x + 1 := by
        show x + 1 + (0 : Fin (n + 3)) = x + 1
        rw [add_zero]
      rw [heq]
    | succ m ih =>
      intro hm
      have hm' : m ≤ n + 2 := Nat.le_of_succ_le hm
      have hadj : G.Adj (x + 1 + ⟨m, by omega⟩) (x + 1 + ⟨m + 1, by omega⟩) := by
        rw [fromEdgeSet_adj]
        have hstep_eq : x + 1 + (⟨m + 1, by omega⟩ : Fin (n + 3)) =
            (x + 1 + ⟨m, by omega⟩) + 1 := by
          have hsucc : (⟨m + 1, by omega⟩ : Fin (n + 3)) = ⟨m, by omega⟩ + 1 := by
            ext1
            rw [Fin.val_add, fin_val_one, Fin.val_mk, Fin.val_mk, Nat.mod_eq_of_lt (by omega)]
          rw [hsucc]
          abel
        rw [hstep_eq]
        refine ⟨?_, ?_⟩
        · rw [mem_coe, mem_erase]
          refine ⟨?_, ?_⟩
          · rw [ne_eq, sym2_succ_eq_iff]
            intro h
            have h1m : (1 : Fin (n + 3)) + ⟨m, by omega⟩ = 0 := by
              calc
                (1 : Fin (n + 3)) + ⟨m, by omega⟩ = (x + 1 + ⟨m, by omega⟩) - x := by abel
                _ = x - x := by rw [h]
                _ = 0 := sub_self x
            have hval := congr_arg Fin.val h1m
            rw [Fin.val_add, fin_val_one, Fin.val_mk, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
            omega
          · rw [mem_edgeFinset, mem_edgeSet, cycleGraph_adj]
            right
            abel
        · intro h
          have : (1 : Fin (n + 3)) = 0 := by
            calc
              (1 : Fin (n + 3)) = ((x + 1 + ⟨m, by omega⟩) + 1) - (x + 1 + ⟨m, by omega⟩) := by abel
              _ = 0 := by rw [← h, sub_self]
          exact fin_three_add_one_ne_zero n this
      exact (ih hm').trans (SimpleGraph.Adj.reachable hadj)
  have hlast : x + 1 + (⟨n + 2, by omega⟩ : Fin (n + 3)) = x := by
    have hval : (⟨n + 2, by omega⟩ : Fin (n + 3)) = -(1 : Fin (n + 3)) := by
      ext1
      rw [Fin.val_mk, fin_val_neg_one]
    rw [hval]
    abel
  have hres := hwalk (n + 2) le_rfl
  rw [hlast] at hres
  exact hres.symm

private lemma good_cycleGraph_singleton {n : ℕ} {e : Sym2 (Fin (n + 3))}
    (heE : e ∈ (cycleGraph (n + 3)).edgeFinset) :
    OMA.S_mo_155630.good (cycleGraph (n + 3)).edgeFinset {e} =
      {(cycleGraph (n + 3)).edgeFinset.erase e} := by
  rcases edge_eq_succ heE with ⟨x, rfl⟩
  ext S
  simp only [OMA.S_mo_155630.good, mem_filter, mem_powerset, mem_singleton]
  constructor
  · rintro ⟨hSE, hdisj, u, v, huvB, hreach⟩
    have huv_eq : s(u, v) = s(x, x + 1) := by simpa using huvB
    have heS : s(x, x + 1) ∉ S := Finset.disjoint_left.mp hdisj (mem_singleton_self _)
    ext f
    constructor
    · intro hfS
      rw [mem_erase]
      refine ⟨?_, hSE hfS⟩
      intro hfe
      subst hfe
      exact heS hfS
    · intro hf
      rw [mem_erase] at hf
      rcases hf with ⟨hfe, hfE⟩
      by_contra hfS
      rcases edge_eq_succ hfE with ⟨c, rfl⟩
      have hcx : c ≠ x := by
        intro h
        apply hfe
        rw [h]
      have hreach_x : (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Reachable x (x + 1) := by
        rcases Sym2.eq_iff.mp huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hreach
        · exact hreach.symm
      exact not_reachable_of_missing_two S hSE x c hcx heS hfS hreach_x
  · intro hS
    subst hS
    refine ⟨erase_subset _ _, ?_, x, x + 1, rfl, reachable_erase_succ x⟩
    rw [Finset.disjoint_singleton_left]
    exact Finset.notMem_erase _ _

private lemma good_cycleGraph_ne_one {n : ℕ} {B : Finset (Sym2 (Fin (n + 3)))}
    (hB : B ⊆ (cycleGraph (n + 3)).edgeFinset) (hcard : B.card ≠ 1) :
    OMA.S_mo_155630.good (cycleGraph (n + 3)).edgeFinset B = ∅ := by
  ext S
  simp only [OMA.S_mo_155630.good, mem_filter, mem_powerset, Finset.notMem_empty, iff_false,
    not_and]
  intro hSE hdisj
  rintro ⟨u, v, huvB, hreach⟩
  have hcard_ne_zero : B.card ≠ 0 := by
    intro h0
    rw [Finset.card_eq_zero] at h0
    subst h0
    exact Finset.notMem_empty _ huvB
  obtain ⟨f, hfB, hfne⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) s(u, v)
  have huvE : s(u, v) ∈ (cycleGraph (n + 3)).edgeFinset := hB huvB
  have hfE : f ∈ (cycleGraph (n + 3)).edgeFinset := hB hfB
  rcases edge_eq_succ huvE with ⟨x, hxe⟩
  rcases edge_eq_succ hfE with ⟨c, hfc⟩
  have hcx : c ≠ x := by
    intro h
    apply hfne
    rw [hfc, hxe, h]
  have hxS : s(x, x + 1) ∉ S := by
    rw [← hxe]
    exact Finset.disjoint_left.mp hdisj huvB
  have hcS : s(c, c + 1) ∉ S := by
    rw [← hfc]
    exact Finset.disjoint_left.mp hdisj hfB
  have hreach_x : (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Reachable x (x + 1) := by
    rcases Sym2.eq_iff.mp hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hreach
    · exact hreach.symm
  exact not_reachable_of_missing_two S hSE x c hcx hxS hcS hreach_x

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_155630.main := by
  constructor
  · intro n G
    refine ⟨cycleGraph_twoConn n, fun B hB => ?_⟩
    rw [OMA.S_mo_155630.probability, cycleGraph_edgeFinset_card]
    by_cases hcard : B.card = 1
    · rw [if_pos hcard]
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
      have heE : e ∈ (cycleGraph (n + 3)).edgeFinset := hB (mem_singleton_self e)
      rw [good_cycleGraph_singleton heE]
      simp
    · rw [if_neg hcard, good_cycleGraph_ne_one hB hcard]
      simp
  · intro V E B W hBE hWE hBW ⟨u, v, huvB, hreach⟩
    classical
    rw [OMA.S_mo_155630.probability]
    let R := E \ (B ∪ W)
    have hinj : Set.InjOn (fun T => W ∪ T) (R.powerset : Set (Finset (Sym2 V))) := by
      intro T₁ hT₁ T₂ hT₂ heq
      rw [mem_coe, mem_powerset] at hT₁ hT₂
      dsimp only at heq
      have hd1 : Disjoint W T₁ := Finset.disjoint_right.mpr fun x hx => by
        have hxR := hT₁ hx
        simp [R] at hxR
        exact hxR.2.2
      have hd2 : Disjoint W T₂ := Finset.disjoint_right.mpr fun x hx => by
        have hxR := hT₂ hx
        simp [R] at hxR
        exact hxR.2.2
      calc
        T₁ = (W ∪ T₁) \ W := (Finset.union_sdiff_cancel_left hd1).symm
        _ = (W ∪ T₂) \ W := by rw [heq]
        _ = T₂ := Finset.union_sdiff_cancel_left hd2
    have hsub : Finset.image (fun T => W ∪ T) R.powerset ⊆ OMA.S_mo_155630.good E B := by
      intro S hS
      rw [mem_image] at hS
      rcases hS with ⟨T, hTR, rfl⟩
      rw [mem_powerset] at hTR
      simp only [OMA.S_mo_155630.good, mem_filter, mem_powerset]
      refine ⟨Finset.union_subset hWE (hTR.trans (Finset.sdiff_subset)), ?_, u, v, huvB, ?_⟩
      · rw [Finset.disjoint_union_right]
        refine ⟨hBW, Finset.disjoint_right.mpr fun x hx => ?_⟩
        have hxR := hTR hx
        simp [R] at hxR
        exact hxR.2.1
      · refine hreach.mono ?_
        intro a b hab
        rw [fromEdgeSet_adj] at hab ⊢
        exact ⟨Finset.mem_coe.mpr (Finset.mem_union_left T hab.1), hab.2⟩
    have hcard_le : (2 : ℕ) ^ R.card ≤ (OMA.S_mo_155630.good E B).card := by
      calc
        (2 : ℕ) ^ R.card = R.powerset.card := (Finset.card_powerset R).symm
        _ = (Finset.image (fun T => W ∪ T) R.powerset).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ (OMA.S_mo_155630.good E B).card := Finset.card_le_card hsub
    have hBW_sub : B ∪ W ⊆ E := Finset.union_subset hBE hWE
    have hBW_card : (B ∪ W).card = B.card + W.card := Finset.card_union_of_disjoint hBW
    have hle_E : B.card + W.card ≤ E.card := by
      rw [← hBW_card]
      exact Finset.card_le_card hBW_sub
    have hR_card : R.card = E.card - (B.card + W.card) := by
      dsimp [R]
      rw [Finset.card_sdiff_of_subset hBW_sub, hBW_card]
    have hreal : (2 : ℝ) ^ (E.card - (B.card + W.card)) ≤ ((OMA.S_mo_155630.good E B).card : ℝ) := by
      exact_mod_cast (hR_card ▸ hcard_le)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      (2 : ℝ) ^ E.card
        = (2 : ℝ) ^ (B.card + W.card + (E.card - (B.card + W.card))) := by
          congr 1; omega
      _ = (2 : ℝ) ^ (B.card + W.card) * (2 : ℝ) ^ (E.card - (B.card + W.card)) := by
          rw [pow_add]
      _ ≤ (2 : ℝ) ^ (B.card + W.card) * ((OMA.S_mo_155630.good E B).card : ℝ) := by
          gcongr
      _ = ((OMA.S_mo_155630.good E B).card : ℝ) * (2 : ℝ) ^ (B.card + W.card) := mul_comm _ _
