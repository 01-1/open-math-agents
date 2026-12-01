import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R3

-- Step opg-caccetta-haggkvist-conjecture.R3.H1: hypothesis H1 of reduction opg-caccetta-haggkvist-conjecture.R3
-- Credit: @mfmiami

/-!
# Semicomplete Digraph Case of the Caccetta-Häggkvist Conjecture

Every loopless semicomplete digraph `G` on a finite nonempty vertex set `V` with minimum outdegree
`r ≥ 1` contains a directed cycle of length at most `⌈|V| / r⌉`:
- If `G` has a pair of opposite arcs, they form a `2`-cycle, and `r < |V|` gives `2 ≤ ⌈|V| / r⌉`.
- Otherwise `G` is a tournament, so arc counting gives `2 * r < |V|` (hence `3 ≤ ⌈|V| / r⌉`),
  every vertex has positive outdegree so a directed cycle exists, and a shortest directed cycle
  must have length `3` (any cycle of length `≥ 4` can be shortened using the arc between `c 0`
  and `c 2`).
-/

open OMA.S_opg_caccetta_haggkvist_conjecture

private lemma finRotate_val_eq {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    (finRotate k i).val = if i.val + 1 < k then i.val + 1 else 0 := by
  cases k with
  | zero => omega
  | succ m =>
    rw [finRotate_apply, Fin.val_add]
    have h1 : (1 : Fin (m + 1)).val = 1 := by
      change 1 % (m + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have heq : i.val + 1 = m + 1 := by omega
      rw [heq, Nat.mod_self]

private lemma two_le_ceil_of_lt {n r : ℕ} (hr : 1 ≤ r) (hlt : r < n) :
    2 ≤ ⌈(n : ℚ) / (r : ℚ)⌉₊ := by
  by_contra h
  have hle : ⌈(n : ℚ) / (r : ℚ)⌉₊ ≤ 1 := by omega
  have hq : (n : ℚ) / (r : ℚ) ≤ 1 := by
    have h1 := Nat.le_ceil ((n : ℚ) / (r : ℚ))
    have h2 : ((⌈(n : ℚ) / (r : ℚ)⌉₊ : ℕ) : ℚ) ≤ 1 := by exact_mod_cast hle
    exact h1.trans h2
  have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (show 0 < r by omega)
  have hnr : (n : ℚ) ≤ (r : ℚ) := by
    have := (div_le_iff₀ hrpos).mp hq
    linarith
  have hnr' : n ≤ r := by exact_mod_cast hnr
  omega

private lemma three_le_ceil_of_two_mul_lt {n r : ℕ} (hr : 1 ≤ r) (hlt : 2 * r < n) :
    3 ≤ ⌈(n : ℚ) / (r : ℚ)⌉₊ := by
  by_contra h
  have hle : ⌈(n : ℚ) / (r : ℚ)⌉₊ ≤ 2 := by omega
  have hq : (n : ℚ) / (r : ℚ) ≤ 2 := by
    have h1 := Nat.le_ceil ((n : ℚ) / (r : ℚ))
    have h2 : ((⌈(n : ℚ) / (r : ℚ)⌉₊ : ℕ) : ℚ) ≤ 2 := by exact_mod_cast hle
    exact h1.trans h2
  have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (show 0 < r by omega)
  have hnr : (n : ℚ) ≤ 2 * (r : ℚ) := (div_le_iff₀ hrpos).mp hq
  have hnr' : n ≤ 2 * r := by exact_mod_cast hnr
  omega

private lemma exists_cycle_of_pos_outdegree {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (hdeg : ∀ v, 1 ≤ outdegree G v) :
    ∃ k : ℕ, HasDirectedCycleOfLength G k := by
  classical
  have hnext : ∀ v : V, ∃ w : V, G.Adj v w := by
    intro v
    have hpos : 0 < (Finset.univ.filter (fun w => G.Adj v w)).card := by
      have := hdeg v
      unfold outdegree at this
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  choose nxt hnxt using hnext
  let v₀ : V := Classical.arbitrary V
  let walk : ℕ → V := fun t => nxt^[t] v₀
  have hwalk_step : ∀ t : ℕ, G.Adj (walk t) (walk (t + 1)) := by
    intro t
    change G.Adj (nxt^[t] v₀) (nxt^[t + 1] v₀)
    rw [Function.iterate_succ_apply']
    exact hnxt _
  have hrep : ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, walk a = walk (a + d) := by
    obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite walk
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨j - i, by omega, i, by simpa [Nat.add_sub_cancel' hlt.le] using hEq⟩
    · exact ⟨i - j, by omega, j, by simpa [Nat.add_sub_cancel' hgt.le] using hEq.symm⟩
  let d : ℕ := Nat.find hrep
  have hd_spec : 0 < d ∧ ∃ a : ℕ, walk a = walk (a + d) := Nat.find_spec hrep
  have hd_min : ∀ d' < d, ¬ (0 < d' ∧ ∃ a : ℕ, walk a = walk (a + d')) :=
    fun d' hd' => Nat.find_min hrep hd'
  obtain ⟨hd_pos, a, ha⟩ := hd_spec
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    rw [hd1] at ha
    have hadj := hwalk_step a
    rw [← ha] at hadj
    exact hloop _ hadj
  refine ⟨d, hd2, fun i => walk (a + i.val), ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · apply hd_min (j.val - i.val) (by omega)
      refine ⟨by omega, a + i.val, ?_⟩
      have hidx : a + i.val + (j.val - i.val) = a + j.val := by omega
      rw [hidx]
      exact hij
    · apply hd_min (i.val - j.val) (by omega)
      refine ⟨by omega, a + j.val, ?_⟩
      have hidx : a + j.val + (i.val - j.val) = a + i.val := by omega
      rw [hidx]
      exact hij.symm
  · intro i
    dsimp only
    have hrot := finRotate_val_eq hd2 i
    by_cases hlt : i.val + 1 < d
    · rw [if_pos hlt] at hrot
      rw [hrot, ← Nat.add_assoc]
      exact hwalk_step (a + i.val)
    · rw [if_neg hlt] at hrot
      rw [hrot, Nat.add_zero]
      have hlast : a + i.val + 1 = a + d := by omega
      rw [ha, ← hlast]
      exact hwalk_step (a + i.val)

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R3.H1 := by
  classical
  intro V _ _ G _ r hr hloop hdeg hsemi
  by_cases h2 : ∃ u v : V, G.Adj u v ∧ G.Adj v u
  · obtain ⟨u, v, huv, hvu⟩ := h2
    have huv_ne : u ≠ v := by
      rintro rfl
      exact hloop u huv
    have hlt : r < Fintype.card V := by
      let hv0 : V := Classical.arbitrary V
      have hsub : Finset.univ.filter (fun w => G.Adj hv0 w) ⊆ Finset.univ.erase hv0 := by
        intro w hw
        have hadj := (Finset.mem_filter.mp hw).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
        rintro rfl
        exact hloop hv0 hadj
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ hv0), Finset.card_univ] at hcard
      have hdeg0 := hdeg hv0
      unfold outdegree at hdeg0
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      omega
    refine ⟨2, two_le_ceil_of_lt hr hlt, le_refl 2, ![u, v], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i
      · simpa [finRotate_val_eq (le_refl 2)] using huv
      · simpa [finRotate_val_eq (le_refl 2)] using hvu
  · have htourn : ∀ u v : V, G.Adj u v → ¬ G.Adj v u := by
      intro u v huv hvu
      exact h2 ⟨u, v, huv, hvu⟩
    -- Arc counting: 2 * r < |V|
    have h2r_lt : 2 * r < Fintype.card V := by
      let E : Finset (V × V) := Finset.univ.filter (fun p => G.Adj p.1 p.2)
      let Erev : Finset (V × V) := E.image Prod.swap
      let Diag : Finset (V × V) := Finset.univ.image (fun v : V => (v, v))
      have hE_ge : Fintype.card V * r ≤ E.card := by
        have hsum : E.card = ∑ v : V, outdegree G v := by
          unfold outdegree E
          rw [Finset.card_filter, Fintype.sum_prod_type]
          congr 1
          ext v
          rw [Finset.card_filter]
        rw [hsum]
        calc
          Fintype.card V * r = ∑ _v : V, r := by simp
          _ ≤ ∑ v : V, outdegree G v := Finset.sum_le_sum (fun v _ => hdeg v)
      have hErev_card : Erev.card = E.card :=
        Finset.card_image_of_injective E Prod.swap_injective
      have hDiag_card : Diag.card = Fintype.card V := by
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_univ]
      have hdisj1 : Disjoint E Erev := by
        rw [Finset.disjoint_left]
        intro p hp hpr
        rcases Finset.mem_image.mp hpr with ⟨q, hq, hqp⟩
        have h1 : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
        have h2' : G.Adj q.1 q.2 := (Finset.mem_filter.mp hq).2
        have hp1 : p.1 = q.2 := (Prod.mk.inj hqp.symm).1
        have hp2 : p.2 = q.1 := (Prod.mk.inj hqp.symm).2
        rw [hp1, hp2] at h1
        exact htourn _ _ h2' h1
      have hdisj2 : Disjoint (E ∪ Erev) Diag := by
        rw [Finset.disjoint_left]
        intro p hp hpd
        rcases Finset.mem_image.mp hpd with ⟨v, _, rfl⟩
        rcases Finset.mem_union.mp hp with hpe | hpr
        · exact hloop v (Finset.mem_filter.mp hpe).2
        · rcases Finset.mem_image.mp hpr with ⟨q, hq, hqp⟩
          have hq1 : q.2 = v := (Prod.mk.inj hqp).1
          have hq2 : q.1 = v := (Prod.mk.inj hqp).2
          have hadj := (Finset.mem_filter.mp hq).2
          rw [hq1, hq2] at hadj
          exact hloop v hadj
      have hle_univ : ((E ∪ Erev) ∪ Diag).card ≤ (Finset.univ : Finset (V × V)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
          hErev_card, hDiag_card, Finset.card_univ, Fintype.card_prod] at hle_univ
      have hmul : Fintype.card V * (2 * r + 1) ≤ Fintype.card V * Fintype.card V := by
        nlinarith
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      have hle : 2 * r + 1 ≤ Fintype.card V := Nat.le_of_mul_le_mul_left hmul hpos
      omega
    have hex : ∃ k : ℕ, HasDirectedCycleOfLength G k :=
      exists_cycle_of_pos_outdegree G hloop (fun v => le_trans hr (hdeg v))
    let k : ℕ := Nat.find hex
    have hk : HasDirectedCycleOfLength G k := Nat.find_spec hex
    have hk_min : ∀ k' < k, ¬ HasDirectedCycleOfLength G k' :=
      fun k' hk' => Nat.find_min hex hk'
    have hk_le3 : k ≤ 3 := by
      by_contra hgt
      have hk4 : 4 ≤ k := by omega
      obtain ⟨hk2, c, hcinj, hcadj⟩ := hk
      let i0 : Fin k := ⟨0, by omega⟩
      let i1 : Fin k := ⟨1, by omega⟩
      let i2 : Fin k := ⟨2, by omega⟩
      have hne02 : c i0 ≠ c i2 := fun h => by
        have := hcinj h
        have hv := congrArg Fin.val this
        simp [i0, i2] at hv
      have h01 : G.Adj (c i0) (c i1) := by
        have h := hcadj i0
        have hrot : finRotate k i0 = i1 := by
          apply Fin.ext
          rw [finRotate_val_eq hk2]
          simp [i0, i1, show 1 < k by omega]
        rwa [hrot] at h
      have h12 : G.Adj (c i1) (c i2) := by
        have h := hcadj i1
        have hrot : finRotate k i1 = i2 := by
          apply Fin.ext
          rw [finRotate_val_eq hk2]
          simp [i1, i2, show 2 < k by omega]
        rwa [hrot] at h
      rcases hsemi (c i0) (c i2) hne02 with h02 | h20
      · -- Shorten cycle to length k - 1 by skipping c 1
        apply hk_min (k - 1) (by omega)
        have hkm2 : 2 ≤ k - 1 := by omega
        let c' : Fin (k - 1) → V := fun j =>
          if j.val = 0 then c i0 else c ⟨j.val + 1, by omega⟩
        refine ⟨hkm2, c', ?_, ?_⟩
        · intro a b hab
          dsimp only [c'] at hab
          split_ifs at hab with ha hb hb
          · exact Fin.ext (by omega)
          · have hfin := hcinj hab
            have hv := congrArg Fin.val hfin
            simp [i0] at hv
          · have hfin := hcinj hab
            have hv := congrArg Fin.val hfin
            simp [i0] at hv
          · have hfin := hcinj hab
            have hv := congrArg Fin.val hfin
            dsimp only at hv
            exact Fin.ext (by omega)
        · intro j
          have hrot := finRotate_val_eq hkm2 j
          by_cases hj0 : j.val = 0
          · have hrot1 : (finRotate (k - 1) j).val = 1 := by
              rw [hrot, hj0, if_pos (by omega)]
            have hcj : c' j = c i0 := by dsimp only [c']; rw [if_pos hj0]
            have hcn : c' (finRotate (k - 1) j) = c i2 := by
              dsimp only [c']
              rw [if_neg (by omega)]
              congr 1
              apply Fin.ext
              change (finRotate (k - 1) j).val + 1 = 2
              omega
            rw [hcj, hcn]
            exact h02
          · by_cases hlt : j.val + 1 < k - 1
            · rw [if_pos hlt] at hrot
              have hcj : c' j = c ⟨j.val + 1, by omega⟩ := by dsimp only [c']; rw [if_neg hj0]
              have hcn : c' (finRotate (k - 1) j) = c ⟨j.val + 2, by omega⟩ := by
                dsimp only [c']
                rw [if_neg (by omega)]
                congr 1
                apply Fin.ext
                change (finRotate (k - 1) j).val + 1 = j.val + 2
                omega
              rw [hcj, hcn]
              have hstep := hcadj ⟨j.val + 1, by omega⟩
              have hrotk : finRotate k ⟨j.val + 1, by omega⟩ = ⟨j.val + 2, by omega⟩ := by
                apply Fin.ext
                rw [finRotate_val_eq hk2]
                simp [show j.val + 1 + 1 < k by omega]
              rwa [hrotk] at hstep
            · rw [if_neg hlt] at hrot
              have hcj : c' j = c ⟨j.val + 1, by omega⟩ := by dsimp only [c']; rw [if_neg hj0]
              have hcn : c' (finRotate (k - 1) j) = c i0 := by dsimp only [c']; rw [if_pos hrot]
              rw [hcj, hcn]
              have hstep := hcadj ⟨j.val + 1, by omega⟩
              have hrotk : finRotate k ⟨j.val + 1, by omega⟩ = i0 := by
                apply Fin.ext
                rw [finRotate_val_eq hk2]
                have hnotlt : ¬ (j.val + 1 + 1 < k) := by omega
                rw [if_neg hnotlt]
              rwa [hrotk] at hstep
      · -- 3-cycle c 0 -> c 1 -> c 2 -> c 0 contradicts minimality of k
        apply hk_min 3 (by omega)
        refine ⟨by omega, ![c i0, c i1, c i2], ?_, ?_⟩
        · intro a b hab
          fin_cases a <;> fin_cases b
          all_goals
            first
            | rfl
            | (exfalso; have hv := congrArg Fin.val (hcinj hab); simp [i0, i1, i2] at hv)
        · intro a
          fin_cases a
          · change G.Adj (![c i0, c i1, c i2] 0) (![c i0, c i1, c i2] (finRotate 3 0))
            rw [show finRotate 3 0 = 1 by decide]; exact h01
          · change G.Adj (![c i0, c i1, c i2] 1) (![c i0, c i1, c i2] (finRotate 3 1))
            rw [show finRotate 3 1 = 2 by decide]; exact h12
          · change G.Adj (![c i0, c i1, c i2] 2) (![c i0, c i1, c i2] (finRotate 3 2))
            rw [show finRotate 3 2 = 0 by decide]; exact h20
    exact ⟨k, le_trans hk_le3 (three_le_ceil_of_two_mul_lt hr h2r_lt), hk⟩
