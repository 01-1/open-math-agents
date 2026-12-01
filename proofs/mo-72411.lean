import OMAStatements.S_mo_72411
import Mathlib

private theorem ram {V : Type} [DecidableEq V] (G : SimpleGraph V) (r b : ℕ) (s : Finset V)
    (h : 2^(r+b) ≤ s.card) :
    (∃ t ⊆ s, t.card = r ∧ G.IsClique (t : Set V)) ∨
    (∃ t ⊆ s, t.card = b ∧ Gᶜ.IsClique (t : Set V)) := by
  classical
  induction r generalizing b s with
  | zero => exact Or.inl ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ r ihr =>
    induction b generalizing s with
    | zero => exact Or.inr ⟨∅, Finset.empty_subset _, rfl, by simp⟩
    | succ b ihb =>
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (pow_pos (by decide) _) h)
      let a := (s.erase x).filter (G.Adj x)
      let d := (s.erase x).filter (fun y => ¬G.Adj x y)
      have hsum : a.card + d.card = s.card - 1 := by
        dsimp [a,d]; rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hx]
      have hs : 2^(r+(b+1)) ≤ a.card ∨ 2^(r+1+b) ≤ d.card := by
        rw [show r+1+(b+1) = (r+(b+1))+1 by omega, pow_succ] at h
        rw [show r+1+b = r+(b+1) by omega]; omega
      have ha : a ⊆ s.erase x := Finset.filter_subset _ _
      have hd : d ⊆ s.erase x := Finset.filter_subset _ _
      rcases hs with hh | hh
      · rcases ihr (b+1) a hh with ⟨t, ht, hc, hcl⟩ | ⟨t, ht, hc, hcl⟩
        · left; refine ⟨insert x t, Finset.insert_subset hx (ht.trans (ha.trans (Finset.erase_subset _ _))), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem (fun hxt => Finset.notMem_erase x s (ha (ht hxt))), hc]
          · rw [Finset.coe_insert]; apply hcl.insert; intro y hy _; exact (Finset.mem_filter.mp (ht hy)).2
        · exact Or.inr ⟨t, ht.trans (ha.trans (Finset.erase_subset _ _)), hc, hcl⟩
      · rcases ihb d hh with ⟨t, ht, hc, hcl⟩ | ⟨t, ht, hc, hcl⟩
        · exact Or.inl ⟨t, ht.trans (hd.trans (Finset.erase_subset _ _)), hc, hcl⟩
        · right; refine ⟨insert x t, Finset.insert_subset hx (ht.trans (hd.trans (Finset.erase_subset _ _))), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem (fun hxt => Finset.notMem_erase x s (hd (ht hxt))), hc]
          · rw [Finset.coe_insert]; apply hcl.insert; intro y hy hne; exact ⟨hne, (Finset.mem_filter.mp (ht hy)).2⟩

open OMA.S_mo_72411 in
theorem OMA.solution : type_of% @OMA.S_mo_72411.main := by
  classical
  intro i j
  rw [tsum_eq_sum (s := Finset.range (2^(i+j+2))) (f := fun n => (count i j (n+1) : ℝ)) ?_]
  · apply Finset.sum_le_sum; intro n _; exact_mod_cast Finset.card_le_univ (Finset.univ.filter (fun G : SimpleGraph (Fin (n+1)) => G.cliqueNum = i ∧ Gᶜ.cliqueNum = j))
  · intro n hn
    have h : 2^(i+j+2) ≤ n := Nat.le_of_not_gt (fun hh => hn (Finset.mem_range.mpr hh))
    suffices count i j (n+1) = 0 by simp [this]
    unfold count; apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
    intro G hG
    obtain ⟨hi,hj⟩ := (Finset.mem_filter.mp hG).2
    have hh : 2^(i+1+(j+1)) ≤ (Finset.univ : Finset (Fin (n+1))).card := by simp only [Finset.card_univ, Fintype.card_fin]; rw [show i+1+(j+1) = i+j+2 by omega]; omega
    rcases ram G (i+1) (j+1) _ hh with ⟨t, _, hc, ht⟩ | ⟨t, _, hc, ht⟩
    · have := ht.card_le_cliqueNum; omega
    · have := ht.card_le_cliqueNum; omega
