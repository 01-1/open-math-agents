import OMAStatements.S_mo_235610

namespace OMA.X_mo_235610

open Finset OMA.S_mo_235610

def aw {d : ℕ} (v w : Fin d → Fin 3) : ℕ := (univ.filter fun i => v i ≠ 1 ∧ w i = v i).card
def bw {d : ℕ} (v w : Fin d → Fin 3) : ℕ :=
  (univ.filter fun i => v i ≠ 1 ∧ w i ≠ 1 ∧ w i ≠ v i).card
def cw {d : ℕ} (v w : Fin d → Fin 3) : ℕ := (univ.filter fun i => v i = 1 ∧ w i ≠ 1).card

def cnt {d : ℕ} (v : Fin d → Fin 3) (a b c : ℕ) : ℕ :=
  (univ.filter fun w : Fin d → Fin 3 => aw v w = a ∧ bw v w = b ∧ cw v w = c).card

theorem pascal3 (s a b : ℕ) : (s + 1).choose a * (s + 1 - a).choose b =
    (if 1 ≤ a then s.choose (a - 1) * (s - (a - 1)).choose b else 0) +
    (if 1 ≤ b then s.choose a * (s - a).choose (b - 1) else 0) + s.choose a * (s - a).choose b := by
  rcases a with _ | a
  · rcases b with _ | b
    · simp
    · simp [Nat.choose_succ_succ', add_comm]
  · rw [Nat.choose_succ_succ', show s + 1 - (a + 1) = s - a by omega]
    simp only [le_add_iff_nonneg_left, zero_le, if_true, Nat.add_sub_cancel]
    by_cases hs : s < a + 1
    · rw [Nat.choose_eq_zero_of_lt hs]
      split_ifs <;> simp
    · obtain ⟨t, ht⟩ : ∃ t, s - a = t + 1 := ⟨s - a - 1, by omega⟩
      rw [ht, show s - (a + 1) = t by omega]
      rcases b with _ | b
      · simp
      · simp [Nat.choose_succ_succ']; ring

theorem pascal2 (m c : ℕ) : (m + 1).choose c * 2 ^ c =
    m.choose c * 2 ^ c + 2 * (if 1 ≤ c then m.choose (c - 1) * 2 ^ (c - 1) else 0) := by
  rcases c with _ | c
  · simp
  · simp [Nat.choose_succ_succ', pow_succ]; ring

theorem split_card {d : ℕ} (P : (Fin (d + 1) → Fin 3) → Prop) [DecidablePred P] :
    (univ.filter P).card = ∑ y : Fin 3, (univ.filter fun w' : Fin d → Fin 3 => P (Fin.cons y w')).card := by
  rw [card_filter, ← (Fin.consEquiv (fun _ => Fin 3)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [card_filter]
  rfl

theorem aw_cons {d : ℕ} (x y : Fin 3) (v w : Fin d → Fin 3) :
    aw (Fin.cons x v : Fin (d + 1) → Fin 3) (Fin.cons y w) =
      (if x ≠ 1 ∧ y = x then 1 else 0) + aw v w := by
  unfold aw; rw [Fin.card_filter_univ_succ']; simp [Fin.cons_succ]

theorem bw_cons {d : ℕ} (x y : Fin 3) (v w : Fin d → Fin 3) :
    bw (Fin.cons x v : Fin (d + 1) → Fin 3) (Fin.cons y w) =
      (if x ≠ 1 ∧ y ≠ 1 ∧ y ≠ x then 1 else 0) + bw v w := by
  unfold bw; rw [Fin.card_filter_univ_succ']; simp [Fin.cons_succ]

theorem cw_cons {d : ℕ} (x y : Fin 3) (v w : Fin d → Fin 3) :
    cw (Fin.cons x v : Fin (d + 1) → Fin 3) (Fin.cons y w) =
      (if x = 1 ∧ y ≠ 1 then 1 else 0) + cw v w := by
  unfold cw; rw [Fin.card_filter_univ_succ']; simp [Fin.cons_succ]

theorem nz_cons {d : ℕ} (x : Fin 3) (v : Fin d → Fin 3) :
    (nz (Fin.cons x v : Fin (d + 1) → Fin 3)).card = (if x ≠ 1 then 1 else 0) + (nz v).card := by
  unfold nz; rw [Fin.card_filter_univ_succ']; simp [Fin.cons_succ]

theorem nz_le {d : ℕ} (v : Fin d → Fin 3) : (nz v).card ≤ d := by
  unfold nz; exact (card_filter_le _ _).trans (by simp)

theorem shift {d : ℕ} (v : Fin d → Fin 3) (a b c ea eb ec : ℕ) :
    (univ.filter fun w : Fin d → Fin 3 => ea + aw v w = a ∧ eb + bw v w = b ∧ ec + cw v w = c).card =
      if ea ≤ a ∧ eb ≤ b ∧ ec ≤ c then cnt v (a - ea) (b - eb) (c - ec) else 0 := by
  split_ifs with h
  · unfold cnt; congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; omega
  · rw [card_eq_zero, filter_eq_empty_iff]; intro w _; omega

theorem cnt_formula : ∀ (d : ℕ) (v : Fin d → Fin 3) (a b c : ℕ), cnt v a b c =
    (nz v).card.choose a * ((nz v).card - a).choose b * (d - (nz v).card).choose c * 2 ^ c := by
  intro d
  induction d with
  | zero =>
    intro v a b c
    have hn : nz v = ∅ := by unfold nz; ext i; exact i.elim0
    rw [hn]
    unfold cnt aw bw cw
    simp only [Finset.univ_eq_empty, filter_empty, card_empty]
    rw [Finset.univ_unique, filter_singleton]
    rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;> simp
  | succ d ih =>
    intro v a b c
    obtain ⟨x, v', rfl⟩ : ∃ x v', v = Fin.cons x v' := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    unfold cnt
    rw [split_card]
    simp only [aw_cons, bw_cons, cw_cons, nz_cons, Fin.sum_univ_three]
    have hle := nz_le v'
    fin_cases x <;> simp only [shift, ih] <;> simp
    · rw [show d + 1 - (1 + #(nz v')) = d - #(nz v') by omega, add_comm 1, pascal3]
      split_ifs <;> ring
    · rw [show d + 1 - #(nz v') = (d - #(nz v')) + 1 by omega]
      have := congrArg (fun z => (#(nz v')).choose a * (#(nz v') - a).choose b * z)
        (pascal2 (d - #(nz v')) c)
      split_ifs at this ⊢ <;> linarith [this]
    · rw [show d + 1 - (1 + #(nz v')) = d - #(nz v') by omega, add_comm 1, pascal3]
      split_ifs <;> ring

theorem supp_eq {d : ℕ} (v w : Fin d → Fin 3) : (nz w).card = aw v w + bw v w + cw v w := by
  unfold nz aw bw cw
  simp only [card_filter, ← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  generalize v i = x; generalize w i = y
  revert x y; decide

theorem ip_eq {d : ℕ} (v w : Fin d → Fin 3) :
    (∑ i, signed (v i) * signed (w i)) = (aw v w : ℤ) - bw v w := by
  unfold aw bw
  simp only [card_filter]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  generalize v i = x; generalize w i = y
  revert x y; decide

end OMA.X_mo_235610

open Finset OMA.S_mo_235610 OMA.X_mo_235610 in
theorem OMA.solution : type_of% @OMA.S_mo_235610.main := by
  intro d s k v hs
  unfold OMA.S_mo_235610.M
  rw [card_eq_sum_card_fiberwise (f := fun w => (aw v w, bw v w))
    (t := range (s + 1) ×ˢ range (s + 1))]
  · rw [sum_product]
    refine sum_congr rfl (fun a ha => ?_)
    rw [mem_range] at ha
    rw [← sum_subset (range_subset_range.2 (by omega : s - a + 1 ≤ s + 1))]
    · refine sum_congr rfl (fun b hb => ?_)
      rw [mem_range] at hb
      rw [filter_filter]
      have : (univ.filter fun w : Fin d → Fin 3 =>
          ((nz w).card = s ∧ (∑ i, OMA.S_mo_235610.signed (v i) * OMA.S_mo_235610.signed (w i)).natAbs = k) ∧
            (aw v w, bw v w) = (a, b)) =
          if ((a : ℤ) - b).natAbs = k then
            univ.filter fun w => aw v w = a ∧ bw v w = b ∧ cw v w = s - a - b
          else ∅ := by
        split_ifs with hk
        · ext w
          simp only [mem_filter, mem_univ, true_and, supp_eq v w, ip_eq, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨h1, _⟩, h3, h4⟩; omega
          · rintro ⟨h1, h2, h3⟩; subst h1; subst h2; exact ⟨⟨by omega, hk⟩, rfl, rfl⟩
        · ext w
          simp only [mem_filter, mem_univ, true_and, supp_eq v w, ip_eq, Prod.mk.injEq,
            Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, h2⟩, h3, h4⟩
          rw [h3, h4] at h2; exact hk h2
      rw [this]
      split_ifs
      · exact (cnt_formula d v a b (s - a - b)).trans (by rw [hs])
      · simp
    · intro b hb hb'
      rw [mem_range] at hb hb'
      rw [card_eq_zero, filter_eq_empty_iff]
      intro w hw h3
      rw [mem_filter] at hw
      have h1 := hw.2.1
      simp only [Prod.mk.injEq] at h3
      rw [supp_eq v w] at h1
      omega
  · intro w hw
    rw [Finset.mem_coe, mem_filter] at hw
    have hw' := hw.2.1
    rw [supp_eq v w] at hw'
    simp only [Finset.mem_coe, mem_product, mem_range]
    omega
