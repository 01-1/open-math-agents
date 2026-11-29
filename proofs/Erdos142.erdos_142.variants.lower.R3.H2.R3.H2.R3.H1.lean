import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R3
import Mathlib

-- Credit: @DPS0340

namespace Erdos142ZModCover

private lemma sum_shift_card {p : ℕ} [hp : Fact p.Prime] (E R : Finset (ZMod p)) :
    ∑ t : ZMod p, (R.filter (fun x => x - t ∈ E)).card = R.card * E.card := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    ∑ x ∈ R, ∑ t : ZMod p, (if x - t ∈ E then 1 else 0)
        = ∑ x ∈ R, (Finset.univ.filter (fun t : ZMod p => x - t ∈ E)).card := by
          refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
    _ = ∑ _x ∈ R, E.card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          refine (Finset.card_bij (fun e _ => x - e) ?_ ?_ ?_).symm
          · intro e he
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [sub_sub_cancel] using he
          · intro e₁ _ e₂ _ hEq
            exact sub_right_injective hEq
          · intro t ht
            exact ⟨x - t, (Finset.mem_filter.mp ht).2, sub_sub_cancel x t⟩
    _ = R.card * E.card := by simp

private lemma exists_good_shift {p : ℕ} [hp : Fact p.Prime] (E R : Finset (ZMod p)) :
    ∃ t : ZMod p, R.card * E.card ≤ p * (R.filter (fun x => x - t ∈ E)).card := by
  classical
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  by_contra hno
  simp only [not_exists, not_le] at hno
  have hsum := sum_shift_card E R
  have hlt : p * (R.card * E.card) < ∑ _t : ZMod p, R.card * E.card := by
    calc
      p * (R.card * E.card)
          = p * ∑ t : ZMod p, (R.filter (fun x => x - t ∈ E)).card := by rw [hsum]
      _ = ∑ t : ZMod p, p * (R.filter (fun x => x - t ∈ E)).card := Finset.mul_sum _ _ _
      _ < ∑ _t : ZMod p, R.card * E.card :=
            Finset.sum_lt_sum (fun t _ => (hno t).le) ⟨0, Finset.mem_univ _, hno 0⟩
  have hconst : ∑ _t : ZMod p, R.card * E.card = p * (R.card * E.card) := by
    simp [ZMod.card]
  omega

private lemma greedy_peel {p : ℕ} [hp : Fact p.Prime] (E : Finset (ZMod p)) :
    ∀ q : ℕ, ∃ (R : Finset (ZMod p)) (t : Fin q → ZMod p),
      (∀ x : ZMod p, x ∉ R → ∃ i : Fin q, x - t i ∈ E) ∧
      (R.card : ℝ) ≤ (p : ℝ) * (1 - (E.card : ℝ) / (p : ℝ)) ^ q
  | 0 => by
      haveI : NeZero p := ⟨hp.out.ne_zero⟩
      refine ⟨Finset.univ, Fin.elim0, fun x hx => absurd (Finset.mem_univ x) hx, ?_⟩
      simp [ZMod.card]
  | q + 1 => by
      classical
      haveI : NeZero p := ⟨hp.out.ne_zero⟩
      obtain ⟨R, t, hcov, hbound⟩ := greedy_peel E q
      obtain ⟨t₀, ht₀⟩ := exists_good_shift E R
      let A := R.filter (fun x => x - t₀ ∈ E)
      have hAR : A ⊆ R := Finset.filter_subset _ _
      refine ⟨R \ A, Fin.snoc t t₀, ?_, ?_⟩
      · intro x hx
        by_cases hxR : x ∈ R
        · have hxA : x ∈ A := by
            by_contra hna
            exact hx (Finset.mem_sdiff.mpr ⟨hxR, hna⟩)
          refine ⟨Fin.last q, ?_⟩
          simpa [Fin.snoc_last] using (Finset.mem_filter.mp hxA).2
        · obtain ⟨i, hi⟩ := hcov x hxR
          refine ⟨i.castSucc, ?_⟩
          simpa [Fin.snoc_castSucc] using hi
      · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
        have hE_le : (E.card : ℝ) ≤ (p : ℝ) := by
          have : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
          rw [ZMod.card] at this
          exact_mod_cast this
        have hfac : 0 ≤ 1 - (E.card : ℝ) / (p : ℝ) := by
          have : (E.card : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr hE_le
          linarith
        have hsdiff : ((R \ A).card : ℝ) = (R.card : ℝ) - (A.card : ℝ) := by
          have h1 : (R \ A).card = R.card - A.card := Finset.card_sdiff_of_subset hAR
          have hle : A.card ≤ R.card := Finset.card_le_card hAR
          rw [h1, Nat.cast_sub hle]
        have htR : (R.card : ℝ) * (E.card : ℝ) ≤ (p : ℝ) * (A.card : ℝ) := by exact_mod_cast ht₀
        have hstep : ((R \ A).card : ℝ) ≤ (R.card : ℝ) * (1 - (E.card : ℝ) / (p : ℝ)) := by
          rw [hsdiff]
          have hdiv : (R.card : ℝ) * ((E.card : ℝ) / (p : ℝ)) ≤ (A.card : ℝ) := by
            rw [← mul_div_assoc, div_le_iff₀ hp_pos]
            linarith
          linarith
        calc
          ((R \ A).card : ℝ) ≤ (R.card : ℝ) * (1 - (E.card : ℝ) / (p : ℝ)) := hstep
          _ ≤ ((p : ℝ) * (1 - (E.card : ℝ) / (p : ℝ)) ^ q) * (1 - (E.card : ℝ) / (p : ℝ)) :=
                mul_le_mul_of_nonneg_right hbound hfac
          _ = (p : ℝ) * (1 - (E.card : ℝ) / (p : ℝ)) ^ (q + 1) := by rw [pow_succ]; ring

end Erdos142ZModCover

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R3.H1 := by
  intro p hp E hEne
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let q : ℕ := Nat.ceil (((p : ℝ) / (E.card : ℝ)) * Real.log ((p : ℝ) + 1))
  obtain ⟨R, t, hcov, hbound⟩ := Erdos142ZModCover.greedy_peel E q
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hEne
  have hE_le : (E.card : ℝ) ≤ (p : ℝ) := by
    have : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
    rw [ZMod.card] at this
    exact_mod_cast this
  let α : ℝ := (E.card : ℝ) / (p : ℝ)
  have hα_pos : 0 < α := div_pos hE_pos hp_pos
  have hα_le1 : α ≤ 1 := (div_le_one hp_pos).mpr hE_le
  have hR0 : R = ∅ := by
    by_contra hne
    have hRpos : (1 : ℝ) ≤ (R.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hqge : ((p : ℝ) / (E.card : ℝ)) * Real.log ((p : ℝ) + 1) ≤ (q : ℝ) := Nat.le_ceil _
    have hqα : Real.log ((p : ℝ) + 1) ≤ (q : ℝ) * α := by
      have hm := mul_le_mul_of_nonneg_right hqge hα_pos.le
      have hcan : ((p : ℝ) / (E.card : ℝ) * Real.log ((p : ℝ) + 1)) * α = Real.log ((p : ℝ) + 1) := by
        dsimp [α]
        field_simp [hE_pos.ne', hp_pos.ne']
      linarith
    have hexp_le : Real.exp (-(q : ℝ) * α) ≤ ((p : ℝ) + 1)⁻¹ := by
      have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
      rw [← Real.exp_log hp1, inv_eq_one_div, one_div, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    have h1sub : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
    have hpow_le : (1 - α) ^ q ≤ Real.exp (-(q : ℝ) * α) := by
      calc
        (1 - α) ^ q ≤ (Real.exp (-α)) ^ q := pow_le_pow_left₀ (by linarith) h1sub q
        _ = Real.exp ((q : ℝ) * (-α)) := (Real.exp_nat_mul (-α) q).symm
        _ = Real.exp (-(q : ℝ) * α) := by ring_nf
    have hRlt : (R.card : ℝ) < 1 := by
      calc
        (R.card : ℝ) ≤ (p : ℝ) * (1 - α) ^ q := hbound
        _ ≤ (p : ℝ) * ((p : ℝ) + 1)⁻¹ :=
              mul_le_mul_of_nonneg_left (hpow_le.trans hexp_le) hp_pos.le
        _ < 1 := by
              rw [← div_eq_mul_inv, div_lt_one (by positivity)]
              linarith
    linarith
  refine ⟨q, t, le_rfl, fun x => hcov x (by simp [hR0])⟩
