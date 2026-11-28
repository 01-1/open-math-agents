import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1

/-! Varnavides' affine-copy argument. Count incidences by translation, then
inject each dense copy into a progression and its two interval parameters.
The prior formalization is PR #37680. -/

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1.H2 := by
  classical
  intro k M p hp _inst hk hM hMp α A hα hA hAP
  have : Fact p.Prime := ⟨hp⟩
  let copies := (univ : Finset (ZMod p)) ×ˢ (univ.erase (0 : ZMod p))
  let pull (u : ZMod p × ZMod p) : Finset ℕ := (Icc 1 M).filter (fun i : ℕ => u.1 + (i : ZMod p) * u.2 ∈ A)
  let good := copies.filter fun u => α / 2 * M < ((pull u).card : ℝ)
  let P := univ.filter fun u : ZMod p × ZMod p => u.2 ≠ 0 ∧
    ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A
  have shift (c : ZMod p) : (∑ x : ZMod p, if x + c ∈ A then 1 else 0) = A.card := by
    rw [Fintype.sum_equiv (Equiv.addRight c) (fun x => if x + c ∈ A then 1 else 0)
      (fun x => if x ∈ A then 1 else 0) (fun _ => rfl), sum_boole]
    simp
  have mass : ∑ u ∈ copies, (pull u).card = (p - 1) * (M * A.card) := by
    simp only [copies, pull, card_filter, sum_product]
    rw [sum_comm]
    calc
      _ = ∑ _y ∈ (univ : Finset (ZMod p)).erase 0, M * A.card := by
        apply sum_congr rfl
        intro y _
        rw [sum_comm]
        simp [shift, Nat.card_Icc, smul_eq_mul]
      _ = _ := by simp [card_erase_of_mem, ZMod.card]
  have copyCard : copies.card = p * (p - 1) := by simp [copies, card_erase_of_mem, ZMod.card]
  have massReal := congrArg ((↑) : ℕ → ℝ) mass
  push_cast [Nat.cast_sub hp.one_lt.le] at massReal
  have bound u (hu : u ∈ copies) : ((pull u).card : ℝ) ≤
      α / 2 * M + if u ∈ good then (M : ℝ) else 0 := by
    by_cases h : u ∈ good
    · have hM' : (pull u).card ≤ M := by simpa [pull, Nat.card_Icc] using card_filter_le (Icc 1 M) (fun i : ℕ => u.1 + (i : ZMod p) * u.2 ∈ A)
      have hM'' : ((pull u).card : ℝ) ≤ M := by exact_mod_cast hM'
      simp only [if_pos h]
      exact hM''.trans (le_add_of_nonneg_left (by positivity))
    · have hb : ((pull u).card : ℝ) ≤ α / 2 * M := by simpa [good, hu] using h
      simpa [h] using hb
  have large := sum_le_sum bound
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr (filter_subset _ _), sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    massReal, copyCard] at large
  push_cast [Nat.cast_sub hp.one_lt.le] at large
  have hp' : 0 ≤ (p : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le)
  have hM' : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have goodLower : α / 2 * p * ((p : ℝ) - 1) ≤ good.card := by
    apply le_of_mul_le_mul_right _ hM'
    have h := mul_le_mul_of_nonneg_left hA (mul_nonneg hp' hM'.le)
    nlinarith only [large, h]
  have witness (u : {u // u ∈ good}) : ∃ a d : ℕ,
      a ∈ Icc 1 M ∧ d ∈ Icc 1 M ∧ ∀ i < k, a + i * d ∈ pull u.val := by
    obtain ⟨a, d, hd, hap⟩ := hAP _ (filter_subset _ _) (mem_filter.mp u.property).2
    have ha := (mem_filter.mp (hap 0 (by omega))).1
    have hnext := (mem_filter.mp (hap 1 (by omega))).1
    simp only [mem_Icc, zero_mul, one_mul, add_zero] at ha hnext
    exact ⟨a, d, mem_Icc.mpr ha, mem_Icc.mpr ⟨hd, by omega⟩, hap⟩
  choose a d ha hd hap using witness
  let encode (u : {u // u ∈ good}) :=
    ((u.val.1 + (a u : ZMod p) * u.val.2, (d u : ZMod p) * u.val.2), a u, d u)
  have nonzero (u : {u // u ∈ good}) : (d u : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (mem_Icc.mp (hd u)).1 ((mem_Icc.mp (hd u)).2.trans_lt hMp)
  have into (u : {u // u ∈ good}) : encode u ∈ P ×ˢ (Icc 1 M ×ˢ Icc 1 M) := by
    have hu : u.val ∈ copies := (mem_filter.mp u.property).1
    have hu0 := (mem_erase.mp (mem_product.mp hu).2).1
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, mul_ne_zero (nonzero u) hu0, ?_⟩,
      mem_product.mpr ⟨ha u, hd u⟩⟩
    intro i
    have hi := (mem_filter.mp (hap u i.val i.isLt)).2
    convert hi using 1
    simp only [encode, Nat.cast_add, Nat.cast_mul]
    ring
  have injective : Function.Injective encode := by
    intro u v h
    simp only [encode, Prod.mk.injEq] at h
    obtain ⟨⟨hx, hy⟩, hfirst, hdiff⟩ := h
    rw [← hdiff] at hy
    have hq := mul_left_cancel₀ (nonzero u) hy
    rw [hfirst, hq] at hx
    exact Subtype.ext (Prod.ext (add_right_cancel hx) hq)
  have hcard := card_le_card_of_injOn (s := (univ : Finset {u // u ∈ good}))
    (t := P ×ˢ (Icc 1 M ×ˢ Icc 1 M)) encode (fun u _ => into u) injective.injOn
  have hsize : good.card ≤ P.card * (M * M) := by
    simpa [card_product, Nat.card_Icc, Fintype.card_coe] using hcard
  have hsizeReal : (good.card : ℝ) ≤ (P.card : ℝ) * (M * M) := by exact_mod_cast hsize
  exact goodLower.trans (by nlinarith only [hsizeReal])
