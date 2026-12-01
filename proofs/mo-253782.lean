import OMAStatements.S_mo_253782

/-!
# Proof of mo-253782
-/

namespace OMA.S_mo_253782

section Helper

noncomputable section

private def toFinsupp (n : Fin 4 → ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm n

@[simp]
private lemma toFinsupp_apply (n : Fin 4 → ℕ) (i : Fin 4) : toFinsupp n i = n i := rfl

private lemma box_filter_card (n : Fin 4 → ℕ) (i : Fin 4) :
    (Finset.univ.filter fun p : Fin (n 0 + n 1 + n 2 + n 3) => box n p.1 = i).card = n i := by
  have hsum : ∀ k a : ℕ, a + k ≤ n 0 + n 1 + n 2 + n 3 →
      (Finset.univ.filter fun p : Fin (n 0 + n 1 + n 2 + n 3) => a ≤ p.1 ∧ p.1 < a + k).card = k := by
    intro k a hak
    have heq : (Finset.univ.filter fun p : Fin (n 0 + n 1 + n 2 + n 3) => a ≤ p.1 ∧ p.1 < a + k) =
        (Finset.Ico a (a + k)).attachFin (fun m hm => lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hak) := by
      ext ⟨p, hp⟩
      simp [Finset.mem_Ico]
    rw [heq, Finset.card_attachFin, Nat.card_Ico, Nat.add_sub_cancel_left]
  rcases i with ⟨i, hi⟩
  interval_cases i
  · rw [Finset.filter_congr (show ∀ p ∈ (Finset.univ : Finset (Fin (n 0 + n 1 + n 2 + n 3))),
        (box n p.1 = ⟨0, hi⟩ ↔ 0 ≤ p.1 ∧ p.1 < 0 + n 0) by
      intro p _; simp only [box, Nat.zero_le, zero_add, true_and]; split_ifs <;> simp_all)]
    exact hsum (n 0) 0 (by omega)
  · rw [Finset.filter_congr (show ∀ p ∈ (Finset.univ : Finset (Fin (n 0 + n 1 + n 2 + n 3))),
        (box n p.1 = ⟨1, hi⟩ ↔ n 0 ≤ p.1 ∧ p.1 < n 0 + n 1) by
      intro p _; simp only [box]; split_ifs <;> simp_all)]
    exact hsum (n 1) (n 0) (by omega)
  · rw [Finset.filter_congr (show ∀ p ∈ (Finset.univ : Finset (Fin (n 0 + n 1 + n 2 + n 3))),
        (box n p.1 = ⟨2, hi⟩ ↔ n 0 + n 1 ≤ p.1 ∧ p.1 < n 0 + n 1 + n 2) by
      intro p _; simp only [box]; split_ifs <;> simp_all <;> omega)]
    exact hsum (n 2) (n 0 + n 1) (by omega)
  · rw [Finset.filter_congr (show ∀ p ∈ (Finset.univ : Finset (Fin (n 0 + n 1 + n 2 + n 3))),
        (box n p.1 = ⟨3, hi⟩ ↔ n 0 + n 1 + n 2 ≤ p.1 ∧ p.1 < n 0 + n 1 + n 2 + n 3) by
      intro p _; simp only [box]; split_ifs <;> simp_all <;> omega)]
    exact hsum (n 3) (n 0 + n 1 + n 2) (by omega)

private lemma B_eq_multinomial (n : Fin 4 → ℕ) :
    (B n : ℚ) =
      ∑ m : Fin 4 → Fin (n 0 + n 1 + n 2 + n 3 + 1),
        (if ∀ i, (m i).1 ≤ n i then
          (∏ i : Fin 4, ((n i).choose (m i).1 : ℚ) * (-2 : ℚ) ^ (n i - (m i).1)) *
            (Nat.multinomial Finset.univ (fun i => (m i).1) : ℚ)
        else 0) := by
  let S : MvPolynomial (Fin 4) ℤ := ∑ j : Fin 4, MvPolynomial.X j
  let L : Fin 4 → MvPolynomial (Fin 4) ℤ := fun i => S + MvPolynomial.C (-2 : ℤ) * MvPolynomial.X i
  have hL : ∀ i : Fin 4, L i = ∑ j : Fin 4, (if j = i then (-1 : ℤ) else 1) • MvPolynomial.X j := by
    intro i
    simp only [L, S]
    fin_cases i <;> simp [Fin.sum_univ_four] <;> ring
  have hprod1 : (∏ i : Fin 4, L i ^ n i) =
      ∏ p : Fin (n 0 + n 1 + n 2 + n 3), L (box n p.1) := by
    have hfib := Finset.prod_fiberwise (Finset.univ : Finset (Fin (n 0 + n 1 + n 2 + n 3)))
      (fun p => box n p.1) (fun p => L (box n p.1))
    rw [← hfib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hconst : ∏ p ∈ Finset.univ.filter (fun p : Fin (n 0 + n 1 + n 2 + n 3) => box n p.1 = i),
        L (box n p.1) =
        ∏ _p ∈ Finset.univ.filter (fun p : Fin (n 0 + n 1 + n 2 + n 3) => box n p.1 = i), L i :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hconst, Finset.prod_const, box_filter_card]
  have hcoeff1 : (B n : ℤ) = MvPolynomial.coeff (toFinsupp n) (∏ i : Fin 4, L i ^ n i) := by
    rw [hprod1]
    have hexp : (∏ p : Fin (n 0 + n 1 + n 2 + n 3), L (box n p.1)) =
        ∑ w : Fin (n 0 + n 1 + n 2 + n 3) → Fin 4,
          MvPolynomial.C (∏ p, (if w p = box n p.1 then (-1 : ℤ) else 1)) *
            MvPolynomial.monomial (∑ p, Finsupp.single (w p) 1) 1 := by
      simp_rw [hL]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp_rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [Finset.prod_mul_distrib]
      have hmon : (∏ p : Fin (n 0 + n 1 + n 2 + n 3), MvPolynomial.X (w p) : MvPolynomial (Fin 4) ℤ) =
          MvPolynomial.monomial (∑ p, Finsupp.single (w p) 1) 1 := by
        simp [MvPolynomial.X, MvPolynomial.monomial_sum_one]
      rw [hmon, map_prod]
    rw [hexp, MvPolynomial.coeff_sum]
    simp only [B]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [MvPolynomial.C_mul', MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    have hcond : (∑ p : Fin (n 0 + n 1 + n 2 + n 3), Finsupp.single (w p) 1 = toFinsupp n) ↔
        ∀ t, (Finset.univ.filter fun p => w p = t).card = n t := by
      rw [DFunLike.ext_iff]
      refine forall_congr' fun t => ?_
      simp [Finsupp.single_apply, Finset.sum_boole]
    have hsign : (∏ p : Fin (n 0 + n 1 + n 2 + n 3), if w p = box n p.1 then (-1 : ℤ) else 1) =
        (-1) ^ (Finset.univ.filter fun p => w p = box n p.1).card := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
    split_ifs with h1 h2 h2
    · rw [hsign, mul_one]
    · exact absurd (hcond.mpr h1) h2
    · exact absurd (hcond.mp h2) h1
    · ring
  let D := n 0 + n 1 + n 2 + n 3 + 1
  have hni_le : ∀ i : Fin 4, n i < D := fun i => by fin_cases i <;> simp [D] <;> omega
  have hcoeff2 : MvPolynomial.coeff (toFinsupp n) (∏ i : Fin 4, L i ^ n i) =
      ∑ m : Fin 4 → Fin D,
        (if ∀ i, (m i).1 ≤ n i then
          (∏ i : Fin 4, ((n i).choose (m i).1 : ℤ) * (-2 : ℤ) ^ (n i - (m i).1)) *
            (Nat.multinomial Finset.univ (fun i => (m i).1) : ℤ)
        else 0) := by
    have hpow : ∀ i : Fin 4, L i ^ n i =
        ∑ m : Fin D,
          if m.1 ≤ n i then
            MvPolynomial.C (((n i).choose m.1 : ℤ) * (-2 : ℤ) ^ (n i - m.1)) *
              (S ^ m.1 * MvPolynomial.X i ^ (n i - m.1))
          else 0 := by
      intro i
      rw [Fin.sum_univ_eq_sum_range (fun m =>
        if m ≤ n i then
          MvPolynomial.C (((n i).choose m : ℤ) * (-2 : ℤ) ^ (n i - m)) *
            (S ^ m * MvPolynomial.X i ^ (n i - m))
        else 0) D]
      have hsub : Finset.range (n i + 1) ⊆ Finset.range D := by
        intro x hx; rw [Finset.mem_range] at hx ⊢; exact lt_of_lt_of_le hx (hni_le i)
      rw [← Finset.sum_subset hsub]
      · simp only [L]
        rw [add_pow]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hle : m ≤ n i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [if_pos hle, mul_pow, ← map_pow MvPolynomial.C, map_mul, map_pow]
        simp only [map_natCast, eq_intCast]
        ring
      · intro m _ hnot
        rw [if_neg]
        intro hle
        exact hnot (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hle))
    simp_rw [hpow]
    rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hmle : ∀ i, (m i).1 ≤ n i
    · rw [if_pos hmle]
      have hprod_term : (∏ i : Fin 4, if (m i).1 ≤ n i then
            MvPolynomial.C (((n i).choose (m i).1 : ℤ) * (-2 : ℤ) ^ (n i - (m i).1)) *
              (S ^ (m i).1 * MvPolynomial.X i ^ (n i - (m i).1)) else 0) =
          MvPolynomial.C (∏ i : Fin 4, ((n i).choose (m i).1 : ℤ) * (-2 : ℤ) ^ (n i - (m i).1)) *
            (S ^ (∑ i : Fin 4, (m i).1) * ∏ i : Fin 4, MvPolynomial.X i ^ (n i - (m i).1)) := by
        have h1 : ∏ i : Fin 4, (if (m i).1 ≤ n i then
            MvPolynomial.C (((n i).choose (m i).1 : ℤ) * (-2 : ℤ) ^ (n i - (m i).1)) *
              (S ^ (m i).1 * MvPolynomial.X i ^ (n i - (m i).1)) else 0) =
            ∏ i : Fin 4, (MvPolynomial.C (((n i).choose (m i).1 : ℤ) * (-2 : ℤ) ^ (n i - (m i).1)) *
              (S ^ (m i).1 * MvPolynomial.X i ^ (n i - (m i).1))) :=
          Finset.prod_congr rfl fun i _ => if_pos (hmle i)
        rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
      rw [hprod_term, MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul]
      congr 1
      have hS : S ^ (∑ i : Fin 4, (m i).1) =
          ∑ k ∈ (Finset.univ : Finset (Fin 4)).piAntidiag (∑ i : Fin 4, (m i).1),
            MvPolynomial.C (Nat.multinomial Finset.univ k : ℤ) * ∏ i : Fin 4, MvPolynomial.X i ^ k i := by
        simp only [S]
        rw [Finset.sum_pow_eq_sum_piAntidiag]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp
      rw [hS, Finset.sum_mul, MvPolynomial.coeff_sum]
      have hmem : (fun i => (m i).1) ∈ (Finset.univ : Finset (Fin 4)).piAntidiag (∑ i : Fin 4, (m i).1) := by
        rw [Finset.mem_piAntidiag]
        exact ⟨rfl, fun i _ => Finset.mem_univ i⟩
      rw [Finset.sum_eq_single (fun i => (m i).1)]
      · rw [mul_assoc, MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul]
        have hXprod : (∏ i : Fin 4, MvPolynomial.X i ^ (m i).1) *
            (∏ i : Fin 4, MvPolynomial.X i ^ (n i - (m i).1)) =
            MvPolynomial.monomial (toFinsupp n) (1 : ℤ) := by
          rw [← Finset.prod_mul_distrib]
          have hpow_add : ∀ i : Fin 4, MvPolynomial.X i ^ (m i).1 * MvPolynomial.X i ^ (n i - (m i).1) =
              MvPolynomial.monomial (Finsupp.single i (n i)) (1 : ℤ) := by
            intro i
            rw [← pow_add, Nat.add_sub_of_le (hmle i), MvPolynomial.X_pow_eq_monomial]
          rw [Finset.prod_congr rfl fun i _ => hpow_add i, Fin.prod_univ_four,
            MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
            mul_one, mul_one, mul_one]
          refine congr_arg (fun s => MvPolynomial.monomial s (1 : ℤ)) ?_
          ext i; fin_cases i <;> simp [Finsupp.single_apply]
        rw [hXprod, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
      · intro k _ hkm
        rw [mul_assoc, MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul]
        have hXprod : (∏ i : Fin 4, MvPolynomial.X i ^ k i) *
            (∏ i : Fin 4, MvPolynomial.X i ^ (n i - (m i).1)) =
            MvPolynomial.monomial (toFinsupp (fun i => k i + (n i - (m i).1))) (1 : ℤ) := by
          rw [← Finset.prod_mul_distrib]
          have hpow_add : ∀ i : Fin 4, MvPolynomial.X i ^ k i * MvPolynomial.X i ^ (n i - (m i).1) =
              MvPolynomial.monomial (Finsupp.single i (k i + (n i - (m i).1))) (1 : ℤ) := by
            intro i
            rw [← pow_add, MvPolynomial.X_pow_eq_monomial]
          rw [Finset.prod_congr rfl fun i _ => hpow_add i, Fin.prod_univ_four,
            MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
            mul_one, mul_one, mul_one]
          refine congr_arg (fun s => MvPolynomial.monomial s (1 : ℤ)) ?_
          ext i; fin_cases i <;> simp [Finsupp.single_apply]
        rw [hXprod, MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso; apply hkm; ext i
          have hi := DFunLike.congr_fun heq i
          simp only [toFinsupp_apply] at hi
          have hmi := hmle i
          omega
        · simp
      · intro h; exact absurd hmem h
    · rw [if_neg hmle]
      push Not at hmle
      rcases hmle with ⟨i₀, hi₀⟩
      have hzero : (∏ i : Fin 4, if (m i).1 ≤ n i then
            MvPolynomial.C (((n i).choose (m i).1 : ℤ) * (-2 : ℤ) ^ (n i - (m i).1)) *
              (S ^ (m i).1 * MvPolynomial.X i ^ (n i - (m i).1)) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg (not_le.mpr hi₀))
      rw [hzero, MvPolynomial.coeff_zero]
  have hq : (B n : ℚ) = ((MvPolynomial.coeff (toFinsupp n) (∏ i : Fin 4, L i ^ n i) : ℤ) : ℚ) := by
    rw [← hcoeff1]
  rw [hq, hcoeff2]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

/-! ### Part 2: Univariate embedding and `D * B_series = 1` -/

private def univEmbed (i : Fin 4) (f : PowerSeries ℚ) : MvPowerSeries (Fin 4) ℚ :=
  fun k => if ∀ j, j ≠ i → k j = 0 then PowerSeries.coeff (k i) f else 0

private lemma coeff_univEmbed (i : Fin 4) (f : PowerSeries ℚ) (k : Fin 4 →₀ ℕ) :
    MvPowerSeries.coeff k (univEmbed i f) =
      if ∀ j, j ≠ i → k j = 0 then PowerSeries.coeff (k i) f else 0 := rfl

private lemma univEmbed_one (i : Fin 4) : univEmbed i 1 = 1 := by
  ext k
  rw [coeff_univEmbed, MvPowerSeries.coeff_one]
  split_ifs with h1 h2 h2
  · simp [h2]
  · rw [PowerSeries.coeff_one, if_neg]
    intro hk0
    apply h2; ext j
    by_cases hj : j = i
    · subst hj; exact hk0
    · exact h1 j hj
  · exfalso; apply h1; intro j _; simp [h2]
  · rfl

private lemma univEmbed_X (i : Fin 4) : univEmbed i PowerSeries.X = MvPowerSeries.X i := by
  ext k
  rw [coeff_univEmbed, MvPowerSeries.coeff_X]
  split_ifs with h1 h2 h2
  · rw [h2, Finsupp.single_eq_same, PowerSeries.coeff_X, if_pos rfl]
  · rw [PowerSeries.coeff_X, if_neg]
    intro hk1
    apply h2; ext j
    by_cases hj : j = i
    · subst hj; simp [hk1]
    · rw [h1 j hj, Finsupp.single_eq_of_ne hj]
  · exfalso; apply h1; intro j hj; rw [h2, Finsupp.single_eq_of_ne hj]
  · rfl

private lemma univEmbed_add (i : Fin 4) (f g : PowerSeries ℚ) :
    univEmbed i (f + g) = univEmbed i f + univEmbed i g := by
  ext k; simp only [coeff_univEmbed, map_add]; split_ifs <;> simp

private lemma univEmbed_smul (i : Fin 4) (c : ℚ) (f : PowerSeries ℚ) :
    univEmbed i (c • f) = c • univEmbed i f := by
  ext k; simp only [coeff_univEmbed, map_smul, smul_eq_mul]
  split_ifs <;> simp

private lemma univEmbed_mul (i : Fin 4) (f g : PowerSeries ℚ) :
    univEmbed i (f * g) = univEmbed i f * univEmbed i g := by
  ext k
  rw [MvPowerSeries.coeff_mul, coeff_univEmbed]
  by_cases hk : ∀ j, j ≠ i → k j = 0
  · rw [if_pos hk, PowerSeries.coeff_mul]
    let emb : ℕ × ℕ → (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) := fun ab =>
      (Finsupp.single i ab.1, Finsupp.single i ab.2)
    have hemb_inj : Function.Injective emb := by
      intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
      have h1 := DFunLike.congr_fun (Prod.ext_iff.mp h).1 i
      have h2 := DFunLike.congr_fun (Prod.ext_iff.mp h).2 i
      simp [emb] at h1 h2
      exact Prod.ext h1 h2
    have himg : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (k i),
          PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g) =
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k i)).image emb,
          MvPowerSeries.coeff p.1 (univEmbed i f) * MvPowerSeries.coeff p.2 (univEmbed i g) := by
      rw [Finset.sum_image (by intro x _ y _ h; exact hemb_inj h)]
      refine Finset.sum_congr rfl fun ab _ => ?_
      simp only [emb, coeff_univEmbed, Finsupp.single_eq_same]
      have h0a : ∀ j, j ≠ i → (Finsupp.single i ab.1) j = 0 := fun j hj => Finsupp.single_eq_of_ne hj
      have h0b : ∀ j, j ≠ i → (Finsupp.single i ab.2) j = 0 := fun j hj => Finsupp.single_eq_of_ne hj
      rw [if_pos h0a, if_pos h0b]
    rw [himg]
    have hsub : (Finset.HasAntidiagonal.antidiagonal (k i)).image emb ⊆
        Finset.HasAntidiagonal.antidiagonal k := by
      rintro ⟨u, v⟩ huv
      rcases Finset.mem_image.mp huv with ⟨⟨a, b⟩, hab, heq⟩
      rw [← heq]
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hab ⊢
      ext j
      by_cases hj : j = i
      · subst hj; simp [emb, hab]
      · simp [emb, hk j hj, Finsupp.single_eq_of_ne hj]
    rw [Finset.sum_subset hsub]
    intro p hp hnot
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [coeff_univEmbed]
    split_ifs with hp1 hp2
    · exfalso; apply hnot
      refine Finset.mem_image.mpr ⟨(p.1 i, p.2 i), ?_, ?_⟩
      · simp only [Finset.HasAntidiagonal.mem_antidiagonal]
        have := DFunLike.congr_fun hp i; simpa using this
      · ext j
        · by_cases hj : j = i
          · subst hj; simp [emb]
          · simp only [emb]; rw [hp1 j hj, Finsupp.single_eq_of_ne hj]
        · by_cases hj : j = i
          · subst hj; simp [emb]
          · simp only [emb]; rw [hp2 j hj, Finsupp.single_eq_of_ne hj]
    · ring
    · ring
    · ring
  · rw [if_neg hk]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [coeff_univEmbed]
    split_ifs with hp1 hp2
    · exfalso; apply hk; intro j hj
      have := DFunLike.congr_fun hp j
      simp [hp1 j hj, hp2 j hj] at this
      exact this.symm
    · ring
    · ring
    · ring

private lemma univEmbed_pow (i : Fin 4) (f : PowerSeries ℚ) (m : ℕ) :
    univEmbed i (f ^ m) = univEmbed i f ^ m := by
  induction m with
  | zero => simp [univEmbed_one]
  | succ m ih => rw [pow_succ, pow_succ, univEmbed_mul, ih]

private lemma coeff_prod_univEmbed (f : Fin 4 → PowerSeries ℚ) (k : Fin 4 →₀ ℕ) :
    MvPowerSeries.coeff k (∏ i : Fin 4, univEmbed i (f i)) = ∏ i : Fin 4, PowerSeries.coeff (k i) (f i) := by
  have hpair : ∀ (i1 i2 : Fin 4) (hi : i1 ≠ i2) (g1 g2 : PowerSeries ℚ) (u : Fin 4 →₀ ℕ),
      MvPowerSeries.coeff u (univEmbed i1 g1 * univEmbed i2 g2) =
        if ∀ j, j ≠ i1 → j ≠ i2 → u j = 0 then
          PowerSeries.coeff (u i1) g1 * PowerSeries.coeff (u i2) g2
        else 0 := by
    intro i1 i2 hi g1 g2 u
    rw [MvPowerSeries.coeff_mul]
    by_cases hu : ∀ j, j ≠ i1 → j ≠ i2 → u j = 0
    · rw [if_pos hu]
      let p0 := (Finsupp.single i1 (u i1), Finsupp.single i2 (u i2))
      have hmem : p0 ∈ Finset.HasAntidiagonal.antidiagonal u := by
        simp only [Finset.HasAntidiagonal.mem_antidiagonal]
        ext j
        by_cases hj1 : j = i1
        · subst hj1; simp [p0, Finsupp.single_eq_of_ne hi]
        · by_cases hj2 : j = i2
          · subst hj2; simp [p0, Finsupp.single_eq_of_ne (Ne.symm hi)]
          · simp [p0, hu j hj1 hj2, Finsupp.single_eq_of_ne hj1,
              Finsupp.single_eq_of_ne hj2]
      rw [Finset.sum_eq_single p0]
      · simp only [p0, coeff_univEmbed, Finsupp.single_eq_same]
        have h0a : ∀ j, j ≠ i1 → (Finsupp.single i1 (u i1)) j = 0 := fun j hj => Finsupp.single_eq_of_ne hj
        have h0b : ∀ j, j ≠ i2 → (Finsupp.single i2 (u i2)) j = 0 := fun j hj => Finsupp.single_eq_of_ne hj
        rw [if_pos h0a, if_pos h0b]
      · rintro ⟨a, b⟩ hab hne
        simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        simp only [coeff_univEmbed]
        split_ifs with ha hb
        · exfalso; apply hne
          ext j
          · by_cases hj1 : j = i1
            · rw [hj1]
              have h := DFunLike.congr_fun hab i1
              simp [hb i1 hi] at h
              simp [p0, Finsupp.single_apply, hi, h]
            · simp only [p0]; rw [ha j hj1, Finsupp.single_eq_of_ne hj1]
          · by_cases hj2 : j = i2
            · rw [hj2]
              have h := DFunLike.congr_fun hab i2
              simp [ha i2 (Ne.symm hi)] at h
              simp [p0, Finsupp.single_apply, hi.symm, h]
            · simp only [p0]; rw [hb j hj2, Finsupp.single_eq_of_ne hj2]
        · ring
        · ring
        · ring
      · intro h; exact absurd hmem h
    · rw [if_neg hu]
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [coeff_univEmbed]
      split_ifs with hp1 hp2
      · exfalso; apply hu; intro j hj1 hj2
        have := DFunLike.congr_fun hp j
        simp [hp1 j hj1, hp2 j hj2] at this
        exact this.symm
      · ring
      · ring
      · ring
  rw [Fin.prod_univ_four]
  have h12 : univEmbed 0 (f 0) * univEmbed 1 (f 1) * univEmbed 2 (f 2) * univEmbed 3 (f 3) =
      (univEmbed 0 (f 0) * univEmbed 1 (f 1)) * (univEmbed 2 (f 2) * univEmbed 3 (f 3)) := by ring
  rw [h12, MvPowerSeries.coeff_mul]
  let p0 : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) :=
    (Finsupp.single 0 (k 0) + Finsupp.single 1 (k 1),
     Finsupp.single 2 (k 2) + Finsupp.single 3 (k 3))
  have hmem : p0 ∈ Finset.HasAntidiagonal.antidiagonal k := by
    simp only [Finset.HasAntidiagonal.mem_antidiagonal]
    ext j; fin_cases j <;> simp [p0]
  rw [Finset.sum_eq_single p0]
  · rw [hpair 0 1 (by decide), hpair 2 3 (by decide)]
    have hp01 : ∀ j, j ≠ 0 → j ≠ 1 → p0.1 j = 0 := fun j hj0 hj1 => by fin_cases j <;> simp_all [p0]
    have hp02 : ∀ j, j ≠ 2 → j ≠ 3 → p0.2 j = 0 := fun j hj2 hj3 => by fin_cases j <;> simp_all [p0]
    rw [if_pos hp01, if_pos hp02]
    simp only [p0, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2), add_zero, zero_add]
    rw [Fin.prod_univ_four]
    ring
  · rintro ⟨a, b⟩ hab hne
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rw [hpair 0 1 (by decide), hpair 2 3 (by decide)]
    split_ifs with ha hb
    · exfalso; apply hne
      ext j
      · fin_cases j
        · have h0 := DFunLike.congr_fun hab 0
          have hb0 := hb 0 (by decide) (by decide)
          simp [hb0] at h0; simp [p0, h0]
        · have h1 := DFunLike.congr_fun hab 1
          have hb1 := hb 1 (by decide) (by decide)
          simp [hb1] at h1; simp [p0, h1]
        · simp [p0, Finsupp.single_apply, ha 2 (by decide) (by decide)]
        · simp [p0, Finsupp.single_apply, ha 3 (by decide) (by decide)]
      · fin_cases j
        · simp [p0, Finsupp.single_apply, hb 0 (by decide) (by decide)]
        · simp [p0, Finsupp.single_apply, hb 1 (by decide) (by decide)]
        · have h2 := DFunLike.congr_fun hab 2
          have ha2 := ha 2 (by decide) (by decide)
          simp [ha2] at h2; simp [p0, h2]
        · have h3 := DFunLike.congr_fun hab 3
          have ha3 := ha 3 (by decide) (by decide)
          simp [ha3] at h3; simp [p0, h3]
    · ring
    · ring
    · ring
  · intro h; exact absurd hmem h

private def binomShift (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if m ≤ k then (k.choose m : ℚ) * (-2 : ℚ) ^ (k - m) else 0

private lemma mul_binomShift_zero :
    (1 + (2 : ℚ) • PowerSeries.X) * binomShift 0 = 1 := by
  ext k
  rw [add_mul, one_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul]
  cases k with
  | zero =>
    simp [binomShift, PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k)]
    simp [binomShift, pow_succ]
    ring

private lemma mul_binomShift_succ (m : ℕ) :
    (1 + (2 : ℚ) • PowerSeries.X) * binomShift (m + 1) = PowerSeries.X * binomShift m := by
  ext k
  rw [add_mul, one_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul]
  cases k with
  | zero =>
    simp [binomShift, PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    simp only [binomShift, PowerSeries.coeff_mk]
    by_cases hmk : m ≤ k
    · rw [if_pos hmk, if_pos (Nat.succ_le_succ hmk)]
      by_cases hmk1 : m + 1 ≤ k
      · rw [if_pos hmk1]
        have hksub : k - m = (k - (m + 1)) + 1 := by omega
        have hch : ((k + 1).choose (m + 1) : ℚ) = (k.choose m : ℚ) + (k.choose (m + 1) : ℚ) := by
          exact_mod_cast Nat.choose_succ_succ k m
        rw [Nat.succ_sub_succ, hch, hksub, pow_succ]
        ring
      · rw [if_neg hmk1]
        have heq : k = m := by omega
        subst heq
        simp
    · rw [if_neg hmk, if_neg (fun h => hmk (Nat.le_of_succ_le_succ h)),
          if_neg (fun h => hmk (Nat.le_of_succ_le h))]
      ring

private lemma linv_pow_binomShift (m : ℕ) :
    (1 + (2 : ℚ) • PowerSeries.X) ^ (m + 1) * binomShift m = PowerSeries.X ^ m := by
  induction m with
  | zero => simp [mul_binomShift_zero]
  | succ m ih =>
    calc
      (1 + (2 : ℚ) • PowerSeries.X) ^ (m + 2) * binomShift (m + 1)
          = (1 + (2 : ℚ) • PowerSeries.X) ^ (m + 1) * ((1 + (2 : ℚ) • PowerSeries.X) * binomShift (m + 1)) := by ring
      _ = (1 + (2 : ℚ) • PowerSeries.X) ^ (m + 1) * (PowerSeries.X * binomShift m) := by rw [mul_binomShift_succ]
      _ = PowerSeries.X * ((1 + (2 : ℚ) • PowerSeries.X) ^ (m + 1) * binomShift m) := by ring
      _ = PowerSeries.X * PowerSeries.X ^ m := by rw [ih]
      _ = PowerSeries.X ^ (m + 1) := by ring

private def linv (i : Fin 4) : MvPowerSeries (Fin 4) ℚ := univEmbed i (binomShift 0)

private lemma mul_linv (i : Fin 4) :
    (1 + (2 : MvPowerSeries (Fin 4) ℚ) * MvPowerSeries.X i) * linv i = 1 := by
  have h2 : (1 + (2 : ℚ) • MvPowerSeries.X i) = 1 + (2 : MvPowerSeries (Fin 4) ℚ) * MvPowerSeries.X i := by
    rw [Algebra.smul_def]; rfl
  rw [← h2, ← univEmbed_one i, ← univEmbed_X i, ← univEmbed_smul, ← univEmbed_add,
      linv, ← univEmbed_mul, mul_binomShift_zero, univEmbed_one]

private lemma univEmbed_binomShift (i : Fin 4) (m : ℕ) :
    univEmbed i (binomShift m) = linv i * (MvPowerSeries.X i * linv i) ^ m := by
  have h2 : (1 + (2 : ℚ) • MvPowerSeries.X i) = 1 + (2 : MvPowerSeries (Fin 4) ℚ) * MvPowerSeries.X i := by
    rw [Algebra.smul_def]; rfl
  have h1 : (1 + (2 : MvPowerSeries (Fin 4) ℚ) * MvPowerSeries.X i) ^ (m + 1) * univEmbed i (binomShift m) =
      MvPowerSeries.X i ^ m := by
    rw [← h2, ← univEmbed_one i, ← univEmbed_X i, ← univEmbed_smul, ← univEmbed_add,
        ← univEmbed_pow, ← univEmbed_mul, linv_pow_binomShift, univEmbed_pow]
  calc
    univEmbed i (binomShift m)
        = (linv i ^ (m + 1) * (1 + (2 : MvPowerSeries (Fin 4) ℚ) * MvPowerSeries.X i) ^ (m + 1)) * univEmbed i (binomShift m) := by
          rw [← mul_pow, mul_comm (linv i), mul_linv, one_pow, one_mul]
    _ = linv i ^ (m + 1) * MvPowerSeries.X i ^ m := by rw [mul_assoc, h1]
    _ = linv i * (MvPowerSeries.X i * linv i) ^ m := by ring

private def B_series : MvPowerSeries (Fin 4) ℚ :=
  fun k => (B (fun i => k i) : ℚ)

private def e1 : MvPowerSeries (Fin 4) ℚ :=
  MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 2 + MvPowerSeries.X 3

private def e3 : MvPowerSeries (Fin 4) ℚ :=
  MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2 +
  MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 3 +
  MvPowerSeries.X 0 * MvPowerSeries.X 2 * MvPowerSeries.X 3 +
  MvPowerSeries.X 1 * MvPowerSeries.X 2 * MvPowerSeries.X 3

private def e4 : MvPowerSeries (Fin 4) ℚ :=
  MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2 * MvPowerSeries.X 3

private def D_pol : MvPowerSeries (Fin 4) ℚ :=
  1 + e1 - 4 * e3 - 16 * e4

private lemma D_pol_factor :
    D_pol = (∏ i : Fin 4, (1 + 2 * MvPowerSeries.X i)) *
      (1 - ∑ i : Fin 4, MvPowerSeries.X i * linv i) := by
  have h1 : (∏ i : Fin 4, (1 + 2 * MvPowerSeries.X i)) *
      (1 - ∑ i : Fin 4, MvPowerSeries.X i * linv i) =
      (∏ i : Fin 4, (1 + 2 * MvPowerSeries.X i)) -
        ∑ i : Fin 4, MvPowerSeries.X i * (linv i * (1 + 2 * MvPowerSeries.X i)) *
          ∏ j ∈ Finset.univ.erase i, (1 + 2 * MvPowerSeries.X j) := by
    rw [mul_sub, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (1 + 2 * MvPowerSeries.X j)) (Finset.mem_univ i)]
    ring
  rw [h1]
  have hml : ∀ i : Fin 4, linv i * (1 + 2 * MvPowerSeries.X i) = 1 := fun i => by
    rw [mul_comm, mul_linv]
  simp_rw [hml, mul_one]
  simp only [D_pol, e1, e3, e4, Fin.prod_univ_four, Fin.sum_univ_four]
  have he0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  have he1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
  have he2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
  have he3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
  rw [he0, he1, he2, he3]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

private lemma coeff_pow_zero_of_lt {φ : MvPowerSeries (Fin 4) ℚ}
    (h0 : MvPowerSeries.constantCoeff φ = 0) (M : ℕ) (k : Fin 4 →₀ ℕ)
    (hk : ∑ i : Fin 4, k i < M) :
    MvPowerSeries.coeff k (φ ^ M) = 0 := by
  induction M generalizing k with
  | zero => omega
  | succ M ih =>
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, MvPowerSeries.coeff_zero_eq_constantCoeff, h0, mul_zero]
    · have hlt : ∑ i : Fin 4, p.1 i < M := by
        have hpos : 0 < ∑ i : Fin 4, p.2 i := by
          by_contra hle; push Not at hle
          apply hp2; ext i
          have : p.2 i ≤ ∑ j : Fin 4, p.2 j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          omega
        have hsum : ∑ i : Fin 4, p.1 i + ∑ i : Fin 4, p.2 i = ∑ i : Fin 4, k i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => DFunLike.congr_fun hp i
        omega
      rw [ih p.1 hlt, zero_mul]

private lemma D_pol_mul_B_series : D_pol * B_series = 1 := by
  ext n
  let K := ∑ i : Fin 4, n i
  let u : Fin 4 → MvPowerSeries (Fin 4) ℚ := fun i => MvPowerSeries.X i * linv i
  let S_K : MvPowerSeries (Fin 4) ℚ :=
    (∏ i : Fin 4, linv i) * ∑ M ∈ Finset.range (K + 1), (∑ i : Fin 4, u i) ^ M
  have hS_coeff : ∀ k : Fin 4 →₀ ℕ, ∑ i : Fin 4, k i ≤ K →
      MvPowerSeries.coeff k S_K = MvPowerSeries.coeff k B_series := by
    intro k hk
    have hexp : S_K = ∑ M ∈ Finset.range (K + 1),
        ∑ m ∈ (Finset.univ : Finset (Fin 4)).piAntidiag M,
          (Nat.multinomial Finset.univ m) • ∏ i : Fin 4, univEmbed i (binomShift (m i)) := by
      simp only [S_K, Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hu : ∏ i : Fin 4, univEmbed i (binomShift (m i)) =
          (∏ i : Fin 4, linv i) * ∏ i : Fin 4, u i ^ m i := by
        simp_rw [univEmbed_binomShift, Finset.prod_mul_distrib]
        rfl
      rw [hu, ← nsmul_eq_mul, mul_smul_comm]
    rw [hexp, map_sum]
    simp_rw [map_sum, map_nsmul, coeff_prod_univEmbed, nsmul_eq_mul]
    have hB : MvPowerSeries.coeff k B_series =
        ∑ m : Fin 4 → Fin (k 0 + k 1 + k 2 + k 3 + 1),
          (if ∀ i, (m i).1 ≤ k i then
            (∏ i : Fin 4, ((k i).choose (m i).1 : ℚ) * (-2 : ℚ) ^ (k i - (m i).1)) *
              (Nat.multinomial Finset.univ (fun i => (m i).1) : ℚ)
          else 0) := by
      change (B (fun i => k i) : ℚ) = _
      exact B_eq_multinomial (fun i => k i)
    rw [hB]
    have hbinom : ∀ m : Fin 4 → ℕ, (∏ i : Fin 4, PowerSeries.coeff (k i) (binomShift (m i))) =
        if ∀ i, m i ≤ k i then ∏ i : Fin 4, ((k i).choose (m i) : ℚ) * (-2 : ℚ) ^ (k i - m i) else 0 := by
      intro m
      by_cases hm : ∀ i, m i ≤ k i
      · rw [if_pos hm]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [binomShift, hm i]
      · rw [if_neg hm]
        push Not at hm; rcases hm with ⟨i0, hi0⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [binomShift, not_le.mpr hi0])
    simp_rw [hbinom]
    let Dk := k 0 + k 1 + k 2 + k 3 + 1
    have hksum : k 0 + k 1 + k 2 + k 3 = ∑ i : Fin 4, k i := by simp [Fin.sum_univ_four]
    have hsum_k : (∑ M ∈ Finset.range (K + 1),
          ∑ m ∈ (Finset.univ : Finset (Fin 4)).piAntidiag M,
            (Nat.multinomial Finset.univ m : ℚ) *
              if ∀ i, m i ≤ k i then ∏ i : Fin 4, ((k i).choose (m i) : ℚ) * (-2 : ℚ) ^ (k i - m i) else 0) =
        ∑ M ∈ Finset.range Dk,
          ∑ m ∈ (Finset.univ : Finset (Fin 4)).piAntidiag M,
            (Nat.multinomial Finset.univ m : ℚ) *
              if ∀ i, m i ≤ k i then ∏ i : Fin 4, ((k i).choose (m i) : ℚ) * (-2 : ℚ) ^ (k i - m i) else 0 := by
      have hsub : Finset.range Dk ⊆ Finset.range (K + 1) := by
        intro x hx; rw [Finset.mem_range] at hx ⊢
        have : Dk ≤ K + 1 := by dsimp [Dk]; omega
        exact lt_of_lt_of_le hx this
      rw [← Finset.sum_subset hsub]
      intro M _ hMnot
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_piAntidiag] at hm
      have hnotle : ¬ ∀ i, m i ≤ k i := by
        intro hle
        apply hMnot
        rw [Finset.mem_range]
        have hle_sum : ∑ i : Fin 4, m i ≤ ∑ i : Fin 4, k i :=
          Finset.sum_le_sum fun i _ => hle i
        have : M < Dk := by dsimp [Dk]; rw [← hm.1, hksum]; exact Nat.lt_succ_of_le hle_sum
        exact this
      rw [if_neg hnotle, mul_zero]
    rw [hsum_k]
    have hL_filt : (∑ M ∈ Finset.range Dk,
          ∑ m ∈ (Finset.univ : Finset (Fin 4)).piAntidiag M,
            (Nat.multinomial Finset.univ m : ℚ) *
              if ∀ i, m i ≤ k i then ∏ i : Fin 4, ((k i).choose (m i) : ℚ) * (-2 : ℚ) ^ (k i - m i) else 0) =
        ∑ x ∈ ((Finset.range Dk).sigma (fun M => (Finset.univ : Finset (Fin 4)).piAntidiag M)).filter
            (fun x => ∀ i, x.2 i ≤ k i),
          (Nat.multinomial Finset.univ x.2 : ℚ) *
            ∏ i : Fin 4, ((k i).choose (x.2 i) : ℚ) * (-2 : ℚ) ^ (k i - x.2 i) := by
      rw [Finset.sum_sigma', Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    have hR_filt : (∑ m : Fin 4 → Fin Dk,
          if ∀ i, (m i).1 ≤ k i then
            (∏ i : Fin 4, ((k i).choose (m i).1 : ℚ) * (-2 : ℚ) ^ (k i - (m i).1)) *
              (Nat.multinomial Finset.univ (fun i => (m i).1) : ℚ)
          else 0) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin 4 → Fin Dk => ∀ i, (m i).1 ≤ k i),
          (Nat.multinomial Finset.univ (fun i => (m i).1) : ℚ) *
            ∏ i : Fin 4, ((k i).choose (m i).1 : ℚ) * (-2 : ℚ) ^ (k i - (m i).1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    rw [hL_filt, hR_filt]
    symm
    refine Finset.sum_bij (fun m _ => ⟨∑ i : Fin 4, (m i).1, fun i => (m i).1⟩) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter] at hm
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag]
      have hle_sum : ∑ i : Fin 4, (m i).1 ≤ ∑ i : Fin 4, k i :=
        Finset.sum_le_sum fun i _ => hm.2 i
      have hlt : ∑ i : Fin 4, (m i).1 < Dk := by dsimp [Dk]; omega
      exact ⟨⟨hlt, rfl, fun i _ => Finset.mem_univ i⟩, hm.2⟩
    · intro a _ b _ h
      ext i
      exact congrFun (eq_of_heq (Sigma.ext_iff.mp h).2) i
    · rintro ⟨M, m⟩ hm
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag] at hm
      have hlt : ∀ i, m i < Dk := fun i => by
        have hmle : m i ≤ k i := hm.2 i
        have hki : k i ≤ ∑ j : Fin 4, k j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        dsimp [Dk]; omega
      refine ⟨fun i => ⟨m i, hlt i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2⟩, ?_⟩
      ext
      · exact hm.1.2.1
      · rfl
    · intro m _; rfl
  have hagree : MvPowerSeries.coeff n (D_pol * B_series) = MvPowerSeries.coeff n (D_pol * S_K) := by
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hle : ∑ i : Fin 4, p.2 i ≤ K := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := DFunLike.congr_fun hp i
      simp only [Finsupp.add_apply] at this
      omega
    rw [hS_coeff p.2 hle]
  rw [hagree]
  have hgeom : ∀ (x : MvPowerSeries (Fin 4) ℚ) (N : ℕ),
      (1 - x) * ∑ M ∈ Finset.range N, x ^ M = 1 - x ^ N := by
    intro x N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hDS : D_pol * S_K = 1 - (∑ i : Fin 4, u i) ^ (K + 1) := by
    have hprod_linv : (∏ i : Fin 4, (1 + 2 * MvPowerSeries.X i)) * (∏ i : Fin 4, linv i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => mul_linv i
    calc
      D_pol * S_K
          = ((∏ i : Fin 4, (1 + 2 * MvPowerSeries.X i)) * (∏ i : Fin 4, linv i)) *
              ((1 - ∑ i : Fin 4, u i) * ∑ M ∈ Finset.range (K + 1), (∑ i : Fin 4, u i) ^ M) := by
            rw [D_pol_factor]; dsimp [S_K, u]; ring
      _ = 1 * (1 - (∑ i : Fin 4, u i) ^ (K + 1)) := by
            rw [hprod_linv, hgeom]
      _ = 1 - (∑ i : Fin 4, u i) ^ (K + 1) := one_mul _
  rw [hDS, map_sub]
  have hu0 : MvPowerSeries.constantCoeff (∑ i : Fin 4, u i) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [u]
  rw [coeff_pow_zero_of_lt hu0 (K + 1) n (Nat.lt_succ_self K), sub_zero]

/-! ### Part 3: Central binomial generating function and uniqueness -/

private def centralSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k => ((2 * k).choose k : ℚ)

private lemma centralSeries_sq :
    (1 - (4 : PowerSeries ℚ) * PowerSeries.X) * centralSeries ^ 2 = 1 := by
  have hderiv : (1 - (4 : PowerSeries ℚ) * PowerSeries.X) * PowerSeries.derivative ℚ centralSeries =
      2 * centralSeries := by
    ext n
    rw [sub_mul, one_mul, mul_assoc, map_sub]
    cases n with
    | zero =>
      rw [show (4 : PowerSeries ℚ) = PowerSeries.C 4 from rfl,
          show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl]
      simp [centralSeries, PowerSeries.coeff_derivative, PowerSeries.coeff_zero_X_mul]
    | succ n =>
      have hC4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := rfl
      have hC2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
      rw [hC4, hC2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
      simp only [centralSeries, PowerSeries.coeff_mk]
      have hsucc := Nat.succ_mul_centralBinom_succ (n + 1)
      simp only [Nat.centralBinom_eq_two_mul_choose] at hsucc
      have hq : ((n + 2 : ℕ) : ℚ) * ((2 * (n + 2)).choose (n + 2) : ℚ) =
          2 * (2 * (n + 1) + 1) * ((2 * (n + 1)).choose (n + 1) : ℚ) := by exact_mod_cast hsucc
      push_cast at hq ⊢
      linarith
  have hzero : PowerSeries.derivative ℚ ((1 - (4 : PowerSeries ℚ) * PowerSeries.X) * centralSeries ^ 2) = 0 := by
    have h4C : (4 : PowerSeries ℚ) * PowerSeries.X = (4 : ℚ) • PowerSeries.X := by
      rw [Algebra.smul_def]; rfl
    rw [h4C, Derivation.leibniz, PowerSeries.derivative_pow, map_sub, Derivation.map_one_eq_zero,
        Derivation.map_smul, PowerSeries.derivative_X]
    simp only [smul_eq_mul, zero_sub, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have h4C' : (4 : ℚ) • PowerSeries.X = (4 : PowerSeries ℚ) * PowerSeries.X := h4C.symm
    have h4smul : ((4 : ℚ) • (1 : PowerSeries ℚ)) = 4 := by simp [Algebra.smul_def]; rfl
    rw [h4C', h4smul]
    have hcalc : (1 - (4 : PowerSeries ℚ) * PowerSeries.X) *
          (2 * centralSeries * PowerSeries.derivative ℚ centralSeries) +
        centralSeries ^ 2 * -4 =
        2 * centralSeries * ((1 - (4 : PowerSeries ℚ) * PowerSeries.X) *
          PowerSeries.derivative ℚ centralSeries - 2 * centralSeries) := by ring
    rw [hcalc, hderiv, sub_self, mul_zero]
  ext k
  induction k with
  | zero =>
    simp [centralSeries, PowerSeries.coeff_zero_X_mul,
      show (4 : PowerSeries ℚ) = PowerSeries.C 4 from rfl]
  | succ k _ =>
    have hdk := congr_arg (PowerSeries.coeff k) hzero
    rw [PowerSeries.coeff_derivative, map_zero] at hdk
    have hk0 : ((k : ℚ) + 1) ≠ 0 := by positivity
    rw [mul_eq_zero] at hdk
    have hcoeff : PowerSeries.coeff (k + 1) ((1 - (4 : PowerSeries ℚ) * PowerSeries.X) * centralSeries ^ 2) = 0 :=
      hdk.resolve_right hk0
    rw [hcoeff, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k)]

private def pairEmbed (i j : Fin 4) (hij : i ≠ j) (f : PowerSeries ℚ) : MvPowerSeries (Fin 4) ℚ :=
  fun k => if k i = k j ∧ ∀ l, l ≠ i → l ≠ j → k l = 0 then PowerSeries.coeff (k i) f else 0

private lemma coeff_pairEmbed (i j : Fin 4) (hij : i ≠ j) (f : PowerSeries ℚ) (k : Fin 4 →₀ ℕ) :
    MvPowerSeries.coeff k (pairEmbed i j hij f) =
      if k i = k j ∧ ∀ l, l ≠ i → l ≠ j → k l = 0 then PowerSeries.coeff (k i) f else 0 := rfl

private lemma pairEmbed_one (i j : Fin 4) (hij : i ≠ j) :
    pairEmbed i j hij 1 = 1 := by
  ext k
  rw [coeff_pairEmbed, MvPowerSeries.coeff_one]
  split_ifs with h1 h2 h2
  · simp [h2]
  · rw [PowerSeries.coeff_one, if_neg]
    intro hk0
    apply h2; ext l
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_cases hli : l = i
    · rw [hli]; exact hk0
    · by_cases hlj : l = j
      · rw [hlj, ← h1.1, hk0]
      · exact h1.2 l hli hlj
  · exfalso; apply h1; refine ⟨by simp [h2], fun l _ _ => by simp [h2]⟩
  · rfl

private lemma pairEmbed_X (i j : Fin 4) (hij : i ≠ j) :
    pairEmbed i j hij PowerSeries.X = MvPowerSeries.X i * MvPowerSeries.X j := by
  ext k
  have hX : (MvPowerSeries.X i * MvPowerSeries.X j : MvPowerSeries (Fin 4) ℚ) =
      MvPowerSeries.monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
    rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one]
  rw [coeff_pairEmbed, hX, MvPowerSeries.coeff_monomial]
  split_ifs with h1 h2 h2
  · rw [h2]
    simp [Finsupp.single_apply, hij]
  · rw [PowerSeries.coeff_X, if_neg]
    intro hk1
    apply h2; ext l
    by_cases hli : l = i
    · rw [hli]; simp [hk1, Finsupp.single_apply, hij]
    · by_cases hlj : l = j
      · rw [hlj]; simp [← h1.1, hk1, Finsupp.single_apply, hij.symm]
      · simp [h1.2 l hli hlj, Finsupp.single_apply, hli, hlj]
  · exfalso; apply h1
    rw [h2]
    refine ⟨?_, fun l hli hlj => ?_⟩
    · simp [Finsupp.single_apply, hij, hij.symm]
    · simp [Finsupp.single_apply, hli, hlj]
  · rfl

private lemma pairEmbed_add (i j : Fin 4) (hij : i ≠ j) (f g : PowerSeries ℚ) :
    pairEmbed i j hij (f + g) = pairEmbed i j hij f + pairEmbed i j hij g := by
  ext k; simp only [coeff_pairEmbed, map_add]; split_ifs <;> simp

private lemma pairEmbed_smul (i j : Fin 4) (hij : i ≠ j) (c : ℚ) (f : PowerSeries ℚ) :
    pairEmbed i j hij (c • f) = c • pairEmbed i j hij f := by
  ext k; simp only [coeff_pairEmbed, map_smul, MvPowerSeries.coeff_smul, smul_eq_mul]
  split_ifs <;> simp

private lemma pairEmbed_mul (i j : Fin 4) (hij : i ≠ j) (f g : PowerSeries ℚ) :
    pairEmbed i j hij (f * g) = pairEmbed i j hij f * pairEmbed i j hij g := by
  ext k
  rw [MvPowerSeries.coeff_mul, coeff_pairEmbed]
  by_cases hk : k i = k j ∧ ∀ l, l ≠ i → l ≠ j → k l = 0
  · rw [if_pos hk, PowerSeries.coeff_mul]
    let emb : ℕ × ℕ → (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) := fun ab =>
      (Finsupp.single i ab.1 + Finsupp.single j ab.1,
       Finsupp.single i ab.2 + Finsupp.single j ab.2)
    have hemb_inj : Function.Injective emb := by
      intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
      have h1 := DFunLike.congr_fun (Prod.ext_iff.mp h).1 i
      have h2 := DFunLike.congr_fun (Prod.ext_iff.mp h).2 i
      simp [emb, Finsupp.single_eq_of_ne hij] at h1 h2
      exact Prod.ext h1 h2
    have himg : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (k i),
          PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g) =
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k i)).image emb,
          MvPowerSeries.coeff p.1 (pairEmbed i j hij f) * MvPowerSeries.coeff p.2 (pairEmbed i j hij g) := by
      rw [Finset.sum_image (by intro x _ y _ h; exact hemb_inj h)]
      refine Finset.sum_congr rfl fun ab _ => ?_
      simp only [emb, coeff_pairEmbed]
      have h0a : (Finsupp.single i ab.1 + Finsupp.single j ab.1) i = (Finsupp.single i ab.1 + Finsupp.single j ab.1) j ∧
          ∀ l, l ≠ i → l ≠ j → (Finsupp.single i ab.1 + Finsupp.single j ab.1) l = 0 :=
        ⟨by simp [Finsupp.single_apply, hij, hij.symm],
         fun l hli hlj => by simp [Finsupp.single_apply, hli, hlj]⟩
      have h0b : (Finsupp.single i ab.2 + Finsupp.single j ab.2) i = (Finsupp.single i ab.2 + Finsupp.single j ab.2) j ∧
          ∀ l, l ≠ i → l ≠ j → (Finsupp.single i ab.2 + Finsupp.single j ab.2) l = 0 :=
        ⟨by simp [Finsupp.single_apply, hij, hij.symm],
         fun l hli hlj => by simp [Finsupp.single_apply, hli, hlj]⟩
      rw [if_pos h0a, if_pos h0b]
      simp [Finsupp.single_apply, hij]
    rw [himg]
    have hsub : (Finset.HasAntidiagonal.antidiagonal (k i)).image emb ⊆
        Finset.HasAntidiagonal.antidiagonal k := by
      rintro ⟨u, v⟩ huv
      rcases Finset.mem_image.mp huv with ⟨⟨a, b⟩, hab, heq⟩
      rw [← heq]
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hab ⊢
      ext l
      by_cases hli : l = i
      · rw [hli]; simp [emb, Finsupp.single_apply, hij, hab]
      · by_cases hlj : l = j
        · rw [hlj]; simp [emb, Finsupp.single_apply, hij.symm, ← hk.1, hab]
        · simp [emb, hk.2 l hli hlj, Finsupp.single_apply, hli, hlj]
    rw [Finset.sum_subset hsub]
    intro p hp hnot
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [coeff_pairEmbed]
    split_ifs with hp1 hp2
    · exfalso; apply hnot
      refine Finset.mem_image.mpr ⟨(p.1 i, p.2 i), ?_, ?_⟩
      · simp only [Finset.HasAntidiagonal.mem_antidiagonal]
        have := DFunLike.congr_fun hp i; simpa using this
      · ext l
        · by_cases hli : l = i
          · rw [hli]; simp [emb, Finsupp.single_apply, hij]
          · by_cases hlj : l = j
            · rw [hlj]; simp [emb, Finsupp.single_apply, hij.symm, hp1.1]
            · simp [emb, hp1.2 l hli hlj, Finsupp.single_apply, hli, hlj]
        · by_cases hli : l = i
          · rw [hli]; simp [emb, Finsupp.single_apply, hij]
          · by_cases hlj : l = j
            · rw [hlj]; simp [emb, Finsupp.single_apply, hij.symm, hp2.1]
            · simp [emb, hp2.2 l hli hlj, Finsupp.single_apply, hli, hlj]
    · ring
    · ring
    · ring
  · rw [if_neg hk]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [coeff_pairEmbed]
    split_ifs with hp1 hp2
    · exfalso; apply hk
      refine ⟨?_, fun l hli hlj => ?_⟩
      · have hi := DFunLike.congr_fun hp i
        have hj := DFunLike.congr_fun hp j
        simp at hi hj
        rw [← hi, ← hj, hp1.1, hp2.1]
      · have hl := DFunLike.congr_fun hp l
        simp [hp1.2 l hli hlj, hp2.2 l hli hlj] at hl
        exact hl.symm
    · ring
    · ring
    · ring

private def E02 : MvPowerSeries (Fin 4) ℚ := pairEmbed 0 2 (by decide) centralSeries
private def E03 : MvPowerSeries (Fin 4) ℚ := pairEmbed 0 3 (by decide) centralSeries
private def E12 : MvPowerSeries (Fin 4) ℚ := pairEmbed 1 2 (by decide) centralSeries
private def E13 : MvPowerSeries (Fin 4) ℚ := pairEmbed 1 3 (by decide) centralSeries
private def F_ser : MvPowerSeries (Fin 4) ℚ := (E02 * E03) * (E12 * E13)

private lemma coeff_F_ser (n : Fin 4 → ℕ) (hN : n 0 + n 1 = n 2 + n 3) :
    MvPowerSeries.coeff (toFinsupp n) F_ser =
      ∑ a ∈ Finset.range (n 0 + 1),
        if a ≤ n 2 ∧ n 0 - a ≤ n 3 then
          ((2 * a).choose a : ℚ) * ((2 * (n 0 - a)).choose (n 0 - a) : ℚ) *
            ((2 * (n 2 - a)).choose (n 2 - a) : ℚ) * ((2 * (n 3 - (n 0 - a))).choose (n 3 - (n 0 - a)) : ℚ)
        else 0 := by
  have h0 : ∀ u : Fin 4 →₀ ℕ, MvPowerSeries.coeff u (E02 * E03) =
      if u 1 = 0 ∧ u 0 = u 2 + u 3 then
        ((2 * u 2).choose (u 2) : ℚ) * ((2 * u 3).choose (u 3) : ℚ)
      else 0 := by
    intro u
    rw [E02, E03, MvPowerSeries.coeff_mul]
    by_cases hu : u 1 = 0 ∧ u 0 = u 2 + u 3
    · rw [if_pos hu]
      let p0 : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) :=
        (Finsupp.single 0 (u 2) + Finsupp.single 2 (u 2),
         Finsupp.single 0 (u 3) + Finsupp.single 3 (u 3))
      have hmem : p0 ∈ Finset.HasAntidiagonal.antidiagonal u := by
        simp only [Finset.HasAntidiagonal.mem_antidiagonal]
        ext j; fin_cases j <;> simp [p0, hu.1, hu.2]
      rw [Finset.sum_eq_single p0]
      · simp only [coeff_pairEmbed]
        have hp0a : p0.1 0 = p0.1 2 ∧ ∀ l : Fin 4, l ≠ 0 → l ≠ 2 → p0.1 l = 0 :=
          ⟨by simp [p0, Finsupp.single_apply], fun l hl0 hl2 => by fin_cases l <;> simp_all [p0, Finsupp.single_apply]⟩
        have hp0b : p0.2 0 = p0.2 3 ∧ ∀ l : Fin 4, l ≠ 0 → l ≠ 3 → p0.2 l = 0 :=
          ⟨by simp [p0, Finsupp.single_apply], fun l hl0 hl3 => by fin_cases l <;> simp_all [p0, Finsupp.single_apply]⟩
        rw [if_pos hp0a, if_pos hp0b]
        simp [p0, Finsupp.single_apply, centralSeries, PowerSeries.coeff_mk]
      · rintro ⟨x, y⟩ hxy hne
        simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
        simp only [coeff_pairEmbed]
        split_ifs with hx hy
        · exfalso; apply hne
          have h2 := DFunLike.congr_fun hxy 2
          have h3 := DFunLike.congr_fun hxy 3
          have hx3 := hx.2 3 (by decide) (by decide)
          have hy2 := hy.2 2 (by decide) (by decide)
          simp [hx3] at h3
          simp [hy2] at h2
          ext l
          · fin_cases l <;> simp [p0, Finsupp.single_apply, hx.1, h2, hx.2 1 (by decide) (by decide), hx3]
          · fin_cases l <;> simp [p0, Finsupp.single_apply, hy.1, h3, hy.2 1 (by decide) (by decide), hy2]
        · ring
        · ring
        · ring
      · intro h; exact absurd hmem h
    · rw [if_neg hu]
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [coeff_pairEmbed]
      split_ifs with hx hy
      · exfalso; apply hu
        have h0' := DFunLike.congr_fun hp 0
        have h1' := DFunLike.congr_fun hp 1
        have h2' := DFunLike.congr_fun hp 2
        have h3' := DFunLike.congr_fun hp 3
        simp [hx.2 1 (by decide) (by decide), hy.2 1 (by decide) (by decide),
          hx.2 3 (by decide) (by decide), hy.2 2 (by decide) (by decide)] at h0' h1' h2' h3'
        exact ⟨h1'.symm, by omega⟩
      · ring
      · ring
      · ring
  have h1 : ∀ v : Fin 4 →₀ ℕ, MvPowerSeries.coeff v (E12 * E13) =
      if v 0 = 0 ∧ v 1 = v 2 + v 3 then
        ((2 * v 2).choose (v 2) : ℚ) * ((2 * v 3).choose (v 3) : ℚ)
      else 0 := by
    intro v
    rw [E12, E13, MvPowerSeries.coeff_mul]
    by_cases hv : v 0 = 0 ∧ v 1 = v 2 + v 3
    · rw [if_pos hv]
      let p0 : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) :=
        (Finsupp.single 1 (v 2) + Finsupp.single 2 (v 2),
         Finsupp.single 1 (v 3) + Finsupp.single 3 (v 3))
      have hmem : p0 ∈ Finset.HasAntidiagonal.antidiagonal v := by
        simp only [Finset.HasAntidiagonal.mem_antidiagonal]
        ext j; fin_cases j <;> simp [p0, hv.1, hv.2]
      rw [Finset.sum_eq_single p0]
      · simp only [coeff_pairEmbed]
        have hp1a : p0.1 1 = p0.1 2 ∧ ∀ l : Fin 4, l ≠ 1 → l ≠ 2 → p0.1 l = 0 :=
          ⟨by simp [p0, Finsupp.single_apply], fun l hl1 hl2 => by fin_cases l <;> simp_all [p0, Finsupp.single_apply]⟩
        have hp1b : p0.2 1 = p0.2 3 ∧ ∀ l : Fin 4, l ≠ 1 → l ≠ 3 → p0.2 l = 0 :=
          ⟨by simp [p0, Finsupp.single_apply], fun l hl1 hl3 => by fin_cases l <;> simp_all [p0, Finsupp.single_apply]⟩
        rw [if_pos hp1a, if_pos hp1b]
        simp [p0, Finsupp.single_apply, centralSeries, PowerSeries.coeff_mk]
      · rintro ⟨x, y⟩ hxy hne
        simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
        simp only [coeff_pairEmbed]
        split_ifs with hx hy
        · exfalso; apply hne
          have h2 := DFunLike.congr_fun hxy 2
          have h3 := DFunLike.congr_fun hxy 3
          have hx3 := hx.2 3 (by decide) (by decide)
          have hy2 := hy.2 2 (by decide) (by decide)
          simp [hx3] at h3
          simp [hy2] at h2
          ext l
          · fin_cases l <;> simp [p0, Finsupp.single_apply, hx.1, h2, hx.2 0 (by decide) (by decide), hx3]
          · fin_cases l <;> simp [p0, Finsupp.single_apply, hy.1, h3, hy.2 0 (by decide) (by decide), hy2]
        · ring
        · ring
        · ring
      · intro h; exact absurd hmem h
    · rw [if_neg hv]
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [coeff_pairEmbed]
      split_ifs with hx hy
      · exfalso; apply hv
        have h0' := DFunLike.congr_fun hp 0
        have h1' := DFunLike.congr_fun hp 1
        have h2' := DFunLike.congr_fun hp 2
        have h3' := DFunLike.congr_fun hp 3
        simp [hx.2 0 (by decide) (by decide), hy.2 0 (by decide) (by decide),
          hx.2 3 (by decide) (by decide), hy.2 2 (by decide) (by decide)] at h0' h1' h2' h3'
        exact ⟨h0'.symm, by omega⟩
      · ring
      · ring
      · ring
  rw [F_ser, MvPowerSeries.coeff_mul]
  let emb : ℕ → (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) := fun a =>
    (Finsupp.single 0 (n 0) + Finsupp.single 2 a + Finsupp.single 3 (n 0 - a),
     Finsupp.single 1 (n 1) + Finsupp.single 2 (n 2 - a) + Finsupp.single 3 (n 3 - (n 0 - a)))
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    have := DFunLike.congr_fun (Prod.ext_iff.mp hab).1 2
    simpa [emb] using this
  let S_filt := (Finset.range (n 0 + 1)).filter (fun a => a ≤ n 2 ∧ n 0 - a ≤ n 3)
  have hsum_img : (∑ a ∈ Finset.range (n 0 + 1),
        if a ≤ n 2 ∧ n 0 - a ≤ n 3 then
          ((2 * a).choose a : ℚ) * ((2 * (n 0 - a)).choose (n 0 - a) : ℚ) *
            ((2 * (n 2 - a)).choose (n 2 - a) : ℚ) * ((2 * (n 3 - (n 0 - a))).choose (n 3 - (n 0 - a)) : ℚ)
        else 0) =
      ∑ p ∈ S_filt.image emb,
        MvPowerSeries.coeff p.1 (E02 * E03) * MvPowerSeries.coeff p.2 (E12 * E13) := by
    rw [← Finset.sum_filter (s := Finset.range (n 0 + 1)) (p := fun a => a ≤ n 2 ∧ n 0 - a ≤ n 3) (f := fun a =>
      ((2 * a).choose a : ℚ) * ((2 * (n 0 - a)).choose (n 0 - a) : ℚ) *
        ((2 * (n 2 - a)).choose (n 2 - a) : ℚ) * ((2 * (n 3 - (n 0 - a))).choose (n 3 - (n 0 - a)) : ℚ))]
    rw [Finset.sum_image (by intro x _ y _ h; exact hemb_inj h)]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [S_filt, Finset.mem_filter, Finset.mem_range] at ha
    rw [h0, h1]
    have h0ok : (emb a).1 1 = 0 ∧ (emb a).1 0 = (emb a).1 2 + (emb a).1 3 := by
      simp [emb]; omega
    have h1ok : (emb a).2 0 = 0 ∧ (emb a).2 1 = (emb a).2 2 + (emb a).2 3 := by
      simp [emb]; omega
    rw [if_pos h0ok, if_pos h1ok]
    simp only [emb, Finsupp.add_apply, Finsupp.single_apply]
    simp only [Fin.reduceEq, ↓reduceIte, add_zero, zero_add]
    ring
  rw [hsum_img]
  have hsub : S_filt.image emb ⊆ Finset.HasAntidiagonal.antidiagonal (toFinsupp n) := by
    rintro ⟨u, v⟩ huv
    rcases Finset.mem_image.mp huv with ⟨a, ha, heq⟩
    rw [← heq]
    simp only [S_filt, Finset.mem_filter, Finset.mem_range] at ha
    simp only [Finset.HasAntidiagonal.mem_antidiagonal]
    ext j; fin_cases j
    · simp [emb]
    · simp [emb]
    · simp [emb]; omega
    · simp [emb]; omega
  rw [Finset.sum_subset hsub]
  intro p hp hnot
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [h0, h1]
  split_ifs with hp1 hp2
  · exfalso; apply hnot
    have h0' := DFunLike.congr_fun hp 0
    have h1' := DFunLike.congr_fun hp 1
    have h2' := DFunLike.congr_fun hp 2
    have h3' := DFunLike.congr_fun hp 3
    simp [hp1.1, hp2.1] at h0' h1' h2' h3'
    refine Finset.mem_image.mpr ⟨p.1 2, ?_, ?_⟩
    · simp only [S_filt, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, by omega⟩
    · ext j
      · fin_cases j <;> simp [emb] <;> omega
      · fin_cases j <;> simp [emb] <;> omega
  · ring
  · ring
  · ring

private def C0_pol : MvPowerSeries (Fin 4) ℚ := 1 - 16 * e4
private def A_pol : MvPowerSeries (Fin 4) ℚ :=
  (MvPowerSeries.X 0 + MvPowerSeries.X 1) -
    4 * (MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 2 + MvPowerSeries.X 3))
private def B_pol : MvPowerSeries (Fin 4) ℚ :=
  (MvPowerSeries.X 2 + MvPowerSeries.X 3) -
    4 * ((MvPowerSeries.X 0 + MvPowerSeries.X 1) * MvPowerSeries.X 2 * MvPowerSeries.X 3)

private lemma D_pol_eq_split : D_pol = C0_pol + A_pol + B_pol := by
  simp only [D_pol, C0_pol, A_pol, B_pol, e1, e3, e4]
  ring

private def Δ_sq : MvPowerSeries (Fin 4) ℚ :=
  (1 - 4 * (MvPowerSeries.X 0 * MvPowerSeries.X 2)) *
  (1 - 4 * (MvPowerSeries.X 0 * MvPowerSeries.X 3)) *
  (1 - 4 * (MvPowerSeries.X 1 * MvPowerSeries.X 2)) *
  (1 - 4 * (MvPowerSeries.X 1 * MvPowerSeries.X 3))

private lemma Δ_sq_eq : Δ_sq = C0_pol ^ 2 - 4 * A_pol * B_pol := by
  simp only [Δ_sq, C0_pol, A_pol, B_pol, e4]
  ring

private lemma Δ_sq_mul_F_sq : Δ_sq * F_ser ^ 2 = 1 := by
  have h1 : ∀ (i j : Fin 4) (hij : i ≠ j),
      (1 - 4 * (MvPowerSeries.X i * MvPowerSeries.X j)) *
        (pairEmbed i j hij centralSeries) ^ 2 = 1 := by
    intro i j hij
    have hsub : pairEmbed i j hij (1 - (4 : PowerSeries ℚ) * PowerSeries.X) =
        1 - 4 * (MvPowerSeries.X i * MvPowerSeries.X j) := by
      have h4 : (4 : PowerSeries ℚ) * PowerSeries.X = (4 : ℚ) • PowerSeries.X := by
        rw [Algebra.smul_def]; rfl
      have hneg : pairEmbed i j hij (-((4 : PowerSeries ℚ) * PowerSeries.X)) =
          -(4 * (MvPowerSeries.X i * MvPowerSeries.X j)) := by
        rw [h4, ← neg_smul, pairEmbed_smul, pairEmbed_X, Algebra.smul_def]
        have hC4 : (algebraMap ℚ (MvPowerSeries (Fin 4) ℚ)) (-4 : ℚ) = -4 := by
          rw [map_neg]; rfl
        rw [hC4]; ring
      rw [sub_eq_add_neg, pairEmbed_add, pairEmbed_one, hneg, ← sub_eq_add_neg]
    rw [← hsub, pow_two, ← pairEmbed_mul, ← pairEmbed_mul, ← pow_two, centralSeries_sq, pairEmbed_one]
  have hE02 : pairEmbed 0 2 (by decide) centralSeries = E02 := rfl
  have hE03 : pairEmbed 0 3 (by decide) centralSeries = E03 := rfl
  have hE12 : pairEmbed 1 2 (by decide) centralSeries = E12 := rfl
  have hE13 : pairEmbed 1 3 (by decide) centralSeries = E13 := rfl
  calc
    Δ_sq * F_ser ^ 2
        = ((1 - 4 * (MvPowerSeries.X 0 * MvPowerSeries.X 2)) * E02 ^ 2) *
          ((1 - 4 * (MvPowerSeries.X 0 * MvPowerSeries.X 3)) * E03 ^ 2) *
          ((1 - 4 * (MvPowerSeries.X 1 * MvPowerSeries.X 2)) * E12 ^ 2) *
          ((1 - 4 * (MvPowerSeries.X 1 * MvPowerSeries.X 3)) * E13 ^ 2) := by
          dsimp [Δ_sq, F_ser]; ring
    _ = 1 * 1 * 1 * 1 := by
          rw [← hE02, h1 0 2 (by decide), ← hE03, h1 0 3 (by decide),
              ← hE12, h1 1 2 (by decide), ← hE13, h1 1 3 (by decide)]
    _ = 1 := by ring

private def imb (k : Fin 4 →₀ ℕ) : ℤ :=
  ((k 0 + k 1 : ℕ) : ℤ) - ((k 2 + k 3 : ℕ) : ℤ)

private def proj (d : ℤ) (φ : MvPowerSeries (Fin 4) ℚ) : MvPowerSeries (Fin 4) ℚ :=
  fun k => if imb k = d then MvPowerSeries.coeff k φ else 0

private lemma coeff_proj (d : ℤ) (φ : MvPowerSeries (Fin 4) ℚ) (k : Fin 4 →₀ ℕ) :
    MvPowerSeries.coeff k (proj d φ) = if imb k = d then MvPowerSeries.coeff k φ else 0 := rfl

private lemma imb_add (u v : Fin 4 →₀ ℕ) : imb (u + v) = imb u + imb v := by
  simp only [imb, Finsupp.add_apply]; push_cast; ring

private lemma coeff_mul_shift {φ ψ : MvPowerSeries (Fin 4) ℚ} (s : ℤ)
    (hφ : ∀ u : Fin 4 →₀ ℕ, imb u ≠ s → MvPowerSeries.coeff u φ = 0)
    (d : ℤ) (k : Fin 4 →₀ ℕ) :
    MvPowerSeries.coeff k (φ * proj d ψ) =
      if imb k = d + s then MvPowerSeries.coeff k (φ * ψ) else 0 := by
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  by_cases hk : imb k = d + s
  · rw [if_pos hk]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp1 : imb p.1 = s
    · have hp2 : imb p.2 = d := by
        have := imb_add p.1 p.2
        rw [hp, hk, hp1] at this
        omega
      rw [coeff_proj, if_pos hp2]
    · rw [hφ p.1 hp1, zero_mul, zero_mul]
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp1 : imb p.1 = s
    · have hp2 : imb p.2 ≠ d := by
        intro h2
        have := imb_add p.1 p.2
        rw [hp, hp1, h2] at this
        exact hk (by linarith)
      rw [coeff_proj, if_neg hp2, mul_zero]
    · rw [hφ p.1 hp1, zero_mul]

private lemma proj_recurrence (d : ℤ) :
    C0_pol * proj d B_series + A_pol * proj (d - 1) B_series + B_pol * proj (d + 1) B_series =
      if d = 0 then 1 else 0 := by
  have h1111 : (MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2 * MvPowerSeries.X 3 :
      MvPowerSeries (Fin 4) ℚ) =
      MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 +
        Finsupp.single 2 1 + Finsupp.single 3 1) 1 := by
    simp_rw [MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one]
  have hC0 : ∀ u : Fin 4 →₀ ℕ, imb u ≠ 0 → MvPowerSeries.coeff u C0_pol = 0 := by
    intro u hu
    have hexp : C0_pol = 1 - MvPowerSeries.C (16 : ℚ) * MvPowerSeries.monomial
        (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1) 1 := by
      simp only [C0_pol, e4, h1111]; rfl
    rw [hexp, map_sub, MvPowerSeries.coeff_one, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
    split_ifs <;> simp_all [imb]
  have hA : ∀ u : Fin 4 →₀ ℕ, imb u ≠ 1 → MvPowerSeries.coeff u A_pol = 0 := by
    intro u hu
    have hexp : A_pol = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
        MvPowerSeries.C (4 : ℚ) * MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 -
        MvPowerSeries.C (4 : ℚ) * MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1) 1 := by
      simp only [A_pol, mul_add]
      simp_rw [MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one]
      have hC4 : (4 : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.C 4 := rfl
      rw [← hC4]; ring
    rw [hexp]
    simp only [map_sub, map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_C_mul,
      MvPowerSeries.coeff_monomial]
    split_ifs <;> simp_all [imb]
  have hB : ∀ u : Fin 4 →₀ ℕ, imb u ≠ -1 → MvPowerSeries.coeff u B_pol = 0 := by
    intro u hu
    have hexp : B_pol = MvPowerSeries.X 2 + MvPowerSeries.X 3 -
        MvPowerSeries.C (4 : ℚ) * MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 2 1 + Finsupp.single 3 1) 1 -
        MvPowerSeries.C (4 : ℚ) * MvPowerSeries.monomial (Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1) 1 := by
      simp only [B_pol, mul_add, add_mul]
      simp_rw [MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one]
      have hC4 : (4 : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.C 4 := rfl
      rw [← hC4]; ring
    rw [hexp]
    simp only [map_sub, map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_C_mul,
      MvPowerSeries.coeff_monomial]
    split_ifs <;> simp_all [imb]
  ext k
  rw [map_add, map_add, coeff_mul_shift 0 hC0 d k, coeff_mul_shift 1 hA (d - 1) k,
      coeff_mul_shift (-1) hB (d + 1) k]
  simp only [add_zero, sub_add_cancel, add_neg_cancel_right]
  by_cases hkd : imb k = d
  · rw [if_pos hkd, if_pos hkd, if_pos hkd]
    have hD : C0_pol * B_series + A_pol * B_series + B_pol * B_series = 1 := by
      have : C0_pol * B_series + A_pol * B_series + B_pol * B_series = D_pol * B_series := by
        rw [D_pol_eq_split]; ring
      rw [this, D_pol_mul_B_series]
    have hkD := congr_arg (MvPowerSeries.coeff k) hD
    rw [map_add, map_add] at hkD
    rw [hkD]
    split_ifs with hd0
    · rfl
    · rw [MvPowerSeries.coeff_one, if_neg]
      · simp
      · intro hk0; apply hd0; rw [← hkd, hk0]; simp [imb]
  · rw [if_neg hkd, if_neg hkd, if_neg hkd]
    split_ifs with hd0
    · rw [MvPowerSeries.coeff_one, if_neg]
      · simp
      · intro hk0; apply hkd; rw [hk0, hd0]; simp [imb]
    · simp

private lemma coeff_proj_B_eq_F (n : Fin 4 → ℕ) (hN : n 0 + n 1 = n 2 + n 3) :
    (B n : ℚ) = MvPowerSeries.coeff (toFinsupp n) F_ser := by
  let Δ : MvPowerSeries (Fin 4) ℚ := Δ_sq * F_ser
  have hΔF : Δ * F_ser = 1 := by dsimp [Δ]; rw [mul_assoc, ← pow_two, Δ_sq_mul_F_sq]
  have hΔ_sq : Δ ^ 2 = Δ_sq := by
    calc
      Δ ^ 2 = (Δ_sq * F_ser) ^ 2 := rfl
      _ = Δ_sq * (Δ_sq * F_ser ^ 2) := by ring
      _ = Δ_sq * 1 := by rw [Δ_sq_mul_F_sq]
      _ = Δ_sq := mul_one _
  let U : MvPowerSeries (Fin 4) ℚ := MvPowerSeries.C (2⁻¹ : ℚ) * (C0_pol + Δ)
  have hU_const : MvPowerSeries.constantCoeff U = 1 := by
    have hC0c : MvPowerSeries.constantCoeff C0_pol = 1 := by
      simp [C0_pol, e4, MvPowerSeries.constantCoeff_X]
    have hΔsqc : MvPowerSeries.constantCoeff Δ_sq = 1 := by
      simp [Δ_sq, MvPowerSeries.constantCoeff_X]
    have hFc : MvPowerSeries.constantCoeff F_ser = 1 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
      have h0 : (0 : Fin 4 →₀ ℕ) = toFinsupp (fun _ => 0) := by ext i; simp
      rw [h0, coeff_F_ser (fun _ => 0) rfl]
      simp
    have hΔc : MvPowerSeries.constantCoeff Δ = 1 := by
      dsimp [Δ]; rw [map_mul, hΔsqc, hFc, mul_one]
    dsimp [U]; rw [map_mul, MvPowerSeries.constantCoeff_C, map_add, hC0c, hΔc]; norm_num
  have hUU : U * U⁻¹ = 1 := MvPowerSeries.mul_inv_cancel U (by rw [hU_const]; norm_num)
  have h2U : (2 : MvPowerSeries (Fin 4) ℚ) * U = C0_pol + Δ := by
    dsimp [U]
    have hC2 : (2 : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.C 2 := rfl
    rw [hC2, ← mul_assoc, ← map_mul]
    norm_num
  have hU_quad : U ^ 2 - C0_pol * U + A_pol * B_pol = 0 := by
    have h2 : (4 : MvPowerSeries (Fin 4) ℚ) * (U ^ 2 - C0_pol * U + A_pol * B_pol) =
        Δ ^ 2 - (C0_pol ^ 2 - 4 * A_pol * B_pol) := by
      have : (4 : MvPowerSeries (Fin 4) ℚ) * (U ^ 2 - C0_pol * U + A_pol * B_pol) =
          (2 * U) ^ 2 - 2 * C0_pol * (2 * U) + 4 * A_pol * B_pol := by ring
      rw [this, h2U]
      ring
    rw [hΔ_sq, Δ_sq_eq, sub_self] at h2
    have h4 : (MvPowerSeries.C (4⁻¹ : ℚ)) * (4 : MvPowerSeries (Fin 4) ℚ) = 1 := by
      have : (4 : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.C 4 := rfl
      rw [this, ← map_mul]; norm_num
    calc
      U ^ 2 - C0_pol * U + A_pol * B_pol
          = 1 * (U ^ 2 - C0_pol * U + A_pol * B_pol) := (one_mul _).symm
      _ = (MvPowerSeries.C (4⁻¹ : ℚ) * 4) * (U ^ 2 - C0_pol * U + A_pol * B_pol) := by rw [h4]
      _ = MvPowerSeries.C (4⁻¹ : ℚ) * (4 * (U ^ 2 - C0_pol * U + A_pol * B_pol)) := mul_assoc _ _ _
      _ = MvPowerSeries.C (4⁻¹ : ℚ) * 0 := by rw [h2]
      _ = 0 := mul_zero _
  have hU_lin : 2 * U - C0_pol = Δ := by rw [h2U]; ring
  let g : ℤ → MvPowerSeries (Fin 4) ℚ := fun d =>
    if 0 ≤ d then F_ser * (-A_pol * U⁻¹) ^ d.toNat else F_ser * (-B_pol * U⁻¹) ^ (-d).toNat
  have hg_rec : ∀ d : ℤ, C0_pol * g d + A_pol * g (d - 1) + B_pol * g (d + 1) =
      if d = 0 then 1 else 0 := by
    intro d
    rcases lt_trichotomy d 0 with hd | rfl | hd
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, d = -(m + 1 : ℤ) := ⟨(-d - 1).toNat, by omega⟩
      subst hm
      have h1 : (-(m + 1 : ℤ) - 1) = -((m + 1 : ℕ) + 1 : ℤ) := by omega
      have h2 : (-(m + 1 : ℤ) + 1) = -(m : ℤ) := by omega
      have hneg1 : ¬ (0 : ℤ) ≤ -(m + 1 : ℤ) := by omega
      have hneg2 : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) + 1 : ℤ) := by omega
      dsimp only [g]
      rw [if_neg hneg1, h1, if_neg hneg2, h2]
      have htn1 : (-(-(m + 1 : ℤ))).toNat = m + 1 := by omega
      have htn2 : (-(-((m + 1 : ℕ) + 1 : ℤ))).toNat = m + 2 := by omega
      rw [htn1, htn2]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.cast_zero, neg_zero, le_refl, ↓reduceIte, Int.toNat_zero, pow_zero, mul_one]
        rw [if_neg (by omega), pow_one]
        calc
          C0_pol * (F_ser * (-B_pol * U⁻¹)) + A_pol * (F_ser * (-B_pol * U⁻¹) ^ 2) + B_pol * F_ser
              = F_ser * B_pol * (-C0_pol * (U * U⁻¹) * U⁻¹ + A_pol * B_pol * U⁻¹ ^ 2 + (U * U⁻¹) ^ 2) := by
                rw [hUU]; ring
          _ = F_ser * B_pol * U⁻¹ ^ 2 * (U ^ 2 - C0_pol * U + A_pol * B_pol) := by ring
          _ = 0 := by rw [hU_quad, mul_zero]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hneg3 : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
        rw [if_neg hneg3, if_neg (by omega)]
        have htn3 : (-(-((k + 1 : ℕ) : ℤ))).toNat = k + 1 := by omega
        rw [htn3]
        calc
          C0_pol * (F_ser * (-B_pol * U⁻¹) ^ (k + 1 + 1)) + A_pol * (F_ser * (-B_pol * U⁻¹) ^ (k + 1 + 2)) +
              B_pol * (F_ser * (-B_pol * U⁻¹) ^ (k + 1))
              = F_ser * (-B_pol * U⁻¹) ^ k * (-B_pol * U⁻¹) *
                  (-C0_pol * (U * U⁻¹) * B_pol * U⁻¹ + A_pol * B_pol ^ 2 * U⁻¹ ^ 2 + B_pol * (U * U⁻¹) ^ 2) := by
                rw [hUU]; ring
          _ = F_ser * (-B_pol * U⁻¹) ^ k * (-B_pol * U⁻¹) * B_pol * U⁻¹ ^ 2 *
                (U ^ 2 - C0_pol * U + A_pol * B_pol) := by ring
          _ = 0 := by rw [hU_quad, mul_zero]
    · dsimp only [g]
      have htn1 : (-(-1 : ℤ)).toNat = 1 := by decide
      have htn2 : (1 : ℤ).toNat = 1 := by decide
      rw [if_pos (le_refl 0), Int.toNat_zero, pow_zero, mul_one,
          if_neg (by omega), if_pos (by omega), if_pos rfl,
          show (0 : ℤ) - 1 = -1 by ring, show (0 : ℤ) + 1 = 1 by ring, htn1, htn2, pow_one, pow_one]
      calc
        C0_pol * F_ser + A_pol * (F_ser * (-B_pol * U⁻¹)) + B_pol * (F_ser * (-A_pol * U⁻¹))
            = F_ser * (C0_pol * (U * U⁻¹) - 2 * A_pol * B_pol * U⁻¹) := by rw [hUU]; ring
        _ = F_ser * U⁻¹ * (C0_pol * U - 2 * A_pol * B_pol) := by ring
        _ = F_ser * U⁻¹ * (U * (2 * U - C0_pol) - 2 * (U ^ 2 - C0_pol * U + A_pol * B_pol)) := by ring
        _ = F_ser * U⁻¹ * (U * Δ) := by rw [hU_quad, hU_lin]; ring
        _ = (U * U⁻¹) * (Δ * F_ser) := by ring
        _ = 1 := by rw [hUU, hΔF, one_mul]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = (m + 1 : ℤ) := ⟨(d - 1).toNat, by omega⟩
      have hm1 : (m + 1 : ℤ) - 1 = (m : ℤ) := by omega
      have hm2 : (m + 1 : ℤ) + 1 = (m + 2 : ℤ) := by omega
      dsimp only [g]
      rw [if_pos (by omega), hm1, if_pos (by omega), hm2, if_pos (by omega),
          if_neg (by omega)]
      have htn1 : (m + 1 : ℤ).toNat = m + 1 := by omega
      have htn2 : (m : ℤ).toNat = m := by omega
      have htn3 : (m + 2 : ℤ).toNat = m + 2 := by omega
      rw [htn1, htn2, htn3]
      calc
        C0_pol * (F_ser * (-A_pol * U⁻¹) ^ (m + 1)) + A_pol * (F_ser * (-A_pol * U⁻¹) ^ m) +
            B_pol * (F_ser * (-A_pol * U⁻¹) ^ (m + 2))
            = F_ser * (-A_pol * U⁻¹) ^ m * A_pol *
                  ((U * U⁻¹) ^ 2 - C0_pol * (U * U⁻¹) * U⁻¹ + A_pol * B_pol * U⁻¹ ^ 2) := by
                rw [hUU]; ring
        _ = F_ser * (-A_pol * U⁻¹) ^ m * A_pol * U⁻¹ ^ 2 *
              (U ^ 2 - C0_pol * U + A_pol * B_pol) := by ring
        _ = 0 := by rw [hU_quad, mul_zero]
  let h : ℤ → MvPowerSeries (Fin 4) ℚ := fun d => proj d B_series - g d
  have hh_rec : ∀ d : ℤ, h d = 16 * e4 * h d - A_pol * h (d - 1) - B_pol * h (d + 1) := by
    intro d
    have h0 := congr_arg₂ (· - ·) (proj_recurrence d) (hg_rec d)
    rw [sub_self] at h0
    have h1 : C0_pol * h d + A_pol * h (d - 1) + B_pol * h (d + 1) = 0 := by
      dsimp [h]
      calc
        C0_pol * (proj d B_series - g d) + A_pol * (proj (d - 1) B_series - g (d - 1)) +
            B_pol * (proj (d + 1) B_series - g (d + 1))
            = (C0_pol * proj d B_series + A_pol * proj (d - 1) B_series + B_pol * proj (d + 1) B_series) -
              (C0_pol * g d + A_pol * g (d - 1) + B_pol * g (d + 1)) := by ring
        _ = 0 := h0
    have hC0' : C0_pol = 1 - 16 * e4 := rfl
    rw [hC0', sub_mul, one_mul] at h1
    linear_combination h1
  have hc_e4 : MvPowerSeries.constantCoeff (16 * e4) = 0 := by
    simp [e4, MvPowerSeries.constantCoeff_X]
  have hc_A : MvPowerSeries.constantCoeff A_pol = 0 := by
    simp [A_pol, MvPowerSeries.constantCoeff_X]
  have hc_B : MvPowerSeries.constantCoeff B_pol = 0 := by
    simp [B_pol, MvPowerSeries.constantCoeff_X]
  have hmul0 : ∀ (φ ψ : MvPowerSeries (Fin 4) ℚ) (M : ℕ) (k : Fin 4 →₀ ℕ),
      MvPowerSeries.constantCoeff φ = 0 →
      (∀ k' : Fin 4 →₀ ℕ, ∑ i : Fin 4, k' i < M → MvPowerSeries.coeff k' ψ = 0) →
      ∑ i : Fin 4, k i ≤ M →
      MvPowerSeries.coeff k (φ * ψ) = 0 := by
    intro φ ψ M k hφ hψ hk
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, MvPowerSeries.coeff_zero_eq_constantCoeff, hφ, zero_mul]
    · have hpos : 0 < ∑ i : Fin 4, p.1 i := by
        by_contra hle; push Not at hle; apply hp1; ext i
        have : p.1 i ≤ ∑ j : Fin 4, p.1 j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      have hsum : ∑ i : Fin 4, p.1 i + ∑ i : Fin 4, p.2 i = ∑ i : Fin 4, k i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => DFunLike.congr_fun hp i
      rw [hψ p.2 (by omega), mul_zero]
  have hzero : ∀ M : ℕ, ∀ d : ℤ, ∀ k : Fin 4 →₀ ℕ, ∑ i : Fin 4, k i ≤ M → MvPowerSeries.coeff k (h d) = 0 := by
    intro M
    induction M with
    | zero =>
      intro d k hk
      have hk0 : k = 0 := by
        ext i
        have hle : k i ≤ ∑ j : Fin 4, k j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      rw [hh_rec d, map_sub, map_sub]
      have hmul_zero_at_0 : ∀ φ ψ : MvPowerSeries (Fin 4) ℚ,
          MvPowerSeries.constantCoeff φ = 0 → MvPowerSeries.coeff k (φ * ψ) = 0 := by
        intro φ ψ hφ
        rw [MvPowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hp1 : p.1 = 0 := by
          ext i; have := DFunLike.congr_fun hp i; rw [hk0] at this; simp at this; exact this.1
        rw [hp1, MvPowerSeries.coeff_zero_eq_constantCoeff, hφ, zero_mul]
      rw [hmul_zero_at_0 _ _ hc_e4, hmul_zero_at_0 _ _ hc_A, hmul_zero_at_0 _ _ hc_B]; ring
    | succ M ih =>
      intro d k hk
      rw [hh_rec d, map_sub, map_sub]
      rw [hmul0 _ _ (M + 1) k hc_e4 (fun k' hk' => ih d k' (Nat.lt_succ_iff.mp hk')) hk,
          hmul0 _ _ (M + 1) k hc_A (fun k' hk' => ih (d - 1) k' (Nat.lt_succ_iff.mp hk')) hk,
          hmul0 _ _ (M + 1) k hc_B (fun k' hk' => ih (d + 1) k' (Nat.lt_succ_iff.mp hk')) hk]
      ring
  have hdiff := hzero (∑ i : Fin 4, toFinsupp n i) 0 (toFinsupp n) (le_refl _)
  have hg0 : g 0 = F_ser := by dsimp [g]; simp
  rw [map_sub, sub_eq_zero, hg0] at hdiff
  have himb : imb (toFinsupp n) = 0 := by simp [imb]; omega
  rw [coeff_proj, if_pos himb] at hdiff
  exact hdiff

/-! ### Part 4: Elementary lower bound on central binomial coefficients -/

private lemma four_pow_le_centralBinom_sq (k : ℕ) :
    4 ^ (2 * k) ≤ 4 * (k + 1) * ((2 * k).choose k) ^ 2 := by
  have h1 : 4 ^ (2 * k) ≤ (4 * k + 1) * ((2 * k).choose k) ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsucc := Nat.succ_mul_centralBinom_succ k
      simp only [Nat.centralBinom_eq_two_mul_choose] at hsucc
      have h2 : (2 * k + 2) * (2 * (k + 1)).choose (k + 1) = 4 * (2 * k + 1) * (2 * k).choose k := by
        rw [show 2 * (k + 1) = 2 * k + 2 by ring] at hsucc ⊢
        calc
          (2 * k + 2) * (2 * k + 2).choose (k + 1)
              = 2 * ((k + 1) * (2 * k + 2).choose (k + 1)) := by ring
          _ = 2 * (2 * (2 * k + 1) * (2 * k).choose k) := by rw [hsucc]
          _ = 4 * (2 * k + 1) * (2 * k).choose k := by ring
      have hpos : 0 < (2 * k + 2) ^ 2 := by positivity
      have hineq : (4 * k + 1) * (2 * k + 2) ^ 2 ≤ (4 * k + 5) * (2 * k + 1) ^ 2 := by nlinarith
      have hstep : (2 * k + 2) ^ 2 * 4 ^ (2 * (k + 1)) ≤
          (2 * k + 2) ^ 2 * ((4 * (k + 1) + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2) := by
        calc
          (2 * k + 2) ^ 2 * 4 ^ (2 * (k + 1))
              = 16 * (2 * k + 2) ^ 2 * 4 ^ (2 * k) := by ring
          _ ≤ 16 * (2 * k + 2) ^ 2 * ((4 * k + 1) * ((2 * k).choose k) ^ 2) :=
                mul_le_mul_of_nonneg_left ih (by positivity)
          _ = 16 * ((4 * k + 1) * (2 * k + 2) ^ 2) * ((2 * k).choose k) ^ 2 := by ring
          _ ≤ 16 * ((4 * k + 5) * (2 * k + 1) ^ 2) * ((2 * k).choose k) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hineq (by positivity)) (by positivity)
          _ = (4 * k + 5) * (4 * (2 * k + 1) * (2 * k).choose k) ^ 2 := by ring
          _ = (4 * k + 5) * ((2 * k + 2) * (2 * (k + 1)).choose (k + 1)) ^ 2 := by rw [h2]
          _ = (2 * k + 2) ^ 2 * ((4 * (k + 1) + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left hstep hpos
  calc
    4 ^ (2 * k) ≤ (4 * k + 1) * ((2 * k).choose k) ^ 2 := h1
    _ ≤ 4 * (k + 1) * ((2 * k).choose k) ^ 2 := by gcongr; omega

end

end Helper

/-- The main bound for mo-253782. -/
lemma main_proof : ∃ ε : ℝ, 0 < ε ∧ ∀ (N : ℕ) (n : Fin 4 → ℕ), 1 ≤ N → n 0 + n 1 = N →
    n 2 + n 3 = N → ε * 4 ^ N / N ≤ B n := by
  refine ⟨1 / 32, by norm_num, fun N n hN h01 h23 => ?_⟩
  have hB := coeff_proj_B_eq_F n (by omega)
  have hF := coeff_F_ser n (by omega)
  have hB_nat : (B n : ℝ) = ∑ a ∈ Finset.range (n 0 + 1),
      if a ≤ n 2 ∧ n 0 - a ≤ n 3 then
        ((2 * a).choose a : ℝ) * ((2 * (n 0 - a)).choose (n 0 - a) : ℝ) *
          ((2 * (n 2 - a)).choose (n 2 - a) : ℝ) * ((2 * (n 3 - (n 0 - a))).choose (n 3 - (n 0 - a)) : ℝ)
      else 0 := by
    have hq : (B n : ℚ) = _ := hB.trans hF
    exact_mod_cast hq
  rw [hB_nat]
  have hterm_sq : ∀ a b c d : ℕ, a + b + c + d = N → ∀ M1 M2 : ℕ,
      a ≤ M1 → b ≤ M1 → c ≤ M2 → d ≤ M2 →
      ((4 : ℝ) ^ N) ^ 2 ≤ (16 * (M1 + 1 : ℝ) * (M2 + 1 : ℝ) *
        (((2 * a).choose a : ℝ) * ((2 * b).choose b : ℝ) *
          ((2 * c).choose c : ℝ) * ((2 * d).choose d : ℝ))) ^ 2 := by
    intro a b c d habcd M1 M2 ha hb hc hd
    have ha' : (4 : ℝ) ^ (2 * a) ≤ 4 * (M1 + 1 : ℝ) * ((2 * a).choose a : ℝ) ^ 2 := by
      have hcast : ((4 : ℝ) ^ (2 * a)) ≤ 4 * (a + 1 : ℝ) * ((2 * a).choose a : ℝ) ^ 2 := by
        exact_mod_cast four_pow_le_centralBinom_sq a
      have hM : (a + 1 : ℝ) ≤ M1 + 1 := by exact_mod_cast Nat.succ_le_succ ha
      nlinarith [sq_nonneg ((2 * a).choose a : ℝ)]
    have hb' : (4 : ℝ) ^ (2 * b) ≤ 4 * (M1 + 1 : ℝ) * ((2 * b).choose b : ℝ) ^ 2 := by
      have hcast : ((4 : ℝ) ^ (2 * b)) ≤ 4 * (b + 1 : ℝ) * ((2 * b).choose b : ℝ) ^ 2 := by
        exact_mod_cast four_pow_le_centralBinom_sq b
      have hM : (b + 1 : ℝ) ≤ M1 + 1 := by exact_mod_cast Nat.succ_le_succ hb
      nlinarith [sq_nonneg ((2 * b).choose b : ℝ)]
    have hc' : (4 : ℝ) ^ (2 * c) ≤ 4 * (M2 + 1 : ℝ) * ((2 * c).choose c : ℝ) ^ 2 := by
      have hcast : ((4 : ℝ) ^ (2 * c)) ≤ 4 * (c + 1 : ℝ) * ((2 * c).choose c : ℝ) ^ 2 := by
        exact_mod_cast four_pow_le_centralBinom_sq c
      have hM : (c + 1 : ℝ) ≤ M2 + 1 := by exact_mod_cast Nat.succ_le_succ hc
      nlinarith [sq_nonneg ((2 * c).choose c : ℝ)]
    have hd' : (4 : ℝ) ^ (2 * d) ≤ 4 * (M2 + 1 : ℝ) * ((2 * d).choose d : ℝ) ^ 2 := by
      have hcast : ((4 : ℝ) ^ (2 * d)) ≤ 4 * (d + 1 : ℝ) * ((2 * d).choose d : ℝ) ^ 2 := by
        exact_mod_cast four_pow_le_centralBinom_sq d
      have hM : (d + 1 : ℝ) ≤ M2 + 1 := by exact_mod_cast Nat.succ_le_succ hd
      nlinarith [sq_nonneg ((2 * d).choose d : ℝ)]
    have hpow : ((4 : ℝ) ^ N) ^ 2 = (4 : ℝ) ^ (2 * a) * (4 : ℝ) ^ (2 * b) * (4 : ℝ) ^ (2 * c) * (4 : ℝ) ^ (2 * d) := by
      rw [← pow_mul, mul_comm N 2, ← habcd]
      simp only [mul_add, pow_add]
    rw [hpow]
    calc
      (4 : ℝ) ^ (2 * a) * (4 : ℝ) ^ (2 * b) * (4 : ℝ) ^ (2 * c) * (4 : ℝ) ^ (2 * d)
          ≤ (4 * (M1 + 1 : ℝ) * ((2 * a).choose a : ℝ) ^ 2) *
            (4 * (M1 + 1 : ℝ) * ((2 * b).choose b : ℝ) ^ 2) *
            (4 * (M2 + 1 : ℝ) * ((2 * c).choose c : ℝ) ^ 2) *
            (4 * (M2 + 1 : ℝ) * ((2 * d).choose d : ℝ) ^ 2) := by gcongr
      _ = (16 * (M1 + 1 : ℝ) * (M2 + 1 : ℝ) *
          (((2 * a).choose a : ℝ) * ((2 * b).choose b : ℝ) *
            ((2 * c).choose c : ℝ) * ((2 * d).choose d : ℝ))) ^ 2 := by ring
  have hterm : ∀ a b c d : ℕ, a + b + c + d = N → ∀ M1 M2 : ℕ,
      a ≤ M1 → b ≤ M1 → c ≤ M2 → d ≤ M2 →
      (4 : ℝ) ^ N ≤ 16 * (M1 + 1 : ℝ) * (M2 + 1 : ℝ) *
        (((2 * a).choose a : ℝ) * ((2 * b).choose b : ℝ) *
          ((2 * c).choose c : ℝ) * ((2 * d).choose d : ℝ)) := by
    intro a b c d habcd M1 M2 ha hb hc hd
    have hsq := hterm_sq a b c d habcd M1 M2 ha hb hc hd
    exact le_of_sq_le_sq hsq (by positivity)
  have hgoal_from_bound : ∀ L U M : ℕ,
      U + 1 ≤ n 0 + 1 →
      (∀ a ∈ Finset.Icc L U, a ≤ n 2 ∧ n 0 - a ≤ n 3) →
      ((U + 1 - L : ℕ) : ℝ) = (M + 1 : ℝ) →
      (∀ a ∈ Finset.Icc L U, (4 : ℝ) ^ N ≤ 16 * (M + 1 : ℝ) * (N + 1 : ℝ) *
        (((2 * a).choose a : ℝ) * ((2 * (n 0 - a)).choose (n 0 - a) : ℝ) *
          ((2 * (n 2 - a)).choose (n 2 - a) : ℝ) * ((2 * (n 3 - (n 0 - a))).choose (n 3 - (n 0 - a)) : ℝ))) →
      1 / 32 * (4 : ℝ) ^ N / N ≤ ∑ a ∈ Finset.range (n 0 + 1),
        if a ≤ n 2 ∧ n 0 - a ≤ n 3 then
          ((2 * a).choose a : ℝ) * ((2 * (n 0 - a)).choose (n 0 - a) : ℝ) *
            ((2 * (n 2 - a)).choose (n 2 - a) : ℝ) * ((2 * (n 3 - (n 0 - a))).choose (n 3 - (n 0 - a)) : ℝ)
        else 0 := by
    intro L U M hU hvalid hcard hbd
    have hIcc_sub : Finset.Icc L U ⊆ Finset.range (n 0 + 1) := fun a ha =>
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp ha).2 hU)
    have hnonneg : ∀ a ∈ Finset.range (n 0 + 1), 0 ≤
        if a ≤ n 2 ∧ n 0 - a ≤ n 3 then
          ((2 * a).choose a : ℝ) * ((2 * (n 0 - a)).choose (n 0 - a) : ℝ) *
            ((2 * (n 2 - a)).choose (n 2 - a) : ℝ) * ((2 * (n 3 - (n 0 - a))).choose (n 3 - (n 0 - a)) : ℝ)
        else 0 := fun a _ => by split_ifs <;> positivity
    have hsum_le : ∑ a ∈ Finset.Icc L U,
          (((2 * a).choose a : ℝ) * ((2 * (n 0 - a)).choose (n 0 - a) : ℝ) *
            ((2 * (n 2 - a)).choose (n 2 - a) : ℝ) * ((2 * (n 3 - (n 0 - a))).choose (n 3 - (n 0 - a)) : ℝ)) ≤
        ∑ a ∈ Finset.range (n 0 + 1),
          if a ≤ n 2 ∧ n 0 - a ≤ n 3 then
            ((2 * a).choose a : ℝ) * ((2 * (n 0 - a)).choose (n 0 - a) : ℝ) *
              ((2 * (n 2 - a)).choose (n 2 - a) : ℝ) * ((2 * (n 3 - (n 0 - a))).choose (n 3 - (n 0 - a)) : ℝ)
          else 0 := by
      calc
        ∑ a ∈ Finset.Icc L U, _ = ∑ a ∈ Finset.Icc L U,
            if a ≤ n 2 ∧ n 0 - a ≤ n 3 then
              ((2 * a).choose a : ℝ) * ((2 * (n 0 - a)).choose (n 0 - a) : ℝ) *
                ((2 * (n 2 - a)).choose (n 2 - a) : ℝ) * ((2 * (n 3 - (n 0 - a))).choose (n 3 - (n 0 - a)) : ℝ)
            else 0 := Finset.sum_congr rfl fun a ha => (if_pos (hvalid a ha)).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub (fun a ha _ => hnonneg a ha)
    have hsum_bd : ((Finset.Icc L U).card : ℝ) * (4 : ℝ) ^ N ≤
        16 * (M + 1 : ℝ) * (N + 1 : ℝ) * ∑ a ∈ Finset.Icc L U,
          (((2 * a).choose a : ℝ) * ((2 * (n 0 - a)).choose (n 0 - a) : ℝ) *
            ((2 * (n 2 - a)).choose (n 2 - a) : ℝ) * ((2 * (n 3 - (n 0 - a))).choose (n 3 - (n 0 - a)) : ℝ)) := by
      rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun a ha => hbd a ha
    have hcard_eq : ((Finset.Icc L U).card : ℝ) = (M + 1 : ℝ) := by
      rw [Nat.card_Icc]
      exact hcard
    rw [hcard_eq] at hsum_bd
    have hMpos : (0 : ℝ) < M + 1 := by positivity
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (N + 1 : ℝ) ≤ 2 * N := by
      have : N + 1 ≤ 2 * N := by omega
      exact_mod_cast this
    have h4 : (4 : ℝ) ^ N ≤ 16 * (N + 1 : ℝ) * ∑ a ∈ Finset.Icc L U,
        (((2 * a).choose a : ℝ) * ((2 * (n 0 - a)).choose (n 0 - a) : ℝ) *
          ((2 * (n 2 - a)).choose (n 2 - a) : ℝ) * ((2 * (n 3 - (n 0 - a))).choose (n 3 - (n 0 - a)) : ℝ)) := by
      nlinarith
    have hsum_nn : 0 ≤ ∑ a ∈ Finset.Icc L U,
        (((2 * a).choose a : ℝ) * ((2 * (n 0 - a)).choose (n 0 - a) : ℝ) *
          ((2 * (n 2 - a)).choose (n 2 - a) : ℝ) * ((2 * (n 3 - (n 0 - a))).choose (n 3 - (n 0 - a)) : ℝ)) :=
      Finset.sum_nonneg fun a _ => by positivity
    have h32 : (4 : ℝ) ^ N ≤ 32 * (N : ℝ) * ∑ a ∈ Finset.Icc L U,
        (((2 * a).choose a : ℝ) * ((2 * (n 0 - a)).choose (n 0 - a) : ℝ) *
          ((2 * (n 2 - a)).choose (n 2 - a) : ℝ) * ((2 * (n 3 - (n 0 - a))).choose (n 3 - (n 0 - a)) : ℝ)) := by
      calc
        (4 : ℝ) ^ N ≤ 16 * (N + 1 : ℝ) * _ := h4
        _ ≤ 16 * (2 * N) * _ := by gcongr
        _ = 32 * (N : ℝ) * _ := by ring
    calc
      1 / 32 * (4 : ℝ) ^ N / N ≤ ∑ a ∈ Finset.Icc L U, _ := by
        rw [div_le_iff₀ hNpos]
        linarith
      _ ≤ _ := hsum_le
  by_cases h02 : n 0 ≤ n 2
  · by_cases h03 : n 0 ≤ n 3
    · refine hgoal_from_bound 0 (n 0) (n 0) (le_refl _)
        (fun a ha => by rw [Finset.mem_Icc] at ha; exact ⟨by omega, by omega⟩)
        (by simp) (fun a ha => ?_)
      rw [Finset.mem_Icc] at ha
      exact hterm a (n 0 - a) (n 2 - a) (n 3 - (n 0 - a)) (by omega) (n 0) N
        (by omega) (by omega) (by omega) (by omega)
    · refine hgoal_from_bound (n 0 - n 3) (n 0) (n 3) (le_refl _)
        (fun a ha => by rw [Finset.mem_Icc] at ha; exact ⟨by omega, by omega⟩)
        (by exact_mod_cast (by omega : n 0 + 1 - (n 0 - n 3) = n 3 + 1)) (fun a ha => ?_)
      rw [Finset.mem_Icc] at ha
      have hbd := hterm (n 0 - a) (n 3 - (n 0 - a)) a (n 2 - a) (by omega) (n 3) N
        (by omega) (by omega) (by omega) (by omega)
      linarith [hbd]
  · by_cases h21 : n 2 ≤ n 1
    · refine hgoal_from_bound 0 (n 2) (n 2) (by omega)
        (fun a ha => by rw [Finset.mem_Icc] at ha; exact ⟨by omega, by omega⟩)
        (by simp) (fun a ha => ?_)
      rw [Finset.mem_Icc] at ha
      have hbd := hterm a (n 2 - a) (n 0 - a) (n 3 - (n 0 - a)) (by omega) (n 2) N
        (by omega) (by omega) (by omega) (by omega)
      linarith [hbd]
    · refine hgoal_from_bound (n 0 - n 3) (n 2) (n 1) (by omega)
        (fun a ha => by rw [Finset.mem_Icc] at ha; exact ⟨by omega, by omega⟩)
        (by exact_mod_cast (by omega : n 2 + 1 - (n 0 - n 3) = n 1 + 1)) (fun a ha => ?_)
      rw [Finset.mem_Icc] at ha
      have hbd := hterm (n 2 - a) (n 3 - (n 0 - a)) a (n 0 - a) (by omega) (n 1) N
        (by omega) (by omega) (by omega) (by omega)
      linarith [hbd]

end OMA.S_mo_253782

theorem OMA.solution : type_of% @OMA.S_mo_253782.main :=
  OMA.S_mo_253782.main_proof
