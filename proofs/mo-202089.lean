import OMAStatements.S_mo_202089

open OMA.S_mo_202089

namespace OMA_mo_202089

private lemma card_eq_sum_col {m n : ℕ} (E : Finset (Fin m × Fin n)) :
    E.card = ∑ c : Fin n, (E.filter (fun p => p.2 = c)).card := by
  have h : E = Finset.univ.biUnion (fun c : Fin n => E.filter (fun p => p.2 = c)) := by
    ext p
    simp
  conv_lhs => rw [h]
  rw [Finset.card_biUnion]
  intro c₁ _ c₂ _ hne
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
  simp only [Finset.mem_filter] at hp₁ hp₂
  exact hp₁.2.symm.trans hp₂.2

private lemma card_eq_sum_row {m n : ℕ} (E : Finset (Fin m × Fin n)) :
    E.card = ∑ r : Fin m, (E.filter (fun p => p.1 = r)).card := by
  have h : E = Finset.univ.biUnion (fun r : Fin m => E.filter (fun p => p.1 = r)) := by
    ext p
    simp
  conv_lhs => rw [h]
  rw [Finset.card_biUnion]
  intro r₁ _ r₂ _ hne
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
  simp only [Finset.mem_filter] at hp₁ hp₂
  exact hp₁.2.symm.trans hp₂.2

private lemma card_colFilter_eq_colSet {m n : ℕ} (E : Finset (Fin m × Fin n)) (c : Fin n) :
    (E.filter (fun p => p.2 = c)).card =
      (Finset.univ.filter (fun r : Fin m => (r, c) ∈ E)).card := by
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    simpa [← hp.2] using hp.1
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨(r, c), by simp [hr], rfl⟩

private lemma part1_upper (m n t : ℕ) (ht : 1 ≤ t) (E : Finset (Fin m × Fin n))
    (hcard : m * (t - 1) < E.card) : HasSubboard E 1 t := by
  by_contra hno
  have hrow : ∀ r : Fin m, (E.filter (fun p => p.1 = r)).card ≤ t - 1 := by
    intro r
    by_contra hgt
    have hge : t ≤ (E.filter (fun p => p.1 = r)).card := by omega
    let B0 : Finset (Fin n) := (E.filter (fun p => p.1 = r)).image Prod.snd
    have hB0card : B0.card = (E.filter (fun p => p.1 = r)).card := by
      refine Finset.card_image_of_injOn ?_
      intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq (by omega : t ≤ B0.card)
    refine hno ⟨{r}, B, by simp, hBcard, ?_⟩
    intro p hp
    simp only [Finset.mem_product, Finset.mem_singleton] at hp
    have hb : p.2 ∈ B0 := hBsub hp.2
    simp only [B0, Finset.mem_image, Finset.mem_filter] at hb
    obtain ⟨q, ⟨hqE, hq1⟩, hq2⟩ := hb
    have hpq : p = q := Prod.ext (hp.1.trans hq1.symm) hq2.symm
    exact hpq ▸ hqE
  have hsum : E.card ≤ m * (t - 1) := by
    rw [card_eq_sum_row]
    calc ∑ r : Fin m, (E.filter (fun p => p.1 = r)).card
        ≤ ∑ _r : Fin m, (t - 1) := Finset.sum_le_sum fun r _ => hrow r
      _ = m * (t - 1) := by simp
  omega

private lemma part1_sharp (m n t : ℕ) (ht : 1 ≤ t) (htn : t ≤ n) :
    ∃ E : Finset (Fin m × Fin n), E.card = m * (t - 1) ∧ ¬ HasSubboard E 1 t := by
  let B0 : Finset (Fin n) := Finset.univ.filter (fun c : Fin n => c.1 < t - 1)
  have hB0 : B0.card = t - 1 := by
    have hbij : (Finset.univ : Finset (Fin (t - 1))).card = B0.card := by
      refine Finset.card_bij (fun i _ => (⟨i.1, by omega⟩ : Fin n)) ?_ ?_ ?_
      · intro i _
        simp [B0, i.2]
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro c hc
        simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact ⟨⟨c.1, hc⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simpa using hbij.symm
  refine ⟨(Finset.univ : Finset (Fin m)) ×ˢ B0, ?_, ?_⟩
  · simp [Finset.card_product, hB0]
  · rintro ⟨A, B, hA, hB, hAB⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hsub : B ⊆ B0 := by
      intro b hb
      have hmem := hAB (Finset.mk_mem_product ha hb)
      exact (Finset.mem_product.mp hmem).2
    have hle := Finset.card_le_card hsub
    omega

private lemma kst_double_count {m n s t : ℕ} (ht : 1 ≤ t)
    (E : Finset (Fin m × Fin n)) (hno : ¬ HasSubboard E s t) :
    ∑ c : Fin n, Nat.choose ((E.filter (fun p => p.2 = c)).card) s ≤
      (t - 1) * Nat.choose m s := by
  let P : Finset (Finset (Fin m) × Fin n) :=
    ((Finset.univ : Finset (Fin m)).powersetCard s ×ˢ (Finset.univ : Finset (Fin n))).filter
      (fun q => ∀ r ∈ q.1, (r, q.2) ∈ E)
  have hP_col : P.card = ∑ c : Fin n, Nat.choose ((E.filter (fun p => p.2 = c)).card) s := by
    have hU : P = Finset.univ.biUnion (fun c : Fin n => P.filter (fun q => q.2 = c)) := by
      ext q
      simp
    conv_lhs => rw [hU]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [card_colFilter_eq_colSet, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
      · intro q hq
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
          Finset.mem_univ, and_true, Finset.subset_univ, true_and] at hq ⊢
        refine ⟨fun r hr => ?_, hq.1.1⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hq.2 ▸ hq.1.2 r hr
      · intro q₁ hq₁ q₂ hq₂ h
        simp only [Finset.mem_filter] at hq₁ hq₂
        exact Prod.ext h (hq₁.2.trans hq₂.2.symm)
      · intro A hA
        simp only [Finset.mem_powersetCard] at hA
        refine ⟨(A, c), ?_, rfl⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
          Finset.mem_univ, and_true, Finset.subset_univ, true_and]
        exact ⟨hA.2, fun r hr => (Finset.mem_filter.mp (hA.1 hr)).2⟩
    · intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => hne ?_
      simp only [Finset.mem_filter] at hq₁ hq₂
      exact hq₁.2.symm.trans hq₂.2
  have hP_row : P.card ≤ (t - 1) * Nat.choose m s := by
    have hU : P = ((Finset.univ : Finset (Fin m)).powersetCard s).biUnion
        (fun A => P.filter (fun q => q.1 = A)) := by
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hq
        have hq1 : q.1 ∈ (Finset.univ : Finset (Fin m)).powersetCard s := by
          simp only [P, Finset.mem_filter, Finset.mem_product] at hq
          exact hq.1.1
        exact ⟨q.1, hq1, hq, rfl⟩
      · rintro ⟨_, _, hq, _⟩
        exact hq
    rw [hU, Finset.card_biUnion]
    · calc ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
              (P.filter (fun q => q.1 = A)).card
          ≤ ∑ _A ∈ (Finset.univ : Finset (Fin m)).powersetCard s, (t - 1) := by
            refine Finset.sum_le_sum fun A hA => ?_
            have hAs : A.card = s := (Finset.mem_powersetCard.mp hA).2
            let BA : Finset (Fin n) := Finset.univ.filter (fun c : Fin n => ∀ r ∈ A, (r, c) ∈ E)
            have hcard : (P.filter (fun q => q.1 = A)).card = BA.card := by
              refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
              · intro q hq
                simp only [P, BA, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
                exact fun r hr => hq.1.2 r (hq.2.symm ▸ hr)
              · intro q₁ hq₁ q₂ hq₂ h
                simp only [Finset.mem_filter] at hq₁ hq₂
                exact Prod.ext (hq₁.2.trans hq₂.2.symm) h
              · intro c hc
                simp only [BA, Finset.mem_filter, Finset.mem_univ, true_and] at hc
                refine ⟨(A, c), ?_, rfl⟩
                simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
                exact ⟨hA, hc⟩
            rw [hcard]
            by_contra hgt
            have hge : t ≤ BA.card := by omega
            obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hge
            refine hno ⟨A, B, hAs, hBcard, ?_⟩
            intro p hp
            simp only [Finset.mem_product] at hp
            have hbc := (Finset.mem_filter.mp (hBsub hp.2)).2
            exact hbc p.1 hp.1
        _ = (t - 1) * Nat.choose m s := by
            simp [Finset.card_powersetCard, mul_comm]
    · intro A₁ _ A₂ _ hne
      refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => hne ?_
      simp only [Finset.mem_filter] at hq₁ hq₂
      exact hq₁.2.symm.trans hq₂.2
  omega

private lemma max_sub_pow_le_factorial_mul_choose {k s : ℕ} (hs : 1 ≤ s) :
    (max ((k : ℝ) - ((s : ℝ) - 1)) 0) ^ s ≤ (s.factorial : ℝ) * (Nat.choose k s : ℝ) := by
  by_cases hks : k < s
  · have hle : (k : ℝ) - ((s : ℝ) - 1) ≤ 0 := by
      have : (k : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hks
      linarith
    rw [max_eq_right hle, zero_pow (by omega : s ≠ 0)]
    positivity
  · have hsk : s ≤ k := Nat.le_of_not_lt hks
    have hge : 0 ≤ (k : ℝ) - ((s : ℝ) - 1) := by
      have : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsk
      linarith
    rw [max_eq_left hge]
    have hnat : (k - (s - 1)) ^ s ≤ s.factorial * Nat.choose k s := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      calc (k - (s - 1)) ^ s
          = ∏ _i ∈ Finset.range s, (k - (s - 1)) := by simp
        _ ≤ ∏ i ∈ Finset.range s, (k - i) :=
            Finset.prod_le_prod' fun i hi =>
              Nat.sub_le_sub_left (by simp only [Finset.mem_range] at hi; omega) k
    have hreal : ((k - (s - 1) : ℕ) : ℝ) ^ s ≤ (s.factorial : ℝ) * (Nat.choose k s : ℝ) := by
      exact_mod_cast hnat
    have hcast : ((k - (s - 1) : ℕ) : ℝ) = (k : ℝ) - ((s : ℝ) - 1) := by
      rw [Nat.cast_sub (by omega : s - 1 ≤ k), Nat.cast_sub hs]
      push_cast
      ring
    rwa [hcast] at hreal

private lemma factorial_mul_choose_le_pow (m s : ℕ) :
    s.factorial * Nat.choose m s ≤ m ^ s := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  calc ∏ i ∈ Finset.range s, (m - i)
      ≤ ∏ _i ∈ Finset.range s, m := Finset.prod_le_prod' fun i _ => Nat.sub_le m i
    _ = m ^ s := by simp

private lemma kst_real_bound {m n s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (E : Finset (Fin m × Fin n)) (hno : ¬ HasSubboard E s t) :
    (E.card : ℝ) ≤
      ((t : ℝ) - 1) ^ (1 / (s : ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - 1 / (s : ℝ)) +
        ((s : ℝ) - 1) * (n : ℝ) := by
  have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hs1 : (0 : ℝ) ≤ (s : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hterm1 :
      0 ≤ ((t : ℝ) - 1) ^ (1 / (s : ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - 1 / (s : ℝ)) := by
    positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hE : E = ∅ := by
      ext ⟨_, c⟩
      exact Fin.elim0 c
    simp only [hE, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
    simpa using hterm1
  · by_cases htriv : (E.card : ℝ) ≤ ((s : ℝ) - 1) * (n : ℝ)
    · linarith
    · have hLpos : 0 < (E.card : ℝ) - ((s : ℝ) - 1) * (n : ℝ) := by linarith
      let d : Fin n → ℕ := fun c => (E.filter (fun p => p.2 = c)).card
      let x : Fin n → ℝ := fun c => max ((d c : ℝ) - ((s : ℝ) - 1)) 0
      have hx_nonneg : ∀ c : Fin n, 0 ≤ x c := fun c => le_max_right _ _
      have hsum_d : (E.card : ℝ) = ∑ c : Fin n, (d c : ℝ) := by
        exact_mod_cast card_eq_sum_col E
      have hL_le_sum : (E.card : ℝ) - ((s : ℝ) - 1) * (n : ℝ) ≤ ∑ c : Fin n, x c := by
        have h1 : (E.card : ℝ) - ((s : ℝ) - 1) * (n : ℝ) =
            ∑ c : Fin n, ((d c : ℝ) - ((s : ℝ) - 1)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← hsum_d, mul_comm]
        rw [h1]
        exact Finset.sum_le_sum fun c _ => le_max_left _ _
      have hsum_pow : ∑ c : Fin n, x c ^ s ≤ ((t : ℝ) - 1) * (m : ℝ) ^ s := by
        have hdc := kst_double_count ht E hno
        have hdcR : (∑ c : Fin n, (Nat.choose (d c) s : ℝ)) ≤
            ((t : ℝ) - 1) * (Nat.choose m s : ℝ) := by
          have h1 : ((∑ c : Fin n, Nat.choose (d c) s : ℕ) : ℝ) ≤
              (((t - 1) * Nat.choose m s : ℕ) : ℝ) := by exact_mod_cast hdc
          push_cast [Nat.cast_sub ht] at h1
          exact h1
        have hfac : (s.factorial : ℝ) * (Nat.choose m s : ℝ) ≤ (m : ℝ) ^ s := by
          exact_mod_cast factorial_mul_choose_le_pow m s
        calc ∑ c : Fin n, x c ^ s
            ≤ ∑ c : Fin n, (s.factorial : ℝ) * (Nat.choose (d c) s : ℝ) :=
              Finset.sum_le_sum fun c _ => max_sub_pow_le_factorial_mul_choose hs
          _ = (s.factorial : ℝ) * ∑ c : Fin n, (Nat.choose (d c) s : ℝ) := by
              rw [Finset.mul_sum]
          _ ≤ (s.factorial : ℝ) * (((t : ℝ) - 1) * (Nat.choose m s : ℝ)) :=
              mul_le_mul_of_nonneg_left hdcR (by positivity)
          _ = ((t : ℝ) - 1) * ((s.factorial : ℝ) * (Nat.choose m s : ℝ)) := by ring
          _ ≤ ((t : ℝ) - 1) * (m : ℝ) ^ s :=
              mul_le_mul_of_nonneg_left hfac ht1
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hjensen : (∑ c : Fin n, x c) ^ s ≤ (n : ℝ) ^ (s - 1) * ∑ c : Fin n, x c ^ s := by
        have hconv := (convexOn_pow s).map_sum_le
          (t := (Finset.univ : Finset (Fin n)))
          (w := fun _ => (1 : ℝ) / (n : ℝ))
          (p := x)
          (fun _ _ => by positivity)
          (by simp [hnR.ne'])
          (fun c _ => hx_nonneg c)
        simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
        have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : 0 ≤ (n : ℝ) ^ s)
        have hLHS : (n : ℝ) ^ s * ((1 / (n : ℝ) * ∑ c : Fin n, x c) ^ s) =
            (∑ c : Fin n, x c) ^ s := by
          rw [← mul_pow, ← mul_assoc, mul_one_div_cancel hnR.ne', one_mul]
        have hRHS : (n : ℝ) ^ s * (1 / (n : ℝ) * ∑ c : Fin n, x c ^ s) =
            (n : ℝ) ^ (s - 1) * ∑ c : Fin n, x c ^ s := by
          have hs_eq : (n : ℝ) ^ s = (n : ℝ) ^ (s - 1) * (n : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel hs]
          rw [hs_eq]
          field_simp [hnR.ne']
        linarith
      have hpow_ineq :
          ((E.card : ℝ) - ((s : ℝ) - 1) * (n : ℝ)) ^ s ≤
            ((t : ℝ) - 1) * (m : ℝ) ^ s * (n : ℝ) ^ (s - 1) := by
        calc ((E.card : ℝ) - ((s : ℝ) - 1) * (n : ℝ)) ^ s
            ≤ (∑ c : Fin n, x c) ^ s :=
              pow_le_pow_left₀ (le_of_lt hLpos) hL_le_sum s
          _ ≤ (n : ℝ) ^ (s - 1) * ∑ c : Fin n, x c ^ s := hjensen
          _ ≤ (n : ℝ) ^ (s - 1) * (((t : ℝ) - 1) * (m : ℝ) ^ s) :=
              mul_le_mul_of_nonneg_left hsum_pow (by positivity)
          _ = ((t : ℝ) - 1) * (m : ℝ) ^ s * (n : ℝ) ^ (s - 1) := by ring
      have hrpow := Real.rpow_le_rpow (by positivity) hpow_ineq
        (by positivity : (0 : ℝ) ≤ 1 / (s : ℝ))
      have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
      have hL_simp :
          (((E.card : ℝ) - ((s : ℝ) - 1) * (n : ℝ)) ^ s) ^ (1 / (s : ℝ)) =
            (E.card : ℝ) - ((s : ℝ) - 1) * (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hLpos),
          mul_one_div_cancel hspos.ne', Real.rpow_one]
      have hR_simp :
          (((t : ℝ) - 1) * (m : ℝ) ^ s * (n : ℝ) ^ (s - 1)) ^ (1 / (s : ℝ)) =
            ((t : ℝ) - 1) ^ (1 / (s : ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - 1 / (s : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow ht1 (by positivity)]
        have hm_simp : ((m : ℝ) ^ s) ^ (1 / (s : ℝ)) = (m : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m),
            mul_one_div_cancel hspos.ne', Real.rpow_one]
        have hn_simp : ((n : ℝ) ^ (s - 1)) ^ (1 / (s : ℝ)) = (n : ℝ) ^ (1 - 1 / (s : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
          congr 1
          rw [Nat.cast_sub hs]
          push_cast
          field_simp [hspos.ne']
        rw [hm_simp, hn_simp]
      linarith

private lemma kst_symm_bound {m n s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (E : Finset (Fin m × Fin n)) (hno : ¬ HasSubboard E s t) :
    (E.card : ℝ) ≤
      ((s : ℝ) - 1) ^ (1 / (t : ℝ)) * (n : ℝ) * (m : ℝ) ^ (1 - 1 / (t : ℝ)) +
        ((t : ℝ) - 1) * (m : ℝ) := by
  let E' : Finset (Fin n × Fin m) := E.image Prod.swap
  have hcard : E'.card = E.card :=
    Finset.card_image_of_injective E Prod.swap_injective
  have hno' : ¬ HasSubboard E' t s := by
    rintro ⟨A, B, hA, hB, hAB⟩
    refine hno ⟨B, A, hB, hA, ?_⟩
    intro p hp
    have hmem : p.swap ∈ E' := hAB (Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).2,
      (Finset.mem_product.mp hp).1⟩)
    simp only [E', Finset.mem_image] at hmem
    obtain ⟨q, hq, hqp⟩ := hmem
    have : p = q := by
      have := congrArg Prod.swap hqp
      simpa using this.symm
    exact this ▸ hq
  have h := kst_real_bound ht hs E' hno'
  rwa [hcard] at h

private lemma two_mul_choose_two_real (k : ℕ) :
    2 * (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  rcases k with _ | k
  · simp
  · have hnat : 2 * Nat.choose (k + 1) 2 = (k + 1) * k := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ (k + 1) * k := by
        simpa [mul_comm] using Nat.even_mul_pred_self (k + 1) |> Even.two_dvd
      exact Nat.mul_div_cancel' heven
    have hreal : (2 : ℝ) * (Nat.choose (k + 1) 2 : ℝ) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
      exact_mod_cast hnat
    rw [hreal]
    push_cast
    ring

private lemma reiman_bound (m n : ℕ) (hn : 0 < n)
    (E : Finset (Fin m × Fin n)) (hno : ¬ HasSubboard E 2 2) :
    (E.card : ℝ) ≤
      ((n : ℝ) / 2) * (1 + Real.sqrt (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ))) := by
  let d : Fin n → ℕ := fun c => (E.filter (fun p => p.2 = c)).card
  have hdc := kst_double_count (show 1 ≤ 2 by omega) E hno
  simp only [Nat.reduceSub, one_mul] at hdc
  have hdcR : ∑ c : Fin n, (d c : ℝ) * ((d c : ℝ) - 1) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    have h1 : (2 : ℝ) * ∑ c : Fin n, (Nat.choose (d c) 2 : ℝ) ≤
        (2 : ℝ) * (Nat.choose m 2 : ℝ) := by
      have h0 : (∑ c : Fin n, (Nat.choose (d c) 2 : ℝ)) ≤ (Nat.choose m 2 : ℝ) := by
        exact_mod_cast hdc
      linarith
    rw [Finset.mul_sum] at h1
    simp_rw [two_mul_choose_two_real] at h1
    exact h1
  have hsum_d : (E.card : ℝ) = ∑ c : Fin n, (d c : ℝ) := by
    exact_mod_cast card_eq_sum_col E
  have hsq_sub : ∑ c : Fin n, (d c : ℝ) ^ 2 - (E.card : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    have hrewrite : ∑ c : Fin n, (d c : ℝ) * ((d c : ℝ) - 1) =
        ∑ c : Fin n, (d c : ℝ) ^ 2 - (E.card : ℝ) := by
      rw [hsum_d, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    linarith
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcs : (E.card : ℝ) ^ 2 ≤ (n : ℝ) * ∑ c : Fin n, (d c : ℝ) ^ 2 := by
    have hnn : 0 ≤ ∑ c : Fin n, ((n : ℝ) * (d c : ℝ) - (E.card : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ c : Fin n, ((n : ℝ) * (d c : ℝ) - (E.card : ℝ)) ^ 2 =
        (n : ℝ) * ((n : ℝ) * ∑ c : Fin n, (d c : ℝ) ^ 2 - (E.card : ℝ) ^ 2) := by
      have h1 : ∀ c : Fin n, ((n : ℝ) * (d c : ℝ) - (E.card : ℝ)) ^ 2 =
          (n : ℝ) ^ 2 * (d c : ℝ) ^ 2 - 2 * (n : ℝ) * (E.card : ℝ) * (d c : ℝ) +
            (E.card : ℝ) ^ 2 := fun c => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hsum_d]
      ring
    nlinarith
  have hquad : (E.card : ℝ) ^ 2 - (n : ℝ) * (E.card : ℝ) ≤
      (n : ℝ) * (m : ℝ) * ((m : ℝ) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hsq_sub (le_of_lt hnR)
    linarith
  have hm_nonneg : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    rcases m with _ | m
    · simp
    · simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      positivity
  have hrad_nonneg : 0 ≤ 1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ) := by
    have : 0 ≤ 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ) := by
      rw [mul_assoc]
      exact div_nonneg (mul_nonneg (by norm_num) hm_nonneg) (le_of_lt hnR)
    linarith
  let R : ℝ := Real.sqrt (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ))
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = 1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ) :=
    Real.sq_sqrt hrad_nonneg
  have hsq_le : (2 * (E.card : ℝ) - (n : ℝ)) ^ 2 ≤ ((n : ℝ) * R) ^ 2 := by
    have hRHS : ((n : ℝ) * R) ^ 2 = (n : ℝ) ^ 2 + 4 * (n : ℝ) * (m : ℝ) * ((m : ℝ) - 1) := by
      rw [mul_pow, hR_sq]
      field_simp [hnR.ne']
    rw [hRHS]
    linarith
  have hlin : 2 * (E.card : ℝ) - (n : ℝ) ≤ (n : ℝ) * R := by
    nlinarith [mul_nonneg (le_of_lt hnR) hR_nonneg]
  change (E.card : ℝ) ≤ ((n : ℝ) / 2) * (1 + R)
  linarith

private lemma fano_upper (E : Finset (Fin 7 × Fin 7)) (hcard : 22 ≤ E.card) :
    HasSubboard E 2 2 := by
  by_contra hno
  have h := reiman_bound 7 7 (by omega) E hno
  push_cast at h
  have hrad : (1 + 4 * (7 : ℝ) * ((7 : ℝ) - 1) / (7 : ℝ)) = 5 ^ 2 := by norm_num
  rw [hrad, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)] at h
  have hE : (22 : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hcard
  linarith

private def fano : Finset (Fin 7 × Fin 7) :=
  Finset.univ.filter (fun p => (p.2.1 + 7 - p.1.1) % 7 ∈ ({0, 1, 3} : Finset ℕ))

private lemma fano_card : fano.card = 21 := by decide

private lemma fano_row_inter :
    ∀ r₁ r₂ : Fin 7, r₁ ≠ r₂ →
      (Finset.univ.filter (fun c : Fin 7 => (r₁, c) ∈ fano ∧ (r₂, c) ∈ fano)).card ≤ 1 := by
  decide

private lemma fano_no_subboard : ¬ HasSubboard fano 2 2 := by
  rintro ⟨A, B, hA, hB, hAB⟩
  obtain ⟨r₁, r₂, hne, rfl⟩ := Finset.card_eq_two.mp hA
  have hsub : B ⊆ Finset.univ.filter (fun c : Fin 7 => (r₁, c) ∈ fano ∧ (r₂, c) ∈ fano) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hAB (Finset.mem_product.mpr ⟨by simp, hc⟩),
      hAB (Finset.mem_product.mpr ⟨by simp, hc⟩)⟩
  have hle := (Finset.card_le_card hsub).trans (fano_row_inter r₁ r₂ hne)
  omega

end OMA_mo_202089

theorem OMA.solution : type_of% @OMA.S_mo_202089.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n t ht htn
    exact ⟨OMA_mo_202089.part1_upper m n t ht, OMA_mo_202089.part1_sharp m n t ht htn⟩
  · intro m n s t hs ht E hno
    exact ⟨OMA_mo_202089.kst_double_count ht E hno,
      OMA_mo_202089.kst_real_bound hs ht E hno,
      OMA_mo_202089.kst_symm_bound hs ht E hno⟩
  · exact OMA_mo_202089.reiman_bound
  · exact ⟨OMA_mo_202089.fano_upper,
      ⟨OMA_mo_202089.fano, OMA_mo_202089.fano_card, OMA_mo_202089.fano_no_subboard⟩⟩
