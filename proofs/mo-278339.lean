import OMAStatements.S_mo_278339
import Mathlib

open OMA.S_mo_278339 in
theorem OMA.solution : type_of% @OMA.S_mo_278339.main := by
  intro r l k t hr hrk hkl ht htr
  -- general lower bound
  have lower : ∀ D U V, Regular r l k D → Maximal r l D U V →
      max 1 (l - U.card * (l - k)) ≤ V.card := by
    intro D U V hreg hmax
    obtain ⟨hUsub, -, hVne, hVdef, -⟩ := hmax
    have hsub : U.biUnion D ⊆ Finset.range l :=
      Finset.biUnion_subset.2 fun i hi => (hreg i (hUsub hi)).1
    have hcard : (U.biUnion D).card ≤ U.card * (l - k) := by
      calc (U.biUnion D).card ≤ ∑ i ∈ U, (D i).card := Finset.card_biUnion_le
        _ = ∑ _i ∈ U, (l - k) := Finset.sum_congr rfl fun i hi => (hreg i (hUsub hi)).2
        _ = U.card * (l - k) := by rw [Finset.sum_const, smul_eq_mul]
    have hV := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_range, ← hVdef] at hV
    have h1 : 1 ≤ V.card := Finset.card_pos.2 hVne
    generalize U.card * (l - k) = P at *
    omega
  refine ⟨fun D U V hreg hmax hU => ?_, ?_⟩
  · have := lower D U V hreg hmax
    rw [hU] at this
    unfold bound
    rw [hU]
    exact Nat.mul_le_mul_left t this
  · set m := l - k with hm
    have hm1 : 1 ≤ m := by omega
    have hml : m ≤ l - 1 := by omega
    set a : ℕ → ℕ := fun i => if i < t then min (i * m) (l - 1 - m) else l - m with ha
    set D : ℕ → Finset ℕ := fun i => Finset.Ico (a i) (a i + m) with hD
    set U : Finset ℕ := Finset.range t with hU
    set V : Finset ℕ := Finset.range l \ U.biUnion D with hV
    have hat : ∀ i, i < t → a i ≤ l - 1 - m := by
      intro i hi
      simp only [ha, if_pos hi]
      exact min_le_right _ _
    have hreg : Regular r l k D := by
      intro i _
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [hD, Finset.mem_Ico] at hj
        rw [Finset.mem_range]
        by_cases hi : i < t
        · have := hat i hi
          omega
        · simp only [ha, if_neg hi] at hj
          omega
      · simp only [hD, Nat.card_Ico]
        omega
    have hlast : l - 1 ∈ V := by
      simp only [hV, Finset.mem_sdiff, Finset.mem_range, Finset.mem_biUnion, hU, hD,
        Finset.mem_Ico, not_exists, not_and]
      refine ⟨by omega, fun i hi h1 => ?_⟩
      have := hat i hi
      omega
    have hVsub : V ⊆ Finset.Ico (min (t * m) (l - 1)) l := by
      intro j hj
      simp only [hV, Finset.mem_sdiff, Finset.mem_range, Finset.mem_biUnion, hU, hD,
        Finset.mem_Ico, not_exists, not_and] at hj
      obtain ⟨hjl, hj⟩ := hj
      rw [Finset.mem_Ico]
      refine ⟨?_, hjl⟩
      by_contra hlt
      push_neg at hlt
      have hjt : j < t * m := lt_of_lt_of_le (lt_min_iff.1 hlt).1 le_rfl
      have hjl1 : j < l - 1 := (lt_min_iff.1 hlt).2
      have hi : j / m < t := (Nat.div_lt_iff_lt_mul (by omega)).2 hjt
      have hq1 : j / m * m ≤ j := Nat.div_mul_le_self j m
      have hq2 : j < j / m * m + m := by
        have h1 := Nat.div_add_mod j m
        have h2 := Nat.mod_lt j (show 0 < m by omega)
        rw [mul_comm] at h1
        omega
      apply hj (j / m) hi
      · simp only [ha, if_pos hi]
        generalize j / m * m = q at *
        omega
      · simp only [ha, if_pos hi]
        generalize j / m * m = q at *
        omega
    have hmaxl : Maximal r l D U V := by
      refine ⟨?_, ?_, ⟨l - 1, hlast⟩, rfl, ?_⟩
      · intro i hi
        rw [hU, Finset.mem_range] at hi
        rw [Finset.mem_range]
        omega
      · exact ⟨0, by rw [hU, Finset.mem_range]; exact ht⟩
      · intro i _ hdisj
        by_contra hiU
        rw [hU, Finset.mem_range] at hiU
        have hmem : l - 1 ∈ D i := by
          simp only [hD, Finset.mem_Ico, ha, if_neg hiU]
          omega
        exact Finset.disjoint_left.1 hdisj hmem hlast
    have hUc : U.card = t := Finset.card_range t
    have hlow := lower D U V hreg hmaxl
    have hup : V.card ≤ l - min (t * m) (l - 1) := by
      have := Finset.card_le_card hVsub
      rwa [Nat.card_Ico] at this
    refine ⟨D, U, V, hreg, hmaxl, hUc, ?_⟩
    unfold bound
    rw [hUc] at hlow ⊢
    rw [← hm]
    have hVeq : V.card = max 1 (l - t * m) := by
      generalize t * m = P at *
      omega
    rw [hVeq]
