import OMAStatements.S_mo_453855

open Filter Topology OMA.S_mo_453855

private theorem legal {n : ℕ} {s : Tasks n} (hs : s ≠ ∅) : 0 < (moves s).card := by
  obtain ⟨b, hb⟩ := Finset.exists_minimal (Finset.ne_empty_iff_nonempty.mp hs)
  have hb' : b ∈ ready s := Finset.mem_filter.mpr ⟨hb.1, hb.2⟩
  apply Finset.card_pos.mpr
  exact ⟨{b}, Finset.mem_erase.mpr ⟨(Finset.singleton_nonempty _).ne_empty, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hb')⟩⟩

private theorem outcomeCount {n : ℕ} (s : Tasks n) : ((moves s).card : ℝ) + 1 = 2 ^ (ready s).card := by
  have h : (∅ : Tasks n) ∈ (ready s).powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  exact_mod_cast (Finset.card_erase_add_one h).trans (Finset.card_powerset _)

private theorem smaller {n : ℕ} {s u : Tasks n} (h : u ∈ moves s) : (s \ u).card < s.card := by
  obtain ⟨h0, h1⟩ := Finset.mem_erase.mp h
  apply Finset.card_lt_card
  exact Finset.sdiff_ssubset ((Finset.mem_powerset.mp h1).trans (Finset.filter_subset _ _)) (Finset.ne_empty_iff_nonempty.mp h0)

private theorem tailNonneg {n : ℕ} (t : ℕ) (s : Tasks n) : 0 ≤ survival t s := by
  induction t generalizing s with
  | zero => simp only [survival]; split <;> norm_num
  | succ t ih =>
    rw [survival]
    split
    · exact le_rfl
    · exact div_nonneg (add_nonneg (ih _) (Finset.sum_nonneg fun u _ => ih _)) (by positivity)

/-- Sum the first-step recurrence of a transient state with one waiting outcome. -/
private theorem waitSum (b : ℝ) (hb : 0 < b) (u v : ℕ → ℝ) (V : ℝ)
    (h0 : u 0 = 1) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hV : HasSum v V) (step : ∀ i, (b + 1) * u (i + 1) = u i + v i) :
    HasSum u ((b + 1 + V) / b) := by
  have tel (k : ℕ) : b * (∑ i ∈ Finset.range k, u i) + (b + 1) * u k =
      b + 1 + ∑ i ∈ Finset.range k, v i := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      linarith [step k]
  have su : Summable u := by
    apply summable_of_sum_range_le (c := (b + 1 + V) / b) hu
    intro k
    apply (le_div_iff₀ hb).mpr
    have hle := hV.summable.sum_le_tsum (Finset.range k) (fun i _ => hv i)
    rw [hV.tsum_eq] at hle
    nlinarith [tel k, mul_nonneg (show 0 ≤ b + 1 by linarith) (hu k)]
  have lim := ((tendsto_const_nhds (x := b)).mul su.hasSum.tendsto_sum_nat).add
    ((tendsto_const_nhds (x := b + 1)).mul su.tendsto_atTop_zero)
  have right := (tendsto_const_nhds (x := b + 1)).add hV.tendsto_sum_nat
  have eq := tendsto_nhds_unique (lim.congr tel) right
  have val : (∑' i, u i) = (b + 1 + V) / b := by
    apply (eq_div_iff hb.ne').mpr
    linarith
  exact val ▸ su.hasSum

private theorem emptyTail {n : ℕ} (t : ℕ) : survival t (∅ : Tasks n) = 0 := by
  cases t <;> simp [survival]

private theorem expectation {n : ℕ} (k : ℕ) (s : Tasks n) (hk : s.card ≤ k) :
    HasSum (fun t => survival t s) (meanSteps k s) := by
  induction k generalizing s with
  | zero =>
    have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    simp [emptyTail, meanSteps]
  | succ k ih =>
    by_cases he : s = ∅
    · subst s
      simp [emptyTail, meanSteps]
    · have hsub (u) (hu : u ∈ moves s) : (s \ u).card ≤ k := by have := smaller hu; omega
      have hV := hasSum_sum (s := moves s) (fun u hu => ih (s \ u) (hsub u hu))
      rw [meanSteps, ite_eq_right he]
      push_cast
      apply waitSum _ (by exact_mod_cast legal he) _ _ _ (by simp [survival, he])
        (fun t => tailNonneg t s) (fun t => Finset.sum_nonneg fun u _ => tailNonneg t _) hV
      intro t
      rw [survival, ite_eq_right he, ← outcomeCount]
      have hd : (0 : ℝ) < (moves s).card + 1 := by positivity
      field_simp

theorem OMA.solution : type_of% @OMA.S_mo_453855.main := by
  intro n
  exact expectation _ _ (by simp [Fintype.card_prod])
