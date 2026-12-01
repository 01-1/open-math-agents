import OMAStatements.S_mo_244525

open MeasureTheory ProbabilityTheory Set OMA.S_mo_244525

private theorem weightedRange (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (hc : 1 ≤ c)
    (d : Fin n → ℝ) (hd : ∀ i, d i = 0 ∨ d i = 1) (x : ℝ) :
    (∃ a ∈ admissibleWeights n c, ∑ i, d i * a i = x) ↔
      max 0 (1 - c * ((n : ℝ) - ∑ i, d i) / n) ≤ x ∧
      x ≤ min 1 (c * (∑ i, d i) / n) := by
  classical
  let s := (Finset.univ : Finset (Fin n)).filter (fun i => d i = 1)
  let z := (Finset.univ : Finset (Fin n)).filter (fun i => ¬d i = 1)
  let b := c / (n : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb : 0 ≤ b := div_nonneg (by linarith) hn'.le
  have hs (i : Fin n) (hi : i ∈ s) : d i = 1 := (Finset.mem_filter.mp hi).2
  have hz (i : Fin n) (hi : i ∈ z) : d i = 0 :=
    (hd i).resolve_right (Finset.mem_filter.mp hi).2
  have hsplit (f : Fin n → ℝ) : (∑ i ∈ s, f i) + (∑ i ∈ z, f i) = ∑ i, f i :=
    Finset.sum_filter_add_sum_filter_not _ _ f
  have hprod (a : Fin n → ℝ) : ∑ i, d i * a i = ∑ i ∈ s, a i := by
    rw [← hsplit (fun i => d i * a i)]
    have h₁ : ∑ i ∈ s, d i * a i = ∑ i ∈ s, a i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [hs i hi]
    have h₀ : ∑ i ∈ z, d i * a i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [hz i hi]
    rw [h₁, h₀, add_zero]
  have hk : ∑ i, d i = (s.card : ℝ) := by
    simpa using hprod (fun _ => 1)
  have hcards : (s.card : ℝ) + (z.card : ℝ) = n := by
    simpa using hsplit (fun _ => 1)
  have hbs : b * (s.card : ℝ) = c * (∑ i, d i) / n := by rw [hk]; dsimp [b]; ring
  have hbz : b * (z.card : ℝ) = c * ((n : ℝ) - ∑ i, d i) / n := by
    rw [hk, show (n : ℝ) - (s.card : ℝ) = z.card by linarith]
    dsimp [b]
    ring
  rw [← hbs, ← hbz, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨a, ⟨ha, hsum⟩, hx⟩
    rw [hprod] at hx
    have hzsum : ∑ i ∈ z, a i = 1 - x := by linarith [hsplit a]
    have bound (u : Finset (Fin n)) : 0 ≤ ∑ i ∈ u, a i ∧ ∑ i ∈ u, a i ≤ b * (u.card : ℝ) := by
      refine ⟨Finset.sum_nonneg fun i _ => (ha i).1, ?_⟩
      calc
        (∑ i ∈ u, a i) ≤ ∑ _i ∈ u, b := Finset.sum_le_sum fun i _ => (ha i).2
        _ = _ := by simp [mul_comm]
    obtain ⟨hs₀, hs₁⟩ := bound s
    obtain ⟨hz₀, hz₁⟩ := bound z
    rw [hx] at hs₀ hs₁
    rw [hzsum] at hz₀ hz₁
    exact ⟨⟨hs₀, by linarith⟩, ⟨by linarith, hs₁⟩⟩
  · rintro ⟨⟨hx₀, hxz⟩, ⟨hx₁, hxs⟩⟩
    have uniform (k : ℕ) (y : ℝ) (hy : 0 ≤ y) (hyk : y ≤ b * (k : ℝ)) :
        (0 ≤ y / (k : ℝ) ∧ y / (k : ℝ) ≤ b) ∧ (k : ℝ) * (y / (k : ℝ)) = y := by
      by_cases hk₀ : k = 0
      · subst k
        simp at hyk
        have : y = 0 := le_antisymm hyk hy
        simp [this, hb]
      · have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk₀
        refine ⟨⟨div_nonneg hy hkpos.le, (div_le_iff₀ hkpos).2 hyk⟩, ?_⟩
        field_simp
    obtain ⟨hsa, hsx⟩ := uniform s.card x hx₀ hxs
    obtain ⟨hza, hzx⟩ := uniform z.card (1 - x) (by linarith) (by linarith)
    let a (i : Fin n) := if d i = 1 then x / (s.card : ℝ) else (1 - x) / (z.card : ℝ)
    have has : ∑ i ∈ s, a i = x := by
      calc
        (∑ i ∈ s, a i) = ∑ _i ∈ s, x / (s.card : ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [a, hs i hi]
        _ = x := by simpa using hsx
    have haz : ∑ i ∈ z, a i = 1 - x := by
      calc
        (∑ i ∈ z, a i) = ∑ _i ∈ z, (1 - x) / (z.card : ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [a, hz i hi]
        _ = 1 - x := by simpa using hzx
    refine ⟨a, ⟨?_, ?_⟩, (hprod a).trans has⟩
    · intro i
      by_cases hi : d i = 1
      · simpa [a, hi, b] using hsa
      · simpa [a, hi, b] using hza
    · rw [← hsplit a, has, haz]
      ring

private theorem deterministic (n : ℕ) (hn : 1 ≤ n) (c p : ℝ)
    (hc : 1 ≤ c) (hp : 0 < p) (d : Fin n → ℝ) (hd : ∀ i, d i = 0 ∨ d i = 1) :
    supDev n c p d = exactSupDev n c p (∑ i, d i) ∧
      ∃ a ∈ admissibleWeights n c,
        |(∑ i, d i * a i) / p - 1| = exactSupDev n c p (∑ i, d i) := by
  let k : ℝ := ∑ i, d i
  let L := max 0 (1 - c * ((n : ℝ) - k) / n)
  let U := min 1 (c * k / n)
  let M := max |U - p| |L - p|
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk₀ : 0 ≤ k := Finset.sum_nonneg fun i _ => by rcases hd i with h | h <;> simp [h]
  have hk₁ : k ≤ n := by
    calc
      (∑ i, d i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => by rcases hd i with h | h <;> simp [h]
      _ = n := by simp
  have hLU : L ≤ U := by
    have hcn : 0 ≤ c := by linarith
    have h₀ : 0 ≤ c * k / n := div_nonneg (mul_nonneg hcn hk₀) hn'.le
    have h₁ : 0 ≤ c * ((n : ℝ) - k) / n := div_nonneg (mul_nonneg hcn (by linarith)) hn'.le
    have hadd : c * k / n + c * ((n : ℝ) - k) / n = c := by
      field_simp
      ring
    exact max_le (le_min zero_le_one h₀) (le_min (by linarith) (by linarith))
  have hdev (x : ℝ) : |x / p - 1| = |x - p| / p := by
    calc
      |x / p - 1| = |(x - p) / p| := by rw [sub_div, div_self hp.ne']
      _ = |x - p| / p := by rw [abs_div, abs_of_pos hp]
  have hbound (a : Fin n → ℝ) (ha : a ∈ admissibleWeights n c) :
      |(∑ i, d i * a i) / p - 1| ≤ M / p := by
    let x : ℝ := ∑ i, d i * a i
    have h : L ≤ x ∧ x ≤ U := (weightedRange n hn c hc d hd x).mp ⟨a, ha, rfl⟩
    rw [hdev]
    apply div_le_div_of_nonneg_right _ hp.le
    apply abs_le.mpr
    have hleft : -(L - p) ≤ M := (neg_le_abs _).trans (le_max_right _ _)
    have hright : U - p ≤ M := (le_abs_self _).trans (le_max_left _ _)
    change -M ≤ x - p ∧ x - p ≤ M
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hattain : ∃ a ∈ admissibleWeights n c, |(∑ i, d i * a i) / p - 1| = M / p := by
    by_cases h : |L - p| ≤ |U - p|
    · obtain ⟨a, ha, hsum⟩ := (weightedRange n hn c hc d hd U).mpr ⟨hLU, le_rfl⟩
      exact ⟨a, ha, by rw [hsum, hdev, show M = |U - p| from max_eq_left h]⟩
    · obtain ⟨a, ha, hsum⟩ := (weightedRange n hn c hc d hd L).mpr ⟨le_rfl, hLU⟩
      exact ⟨a, ha, by rw [hsum, hdev, show M = |L - p| from max_eq_right (le_of_not_ge h)]⟩
  refine ⟨?_, hattain⟩
  change sSup {y : ℝ | ∃ a ∈ admissibleWeights n c, y = |(∑ i, d i * a i) / p - 1|} = M / p
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha, h⟩ := hattain
    exact ⟨a, ha, h.symm⟩
  · rintro y ⟨a, ha, rfl⟩
    exact hbound a ha

private theorem below_iff (n : ℕ) (hn : 1 ≤ n) (c p t k : ℝ) (hc : 1 ≤ c) (hp : 0 < p)
    (ht₁ : t ≤ 1) (ht₂ : t ≤ (1 - p) / p) :
    exactSupDev n c p k < t ↔ (1 - t) * p + c - 1 < c * k / n ∧
      c * k / n < (1 + t) * p := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h : c * ((n : ℝ) - k) / n = c - c * k / n := by
    field_simp
  have ht₂' := (le_div_iff₀ hp).mp ht₂
  have ht₁' := mul_le_mul_of_nonneg_right ht₁ hp.le
  let q := c * k / n
  let L := max 0 (1 - c + q)
  let U := min 1 q
  change exactSupDev n c p k < t ↔ (1 - t) * p + c - 1 < q ∧ q < (1 + t) * p
  have hdev : exactSupDev n c p k = max |U - p| |L - p| / p := by
    unfold exactSupDev
    rw [h]
    have hsub : 1 - (c - q) = 1 - c + q := by ring
    rw [show c * k / n = q from rfl, hsub]
  rw [hdev, div_lt_iff₀ hp, max_lt_iff, abs_lt, abs_lt]
  constructor
  · rintro ⟨⟨_, hU⟩, ⟨hL, _⟩⟩
    have hq : U < (1 + t) * p := by linarith
    have hq' : (1 - t) * p < L := by linarith
    have hq₁ : ¬ 1 < (1 + t) * p := by linarith
    have hq₀ : ¬ (1 - t) * p < 0 := by linarith
    rcases min_lt_iff.mp hq with hbad | hhi
    · exact (hq₁ hbad).elim
    rcases lt_max_iff.mp hq' with hbad | hlo
    · exact (hq₀ hbad).elim
    exact ⟨by linarith, hhi⟩
  · rintro ⟨hlo, hhi⟩
    have hqlo : (1 - t) * p < q := by linarith
    have hzero : 0 ≤ (1 - t) * p := by linarith
    have hqone : (1 + t) * p ≤ 1 := by linarith
    have hloOne : (1 - t) * p < 1 := hqlo.trans (hhi.trans_le hqone)
    have hUlo : (1 - t) * p < U := lt_min hloOne hqlo
    have hUhi : U < (1 + t) * p := (min_le_right 1 q).trans_lt hhi
    have hLlo : (1 - t) * p < L :=
      (show (1 - t) * p < 1 - c + q by linarith).trans_le (le_max_right _ _)
    have hLhi : L < (1 + t) * p :=
      max_lt (hzero.trans_lt (hqlo.trans hhi)) (by linarith)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (hn : 1 ≤ n)
    (c p t : ℝ) (hc : 1 ≤ c) (hp : 0 < p) (hp₁ : p < 1)
    (δ : Fin n → Ω → ℝ) (hm : ∀ i, Measurable (δ i))
    (hd : ∀ i ω, δ i ω = 0 ∨ δ i ω = 1) :
    ((0 ≤ t ∧ t ≤ 1 ∧ t ≤ (1 - p) / p →
      P {ω | t ≤ supDev n c p (fun i => δ i ω)} =
        1 - P {ω | (1 - t) * p + c - 1 < c * (∑ i, δ i ω) / n ∧
          c * (∑ i, δ i ω) / n < (1 + t) * p}) ∧
    (0 ≤ t ∧ t ≤ 1 ∧ t ≤ (1 - p) / p ∧ t ≤ (c - 1) / (2 * p) →
      P {ω | ∃ a ∈ admissibleWeights n c, t ≤ |(∑ i, δ i ω * a i) / p - 1|} = 1) ∧
    (0 ≤ t ∧ t ≤ 1 ∧ t ≤ ((c - 1) / (c + 1)) * (1 / p - 1) →
      P {ω | ∃ a ∈ admissibleWeights n c, t ≤ |(∑ i, δ i ω * a i) / p - 1|} = 1)) := by
  let q (ω : Ω) : ℝ := c * (∑ i, δ i ω) / n
  let I : Set Ω := {ω | (1 - t) * p + c - 1 < q ω ∧ q ω < (1 + t) * p}
  have hdet (ω : Ω) := deterministic n hn c p hc hp (fun i => δ i ω) (fun i => hd i ω)
  have hbelow (ht₁ : t ≤ 1) (ht₂ : t ≤ (1 - p) / p) (ω : Ω) :
      supDev n c p (fun i => δ i ω) < t ↔ ω ∈ I := by
    rw [(hdet ω).1]
    exact below_iff n hn c p t _ hc hp ht₁ ht₂
  have collapse (ht₁ : t ≤ 1) (ht₂ : t ≤ (1 - p) / p) (ht₃ : t ≤ (c - 1) / (2 * p)) :
      P {ω | ∃ a ∈ admissibleWeights n c, t ≤ |(∑ i, δ i ω * a i) / p - 1|} = 1 := by
    have hgap := (le_div_iff₀ (by positivity : 0 < 2 * p)).mp ht₃
    have hall : {ω | ∃ a ∈ admissibleWeights n c, t ≤ |(∑ i, δ i ω * a i) / p - 1|} = univ := by
      apply Set.eq_univ_of_forall
      intro ω
      have hlo : t ≤ supDev n c p (fun i => δ i ω) := by
        apply le_of_not_gt
        intro hlt
        have hmem := (hbelow ht₁ ht₂ ω).mp hlt
        change (1 - t) * p + c - 1 < q ω ∧ q ω < (1 + t) * p at hmem
        linarith [hmem.1, hmem.2]
      obtain ⟨a, ha, hval⟩ := (hdet ω).2
      exact ⟨a, ha, by rw [hval]; exact (hdet ω).1 ▸ hlo⟩
    rw [hall, measure_univ]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, ht₁, ht₂⟩
    have hIq : Measurable q := (measurable_const.mul (Finset.measurable_sum _ fun i _ => hm i)).div_const _
    have hI : MeasurableSet I :=
      (measurableSet_lt measurable_const hIq).inter (measurableSet_lt hIq measurable_const)
    have hevent : {ω | t ≤ supDev n c p (fun i => δ i ω)} = Iᶜ := by
      ext ω
      change t ≤ supDev n c p (fun i => δ i ω) ↔ ω ∉ I
      rw [← hbelow ht₁ ht₂ ω, not_lt]
    rw [hevent, measure_compl hI (measure_ne_top P I), measure_univ]
  · rintro ⟨_, ht₁, ht₂, ht₃⟩
    exact collapse ht₁ ht₂ ht₃
  · rintro ⟨_, ht₁, hRemling⟩
    have hcpos : 0 < c + 1 := by linarith
    let r := (c - 1) / (c + 1)
    have hr₀ : 0 ≤ r := div_nonneg (by linarith) hcpos.le
    have hr₁ : r ≤ 1 := (div_le_iff₀ hcpos).mpr (by linarith)
    have hp' : 1 / p - 1 = (1 - p) / p := by rw [sub_div, div_self hp.ne']
    have hratio : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp.le
    have hRem : t ≤ r * ((1 - p) / p) := by simpa only [hp'] using hRemling
    have ht₂ : t ≤ (1 - p) / p := hRem.trans (mul_le_of_le_one_left hratio hr₁)
    have ht₃ : t ≤ (c - 1) / (2 * p) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * p)).2
      have hmul := mul_le_mul_of_nonneg_right hRem (by positivity : 0 ≤ 2 * p)
      have hcalc : r * ((1 - p) / p) * (2 * p) = r * (2 * (1 - p)) := by
        field_simp
      rw [hcalc] at hmul
      have hrmul : r * (c + 1) = c - 1 := by
        dsimp [r]
        field_simp
      exact hmul.trans ((mul_le_mul_of_nonneg_left (by linarith) hr₀).trans_eq hrmul)
    exact collapse ht₁ ht₂ ht₃

theorem OMA.solution : type_of% @OMA.S_mo_244525.main := by
  refine ⟨?_, ?_⟩
  · intro n hn c p hc hp _ d hd
    exact deterministic n hn c p hc hp d hd
  · intro Ω _ P _ n hn c p t hc hp hp₁ δ hm hd _ _
    exact probability P n hn c p t hc hp hp₁ δ hm hd
