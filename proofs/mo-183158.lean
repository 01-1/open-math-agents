import OMAStatements.S_mo_183158

open OMA.S_mo_183158

private def K : Set (ℝ × ℝ) :=
  Set.range (fun n : ℕ => ((n : ℝ), (n : ℝ)))

private def S : Set Point :=
  {p | p.2.2 = p.1 * p.2.1 ∧ (p.1, p.2.1) ∉ K}

private lemma S_smooth : SmoothSurface S := by
  intro p hp
  rcases hp with ⟨_, hpK⟩
  let f : Point → ℝ := fun q => q.2.2 - q.1 * q.2.1
  have hf_diff : ContDiff ℝ ⊤ f :=
    (contDiff_snd.comp contDiff_snd).sub (contDiff_fst.mul (contDiff_fst.comp contDiff_snd))
  have hf_deriv : ∀ q : Point, fderiv ℝ f q ≠ 0 := by
    intro q
    let π₁ : Point →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let π₂ : Point →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let π₃ : Point →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have h1 : HasFDerivAt (fun x : Point => x.1) π₁ q := π₁.hasFDerivAt
    have h2 : HasFDerivAt (fun x : Point => x.2.1) π₂ q := π₂.hasFDerivAt
    have h3 : HasFDerivAt (fun x : Point => x.2.2) π₃ q := π₃.hasFDerivAt
    have hfd : HasFDerivAt f (π₃ - (q.1 • π₂ + q.2.1 • π₁)) q := h3.sub (h1.mul h2)
    intro h0
    have hval := congrArg (fun L : Point →L[ℝ] ℝ => L (0, 0, 1)) hfd.fderiv
    rw [h0] at hval
    simp [π₁, π₂, π₃] at hval
  suffices hU : ∃ U : Set Point, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, (q.1, q.2.1) ∉ K by
    obtain ⟨U, hUopen, hpU, hUK⟩ := hU
    refine ⟨U, f, hUopen, hpU, hf_diff.contDiffOn, fun q _ => hf_deriv q, ?_⟩
    ext q
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, S, f, sub_eq_zero]
    constructor
    · rintro ⟨⟨hqeq, _⟩, hqU⟩
      exact ⟨hqU, hqeq⟩
    · rintro ⟨hqU, hqeq⟩
      exact ⟨⟨hqeq, hUK q hqU⟩, hqU⟩
  by_cases hxy : p.1 = p.2.1
  · by_cases hx0 : p.1 < 0
    · refine ⟨{q : Point | q.1 < 0}, isOpen_lt continuous_fst continuous_const, hx0, ?_⟩
      rintro q hq ⟨n, hn⟩
      have hqn : q.1 = (n : ℝ) := (congrArg Prod.fst hn).symm
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hq' : q.1 < 0 := hq
      linarith
    · push Not at hx0
      let n : ℕ := Nat.floor p.1
      have hfloor : (n : ℝ) ≤ p.1 := Nat.floor_le hx0
      have hlt : p.1 < ((n + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one p.1
      have hne : p.1 ≠ (n : ℝ) := by
        intro h
        exact hpK ⟨n, Prod.ext h.symm (hxy.symm.trans h).symm⟩
      have hgt : (n : ℝ) < p.1 := lt_of_le_of_ne hfloor hne.symm
      refine ⟨{q : Point | (n : ℝ) < q.1 ∧ q.1 < ((n + 1 : ℕ) : ℝ)},
        (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const), ⟨hgt, hlt⟩, ?_⟩
      rintro q ⟨hq1, hq2⟩ ⟨k, hk⟩
      have hqk : q.1 = (k : ℝ) := (congrArg Prod.fst hk).symm
      rw [hqk] at hq1 hq2
      have hk1 : n < k := Nat.cast_lt.1 hq1
      have hk2 : k < n + 1 := Nat.cast_lt.1 hq2
      omega
  · let δ : ℝ := |p.1 - p.2.1| / 2
    have hδ : 0 < δ := by positivity [abs_pos.2 (sub_ne_zero.2 hxy)]
    refine ⟨{q : Point | |q.1 - p.1| < δ ∧ |q.2.1 - p.2.1| < δ},
      (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).inter
        (isOpen_lt (continuous_abs.comp ((continuous_fst.comp continuous_snd).sub continuous_const))
          continuous_const),
      ⟨by simpa using hδ, by simpa using hδ⟩, ?_⟩
    rintro q ⟨hq1, hq2⟩ ⟨n, hn⟩
    have hqeq : q.1 = q.2.1 := (congrArg Prod.fst hn).symm.trans (congrArg Prod.snd hn)
    have htri : |p.1 - p.2.1| ≤ |p.1 - q.1| + |q.2.1 - p.2.1| := by
      calc |p.1 - p.2.1| = |(p.1 - q.1) + (q.2.1 - p.2.1)| := by rw [hqeq]; ring_nf
        _ ≤ |p.1 - q.1| + |q.2.1 - p.2.1| := abs_add_le _ _
    rw [abs_sub_comm p.1 q.1] at htri
    dsimp [δ] at hq1 hq2
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_183158.main := by
  refine ⟨S, S_smooth, ?_, ?_⟩
  · have hsub : Exceptional S ⊆
        Set.range (fun mn : ℕ × ℕ => ((mn.1 : ℝ), (mn.2 : ℝ), (mn.1 * mn.2 : ℝ))) := by
      intro p ⟨hpS, hpNoLine⟩
      have hm : ∃ m : ℕ, p.1 = (m : ℝ) := by
        by_contra h
        apply hpNoLine
        refine ⟨(0, 1, p.1), by simp, fun t => ⟨?_, ?_⟩⟩
        · dsimp
          rw [hpS.1]
          ring
        · rintro ⟨m, hm'⟩
          have hm'' : (m : ℝ) = p.1 := by simpa using congrArg Prod.fst hm'
          exact h ⟨m, hm''.symm⟩
      have hn : ∃ n : ℕ, p.2.1 = (n : ℝ) := by
        by_contra h
        apply hpNoLine
        refine ⟨(1, 0, p.2.1), by simp, fun t => ⟨?_, ?_⟩⟩
        · dsimp
          rw [hpS.1]
          ring
        · rintro ⟨n, hn'⟩
          have hn'' : (n : ℝ) = p.2.1 := by simpa using congrArg Prod.snd hn'
          exact h ⟨n, hn''.symm⟩
      obtain ⟨m, hm'⟩ := hm
      obtain ⟨n, hn'⟩ := hn
      refine ⟨(m, n), ?_⟩
      ext <;> simp [hm', hn', hpS.1]
    exact (Set.countable_range _).mono hsub
  · let g : ℕ → Point := fun n => (0, ((n + 1 : ℕ) : ℝ), 0)
    have hginj : Function.Injective g := by
      intro a b hab
      have h2 := congrArg (fun p : Point => p.2.1) hab
      dsimp [g] at h2
      have h2' : a + 1 = b + 1 := Nat.cast_injective h2
      omega
    have hgsub : Set.range g ⊆ Exceptional S := by
      rintro _ ⟨n, rfl⟩
      refine ⟨⟨by simp [g], ?_⟩, ?_⟩
      · rintro ⟨k, hk⟩
        have h1 : (k : ℝ) = 0 := congrArg Prod.fst hk
        have h2 : (k : ℝ) = ((n + 1 : ℕ) : ℝ) := congrArg Prod.snd hk
        have h1' : k = 0 := Nat.cast_eq_zero.1 h1
        have h2' : k = n + 1 := Nat.cast_injective h2
        omega
      · rintro ⟨v, hvne, hv⟩
        rcases v with ⟨a, b, c⟩
        have h1 := (hv 1).1
        have hneg1 := (hv (-1)).1
        dsimp [g] at h1 hneg1
        have hab : a * b = 0 := by linarith
        have hc : c = ((n + 1 : ℕ) : ℝ) * a := by linarith
        rcases mul_eq_zero.1 hab with rfl | rfl
        · have hb : b ≠ 0 := by
            intro hb0
            apply hvne
            simp [hb0, hc]
          have hbad := (hv (-((n + 1 : ℕ) : ℝ) / b)).2
          apply hbad
          refine ⟨0, ?_⟩
          ext <;> dsimp [g] <;> field_simp <;> ring
        · have ha : a ≠ 0 := by
            intro ha0
            apply hvne
            simp [ha0, hc]
          have hbad := (hv (((n + 1 : ℕ) : ℝ) / a)).2
          apply hbad
          refine ⟨n + 1, ?_⟩
          ext <;> dsimp [g] <;> field_simp <;> ring
    exact (Set.infinite_range_of_injective hginj).mono hgsub
