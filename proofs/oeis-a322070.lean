import OMAStatements.S_oeis_a322070

namespace A322070

def Good (n : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Set.BijOn f (Set.Icc 1 n) (Set.Icc 1 n) ∧ f 1 < f n ∧
    ∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℚ) / ((f k : ℚ) + (f (k + 1) : ℚ)) = 1

lemma finish (n : ℕ) (f : ℕ → ℕ)
    (hmap : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ f k ∧ f k ≤ n)
    (hsurj : ∀ y, 1 ≤ y → y ≤ n → ∃ k, 1 ≤ k ∧ k ≤ n ∧ f k = y)
    (hends : f 1 < f n)
    (hsum : ∑ k ∈ Finset.Ico 1 n, (1:ℚ) / ((f k : ℚ) + (f (k+1) : ℚ)) = 1) : Good n := by
  have hmaps : Set.MapsTo f (Set.Icc 1 n) (Set.Icc 1 n) :=
    fun k hk => ⟨(hmap k hk.1 hk.2).1, (hmap k hk.1 hk.2).2⟩
  have hsurjOn : Set.SurjOn f (Set.Icc 1 n) (Set.Icc 1 n) := by
    intro y hy
    obtain ⟨k, hk1, hk2, hk3⟩ := hsurj y hy.1 hy.2
    exact ⟨k, ⟨hk1, hk2⟩, hk3⟩
  have hinjOn : Set.InjOn f (Set.Icc 1 n) := by
    have h := Finset.injOn_of_surjOn_of_card_le (s := Finset.Icc 1 n) (t := Finset.Icc 1 n) f
      (by rw [Finset.coe_Icc]; exact hmaps) (by rw [Finset.coe_Icc]; exact hsurjOn) le_rfl
    rw [Finset.coe_Icc] at h
    exact h
  refine ⟨f, ⟨hmaps, hinjOn, hsurjOn⟩, hends, ?_⟩
  have h : Finset.Icc 1 (n - 1) = Finset.Ico 1 n := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [h]
  exact hsum

lemma sum_Ico_one (G : ℕ → ℚ) (a b : ℕ) (h : b = a + 1) : ∑ k ∈ Finset.Ico a b, G k = G a := by
  subst h
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.sum_range_one, Nat.add_zero]

lemma blocks (G : ℕ → ℚ) (A d Q : ℕ) (c : ℚ)
    (h : ∀ j, j < Q → ∑ i ∈ Finset.range d, G (A + d*j + i) = c) :
    ∑ k ∈ Finset.Ico A (A + d*Q), G k = (Q : ℚ) * c := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have e : A + d*(Q+1) = (A + d*Q) + d := by ring
    rw [e, ← Finset.sum_Ico_consecutive G (Nat.le_add_right A (d*Q)) (Nat.le_add_right (A + d*Q) d),
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel_left, h Q (Nat.lt_succ_self Q)]
    push_cast
    ring

end A322070

def FA_f (t k : ℕ) : ℕ :=
    if k < 2 then 4*t+7 else
    if k < 4*t+2 then (if (k-2)%4 = 0 then 4*t+5-4*((k-2)/4) else if (k-2)%4 = 1 then 2+4*((k-2)/4) else if (k-2)%4 = 2 then 4*t+4-4*((k-2)/4) else 3+4*((k-2)/4)) else
    if k < 4*t+3 then 5 else
    if k < 4*t+4 then 4*t+2 else
    if k < 4*t+5 then 4 else
    if k < 4*t+6 then 4*t+3 else
    if k < 4*t+7 then 1 else
    if k < 4*t+8 then 4*t+6 else
    4*t+8

lemma FA_a0 (t k : ℕ) (hk : k = 1) : FA_f t k = 4*t+7 := by
  unfold FA_f
  rw [if_pos (show k < 2 by omega)]

lemma FA_b1_0 (t k : ℕ) (h1 : 2 ≤ k) (h2 : k < 4*t+2) (hr : (k-2)%4 = 0) :
    FA_f t k = 4*t+5-4*((k-2)/4) := by
  unfold FA_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 4*t+2 by omega), if_pos hr]

lemma FA_b1_1 (t k : ℕ) (h1 : 2 ≤ k) (h2 : k < 4*t+2) (hr : (k-2)%4 = 1) :
    FA_f t k = 2+4*((k-2)/4) := by
  unfold FA_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 4*t+2 by omega), if_neg (show ¬ ((k-2)%4 = 0) by omega), if_pos hr]

lemma FA_b1_2 (t k : ℕ) (h1 : 2 ≤ k) (h2 : k < 4*t+2) (hr : (k-2)%4 = 2) :
    FA_f t k = 4*t+4-4*((k-2)/4) := by
  unfold FA_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 4*t+2 by omega), if_neg (show ¬ ((k-2)%4 = 0) by omega), if_neg (show ¬ ((k-2)%4 = 1) by omega)]
  rw [if_pos hr]

lemma FA_b1_3 (t k : ℕ) (h1 : 2 ≤ k) (h2 : k < 4*t+2) (hr : (k-2)%4 = 3) :
    FA_f t k = 3+4*((k-2)/4) := by
  unfold FA_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 4*t+2 by omega), if_neg (show ¬ ((k-2)%4 = 0) by omega), if_neg (show ¬ ((k-2)%4 = 1) by omega)]
  rw [if_neg (show ¬ ((k-2)%4 = 2) by omega)]

lemma FA_a2 (t k : ℕ) (hk : k = 4*t+2) : FA_f t k = 5 := by
  unfold FA_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_pos (show k < 4*t+3 by omega)]

lemma FA_a3 (t k : ℕ) (hk : k = 4*t+3) : FA_f t k = 4*t+2 := by
  unfold FA_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_pos (show k < 4*t+4 by omega)]

lemma FA_a4 (t k : ℕ) (hk : k = 4*t+4) : FA_f t k = 4 := by
  unfold FA_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_pos (show k < 4*t+5 by omega)]

lemma FA_a5 (t k : ℕ) (hk : k = 4*t+5) : FA_f t k = 4*t+3 := by
  unfold FA_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_pos (show k < 4*t+6 by omega)]

lemma FA_a6 (t k : ℕ) (hk : k = 4*t+6) : FA_f t k = 1 := by
  unfold FA_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_pos (show k < 4*t+7 by omega)]

lemma FA_a7 (t k : ℕ) (hk : k = 4*t+7) : FA_f t k = 4*t+6 := by
  unfold FA_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_pos (show k < 4*t+8 by omega)]

lemma FA_a8 (t k : ℕ) (hk : k = 4*t+8) : FA_f t k = 4*t+8 := by
  unfold FA_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]

lemma FA_s0 (t k : ℕ) (hk : k = 1) : FA_f t k + FA_f t (k+1) = 8*t+12 := by
  have a1 := FA_a0 t k hk
  by_cases hc : k+1 < 4*t+2
  · have a2 := FA_b1_0 t (k+1) (by omega) hc (by omega)
    omega
  · have a2 := FA_a2 t (k+1) (by omega)
    omega

lemma FA_s1_0 (t k : ℕ) (h1 : 2 ≤ k) (h2 : k < 4*t+2) (hr : (k-2)%4 = 0) :
    FA_f t k + FA_f t (k+1) = 4*t+7 := by
  have a1 := FA_b1_0 t k h1 h2 hr
  have a2 := FA_b1_1 t (k+1) (by omega) (by omega) (by omega)
  omega

lemma FA_s1_1 (t k : ℕ) (h1 : 2 ≤ k) (h2 : k < 4*t+2) (hr : (k-2)%4 = 1) :
    FA_f t k + FA_f t (k+1) = 4*t+6 := by
  have a1 := FA_b1_1 t k h1 h2 hr
  have a2 := FA_b1_2 t (k+1) (by omega) (by omega) (by omega)
  omega

lemma FA_s1_2 (t k : ℕ) (h1 : 2 ≤ k) (h2 : k < 4*t+2) (hr : (k-2)%4 = 2) :
    FA_f t k + FA_f t (k+1) = 4*t+7 := by
  have a1 := FA_b1_2 t k h1 h2 hr
  have a2 := FA_b1_3 t (k+1) (by omega) (by omega) (by omega)
  omega

lemma FA_s1_3 (t k : ℕ) (h1 : 2 ≤ k) (h2 : k < 4*t+2) (hr : (k-2)%4 = 3) :
    FA_f t k + FA_f t (k+1) = 4*t+4 := by
  have a1 := FA_b1_3 t k h1 h2 hr
  by_cases hc : k+1 < 4*t+2
  · have a2 := FA_b1_0 t (k+1) (by omega) hc (by omega)
    omega
  · have a2 := FA_a2 t (k+1) (by omega)
    omega

lemma FA_s2 (t k : ℕ) (hk : k = 4*t+2) : FA_f t k + FA_f t (k+1) = 4*t+7 := by
  have a1 := FA_a2 t k hk
  have a2 := FA_a3 t (k+1) (by omega)
  omega

lemma FA_s3 (t k : ℕ) (hk : k = 4*t+3) : FA_f t k + FA_f t (k+1) = 4*t+6 := by
  have a1 := FA_a3 t k hk
  have a2 := FA_a4 t (k+1) (by omega)
  omega

lemma FA_s4 (t k : ℕ) (hk : k = 4*t+4) : FA_f t k + FA_f t (k+1) = 4*t+7 := by
  have a1 := FA_a4 t k hk
  have a2 := FA_a5 t (k+1) (by omega)
  omega

lemma FA_s5 (t k : ℕ) (hk : k = 4*t+5) : FA_f t k + FA_f t (k+1) = 4*t+4 := by
  have a1 := FA_a5 t k hk
  have a2 := FA_a6 t (k+1) (by omega)
  omega

lemma FA_s6 (t k : ℕ) (hk : k = 4*t+6) : FA_f t k + FA_f t (k+1) = 4*t+7 := by
  have a1 := FA_a6 t k hk
  have a2 := FA_a7 t (k+1) (by omega)
  omega

lemma FA_s7 (t k : ℕ) (hk : k = 4*t+7) : FA_f t k + FA_f t (k+1) = 8*t+14 := by
  have a1 := FA_a7 t k hk
  have a2 := FA_a8 t (k+1) (by omega)
  omega

lemma FA_map (t k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 4*t+8) :
    1 ≤ FA_f t k ∧ FA_f t k ≤ 4*t+8 := by
  by_cases c0 : k < 2
  · have a1 := FA_a0 t k (by omega)
    omega
  by_cases c1 : k < 4*t+2
  · have hr : (k-2)%4 = 0 ∨ (k-2)%4 = 1 ∨ (k-2)%4 = 2 ∨ (k-2)%4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · have a1 := FA_b1_0 t k (by omega) c1 hr
      omega
    · have a1 := FA_b1_1 t k (by omega) c1 hr
      omega
    · have a1 := FA_b1_2 t k (by omega) c1 hr
      omega
    · have a1 := FA_b1_3 t k (by omega) c1 hr
      omega
  by_cases c2 : k < 4*t+3
  · have a1 := FA_a2 t k (by omega)
    omega
  by_cases c3 : k < 4*t+4
  · have a1 := FA_a3 t k (by omega)
    omega
  by_cases c4 : k < 4*t+5
  · have a1 := FA_a4 t k (by omega)
    omega
  by_cases c5 : k < 4*t+6
  · have a1 := FA_a5 t k (by omega)
    omega
  by_cases c6 : k < 4*t+7
  · have a1 := FA_a6 t k (by omega)
    omega
  by_cases c7 : k < 4*t+8
  · have a1 := FA_a7 t k (by omega)
    omega
  have a1 := FA_a8 t k (by omega)
  omega

lemma FA_first (t k : ℕ) (hk : k = 1) : FA_f t k = 4*t+7 := by
  by_cases c0 : k < 2
  · have a1 := FA_a0 t k (by omega)
    omega
  by_cases c1 : k < 4*t+2
  · have hr : (k-2)%4 = 0 ∨ (k-2)%4 = 1 ∨ (k-2)%4 = 2 ∨ (k-2)%4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · have a1 := FA_b1_0 t k (by omega) c1 hr
      omega
    · have a1 := FA_b1_1 t k (by omega) c1 hr
      omega
    · have a1 := FA_b1_2 t k (by omega) c1 hr
      omega
    · have a1 := FA_b1_3 t k (by omega) c1 hr
      omega
  by_cases c2 : k < 4*t+3
  · have a1 := FA_a2 t k (by omega)
    omega
  by_cases c3 : k < 4*t+4
  · have a1 := FA_a3 t k (by omega)
    omega
  by_cases c4 : k < 4*t+5
  · have a1 := FA_a4 t k (by omega)
    omega
  by_cases c5 : k < 4*t+6
  · have a1 := FA_a5 t k (by omega)
    omega
  by_cases c6 : k < 4*t+7
  · have a1 := FA_a6 t k (by omega)
    omega
  by_cases c7 : k < 4*t+8
  · have a1 := FA_a7 t k (by omega)
    omega
  have a1 := FA_a8 t k (by omega)
  omega

lemma FA_ends (t : ℕ) : FA_f t 1 < FA_f t (4*t+8) := by
  have a1 := FA_first t 1 rfl
  have a2 := FA_a8 t (4*t+8) rfl
  omega

lemma FA_surj (t : ℕ) (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 4*t+8) :
    ∃ k, 1 ≤ k ∧ k ≤ 4*t+8 ∧ FA_f t k = y := by
  by_cases d0 : y < 1
  · omega
  by_cases d1 : y < 2
  · refine ⟨4*t+6, by omega, by omega, ?_⟩
    have a1 := FA_a6 t (4*t+6) rfl
    omega
  by_cases d2 : y < 3
  · have hr : y % 4 = 2 := by omega
    by_cases hq : ((y-2)/4) < t
    · refine ⟨2 + 4*((y-2)/4) + 1, by omega, by omega, ?_⟩
      have a1 := FA_b1_1 t (2 + 4*((y-2)/4) + 1) (by omega) (by omega) (by omega)
      omega
    · refine ⟨4*t+3, by omega, by omega, ?_⟩
      have a1 := FA_a3 t (4*t+3) rfl
      omega
  by_cases d3 : y < 4
  · have hr : y % 4 = 3 := by omega
    by_cases hq : ((y-3)/4) < t
    · refine ⟨2 + 4*((y-3)/4) + 3, by omega, by omega, ?_⟩
      have a1 := FA_b1_3 t (2 + 4*((y-3)/4) + 3) (by omega) (by omega) (by omega)
      omega
    · refine ⟨4*t+5, by omega, by omega, ?_⟩
      have a1 := FA_a5 t (4*t+5) rfl
      omega
  by_cases d4 : y < 5
  · refine ⟨4*t+4, by omega, by omega, ?_⟩
    have a1 := FA_a4 t (4*t+4) rfl
    omega
  by_cases d5 : y < 6
  · refine ⟨4*t+2, by omega, by omega, ?_⟩
    have a1 := FA_a2 t (4*t+2) rfl
    omega
  by_cases d6 : y < 8
  · have hr : y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases hr with hr | hr
    · by_cases hq : ((y-2)/4) < t
      · refine ⟨2 + 4*((y-2)/4) + 1, by omega, by omega, ?_⟩
        have a1 := FA_b1_1 t (2 + 4*((y-2)/4) + 1) (by omega) (by omega) (by omega)
        omega
      · by_cases hq : y = 4*t+2
        · refine ⟨4*t+3, by omega, by omega, ?_⟩
          have a1 := FA_a3 t (4*t+3) rfl
          omega
        · refine ⟨4*t+7, by omega, by omega, ?_⟩
          have a1 := FA_a7 t (4*t+7) rfl
          omega
    · by_cases hq : ((y-3)/4) < t
      · refine ⟨2 + 4*((y-3)/4) + 3, by omega, by omega, ?_⟩
        have a1 := FA_b1_3 t (2 + 4*((y-3)/4) + 3) (by omega) (by omega) (by omega)
        omega
      · by_cases hq : y = 4*t+7
        · refine ⟨1, by omega, by omega, ?_⟩
          have a1 := FA_a0 t (1) rfl
          omega
        · refine ⟨4*t+5, by omega, by omega, ?_⟩
          have a1 := FA_a5 t (4*t+5) rfl
          omega
  by_cases d7 : y < 9
  · have hr : y % 4 = 0 := by omega
    by_cases hq : ((4*t+4-y)/4) < t
    · refine ⟨2 + 4*((4*t+4-y)/4) + 2, by omega, by omega, ?_⟩
      have a1 := FA_b1_2 t (2 + 4*((4*t+4-y)/4) + 2) (by omega) (by omega) (by omega)
      omega
    · refine ⟨4*t+8, by omega, by omega, ?_⟩
      have a1 := FA_a8 t (4*t+8) rfl
      omega
  by_cases d8 : y < 4*t
  · have hr : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · refine ⟨2 + 4*((4*t+4-y)/4) + 2, by omega, by omega, ?_⟩
      have a1 := FA_b1_2 t (2 + 4*((4*t+4-y)/4) + 2) (by omega) (by omega) (by omega)
      omega
    · refine ⟨2 + 4*((4*t+5-y)/4) + 0, by omega, by omega, ?_⟩
      have a1 := FA_b1_0 t (2 + 4*((4*t+5-y)/4) + 0) (by omega) (by omega) (by omega)
      omega
    · refine ⟨2 + 4*((y-2)/4) + 1, by omega, by omega, ?_⟩
      have a1 := FA_b1_1 t (2 + 4*((y-2)/4) + 1) (by omega) (by omega) (by omega)
      omega
    · refine ⟨2 + 4*((y-3)/4) + 3, by omega, by omega, ?_⟩
      have a1 := FA_b1_3 t (2 + 4*((y-3)/4) + 3) (by omega) (by omega) (by omega)
      omega
  by_cases d9 : y < 4*t+2
  · have hr : y % 4 = 0 ∨ y % 4 = 1 := by omega
    rcases hr with hr | hr
    · refine ⟨2 + 4*((4*t+4-y)/4) + 2, by omega, by omega, ?_⟩
      have a1 := FA_b1_2 t (2 + 4*((4*t+4-y)/4) + 2) (by omega) (by omega) (by omega)
      omega
    · refine ⟨2 + 4*((4*t+5-y)/4) + 0, by omega, by omega, ?_⟩
      have a1 := FA_b1_0 t (2 + 4*((4*t+5-y)/4) + 0) (by omega) (by omega) (by omega)
      omega
  by_cases d10 : y < 4*t+3
  · refine ⟨4*t+3, by omega, by omega, ?_⟩
    have a1 := FA_a3 t (4*t+3) rfl
    omega
  by_cases d11 : y < 4*t+4
  · refine ⟨4*t+5, by omega, by omega, ?_⟩
    have a1 := FA_a5 t (4*t+5) rfl
    omega
  by_cases d12 : y < 4*t+5
  · have hr : y % 4 = 0 := by omega
    refine ⟨2 + 4*((4*t+4-y)/4) + 2, by omega, by omega, ?_⟩
    have a1 := FA_b1_2 t (2 + 4*((4*t+4-y)/4) + 2) (by omega) (by omega) (by omega)
    omega
  by_cases d13 : y < 4*t+6
  · have hr : y % 4 = 1 := by omega
    refine ⟨2 + 4*((4*t+5-y)/4) + 0, by omega, by omega, ?_⟩
    have a1 := FA_b1_0 t (2 + 4*((4*t+5-y)/4) + 0) (by omega) (by omega) (by omega)
    omega
  by_cases d14 : y < 4*t+7
  · refine ⟨4*t+7, by omega, by omega, ?_⟩
    have a1 := FA_a7 t (4*t+7) rfl
    omega
  by_cases d15 : y < 4*t+8
  · refine ⟨1, by omega, by omega, ?_⟩
    have a1 := FA_a0 t (1) rfl
    omega
  refine ⟨4*t+8, by omega, by omega, ?_⟩
  have a1 := FA_a8 t (4*t+8) rfl
  omega

def FA_g (t k : ℕ) : ℚ := (1:ℚ) / ((FA_f t k : ℚ) + (FA_f t (k+1) : ℚ))

lemma FA_p0 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (2), FA_g t k = (1:ℚ) / ((8*t+12 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FA_g t) (1) (2) (by omega)]
  unfold FA_g
  rw [← Nat.cast_add, FA_s0 t (1) rfl]

lemma FA_p1 (t : ℕ) : ∑ k ∈ Finset.Ico (2) (4*t+2), FA_g t k = ((t : ℕ) : ℚ) * ((1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((4*t+6 : ℕ) : ℚ) + (1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((4*t+4 : ℕ) : ℚ)) := by
  have r1_0 : ∀ j, j < t → FA_g t (2 + 4*j + 0) = (1:ℚ) / ((4*t+7 : ℕ) : ℚ) := by
    intro j hj
    unfold FA_g
    rw [← Nat.cast_add, FA_s1_0 t (2 + 4*j + 0) (by omega) (by omega) (by omega)]
  have r1_1 : ∀ j, j < t → FA_g t (2 + 4*j + 1) = (1:ℚ) / ((4*t+6 : ℕ) : ℚ) := by
    intro j hj
    unfold FA_g
    rw [← Nat.cast_add, FA_s1_1 t (2 + 4*j + 1) (by omega) (by omega) (by omega)]
  have r1_2 : ∀ j, j < t → FA_g t (2 + 4*j + 2) = (1:ℚ) / ((4*t+7 : ℕ) : ℚ) := by
    intro j hj
    unfold FA_g
    rw [← Nat.cast_add, FA_s1_2 t (2 + 4*j + 2) (by omega) (by omega) (by omega)]
  have r1_3 : ∀ j, j < t → FA_g t (2 + 4*j + 3) = (1:ℚ) / ((4*t+4 : ℕ) : ℚ) := by
    intro j hj
    unfold FA_g
    rw [← Nat.cast_add, FA_s1_3 t (2 + 4*j + 3) (by omega) (by omega) (by omega)]
  have hb := A322070.blocks (FA_g t) (2) 4 (t) ((1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((4*t+6 : ℕ) : ℚ) + (1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((4*t+4 : ℕ) : ℚ)) (by
    intro j hj
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, r1_0 j hj, r1_1 j hj, r1_2 j hj, r1_3 j hj]
    ring)
  rwa [show 2 + 4*(t) = 4*t+2 by omega] at hb

lemma FA_p2 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+2) (4*t+3), FA_g t k = (1:ℚ) / ((4*t+7 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FA_g t) (4*t+2) (4*t+3) (by omega)]
  unfold FA_g
  rw [← Nat.cast_add, FA_s2 t (4*t+2) rfl]

lemma FA_p3 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+3) (4*t+4), FA_g t k = (1:ℚ) / ((4*t+6 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FA_g t) (4*t+3) (4*t+4) (by omega)]
  unfold FA_g
  rw [← Nat.cast_add, FA_s3 t (4*t+3) rfl]

lemma FA_p4 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+4) (4*t+5), FA_g t k = (1:ℚ) / ((4*t+7 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FA_g t) (4*t+4) (4*t+5) (by omega)]
  unfold FA_g
  rw [← Nat.cast_add, FA_s4 t (4*t+4) rfl]

lemma FA_p5 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+5) (4*t+6), FA_g t k = (1:ℚ) / ((4*t+4 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FA_g t) (4*t+5) (4*t+6) (by omega)]
  unfold FA_g
  rw [← Nat.cast_add, FA_s5 t (4*t+5) rfl]

lemma FA_p6 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+6) (4*t+7), FA_g t k = (1:ℚ) / ((4*t+7 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FA_g t) (4*t+6) (4*t+7) (by omega)]
  unfold FA_g
  rw [← Nat.cast_add, FA_s6 t (4*t+6) rfl]

lemma FA_p7 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+7) (4*t+8), FA_g t k = (1:ℚ) / ((8*t+14 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FA_g t) (4*t+7) (4*t+8) (by omega)]
  unfold FA_g
  rw [← Nat.cast_add, FA_s7 t (4*t+7) rfl]

lemma FA_d0 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (4*t+6), FA_g t k = (1:ℚ) / ((8*t+12 : ℕ) : ℚ) + ((t : ℕ) : ℚ) * ((1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((4*t+6 : ℕ) : ℚ) + (1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((4*t+4 : ℕ) : ℚ)) + (1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((4*t+6 : ℕ) : ℚ) + (1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((4*t+4 : ℕ) : ℚ) := by
  have c1 := Finset.sum_Ico_consecutive (FA_g t) (show (1) ≤ (2) by omega) (show (2) ≤ (4*t+2) by omega)
  have c2 := Finset.sum_Ico_consecutive (FA_g t) (show (1) ≤ (4*t+2) by omega) (show (4*t+2) ≤ (4*t+3) by omega)
  have c3 := Finset.sum_Ico_consecutive (FA_g t) (show (1) ≤ (4*t+3) by omega) (show (4*t+3) ≤ (4*t+4) by omega)
  have c4 := Finset.sum_Ico_consecutive (FA_g t) (show (1) ≤ (4*t+4) by omega) (show (4*t+4) ≤ (4*t+5) by omega)
  have c5 := Finset.sum_Ico_consecutive (FA_g t) (show (1) ≤ (4*t+5) by omega) (show (4*t+5) ≤ (4*t+6) by omega)
  rw [← c5, ← c4, ← c3, ← c2, ← c1, FA_p0 t, FA_p1 t, FA_p2 t, FA_p3 t, FA_p4 t, FA_p5 t]

lemma FA_d6 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (4*t+8), FA_g t k = (1:ℚ) / ((8*t+12 : ℕ) : ℚ) + ((t : ℕ) : ℚ) * ((1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((4*t+6 : ℕ) : ℚ) + (1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((4*t+4 : ℕ) : ℚ)) + (1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((4*t+6 : ℕ) : ℚ) + (1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((4*t+4 : ℕ) : ℚ) + (1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((8*t+14 : ℕ) : ℚ) := by
  have c6 := Finset.sum_Ico_consecutive (FA_g t) (show (1) ≤ (4*t+6) by omega) (show (4*t+6) ≤ (4*t+7) by omega)
  have c7 := Finset.sum_Ico_consecutive (FA_g t) (show (1) ≤ (4*t+7) by omega) (show (4*t+7) ≤ (4*t+8) by omega)
  rw [← c7, ← c6, FA_d0 t, FA_p6 t, FA_p7 t]

lemma FA_id (t : ℕ) : (1:ℚ) / ((8*t+12 : ℕ) : ℚ) + ((t : ℕ) : ℚ) * ((1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((4*t+6 : ℕ) : ℚ) + (1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((4*t+4 : ℕ) : ℚ)) + (1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((4*t+6 : ℕ) : ℚ) + (1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((4*t+4 : ℕ) : ℚ) + (1:ℚ) / ((4*t+7 : ℕ) : ℚ) + (1:ℚ) / ((8*t+14 : ℕ) : ℚ) = 1 := by
  push_cast
  have hd0 : ((4 : ℚ) * (t : ℚ) + 4) ≠ 0 := by positivity
  have hd1 : ((4 : ℚ) * (t : ℚ) + 6) ≠ 0 := by positivity
  have hd2 : ((4 : ℚ) * (t : ℚ) + 7) ≠ 0 := by positivity
  have hd3 : ((8 : ℚ) * (t : ℚ) + 12) ≠ 0 := by positivity
  have hd4 : ((8 : ℚ) * (t : ℚ) + 14) ≠ 0 := by positivity
  field_simp
  ring

lemma FA_sum (t : ℕ) : ∑ k ∈ Finset.Ico 1 (4*t+8), FA_g t k = 1 := by
  rw [FA_d6 t]
  exact FA_id t

theorem FA_main (t : ℕ) : A322070.Good (4*t+8) :=
  A322070.finish (4*t+8) (FA_f t) (FA_map t) (FA_surj t) (FA_ends t) (FA_sum t)

def FB1_f (t k : ℕ) : ℕ :=
    if k < 2 then 5 else
    if k < 3 then 8*t+29 else
    if k < 4 then 8*t+31 else
    if k < 5 then 3 else
    if k < 6 then 8*t+27 else
    if k < 7 then 8*t+33 else
    if k < 8 then 1 else
    if k < 4*t+18 then (if (k-8)%2 = 0 then 4*t+16-2*((k-8)/2) else 4*t+18+2*((k-8)/2)) else
    if k < 4*t+19 then 6 else
    if k < 4*t+20 then 8*t+28 else
    if k < 4*t+21 then 8*t+32 else
    if k < 4*t+22 then 2 else
    if k < 4*t+23 then 8*t+30 else
    if k < 4*t+24 then 4 else
    if k < 6*t+24 then (if (k-(4*t+24))%2 = 0 then 4*t+11-4*((k-(4*t+24))/2) else 4*t+23+4*((k-(4*t+24))/2)) else
    if k < 6*t+25 then 11 else
    if k < 6*t+26 then 8*t+23 else
    if k < 6*t+27 then 7 else
    if k < 8*t+29 then (if (k-(6*t+27))%2 = 0 then 8*t+25-4*((k-(6*t+27))/2) else 9+4*((k-(6*t+27))/2)) else
    if k < 8*t+30 then 4*t+21 else
    if k < 8*t+31 then 4*t+13 else
    if k < 8*t+32 then 4*t+17 else
    if k < 8*t+33 then 4*t+15 else
    4*t+19

lemma FB1_a0 (t k : ℕ) (hk : k = 1) : FB1_f t k = 5 := by
  unfold FB1_f
  rw [if_pos (show k < 2 by omega)]

lemma FB1_a1 (t k : ℕ) (hk : k = 2) : FB1_f t k = 8*t+29 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 3 by omega)]

lemma FB1_a2 (t k : ℕ) (hk : k = 3) : FB1_f t k = 8*t+31 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_pos (show k < 4 by omega)]

lemma FB1_a3 (t k : ℕ) (hk : k = 4) : FB1_f t k = 3 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_pos (show k < 5 by omega)]

lemma FB1_a4 (t k : ℕ) (hk : k = 5) : FB1_f t k = 8*t+27 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_pos (show k < 6 by omega)]

lemma FB1_a5 (t k : ℕ) (hk : k = 6) : FB1_f t k = 8*t+33 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 7 by omega)]

lemma FB1_a6 (t k : ℕ) (hk : k = 7) : FB1_f t k = 1 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_pos (show k < 8 by omega)]

lemma FB1_b7_0 (t k : ℕ) (h1 : 8 ≤ k) (h2 : k < 4*t+18) (hr : (k-8)%2 = 0) :
    FB1_f t k = 4*t+16-2*((k-8)/2) := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_pos (show k < 4*t+18 by omega)]
  rw [if_pos hr]

lemma FB1_b7_1 (t k : ℕ) (h1 : 8 ≤ k) (h2 : k < 4*t+18) (hr : (k-8)%2 = 1) :
    FB1_f t k = 4*t+18+2*((k-8)/2) := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_pos (show k < 4*t+18 by omega)]
  rw [if_neg (show ¬ ((k-8)%2 = 0) by omega)]

lemma FB1_a8 (t k : ℕ) (hk : k = 4*t+18) : FB1_f t k = 6 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_pos (show k < 4*t+19 by omega)]

lemma FB1_a9 (t k : ℕ) (hk : k = 4*t+19) : FB1_f t k = 8*t+28 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_neg (show ¬ (k < 4*t+19) by omega), if_pos (show k < 4*t+20 by omega)]

lemma FB1_a10 (t k : ℕ) (hk : k = 4*t+20) : FB1_f t k = 8*t+32 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega), if_pos (show k < 4*t+21 by omega)]

lemma FB1_a11 (t k : ℕ) (hk : k = 4*t+21) : FB1_f t k = 2 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega), if_neg (show ¬ (k < 4*t+21) by omega), if_pos (show k < 4*t+22 by omega)]

lemma FB1_a12 (t k : ℕ) (hk : k = 4*t+22) : FB1_f t k = 8*t+30 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega), if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega)]
  rw [if_pos (show k < 4*t+23 by omega)]

lemma FB1_a13 (t k : ℕ) (hk : k = 4*t+23) : FB1_f t k = 4 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega), if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega)]
  rw [if_neg (show ¬ (k < 4*t+23) by omega), if_pos (show k < 4*t+24 by omega)]

lemma FB1_b14_0 (t k : ℕ) (h1 : 4*t+24 ≤ k) (h2 : k < 6*t+24) (hr : (k-(4*t+24))%2 = 0) :
    FB1_f t k = 4*t+11-4*((k-(4*t+24))/2) := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega), if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega)]
  rw [if_neg (show ¬ (k < 4*t+23) by omega), if_neg (show ¬ (k < 4*t+24) by omega), if_pos (show k < 6*t+24 by omega), if_pos hr]

lemma FB1_b14_1 (t k : ℕ) (h1 : 4*t+24 ≤ k) (h2 : k < 6*t+24) (hr : (k-(4*t+24))%2 = 1) :
    FB1_f t k = 4*t+23+4*((k-(4*t+24))/2) := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega), if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega)]
  rw [if_neg (show ¬ (k < 4*t+23) by omega), if_neg (show ¬ (k < 4*t+24) by omega), if_pos (show k < 6*t+24 by omega), if_neg (show ¬ ((k-(4*t+24))%2 = 0) by omega)]

lemma FB1_a15 (t k : ℕ) (hk : k = 6*t+24) : FB1_f t k = 11 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega), if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega)]
  rw [if_neg (show ¬ (k < 4*t+23) by omega), if_neg (show ¬ (k < 4*t+24) by omega), if_neg (show ¬ (k < 6*t+24) by omega), if_pos (show k < 6*t+25 by omega)]

lemma FB1_a16 (t k : ℕ) (hk : k = 6*t+25) : FB1_f t k = 8*t+23 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega), if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega)]
  rw [if_neg (show ¬ (k < 4*t+23) by omega), if_neg (show ¬ (k < 4*t+24) by omega), if_neg (show ¬ (k < 6*t+24) by omega), if_neg (show ¬ (k < 6*t+25) by omega)]
  rw [if_pos (show k < 6*t+26 by omega)]

lemma FB1_a17 (t k : ℕ) (hk : k = 6*t+26) : FB1_f t k = 7 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega), if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega)]
  rw [if_neg (show ¬ (k < 4*t+23) by omega), if_neg (show ¬ (k < 4*t+24) by omega), if_neg (show ¬ (k < 6*t+24) by omega), if_neg (show ¬ (k < 6*t+25) by omega)]
  rw [if_neg (show ¬ (k < 6*t+26) by omega), if_pos (show k < 6*t+27 by omega)]

lemma FB1_b18_0 (t k : ℕ) (h1 : 6*t+27 ≤ k) (h2 : k < 8*t+29) (hr : (k-(6*t+27))%2 = 0) :
    FB1_f t k = 8*t+25-4*((k-(6*t+27))/2) := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega), if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega)]
  rw [if_neg (show ¬ (k < 4*t+23) by omega), if_neg (show ¬ (k < 4*t+24) by omega), if_neg (show ¬ (k < 6*t+24) by omega), if_neg (show ¬ (k < 6*t+25) by omega)]
  rw [if_neg (show ¬ (k < 6*t+26) by omega), if_neg (show ¬ (k < 6*t+27) by omega), if_pos (show k < 8*t+29 by omega), if_pos hr]

lemma FB1_b18_1 (t k : ℕ) (h1 : 6*t+27 ≤ k) (h2 : k < 8*t+29) (hr : (k-(6*t+27))%2 = 1) :
    FB1_f t k = 9+4*((k-(6*t+27))/2) := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega), if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega)]
  rw [if_neg (show ¬ (k < 4*t+23) by omega), if_neg (show ¬ (k < 4*t+24) by omega), if_neg (show ¬ (k < 6*t+24) by omega), if_neg (show ¬ (k < 6*t+25) by omega)]
  rw [if_neg (show ¬ (k < 6*t+26) by omega), if_neg (show ¬ (k < 6*t+27) by omega), if_pos (show k < 8*t+29 by omega), if_neg (show ¬ ((k-(6*t+27))%2 = 0) by omega)]

lemma FB1_a19 (t k : ℕ) (hk : k = 8*t+29) : FB1_f t k = 4*t+21 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega), if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega)]
  rw [if_neg (show ¬ (k < 4*t+23) by omega), if_neg (show ¬ (k < 4*t+24) by omega), if_neg (show ¬ (k < 6*t+24) by omega), if_neg (show ¬ (k < 6*t+25) by omega)]
  rw [if_neg (show ¬ (k < 6*t+26) by omega), if_neg (show ¬ (k < 6*t+27) by omega), if_neg (show ¬ (k < 8*t+29) by omega), if_pos (show k < 8*t+30 by omega)]

lemma FB1_a20 (t k : ℕ) (hk : k = 8*t+30) : FB1_f t k = 4*t+13 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega), if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega)]
  rw [if_neg (show ¬ (k < 4*t+23) by omega), if_neg (show ¬ (k < 4*t+24) by omega), if_neg (show ¬ (k < 6*t+24) by omega), if_neg (show ¬ (k < 6*t+25) by omega)]
  rw [if_neg (show ¬ (k < 6*t+26) by omega), if_neg (show ¬ (k < 6*t+27) by omega), if_neg (show ¬ (k < 8*t+29) by omega), if_neg (show ¬ (k < 8*t+30) by omega)]
  rw [if_pos (show k < 8*t+31 by omega)]

lemma FB1_a21 (t k : ℕ) (hk : k = 8*t+31) : FB1_f t k = 4*t+17 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega), if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega)]
  rw [if_neg (show ¬ (k < 4*t+23) by omega), if_neg (show ¬ (k < 4*t+24) by omega), if_neg (show ¬ (k < 6*t+24) by omega), if_neg (show ¬ (k < 6*t+25) by omega)]
  rw [if_neg (show ¬ (k < 6*t+26) by omega), if_neg (show ¬ (k < 6*t+27) by omega), if_neg (show ¬ (k < 8*t+29) by omega), if_neg (show ¬ (k < 8*t+30) by omega)]
  rw [if_neg (show ¬ (k < 8*t+31) by omega), if_pos (show k < 8*t+32 by omega)]

lemma FB1_a22 (t k : ℕ) (hk : k = 8*t+32) : FB1_f t k = 4*t+15 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega), if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega)]
  rw [if_neg (show ¬ (k < 4*t+23) by omega), if_neg (show ¬ (k < 4*t+24) by omega), if_neg (show ¬ (k < 6*t+24) by omega), if_neg (show ¬ (k < 6*t+25) by omega)]
  rw [if_neg (show ¬ (k < 6*t+26) by omega), if_neg (show ¬ (k < 6*t+27) by omega), if_neg (show ¬ (k < 8*t+29) by omega), if_neg (show ¬ (k < 8*t+30) by omega)]
  rw [if_neg (show ¬ (k < 8*t+31) by omega), if_neg (show ¬ (k < 8*t+32) by omega), if_pos (show k < 8*t+33 by omega)]

lemma FB1_a23 (t k : ℕ) (hk : k = 8*t+33) : FB1_f t k = 4*t+19 := by
  unfold FB1_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+18) by omega)]
  rw [if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega), if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega)]
  rw [if_neg (show ¬ (k < 4*t+23) by omega), if_neg (show ¬ (k < 4*t+24) by omega), if_neg (show ¬ (k < 6*t+24) by omega), if_neg (show ¬ (k < 6*t+25) by omega)]
  rw [if_neg (show ¬ (k < 6*t+26) by omega), if_neg (show ¬ (k < 6*t+27) by omega), if_neg (show ¬ (k < 8*t+29) by omega), if_neg (show ¬ (k < 8*t+30) by omega)]
  rw [if_neg (show ¬ (k < 8*t+31) by omega), if_neg (show ¬ (k < 8*t+32) by omega), if_neg (show ¬ (k < 8*t+33) by omega)]

lemma FB1_s0 (t k : ℕ) (hk : k = 1) : FB1_f t k + FB1_f t (k+1) = 8*t+34 := by
  have a1 := FB1_a0 t k hk
  have a2 := FB1_a1 t (k+1) (by omega)
  omega

lemma FB1_s1 (t k : ℕ) (hk : k = 2) : FB1_f t k + FB1_f t (k+1) = 16*t+60 := by
  have a1 := FB1_a1 t k hk
  have a2 := FB1_a2 t (k+1) (by omega)
  omega

lemma FB1_s2 (t k : ℕ) (hk : k = 3) : FB1_f t k + FB1_f t (k+1) = 8*t+34 := by
  have a1 := FB1_a2 t k hk
  have a2 := FB1_a3 t (k+1) (by omega)
  omega

lemma FB1_s3 (t k : ℕ) (hk : k = 4) : FB1_f t k + FB1_f t (k+1) = 8*t+30 := by
  have a1 := FB1_a3 t k hk
  have a2 := FB1_a4 t (k+1) (by omega)
  omega

lemma FB1_s4 (t k : ℕ) (hk : k = 5) : FB1_f t k + FB1_f t (k+1) = 16*t+60 := by
  have a1 := FB1_a4 t k hk
  have a2 := FB1_a5 t (k+1) (by omega)
  omega

lemma FB1_s5 (t k : ℕ) (hk : k = 6) : FB1_f t k + FB1_f t (k+1) = 8*t+34 := by
  have a1 := FB1_a5 t k hk
  have a2 := FB1_a6 t (k+1) (by omega)
  omega

lemma FB1_s6 (t k : ℕ) (hk : k = 7) : FB1_f t k + FB1_f t (k+1) = 4*t+17 := by
  have a1 := FB1_a6 t k hk
  by_cases hc : k+1 < 4*t+18
  · have a2 := FB1_b7_0 t (k+1) (by omega) hc (by omega)
    omega
  · have a2 := FB1_a8 t (k+1) (by omega)
    omega

lemma FB1_s7_0 (t k : ℕ) (h1 : 8 ≤ k) (h2 : k < 4*t+18) (hr : (k-8)%2 = 0) :
    FB1_f t k + FB1_f t (k+1) = 8*t+34 := by
  have a1 := FB1_b7_0 t k h1 h2 hr
  have a2 := FB1_b7_1 t (k+1) (by omega) (by omega) (by omega)
  omega

lemma FB1_s7_1 (t k : ℕ) (h1 : 8 ≤ k) (h2 : k < 4*t+18) (hr : (k-8)%2 = 1) :
    FB1_f t k + FB1_f t (k+1) = 8*t+32 := by
  have a1 := FB1_b7_1 t k h1 h2 hr
  by_cases hc : k+1 < 4*t+18
  · have a2 := FB1_b7_0 t (k+1) (by omega) hc (by omega)
    omega
  · have a2 := FB1_a8 t (k+1) (by omega)
    omega

lemma FB1_s8 (t k : ℕ) (hk : k = 4*t+18) : FB1_f t k + FB1_f t (k+1) = 8*t+34 := by
  have a1 := FB1_a8 t k hk
  have a2 := FB1_a9 t (k+1) (by omega)
  omega

lemma FB1_s9 (t k : ℕ) (hk : k = 4*t+19) : FB1_f t k + FB1_f t (k+1) = 16*t+60 := by
  have a1 := FB1_a9 t k hk
  have a2 := FB1_a10 t (k+1) (by omega)
  omega

lemma FB1_s10 (t k : ℕ) (hk : k = 4*t+20) : FB1_f t k + FB1_f t (k+1) = 8*t+34 := by
  have a1 := FB1_a10 t k hk
  have a2 := FB1_a11 t (k+1) (by omega)
  omega

lemma FB1_s11 (t k : ℕ) (hk : k = 4*t+21) : FB1_f t k + FB1_f t (k+1) = 8*t+32 := by
  have a1 := FB1_a11 t k hk
  have a2 := FB1_a12 t (k+1) (by omega)
  omega

lemma FB1_s12 (t k : ℕ) (hk : k = 4*t+22) : FB1_f t k + FB1_f t (k+1) = 8*t+34 := by
  have a1 := FB1_a12 t k hk
  have a2 := FB1_a13 t (k+1) (by omega)
  omega

lemma FB1_s13 (t k : ℕ) (hk : k = 4*t+23) : FB1_f t k + FB1_f t (k+1) = 4*t+15 := by
  have a1 := FB1_a13 t k hk
  by_cases hc : k+1 < 6*t+24
  · have a2 := FB1_b14_0 t (k+1) (by omega) hc (by omega)
    omega
  · have a2 := FB1_a15 t (k+1) (by omega)
    omega

lemma FB1_s14_0 (t k : ℕ) (h1 : 4*t+24 ≤ k) (h2 : k < 6*t+24) (hr : (k-(4*t+24))%2 = 0) :
    FB1_f t k + FB1_f t (k+1) = 8*t+34 := by
  have a1 := FB1_b14_0 t k h1 h2 hr
  have a2 := FB1_b14_1 t (k+1) (by omega) (by omega) (by omega)
  omega

lemma FB1_s14_1 (t k : ℕ) (h1 : 4*t+24 ≤ k) (h2 : k < 6*t+24) (hr : (k-(4*t+24))%2 = 1) :
    FB1_f t k + FB1_f t (k+1) = 8*t+30 := by
  have a1 := FB1_b14_1 t k h1 h2 hr
  by_cases hc : k+1 < 6*t+24
  · have a2 := FB1_b14_0 t (k+1) (by omega) hc (by omega)
    omega
  · have a2 := FB1_a15 t (k+1) (by omega)
    omega

lemma FB1_s15 (t k : ℕ) (hk : k = 6*t+24) : FB1_f t k + FB1_f t (k+1) = 8*t+34 := by
  have a1 := FB1_a15 t k hk
  have a2 := FB1_a16 t (k+1) (by omega)
  omega

lemma FB1_s16 (t k : ℕ) (hk : k = 6*t+25) : FB1_f t k + FB1_f t (k+1) = 8*t+30 := by
  have a1 := FB1_a16 t k hk
  have a2 := FB1_a17 t (k+1) (by omega)
  omega

lemma FB1_s17 (t k : ℕ) (hk : k = 6*t+26) : FB1_f t k + FB1_f t (k+1) = 8*t+32 := by
  have a1 := FB1_a17 t k hk
  by_cases hc : k+1 < 8*t+29
  · have a2 := FB1_b18_0 t (k+1) (by omega) hc (by omega)
    omega
  · have a2 := FB1_a19 t (k+1) (by omega)
    omega

lemma FB1_s18_0 (t k : ℕ) (h1 : 6*t+27 ≤ k) (h2 : k < 8*t+29) (hr : (k-(6*t+27))%2 = 0) :
    FB1_f t k + FB1_f t (k+1) = 8*t+34 := by
  have a1 := FB1_b18_0 t k h1 h2 hr
  have a2 := FB1_b18_1 t (k+1) (by omega) (by omega) (by omega)
  omega

lemma FB1_s18_1 (t k : ℕ) (h1 : 6*t+27 ≤ k) (h2 : k < 8*t+29) (hr : (k-(6*t+27))%2 = 1) :
    FB1_f t k + FB1_f t (k+1) = 8*t+30 := by
  have a1 := FB1_b18_1 t k h1 h2 hr
  by_cases hc : k+1 < 8*t+29
  · have a2 := FB1_b18_0 t (k+1) (by omega) hc (by omega)
    omega
  · have a2 := FB1_a19 t (k+1) (by omega)
    omega

lemma FB1_s19 (t k : ℕ) (hk : k = 8*t+29) : FB1_f t k + FB1_f t (k+1) = 8*t+34 := by
  have a1 := FB1_a19 t k hk
  have a2 := FB1_a20 t (k+1) (by omega)
  omega

lemma FB1_s20 (t k : ℕ) (hk : k = 8*t+30) : FB1_f t k + FB1_f t (k+1) = 8*t+30 := by
  have a1 := FB1_a20 t k hk
  have a2 := FB1_a21 t (k+1) (by omega)
  omega

lemma FB1_s21 (t k : ℕ) (hk : k = 8*t+31) : FB1_f t k + FB1_f t (k+1) = 8*t+32 := by
  have a1 := FB1_a21 t k hk
  have a2 := FB1_a22 t (k+1) (by omega)
  omega

lemma FB1_s22 (t k : ℕ) (hk : k = 8*t+32) : FB1_f t k + FB1_f t (k+1) = 8*t+34 := by
  have a1 := FB1_a22 t k hk
  have a2 := FB1_a23 t (k+1) (by omega)
  omega

lemma FB1_map (t k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 8*t+33) :
    1 ≤ FB1_f t k ∧ FB1_f t k ≤ 8*t+33 := by
  by_cases c0 : k < 2
  · have a1 := FB1_a0 t k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := FB1_a1 t k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := FB1_a2 t k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := FB1_a3 t k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := FB1_a4 t k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := FB1_a5 t k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := FB1_a6 t k (by omega)
    omega
  by_cases c7 : k < 4*t+18
  · have hr : (k-8)%2 = 0 ∨ (k-8)%2 = 1 := by omega
    rcases hr with hr | hr
    · have a1 := FB1_b7_0 t k (by omega) c7 hr
      omega
    · have a1 := FB1_b7_1 t k (by omega) c7 hr
      omega
  by_cases c8 : k < 4*t+19
  · have a1 := FB1_a8 t k (by omega)
    omega
  by_cases c9 : k < 4*t+20
  · have a1 := FB1_a9 t k (by omega)
    omega
  by_cases c10 : k < 4*t+21
  · have a1 := FB1_a10 t k (by omega)
    omega
  by_cases c11 : k < 4*t+22
  · have a1 := FB1_a11 t k (by omega)
    omega
  by_cases c12 : k < 4*t+23
  · have a1 := FB1_a12 t k (by omega)
    omega
  by_cases c13 : k < 4*t+24
  · have a1 := FB1_a13 t k (by omega)
    omega
  by_cases c14 : k < 6*t+24
  · have hr : (k-(4*t+24))%2 = 0 ∨ (k-(4*t+24))%2 = 1 := by omega
    rcases hr with hr | hr
    · have a1 := FB1_b14_0 t k (by omega) c14 hr
      omega
    · have a1 := FB1_b14_1 t k (by omega) c14 hr
      omega
  by_cases c15 : k < 6*t+25
  · have a1 := FB1_a15 t k (by omega)
    omega
  by_cases c16 : k < 6*t+26
  · have a1 := FB1_a16 t k (by omega)
    omega
  by_cases c17 : k < 6*t+27
  · have a1 := FB1_a17 t k (by omega)
    omega
  by_cases c18 : k < 8*t+29
  · have hr : (k-(6*t+27))%2 = 0 ∨ (k-(6*t+27))%2 = 1 := by omega
    rcases hr with hr | hr
    · have a1 := FB1_b18_0 t k (by omega) c18 hr
      omega
    · have a1 := FB1_b18_1 t k (by omega) c18 hr
      omega
  by_cases c19 : k < 8*t+30
  · have a1 := FB1_a19 t k (by omega)
    omega
  by_cases c20 : k < 8*t+31
  · have a1 := FB1_a20 t k (by omega)
    omega
  by_cases c21 : k < 8*t+32
  · have a1 := FB1_a21 t k (by omega)
    omega
  by_cases c22 : k < 8*t+33
  · have a1 := FB1_a22 t k (by omega)
    omega
  have a1 := FB1_a23 t k (by omega)
  omega

lemma FB1_first (t k : ℕ) (hk : k = 1) : FB1_f t k = 5 := by
  by_cases c0 : k < 2
  · have a1 := FB1_a0 t k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := FB1_a1 t k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := FB1_a2 t k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := FB1_a3 t k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := FB1_a4 t k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := FB1_a5 t k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := FB1_a6 t k (by omega)
    omega
  by_cases c7 : k < 4*t+18
  · have hr : (k-8)%2 = 0 ∨ (k-8)%2 = 1 := by omega
    rcases hr with hr | hr
    · have a1 := FB1_b7_0 t k (by omega) c7 hr
      omega
    · have a1 := FB1_b7_1 t k (by omega) c7 hr
      omega
  by_cases c8 : k < 4*t+19
  · have a1 := FB1_a8 t k (by omega)
    omega
  by_cases c9 : k < 4*t+20
  · have a1 := FB1_a9 t k (by omega)
    omega
  by_cases c10 : k < 4*t+21
  · have a1 := FB1_a10 t k (by omega)
    omega
  by_cases c11 : k < 4*t+22
  · have a1 := FB1_a11 t k (by omega)
    omega
  by_cases c12 : k < 4*t+23
  · have a1 := FB1_a12 t k (by omega)
    omega
  by_cases c13 : k < 4*t+24
  · have a1 := FB1_a13 t k (by omega)
    omega
  by_cases c14 : k < 6*t+24
  · have hr : (k-(4*t+24))%2 = 0 ∨ (k-(4*t+24))%2 = 1 := by omega
    rcases hr with hr | hr
    · have a1 := FB1_b14_0 t k (by omega) c14 hr
      omega
    · have a1 := FB1_b14_1 t k (by omega) c14 hr
      omega
  by_cases c15 : k < 6*t+25
  · have a1 := FB1_a15 t k (by omega)
    omega
  by_cases c16 : k < 6*t+26
  · have a1 := FB1_a16 t k (by omega)
    omega
  by_cases c17 : k < 6*t+27
  · have a1 := FB1_a17 t k (by omega)
    omega
  by_cases c18 : k < 8*t+29
  · have hr : (k-(6*t+27))%2 = 0 ∨ (k-(6*t+27))%2 = 1 := by omega
    rcases hr with hr | hr
    · have a1 := FB1_b18_0 t k (by omega) c18 hr
      omega
    · have a1 := FB1_b18_1 t k (by omega) c18 hr
      omega
  by_cases c19 : k < 8*t+30
  · have a1 := FB1_a19 t k (by omega)
    omega
  by_cases c20 : k < 8*t+31
  · have a1 := FB1_a20 t k (by omega)
    omega
  by_cases c21 : k < 8*t+32
  · have a1 := FB1_a21 t k (by omega)
    omega
  by_cases c22 : k < 8*t+33
  · have a1 := FB1_a22 t k (by omega)
    omega
  have a1 := FB1_a23 t k (by omega)
  omega

lemma FB1_ends (t : ℕ) : FB1_f t 1 < FB1_f t (8*t+33) := by
  have a1 := FB1_first t 1 rfl
  have a2 := FB1_a23 t (8*t+33) rfl
  omega

lemma FB1_surj (t : ℕ) (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 8*t+33) :
    ∃ k, 1 ≤ k ∧ k ≤ 8*t+33 ∧ FB1_f t k = y := by
  by_cases d0 : y < 1
  · omega
  by_cases d1 : y < 2
  · refine ⟨7, by omega, by omega, ?_⟩
    have a1 := FB1_a6 t (7) rfl
    omega
  by_cases d2 : y < 3
  · refine ⟨4*t+21, by omega, by omega, ?_⟩
    have a1 := FB1_a11 t (4*t+21) rfl
    omega
  by_cases d3 : y < 4
  · refine ⟨4, by omega, by omega, ?_⟩
    have a1 := FB1_a3 t (4) rfl
    omega
  by_cases d4 : y < 5
  · refine ⟨4*t+23, by omega, by omega, ?_⟩
    have a1 := FB1_a13 t (4*t+23) rfl
    omega
  by_cases d5 : y < 6
  · refine ⟨1, by omega, by omega, ?_⟩
    have a1 := FB1_a0 t (1) rfl
    omega
  by_cases d6 : y < 7
  · refine ⟨4*t+18, by omega, by omega, ?_⟩
    have a1 := FB1_a8 t (4*t+18) rfl
    omega
  by_cases d7 : y < 8
  · refine ⟨6*t+26, by omega, by omega, ?_⟩
    have a1 := FB1_a17 t (6*t+26) rfl
    omega
  by_cases d8 : y < 9
  · have hr : y % 4 = 0 := by omega
    refine ⟨8 + 2*((4*t+16-y)/2) + 0, by omega, by omega, ?_⟩
    have a1 := FB1_b7_0 t (8 + 2*((4*t+16-y)/2) + 0) (by omega) (by omega) (by omega)
    omega
  by_cases d9 : y < 11
  · have hr : y % 4 = 1 ∨ y % 4 = 2 := by omega
    rcases hr with hr | hr
    · refine ⟨6*t+27 + 2*((y-9)/4) + 1, by omega, by omega, ?_⟩
      have a1 := FB1_b18_1 t (6*t+27 + 2*((y-9)/4) + 1) (by omega) (by omega) (by omega)
      omega
    · refine ⟨8 + 2*((4*t+16-y)/2) + 0, by omega, by omega, ?_⟩
      have a1 := FB1_b7_0 t (8 + 2*((4*t+16-y)/2) + 0) (by omega) (by omega) (by omega)
      omega
  by_cases d10 : y < 12
  · refine ⟨6*t+24, by omega, by omega, ?_⟩
    have a1 := FB1_a15 t (6*t+24) rfl
    omega
  by_cases d11 : y < 15
  · have hr : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 := by omega
    rcases hr with hr | hr | hr
    · refine ⟨8 + 2*((4*t+16-y)/2) + 0, by omega, by omega, ?_⟩
      have a1 := FB1_b7_0 t (8 + 2*((4*t+16-y)/2) + 0) (by omega) (by omega) (by omega)
      omega
    · by_cases hq : ((y-9)/4) < t+1
      · refine ⟨6*t+27 + 2*((y-9)/4) + 1, by omega, by omega, ?_⟩
        have a1 := FB1_b18_1 t (6*t+27 + 2*((y-9)/4) + 1) (by omega) (by omega) (by omega)
        omega
      · refine ⟨8*t+30, by omega, by omega, ?_⟩
        have a1 := FB1_a20 t (8*t+30) rfl
        omega
    · refine ⟨8 + 2*((4*t+16-y)/2) + 0, by omega, by omega, ?_⟩
      have a1 := FB1_b7_0 t (8 + 2*((4*t+16-y)/2) + 0) (by omega) (by omega) (by omega)
      omega
  by_cases d12 : y < 4*t+10
  · have hr : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · refine ⟨8 + 2*((4*t+16-y)/2) + 0, by omega, by omega, ?_⟩
      have a1 := FB1_b7_0 t (8 + 2*((4*t+16-y)/2) + 0) (by omega) (by omega) (by omega)
      omega
    · refine ⟨6*t+27 + 2*((y-9)/4) + 1, by omega, by omega, ?_⟩
      have a1 := FB1_b18_1 t (6*t+27 + 2*((y-9)/4) + 1) (by omega) (by omega) (by omega)
      omega
    · refine ⟨8 + 2*((4*t+16-y)/2) + 0, by omega, by omega, ?_⟩
      have a1 := FB1_b7_0 t (8 + 2*((4*t+16-y)/2) + 0) (by omega) (by omega) (by omega)
      omega
    · refine ⟨4*t+24 + 2*((4*t+11-y)/4) + 0, by omega, by omega, ?_⟩
      have a1 := FB1_b14_0 t (4*t+24 + 2*((4*t+11-y)/4) + 0) (by omega) (by omega) (by omega)
      omega
  by_cases d13 : y < 4*t+12
  · have hr : y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases hr with hr | hr
    · refine ⟨8 + 2*((4*t+16-y)/2) + 0, by omega, by omega, ?_⟩
      have a1 := FB1_b7_0 t (8 + 2*((4*t+16-y)/2) + 0) (by omega) (by omega) (by omega)
      omega
    · refine ⟨4*t+24 + 2*((4*t+11-y)/4) + 0, by omega, by omega, ?_⟩
      have a1 := FB1_b14_0 t (4*t+24 + 2*((4*t+11-y)/4) + 0) (by omega) (by omega) (by omega)
      omega
  by_cases d14 : y < 4*t+13
  · have hr : y % 4 = 0 := by omega
    refine ⟨8 + 2*((4*t+16-y)/2) + 0, by omega, by omega, ?_⟩
    have a1 := FB1_b7_0 t (8 + 2*((4*t+16-y)/2) + 0) (by omega) (by omega) (by omega)
    omega
  by_cases d15 : y < 4*t+14
  · refine ⟨8*t+30, by omega, by omega, ?_⟩
    have a1 := FB1_a20 t (8*t+30) rfl
    omega
  by_cases d16 : y < 4*t+15
  · have hr : y % 4 = 2 := by omega
    refine ⟨8 + 2*((4*t+16-y)/2) + 0, by omega, by omega, ?_⟩
    have a1 := FB1_b7_0 t (8 + 2*((4*t+16-y)/2) + 0) (by omega) (by omega) (by omega)
    omega
  by_cases d17 : y < 4*t+16
  · refine ⟨8*t+32, by omega, by omega, ?_⟩
    have a1 := FB1_a22 t (8*t+32) rfl
    omega
  by_cases d18 : y < 4*t+17
  · have hr : y % 4 = 0 := by omega
    refine ⟨8 + 2*((4*t+16-y)/2) + 0, by omega, by omega, ?_⟩
    have a1 := FB1_b7_0 t (8 + 2*((4*t+16-y)/2) + 0) (by omega) (by omega) (by omega)
    omega
  by_cases d19 : y < 4*t+18
  · refine ⟨8*t+31, by omega, by omega, ?_⟩
    have a1 := FB1_a21 t (8*t+31) rfl
    omega
  by_cases d20 : y < 4*t+19
  · have hr : y % 4 = 2 := by omega
    refine ⟨8 + 2*((y-(4*t+18))/2) + 1, by omega, by omega, ?_⟩
    have a1 := FB1_b7_1 t (8 + 2*((y-(4*t+18))/2) + 1) (by omega) (by omega) (by omega)
    omega
  by_cases d21 : y < 4*t+20
  · refine ⟨8*t+33, by omega, by omega, ?_⟩
    have a1 := FB1_a23 t (8*t+33) rfl
    omega
  by_cases d22 : y < 4*t+21
  · have hr : y % 4 = 0 := by omega
    refine ⟨8 + 2*((y-(4*t+18))/2) + 1, by omega, by omega, ?_⟩
    have a1 := FB1_b7_1 t (8 + 2*((y-(4*t+18))/2) + 1) (by omega) (by omega) (by omega)
    omega
  by_cases d23 : y < 4*t+22
  · refine ⟨8*t+29, by omega, by omega, ?_⟩
    have a1 := FB1_a19 t (8*t+29) rfl
    omega
  by_cases d24 : y < 4*t+23
  · have hr : y % 4 = 2 := by omega
    refine ⟨8 + 2*((y-(4*t+18))/2) + 1, by omega, by omega, ?_⟩
    have a1 := FB1_b7_1 t (8 + 2*((y-(4*t+18))/2) + 1) (by omega) (by omega) (by omega)
    omega
  by_cases d25 : y < 4*t+25
  · have hr : y % 4 = 0 ∨ y % 4 = 3 := by omega
    rcases hr with hr | hr
    · refine ⟨8 + 2*((y-(4*t+18))/2) + 1, by omega, by omega, ?_⟩
      have a1 := FB1_b7_1 t (8 + 2*((y-(4*t+18))/2) + 1) (by omega) (by omega) (by omega)
      omega
    · by_cases hq : ((y-(4*t+23))/4) < t
      · refine ⟨4*t+24 + 2*((y-(4*t+23))/4) + 1, by omega, by omega, ?_⟩
        have a1 := FB1_b14_1 t (4*t+24 + 2*((y-(4*t+23))/4) + 1) (by omega) (by omega) (by omega)
        omega
      · refine ⟨6*t+25, by omega, by omega, ?_⟩
        have a1 := FB1_a16 t (6*t+25) rfl
        omega
  by_cases d26 : y < 8*t+20
  · have hr : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · refine ⟨8 + 2*((y-(4*t+18))/2) + 1, by omega, by omega, ?_⟩
      have a1 := FB1_b7_1 t (8 + 2*((y-(4*t+18))/2) + 1) (by omega) (by omega) (by omega)
      omega
    · refine ⟨6*t+27 + 2*((8*t+25-y)/4) + 0, by omega, by omega, ?_⟩
      have a1 := FB1_b18_0 t (6*t+27 + 2*((8*t+25-y)/4) + 0) (by omega) (by omega) (by omega)
      omega
    · refine ⟨8 + 2*((y-(4*t+18))/2) + 1, by omega, by omega, ?_⟩
      have a1 := FB1_b7_1 t (8 + 2*((y-(4*t+18))/2) + 1) (by omega) (by omega) (by omega)
      omega
    · refine ⟨4*t+24 + 2*((y-(4*t+23))/4) + 1, by omega, by omega, ?_⟩
      have a1 := FB1_b14_1 t (4*t+24 + 2*((y-(4*t+23))/4) + 1) (by omega) (by omega) (by omega)
      omega
  by_cases d27 : y < 8*t+23
  · have hr : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 := by omega
    rcases hr with hr | hr | hr
    · refine ⟨8 + 2*((y-(4*t+18))/2) + 1, by omega, by omega, ?_⟩
      have a1 := FB1_b7_1 t (8 + 2*((y-(4*t+18))/2) + 1) (by omega) (by omega) (by omega)
      omega
    · refine ⟨6*t+27 + 2*((8*t+25-y)/4) + 0, by omega, by omega, ?_⟩
      have a1 := FB1_b18_0 t (6*t+27 + 2*((8*t+25-y)/4) + 0) (by omega) (by omega) (by omega)
      omega
    · refine ⟨8 + 2*((y-(4*t+18))/2) + 1, by omega, by omega, ?_⟩
      have a1 := FB1_b7_1 t (8 + 2*((y-(4*t+18))/2) + 1) (by omega) (by omega) (by omega)
      omega
  by_cases d28 : y < 8*t+24
  · refine ⟨6*t+25, by omega, by omega, ?_⟩
    have a1 := FB1_a16 t (6*t+25) rfl
    omega
  by_cases d29 : y < 8*t+26
  · have hr : y % 4 = 0 ∨ y % 4 = 1 := by omega
    rcases hr with hr | hr
    · refine ⟨8 + 2*((y-(4*t+18))/2) + 1, by omega, by omega, ?_⟩
      have a1 := FB1_b7_1 t (8 + 2*((y-(4*t+18))/2) + 1) (by omega) (by omega) (by omega)
      omega
    · refine ⟨6*t+27 + 2*((8*t+25-y)/4) + 0, by omega, by omega, ?_⟩
      have a1 := FB1_b18_0 t (6*t+27 + 2*((8*t+25-y)/4) + 0) (by omega) (by omega) (by omega)
      omega
  by_cases d30 : y < 8*t+27
  · have hr : y % 4 = 2 := by omega
    refine ⟨8 + 2*((y-(4*t+18))/2) + 1, by omega, by omega, ?_⟩
    have a1 := FB1_b7_1 t (8 + 2*((y-(4*t+18))/2) + 1) (by omega) (by omega) (by omega)
    omega
  by_cases d31 : y < 8*t+28
  · refine ⟨5, by omega, by omega, ?_⟩
    have a1 := FB1_a4 t (5) rfl
    omega
  by_cases d32 : y < 8*t+29
  · refine ⟨4*t+19, by omega, by omega, ?_⟩
    have a1 := FB1_a9 t (4*t+19) rfl
    omega
  by_cases d33 : y < 8*t+30
  · refine ⟨2, by omega, by omega, ?_⟩
    have a1 := FB1_a1 t (2) rfl
    omega
  by_cases d34 : y < 8*t+31
  · refine ⟨4*t+22, by omega, by omega, ?_⟩
    have a1 := FB1_a12 t (4*t+22) rfl
    omega
  by_cases d35 : y < 8*t+32
  · refine ⟨3, by omega, by omega, ?_⟩
    have a1 := FB1_a2 t (3) rfl
    omega
  by_cases d36 : y < 8*t+33
  · refine ⟨4*t+20, by omega, by omega, ?_⟩
    have a1 := FB1_a10 t (4*t+20) rfl
    omega
  refine ⟨6, by omega, by omega, ?_⟩
  have a1 := FB1_a5 t (6) rfl
  omega

def FB1_g (t k : ℕ) : ℚ := (1:ℚ) / ((FB1_f t k : ℚ) + (FB1_f t (k+1) : ℚ))

lemma FB1_p0 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (2), FB1_g t k = (1:ℚ) / ((8*t+34 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (1) (2) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s0 t (1) rfl]

lemma FB1_p1 (t : ℕ) : ∑ k ∈ Finset.Ico (2) (3), FB1_g t k = (1:ℚ) / ((16*t+60 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (2) (3) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s1 t (2) rfl]

lemma FB1_p2 (t : ℕ) : ∑ k ∈ Finset.Ico (3) (4), FB1_g t k = (1:ℚ) / ((8*t+34 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (3) (4) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s2 t (3) rfl]

lemma FB1_p3 (t : ℕ) : ∑ k ∈ Finset.Ico (4) (5), FB1_g t k = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (4) (5) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s3 t (4) rfl]

lemma FB1_p4 (t : ℕ) : ∑ k ∈ Finset.Ico (5) (6), FB1_g t k = (1:ℚ) / ((16*t+60 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (5) (6) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s4 t (5) rfl]

lemma FB1_p5 (t : ℕ) : ∑ k ∈ Finset.Ico (6) (7), FB1_g t k = (1:ℚ) / ((8*t+34 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (6) (7) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s5 t (6) rfl]

lemma FB1_p6 (t : ℕ) : ∑ k ∈ Finset.Ico (7) (8), FB1_g t k = (1:ℚ) / ((4*t+17 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (7) (8) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s6 t (7) rfl]

lemma FB1_p7 (t : ℕ) : ∑ k ∈ Finset.Ico (8) (4*t+18), FB1_g t k = ((2*t+5 : ℕ) : ℚ) * ((1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+32 : ℕ) : ℚ)) := by
  have r7_0 : ∀ j, j < 2*t+5 → FB1_g t (8 + 2*j + 0) = (1:ℚ) / ((8*t+34 : ℕ) : ℚ) := by
    intro j hj
    unfold FB1_g
    rw [← Nat.cast_add, FB1_s7_0 t (8 + 2*j + 0) (by omega) (by omega) (by omega)]
  have r7_1 : ∀ j, j < 2*t+5 → FB1_g t (8 + 2*j + 1) = (1:ℚ) / ((8*t+32 : ℕ) : ℚ) := by
    intro j hj
    unfold FB1_g
    rw [← Nat.cast_add, FB1_s7_1 t (8 + 2*j + 1) (by omega) (by omega) (by omega)]
  have hb := A322070.blocks (FB1_g t) (8) 2 (2*t+5) ((1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+32 : ℕ) : ℚ)) (by
    intro j hj
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, r7_0 j hj, r7_1 j hj]
    ring)
  rwa [show 8 + 2*(2*t+5) = 4*t+18 by omega] at hb

lemma FB1_p8 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+18) (4*t+19), FB1_g t k = (1:ℚ) / ((8*t+34 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (4*t+18) (4*t+19) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s8 t (4*t+18) rfl]

lemma FB1_p9 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+19) (4*t+20), FB1_g t k = (1:ℚ) / ((16*t+60 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (4*t+19) (4*t+20) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s9 t (4*t+19) rfl]

lemma FB1_p10 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+20) (4*t+21), FB1_g t k = (1:ℚ) / ((8*t+34 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (4*t+20) (4*t+21) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s10 t (4*t+20) rfl]

lemma FB1_p11 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+21) (4*t+22), FB1_g t k = (1:ℚ) / ((8*t+32 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (4*t+21) (4*t+22) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s11 t (4*t+21) rfl]

lemma FB1_p12 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+22) (4*t+23), FB1_g t k = (1:ℚ) / ((8*t+34 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (4*t+22) (4*t+23) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s12 t (4*t+22) rfl]

lemma FB1_p13 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+23) (4*t+24), FB1_g t k = (1:ℚ) / ((4*t+15 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (4*t+23) (4*t+24) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s13 t (4*t+23) rfl]

lemma FB1_p14 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+24) (6*t+24), FB1_g t k = ((t : ℕ) : ℚ) * ((1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ)) := by
  have r14_0 : ∀ j, j < t → FB1_g t (4*t+24 + 2*j + 0) = (1:ℚ) / ((8*t+34 : ℕ) : ℚ) := by
    intro j hj
    unfold FB1_g
    rw [← Nat.cast_add, FB1_s14_0 t (4*t+24 + 2*j + 0) (by omega) (by omega) (by omega)]
  have r14_1 : ∀ j, j < t → FB1_g t (4*t+24 + 2*j + 1) = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
    intro j hj
    unfold FB1_g
    rw [← Nat.cast_add, FB1_s14_1 t (4*t+24 + 2*j + 1) (by omega) (by omega) (by omega)]
  have hb := A322070.blocks (FB1_g t) (4*t+24) 2 (t) ((1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ)) (by
    intro j hj
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, r14_0 j hj, r14_1 j hj]
    ring)
  rwa [show 4*t+24 + 2*(t) = 6*t+24 by omega] at hb

lemma FB1_p15 (t : ℕ) : ∑ k ∈ Finset.Ico (6*t+24) (6*t+25), FB1_g t k = (1:ℚ) / ((8*t+34 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (6*t+24) (6*t+25) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s15 t (6*t+24) rfl]

lemma FB1_p16 (t : ℕ) : ∑ k ∈ Finset.Ico (6*t+25) (6*t+26), FB1_g t k = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (6*t+25) (6*t+26) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s16 t (6*t+25) rfl]

lemma FB1_p17 (t : ℕ) : ∑ k ∈ Finset.Ico (6*t+26) (6*t+27), FB1_g t k = (1:ℚ) / ((8*t+32 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (6*t+26) (6*t+27) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s17 t (6*t+26) rfl]

lemma FB1_p18 (t : ℕ) : ∑ k ∈ Finset.Ico (6*t+27) (8*t+29), FB1_g t k = ((t+1 : ℕ) : ℚ) * ((1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ)) := by
  have r18_0 : ∀ j, j < t+1 → FB1_g t (6*t+27 + 2*j + 0) = (1:ℚ) / ((8*t+34 : ℕ) : ℚ) := by
    intro j hj
    unfold FB1_g
    rw [← Nat.cast_add, FB1_s18_0 t (6*t+27 + 2*j + 0) (by omega) (by omega) (by omega)]
  have r18_1 : ∀ j, j < t+1 → FB1_g t (6*t+27 + 2*j + 1) = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
    intro j hj
    unfold FB1_g
    rw [← Nat.cast_add, FB1_s18_1 t (6*t+27 + 2*j + 1) (by omega) (by omega) (by omega)]
  have hb := A322070.blocks (FB1_g t) (6*t+27) 2 (t+1) ((1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ)) (by
    intro j hj
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, r18_0 j hj, r18_1 j hj]
    ring)
  rwa [show 6*t+27 + 2*(t+1) = 8*t+29 by omega] at hb

lemma FB1_p19 (t : ℕ) : ∑ k ∈ Finset.Ico (8*t+29) (8*t+30), FB1_g t k = (1:ℚ) / ((8*t+34 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (8*t+29) (8*t+30) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s19 t (8*t+29) rfl]

lemma FB1_p20 (t : ℕ) : ∑ k ∈ Finset.Ico (8*t+30) (8*t+31), FB1_g t k = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (8*t+30) (8*t+31) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s20 t (8*t+30) rfl]

lemma FB1_p21 (t : ℕ) : ∑ k ∈ Finset.Ico (8*t+31) (8*t+32), FB1_g t k = (1:ℚ) / ((8*t+32 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (8*t+31) (8*t+32) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s21 t (8*t+31) rfl]

lemma FB1_p22 (t : ℕ) : ∑ k ∈ Finset.Ico (8*t+32) (8*t+33), FB1_g t k = (1:ℚ) / ((8*t+34 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB1_g t) (8*t+32) (8*t+33) (by omega)]
  unfold FB1_g
  rw [← Nat.cast_add, FB1_s22 t (8*t+32) rfl]

lemma FB1_d0 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (7), FB1_g t k = (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((16*t+60 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((16*t+60 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) := by
  have c1 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (2) by omega) (show (2) ≤ (3) by omega)
  have c2 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (3) by omega) (show (3) ≤ (4) by omega)
  have c3 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (4) by omega) (show (4) ≤ (5) by omega)
  have c4 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (5) by omega) (show (5) ≤ (6) by omega)
  have c5 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (6) by omega) (show (6) ≤ (7) by omega)
  rw [← c5, ← c4, ← c3, ← c2, ← c1, FB1_p0 t, FB1_p1 t, FB1_p2 t, FB1_p3 t, FB1_p4 t, FB1_p5 t]

lemma FB1_d6 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (4*t+22), FB1_g t k = (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((16*t+60 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((16*t+60 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((4*t+17 : ℕ) : ℚ) + ((2*t+5 : ℕ) : ℚ) * ((1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+32 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((16*t+60 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+32 : ℕ) : ℚ) := by
  have c6 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (7) by omega) (show (7) ≤ (8) by omega)
  have c7 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (8) by omega) (show (8) ≤ (4*t+18) by omega)
  have c8 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (4*t+18) by omega) (show (4*t+18) ≤ (4*t+19) by omega)
  have c9 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (4*t+19) by omega) (show (4*t+19) ≤ (4*t+20) by omega)
  have c10 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (4*t+20) by omega) (show (4*t+20) ≤ (4*t+21) by omega)
  have c11 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (4*t+21) by omega) (show (4*t+21) ≤ (4*t+22) by omega)
  rw [← c11, ← c10, ← c9, ← c8, ← c7, ← c6, FB1_d0 t, FB1_p6 t, FB1_p7 t, FB1_p8 t, FB1_p9 t, FB1_p10 t, FB1_p11 t]

lemma FB1_d12 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (6*t+27), FB1_g t k = (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((16*t+60 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((16*t+60 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((4*t+17 : ℕ) : ℚ) + ((2*t+5 : ℕ) : ℚ) * ((1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+32 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((16*t+60 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+32 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((4*t+15 : ℕ) : ℚ) + ((t : ℕ) : ℚ) * ((1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+32 : ℕ) : ℚ) := by
  have c12 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (4*t+22) by omega) (show (4*t+22) ≤ (4*t+23) by omega)
  have c13 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (4*t+23) by omega) (show (4*t+23) ≤ (4*t+24) by omega)
  have c14 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (4*t+24) by omega) (show (4*t+24) ≤ (6*t+24) by omega)
  have c15 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (6*t+24) by omega) (show (6*t+24) ≤ (6*t+25) by omega)
  have c16 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (6*t+25) by omega) (show (6*t+25) ≤ (6*t+26) by omega)
  have c17 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (6*t+26) by omega) (show (6*t+26) ≤ (6*t+27) by omega)
  rw [← c17, ← c16, ← c15, ← c14, ← c13, ← c12, FB1_d6 t, FB1_p12 t, FB1_p13 t, FB1_p14 t, FB1_p15 t, FB1_p16 t, FB1_p17 t]

lemma FB1_d18 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (8*t+33), FB1_g t k = (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((16*t+60 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((16*t+60 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((4*t+17 : ℕ) : ℚ) + ((2*t+5 : ℕ) : ℚ) * ((1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+32 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((16*t+60 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+32 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((4*t+15 : ℕ) : ℚ) + ((t : ℕ) : ℚ) * ((1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+32 : ℕ) : ℚ) + ((t+1 : ℕ) : ℚ) * ((1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+32 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) := by
  have c18 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (6*t+27) by omega) (show (6*t+27) ≤ (8*t+29) by omega)
  have c19 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (8*t+29) by omega) (show (8*t+29) ≤ (8*t+30) by omega)
  have c20 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (8*t+30) by omega) (show (8*t+30) ≤ (8*t+31) by omega)
  have c21 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (8*t+31) by omega) (show (8*t+31) ≤ (8*t+32) by omega)
  have c22 := Finset.sum_Ico_consecutive (FB1_g t) (show (1) ≤ (8*t+32) by omega) (show (8*t+32) ≤ (8*t+33) by omega)
  rw [← c22, ← c21, ← c20, ← c19, ← c18, FB1_d12 t, FB1_p18 t, FB1_p19 t, FB1_p20 t, FB1_p21 t, FB1_p22 t]

lemma FB1_id (t : ℕ) : (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((16*t+60 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((16*t+60 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((4*t+17 : ℕ) : ℚ) + ((2*t+5 : ℕ) : ℚ) * ((1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+32 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((16*t+60 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+32 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((4*t+15 : ℕ) : ℚ) + ((t : ℕ) : ℚ) * ((1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+32 : ℕ) : ℚ) + ((t+1 : ℕ) : ℚ) * ((1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+32 : ℕ) : ℚ) + (1:ℚ) / ((8*t+34 : ℕ) : ℚ) = 1 := by
  push_cast
  have hd0 : ((4 : ℚ) * (t : ℚ) + 15) ≠ 0 := by positivity
  have hd1 : ((4 : ℚ) * (t : ℚ) + 17) ≠ 0 := by positivity
  have hd2 : ((8 : ℚ) * (t : ℚ) + 30) ≠ 0 := by positivity
  have hd3 : ((8 : ℚ) * (t : ℚ) + 32) ≠ 0 := by positivity
  have hd4 : ((8 : ℚ) * (t : ℚ) + 34) ≠ 0 := by positivity
  have hd5 : ((16 : ℚ) * (t : ℚ) + 60) ≠ 0 := by positivity
  field_simp
  ring

lemma FB1_sum (t : ℕ) : ∑ k ∈ Finset.Ico 1 (8*t+33), FB1_g t k = 1 := by
  rw [FB1_d18 t]
  exact FB1_id t

theorem FB1_main (t : ℕ) : A322070.Good (8*t+33) :=
  A322070.finish (8*t+33) (FB1_f t) (FB1_map t) (FB1_surj t) (FB1_ends t) (FB1_sum t)

def FB5_f (t k : ℕ) : ℕ :=
    if k < 2 then 5 else
    if k < 3 then 8*t+25 else
    if k < 4 then 8*t+27 else
    if k < 5 then 3 else
    if k < 6 then 8*t+23 else
    if k < 7 then 8*t+29 else
    if k < 8 then 1 else
    if k < 4*t+16 then (if (k-8)%2 = 0 then 4*t+14-2*((k-8)/2) else 4*t+16+2*((k-8)/2)) else
    if k < 4*t+17 then 6 else
    if k < 4*t+18 then 8*t+24 else
    if k < 4*t+19 then 8*t+28 else
    if k < 4*t+20 then 2 else
    if k < 4*t+21 then 8*t+26 else
    if k < 4*t+22 then 4 else
    if k < 6*t+22 then (if (k-(4*t+22))%2 = 0 then 4*t+9-4*((k-(4*t+22))/2) else 4*t+21+4*((k-(4*t+22))/2)) else
    if k < 6*t+23 then 9 else
    if k < 6*t+24 then 8*t+21 else
    if k < 6*t+25 then 7 else
    if k < 8*t+25 then (if (k-(6*t+25))%2 = 0 then 8*t+19-4*((k-(6*t+25))/2) else 11+4*((k-(6*t+25))/2)) else
    if k < 8*t+26 then 4*t+19 else
    if k < 8*t+27 then 4*t+11 else
    if k < 8*t+28 then 4*t+15 else
    if k < 8*t+29 then 4*t+13 else
    4*t+17

lemma FB5_a0 (t k : ℕ) (hk : k = 1) : FB5_f t k = 5 := by
  unfold FB5_f
  rw [if_pos (show k < 2 by omega)]

lemma FB5_a1 (t k : ℕ) (hk : k = 2) : FB5_f t k = 8*t+25 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 3 by omega)]

lemma FB5_a2 (t k : ℕ) (hk : k = 3) : FB5_f t k = 8*t+27 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_pos (show k < 4 by omega)]

lemma FB5_a3 (t k : ℕ) (hk : k = 4) : FB5_f t k = 3 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_pos (show k < 5 by omega)]

lemma FB5_a4 (t k : ℕ) (hk : k = 5) : FB5_f t k = 8*t+23 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_pos (show k < 6 by omega)]

lemma FB5_a5 (t k : ℕ) (hk : k = 6) : FB5_f t k = 8*t+29 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 7 by omega)]

lemma FB5_a6 (t k : ℕ) (hk : k = 7) : FB5_f t k = 1 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_pos (show k < 8 by omega)]

lemma FB5_b7_0 (t k : ℕ) (h1 : 8 ≤ k) (h2 : k < 4*t+16) (hr : (k-8)%2 = 0) :
    FB5_f t k = 4*t+14-2*((k-8)/2) := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_pos (show k < 4*t+16 by omega)]
  rw [if_pos hr]

lemma FB5_b7_1 (t k : ℕ) (h1 : 8 ≤ k) (h2 : k < 4*t+16) (hr : (k-8)%2 = 1) :
    FB5_f t k = 4*t+16+2*((k-8)/2) := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_pos (show k < 4*t+16 by omega)]
  rw [if_neg (show ¬ ((k-8)%2 = 0) by omega)]

lemma FB5_a8 (t k : ℕ) (hk : k = 4*t+16) : FB5_f t k = 6 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_pos (show k < 4*t+17 by omega)]

lemma FB5_a9 (t k : ℕ) (hk : k = 4*t+17) : FB5_f t k = 8*t+24 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_pos (show k < 4*t+18 by omega)]

lemma FB5_a10 (t k : ℕ) (hk : k = 4*t+18) : FB5_f t k = 8*t+28 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_pos (show k < 4*t+19 by omega)]

lemma FB5_a11 (t k : ℕ) (hk : k = 4*t+19) : FB5_f t k = 2 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_pos (show k < 4*t+20 by omega)]

lemma FB5_a12 (t k : ℕ) (hk : k = 4*t+20) : FB5_f t k = 8*t+26 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_pos (show k < 4*t+21 by omega)]

lemma FB5_a13 (t k : ℕ) (hk : k = 4*t+21) : FB5_f t k = 4 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_pos (show k < 4*t+22 by omega)]

lemma FB5_b14_0 (t k : ℕ) (h1 : 4*t+22 ≤ k) (h2 : k < 6*t+22) (hr : (k-(4*t+22))%2 = 0) :
    FB5_f t k = 4*t+9-4*((k-(4*t+22))/2) := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega), if_pos (show k < 6*t+22 by omega), if_pos hr]

lemma FB5_b14_1 (t k : ℕ) (h1 : 4*t+22 ≤ k) (h2 : k < 6*t+22) (hr : (k-(4*t+22))%2 = 1) :
    FB5_f t k = 4*t+21+4*((k-(4*t+22))/2) := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega), if_pos (show k < 6*t+22 by omega), if_neg (show ¬ ((k-(4*t+22))%2 = 0) by omega)]

lemma FB5_a15 (t k : ℕ) (hk : k = 6*t+22) : FB5_f t k = 9 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega), if_neg (show ¬ (k < 6*t+22) by omega), if_pos (show k < 6*t+23 by omega)]

lemma FB5_a16 (t k : ℕ) (hk : k = 6*t+23) : FB5_f t k = 8*t+21 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega), if_neg (show ¬ (k < 6*t+22) by omega), if_neg (show ¬ (k < 6*t+23) by omega)]
  rw [if_pos (show k < 6*t+24 by omega)]

lemma FB5_a17 (t k : ℕ) (hk : k = 6*t+24) : FB5_f t k = 7 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega), if_neg (show ¬ (k < 6*t+22) by omega), if_neg (show ¬ (k < 6*t+23) by omega)]
  rw [if_neg (show ¬ (k < 6*t+24) by omega), if_pos (show k < 6*t+25 by omega)]

lemma FB5_b18_0 (t k : ℕ) (h1 : 6*t+25 ≤ k) (h2 : k < 8*t+25) (hr : (k-(6*t+25))%2 = 0) :
    FB5_f t k = 8*t+19-4*((k-(6*t+25))/2) := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega), if_neg (show ¬ (k < 6*t+22) by omega), if_neg (show ¬ (k < 6*t+23) by omega)]
  rw [if_neg (show ¬ (k < 6*t+24) by omega), if_neg (show ¬ (k < 6*t+25) by omega), if_pos (show k < 8*t+25 by omega), if_pos hr]

lemma FB5_b18_1 (t k : ℕ) (h1 : 6*t+25 ≤ k) (h2 : k < 8*t+25) (hr : (k-(6*t+25))%2 = 1) :
    FB5_f t k = 11+4*((k-(6*t+25))/2) := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega), if_neg (show ¬ (k < 6*t+22) by omega), if_neg (show ¬ (k < 6*t+23) by omega)]
  rw [if_neg (show ¬ (k < 6*t+24) by omega), if_neg (show ¬ (k < 6*t+25) by omega), if_pos (show k < 8*t+25 by omega), if_neg (show ¬ ((k-(6*t+25))%2 = 0) by omega)]

lemma FB5_a19 (t k : ℕ) (hk : k = 8*t+25) : FB5_f t k = 4*t+19 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega), if_neg (show ¬ (k < 6*t+22) by omega), if_neg (show ¬ (k < 6*t+23) by omega)]
  rw [if_neg (show ¬ (k < 6*t+24) by omega), if_neg (show ¬ (k < 6*t+25) by omega), if_neg (show ¬ (k < 8*t+25) by omega), if_pos (show k < 8*t+26 by omega)]

lemma FB5_a20 (t k : ℕ) (hk : k = 8*t+26) : FB5_f t k = 4*t+11 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega), if_neg (show ¬ (k < 6*t+22) by omega), if_neg (show ¬ (k < 6*t+23) by omega)]
  rw [if_neg (show ¬ (k < 6*t+24) by omega), if_neg (show ¬ (k < 6*t+25) by omega), if_neg (show ¬ (k < 8*t+25) by omega), if_neg (show ¬ (k < 8*t+26) by omega)]
  rw [if_pos (show k < 8*t+27 by omega)]

lemma FB5_a21 (t k : ℕ) (hk : k = 8*t+27) : FB5_f t k = 4*t+15 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega), if_neg (show ¬ (k < 6*t+22) by omega), if_neg (show ¬ (k < 6*t+23) by omega)]
  rw [if_neg (show ¬ (k < 6*t+24) by omega), if_neg (show ¬ (k < 6*t+25) by omega), if_neg (show ¬ (k < 8*t+25) by omega), if_neg (show ¬ (k < 8*t+26) by omega)]
  rw [if_neg (show ¬ (k < 8*t+27) by omega), if_pos (show k < 8*t+28 by omega)]

lemma FB5_a22 (t k : ℕ) (hk : k = 8*t+28) : FB5_f t k = 4*t+13 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega), if_neg (show ¬ (k < 6*t+22) by omega), if_neg (show ¬ (k < 6*t+23) by omega)]
  rw [if_neg (show ¬ (k < 6*t+24) by omega), if_neg (show ¬ (k < 6*t+25) by omega), if_neg (show ¬ (k < 8*t+25) by omega), if_neg (show ¬ (k < 8*t+26) by omega)]
  rw [if_neg (show ¬ (k < 8*t+27) by omega), if_neg (show ¬ (k < 8*t+28) by omega), if_pos (show k < 8*t+29 by omega)]

lemma FB5_a23 (t k : ℕ) (hk : k = 8*t+29) : FB5_f t k = 4*t+17 := by
  unfold FB5_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega), if_neg (show ¬ (k < 6*t+22) by omega), if_neg (show ¬ (k < 6*t+23) by omega)]
  rw [if_neg (show ¬ (k < 6*t+24) by omega), if_neg (show ¬ (k < 6*t+25) by omega), if_neg (show ¬ (k < 8*t+25) by omega), if_neg (show ¬ (k < 8*t+26) by omega)]
  rw [if_neg (show ¬ (k < 8*t+27) by omega), if_neg (show ¬ (k < 8*t+28) by omega), if_neg (show ¬ (k < 8*t+29) by omega)]

lemma FB5_s0 (t k : ℕ) (hk : k = 1) : FB5_f t k + FB5_f t (k+1) = 8*t+30 := by
  have a1 := FB5_a0 t k hk
  have a2 := FB5_a1 t (k+1) (by omega)
  omega

lemma FB5_s1 (t k : ℕ) (hk : k = 2) : FB5_f t k + FB5_f t (k+1) = 16*t+52 := by
  have a1 := FB5_a1 t k hk
  have a2 := FB5_a2 t (k+1) (by omega)
  omega

lemma FB5_s2 (t k : ℕ) (hk : k = 3) : FB5_f t k + FB5_f t (k+1) = 8*t+30 := by
  have a1 := FB5_a2 t k hk
  have a2 := FB5_a3 t (k+1) (by omega)
  omega

lemma FB5_s3 (t k : ℕ) (hk : k = 4) : FB5_f t k + FB5_f t (k+1) = 8*t+26 := by
  have a1 := FB5_a3 t k hk
  have a2 := FB5_a4 t (k+1) (by omega)
  omega

lemma FB5_s4 (t k : ℕ) (hk : k = 5) : FB5_f t k + FB5_f t (k+1) = 16*t+52 := by
  have a1 := FB5_a4 t k hk
  have a2 := FB5_a5 t (k+1) (by omega)
  omega

lemma FB5_s5 (t k : ℕ) (hk : k = 6) : FB5_f t k + FB5_f t (k+1) = 8*t+30 := by
  have a1 := FB5_a5 t k hk
  have a2 := FB5_a6 t (k+1) (by omega)
  omega

lemma FB5_s6 (t k : ℕ) (hk : k = 7) : FB5_f t k + FB5_f t (k+1) = 4*t+15 := by
  have a1 := FB5_a6 t k hk
  by_cases hc : k+1 < 4*t+16
  · have a2 := FB5_b7_0 t (k+1) (by omega) hc (by omega)
    omega
  · have a2 := FB5_a8 t (k+1) (by omega)
    omega

lemma FB5_s7_0 (t k : ℕ) (h1 : 8 ≤ k) (h2 : k < 4*t+16) (hr : (k-8)%2 = 0) :
    FB5_f t k + FB5_f t (k+1) = 8*t+30 := by
  have a1 := FB5_b7_0 t k h1 h2 hr
  have a2 := FB5_b7_1 t (k+1) (by omega) (by omega) (by omega)
  omega

lemma FB5_s7_1 (t k : ℕ) (h1 : 8 ≤ k) (h2 : k < 4*t+16) (hr : (k-8)%2 = 1) :
    FB5_f t k + FB5_f t (k+1) = 8*t+28 := by
  have a1 := FB5_b7_1 t k h1 h2 hr
  by_cases hc : k+1 < 4*t+16
  · have a2 := FB5_b7_0 t (k+1) (by omega) hc (by omega)
    omega
  · have a2 := FB5_a8 t (k+1) (by omega)
    omega

lemma FB5_s8 (t k : ℕ) (hk : k = 4*t+16) : FB5_f t k + FB5_f t (k+1) = 8*t+30 := by
  have a1 := FB5_a8 t k hk
  have a2 := FB5_a9 t (k+1) (by omega)
  omega

lemma FB5_s9 (t k : ℕ) (hk : k = 4*t+17) : FB5_f t k + FB5_f t (k+1) = 16*t+52 := by
  have a1 := FB5_a9 t k hk
  have a2 := FB5_a10 t (k+1) (by omega)
  omega

lemma FB5_s10 (t k : ℕ) (hk : k = 4*t+18) : FB5_f t k + FB5_f t (k+1) = 8*t+30 := by
  have a1 := FB5_a10 t k hk
  have a2 := FB5_a11 t (k+1) (by omega)
  omega

lemma FB5_s11 (t k : ℕ) (hk : k = 4*t+19) : FB5_f t k + FB5_f t (k+1) = 8*t+28 := by
  have a1 := FB5_a11 t k hk
  have a2 := FB5_a12 t (k+1) (by omega)
  omega

lemma FB5_s12 (t k : ℕ) (hk : k = 4*t+20) : FB5_f t k + FB5_f t (k+1) = 8*t+30 := by
  have a1 := FB5_a12 t k hk
  have a2 := FB5_a13 t (k+1) (by omega)
  omega

lemma FB5_s13 (t k : ℕ) (hk : k = 4*t+21) : FB5_f t k + FB5_f t (k+1) = 4*t+13 := by
  have a1 := FB5_a13 t k hk
  by_cases hc : k+1 < 6*t+22
  · have a2 := FB5_b14_0 t (k+1) (by omega) hc (by omega)
    omega
  · have a2 := FB5_a15 t (k+1) (by omega)
    omega

lemma FB5_s14_0 (t k : ℕ) (h1 : 4*t+22 ≤ k) (h2 : k < 6*t+22) (hr : (k-(4*t+22))%2 = 0) :
    FB5_f t k + FB5_f t (k+1) = 8*t+30 := by
  have a1 := FB5_b14_0 t k h1 h2 hr
  have a2 := FB5_b14_1 t (k+1) (by omega) (by omega) (by omega)
  omega

lemma FB5_s14_1 (t k : ℕ) (h1 : 4*t+22 ≤ k) (h2 : k < 6*t+22) (hr : (k-(4*t+22))%2 = 1) :
    FB5_f t k + FB5_f t (k+1) = 8*t+26 := by
  have a1 := FB5_b14_1 t k h1 h2 hr
  by_cases hc : k+1 < 6*t+22
  · have a2 := FB5_b14_0 t (k+1) (by omega) hc (by omega)
    omega
  · have a2 := FB5_a15 t (k+1) (by omega)
    omega

lemma FB5_s15 (t k : ℕ) (hk : k = 6*t+22) : FB5_f t k + FB5_f t (k+1) = 8*t+30 := by
  have a1 := FB5_a15 t k hk
  have a2 := FB5_a16 t (k+1) (by omega)
  omega

lemma FB5_s16 (t k : ℕ) (hk : k = 6*t+23) : FB5_f t k + FB5_f t (k+1) = 8*t+28 := by
  have a1 := FB5_a16 t k hk
  have a2 := FB5_a17 t (k+1) (by omega)
  omega

lemma FB5_s17 (t k : ℕ) (hk : k = 6*t+24) : FB5_f t k + FB5_f t (k+1) = 8*t+26 := by
  have a1 := FB5_a17 t k hk
  by_cases hc : k+1 < 8*t+25
  · have a2 := FB5_b18_0 t (k+1) (by omega) hc (by omega)
    omega
  · have a2 := FB5_a19 t (k+1) (by omega)
    omega

lemma FB5_s18_0 (t k : ℕ) (h1 : 6*t+25 ≤ k) (h2 : k < 8*t+25) (hr : (k-(6*t+25))%2 = 0) :
    FB5_f t k + FB5_f t (k+1) = 8*t+30 := by
  have a1 := FB5_b18_0 t k h1 h2 hr
  have a2 := FB5_b18_1 t (k+1) (by omega) (by omega) (by omega)
  omega

lemma FB5_s18_1 (t k : ℕ) (h1 : 6*t+25 ≤ k) (h2 : k < 8*t+25) (hr : (k-(6*t+25))%2 = 1) :
    FB5_f t k + FB5_f t (k+1) = 8*t+26 := by
  have a1 := FB5_b18_1 t k h1 h2 hr
  by_cases hc : k+1 < 8*t+25
  · have a2 := FB5_b18_0 t (k+1) (by omega) hc (by omega)
    omega
  · have a2 := FB5_a19 t (k+1) (by omega)
    omega

lemma FB5_s19 (t k : ℕ) (hk : k = 8*t+25) : FB5_f t k + FB5_f t (k+1) = 8*t+30 := by
  have a1 := FB5_a19 t k hk
  have a2 := FB5_a20 t (k+1) (by omega)
  omega

lemma FB5_s20 (t k : ℕ) (hk : k = 8*t+26) : FB5_f t k + FB5_f t (k+1) = 8*t+26 := by
  have a1 := FB5_a20 t k hk
  have a2 := FB5_a21 t (k+1) (by omega)
  omega

lemma FB5_s21 (t k : ℕ) (hk : k = 8*t+27) : FB5_f t k + FB5_f t (k+1) = 8*t+28 := by
  have a1 := FB5_a21 t k hk
  have a2 := FB5_a22 t (k+1) (by omega)
  omega

lemma FB5_s22 (t k : ℕ) (hk : k = 8*t+28) : FB5_f t k + FB5_f t (k+1) = 8*t+30 := by
  have a1 := FB5_a22 t k hk
  have a2 := FB5_a23 t (k+1) (by omega)
  omega

lemma FB5_map (t k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 8*t+29) :
    1 ≤ FB5_f t k ∧ FB5_f t k ≤ 8*t+29 := by
  by_cases c0 : k < 2
  · have a1 := FB5_a0 t k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := FB5_a1 t k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := FB5_a2 t k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := FB5_a3 t k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := FB5_a4 t k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := FB5_a5 t k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := FB5_a6 t k (by omega)
    omega
  by_cases c7 : k < 4*t+16
  · have hr : (k-8)%2 = 0 ∨ (k-8)%2 = 1 := by omega
    rcases hr with hr | hr
    · have a1 := FB5_b7_0 t k (by omega) c7 hr
      omega
    · have a1 := FB5_b7_1 t k (by omega) c7 hr
      omega
  by_cases c8 : k < 4*t+17
  · have a1 := FB5_a8 t k (by omega)
    omega
  by_cases c9 : k < 4*t+18
  · have a1 := FB5_a9 t k (by omega)
    omega
  by_cases c10 : k < 4*t+19
  · have a1 := FB5_a10 t k (by omega)
    omega
  by_cases c11 : k < 4*t+20
  · have a1 := FB5_a11 t k (by omega)
    omega
  by_cases c12 : k < 4*t+21
  · have a1 := FB5_a12 t k (by omega)
    omega
  by_cases c13 : k < 4*t+22
  · have a1 := FB5_a13 t k (by omega)
    omega
  by_cases c14 : k < 6*t+22
  · have hr : (k-(4*t+22))%2 = 0 ∨ (k-(4*t+22))%2 = 1 := by omega
    rcases hr with hr | hr
    · have a1 := FB5_b14_0 t k (by omega) c14 hr
      omega
    · have a1 := FB5_b14_1 t k (by omega) c14 hr
      omega
  by_cases c15 : k < 6*t+23
  · have a1 := FB5_a15 t k (by omega)
    omega
  by_cases c16 : k < 6*t+24
  · have a1 := FB5_a16 t k (by omega)
    omega
  by_cases c17 : k < 6*t+25
  · have a1 := FB5_a17 t k (by omega)
    omega
  by_cases c18 : k < 8*t+25
  · have hr : (k-(6*t+25))%2 = 0 ∨ (k-(6*t+25))%2 = 1 := by omega
    rcases hr with hr | hr
    · have a1 := FB5_b18_0 t k (by omega) c18 hr
      omega
    · have a1 := FB5_b18_1 t k (by omega) c18 hr
      omega
  by_cases c19 : k < 8*t+26
  · have a1 := FB5_a19 t k (by omega)
    omega
  by_cases c20 : k < 8*t+27
  · have a1 := FB5_a20 t k (by omega)
    omega
  by_cases c21 : k < 8*t+28
  · have a1 := FB5_a21 t k (by omega)
    omega
  by_cases c22 : k < 8*t+29
  · have a1 := FB5_a22 t k (by omega)
    omega
  have a1 := FB5_a23 t k (by omega)
  omega

lemma FB5_first (t k : ℕ) (hk : k = 1) : FB5_f t k = 5 := by
  by_cases c0 : k < 2
  · have a1 := FB5_a0 t k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := FB5_a1 t k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := FB5_a2 t k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := FB5_a3 t k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := FB5_a4 t k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := FB5_a5 t k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := FB5_a6 t k (by omega)
    omega
  by_cases c7 : k < 4*t+16
  · have hr : (k-8)%2 = 0 ∨ (k-8)%2 = 1 := by omega
    rcases hr with hr | hr
    · have a1 := FB5_b7_0 t k (by omega) c7 hr
      omega
    · have a1 := FB5_b7_1 t k (by omega) c7 hr
      omega
  by_cases c8 : k < 4*t+17
  · have a1 := FB5_a8 t k (by omega)
    omega
  by_cases c9 : k < 4*t+18
  · have a1 := FB5_a9 t k (by omega)
    omega
  by_cases c10 : k < 4*t+19
  · have a1 := FB5_a10 t k (by omega)
    omega
  by_cases c11 : k < 4*t+20
  · have a1 := FB5_a11 t k (by omega)
    omega
  by_cases c12 : k < 4*t+21
  · have a1 := FB5_a12 t k (by omega)
    omega
  by_cases c13 : k < 4*t+22
  · have a1 := FB5_a13 t k (by omega)
    omega
  by_cases c14 : k < 6*t+22
  · have hr : (k-(4*t+22))%2 = 0 ∨ (k-(4*t+22))%2 = 1 := by omega
    rcases hr with hr | hr
    · have a1 := FB5_b14_0 t k (by omega) c14 hr
      omega
    · have a1 := FB5_b14_1 t k (by omega) c14 hr
      omega
  by_cases c15 : k < 6*t+23
  · have a1 := FB5_a15 t k (by omega)
    omega
  by_cases c16 : k < 6*t+24
  · have a1 := FB5_a16 t k (by omega)
    omega
  by_cases c17 : k < 6*t+25
  · have a1 := FB5_a17 t k (by omega)
    omega
  by_cases c18 : k < 8*t+25
  · have hr : (k-(6*t+25))%2 = 0 ∨ (k-(6*t+25))%2 = 1 := by omega
    rcases hr with hr | hr
    · have a1 := FB5_b18_0 t k (by omega) c18 hr
      omega
    · have a1 := FB5_b18_1 t k (by omega) c18 hr
      omega
  by_cases c19 : k < 8*t+26
  · have a1 := FB5_a19 t k (by omega)
    omega
  by_cases c20 : k < 8*t+27
  · have a1 := FB5_a20 t k (by omega)
    omega
  by_cases c21 : k < 8*t+28
  · have a1 := FB5_a21 t k (by omega)
    omega
  by_cases c22 : k < 8*t+29
  · have a1 := FB5_a22 t k (by omega)
    omega
  have a1 := FB5_a23 t k (by omega)
  omega

lemma FB5_ends (t : ℕ) : FB5_f t 1 < FB5_f t (8*t+29) := by
  have a1 := FB5_first t 1 rfl
  have a2 := FB5_a23 t (8*t+29) rfl
  omega

lemma FB5_surj (t : ℕ) (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 8*t+29) :
    ∃ k, 1 ≤ k ∧ k ≤ 8*t+29 ∧ FB5_f t k = y := by
  by_cases d0 : y < 1
  · omega
  by_cases d1 : y < 2
  · refine ⟨7, by omega, by omega, ?_⟩
    have a1 := FB5_a6 t (7) rfl
    omega
  by_cases d2 : y < 3
  · refine ⟨4*t+19, by omega, by omega, ?_⟩
    have a1 := FB5_a11 t (4*t+19) rfl
    omega
  by_cases d3 : y < 4
  · refine ⟨4, by omega, by omega, ?_⟩
    have a1 := FB5_a3 t (4) rfl
    omega
  by_cases d4 : y < 5
  · refine ⟨4*t+21, by omega, by omega, ?_⟩
    have a1 := FB5_a13 t (4*t+21) rfl
    omega
  by_cases d5 : y < 6
  · refine ⟨1, by omega, by omega, ?_⟩
    have a1 := FB5_a0 t (1) rfl
    omega
  by_cases d6 : y < 7
  · refine ⟨4*t+16, by omega, by omega, ?_⟩
    have a1 := FB5_a8 t (4*t+16) rfl
    omega
  by_cases d7 : y < 8
  · refine ⟨6*t+24, by omega, by omega, ?_⟩
    have a1 := FB5_a17 t (6*t+24) rfl
    omega
  by_cases d8 : y < 9
  · have hr : y % 4 = 0 := by omega
    refine ⟨8 + 2*((4*t+14-y)/2) + 0, by omega, by omega, ?_⟩
    have a1 := FB5_b7_0 t (8 + 2*((4*t+14-y)/2) + 0) (by omega) (by omega) (by omega)
    omega
  by_cases d9 : y < 10
  · refine ⟨6*t+22, by omega, by omega, ?_⟩
    have a1 := FB5_a15 t (6*t+22) rfl
    omega
  by_cases d10 : y < 11
  · have hr : y % 4 = 2 := by omega
    refine ⟨8 + 2*((4*t+14-y)/2) + 0, by omega, by omega, ?_⟩
    have a1 := FB5_b7_0 t (8 + 2*((4*t+14-y)/2) + 0) (by omega) (by omega) (by omega)
    omega
  by_cases d11 : y < 13
  · have hr : y % 4 = 0 ∨ y % 4 = 3 := by omega
    rcases hr with hr | hr
    · refine ⟨8 + 2*((4*t+14-y)/2) + 0, by omega, by omega, ?_⟩
      have a1 := FB5_b7_0 t (8 + 2*((4*t+14-y)/2) + 0) (by omega) (by omega) (by omega)
      omega
    · by_cases hq : ((y-11)/4) < t
      · refine ⟨6*t+25 + 2*((y-11)/4) + 1, by omega, by omega, ?_⟩
        have a1 := FB5_b18_1 t (6*t+25 + 2*((y-11)/4) + 1) (by omega) (by omega) (by omega)
        omega
      · refine ⟨8*t+26, by omega, by omega, ?_⟩
        have a1 := FB5_a20 t (8*t+26) rfl
        omega
  by_cases d12 : y < 4*t+8
  · have hr : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · refine ⟨8 + 2*((4*t+14-y)/2) + 0, by omega, by omega, ?_⟩
      have a1 := FB5_b7_0 t (8 + 2*((4*t+14-y)/2) + 0) (by omega) (by omega) (by omega)
      omega
    · refine ⟨4*t+22 + 2*((4*t+9-y)/4) + 0, by omega, by omega, ?_⟩
      have a1 := FB5_b14_0 t (4*t+22 + 2*((4*t+9-y)/4) + 0) (by omega) (by omega) (by omega)
      omega
    · refine ⟨8 + 2*((4*t+14-y)/2) + 0, by omega, by omega, ?_⟩
      have a1 := FB5_b7_0 t (8 + 2*((4*t+14-y)/2) + 0) (by omega) (by omega) (by omega)
      omega
    · refine ⟨6*t+25 + 2*((y-11)/4) + 1, by omega, by omega, ?_⟩
      have a1 := FB5_b18_1 t (6*t+25 + 2*((y-11)/4) + 1) (by omega) (by omega) (by omega)
      omega
  by_cases d13 : y < 4*t+10
  · have hr : y % 4 = 0 ∨ y % 4 = 1 := by omega
    rcases hr with hr | hr
    · refine ⟨8 + 2*((4*t+14-y)/2) + 0, by omega, by omega, ?_⟩
      have a1 := FB5_b7_0 t (8 + 2*((4*t+14-y)/2) + 0) (by omega) (by omega) (by omega)
      omega
    · refine ⟨4*t+22 + 2*((4*t+9-y)/4) + 0, by omega, by omega, ?_⟩
      have a1 := FB5_b14_0 t (4*t+22 + 2*((4*t+9-y)/4) + 0) (by omega) (by omega) (by omega)
      omega
  by_cases d14 : y < 4*t+11
  · have hr : y % 4 = 2 := by omega
    refine ⟨8 + 2*((4*t+14-y)/2) + 0, by omega, by omega, ?_⟩
    have a1 := FB5_b7_0 t (8 + 2*((4*t+14-y)/2) + 0) (by omega) (by omega) (by omega)
    omega
  by_cases d15 : y < 4*t+12
  · refine ⟨8*t+26, by omega, by omega, ?_⟩
    have a1 := FB5_a20 t (8*t+26) rfl
    omega
  by_cases d16 : y < 4*t+13
  · have hr : y % 4 = 0 := by omega
    refine ⟨8 + 2*((4*t+14-y)/2) + 0, by omega, by omega, ?_⟩
    have a1 := FB5_b7_0 t (8 + 2*((4*t+14-y)/2) + 0) (by omega) (by omega) (by omega)
    omega
  by_cases d17 : y < 4*t+14
  · refine ⟨8*t+28, by omega, by omega, ?_⟩
    have a1 := FB5_a22 t (8*t+28) rfl
    omega
  by_cases d18 : y < 4*t+15
  · have hr : y % 4 = 2 := by omega
    refine ⟨8 + 2*((4*t+14-y)/2) + 0, by omega, by omega, ?_⟩
    have a1 := FB5_b7_0 t (8 + 2*((4*t+14-y)/2) + 0) (by omega) (by omega) (by omega)
    omega
  by_cases d19 : y < 4*t+16
  · refine ⟨8*t+27, by omega, by omega, ?_⟩
    have a1 := FB5_a21 t (8*t+27) rfl
    omega
  by_cases d20 : y < 4*t+17
  · have hr : y % 4 = 0 := by omega
    refine ⟨8 + 2*((y-(4*t+16))/2) + 1, by omega, by omega, ?_⟩
    have a1 := FB5_b7_1 t (8 + 2*((y-(4*t+16))/2) + 1) (by omega) (by omega) (by omega)
    omega
  by_cases d21 : y < 4*t+18
  · refine ⟨8*t+29, by omega, by omega, ?_⟩
    have a1 := FB5_a23 t (8*t+29) rfl
    omega
  by_cases d22 : y < 4*t+19
  · have hr : y % 4 = 2 := by omega
    refine ⟨8 + 2*((y-(4*t+16))/2) + 1, by omega, by omega, ?_⟩
    have a1 := FB5_b7_1 t (8 + 2*((y-(4*t+16))/2) + 1) (by omega) (by omega) (by omega)
    omega
  by_cases d23 : y < 4*t+20
  · refine ⟨8*t+25, by omega, by omega, ?_⟩
    have a1 := FB5_a19 t (8*t+25) rfl
    omega
  by_cases d24 : y < 4*t+21
  · have hr : y % 4 = 0 := by omega
    refine ⟨8 + 2*((y-(4*t+16))/2) + 1, by omega, by omega, ?_⟩
    have a1 := FB5_b7_1 t (8 + 2*((y-(4*t+16))/2) + 1) (by omega) (by omega) (by omega)
    omega
  by_cases d25 : y < 4*t+23
  · have hr : y % 4 = 1 ∨ y % 4 = 2 := by omega
    rcases hr with hr | hr
    · by_cases hq : ((y-(4*t+21))/4) < t
      · refine ⟨4*t+22 + 2*((y-(4*t+21))/4) + 1, by omega, by omega, ?_⟩
        have a1 := FB5_b14_1 t (4*t+22 + 2*((y-(4*t+21))/4) + 1) (by omega) (by omega) (by omega)
        omega
      · refine ⟨6*t+23, by omega, by omega, ?_⟩
        have a1 := FB5_a16 t (6*t+23) rfl
        omega
    · refine ⟨8 + 2*((y-(4*t+16))/2) + 1, by omega, by omega, ?_⟩
      have a1 := FB5_b7_1 t (8 + 2*((y-(4*t+16))/2) + 1) (by omega) (by omega) (by omega)
      omega
  by_cases d26 : y < 8*t+18
  · have hr : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · refine ⟨8 + 2*((y-(4*t+16))/2) + 1, by omega, by omega, ?_⟩
      have a1 := FB5_b7_1 t (8 + 2*((y-(4*t+16))/2) + 1) (by omega) (by omega) (by omega)
      omega
    · refine ⟨4*t+22 + 2*((y-(4*t+21))/4) + 1, by omega, by omega, ?_⟩
      have a1 := FB5_b14_1 t (4*t+22 + 2*((y-(4*t+21))/4) + 1) (by omega) (by omega) (by omega)
      omega
    · refine ⟨8 + 2*((y-(4*t+16))/2) + 1, by omega, by omega, ?_⟩
      have a1 := FB5_b7_1 t (8 + 2*((y-(4*t+16))/2) + 1) (by omega) (by omega) (by omega)
      omega
    · refine ⟨6*t+25 + 2*((8*t+19-y)/4) + 0, by omega, by omega, ?_⟩
      have a1 := FB5_b18_0 t (6*t+25 + 2*((8*t+19-y)/4) + 0) (by omega) (by omega) (by omega)
      omega
  by_cases d27 : y < 8*t+20
  · have hr : y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases hr with hr | hr
    · refine ⟨8 + 2*((y-(4*t+16))/2) + 1, by omega, by omega, ?_⟩
      have a1 := FB5_b7_1 t (8 + 2*((y-(4*t+16))/2) + 1) (by omega) (by omega) (by omega)
      omega
    · refine ⟨6*t+25 + 2*((8*t+19-y)/4) + 0, by omega, by omega, ?_⟩
      have a1 := FB5_b18_0 t (6*t+25 + 2*((8*t+19-y)/4) + 0) (by omega) (by omega) (by omega)
      omega
  by_cases d28 : y < 8*t+21
  · have hr : y % 4 = 0 := by omega
    refine ⟨8 + 2*((y-(4*t+16))/2) + 1, by omega, by omega, ?_⟩
    have a1 := FB5_b7_1 t (8 + 2*((y-(4*t+16))/2) + 1) (by omega) (by omega) (by omega)
    omega
  by_cases d29 : y < 8*t+22
  · refine ⟨6*t+23, by omega, by omega, ?_⟩
    have a1 := FB5_a16 t (6*t+23) rfl
    omega
  by_cases d30 : y < 8*t+23
  · have hr : y % 4 = 2 := by omega
    refine ⟨8 + 2*((y-(4*t+16))/2) + 1, by omega, by omega, ?_⟩
    have a1 := FB5_b7_1 t (8 + 2*((y-(4*t+16))/2) + 1) (by omega) (by omega) (by omega)
    omega
  by_cases d31 : y < 8*t+24
  · refine ⟨5, by omega, by omega, ?_⟩
    have a1 := FB5_a4 t (5) rfl
    omega
  by_cases d32 : y < 8*t+25
  · refine ⟨4*t+17, by omega, by omega, ?_⟩
    have a1 := FB5_a9 t (4*t+17) rfl
    omega
  by_cases d33 : y < 8*t+26
  · refine ⟨2, by omega, by omega, ?_⟩
    have a1 := FB5_a1 t (2) rfl
    omega
  by_cases d34 : y < 8*t+27
  · refine ⟨4*t+20, by omega, by omega, ?_⟩
    have a1 := FB5_a12 t (4*t+20) rfl
    omega
  by_cases d35 : y < 8*t+28
  · refine ⟨3, by omega, by omega, ?_⟩
    have a1 := FB5_a2 t (3) rfl
    omega
  by_cases d36 : y < 8*t+29
  · refine ⟨4*t+18, by omega, by omega, ?_⟩
    have a1 := FB5_a10 t (4*t+18) rfl
    omega
  refine ⟨6, by omega, by omega, ?_⟩
  have a1 := FB5_a5 t (6) rfl
  omega

def FB5_g (t k : ℕ) : ℚ := (1:ℚ) / ((FB5_f t k : ℚ) + (FB5_f t (k+1) : ℚ))

lemma FB5_p0 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (2), FB5_g t k = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (1) (2) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s0 t (1) rfl]

lemma FB5_p1 (t : ℕ) : ∑ k ∈ Finset.Ico (2) (3), FB5_g t k = (1:ℚ) / ((16*t+52 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (2) (3) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s1 t (2) rfl]

lemma FB5_p2 (t : ℕ) : ∑ k ∈ Finset.Ico (3) (4), FB5_g t k = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (3) (4) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s2 t (3) rfl]

lemma FB5_p3 (t : ℕ) : ∑ k ∈ Finset.Ico (4) (5), FB5_g t k = (1:ℚ) / ((8*t+26 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (4) (5) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s3 t (4) rfl]

lemma FB5_p4 (t : ℕ) : ∑ k ∈ Finset.Ico (5) (6), FB5_g t k = (1:ℚ) / ((16*t+52 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (5) (6) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s4 t (5) rfl]

lemma FB5_p5 (t : ℕ) : ∑ k ∈ Finset.Ico (6) (7), FB5_g t k = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (6) (7) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s5 t (6) rfl]

lemma FB5_p6 (t : ℕ) : ∑ k ∈ Finset.Ico (7) (8), FB5_g t k = (1:ℚ) / ((4*t+15 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (7) (8) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s6 t (7) rfl]

lemma FB5_p7 (t : ℕ) : ∑ k ∈ Finset.Ico (8) (4*t+16), FB5_g t k = ((2*t+4 : ℕ) : ℚ) * ((1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ)) := by
  have r7_0 : ∀ j, j < 2*t+4 → FB5_g t (8 + 2*j + 0) = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
    intro j hj
    unfold FB5_g
    rw [← Nat.cast_add, FB5_s7_0 t (8 + 2*j + 0) (by omega) (by omega) (by omega)]
  have r7_1 : ∀ j, j < 2*t+4 → FB5_g t (8 + 2*j + 1) = (1:ℚ) / ((8*t+28 : ℕ) : ℚ) := by
    intro j hj
    unfold FB5_g
    rw [← Nat.cast_add, FB5_s7_1 t (8 + 2*j + 1) (by omega) (by omega) (by omega)]
  have hb := A322070.blocks (FB5_g t) (8) 2 (2*t+4) ((1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ)) (by
    intro j hj
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, r7_0 j hj, r7_1 j hj]
    ring)
  rwa [show 8 + 2*(2*t+4) = 4*t+16 by omega] at hb

lemma FB5_p8 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+16) (4*t+17), FB5_g t k = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (4*t+16) (4*t+17) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s8 t (4*t+16) rfl]

lemma FB5_p9 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+17) (4*t+18), FB5_g t k = (1:ℚ) / ((16*t+52 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (4*t+17) (4*t+18) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s9 t (4*t+17) rfl]

lemma FB5_p10 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+18) (4*t+19), FB5_g t k = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (4*t+18) (4*t+19) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s10 t (4*t+18) rfl]

lemma FB5_p11 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+19) (4*t+20), FB5_g t k = (1:ℚ) / ((8*t+28 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (4*t+19) (4*t+20) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s11 t (4*t+19) rfl]

lemma FB5_p12 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+20) (4*t+21), FB5_g t k = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (4*t+20) (4*t+21) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s12 t (4*t+20) rfl]

lemma FB5_p13 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+21) (4*t+22), FB5_g t k = (1:ℚ) / ((4*t+13 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (4*t+21) (4*t+22) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s13 t (4*t+21) rfl]

lemma FB5_p14 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+22) (6*t+22), FB5_g t k = ((t : ℕ) : ℚ) * ((1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ)) := by
  have r14_0 : ∀ j, j < t → FB5_g t (4*t+22 + 2*j + 0) = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
    intro j hj
    unfold FB5_g
    rw [← Nat.cast_add, FB5_s14_0 t (4*t+22 + 2*j + 0) (by omega) (by omega) (by omega)]
  have r14_1 : ∀ j, j < t → FB5_g t (4*t+22 + 2*j + 1) = (1:ℚ) / ((8*t+26 : ℕ) : ℚ) := by
    intro j hj
    unfold FB5_g
    rw [← Nat.cast_add, FB5_s14_1 t (4*t+22 + 2*j + 1) (by omega) (by omega) (by omega)]
  have hb := A322070.blocks (FB5_g t) (4*t+22) 2 (t) ((1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ)) (by
    intro j hj
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, r14_0 j hj, r14_1 j hj]
    ring)
  rwa [show 4*t+22 + 2*(t) = 6*t+22 by omega] at hb

lemma FB5_p15 (t : ℕ) : ∑ k ∈ Finset.Ico (6*t+22) (6*t+23), FB5_g t k = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (6*t+22) (6*t+23) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s15 t (6*t+22) rfl]

lemma FB5_p16 (t : ℕ) : ∑ k ∈ Finset.Ico (6*t+23) (6*t+24), FB5_g t k = (1:ℚ) / ((8*t+28 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (6*t+23) (6*t+24) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s16 t (6*t+23) rfl]

lemma FB5_p17 (t : ℕ) : ∑ k ∈ Finset.Ico (6*t+24) (6*t+25), FB5_g t k = (1:ℚ) / ((8*t+26 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (6*t+24) (6*t+25) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s17 t (6*t+24) rfl]

lemma FB5_p18 (t : ℕ) : ∑ k ∈ Finset.Ico (6*t+25) (8*t+25), FB5_g t k = ((t : ℕ) : ℚ) * ((1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ)) := by
  have r18_0 : ∀ j, j < t → FB5_g t (6*t+25 + 2*j + 0) = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
    intro j hj
    unfold FB5_g
    rw [← Nat.cast_add, FB5_s18_0 t (6*t+25 + 2*j + 0) (by omega) (by omega) (by omega)]
  have r18_1 : ∀ j, j < t → FB5_g t (6*t+25 + 2*j + 1) = (1:ℚ) / ((8*t+26 : ℕ) : ℚ) := by
    intro j hj
    unfold FB5_g
    rw [← Nat.cast_add, FB5_s18_1 t (6*t+25 + 2*j + 1) (by omega) (by omega) (by omega)]
  have hb := A322070.blocks (FB5_g t) (6*t+25) 2 (t) ((1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ)) (by
    intro j hj
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, r18_0 j hj, r18_1 j hj]
    ring)
  rwa [show 6*t+25 + 2*(t) = 8*t+25 by omega] at hb

lemma FB5_p19 (t : ℕ) : ∑ k ∈ Finset.Ico (8*t+25) (8*t+26), FB5_g t k = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (8*t+25) (8*t+26) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s19 t (8*t+25) rfl]

lemma FB5_p20 (t : ℕ) : ∑ k ∈ Finset.Ico (8*t+26) (8*t+27), FB5_g t k = (1:ℚ) / ((8*t+26 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (8*t+26) (8*t+27) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s20 t (8*t+26) rfl]

lemma FB5_p21 (t : ℕ) : ∑ k ∈ Finset.Ico (8*t+27) (8*t+28), FB5_g t k = (1:ℚ) / ((8*t+28 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (8*t+27) (8*t+28) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s21 t (8*t+27) rfl]

lemma FB5_p22 (t : ℕ) : ∑ k ∈ Finset.Ico (8*t+28) (8*t+29), FB5_g t k = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FB5_g t) (8*t+28) (8*t+29) (by omega)]
  unfold FB5_g
  rw [← Nat.cast_add, FB5_s22 t (8*t+28) rfl]

lemma FB5_d0 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (7), FB5_g t k = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((16*t+52 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ) + (1:ℚ) / ((16*t+52 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
  have c1 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (2) by omega) (show (2) ≤ (3) by omega)
  have c2 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (3) by omega) (show (3) ≤ (4) by omega)
  have c3 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (4) by omega) (show (4) ≤ (5) by omega)
  have c4 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (5) by omega) (show (5) ≤ (6) by omega)
  have c5 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (6) by omega) (show (6) ≤ (7) by omega)
  rw [← c5, ← c4, ← c3, ← c2, ← c1, FB5_p0 t, FB5_p1 t, FB5_p2 t, FB5_p3 t, FB5_p4 t, FB5_p5 t]

lemma FB5_d6 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (4*t+20), FB5_g t k = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((16*t+52 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ) + (1:ℚ) / ((16*t+52 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((4*t+15 : ℕ) : ℚ) + ((2*t+4 : ℕ) : ℚ) * ((1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((16*t+52 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ) := by
  have c6 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (7) by omega) (show (7) ≤ (8) by omega)
  have c7 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (8) by omega) (show (8) ≤ (4*t+16) by omega)
  have c8 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (4*t+16) by omega) (show (4*t+16) ≤ (4*t+17) by omega)
  have c9 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (4*t+17) by omega) (show (4*t+17) ≤ (4*t+18) by omega)
  have c10 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (4*t+18) by omega) (show (4*t+18) ≤ (4*t+19) by omega)
  have c11 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (4*t+19) by omega) (show (4*t+19) ≤ (4*t+20) by omega)
  rw [← c11, ← c10, ← c9, ← c8, ← c7, ← c6, FB5_d0 t, FB5_p6 t, FB5_p7 t, FB5_p8 t, FB5_p9 t, FB5_p10 t, FB5_p11 t]

lemma FB5_d12 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (6*t+25), FB5_g t k = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((16*t+52 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ) + (1:ℚ) / ((16*t+52 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((4*t+15 : ℕ) : ℚ) + ((2*t+4 : ℕ) : ℚ) * ((1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((16*t+52 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((4*t+13 : ℕ) : ℚ) + ((t : ℕ) : ℚ) * ((1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ) := by
  have c12 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (4*t+20) by omega) (show (4*t+20) ≤ (4*t+21) by omega)
  have c13 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (4*t+21) by omega) (show (4*t+21) ≤ (4*t+22) by omega)
  have c14 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (4*t+22) by omega) (show (4*t+22) ≤ (6*t+22) by omega)
  have c15 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (6*t+22) by omega) (show (6*t+22) ≤ (6*t+23) by omega)
  have c16 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (6*t+23) by omega) (show (6*t+23) ≤ (6*t+24) by omega)
  have c17 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (6*t+24) by omega) (show (6*t+24) ≤ (6*t+25) by omega)
  rw [← c17, ← c16, ← c15, ← c14, ← c13, ← c12, FB5_d6 t, FB5_p12 t, FB5_p13 t, FB5_p14 t, FB5_p15 t, FB5_p16 t, FB5_p17 t]

lemma FB5_d18 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (8*t+29), FB5_g t k = (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((16*t+52 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ) + (1:ℚ) / ((16*t+52 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((4*t+15 : ℕ) : ℚ) + ((2*t+4 : ℕ) : ℚ) * ((1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((16*t+52 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((4*t+13 : ℕ) : ℚ) + ((t : ℕ) : ℚ) * ((1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ) + ((t : ℕ) : ℚ) * ((1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) := by
  have c18 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (6*t+25) by omega) (show (6*t+25) ≤ (8*t+25) by omega)
  have c19 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (8*t+25) by omega) (show (8*t+25) ≤ (8*t+26) by omega)
  have c20 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (8*t+26) by omega) (show (8*t+26) ≤ (8*t+27) by omega)
  have c21 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (8*t+27) by omega) (show (8*t+27) ≤ (8*t+28) by omega)
  have c22 := Finset.sum_Ico_consecutive (FB5_g t) (show (1) ≤ (8*t+28) by omega) (show (8*t+28) ≤ (8*t+29) by omega)
  rw [← c22, ← c21, ← c20, ← c19, ← c18, FB5_d12 t, FB5_p18 t, FB5_p19 t, FB5_p20 t, FB5_p21 t, FB5_p22 t]

lemma FB5_id (t : ℕ) : (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((16*t+52 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ) + (1:ℚ) / ((16*t+52 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((4*t+15 : ℕ) : ℚ) + ((2*t+4 : ℕ) : ℚ) * ((1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((16*t+52 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((4*t+13 : ℕ) : ℚ) + ((t : ℕ) : ℚ) * ((1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ) + ((t : ℕ) : ℚ) * ((1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ)) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) + (1:ℚ) / ((8*t+26 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ) + (1:ℚ) / ((8*t+30 : ℕ) : ℚ) = 1 := by
  push_cast
  have hd0 : ((4 : ℚ) * (t : ℚ) + 13) ≠ 0 := by positivity
  have hd1 : ((4 : ℚ) * (t : ℚ) + 15) ≠ 0 := by positivity
  have hd2 : ((8 : ℚ) * (t : ℚ) + 26) ≠ 0 := by positivity
  have hd3 : ((8 : ℚ) * (t : ℚ) + 28) ≠ 0 := by positivity
  have hd4 : ((8 : ℚ) * (t : ℚ) + 30) ≠ 0 := by positivity
  have hd5 : ((16 : ℚ) * (t : ℚ) + 52) ≠ 0 := by positivity
  field_simp
  ring

lemma FB5_sum (t : ℕ) : ∑ k ∈ Finset.Ico 1 (8*t+29), FB5_g t k = 1 := by
  rw [FB5_d18 t]
  exact FB5_id t

theorem FB5_main (t : ℕ) : A322070.Good (8*t+29) :=
  A322070.finish (8*t+29) (FB5_f t) (FB5_map t) (FB5_surj t) (FB5_ends t) (FB5_sum t)

def FC_f (t k : ℕ) : ℕ :=
    if k < 2 then 3 else
    if k < 3 then 4*t+16 else
    if k < 4 then 4*t+22 else
    if k < 5 then 4*t+18 else
    if k < 6 then 4*t+20 else
    if k < 4*t+6 then (if (k-6)%4 = 0 then 4*t+8-4*((k-6)/4) else if (k-6)%4 = 1 then 11+4*((k-6)/4) else if (k-6)%4 = 2 then 4*t+9-4*((k-6)/4) else 10+4*((k-6)/4)) else
    if k < 4*t+7 then 8 else
    if k < 4*t+8 then 4*t+11 else
    if k < 4*t+9 then 9 else
    if k < 4*t+10 then 4*t+10 else
    if k < 4*t+11 then 4 else
    if k < 4*t+12 then 4*t+15 else
    if k < 4*t+13 then 5 else
    if k < 4*t+14 then 4*t+14 else
    if k < 4*t+15 then 6 else
    if k < 4*t+16 then 4*t+13 else
    if k < 4*t+17 then 1 else
    if k < 4*t+18 then 4*t+19 else
    if k < 4*t+19 then 4*t+21 else
    if k < 4*t+20 then 4*t+17 else
    if k < 4*t+21 then 2 else
    if k < 4*t+22 then 4*t+12 else
    7

lemma FC_a0 (t k : ℕ) (hk : k = 1) : FC_f t k = 3 := by
  unfold FC_f
  rw [if_pos (show k < 2 by omega)]

lemma FC_a1 (t k : ℕ) (hk : k = 2) : FC_f t k = 4*t+16 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 3 by omega)]

lemma FC_a2 (t k : ℕ) (hk : k = 3) : FC_f t k = 4*t+22 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_pos (show k < 4 by omega)]

lemma FC_a3 (t k : ℕ) (hk : k = 4) : FC_f t k = 4*t+18 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_pos (show k < 5 by omega)]

lemma FC_a4 (t k : ℕ) (hk : k = 5) : FC_f t k = 4*t+20 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_pos (show k < 6 by omega)]

lemma FC_b5_0 (t k : ℕ) (h1 : 6 ≤ k) (h2 : k < 4*t+6) (hr : (k-6)%4 = 0) :
    FC_f t k = 4*t+8-4*((k-6)/4) := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 4*t+6 by omega), if_pos hr]

lemma FC_b5_1 (t k : ℕ) (h1 : 6 ≤ k) (h2 : k < 4*t+6) (hr : (k-6)%4 = 1) :
    FC_f t k = 11+4*((k-6)/4) := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 4*t+6 by omega), if_neg (show ¬ ((k-6)%4 = 0) by omega), if_pos hr]

lemma FC_b5_2 (t k : ℕ) (h1 : 6 ≤ k) (h2 : k < 4*t+6) (hr : (k-6)%4 = 2) :
    FC_f t k = 4*t+9-4*((k-6)/4) := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 4*t+6 by omega), if_neg (show ¬ ((k-6)%4 = 0) by omega), if_neg (show ¬ ((k-6)%4 = 1) by omega)]
  rw [if_pos hr]

lemma FC_b5_3 (t k : ℕ) (h1 : 6 ≤ k) (h2 : k < 4*t+6) (hr : (k-6)%4 = 3) :
    FC_f t k = 10+4*((k-6)/4) := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 4*t+6 by omega), if_neg (show ¬ ((k-6)%4 = 0) by omega), if_neg (show ¬ ((k-6)%4 = 1) by omega)]
  rw [if_neg (show ¬ ((k-6)%4 = 2) by omega)]

lemma FC_a6 (t k : ℕ) (hk : k = 4*t+6) : FC_f t k = 8 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_pos (show k < 4*t+7 by omega)]

lemma FC_a7 (t k : ℕ) (hk : k = 4*t+7) : FC_f t k = 4*t+11 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_pos (show k < 4*t+8 by omega)]

lemma FC_a8 (t k : ℕ) (hk : k = 4*t+8) : FC_f t k = 9 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_pos (show k < 4*t+9 by omega)]

lemma FC_a9 (t k : ℕ) (hk : k = 4*t+9) : FC_f t k = 4*t+10 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_pos (show k < 4*t+10 by omega)]

lemma FC_a10 (t k : ℕ) (hk : k = 4*t+10) : FC_f t k = 4 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_pos (show k < 4*t+11 by omega)]

lemma FC_a11 (t k : ℕ) (hk : k = 4*t+11) : FC_f t k = 4*t+15 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_pos (show k < 4*t+12 by omega)]

lemma FC_a12 (t k : ℕ) (hk : k = 4*t+12) : FC_f t k = 5 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_pos (show k < 4*t+13 by omega)]

lemma FC_a13 (t k : ℕ) (hk : k = 4*t+13) : FC_f t k = 4*t+14 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_pos (show k < 4*t+14 by omega)]

lemma FC_a14 (t k : ℕ) (hk : k = 4*t+14) : FC_f t k = 6 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_pos (show k < 4*t+15 by omega)]

lemma FC_a15 (t k : ℕ) (hk : k = 4*t+15) : FC_f t k = 4*t+13 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_neg (show ¬ (k < 4*t+15) by omega), if_pos (show k < 4*t+16 by omega)]

lemma FC_a16 (t k : ℕ) (hk : k = 4*t+16) : FC_f t k = 1 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_neg (show ¬ (k < 4*t+15) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_pos (show k < 4*t+17 by omega)]

lemma FC_a17 (t k : ℕ) (hk : k = 4*t+17) : FC_f t k = 4*t+19 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_neg (show ¬ (k < 4*t+15) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_pos (show k < 4*t+18 by omega)]

lemma FC_a18 (t k : ℕ) (hk : k = 4*t+18) : FC_f t k = 4*t+21 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_neg (show ¬ (k < 4*t+15) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_pos (show k < 4*t+19 by omega)]

lemma FC_a19 (t k : ℕ) (hk : k = 4*t+19) : FC_f t k = 4*t+17 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_neg (show ¬ (k < 4*t+15) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_pos (show k < 4*t+20 by omega)]

lemma FC_a20 (t k : ℕ) (hk : k = 4*t+20) : FC_f t k = 2 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_neg (show ¬ (k < 4*t+15) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_pos (show k < 4*t+21 by omega)]

lemma FC_a21 (t k : ℕ) (hk : k = 4*t+21) : FC_f t k = 4*t+12 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_neg (show ¬ (k < 4*t+15) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_pos (show k < 4*t+22 by omega)]

lemma FC_a22 (t k : ℕ) (hk : k = 4*t+22) : FC_f t k = 7 := by
  unfold FC_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_neg (show ¬ (k < 4*t+15) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega)]

lemma FC_s0 (t k : ℕ) (hk : k = 1) : FC_f t k + FC_f t (k+1) = 4*t+19 := by
  have a1 := FC_a0 t k hk
  have a2 := FC_a1 t (k+1) (by omega)
  omega

lemma FC_s1 (t k : ℕ) (hk : k = 2) : FC_f t k + FC_f t (k+1) = 8*t+38 := by
  have a1 := FC_a1 t k hk
  have a2 := FC_a2 t (k+1) (by omega)
  omega

lemma FC_s2 (t k : ℕ) (hk : k = 3) : FC_f t k + FC_f t (k+1) = 8*t+40 := by
  have a1 := FC_a2 t k hk
  have a2 := FC_a3 t (k+1) (by omega)
  omega

lemma FC_s3 (t k : ℕ) (hk : k = 4) : FC_f t k + FC_f t (k+1) = 8*t+38 := by
  have a1 := FC_a3 t k hk
  have a2 := FC_a4 t (k+1) (by omega)
  omega

lemma FC_s4 (t k : ℕ) (hk : k = 5) : FC_f t k + FC_f t (k+1) = 8*t+28 := by
  have a1 := FC_a4 t k hk
  by_cases hc : k+1 < 4*t+6
  · have a2 := FC_b5_0 t (k+1) (by omega) hc (by omega)
    omega
  · have a2 := FC_a6 t (k+1) (by omega)
    omega

lemma FC_s5_0 (t k : ℕ) (h1 : 6 ≤ k) (h2 : k < 4*t+6) (hr : (k-6)%4 = 0) :
    FC_f t k + FC_f t (k+1) = 4*t+19 := by
  have a1 := FC_b5_0 t k h1 h2 hr
  have a2 := FC_b5_1 t (k+1) (by omega) (by omega) (by omega)
  omega

lemma FC_s5_1 (t k : ℕ) (h1 : 6 ≤ k) (h2 : k < 4*t+6) (hr : (k-6)%4 = 1) :
    FC_f t k + FC_f t (k+1) = 4*t+20 := by
  have a1 := FC_b5_1 t k h1 h2 hr
  have a2 := FC_b5_2 t (k+1) (by omega) (by omega) (by omega)
  omega

lemma FC_s5_2 (t k : ℕ) (h1 : 6 ≤ k) (h2 : k < 4*t+6) (hr : (k-6)%4 = 2) :
    FC_f t k + FC_f t (k+1) = 4*t+19 := by
  have a1 := FC_b5_2 t k h1 h2 hr
  have a2 := FC_b5_3 t (k+1) (by omega) (by omega) (by omega)
  omega

lemma FC_s5_3 (t k : ℕ) (h1 : 6 ≤ k) (h2 : k < 4*t+6) (hr : (k-6)%4 = 3) :
    FC_f t k + FC_f t (k+1) = 4*t+14 := by
  have a1 := FC_b5_3 t k h1 h2 hr
  by_cases hc : k+1 < 4*t+6
  · have a2 := FC_b5_0 t (k+1) (by omega) hc (by omega)
    omega
  · have a2 := FC_a6 t (k+1) (by omega)
    omega

lemma FC_s6 (t k : ℕ) (hk : k = 4*t+6) : FC_f t k + FC_f t (k+1) = 4*t+19 := by
  have a1 := FC_a6 t k hk
  have a2 := FC_a7 t (k+1) (by omega)
  omega

lemma FC_s7 (t k : ℕ) (hk : k = 4*t+7) : FC_f t k + FC_f t (k+1) = 4*t+20 := by
  have a1 := FC_a7 t k hk
  have a2 := FC_a8 t (k+1) (by omega)
  omega

lemma FC_s8 (t k : ℕ) (hk : k = 4*t+8) : FC_f t k + FC_f t (k+1) = 4*t+19 := by
  have a1 := FC_a8 t k hk
  have a2 := FC_a9 t (k+1) (by omega)
  omega

lemma FC_s9 (t k : ℕ) (hk : k = 4*t+9) : FC_f t k + FC_f t (k+1) = 4*t+14 := by
  have a1 := FC_a9 t k hk
  have a2 := FC_a10 t (k+1) (by omega)
  omega

lemma FC_s10 (t k : ℕ) (hk : k = 4*t+10) : FC_f t k + FC_f t (k+1) = 4*t+19 := by
  have a1 := FC_a10 t k hk
  have a2 := FC_a11 t (k+1) (by omega)
  omega

lemma FC_s11 (t k : ℕ) (hk : k = 4*t+11) : FC_f t k + FC_f t (k+1) = 4*t+20 := by
  have a1 := FC_a11 t k hk
  have a2 := FC_a12 t (k+1) (by omega)
  omega

lemma FC_s12 (t k : ℕ) (hk : k = 4*t+12) : FC_f t k + FC_f t (k+1) = 4*t+19 := by
  have a1 := FC_a12 t k hk
  have a2 := FC_a13 t (k+1) (by omega)
  omega

lemma FC_s13 (t k : ℕ) (hk : k = 4*t+13) : FC_f t k + FC_f t (k+1) = 4*t+20 := by
  have a1 := FC_a13 t k hk
  have a2 := FC_a14 t (k+1) (by omega)
  omega

lemma FC_s14 (t k : ℕ) (hk : k = 4*t+14) : FC_f t k + FC_f t (k+1) = 4*t+19 := by
  have a1 := FC_a14 t k hk
  have a2 := FC_a15 t (k+1) (by omega)
  omega

lemma FC_s15 (t k : ℕ) (hk : k = 4*t+15) : FC_f t k + FC_f t (k+1) = 4*t+14 := by
  have a1 := FC_a15 t k hk
  have a2 := FC_a16 t (k+1) (by omega)
  omega

lemma FC_s16 (t k : ℕ) (hk : k = 4*t+16) : FC_f t k + FC_f t (k+1) = 4*t+20 := by
  have a1 := FC_a16 t k hk
  have a2 := FC_a17 t (k+1) (by omega)
  omega

lemma FC_s17 (t k : ℕ) (hk : k = 4*t+17) : FC_f t k + FC_f t (k+1) = 8*t+40 := by
  have a1 := FC_a17 t k hk
  have a2 := FC_a18 t (k+1) (by omega)
  omega

lemma FC_s18 (t k : ℕ) (hk : k = 4*t+18) : FC_f t k + FC_f t (k+1) = 8*t+38 := by
  have a1 := FC_a18 t k hk
  have a2 := FC_a19 t (k+1) (by omega)
  omega

lemma FC_s19 (t k : ℕ) (hk : k = 4*t+19) : FC_f t k + FC_f t (k+1) = 4*t+19 := by
  have a1 := FC_a19 t k hk
  have a2 := FC_a20 t (k+1) (by omega)
  omega

lemma FC_s20 (t k : ℕ) (hk : k = 4*t+20) : FC_f t k + FC_f t (k+1) = 4*t+14 := by
  have a1 := FC_a20 t k hk
  have a2 := FC_a21 t (k+1) (by omega)
  omega

lemma FC_s21 (t k : ℕ) (hk : k = 4*t+21) : FC_f t k + FC_f t (k+1) = 4*t+19 := by
  have a1 := FC_a21 t k hk
  have a2 := FC_a22 t (k+1) (by omega)
  omega

lemma FC_map (t k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 4*t+22) :
    1 ≤ FC_f t k ∧ FC_f t k ≤ 4*t+22 := by
  by_cases c0 : k < 2
  · have a1 := FC_a0 t k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := FC_a1 t k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := FC_a2 t k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := FC_a3 t k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := FC_a4 t k (by omega)
    omega
  by_cases c5 : k < 4*t+6
  · have hr : (k-6)%4 = 0 ∨ (k-6)%4 = 1 ∨ (k-6)%4 = 2 ∨ (k-6)%4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · have a1 := FC_b5_0 t k (by omega) c5 hr
      omega
    · have a1 := FC_b5_1 t k (by omega) c5 hr
      omega
    · have a1 := FC_b5_2 t k (by omega) c5 hr
      omega
    · have a1 := FC_b5_3 t k (by omega) c5 hr
      omega
  by_cases c6 : k < 4*t+7
  · have a1 := FC_a6 t k (by omega)
    omega
  by_cases c7 : k < 4*t+8
  · have a1 := FC_a7 t k (by omega)
    omega
  by_cases c8 : k < 4*t+9
  · have a1 := FC_a8 t k (by omega)
    omega
  by_cases c9 : k < 4*t+10
  · have a1 := FC_a9 t k (by omega)
    omega
  by_cases c10 : k < 4*t+11
  · have a1 := FC_a10 t k (by omega)
    omega
  by_cases c11 : k < 4*t+12
  · have a1 := FC_a11 t k (by omega)
    omega
  by_cases c12 : k < 4*t+13
  · have a1 := FC_a12 t k (by omega)
    omega
  by_cases c13 : k < 4*t+14
  · have a1 := FC_a13 t k (by omega)
    omega
  by_cases c14 : k < 4*t+15
  · have a1 := FC_a14 t k (by omega)
    omega
  by_cases c15 : k < 4*t+16
  · have a1 := FC_a15 t k (by omega)
    omega
  by_cases c16 : k < 4*t+17
  · have a1 := FC_a16 t k (by omega)
    omega
  by_cases c17 : k < 4*t+18
  · have a1 := FC_a17 t k (by omega)
    omega
  by_cases c18 : k < 4*t+19
  · have a1 := FC_a18 t k (by omega)
    omega
  by_cases c19 : k < 4*t+20
  · have a1 := FC_a19 t k (by omega)
    omega
  by_cases c20 : k < 4*t+21
  · have a1 := FC_a20 t k (by omega)
    omega
  by_cases c21 : k < 4*t+22
  · have a1 := FC_a21 t k (by omega)
    omega
  have a1 := FC_a22 t k (by omega)
  omega

lemma FC_first (t k : ℕ) (hk : k = 1) : FC_f t k = 3 := by
  by_cases c0 : k < 2
  · have a1 := FC_a0 t k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := FC_a1 t k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := FC_a2 t k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := FC_a3 t k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := FC_a4 t k (by omega)
    omega
  by_cases c5 : k < 4*t+6
  · have hr : (k-6)%4 = 0 ∨ (k-6)%4 = 1 ∨ (k-6)%4 = 2 ∨ (k-6)%4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · have a1 := FC_b5_0 t k (by omega) c5 hr
      omega
    · have a1 := FC_b5_1 t k (by omega) c5 hr
      omega
    · have a1 := FC_b5_2 t k (by omega) c5 hr
      omega
    · have a1 := FC_b5_3 t k (by omega) c5 hr
      omega
  by_cases c6 : k < 4*t+7
  · have a1 := FC_a6 t k (by omega)
    omega
  by_cases c7 : k < 4*t+8
  · have a1 := FC_a7 t k (by omega)
    omega
  by_cases c8 : k < 4*t+9
  · have a1 := FC_a8 t k (by omega)
    omega
  by_cases c9 : k < 4*t+10
  · have a1 := FC_a9 t k (by omega)
    omega
  by_cases c10 : k < 4*t+11
  · have a1 := FC_a10 t k (by omega)
    omega
  by_cases c11 : k < 4*t+12
  · have a1 := FC_a11 t k (by omega)
    omega
  by_cases c12 : k < 4*t+13
  · have a1 := FC_a12 t k (by omega)
    omega
  by_cases c13 : k < 4*t+14
  · have a1 := FC_a13 t k (by omega)
    omega
  by_cases c14 : k < 4*t+15
  · have a1 := FC_a14 t k (by omega)
    omega
  by_cases c15 : k < 4*t+16
  · have a1 := FC_a15 t k (by omega)
    omega
  by_cases c16 : k < 4*t+17
  · have a1 := FC_a16 t k (by omega)
    omega
  by_cases c17 : k < 4*t+18
  · have a1 := FC_a17 t k (by omega)
    omega
  by_cases c18 : k < 4*t+19
  · have a1 := FC_a18 t k (by omega)
    omega
  by_cases c19 : k < 4*t+20
  · have a1 := FC_a19 t k (by omega)
    omega
  by_cases c20 : k < 4*t+21
  · have a1 := FC_a20 t k (by omega)
    omega
  by_cases c21 : k < 4*t+22
  · have a1 := FC_a21 t k (by omega)
    omega
  have a1 := FC_a22 t k (by omega)
  omega

lemma FC_ends (t : ℕ) : FC_f t 1 < FC_f t (4*t+22) := by
  have a1 := FC_first t 1 rfl
  have a2 := FC_a22 t (4*t+22) rfl
  omega

lemma FC_surj (t : ℕ) (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 4*t+22) :
    ∃ k, 1 ≤ k ∧ k ≤ 4*t+22 ∧ FC_f t k = y := by
  by_cases d0 : y < 1
  · omega
  by_cases d1 : y < 2
  · refine ⟨4*t+16, by omega, by omega, ?_⟩
    have a1 := FC_a16 t (4*t+16) rfl
    omega
  by_cases d2 : y < 3
  · refine ⟨4*t+20, by omega, by omega, ?_⟩
    have a1 := FC_a20 t (4*t+20) rfl
    omega
  by_cases d3 : y < 4
  · refine ⟨1, by omega, by omega, ?_⟩
    have a1 := FC_a0 t (1) rfl
    omega
  by_cases d4 : y < 5
  · refine ⟨4*t+10, by omega, by omega, ?_⟩
    have a1 := FC_a10 t (4*t+10) rfl
    omega
  by_cases d5 : y < 6
  · refine ⟨4*t+12, by omega, by omega, ?_⟩
    have a1 := FC_a12 t (4*t+12) rfl
    omega
  by_cases d6 : y < 7
  · refine ⟨4*t+14, by omega, by omega, ?_⟩
    have a1 := FC_a14 t (4*t+14) rfl
    omega
  by_cases d7 : y < 8
  · refine ⟨4*t+22, by omega, by omega, ?_⟩
    have a1 := FC_a22 t (4*t+22) rfl
    omega
  by_cases d8 : y < 9
  · refine ⟨4*t+6, by omega, by omega, ?_⟩
    have a1 := FC_a6 t (4*t+6) rfl
    omega
  by_cases d9 : y < 10
  · refine ⟨4*t+8, by omega, by omega, ?_⟩
    have a1 := FC_a8 t (4*t+8) rfl
    omega
  by_cases d10 : y < 11
  · have hr : y % 4 = 2 := by omega
    by_cases hq : ((y-10)/4) < t
    · refine ⟨6 + 4*((y-10)/4) + 3, by omega, by omega, ?_⟩
      have a1 := FC_b5_3 t (6 + 4*((y-10)/4) + 3) (by omega) (by omega) (by omega)
      omega
    · refine ⟨4*t+9, by omega, by omega, ?_⟩
      have a1 := FC_a9 t (4*t+9) rfl
      omega
  by_cases d11 : y < 12
  · have hr : y % 4 = 3 := by omega
    by_cases hq : ((y-11)/4) < t
    · refine ⟨6 + 4*((y-11)/4) + 1, by omega, by omega, ?_⟩
      have a1 := FC_b5_1 t (6 + 4*((y-11)/4) + 1) (by omega) (by omega) (by omega)
      omega
    · refine ⟨4*t+7, by omega, by omega, ?_⟩
      have a1 := FC_a7 t (4*t+7) rfl
      omega
  by_cases d12 : y < 13
  · have hr : y % 4 = 0 := by omega
    by_cases hq : ((4*t+8-y)/4) < t
    · refine ⟨6 + 4*((4*t+8-y)/4) + 0, by omega, by omega, ?_⟩
      have a1 := FC_b5_0 t (6 + 4*((4*t+8-y)/4) + 0) (by omega) (by omega) (by omega)
      omega
    · refine ⟨4*t+21, by omega, by omega, ?_⟩
      have a1 := FC_a21 t (4*t+21) rfl
      omega
  by_cases d13 : y < 4*t+7
  · have hr : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · refine ⟨6 + 4*((4*t+8-y)/4) + 0, by omega, by omega, ?_⟩
      have a1 := FC_b5_0 t (6 + 4*((4*t+8-y)/4) + 0) (by omega) (by omega) (by omega)
      omega
    · refine ⟨6 + 4*((4*t+9-y)/4) + 2, by omega, by omega, ?_⟩
      have a1 := FC_b5_2 t (6 + 4*((4*t+9-y)/4) + 2) (by omega) (by omega) (by omega)
      omega
    · refine ⟨6 + 4*((y-10)/4) + 3, by omega, by omega, ?_⟩
      have a1 := FC_b5_3 t (6 + 4*((y-10)/4) + 3) (by omega) (by omega) (by omega)
      omega
    · refine ⟨6 + 4*((y-11)/4) + 1, by omega, by omega, ?_⟩
      have a1 := FC_b5_1 t (6 + 4*((y-11)/4) + 1) (by omega) (by omega) (by omega)
      omega
  by_cases d14 : y < 4*t+8
  · have hr : y % 4 = 3 := by omega
    refine ⟨6 + 4*((y-11)/4) + 1, by omega, by omega, ?_⟩
    have a1 := FC_b5_1 t (6 + 4*((y-11)/4) + 1) (by omega) (by omega) (by omega)
    omega
  by_cases d15 : y < 4*t+9
  · have hr : y % 4 = 0 := by omega
    refine ⟨6 + 4*((4*t+8-y)/4) + 0, by omega, by omega, ?_⟩
    have a1 := FC_b5_0 t (6 + 4*((4*t+8-y)/4) + 0) (by omega) (by omega) (by omega)
    omega
  by_cases d16 : y < 4*t+10
  · have hr : y % 4 = 1 := by omega
    refine ⟨6 + 4*((4*t+9-y)/4) + 2, by omega, by omega, ?_⟩
    have a1 := FC_b5_2 t (6 + 4*((4*t+9-y)/4) + 2) (by omega) (by omega) (by omega)
    omega
  by_cases d17 : y < 4*t+11
  · refine ⟨4*t+9, by omega, by omega, ?_⟩
    have a1 := FC_a9 t (4*t+9) rfl
    omega
  by_cases d18 : y < 4*t+12
  · refine ⟨4*t+7, by omega, by omega, ?_⟩
    have a1 := FC_a7 t (4*t+7) rfl
    omega
  by_cases d19 : y < 4*t+13
  · refine ⟨4*t+21, by omega, by omega, ?_⟩
    have a1 := FC_a21 t (4*t+21) rfl
    omega
  by_cases d20 : y < 4*t+14
  · refine ⟨4*t+15, by omega, by omega, ?_⟩
    have a1 := FC_a15 t (4*t+15) rfl
    omega
  by_cases d21 : y < 4*t+15
  · refine ⟨4*t+13, by omega, by omega, ?_⟩
    have a1 := FC_a13 t (4*t+13) rfl
    omega
  by_cases d22 : y < 4*t+16
  · refine ⟨4*t+11, by omega, by omega, ?_⟩
    have a1 := FC_a11 t (4*t+11) rfl
    omega
  by_cases d23 : y < 4*t+17
  · refine ⟨2, by omega, by omega, ?_⟩
    have a1 := FC_a1 t (2) rfl
    omega
  by_cases d24 : y < 4*t+18
  · refine ⟨4*t+19, by omega, by omega, ?_⟩
    have a1 := FC_a19 t (4*t+19) rfl
    omega
  by_cases d25 : y < 4*t+19
  · refine ⟨4, by omega, by omega, ?_⟩
    have a1 := FC_a3 t (4) rfl
    omega
  by_cases d26 : y < 4*t+20
  · refine ⟨4*t+17, by omega, by omega, ?_⟩
    have a1 := FC_a17 t (4*t+17) rfl
    omega
  by_cases d27 : y < 4*t+21
  · refine ⟨5, by omega, by omega, ?_⟩
    have a1 := FC_a4 t (5) rfl
    omega
  by_cases d28 : y < 4*t+22
  · refine ⟨4*t+18, by omega, by omega, ?_⟩
    have a1 := FC_a18 t (4*t+18) rfl
    omega
  refine ⟨3, by omega, by omega, ?_⟩
  have a1 := FC_a2 t (3) rfl
  omega

def FC_g (t k : ℕ) : ℚ := (1:ℚ) / ((FC_f t k : ℚ) + (FC_f t (k+1) : ℚ))

lemma FC_p0 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (2), FC_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (1) (2) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s0 t (1) rfl]

lemma FC_p1 (t : ℕ) : ∑ k ∈ Finset.Ico (2) (3), FC_g t k = (1:ℚ) / ((8*t+38 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (2) (3) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s1 t (2) rfl]

lemma FC_p2 (t : ℕ) : ∑ k ∈ Finset.Ico (3) (4), FC_g t k = (1:ℚ) / ((8*t+40 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (3) (4) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s2 t (3) rfl]

lemma FC_p3 (t : ℕ) : ∑ k ∈ Finset.Ico (4) (5), FC_g t k = (1:ℚ) / ((8*t+38 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (4) (5) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s3 t (4) rfl]

lemma FC_p4 (t : ℕ) : ∑ k ∈ Finset.Ico (5) (6), FC_g t k = (1:ℚ) / ((8*t+28 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (5) (6) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s4 t (5) rfl]

lemma FC_p5 (t : ℕ) : ∑ k ∈ Finset.Ico (6) (4*t+6), FC_g t k = ((t : ℕ) : ℚ) * ((1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+14 : ℕ) : ℚ)) := by
  have r5_0 : ∀ j, j < t → FC_g t (6 + 4*j + 0) = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
    intro j hj
    unfold FC_g
    rw [← Nat.cast_add, FC_s5_0 t (6 + 4*j + 0) (by omega) (by omega) (by omega)]
  have r5_1 : ∀ j, j < t → FC_g t (6 + 4*j + 1) = (1:ℚ) / ((4*t+20 : ℕ) : ℚ) := by
    intro j hj
    unfold FC_g
    rw [← Nat.cast_add, FC_s5_1 t (6 + 4*j + 1) (by omega) (by omega) (by omega)]
  have r5_2 : ∀ j, j < t → FC_g t (6 + 4*j + 2) = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
    intro j hj
    unfold FC_g
    rw [← Nat.cast_add, FC_s5_2 t (6 + 4*j + 2) (by omega) (by omega) (by omega)]
  have r5_3 : ∀ j, j < t → FC_g t (6 + 4*j + 3) = (1:ℚ) / ((4*t+14 : ℕ) : ℚ) := by
    intro j hj
    unfold FC_g
    rw [← Nat.cast_add, FC_s5_3 t (6 + 4*j + 3) (by omega) (by omega) (by omega)]
  have hb := A322070.blocks (FC_g t) (6) 4 (t) ((1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+14 : ℕ) : ℚ)) (by
    intro j hj
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, r5_0 j hj, r5_1 j hj, r5_2 j hj, r5_3 j hj]
    ring)
  rwa [show 6 + 4*(t) = 4*t+6 by omega] at hb

lemma FC_p6 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+6) (4*t+7), FC_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (4*t+6) (4*t+7) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s6 t (4*t+6) rfl]

lemma FC_p7 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+7) (4*t+8), FC_g t k = (1:ℚ) / ((4*t+20 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (4*t+7) (4*t+8) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s7 t (4*t+7) rfl]

lemma FC_p8 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+8) (4*t+9), FC_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (4*t+8) (4*t+9) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s8 t (4*t+8) rfl]

lemma FC_p9 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+9) (4*t+10), FC_g t k = (1:ℚ) / ((4*t+14 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (4*t+9) (4*t+10) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s9 t (4*t+9) rfl]

lemma FC_p10 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+10) (4*t+11), FC_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (4*t+10) (4*t+11) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s10 t (4*t+10) rfl]

lemma FC_p11 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+11) (4*t+12), FC_g t k = (1:ℚ) / ((4*t+20 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (4*t+11) (4*t+12) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s11 t (4*t+11) rfl]

lemma FC_p12 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+12) (4*t+13), FC_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (4*t+12) (4*t+13) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s12 t (4*t+12) rfl]

lemma FC_p13 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+13) (4*t+14), FC_g t k = (1:ℚ) / ((4*t+20 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (4*t+13) (4*t+14) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s13 t (4*t+13) rfl]

lemma FC_p14 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+14) (4*t+15), FC_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (4*t+14) (4*t+15) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s14 t (4*t+14) rfl]

lemma FC_p15 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+15) (4*t+16), FC_g t k = (1:ℚ) / ((4*t+14 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (4*t+15) (4*t+16) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s15 t (4*t+15) rfl]

lemma FC_p16 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+16) (4*t+17), FC_g t k = (1:ℚ) / ((4*t+20 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (4*t+16) (4*t+17) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s16 t (4*t+16) rfl]

lemma FC_p17 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+17) (4*t+18), FC_g t k = (1:ℚ) / ((8*t+40 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (4*t+17) (4*t+18) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s17 t (4*t+17) rfl]

lemma FC_p18 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+18) (4*t+19), FC_g t k = (1:ℚ) / ((8*t+38 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (4*t+18) (4*t+19) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s18 t (4*t+18) rfl]

lemma FC_p19 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+19) (4*t+20), FC_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (4*t+19) (4*t+20) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s19 t (4*t+19) rfl]

lemma FC_p20 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+20) (4*t+21), FC_g t k = (1:ℚ) / ((4*t+14 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (4*t+20) (4*t+21) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s20 t (4*t+20) rfl]

lemma FC_p21 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+21) (4*t+22), FC_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FC_g t) (4*t+21) (4*t+22) (by omega)]
  unfold FC_g
  rw [← Nat.cast_add, FC_s21 t (4*t+21) rfl]

lemma FC_d0 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (4*t+6), FC_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((8*t+40 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ) + ((t : ℕ) : ℚ) * ((1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+14 : ℕ) : ℚ)) := by
  have c1 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (2) by omega) (show (2) ≤ (3) by omega)
  have c2 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (3) by omega) (show (3) ≤ (4) by omega)
  have c3 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (4) by omega) (show (4) ≤ (5) by omega)
  have c4 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (5) by omega) (show (5) ≤ (6) by omega)
  have c5 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (6) by omega) (show (6) ≤ (4*t+6) by omega)
  rw [← c5, ← c4, ← c3, ← c2, ← c1, FC_p0 t, FC_p1 t, FC_p2 t, FC_p3 t, FC_p4 t, FC_p5 t]

lemma FC_d6 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (4*t+12), FC_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((8*t+40 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ) + ((t : ℕ) : ℚ) * ((1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+14 : ℕ) : ℚ)) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+14 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) := by
  have c6 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (4*t+6) by omega) (show (4*t+6) ≤ (4*t+7) by omega)
  have c7 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (4*t+7) by omega) (show (4*t+7) ≤ (4*t+8) by omega)
  have c8 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (4*t+8) by omega) (show (4*t+8) ≤ (4*t+9) by omega)
  have c9 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (4*t+9) by omega) (show (4*t+9) ≤ (4*t+10) by omega)
  have c10 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (4*t+10) by omega) (show (4*t+10) ≤ (4*t+11) by omega)
  have c11 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (4*t+11) by omega) (show (4*t+11) ≤ (4*t+12) by omega)
  rw [← c11, ← c10, ← c9, ← c8, ← c7, ← c6, FC_d0 t, FC_p6 t, FC_p7 t, FC_p8 t, FC_p9 t, FC_p10 t, FC_p11 t]

lemma FC_d12 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (4*t+18), FC_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((8*t+40 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ) + ((t : ℕ) : ℚ) * ((1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+14 : ℕ) : ℚ)) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+14 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+14 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((8*t+40 : ℕ) : ℚ) := by
  have c12 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (4*t+12) by omega) (show (4*t+12) ≤ (4*t+13) by omega)
  have c13 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (4*t+13) by omega) (show (4*t+13) ≤ (4*t+14) by omega)
  have c14 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (4*t+14) by omega) (show (4*t+14) ≤ (4*t+15) by omega)
  have c15 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (4*t+15) by omega) (show (4*t+15) ≤ (4*t+16) by omega)
  have c16 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (4*t+16) by omega) (show (4*t+16) ≤ (4*t+17) by omega)
  have c17 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (4*t+17) by omega) (show (4*t+17) ≤ (4*t+18) by omega)
  rw [← c17, ← c16, ← c15, ← c14, ← c13, ← c12, FC_d6 t, FC_p12 t, FC_p13 t, FC_p14 t, FC_p15 t, FC_p16 t, FC_p17 t]

lemma FC_d18 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (4*t+22), FC_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((8*t+40 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ) + ((t : ℕ) : ℚ) * ((1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+14 : ℕ) : ℚ)) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+14 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+14 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((8*t+40 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+14 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  have c18 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (4*t+18) by omega) (show (4*t+18) ≤ (4*t+19) by omega)
  have c19 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (4*t+19) by omega) (show (4*t+19) ≤ (4*t+20) by omega)
  have c20 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (4*t+20) by omega) (show (4*t+20) ≤ (4*t+21) by omega)
  have c21 := Finset.sum_Ico_consecutive (FC_g t) (show (1) ≤ (4*t+21) by omega) (show (4*t+21) ≤ (4*t+22) by omega)
  rw [← c21, ← c20, ← c19, ← c18, FC_d12 t, FC_p18 t, FC_p19 t, FC_p20 t, FC_p21 t]

lemma FC_id (t : ℕ) : (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((8*t+40 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((8*t+28 : ℕ) : ℚ) + ((t : ℕ) : ℚ) * ((1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+14 : ℕ) : ℚ)) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+14 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+14 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((8*t+40 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+14 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) = 1 := by
  push_cast
  have hd0 : ((4 : ℚ) * (t : ℚ) + 14) ≠ 0 := by positivity
  have hd1 : ((4 : ℚ) * (t : ℚ) + 19) ≠ 0 := by positivity
  have hd2 : ((4 : ℚ) * (t : ℚ) + 20) ≠ 0 := by positivity
  have hd3 : ((8 : ℚ) * (t : ℚ) + 28) ≠ 0 := by positivity
  have hd4 : ((8 : ℚ) * (t : ℚ) + 38) ≠ 0 := by positivity
  have hd5 : ((8 : ℚ) * (t : ℚ) + 40) ≠ 0 := by positivity
  field_simp
  ring

lemma FC_sum (t : ℕ) : ∑ k ∈ Finset.Ico 1 (4*t+22), FC_g t k = 1 := by
  rw [FC_d18 t]
  exact FC_id t

theorem FC_main (t : ℕ) : A322070.Good (4*t+22) :=
  A322070.finish (4*t+22) (FC_f t) (FC_map t) (FC_surj t) (FC_ends t) (FC_sum t)

def FD_f (t k : ℕ) : ℕ :=
    if k < 4*t+1 then (if (k-1)%4 = 0 then 10+4*((k-1)/4) else if (k-1)%4 = 1 then 4*t+9-4*((k-1)/4) else if (k-1)%4 = 2 then 11+4*((k-1)/4) else 4*t+8-4*((k-1)/4)) else
    if k < 4*t+2 then 4*t+10 else
    if k < 4*t+3 then 9 else
    if k < 4*t+4 then 4*t+11 else
    if k < 4*t+5 then 8 else
    if k < 4*t+6 then 4*t+12 else
    if k < 4*t+7 then 7 else
    if k < 4*t+8 then 4*t+13 else
    if k < 4*t+9 then 6 else
    if k < 4*t+10 then 4*t+14 else
    if k < 4*t+11 then 5 else
    if k < 4*t+12 then 4*t+17 else
    if k < 4*t+13 then 2 else
    if k < 4*t+14 then 4*t+20 else
    if k < 4*t+15 then 4*t+18 else
    if k < 4*t+16 then 4 else
    if k < 4*t+17 then 4*t+15 else
    if k < 4*t+18 then 4*t+23 else
    if k < 4*t+19 then 4*t+21 else
    if k < 4*t+20 then 1 else
    if k < 4*t+21 then 4*t+19 else
    if k < 4*t+22 then 3 else
    if k < 4*t+23 then 4*t+16 else
    4*t+22

lemma FD_b0_0 (t k : ℕ) (h1 : 1 ≤ k) (h2 : k < 4*t+1) (hr : (k-1)%4 = 0) :
    FD_f t k = 10+4*((k-1)/4) := by
  unfold FD_f
  rw [if_pos (show k < 4*t+1 by omega), if_pos hr]

lemma FD_b0_1 (t k : ℕ) (h1 : 1 ≤ k) (h2 : k < 4*t+1) (hr : (k-1)%4 = 1) :
    FD_f t k = 4*t+9-4*((k-1)/4) := by
  unfold FD_f
  rw [if_pos (show k < 4*t+1 by omega), if_neg (show ¬ ((k-1)%4 = 0) by omega), if_pos hr]

lemma FD_b0_2 (t k : ℕ) (h1 : 1 ≤ k) (h2 : k < 4*t+1) (hr : (k-1)%4 = 2) :
    FD_f t k = 11+4*((k-1)/4) := by
  unfold FD_f
  rw [if_pos (show k < 4*t+1 by omega), if_neg (show ¬ ((k-1)%4 = 0) by omega), if_neg (show ¬ ((k-1)%4 = 1) by omega), if_pos hr]

lemma FD_b0_3 (t k : ℕ) (h1 : 1 ≤ k) (h2 : k < 4*t+1) (hr : (k-1)%4 = 3) :
    FD_f t k = 4*t+8-4*((k-1)/4) := by
  unfold FD_f
  rw [if_pos (show k < 4*t+1 by omega), if_neg (show ¬ ((k-1)%4 = 0) by omega), if_neg (show ¬ ((k-1)%4 = 1) by omega), if_neg (show ¬ ((k-1)%4 = 2) by omega)]

lemma FD_a1 (t k : ℕ) (hk : k = 4*t+1) : FD_f t k = 4*t+10 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_pos (show k < 4*t+2 by omega)]

lemma FD_a2 (t k : ℕ) (hk : k = 4*t+2) : FD_f t k = 9 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_pos (show k < 4*t+3 by omega)]

lemma FD_a3 (t k : ℕ) (hk : k = 4*t+3) : FD_f t k = 4*t+11 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_pos (show k < 4*t+4 by omega)]

lemma FD_a4 (t k : ℕ) (hk : k = 4*t+4) : FD_f t k = 8 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_pos (show k < 4*t+5 by omega)]

lemma FD_a5 (t k : ℕ) (hk : k = 4*t+5) : FD_f t k = 4*t+12 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_pos (show k < 4*t+6 by omega)]

lemma FD_a6 (t k : ℕ) (hk : k = 4*t+6) : FD_f t k = 7 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_pos (show k < 4*t+7 by omega)]

lemma FD_a7 (t k : ℕ) (hk : k = 4*t+7) : FD_f t k = 4*t+13 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_pos (show k < 4*t+8 by omega)]

lemma FD_a8 (t k : ℕ) (hk : k = 4*t+8) : FD_f t k = 6 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_pos (show k < 4*t+9 by omega)]

lemma FD_a9 (t k : ℕ) (hk : k = 4*t+9) : FD_f t k = 4*t+14 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_pos (show k < 4*t+10 by omega)]

lemma FD_a10 (t k : ℕ) (hk : k = 4*t+10) : FD_f t k = 5 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_pos (show k < 4*t+11 by omega)]

lemma FD_a11 (t k : ℕ) (hk : k = 4*t+11) : FD_f t k = 4*t+17 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_pos (show k < 4*t+12 by omega)]

lemma FD_a12 (t k : ℕ) (hk : k = 4*t+12) : FD_f t k = 2 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_pos (show k < 4*t+13 by omega)]

lemma FD_a13 (t k : ℕ) (hk : k = 4*t+13) : FD_f t k = 4*t+20 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_pos (show k < 4*t+14 by omega)]

lemma FD_a14 (t k : ℕ) (hk : k = 4*t+14) : FD_f t k = 4*t+18 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_pos (show k < 4*t+15 by omega)]

lemma FD_a15 (t k : ℕ) (hk : k = 4*t+15) : FD_f t k = 4 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_neg (show ¬ (k < 4*t+15) by omega), if_pos (show k < 4*t+16 by omega)]

lemma FD_a16 (t k : ℕ) (hk : k = 4*t+16) : FD_f t k = 4*t+15 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_neg (show ¬ (k < 4*t+15) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_pos (show k < 4*t+17 by omega)]

lemma FD_a17 (t k : ℕ) (hk : k = 4*t+17) : FD_f t k = 4*t+23 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_neg (show ¬ (k < 4*t+15) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_pos (show k < 4*t+18 by omega)]

lemma FD_a18 (t k : ℕ) (hk : k = 4*t+18) : FD_f t k = 4*t+21 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_neg (show ¬ (k < 4*t+15) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_pos (show k < 4*t+19 by omega)]

lemma FD_a19 (t k : ℕ) (hk : k = 4*t+19) : FD_f t k = 1 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_neg (show ¬ (k < 4*t+15) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_pos (show k < 4*t+20 by omega)]

lemma FD_a20 (t k : ℕ) (hk : k = 4*t+20) : FD_f t k = 4*t+19 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_neg (show ¬ (k < 4*t+15) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_pos (show k < 4*t+21 by omega)]

lemma FD_a21 (t k : ℕ) (hk : k = 4*t+21) : FD_f t k = 3 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_neg (show ¬ (k < 4*t+15) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_pos (show k < 4*t+22 by omega)]

lemma FD_a22 (t k : ℕ) (hk : k = 4*t+22) : FD_f t k = 4*t+16 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_neg (show ¬ (k < 4*t+15) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega), if_pos (show k < 4*t+23 by omega)]

lemma FD_a23 (t k : ℕ) (hk : k = 4*t+23) : FD_f t k = 4*t+22 := by
  unfold FD_f
  rw [if_neg (show ¬ (k < 4*t+1) by omega), if_neg (show ¬ (k < 4*t+2) by omega), if_neg (show ¬ (k < 4*t+3) by omega), if_neg (show ¬ (k < 4*t+4) by omega)]
  rw [if_neg (show ¬ (k < 4*t+5) by omega), if_neg (show ¬ (k < 4*t+6) by omega), if_neg (show ¬ (k < 4*t+7) by omega), if_neg (show ¬ (k < 4*t+8) by omega)]
  rw [if_neg (show ¬ (k < 4*t+9) by omega), if_neg (show ¬ (k < 4*t+10) by omega), if_neg (show ¬ (k < 4*t+11) by omega), if_neg (show ¬ (k < 4*t+12) by omega)]
  rw [if_neg (show ¬ (k < 4*t+13) by omega), if_neg (show ¬ (k < 4*t+14) by omega), if_neg (show ¬ (k < 4*t+15) by omega), if_neg (show ¬ (k < 4*t+16) by omega)]
  rw [if_neg (show ¬ (k < 4*t+17) by omega), if_neg (show ¬ (k < 4*t+18) by omega), if_neg (show ¬ (k < 4*t+19) by omega), if_neg (show ¬ (k < 4*t+20) by omega)]
  rw [if_neg (show ¬ (k < 4*t+21) by omega), if_neg (show ¬ (k < 4*t+22) by omega), if_neg (show ¬ (k < 4*t+23) by omega)]

lemma FD_s0_0 (t k : ℕ) (h1 : 1 ≤ k) (h2 : k < 4*t+1) (hr : (k-1)%4 = 0) :
    FD_f t k + FD_f t (k+1) = 4*t+19 := by
  have a1 := FD_b0_0 t k h1 h2 hr
  have a2 := FD_b0_1 t (k+1) (by omega) (by omega) (by omega)
  omega

lemma FD_s0_1 (t k : ℕ) (h1 : 1 ≤ k) (h2 : k < 4*t+1) (hr : (k-1)%4 = 1) :
    FD_f t k + FD_f t (k+1) = 4*t+20 := by
  have a1 := FD_b0_1 t k h1 h2 hr
  have a2 := FD_b0_2 t (k+1) (by omega) (by omega) (by omega)
  omega

lemma FD_s0_2 (t k : ℕ) (h1 : 1 ≤ k) (h2 : k < 4*t+1) (hr : (k-1)%4 = 2) :
    FD_f t k + FD_f t (k+1) = 4*t+19 := by
  have a1 := FD_b0_2 t k h1 h2 hr
  have a2 := FD_b0_3 t (k+1) (by omega) (by omega) (by omega)
  omega

lemma FD_s0_3 (t k : ℕ) (h1 : 1 ≤ k) (h2 : k < 4*t+1) (hr : (k-1)%4 = 3) :
    FD_f t k + FD_f t (k+1) = 4*t+22 := by
  have a1 := FD_b0_3 t k h1 h2 hr
  by_cases hc : k+1 < 4*t+1
  · have a2 := FD_b0_0 t (k+1) (by omega) hc (by omega)
    omega
  · have a2 := FD_a1 t (k+1) (by omega)
    omega

lemma FD_s1 (t k : ℕ) (hk : k = 4*t+1) : FD_f t k + FD_f t (k+1) = 4*t+19 := by
  have a1 := FD_a1 t k hk
  have a2 := FD_a2 t (k+1) (by omega)
  omega

lemma FD_s2 (t k : ℕ) (hk : k = 4*t+2) : FD_f t k + FD_f t (k+1) = 4*t+20 := by
  have a1 := FD_a2 t k hk
  have a2 := FD_a3 t (k+1) (by omega)
  omega

lemma FD_s3 (t k : ℕ) (hk : k = 4*t+3) : FD_f t k + FD_f t (k+1) = 4*t+19 := by
  have a1 := FD_a3 t k hk
  have a2 := FD_a4 t (k+1) (by omega)
  omega

lemma FD_s4 (t k : ℕ) (hk : k = 4*t+4) : FD_f t k + FD_f t (k+1) = 4*t+20 := by
  have a1 := FD_a4 t k hk
  have a2 := FD_a5 t (k+1) (by omega)
  omega

lemma FD_s5 (t k : ℕ) (hk : k = 4*t+5) : FD_f t k + FD_f t (k+1) = 4*t+19 := by
  have a1 := FD_a5 t k hk
  have a2 := FD_a6 t (k+1) (by omega)
  omega

lemma FD_s6 (t k : ℕ) (hk : k = 4*t+6) : FD_f t k + FD_f t (k+1) = 4*t+20 := by
  have a1 := FD_a6 t k hk
  have a2 := FD_a7 t (k+1) (by omega)
  omega

lemma FD_s7 (t k : ℕ) (hk : k = 4*t+7) : FD_f t k + FD_f t (k+1) = 4*t+19 := by
  have a1 := FD_a7 t k hk
  have a2 := FD_a8 t (k+1) (by omega)
  omega

lemma FD_s8 (t k : ℕ) (hk : k = 4*t+8) : FD_f t k + FD_f t (k+1) = 4*t+20 := by
  have a1 := FD_a8 t k hk
  have a2 := FD_a9 t (k+1) (by omega)
  omega

lemma FD_s9 (t k : ℕ) (hk : k = 4*t+9) : FD_f t k + FD_f t (k+1) = 4*t+19 := by
  have a1 := FD_a9 t k hk
  have a2 := FD_a10 t (k+1) (by omega)
  omega

lemma FD_s10 (t k : ℕ) (hk : k = 4*t+10) : FD_f t k + FD_f t (k+1) = 4*t+22 := by
  have a1 := FD_a10 t k hk
  have a2 := FD_a11 t (k+1) (by omega)
  omega

lemma FD_s11 (t k : ℕ) (hk : k = 4*t+11) : FD_f t k + FD_f t (k+1) = 4*t+19 := by
  have a1 := FD_a11 t k hk
  have a2 := FD_a12 t (k+1) (by omega)
  omega

lemma FD_s12 (t k : ℕ) (hk : k = 4*t+12) : FD_f t k + FD_f t (k+1) = 4*t+22 := by
  have a1 := FD_a12 t k hk
  have a2 := FD_a13 t (k+1) (by omega)
  omega

lemma FD_s13 (t k : ℕ) (hk : k = 4*t+13) : FD_f t k + FD_f t (k+1) = 8*t+38 := by
  have a1 := FD_a13 t k hk
  have a2 := FD_a14 t (k+1) (by omega)
  omega

lemma FD_s14 (t k : ℕ) (hk : k = 4*t+14) : FD_f t k + FD_f t (k+1) = 4*t+22 := by
  have a1 := FD_a14 t k hk
  have a2 := FD_a15 t (k+1) (by omega)
  omega

lemma FD_s15 (t k : ℕ) (hk : k = 4*t+15) : FD_f t k + FD_f t (k+1) = 4*t+19 := by
  have a1 := FD_a15 t k hk
  have a2 := FD_a16 t (k+1) (by omega)
  omega

lemma FD_s16 (t k : ℕ) (hk : k = 4*t+16) : FD_f t k + FD_f t (k+1) = 8*t+38 := by
  have a1 := FD_a16 t k hk
  have a2 := FD_a17 t (k+1) (by omega)
  omega

lemma FD_s17 (t k : ℕ) (hk : k = 4*t+17) : FD_f t k + FD_f t (k+1) = 8*t+44 := by
  have a1 := FD_a17 t k hk
  have a2 := FD_a18 t (k+1) (by omega)
  omega

lemma FD_s18 (t k : ℕ) (hk : k = 4*t+18) : FD_f t k + FD_f t (k+1) = 4*t+22 := by
  have a1 := FD_a18 t k hk
  have a2 := FD_a19 t (k+1) (by omega)
  omega

lemma FD_s19 (t k : ℕ) (hk : k = 4*t+19) : FD_f t k + FD_f t (k+1) = 4*t+20 := by
  have a1 := FD_a19 t k hk
  have a2 := FD_a20 t (k+1) (by omega)
  omega

lemma FD_s20 (t k : ℕ) (hk : k = 4*t+20) : FD_f t k + FD_f t (k+1) = 4*t+22 := by
  have a1 := FD_a20 t k hk
  have a2 := FD_a21 t (k+1) (by omega)
  omega

lemma FD_s21 (t k : ℕ) (hk : k = 4*t+21) : FD_f t k + FD_f t (k+1) = 4*t+19 := by
  have a1 := FD_a21 t k hk
  have a2 := FD_a22 t (k+1) (by omega)
  omega

lemma FD_s22 (t k : ℕ) (hk : k = 4*t+22) : FD_f t k + FD_f t (k+1) = 8*t+38 := by
  have a1 := FD_a22 t k hk
  have a2 := FD_a23 t (k+1) (by omega)
  omega

lemma FD_map (t k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 4*t+23) :
    1 ≤ FD_f t k ∧ FD_f t k ≤ 4*t+23 := by
  by_cases c0 : k < 4*t+1
  · have hr : (k-1)%4 = 0 ∨ (k-1)%4 = 1 ∨ (k-1)%4 = 2 ∨ (k-1)%4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · have a1 := FD_b0_0 t k (by omega) c0 hr
      omega
    · have a1 := FD_b0_1 t k (by omega) c0 hr
      omega
    · have a1 := FD_b0_2 t k (by omega) c0 hr
      omega
    · have a1 := FD_b0_3 t k (by omega) c0 hr
      omega
  by_cases c1 : k < 4*t+2
  · have a1 := FD_a1 t k (by omega)
    omega
  by_cases c2 : k < 4*t+3
  · have a1 := FD_a2 t k (by omega)
    omega
  by_cases c3 : k < 4*t+4
  · have a1 := FD_a3 t k (by omega)
    omega
  by_cases c4 : k < 4*t+5
  · have a1 := FD_a4 t k (by omega)
    omega
  by_cases c5 : k < 4*t+6
  · have a1 := FD_a5 t k (by omega)
    omega
  by_cases c6 : k < 4*t+7
  · have a1 := FD_a6 t k (by omega)
    omega
  by_cases c7 : k < 4*t+8
  · have a1 := FD_a7 t k (by omega)
    omega
  by_cases c8 : k < 4*t+9
  · have a1 := FD_a8 t k (by omega)
    omega
  by_cases c9 : k < 4*t+10
  · have a1 := FD_a9 t k (by omega)
    omega
  by_cases c10 : k < 4*t+11
  · have a1 := FD_a10 t k (by omega)
    omega
  by_cases c11 : k < 4*t+12
  · have a1 := FD_a11 t k (by omega)
    omega
  by_cases c12 : k < 4*t+13
  · have a1 := FD_a12 t k (by omega)
    omega
  by_cases c13 : k < 4*t+14
  · have a1 := FD_a13 t k (by omega)
    omega
  by_cases c14 : k < 4*t+15
  · have a1 := FD_a14 t k (by omega)
    omega
  by_cases c15 : k < 4*t+16
  · have a1 := FD_a15 t k (by omega)
    omega
  by_cases c16 : k < 4*t+17
  · have a1 := FD_a16 t k (by omega)
    omega
  by_cases c17 : k < 4*t+18
  · have a1 := FD_a17 t k (by omega)
    omega
  by_cases c18 : k < 4*t+19
  · have a1 := FD_a18 t k (by omega)
    omega
  by_cases c19 : k < 4*t+20
  · have a1 := FD_a19 t k (by omega)
    omega
  by_cases c20 : k < 4*t+21
  · have a1 := FD_a20 t k (by omega)
    omega
  by_cases c21 : k < 4*t+22
  · have a1 := FD_a21 t k (by omega)
    omega
  by_cases c22 : k < 4*t+23
  · have a1 := FD_a22 t k (by omega)
    omega
  have a1 := FD_a23 t k (by omega)
  omega

lemma FD_first (t k : ℕ) (hk : k = 1) : FD_f t k = 10 := by
  by_cases c0 : k < 4*t+1
  · have hr : (k-1)%4 = 0 ∨ (k-1)%4 = 1 ∨ (k-1)%4 = 2 ∨ (k-1)%4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · have a1 := FD_b0_0 t k (by omega) c0 hr
      omega
    · have a1 := FD_b0_1 t k (by omega) c0 hr
      omega
    · have a1 := FD_b0_2 t k (by omega) c0 hr
      omega
    · have a1 := FD_b0_3 t k (by omega) c0 hr
      omega
  by_cases c1 : k < 4*t+2
  · have a1 := FD_a1 t k (by omega)
    omega
  by_cases c2 : k < 4*t+3
  · have a1 := FD_a2 t k (by omega)
    omega
  by_cases c3 : k < 4*t+4
  · have a1 := FD_a3 t k (by omega)
    omega
  by_cases c4 : k < 4*t+5
  · have a1 := FD_a4 t k (by omega)
    omega
  by_cases c5 : k < 4*t+6
  · have a1 := FD_a5 t k (by omega)
    omega
  by_cases c6 : k < 4*t+7
  · have a1 := FD_a6 t k (by omega)
    omega
  by_cases c7 : k < 4*t+8
  · have a1 := FD_a7 t k (by omega)
    omega
  by_cases c8 : k < 4*t+9
  · have a1 := FD_a8 t k (by omega)
    omega
  by_cases c9 : k < 4*t+10
  · have a1 := FD_a9 t k (by omega)
    omega
  by_cases c10 : k < 4*t+11
  · have a1 := FD_a10 t k (by omega)
    omega
  by_cases c11 : k < 4*t+12
  · have a1 := FD_a11 t k (by omega)
    omega
  by_cases c12 : k < 4*t+13
  · have a1 := FD_a12 t k (by omega)
    omega
  by_cases c13 : k < 4*t+14
  · have a1 := FD_a13 t k (by omega)
    omega
  by_cases c14 : k < 4*t+15
  · have a1 := FD_a14 t k (by omega)
    omega
  by_cases c15 : k < 4*t+16
  · have a1 := FD_a15 t k (by omega)
    omega
  by_cases c16 : k < 4*t+17
  · have a1 := FD_a16 t k (by omega)
    omega
  by_cases c17 : k < 4*t+18
  · have a1 := FD_a17 t k (by omega)
    omega
  by_cases c18 : k < 4*t+19
  · have a1 := FD_a18 t k (by omega)
    omega
  by_cases c19 : k < 4*t+20
  · have a1 := FD_a19 t k (by omega)
    omega
  by_cases c20 : k < 4*t+21
  · have a1 := FD_a20 t k (by omega)
    omega
  by_cases c21 : k < 4*t+22
  · have a1 := FD_a21 t k (by omega)
    omega
  by_cases c22 : k < 4*t+23
  · have a1 := FD_a22 t k (by omega)
    omega
  have a1 := FD_a23 t k (by omega)
  omega

lemma FD_ends (t : ℕ) : FD_f t 1 < FD_f t (4*t+23) := by
  have a1 := FD_first t 1 rfl
  have a2 := FD_a23 t (4*t+23) rfl
  omega

lemma FD_surj (t : ℕ) (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 4*t+23) :
    ∃ k, 1 ≤ k ∧ k ≤ 4*t+23 ∧ FD_f t k = y := by
  by_cases d0 : y < 1
  · omega
  by_cases d1 : y < 2
  · refine ⟨4*t+19, by omega, by omega, ?_⟩
    have a1 := FD_a19 t (4*t+19) rfl
    omega
  by_cases d2 : y < 3
  · refine ⟨4*t+12, by omega, by omega, ?_⟩
    have a1 := FD_a12 t (4*t+12) rfl
    omega
  by_cases d3 : y < 4
  · refine ⟨4*t+21, by omega, by omega, ?_⟩
    have a1 := FD_a21 t (4*t+21) rfl
    omega
  by_cases d4 : y < 5
  · refine ⟨4*t+15, by omega, by omega, ?_⟩
    have a1 := FD_a15 t (4*t+15) rfl
    omega
  by_cases d5 : y < 6
  · refine ⟨4*t+10, by omega, by omega, ?_⟩
    have a1 := FD_a10 t (4*t+10) rfl
    omega
  by_cases d6 : y < 7
  · refine ⟨4*t+8, by omega, by omega, ?_⟩
    have a1 := FD_a8 t (4*t+8) rfl
    omega
  by_cases d7 : y < 8
  · refine ⟨4*t+6, by omega, by omega, ?_⟩
    have a1 := FD_a6 t (4*t+6) rfl
    omega
  by_cases d8 : y < 9
  · refine ⟨4*t+4, by omega, by omega, ?_⟩
    have a1 := FD_a4 t (4*t+4) rfl
    omega
  by_cases d9 : y < 10
  · refine ⟨4*t+2, by omega, by omega, ?_⟩
    have a1 := FD_a2 t (4*t+2) rfl
    omega
  by_cases d10 : y < 11
  · have hr : y % 4 = 2 := by omega
    by_cases hq : ((y-10)/4) < t
    · refine ⟨1 + 4*((y-10)/4) + 0, by omega, by omega, ?_⟩
      have a1 := FD_b0_0 t (1 + 4*((y-10)/4) + 0) (by omega) (by omega) (by omega)
      omega
    · refine ⟨4*t+1, by omega, by omega, ?_⟩
      have a1 := FD_a1 t (4*t+1) rfl
      omega
  by_cases d11 : y < 12
  · have hr : y % 4 = 3 := by omega
    by_cases hq : ((y-11)/4) < t
    · refine ⟨1 + 4*((y-11)/4) + 2, by omega, by omega, ?_⟩
      have a1 := FD_b0_2 t (1 + 4*((y-11)/4) + 2) (by omega) (by omega) (by omega)
      omega
    · refine ⟨4*t+3, by omega, by omega, ?_⟩
      have a1 := FD_a3 t (4*t+3) rfl
      omega
  by_cases d12 : y < 13
  · have hr : y % 4 = 0 := by omega
    by_cases hq : ((4*t+8-y)/4) < t
    · refine ⟨1 + 4*((4*t+8-y)/4) + 3, by omega, by omega, ?_⟩
      have a1 := FD_b0_3 t (1 + 4*((4*t+8-y)/4) + 3) (by omega) (by omega) (by omega)
      omega
    · refine ⟨4*t+5, by omega, by omega, ?_⟩
      have a1 := FD_a5 t (4*t+5) rfl
      omega
  by_cases d13 : y < 4*t+7
  · have hr : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · refine ⟨1 + 4*((4*t+8-y)/4) + 3, by omega, by omega, ?_⟩
      have a1 := FD_b0_3 t (1 + 4*((4*t+8-y)/4) + 3) (by omega) (by omega) (by omega)
      omega
    · refine ⟨1 + 4*((4*t+9-y)/4) + 1, by omega, by omega, ?_⟩
      have a1 := FD_b0_1 t (1 + 4*((4*t+9-y)/4) + 1) (by omega) (by omega) (by omega)
      omega
    · refine ⟨1 + 4*((y-10)/4) + 0, by omega, by omega, ?_⟩
      have a1 := FD_b0_0 t (1 + 4*((y-10)/4) + 0) (by omega) (by omega) (by omega)
      omega
    · refine ⟨1 + 4*((y-11)/4) + 2, by omega, by omega, ?_⟩
      have a1 := FD_b0_2 t (1 + 4*((y-11)/4) + 2) (by omega) (by omega) (by omega)
      omega
  by_cases d14 : y < 4*t+8
  · have hr : y % 4 = 3 := by omega
    refine ⟨1 + 4*((y-11)/4) + 2, by omega, by omega, ?_⟩
    have a1 := FD_b0_2 t (1 + 4*((y-11)/4) + 2) (by omega) (by omega) (by omega)
    omega
  by_cases d15 : y < 4*t+9
  · have hr : y % 4 = 0 := by omega
    refine ⟨1 + 4*((4*t+8-y)/4) + 3, by omega, by omega, ?_⟩
    have a1 := FD_b0_3 t (1 + 4*((4*t+8-y)/4) + 3) (by omega) (by omega) (by omega)
    omega
  by_cases d16 : y < 4*t+10
  · have hr : y % 4 = 1 := by omega
    refine ⟨1 + 4*((4*t+9-y)/4) + 1, by omega, by omega, ?_⟩
    have a1 := FD_b0_1 t (1 + 4*((4*t+9-y)/4) + 1) (by omega) (by omega) (by omega)
    omega
  by_cases d17 : y < 4*t+11
  · refine ⟨4*t+1, by omega, by omega, ?_⟩
    have a1 := FD_a1 t (4*t+1) rfl
    omega
  by_cases d18 : y < 4*t+12
  · refine ⟨4*t+3, by omega, by omega, ?_⟩
    have a1 := FD_a3 t (4*t+3) rfl
    omega
  by_cases d19 : y < 4*t+13
  · refine ⟨4*t+5, by omega, by omega, ?_⟩
    have a1 := FD_a5 t (4*t+5) rfl
    omega
  by_cases d20 : y < 4*t+14
  · refine ⟨4*t+7, by omega, by omega, ?_⟩
    have a1 := FD_a7 t (4*t+7) rfl
    omega
  by_cases d21 : y < 4*t+15
  · refine ⟨4*t+9, by omega, by omega, ?_⟩
    have a1 := FD_a9 t (4*t+9) rfl
    omega
  by_cases d22 : y < 4*t+16
  · refine ⟨4*t+16, by omega, by omega, ?_⟩
    have a1 := FD_a16 t (4*t+16) rfl
    omega
  by_cases d23 : y < 4*t+17
  · refine ⟨4*t+22, by omega, by omega, ?_⟩
    have a1 := FD_a22 t (4*t+22) rfl
    omega
  by_cases d24 : y < 4*t+18
  · refine ⟨4*t+11, by omega, by omega, ?_⟩
    have a1 := FD_a11 t (4*t+11) rfl
    omega
  by_cases d25 : y < 4*t+19
  · refine ⟨4*t+14, by omega, by omega, ?_⟩
    have a1 := FD_a14 t (4*t+14) rfl
    omega
  by_cases d26 : y < 4*t+20
  · refine ⟨4*t+20, by omega, by omega, ?_⟩
    have a1 := FD_a20 t (4*t+20) rfl
    omega
  by_cases d27 : y < 4*t+21
  · refine ⟨4*t+13, by omega, by omega, ?_⟩
    have a1 := FD_a13 t (4*t+13) rfl
    omega
  by_cases d28 : y < 4*t+22
  · refine ⟨4*t+18, by omega, by omega, ?_⟩
    have a1 := FD_a18 t (4*t+18) rfl
    omega
  by_cases d29 : y < 4*t+23
  · refine ⟨4*t+23, by omega, by omega, ?_⟩
    have a1 := FD_a23 t (4*t+23) rfl
    omega
  refine ⟨4*t+17, by omega, by omega, ?_⟩
  have a1 := FD_a17 t (4*t+17) rfl
  omega

def FD_g (t k : ℕ) : ℚ := (1:ℚ) / ((FD_f t k : ℚ) + (FD_f t (k+1) : ℚ))

lemma FD_p0 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (4*t+1), FD_g t k = ((t : ℕ) : ℚ) * ((1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ)) := by
  have r0_0 : ∀ j, j < t → FD_g t (1 + 4*j + 0) = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
    intro j hj
    unfold FD_g
    rw [← Nat.cast_add, FD_s0_0 t (1 + 4*j + 0) (by omega) (by omega) (by omega)]
  have r0_1 : ∀ j, j < t → FD_g t (1 + 4*j + 1) = (1:ℚ) / ((4*t+20 : ℕ) : ℚ) := by
    intro j hj
    unfold FD_g
    rw [← Nat.cast_add, FD_s0_1 t (1 + 4*j + 1) (by omega) (by omega) (by omega)]
  have r0_2 : ∀ j, j < t → FD_g t (1 + 4*j + 2) = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
    intro j hj
    unfold FD_g
    rw [← Nat.cast_add, FD_s0_2 t (1 + 4*j + 2) (by omega) (by omega) (by omega)]
  have r0_3 : ∀ j, j < t → FD_g t (1 + 4*j + 3) = (1:ℚ) / ((4*t+22 : ℕ) : ℚ) := by
    intro j hj
    unfold FD_g
    rw [← Nat.cast_add, FD_s0_3 t (1 + 4*j + 3) (by omega) (by omega) (by omega)]
  have hb := A322070.blocks (FD_g t) (1) 4 (t) ((1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ)) (by
    intro j hj
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, r0_0 j hj, r0_1 j hj, r0_2 j hj, r0_3 j hj]
    ring)
  rwa [show 1 + 4*(t) = 4*t+1 by omega] at hb

lemma FD_p1 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+1) (4*t+2), FD_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+1) (4*t+2) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s1 t (4*t+1) rfl]

lemma FD_p2 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+2) (4*t+3), FD_g t k = (1:ℚ) / ((4*t+20 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+2) (4*t+3) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s2 t (4*t+2) rfl]

lemma FD_p3 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+3) (4*t+4), FD_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+3) (4*t+4) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s3 t (4*t+3) rfl]

lemma FD_p4 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+4) (4*t+5), FD_g t k = (1:ℚ) / ((4*t+20 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+4) (4*t+5) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s4 t (4*t+4) rfl]

lemma FD_p5 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+5) (4*t+6), FD_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+5) (4*t+6) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s5 t (4*t+5) rfl]

lemma FD_p6 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+6) (4*t+7), FD_g t k = (1:ℚ) / ((4*t+20 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+6) (4*t+7) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s6 t (4*t+6) rfl]

lemma FD_p7 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+7) (4*t+8), FD_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+7) (4*t+8) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s7 t (4*t+7) rfl]

lemma FD_p8 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+8) (4*t+9), FD_g t k = (1:ℚ) / ((4*t+20 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+8) (4*t+9) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s8 t (4*t+8) rfl]

lemma FD_p9 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+9) (4*t+10), FD_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+9) (4*t+10) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s9 t (4*t+9) rfl]

lemma FD_p10 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+10) (4*t+11), FD_g t k = (1:ℚ) / ((4*t+22 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+10) (4*t+11) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s10 t (4*t+10) rfl]

lemma FD_p11 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+11) (4*t+12), FD_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+11) (4*t+12) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s11 t (4*t+11) rfl]

lemma FD_p12 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+12) (4*t+13), FD_g t k = (1:ℚ) / ((4*t+22 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+12) (4*t+13) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s12 t (4*t+12) rfl]

lemma FD_p13 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+13) (4*t+14), FD_g t k = (1:ℚ) / ((8*t+38 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+13) (4*t+14) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s13 t (4*t+13) rfl]

lemma FD_p14 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+14) (4*t+15), FD_g t k = (1:ℚ) / ((4*t+22 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+14) (4*t+15) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s14 t (4*t+14) rfl]

lemma FD_p15 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+15) (4*t+16), FD_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+15) (4*t+16) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s15 t (4*t+15) rfl]

lemma FD_p16 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+16) (4*t+17), FD_g t k = (1:ℚ) / ((8*t+38 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+16) (4*t+17) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s16 t (4*t+16) rfl]

lemma FD_p17 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+17) (4*t+18), FD_g t k = (1:ℚ) / ((8*t+44 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+17) (4*t+18) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s17 t (4*t+17) rfl]

lemma FD_p18 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+18) (4*t+19), FD_g t k = (1:ℚ) / ((4*t+22 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+18) (4*t+19) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s18 t (4*t+18) rfl]

lemma FD_p19 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+19) (4*t+20), FD_g t k = (1:ℚ) / ((4*t+20 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+19) (4*t+20) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s19 t (4*t+19) rfl]

lemma FD_p20 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+20) (4*t+21), FD_g t k = (1:ℚ) / ((4*t+22 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+20) (4*t+21) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s20 t (4*t+20) rfl]

lemma FD_p21 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+21) (4*t+22), FD_g t k = (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+21) (4*t+22) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s21 t (4*t+21) rfl]

lemma FD_p22 (t : ℕ) : ∑ k ∈ Finset.Ico (4*t+22) (4*t+23), FD_g t k = (1:ℚ) / ((8*t+38 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one (FD_g t) (4*t+22) (4*t+23) (by omega)]
  unfold FD_g
  rw [← Nat.cast_add, FD_s22 t (4*t+22) rfl]

lemma FD_d0 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (4*t+6), FD_g t k = ((t : ℕ) : ℚ) * ((1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ)) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  have c1 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+1) by omega) (show (4*t+1) ≤ (4*t+2) by omega)
  have c2 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+2) by omega) (show (4*t+2) ≤ (4*t+3) by omega)
  have c3 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+3) by omega) (show (4*t+3) ≤ (4*t+4) by omega)
  have c4 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+4) by omega) (show (4*t+4) ≤ (4*t+5) by omega)
  have c5 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+5) by omega) (show (4*t+5) ≤ (4*t+6) by omega)
  rw [← c5, ← c4, ← c3, ← c2, ← c1, FD_p0 t, FD_p1 t, FD_p2 t, FD_p3 t, FD_p4 t, FD_p5 t]

lemma FD_d6 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (4*t+12), FD_g t k = ((t : ℕ) : ℚ) * ((1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ)) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) := by
  have c6 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+6) by omega) (show (4*t+6) ≤ (4*t+7) by omega)
  have c7 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+7) by omega) (show (4*t+7) ≤ (4*t+8) by omega)
  have c8 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+8) by omega) (show (4*t+8) ≤ (4*t+9) by omega)
  have c9 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+9) by omega) (show (4*t+9) ≤ (4*t+10) by omega)
  have c10 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+10) by omega) (show (4*t+10) ≤ (4*t+11) by omega)
  have c11 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+11) by omega) (show (4*t+11) ≤ (4*t+12) by omega)
  rw [← c11, ← c10, ← c9, ← c8, ← c7, ← c6, FD_d0 t, FD_p6 t, FD_p7 t, FD_p8 t, FD_p9 t, FD_p10 t, FD_p11 t]

lemma FD_d12 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (4*t+18), FD_g t k = ((t : ℕ) : ℚ) * ((1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ)) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((8*t+44 : ℕ) : ℚ) := by
  have c12 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+12) by omega) (show (4*t+12) ≤ (4*t+13) by omega)
  have c13 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+13) by omega) (show (4*t+13) ≤ (4*t+14) by omega)
  have c14 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+14) by omega) (show (4*t+14) ≤ (4*t+15) by omega)
  have c15 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+15) by omega) (show (4*t+15) ≤ (4*t+16) by omega)
  have c16 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+16) by omega) (show (4*t+16) ≤ (4*t+17) by omega)
  have c17 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+17) by omega) (show (4*t+17) ≤ (4*t+18) by omega)
  rw [← c17, ← c16, ← c15, ← c14, ← c13, ← c12, FD_d6 t, FD_p12 t, FD_p13 t, FD_p14 t, FD_p15 t, FD_p16 t, FD_p17 t]

lemma FD_d18 (t : ℕ) : ∑ k ∈ Finset.Ico (1) (4*t+23), FD_g t k = ((t : ℕ) : ℚ) * ((1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ)) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((8*t+44 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) := by
  have c18 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+18) by omega) (show (4*t+18) ≤ (4*t+19) by omega)
  have c19 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+19) by omega) (show (4*t+19) ≤ (4*t+20) by omega)
  have c20 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+20) by omega) (show (4*t+20) ≤ (4*t+21) by omega)
  have c21 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+21) by omega) (show (4*t+21) ≤ (4*t+22) by omega)
  have c22 := Finset.sum_Ico_consecutive (FD_g t) (show (1) ≤ (4*t+22) by omega) (show (4*t+22) ≤ (4*t+23) by omega)
  rw [← c22, ← c21, ← c20, ← c19, ← c18, FD_d12 t, FD_p18 t, FD_p19 t, FD_p20 t, FD_p21 t, FD_p22 t]

lemma FD_id (t : ℕ) : ((t : ℕ) : ℚ) * ((1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ)) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) + (1:ℚ) / ((8*t+44 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ) + (1:ℚ) / ((4*t+20 : ℕ) : ℚ) + (1:ℚ) / ((4*t+22 : ℕ) : ℚ) + (1:ℚ) / ((4*t+19 : ℕ) : ℚ) + (1:ℚ) / ((8*t+38 : ℕ) : ℚ) = 1 := by
  push_cast
  have hd0 : ((4 : ℚ) * (t : ℚ) + 19) ≠ 0 := by positivity
  have hd1 : ((4 : ℚ) * (t : ℚ) + 20) ≠ 0 := by positivity
  have hd2 : ((4 : ℚ) * (t : ℚ) + 22) ≠ 0 := by positivity
  have hd3 : ((8 : ℚ) * (t : ℚ) + 38) ≠ 0 := by positivity
  have hd4 : ((8 : ℚ) * (t : ℚ) + 44) ≠ 0 := by positivity
  field_simp
  ring

lemma FD_sum (t : ℕ) : ∑ k ∈ Finset.Ico 1 (4*t+23), FD_g t k = 1 := by
  rw [FD_d18 t]
  exact FD_id t

theorem FD_main (t : ℕ) : A322070.Good (4*t+23) :=
  A322070.finish (4*t+23) (FD_f t) (FD_map t) (FD_surj t) (FD_ends t) (FD_sum t)

def S7_f (k : ℕ) : ℕ :=
    if k < 2 then 4 else
    if k < 3 then 5 else
    if k < 4 then 7 else
    if k < 5 then 2 else
    if k < 6 then 1 else
    if k < 7 then 3 else
    6

lemma S7_a0 (k : ℕ) (hk : k = 1) : S7_f k = 4 := by
  unfold S7_f
  rw [if_pos (show k < 2 by omega)]

lemma S7_a1 (k : ℕ) (hk : k = 2) : S7_f k = 5 := by
  unfold S7_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 3 by omega)]

lemma S7_a2 (k : ℕ) (hk : k = 3) : S7_f k = 7 := by
  unfold S7_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_pos (show k < 4 by omega)]

lemma S7_a3 (k : ℕ) (hk : k = 4) : S7_f k = 2 := by
  unfold S7_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_pos (show k < 5 by omega)]

lemma S7_a4 (k : ℕ) (hk : k = 5) : S7_f k = 1 := by
  unfold S7_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_pos (show k < 6 by omega)]

lemma S7_a5 (k : ℕ) (hk : k = 6) : S7_f k = 3 := by
  unfold S7_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 7 by omega)]

lemma S7_a6 (k : ℕ) (hk : k = 7) : S7_f k = 6 := by
  unfold S7_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega)]

lemma S7_s0 (k : ℕ) (hk : k = 1) : S7_f k + S7_f (k+1) = 9 := by
  have a1 := S7_a0 k hk
  have a2 := S7_a1 (k+1) (by omega)
  omega

lemma S7_s1 (k : ℕ) (hk : k = 2) : S7_f k + S7_f (k+1) = 12 := by
  have a1 := S7_a1 k hk
  have a2 := S7_a2 (k+1) (by omega)
  omega

lemma S7_s2 (k : ℕ) (hk : k = 3) : S7_f k + S7_f (k+1) = 9 := by
  have a1 := S7_a2 k hk
  have a2 := S7_a3 (k+1) (by omega)
  omega

lemma S7_s3 (k : ℕ) (hk : k = 4) : S7_f k + S7_f (k+1) = 3 := by
  have a1 := S7_a3 k hk
  have a2 := S7_a4 (k+1) (by omega)
  omega

lemma S7_s4 (k : ℕ) (hk : k = 5) : S7_f k + S7_f (k+1) = 4 := by
  have a1 := S7_a4 k hk
  have a2 := S7_a5 (k+1) (by omega)
  omega

lemma S7_s5 (k : ℕ) (hk : k = 6) : S7_f k + S7_f (k+1) = 9 := by
  have a1 := S7_a5 k hk
  have a2 := S7_a6 (k+1) (by omega)
  omega

lemma S7_map (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 7) :
    1 ≤ S7_f k ∧ S7_f k ≤ 7 := by
  by_cases c0 : k < 2
  · have a1 := S7_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S7_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S7_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S7_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S7_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S7_a5 k (by omega)
    omega
  have a1 := S7_a6 k (by omega)
  omega

lemma S7_first (k : ℕ) (hk : k = 1) : S7_f k = 4 := by
  by_cases c0 : k < 2
  · have a1 := S7_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S7_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S7_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S7_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S7_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S7_a5 k (by omega)
    omega
  have a1 := S7_a6 k (by omega)
  omega

lemma S7_ends : S7_f 1 < S7_f (7) := by
  have a1 := S7_first 1 rfl
  have a2 := S7_a6 (7) rfl
  omega

lemma S7_surj (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 7) :
    ∃ k, 1 ≤ k ∧ k ≤ 7 ∧ S7_f k = y := by
  by_cases d0 : y < 1
  · omega
  by_cases d1 : y < 2
  · refine ⟨5, by omega, by omega, ?_⟩
    have a1 := S7_a4 (5) rfl
    omega
  by_cases d2 : y < 3
  · refine ⟨4, by omega, by omega, ?_⟩
    have a1 := S7_a3 (4) rfl
    omega
  by_cases d3 : y < 4
  · refine ⟨6, by omega, by omega, ?_⟩
    have a1 := S7_a5 (6) rfl
    omega
  by_cases d4 : y < 5
  · refine ⟨1, by omega, by omega, ?_⟩
    have a1 := S7_a0 (1) rfl
    omega
  by_cases d5 : y < 6
  · refine ⟨2, by omega, by omega, ?_⟩
    have a1 := S7_a1 (2) rfl
    omega
  by_cases d6 : y < 7
  · refine ⟨7, by omega, by omega, ?_⟩
    have a1 := S7_a6 (7) rfl
    omega
  refine ⟨3, by omega, by omega, ?_⟩
  have a1 := S7_a2 (3) rfl
  omega

def S7_g (k : ℕ) : ℚ := (1:ℚ) / ((S7_f k : ℚ) + (S7_f (k+1) : ℚ))

lemma S7_p0 : ∑ k ∈ Finset.Ico (1) (2), S7_g k = (1:ℚ) / ((9 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S7_g (1) (2) (by omega)]
  unfold S7_g
  rw [← Nat.cast_add, S7_s0 (1) rfl]

lemma S7_p1 : ∑ k ∈ Finset.Ico (2) (3), S7_g k = (1:ℚ) / ((12 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S7_g (2) (3) (by omega)]
  unfold S7_g
  rw [← Nat.cast_add, S7_s1 (2) rfl]

lemma S7_p2 : ∑ k ∈ Finset.Ico (3) (4), S7_g k = (1:ℚ) / ((9 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S7_g (3) (4) (by omega)]
  unfold S7_g
  rw [← Nat.cast_add, S7_s2 (3) rfl]

lemma S7_p3 : ∑ k ∈ Finset.Ico (4) (5), S7_g k = (1:ℚ) / ((3 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S7_g (4) (5) (by omega)]
  unfold S7_g
  rw [← Nat.cast_add, S7_s3 (4) rfl]

lemma S7_p4 : ∑ k ∈ Finset.Ico (5) (6), S7_g k = (1:ℚ) / ((4 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S7_g (5) (6) (by omega)]
  unfold S7_g
  rw [← Nat.cast_add, S7_s4 (5) rfl]

lemma S7_p5 : ∑ k ∈ Finset.Ico (6) (7), S7_g k = (1:ℚ) / ((9 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S7_g (6) (7) (by omega)]
  unfold S7_g
  rw [← Nat.cast_add, S7_s5 (6) rfl]

lemma S7_d0 : ∑ k ∈ Finset.Ico (1) (7), S7_g k = (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((3 : ℕ) : ℚ) + (1:ℚ) / ((4 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) := by
  have c1 := Finset.sum_Ico_consecutive S7_g (show (1) ≤ (2) by omega) (show (2) ≤ (3) by omega)
  have c2 := Finset.sum_Ico_consecutive S7_g (show (1) ≤ (3) by omega) (show (3) ≤ (4) by omega)
  have c3 := Finset.sum_Ico_consecutive S7_g (show (1) ≤ (4) by omega) (show (4) ≤ (5) by omega)
  have c4 := Finset.sum_Ico_consecutive S7_g (show (1) ≤ (5) by omega) (show (5) ≤ (6) by omega)
  have c5 := Finset.sum_Ico_consecutive S7_g (show (1) ≤ (6) by omega) (show (6) ≤ (7) by omega)
  rw [← c5, ← c4, ← c3, ← c2, ← c1, S7_p0, S7_p1, S7_p2, S7_p3, S7_p4, S7_p5]

lemma S7_id : (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((3 : ℕ) : ℚ) + (1:ℚ) / ((4 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) = 1 := by
  push_cast
  norm_num

lemma S7_sum : ∑ k ∈ Finset.Ico 1 (7), S7_g k = 1 := by
  rw [S7_d0]
  exact S7_id

theorem S7_main : A322070.Good (7) :=
  A322070.finish (7) (S7_f) (S7_map) (S7_surj) (S7_ends) (S7_sum)

def S9_f (k : ℕ) : ℕ :=
    if k < 2 then 1 else
    if k < 3 then 2 else
    if k < 4 then 6 else
    if k < 5 then 4 else
    if k < 6 then 8 else
    if k < 7 then 7 else
    if k < 8 then 5 else
    if k < 9 then 3 else
    9

lemma S9_a0 (k : ℕ) (hk : k = 1) : S9_f k = 1 := by
  unfold S9_f
  rw [if_pos (show k < 2 by omega)]

lemma S9_a1 (k : ℕ) (hk : k = 2) : S9_f k = 2 := by
  unfold S9_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 3 by omega)]

lemma S9_a2 (k : ℕ) (hk : k = 3) : S9_f k = 6 := by
  unfold S9_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_pos (show k < 4 by omega)]

lemma S9_a3 (k : ℕ) (hk : k = 4) : S9_f k = 4 := by
  unfold S9_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_pos (show k < 5 by omega)]

lemma S9_a4 (k : ℕ) (hk : k = 5) : S9_f k = 8 := by
  unfold S9_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_pos (show k < 6 by omega)]

lemma S9_a5 (k : ℕ) (hk : k = 6) : S9_f k = 7 := by
  unfold S9_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 7 by omega)]

lemma S9_a6 (k : ℕ) (hk : k = 7) : S9_f k = 5 := by
  unfold S9_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_pos (show k < 8 by omega)]

lemma S9_a7 (k : ℕ) (hk : k = 8) : S9_f k = 3 := by
  unfold S9_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_pos (show k < 9 by omega)]

lemma S9_a8 (k : ℕ) (hk : k = 9) : S9_f k = 9 := by
  unfold S9_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]

lemma S9_s0 (k : ℕ) (hk : k = 1) : S9_f k + S9_f (k+1) = 3 := by
  have a1 := S9_a0 k hk
  have a2 := S9_a1 (k+1) (by omega)
  omega

lemma S9_s1 (k : ℕ) (hk : k = 2) : S9_f k + S9_f (k+1) = 8 := by
  have a1 := S9_a1 k hk
  have a2 := S9_a2 (k+1) (by omega)
  omega

lemma S9_s2 (k : ℕ) (hk : k = 3) : S9_f k + S9_f (k+1) = 10 := by
  have a1 := S9_a2 k hk
  have a2 := S9_a3 (k+1) (by omega)
  omega

lemma S9_s3 (k : ℕ) (hk : k = 4) : S9_f k + S9_f (k+1) = 12 := by
  have a1 := S9_a3 k hk
  have a2 := S9_a4 (k+1) (by omega)
  omega

lemma S9_s4 (k : ℕ) (hk : k = 5) : S9_f k + S9_f (k+1) = 15 := by
  have a1 := S9_a4 k hk
  have a2 := S9_a5 (k+1) (by omega)
  omega

lemma S9_s5 (k : ℕ) (hk : k = 6) : S9_f k + S9_f (k+1) = 12 := by
  have a1 := S9_a5 k hk
  have a2 := S9_a6 (k+1) (by omega)
  omega

lemma S9_s6 (k : ℕ) (hk : k = 7) : S9_f k + S9_f (k+1) = 8 := by
  have a1 := S9_a6 k hk
  have a2 := S9_a7 (k+1) (by omega)
  omega

lemma S9_s7 (k : ℕ) (hk : k = 8) : S9_f k + S9_f (k+1) = 12 := by
  have a1 := S9_a7 k hk
  have a2 := S9_a8 (k+1) (by omega)
  omega

lemma S9_map (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 9) :
    1 ≤ S9_f k ∧ S9_f k ≤ 9 := by
  by_cases c0 : k < 2
  · have a1 := S9_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S9_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S9_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S9_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S9_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S9_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S9_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S9_a7 k (by omega)
    omega
  have a1 := S9_a8 k (by omega)
  omega

lemma S9_first (k : ℕ) (hk : k = 1) : S9_f k = 1 := by
  by_cases c0 : k < 2
  · have a1 := S9_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S9_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S9_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S9_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S9_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S9_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S9_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S9_a7 k (by omega)
    omega
  have a1 := S9_a8 k (by omega)
  omega

lemma S9_ends : S9_f 1 < S9_f (9) := by
  have a1 := S9_first 1 rfl
  have a2 := S9_a8 (9) rfl
  omega

lemma S9_surj (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 9) :
    ∃ k, 1 ≤ k ∧ k ≤ 9 ∧ S9_f k = y := by
  by_cases d0 : y < 1
  · omega
  by_cases d1 : y < 2
  · refine ⟨1, by omega, by omega, ?_⟩
    have a1 := S9_a0 (1) rfl
    omega
  by_cases d2 : y < 3
  · refine ⟨2, by omega, by omega, ?_⟩
    have a1 := S9_a1 (2) rfl
    omega
  by_cases d3 : y < 4
  · refine ⟨8, by omega, by omega, ?_⟩
    have a1 := S9_a7 (8) rfl
    omega
  by_cases d4 : y < 5
  · refine ⟨4, by omega, by omega, ?_⟩
    have a1 := S9_a3 (4) rfl
    omega
  by_cases d5 : y < 6
  · refine ⟨7, by omega, by omega, ?_⟩
    have a1 := S9_a6 (7) rfl
    omega
  by_cases d6 : y < 7
  · refine ⟨3, by omega, by omega, ?_⟩
    have a1 := S9_a2 (3) rfl
    omega
  by_cases d7 : y < 8
  · refine ⟨6, by omega, by omega, ?_⟩
    have a1 := S9_a5 (6) rfl
    omega
  by_cases d8 : y < 9
  · refine ⟨5, by omega, by omega, ?_⟩
    have a1 := S9_a4 (5) rfl
    omega
  refine ⟨9, by omega, by omega, ?_⟩
  have a1 := S9_a8 (9) rfl
  omega

def S9_g (k : ℕ) : ℚ := (1:ℚ) / ((S9_f k : ℚ) + (S9_f (k+1) : ℚ))

lemma S9_p0 : ∑ k ∈ Finset.Ico (1) (2), S9_g k = (1:ℚ) / ((3 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S9_g (1) (2) (by omega)]
  unfold S9_g
  rw [← Nat.cast_add, S9_s0 (1) rfl]

lemma S9_p1 : ∑ k ∈ Finset.Ico (2) (3), S9_g k = (1:ℚ) / ((8 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S9_g (2) (3) (by omega)]
  unfold S9_g
  rw [← Nat.cast_add, S9_s1 (2) rfl]

lemma S9_p2 : ∑ k ∈ Finset.Ico (3) (4), S9_g k = (1:ℚ) / ((10 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S9_g (3) (4) (by omega)]
  unfold S9_g
  rw [← Nat.cast_add, S9_s2 (3) rfl]

lemma S9_p3 : ∑ k ∈ Finset.Ico (4) (5), S9_g k = (1:ℚ) / ((12 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S9_g (4) (5) (by omega)]
  unfold S9_g
  rw [← Nat.cast_add, S9_s3 (4) rfl]

lemma S9_p4 : ∑ k ∈ Finset.Ico (5) (6), S9_g k = (1:ℚ) / ((15 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S9_g (5) (6) (by omega)]
  unfold S9_g
  rw [← Nat.cast_add, S9_s4 (5) rfl]

lemma S9_p5 : ∑ k ∈ Finset.Ico (6) (7), S9_g k = (1:ℚ) / ((12 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S9_g (6) (7) (by omega)]
  unfold S9_g
  rw [← Nat.cast_add, S9_s5 (6) rfl]

lemma S9_p6 : ∑ k ∈ Finset.Ico (7) (8), S9_g k = (1:ℚ) / ((8 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S9_g (7) (8) (by omega)]
  unfold S9_g
  rw [← Nat.cast_add, S9_s6 (7) rfl]

lemma S9_p7 : ∑ k ∈ Finset.Ico (8) (9), S9_g k = (1:ℚ) / ((12 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S9_g (8) (9) (by omega)]
  unfold S9_g
  rw [← Nat.cast_add, S9_s7 (8) rfl]

lemma S9_d0 : ∑ k ∈ Finset.Ico (1) (7), S9_g k = (1:ℚ) / ((3 : ℕ) : ℚ) + (1:ℚ) / ((8 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) := by
  have c1 := Finset.sum_Ico_consecutive S9_g (show (1) ≤ (2) by omega) (show (2) ≤ (3) by omega)
  have c2 := Finset.sum_Ico_consecutive S9_g (show (1) ≤ (3) by omega) (show (3) ≤ (4) by omega)
  have c3 := Finset.sum_Ico_consecutive S9_g (show (1) ≤ (4) by omega) (show (4) ≤ (5) by omega)
  have c4 := Finset.sum_Ico_consecutive S9_g (show (1) ≤ (5) by omega) (show (5) ≤ (6) by omega)
  have c5 := Finset.sum_Ico_consecutive S9_g (show (1) ≤ (6) by omega) (show (6) ≤ (7) by omega)
  rw [← c5, ← c4, ← c3, ← c2, ← c1, S9_p0, S9_p1, S9_p2, S9_p3, S9_p4, S9_p5]

lemma S9_d6 : ∑ k ∈ Finset.Ico (1) (9), S9_g k = (1:ℚ) / ((3 : ℕ) : ℚ) + (1:ℚ) / ((8 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((8 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) := by
  have c6 := Finset.sum_Ico_consecutive S9_g (show (1) ≤ (7) by omega) (show (7) ≤ (8) by omega)
  have c7 := Finset.sum_Ico_consecutive S9_g (show (1) ≤ (8) by omega) (show (8) ≤ (9) by omega)
  rw [← c7, ← c6, S9_d0, S9_p6, S9_p7]

lemma S9_id : (1:ℚ) / ((3 : ℕ) : ℚ) + (1:ℚ) / ((8 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((8 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) = 1 := by
  push_cast
  norm_num

lemma S9_sum : ∑ k ∈ Finset.Ico 1 (9), S9_g k = 1 := by
  rw [S9_d6]
  exact S9_id

theorem S9_main : A322070.Good (9) :=
  A322070.finish (9) (S9_f) (S9_map) (S9_surj) (S9_ends) (S9_sum)

def S10_f (k : ℕ) : ℕ :=
    if k < 2 then 6 else
    if k < 3 then 10 else
    if k < 4 then 2 else
    if k < 5 then 3 else
    if k < 6 then 5 else
    if k < 7 then 7 else
    if k < 8 then 9 else
    if k < 9 then 1 else
    if k < 10 then 4 else
    8

lemma S10_a0 (k : ℕ) (hk : k = 1) : S10_f k = 6 := by
  unfold S10_f
  rw [if_pos (show k < 2 by omega)]

lemma S10_a1 (k : ℕ) (hk : k = 2) : S10_f k = 10 := by
  unfold S10_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 3 by omega)]

lemma S10_a2 (k : ℕ) (hk : k = 3) : S10_f k = 2 := by
  unfold S10_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_pos (show k < 4 by omega)]

lemma S10_a3 (k : ℕ) (hk : k = 4) : S10_f k = 3 := by
  unfold S10_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_pos (show k < 5 by omega)]

lemma S10_a4 (k : ℕ) (hk : k = 5) : S10_f k = 5 := by
  unfold S10_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_pos (show k < 6 by omega)]

lemma S10_a5 (k : ℕ) (hk : k = 6) : S10_f k = 7 := by
  unfold S10_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 7 by omega)]

lemma S10_a6 (k : ℕ) (hk : k = 7) : S10_f k = 9 := by
  unfold S10_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_pos (show k < 8 by omega)]

lemma S10_a7 (k : ℕ) (hk : k = 8) : S10_f k = 1 := by
  unfold S10_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_pos (show k < 9 by omega)]

lemma S10_a8 (k : ℕ) (hk : k = 9) : S10_f k = 4 := by
  unfold S10_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_pos (show k < 10 by omega)]

lemma S10_a9 (k : ℕ) (hk : k = 10) : S10_f k = 8 := by
  unfold S10_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega)]

lemma S10_s0 (k : ℕ) (hk : k = 1) : S10_f k + S10_f (k+1) = 16 := by
  have a1 := S10_a0 k hk
  have a2 := S10_a1 (k+1) (by omega)
  omega

lemma S10_s1 (k : ℕ) (hk : k = 2) : S10_f k + S10_f (k+1) = 12 := by
  have a1 := S10_a1 k hk
  have a2 := S10_a2 (k+1) (by omega)
  omega

lemma S10_s2 (k : ℕ) (hk : k = 3) : S10_f k + S10_f (k+1) = 5 := by
  have a1 := S10_a2 k hk
  have a2 := S10_a3 (k+1) (by omega)
  omega

lemma S10_s3 (k : ℕ) (hk : k = 4) : S10_f k + S10_f (k+1) = 8 := by
  have a1 := S10_a3 k hk
  have a2 := S10_a4 (k+1) (by omega)
  omega

lemma S10_s4 (k : ℕ) (hk : k = 5) : S10_f k + S10_f (k+1) = 12 := by
  have a1 := S10_a4 k hk
  have a2 := S10_a5 (k+1) (by omega)
  omega

lemma S10_s5 (k : ℕ) (hk : k = 6) : S10_f k + S10_f (k+1) = 16 := by
  have a1 := S10_a5 k hk
  have a2 := S10_a6 (k+1) (by omega)
  omega

lemma S10_s6 (k : ℕ) (hk : k = 7) : S10_f k + S10_f (k+1) = 10 := by
  have a1 := S10_a6 k hk
  have a2 := S10_a7 (k+1) (by omega)
  omega

lemma S10_s7 (k : ℕ) (hk : k = 8) : S10_f k + S10_f (k+1) = 5 := by
  have a1 := S10_a7 k hk
  have a2 := S10_a8 (k+1) (by omega)
  omega

lemma S10_s8 (k : ℕ) (hk : k = 9) : S10_f k + S10_f (k+1) = 12 := by
  have a1 := S10_a8 k hk
  have a2 := S10_a9 (k+1) (by omega)
  omega

lemma S10_map (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 10) :
    1 ≤ S10_f k ∧ S10_f k ≤ 10 := by
  by_cases c0 : k < 2
  · have a1 := S10_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S10_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S10_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S10_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S10_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S10_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S10_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S10_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S10_a8 k (by omega)
    omega
  have a1 := S10_a9 k (by omega)
  omega

lemma S10_first (k : ℕ) (hk : k = 1) : S10_f k = 6 := by
  by_cases c0 : k < 2
  · have a1 := S10_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S10_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S10_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S10_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S10_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S10_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S10_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S10_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S10_a8 k (by omega)
    omega
  have a1 := S10_a9 k (by omega)
  omega

lemma S10_ends : S10_f 1 < S10_f (10) := by
  have a1 := S10_first 1 rfl
  have a2 := S10_a9 (10) rfl
  omega

lemma S10_surj (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 10) :
    ∃ k, 1 ≤ k ∧ k ≤ 10 ∧ S10_f k = y := by
  by_cases d0 : y < 1
  · omega
  by_cases d1 : y < 2
  · refine ⟨8, by omega, by omega, ?_⟩
    have a1 := S10_a7 (8) rfl
    omega
  by_cases d2 : y < 3
  · refine ⟨3, by omega, by omega, ?_⟩
    have a1 := S10_a2 (3) rfl
    omega
  by_cases d3 : y < 4
  · refine ⟨4, by omega, by omega, ?_⟩
    have a1 := S10_a3 (4) rfl
    omega
  by_cases d4 : y < 5
  · refine ⟨9, by omega, by omega, ?_⟩
    have a1 := S10_a8 (9) rfl
    omega
  by_cases d5 : y < 6
  · refine ⟨5, by omega, by omega, ?_⟩
    have a1 := S10_a4 (5) rfl
    omega
  by_cases d6 : y < 7
  · refine ⟨1, by omega, by omega, ?_⟩
    have a1 := S10_a0 (1) rfl
    omega
  by_cases d7 : y < 8
  · refine ⟨6, by omega, by omega, ?_⟩
    have a1 := S10_a5 (6) rfl
    omega
  by_cases d8 : y < 9
  · refine ⟨10, by omega, by omega, ?_⟩
    have a1 := S10_a9 (10) rfl
    omega
  by_cases d9 : y < 10
  · refine ⟨7, by omega, by omega, ?_⟩
    have a1 := S10_a6 (7) rfl
    omega
  refine ⟨2, by omega, by omega, ?_⟩
  have a1 := S10_a1 (2) rfl
  omega

def S10_g (k : ℕ) : ℚ := (1:ℚ) / ((S10_f k : ℚ) + (S10_f (k+1) : ℚ))

lemma S10_p0 : ∑ k ∈ Finset.Ico (1) (2), S10_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S10_g (1) (2) (by omega)]
  unfold S10_g
  rw [← Nat.cast_add, S10_s0 (1) rfl]

lemma S10_p1 : ∑ k ∈ Finset.Ico (2) (3), S10_g k = (1:ℚ) / ((12 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S10_g (2) (3) (by omega)]
  unfold S10_g
  rw [← Nat.cast_add, S10_s1 (2) rfl]

lemma S10_p2 : ∑ k ∈ Finset.Ico (3) (4), S10_g k = (1:ℚ) / ((5 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S10_g (3) (4) (by omega)]
  unfold S10_g
  rw [← Nat.cast_add, S10_s2 (3) rfl]

lemma S10_p3 : ∑ k ∈ Finset.Ico (4) (5), S10_g k = (1:ℚ) / ((8 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S10_g (4) (5) (by omega)]
  unfold S10_g
  rw [← Nat.cast_add, S10_s3 (4) rfl]

lemma S10_p4 : ∑ k ∈ Finset.Ico (5) (6), S10_g k = (1:ℚ) / ((12 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S10_g (5) (6) (by omega)]
  unfold S10_g
  rw [← Nat.cast_add, S10_s4 (5) rfl]

lemma S10_p5 : ∑ k ∈ Finset.Ico (6) (7), S10_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S10_g (6) (7) (by omega)]
  unfold S10_g
  rw [← Nat.cast_add, S10_s5 (6) rfl]

lemma S10_p6 : ∑ k ∈ Finset.Ico (7) (8), S10_g k = (1:ℚ) / ((10 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S10_g (7) (8) (by omega)]
  unfold S10_g
  rw [← Nat.cast_add, S10_s6 (7) rfl]

lemma S10_p7 : ∑ k ∈ Finset.Ico (8) (9), S10_g k = (1:ℚ) / ((5 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S10_g (8) (9) (by omega)]
  unfold S10_g
  rw [← Nat.cast_add, S10_s7 (8) rfl]

lemma S10_p8 : ∑ k ∈ Finset.Ico (9) (10), S10_g k = (1:ℚ) / ((12 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S10_g (9) (10) (by omega)]
  unfold S10_g
  rw [← Nat.cast_add, S10_s8 (9) rfl]

lemma S10_d0 : ∑ k ∈ Finset.Ico (1) (7), S10_g k = (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((5 : ℕ) : ℚ) + (1:ℚ) / ((8 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) := by
  have c1 := Finset.sum_Ico_consecutive S10_g (show (1) ≤ (2) by omega) (show (2) ≤ (3) by omega)
  have c2 := Finset.sum_Ico_consecutive S10_g (show (1) ≤ (3) by omega) (show (3) ≤ (4) by omega)
  have c3 := Finset.sum_Ico_consecutive S10_g (show (1) ≤ (4) by omega) (show (4) ≤ (5) by omega)
  have c4 := Finset.sum_Ico_consecutive S10_g (show (1) ≤ (5) by omega) (show (5) ≤ (6) by omega)
  have c5 := Finset.sum_Ico_consecutive S10_g (show (1) ≤ (6) by omega) (show (6) ≤ (7) by omega)
  rw [← c5, ← c4, ← c3, ← c2, ← c1, S10_p0, S10_p1, S10_p2, S10_p3, S10_p4, S10_p5]

lemma S10_d6 : ∑ k ∈ Finset.Ico (1) (10), S10_g k = (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((5 : ℕ) : ℚ) + (1:ℚ) / ((8 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((5 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) := by
  have c6 := Finset.sum_Ico_consecutive S10_g (show (1) ≤ (7) by omega) (show (7) ≤ (8) by omega)
  have c7 := Finset.sum_Ico_consecutive S10_g (show (1) ≤ (8) by omega) (show (8) ≤ (9) by omega)
  have c8 := Finset.sum_Ico_consecutive S10_g (show (1) ≤ (9) by omega) (show (9) ≤ (10) by omega)
  rw [← c8, ← c7, ← c6, S10_d0, S10_p6, S10_p7, S10_p8]

lemma S10_id : (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((5 : ℕ) : ℚ) + (1:ℚ) / ((8 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((5 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) = 1 := by
  push_cast
  norm_num

lemma S10_sum : ∑ k ∈ Finset.Ico 1 (10), S10_g k = 1 := by
  rw [S10_d6]
  exact S10_id

theorem S10_main : A322070.Good (10) :=
  A322070.finish (10) (S10_f) (S10_map) (S10_surj) (S10_ends) (S10_sum)

def S11_f (k : ℕ) : ℕ :=
    if k < 2 then 10 else
    if k < 3 then 6 else
    if k < 4 then 2 else
    if k < 5 then 8 else
    if k < 6 then 4 else
    if k < 7 then 1 else
    if k < 8 then 9 else
    if k < 9 then 3 else
    if k < 10 then 7 else
    if k < 11 then 5 else
    11

lemma S11_a0 (k : ℕ) (hk : k = 1) : S11_f k = 10 := by
  unfold S11_f
  rw [if_pos (show k < 2 by omega)]

lemma S11_a1 (k : ℕ) (hk : k = 2) : S11_f k = 6 := by
  unfold S11_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 3 by omega)]

lemma S11_a2 (k : ℕ) (hk : k = 3) : S11_f k = 2 := by
  unfold S11_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_pos (show k < 4 by omega)]

lemma S11_a3 (k : ℕ) (hk : k = 4) : S11_f k = 8 := by
  unfold S11_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_pos (show k < 5 by omega)]

lemma S11_a4 (k : ℕ) (hk : k = 5) : S11_f k = 4 := by
  unfold S11_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_pos (show k < 6 by omega)]

lemma S11_a5 (k : ℕ) (hk : k = 6) : S11_f k = 1 := by
  unfold S11_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 7 by omega)]

lemma S11_a6 (k : ℕ) (hk : k = 7) : S11_f k = 9 := by
  unfold S11_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_pos (show k < 8 by omega)]

lemma S11_a7 (k : ℕ) (hk : k = 8) : S11_f k = 3 := by
  unfold S11_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_pos (show k < 9 by omega)]

lemma S11_a8 (k : ℕ) (hk : k = 9) : S11_f k = 7 := by
  unfold S11_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_pos (show k < 10 by omega)]

lemma S11_a9 (k : ℕ) (hk : k = 10) : S11_f k = 5 := by
  unfold S11_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_pos (show k < 11 by omega)]

lemma S11_a10 (k : ℕ) (hk : k = 11) : S11_f k = 11 := by
  unfold S11_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega)]

lemma S11_s0 (k : ℕ) (hk : k = 1) : S11_f k + S11_f (k+1) = 16 := by
  have a1 := S11_a0 k hk
  have a2 := S11_a1 (k+1) (by omega)
  omega

lemma S11_s1 (k : ℕ) (hk : k = 2) : S11_f k + S11_f (k+1) = 8 := by
  have a1 := S11_a1 k hk
  have a2 := S11_a2 (k+1) (by omega)
  omega

lemma S11_s2 (k : ℕ) (hk : k = 3) : S11_f k + S11_f (k+1) = 10 := by
  have a1 := S11_a2 k hk
  have a2 := S11_a3 (k+1) (by omega)
  omega

lemma S11_s3 (k : ℕ) (hk : k = 4) : S11_f k + S11_f (k+1) = 12 := by
  have a1 := S11_a3 k hk
  have a2 := S11_a4 (k+1) (by omega)
  omega

lemma S11_s4 (k : ℕ) (hk : k = 5) : S11_f k + S11_f (k+1) = 5 := by
  have a1 := S11_a4 k hk
  have a2 := S11_a5 (k+1) (by omega)
  omega

lemma S11_s5 (k : ℕ) (hk : k = 6) : S11_f k + S11_f (k+1) = 10 := by
  have a1 := S11_a5 k hk
  have a2 := S11_a6 (k+1) (by omega)
  omega

lemma S11_s6 (k : ℕ) (hk : k = 7) : S11_f k + S11_f (k+1) = 12 := by
  have a1 := S11_a6 k hk
  have a2 := S11_a7 (k+1) (by omega)
  omega

lemma S11_s7 (k : ℕ) (hk : k = 8) : S11_f k + S11_f (k+1) = 10 := by
  have a1 := S11_a7 k hk
  have a2 := S11_a8 (k+1) (by omega)
  omega

lemma S11_s8 (k : ℕ) (hk : k = 9) : S11_f k + S11_f (k+1) = 12 := by
  have a1 := S11_a8 k hk
  have a2 := S11_a9 (k+1) (by omega)
  omega

lemma S11_s9 (k : ℕ) (hk : k = 10) : S11_f k + S11_f (k+1) = 16 := by
  have a1 := S11_a9 k hk
  have a2 := S11_a10 (k+1) (by omega)
  omega

lemma S11_map (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 11) :
    1 ≤ S11_f k ∧ S11_f k ≤ 11 := by
  by_cases c0 : k < 2
  · have a1 := S11_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S11_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S11_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S11_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S11_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S11_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S11_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S11_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S11_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S11_a9 k (by omega)
    omega
  have a1 := S11_a10 k (by omega)
  omega

lemma S11_first (k : ℕ) (hk : k = 1) : S11_f k = 10 := by
  by_cases c0 : k < 2
  · have a1 := S11_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S11_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S11_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S11_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S11_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S11_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S11_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S11_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S11_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S11_a9 k (by omega)
    omega
  have a1 := S11_a10 k (by omega)
  omega

lemma S11_ends : S11_f 1 < S11_f (11) := by
  have a1 := S11_first 1 rfl
  have a2 := S11_a10 (11) rfl
  omega

lemma S11_surj (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 11) :
    ∃ k, 1 ≤ k ∧ k ≤ 11 ∧ S11_f k = y := by
  by_cases d0 : y < 1
  · omega
  by_cases d1 : y < 2
  · refine ⟨6, by omega, by omega, ?_⟩
    have a1 := S11_a5 (6) rfl
    omega
  by_cases d2 : y < 3
  · refine ⟨3, by omega, by omega, ?_⟩
    have a1 := S11_a2 (3) rfl
    omega
  by_cases d3 : y < 4
  · refine ⟨8, by omega, by omega, ?_⟩
    have a1 := S11_a7 (8) rfl
    omega
  by_cases d4 : y < 5
  · refine ⟨5, by omega, by omega, ?_⟩
    have a1 := S11_a4 (5) rfl
    omega
  by_cases d5 : y < 6
  · refine ⟨10, by omega, by omega, ?_⟩
    have a1 := S11_a9 (10) rfl
    omega
  by_cases d6 : y < 7
  · refine ⟨2, by omega, by omega, ?_⟩
    have a1 := S11_a1 (2) rfl
    omega
  by_cases d7 : y < 8
  · refine ⟨9, by omega, by omega, ?_⟩
    have a1 := S11_a8 (9) rfl
    omega
  by_cases d8 : y < 9
  · refine ⟨4, by omega, by omega, ?_⟩
    have a1 := S11_a3 (4) rfl
    omega
  by_cases d9 : y < 10
  · refine ⟨7, by omega, by omega, ?_⟩
    have a1 := S11_a6 (7) rfl
    omega
  by_cases d10 : y < 11
  · refine ⟨1, by omega, by omega, ?_⟩
    have a1 := S11_a0 (1) rfl
    omega
  refine ⟨11, by omega, by omega, ?_⟩
  have a1 := S11_a10 (11) rfl
  omega

def S11_g (k : ℕ) : ℚ := (1:ℚ) / ((S11_f k : ℚ) + (S11_f (k+1) : ℚ))

lemma S11_p0 : ∑ k ∈ Finset.Ico (1) (2), S11_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S11_g (1) (2) (by omega)]
  unfold S11_g
  rw [← Nat.cast_add, S11_s0 (1) rfl]

lemma S11_p1 : ∑ k ∈ Finset.Ico (2) (3), S11_g k = (1:ℚ) / ((8 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S11_g (2) (3) (by omega)]
  unfold S11_g
  rw [← Nat.cast_add, S11_s1 (2) rfl]

lemma S11_p2 : ∑ k ∈ Finset.Ico (3) (4), S11_g k = (1:ℚ) / ((10 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S11_g (3) (4) (by omega)]
  unfold S11_g
  rw [← Nat.cast_add, S11_s2 (3) rfl]

lemma S11_p3 : ∑ k ∈ Finset.Ico (4) (5), S11_g k = (1:ℚ) / ((12 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S11_g (4) (5) (by omega)]
  unfold S11_g
  rw [← Nat.cast_add, S11_s3 (4) rfl]

lemma S11_p4 : ∑ k ∈ Finset.Ico (5) (6), S11_g k = (1:ℚ) / ((5 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S11_g (5) (6) (by omega)]
  unfold S11_g
  rw [← Nat.cast_add, S11_s4 (5) rfl]

lemma S11_p5 : ∑ k ∈ Finset.Ico (6) (7), S11_g k = (1:ℚ) / ((10 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S11_g (6) (7) (by omega)]
  unfold S11_g
  rw [← Nat.cast_add, S11_s5 (6) rfl]

lemma S11_p6 : ∑ k ∈ Finset.Ico (7) (8), S11_g k = (1:ℚ) / ((12 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S11_g (7) (8) (by omega)]
  unfold S11_g
  rw [← Nat.cast_add, S11_s6 (7) rfl]

lemma S11_p7 : ∑ k ∈ Finset.Ico (8) (9), S11_g k = (1:ℚ) / ((10 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S11_g (8) (9) (by omega)]
  unfold S11_g
  rw [← Nat.cast_add, S11_s7 (8) rfl]

lemma S11_p8 : ∑ k ∈ Finset.Ico (9) (10), S11_g k = (1:ℚ) / ((12 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S11_g (9) (10) (by omega)]
  unfold S11_g
  rw [← Nat.cast_add, S11_s8 (9) rfl]

lemma S11_p9 : ∑ k ∈ Finset.Ico (10) (11), S11_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S11_g (10) (11) (by omega)]
  unfold S11_g
  rw [← Nat.cast_add, S11_s9 (10) rfl]

lemma S11_d0 : ∑ k ∈ Finset.Ico (1) (7), S11_g k = (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((8 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((5 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) := by
  have c1 := Finset.sum_Ico_consecutive S11_g (show (1) ≤ (2) by omega) (show (2) ≤ (3) by omega)
  have c2 := Finset.sum_Ico_consecutive S11_g (show (1) ≤ (3) by omega) (show (3) ≤ (4) by omega)
  have c3 := Finset.sum_Ico_consecutive S11_g (show (1) ≤ (4) by omega) (show (4) ≤ (5) by omega)
  have c4 := Finset.sum_Ico_consecutive S11_g (show (1) ≤ (5) by omega) (show (5) ≤ (6) by omega)
  have c5 := Finset.sum_Ico_consecutive S11_g (show (1) ≤ (6) by omega) (show (6) ≤ (7) by omega)
  rw [← c5, ← c4, ← c3, ← c2, ← c1, S11_p0, S11_p1, S11_p2, S11_p3, S11_p4, S11_p5]

lemma S11_d6 : ∑ k ∈ Finset.Ico (1) (11), S11_g k = (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((8 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((5 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) := by
  have c6 := Finset.sum_Ico_consecutive S11_g (show (1) ≤ (7) by omega) (show (7) ≤ (8) by omega)
  have c7 := Finset.sum_Ico_consecutive S11_g (show (1) ≤ (8) by omega) (show (8) ≤ (9) by omega)
  have c8 := Finset.sum_Ico_consecutive S11_g (show (1) ≤ (9) by omega) (show (9) ≤ (10) by omega)
  have c9 := Finset.sum_Ico_consecutive S11_g (show (1) ≤ (10) by omega) (show (10) ≤ (11) by omega)
  rw [← c9, ← c8, ← c7, ← c6, S11_d0, S11_p6, S11_p7, S11_p8, S11_p9]

lemma S11_id : (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((8 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((5 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) = 1 := by
  push_cast
  norm_num

lemma S11_sum : ∑ k ∈ Finset.Ico 1 (11), S11_g k = 1 := by
  rw [S11_d6]
  exact S11_id

theorem S11_main : A322070.Good (11) :=
  A322070.finish (11) (S11_f) (S11_map) (S11_surj) (S11_ends) (S11_sum)

def S13_f (k : ℕ) : ℕ :=
    if k < 2 then 6 else
    if k < 3 then 8 else
    if k < 4 then 12 else
    if k < 5 then 2 else
    if k < 6 then 5 else
    if k < 7 then 11 else
    if k < 8 then 9 else
    if k < 9 then 1 else
    if k < 10 then 7 else
    if k < 11 then 13 else
    if k < 12 then 3 else
    if k < 13 then 4 else
    10

lemma S13_a0 (k : ℕ) (hk : k = 1) : S13_f k = 6 := by
  unfold S13_f
  rw [if_pos (show k < 2 by omega)]

lemma S13_a1 (k : ℕ) (hk : k = 2) : S13_f k = 8 := by
  unfold S13_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 3 by omega)]

lemma S13_a2 (k : ℕ) (hk : k = 3) : S13_f k = 12 := by
  unfold S13_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_pos (show k < 4 by omega)]

lemma S13_a3 (k : ℕ) (hk : k = 4) : S13_f k = 2 := by
  unfold S13_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_pos (show k < 5 by omega)]

lemma S13_a4 (k : ℕ) (hk : k = 5) : S13_f k = 5 := by
  unfold S13_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_pos (show k < 6 by omega)]

lemma S13_a5 (k : ℕ) (hk : k = 6) : S13_f k = 11 := by
  unfold S13_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 7 by omega)]

lemma S13_a6 (k : ℕ) (hk : k = 7) : S13_f k = 9 := by
  unfold S13_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_pos (show k < 8 by omega)]

lemma S13_a7 (k : ℕ) (hk : k = 8) : S13_f k = 1 := by
  unfold S13_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_pos (show k < 9 by omega)]

lemma S13_a8 (k : ℕ) (hk : k = 9) : S13_f k = 7 := by
  unfold S13_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_pos (show k < 10 by omega)]

lemma S13_a9 (k : ℕ) (hk : k = 10) : S13_f k = 13 := by
  unfold S13_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_pos (show k < 11 by omega)]

lemma S13_a10 (k : ℕ) (hk : k = 11) : S13_f k = 3 := by
  unfold S13_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_pos (show k < 12 by omega)]

lemma S13_a11 (k : ℕ) (hk : k = 12) : S13_f k = 4 := by
  unfold S13_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_pos (show k < 13 by omega)]

lemma S13_a12 (k : ℕ) (hk : k = 13) : S13_f k = 10 := by
  unfold S13_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]

lemma S13_s0 (k : ℕ) (hk : k = 1) : S13_f k + S13_f (k+1) = 14 := by
  have a1 := S13_a0 k hk
  have a2 := S13_a1 (k+1) (by omega)
  omega

lemma S13_s1 (k : ℕ) (hk : k = 2) : S13_f k + S13_f (k+1) = 20 := by
  have a1 := S13_a1 k hk
  have a2 := S13_a2 (k+1) (by omega)
  omega

lemma S13_s2 (k : ℕ) (hk : k = 3) : S13_f k + S13_f (k+1) = 14 := by
  have a1 := S13_a2 k hk
  have a2 := S13_a3 (k+1) (by omega)
  omega

lemma S13_s3 (k : ℕ) (hk : k = 4) : S13_f k + S13_f (k+1) = 7 := by
  have a1 := S13_a3 k hk
  have a2 := S13_a4 (k+1) (by omega)
  omega

lemma S13_s4 (k : ℕ) (hk : k = 5) : S13_f k + S13_f (k+1) = 16 := by
  have a1 := S13_a4 k hk
  have a2 := S13_a5 (k+1) (by omega)
  omega

lemma S13_s5 (k : ℕ) (hk : k = 6) : S13_f k + S13_f (k+1) = 20 := by
  have a1 := S13_a5 k hk
  have a2 := S13_a6 (k+1) (by omega)
  omega

lemma S13_s6 (k : ℕ) (hk : k = 7) : S13_f k + S13_f (k+1) = 10 := by
  have a1 := S13_a6 k hk
  have a2 := S13_a7 (k+1) (by omega)
  omega

lemma S13_s7 (k : ℕ) (hk : k = 8) : S13_f k + S13_f (k+1) = 8 := by
  have a1 := S13_a7 k hk
  have a2 := S13_a8 (k+1) (by omega)
  omega

lemma S13_s8 (k : ℕ) (hk : k = 9) : S13_f k + S13_f (k+1) = 20 := by
  have a1 := S13_a8 k hk
  have a2 := S13_a9 (k+1) (by omega)
  omega

lemma S13_s9 (k : ℕ) (hk : k = 10) : S13_f k + S13_f (k+1) = 16 := by
  have a1 := S13_a9 k hk
  have a2 := S13_a10 (k+1) (by omega)
  omega

lemma S13_s10 (k : ℕ) (hk : k = 11) : S13_f k + S13_f (k+1) = 7 := by
  have a1 := S13_a10 k hk
  have a2 := S13_a11 (k+1) (by omega)
  omega

lemma S13_s11 (k : ℕ) (hk : k = 12) : S13_f k + S13_f (k+1) = 14 := by
  have a1 := S13_a11 k hk
  have a2 := S13_a12 (k+1) (by omega)
  omega

lemma S13_map (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 13) :
    1 ≤ S13_f k ∧ S13_f k ≤ 13 := by
  by_cases c0 : k < 2
  · have a1 := S13_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S13_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S13_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S13_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S13_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S13_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S13_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S13_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S13_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S13_a9 k (by omega)
    omega
  by_cases c10 : k < 12
  · have a1 := S13_a10 k (by omega)
    omega
  by_cases c11 : k < 13
  · have a1 := S13_a11 k (by omega)
    omega
  have a1 := S13_a12 k (by omega)
  omega

lemma S13_first (k : ℕ) (hk : k = 1) : S13_f k = 6 := by
  by_cases c0 : k < 2
  · have a1 := S13_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S13_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S13_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S13_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S13_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S13_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S13_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S13_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S13_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S13_a9 k (by omega)
    omega
  by_cases c10 : k < 12
  · have a1 := S13_a10 k (by omega)
    omega
  by_cases c11 : k < 13
  · have a1 := S13_a11 k (by omega)
    omega
  have a1 := S13_a12 k (by omega)
  omega

lemma S13_ends : S13_f 1 < S13_f (13) := by
  have a1 := S13_first 1 rfl
  have a2 := S13_a12 (13) rfl
  omega

lemma S13_surj (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 13) :
    ∃ k, 1 ≤ k ∧ k ≤ 13 ∧ S13_f k = y := by
  by_cases d0 : y < 1
  · omega
  by_cases d1 : y < 2
  · refine ⟨8, by omega, by omega, ?_⟩
    have a1 := S13_a7 (8) rfl
    omega
  by_cases d2 : y < 3
  · refine ⟨4, by omega, by omega, ?_⟩
    have a1 := S13_a3 (4) rfl
    omega
  by_cases d3 : y < 4
  · refine ⟨11, by omega, by omega, ?_⟩
    have a1 := S13_a10 (11) rfl
    omega
  by_cases d4 : y < 5
  · refine ⟨12, by omega, by omega, ?_⟩
    have a1 := S13_a11 (12) rfl
    omega
  by_cases d5 : y < 6
  · refine ⟨5, by omega, by omega, ?_⟩
    have a1 := S13_a4 (5) rfl
    omega
  by_cases d6 : y < 7
  · refine ⟨1, by omega, by omega, ?_⟩
    have a1 := S13_a0 (1) rfl
    omega
  by_cases d7 : y < 8
  · refine ⟨9, by omega, by omega, ?_⟩
    have a1 := S13_a8 (9) rfl
    omega
  by_cases d8 : y < 9
  · refine ⟨2, by omega, by omega, ?_⟩
    have a1 := S13_a1 (2) rfl
    omega
  by_cases d9 : y < 10
  · refine ⟨7, by omega, by omega, ?_⟩
    have a1 := S13_a6 (7) rfl
    omega
  by_cases d10 : y < 11
  · refine ⟨13, by omega, by omega, ?_⟩
    have a1 := S13_a12 (13) rfl
    omega
  by_cases d11 : y < 12
  · refine ⟨6, by omega, by omega, ?_⟩
    have a1 := S13_a5 (6) rfl
    omega
  by_cases d12 : y < 13
  · refine ⟨3, by omega, by omega, ?_⟩
    have a1 := S13_a2 (3) rfl
    omega
  refine ⟨10, by omega, by omega, ?_⟩
  have a1 := S13_a9 (10) rfl
  omega

def S13_g (k : ℕ) : ℚ := (1:ℚ) / ((S13_f k : ℚ) + (S13_f (k+1) : ℚ))

lemma S13_p0 : ∑ k ∈ Finset.Ico (1) (2), S13_g k = (1:ℚ) / ((14 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S13_g (1) (2) (by omega)]
  unfold S13_g
  rw [← Nat.cast_add, S13_s0 (1) rfl]

lemma S13_p1 : ∑ k ∈ Finset.Ico (2) (3), S13_g k = (1:ℚ) / ((20 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S13_g (2) (3) (by omega)]
  unfold S13_g
  rw [← Nat.cast_add, S13_s1 (2) rfl]

lemma S13_p2 : ∑ k ∈ Finset.Ico (3) (4), S13_g k = (1:ℚ) / ((14 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S13_g (3) (4) (by omega)]
  unfold S13_g
  rw [← Nat.cast_add, S13_s2 (3) rfl]

lemma S13_p3 : ∑ k ∈ Finset.Ico (4) (5), S13_g k = (1:ℚ) / ((7 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S13_g (4) (5) (by omega)]
  unfold S13_g
  rw [← Nat.cast_add, S13_s3 (4) rfl]

lemma S13_p4 : ∑ k ∈ Finset.Ico (5) (6), S13_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S13_g (5) (6) (by omega)]
  unfold S13_g
  rw [← Nat.cast_add, S13_s4 (5) rfl]

lemma S13_p5 : ∑ k ∈ Finset.Ico (6) (7), S13_g k = (1:ℚ) / ((20 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S13_g (6) (7) (by omega)]
  unfold S13_g
  rw [← Nat.cast_add, S13_s5 (6) rfl]

lemma S13_p6 : ∑ k ∈ Finset.Ico (7) (8), S13_g k = (1:ℚ) / ((10 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S13_g (7) (8) (by omega)]
  unfold S13_g
  rw [← Nat.cast_add, S13_s6 (7) rfl]

lemma S13_p7 : ∑ k ∈ Finset.Ico (8) (9), S13_g k = (1:ℚ) / ((8 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S13_g (8) (9) (by omega)]
  unfold S13_g
  rw [← Nat.cast_add, S13_s7 (8) rfl]

lemma S13_p8 : ∑ k ∈ Finset.Ico (9) (10), S13_g k = (1:ℚ) / ((20 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S13_g (9) (10) (by omega)]
  unfold S13_g
  rw [← Nat.cast_add, S13_s8 (9) rfl]

lemma S13_p9 : ∑ k ∈ Finset.Ico (10) (11), S13_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S13_g (10) (11) (by omega)]
  unfold S13_g
  rw [← Nat.cast_add, S13_s9 (10) rfl]

lemma S13_p10 : ∑ k ∈ Finset.Ico (11) (12), S13_g k = (1:ℚ) / ((7 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S13_g (11) (12) (by omega)]
  unfold S13_g
  rw [← Nat.cast_add, S13_s10 (11) rfl]

lemma S13_p11 : ∑ k ∈ Finset.Ico (12) (13), S13_g k = (1:ℚ) / ((14 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S13_g (12) (13) (by omega)]
  unfold S13_g
  rw [← Nat.cast_add, S13_s11 (12) rfl]

lemma S13_d0 : ∑ k ∈ Finset.Ico (1) (7), S13_g k = (1:ℚ) / ((14 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((14 : ℕ) : ℚ) + (1:ℚ) / ((7 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) := by
  have c1 := Finset.sum_Ico_consecutive S13_g (show (1) ≤ (2) by omega) (show (2) ≤ (3) by omega)
  have c2 := Finset.sum_Ico_consecutive S13_g (show (1) ≤ (3) by omega) (show (3) ≤ (4) by omega)
  have c3 := Finset.sum_Ico_consecutive S13_g (show (1) ≤ (4) by omega) (show (4) ≤ (5) by omega)
  have c4 := Finset.sum_Ico_consecutive S13_g (show (1) ≤ (5) by omega) (show (5) ≤ (6) by omega)
  have c5 := Finset.sum_Ico_consecutive S13_g (show (1) ≤ (6) by omega) (show (6) ≤ (7) by omega)
  rw [← c5, ← c4, ← c3, ← c2, ← c1, S13_p0, S13_p1, S13_p2, S13_p3, S13_p4, S13_p5]

lemma S13_d6 : ∑ k ∈ Finset.Ico (1) (13), S13_g k = (1:ℚ) / ((14 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((14 : ℕ) : ℚ) + (1:ℚ) / ((7 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((8 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((7 : ℕ) : ℚ) + (1:ℚ) / ((14 : ℕ) : ℚ) := by
  have c6 := Finset.sum_Ico_consecutive S13_g (show (1) ≤ (7) by omega) (show (7) ≤ (8) by omega)
  have c7 := Finset.sum_Ico_consecutive S13_g (show (1) ≤ (8) by omega) (show (8) ≤ (9) by omega)
  have c8 := Finset.sum_Ico_consecutive S13_g (show (1) ≤ (9) by omega) (show (9) ≤ (10) by omega)
  have c9 := Finset.sum_Ico_consecutive S13_g (show (1) ≤ (10) by omega) (show (10) ≤ (11) by omega)
  have c10 := Finset.sum_Ico_consecutive S13_g (show (1) ≤ (11) by omega) (show (11) ≤ (12) by omega)
  have c11 := Finset.sum_Ico_consecutive S13_g (show (1) ≤ (12) by omega) (show (12) ≤ (13) by omega)
  rw [← c11, ← c10, ← c9, ← c8, ← c7, ← c6, S13_d0, S13_p6, S13_p7, S13_p8, S13_p9, S13_p10, S13_p11]

lemma S13_id : (1:ℚ) / ((14 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((14 : ℕ) : ℚ) + (1:ℚ) / ((7 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((8 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((7 : ℕ) : ℚ) + (1:ℚ) / ((14 : ℕ) : ℚ) = 1 := by
  push_cast
  norm_num

lemma S13_sum : ∑ k ∈ Finset.Ico 1 (13), S13_g k = 1 := by
  rw [S13_d6]
  exact S13_id

theorem S13_main : A322070.Good (13) :=
  A322070.finish (13) (S13_f) (S13_map) (S13_surj) (S13_ends) (S13_sum)

def S14_f (k : ℕ) : ℕ :=
    if k < 2 then 8 else
    if k < 3 then 10 else
    if k < 4 then 14 else
    if k < 5 then 2 else
    if k < 6 then 7 else
    if k < 7 then 1 else
    if k < 8 then 11 else
    if k < 9 then 13 else
    if k < 10 then 5 else
    if k < 11 then 4 else
    if k < 12 then 12 else
    if k < 13 then 6 else
    if k < 14 then 3 else
    9

lemma S14_a0 (k : ℕ) (hk : k = 1) : S14_f k = 8 := by
  unfold S14_f
  rw [if_pos (show k < 2 by omega)]

lemma S14_a1 (k : ℕ) (hk : k = 2) : S14_f k = 10 := by
  unfold S14_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 3 by omega)]

lemma S14_a2 (k : ℕ) (hk : k = 3) : S14_f k = 14 := by
  unfold S14_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_pos (show k < 4 by omega)]

lemma S14_a3 (k : ℕ) (hk : k = 4) : S14_f k = 2 := by
  unfold S14_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_pos (show k < 5 by omega)]

lemma S14_a4 (k : ℕ) (hk : k = 5) : S14_f k = 7 := by
  unfold S14_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_pos (show k < 6 by omega)]

lemma S14_a5 (k : ℕ) (hk : k = 6) : S14_f k = 1 := by
  unfold S14_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 7 by omega)]

lemma S14_a6 (k : ℕ) (hk : k = 7) : S14_f k = 11 := by
  unfold S14_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_pos (show k < 8 by omega)]

lemma S14_a7 (k : ℕ) (hk : k = 8) : S14_f k = 13 := by
  unfold S14_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_pos (show k < 9 by omega)]

lemma S14_a8 (k : ℕ) (hk : k = 9) : S14_f k = 5 := by
  unfold S14_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_pos (show k < 10 by omega)]

lemma S14_a9 (k : ℕ) (hk : k = 10) : S14_f k = 4 := by
  unfold S14_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_pos (show k < 11 by omega)]

lemma S14_a10 (k : ℕ) (hk : k = 11) : S14_f k = 12 := by
  unfold S14_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_pos (show k < 12 by omega)]

lemma S14_a11 (k : ℕ) (hk : k = 12) : S14_f k = 6 := by
  unfold S14_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_pos (show k < 13 by omega)]

lemma S14_a12 (k : ℕ) (hk : k = 13) : S14_f k = 3 := by
  unfold S14_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_pos (show k < 14 by omega)]

lemma S14_a13 (k : ℕ) (hk : k = 14) : S14_f k = 9 := by
  unfold S14_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega)]

lemma S14_s0 (k : ℕ) (hk : k = 1) : S14_f k + S14_f (k+1) = 18 := by
  have a1 := S14_a0 k hk
  have a2 := S14_a1 (k+1) (by omega)
  omega

lemma S14_s1 (k : ℕ) (hk : k = 2) : S14_f k + S14_f (k+1) = 24 := by
  have a1 := S14_a1 k hk
  have a2 := S14_a2 (k+1) (by omega)
  omega

lemma S14_s2 (k : ℕ) (hk : k = 3) : S14_f k + S14_f (k+1) = 16 := by
  have a1 := S14_a2 k hk
  have a2 := S14_a3 (k+1) (by omega)
  omega

lemma S14_s3 (k : ℕ) (hk : k = 4) : S14_f k + S14_f (k+1) = 9 := by
  have a1 := S14_a3 k hk
  have a2 := S14_a4 (k+1) (by omega)
  omega

lemma S14_s4 (k : ℕ) (hk : k = 5) : S14_f k + S14_f (k+1) = 8 := by
  have a1 := S14_a4 k hk
  have a2 := S14_a5 (k+1) (by omega)
  omega

lemma S14_s5 (k : ℕ) (hk : k = 6) : S14_f k + S14_f (k+1) = 12 := by
  have a1 := S14_a5 k hk
  have a2 := S14_a6 (k+1) (by omega)
  omega

lemma S14_s6 (k : ℕ) (hk : k = 7) : S14_f k + S14_f (k+1) = 24 := by
  have a1 := S14_a6 k hk
  have a2 := S14_a7 (k+1) (by omega)
  omega

lemma S14_s7 (k : ℕ) (hk : k = 8) : S14_f k + S14_f (k+1) = 18 := by
  have a1 := S14_a7 k hk
  have a2 := S14_a8 (k+1) (by omega)
  omega

lemma S14_s8 (k : ℕ) (hk : k = 9) : S14_f k + S14_f (k+1) = 9 := by
  have a1 := S14_a8 k hk
  have a2 := S14_a9 (k+1) (by omega)
  omega

lemma S14_s9 (k : ℕ) (hk : k = 10) : S14_f k + S14_f (k+1) = 16 := by
  have a1 := S14_a9 k hk
  have a2 := S14_a10 (k+1) (by omega)
  omega

lemma S14_s10 (k : ℕ) (hk : k = 11) : S14_f k + S14_f (k+1) = 18 := by
  have a1 := S14_a10 k hk
  have a2 := S14_a11 (k+1) (by omega)
  omega

lemma S14_s11 (k : ℕ) (hk : k = 12) : S14_f k + S14_f (k+1) = 9 := by
  have a1 := S14_a11 k hk
  have a2 := S14_a12 (k+1) (by omega)
  omega

lemma S14_s12 (k : ℕ) (hk : k = 13) : S14_f k + S14_f (k+1) = 12 := by
  have a1 := S14_a12 k hk
  have a2 := S14_a13 (k+1) (by omega)
  omega

lemma S14_map (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 14) :
    1 ≤ S14_f k ∧ S14_f k ≤ 14 := by
  by_cases c0 : k < 2
  · have a1 := S14_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S14_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S14_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S14_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S14_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S14_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S14_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S14_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S14_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S14_a9 k (by omega)
    omega
  by_cases c10 : k < 12
  · have a1 := S14_a10 k (by omega)
    omega
  by_cases c11 : k < 13
  · have a1 := S14_a11 k (by omega)
    omega
  by_cases c12 : k < 14
  · have a1 := S14_a12 k (by omega)
    omega
  have a1 := S14_a13 k (by omega)
  omega

lemma S14_first (k : ℕ) (hk : k = 1) : S14_f k = 8 := by
  by_cases c0 : k < 2
  · have a1 := S14_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S14_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S14_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S14_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S14_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S14_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S14_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S14_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S14_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S14_a9 k (by omega)
    omega
  by_cases c10 : k < 12
  · have a1 := S14_a10 k (by omega)
    omega
  by_cases c11 : k < 13
  · have a1 := S14_a11 k (by omega)
    omega
  by_cases c12 : k < 14
  · have a1 := S14_a12 k (by omega)
    omega
  have a1 := S14_a13 k (by omega)
  omega

lemma S14_ends : S14_f 1 < S14_f (14) := by
  have a1 := S14_first 1 rfl
  have a2 := S14_a13 (14) rfl
  omega

lemma S14_surj (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 14) :
    ∃ k, 1 ≤ k ∧ k ≤ 14 ∧ S14_f k = y := by
  by_cases d0 : y < 1
  · omega
  by_cases d1 : y < 2
  · refine ⟨6, by omega, by omega, ?_⟩
    have a1 := S14_a5 (6) rfl
    omega
  by_cases d2 : y < 3
  · refine ⟨4, by omega, by omega, ?_⟩
    have a1 := S14_a3 (4) rfl
    omega
  by_cases d3 : y < 4
  · refine ⟨13, by omega, by omega, ?_⟩
    have a1 := S14_a12 (13) rfl
    omega
  by_cases d4 : y < 5
  · refine ⟨10, by omega, by omega, ?_⟩
    have a1 := S14_a9 (10) rfl
    omega
  by_cases d5 : y < 6
  · refine ⟨9, by omega, by omega, ?_⟩
    have a1 := S14_a8 (9) rfl
    omega
  by_cases d6 : y < 7
  · refine ⟨12, by omega, by omega, ?_⟩
    have a1 := S14_a11 (12) rfl
    omega
  by_cases d7 : y < 8
  · refine ⟨5, by omega, by omega, ?_⟩
    have a1 := S14_a4 (5) rfl
    omega
  by_cases d8 : y < 9
  · refine ⟨1, by omega, by omega, ?_⟩
    have a1 := S14_a0 (1) rfl
    omega
  by_cases d9 : y < 10
  · refine ⟨14, by omega, by omega, ?_⟩
    have a1 := S14_a13 (14) rfl
    omega
  by_cases d10 : y < 11
  · refine ⟨2, by omega, by omega, ?_⟩
    have a1 := S14_a1 (2) rfl
    omega
  by_cases d11 : y < 12
  · refine ⟨7, by omega, by omega, ?_⟩
    have a1 := S14_a6 (7) rfl
    omega
  by_cases d12 : y < 13
  · refine ⟨11, by omega, by omega, ?_⟩
    have a1 := S14_a10 (11) rfl
    omega
  by_cases d13 : y < 14
  · refine ⟨8, by omega, by omega, ?_⟩
    have a1 := S14_a7 (8) rfl
    omega
  refine ⟨3, by omega, by omega, ?_⟩
  have a1 := S14_a2 (3) rfl
  omega

def S14_g (k : ℕ) : ℚ := (1:ℚ) / ((S14_f k : ℚ) + (S14_f (k+1) : ℚ))

lemma S14_p0 : ∑ k ∈ Finset.Ico (1) (2), S14_g k = (1:ℚ) / ((18 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S14_g (1) (2) (by omega)]
  unfold S14_g
  rw [← Nat.cast_add, S14_s0 (1) rfl]

lemma S14_p1 : ∑ k ∈ Finset.Ico (2) (3), S14_g k = (1:ℚ) / ((24 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S14_g (2) (3) (by omega)]
  unfold S14_g
  rw [← Nat.cast_add, S14_s1 (2) rfl]

lemma S14_p2 : ∑ k ∈ Finset.Ico (3) (4), S14_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S14_g (3) (4) (by omega)]
  unfold S14_g
  rw [← Nat.cast_add, S14_s2 (3) rfl]

lemma S14_p3 : ∑ k ∈ Finset.Ico (4) (5), S14_g k = (1:ℚ) / ((9 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S14_g (4) (5) (by omega)]
  unfold S14_g
  rw [← Nat.cast_add, S14_s3 (4) rfl]

lemma S14_p4 : ∑ k ∈ Finset.Ico (5) (6), S14_g k = (1:ℚ) / ((8 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S14_g (5) (6) (by omega)]
  unfold S14_g
  rw [← Nat.cast_add, S14_s4 (5) rfl]

lemma S14_p5 : ∑ k ∈ Finset.Ico (6) (7), S14_g k = (1:ℚ) / ((12 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S14_g (6) (7) (by omega)]
  unfold S14_g
  rw [← Nat.cast_add, S14_s5 (6) rfl]

lemma S14_p6 : ∑ k ∈ Finset.Ico (7) (8), S14_g k = (1:ℚ) / ((24 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S14_g (7) (8) (by omega)]
  unfold S14_g
  rw [← Nat.cast_add, S14_s6 (7) rfl]

lemma S14_p7 : ∑ k ∈ Finset.Ico (8) (9), S14_g k = (1:ℚ) / ((18 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S14_g (8) (9) (by omega)]
  unfold S14_g
  rw [← Nat.cast_add, S14_s7 (8) rfl]

lemma S14_p8 : ∑ k ∈ Finset.Ico (9) (10), S14_g k = (1:ℚ) / ((9 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S14_g (9) (10) (by omega)]
  unfold S14_g
  rw [← Nat.cast_add, S14_s8 (9) rfl]

lemma S14_p9 : ∑ k ∈ Finset.Ico (10) (11), S14_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S14_g (10) (11) (by omega)]
  unfold S14_g
  rw [← Nat.cast_add, S14_s9 (10) rfl]

lemma S14_p10 : ∑ k ∈ Finset.Ico (11) (12), S14_g k = (1:ℚ) / ((18 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S14_g (11) (12) (by omega)]
  unfold S14_g
  rw [← Nat.cast_add, S14_s10 (11) rfl]

lemma S14_p11 : ∑ k ∈ Finset.Ico (12) (13), S14_g k = (1:ℚ) / ((9 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S14_g (12) (13) (by omega)]
  unfold S14_g
  rw [← Nat.cast_add, S14_s11 (12) rfl]

lemma S14_p12 : ∑ k ∈ Finset.Ico (13) (14), S14_g k = (1:ℚ) / ((12 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S14_g (13) (14) (by omega)]
  unfold S14_g
  rw [← Nat.cast_add, S14_s12 (13) rfl]

lemma S14_d0 : ∑ k ∈ Finset.Ico (1) (7), S14_g k = (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((8 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) := by
  have c1 := Finset.sum_Ico_consecutive S14_g (show (1) ≤ (2) by omega) (show (2) ≤ (3) by omega)
  have c2 := Finset.sum_Ico_consecutive S14_g (show (1) ≤ (3) by omega) (show (3) ≤ (4) by omega)
  have c3 := Finset.sum_Ico_consecutive S14_g (show (1) ≤ (4) by omega) (show (4) ≤ (5) by omega)
  have c4 := Finset.sum_Ico_consecutive S14_g (show (1) ≤ (5) by omega) (show (5) ≤ (6) by omega)
  have c5 := Finset.sum_Ico_consecutive S14_g (show (1) ≤ (6) by omega) (show (6) ≤ (7) by omega)
  rw [← c5, ← c4, ← c3, ← c2, ← c1, S14_p0, S14_p1, S14_p2, S14_p3, S14_p4, S14_p5]

lemma S14_d6 : ∑ k ∈ Finset.Ico (1) (13), S14_g k = (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((8 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) := by
  have c6 := Finset.sum_Ico_consecutive S14_g (show (1) ≤ (7) by omega) (show (7) ≤ (8) by omega)
  have c7 := Finset.sum_Ico_consecutive S14_g (show (1) ≤ (8) by omega) (show (8) ≤ (9) by omega)
  have c8 := Finset.sum_Ico_consecutive S14_g (show (1) ≤ (9) by omega) (show (9) ≤ (10) by omega)
  have c9 := Finset.sum_Ico_consecutive S14_g (show (1) ≤ (10) by omega) (show (10) ≤ (11) by omega)
  have c10 := Finset.sum_Ico_consecutive S14_g (show (1) ≤ (11) by omega) (show (11) ≤ (12) by omega)
  have c11 := Finset.sum_Ico_consecutive S14_g (show (1) ≤ (12) by omega) (show (12) ≤ (13) by omega)
  rw [← c11, ← c10, ← c9, ← c8, ← c7, ← c6, S14_d0, S14_p6, S14_p7, S14_p8, S14_p9, S14_p10, S14_p11]

lemma S14_d12 : ∑ k ∈ Finset.Ico (1) (14), S14_g k = (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((8 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) := by
  have c12 := Finset.sum_Ico_consecutive S14_g (show (1) ≤ (13) by omega) (show (13) ≤ (14) by omega)
  rw [← c12, S14_d6, S14_p12]

lemma S14_id : (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((8 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) = 1 := by
  push_cast
  norm_num

lemma S14_sum : ∑ k ∈ Finset.Ico 1 (14), S14_g k = 1 := by
  rw [S14_d12]
  exact S14_id

theorem S14_main : A322070.Good (14) :=
  A322070.finish (14) (S14_f) (S14_map) (S14_surj) (S14_ends) (S14_sum)

def S15_f (k : ℕ) : ℕ :=
    if k < 2 then 5 else
    if k < 3 then 13 else
    if k < 4 then 7 else
    if k < 5 then 2 else
    if k < 6 then 10 else
    if k < 7 then 14 else
    if k < 8 then 4 else
    if k < 9 then 6 else
    if k < 10 then 3 else
    if k < 11 then 15 else
    if k < 12 then 9 else
    if k < 13 then 11 else
    if k < 14 then 1 else
    if k < 15 then 8 else
    12

lemma S15_a0 (k : ℕ) (hk : k = 1) : S15_f k = 5 := by
  unfold S15_f
  rw [if_pos (show k < 2 by omega)]

lemma S15_a1 (k : ℕ) (hk : k = 2) : S15_f k = 13 := by
  unfold S15_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 3 by omega)]

lemma S15_a2 (k : ℕ) (hk : k = 3) : S15_f k = 7 := by
  unfold S15_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_pos (show k < 4 by omega)]

lemma S15_a3 (k : ℕ) (hk : k = 4) : S15_f k = 2 := by
  unfold S15_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_pos (show k < 5 by omega)]

lemma S15_a4 (k : ℕ) (hk : k = 5) : S15_f k = 10 := by
  unfold S15_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_pos (show k < 6 by omega)]

lemma S15_a5 (k : ℕ) (hk : k = 6) : S15_f k = 14 := by
  unfold S15_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 7 by omega)]

lemma S15_a6 (k : ℕ) (hk : k = 7) : S15_f k = 4 := by
  unfold S15_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_pos (show k < 8 by omega)]

lemma S15_a7 (k : ℕ) (hk : k = 8) : S15_f k = 6 := by
  unfold S15_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_pos (show k < 9 by omega)]

lemma S15_a8 (k : ℕ) (hk : k = 9) : S15_f k = 3 := by
  unfold S15_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_pos (show k < 10 by omega)]

lemma S15_a9 (k : ℕ) (hk : k = 10) : S15_f k = 15 := by
  unfold S15_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_pos (show k < 11 by omega)]

lemma S15_a10 (k : ℕ) (hk : k = 11) : S15_f k = 9 := by
  unfold S15_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_pos (show k < 12 by omega)]

lemma S15_a11 (k : ℕ) (hk : k = 12) : S15_f k = 11 := by
  unfold S15_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_pos (show k < 13 by omega)]

lemma S15_a12 (k : ℕ) (hk : k = 13) : S15_f k = 1 := by
  unfold S15_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_pos (show k < 14 by omega)]

lemma S15_a13 (k : ℕ) (hk : k = 14) : S15_f k = 8 := by
  unfold S15_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_pos (show k < 15 by omega)]

lemma S15_a14 (k : ℕ) (hk : k = 15) : S15_f k = 12 := by
  unfold S15_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega)]

lemma S15_s0 (k : ℕ) (hk : k = 1) : S15_f k + S15_f (k+1) = 18 := by
  have a1 := S15_a0 k hk
  have a2 := S15_a1 (k+1) (by omega)
  omega

lemma S15_s1 (k : ℕ) (hk : k = 2) : S15_f k + S15_f (k+1) = 20 := by
  have a1 := S15_a1 k hk
  have a2 := S15_a2 (k+1) (by omega)
  omega

lemma S15_s2 (k : ℕ) (hk : k = 3) : S15_f k + S15_f (k+1) = 9 := by
  have a1 := S15_a2 k hk
  have a2 := S15_a3 (k+1) (by omega)
  omega

lemma S15_s3 (k : ℕ) (hk : k = 4) : S15_f k + S15_f (k+1) = 12 := by
  have a1 := S15_a3 k hk
  have a2 := S15_a4 (k+1) (by omega)
  omega

lemma S15_s4 (k : ℕ) (hk : k = 5) : S15_f k + S15_f (k+1) = 24 := by
  have a1 := S15_a4 k hk
  have a2 := S15_a5 (k+1) (by omega)
  omega

lemma S15_s5 (k : ℕ) (hk : k = 6) : S15_f k + S15_f (k+1) = 18 := by
  have a1 := S15_a5 k hk
  have a2 := S15_a6 (k+1) (by omega)
  omega

lemma S15_s6 (k : ℕ) (hk : k = 7) : S15_f k + S15_f (k+1) = 10 := by
  have a1 := S15_a6 k hk
  have a2 := S15_a7 (k+1) (by omega)
  omega

lemma S15_s7 (k : ℕ) (hk : k = 8) : S15_f k + S15_f (k+1) = 9 := by
  have a1 := S15_a7 k hk
  have a2 := S15_a8 (k+1) (by omega)
  omega

lemma S15_s8 (k : ℕ) (hk : k = 9) : S15_f k + S15_f (k+1) = 18 := by
  have a1 := S15_a8 k hk
  have a2 := S15_a9 (k+1) (by omega)
  omega

lemma S15_s9 (k : ℕ) (hk : k = 10) : S15_f k + S15_f (k+1) = 24 := by
  have a1 := S15_a9 k hk
  have a2 := S15_a10 (k+1) (by omega)
  omega

lemma S15_s10 (k : ℕ) (hk : k = 11) : S15_f k + S15_f (k+1) = 20 := by
  have a1 := S15_a10 k hk
  have a2 := S15_a11 (k+1) (by omega)
  omega

lemma S15_s11 (k : ℕ) (hk : k = 12) : S15_f k + S15_f (k+1) = 12 := by
  have a1 := S15_a11 k hk
  have a2 := S15_a12 (k+1) (by omega)
  omega

lemma S15_s12 (k : ℕ) (hk : k = 13) : S15_f k + S15_f (k+1) = 9 := by
  have a1 := S15_a12 k hk
  have a2 := S15_a13 (k+1) (by omega)
  omega

lemma S15_s13 (k : ℕ) (hk : k = 14) : S15_f k + S15_f (k+1) = 20 := by
  have a1 := S15_a13 k hk
  have a2 := S15_a14 (k+1) (by omega)
  omega

lemma S15_map (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 15) :
    1 ≤ S15_f k ∧ S15_f k ≤ 15 := by
  by_cases c0 : k < 2
  · have a1 := S15_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S15_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S15_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S15_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S15_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S15_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S15_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S15_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S15_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S15_a9 k (by omega)
    omega
  by_cases c10 : k < 12
  · have a1 := S15_a10 k (by omega)
    omega
  by_cases c11 : k < 13
  · have a1 := S15_a11 k (by omega)
    omega
  by_cases c12 : k < 14
  · have a1 := S15_a12 k (by omega)
    omega
  by_cases c13 : k < 15
  · have a1 := S15_a13 k (by omega)
    omega
  have a1 := S15_a14 k (by omega)
  omega

lemma S15_first (k : ℕ) (hk : k = 1) : S15_f k = 5 := by
  by_cases c0 : k < 2
  · have a1 := S15_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S15_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S15_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S15_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S15_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S15_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S15_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S15_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S15_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S15_a9 k (by omega)
    omega
  by_cases c10 : k < 12
  · have a1 := S15_a10 k (by omega)
    omega
  by_cases c11 : k < 13
  · have a1 := S15_a11 k (by omega)
    omega
  by_cases c12 : k < 14
  · have a1 := S15_a12 k (by omega)
    omega
  by_cases c13 : k < 15
  · have a1 := S15_a13 k (by omega)
    omega
  have a1 := S15_a14 k (by omega)
  omega

lemma S15_ends : S15_f 1 < S15_f (15) := by
  have a1 := S15_first 1 rfl
  have a2 := S15_a14 (15) rfl
  omega

lemma S15_surj (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 15) :
    ∃ k, 1 ≤ k ∧ k ≤ 15 ∧ S15_f k = y := by
  by_cases d0 : y < 1
  · omega
  by_cases d1 : y < 2
  · refine ⟨13, by omega, by omega, ?_⟩
    have a1 := S15_a12 (13) rfl
    omega
  by_cases d2 : y < 3
  · refine ⟨4, by omega, by omega, ?_⟩
    have a1 := S15_a3 (4) rfl
    omega
  by_cases d3 : y < 4
  · refine ⟨9, by omega, by omega, ?_⟩
    have a1 := S15_a8 (9) rfl
    omega
  by_cases d4 : y < 5
  · refine ⟨7, by omega, by omega, ?_⟩
    have a1 := S15_a6 (7) rfl
    omega
  by_cases d5 : y < 6
  · refine ⟨1, by omega, by omega, ?_⟩
    have a1 := S15_a0 (1) rfl
    omega
  by_cases d6 : y < 7
  · refine ⟨8, by omega, by omega, ?_⟩
    have a1 := S15_a7 (8) rfl
    omega
  by_cases d7 : y < 8
  · refine ⟨3, by omega, by omega, ?_⟩
    have a1 := S15_a2 (3) rfl
    omega
  by_cases d8 : y < 9
  · refine ⟨14, by omega, by omega, ?_⟩
    have a1 := S15_a13 (14) rfl
    omega
  by_cases d9 : y < 10
  · refine ⟨11, by omega, by omega, ?_⟩
    have a1 := S15_a10 (11) rfl
    omega
  by_cases d10 : y < 11
  · refine ⟨5, by omega, by omega, ?_⟩
    have a1 := S15_a4 (5) rfl
    omega
  by_cases d11 : y < 12
  · refine ⟨12, by omega, by omega, ?_⟩
    have a1 := S15_a11 (12) rfl
    omega
  by_cases d12 : y < 13
  · refine ⟨15, by omega, by omega, ?_⟩
    have a1 := S15_a14 (15) rfl
    omega
  by_cases d13 : y < 14
  · refine ⟨2, by omega, by omega, ?_⟩
    have a1 := S15_a1 (2) rfl
    omega
  by_cases d14 : y < 15
  · refine ⟨6, by omega, by omega, ?_⟩
    have a1 := S15_a5 (6) rfl
    omega
  refine ⟨10, by omega, by omega, ?_⟩
  have a1 := S15_a9 (10) rfl
  omega

def S15_g (k : ℕ) : ℚ := (1:ℚ) / ((S15_f k : ℚ) + (S15_f (k+1) : ℚ))

lemma S15_p0 : ∑ k ∈ Finset.Ico (1) (2), S15_g k = (1:ℚ) / ((18 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S15_g (1) (2) (by omega)]
  unfold S15_g
  rw [← Nat.cast_add, S15_s0 (1) rfl]

lemma S15_p1 : ∑ k ∈ Finset.Ico (2) (3), S15_g k = (1:ℚ) / ((20 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S15_g (2) (3) (by omega)]
  unfold S15_g
  rw [← Nat.cast_add, S15_s1 (2) rfl]

lemma S15_p2 : ∑ k ∈ Finset.Ico (3) (4), S15_g k = (1:ℚ) / ((9 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S15_g (3) (4) (by omega)]
  unfold S15_g
  rw [← Nat.cast_add, S15_s2 (3) rfl]

lemma S15_p3 : ∑ k ∈ Finset.Ico (4) (5), S15_g k = (1:ℚ) / ((12 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S15_g (4) (5) (by omega)]
  unfold S15_g
  rw [← Nat.cast_add, S15_s3 (4) rfl]

lemma S15_p4 : ∑ k ∈ Finset.Ico (5) (6), S15_g k = (1:ℚ) / ((24 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S15_g (5) (6) (by omega)]
  unfold S15_g
  rw [← Nat.cast_add, S15_s4 (5) rfl]

lemma S15_p5 : ∑ k ∈ Finset.Ico (6) (7), S15_g k = (1:ℚ) / ((18 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S15_g (6) (7) (by omega)]
  unfold S15_g
  rw [← Nat.cast_add, S15_s5 (6) rfl]

lemma S15_p6 : ∑ k ∈ Finset.Ico (7) (8), S15_g k = (1:ℚ) / ((10 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S15_g (7) (8) (by omega)]
  unfold S15_g
  rw [← Nat.cast_add, S15_s6 (7) rfl]

lemma S15_p7 : ∑ k ∈ Finset.Ico (8) (9), S15_g k = (1:ℚ) / ((9 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S15_g (8) (9) (by omega)]
  unfold S15_g
  rw [← Nat.cast_add, S15_s7 (8) rfl]

lemma S15_p8 : ∑ k ∈ Finset.Ico (9) (10), S15_g k = (1:ℚ) / ((18 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S15_g (9) (10) (by omega)]
  unfold S15_g
  rw [← Nat.cast_add, S15_s8 (9) rfl]

lemma S15_p9 : ∑ k ∈ Finset.Ico (10) (11), S15_g k = (1:ℚ) / ((24 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S15_g (10) (11) (by omega)]
  unfold S15_g
  rw [← Nat.cast_add, S15_s9 (10) rfl]

lemma S15_p10 : ∑ k ∈ Finset.Ico (11) (12), S15_g k = (1:ℚ) / ((20 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S15_g (11) (12) (by omega)]
  unfold S15_g
  rw [← Nat.cast_add, S15_s10 (11) rfl]

lemma S15_p11 : ∑ k ∈ Finset.Ico (12) (13), S15_g k = (1:ℚ) / ((12 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S15_g (12) (13) (by omega)]
  unfold S15_g
  rw [← Nat.cast_add, S15_s11 (12) rfl]

lemma S15_p12 : ∑ k ∈ Finset.Ico (13) (14), S15_g k = (1:ℚ) / ((9 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S15_g (13) (14) (by omega)]
  unfold S15_g
  rw [← Nat.cast_add, S15_s12 (13) rfl]

lemma S15_p13 : ∑ k ∈ Finset.Ico (14) (15), S15_g k = (1:ℚ) / ((20 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S15_g (14) (15) (by omega)]
  unfold S15_g
  rw [← Nat.cast_add, S15_s13 (14) rfl]

lemma S15_d0 : ∑ k ∈ Finset.Ico (1) (7), S15_g k = (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) := by
  have c1 := Finset.sum_Ico_consecutive S15_g (show (1) ≤ (2) by omega) (show (2) ≤ (3) by omega)
  have c2 := Finset.sum_Ico_consecutive S15_g (show (1) ≤ (3) by omega) (show (3) ≤ (4) by omega)
  have c3 := Finset.sum_Ico_consecutive S15_g (show (1) ≤ (4) by omega) (show (4) ≤ (5) by omega)
  have c4 := Finset.sum_Ico_consecutive S15_g (show (1) ≤ (5) by omega) (show (5) ≤ (6) by omega)
  have c5 := Finset.sum_Ico_consecutive S15_g (show (1) ≤ (6) by omega) (show (6) ≤ (7) by omega)
  rw [← c5, ← c4, ← c3, ← c2, ← c1, S15_p0, S15_p1, S15_p2, S15_p3, S15_p4, S15_p5]

lemma S15_d6 : ∑ k ∈ Finset.Ico (1) (13), S15_g k = (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) := by
  have c6 := Finset.sum_Ico_consecutive S15_g (show (1) ≤ (7) by omega) (show (7) ≤ (8) by omega)
  have c7 := Finset.sum_Ico_consecutive S15_g (show (1) ≤ (8) by omega) (show (8) ≤ (9) by omega)
  have c8 := Finset.sum_Ico_consecutive S15_g (show (1) ≤ (9) by omega) (show (9) ≤ (10) by omega)
  have c9 := Finset.sum_Ico_consecutive S15_g (show (1) ≤ (10) by omega) (show (10) ≤ (11) by omega)
  have c10 := Finset.sum_Ico_consecutive S15_g (show (1) ≤ (11) by omega) (show (11) ≤ (12) by omega)
  have c11 := Finset.sum_Ico_consecutive S15_g (show (1) ≤ (12) by omega) (show (12) ≤ (13) by omega)
  rw [← c11, ← c10, ← c9, ← c8, ← c7, ← c6, S15_d0, S15_p6, S15_p7, S15_p8, S15_p9, S15_p10, S15_p11]

lemma S15_d12 : ∑ k ∈ Finset.Ico (1) (15), S15_g k = (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) := by
  have c12 := Finset.sum_Ico_consecutive S15_g (show (1) ≤ (13) by omega) (show (13) ≤ (14) by omega)
  have c13 := Finset.sum_Ico_consecutive S15_g (show (1) ≤ (14) by omega) (show (14) ≤ (15) by omega)
  rw [← c13, ← c12, S15_d6, S15_p12, S15_p13]

lemma S15_id : (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((12 : ℕ) : ℚ) + (1:ℚ) / ((9 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) = 1 := by
  push_cast
  norm_num

lemma S15_sum : ∑ k ∈ Finset.Ico 1 (15), S15_g k = 1 := by
  rw [S15_d12]
  exact S15_id

theorem S15_main : A322070.Good (15) :=
  A322070.finish (15) (S15_f) (S15_map) (S15_surj) (S15_ends) (S15_sum)

def S17_f (k : ℕ) : ℕ :=
    if k < 2 then 4 else
    if k < 3 then 7 else
    if k < 4 then 9 else
    if k < 5 then 13 else
    if k < 6 then 15 else
    if k < 7 then 1 else
    if k < 8 then 10 else
    if k < 9 then 6 else
    if k < 10 then 5 else
    if k < 11 then 17 else
    if k < 12 then 11 else
    if k < 13 then 3 else
    if k < 14 then 8 else
    if k < 15 then 14 else
    if k < 16 then 2 else
    if k < 17 then 12 else
    16

lemma S17_a0 (k : ℕ) (hk : k = 1) : S17_f k = 4 := by
  unfold S17_f
  rw [if_pos (show k < 2 by omega)]

lemma S17_a1 (k : ℕ) (hk : k = 2) : S17_f k = 7 := by
  unfold S17_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 3 by omega)]

lemma S17_a2 (k : ℕ) (hk : k = 3) : S17_f k = 9 := by
  unfold S17_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_pos (show k < 4 by omega)]

lemma S17_a3 (k : ℕ) (hk : k = 4) : S17_f k = 13 := by
  unfold S17_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_pos (show k < 5 by omega)]

lemma S17_a4 (k : ℕ) (hk : k = 5) : S17_f k = 15 := by
  unfold S17_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_pos (show k < 6 by omega)]

lemma S17_a5 (k : ℕ) (hk : k = 6) : S17_f k = 1 := by
  unfold S17_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 7 by omega)]

lemma S17_a6 (k : ℕ) (hk : k = 7) : S17_f k = 10 := by
  unfold S17_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_pos (show k < 8 by omega)]

lemma S17_a7 (k : ℕ) (hk : k = 8) : S17_f k = 6 := by
  unfold S17_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_pos (show k < 9 by omega)]

lemma S17_a8 (k : ℕ) (hk : k = 9) : S17_f k = 5 := by
  unfold S17_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_pos (show k < 10 by omega)]

lemma S17_a9 (k : ℕ) (hk : k = 10) : S17_f k = 17 := by
  unfold S17_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_pos (show k < 11 by omega)]

lemma S17_a10 (k : ℕ) (hk : k = 11) : S17_f k = 11 := by
  unfold S17_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_pos (show k < 12 by omega)]

lemma S17_a11 (k : ℕ) (hk : k = 12) : S17_f k = 3 := by
  unfold S17_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_pos (show k < 13 by omega)]

lemma S17_a12 (k : ℕ) (hk : k = 13) : S17_f k = 8 := by
  unfold S17_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_pos (show k < 14 by omega)]

lemma S17_a13 (k : ℕ) (hk : k = 14) : S17_f k = 14 := by
  unfold S17_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_pos (show k < 15 by omega)]

lemma S17_a14 (k : ℕ) (hk : k = 15) : S17_f k = 2 := by
  unfold S17_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_pos (show k < 16 by omega)]

lemma S17_a15 (k : ℕ) (hk : k = 16) : S17_f k = 12 := by
  unfold S17_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_pos (show k < 17 by omega)]

lemma S17_a16 (k : ℕ) (hk : k = 17) : S17_f k = 16 := by
  unfold S17_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]

lemma S17_s0 (k : ℕ) (hk : k = 1) : S17_f k + S17_f (k+1) = 11 := by
  have a1 := S17_a0 k hk
  have a2 := S17_a1 (k+1) (by omega)
  omega

lemma S17_s1 (k : ℕ) (hk : k = 2) : S17_f k + S17_f (k+1) = 16 := by
  have a1 := S17_a1 k hk
  have a2 := S17_a2 (k+1) (by omega)
  omega

lemma S17_s2 (k : ℕ) (hk : k = 3) : S17_f k + S17_f (k+1) = 22 := by
  have a1 := S17_a2 k hk
  have a2 := S17_a3 (k+1) (by omega)
  omega

lemma S17_s3 (k : ℕ) (hk : k = 4) : S17_f k + S17_f (k+1) = 28 := by
  have a1 := S17_a3 k hk
  have a2 := S17_a4 (k+1) (by omega)
  omega

lemma S17_s4 (k : ℕ) (hk : k = 5) : S17_f k + S17_f (k+1) = 16 := by
  have a1 := S17_a4 k hk
  have a2 := S17_a5 (k+1) (by omega)
  omega

lemma S17_s5 (k : ℕ) (hk : k = 6) : S17_f k + S17_f (k+1) = 11 := by
  have a1 := S17_a5 k hk
  have a2 := S17_a6 (k+1) (by omega)
  omega

lemma S17_s6 (k : ℕ) (hk : k = 7) : S17_f k + S17_f (k+1) = 16 := by
  have a1 := S17_a6 k hk
  have a2 := S17_a7 (k+1) (by omega)
  omega

lemma S17_s7 (k : ℕ) (hk : k = 8) : S17_f k + S17_f (k+1) = 11 := by
  have a1 := S17_a7 k hk
  have a2 := S17_a8 (k+1) (by omega)
  omega

lemma S17_s8 (k : ℕ) (hk : k = 9) : S17_f k + S17_f (k+1) = 22 := by
  have a1 := S17_a8 k hk
  have a2 := S17_a9 (k+1) (by omega)
  omega

lemma S17_s9 (k : ℕ) (hk : k = 10) : S17_f k + S17_f (k+1) = 28 := by
  have a1 := S17_a9 k hk
  have a2 := S17_a10 (k+1) (by omega)
  omega

lemma S17_s10 (k : ℕ) (hk : k = 11) : S17_f k + S17_f (k+1) = 14 := by
  have a1 := S17_a10 k hk
  have a2 := S17_a11 (k+1) (by omega)
  omega

lemma S17_s11 (k : ℕ) (hk : k = 12) : S17_f k + S17_f (k+1) = 11 := by
  have a1 := S17_a11 k hk
  have a2 := S17_a12 (k+1) (by omega)
  omega

lemma S17_s12 (k : ℕ) (hk : k = 13) : S17_f k + S17_f (k+1) = 22 := by
  have a1 := S17_a12 k hk
  have a2 := S17_a13 (k+1) (by omega)
  omega

lemma S17_s13 (k : ℕ) (hk : k = 14) : S17_f k + S17_f (k+1) = 16 := by
  have a1 := S17_a13 k hk
  have a2 := S17_a14 (k+1) (by omega)
  omega

lemma S17_s14 (k : ℕ) (hk : k = 15) : S17_f k + S17_f (k+1) = 14 := by
  have a1 := S17_a14 k hk
  have a2 := S17_a15 (k+1) (by omega)
  omega

lemma S17_s15 (k : ℕ) (hk : k = 16) : S17_f k + S17_f (k+1) = 28 := by
  have a1 := S17_a15 k hk
  have a2 := S17_a16 (k+1) (by omega)
  omega

lemma S17_map (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 17) :
    1 ≤ S17_f k ∧ S17_f k ≤ 17 := by
  by_cases c0 : k < 2
  · have a1 := S17_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S17_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S17_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S17_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S17_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S17_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S17_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S17_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S17_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S17_a9 k (by omega)
    omega
  by_cases c10 : k < 12
  · have a1 := S17_a10 k (by omega)
    omega
  by_cases c11 : k < 13
  · have a1 := S17_a11 k (by omega)
    omega
  by_cases c12 : k < 14
  · have a1 := S17_a12 k (by omega)
    omega
  by_cases c13 : k < 15
  · have a1 := S17_a13 k (by omega)
    omega
  by_cases c14 : k < 16
  · have a1 := S17_a14 k (by omega)
    omega
  by_cases c15 : k < 17
  · have a1 := S17_a15 k (by omega)
    omega
  have a1 := S17_a16 k (by omega)
  omega

lemma S17_first (k : ℕ) (hk : k = 1) : S17_f k = 4 := by
  by_cases c0 : k < 2
  · have a1 := S17_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S17_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S17_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S17_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S17_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S17_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S17_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S17_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S17_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S17_a9 k (by omega)
    omega
  by_cases c10 : k < 12
  · have a1 := S17_a10 k (by omega)
    omega
  by_cases c11 : k < 13
  · have a1 := S17_a11 k (by omega)
    omega
  by_cases c12 : k < 14
  · have a1 := S17_a12 k (by omega)
    omega
  by_cases c13 : k < 15
  · have a1 := S17_a13 k (by omega)
    omega
  by_cases c14 : k < 16
  · have a1 := S17_a14 k (by omega)
    omega
  by_cases c15 : k < 17
  · have a1 := S17_a15 k (by omega)
    omega
  have a1 := S17_a16 k (by omega)
  omega

lemma S17_ends : S17_f 1 < S17_f (17) := by
  have a1 := S17_first 1 rfl
  have a2 := S17_a16 (17) rfl
  omega

lemma S17_surj (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 17) :
    ∃ k, 1 ≤ k ∧ k ≤ 17 ∧ S17_f k = y := by
  by_cases d0 : y < 1
  · omega
  by_cases d1 : y < 2
  · refine ⟨6, by omega, by omega, ?_⟩
    have a1 := S17_a5 (6) rfl
    omega
  by_cases d2 : y < 3
  · refine ⟨15, by omega, by omega, ?_⟩
    have a1 := S17_a14 (15) rfl
    omega
  by_cases d3 : y < 4
  · refine ⟨12, by omega, by omega, ?_⟩
    have a1 := S17_a11 (12) rfl
    omega
  by_cases d4 : y < 5
  · refine ⟨1, by omega, by omega, ?_⟩
    have a1 := S17_a0 (1) rfl
    omega
  by_cases d5 : y < 6
  · refine ⟨9, by omega, by omega, ?_⟩
    have a1 := S17_a8 (9) rfl
    omega
  by_cases d6 : y < 7
  · refine ⟨8, by omega, by omega, ?_⟩
    have a1 := S17_a7 (8) rfl
    omega
  by_cases d7 : y < 8
  · refine ⟨2, by omega, by omega, ?_⟩
    have a1 := S17_a1 (2) rfl
    omega
  by_cases d8 : y < 9
  · refine ⟨13, by omega, by omega, ?_⟩
    have a1 := S17_a12 (13) rfl
    omega
  by_cases d9 : y < 10
  · refine ⟨3, by omega, by omega, ?_⟩
    have a1 := S17_a2 (3) rfl
    omega
  by_cases d10 : y < 11
  · refine ⟨7, by omega, by omega, ?_⟩
    have a1 := S17_a6 (7) rfl
    omega
  by_cases d11 : y < 12
  · refine ⟨11, by omega, by omega, ?_⟩
    have a1 := S17_a10 (11) rfl
    omega
  by_cases d12 : y < 13
  · refine ⟨16, by omega, by omega, ?_⟩
    have a1 := S17_a15 (16) rfl
    omega
  by_cases d13 : y < 14
  · refine ⟨4, by omega, by omega, ?_⟩
    have a1 := S17_a3 (4) rfl
    omega
  by_cases d14 : y < 15
  · refine ⟨14, by omega, by omega, ?_⟩
    have a1 := S17_a13 (14) rfl
    omega
  by_cases d15 : y < 16
  · refine ⟨5, by omega, by omega, ?_⟩
    have a1 := S17_a4 (5) rfl
    omega
  by_cases d16 : y < 17
  · refine ⟨17, by omega, by omega, ?_⟩
    have a1 := S17_a16 (17) rfl
    omega
  refine ⟨10, by omega, by omega, ?_⟩
  have a1 := S17_a9 (10) rfl
  omega

def S17_g (k : ℕ) : ℚ := (1:ℚ) / ((S17_f k : ℚ) + (S17_f (k+1) : ℚ))

lemma S17_p0 : ∑ k ∈ Finset.Ico (1) (2), S17_g k = (1:ℚ) / ((11 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S17_g (1) (2) (by omega)]
  unfold S17_g
  rw [← Nat.cast_add, S17_s0 (1) rfl]

lemma S17_p1 : ∑ k ∈ Finset.Ico (2) (3), S17_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S17_g (2) (3) (by omega)]
  unfold S17_g
  rw [← Nat.cast_add, S17_s1 (2) rfl]

lemma S17_p2 : ∑ k ∈ Finset.Ico (3) (4), S17_g k = (1:ℚ) / ((22 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S17_g (3) (4) (by omega)]
  unfold S17_g
  rw [← Nat.cast_add, S17_s2 (3) rfl]

lemma S17_p3 : ∑ k ∈ Finset.Ico (4) (5), S17_g k = (1:ℚ) / ((28 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S17_g (4) (5) (by omega)]
  unfold S17_g
  rw [← Nat.cast_add, S17_s3 (4) rfl]

lemma S17_p4 : ∑ k ∈ Finset.Ico (5) (6), S17_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S17_g (5) (6) (by omega)]
  unfold S17_g
  rw [← Nat.cast_add, S17_s4 (5) rfl]

lemma S17_p5 : ∑ k ∈ Finset.Ico (6) (7), S17_g k = (1:ℚ) / ((11 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S17_g (6) (7) (by omega)]
  unfold S17_g
  rw [← Nat.cast_add, S17_s5 (6) rfl]

lemma S17_p6 : ∑ k ∈ Finset.Ico (7) (8), S17_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S17_g (7) (8) (by omega)]
  unfold S17_g
  rw [← Nat.cast_add, S17_s6 (7) rfl]

lemma S17_p7 : ∑ k ∈ Finset.Ico (8) (9), S17_g k = (1:ℚ) / ((11 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S17_g (8) (9) (by omega)]
  unfold S17_g
  rw [← Nat.cast_add, S17_s7 (8) rfl]

lemma S17_p8 : ∑ k ∈ Finset.Ico (9) (10), S17_g k = (1:ℚ) / ((22 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S17_g (9) (10) (by omega)]
  unfold S17_g
  rw [← Nat.cast_add, S17_s8 (9) rfl]

lemma S17_p9 : ∑ k ∈ Finset.Ico (10) (11), S17_g k = (1:ℚ) / ((28 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S17_g (10) (11) (by omega)]
  unfold S17_g
  rw [← Nat.cast_add, S17_s9 (10) rfl]

lemma S17_p10 : ∑ k ∈ Finset.Ico (11) (12), S17_g k = (1:ℚ) / ((14 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S17_g (11) (12) (by omega)]
  unfold S17_g
  rw [← Nat.cast_add, S17_s10 (11) rfl]

lemma S17_p11 : ∑ k ∈ Finset.Ico (12) (13), S17_g k = (1:ℚ) / ((11 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S17_g (12) (13) (by omega)]
  unfold S17_g
  rw [← Nat.cast_add, S17_s11 (12) rfl]

lemma S17_p12 : ∑ k ∈ Finset.Ico (13) (14), S17_g k = (1:ℚ) / ((22 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S17_g (13) (14) (by omega)]
  unfold S17_g
  rw [← Nat.cast_add, S17_s12 (13) rfl]

lemma S17_p13 : ∑ k ∈ Finset.Ico (14) (15), S17_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S17_g (14) (15) (by omega)]
  unfold S17_g
  rw [← Nat.cast_add, S17_s13 (14) rfl]

lemma S17_p14 : ∑ k ∈ Finset.Ico (15) (16), S17_g k = (1:ℚ) / ((14 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S17_g (15) (16) (by omega)]
  unfold S17_g
  rw [← Nat.cast_add, S17_s14 (15) rfl]

lemma S17_p15 : ∑ k ∈ Finset.Ico (16) (17), S17_g k = (1:ℚ) / ((28 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S17_g (16) (17) (by omega)]
  unfold S17_g
  rw [← Nat.cast_add, S17_s15 (16) rfl]

lemma S17_d0 : ∑ k ∈ Finset.Ico (1) (7), S17_g k = (1:ℚ) / ((11 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((22 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((11 : ℕ) : ℚ) := by
  have c1 := Finset.sum_Ico_consecutive S17_g (show (1) ≤ (2) by omega) (show (2) ≤ (3) by omega)
  have c2 := Finset.sum_Ico_consecutive S17_g (show (1) ≤ (3) by omega) (show (3) ≤ (4) by omega)
  have c3 := Finset.sum_Ico_consecutive S17_g (show (1) ≤ (4) by omega) (show (4) ≤ (5) by omega)
  have c4 := Finset.sum_Ico_consecutive S17_g (show (1) ≤ (5) by omega) (show (5) ≤ (6) by omega)
  have c5 := Finset.sum_Ico_consecutive S17_g (show (1) ≤ (6) by omega) (show (6) ≤ (7) by omega)
  rw [← c5, ← c4, ← c3, ← c2, ← c1, S17_p0, S17_p1, S17_p2, S17_p3, S17_p4, S17_p5]

lemma S17_d6 : ∑ k ∈ Finset.Ico (1) (13), S17_g k = (1:ℚ) / ((11 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((22 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((11 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((11 : ℕ) : ℚ) + (1:ℚ) / ((22 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) + (1:ℚ) / ((14 : ℕ) : ℚ) + (1:ℚ) / ((11 : ℕ) : ℚ) := by
  have c6 := Finset.sum_Ico_consecutive S17_g (show (1) ≤ (7) by omega) (show (7) ≤ (8) by omega)
  have c7 := Finset.sum_Ico_consecutive S17_g (show (1) ≤ (8) by omega) (show (8) ≤ (9) by omega)
  have c8 := Finset.sum_Ico_consecutive S17_g (show (1) ≤ (9) by omega) (show (9) ≤ (10) by omega)
  have c9 := Finset.sum_Ico_consecutive S17_g (show (1) ≤ (10) by omega) (show (10) ≤ (11) by omega)
  have c10 := Finset.sum_Ico_consecutive S17_g (show (1) ≤ (11) by omega) (show (11) ≤ (12) by omega)
  have c11 := Finset.sum_Ico_consecutive S17_g (show (1) ≤ (12) by omega) (show (12) ≤ (13) by omega)
  rw [← c11, ← c10, ← c9, ← c8, ← c7, ← c6, S17_d0, S17_p6, S17_p7, S17_p8, S17_p9, S17_p10, S17_p11]

lemma S17_d12 : ∑ k ∈ Finset.Ico (1) (17), S17_g k = (1:ℚ) / ((11 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((22 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((11 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((11 : ℕ) : ℚ) + (1:ℚ) / ((22 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) + (1:ℚ) / ((14 : ℕ) : ℚ) + (1:ℚ) / ((11 : ℕ) : ℚ) + (1:ℚ) / ((22 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((14 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) := by
  have c12 := Finset.sum_Ico_consecutive S17_g (show (1) ≤ (13) by omega) (show (13) ≤ (14) by omega)
  have c13 := Finset.sum_Ico_consecutive S17_g (show (1) ≤ (14) by omega) (show (14) ≤ (15) by omega)
  have c14 := Finset.sum_Ico_consecutive S17_g (show (1) ≤ (15) by omega) (show (15) ≤ (16) by omega)
  have c15 := Finset.sum_Ico_consecutive S17_g (show (1) ≤ (16) by omega) (show (16) ≤ (17) by omega)
  rw [← c15, ← c14, ← c13, ← c12, S17_d6, S17_p12, S17_p13, S17_p14, S17_p15]

lemma S17_id : (1:ℚ) / ((11 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((22 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((11 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((11 : ℕ) : ℚ) + (1:ℚ) / ((22 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) + (1:ℚ) / ((14 : ℕ) : ℚ) + (1:ℚ) / ((11 : ℕ) : ℚ) + (1:ℚ) / ((22 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((14 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) = 1 := by
  push_cast
  norm_num

lemma S17_sum : ∑ k ∈ Finset.Ico 1 (17), S17_g k = 1 := by
  rw [S17_d12]
  exact S17_id

theorem S17_main : A322070.Good (17) :=
  A322070.finish (17) (S17_f) (S17_map) (S17_surj) (S17_ends) (S17_sum)

def S18_f (k : ℕ) : ℕ :=
    if k < 2 then 3 else
    if k < 3 then 12 else
    if k < 4 then 18 else
    if k < 5 then 14 else
    if k < 6 then 16 else
    if k < 7 then 4 else
    if k < 8 then 11 else
    if k < 9 then 5 else
    if k < 10 then 10 else
    if k < 11 then 6 else
    if k < 12 then 9 else
    if k < 13 then 1 else
    if k < 14 then 15 else
    if k < 15 then 17 else
    if k < 16 then 13 else
    if k < 17 then 2 else
    if k < 18 then 8 else
    7

lemma S18_a0 (k : ℕ) (hk : k = 1) : S18_f k = 3 := by
  unfold S18_f
  rw [if_pos (show k < 2 by omega)]

lemma S18_a1 (k : ℕ) (hk : k = 2) : S18_f k = 12 := by
  unfold S18_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 3 by omega)]

lemma S18_a2 (k : ℕ) (hk : k = 3) : S18_f k = 18 := by
  unfold S18_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_pos (show k < 4 by omega)]

lemma S18_a3 (k : ℕ) (hk : k = 4) : S18_f k = 14 := by
  unfold S18_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_pos (show k < 5 by omega)]

lemma S18_a4 (k : ℕ) (hk : k = 5) : S18_f k = 16 := by
  unfold S18_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_pos (show k < 6 by omega)]

lemma S18_a5 (k : ℕ) (hk : k = 6) : S18_f k = 4 := by
  unfold S18_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 7 by omega)]

lemma S18_a6 (k : ℕ) (hk : k = 7) : S18_f k = 11 := by
  unfold S18_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_pos (show k < 8 by omega)]

lemma S18_a7 (k : ℕ) (hk : k = 8) : S18_f k = 5 := by
  unfold S18_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_pos (show k < 9 by omega)]

lemma S18_a8 (k : ℕ) (hk : k = 9) : S18_f k = 10 := by
  unfold S18_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_pos (show k < 10 by omega)]

lemma S18_a9 (k : ℕ) (hk : k = 10) : S18_f k = 6 := by
  unfold S18_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_pos (show k < 11 by omega)]

lemma S18_a10 (k : ℕ) (hk : k = 11) : S18_f k = 9 := by
  unfold S18_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_pos (show k < 12 by omega)]

lemma S18_a11 (k : ℕ) (hk : k = 12) : S18_f k = 1 := by
  unfold S18_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_pos (show k < 13 by omega)]

lemma S18_a12 (k : ℕ) (hk : k = 13) : S18_f k = 15 := by
  unfold S18_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_pos (show k < 14 by omega)]

lemma S18_a13 (k : ℕ) (hk : k = 14) : S18_f k = 17 := by
  unfold S18_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_pos (show k < 15 by omega)]

lemma S18_a14 (k : ℕ) (hk : k = 15) : S18_f k = 13 := by
  unfold S18_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_pos (show k < 16 by omega)]

lemma S18_a15 (k : ℕ) (hk : k = 16) : S18_f k = 2 := by
  unfold S18_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_pos (show k < 17 by omega)]

lemma S18_a16 (k : ℕ) (hk : k = 17) : S18_f k = 8 := by
  unfold S18_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_pos (show k < 18 by omega)]

lemma S18_a17 (k : ℕ) (hk : k = 18) : S18_f k = 7 := by
  unfold S18_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_neg (show ¬ (k < 18) by omega)]

lemma S18_s0 (k : ℕ) (hk : k = 1) : S18_f k + S18_f (k+1) = 15 := by
  have a1 := S18_a0 k hk
  have a2 := S18_a1 (k+1) (by omega)
  omega

lemma S18_s1 (k : ℕ) (hk : k = 2) : S18_f k + S18_f (k+1) = 30 := by
  have a1 := S18_a1 k hk
  have a2 := S18_a2 (k+1) (by omega)
  omega

lemma S18_s2 (k : ℕ) (hk : k = 3) : S18_f k + S18_f (k+1) = 32 := by
  have a1 := S18_a2 k hk
  have a2 := S18_a3 (k+1) (by omega)
  omega

lemma S18_s3 (k : ℕ) (hk : k = 4) : S18_f k + S18_f (k+1) = 30 := by
  have a1 := S18_a3 k hk
  have a2 := S18_a4 (k+1) (by omega)
  omega

lemma S18_s4 (k : ℕ) (hk : k = 5) : S18_f k + S18_f (k+1) = 20 := by
  have a1 := S18_a4 k hk
  have a2 := S18_a5 (k+1) (by omega)
  omega

lemma S18_s5 (k : ℕ) (hk : k = 6) : S18_f k + S18_f (k+1) = 15 := by
  have a1 := S18_a5 k hk
  have a2 := S18_a6 (k+1) (by omega)
  omega

lemma S18_s6 (k : ℕ) (hk : k = 7) : S18_f k + S18_f (k+1) = 16 := by
  have a1 := S18_a6 k hk
  have a2 := S18_a7 (k+1) (by omega)
  omega

lemma S18_s7 (k : ℕ) (hk : k = 8) : S18_f k + S18_f (k+1) = 15 := by
  have a1 := S18_a7 k hk
  have a2 := S18_a8 (k+1) (by omega)
  omega

lemma S18_s8 (k : ℕ) (hk : k = 9) : S18_f k + S18_f (k+1) = 16 := by
  have a1 := S18_a8 k hk
  have a2 := S18_a9 (k+1) (by omega)
  omega

lemma S18_s9 (k : ℕ) (hk : k = 10) : S18_f k + S18_f (k+1) = 15 := by
  have a1 := S18_a9 k hk
  have a2 := S18_a10 (k+1) (by omega)
  omega

lemma S18_s10 (k : ℕ) (hk : k = 11) : S18_f k + S18_f (k+1) = 10 := by
  have a1 := S18_a10 k hk
  have a2 := S18_a11 (k+1) (by omega)
  omega

lemma S18_s11 (k : ℕ) (hk : k = 12) : S18_f k + S18_f (k+1) = 16 := by
  have a1 := S18_a11 k hk
  have a2 := S18_a12 (k+1) (by omega)
  omega

lemma S18_s12 (k : ℕ) (hk : k = 13) : S18_f k + S18_f (k+1) = 32 := by
  have a1 := S18_a12 k hk
  have a2 := S18_a13 (k+1) (by omega)
  omega

lemma S18_s13 (k : ℕ) (hk : k = 14) : S18_f k + S18_f (k+1) = 30 := by
  have a1 := S18_a13 k hk
  have a2 := S18_a14 (k+1) (by omega)
  omega

lemma S18_s14 (k : ℕ) (hk : k = 15) : S18_f k + S18_f (k+1) = 15 := by
  have a1 := S18_a14 k hk
  have a2 := S18_a15 (k+1) (by omega)
  omega

lemma S18_s15 (k : ℕ) (hk : k = 16) : S18_f k + S18_f (k+1) = 10 := by
  have a1 := S18_a15 k hk
  have a2 := S18_a16 (k+1) (by omega)
  omega

lemma S18_s16 (k : ℕ) (hk : k = 17) : S18_f k + S18_f (k+1) = 15 := by
  have a1 := S18_a16 k hk
  have a2 := S18_a17 (k+1) (by omega)
  omega

lemma S18_map (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 18) :
    1 ≤ S18_f k ∧ S18_f k ≤ 18 := by
  by_cases c0 : k < 2
  · have a1 := S18_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S18_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S18_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S18_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S18_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S18_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S18_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S18_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S18_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S18_a9 k (by omega)
    omega
  by_cases c10 : k < 12
  · have a1 := S18_a10 k (by omega)
    omega
  by_cases c11 : k < 13
  · have a1 := S18_a11 k (by omega)
    omega
  by_cases c12 : k < 14
  · have a1 := S18_a12 k (by omega)
    omega
  by_cases c13 : k < 15
  · have a1 := S18_a13 k (by omega)
    omega
  by_cases c14 : k < 16
  · have a1 := S18_a14 k (by omega)
    omega
  by_cases c15 : k < 17
  · have a1 := S18_a15 k (by omega)
    omega
  by_cases c16 : k < 18
  · have a1 := S18_a16 k (by omega)
    omega
  have a1 := S18_a17 k (by omega)
  omega

lemma S18_first (k : ℕ) (hk : k = 1) : S18_f k = 3 := by
  by_cases c0 : k < 2
  · have a1 := S18_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S18_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S18_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S18_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S18_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S18_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S18_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S18_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S18_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S18_a9 k (by omega)
    omega
  by_cases c10 : k < 12
  · have a1 := S18_a10 k (by omega)
    omega
  by_cases c11 : k < 13
  · have a1 := S18_a11 k (by omega)
    omega
  by_cases c12 : k < 14
  · have a1 := S18_a12 k (by omega)
    omega
  by_cases c13 : k < 15
  · have a1 := S18_a13 k (by omega)
    omega
  by_cases c14 : k < 16
  · have a1 := S18_a14 k (by omega)
    omega
  by_cases c15 : k < 17
  · have a1 := S18_a15 k (by omega)
    omega
  by_cases c16 : k < 18
  · have a1 := S18_a16 k (by omega)
    omega
  have a1 := S18_a17 k (by omega)
  omega

lemma S18_ends : S18_f 1 < S18_f (18) := by
  have a1 := S18_first 1 rfl
  have a2 := S18_a17 (18) rfl
  omega

lemma S18_surj (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 18) :
    ∃ k, 1 ≤ k ∧ k ≤ 18 ∧ S18_f k = y := by
  by_cases d0 : y < 1
  · omega
  by_cases d1 : y < 2
  · refine ⟨12, by omega, by omega, ?_⟩
    have a1 := S18_a11 (12) rfl
    omega
  by_cases d2 : y < 3
  · refine ⟨16, by omega, by omega, ?_⟩
    have a1 := S18_a15 (16) rfl
    omega
  by_cases d3 : y < 4
  · refine ⟨1, by omega, by omega, ?_⟩
    have a1 := S18_a0 (1) rfl
    omega
  by_cases d4 : y < 5
  · refine ⟨6, by omega, by omega, ?_⟩
    have a1 := S18_a5 (6) rfl
    omega
  by_cases d5 : y < 6
  · refine ⟨8, by omega, by omega, ?_⟩
    have a1 := S18_a7 (8) rfl
    omega
  by_cases d6 : y < 7
  · refine ⟨10, by omega, by omega, ?_⟩
    have a1 := S18_a9 (10) rfl
    omega
  by_cases d7 : y < 8
  · refine ⟨18, by omega, by omega, ?_⟩
    have a1 := S18_a17 (18) rfl
    omega
  by_cases d8 : y < 9
  · refine ⟨17, by omega, by omega, ?_⟩
    have a1 := S18_a16 (17) rfl
    omega
  by_cases d9 : y < 10
  · refine ⟨11, by omega, by omega, ?_⟩
    have a1 := S18_a10 (11) rfl
    omega
  by_cases d10 : y < 11
  · refine ⟨9, by omega, by omega, ?_⟩
    have a1 := S18_a8 (9) rfl
    omega
  by_cases d11 : y < 12
  · refine ⟨7, by omega, by omega, ?_⟩
    have a1 := S18_a6 (7) rfl
    omega
  by_cases d12 : y < 13
  · refine ⟨2, by omega, by omega, ?_⟩
    have a1 := S18_a1 (2) rfl
    omega
  by_cases d13 : y < 14
  · refine ⟨15, by omega, by omega, ?_⟩
    have a1 := S18_a14 (15) rfl
    omega
  by_cases d14 : y < 15
  · refine ⟨4, by omega, by omega, ?_⟩
    have a1 := S18_a3 (4) rfl
    omega
  by_cases d15 : y < 16
  · refine ⟨13, by omega, by omega, ?_⟩
    have a1 := S18_a12 (13) rfl
    omega
  by_cases d16 : y < 17
  · refine ⟨5, by omega, by omega, ?_⟩
    have a1 := S18_a4 (5) rfl
    omega
  by_cases d17 : y < 18
  · refine ⟨14, by omega, by omega, ?_⟩
    have a1 := S18_a13 (14) rfl
    omega
  refine ⟨3, by omega, by omega, ?_⟩
  have a1 := S18_a2 (3) rfl
  omega

def S18_g (k : ℕ) : ℚ := (1:ℚ) / ((S18_f k : ℚ) + (S18_f (k+1) : ℚ))

lemma S18_p0 : ∑ k ∈ Finset.Ico (1) (2), S18_g k = (1:ℚ) / ((15 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S18_g (1) (2) (by omega)]
  unfold S18_g
  rw [← Nat.cast_add, S18_s0 (1) rfl]

lemma S18_p1 : ∑ k ∈ Finset.Ico (2) (3), S18_g k = (1:ℚ) / ((30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S18_g (2) (3) (by omega)]
  unfold S18_g
  rw [← Nat.cast_add, S18_s1 (2) rfl]

lemma S18_p2 : ∑ k ∈ Finset.Ico (3) (4), S18_g k = (1:ℚ) / ((32 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S18_g (3) (4) (by omega)]
  unfold S18_g
  rw [← Nat.cast_add, S18_s2 (3) rfl]

lemma S18_p3 : ∑ k ∈ Finset.Ico (4) (5), S18_g k = (1:ℚ) / ((30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S18_g (4) (5) (by omega)]
  unfold S18_g
  rw [← Nat.cast_add, S18_s3 (4) rfl]

lemma S18_p4 : ∑ k ∈ Finset.Ico (5) (6), S18_g k = (1:ℚ) / ((20 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S18_g (5) (6) (by omega)]
  unfold S18_g
  rw [← Nat.cast_add, S18_s4 (5) rfl]

lemma S18_p5 : ∑ k ∈ Finset.Ico (6) (7), S18_g k = (1:ℚ) / ((15 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S18_g (6) (7) (by omega)]
  unfold S18_g
  rw [← Nat.cast_add, S18_s5 (6) rfl]

lemma S18_p6 : ∑ k ∈ Finset.Ico (7) (8), S18_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S18_g (7) (8) (by omega)]
  unfold S18_g
  rw [← Nat.cast_add, S18_s6 (7) rfl]

lemma S18_p7 : ∑ k ∈ Finset.Ico (8) (9), S18_g k = (1:ℚ) / ((15 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S18_g (8) (9) (by omega)]
  unfold S18_g
  rw [← Nat.cast_add, S18_s7 (8) rfl]

lemma S18_p8 : ∑ k ∈ Finset.Ico (9) (10), S18_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S18_g (9) (10) (by omega)]
  unfold S18_g
  rw [← Nat.cast_add, S18_s8 (9) rfl]

lemma S18_p9 : ∑ k ∈ Finset.Ico (10) (11), S18_g k = (1:ℚ) / ((15 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S18_g (10) (11) (by omega)]
  unfold S18_g
  rw [← Nat.cast_add, S18_s9 (10) rfl]

lemma S18_p10 : ∑ k ∈ Finset.Ico (11) (12), S18_g k = (1:ℚ) / ((10 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S18_g (11) (12) (by omega)]
  unfold S18_g
  rw [← Nat.cast_add, S18_s10 (11) rfl]

lemma S18_p11 : ∑ k ∈ Finset.Ico (12) (13), S18_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S18_g (12) (13) (by omega)]
  unfold S18_g
  rw [← Nat.cast_add, S18_s11 (12) rfl]

lemma S18_p12 : ∑ k ∈ Finset.Ico (13) (14), S18_g k = (1:ℚ) / ((32 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S18_g (13) (14) (by omega)]
  unfold S18_g
  rw [← Nat.cast_add, S18_s12 (13) rfl]

lemma S18_p13 : ∑ k ∈ Finset.Ico (14) (15), S18_g k = (1:ℚ) / ((30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S18_g (14) (15) (by omega)]
  unfold S18_g
  rw [← Nat.cast_add, S18_s13 (14) rfl]

lemma S18_p14 : ∑ k ∈ Finset.Ico (15) (16), S18_g k = (1:ℚ) / ((15 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S18_g (15) (16) (by omega)]
  unfold S18_g
  rw [← Nat.cast_add, S18_s14 (15) rfl]

lemma S18_p15 : ∑ k ∈ Finset.Ico (16) (17), S18_g k = (1:ℚ) / ((10 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S18_g (16) (17) (by omega)]
  unfold S18_g
  rw [← Nat.cast_add, S18_s15 (16) rfl]

lemma S18_p16 : ∑ k ∈ Finset.Ico (17) (18), S18_g k = (1:ℚ) / ((15 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S18_g (17) (18) (by omega)]
  unfold S18_g
  rw [← Nat.cast_add, S18_s16 (17) rfl]

lemma S18_d0 : ∑ k ∈ Finset.Ico (1) (7), S18_g k = (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((32 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) := by
  have c1 := Finset.sum_Ico_consecutive S18_g (show (1) ≤ (2) by omega) (show (2) ≤ (3) by omega)
  have c2 := Finset.sum_Ico_consecutive S18_g (show (1) ≤ (3) by omega) (show (3) ≤ (4) by omega)
  have c3 := Finset.sum_Ico_consecutive S18_g (show (1) ≤ (4) by omega) (show (4) ≤ (5) by omega)
  have c4 := Finset.sum_Ico_consecutive S18_g (show (1) ≤ (5) by omega) (show (5) ≤ (6) by omega)
  have c5 := Finset.sum_Ico_consecutive S18_g (show (1) ≤ (6) by omega) (show (6) ≤ (7) by omega)
  rw [← c5, ← c4, ← c3, ← c2, ← c1, S18_p0, S18_p1, S18_p2, S18_p3, S18_p4, S18_p5]

lemma S18_d6 : ∑ k ∈ Finset.Ico (1) (13), S18_g k = (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((32 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) := by
  have c6 := Finset.sum_Ico_consecutive S18_g (show (1) ≤ (7) by omega) (show (7) ≤ (8) by omega)
  have c7 := Finset.sum_Ico_consecutive S18_g (show (1) ≤ (8) by omega) (show (8) ≤ (9) by omega)
  have c8 := Finset.sum_Ico_consecutive S18_g (show (1) ≤ (9) by omega) (show (9) ≤ (10) by omega)
  have c9 := Finset.sum_Ico_consecutive S18_g (show (1) ≤ (10) by omega) (show (10) ≤ (11) by omega)
  have c10 := Finset.sum_Ico_consecutive S18_g (show (1) ≤ (11) by omega) (show (11) ≤ (12) by omega)
  have c11 := Finset.sum_Ico_consecutive S18_g (show (1) ≤ (12) by omega) (show (12) ≤ (13) by omega)
  rw [← c11, ← c10, ← c9, ← c8, ← c7, ← c6, S18_d0, S18_p6, S18_p7, S18_p8, S18_p9, S18_p10, S18_p11]

lemma S18_d12 : ∑ k ∈ Finset.Ico (1) (18), S18_g k = (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((32 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((32 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) := by
  have c12 := Finset.sum_Ico_consecutive S18_g (show (1) ≤ (13) by omega) (show (13) ≤ (14) by omega)
  have c13 := Finset.sum_Ico_consecutive S18_g (show (1) ≤ (14) by omega) (show (14) ≤ (15) by omega)
  have c14 := Finset.sum_Ico_consecutive S18_g (show (1) ≤ (15) by omega) (show (15) ≤ (16) by omega)
  have c15 := Finset.sum_Ico_consecutive S18_g (show (1) ≤ (16) by omega) (show (16) ≤ (17) by omega)
  have c16 := Finset.sum_Ico_consecutive S18_g (show (1) ≤ (17) by omega) (show (17) ≤ (18) by omega)
  rw [← c16, ← c15, ← c14, ← c13, ← c12, S18_d6, S18_p12, S18_p13, S18_p14, S18_p15, S18_p16]

lemma S18_id : (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((32 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((20 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((32 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((10 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) = 1 := by
  push_cast
  norm_num

lemma S18_sum : ∑ k ∈ Finset.Ico 1 (18), S18_g k = 1 := by
  rw [S18_d12]
  exact S18_id

theorem S18_main : A322070.Good (18) :=
  A322070.finish (18) (S18_f) (S18_map) (S18_surj) (S18_ends) (S18_sum)

def S19_f (k : ℕ) : ℕ :=
    if k < 2 then 3 else
    if k < 3 then 15 else
    if k < 4 then 13 else
    if k < 5 then 1 else
    if k < 6 then 12 else
    if k < 7 then 6 else
    if k < 8 then 7 else
    if k < 9 then 19 else
    if k < 10 then 17 else
    if k < 11 then 11 else
    if k < 12 then 2 else
    if k < 13 then 16 else
    if k < 14 then 10 else
    if k < 15 then 18 else
    if k < 16 then 8 else
    if k < 17 then 5 else
    if k < 18 then 9 else
    if k < 19 then 4 else
    14

lemma S19_a0 (k : ℕ) (hk : k = 1) : S19_f k = 3 := by
  unfold S19_f
  rw [if_pos (show k < 2 by omega)]

lemma S19_a1 (k : ℕ) (hk : k = 2) : S19_f k = 15 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 3 by omega)]

lemma S19_a2 (k : ℕ) (hk : k = 3) : S19_f k = 13 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_pos (show k < 4 by omega)]

lemma S19_a3 (k : ℕ) (hk : k = 4) : S19_f k = 1 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_pos (show k < 5 by omega)]

lemma S19_a4 (k : ℕ) (hk : k = 5) : S19_f k = 12 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_pos (show k < 6 by omega)]

lemma S19_a5 (k : ℕ) (hk : k = 6) : S19_f k = 6 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 7 by omega)]

lemma S19_a6 (k : ℕ) (hk : k = 7) : S19_f k = 7 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_pos (show k < 8 by omega)]

lemma S19_a7 (k : ℕ) (hk : k = 8) : S19_f k = 19 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_pos (show k < 9 by omega)]

lemma S19_a8 (k : ℕ) (hk : k = 9) : S19_f k = 17 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_pos (show k < 10 by omega)]

lemma S19_a9 (k : ℕ) (hk : k = 10) : S19_f k = 11 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_pos (show k < 11 by omega)]

lemma S19_a10 (k : ℕ) (hk : k = 11) : S19_f k = 2 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_pos (show k < 12 by omega)]

lemma S19_a11 (k : ℕ) (hk : k = 12) : S19_f k = 16 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_pos (show k < 13 by omega)]

lemma S19_a12 (k : ℕ) (hk : k = 13) : S19_f k = 10 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_pos (show k < 14 by omega)]

lemma S19_a13 (k : ℕ) (hk : k = 14) : S19_f k = 18 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_pos (show k < 15 by omega)]

lemma S19_a14 (k : ℕ) (hk : k = 15) : S19_f k = 8 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_pos (show k < 16 by omega)]

lemma S19_a15 (k : ℕ) (hk : k = 16) : S19_f k = 5 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_pos (show k < 17 by omega)]

lemma S19_a16 (k : ℕ) (hk : k = 17) : S19_f k = 9 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_pos (show k < 18 by omega)]

lemma S19_a17 (k : ℕ) (hk : k = 18) : S19_f k = 4 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_neg (show ¬ (k < 18) by omega), if_pos (show k < 19 by omega)]

lemma S19_a18 (k : ℕ) (hk : k = 19) : S19_f k = 14 := by
  unfold S19_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_neg (show ¬ (k < 18) by omega), if_neg (show ¬ (k < 19) by omega)]

lemma S19_s0 (k : ℕ) (hk : k = 1) : S19_f k + S19_f (k+1) = 18 := by
  have a1 := S19_a0 k hk
  have a2 := S19_a1 (k+1) (by omega)
  omega

lemma S19_s1 (k : ℕ) (hk : k = 2) : S19_f k + S19_f (k+1) = 28 := by
  have a1 := S19_a1 k hk
  have a2 := S19_a2 (k+1) (by omega)
  omega

lemma S19_s2 (k : ℕ) (hk : k = 3) : S19_f k + S19_f (k+1) = 14 := by
  have a1 := S19_a2 k hk
  have a2 := S19_a3 (k+1) (by omega)
  omega

lemma S19_s3 (k : ℕ) (hk : k = 4) : S19_f k + S19_f (k+1) = 13 := by
  have a1 := S19_a3 k hk
  have a2 := S19_a4 (k+1) (by omega)
  omega

lemma S19_s4 (k : ℕ) (hk : k = 5) : S19_f k + S19_f (k+1) = 18 := by
  have a1 := S19_a4 k hk
  have a2 := S19_a5 (k+1) (by omega)
  omega

lemma S19_s5 (k : ℕ) (hk : k = 6) : S19_f k + S19_f (k+1) = 13 := by
  have a1 := S19_a5 k hk
  have a2 := S19_a6 (k+1) (by omega)
  omega

lemma S19_s6 (k : ℕ) (hk : k = 7) : S19_f k + S19_f (k+1) = 26 := by
  have a1 := S19_a6 k hk
  have a2 := S19_a7 (k+1) (by omega)
  omega

lemma S19_s7 (k : ℕ) (hk : k = 8) : S19_f k + S19_f (k+1) = 36 := by
  have a1 := S19_a7 k hk
  have a2 := S19_a8 (k+1) (by omega)
  omega

lemma S19_s8 (k : ℕ) (hk : k = 9) : S19_f k + S19_f (k+1) = 28 := by
  have a1 := S19_a8 k hk
  have a2 := S19_a9 (k+1) (by omega)
  omega

lemma S19_s9 (k : ℕ) (hk : k = 10) : S19_f k + S19_f (k+1) = 13 := by
  have a1 := S19_a9 k hk
  have a2 := S19_a10 (k+1) (by omega)
  omega

lemma S19_s10 (k : ℕ) (hk : k = 11) : S19_f k + S19_f (k+1) = 18 := by
  have a1 := S19_a10 k hk
  have a2 := S19_a11 (k+1) (by omega)
  omega

lemma S19_s11 (k : ℕ) (hk : k = 12) : S19_f k + S19_f (k+1) = 26 := by
  have a1 := S19_a11 k hk
  have a2 := S19_a12 (k+1) (by omega)
  omega

lemma S19_s12 (k : ℕ) (hk : k = 13) : S19_f k + S19_f (k+1) = 28 := by
  have a1 := S19_a12 k hk
  have a2 := S19_a13 (k+1) (by omega)
  omega

lemma S19_s13 (k : ℕ) (hk : k = 14) : S19_f k + S19_f (k+1) = 26 := by
  have a1 := S19_a13 k hk
  have a2 := S19_a14 (k+1) (by omega)
  omega

lemma S19_s14 (k : ℕ) (hk : k = 15) : S19_f k + S19_f (k+1) = 13 := by
  have a1 := S19_a14 k hk
  have a2 := S19_a15 (k+1) (by omega)
  omega

lemma S19_s15 (k : ℕ) (hk : k = 16) : S19_f k + S19_f (k+1) = 14 := by
  have a1 := S19_a15 k hk
  have a2 := S19_a16 (k+1) (by omega)
  omega

lemma S19_s16 (k : ℕ) (hk : k = 17) : S19_f k + S19_f (k+1) = 13 := by
  have a1 := S19_a16 k hk
  have a2 := S19_a17 (k+1) (by omega)
  omega

lemma S19_s17 (k : ℕ) (hk : k = 18) : S19_f k + S19_f (k+1) = 18 := by
  have a1 := S19_a17 k hk
  have a2 := S19_a18 (k+1) (by omega)
  omega

lemma S19_map (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 19) :
    1 ≤ S19_f k ∧ S19_f k ≤ 19 := by
  by_cases c0 : k < 2
  · have a1 := S19_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S19_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S19_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S19_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S19_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S19_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S19_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S19_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S19_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S19_a9 k (by omega)
    omega
  by_cases c10 : k < 12
  · have a1 := S19_a10 k (by omega)
    omega
  by_cases c11 : k < 13
  · have a1 := S19_a11 k (by omega)
    omega
  by_cases c12 : k < 14
  · have a1 := S19_a12 k (by omega)
    omega
  by_cases c13 : k < 15
  · have a1 := S19_a13 k (by omega)
    omega
  by_cases c14 : k < 16
  · have a1 := S19_a14 k (by omega)
    omega
  by_cases c15 : k < 17
  · have a1 := S19_a15 k (by omega)
    omega
  by_cases c16 : k < 18
  · have a1 := S19_a16 k (by omega)
    omega
  by_cases c17 : k < 19
  · have a1 := S19_a17 k (by omega)
    omega
  have a1 := S19_a18 k (by omega)
  omega

lemma S19_first (k : ℕ) (hk : k = 1) : S19_f k = 3 := by
  by_cases c0 : k < 2
  · have a1 := S19_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S19_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S19_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S19_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S19_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S19_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S19_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S19_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S19_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S19_a9 k (by omega)
    omega
  by_cases c10 : k < 12
  · have a1 := S19_a10 k (by omega)
    omega
  by_cases c11 : k < 13
  · have a1 := S19_a11 k (by omega)
    omega
  by_cases c12 : k < 14
  · have a1 := S19_a12 k (by omega)
    omega
  by_cases c13 : k < 15
  · have a1 := S19_a13 k (by omega)
    omega
  by_cases c14 : k < 16
  · have a1 := S19_a14 k (by omega)
    omega
  by_cases c15 : k < 17
  · have a1 := S19_a15 k (by omega)
    omega
  by_cases c16 : k < 18
  · have a1 := S19_a16 k (by omega)
    omega
  by_cases c17 : k < 19
  · have a1 := S19_a17 k (by omega)
    omega
  have a1 := S19_a18 k (by omega)
  omega

lemma S19_ends : S19_f 1 < S19_f (19) := by
  have a1 := S19_first 1 rfl
  have a2 := S19_a18 (19) rfl
  omega

lemma S19_surj (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 19) :
    ∃ k, 1 ≤ k ∧ k ≤ 19 ∧ S19_f k = y := by
  by_cases d0 : y < 1
  · omega
  by_cases d1 : y < 2
  · refine ⟨4, by omega, by omega, ?_⟩
    have a1 := S19_a3 (4) rfl
    omega
  by_cases d2 : y < 3
  · refine ⟨11, by omega, by omega, ?_⟩
    have a1 := S19_a10 (11) rfl
    omega
  by_cases d3 : y < 4
  · refine ⟨1, by omega, by omega, ?_⟩
    have a1 := S19_a0 (1) rfl
    omega
  by_cases d4 : y < 5
  · refine ⟨18, by omega, by omega, ?_⟩
    have a1 := S19_a17 (18) rfl
    omega
  by_cases d5 : y < 6
  · refine ⟨16, by omega, by omega, ?_⟩
    have a1 := S19_a15 (16) rfl
    omega
  by_cases d6 : y < 7
  · refine ⟨6, by omega, by omega, ?_⟩
    have a1 := S19_a5 (6) rfl
    omega
  by_cases d7 : y < 8
  · refine ⟨7, by omega, by omega, ?_⟩
    have a1 := S19_a6 (7) rfl
    omega
  by_cases d8 : y < 9
  · refine ⟨15, by omega, by omega, ?_⟩
    have a1 := S19_a14 (15) rfl
    omega
  by_cases d9 : y < 10
  · refine ⟨17, by omega, by omega, ?_⟩
    have a1 := S19_a16 (17) rfl
    omega
  by_cases d10 : y < 11
  · refine ⟨13, by omega, by omega, ?_⟩
    have a1 := S19_a12 (13) rfl
    omega
  by_cases d11 : y < 12
  · refine ⟨10, by omega, by omega, ?_⟩
    have a1 := S19_a9 (10) rfl
    omega
  by_cases d12 : y < 13
  · refine ⟨5, by omega, by omega, ?_⟩
    have a1 := S19_a4 (5) rfl
    omega
  by_cases d13 : y < 14
  · refine ⟨3, by omega, by omega, ?_⟩
    have a1 := S19_a2 (3) rfl
    omega
  by_cases d14 : y < 15
  · refine ⟨19, by omega, by omega, ?_⟩
    have a1 := S19_a18 (19) rfl
    omega
  by_cases d15 : y < 16
  · refine ⟨2, by omega, by omega, ?_⟩
    have a1 := S19_a1 (2) rfl
    omega
  by_cases d16 : y < 17
  · refine ⟨12, by omega, by omega, ?_⟩
    have a1 := S19_a11 (12) rfl
    omega
  by_cases d17 : y < 18
  · refine ⟨9, by omega, by omega, ?_⟩
    have a1 := S19_a8 (9) rfl
    omega
  by_cases d18 : y < 19
  · refine ⟨14, by omega, by omega, ?_⟩
    have a1 := S19_a13 (14) rfl
    omega
  refine ⟨8, by omega, by omega, ?_⟩
  have a1 := S19_a7 (8) rfl
  omega

def S19_g (k : ℕ) : ℚ := (1:ℚ) / ((S19_f k : ℚ) + (S19_f (k+1) : ℚ))

lemma S19_p0 : ∑ k ∈ Finset.Ico (1) (2), S19_g k = (1:ℚ) / ((18 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (1) (2) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s0 (1) rfl]

lemma S19_p1 : ∑ k ∈ Finset.Ico (2) (3), S19_g k = (1:ℚ) / ((28 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (2) (3) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s1 (2) rfl]

lemma S19_p2 : ∑ k ∈ Finset.Ico (3) (4), S19_g k = (1:ℚ) / ((14 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (3) (4) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s2 (3) rfl]

lemma S19_p3 : ∑ k ∈ Finset.Ico (4) (5), S19_g k = (1:ℚ) / ((13 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (4) (5) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s3 (4) rfl]

lemma S19_p4 : ∑ k ∈ Finset.Ico (5) (6), S19_g k = (1:ℚ) / ((18 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (5) (6) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s4 (5) rfl]

lemma S19_p5 : ∑ k ∈ Finset.Ico (6) (7), S19_g k = (1:ℚ) / ((13 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (6) (7) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s5 (6) rfl]

lemma S19_p6 : ∑ k ∈ Finset.Ico (7) (8), S19_g k = (1:ℚ) / ((26 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (7) (8) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s6 (7) rfl]

lemma S19_p7 : ∑ k ∈ Finset.Ico (8) (9), S19_g k = (1:ℚ) / ((36 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (8) (9) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s7 (8) rfl]

lemma S19_p8 : ∑ k ∈ Finset.Ico (9) (10), S19_g k = (1:ℚ) / ((28 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (9) (10) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s8 (9) rfl]

lemma S19_p9 : ∑ k ∈ Finset.Ico (10) (11), S19_g k = (1:ℚ) / ((13 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (10) (11) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s9 (10) rfl]

lemma S19_p10 : ∑ k ∈ Finset.Ico (11) (12), S19_g k = (1:ℚ) / ((18 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (11) (12) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s10 (11) rfl]

lemma S19_p11 : ∑ k ∈ Finset.Ico (12) (13), S19_g k = (1:ℚ) / ((26 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (12) (13) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s11 (12) rfl]

lemma S19_p12 : ∑ k ∈ Finset.Ico (13) (14), S19_g k = (1:ℚ) / ((28 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (13) (14) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s12 (13) rfl]

lemma S19_p13 : ∑ k ∈ Finset.Ico (14) (15), S19_g k = (1:ℚ) / ((26 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (14) (15) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s13 (14) rfl]

lemma S19_p14 : ∑ k ∈ Finset.Ico (15) (16), S19_g k = (1:ℚ) / ((13 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (15) (16) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s14 (15) rfl]

lemma S19_p15 : ∑ k ∈ Finset.Ico (16) (17), S19_g k = (1:ℚ) / ((14 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (16) (17) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s15 (16) rfl]

lemma S19_p16 : ∑ k ∈ Finset.Ico (17) (18), S19_g k = (1:ℚ) / ((13 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (17) (18) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s16 (17) rfl]

lemma S19_p17 : ∑ k ∈ Finset.Ico (18) (19), S19_g k = (1:ℚ) / ((18 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S19_g (18) (19) (by omega)]
  unfold S19_g
  rw [← Nat.cast_add, S19_s17 (18) rfl]

lemma S19_d0 : ∑ k ∈ Finset.Ico (1) (7), S19_g k = (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) + (1:ℚ) / ((14 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) := by
  have c1 := Finset.sum_Ico_consecutive S19_g (show (1) ≤ (2) by omega) (show (2) ≤ (3) by omega)
  have c2 := Finset.sum_Ico_consecutive S19_g (show (1) ≤ (3) by omega) (show (3) ≤ (4) by omega)
  have c3 := Finset.sum_Ico_consecutive S19_g (show (1) ≤ (4) by omega) (show (4) ≤ (5) by omega)
  have c4 := Finset.sum_Ico_consecutive S19_g (show (1) ≤ (5) by omega) (show (5) ≤ (6) by omega)
  have c5 := Finset.sum_Ico_consecutive S19_g (show (1) ≤ (6) by omega) (show (6) ≤ (7) by omega)
  rw [← c5, ← c4, ← c3, ← c2, ← c1, S19_p0, S19_p1, S19_p2, S19_p3, S19_p4, S19_p5]

lemma S19_d6 : ∑ k ∈ Finset.Ico (1) (13), S19_g k = (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) + (1:ℚ) / ((14 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((36 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) := by
  have c6 := Finset.sum_Ico_consecutive S19_g (show (1) ≤ (7) by omega) (show (7) ≤ (8) by omega)
  have c7 := Finset.sum_Ico_consecutive S19_g (show (1) ≤ (8) by omega) (show (8) ≤ (9) by omega)
  have c8 := Finset.sum_Ico_consecutive S19_g (show (1) ≤ (9) by omega) (show (9) ≤ (10) by omega)
  have c9 := Finset.sum_Ico_consecutive S19_g (show (1) ≤ (10) by omega) (show (10) ≤ (11) by omega)
  have c10 := Finset.sum_Ico_consecutive S19_g (show (1) ≤ (11) by omega) (show (11) ≤ (12) by omega)
  have c11 := Finset.sum_Ico_consecutive S19_g (show (1) ≤ (12) by omega) (show (12) ≤ (13) by omega)
  rw [← c11, ← c10, ← c9, ← c8, ← c7, ← c6, S19_d0, S19_p6, S19_p7, S19_p8, S19_p9, S19_p10, S19_p11]

lemma S19_d12 : ∑ k ∈ Finset.Ico (1) (19), S19_g k = (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) + (1:ℚ) / ((14 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((36 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((14 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) := by
  have c12 := Finset.sum_Ico_consecutive S19_g (show (1) ≤ (13) by omega) (show (13) ≤ (14) by omega)
  have c13 := Finset.sum_Ico_consecutive S19_g (show (1) ≤ (14) by omega) (show (14) ≤ (15) by omega)
  have c14 := Finset.sum_Ico_consecutive S19_g (show (1) ≤ (15) by omega) (show (15) ≤ (16) by omega)
  have c15 := Finset.sum_Ico_consecutive S19_g (show (1) ≤ (16) by omega) (show (16) ≤ (17) by omega)
  have c16 := Finset.sum_Ico_consecutive S19_g (show (1) ≤ (17) by omega) (show (17) ≤ (18) by omega)
  have c17 := Finset.sum_Ico_consecutive S19_g (show (1) ≤ (18) by omega) (show (18) ≤ (19) by omega)
  rw [← c17, ← c16, ← c15, ← c14, ← c13, ← c12, S19_d6, S19_p12, S19_p13, S19_p14, S19_p15, S19_p16, S19_p17]

lemma S19_id : (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) + (1:ℚ) / ((14 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((36 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((28 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((14 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((18 : ℕ) : ℚ) = 1 := by
  push_cast
  norm_num

lemma S19_sum : ∑ k ∈ Finset.Ico 1 (19), S19_g k = 1 := by
  rw [S19_d12]
  exact S19_id

theorem S19_main : A322070.Good (19) :=
  A322070.finish (19) (S19_f) (S19_map) (S19_surj) (S19_ends) (S19_sum)

def S21_f (k : ℕ) : ℕ :=
    if k < 2 then 10 else
    if k < 3 then 5 else
    if k < 4 then 19 else
    if k < 5 then 11 else
    if k < 6 then 4 else
    if k < 7 then 20 else
    if k < 8 then 12 else
    if k < 9 then 18 else
    if k < 10 then 6 else
    if k < 11 then 9 else
    if k < 12 then 21 else
    if k < 13 then 3 else
    if k < 14 then 13 else
    if k < 15 then 2 else
    if k < 16 then 14 else
    if k < 17 then 1 else
    if k < 18 then 15 else
    if k < 19 then 17 else
    if k < 20 then 7 else
    if k < 21 then 8 else
    16

lemma S21_a0 (k : ℕ) (hk : k = 1) : S21_f k = 10 := by
  unfold S21_f
  rw [if_pos (show k < 2 by omega)]

lemma S21_a1 (k : ℕ) (hk : k = 2) : S21_f k = 5 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 3 by omega)]

lemma S21_a2 (k : ℕ) (hk : k = 3) : S21_f k = 19 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_pos (show k < 4 by omega)]

lemma S21_a3 (k : ℕ) (hk : k = 4) : S21_f k = 11 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_pos (show k < 5 by omega)]

lemma S21_a4 (k : ℕ) (hk : k = 5) : S21_f k = 4 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_pos (show k < 6 by omega)]

lemma S21_a5 (k : ℕ) (hk : k = 6) : S21_f k = 20 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 7 by omega)]

lemma S21_a6 (k : ℕ) (hk : k = 7) : S21_f k = 12 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_pos (show k < 8 by omega)]

lemma S21_a7 (k : ℕ) (hk : k = 8) : S21_f k = 18 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_pos (show k < 9 by omega)]

lemma S21_a8 (k : ℕ) (hk : k = 9) : S21_f k = 6 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_pos (show k < 10 by omega)]

lemma S21_a9 (k : ℕ) (hk : k = 10) : S21_f k = 9 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_pos (show k < 11 by omega)]

lemma S21_a10 (k : ℕ) (hk : k = 11) : S21_f k = 21 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_pos (show k < 12 by omega)]

lemma S21_a11 (k : ℕ) (hk : k = 12) : S21_f k = 3 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_pos (show k < 13 by omega)]

lemma S21_a12 (k : ℕ) (hk : k = 13) : S21_f k = 13 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_pos (show k < 14 by omega)]

lemma S21_a13 (k : ℕ) (hk : k = 14) : S21_f k = 2 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_pos (show k < 15 by omega)]

lemma S21_a14 (k : ℕ) (hk : k = 15) : S21_f k = 14 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_pos (show k < 16 by omega)]

lemma S21_a15 (k : ℕ) (hk : k = 16) : S21_f k = 1 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_pos (show k < 17 by omega)]

lemma S21_a16 (k : ℕ) (hk : k = 17) : S21_f k = 15 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_pos (show k < 18 by omega)]

lemma S21_a17 (k : ℕ) (hk : k = 18) : S21_f k = 17 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_neg (show ¬ (k < 18) by omega), if_pos (show k < 19 by omega)]

lemma S21_a18 (k : ℕ) (hk : k = 19) : S21_f k = 7 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_neg (show ¬ (k < 18) by omega), if_neg (show ¬ (k < 19) by omega), if_pos (show k < 20 by omega)]

lemma S21_a19 (k : ℕ) (hk : k = 20) : S21_f k = 8 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_neg (show ¬ (k < 18) by omega), if_neg (show ¬ (k < 19) by omega), if_neg (show ¬ (k < 20) by omega), if_pos (show k < 21 by omega)]

lemma S21_a20 (k : ℕ) (hk : k = 21) : S21_f k = 16 := by
  unfold S21_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_neg (show ¬ (k < 18) by omega), if_neg (show ¬ (k < 19) by omega), if_neg (show ¬ (k < 20) by omega), if_neg (show ¬ (k < 21) by omega)]

lemma S21_s0 (k : ℕ) (hk : k = 1) : S21_f k + S21_f (k+1) = 15 := by
  have a1 := S21_a0 k hk
  have a2 := S21_a1 (k+1) (by omega)
  omega

lemma S21_s1 (k : ℕ) (hk : k = 2) : S21_f k + S21_f (k+1) = 24 := by
  have a1 := S21_a1 k hk
  have a2 := S21_a2 (k+1) (by omega)
  omega

lemma S21_s2 (k : ℕ) (hk : k = 3) : S21_f k + S21_f (k+1) = 30 := by
  have a1 := S21_a2 k hk
  have a2 := S21_a3 (k+1) (by omega)
  omega

lemma S21_s3 (k : ℕ) (hk : k = 4) : S21_f k + S21_f (k+1) = 15 := by
  have a1 := S21_a3 k hk
  have a2 := S21_a4 (k+1) (by omega)
  omega

lemma S21_s4 (k : ℕ) (hk : k = 5) : S21_f k + S21_f (k+1) = 24 := by
  have a1 := S21_a4 k hk
  have a2 := S21_a5 (k+1) (by omega)
  omega

lemma S21_s5 (k : ℕ) (hk : k = 6) : S21_f k + S21_f (k+1) = 32 := by
  have a1 := S21_a5 k hk
  have a2 := S21_a6 (k+1) (by omega)
  omega

lemma S21_s6 (k : ℕ) (hk : k = 7) : S21_f k + S21_f (k+1) = 30 := by
  have a1 := S21_a6 k hk
  have a2 := S21_a7 (k+1) (by omega)
  omega

lemma S21_s7 (k : ℕ) (hk : k = 8) : S21_f k + S21_f (k+1) = 24 := by
  have a1 := S21_a7 k hk
  have a2 := S21_a8 (k+1) (by omega)
  omega

lemma S21_s8 (k : ℕ) (hk : k = 9) : S21_f k + S21_f (k+1) = 15 := by
  have a1 := S21_a8 k hk
  have a2 := S21_a9 (k+1) (by omega)
  omega

lemma S21_s9 (k : ℕ) (hk : k = 10) : S21_f k + S21_f (k+1) = 30 := by
  have a1 := S21_a9 k hk
  have a2 := S21_a10 (k+1) (by omega)
  omega

lemma S21_s10 (k : ℕ) (hk : k = 11) : S21_f k + S21_f (k+1) = 24 := by
  have a1 := S21_a10 k hk
  have a2 := S21_a11 (k+1) (by omega)
  omega

lemma S21_s11 (k : ℕ) (hk : k = 12) : S21_f k + S21_f (k+1) = 16 := by
  have a1 := S21_a11 k hk
  have a2 := S21_a12 (k+1) (by omega)
  omega

lemma S21_s12 (k : ℕ) (hk : k = 13) : S21_f k + S21_f (k+1) = 15 := by
  have a1 := S21_a12 k hk
  have a2 := S21_a13 (k+1) (by omega)
  omega

lemma S21_s13 (k : ℕ) (hk : k = 14) : S21_f k + S21_f (k+1) = 16 := by
  have a1 := S21_a13 k hk
  have a2 := S21_a14 (k+1) (by omega)
  omega

lemma S21_s14 (k : ℕ) (hk : k = 15) : S21_f k + S21_f (k+1) = 15 := by
  have a1 := S21_a14 k hk
  have a2 := S21_a15 (k+1) (by omega)
  omega

lemma S21_s15 (k : ℕ) (hk : k = 16) : S21_f k + S21_f (k+1) = 16 := by
  have a1 := S21_a15 k hk
  have a2 := S21_a16 (k+1) (by omega)
  omega

lemma S21_s16 (k : ℕ) (hk : k = 17) : S21_f k + S21_f (k+1) = 32 := by
  have a1 := S21_a16 k hk
  have a2 := S21_a17 (k+1) (by omega)
  omega

lemma S21_s17 (k : ℕ) (hk : k = 18) : S21_f k + S21_f (k+1) = 24 := by
  have a1 := S21_a17 k hk
  have a2 := S21_a18 (k+1) (by omega)
  omega

lemma S21_s18 (k : ℕ) (hk : k = 19) : S21_f k + S21_f (k+1) = 15 := by
  have a1 := S21_a18 k hk
  have a2 := S21_a19 (k+1) (by omega)
  omega

lemma S21_s19 (k : ℕ) (hk : k = 20) : S21_f k + S21_f (k+1) = 24 := by
  have a1 := S21_a19 k hk
  have a2 := S21_a20 (k+1) (by omega)
  omega

lemma S21_map (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 21) :
    1 ≤ S21_f k ∧ S21_f k ≤ 21 := by
  by_cases c0 : k < 2
  · have a1 := S21_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S21_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S21_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S21_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S21_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S21_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S21_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S21_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S21_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S21_a9 k (by omega)
    omega
  by_cases c10 : k < 12
  · have a1 := S21_a10 k (by omega)
    omega
  by_cases c11 : k < 13
  · have a1 := S21_a11 k (by omega)
    omega
  by_cases c12 : k < 14
  · have a1 := S21_a12 k (by omega)
    omega
  by_cases c13 : k < 15
  · have a1 := S21_a13 k (by omega)
    omega
  by_cases c14 : k < 16
  · have a1 := S21_a14 k (by omega)
    omega
  by_cases c15 : k < 17
  · have a1 := S21_a15 k (by omega)
    omega
  by_cases c16 : k < 18
  · have a1 := S21_a16 k (by omega)
    omega
  by_cases c17 : k < 19
  · have a1 := S21_a17 k (by omega)
    omega
  by_cases c18 : k < 20
  · have a1 := S21_a18 k (by omega)
    omega
  by_cases c19 : k < 21
  · have a1 := S21_a19 k (by omega)
    omega
  have a1 := S21_a20 k (by omega)
  omega

lemma S21_first (k : ℕ) (hk : k = 1) : S21_f k = 10 := by
  by_cases c0 : k < 2
  · have a1 := S21_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S21_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S21_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S21_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S21_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S21_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S21_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S21_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S21_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S21_a9 k (by omega)
    omega
  by_cases c10 : k < 12
  · have a1 := S21_a10 k (by omega)
    omega
  by_cases c11 : k < 13
  · have a1 := S21_a11 k (by omega)
    omega
  by_cases c12 : k < 14
  · have a1 := S21_a12 k (by omega)
    omega
  by_cases c13 : k < 15
  · have a1 := S21_a13 k (by omega)
    omega
  by_cases c14 : k < 16
  · have a1 := S21_a14 k (by omega)
    omega
  by_cases c15 : k < 17
  · have a1 := S21_a15 k (by omega)
    omega
  by_cases c16 : k < 18
  · have a1 := S21_a16 k (by omega)
    omega
  by_cases c17 : k < 19
  · have a1 := S21_a17 k (by omega)
    omega
  by_cases c18 : k < 20
  · have a1 := S21_a18 k (by omega)
    omega
  by_cases c19 : k < 21
  · have a1 := S21_a19 k (by omega)
    omega
  have a1 := S21_a20 k (by omega)
  omega

lemma S21_ends : S21_f 1 < S21_f (21) := by
  have a1 := S21_first 1 rfl
  have a2 := S21_a20 (21) rfl
  omega

lemma S21_surj (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 21) :
    ∃ k, 1 ≤ k ∧ k ≤ 21 ∧ S21_f k = y := by
  by_cases d0 : y < 1
  · omega
  by_cases d1 : y < 2
  · refine ⟨16, by omega, by omega, ?_⟩
    have a1 := S21_a15 (16) rfl
    omega
  by_cases d2 : y < 3
  · refine ⟨14, by omega, by omega, ?_⟩
    have a1 := S21_a13 (14) rfl
    omega
  by_cases d3 : y < 4
  · refine ⟨12, by omega, by omega, ?_⟩
    have a1 := S21_a11 (12) rfl
    omega
  by_cases d4 : y < 5
  · refine ⟨5, by omega, by omega, ?_⟩
    have a1 := S21_a4 (5) rfl
    omega
  by_cases d5 : y < 6
  · refine ⟨2, by omega, by omega, ?_⟩
    have a1 := S21_a1 (2) rfl
    omega
  by_cases d6 : y < 7
  · refine ⟨9, by omega, by omega, ?_⟩
    have a1 := S21_a8 (9) rfl
    omega
  by_cases d7 : y < 8
  · refine ⟨19, by omega, by omega, ?_⟩
    have a1 := S21_a18 (19) rfl
    omega
  by_cases d8 : y < 9
  · refine ⟨20, by omega, by omega, ?_⟩
    have a1 := S21_a19 (20) rfl
    omega
  by_cases d9 : y < 10
  · refine ⟨10, by omega, by omega, ?_⟩
    have a1 := S21_a9 (10) rfl
    omega
  by_cases d10 : y < 11
  · refine ⟨1, by omega, by omega, ?_⟩
    have a1 := S21_a0 (1) rfl
    omega
  by_cases d11 : y < 12
  · refine ⟨4, by omega, by omega, ?_⟩
    have a1 := S21_a3 (4) rfl
    omega
  by_cases d12 : y < 13
  · refine ⟨7, by omega, by omega, ?_⟩
    have a1 := S21_a6 (7) rfl
    omega
  by_cases d13 : y < 14
  · refine ⟨13, by omega, by omega, ?_⟩
    have a1 := S21_a12 (13) rfl
    omega
  by_cases d14 : y < 15
  · refine ⟨15, by omega, by omega, ?_⟩
    have a1 := S21_a14 (15) rfl
    omega
  by_cases d15 : y < 16
  · refine ⟨17, by omega, by omega, ?_⟩
    have a1 := S21_a16 (17) rfl
    omega
  by_cases d16 : y < 17
  · refine ⟨21, by omega, by omega, ?_⟩
    have a1 := S21_a20 (21) rfl
    omega
  by_cases d17 : y < 18
  · refine ⟨18, by omega, by omega, ?_⟩
    have a1 := S21_a17 (18) rfl
    omega
  by_cases d18 : y < 19
  · refine ⟨8, by omega, by omega, ?_⟩
    have a1 := S21_a7 (8) rfl
    omega
  by_cases d19 : y < 20
  · refine ⟨3, by omega, by omega, ?_⟩
    have a1 := S21_a2 (3) rfl
    omega
  by_cases d20 : y < 21
  · refine ⟨6, by omega, by omega, ?_⟩
    have a1 := S21_a5 (6) rfl
    omega
  refine ⟨11, by omega, by omega, ?_⟩
  have a1 := S21_a10 (11) rfl
  omega

def S21_g (k : ℕ) : ℚ := (1:ℚ) / ((S21_f k : ℚ) + (S21_f (k+1) : ℚ))

lemma S21_p0 : ∑ k ∈ Finset.Ico (1) (2), S21_g k = (1:ℚ) / ((15 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (1) (2) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s0 (1) rfl]

lemma S21_p1 : ∑ k ∈ Finset.Ico (2) (3), S21_g k = (1:ℚ) / ((24 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (2) (3) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s1 (2) rfl]

lemma S21_p2 : ∑ k ∈ Finset.Ico (3) (4), S21_g k = (1:ℚ) / ((30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (3) (4) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s2 (3) rfl]

lemma S21_p3 : ∑ k ∈ Finset.Ico (4) (5), S21_g k = (1:ℚ) / ((15 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (4) (5) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s3 (4) rfl]

lemma S21_p4 : ∑ k ∈ Finset.Ico (5) (6), S21_g k = (1:ℚ) / ((24 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (5) (6) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s4 (5) rfl]

lemma S21_p5 : ∑ k ∈ Finset.Ico (6) (7), S21_g k = (1:ℚ) / ((32 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (6) (7) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s5 (6) rfl]

lemma S21_p6 : ∑ k ∈ Finset.Ico (7) (8), S21_g k = (1:ℚ) / ((30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (7) (8) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s6 (7) rfl]

lemma S21_p7 : ∑ k ∈ Finset.Ico (8) (9), S21_g k = (1:ℚ) / ((24 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (8) (9) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s7 (8) rfl]

lemma S21_p8 : ∑ k ∈ Finset.Ico (9) (10), S21_g k = (1:ℚ) / ((15 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (9) (10) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s8 (9) rfl]

lemma S21_p9 : ∑ k ∈ Finset.Ico (10) (11), S21_g k = (1:ℚ) / ((30 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (10) (11) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s9 (10) rfl]

lemma S21_p10 : ∑ k ∈ Finset.Ico (11) (12), S21_g k = (1:ℚ) / ((24 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (11) (12) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s10 (11) rfl]

lemma S21_p11 : ∑ k ∈ Finset.Ico (12) (13), S21_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (12) (13) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s11 (12) rfl]

lemma S21_p12 : ∑ k ∈ Finset.Ico (13) (14), S21_g k = (1:ℚ) / ((15 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (13) (14) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s12 (13) rfl]

lemma S21_p13 : ∑ k ∈ Finset.Ico (14) (15), S21_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (14) (15) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s13 (14) rfl]

lemma S21_p14 : ∑ k ∈ Finset.Ico (15) (16), S21_g k = (1:ℚ) / ((15 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (15) (16) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s14 (15) rfl]

lemma S21_p15 : ∑ k ∈ Finset.Ico (16) (17), S21_g k = (1:ℚ) / ((16 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (16) (17) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s15 (16) rfl]

lemma S21_p16 : ∑ k ∈ Finset.Ico (17) (18), S21_g k = (1:ℚ) / ((32 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (17) (18) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s16 (17) rfl]

lemma S21_p17 : ∑ k ∈ Finset.Ico (18) (19), S21_g k = (1:ℚ) / ((24 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (18) (19) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s17 (18) rfl]

lemma S21_p18 : ∑ k ∈ Finset.Ico (19) (20), S21_g k = (1:ℚ) / ((15 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (19) (20) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s18 (19) rfl]

lemma S21_p19 : ∑ k ∈ Finset.Ico (20) (21), S21_g k = (1:ℚ) / ((24 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S21_g (20) (21) (by omega)]
  unfold S21_g
  rw [← Nat.cast_add, S21_s19 (20) rfl]

lemma S21_d0 : ∑ k ∈ Finset.Ico (1) (7), S21_g k = (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((32 : ℕ) : ℚ) := by
  have c1 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (2) by omega) (show (2) ≤ (3) by omega)
  have c2 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (3) by omega) (show (3) ≤ (4) by omega)
  have c3 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (4) by omega) (show (4) ≤ (5) by omega)
  have c4 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (5) by omega) (show (5) ≤ (6) by omega)
  have c5 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (6) by omega) (show (6) ≤ (7) by omega)
  rw [← c5, ← c4, ← c3, ← c2, ← c1, S21_p0, S21_p1, S21_p2, S21_p3, S21_p4, S21_p5]

lemma S21_d6 : ∑ k ∈ Finset.Ico (1) (13), S21_g k = (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((32 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) := by
  have c6 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (7) by omega) (show (7) ≤ (8) by omega)
  have c7 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (8) by omega) (show (8) ≤ (9) by omega)
  have c8 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (9) by omega) (show (9) ≤ (10) by omega)
  have c9 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (10) by omega) (show (10) ≤ (11) by omega)
  have c10 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (11) by omega) (show (11) ≤ (12) by omega)
  have c11 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (12) by omega) (show (12) ≤ (13) by omega)
  rw [← c11, ← c10, ← c9, ← c8, ← c7, ← c6, S21_d0, S21_p6, S21_p7, S21_p8, S21_p9, S21_p10, S21_p11]

lemma S21_d12 : ∑ k ∈ Finset.Ico (1) (19), S21_g k = (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((32 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((32 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) := by
  have c12 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (13) by omega) (show (13) ≤ (14) by omega)
  have c13 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (14) by omega) (show (14) ≤ (15) by omega)
  have c14 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (15) by omega) (show (15) ≤ (16) by omega)
  have c15 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (16) by omega) (show (16) ≤ (17) by omega)
  have c16 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (17) by omega) (show (17) ≤ (18) by omega)
  have c17 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (18) by omega) (show (18) ≤ (19) by omega)
  rw [← c17, ← c16, ← c15, ← c14, ← c13, ← c12, S21_d6, S21_p12, S21_p13, S21_p14, S21_p15, S21_p16, S21_p17]

lemma S21_d18 : ∑ k ∈ Finset.Ico (1) (21), S21_g k = (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((32 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((32 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) := by
  have c18 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (19) by omega) (show (19) ≤ (20) by omega)
  have c19 := Finset.sum_Ico_consecutive S21_g (show (1) ≤ (20) by omega) (show (20) ≤ (21) by omega)
  rw [← c19, ← c18, S21_d12, S21_p18, S21_p19]

lemma S21_id : (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((32 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((30 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((16 : ℕ) : ℚ) + (1:ℚ) / ((32 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((15 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) = 1 := by
  push_cast
  norm_num

lemma S21_sum : ∑ k ∈ Finset.Ico 1 (21), S21_g k = 1 := by
  rw [S21_d18]
  exact S21_id

theorem S21_main : A322070.Good (21) :=
  A322070.finish (21) (S21_f) (S21_map) (S21_surj) (S21_ends) (S21_sum)

def S25_f (k : ℕ) : ℕ :=
    if k < 2 then 5 else
    if k < 3 then 21 else
    if k < 4 then 23 else
    if k < 5 then 3 else
    if k < 6 then 19 else
    if k < 7 then 25 else
    if k < 8 then 1 else
    if k < 9 then 12 else
    if k < 10 then 14 else
    if k < 11 then 10 else
    if k < 12 then 16 else
    if k < 13 then 8 else
    if k < 14 then 18 else
    if k < 15 then 6 else
    if k < 16 then 20 else
    if k < 17 then 24 else
    if k < 18 then 2 else
    if k < 19 then 22 else
    if k < 20 then 4 else
    if k < 21 then 7 else
    if k < 22 then 17 else
    if k < 23 then 9 else
    if k < 24 then 13 else
    if k < 25 then 11 else
    15

lemma S25_a0 (k : ℕ) (hk : k = 1) : S25_f k = 5 := by
  unfold S25_f
  rw [if_pos (show k < 2 by omega)]

lemma S25_a1 (k : ℕ) (hk : k = 2) : S25_f k = 21 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_pos (show k < 3 by omega)]

lemma S25_a2 (k : ℕ) (hk : k = 3) : S25_f k = 23 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_pos (show k < 4 by omega)]

lemma S25_a3 (k : ℕ) (hk : k = 4) : S25_f k = 3 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_pos (show k < 5 by omega)]

lemma S25_a4 (k : ℕ) (hk : k = 5) : S25_f k = 19 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_pos (show k < 6 by omega)]

lemma S25_a5 (k : ℕ) (hk : k = 6) : S25_f k = 25 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_pos (show k < 7 by omega)]

lemma S25_a6 (k : ℕ) (hk : k = 7) : S25_f k = 1 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_pos (show k < 8 by omega)]

lemma S25_a7 (k : ℕ) (hk : k = 8) : S25_f k = 12 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_pos (show k < 9 by omega)]

lemma S25_a8 (k : ℕ) (hk : k = 9) : S25_f k = 14 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_pos (show k < 10 by omega)]

lemma S25_a9 (k : ℕ) (hk : k = 10) : S25_f k = 10 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_pos (show k < 11 by omega)]

lemma S25_a10 (k : ℕ) (hk : k = 11) : S25_f k = 16 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_pos (show k < 12 by omega)]

lemma S25_a11 (k : ℕ) (hk : k = 12) : S25_f k = 8 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_pos (show k < 13 by omega)]

lemma S25_a12 (k : ℕ) (hk : k = 13) : S25_f k = 18 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_pos (show k < 14 by omega)]

lemma S25_a13 (k : ℕ) (hk : k = 14) : S25_f k = 6 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_pos (show k < 15 by omega)]

lemma S25_a14 (k : ℕ) (hk : k = 15) : S25_f k = 20 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_pos (show k < 16 by omega)]

lemma S25_a15 (k : ℕ) (hk : k = 16) : S25_f k = 24 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_pos (show k < 17 by omega)]

lemma S25_a16 (k : ℕ) (hk : k = 17) : S25_f k = 2 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_pos (show k < 18 by omega)]

lemma S25_a17 (k : ℕ) (hk : k = 18) : S25_f k = 22 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_neg (show ¬ (k < 18) by omega), if_pos (show k < 19 by omega)]

lemma S25_a18 (k : ℕ) (hk : k = 19) : S25_f k = 4 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_neg (show ¬ (k < 18) by omega), if_neg (show ¬ (k < 19) by omega), if_pos (show k < 20 by omega)]

lemma S25_a19 (k : ℕ) (hk : k = 20) : S25_f k = 7 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_neg (show ¬ (k < 18) by omega), if_neg (show ¬ (k < 19) by omega), if_neg (show ¬ (k < 20) by omega), if_pos (show k < 21 by omega)]

lemma S25_a20 (k : ℕ) (hk : k = 21) : S25_f k = 17 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_neg (show ¬ (k < 18) by omega), if_neg (show ¬ (k < 19) by omega), if_neg (show ¬ (k < 20) by omega), if_neg (show ¬ (k < 21) by omega)]
  rw [if_pos (show k < 22 by omega)]

lemma S25_a21 (k : ℕ) (hk : k = 22) : S25_f k = 9 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_neg (show ¬ (k < 18) by omega), if_neg (show ¬ (k < 19) by omega), if_neg (show ¬ (k < 20) by omega), if_neg (show ¬ (k < 21) by omega)]
  rw [if_neg (show ¬ (k < 22) by omega), if_pos (show k < 23 by omega)]

lemma S25_a22 (k : ℕ) (hk : k = 23) : S25_f k = 13 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_neg (show ¬ (k < 18) by omega), if_neg (show ¬ (k < 19) by omega), if_neg (show ¬ (k < 20) by omega), if_neg (show ¬ (k < 21) by omega)]
  rw [if_neg (show ¬ (k < 22) by omega), if_neg (show ¬ (k < 23) by omega), if_pos (show k < 24 by omega)]

lemma S25_a23 (k : ℕ) (hk : k = 24) : S25_f k = 11 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_neg (show ¬ (k < 18) by omega), if_neg (show ¬ (k < 19) by omega), if_neg (show ¬ (k < 20) by omega), if_neg (show ¬ (k < 21) by omega)]
  rw [if_neg (show ¬ (k < 22) by omega), if_neg (show ¬ (k < 23) by omega), if_neg (show ¬ (k < 24) by omega), if_pos (show k < 25 by omega)]

lemma S25_a24 (k : ℕ) (hk : k = 25) : S25_f k = 15 := by
  unfold S25_f
  rw [if_neg (show ¬ (k < 2) by omega), if_neg (show ¬ (k < 3) by omega), if_neg (show ¬ (k < 4) by omega), if_neg (show ¬ (k < 5) by omega)]
  rw [if_neg (show ¬ (k < 6) by omega), if_neg (show ¬ (k < 7) by omega), if_neg (show ¬ (k < 8) by omega), if_neg (show ¬ (k < 9) by omega)]
  rw [if_neg (show ¬ (k < 10) by omega), if_neg (show ¬ (k < 11) by omega), if_neg (show ¬ (k < 12) by omega), if_neg (show ¬ (k < 13) by omega)]
  rw [if_neg (show ¬ (k < 14) by omega), if_neg (show ¬ (k < 15) by omega), if_neg (show ¬ (k < 16) by omega), if_neg (show ¬ (k < 17) by omega)]
  rw [if_neg (show ¬ (k < 18) by omega), if_neg (show ¬ (k < 19) by omega), if_neg (show ¬ (k < 20) by omega), if_neg (show ¬ (k < 21) by omega)]
  rw [if_neg (show ¬ (k < 22) by omega), if_neg (show ¬ (k < 23) by omega), if_neg (show ¬ (k < 24) by omega), if_neg (show ¬ (k < 25) by omega)]

lemma S25_s0 (k : ℕ) (hk : k = 1) : S25_f k + S25_f (k+1) = 26 := by
  have a1 := S25_a0 k hk
  have a2 := S25_a1 (k+1) (by omega)
  omega

lemma S25_s1 (k : ℕ) (hk : k = 2) : S25_f k + S25_f (k+1) = 44 := by
  have a1 := S25_a1 k hk
  have a2 := S25_a2 (k+1) (by omega)
  omega

lemma S25_s2 (k : ℕ) (hk : k = 3) : S25_f k + S25_f (k+1) = 26 := by
  have a1 := S25_a2 k hk
  have a2 := S25_a3 (k+1) (by omega)
  omega

lemma S25_s3 (k : ℕ) (hk : k = 4) : S25_f k + S25_f (k+1) = 22 := by
  have a1 := S25_a3 k hk
  have a2 := S25_a4 (k+1) (by omega)
  omega

lemma S25_s4 (k : ℕ) (hk : k = 5) : S25_f k + S25_f (k+1) = 44 := by
  have a1 := S25_a4 k hk
  have a2 := S25_a5 (k+1) (by omega)
  omega

lemma S25_s5 (k : ℕ) (hk : k = 6) : S25_f k + S25_f (k+1) = 26 := by
  have a1 := S25_a5 k hk
  have a2 := S25_a6 (k+1) (by omega)
  omega

lemma S25_s6 (k : ℕ) (hk : k = 7) : S25_f k + S25_f (k+1) = 13 := by
  have a1 := S25_a6 k hk
  have a2 := S25_a7 (k+1) (by omega)
  omega

lemma S25_s7 (k : ℕ) (hk : k = 8) : S25_f k + S25_f (k+1) = 26 := by
  have a1 := S25_a7 k hk
  have a2 := S25_a8 (k+1) (by omega)
  omega

lemma S25_s8 (k : ℕ) (hk : k = 9) : S25_f k + S25_f (k+1) = 24 := by
  have a1 := S25_a8 k hk
  have a2 := S25_a9 (k+1) (by omega)
  omega

lemma S25_s9 (k : ℕ) (hk : k = 10) : S25_f k + S25_f (k+1) = 26 := by
  have a1 := S25_a9 k hk
  have a2 := S25_a10 (k+1) (by omega)
  omega

lemma S25_s10 (k : ℕ) (hk : k = 11) : S25_f k + S25_f (k+1) = 24 := by
  have a1 := S25_a10 k hk
  have a2 := S25_a11 (k+1) (by omega)
  omega

lemma S25_s11 (k : ℕ) (hk : k = 12) : S25_f k + S25_f (k+1) = 26 := by
  have a1 := S25_a11 k hk
  have a2 := S25_a12 (k+1) (by omega)
  omega

lemma S25_s12 (k : ℕ) (hk : k = 13) : S25_f k + S25_f (k+1) = 24 := by
  have a1 := S25_a12 k hk
  have a2 := S25_a13 (k+1) (by omega)
  omega

lemma S25_s13 (k : ℕ) (hk : k = 14) : S25_f k + S25_f (k+1) = 26 := by
  have a1 := S25_a13 k hk
  have a2 := S25_a14 (k+1) (by omega)
  omega

lemma S25_s14 (k : ℕ) (hk : k = 15) : S25_f k + S25_f (k+1) = 44 := by
  have a1 := S25_a14 k hk
  have a2 := S25_a15 (k+1) (by omega)
  omega

lemma S25_s15 (k : ℕ) (hk : k = 16) : S25_f k + S25_f (k+1) = 26 := by
  have a1 := S25_a15 k hk
  have a2 := S25_a16 (k+1) (by omega)
  omega

lemma S25_s16 (k : ℕ) (hk : k = 17) : S25_f k + S25_f (k+1) = 24 := by
  have a1 := S25_a16 k hk
  have a2 := S25_a17 (k+1) (by omega)
  omega

lemma S25_s17 (k : ℕ) (hk : k = 18) : S25_f k + S25_f (k+1) = 26 := by
  have a1 := S25_a17 k hk
  have a2 := S25_a18 (k+1) (by omega)
  omega

lemma S25_s18 (k : ℕ) (hk : k = 19) : S25_f k + S25_f (k+1) = 11 := by
  have a1 := S25_a18 k hk
  have a2 := S25_a19 (k+1) (by omega)
  omega

lemma S25_s19 (k : ℕ) (hk : k = 20) : S25_f k + S25_f (k+1) = 24 := by
  have a1 := S25_a19 k hk
  have a2 := S25_a20 (k+1) (by omega)
  omega

lemma S25_s20 (k : ℕ) (hk : k = 21) : S25_f k + S25_f (k+1) = 26 := by
  have a1 := S25_a20 k hk
  have a2 := S25_a21 (k+1) (by omega)
  omega

lemma S25_s21 (k : ℕ) (hk : k = 22) : S25_f k + S25_f (k+1) = 22 := by
  have a1 := S25_a21 k hk
  have a2 := S25_a22 (k+1) (by omega)
  omega

lemma S25_s22 (k : ℕ) (hk : k = 23) : S25_f k + S25_f (k+1) = 24 := by
  have a1 := S25_a22 k hk
  have a2 := S25_a23 (k+1) (by omega)
  omega

lemma S25_s23 (k : ℕ) (hk : k = 24) : S25_f k + S25_f (k+1) = 26 := by
  have a1 := S25_a23 k hk
  have a2 := S25_a24 (k+1) (by omega)
  omega

lemma S25_map (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 25) :
    1 ≤ S25_f k ∧ S25_f k ≤ 25 := by
  by_cases c0 : k < 2
  · have a1 := S25_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S25_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S25_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S25_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S25_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S25_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S25_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S25_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S25_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S25_a9 k (by omega)
    omega
  by_cases c10 : k < 12
  · have a1 := S25_a10 k (by omega)
    omega
  by_cases c11 : k < 13
  · have a1 := S25_a11 k (by omega)
    omega
  by_cases c12 : k < 14
  · have a1 := S25_a12 k (by omega)
    omega
  by_cases c13 : k < 15
  · have a1 := S25_a13 k (by omega)
    omega
  by_cases c14 : k < 16
  · have a1 := S25_a14 k (by omega)
    omega
  by_cases c15 : k < 17
  · have a1 := S25_a15 k (by omega)
    omega
  by_cases c16 : k < 18
  · have a1 := S25_a16 k (by omega)
    omega
  by_cases c17 : k < 19
  · have a1 := S25_a17 k (by omega)
    omega
  by_cases c18 : k < 20
  · have a1 := S25_a18 k (by omega)
    omega
  by_cases c19 : k < 21
  · have a1 := S25_a19 k (by omega)
    omega
  by_cases c20 : k < 22
  · have a1 := S25_a20 k (by omega)
    omega
  by_cases c21 : k < 23
  · have a1 := S25_a21 k (by omega)
    omega
  by_cases c22 : k < 24
  · have a1 := S25_a22 k (by omega)
    omega
  by_cases c23 : k < 25
  · have a1 := S25_a23 k (by omega)
    omega
  have a1 := S25_a24 k (by omega)
  omega

lemma S25_first (k : ℕ) (hk : k = 1) : S25_f k = 5 := by
  by_cases c0 : k < 2
  · have a1 := S25_a0 k (by omega)
    omega
  by_cases c1 : k < 3
  · have a1 := S25_a1 k (by omega)
    omega
  by_cases c2 : k < 4
  · have a1 := S25_a2 k (by omega)
    omega
  by_cases c3 : k < 5
  · have a1 := S25_a3 k (by omega)
    omega
  by_cases c4 : k < 6
  · have a1 := S25_a4 k (by omega)
    omega
  by_cases c5 : k < 7
  · have a1 := S25_a5 k (by omega)
    omega
  by_cases c6 : k < 8
  · have a1 := S25_a6 k (by omega)
    omega
  by_cases c7 : k < 9
  · have a1 := S25_a7 k (by omega)
    omega
  by_cases c8 : k < 10
  · have a1 := S25_a8 k (by omega)
    omega
  by_cases c9 : k < 11
  · have a1 := S25_a9 k (by omega)
    omega
  by_cases c10 : k < 12
  · have a1 := S25_a10 k (by omega)
    omega
  by_cases c11 : k < 13
  · have a1 := S25_a11 k (by omega)
    omega
  by_cases c12 : k < 14
  · have a1 := S25_a12 k (by omega)
    omega
  by_cases c13 : k < 15
  · have a1 := S25_a13 k (by omega)
    omega
  by_cases c14 : k < 16
  · have a1 := S25_a14 k (by omega)
    omega
  by_cases c15 : k < 17
  · have a1 := S25_a15 k (by omega)
    omega
  by_cases c16 : k < 18
  · have a1 := S25_a16 k (by omega)
    omega
  by_cases c17 : k < 19
  · have a1 := S25_a17 k (by omega)
    omega
  by_cases c18 : k < 20
  · have a1 := S25_a18 k (by omega)
    omega
  by_cases c19 : k < 21
  · have a1 := S25_a19 k (by omega)
    omega
  by_cases c20 : k < 22
  · have a1 := S25_a20 k (by omega)
    omega
  by_cases c21 : k < 23
  · have a1 := S25_a21 k (by omega)
    omega
  by_cases c22 : k < 24
  · have a1 := S25_a22 k (by omega)
    omega
  by_cases c23 : k < 25
  · have a1 := S25_a23 k (by omega)
    omega
  have a1 := S25_a24 k (by omega)
  omega

lemma S25_ends : S25_f 1 < S25_f (25) := by
  have a1 := S25_first 1 rfl
  have a2 := S25_a24 (25) rfl
  omega

lemma S25_surj (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 25) :
    ∃ k, 1 ≤ k ∧ k ≤ 25 ∧ S25_f k = y := by
  by_cases d0 : y < 1
  · omega
  by_cases d1 : y < 2
  · refine ⟨7, by omega, by omega, ?_⟩
    have a1 := S25_a6 (7) rfl
    omega
  by_cases d2 : y < 3
  · refine ⟨17, by omega, by omega, ?_⟩
    have a1 := S25_a16 (17) rfl
    omega
  by_cases d3 : y < 4
  · refine ⟨4, by omega, by omega, ?_⟩
    have a1 := S25_a3 (4) rfl
    omega
  by_cases d4 : y < 5
  · refine ⟨19, by omega, by omega, ?_⟩
    have a1 := S25_a18 (19) rfl
    omega
  by_cases d5 : y < 6
  · refine ⟨1, by omega, by omega, ?_⟩
    have a1 := S25_a0 (1) rfl
    omega
  by_cases d6 : y < 7
  · refine ⟨14, by omega, by omega, ?_⟩
    have a1 := S25_a13 (14) rfl
    omega
  by_cases d7 : y < 8
  · refine ⟨20, by omega, by omega, ?_⟩
    have a1 := S25_a19 (20) rfl
    omega
  by_cases d8 : y < 9
  · refine ⟨12, by omega, by omega, ?_⟩
    have a1 := S25_a11 (12) rfl
    omega
  by_cases d9 : y < 10
  · refine ⟨22, by omega, by omega, ?_⟩
    have a1 := S25_a21 (22) rfl
    omega
  by_cases d10 : y < 11
  · refine ⟨10, by omega, by omega, ?_⟩
    have a1 := S25_a9 (10) rfl
    omega
  by_cases d11 : y < 12
  · refine ⟨24, by omega, by omega, ?_⟩
    have a1 := S25_a23 (24) rfl
    omega
  by_cases d12 : y < 13
  · refine ⟨8, by omega, by omega, ?_⟩
    have a1 := S25_a7 (8) rfl
    omega
  by_cases d13 : y < 14
  · refine ⟨23, by omega, by omega, ?_⟩
    have a1 := S25_a22 (23) rfl
    omega
  by_cases d14 : y < 15
  · refine ⟨9, by omega, by omega, ?_⟩
    have a1 := S25_a8 (9) rfl
    omega
  by_cases d15 : y < 16
  · refine ⟨25, by omega, by omega, ?_⟩
    have a1 := S25_a24 (25) rfl
    omega
  by_cases d16 : y < 17
  · refine ⟨11, by omega, by omega, ?_⟩
    have a1 := S25_a10 (11) rfl
    omega
  by_cases d17 : y < 18
  · refine ⟨21, by omega, by omega, ?_⟩
    have a1 := S25_a20 (21) rfl
    omega
  by_cases d18 : y < 19
  · refine ⟨13, by omega, by omega, ?_⟩
    have a1 := S25_a12 (13) rfl
    omega
  by_cases d19 : y < 20
  · refine ⟨5, by omega, by omega, ?_⟩
    have a1 := S25_a4 (5) rfl
    omega
  by_cases d20 : y < 21
  · refine ⟨15, by omega, by omega, ?_⟩
    have a1 := S25_a14 (15) rfl
    omega
  by_cases d21 : y < 22
  · refine ⟨2, by omega, by omega, ?_⟩
    have a1 := S25_a1 (2) rfl
    omega
  by_cases d22 : y < 23
  · refine ⟨18, by omega, by omega, ?_⟩
    have a1 := S25_a17 (18) rfl
    omega
  by_cases d23 : y < 24
  · refine ⟨3, by omega, by omega, ?_⟩
    have a1 := S25_a2 (3) rfl
    omega
  by_cases d24 : y < 25
  · refine ⟨16, by omega, by omega, ?_⟩
    have a1 := S25_a15 (16) rfl
    omega
  refine ⟨6, by omega, by omega, ?_⟩
  have a1 := S25_a5 (6) rfl
  omega

def S25_g (k : ℕ) : ℚ := (1:ℚ) / ((S25_f k : ℚ) + (S25_f (k+1) : ℚ))

lemma S25_p0 : ∑ k ∈ Finset.Ico (1) (2), S25_g k = (1:ℚ) / ((26 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (1) (2) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s0 (1) rfl]

lemma S25_p1 : ∑ k ∈ Finset.Ico (2) (3), S25_g k = (1:ℚ) / ((44 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (2) (3) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s1 (2) rfl]

lemma S25_p2 : ∑ k ∈ Finset.Ico (3) (4), S25_g k = (1:ℚ) / ((26 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (3) (4) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s2 (3) rfl]

lemma S25_p3 : ∑ k ∈ Finset.Ico (4) (5), S25_g k = (1:ℚ) / ((22 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (4) (5) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s3 (4) rfl]

lemma S25_p4 : ∑ k ∈ Finset.Ico (5) (6), S25_g k = (1:ℚ) / ((44 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (5) (6) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s4 (5) rfl]

lemma S25_p5 : ∑ k ∈ Finset.Ico (6) (7), S25_g k = (1:ℚ) / ((26 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (6) (7) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s5 (6) rfl]

lemma S25_p6 : ∑ k ∈ Finset.Ico (7) (8), S25_g k = (1:ℚ) / ((13 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (7) (8) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s6 (7) rfl]

lemma S25_p7 : ∑ k ∈ Finset.Ico (8) (9), S25_g k = (1:ℚ) / ((26 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (8) (9) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s7 (8) rfl]

lemma S25_p8 : ∑ k ∈ Finset.Ico (9) (10), S25_g k = (1:ℚ) / ((24 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (9) (10) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s8 (9) rfl]

lemma S25_p9 : ∑ k ∈ Finset.Ico (10) (11), S25_g k = (1:ℚ) / ((26 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (10) (11) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s9 (10) rfl]

lemma S25_p10 : ∑ k ∈ Finset.Ico (11) (12), S25_g k = (1:ℚ) / ((24 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (11) (12) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s10 (11) rfl]

lemma S25_p11 : ∑ k ∈ Finset.Ico (12) (13), S25_g k = (1:ℚ) / ((26 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (12) (13) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s11 (12) rfl]

lemma S25_p12 : ∑ k ∈ Finset.Ico (13) (14), S25_g k = (1:ℚ) / ((24 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (13) (14) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s12 (13) rfl]

lemma S25_p13 : ∑ k ∈ Finset.Ico (14) (15), S25_g k = (1:ℚ) / ((26 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (14) (15) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s13 (14) rfl]

lemma S25_p14 : ∑ k ∈ Finset.Ico (15) (16), S25_g k = (1:ℚ) / ((44 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (15) (16) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s14 (15) rfl]

lemma S25_p15 : ∑ k ∈ Finset.Ico (16) (17), S25_g k = (1:ℚ) / ((26 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (16) (17) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s15 (16) rfl]

lemma S25_p16 : ∑ k ∈ Finset.Ico (17) (18), S25_g k = (1:ℚ) / ((24 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (17) (18) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s16 (17) rfl]

lemma S25_p17 : ∑ k ∈ Finset.Ico (18) (19), S25_g k = (1:ℚ) / ((26 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (18) (19) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s17 (18) rfl]

lemma S25_p18 : ∑ k ∈ Finset.Ico (19) (20), S25_g k = (1:ℚ) / ((11 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (19) (20) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s18 (19) rfl]

lemma S25_p19 : ∑ k ∈ Finset.Ico (20) (21), S25_g k = (1:ℚ) / ((24 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (20) (21) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s19 (20) rfl]

lemma S25_p20 : ∑ k ∈ Finset.Ico (21) (22), S25_g k = (1:ℚ) / ((26 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (21) (22) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s20 (21) rfl]

lemma S25_p21 : ∑ k ∈ Finset.Ico (22) (23), S25_g k = (1:ℚ) / ((22 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (22) (23) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s21 (22) rfl]

lemma S25_p22 : ∑ k ∈ Finset.Ico (23) (24), S25_g k = (1:ℚ) / ((24 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (23) (24) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s22 (23) rfl]

lemma S25_p23 : ∑ k ∈ Finset.Ico (24) (25), S25_g k = (1:ℚ) / ((26 : ℕ) : ℚ) := by
  rw [A322070.sum_Ico_one S25_g (24) (25) (by omega)]
  unfold S25_g
  rw [← Nat.cast_add, S25_s23 (24) rfl]

lemma S25_d0 : ∑ k ∈ Finset.Ico (1) (7), S25_g k = (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((44 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((22 : ℕ) : ℚ) + (1:ℚ) / ((44 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) := by
  have c1 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (2) by omega) (show (2) ≤ (3) by omega)
  have c2 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (3) by omega) (show (3) ≤ (4) by omega)
  have c3 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (4) by omega) (show (4) ≤ (5) by omega)
  have c4 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (5) by omega) (show (5) ≤ (6) by omega)
  have c5 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (6) by omega) (show (6) ≤ (7) by omega)
  rw [← c5, ← c4, ← c3, ← c2, ← c1, S25_p0, S25_p1, S25_p2, S25_p3, S25_p4, S25_p5]

lemma S25_d6 : ∑ k ∈ Finset.Ico (1) (13), S25_g k = (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((44 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((22 : ℕ) : ℚ) + (1:ℚ) / ((44 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) := by
  have c6 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (7) by omega) (show (7) ≤ (8) by omega)
  have c7 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (8) by omega) (show (8) ≤ (9) by omega)
  have c8 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (9) by omega) (show (9) ≤ (10) by omega)
  have c9 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (10) by omega) (show (10) ≤ (11) by omega)
  have c10 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (11) by omega) (show (11) ≤ (12) by omega)
  have c11 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (12) by omega) (show (12) ≤ (13) by omega)
  rw [← c11, ← c10, ← c9, ← c8, ← c7, ← c6, S25_d0, S25_p6, S25_p7, S25_p8, S25_p9, S25_p10, S25_p11]

lemma S25_d12 : ∑ k ∈ Finset.Ico (1) (19), S25_g k = (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((44 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((22 : ℕ) : ℚ) + (1:ℚ) / ((44 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((44 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) := by
  have c12 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (13) by omega) (show (13) ≤ (14) by omega)
  have c13 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (14) by omega) (show (14) ≤ (15) by omega)
  have c14 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (15) by omega) (show (15) ≤ (16) by omega)
  have c15 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (16) by omega) (show (16) ≤ (17) by omega)
  have c16 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (17) by omega) (show (17) ≤ (18) by omega)
  have c17 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (18) by omega) (show (18) ≤ (19) by omega)
  rw [← c17, ← c16, ← c15, ← c14, ← c13, ← c12, S25_d6, S25_p12, S25_p13, S25_p14, S25_p15, S25_p16, S25_p17]

lemma S25_d18 : ∑ k ∈ Finset.Ico (1) (25), S25_g k = (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((44 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((22 : ℕ) : ℚ) + (1:ℚ) / ((44 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((44 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((11 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((22 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) := by
  have c18 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (19) by omega) (show (19) ≤ (20) by omega)
  have c19 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (20) by omega) (show (20) ≤ (21) by omega)
  have c20 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (21) by omega) (show (21) ≤ (22) by omega)
  have c21 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (22) by omega) (show (22) ≤ (23) by omega)
  have c22 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (23) by omega) (show (23) ≤ (24) by omega)
  have c23 := Finset.sum_Ico_consecutive S25_g (show (1) ≤ (24) by omega) (show (24) ≤ (25) by omega)
  rw [← c23, ← c22, ← c21, ← c20, ← c19, ← c18, S25_d12, S25_p18, S25_p19, S25_p20, S25_p21, S25_p22, S25_p23]

lemma S25_id : (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((44 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((22 : ℕ) : ℚ) + (1:ℚ) / ((44 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((13 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((44 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((11 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) + (1:ℚ) / ((22 : ℕ) : ℚ) + (1:ℚ) / ((24 : ℕ) : ℚ) + (1:ℚ) / ((26 : ℕ) : ℚ) = 1 := by
  push_cast
  norm_num

lemma S25_sum : ∑ k ∈ Finset.Ico 1 (25), S25_g k = 1 := by
  rw [S25_d18]
  exact S25_id

theorem S25_main : A322070.Good (25) :=
  A322070.finish (25) (S25_f) (S25_map) (S25_surj) (S25_ends) (S25_sum)

theorem OMA.solution : type_of% @OMA.S_oeis_a322070.main := by
  intro n hn
  change A322070.Good n
  by_cases h7 : n = 7
  · subst h7
    exact S7_main
  by_cases h9 : n = 9
  · subst h9
    exact S9_main
  by_cases h10 : n = 10
  · subst h10
    exact S10_main
  by_cases h11 : n = 11
  · subst h11
    exact S11_main
  by_cases h13 : n = 13
  · subst h13
    exact S13_main
  by_cases h14 : n = 14
  · subst h14
    exact S14_main
  by_cases h15 : n = 15
  · subst h15
    exact S15_main
  by_cases h17 : n = 17
  · subst h17
    exact S17_main
  by_cases h18 : n = 18
  · subst h18
    exact S18_main
  by_cases h19 : n = 19
  · subst h19
    exact S19_main
  by_cases h21 : n = 21
  · subst h21
    exact S21_main
  by_cases h25 : n = 25
  · subst h25
    exact S25_main
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t, n = 4*t+8 := ⟨(n-8)/4, by omega⟩
    exact FA_main t
  · have h8 : n % 8 = 1 ∨ n % 8 = 5 := by omega
    rcases h8 with h' | h'
    · obtain ⟨t, rfl⟩ : ∃ t, n = 8*t+33 := ⟨(n-33)/8, by omega⟩
      exact FB1_main t
    · obtain ⟨t, rfl⟩ : ∃ t, n = 8*t+29 := ⟨(n-29)/8, by omega⟩
      exact FB5_main t
  · obtain ⟨t, rfl⟩ : ∃ t, n = 4*t+22 := ⟨(n-22)/4, by omega⟩
    exact FC_main t
  · obtain ⟨t, rfl⟩ : ∃ t, n = 4*t+23 := ⟨(n-23)/4, by omega⟩
    exact FD_main t
