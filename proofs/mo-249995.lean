import OMAStatements.S_mo_249995
import Mathlib

/-!
Disproof of the clustering statement (MathOverflow 249995), following the posted answer:
place the vertices of the Hamming cube `{0,1}^n` (with `n = 32 j`) in `ℝ^n`, scaled so the
edges have length `√(1/(2n)) ≤ ε` and the diameter is `< 1`, and put the uniform law on
ordered adjacent pairs.  Any grouping into sets of diameter `< 1/8` uses sets of Hamming
diameter `< j = n/32`, hence of size `≤ 2^(n/2)`; the edge-isoperimetric inequality
`E(A) ≤ |A| log₂ |A|` then shows that at least half of the edge mass is cut.
-/

open Filter Topology Finset

namespace OMA.P_mo_249995

section Iso

variable {α : Type*} [DecidableEq α]

/-- Number of ordered pairs of members of `A` at Hamming distance one. -/
noncomputable def E (A : Finset (Finset α)) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A, if (symmDiff x y).card = 1 then (1 : ℝ) else 0

lemma nn (c : ℕ) : 0 ≤ (c : ℝ) * Real.logb 2 c := by
  rcases Nat.eq_zero_or_pos c with rfl | h
  · simp
  · exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) (by exact_mod_cast h))

lemma aux {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    min P Q ≤ P * (Real.logb 2 (P + Q) - Real.logb 2 P) := by
  have e : Real.logb 2 (P + Q) - Real.logb 2 P = Real.logb 2 (1 + Q / P) := by
    rw [← Real.logb_div (by positivity) hP.ne']
    congr 1
    field_simp
  rw [e]
  rcases le_or_gt P Q with h | h
  · have h1 : 1 ≤ Q / P := (one_le_div hP).2 h
    have : 1 ≤ Real.logb 2 (1 + Q / P) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
      linarith
    calc min P Q ≤ P := min_le_left _ _
      _ = P * 1 := (mul_one P).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left this hP.le
  · have ht0 : 0 ≤ Q / P := by positivity
    have ht1 : Q / P ≤ 1 := (div_le_one hP).2 h.le
    have : Q / P ≤ Real.logb 2 (1 + Q / P) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      have hb := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) ht0 ht1
      calc (2 : ℝ) ^ (Q / P) = (1 + 1) ^ (Q / P) := by norm_num
        _ ≤ 1 + Q / P * 1 := hb
        _ = 1 + Q / P := by ring
    calc min P Q ≤ Q := min_le_right _ _
      _ = P * (Q / P) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hP.le

lemma key (p q : ℕ) (X : ℝ) (hp : X ≤ p) (hq : X ≤ q) :
    (p : ℝ) * Real.logb 2 p + q * Real.logb 2 q + 2 * X ≤
      ((p + q : ℕ) : ℝ) * Real.logb 2 ((p + q : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simp only [Nat.cast_zero, zero_mul, zero_add] at hp ⊢
    linarith
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · simp only [Nat.cast_zero, zero_mul, add_zero] at hq ⊢
    linarith
  have hP : (0 : ℝ) < p := by exact_mod_cast hp0
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq0
  have h1 := aux hP hQ
  have h2 := aux hQ hP
  rw [add_comm (q : ℝ) p, min_comm] at h2
  have hm : X ≤ min (p : ℝ) q := le_min hp hq
  push_cast
  linarith

lemma uniq (a : α) (x : Finset α) (B : Finset (Finset α))
    (hB : ∀ y ∈ B, a ∈ symmDiff x y) :
    (∑ y ∈ B, if (symmDiff x y).card = 1 then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have hk : ∀ y ∈ B, (symmDiff x y).card = 1 → y = symmDiff x {a} := by
    intro y hy hc
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hc
    have ha : a ∈ symmDiff x y := hB y hy
    rw [hb, Finset.mem_singleton] at ha
    rw [ha, ← hb, symmDiff_symmDiff_cancel_left]
  have : (B.filter fun y => (symmDiff x y).card = 1).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro y1 hy1 y2 hy2
    rw [Finset.mem_filter] at hy1 hy2
    rw [hk y1 hy1.1 hy1.2, hk y2 hy2.1 hy2.2]
  exact_mod_cast this

lemma iso (U : Finset α) : ∀ A : Finset (Finset α),
    (∀ x ∈ A, ∀ y ∈ A, symmDiff x y ⊆ U) → E A ≤ (A.card : ℝ) * Real.logb 2 A.card := by
  induction U using Finset.induction_on with
  | empty =>
    intro A hA
    have h0 : E A = 0 := by
      unfold E
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
      rw [Finset.subset_empty.1 (hA x hx y hy)]
      simp
    rw [h0]
    exact nn _
  | insert a U ha ih =>
    intro A hA
    have sub : ∀ x y : Finset α, (a ∈ x ↔ a ∈ y) → symmDiff x y ⊆ insert a U →
        symmDiff x y ⊆ U := by
      intro x y hxy h z hz
      rcases Finset.mem_insert.1 (h hz) with rfl | hzU
      · exfalso
        rw [Finset.mem_symmDiff] at hz
        tauto
      · exact hzU
    have i1 := ih (A.filter fun x => a ∈ x) (by
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      exact sub x y (iff_of_true hx.2 hy.2) (hA x hx.1 y hy.1))
    have i0 := ih (A.filter fun x => ¬ a ∈ x) (by
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      exact sub x y (iff_of_false hx.2 hy.2) (hA x hx.1 y hy.1))
    have hs : ∀ f : Finset α → ℝ, ∑ x ∈ A, f x =
        ∑ x ∈ A.filter (fun x => a ∈ x), f x + ∑ x ∈ A.filter (fun x => ¬ a ∈ x), f x :=
      fun f => (Finset.sum_filter_add_sum_filter_not A (fun x => a ∈ x) f).symm
    have hc : ∑ x ∈ A.filter (fun x => a ∈ x), ∑ y ∈ A.filter (fun x => ¬ a ∈ x),
          (if (symmDiff x y).card = 1 then (1 : ℝ) else 0) =
        ∑ x ∈ A.filter (fun x => ¬ a ∈ x), ∑ y ∈ A.filter (fun x => a ∈ x),
          (if (symmDiff x y).card = 1 then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      simp_rw [symmDiff_comm]
    have hdec : E A = E (A.filter fun x => a ∈ x) + E (A.filter fun x => ¬ a ∈ x) +
        2 * ∑ x ∈ A.filter (fun x => ¬ a ∈ x), ∑ y ∈ A.filter (fun x => a ∈ x),
          (if (symmDiff x y).card = 1 then (1 : ℝ) else 0) := by
      unfold E
      rw [hs]
      simp_rw [hs (fun y => if (symmDiff _ y).card = 1 then (1 : ℝ) else 0)]
      simp_rw [Finset.sum_add_distrib]
      rw [hc]
      ring
    have hX0 : ∑ x ∈ A.filter (fun x => ¬ a ∈ x), ∑ y ∈ A.filter (fun x => a ∈ x),
          (if (symmDiff x y).card = 1 then (1 : ℝ) else 0) ≤
        ((A.filter fun x => ¬ a ∈ x).card : ℝ) := by
      calc _ ≤ ∑ x ∈ A.filter (fun x => ¬ a ∈ x), (1 : ℝ) :=
            Finset.sum_le_sum fun x hx => uniq a x _ (by
              intro y hy
              rw [Finset.mem_filter] at hx hy
              rw [Finset.mem_symmDiff]
              tauto)
        _ = _ := by simp
    have hX1 : ∑ x ∈ A.filter (fun x => ¬ a ∈ x), ∑ y ∈ A.filter (fun x => a ∈ x),
          (if (symmDiff x y).card = 1 then (1 : ℝ) else 0) ≤
        ((A.filter fun x => a ∈ x).card : ℝ) := by
      rw [← hc]
      calc _ ≤ ∑ x ∈ A.filter (fun x => a ∈ x), (1 : ℝ) :=
            Finset.sum_le_sum fun x hx => uniq a x _ (by
              intro y hy
              rw [Finset.mem_filter] at hx hy
              rw [Finset.mem_symmDiff]
              tauto)
        _ = _ := by simp
    have hcard : A.card = (A.filter fun x => a ∈ x).card + (A.filter fun x => ¬ a ∈ x).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hk := key _ _ _ hX1 hX0
    rw [hdec, hcard]
    linarith

end Iso

lemma ball_bound (n j : ℕ) (hn : n = 32 * j) (F : Finset (Finset (Fin n)))
    (hF : ∀ x ∈ F, ∀ y ∈ F, (symmDiff x y).card < j) : F.card ≤ 2 ^ (16 * j) := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  have h1 : F.card ≤
      ((Finset.univ : Finset (Fin n)).powerset.filter (fun t => t.card < j)).card := by
    rw [← Finset.card_image_of_injective F (symmDiff_left_injective x0)]
    apply Finset.card_le_card
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨y, hy, rfl⟩ := ht
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact hF y hy x0 hx0
  have h2 : ((Finset.univ : Finset (Fin n)).powerset.filter (fun t => t.card < j)).card *
      16 ^ (n - j) ≤ 17 ^ n := by
    have hsum := Finset.sum_pow_mul_eq_add_pow (1 : ℕ) 16 (Finset.univ : Finset (Fin n))
    simp only [one_pow, one_mul, Finset.card_univ, Fintype.card_fin] at hsum
    calc _ = ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun t => t.card < j),
            16 ^ (n - j) := by simp
      _ ≤ ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun t => t.card < j),
            16 ^ (n - t.card) := Finset.sum_le_sum fun t ht => by
          rw [Finset.mem_filter] at ht
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, 16 ^ (n - t.card) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 17 ^ n := by rw [hsum]
  subst hn
  have h3 : 17 ^ (32 * j) ≤ 2 ^ (16 * j) * 16 ^ (32 * j - j) := by
    rw [show 32 * j - j = 31 * j by omega, pow_mul, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) j
  have h5 := Nat.le_of_mul_le_mul_right (h2.trans h3) (by positivity)
  omega

lemma deg {n : ℕ} (x : Finset (Fin n)) :
    (Finset.univ.filter (fun y : Finset (Fin n) => (symmDiff x y).card = 1)).card = n := by
  have h : Finset.univ.filter (fun y : Finset (Fin n) => (symmDiff x y).card = 1) =
      Finset.univ.image (fun k : Fin n => symmDiff x {k}) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hy
      exact ⟨k, by rw [← hk, symmDiff_symmDiff_cancel_left]⟩
    · rintro ⟨k, rfl⟩
      rw [symmDiff_symmDiff_cancel_left]
      simp
  rw [h, Finset.card_image_of_injective]
  · simp
  · intro k l hkl
    have := symmDiff_right_injective x hkl
    simpa using this

/-- The scaled cube vertex attached to a subset of coordinates. -/
noncomputable def pt (n : ℕ) (s : ℝ) (x : Finset (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k => if k ∈ x then s else 0)

lemma dist_pt (n : ℕ) (s : ℝ) (x y : Finset (Fin n)) :
    dist (pt n s x) (pt n s y) = Real.sqrt ((symmDiff x y).card * s ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  have h : ∀ k, dist (pt n s x k) (pt n s y k) ^ 2 =
      if k ∈ symmDiff x y then s ^ 2 else 0 := by
    intro k
    simp only [pt, PiLp.toLp_apply, Real.dist_eq, sq_abs, Finset.mem_symmDiff]
    by_cases hx : k ∈ x <;> by_cases hy : k ∈ y <;> simp [hx, hy]
  simp_rw [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

lemma dsum {β V : Type*} [Fintype β] [Fintype V] (e : β ≃ V) (G : β → β → ℝ)
    (F : V → V → ℝ) (hG : ∀ i j, G i j = F (e i) (e j)) :
    ∑ i, ∑ j, G i j = ∑ x, ∑ y, F x y :=
  Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => hG i j

end OMA.P_mo_249995

open OMA.P_mo_249995 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249995.main) := by
  rintro ⟨radius, cut, hr, hc, H⟩
  obtain ⟨ε, hr8, hc2, hε⟩ := ((hr.eventually (eventually_lt_nhds
      (by norm_num : (0 : ℝ) < 1 / 8))).and ((hc.eventually (eventually_lt_nhds
      (by norm_num : (0 : ℝ) < 1 / 2))).and (eventually_mem_nhdsWithin))).exists
  have hε : (0 : ℝ) < ε := hε
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌈1 / ε ^ 2⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 32 * j := ⟨_, rfl⟩
  have hjε : 1 / ε ^ 2 ≤ j := by
    have := Nat.le_ceil (1 / ε ^ 2)
    rw [hj]
    push_cast
    linarith
  have hnj : (n : ℝ) = 32 * j := by rw [hn]; push_cast; ring
  have hjpos : (1 : ℝ) ≤ j := by rw [hj]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈1 / ε ^ 2⌉₊]
  have hnpos : (0 : ℝ) < n := by rw [hnj]; linarith
  have hsmall : 1 / (2 * (n : ℝ)) ≤ ε ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ j * ε ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hjε
      linarith
    rw [hnj]
    nlinarith [sq_nonneg ε]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (1 / (2 * n)) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 1 / (2 * n) := by rw [hs]; exact Real.sq_sqrt (by positivity)
  have hdist : ∀ x y : Finset (Fin n),
      dist (pt n s x) (pt n s y) = Real.sqrt ((symmDiff x y).card / (2 * n)) := by
    intro x y
    rw [dist_pt, hs2]
    congr 1
    ring
  obtain ⟨m, e, -⟩ : ∃ m : ℕ, ∃ _ : Fin m ≃ Finset (Fin n), True :=
    ⟨_, (Fintype.equivFin _).symm, trivial⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = n * 2 ^ n := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hN]; positivity
  obtain ⟨w, hw⟩ : ∃ w : Finset (Fin n) → Finset (Fin n) → ℝ,
      ∀ x y, w x y = if (symmDiff x y).card = 1 then 1 / N else 0 := ⟨_, fun _ _ => rfl⟩
  -- the three hypotheses on the instance
  have hd1 : ∀ i j : Fin m, dist (pt n s (e i)) (pt n s (e j)) < 1 := by
    intro i j
    rw [hdist, Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
    have : ((symmDiff (e i) (e j)).card : ℝ) ≤ n := by
      exact_mod_cast card_finset_fin_le _
    linarith
  have hpos : ∀ i j : Fin m, 0 ≤ w (e i) (e j) := by
    intro i j
    rw [hw]
    split_ifs
    · positivity
    · rfl
  have hrow : ∀ x, ∑ y, w x y = n / N := by
    intro x
    simp only [hw]
    rw [← Finset.sum_filter, Finset.sum_const, deg, nsmul_eq_mul]
    ring
  have hsumV : ∑ x, ∑ y, w x y = 1 := by
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      nsmul_eq_mul]
    rw [hN]
    push_cast
    field_simp
  have hsum : ∑ i : Fin m, ∑ j : Fin m, w (e i) (e j) = 1 :=
    (dsum e _ w fun _ _ => rfl).trans hsumV
  have hfarV : ∀ x y : Finset (Fin n),
      (if ε < dist (pt n s x) (pt n s y) then w x y else 0) = 0 := by
    intro x y
    rw [hw]
    split_ifs with h1 h2
    · exfalso
      rw [hdist, h2, Nat.cast_one] at h1
      have h3 := Real.sqrt_le_sqrt hsmall
      rw [Real.sqrt_sq hε.le] at h3
      linarith
    · rfl
    · rfl
  have hfar : ∑ i : Fin m, ∑ j : Fin m,
      (if ε < dist (pt n s (e i)) (pt n s (e j)) then w (e i) (e j) else 0) < ε := by
    rw [dsum e _ (fun x y => if ε < dist (pt n s x) (pt n s y) then w x y else 0)
      fun _ _ => rfl]
    simp only [hfarV, Finset.sum_const_zero]
    exact hε
  obtain ⟨group, hg, hcut⟩ := H ε hε n m (fun i => pt n s (e i)) (fun i j => w (e i) (e j))
    hd1 hpos hsum hfar
  -- transport the grouping to the cube
  obtain ⟨g, hgdef⟩ : ∃ g : Finset (Fin n) → Fin m, ∀ x, g x = group (e.symm x) :=
    ⟨_, fun _ => rfl⟩
  have hsame : ∀ x y : Finset (Fin n), g x = g y → (symmDiff x y).card < j := by
    intro x y hxy
    rw [hgdef, hgdef] at hxy
    have h1 := hg (e.symm x) (e.symm y) hxy
    simp only [Equiv.apply_symm_apply] at h1
    rw [hdist] at h1
    have h2 : Real.sqrt (((symmDiff x y).card : ℝ) / (2 * n)) < 1 / 8 := h1.trans hr8
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by positivity), hnj] at h2
    have : ((symmDiff x y).card : ℝ) < j := by nlinarith
    exact_mod_cast this
  have hcutV : ∑ x, ∑ y, (if g x ≠ g y then w x y else 0) < 1 / 2 := by
    have h := dsum e (fun i j => if group i ≠ group j then w (e i) (e j) else 0)
      (fun x y => if g x ≠ g y then w x y else 0)
      (fun i j => by simp only [hgdef, Equiv.symm_apply_apply])
    have h' : ∑ i : Fin m, ∑ j : Fin m,
        (if group i ≠ group j then w (e i) (e j) else 0) < cut ε := hcut
    linarith
  -- internal edges
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∑ x, ∑ y,
      (if g x = g y then (if (symmDiff x y).card = 1 then (1 : ℝ) else 0) else 0) :=
    ⟨_, rfl⟩
  have hsplit : ∑ x, ∑ y, (if g x ≠ g y then w x y else 0) = 1 - I / N := by
    have hpt : ∀ x y, (if g x ≠ g y then w x y else 0) = w x y -
        (if g x = g y then (if (symmDiff x y).card = 1 then (1 : ℝ) else 0) else 0) / N := by
      intro x y
      rw [hw]
      by_cases h : g x = g y <;> by_cases h' : (symmDiff x y).card = 1 <;> simp [h, h']
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [hsumV, hIdef]
  have hI : I = ∑ c, E (Finset.univ.filter fun x => g x = c) := by
    rw [hIdef]
    unfold E
    rw [← Finset.sum_fiberwise Finset.univ g]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ fun _ _ => rfl
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx.2]
    exact eq_comm
  have hFc : ∀ c, E (Finset.univ.filter fun x => g x = c) ≤
      ((Finset.univ.filter fun x => g x = c).card : ℝ) * (16 * j) := by
    intro c
    refine (iso Finset.univ _ fun x _ y _ => Finset.subset_univ _).trans ?_
    rcases Nat.eq_zero_or_pos (Finset.univ.filter fun x => g x = c).card with h0 | hpos'
    · rw [h0]
      simp
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hb := ball_bound n j hn (Finset.univ.filter fun x => g x = c) (by
        intro x hx y hy
        rw [Finset.mem_filter] at hx hy
        exact hsame x y (hx.2.trans hy.2.symm))
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hpos'),
        show (16 * (j : ℝ)) = ((16 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact_mod_cast hb
  have hcardsum : ∑ c, ((Finset.univ.filter fun x => g x = c).card : ℝ) = 2 ^ n := by
    have h := Finset.sum_fiberwise (Finset.univ : Finset (Finset (Fin n))) g (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin] at h
    push_cast at h
    exact h
  have hIle : I ≤ 16 * j * 2 ^ n := by
    rw [hI]
    calc ∑ c, E (Finset.univ.filter fun x => g x = c)
        ≤ ∑ c, ((Finset.univ.filter fun x => g x = c).card : ℝ) * (16 * j) :=
          Finset.sum_le_sum fun c _ => hFc c
      _ = 16 * j * 2 ^ n := by rw [← Finset.sum_mul, hcardsum]; ring
  have hIN : I / N ≤ 1 / 2 := by
    rw [div_le_iff₀ hNpos, hN, hnj]
    have : (0 : ℝ) ≤ 2 ^ n := by positivity
    nlinarith
  linarith
