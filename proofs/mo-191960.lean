import OMAStatements.S_mo_191960
import Mathlib
open OMA.S_mo_191960 Filter Topology BigOperators

private def E {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℕ)
    (i : Fin n) (t : ℕ) : ℝ := ∑ j, (P ^ t) i j * (w j : ℝ)

private theorem E_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℕ) (i : Fin n) : E P w i 0 = (w i : ℝ) := by
  simp [E, Matrix.one_apply, ite_mul, Finset.sum_ite_eq]

private theorem E_succ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℕ) (i : Fin n) (t : ℕ) :
    E P w i (t+1) = ∑ j, P i j * E P w j t := by
  simp only [E, pow_succ', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private theorem fold_sum {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q s i : Fin n) (U : Fin n → ℝ) :
    ∑ j, merge P q s i j * U j = ∑ k, P (redirect q s i) k * U (redirect q s k) := by
  simp only [merge, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul, Finset.sum_ite_eq]

private theorem merge_stoch {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q s : Fin n) (h : stochastic P) : stochastic (merge P q s) := by
  constructor
  · intro i j
    apply Finset.sum_nonneg
    intro k hk
    split_ifs
    · exact h.1 _ _
    · exact le_rfl
  · intro i
    simpa using (fold_sum P q s i (fun _ => 1)).trans (by simpa using h.2 (redirect q s i))

private theorem bounded_E {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℕ) (h : stochastic P) (K : ℝ) (hK : ∀ i, (w i : ℝ) ≤ K) :
    ∀ t i, 0 ≤ E P w i t ∧ E P w i t ≤ K := by
  intro t
  induction t with
  | zero => intro i; rw [E_zero]; exact ⟨Nat.cast_nonneg _, hK i⟩
  | succ t ih =>
    intro i
    rw [E_succ]
    constructor
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (h.1 i j) (ih j).1
    · calc
        _ ≤ ∑ j, P i j * K := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j).2 (h.1 i j)
        _ = K := by rw [← Finset.sum_mul, h.2, one_mul]

private noncomputable def V {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℕ)
    (r : ℝ) (i : Fin n) : ℝ := ∑' t : ℕ, r^t * E P w i t

private theorem summ_E {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (w : Fin n → ℕ)
    (hA : stochastic A) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (j : Fin n) :
    Summable (fun t : ℕ => r^t * E A w j t) := by
  let K : ℝ := ∑ k, (w k : ℝ)
  have hK : ∀ k, (w k : ℝ) ≤ K := fun k =>
    Finset.single_le_sum (fun j _ => Nat.cast_nonneg (w j)) (Finset.mem_univ k)
  apply Summable.of_nonneg_of_le (f := fun t : ℕ => r^t * K)
  · intro t; exact mul_nonneg (pow_nonneg hr _) (bounded_E A w hA K hK t j).1
  · intro t; exact mul_le_mul_of_nonneg_left (bounded_E A w hA K hK t j).2 (pow_nonneg hr _)
  · exact (summable_geometric_of_lt_one hr hr').mul_right K

private theorem bell {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (w : Fin n → ℕ)
    (hP : stochastic P) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (j : Fin n) :
      V P w r j = (w j : ℝ) + r * ∑ k, P j k * V P w r k := by
  conv_lhs => rw [V, (summ_E w hP hr hr' j).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, E_zero]
  congr 1
  calc
    (∑' t : ℕ, r^(t+1) * E P w j (t+1)) =
      ∑' t : ℕ, r * ∑ k, P j k * (r^t * E P w k t) := by
        congr 1
        funext t
        rw [E_succ, pow_succ]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
    _ = _ := by
      rw [tsum_mul_left, Summable.tsum_finsetSum]
      · simp only [tsum_mul_left, V]
      · intro k hk
        exact (summ_E w hP hr hr' k).mul_left (P j k)

private theorem discount_merge {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (w : Fin n → ℕ) (i q s : Fin n) (hP : stochastic P) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hqs : q ≠ s) (hV : V P w r s ≤ V P w r q) :
    V (merge P q s) w r (redirect q s i) ≤ V P w r i := by
  let d := redirect q s
  let A := merge P q s
  let W (j : Fin n) := V A w r (d j)
  let U (j : Fin n) := V P w r (d j)
  have hd : ∀ j, U j ≤ V P w r j := by
    intro j
    by_cases hj : j = q
    · simpa [U, d, redirect, hj] using hV
    · simp [U, d, redirect, hj]
  have hdd : ∀ j, d (d j) = d j := by
    intro j
    by_cases hj : j = q <;> simp [d, redirect, hj, hqs.symm]
  have hA : stochastic A := merge_stoch P q s hP
  have hW (j : Fin n) : W j = (w (d j) : ℝ) + r * ∑ k, P (d j) k * W k := by
    dsimp only [W]
    rw [bell w hA hr hr' (d j)]
    change _ = (w (d j) : ℝ) + r * _
    rw [show (∑ k, A (d j) k * V A w r k) = ∑ k, P (d j) k * V A w r (d k) by
      change (∑ k, merge P q s (d j) k * V A w r k) = _
      rw [fold_sum]
      change (∑ k, P (d (d j)) k * V A w r (d k)) = _
      rw [hdd]]
  have hU (j : Fin n) : (w (d j) : ℝ) + r * ∑ k, P (d j) k * U k ≤ U j := by
    calc
      _ ≤ (w (d j) : ℝ) + r * ∑ k, P (d j) k * V P w r k := by
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ hr
        exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hd k) (hP.1 _ _)
      _ = U j := (bell w hP hr hr' (d j)).symm
  let D (j : Fin n) := W j - U j
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ D ⟨i, Finset.mem_univ i⟩
  have hsum : ∑ k, P (d m) k * W k ≤ (∑ k, P (d m) k * U k) + D m := by
    calc
      _ ≤ ∑ k, P (d m) k * (U k + D m) := by
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left _ (hP.1 _ _)
        have hh : W k - U k ≤ D m := hm k hk
        linarith
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP.2, one_mul]
  have hstep : D m ≤ r * D m := by
    have hmul := mul_le_mul_of_nonneg_left hsum hr
    dsimp only [D] at hmul ⊢
    linarith [hW m, hU m]
  have hmax : D m ≤ 0 := by
    by_contra! hp
    exact (not_lt_of_ge hstep) (by simpa using mul_lt_mul_of_pos_right hr' hp)
  exact (sub_nonpos.mp ((hm i (Finset.mem_univ i)).trans hmax)).trans (hd i)

private theorem abel {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c))
    (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun t : ℕ => r^t * a t)) :
    Tendsto (fun r : ℝ => (1-r) * ∑' t : ℕ, r^t * a t) (𝓝[<] 1) (𝓝 c) := by
  let f : ℕ → ℝ := fun t => a t - (match t with | 0 => 0 | k+1 => a k)
  have htel (t : ℕ) : ∑ k ∈ Finset.range (t+1), f k = a t := by
    induction t with
    | zero => simp [f]
    | succ t ih => rw [Finset.sum_range_succ, ih]; simp [f]
  have hlim : Tendsto (fun n => ∑ k ∈ Finset.range n, f k) atTop (𝓝 c) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    simpa only [htel] using ha
  apply (Real.tendsto_tsum_powerSeries_nhdsWithin_lt hlim).congr'
  have hnon : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 < r :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num))
  filter_upwards [hnon, self_mem_nhdsWithin] with r hr hr'
  change r < 1 at hr'
  have H := hs r hr.le hr'
  let b : ℕ → ℝ := fun t => (match t with | 0 => 0 | k+1 => a k) * r^t
  have Hb : Summable b := by
    apply (summable_nat_add_iff 1).mp
    apply (H.mul_left r).congr
    intro t
    simp only [b, pow_succ]
    ring
  have hb : ∑' t, b t = r * ∑' t : ℕ, r^t * a t := by
    rw [Hb.tsum_eq_zero_add]
    simp only [b, zero_mul, zero_add]
    rw [← tsum_mul_left]
    congr 1
    funext t
    rw [pow_succ]
    ring
  calc
    (∑' t : ℕ, f t * r^t) = ∑' t : ℕ, (r^t * a t - b t) := by
      congr 1
      funext t
      dsimp only [f, b]
      ring
    _ = _ := by rw [H.tsum_sub Hb, hb]; ring

theorem OMA.solution : type_of% @OMA.S_mo_191960.main := by
  intro n P w i q s hne hP μ μq μs hc hq hs
  have cv {A : Matrix (Fin n) (Fin n) ℝ} {j : Fin n} {ν : Fin n → ℝ}
      (hA : stochastic A) (h : HasLimit A j ν) :
      Tendsto (fun r : ℝ => (1-r) * V A w r j) (𝓝[<] 1) (𝓝 (cost w ν)) := by
    apply abel
    · exact tendsto_finsetSum _ fun k _ => (h k).mul tendsto_const_nhds
    · exact fun r hr hr' => summ_E w hA hr hr' j
  by_contra! hbad
  obtain ⟨hbadq, hbads⟩ := hbad
  let b := (cost w μ + min (cost w μq) (cost w μs)) / 2
  have hb : cost w μ < b := by dsimp [b]; linarith [lt_min hbadq hbads]
  have hbq : b < cost w μq := by dsimp [b]; linarith [min_le_left (cost w μq) (cost w μs)]
  have hbs : b < cost w μs := by dsimp [b]; linarith [min_le_right (cost w μq) (cost w μs)]
  have ec := (tendsto_order.mp (cv hP hc)).2 b hb
  have eq := (tendsto_order.mp (cv (merge_stoch P q s hP) hq)).1 b hbq
  have es := (tendsto_order.mp (cv (merge_stoch P s q hP) hs)).1 b hbs
  have epos : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 < r :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num))
  have hev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), False := by
    filter_upwards [ec, eq, es, epos, self_mem_nhdsWithin] with r hc' hq' hs' hr hr'
    change r < 1 at hr'
    rcases le_total (V P w r s) (V P w r q) with h | h
    · have hh := mul_le_mul_of_nonneg_left (discount_merge w i q s hP hr.le hr' hne h) (sub_nonneg.mpr hr'.le)
      linarith
    · have hh := mul_le_mul_of_nonneg_left (discount_merge w i s q hP hr.le hr' hne.symm h) (sub_nonneg.mpr hr'.le)
      linarith
  exact hev.exists.choose_spec
