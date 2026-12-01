import OMAStatements.S_mo_423128

open OMA.S_mo_423128 Finset Filter Real
open scoped Topology

namespace MO423128Proof

universe u

private noncomputable def prodProb {E : Type u} (p : E → ℝ) (n : ℕ) (w : Fin n → E) : ℝ :=
  ∏ i : Fin n, p (w i)

private noncomputable def negLog {E : Type u} (p : E → ℝ) (x : E) : ℝ :=
  -Real.log (p x)

private noncomputable def wordLog {E : Type u} (p : E → ℝ) (n : ℕ) (w : Fin n → E) : ℝ :=
  ∑ i : Fin n, negLog p (w i)

private lemma prodProb_nonneg {E : Type u} {p : E → ℝ} (hp : ∀ x, 0 ≤ p x) (n : ℕ)
    (w : Fin n → E) : 0 ≤ prodProb p n w :=
  Finset.prod_nonneg fun i _ => hp (w i)

private lemma sum_prodProb {E : Type u} [Fintype E] {p : E → ℝ} (hsum : ∑ x, p x = 1) (n : ℕ) :
    ∑ w : Fin n → E, prodProb p n w = 1 := by
  unfold prodProb
  rw [← Fintype.prod_sum]
  simp [hsum]

private lemma prodProb_eq_exp {E : Type u} {p : E → ℝ} (hp : ∀ x, 0 ≤ p x) (n : ℕ)
    {w : Fin n → E} (hw : 0 < prodProb p n w) :
    prodProb p n w = Real.exp (-wordLog p n w) := by
  have hpos : ∀ i : Fin n, 0 < p (w i) := by
    intro i
    rcases lt_or_eq_of_le (hp (w i)) with hlt | heq
    · exact hlt
    · exfalso
      have h0 : prodProb p n w = 0 := by
        unfold prodProb
        exact Finset.prod_eq_zero (Finset.mem_univ i) heq.symm
      linarith
  unfold prodProb wordLog negLog
  rw [← Finset.sum_neg_distrib]
  simp_rw [neg_neg]
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => (Real.exp_log (hpos i)).symm

private lemma sum_prodProb_mul_coord {E : Type u} [Fintype E] {p : E → ℝ}
    (hsum : ∑ x, p x = 1) (n : ℕ) (g : E → ℝ) (i : Fin n) :
    ∑ w : Fin n → E, prodProb p n w * g (w i) = ∑ x : E, p x * g x := by
  classical
  let F : Fin n → E → ℝ := fun k x => if k = i then p x * g x else p x
  have h1 : (∏ k : Fin n, ∑ x : E, F k x) = ∑ x : E, p x * g x := by
    have hterm : ∀ k : Fin n, (∑ x : E, F k x) = if k = i then ∑ x : E, p x * g x else 1 := by
      intro k
      by_cases hki : k = i
      · simp [F, hki]
      · simp [F, hki, hsum]
    simp_rw [hterm]
    rw [Finset.prod_ite_eq']
    simp
  have h2 : (∏ k : Fin n, ∑ x : E, F k x) = ∑ w : Fin n → E, prodProb p n w * g (w i) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold prodProb
    have hprod : (∏ k : Fin n, F k (w k)) =
        (∏ k ∈ Finset.univ.erase i, p (w k)) * (p (w i) * g (w i)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k => F k (w k)) (Finset.mem_univ i)]
      have h1' : F i (w i) = p (w i) * g (w i) := by simp [F]
      have h2' : ∏ k ∈ Finset.univ.erase i, F k (w k) = ∏ k ∈ Finset.univ.erase i, p (w k) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hne : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [F, hne]
      rw [h1', h2', mul_comm]
    rw [hprod, ← Finset.mul_prod_erase Finset.univ (fun k => p (w k)) (Finset.mem_univ i)]
    ring
  rw [← h2, h1]

private lemma sum_prodProb_mul_two_coords {E : Type u} [Fintype E] {p : E → ℝ}
    (hsum : ∑ x, p x = 1) (n : ℕ) (g : E → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∑ w : Fin n → E, prodProb p n w * (g (w i) * g (w j)) = (∑ x : E, p x * g x) ^ 2 := by
  classical
  let F : Fin n → E → ℝ := fun k x =>
    if k = i then p x * g x else if k = j then p x * g x else p x
  have h1 : (∏ k : Fin n, ∑ x : E, F k x) = (∑ x : E, p x * g x) ^ 2 := by
    have hterm : ∀ k : Fin n,
        (∑ x : E, F k x) = if k = i then ∑ x : E, p x * g x else
          if k = j then ∑ x : E, p x * g x else 1 := by
      intro k
      by_cases hki : k = i
      · simp [F, hki]
      · by_cases hkj : k = j
        · simp [F, hkj]
        · simp [F, hki, hkj, hsum]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => ∑ x : E, F k x) (Finset.mem_univ i)]
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => ∑ x : E, F k x) hjmem]
    have hi_val : ∑ x : E, F i x = ∑ x : E, p x * g x := by simp [F]
    have hj_val : ∑ x : E, F j x = ∑ x : E, p x * g x := by simp [F, hij.symm]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, ∑ x : E, F k x = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [hterm k, if_neg hki, if_neg hkj]
    rw [hi_val, hj_val, hrest, mul_one, sq]
  have h2 : (∏ k : Fin n, ∑ x : E, F k x) =
      ∑ w : Fin n → E, prodProb p n w * (g (w i) * g (w j)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold prodProb
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun k => F k (w k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => F k (w k)) hjmem,
      ← Finset.mul_prod_erase Finset.univ (fun k => p (w k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => p (w k)) hjmem]
    have hi_val : F i (w i) = p (w i) * g (w i) := by simp [F]
    have hj_val : F j (w j) = p (w j) * g (w j) := by simp [F, hij.symm]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, F k (w k) =
        ∏ k ∈ (Finset.univ.erase i).erase j, p (w k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [F, hki, hkj]
    rw [hi_val, hj_val, hrest]
    ring
  rw [← h2, h1]

private lemma second_moment_wordLog {E : Type u} [Fintype E] {p : E → ℝ}
    (hsum : ∑ x, p x = 1) (n : ℕ) :
    let H := ∑ x : E, Real.negMulLog (p x)
    let V := ∑ x : E, p x * (negLog p x - H) ^ 2
    ∑ w : Fin n → E, prodProb p n w * (wordLog p n w - (n : ℝ) * H) ^ 2 = (n : ℝ) * V := by
  intro H V
  let g : E → ℝ := fun x => negLog p x - H
  have hmean_g : ∑ x : E, p x * g x = 0 := by
    have h1 : ∀ x : E, p x * g x = Real.negMulLog (p x) - p x * H := by
      intro x
      dsimp only [g, negLog, Real.negMulLog]
      ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    exact sub_self H
  have hdiff : ∀ w : Fin n → E, wordLog p n w - (n : ℝ) * H = ∑ i : Fin n, g (w i) := by
    intro w
    unfold wordLog
    dsimp only [g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hdiff]
  have hexp : ∀ w : Fin n → E,
      prodProb p n w * (∑ i : Fin n, g (w i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, prodProb p n w * (g (w i) * g (w j)) := by
    intro w
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : (∑ i : Fin n, ∑ w : Fin n → E, ∑ j : Fin n, prodProb p n w * (g (w i) * g (w j))) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ w : Fin n → E, prodProb p n w * (g (w i) * g (w j)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hswap]
  have hinner : ∀ i j : Fin n,
      (∑ w : Fin n → E, prodProb p n w * (g (w i) * g (w j))) = if i = j then V else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hsq : ∀ w : Fin n → E, prodProb p n w * (g (w i) * g (w i)) =
          prodProb p n w * (g (w i)) ^ 2 := fun w => by ring
      simp_rw [hsq]
      exact sum_prodProb_mul_coord hsum n (fun x => g x ^ 2) i
    · rw [if_neg hij, sum_prodProb_mul_two_coords hsum n g hij, hmean_g, zero_pow (by decide)]
  simp_rw [hinner]
  simp [Finset.sum_ite_eq, Finset.mem_univ]

open Classical in
private lemma chebyshev_typical {E : Type u} [Fintype E] {p : E → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) (n : ℕ) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    let H := ∑ x : E, Real.negMulLog (p x)
    let V := ∑ x : E, p x * (negLog p x - H) ^ 2
    let T := Finset.univ.filter (fun w : Fin n → E =>
      0 < prodProb p n w ∧ |wordLog p n w - (n : ℝ) * H| ≤ (n : ℝ) * δ)
    ∑ w ∈ Tᶜ, prodProb p n w ≤ V / ((n : ℝ) * δ ^ 2) := by
  intro H V T
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnd_pos : 0 < ((n : ℝ) * δ) ^ 2 := by positivity
  have hle_term : ∀ w ∈ Tᶜ,
      prodProb p n w ≤ prodProb p n w * (wordLog p n w - (n : ℝ) * H) ^ 2 / ((n : ℝ) * δ) ^ 2 := by
    intro w hw
    rw [Finset.mem_compl, Finset.mem_filter] at hw
    have hw_not : ¬ (0 < prodProb p n w ∧ |wordLog p n w - (n : ℝ) * H| ≤ (n : ℝ) * δ) :=
      fun h => hw ⟨Finset.mem_univ w, h⟩
    rcases eq_or_lt_of_le (prodProb_nonneg hp n w) with h0 | hpos
    · rw [← h0]; simp
    · have hgt : (n : ℝ) * δ < |wordLog p n w - (n : ℝ) * H| := by
        by_contra hle
        push Not at hle
        exact hw_not ⟨hpos, hle⟩
      have hsq : ((n : ℝ) * δ) ^ 2 ≤ (wordLog p n w - (n : ℝ) * H) ^ 2 := by
        have hnd0 : 0 ≤ (n : ℝ) * δ := by positivity
        have h1 : ((n : ℝ) * δ) ^ 2 ≤ |wordLog p n w - (n : ℝ) * H| ^ 2 := by
          nlinarith [abs_nonneg (wordLog p n w - (n : ℝ) * H)]
        rwa [sq_abs] at h1
      rw [le_div_iff₀ hnd_pos]
      nlinarith
  calc ∑ w ∈ Tᶜ, prodProb p n w
      ≤ ∑ w ∈ Tᶜ, prodProb p n w * (wordLog p n w - (n : ℝ) * H) ^ 2 / ((n : ℝ) * δ) ^ 2 :=
        Finset.sum_le_sum hle_term
    _ ≤ ∑ w : Fin n → E, prodProb p n w * (wordLog p n w - (n : ℝ) * H) ^ 2 / ((n : ℝ) * δ) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun w => by
          have := prodProb_nonneg hp n w
          positivity
    _ = (∑ w : Fin n → E, prodProb p n w * (wordLog p n w - (n : ℝ) * H) ^ 2) / ((n : ℝ) * δ) ^ 2 := by
        rw [Finset.sum_div]
    _ = ((n : ℝ) * V) / ((n : ℝ) * δ) ^ 2 := by rw [second_moment_wordLog hsum n]
    _ = V / ((n : ℝ) * δ ^ 2) := by
        field_simp [hn_pos.ne', hδ.ne']

private lemma coverSize_pos {E : Type u} [Fintype E] {p : E → ℝ} (hsum : ∑ x, p x = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) : 0 < coverSize p ε n := by
  unfold coverSize
  set S : Set ℕ := {k : ℕ | ∃ A : Finset (Fin n → E), A.card = k ∧
    1 - ε ≤ ∑ w ∈ A, ∏ i : Fin n, p (w i)}
  have hne : S.Nonempty := by
    refine ⟨(Finset.univ : Finset (Fin n → E)).card, Finset.univ, rfl, ?_⟩
    have h1 := sum_prodProb hsum n
    unfold prodProb at h1
    linarith
  obtain ⟨A, hAcard, hAmass⟩ := Nat.sInf_mem hne
  by_contra h0
  have hEq0 : sInf S = 0 := by omega
  rw [hEq0] at hAcard
  have hAempty : A = ∅ := Finset.card_eq_zero.mp hAcard
  rw [hAempty, Finset.sum_empty] at hAmass
  linarith

end MO423128Proof

open MO423128Proof Classical in
theorem OMA.solution : type_of% @OMA.S_mo_423128.main := by
  intro E _ p hp hsum ε hε0 hε1
  set H : ℝ := ∑ x : E, Real.negMulLog (p x)
  set V : ℝ := ∑ x : E, p x * (negLog p x - H) ^ 2
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (sq_nonneg _)
  rw [Metric.tendsto_atTop]
  intro η hη
  set δ : ℝ := η / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have h1mε : 0 < (1 - ε) / 2 := by linarith
  set m : ℝ := min ε ((1 - ε) / 2)
  have hm_pos : 0 < m := lt_min hε0 h1mε
  -- Choose threshold N so that:
  -- (1) 1 ≤ N
  -- (2) V / (N * δ^2) ≤ m
  -- (3) |log ((1 - ε) / 2)| / N ≤ δ
  obtain ⟨N1, hN1⟩ := exists_nat_gt (V / (m * δ ^ 2))
  obtain ⟨N2, hN2⟩ := exists_nat_gt (|Real.log ((1 - ε) / 2)| / δ)
  refine ⟨max 1 (max N1 N2), fun n hn => ?_⟩
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hcheb_le : V / ((n : ℝ) * δ ^ 2) ≤ m := by
    have h1 : V / (m * δ ^ 2) < (n : ℝ) := lt_of_lt_of_le hN1 (by exact_mod_cast (show N1 ≤ n by omega))
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hlog_err : |Real.log ((1 - ε) / 2)| / (n : ℝ) ≤ δ := by
    have h1 : |Real.log ((1 - ε) / 2)| / δ < (n : ℝ) :=
      lt_of_lt_of_le hN2 (by exact_mod_cast (show N2 ≤ n by omega))
    rw [div_lt_iff₀ hδ] at h1
    rw [div_le_iff₀ hn_r]
    linarith
  set T : Finset (Fin n → E) := Finset.univ.filter (fun w : Fin n → E =>
    0 < prodProb p n w ∧ |wordLog p n w - (n : ℝ) * H| ≤ (n : ℝ) * δ)
  have hTc : ∑ w ∈ Tᶜ, prodProb p n w ≤ V / ((n : ℝ) * δ ^ 2) :=
    chebyshev_typical hp hsum n hn_pos hδ
  have hT_mass : 1 - V / ((n : ℝ) * δ ^ 2) ≤ ∑ w ∈ T, prodProb p n w := by
    have hadd := Finset.sum_add_sum_compl T (prodProb p n)
    rw [sum_prodProb hsum n] at hadd
    linarith
  -- Upper bound: coverSize p ε n ≤ exp (n * (H + δ))
  have hS_upper : (coverSize p ε n : ℝ) ≤ Real.exp ((n : ℝ) * (H + δ)) := by
    have hT_qual : 1 - ε ≤ ∑ w ∈ T, ∏ i : Fin n, p (w i) := by
      have hm1 : m ≤ ε := min_le_left _ _
      change 1 - ε ≤ ∑ w ∈ T, prodProb p n w
      linarith
    have hle_card : coverSize p ε n ≤ T.card := by
      unfold coverSize
      exact Nat.sInf_le ⟨T, rfl, hT_qual⟩
    have hcard_le : (T.card : ℝ) * Real.exp (-(n : ℝ) * (H + δ)) ≤ 1 := by
      have hterm : ∀ w ∈ T, Real.exp (-(n : ℝ) * (H + δ)) ≤ prodProb p n w := by
        intro w hw
        have hw' := (Finset.mem_filter.mp hw).2
        rw [prodProb_eq_exp hp n hw'.1]
        apply Real.exp_le_exp.mpr
        have habs := (abs_le.mp hw'.2).2
        linarith
      calc (T.card : ℝ) * Real.exp (-(n : ℝ) * (H + δ))
          = ∑ _w ∈ T, Real.exp (-(n : ℝ) * (H + δ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ T, prodProb p n w := Finset.sum_le_sum hterm
        _ ≤ ∑ w : Fin n → E, prodProb p n w :=
            Finset.sum_le_univ_sum_of_nonneg (prodProb_nonneg hp n)
        _ = 1 := sum_prodProb hsum n
    have hT_le_exp : (T.card : ℝ) ≤ Real.exp ((n : ℝ) * (H + δ)) := by
      have hmul : Real.exp (-(n : ℝ) * (H + δ)) * Real.exp ((n : ℝ) * (H + δ)) = 1 := by
        rw [← Real.exp_add]
        have : -(n : ℝ) * (H + δ) + (n : ℝ) * (H + δ) = 0 := by ring
        rw [this, Real.exp_zero]
      have hpos : 0 < Real.exp ((n : ℝ) * (H + δ)) := Real.exp_pos _
      calc (T.card : ℝ)
          = ((T.card : ℝ) * Real.exp (-(n : ℝ) * (H + δ))) * Real.exp ((n : ℝ) * (H + δ)) := by
            rw [mul_assoc, hmul, mul_one]
        _ ≤ 1 * Real.exp ((n : ℝ) * (H + δ)) := by gcongr
        _ = Real.exp ((n : ℝ) * (H + δ)) := one_mul _
    exact (Nat.cast_le.mpr hle_card).trans hT_le_exp
  -- Lower bound: ((1 - ε) / 2) * exp (n * (H - δ)) ≤ coverSize p ε n
  have hS_lower : ((1 - ε) / 2) * Real.exp ((n : ℝ) * (H - δ)) ≤ (coverSize p ε n : ℝ) := by
    set S : Set ℕ := {k : ℕ | ∃ A : Finset (Fin n → E), A.card = k ∧
      1 - ε ≤ ∑ w ∈ A, ∏ i : Fin n, p (w i)}
    have hne : S.Nonempty := by
      refine ⟨(Finset.univ : Finset (Fin n → E)).card, Finset.univ, rfl, ?_⟩
      have h1 := sum_prodProb hsum n
      unfold prodProb at h1
      linarith
    obtain ⟨A, hAcard, hAmass⟩ := Nat.sInf_mem hne
    have hAmass' : 1 - ε ≤ ∑ w ∈ A, prodProb p n w := hAmass
    have hsplit : ∑ w ∈ A, prodProb p n w =
        (∑ w ∈ A ∩ T, prodProb p n w) + (∑ w ∈ A \ T, prodProb p n w) := by
      have hdisj : Disjoint (A ∩ T) (A \ T) := Finset.disjoint_iff_inter_eq_empty.mpr (by
        ext w; simp)
      have hunion : (A ∩ T) ∪ (A \ T) = A := by
        ext w; simp; tauto
      rw [← Finset.sum_union hdisj, hunion]
    have hsdiff_le : ∑ w ∈ A \ T, prodProb p n w ≤ (1 - ε) / 2 := by
      have hsub : A \ T ⊆ Tᶜ := fun w hw => by
        rw [Finset.mem_sdiff] at hw
        exact Finset.mem_compl.mpr hw.2
      have hm2 : m ≤ (1 - ε) / 2 := min_le_right _ _
      calc ∑ w ∈ A \ T, prodProb p n w
          ≤ ∑ w ∈ Tᶜ, prodProb p n w :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => prodProb_nonneg hp n w
        _ ≤ V / ((n : ℝ) * δ ^ 2) := hTc
        _ ≤ m := hcheb_le
        _ ≤ (1 - ε) / 2 := hm2
    have hinter_ge : (1 - ε) / 2 ≤ ∑ w ∈ A ∩ T, prodProb p n w := by linarith
    have hinter_le : ∑ w ∈ A ∩ T, prodProb p n w ≤
        ((A ∩ T).card : ℝ) * Real.exp (-(n : ℝ) * (H - δ)) := by
      have hterm : ∀ w ∈ A ∩ T, prodProb p n w ≤ Real.exp (-(n : ℝ) * (H - δ)) := by
        intro w hw
        have hwT := (Finset.mem_inter.mp hw).2
        have hw' := (Finset.mem_filter.mp hwT).2
        rw [prodProb_eq_exp hp n hw'.1]
        apply Real.exp_le_exp.mpr
        have habs := (abs_le.mp hw'.2).1
        linarith
      calc ∑ w ∈ A ∩ T, prodProb p n w
          ≤ ∑ _w ∈ A ∩ T, Real.exp (-(n : ℝ) * (H - δ)) := Finset.sum_le_sum hterm
        _ = ((A ∩ T).card : ℝ) * Real.exp (-(n : ℝ) * (H - δ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hcard_inter : ((A ∩ T).card : ℝ) ≤ (coverSize p ε n : ℝ) := by
      have h1 : (A ∩ T).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      rw [hAcard] at h1
      exact_mod_cast h1
    have h1 : (1 - ε) / 2 ≤ (coverSize p ε n : ℝ) * Real.exp (-(n : ℝ) * (H - δ)) := by
      have hpos : 0 ≤ Real.exp (-(n : ℝ) * (H - δ)) := (Real.exp_pos _).le
      calc (1 - ε) / 2
          ≤ ((A ∩ T).card : ℝ) * Real.exp (-(n : ℝ) * (H - δ)) := hinter_ge.trans hinter_le
        _ ≤ (coverSize p ε n : ℝ) * Real.exp (-(n : ℝ) * (H - δ)) := by gcongr
    have hmul : Real.exp (-(n : ℝ) * (H - δ)) * Real.exp ((n : ℝ) * (H - δ)) = 1 := by
      rw [← Real.exp_add]
      have : -(n : ℝ) * (H - δ) + (n : ℝ) * (H - δ) = 0 := by ring
      rw [this, Real.exp_zero]
    have hpos : 0 < Real.exp ((n : ℝ) * (H - δ)) := Real.exp_pos _
    calc ((1 - ε) / 2) * Real.exp ((n : ℝ) * (H - δ))
        ≤ ((coverSize p ε n : ℝ) * Real.exp (-(n : ℝ) * (H - δ))) *
            Real.exp ((n : ℝ) * (H - δ)) := by gcongr
      _ = (coverSize p ε n : ℝ) := by rw [mul_assoc, hmul, mul_one]
  -- Take logs and conclude dist < η
  have hcs_pos : (0 : ℝ) < (coverSize p ε n : ℝ) := by
    exact_mod_cast coverSize_pos hsum hε0 hε1 n
  have hlog_upper : Real.log (coverSize p ε n : ℝ) / (n : ℝ) ≤ H + δ := by
    have h1 := Real.log_le_log hcs_pos hS_upper
    rw [Real.log_exp] at h1
    rw [div_le_iff₀ hn_r]
    linarith
  have hlog_lower : H - δ + Real.log ((1 - ε) / 2) / (n : ℝ) ≤
      Real.log (coverSize p ε n : ℝ) / (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hS_lower
    rw [Real.log_mul h1mε.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 : ((n : ℝ) * (H - δ) + Real.log ((1 - ε) / 2)) / (n : ℝ) ≤
        Real.log (coverSize p ε n : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn_r.le
    have hEq : ((n : ℝ) * (H - δ) + Real.log ((1 - ε) / 2)) / (n : ℝ) =
        H - δ + Real.log ((1 - ε) / 2) / (n : ℝ) := by
      rw [add_div, mul_div_cancel_left₀ _ hn_r.ne']
    linarith
  have hlog_neg_err : -δ ≤ Real.log ((1 - ε) / 2) / (n : ℝ) := by
    have h1 : -|Real.log ((1 - ε) / 2)| ≤ Real.log ((1 - ε) / 2) := neg_abs_le _
    have h2 : -(|Real.log ((1 - ε) / 2)| / (n : ℝ)) ≤ Real.log ((1 - ε) / 2) / (n : ℝ) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right h1 hn_r.le
    linarith
  rw [Real.dist_eq, abs_lt]
  have hδ_eq : δ = η / 3 := rfl
  constructor
  · linarith
  · linarith
