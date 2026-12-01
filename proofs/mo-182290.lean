import OMAStatements.S_mo_182290
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter
open scoped BigOperators Classical Topology

namespace OMA.P_mo_182290

open OMA.S_mo_182290

/-! ## Step 1: Product space on edge indicators -/

abbrev Pairs (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

private noncomputable def edgeMap {n : ℕ} : Graph n ≃ (Pairs n → Bool) where
  toFun G e := decide (G.Adj e.1.1 e.1.2)
  invFun b :=
    { Adj := fun i j =>
        if h1 : i < j then b ⟨(i, j), h1⟩ = true
        else if h2 : j < i then b ⟨(j, i), h2⟩ = true
        else False
      symm := ⟨by
        intro i j h
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp only [hlt, ↓reduceDIte] at h
          have hn : ¬ (j < i) := not_lt.mpr hlt.le
          simp only [hn, ↓reduceDIte, hlt, h]
        · simp at h
        · have hn : ¬ (i < j) := not_lt.mpr hgt.le
          simp only [hn, ↓reduceDIte, hgt] at h
          simp only [hgt, ↓reduceDIte, h]⟩
      loopless := ⟨by
        intro i h
        simp at h⟩ }
  left_inv G := by
    ext i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt]
    · simp
    · have hn : ¬ (i < j) := not_lt.mpr hgt.le
      simp [hn, hgt, SimpleGraph.adj_comm]
  right_inv b := by
    ext ⟨⟨i, j⟩, hij⟩
    simp [hij]

private lemma edgeMap_symm_adj {n : ℕ} (b : Pairs n → Bool) {i j : Fin n} :
    (edgeMap.symm b).Adj i j ↔
      if h1 : i < j then b ⟨(i, j), h1⟩ = true
      else if h2 : j < i then b ⟨(j, i), h2⟩ = true
      else False := Iff.rfl

private lemma card_pairs (n : ℕ) : Fintype.card (Pairs n) = n.choose 2 := by
  unfold Pairs
  rw [Fintype.card_subtype]
  let S := Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)
  let T := Finset.powersetCard 2 (Finset.univ : Finset (Fin n))
  have hST : S.card = T.card := by
    refine Finset.card_bij (fun p _ => {p.1, p.2}) (fun p hp => ?_) (fun p hp q hq h => ?_)
      (fun A hA => ?_)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [T, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact Finset.card_pair hp.ne
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← h]; simp
      have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hp.ne
      · exact Prod.ext h1 h2
      · exfalso; exact lt_asymm hp (h1 ▸ h2 ▸ hq)
      · exact absurd (h1.trans h2.symm) hp.ne
    · simp only [T, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
      rcases Finset.card_eq_two.mp hA with ⟨a, b, hab, rfl⟩
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact ⟨(a, b), by simp [S, hlt], rfl⟩
      · exact absurd rfl hab
      · exact ⟨(b, a), by simp [S, hgt], by ext x; simp [or_comm]⟩
  rw [show (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)).card = S.card from rfl,
    hST, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_edgeFinset_eq {n : ℕ} (G : Graph n) :
    G.edgeFinset.card = (Finset.univ.filter (fun e : Pairs n => edgeMap G e = true)).card := by
  symm
  refine Finset.card_bij (fun e _ => s(e.1.1, e.1.2)) (fun e he => ?_) (fun e1 he1 e2 he2 h => ?_)
    (fun s hs => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeMap, Equiv.coe_fn_mk,
      decide_eq_true_eq] at he
    exact SimpleGraph.mem_edgeFinset.mpr he
  · rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exfalso; exact lt_asymm e1.2 (h1 ▸ h2 ▸ e2.2)
  · induction s using Sym2.ind with | _ a b =>
    have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp hs
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · refine ⟨⟨(a, b), hlt⟩, ?_, rfl⟩
      simp [edgeMap, hadj]
    · exact absurd hadj (G.loopless.irrefl a)
    · refine ⟨⟨(b, a), hgt⟩, ?_, Sym2.eq_swap⟩
      simp [edgeMap, hadj.symm]

private noncomputable def wProb {n : ℕ} (p : ℝ) (b : Pairs n → Bool) : ℝ :=
  ∏ e : Pairs n, if b e then p else 1 - p

private lemma wProb_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Pairs n → Bool) :
    0 ≤ wProb p b := by
  refine Finset.prod_nonneg fun e _ => ?_
  by_cases h : b e = true <;> simp [h, hp0, sub_nonneg.mpr hp1]

private lemma weight_eq_wProb {n : ℕ} (p : ℝ) (G : Graph n) :
    weight p G = wProb p (edgeMap G) := by
  unfold weight wProb
  have hcard : G.edgeFinset.card = (Finset.univ.filter (fun e : Pairs n => edgeMap G e = true)).card :=
    card_edgeFinset_eq G
  have hnot : n.choose 2 - G.edgeFinset.card =
      (Finset.univ.filter (fun e : Pairs n => ¬ (edgeMap G e = true))).card := by
    rw [hcard, ← card_pairs n, ← Finset.card_univ]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Pairs n)))
      (p := fun e => edgeMap G e = true)
    omega
  rw [hnot, hcard, ← Finset.prod_const, ← Finset.prod_const]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Pairs n))
    (fun e => edgeMap G e = true) (fun e => if edgeMap G e = true then p else 1 - p)]
  congr 1
  · refine Finset.prod_congr rfl fun e he => ?_
    simp [(Finset.mem_filter.mp he).2]
  · refine Finset.prod_congr rfl fun e he => ?_
    simp [(Finset.mem_filter.mp he).2]

private noncomputable def E_prob (n : ℕ) (p : ℝ) (f : (Pairs n → Bool) → ℝ) : ℝ :=
  ∑ b : Pairs n → Bool, wProb p b * f b

private lemma expected_eq_E_prob (n : ℕ) (p : ℝ) (f : Graph n → ℝ) :
    expected n p f = E_prob n p (fun b => f (edgeMap.symm b)) := by
  unfold expected E_prob
  refine Fintype.sum_equiv edgeMap _ _ fun G => ?_
  dsimp only
  rw [weight_eq_wProb, edgeMap.symm_apply_apply]

private lemma E_prob_prod_factor (n : ℕ) (p : ℝ) (g : Pairs n → Bool → ℝ) :
    E_prob n p (fun b => ∏ e : Pairs n, g e (b e)) =
      ∏ e : Pairs n, (p * g e true + (1 - p) * g e false) := by
  unfold E_prob wProb
  have h1 : ∀ b : Pairs n → Bool,
      (∏ e : Pairs n, if b e then p else 1 - p) * (∏ e : Pairs n, g e (b e)) =
        ∏ e : Pairs n, (if b e then p else 1 - p) * g e (b e) :=
    fun b => (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun e (x : Bool) => (if x then p else 1 - p) * g e x)]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp

private lemma E_prob_const (n : ℕ) (p c : ℝ) : E_prob n p (fun _ => c) = c := by
  have h1 : E_prob n p (fun _ => (1 : ℝ)) = 1 := by
    have := E_prob_prod_factor n p (fun _ _ => 1)
    simpa using this
  unfold E_prob at h1 ⊢
  calc ∑ b : Pairs n → Bool, wProb p b * c
      = (∑ b : Pairs n → Bool, wProb p b * 1) * c := by
          simp_rw [mul_one, Finset.sum_mul]
    _ = 1 * c := by rw [h1]
    _ = c := one_mul c

private lemma E_prob_add (n : ℕ) (p : ℝ) (f g : (Pairs n → Bool) → ℝ) :
    E_prob n p (fun b => f b + g b) = E_prob n p f + E_prob n p g := by
  simp only [E_prob, mul_add, Finset.sum_add_distrib]

private lemma E_prob_sub (n : ℕ) (p : ℝ) (f g : (Pairs n → Bool) → ℝ) :
    E_prob n p (fun b => f b - g b) = E_prob n p f - E_prob n p g := by
  simp only [E_prob, mul_sub, Finset.sum_sub_distrib]

private lemma E_prob_smul (n : ℕ) (p c : ℝ) (f : (Pairs n → Bool) → ℝ) :
    E_prob n p (fun b => c * f b) = c * E_prob n p f := by
  simp only [E_prob, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

private lemma E_prob_sum {ι : Type*} (s : Finset ι) (n : ℕ) (p : ℝ) (f : ι → (Pairs n → Bool) → ℝ) :
    E_prob n p (fun b => ∑ x ∈ s, f x b) = ∑ x ∈ s, E_prob n p (f x) := by
  simp only [E_prob, Finset.mul_sum]
  exact Finset.sum_comm

private lemma E_prob_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : (Pairs n → Bool) → ℝ} (hf : ∀ b, 0 ≤ f b) : 0 ≤ E_prob n p f :=
  Finset.sum_nonneg fun b _ => mul_nonneg (wProb_nonneg hp0 hp1 b) (hf b)

private lemma E_prob_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : (Pairs n → Bool) → ℝ} (hfg : ∀ b, f b ≤ g b) : E_prob n p f ≤ E_prob n p g :=
  Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hfg b) (wProb_nonneg hp0 hp1 b)

private lemma abs_E_prob_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Pairs n → Bool) → ℝ) : |E_prob n p f| ≤ E_prob n p (fun b => |f b|) := by
  unfold E_prob
  calc |∑ b, wProb p b * f b|
      ≤ ∑ b, |wProb p b * f b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b, wProb p b * |f b| := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [abs_mul, abs_of_nonneg (wProb_nonneg hp0 hp1 b)]

private lemma E_prob_cauchy_schwarz {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f g : (Pairs n → Bool) → ℝ) :
    (E_prob n p (fun b => f b * g b)) ^ 2 ≤
      E_prob n p (fun b => f b ^ 2) * E_prob n p (fun b => g b ^ 2) := by
  unfold E_prob
  have h1 : (∑ b : Pairs n → Bool, wProb p b * (f b * g b)) =
      ∑ b : Pairs n → Bool, (Real.sqrt (wProb p b) * f b) * (Real.sqrt (wProb p b) * g b) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    have hw := wProb_nonneg hp0 hp1 b
    calc wProb p b * (f b * g b)
        = (Real.sqrt (wProb p b) * Real.sqrt (wProb p b)) * (f b * g b) := by
            rw [Real.mul_self_sqrt hw]
      _ = (Real.sqrt (wProb p b) * f b) * (Real.sqrt (wProb p b) * g b) := by ring
  have h2 : ∑ b : Pairs n → Bool, (Real.sqrt (wProb p b) * f b) ^ 2 =
      ∑ b : Pairs n → Bool, wProb p b * f b ^ 2 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_pow, Real.sq_sqrt (wProb_nonneg hp0 hp1 b)]
  have h3 : ∑ b : Pairs n → Bool, (Real.sqrt (wProb p b) * g b) ^ 2 =
      ∑ b : Pairs n → Bool, wProb p b * g b ^ 2 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_pow, Real.sq_sqrt (wProb_nonneg hp0 hp1 b)]
  rw [h1, ← h2, ← h3]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

private lemma E_prob_markov {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : (Pairs n → Bool) → Prop) (f : (Pairs n → Bool) → ℝ)
    (hf : ∀ b, 0 ≤ f b) {t : ℝ} (ht : 0 < t) (hP : ∀ b, P b → t ≤ f b) :
    E_prob n p (fun b => if P b then 1 else 0) ≤ E_prob n p f / t := by
  rw [le_div_iff₀ ht, mul_comm, ← E_prob_smul]
  refine E_prob_mono hp0 hp1 fun b => ?_
  by_cases hb : P b
  · simp [hb, hP b hb]
  · simp [hb]
    exact hf b

/-! ## Step 2: Algebraic bounds and identities for numerator and denominator -/

private lemma denominator_nonneg {n : ℕ} (G : Graph n) : 0 ≤ denominator G := by
  unfold denominator
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => Real.sqrt (degree G i)) (fun i => degree G i * Real.sqrt (degree G i))
  have hd : ∀ i : Fin n, 0 ≤ degree G i := fun i => Nat.cast_nonneg _
  have h1 : ∑ i : Fin n, Real.sqrt (degree G i) * (degree G i * Real.sqrt (degree G i)) =
      ∑ i : Fin n, degree G i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc Real.sqrt (degree G i) * (degree G i * Real.sqrt (degree G i))
        = degree G i * (Real.sqrt (degree G i) * Real.sqrt (degree G i)) := by ring
      _ = degree G i * degree G i := by rw [Real.mul_self_sqrt (hd i)]
      _ = degree G i ^ 2 := (sq _).symm
  have h2 : ∑ i : Fin n, (Real.sqrt (degree G i)) ^ 2 = ∑ i : Fin n, degree G i := by
    refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hd i)
  have h3 : ∑ i : Fin n, (degree G i * Real.sqrt (degree G i)) ^ 2 = ∑ i : Fin n, degree G i ^ 3 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (hd i)]
    ring
  rw [h1, h2, h3] at hcs
  linarith

private lemma denominator_ge_one_of_ne_zero {n : ℕ} {G : Graph n} (hD : denominator G ≠ 0) :
    1 ≤ denominator G := by
  let dZ : Fin n → ℤ := fun i => (G.degree i : ℤ)
  let DZ : ℤ := (∑ i : Fin n, dZ i) * (∑ i : Fin n, dZ i ^ 3) - (∑ i : Fin n, dZ i ^ 2) ^ 2
  have hcast : denominator G = (DZ : ℝ) := by
    simp only [denominator, degree, dZ, DZ]
    push_cast
    rfl
  rw [hcast] at hD ⊢
  have hDZ_ne : DZ ≠ 0 := fun h => hD (by simp [h])
  have hDZ_nonneg : 0 ≤ DZ := by
    have hR : 0 ≤ (DZ : ℝ) := by rw [← hcast]; exact denominator_nonneg G
    exact_mod_cast hR
  have hDZ_pos : 1 ≤ DZ := by omega
  exact_mod_cast hDZ_pos

private lemma abs_numerator_le_pow_six {n : ℕ} (G : Graph n) :
    |numerator G| ≤ (n : ℝ) ^ 6 := by
  unfold numerator
  have hd : ∀ i : Fin n, 0 ≤ degree G i ∧ degree G i ≤ (n : ℝ) := fun i => by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    simpa [degree] using (Nat.cast_le (α := ℝ)).mpr ((G.degree_lt_card_verts i).le.trans_eq (Fintype.card_fin n))
  have hs1 : ∑ i : Fin n, degree G i ≤ (n : ℝ) ^ 2 := by
    calc ∑ i : Fin n, degree G i ≤ ∑ _i : Fin n, (n : ℝ) := Finset.sum_le_sum fun i _ => (hd i).2
      _ = (n : ℝ) ^ 2 := by simp [sq]
  have hs2 : ∑ i : Fin n, degree G i ^ 2 ≤ (n : ℝ) ^ 3 := by
    calc ∑ i : Fin n, degree G i ^ 2
        ≤ ∑ _i : Fin n, (n : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hd i).1 (hd i).2 2
      _ = (n : ℝ) ^ 3 := by simp; ring
  have hedge : ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then degree G i * degree G j else 0) ≤
      (n : ℝ) ^ 4 := by
    calc ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then degree G i * degree G j else 0)
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (n : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · have hmul := mul_le_mul (hd i).2 (hd j).2 (hd j).1 (Nat.cast_nonneg n)
            linarith
          · positivity
      _ = (n : ℝ) ^ 4 := by simp; ring
  have h01 : 0 ≤ ∑ i : Fin n, degree G i := Finset.sum_nonneg fun i _ => (hd i).1
  have h02 : 0 ≤ ∑ i : Fin n, degree G i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h0e : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then degree G i * degree G j else 0 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact mul_nonneg (hd i).1 (hd j).1
      · exact le_rfl
  have hprod1 : (∑ i : Fin n, degree G i) *
      (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then degree G i * degree G j else 0) ≤ (n : ℝ) ^ 6 := by
    calc _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 4 := mul_le_mul hs1 hedge h0e (by positivity)
      _ = (n : ℝ) ^ 6 := by ring
  have hprod2 : (∑ i : Fin n, degree G i ^ 2) ^ 2 ≤ (n : ℝ) ^ 6 := by
    calc _ ≤ ((n : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ h02 hs2 2
      _ = (n : ℝ) ^ 6 := by ring
  rw [abs_le]
  constructor <;> nlinarith

private lemma denominator_eq_half_sum_sq {n : ℕ} (G : Graph n) :
    2 * denominator G = ∑ u : Fin n, ∑ v : Fin n,
      degree G u * degree G v * (degree G u - degree G v) ^ 2 := by
  unfold denominator
  have h1 : ∀ u v : Fin n,
      degree G u * degree G v * (degree G u - degree G v) ^ 2 =
        degree G u ^ 3 * degree G v - 2 * (degree G u ^ 2 * degree G v ^ 2) +
          degree G u * degree G v ^ 3 := fun u v => by ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ha : (∑ u : Fin n, ∑ v : Fin n, degree G u ^ 3 * degree G v) =
      (∑ u : Fin n, degree G u ^ 3) * (∑ v : Fin n, degree G v) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hb : (∑ u : Fin n, ∑ v : Fin n, 2 * (degree G u ^ 2 * degree G v ^ 2)) =
      2 * (∑ u : Fin n, degree G u ^ 2) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hc : (∑ u : Fin n, ∑ v : Fin n, degree G u * degree G v ^ 3) =
      (∑ u : Fin n, degree G u) * (∑ v : Fin n, degree G v ^ 3) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [ha, hb, hc]
  ring

private lemma degree_eq_sum_pairs {n : ℕ} (b : Pairs n → Bool) (i : Fin n) :
    degree (edgeMap.symm b) i =
      ∑ e : Pairs n, if (e.1.1 = i ∨ e.1.2 = i) then (if b e then (1 : ℝ) else 0) else 0 := by
  unfold degree
  have hcard : (edgeMap.symm b).degree i =
      (Finset.univ.filter (fun e : Pairs n => (e.1.1 = i ∨ e.1.2 = i) ∧ b e = true)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hfilt : (edgeMap.symm b).neighborFinset i =
        Finset.univ.filter (fun j => (edgeMap.symm b).Adj i j) := by
      ext j; simp
    rw [hfilt]
    refine Finset.card_bij (fun j hj =>
        if hij : i < j then ⟨(i, j), hij⟩ else ⟨(j, i), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hne : i ≠ j := (edgeMap.symm b).ne_of_adj hj
          exact lt_of_le_of_ne (not_lt.mp hij) hne.symm⟩)
      (fun j hj => ?_) (fun j1 hj1 j2 hj2 h => ?_) (fun e he => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases hij : i < j
      · simp only [hij, ↓reduceDIte, true_or, true_and]
        rw [edgeMap_symm_adj] at hj
        simpa [hij] using hj
      · have hne : i ≠ j := (edgeMap.symm b).ne_of_adj hj
        have hji : j < i := lt_of_le_of_ne (not_lt.mp hij) hne.symm
        simp only [hij, ↓reduceDIte, or_true, true_and]
        rw [edgeMap_symm_adj] at hj
        simpa [hij, hji] using hj
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      by_cases h1 : i < j1 <;> by_cases h2 : i < j2
      · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at h
        exact h.2
      · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at h
        exact absurd (h.2 ▸ h1) (lt_irrefl i)
      · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at h
        exact absurd (h.2 ▸ h2) (lt_irrefl j2)
      · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at h
        exact h.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he.1 with h1 | h2
      · refine ⟨e.1.2, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hlt : e.1.1 < e.1.2 := e.2
          rw [← h1, edgeMap_symm_adj]
          simpa [hlt] using he.2
        · have hlt : i < e.1.2 := h1 ▸ e.2
          simp only [hlt, ↓reduceDIte]
          ext <;> simp [h1]
      · refine ⟨e.1.1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hlt : e.1.1 < e.1.2 := e.2
          have hn : ¬ (e.1.2 < e.1.1) := not_lt.mpr hlt.le
          rw [← h2, edgeMap_symm_adj]
          simpa [hn, hlt] using he.2
        · have hlt : e.1.1 < i := h2 ▸ e.2
          have hn : ¬ (i < e.1.1) := not_lt.mpr hlt.le
          simp only [hn, ↓reduceDIte]
          ext <;> simp [h2]
  rw [hcard, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hor : e.1.1 = i ∨ e.1.2 = i <;> by_cases hbe : b e = true <;> simp [hor, hbe]

private lemma card_incident_pairs {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun e : Pairs n => e.1.1 = i ∨ e.1.2 = i)).card = n - 1 := by
  have hbij : (Finset.univ.filter (fun e : Pairs n => e.1.1 = i ∨ e.1.2 = i)).card =
      (Finset.univ.erase i).card := by
    refine Finset.card_bij (fun e _ => if e.1.1 = i then e.1.2 else e.1.1)
      (fun e he => ?_) (fun e1 he1 e2 he2 h => ?_) (fun j hj => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with h1 | h2
      · simp only [h1, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
        exact (h1 ▸ e.2).ne'
      · have hne : e.1.1 ≠ i := (h2 ▸ e.2).ne
        simp only [hne, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
        exact hne
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at h
        exact Subtype.ext (Prod.ext (h1.trans h2.symm) h)
      · have hne2 : e2.1.1 ≠ i := (h2 ▸ e2.2).ne
        simp only [h1, hne2, ↓reduceIte] at h
        exfalso; have := e1.2; have := e2.2; rw [h1] at *; rw [← h2] at *; omega
      · have hne1 : e1.1.1 ≠ i := (h1 ▸ e1.2).ne
        simp only [hne1, h2, ↓reduceIte] at h
        exfalso; have := e1.2; have := e2.2; rw [h2] at *; rw [← h1] at *; omega
      · have hne1 : e1.1.1 ≠ i := (h1 ▸ e1.2).ne
        have hne2 : e2.1.1 ≠ i := (h2 ▸ e2.2).ne
        simp only [hne1, hne2, ↓reduceIte] at h
        exact Subtype.ext (Prod.ext h (h1.trans h2.symm))
    · have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · refine ⟨⟨(i, j), hlt⟩, by simp, by simp⟩
      · exact absurd rfl hjne
      · refine ⟨⟨(j, i), hgt⟩, by simp, by simp [hgt.ne]⟩
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-! ## Step 3: Hoeffding lower bound on vertex degrees -/

private lemma exp_bernoulli_mgf {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : |t| ≤ 1) :
    p * Real.exp (t * (p - 1)) + (1 - p) * Real.exp (t * p) ≤ Real.exp (t ^ 2) := by
  have h1 : |t * (p - 1)| ≤ 1 := by
    rw [abs_mul]
    have hab : |p - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |t| * |p - 1| ≤ 1 * 1 := mul_le_mul ht hab (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h2 : |t * p| ≤ 1 := by
    rw [abs_mul]
    have hab : |p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |t| * |p| ≤ 1 * 1 := mul_le_mul ht hab (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hb1 : Real.exp (t * (p - 1)) ≤ 1 + t * (p - 1) + (t * (p - 1)) ^ 2 := by
    have h := (abs_sub_le_iff.mp (Real.exp_bound h1 (n := 2) zero_lt_two)).1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.succ_eq_add_one,
      Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at h
    have hsq : |t * (p - 1)| ^ 2 * ((2 + 1 : ℝ) / ((2 : ℝ) * 2)) ≤ (t * (p - 1)) ^ 2 := by
      rw [sq_abs]
      have : 0 ≤ (t * (p - 1)) ^ 2 := sq_nonneg _
      linarith
    linarith
  have hb2 : Real.exp (t * p) ≤ 1 + t * p + (t * p) ^ 2 := by
    have h := (abs_sub_le_iff.mp (Real.exp_bound h2 (n := 2) zero_lt_two)).1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.succ_eq_add_one,
      Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at h
    have hsq : |t * p| ^ 2 * ((2 + 1 : ℝ) / ((2 : ℝ) * 2)) ≤ (t * p) ^ 2 := by
      rw [sq_abs]
      have : 0 ≤ (t * p) ^ 2 := sq_nonneg _
      linarith
    linarith
  have hcomb : p * Real.exp (t * (p - 1)) + (1 - p) * Real.exp (t * p) ≤ 1 + t ^ 2 := by
    have hmul1 := mul_le_mul_of_nonneg_left hb1 hp0
    have hmul2 := mul_le_mul_of_nonneg_left hb2 (sub_nonneg.mpr hp1)
    have hid : p * (1 + t * (p - 1) + (t * (p - 1)) ^ 2) + (1 - p) * (1 + t * p + (t * p) ^ 2) =
        1 + p * (1 - p) * t ^ 2 := by ring
    have hp1p : p * (1 - p) ≤ 1 := by nlinarith
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg _
    nlinarith
  exact hcomb.trans (by linarith [Real.add_one_le_exp (t ^ 2)])

private lemma prob_degree_lt_half_mean {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (i : Fin n) :
    E_prob n p (fun b => if degree (edgeMap.symm b) i < (n - 1 : ℝ) * p / 2 then 1 else 0) ≤
      Real.exp (-(n - 1 : ℝ) * p ^ 2 / 16) := by
  by_cases hn : n ≤ 1
  · have hd0 : ∀ b : Pairs n → Bool, degree (edgeMap.symm b) i = 0 := fun b => by
      have hi := i.isLt
      have : (edgeMap.symm b).degree i < n :=
        ((edgeMap.symm b).degree_lt_card_verts i).trans_eq (Fintype.card_fin n)
      simp only [degree]
      have h0 : (edgeMap.symm b).degree i = 0 := by omega
      simp [h0]
    have hle : (n - 1 : ℝ) * p / 2 ≤ 0 := by
      have : (n : ℝ) ≤ 1 := by exact_mod_cast hn
      nlinarith
    have h0 : ∀ b, ¬ (degree (edgeMap.symm b) i < (n - 1 : ℝ) * p / 2) := fun b => by
      rw [hd0 b]; linarith
    have hzero : (fun b => if degree (edgeMap.symm b) i < (n - 1 : ℝ) * p / 2 then (1 : ℝ) else 0) =
        fun _ => 0 := funext fun b => if_neg (h0 b)
    rw [hzero, E_prob_const]
    positivity
  have hn1 : 1 ≤ n := by omega
  let S := Finset.univ.filter (fun e : Pairs n => e.1.1 = i ∨ e.1.2 = i)
  have hScard : S.card = n - 1 := card_incident_pairs i
  let t : ℝ := p / 4
  have ht_pos : 0 < t := by positivity
  have ht_abs : |t| ≤ 1 := by rw [abs_of_pos ht_pos]; dsimp only [t]; linarith
  let g : Pairs n → Bool → ℝ := fun e x =>
    if e ∈ S then Real.exp (t * (p - if x then 1 else 0)) else 1
  have hmgf_eq : ∀ b : Pairs n → Bool,
      Real.exp (t * ((n - 1 : ℝ) * p - degree (edgeMap.symm b) i)) = ∏ e : Pairs n, g e (b e) := by
    intro b
    have hexp_sum : (n - 1 : ℝ) * p - degree (edgeMap.symm b) i =
        ∑ e ∈ S, (p - if b e then (1 : ℝ) else 0) := by
      rw [degree_eq_sum_pairs]
      have hsub : (∑ e : Pairs n, if e.1.1 = i ∨ e.1.2 = i then (if b e then (1 : ℝ) else 0) else 0) =
          ∑ e ∈ S, (if b e then (1 : ℝ) else 0) := by
        rw [← Finset.sum_filter]
      rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul,
        Nat.cast_sub hn1, Nat.cast_one]
    rw [hexp_sum, Finset.mul_sum, Real.exp_sum]
    have hprod_S : ∏ e ∈ S, Real.exp (t * (p - if b e then 1 else 0)) = ∏ e : Pairs n, g e (b e) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e => e ∈ S) (fun e => g e (b e))]
      have htrue : Finset.univ.filter (fun e : Pairs n => e ∈ S) = S := by ext e; simp
      have hfalse : ∏ e ∈ Finset.univ.filter (fun e : Pairs n => e ∉ S), g e (b e) = 1 := by
        refine Finset.prod_eq_one fun e he => ?_
        have hns : e ∉ S := (Finset.mem_filter.mp he).2
        simp [g, hns]
      rw [hfalse, mul_one, htrue]
      refine Finset.prod_congr rfl fun e he => by simp [g, he]
    exact hprod_S
  have hmgf_le : E_prob n p (fun b => Real.exp (t * ((n - 1 : ℝ) * p - degree (edgeMap.symm b) i))) ≤
      Real.exp ((n - 1 : ℝ) * t ^ 2) := by
    simp_rw [hmgf_eq]
    rw [E_prob_prod_factor]
    have hprod_le : ∏ e : Pairs n, (p * g e true + (1 - p) * g e false) ≤
        ∏ _e ∈ S, Real.exp (t ^ 2) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e => e ∈ S)
        (fun e => p * g e true + (1 - p) * g e false)]
      have htrue : Finset.univ.filter (fun e : Pairs n => e ∈ S) = S := by ext e; simp
      have hfalse : ∏ e ∈ Finset.univ.filter (fun e : Pairs n => e ∉ S),
          (p * g e true + (1 - p) * g e false) = 1 := by
        refine Finset.prod_eq_one fun e he => ?_
        have hns : e ∉ S := (Finset.mem_filter.mp he).2
        simp [g, hns]
      rw [hfalse, mul_one, htrue]
      refine Finset.prod_le_prod (fun e he => ?_) (fun e he => ?_)
      · positivity
      · simp only [g, he, ↓reduceIte, Bool.false_eq_true, sub_zero]
        exact exp_bernoulli_mgf hp0.le hp1.le ht_abs
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_const, hScard, ← Real.exp_nat_mul, Nat.cast_sub hn1, Nat.cast_one]
  have hmarkov := E_prob_markov hp0.le hp1.le
    (fun b => degree (edgeMap.symm b) i < (n - 1 : ℝ) * p / 2)
    (fun b => Real.exp (t * ((n - 1 : ℝ) * p - degree (edgeMap.symm b) i)))
    (fun _ => (Real.exp_pos _).le)
    (Real.exp_pos ((n - 1 : ℝ) * p ^ 2 / 8))
    (fun b hb => by
      refine Real.exp_le_exp.mpr ?_
      have : t * ((n - 1 : ℝ) * p - degree (edgeMap.symm b) i) ≥ t * ((n - 1 : ℝ) * p / 2) := by
        gcongr
        linarith
      dsimp only [t] at this ⊢
      linarith)
  refine hmarkov.trans ?_
  rw [div_le_iff₀ (Real.exp_pos _)]
  calc E_prob n p (fun b => Real.exp (t * ((n - 1 : ℝ) * p - degree (edgeMap.symm b) i)))
      ≤ Real.exp ((n - 1 : ℝ) * t ^ 2) := hmgf_le
    _ = Real.exp (-(n - 1 : ℝ) * p ^ 2 / 16) * Real.exp ((n - 1 : ℝ) * p ^ 2 / 8) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [t]
        ring

/-! ## Step 4: Block-conditioning lower bound on denominator -/

private abbrev BlockIdx (n : ℕ) := Fin (n / 4) × Bool × {w : Fin n // n / 2 ≤ w.1}

private def blockPred (n : ℕ) (e : Pairs n) : Bool :=
  decide (e.1.1.1 < 2 * (n / 4) ∧ n / 2 ≤ e.1.2.1)

private def pairsSplitEquiv (n : ℕ) :
    Pairs n ≃ BlockIdx n ⊕ {e : Pairs n // blockPred n e = false} where
  toFun e :=
    if h : blockPred n e = true then
      have h' : e.1.1.1 < 2 * (n / 4) ∧ n / 2 ≤ e.1.2.1 := by simpa [blockPred] using h
      Sum.inl (⟨e.1.1.1 / 2, by omega⟩, decide (e.1.1.1 % 2 = 1), ⟨e.1.2, h'.2⟩)
    else
      Sum.inr ⟨e, Bool.eq_false_iff.mpr h⟩
  invFun
    | Sum.inl ⟨k, top, w⟩ =>
      have hlt : (if top then 2 * k.1 + 1 else 2 * k.1) < n := by
        have := k.isLt; cases top <;> dsimp <;> omega
      ⟨(⟨if top then 2 * k.1 + 1 else 2 * k.1, hlt⟩, w.1),
        by have := k.isLt; have := w.2; cases top <;> simp only [Fin.lt_def] <;> dsimp <;> omega⟩
    | Sum.inr e => e.1
  left_inv e := by
    by_cases h : blockPred n e = true
    · have h' : e.1.1.1 < 2 * (n / 4) ∧ n / 2 ≤ e.1.2.1 := by simpa [blockPred] using h
      simp only [h, ↓reduceDIte]
      ext <;> simp only []
      · by_cases hm : e.1.1.1 % 2 = 1 <;> simp [hm] <;> try omega
    · simp [h]
  right_inv x := by
    rcases x with ⟨k, top, w⟩ | ⟨e, he⟩
    · have hk := k.isLt
      have hw := w.2
      have hlt : (if top then 2 * k.1 + 1 else 2 * k.1) < n := by
        cases top <;> dsimp <;> omega
      have hpred : blockPred n
          ⟨(⟨if top then 2 * k.1 + 1 else 2 * k.1, hlt⟩, w.1),
            by cases top <;> simp only [Fin.lt_def] <;> dsimp <;> omega⟩ = true := by
        simp only [blockPred, decide_eq_true_eq]
        cases top <;> dsimp <;> omega
      simp only [hpred, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_, trivial⟩
      · ext; (cases top; simp; (simp; omega))
      · cases top <;> simp
    · have hn : ¬ (blockPred n e = true) := by simp [he]
      simp [hn]

private lemma E_prob_split_blocks (n : ℕ) (p : ℝ)
    (f : (Fin (n / 4) → (Bool × {w : Fin n // n / 2 ≤ w.1} → Bool)) →
         ({e : Pairs n // blockPred n e = false} → Bool) → ℝ) :
    E_prob n p (fun b => f
        (fun k bw => b ((pairsSplitEquiv n).symm (Sum.inl (k, bw))))
        (fun er => b ((pairsSplitEquiv n).symm (Sum.inr er)))) =
      ∑ bRest : {e : Pairs n // blockPred n e = false} → Bool,
        (∏ er, if bRest er then p else 1 - p) *
          ∑ bBlk : Fin (n / 4) → (Bool × {w : Fin n // n / 2 ≤ w.1} → Bool),
            (∏ k : Fin (n / 4), ∏ bw : Bool × {w : Fin n // n / 2 ≤ w.1},
              if bBlk k bw then p else 1 - p) * f bBlk bRest := by
  let e1 : (Pairs n → Bool) ≃
      (Fin (n / 4) → (Bool × {w : Fin n // n / 2 ≤ w.1} → Bool)) ×
        ({e : Pairs n // blockPred n e = false} → Bool) :=
    (Equiv.arrowCongr (pairsSplitEquiv n) (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ Bool).trans
        (Equiv.prodCongr (Equiv.curry _ _ Bool) (Equiv.refl _)))
  have hw : ∀ b : Pairs n → Bool,
      wProb p b =
        (∏ er : {e : Pairs n // blockPred n e = false}, if (e1 b).2 er then p else 1 - p) *
        (∏ k : Fin (n / 4), ∏ bw : Bool × {w : Fin n // n / 2 ≤ w.1},
          if (e1 b).1 k bw then p else 1 - p) := by
    intro b
    unfold wProb
    rw [Fintype.prod_equiv (pairsSplitEquiv n)
      (fun e => if b e then p else 1 - p)
      (fun s => if b ((pairsSplitEquiv n).symm s) then p else 1 - p)
      (fun e => by simp)]
    rw [Fintype.prod_sum_type, mul_comm]
    congr 1
    rw [Fintype.prod_prod_type]
    rfl
  unfold E_prob
  have hsum_e1 := Fintype.sum_equiv e1
    (fun b => wProb p b * f
      (fun k bw => b ((pairsSplitEquiv n).symm (Sum.inl (k, bw))))
      (fun er => b ((pairsSplitEquiv n).symm (Sum.inr er))))
    (fun q =>
      ((∏ er, if q.2 er then p else 1 - p) *
       (∏ k, ∏ bw, if q.1 k bw then p else 1 - p)) * f q.1 q.2)
    (fun b => by rw [hw]; rfl)
  rw [hsum_e1, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun bRest _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun bBlk _ => by ring

private lemma E_block_pair_symm_moments {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (C : ℝ) :
    let Y : (Bool × Fin N → Bool) → ℝ := fun bw =>
      ∑ w : Fin N, ((if bw (false, w) then (1 : ℝ) else 0) - (if bw (true, w) then 1 else 0))
    let wB : (Bool × Fin N → Bool) → ℝ := fun bw => ∏ x : Bool × Fin N, if bw x then p else 1 - p
    (∑ bw, wB bw * (C + Y bw) ^ 2 = C ^ 2 + 2 * (N : ℝ) * p * (1 - p)) ∧
    (∑ bw, wB bw * (C + Y bw) ^ 4 ≤
      8 * C ^ 4 + 8 * (2 * (N : ℝ) * p * (1 - p) + 12 * (N : ℝ) ^ 2 * p ^ 2 * (1 - p) ^ 2)) := by
  intro Y wB
  let Z : (Bool × Fin N → Bool) → Fin N → ℝ := fun bw w =>
    (if bw (false, w) then (1 : ℝ) else 0) - (if bw (true, w) then 1 else 0)
  have hZ_pow : ∀ (m : Fin N → ℕ),
      ∑ bw, wB bw * (∏ w : Fin N, Z bw w ^ m w) =
        ∏ w : Fin N, ∑ tf : Bool × Bool,
          (if tf.1 then p else 1 - p) * (if tf.2 then p else 1 - p) *
            ((if tf.1 then (1 : ℝ) else 0) - (if tf.2 then 1 else 0)) ^ m w := by
    intro m
    let eB : (Bool × Fin N → Bool) ≃ (Fin N → Bool × Bool) :=
      { toFun := fun bw w => (bw (false, w), bw (true, w))
        invFun := fun f x => if x.1 then (f x.2).2 else (f x.2).1
        left_inv := fun bw => by ext ⟨b, w⟩; cases b <;> simp
        right_inv := fun f => by ext w <;> simp }
    have hwB : ∀ bw, wB bw = ∏ w : Fin N, (if (eB bw w).1 then p else 1 - p) *
        (if (eB bw w).2 then p else 1 - p) := fun bw => by
      dsimp only [wB]
      rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm, ← Finset.prod_mul_distrib]
      rfl
    simp_rw [hwB]
    refine (Fintype.sum_equiv eB _ (fun f => ∏ w : Fin N,
        ((if (f w).1 then p else 1 - p) * (if (f w).2 then p else 1 - p)) *
          ((if (f w).1 then (1 : ℝ) else 0) - (if (f w).2 then 1 else 0)) ^ m w)
      fun bw => ?_).trans ?_
    · dsimp only [eB, Equiv.coe_fn_mk, Z]
      rw [← Finset.prod_mul_distrib]
    · rw [← Fintype.prod_sum (fun w (tf : Bool × Bool) =>
        (if tf.1 then p else 1 - p) * (if tf.2 then p else 1 - p) *
          ((if tf.1 then (1 : ℝ) else 0) - (if tf.2 then 1 else 0)) ^ m w)]
  have hs0 : ∑ tf : Bool × Bool, (if tf.1 then p else 1 - p) * (if tf.2 then p else 1 - p) *
      ((if tf.1 then (1 : ℝ) else 0) - (if tf.2 then 1 else 0)) ^ 0 = 1 := by
    simp [Fintype.sum_prod_type]; ring
  have hs1 : ∑ tf : Bool × Bool, (if tf.1 then p else 1 - p) * (if tf.2 then p else 1 - p) *
      ((if tf.1 then (1 : ℝ) else 0) - (if tf.2 then 1 else 0)) ^ 1 = 0 := by
    simp [Fintype.sum_prod_type]; ring
  have hs2 : ∑ tf : Bool × Bool, (if tf.1 then p else 1 - p) * (if tf.2 then p else 1 - p) *
      ((if tf.1 then (1 : ℝ) else 0) - (if tf.2 then 1 else 0)) ^ 2 = 2 * p * (1 - p) := by
    simp [Fintype.sum_prod_type]; ring
  have hs4 : ∑ tf : Bool × Bool, (if tf.1 then p else 1 - p) * (if tf.2 then p else 1 - p) *
      ((if tf.1 then (1 : ℝ) else 0) - (if tf.2 then 1 else 0)) ^ 4 = 2 * p * (1 - p) := by
    simp [Fintype.sum_prod_type]; ring
  have hone : ∑ bw, wB bw = 1 := by
    have h := hZ_pow (fun _ => 0)
    simp only [pow_zero, Finset.prod_const_one, mul_one] at h
    rw [h]
    refine Finset.prod_eq_one fun _ _ => ?_
    simp [Fintype.sum_prod_type]; ring
  have hZ_term : ∀ (m : Fin N → ℕ),
      (∃ u, m u = 1) → ∑ bw, wB bw * (∏ w : Fin N, Z bw w ^ m w) = 0 := by
    rintro m ⟨u, hu⟩
    rw [hZ_pow m]
    refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
    rw [hu]
    exact hs1
  have hY1 : ∑ bw, wB bw * Y bw = 0 := by
    dsimp only [Y]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w _ => ?_
    have h := hZ_term (fun u => if u = w then 1 else 0) ⟨w, by simp⟩
    have hprod : ∀ bw, (∏ u : Fin N, Z bw u ^ (if u = w then 1 else 0)) = Z bw w := fun bw => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
      simp only [↓reduceIte, pow_one]
      have hrest : ∏ u ∈ Finset.univ.erase w, Z bw u ^ (if u = w then 1 else 0) = 1 :=
        Finset.prod_eq_one fun u hu => by simp [(Finset.mem_erase.mp hu).1]
      rw [hrest, mul_one]
    simp_rw [hprod] at h
    exact h
  have hY2 : ∑ bw, wB bw * Y bw ^ 2 = 2 * (N : ℝ) * p * (1 - p) := by
    have hsq : ∀ bw, Y bw ^ 2 = ∑ w1 : Fin N, ∑ w2 : Fin N, Z bw w1 * Z bw w2 := fun bw => by
      have hYeq : Y bw = ∑ w : Fin N, Z bw w := rfl
      rw [hYeq, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcomm : ∀ w1, ∑ bw, ∑ w2 : Fin N, wB bw * (Z bw w1 * Z bw w2) =
        ∑ w2 : Fin N, ∑ bw, wB bw * (Z bw w1 * Z bw w2) := fun w1 => Finset.sum_comm
    simp_rw [hcomm]
    have hdiag : ∀ w1 w2 : Fin N, ∑ bw, wB bw * (Z bw w1 * Z bw w2) =
        if w1 = w2 then 2 * p * (1 - p) else 0 := by
      intro w1 w2
      by_cases hw : w1 = w2
      · subst hw
        simp only [↓reduceIte]
        let m : Fin N → ℕ := fun u => if u = w1 then 2 else 0
        have h := hZ_pow m
        have hprod : ∀ bw, (∏ u : Fin N, Z bw u ^ m u) = Z bw w1 * Z bw w1 := fun bw => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w1)]
          simp only [m, ↓reduceIte, sq]
          have hrest : ∏ u ∈ Finset.univ.erase w1, Z bw u ^ (if u = w1 then 2 else 0) = 1 :=
            Finset.prod_eq_one fun u hu => by simp [(Finset.mem_erase.mp hu).1]
          rw [hrest, mul_one]
        simp_rw [hprod] at h
        rw [h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w1)]
        have hrhs : ∏ u ∈ Finset.univ.erase w1, ∑ tf : Bool × Bool,
            (if tf.1 then p else 1 - p) * (if tf.2 then p else 1 - p) *
              ((if tf.1 then (1 : ℝ) else 0) - (if tf.2 then 1 else 0)) ^ m u = 1 :=
          Finset.prod_eq_one fun u hu => by
            have : m u = 0 := if_neg (Finset.mem_erase.mp hu).1
            rw [this]
            exact hs0
        rw [hrhs, mul_one]
        simp only [m, ↓reduceIte]
        exact hs2
      · simp only [hw, ↓reduceIte]
        let m : Fin N → ℕ := fun u => (if u = w1 then 1 else 0) + (if u = w2 then 1 else 0)
        have hm1 : m w1 = 1 := by simp [m, hw]
        have h := hZ_term m ⟨w1, hm1⟩
        have hprod : ∀ bw, (∏ u : Fin N, Z bw u ^ m u) = Z bw w1 * Z bw w2 := fun bw => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w1)]
          rw [← Finset.mul_prod_erase (Finset.univ.erase w1) _ (Finset.mem_erase.mpr ⟨Ne.symm hw, Finset.mem_univ w2⟩)]
          have hm2 : m w2 = 1 := by simp [m, Ne.symm hw]
          rw [hm1, hm2, pow_one, pow_one]
          have hrest : ∏ u ∈ (Finset.univ.erase w1).erase w2, Z bw u ^ m u = 1 :=
            Finset.prod_eq_one fun u hu => by
              have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
              have h2 := (Finset.mem_erase.mp hu).1
              simp [m, h1, h2]
          rw [hrest, mul_one]
        simp_rw [hprod] at h
        exact h
    simp_rw [hdiag]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hY4 : ∑ bw, wB bw * Y bw ^ 4 ≤
      2 * (N : ℝ) * p * (1 - p) + 12 * (N : ℝ) ^ 2 * p ^ 2 * (1 - p) ^ 2 := by
    have h4 : ∀ bw, Y bw ^ 4 =
        ∑ w1 : Fin N, ∑ w2 : Fin N, ∑ w3 : Fin N, ∑ w4 : Fin N,
          Z bw w1 * Z bw w2 * Z bw w3 * Z bw w4 := fun bw => by
      have h4_1 : Y bw ^ 2 = ∑ w1 : Fin N, ∑ w2 : Fin N, Z bw w1 * Z bw w2 := by
        have hYeq : Y bw = ∑ w : Fin N, Z bw w := rfl
        rw [hYeq, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w1 _ => Finset.mul_sum _ _ _
      rw [show Y bw ^ 4 = Y bw ^ 2 * Y bw ^ 2 by ring, h4_1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w2 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w3 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w4 _ => by ring
    let tup4 (t : (Fin N × Fin N) × (Fin N × Fin N)) (bw : Bool × Fin N → Bool) : ℝ :=
      Z bw t.1.1 * Z bw t.1.2 * Z bw t.2.1 * Z bw t.2.2
    have hsum_eq : ∑ bw, wB bw * Y bw ^ 4 =
        ∑ t : (Fin N × Fin N) × (Fin N × Fin N), ∑ bw, wB bw * tup4 t bw := by
      simp_rw [h4, Finset.mul_sum]
      calc ∑ bw, ∑ w1, ∑ w2, ∑ w3, ∑ w4, wB bw * (Z bw w1 * Z bw w2 * Z bw w3 * Z bw w4)
          = ∑ bw, ∑ t : (Fin N × Fin N) × (Fin N × Fin N), wB bw * tup4 t bw := by
            refine Finset.sum_congr rfl fun bw _ => ?_
            simp only [Fintype.sum_prod_type, tup4]
        _ = ∑ t : (Fin N × Fin N) × (Fin N × Fin N), ∑ bw, wB bw * tup4 t bw := Finset.sum_comm
    let mOf (t : (Fin N × Fin N) × (Fin N × Fin N)) (u : Fin N) : ℕ :=
      (if u = t.1.1 then 1 else 0) + (if u = t.1.2 then 1 else 0) +
      (if u = t.2.1 then 1 else 0) + (if u = t.2.2 then 1 else 0)
    have htup_prod : ∀ t bw, tup4 t bw = ∏ u : Fin N, Z bw u ^ mOf t u := fun t bw => by
      simp only [tup4, mOf, pow_add, Finset.prod_mul_distrib]
      have hs : ∀ v : Fin N, (∏ u : Fin N, Z bw u ^ (if u = v then 1 else 0)) = Z bw v := fun v => by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
        simp only [↓reduceIte, pow_one]
        have hr : ∏ u ∈ Finset.univ.erase v, Z bw u ^ (if u = v then 1 else 0) = 1 :=
          Finset.prod_eq_one fun u hu => by simp [(Finset.mem_erase.mp hu).1]
        rw [hr, mul_one]
      simp_rw [hs]
    have htup_le : ∀ t, ∑ bw, wB bw * tup4 t bw ≤
        (if t.1.1 = t.1.2 ∧ t.1.1 = t.2.1 ∧ t.1.1 = t.2.2 then 2 * p * (1 - p)
        else if (t.1.1 = t.1.2 ∧ t.2.1 = t.2.2) ∨ (t.1.1 = t.2.1 ∧ t.1.2 = t.2.2) ∨
          (t.1.1 = t.2.2 ∧ t.1.2 = t.2.1) then 4 * p ^ 2 * (1 - p) ^ 2
        else 0) := by
      intro t
      have hterm : ∑ bw, wB bw * tup4 t bw = ∑ bw, wB bw * (∏ u : Fin N, Z bw u ^ mOf t u) := by
        refine Finset.sum_congr rfl fun bw _ => by rw [htup_prod]
      rw [hterm]
      by_cases hm1 : ∃ u, mOf t u = 1
      · rw [hZ_term (mOf t) hm1]
        split_ifs <;> positivity
      · push Not at hm1
        have hsum_m : mOf t t.1.1 ≥ 2 := by
          have h1 := hm1 t.1.1
          have hge1 : 1 ≤ mOf t t.1.1 := by simp [mOf]; omega
          omega
        rcases t with ⟨⟨w1, w2⟩, ⟨w3, w4⟩⟩
        have hdisj : w1 = w2 ∨ w1 = w3 ∨ w1 = w4 := by
          simp only [mOf] at hsum_m
          by_contra hno
          push Not at hno
          simp [hno.1, hno.2.1, hno.2.2] at hsum_m
        have heval_all : ∀ a, w1 = a → w2 = a → w3 = a → w4 = a →
            ∑ bw, wB bw * (∏ u : Fin N, Z bw u ^ mOf ((w1, w2), (w3, w4)) u) = 2 * p * (1 - p) := by
          intro a h1 h2 h3 h4
          rw [h1, h2, h3, h4]
          rw [hZ_pow, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          have hm_a : mOf ((a, a), (a, a)) a = 4 := by simp [mOf]
          have hr : ∏ u ∈ Finset.univ.erase a, ∑ tf : Bool × Bool,
              (if tf.1 then p else 1 - p) * (if tf.2 then p else 1 - p) *
                ((if tf.1 then (1 : ℝ) else 0) - (if tf.2 then 1 else 0)) ^ mOf ((a, a), (a, a)) u = 1 :=
            Finset.prod_eq_one fun u hu => by
              have hu' : u ≠ a := (Finset.mem_erase.mp hu).1
              have hmu : mOf ((a, a), (a, a)) u = 0 := by simp [mOf, hu']
              rw [hmu]; exact hs0
          rw [hr, mul_one, hm_a]
          exact hs4
        have heval_pair : ∀ a b, a ≠ b →
            ((w1 = a ∧ w2 = a ∧ w3 = b ∧ w4 = b) ∨
             (w1 = a ∧ w3 = a ∧ w2 = b ∧ w4 = b) ∨
             (w1 = a ∧ w4 = a ∧ w2 = b ∧ w3 = b)) →
            ∑ bw, wB bw * (∏ u : Fin N, Z bw u ^ mOf ((w1, w2), (w3, w4)) u) = 4 * p ^ 2 * (1 - p) ^ 2 := by
          intro a b hab hcases
          have hma : mOf ((w1, w2), (w3, w4)) a = 2 := by
            rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
              simp [mOf, hab]
          have hmb : mOf ((w1, w2), (w3, w4)) b = 2 := by
            rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
              simp [mOf, hab.symm]
          rw [hZ_pow, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
          have hr : ∏ u ∈ (Finset.univ.erase a).erase b, ∑ tf : Bool × Bool,
              (if tf.1 then p else 1 - p) * (if tf.2 then p else 1 - p) *
                ((if tf.1 then (1 : ℝ) else 0) - (if tf.2 then 1 else 0)) ^ mOf ((w1, w2), (w3, w4)) u = 1 :=
            Finset.prod_eq_one fun u hu => by
              have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
              have h2 := (Finset.mem_erase.mp hu).1
              have hmu : mOf ((w1, w2), (w3, w4)) u = 0 := by
                rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
                  simp [mOf, h1, h2]
              rw [hmu]; exact hs0
          rw [hr, mul_one, hma, hmb, hs2]
          ring
        have hgood : (w1 = w2 ∧ w1 = w3 ∧ w1 = w4) ∨
            (w1 = w2 ∧ w3 = w4 ∧ w1 ≠ w3) ∨
            (w1 = w3 ∧ w2 = w4 ∧ w1 ≠ w2) ∨
            (w1 = w4 ∧ w2 = w3 ∧ w1 ≠ w2) := by
          rcases hdisj with h12 | h13 | h14
          · by_cases h13 : w1 = w3
            · have hm4 := hm1 w4
              by_cases h14 : w1 = w4
              · exact Or.inl ⟨h12, h13, h14⟩
              · exfalso; rw [← h12, ← h13] at hm4; simp [mOf, Ne.symm h14] at hm4
            · have hm3 := hm1 w3
              by_cases h34 : w3 = w4
              · exact Or.inr (Or.inl ⟨h12, h34, h13⟩)
              · exfalso; rw [← h12] at hm3; simp [mOf, Ne.symm h13, h34] at hm3
          · by_cases h12 : w1 = w2
            · have hm4 := hm1 w4
              by_cases h14 : w1 = w4
              · exact Or.inl ⟨h12, h13, h14⟩
              · exfalso; rw [← h12, ← h13] at hm4; simp [mOf, Ne.symm h14] at hm4
            · have hm2 := hm1 w2
              by_cases h24 : w2 = w4
              · exact Or.inr (Or.inr (Or.inl ⟨h13, h24, h12⟩))
              · exfalso; rw [← h13] at hm2; simp [mOf, Ne.symm h12, h24] at hm2
          · by_cases h12 : w1 = w2
            · have hm3 := hm1 w3
              by_cases h13 : w1 = w3
              · exact Or.inl ⟨h12, h13, h14⟩
              · exfalso; rw [← h12, ← h14] at hm3; simp [mOf, Ne.symm h13] at hm3
            · have hm2 := hm1 w2
              by_cases h23 : w2 = w3
              · exact Or.inr (Or.inr (Or.inr ⟨h14, h23, h12⟩))
              · exfalso; rw [← h14] at hm2; simp [mOf, Ne.symm h12, h23] at hm2
        rcases hgood with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hne⟩ | ⟨rfl, rfl, hne⟩ | ⟨rfl, rfl, hne⟩
        · rw [heval_all w1 rfl rfl rfl rfl]; simp
        · rw [heval_pair w1 w3 hne (Or.inl ⟨rfl, rfl, rfl, rfl⟩)]; simp [hne]
        · rw [heval_pair w1 w2 hne (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))]; simp [hne]
        · rw [heval_pair w1 w2 hne (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))]; simp [hne]
    rw [hsum_eq]
    refine (Finset.sum_le_sum fun t _ => htup_le t).trans ?_
    have hsep : ∀ t : (Fin N × Fin N) × (Fin N × Fin N),
        (if t.1.1 = t.1.2 ∧ t.1.1 = t.2.1 ∧ t.1.1 = t.2.2 then 2 * p * (1 - p)
        else if (t.1.1 = t.1.2 ∧ t.2.1 = t.2.2) ∨ (t.1.1 = t.2.1 ∧ t.1.2 = t.2.2) ∨
          (t.1.1 = t.2.2 ∧ t.1.2 = t.2.1) then 4 * p ^ 2 * (1 - p) ^ 2
        else 0) ≤
        (if t.1.1 = t.1.2 ∧ t.1.1 = t.2.1 ∧ t.1.1 = t.2.2 then 2 * p * (1 - p) else 0) +
        (if t.1.1 = t.1.2 ∧ t.2.1 = t.2.2 then 4 * p ^ 2 * (1 - p) ^ 2 else 0) +
        (if t.1.1 = t.2.1 ∧ t.1.2 = t.2.2 then 4 * p ^ 2 * (1 - p) ^ 2 else 0) +
        (if t.1.1 = t.2.2 ∧ t.1.2 = t.2.1 then 4 * p ^ 2 * (1 - p) ^ 2 else 0) := by
      intro t
      have hb : 0 ≤ 4 * p ^ 2 * (1 - p) ^ 2 := by positivity
      by_cases h0 : t.1.1 = t.1.2 ∧ t.1.1 = t.2.1 ∧ t.1.1 = t.2.2
      · rcases h0 with ⟨h12, h13, h14⟩
        simp [← h12, ← h13, ← h14]
        linarith only [hb]
      · by_cases h1 : t.1.1 = t.1.2 ∧ t.2.1 = t.2.2
        · simp [h1]; split_ifs <;> linarith only [hb]
        · by_cases h2 : t.1.1 = t.2.1 ∧ t.1.2 = t.2.2
          · simp [h2]; split_ifs <;> linarith only [hb]
          · by_cases h3 : t.1.1 = t.2.2 ∧ t.1.2 = t.2.1
            · simp [h3]; split_ifs <;> linarith only [hb]
            · simp [h0, h1, h2, h3]
    refine (Finset.sum_le_sum fun t _ => hsep t).trans ?_
    simp only [Finset.sum_add_distrib]
    have hc1 : (∑ t : (Fin N × Fin N) × (Fin N × Fin N),
        if t.1.1 = t.1.2 ∧ t.1.1 = t.2.1 ∧ t.1.1 = t.2.2 then 2 * p * (1 - p) else 0) ≤
        2 * (N : ℝ) * p * (1 - p) := by
      rw [← Finset.sum_filter]
      have hcard : (Finset.univ.filter (fun t : (Fin N × Fin N) × (Fin N × Fin N) =>
          t.1.1 = t.1.2 ∧ t.1.1 = t.2.1 ∧ t.1.1 = t.2.2)).card ≤ N := by
        calc _ ≤ (Finset.univ : Finset (Fin N)).card :=
              Finset.card_le_card_of_injOn (fun t => t.1.1) (fun _ _ => Finset.mem_univ _)
                (fun t1 ht1 t2 ht2 h => by
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
                  exact Prod.ext
                    (Prod.ext h (ht1.1.symm.trans (h.trans ht2.1)))
                    (Prod.ext (ht1.2.1.symm.trans (h.trans ht2.2.1))
                      (ht1.2.2.symm.trans (h.trans ht2.2.2))))
          _ = N := Fintype.card_fin N
      rw [Finset.sum_const, nsmul_eq_mul]
      have hnonneg : 0 ≤ 2 * p * (1 - p) := by nlinarith
      nlinarith [show ((Finset.univ.filter _).card : ℝ) ≤ N from by exact_mod_cast hcard]
    have hc_pair : ∀ (f1 f2 : (Fin N × Fin N) × (Fin N × Fin N) → Fin N)
        (g1 g2 : (Fin N × Fin N) × (Fin N × Fin N) → Fin N)
        (hinj : ∀ t1 t2, f1 t1 = g1 t1 → f2 t1 = g2 t1 → f1 t2 = g1 t2 → f2 t2 = g2 t2 →
          f1 t1 = f1 t2 → f2 t1 = f2 t2 → t1 = t2),
        (∑ t : (Fin N × Fin N) × (Fin N × Fin N),
          if f1 t = g1 t ∧ f2 t = g2 t then 4 * p ^ 2 * (1 - p) ^ 2 else 0) ≤
          4 * (N : ℝ) ^ 2 * p ^ 2 * (1 - p) ^ 2 := by
      intro f1 f2 g1 g2 hinj
      rw [← Finset.sum_filter]
      have hcard : (Finset.univ.filter (fun t : (Fin N × Fin N) × (Fin N × Fin N) =>
          f1 t = g1 t ∧ f2 t = g2 t)).card ≤ N ^ 2 := by
        calc _ ≤ (Finset.univ : Finset (Fin N × Fin N)).card :=
              Finset.card_le_card_of_injOn (fun t => (f1 t, f2 t)) (fun _ _ => Finset.mem_univ _)
                (fun t1 ht1 t2 ht2 h => by
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
                  rw [Prod.mk.injEq] at h
                  exact hinj t1 t2 ht1.1 ht1.2 ht2.1 ht2.2 h.1 h.2)
          _ = N ^ 2 := by simp [sq]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hnonneg : 0 ≤ 4 * p ^ 2 * (1 - p) ^ 2 := by positivity
      nlinarith [show ((Finset.univ.filter _).card : ℝ) ≤ N ^ 2 from by exact_mod_cast hcard]
    have hc2 := hc_pair (fun t => t.1.1) (fun t => t.2.1) (fun t => t.1.2) (fun t => t.2.2)
      (fun t1 t2 h1 h2 h3 h4 ha hb => by
        rcases t1 with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩; rcases t2 with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
        dsimp at h1 h2 h3 h4 ha hb; subst ha hb h1 h2 h3 h4; rfl)
    have hc3 := hc_pair (fun t => t.1.1) (fun t => t.1.2) (fun t => t.2.1) (fun t => t.2.2)
      (fun t1 t2 h1 h2 h3 h4 ha hb => by
        rcases t1 with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩; rcases t2 with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
        dsimp at h1 h2 h3 h4 ha hb; subst ha hb h1 h2 h3 h4; rfl)
    have hc4 := hc_pair (fun t => t.1.1) (fun t => t.1.2) (fun t => t.2.2) (fun t => t.2.1)
      (fun t1 t2 h1 h2 h3 h4 ha hb => by
        rcases t1 with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩; rcases t2 with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
        dsimp at h1 h2 h3 h4 ha hb; subst ha hb h1 h2 h3 h4; rfl)
    linarith
  constructor
  · have hsq : ∀ bw, wB bw * (C + Y bw) ^ 2 = C ^ 2 * wB bw + 2 * C * (wB bw * Y bw) + wB bw * Y bw ^ 2 :=
      fun bw => by ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hone, hY1, hY2]
    ring
  · have h4le : ∀ bw, wB bw * (C + Y bw) ^ 4 ≤ 8 * C ^ 4 * wB bw + 8 * (wB bw * Y bw ^ 4) := fun bw => by
      have hw : 0 ≤ wB bw := Finset.prod_nonneg fun x _ => by
        by_cases hx : bw x = true <;> simp [hx, hp0, sub_nonneg.mpr hp1]
      have hp4 : (C + Y bw) ^ 4 ≤ 8 * C ^ 4 + 8 * Y bw ^ 4 := by
        have ha : (C + Y bw) ^ 2 ≤ 2 * C ^ 2 + 2 * Y bw ^ 2 := by nlinarith [sq_nonneg (C - Y bw)]
        have ha2 : 0 ≤ (C + Y bw) ^ 2 := sq_nonneg _
        calc (C + Y bw) ^ 4 = ((C + Y bw) ^ 2) ^ 2 := by ring
          _ ≤ (2 * C ^ 2 + 2 * Y bw ^ 2) ^ 2 := pow_le_pow_left₀ ha2 ha 2
          _ ≤ 8 * C ^ 4 + 8 * Y bw ^ 4 := by nlinarith [sq_nonneg (C ^ 2 - Y bw ^ 2)]
      nlinarith
    calc ∑ bw, wB bw * (C + Y bw) ^ 4
        ≤ ∑ bw, (8 * C ^ 4 * wB bw + 8 * (wB bw * Y bw ^ 4)) := Finset.sum_le_sum fun bw _ => h4le bw
      _ = 8 * C ^ 4 * (∑ bw, wB bw) + 8 * (∑ bw, wB bw * Y bw ^ 4) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 8 * C ^ 4 * 1 + 8 * (2 * (N : ℝ) * p * (1 - p) + 12 * (N : ℝ) ^ 2 * p ^ 2 * (1 - p) ^ 2) := by
          rw [hone]; gcongr
      _ = _ := by ring

private lemma E_block_pair_anti_conc {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hN : 1 ≤ (N : ℝ) * p * (1 - p)) (C : ℝ) :
    let Y : (Bool × Fin N → Bool) → ℝ := fun bw =>
      ∑ w : Fin N, ((if bw (false, w) then (1 : ℝ) else 0) - (if bw (true, w) then 1 else 0))
    let wB : (Bool × Fin N → Bool) → ℝ := fun bw => ∏ x : Bool × Fin N, if bw x then p else 1 - p
    1 / 112 ≤ ∑ bw, wB bw * (if (N : ℝ) * p * (1 - p) < (C + Y bw) ^ 2 then (1 : ℝ) else 0) := by
  intro Y wB
  obtain ⟨hM2, hM4⟩ := E_block_pair_symm_moments hp0.le hp1.le C
  set U : (Bool × Fin N → Bool) → ℝ := fun bw => (C + Y bw) ^ 2
  set μ2 : ℝ := ∑ bw, wB bw * U bw
  have hμ2 : μ2 = C ^ 2 + 2 * (N : ℝ) * p * (1 - p) := hM2
  have hμ2_pos : 0 < μ2 := by rw [hμ2]; linarith [sq_nonneg C]
  have hwB_nn : ∀ bw, 0 ≤ wB bw := fun bw => Finset.prod_nonneg fun x _ => by
    by_cases hx : bw x = true <;> simp [hx, hp0.le, sub_nonneg.mpr hp1.le]
  have hwB_sum : ∑ bw, wB bw = 1 := by
    dsimp only [wB]
    rw [← Fintype.prod_sum (fun (_ : Bool × Fin N) (b : Bool) => if b then p else 1 - p)]
    refine Finset.prod_eq_one fun _ _ => by simp
  have hM4' : ∑ bw, wB bw * U bw ^ 2 ≤ 28 * μ2 ^ 2 := by
    have hU2 : ∀ bw, U bw ^ 2 = (C + Y bw) ^ 4 := fun bw => by dsimp [U]; ring
    simp_rw [hU2]
    refine hM4.trans ?_
    have h2N : 2 * (N : ℝ) * p * (1 - p) ≤ 2 * (N : ℝ) ^ 2 * p ^ 2 * (1 - p) ^ 2 := by
      nlinarith
    have hsq : μ2 ^ 2 = C ^ 4 + 4 * C ^ 2 * ((N : ℝ) * p * (1 - p)) +
        4 * (N : ℝ) ^ 2 * p ^ 2 * (1 - p) ^ 2 := by rw [hμ2]; ring
    have hc1 : 0 ≤ C ^ 2 * ((N : ℝ) * p * (1 - p)) := by positivity
    nlinarith
  set θ : ℝ := μ2 / 2
  have hθ_ge : (N : ℝ) * p * (1 - p) ≤ θ := by
    dsimp only [θ]; rw [hμ2]
    linarith [sq_nonneg C]
  let P := fun bw => θ < U bw
  have hsplit : μ2 = (∑ bw, wB bw * (if P bw then 0 else U bw)) +
      (∑ bw, wB bw * (if P bw then U bw else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun bw _ => ?_
    by_cases h : P bw <;> simp [h]
  have hlow : ∑ bw, wB bw * (if P bw then 0 else U bw) ≤ θ := by
    calc ∑ bw, wB bw * (if P bw then 0 else U bw)
        ≤ ∑ bw, wB bw * θ := Finset.sum_le_sum fun bw _ => by
          refine mul_le_mul_of_nonneg_left ?_ (hwB_nn bw)
          by_cases h : P bw
          · simp [h]; dsimp only [θ]; linarith
          · simp only [P, not_lt] at h; simp [P, not_lt.mpr h]; exact h
      _ = θ := by rw [← Finset.sum_mul, hwB_sum, one_mul]
  have hhigh : (∑ bw, wB bw * (if P bw then U bw else 0)) ^ 2 ≤
      (∑ bw, wB bw * U bw ^ 2) * (∑ bw, wB bw * (if P bw then 1 else 0)) := by
    have hrew : ∑ bw, wB bw * (if P bw then U bw else 0) =
        ∑ bw, (Real.sqrt (wB bw) * U bw) * (Real.sqrt (wB bw) * (if P bw then 1 else 0)) := by
      refine Finset.sum_congr rfl fun bw _ => ?_
      have hw := Real.mul_self_sqrt (hwB_nn bw)
      by_cases h : P bw <;> simp [h]
      calc wB bw * U bw = (Real.sqrt (wB bw) * Real.sqrt (wB bw)) * U bw := by rw [hw]
        _ = (Real.sqrt (wB bw) * U bw) * Real.sqrt (wB bw) := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun bw => Real.sqrt (wB bw) * U bw) (fun bw => Real.sqrt (wB bw) * (if P bw then 1 else 0))
    rw [← hrew] at hcs
    have ha : ∑ bw, (Real.sqrt (wB bw) * U bw) ^ 2 = ∑ bw, wB bw * U bw ^ 2 := by
      refine Finset.sum_congr rfl fun bw _ => ?_; rw [mul_pow, Real.sq_sqrt (hwB_nn bw)]
    have hb : ∑ bw, (Real.sqrt (wB bw) * (if P bw then 1 else 0)) ^ 2 =
        ∑ bw, wB bw * (if P bw then 1 else 0) := by
      refine Finset.sum_congr rfl fun bw _ => ?_
      rw [mul_pow, Real.sq_sqrt (hwB_nn bw)]
      by_cases h : P bw <;> simp [h]
    rwa [ha, hb] at hcs
  have hge_half : μ2 / 2 ≤ ∑ bw, wB bw * (if P bw then U bw else 0) := by
    dsimp only [θ] at hlow; linarith
  have hp_ge : 1 / 112 ≤ ∑ bw, wB bw * (if P bw then 1 else 0) := by
    have hsq1 : (μ2 / 2) ^ 2 ≤ (∑ bw, wB bw * (if P bw then U bw else 0)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge_half 2
    have hq_nn : 0 ≤ ∑ bw, wB bw * (if P bw then 1 else 0) :=
      Finset.sum_nonneg fun bw _ => mul_nonneg (hwB_nn bw) (by split_ifs <;> positivity)
    have hprod : μ2 ^ 2 / 4 ≤ (28 * μ2 ^ 2) * (∑ bw, wB bw * (if P bw then 1 else 0)) := by
      calc μ2 ^ 2 / 4 = (μ2 / 2) ^ 2 := by ring
        _ ≤ (∑ bw, wB bw * (if P bw then U bw else 0)) ^ 2 := hsq1
        _ ≤ (∑ bw, wB bw * U bw ^ 2) * (∑ bw, wB bw * (if P bw then 1 else 0)) := hhigh
        _ ≤ (28 * μ2 ^ 2) * (∑ bw, wB bw * (if P bw then 1 else 0)) := mul_le_mul_of_nonneg_right hM4' hq_nn
    have hμsq : 0 < μ2 ^ 2 := sq_pos_of_pos hμ2_pos
    nlinarith
  refine hp_ge.trans (Finset.sum_le_sum fun bw _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (hwB_nn bw)
  by_cases h1 : P bw
  · have h2 : (N : ℝ) * p * (1 - p) < (C + Y bw) ^ 2 := lt_of_le_of_lt hθ_ge h1
    simp [h1, h2]
  · simp [h1]
    split_ifs <;> positivity

private lemma det_good_bound {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn_big : 8 ≤ n) (thresh : ℝ) (hthresh_ge : (n : ℝ) / 2 * p * (1 - p) ≤ thresh)
    (G : Graph n)
    (hdeg : ∀ i : Fin n, (n - 1 : ℝ) * p / 2 ≤ degree G i)
    (hsumI : (n / 4 : ℕ) < 512 * ∑ k : Fin (n / 4),
      (if thresh < (degree G ⟨2 * k.1, by have := k.isLt; omega⟩ -
                    degree G ⟨2 * k.1 + 1, by have := k.isLt; omega⟩) ^ 2 then (1 : ℝ) else 0)) :
    (p ^ 3 * (1 - p) / 524288) * (n : ℝ) ^ 5 ≤ denominator G := by
  let cD : ℝ := p ^ 3 * (1 - p) / 524288
  have h2D : 2 * denominator G ≥ ((n - 1 : ℝ) * p / 2) ^ 2 *
      ∑ u : Fin n, ∑ v : Fin n, (degree G u - degree G v) ^ 2 := by
    rw [denominator_eq_half_sum_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hdu : (n - 1 : ℝ) * p / 2 ≤ degree G u := hdeg u
    have hdv : (n - 1 : ℝ) * p / 2 ≤ degree G v := hdeg v
    have hmin_nn : 0 ≤ (n - 1 : ℝ) * p / 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      positivity
    have hmul : ((n - 1 : ℝ) * p / 2) ^ 2 ≤ degree G u * degree G v := by
      calc ((n - 1 : ℝ) * p / 2) ^ 2 = ((n - 1 : ℝ) * p / 2) * ((n - 1 : ℝ) * p / 2) := sq _
        _ ≤ degree G u * degree G v := mul_le_mul hdu hdv hmin_nn (hmin_nn.trans hdu)
    exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
  have hsum_uv : (n : ℝ) * ∑ k : Fin (n / 4),
        (degree G ⟨2 * k.1, by have := k.isLt; omega⟩ -
         degree G ⟨2 * k.1 + 1, by have := k.isLt; omega⟩) ^ 2 ≤
      2 * ∑ u : Fin n, ∑ v : Fin n, (degree G u - degree G v) ^ 2 := by
    have hpt : ∀ k : Fin (n / 4),
        (n : ℝ) * (degree G ⟨2 * k.1, by have := k.isLt; omega⟩ -
                    degree G ⟨2 * k.1 + 1, by have := k.isLt; omega⟩) ^ 2 ≤
        2 * (∑ v : Fin n, (degree G ⟨2 * k.1, by have := k.isLt; omega⟩ - degree G v) ^ 2 +
             ∑ v : Fin n, (degree G ⟨2 * k.1 + 1, by have := k.isLt; omega⟩ - degree G v) ^ 2) := by
      intro k
      calc (n : ℝ) * (degree G ⟨2 * k.1, by have := k.isLt; omega⟩ -
                      degree G ⟨2 * k.1 + 1, by have := k.isLt; omega⟩) ^ 2
          = ∑ _v : Fin n, (degree G ⟨2 * k.1, by have := k.isLt; omega⟩ -
                            degree G ⟨2 * k.1 + 1, by have := k.isLt; omega⟩) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ v : Fin n, 2 * ((degree G ⟨2 * k.1, by have := k.isLt; omega⟩ - degree G v) ^ 2 +
                              (degree G ⟨2 * k.1 + 1, by have := k.isLt; omega⟩ - degree G v) ^ 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have htri : ∀ x y z : ℝ, (x - y) ^ 2 ≤ 2 * ((x - z) ^ 2 + (y - z) ^ 2) :=
              fun x y z => by nlinarith [sq_nonneg (x + y - 2 * z)]
            exact htri _ _ _
        _ = 2 * (∑ v : Fin n, (degree G ⟨2 * k.1, by have := k.isLt; omega⟩ - degree G v) ^ 2 +
                 ∑ v : Fin n, (degree G ⟨2 * k.1 + 1, by have := k.isLt; omega⟩ - degree G v) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ => hpt k).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    let fIdx : Fin (n / 4) × Bool → Fin n := fun p =>
      ⟨if p.2 then 2 * p.1.1 + 1 else 2 * p.1.1, by have := p.1.isLt; split_ifs <;> omega⟩
    have hinj : Function.Injective fIdx := by
      rintro ⟨k1, b1⟩ ⟨k2, b2⟩ h
      have hv := congrArg Fin.val h
      dsimp [fIdx] at hv
      cases b1 <;> cases b2 <;> simp at hv
      · exact congrArg₂ Prod.mk (Fin.ext (by omega)) rfl
      · omega
      · omega
      · exact congrArg₂ Prod.mk (Fin.ext (by omega)) rfl
    have hpair_sum : ∑ k : Fin (n / 4),
          (∑ v : Fin n, (degree G ⟨2 * k.1, by have := k.isLt; omega⟩ - degree G v) ^ 2 +
           ∑ v : Fin n, (degree G ⟨2 * k.1 + 1, by have := k.isLt; omega⟩ - degree G v) ^ 2) =
        ∑ p : Fin (n / 4) × Bool, ∑ v : Fin n, (degree G (fIdx p) - degree G v) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_bool, add_comm]
      rfl
    rw [hpair_sum, ← Finset.sum_image
      (f := fun j : Fin n => ∑ v : Fin n, (degree G j - degree G v) ^ 2)
      (g := fIdx) (fun p _ p' _ h => hinj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsumI_R : (n : ℝ) / 4096 < ∑ k : Fin (n / 4),
      (if thresh < (degree G ⟨2 * k.1, by have := k.isLt; omega⟩ -
                    degree G ⟨2 * k.1 + 1, by have := k.isLt; omega⟩) ^ 2 then (1 : ℝ) else 0) := by
    have hn4 : n ≤ 8 * (n / 4) := by omega
    have hn4R : (n : ℝ) ≤ 8 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast hn4
    have hlt : ((n / 4 : ℕ) : ℝ) < 512 * ∑ k : Fin (n / 4),
        (if thresh < (degree G ⟨2 * k.1, by have := k.isLt; omega⟩ -
                      degree G ⟨2 * k.1 + 1, by have := k.isLt; omega⟩) ^ 2 then (1 : ℝ) else 0) :=
      hsumI
    linarith
  have hsq_sum : (∑ k : Fin (n / 4),
        (if thresh < (degree G ⟨2 * k.1, by have := k.isLt; omega⟩ -
                      degree G ⟨2 * k.1 + 1, by have := k.isLt; omega⟩) ^ 2 then (1 : ℝ) else 0)) *
        thresh ≤
      ∑ k : Fin (n / 4), (degree G ⟨2 * k.1, by have := k.isLt; omega⟩ -
                          degree G ⟨2 * k.1 + 1, by have := k.isLt; omega⟩) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with h
    · rw [one_mul]; exact h.le
    · rw [zero_mul]; exact sq_nonneg _
  have hsum_k_ge : (n : ℝ) ^ 2 * p * (1 - p) / 8192 ≤
      ∑ k : Fin (n / 4), (degree G ⟨2 * k.1, by have := k.isLt; omega⟩ -
                          degree G ⟨2 * k.1 + 1, by have := k.isLt; omega⟩) ^ 2 := by
    have hsumI_nn : 0 ≤ ∑ k : Fin (n / 4),
        (if thresh < (degree G ⟨2 * k.1, by have := k.isLt; omega⟩ -
                      degree G ⟨2 * k.1 + 1, by have := k.isLt; omega⟩) ^ 2 then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
    have hp1p : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
    calc (n : ℝ) ^ 2 * p * (1 - p) / 8192
        = ((n : ℝ) / 4096) * ((n : ℝ) / 2 * p * (1 - p)) := by ring
      _ ≤ (∑ k : Fin (n / 4),
            (if thresh < (degree G ⟨2 * k.1, by have := k.isLt; omega⟩ -
                          degree G ⟨2 * k.1 + 1, by have := k.isLt; omega⟩) ^ 2 then (1 : ℝ) else 0)) *
            thresh :=
          mul_le_mul hsumI_R.le hthresh_ge (by positivity) hsumI_nn
      _ ≤ _ := hsq_sum
  have hmin_ge : (n : ℝ) ^ 2 * p ^ 2 / 16 ≤ ((n - 1 : ℝ) * p / 2) ^ 2 := by
    have hn2 : (n : ℝ) / 2 ≤ n - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    have h1 : (n : ℝ) * p / 4 ≤ (n - 1 : ℝ) * p / 2 := by nlinarith
    calc (n : ℝ) ^ 2 * p ^ 2 / 16 = ((n : ℝ) * p / 4) ^ 2 := by ring
      _ ≤ ((n - 1 : ℝ) * p / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have huv_ge : (n : ℝ) ^ 3 * p * (1 - p) / 16384 ≤
      ∑ u : Fin n, ∑ v : Fin n, (degree G u - degree G v) ^ 2 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have := mul_le_mul_of_nonneg_left hsum_k_ge hn0
    linarith
  have h2D_le : 2 * (cD * (n : ℝ) ^ 5) ≤ 2 * denominator G := by
    have hc : 2 * (cD * (n : ℝ) ^ 5) = ((n : ℝ) ^ 2 * p ^ 2 / 16) * ((n : ℝ) ^ 3 * p * (1 - p) / 16384) := by
      dsimp only [cD]; ring
    rw [hc]
    have hnn1 : 0 ≤ (n : ℝ) ^ 2 * p ^ 2 / 16 := by positivity
    have hnn2 : 0 ≤ (n : ℝ) ^ 3 * p * (1 - p) / 16384 := by positivity
    calc ((n : ℝ) ^ 2 * p ^ 2 / 16) * ((n : ℝ) ^ 3 * p * (1 - p) / 16384)
        ≤ ((n - 1 : ℝ) * p / 2) ^ 2 * ∑ u : Fin n, ∑ v : Fin n, (degree G u - degree G v) ^ 2 :=
          mul_le_mul hmin_ge huv_ge hnn2 (by positivity)
      _ ≤ 2 * denominator G := h2D
  dsimp only [cD] at h2D_le
  linarith

private lemma ik_prod_bound {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (N : ℕ) (hN_cond : 1 ≤ (N : ℝ) * p * (1 - p))
    (eW : {w : Fin n // n / 2 ≤ w.1} ≃ Fin N) :
    let thresh : ℝ := (N : ℝ) * p * (1 - p)
    let Yblk : (Bool × {w : Fin n // n / 2 ≤ w.1} → Bool) → ℝ := fun bw =>
      ∑ w : {w : Fin n // n / 2 ≤ w.1},
        ((if bw (false, w) then (1 : ℝ) else 0) - (if bw (true, w) then 1 else 0))
    let Ck_rest : Fin (n / 4) → ({e : Pairs n // blockPred n e = false} → Bool) → ℝ := fun k bRest =>
      let v0 : Fin n := ⟨2 * k.1, by have := k.isLt; omega⟩
      let v1 : Fin n := ⟨2 * k.1 + 1, by have := k.isLt; omega⟩
      ∑ er : {e : Pairs n // blockPred n e = false},
        ((if (er.1.1.1 = v0 ∨ er.1.1.2 = v0) then (if bRest er then (1 : ℝ) else 0) else 0) -
         (if (er.1.1.1 = v1 ∨ er.1.1.2 = v1) then (if bRest er then (1 : ℝ) else 0) else 0))
    let Ik : (Pairs n → Bool) → Fin (n / 4) → ℝ := fun b k =>
      let v0 : Fin n := ⟨2 * k.1, by have := k.isLt; omega⟩
      let v1 : Fin n := ⟨2 * k.1 + 1, by have := k.isLt; omega⟩
      if thresh < (degree (edgeMap.symm b) v0 - degree (edgeMap.symm b) v1) ^ 2 then 1 else 0
    (∀ (b : Pairs n → Bool) (k : Fin (n / 4)),
      let v0 : Fin n := ⟨2 * k.1, by have := k.isLt; omega⟩
      let v1 : Fin n := ⟨2 * k.1 + 1, by have := k.isLt; omega⟩
      degree (edgeMap.symm b) v0 - degree (edgeMap.symm b) v1 =
        Ck_rest k (fun er => b ((pairsSplitEquiv n).symm (Sum.inr er))) +
          Yblk (fun bw => b ((pairsSplitEquiv n).symm (Sum.inl (k, bw))))) →
    E_prob n p (fun b => (1 / 2 : ℝ) ^ (∑ k : Fin (n / 4), Ik b k)) ≤
      ((223 : ℝ) / 224) ^ (n / 4) := by
  intro thresh Yblk Ck_rest Ik hdiff_eq
  let fBlk : (Fin (n / 4) → (Bool × {w : Fin n // n / 2 ≤ w.1} → Bool)) →
      ({e : Pairs n // blockPred n e = false} → Bool) → ℝ := fun bBlk bRest =>
    ∏ k : Fin (n / 4), (1 / 2 : ℝ) ^ (if thresh < (Ck_rest k bRest + Yblk (bBlk k)) ^ 2 then (1 : ℝ) else 0)
  have hrew : ∀ b : Pairs n → Bool,
      (1 / 2 : ℝ) ^ (∑ k : Fin (n / 4), Ik b k) =
        fBlk (fun k bw => b ((pairsSplitEquiv n).symm (Sum.inl (k, bw))))
             (fun er => b ((pairsSplitEquiv n).symm (Sum.inr er))) := fun b => by
    have hid : ∀ k, Ik b k =
        if thresh < (Ck_rest k (fun er => b ((pairsSplitEquiv n).symm (Sum.inr er))) +
          Yblk (fun bw => b ((pairsSplitEquiv n).symm (Sum.inl (k, bw))))) ^ 2 then 1 else 0 := by
      intro k
      dsimp only [Ik]
      rw [hdiff_eq b k]
    simp_rw [hid, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rfl
  simp_rw [hrew]
  rw [E_prob_split_blocks]
  have hRest_sum1 : ∑ bRest : {e : Pairs n // blockPred n e = false} → Bool,
      ∏ er, (if bRest er then p else 1 - p) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {e : Pairs n // blockPred n e = false}) (b : Bool) =>
      if b then p else 1 - p)]
    refine Finset.prod_eq_one fun _ _ => by simp
  have hinner : ∀ bRest,
      ∑ bBlk : Fin (n / 4) → (Bool × {w : Fin n // n / 2 ≤ w.1} → Bool),
        (∏ k : Fin (n / 4), ∏ bw : Bool × {w : Fin n // n / 2 ≤ w.1},
          if bBlk k bw then p else 1 - p) * fBlk bBlk bRest ≤
      ((223 : ℝ) / 224) ^ (n / 4) := by
    intro bRest
    have hfac : ∀ bBlk, (∏ k : Fin (n / 4), ∏ bw : Bool × {w : Fin n // n / 2 ≤ w.1},
          if bBlk k bw then p else 1 - p) * fBlk bBlk bRest =
        ∏ k : Fin (n / 4), (∏ bw : Bool × {w : Fin n // n / 2 ≤ w.1},
          if bBlk k bw then p else 1 - p) *
          (1 / 2 : ℝ) ^ (if thresh < (Ck_rest k bRest + Yblk (bBlk k)) ^ 2 then (1 : ℝ) else 0) :=
      fun bBlk => (Finset.prod_mul_distrib).symm
    simp_rw [hfac]
    rw [← Fintype.prod_sum (fun (k : Fin (n / 4)) (bk : Bool × {w : Fin n // n / 2 ≤ w.1} → Bool) =>
      (∏ bw, if bk bw then p else 1 - p) *
        (1 / 2 : ℝ) ^ (if thresh < (Ck_rest k bRest + Yblk bk) ^ 2 then (1 : ℝ) else 0))]
    calc ∏ k : Fin (n / 4), ∑ b_k : Bool × {w : Fin n // n / 2 ≤ w.1} → Bool,
          (∏ bw, if b_k bw then p else 1 - p) *
            (1 / 2 : ℝ) ^ (if thresh < (Ck_rest k bRest + Yblk b_k) ^ 2 then (1 : ℝ) else 0)
        ≤ ∏ _k : Fin (n / 4), ((223 : ℝ) / 224) := by
          refine Finset.prod_le_prod (fun k _ => Finset.sum_nonneg fun b_k _ => ?_) (fun k _ => ?_)
          · refine mul_nonneg (Finset.prod_nonneg fun bw _ => ?_) (by positivity)
            by_cases hbw : b_k bw = true <;> simp [hbw, hp0.le, sub_nonneg.mpr hp1.le]
          · let eSub : (Bool × Fin N → Bool) ≃ (Bool × {w : Fin n // n / 2 ≤ w.1} → Bool) :=
              Equiv.piCongrLeft (fun _ => Bool) (Equiv.prodCongr (Equiv.refl Bool) eW.symm)
            have hAnti := E_block_pair_anti_conc hp0 hp1 hN_cond (Ck_rest k bRest)
            let wB : (Bool × Fin N → Bool) → ℝ := fun bw =>
              ∏ x : Bool × Fin N, if bw x then p else 1 - p
            let YN : (Bool × Fin N → Bool) → ℝ := fun bw =>
              ∑ w : Fin N, ((if bw (false, w) then (1 : ℝ) else 0) - (if bw (true, w) then 1 else 0))
            have heq_sum : ∑ b_k : Bool × {w : Fin n // n / 2 ≤ w.1} → Bool,
                  (∏ bw, if b_k bw then p else 1 - p) *
                    (1 / 2 : ℝ) ^ (if thresh < (Ck_rest k bRest + Yblk b_k) ^ 2 then (1 : ℝ) else 0) =
                ∑ bw : Bool × Fin N → Bool, wB bw *
                  (1 - (1 / 2 : ℝ) * (if thresh < (Ck_rest k bRest + YN bw) ^ 2 then (1 : ℝ) else 0)) := by
              refine Fintype.sum_equiv eSub.symm _
                (fun bw => wB bw * (1 - (1 / 2 : ℝ) * (if thresh < (Ck_rest k bRest + YN bw) ^ 2 then (1 : ℝ) else 0)))
                fun b_k => ?_
              have hw : (∏ bw, if b_k bw then p else 1 - p) = wB (eSub.symm b_k) := by
                dsimp only [wB]
                rw [Fintype.prod_equiv (Equiv.prodCongr (Equiv.refl Bool) eW)
                  (fun bw => if b_k bw then p else 1 - p)
                  (fun x => if eSub.symm b_k x then p else 1 - p)
                  (fun ⟨tf, w⟩ => by simp [eSub])]
              have hYeq : Yblk b_k = YN (eSub.symm b_k) := by
                dsimp only [Yblk, YN]
                refine Fintype.sum_equiv eW _ _ fun w => by simp [eSub]
              rw [hw, hYeq]
              by_cases h : thresh < (Ck_rest k bRest + YN (eSub.symm b_k)) ^ 2
              · simp [h]; norm_num
              · simp [h]
            rw [heq_sum]
            have hw1 : ∑ bw : Bool × Fin N → Bool, wB bw = 1 := by
              dsimp only [wB]
              rw [← Fintype.prod_sum (fun (_ : Bool × Fin N) (b : Bool) => if b then p else 1 - p)]
              refine Finset.prod_eq_one fun _ _ => by simp
            have hsplit_e : ∑ bw : Bool × Fin N → Bool, wB bw *
                  (1 - (1 / 2 : ℝ) * (if thresh < (Ck_rest k bRest + YN bw) ^ 2 then (1 : ℝ) else 0)) =
                1 - (1 / 2 : ℝ) * ∑ bw : Bool × Fin N → Bool,
                  wB bw * (if thresh < (Ck_rest k bRest + YN bw) ^ 2 then (1 : ℝ) else 0) := by
              have hfac2 : ∀ bw : Bool × Fin N → Bool,
                  wB bw * (1 - (1 / 2 : ℝ) * (if thresh < (Ck_rest k bRest + YN bw) ^ 2 then (1 : ℝ) else 0)) =
                  wB bw - (1 / 2 : ℝ) * (wB bw * (if thresh < (Ck_rest k bRest + YN bw) ^ 2 then (1 : ℝ) else 0)) :=
                fun bw => by ring
              simp_rw [hfac2, Finset.sum_sub_distrib, hw1, ← Finset.mul_sum]
            rw [hsplit_e]
            dsimp only [thresh]
            linarith
      _ = ((223 : ℝ) / 224) ^ (n / 4) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ∑ bRest : {e : Pairs n // blockPred n e = false} → Bool, (∏ er, if bRest er then p else 1 - p) *
        ∑ bBlk : Fin (n / 4) → (Bool × {w : Fin n // n / 2 ≤ w.1} → Bool),
          (∏ k, ∏ bw, if bBlk k bw then p else 1 - p) * fBlk bBlk bRest
      ≤ ∑ bRest : {e : Pairs n // blockPred n e = false} → Bool,
          (∏ er, if bRest er then p else 1 - p) * ((223 : ℝ) / 224) ^ (n / 4) := by
        refine Finset.sum_le_sum fun bRest _ => mul_le_mul_of_nonneg_left (hinner bRest) ?_
        exact Finset.prod_nonneg fun er _ => by
          by_cases h : bRest er = true <;> simp [h, hp0.le, sub_nonneg.mpr hp1.le]
    _ = ((223 : ℝ) / 224) ^ (n / 4) := by rw [← Finset.sum_mul, hRest_sum1, one_mul]

private lemma prob_denominator_small {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hn_big : 8 ≤ n) (hN_big : 1 ≤ ((n - n / 2 : ℕ) : ℝ) * p * (1 - p)) :
    let cD : ℝ := p ^ 3 * (1 - p) / 524288
    E_prob n p (fun b => if denominator (edgeMap.symm b) < cD * (n : ℝ) ^ 5 then 1 else 0) ≤
      (n : ℝ) * Real.exp (-(n - 1 : ℝ) * p ^ 2 / 16) +
        ((114399 : ℝ) / 114688) ^ (n / 4) := by
  intro cD
  let N := Fintype.card {w : Fin n // n / 2 ≤ w.1}
  have hN_card : N = n - n / 2 := by
    dsimp only [N]
    rw [Fintype.card_subtype]
    have hbij : (Finset.univ.filter (fun w : Fin n => n / 2 ≤ w.1)).card =
        (Finset.range (n - n / 2)).card := by
      refine Finset.card_bij (fun (w : Fin n) _ => w.1 - n / 2) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have := w.isLt
        rw [Finset.mem_range]; omega
      · intro w1 hw1 w2 hw2 h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
        ext; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨k + n / 2, by omega⟩, by simp, by simp⟩
    rw [hbij, Finset.card_range]
  have hN_cond : 1 ≤ (N : ℝ) * p * (1 - p) := by rw [hN_card]; exact hN_big
  let thresh : ℝ := (N : ℝ) * p * (1 - p)
  let eW : {w : Fin n // n / 2 ≤ w.1} ≃ Fin N := Fintype.equivFin _
  let Yblk : (Bool × {w : Fin n // n / 2 ≤ w.1} → Bool) → ℝ := fun bw =>
    ∑ w : {w : Fin n // n / 2 ≤ w.1},
      ((if bw (false, w) then (1 : ℝ) else 0) - (if bw (true, w) then 1 else 0))
  let Ck_rest : Fin (n / 4) → ({e : Pairs n // blockPred n e = false} → Bool) → ℝ := fun k bRest =>
    let v0 : Fin n := ⟨2 * k.1, by have := k.isLt; omega⟩
    let v1 : Fin n := ⟨2 * k.1 + 1, by have := k.isLt; omega⟩
    ∑ er : {e : Pairs n // blockPred n e = false},
      ((if (er.1.1.1 = v0 ∨ er.1.1.2 = v0) then (if bRest er then (1 : ℝ) else 0) else 0) -
       (if (er.1.1.1 = v1 ∨ er.1.1.2 = v1) then (if bRest er then (1 : ℝ) else 0) else 0))
  have hdiff_eq : ∀ (b : Pairs n → Bool) (k : Fin (n / 4)),
      let v0 : Fin n := ⟨2 * k.1, by have := k.isLt; omega⟩
      let v1 : Fin n := ⟨2 * k.1 + 1, by have := k.isLt; omega⟩
      degree (edgeMap.symm b) v0 - degree (edgeMap.symm b) v1 =
        Ck_rest k (fun er => b ((pairsSplitEquiv n).symm (Sum.inr er))) +
          Yblk (fun bw => b ((pairsSplitEquiv n).symm (Sum.inl (k, bw)))) := by
    intro b k v0 v1
    rw [degree_eq_sum_pairs, degree_eq_sum_pairs, ← Finset.sum_sub_distrib]
    rw [Fintype.sum_equiv (pairsSplitEquiv n)
      (fun e => (if e.1.1 = v0 ∨ e.1.2 = v0 then (if b e then (1 : ℝ) else 0) else 0) -
                (if e.1.1 = v1 ∨ e.1.2 = v1 then (if b e then (1 : ℝ) else 0) else 0))
      (fun s => let e := (pairsSplitEquiv n).symm s
                (if e.1.1 = v0 ∨ e.1.2 = v0 then (if b e then (1 : ℝ) else 0) else 0) -
                (if e.1.1 = v1 ∨ e.1.2 = v1 then (if b e then (1 : ℝ) else 0) else 0))
      (fun e => by simp)]
    rw [Fintype.sum_sum_type, add_comm]
    congr 1
    rw [Fintype.sum_prod_type]
    have hsplit : ∑ k' : Fin (n / 4), ∑ x : Bool × {w : Fin n // n / 2 ≤ w.1},
        (let e := (pairsSplitEquiv n).symm (Sum.inl (k', x))
         (if e.1.1 = v0 ∨ e.1.2 = v0 then (if b e then (1 : ℝ) else 0) else 0) -
         (if e.1.1 = v1 ∨ e.1.2 = v1 then (if b e then (1 : ℝ) else 0) else 0)) =
        ∑ x : Bool × {w : Fin n // n / 2 ≤ w.1},
        (let e := (pairsSplitEquiv n).symm (Sum.inl (k, x))
         (if e.1.1 = v0 ∨ e.1.2 = v0 then (if b e then (1 : ℝ) else 0) else 0) -
         (if e.1.1 = v1 ∨ e.1.2 = v1 then (if b e then (1 : ℝ) else 0) else 0)) := by
      refine Finset.sum_eq_single k (fun k' _ hk' => ?_) (fun h => absurd (Finset.mem_univ k) h)
      refine Finset.sum_eq_zero fun x _ => ?_
      rcases x with ⟨top, w⟩
      have hw2 : n / 2 ≤ w.1.1 := w.2
      have hk_lt := k.isLt
      have hk'_lt := k'.isLt
      have hne1 : (if top then 2 * k'.1 + 1 else 2 * k'.1) ≠ 2 * k.1 := by
        cases top <;> simp <;> intro h <;> apply hk' <;> ext <;> omega
      have hne2 : (if top then 2 * k'.1 + 1 else 2 * k'.1) ≠ 2 * k.1 + 1 := by
        cases top <;> simp <;> intro h <;> apply hk' <;> ext <;> omega
      have hw0 : w.1 ≠ v0 := by intro h; have := congrArg Fin.val h; dsimp [v0] at this; omega
      have hw1 : w.1 ≠ v1 := by intro h; have := congrArg Fin.val h; dsimp [v1] at this; omega
      have hlt_top : (if top then 2 * k'.1 + 1 else 2 * k'.1) < n := by
        cases top <;> simp <;> omega
      have h0a : (⟨if top then 2 * k'.1 + 1 else 2 * k'.1, hlt_top⟩ : Fin n) ≠ v0 := by
        intro h; exact hne1 (congrArg Fin.val h)
      have h1a : (⟨if top then 2 * k'.1 + 1 else 2 * k'.1, hlt_top⟩ : Fin n) ≠ v1 := by
        intro h; exact hne2 (congrArg Fin.val h)
      have he1 : ((pairsSplitEquiv n).symm (Sum.inl (k', (top, w)))).1.1 =
          ⟨if top then 2 * k'.1 + 1 else 2 * k'.1, hlt_top⟩ := rfl
      have he2 : ((pairsSplitEquiv n).symm (Sum.inl (k', (top, w)))).1.2 = w.1 := rfl
      dsimp only
      rw [he1, he2]
      simp [h0a, hw0, h1a, hw1]
    rw [hsplit, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hw2 : n / 2 ≤ w.1.1 := w.2
    have hk_lt := k.isLt
    have hw0 : w.1 ≠ v0 := by intro h; have := congrArg Fin.val h; dsimp [v0] at this; omega
    have hw1 : w.1 ≠ v1 := by intro h; have := congrArg Fin.val h; dsimp [v1] at this; omega
    have hne_ft : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
    have hf1 : ((pairsSplitEquiv n).symm (Sum.inl (k, (false, w)))).1.1 = v0 := rfl
    have hf2 : ((pairsSplitEquiv n).symm (Sum.inl (k, (false, w)))).1.2 = w.1 := rfl
    have ht1 : ((pairsSplitEquiv n).symm (Sum.inl (k, (true, w)))).1.1 = v1 := rfl
    have ht2 : ((pairsSplitEquiv n).symm (Sum.inl (k, (true, w)))).1.2 = w.1 := rfl
    dsimp only [Yblk]
    rw [hf1, hf2, ht1, ht2]
    simp only [hw0, hw1, hne_ft, hne_ft.symm, or_false, ↓reduceIte]
    ring
  let Ik : (Pairs n → Bool) → Fin (n / 4) → ℝ := fun b k =>
    let v0 : Fin n := ⟨2 * k.1, by have := k.isLt; omega⟩
    let v1 : Fin n := ⟨2 * k.1 + 1, by have := k.isLt; omega⟩
    if thresh < (degree (edgeMap.symm b) v0 - degree (edgeMap.symm b) v1) ^ 2 then 1 else 0
  have hIk_prod : E_prob n p (fun b => (1 / 2 : ℝ) ^ (∑ k : Fin (n / 4), Ik b k)) ≤
      ((223 : ℝ) / 224) ^ (n / 4) :=
    ik_prod_bound hp0 hp1 N hN_cond eW hdiff_eq
  -- Now bound P(512 * ∑ k, Ik b k ≤ n / 4) via Markov + Bernoulli:
  have hBern : (2 : ℝ) ≤ (1 + (1 : ℝ) / 512) ^ 512 := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 512 by norm_num) 512
    calc (2 : ℝ) = 1 + (512 : ℕ) * (1 / 512 : ℝ) := by norm_num
      _ ≤ (1 + (1 : ℝ) / 512) ^ 512 := h1
  have hprob_sumI : E_prob n p (fun b => if 512 * ∑ k, Ik b k ≤ (n / 4 : ℕ) then 1 else 0) ≤
      ((114399 : ℝ) / 114688) ^ (n / 4) := by
    have ht_pos : (0 : ℝ) < (1 + (1 : ℝ) / 512) ^ (-((n / 4 : ℕ) : ℤ)) := by positivity
    have hmarkov := E_prob_markov hp0.le hp1.le
      (fun b => 512 * ∑ k, Ik b k ≤ (n / 4 : ℕ))
      (fun b => (1 / 2 : ℝ) ^ (∑ k : Fin (n / 4), Ik b k))
      (fun _ => by positivity) ht_pos
      (fun b hb => by
        let sNat : ℕ := ∑ k : Fin (n / 4),
          if thresh < (degree (edgeMap.symm b) ⟨2 * k.1, by have := k.isLt; omega⟩ -
                       degree (edgeMap.symm b) ⟨2 * k.1 + 1, by have := k.isLt; omega⟩) ^ 2
          then 1 else 0
        have hs_eq : ∑ k : Fin (n / 4), Ik b k = (sNat : ℝ) := by
          simp only [Ik, sNat]; push_cast; rfl
        rw [hs_eq] at hb ⊢
        rw [Real.rpow_natCast]
        have hs_nat : 512 * sNat ≤ n / 4 := by exact_mod_cast hb
        have hpow_le : (2 : ℝ) ^ sNat ≤ (1 + (1 : ℝ) / 512) ^ (n / 4) := by
          calc (2 : ℝ) ^ sNat ≤ ((1 + (1 : ℝ) / 512) ^ 512) ^ sNat := pow_le_pow_left₀ zero_le_two hBern sNat
            _ = (1 + (1 : ℝ) / 512) ^ (512 * sNat) := (pow_mul _ _ _).symm
            _ ≤ (1 + (1 : ℝ) / 512) ^ (n / 4) := pow_le_pow_right₀ (by norm_num) hs_nat
        rw [zpow_neg, zpow_natCast,
          show (1 / 2 : ℝ) ^ sNat = ((2 : ℝ) ^ sNat)⁻¹ by rw [one_div, inv_pow],
          inv_le_inv₀ (by positivity) (by positivity)]
        exact hpow_le)
    refine hmarkov.trans ?_
    rw [div_eq_mul_inv, zpow_neg, zpow_natCast, inv_inv]
    calc E_prob n p (fun b => (1 / 2 : ℝ) ^ (∑ k : Fin (n / 4), Ik b k)) * (1 + (1 : ℝ) / 512) ^ (n / 4)
        ≤ ((223 : ℝ) / 224) ^ (n / 4) * (1 + (1 : ℝ) / 512) ^ (n / 4) := by gcongr
      _ = ((114399 : ℝ) / 114688) ^ (n / 4) := by rw [← mul_pow]; norm_num
  -- Now relate event (denominator < cD * n^5) to bad degrees or small sumI:
  have hdet_good : ∀ G : Graph n,
      (∀ i : Fin n, (n - 1 : ℝ) * p / 2 ≤ degree G i) →
      (n / 4 : ℕ) < 512 * ∑ k : Fin (n / 4),
        (if thresh < (degree G ⟨2 * k.1, by have := k.isLt; omega⟩ -
                      degree G ⟨2 * k.1 + 1, by have := k.isLt; omega⟩) ^ 2 then (1 : ℝ) else 0) →
      cD * (n : ℝ) ^ 5 ≤ denominator G := by
    intro G hdeg hsumI
    have hN_ge : (n : ℝ) / 2 ≤ (N : ℝ) := by
      rw [hN_card]
      have h2 : n ≤ 2 * (n - n / 2) := by omega
      have h2R : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    have hthresh_ge : (n : ℝ) / 2 * p * (1 - p) ≤ thresh := by
      dsimp only [thresh]
      have hp1p : 0 ≤ p * (1 - p) := mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)
      have hmul := mul_le_mul_of_nonneg_right hN_ge hp1p
      linarith only [hmul]
    exact det_good_bound hp0.le hp1.le hn_big thresh hthresh_ge G hdeg hsumI
  have hpoint : ∀ b : Pairs n → Bool,
      (if denominator (edgeMap.symm b) < cD * (n : ℝ) ^ 5 then (1 : ℝ) else 0) ≤
        (∑ i : Fin n, if degree (edgeMap.symm b) i < (n - 1 : ℝ) * p / 2 then (1 : ℝ) else 0) +
        (if 512 * ∑ k, Ik b k ≤ (n / 4 : ℕ) then (1 : ℝ) else 0) := by
    intro b
    by_cases hbad : denominator (edgeMap.symm b) < cD * (n : ℝ) ^ 5
    · simp only [hbad, ↓reduceIte]
      by_cases hdeg : ∀ i : Fin n, (n - 1 : ℝ) * p / 2 ≤ degree (edgeMap.symm b) i
      · by_cases hsumI : (n / 4 : ℕ) < 512 * ∑ k, Ik b k
        · exfalso; exact absurd (hdet_good (edgeMap.symm b) hdeg hsumI) (not_le.mpr hbad)
        · have hle : 512 * ∑ k, Ik b k ≤ (n / 4 : ℕ) := not_lt.mp hsumI
          simp only [hle, ↓reduceIte]
          have hnn : 0 ≤ ∑ i : Fin n, if degree (edgeMap.symm b) i < (n - 1 : ℝ) * p / 2 then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          linarith
      · push Not at hdeg
        obtain ⟨i0, hi0⟩ := hdeg
        have h1 : (1 : ℝ) ≤ ∑ i : Fin n, if degree (edgeMap.symm b) i < (n - 1 : ℝ) * p / 2 then (1 : ℝ) else 0 := by
          have := Finset.single_le_sum (f := fun i : Fin n =>
              if degree (edgeMap.symm b) i < (n - 1 : ℝ) * p / 2 then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ i0)
          simpa [hi0] using this
        have hnn : 0 ≤ if 512 * ∑ k, Ik b k ≤ (n / 4 : ℕ) then (1 : ℝ) else 0 := by split_ifs <;> positivity
        linarith
    · simp only [hbad, ↓reduceIte]
      have h1 : 0 ≤ ∑ i : Fin n, if degree (edgeMap.symm b) i < (n - 1 : ℝ) * p / 2 then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have h2 : 0 ≤ if 512 * ∑ k, Ik b k ≤ (n / 4 : ℕ) then (1 : ℝ) else 0 := by split_ifs <;> positivity
      linarith
  calc E_prob n p (fun b => if denominator (edgeMap.symm b) < cD * (n : ℝ) ^ 5 then 1 else 0)
      ≤ E_prob n p (fun b =>
          (∑ i : Fin n, if degree (edgeMap.symm b) i < (n - 1 : ℝ) * p / 2 then 1 else 0) +
          (if 512 * ∑ k, Ik b k ≤ (n / 4 : ℕ) then 1 else 0)) :=
        E_prob_mono hp0.le hp1.le hpoint
    _ = (∑ i : Fin n, E_prob n p (fun b => if degree (edgeMap.symm b) i < (n - 1 : ℝ) * p / 2 then 1 else 0)) +
          E_prob n p (fun b => if 512 * ∑ k, Ik b k ≤ (n / 4 : ℕ) then 1 else 0) := by
        rw [E_prob_add, E_prob_sum]
    _ ≤ (∑ _i : Fin n, Real.exp (-(n - 1 : ℝ) * p ^ 2 / 16)) + ((114399 : ℝ) / 114688) ^ (n / 4) := by
        gcongr
        · exact prob_degree_lt_half_mean hp0 hp1 _
    _ = (n : ℝ) * Real.exp (-(n - 1 : ℝ) * p ^ 2 / 16) + ((114399 : ℝ) / 114688) ^ (n / 4) := by
        simp

/-! ## Step 5: Upper bound on expected absolute numerator -/

private def xi (p : ℝ) (x : Bool) : ℝ := if x then 1 - p else -p

private lemma abs_xi_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Bool) : |xi p x| ≤ 1 := by
  cases x <;> simp only [xi, ↓reduceIte, Bool.false_eq_true, abs_neg] <;>
    rw [abs_of_nonneg (by linarith)] <;> linarith

private lemma E_prob_xi_prod {n : ℕ} (p : ℝ) (m : Pairs n → ℕ) (hm : ∃ e0, m e0 = 1) :
    E_prob n p (fun b => ∏ e : Pairs n, xi p (b e) ^ m e) = 0 := by
  rw [E_prob_prod_factor n p (fun e x => xi p x ^ m e)]
  obtain ⟨e0, he0⟩ := hm
  refine Finset.prod_eq_zero (Finset.mem_univ e0) ?_
  rw [he0, pow_one, pow_one]
  simp only [xi, ↓reduceIte, Bool.false_eq_true]
  ring

private def mkPair {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Pairs n :=
  if h : a < b then ⟨(a, b), h⟩ else ⟨(b, a), lt_of_le_of_ne (not_lt.mp h) hab.symm⟩

private lemma mkPair_comm {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    mkPair a b hab = mkPair b a hab.symm := by
  rcases lt_trichotomy a b with h | rfl | h
  · have hn : ¬ (b < a) := not_lt.mpr h.le
    simp [mkPair, h, hn]
  · exact absurd rfl hab
  · have hn : ¬ (a < b) := not_lt.mpr h.le
    simp [mkPair, h, hn]

private lemma mkPair_endpoints {n : ℕ} {a b : Fin n} {hab : a ≠ b} (e : Pairs n) :
    mkPair a b hab = e ↔ (e.1.1 = a ∧ e.1.2 = b) ∨ (e.1.1 = b ∧ e.1.2 = a) := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp only [mkPair, h, ↓reduceDIte, Subtype.ext_iff, Prod.ext_iff]
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨rfl, rfl⟩
      · exfalso; have := e.2; rw [h1, h2] at this; exact lt_asymm h this
  · exact absurd rfl hab
  · have hn : ¬ (a < b) := not_lt.mpr h.le
    simp only [mkPair, hn, ↓reduceDIte, Subtype.ext_iff, Prod.ext_iff]
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
      · exfalso; have := e.2; rw [h1, h2] at this; exact lt_asymm h this
      · exact ⟨rfl, rfl⟩

private lemma adj_eq_mkPair {n : ℕ} (b : Pairs n → Bool) {i j : Fin n} (hij : i ≠ j) :
    (edgeMap.symm b).Adj i j ↔ b (mkPair i j hij) = true := by
  rw [edgeMap_symm_adj]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [mkPair, h]
  · exact absurd rfl hij
  · have hn : ¬ (i < j) := not_lt.mpr h.le
    simp [mkPair, hn, h]

private def deltaDeg {n : ℕ} (p : ℝ) (b : Pairs n → Bool) (i : Fin n) : ℝ :=
  ∑ e : Pairs n, if e.1.1 = i ∨ e.1.2 = i then xi p (b e) else 0

private lemma deltaDeg_eq_sum_ne {n : ℕ} (p : ℝ) (b : Pairs n → Bool) (i : Fin n) :
    deltaDeg p b i = ∑ j : Fin n, if h : i ≠ j then xi p (b (mkPair i j h)) else 0 := by
  unfold deltaDeg
  have hrhs : (∑ j : Fin n, if h : i ≠ j then xi p (b (mkPair i j h)) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≠ j),
        if h : i ≠ j then xi p (b (mkPair i j h)) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i ≠ j <;> simp [h]
  rw [hrhs, ← Finset.sum_filter]
  refine Finset.sum_bij (fun e _ => if e.1.1 = i then e.1.2 else e.1.1) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rcases he with h1 | h2
    · simp only [h1, ↓reduceIte]
      exact (h1 ▸ e.2).ne
    · have hne : e.1.1 ≠ i := (h2 ▸ e.2).ne
      simp only [hne, ↓reduceIte]
      exact hne.symm
  · intro e1 he1 e2 he2 h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
    rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
    · simp only [h1, h2, ↓reduceIte] at h
      exact Subtype.ext (Prod.ext (h1.trans h2.symm) h)
    · have hne2 : e2.1.1 ≠ i := (h2 ▸ e2.2).ne
      simp only [h1, hne2, ↓reduceIte] at h
      exfalso; have := e1.2; have := e2.2; rw [h1] at *; rw [← h2] at *; omega
    · have hne1 : e1.1.1 ≠ i := (h1 ▸ e1.2).ne
      simp only [hne1, h2, ↓reduceIte] at h
      exfalso; have := e1.2; have := e2.2; rw [h2] at *; rw [← h1] at *; omega
    · have hne1 : e1.1.1 ≠ i := (h1 ▸ e1.2).ne
      have hne2 : e2.1.1 ≠ i := (h2 ▸ e2.2).ne
      simp only [hne1, hne2, ↓reduceIte] at h
      exact Subtype.ext (Prod.ext h (h1.trans h2.symm))
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨mkPair i j hj, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [mkPair, hlt]
      · exact absurd rfl hj
      · have hn : ¬ (i < j) := not_lt.mpr hgt.le
        simp [mkPair, hn]
    · rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [mkPair, hlt]
      · exact absurd rfl hj
      · have hn : ¬ (i < j) := not_lt.mpr hgt.le
        simp [mkPair, hn]; exact fun h => absurd h hgt.ne
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hne : i ≠ (if e.1.1 = i then e.1.2 else e.1.1) := by
      rcases he with h1 | h2
      · simp [h1]; exact (h1 ▸ e.2).ne
      · have hne' : e.1.1 ≠ i := (h2 ▸ e.2).ne
        simp [hne']; exact hne'.symm
    have hmk : mkPair i (if e.1.1 = i then e.1.2 else e.1.1) hne = e := by
      rw [mkPair_endpoints]
      rcases he with h1 | h2
      · simp [h1]
      · have hne' : e.1.1 ≠ i := (h2 ▸ e.2).ne
        simp [hne', h2]
    rw [dif_pos hne, hmk]

private lemma degree_eq_mean_add_delta {n : ℕ} (hn : 1 ≤ n) (p : ℝ) (b : Pairs n → Bool) (i : Fin n) :
    degree (edgeMap.symm b) i = (n - 1 : ℝ) * p + deltaDeg p b i := by
  rw [degree_eq_sum_pairs, deltaDeg]
  have hmean : (n - 1 : ℝ) * p =
      ∑ e : Pairs n, if e.1.1 = i ∨ e.1.2 = i then p else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, card_incident_pairs i, nsmul_eq_mul,
      Nat.cast_sub hn, Nat.cast_one]
  rw [hmean, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hor : e.1.1 = i ∨ e.1.2 = i
  · by_cases hbe : b e = true
    · simp [hor, hbe, xi]
    · simp [hor, hbe, xi]
  · simp [hor]

private lemma numerator_decomp {n : ℕ} (hn : 1 ≤ n) (p : ℝ) (b : Pairs n → Bool) :
    let μ := (n - 1 : ℝ) * p
    let Δ := deltaDeg p b
    let S1 := ∑ i : Fin n, Δ i
    let S2 := ∑ i : Fin n, Δ i ^ 2
    let G := edgeMap.symm b
    let E2 := ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then Δ i * Δ j else 0
    let E2' := ∑ i : Fin n, ∑ j : Fin n,
      if h : i ≠ j then xi p (b (mkPair i j h)) * Δ i * Δ j else 0
    E2 = p * (S1 ^ 2 - S2) + E2' ∧
    numerator G = -(μ ^ 2 * S1 ^ 2) - 2 * μ * S1 * S2 - S2 ^ 2 + S1 * E2 + (n : ℝ) * μ * E2 := by
  intro μ Δ S1 S2 G E2 E2'
  have hE2_eq : E2 = p * (S1 ^ 2 - S2) + E2' := by
    have hp_sum : p * (S1 ^ 2 - S2) =
        ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then p * Δ i * Δ j else 0 := by
      have hsub : S1 ^ 2 - S2 = ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then Δ i * Δ j else 0 := by
        simp only [S1, S2, sq, Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hself : (∑ j : Fin n, if i ≠ j then Δ i * Δ j else 0) =
            ∑ j ∈ Finset.univ.erase i, Δ i * Δ j := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ => rfl
        rw [hself]
        ring
      rw [hsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hp_sum]
    dsimp only [E2, E2']
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceDIte]
      have hadj := adj_eq_mkPair b hij
      by_cases hbe : b (mkPair i j hij) = true
      · have hg : G.Adj i j := hadj.mpr hbe
        simp [hg, hbe, xi]; ring
      · have hg : ¬ G.Adj i j := fun h => hbe (hadj.mp h)
        simp [hg, hbe, xi]
  refine ⟨hE2_eq, ?_⟩
  unfold numerator
  have hd : ∀ i, degree G i = μ + Δ i := fun i => degree_eq_mean_add_delta hn p b i
  have hsum1 : ∑ i : Fin n, degree G i = (n : ℝ) * μ + S1 := by
    simp_rw [hd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rfl
  have hsum2 : ∑ i : Fin n, degree G i ^ 2 = (n : ℝ) * μ ^ 2 + 2 * μ * S1 + S2 := by
    have hsq : ∀ i, degree G i ^ 2 = μ ^ 2 + 2 * μ * Δ i + Δ i ^ 2 := fun i => by rw [hd i]; ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hrow : ∀ f : Fin n → ℝ, ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then f j else 0) =
      ∑ j : Fin n, degree G j * f j := fun f => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcard : ∑ i : Fin n, (if G.Adj i j then f j else 0) =
        ((Finset.univ.filter (G.Adj j)).card : ℝ) * f j := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : Finset.univ.filter (fun i => G.Adj i j) = Finset.univ.filter (G.Adj j) := by
        ext i; simp [SimpleGraph.adj_comm]
      rw [hfilt]
    have hdeg : (Finset.univ.filter (G.Adj j)).card = G.degree j := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext i; simp
    rw [hcard, hdeg]; rfl
  have hcol : ∀ f : Fin n → ℝ, ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then f i else 0) =
      ∑ i : Fin n, degree G i * f i := fun f => by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcard : ∑ j : Fin n, (if G.Adj i j then f i else 0) =
        ((Finset.univ.filter (G.Adj i)).card : ℝ) * f i := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hdeg : (Finset.univ.filter (G.Adj i)).card = G.degree i := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext j; simp
    rw [hcard, hdeg]; rfl
  have hedge : (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then degree G i * degree G j else 0) =
      μ ^ 2 * ((n : ℝ) * μ + S1) + 2 * μ * (μ * S1 + S2) + E2 := by
    have hexp : ∀ i j, (if G.Adj i j then degree G i * degree G j else 0) =
        (if G.Adj i j then μ ^ 2 else 0) + (if G.Adj i j then μ * Δ j else 0) +
        (if G.Adj i j then μ * Δ i else 0) + (if G.Adj i j then Δ i * Δ j else 0) := by
      intro i j
      by_cases h : G.Adj i j <;> simp [h, hd i, hd j]; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have ht1 : ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then μ ^ 2 else 0) =
        μ ^ 2 * ((n : ℝ) * μ + S1) := by
      have := hcol (fun _ => μ ^ 2)
      simp_rw [← Finset.sum_mul] at this
      rw [this, hsum1]
      ring
    have ht2 : ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then μ * Δ j else 0) = μ * (μ * S1 + S2) := by
      have h1 := hrow (fun j => μ * Δ j)
      have h2 : ∑ j : Fin n, degree G j * (μ * Δ j) = μ * (μ * S1 + S2) := by
        have hid : ∀ j, degree G j * (μ * Δ j) = μ * (μ * Δ j + Δ j ^ 2) := fun j => by
          rw [hd j]; ring
        simp_rw [hid, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
      exact h1.trans h2
    have ht3 : ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then μ * Δ i else 0) = μ * (μ * S1 + S2) := by
      have h1 := hcol (fun i => μ * Δ i)
      have h2 : ∑ i : Fin n, degree G i * (μ * Δ i) = μ * (μ * S1 + S2) := by
        have hid : ∀ i, degree G i * (μ * Δ i) = μ * (μ * Δ i + Δ i ^ 2) := fun i => by
          rw [hd i]; ring
        simp_rw [hid, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
      exact h1.trans h2
    rw [ht1, ht2, ht3]
    dsimp only [E2]
    ring
  dsimp only
  rw [hsum1, hsum2, hedge]
  ring

private lemma E_prob_xi_mul_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (e1 e2 : Pairs n) :
    E_prob n p (fun b => xi p (b e1) * xi p (b e2)) ≤ if e1 = e2 then 1 else 0 := by
  by_cases he : e1 = e2
  · subst he
    simp only [↓reduceIte]
    calc E_prob n p (fun b => xi p (b e1) * xi p (b e1))
        ≤ E_prob n p (fun _ => (1 : ℝ)) := E_prob_mono hp0 hp1 fun b => by
          have hab := abs_xi_le_one hp0 hp1 (b e1)
          rw [← sq, ← sq_abs, sq]
          exact mul_le_one₀ hab (abs_nonneg _) hab
      _ = 1 := E_prob_const n p 1
  · simp only [he, ↓reduceIte]
    let m : Pairs n → ℕ := fun e => (if e = e1 then 1 else 0) + (if e = e2 then 1 else 0)
    have hm1 : m e1 = 1 := by simp [m, he]
    have hm2 : m e2 = 1 := by simp [m, Ne.symm he]
    have h0 := E_prob_xi_prod p m ⟨e1, hm1⟩
    have hprod : ∀ (b : Pairs n → Bool), (∏ e : Pairs n, xi p (b e) ^ m e) =
        xi p (b e1) * xi p (b e2) := fun b => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e1)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase e1) _
        (Finset.mem_erase.mpr ⟨Ne.symm he, Finset.mem_univ e2⟩)]
      rw [hm1, hm2, pow_one, pow_one]
      have hrest : ∏ e ∈ (Finset.univ.erase e1).erase e2, xi p (b e) ^ m e = 1 :=
        Finset.prod_eq_one fun e he' => by
          have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp he').2).1
          have h2 := (Finset.mem_erase.mp he').1
          simp [m, h1, h2]
      rw [hrest, mul_one]
    simp_rw [hprod] at h0
    rw [h0]

private lemma E_prob_S1_sq {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    E_prob n p (fun b => (∑ i : Fin n, deltaDeg p b i) ^ 2) ≤ 4 * (n : ℝ) ^ 2 := by
  have hS1 : ∀ b, (∑ i : Fin n, deltaDeg p b i) = 2 * ∑ e : Pairs n, xi p (b e) := fun b => by
    unfold deltaDeg
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hne : e.1.1 ≠ e.1.2 := e.2.ne
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.1.1)]
    rw [← Finset.add_sum_erase (Finset.univ.erase e.1.1) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e.1.2⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase e.1.1).erase e.1.2,
        (if e.1.1 = i ∨ e.1.2 = i then xi p (b e) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have h2 := (Finset.mem_erase.mp hi).1
        simp [h1.symm, h2.symm]
    simp [hrest]; ring
  simp_rw [hS1, mul_pow, E_prob_smul]
  have hsq : ∀ (b : Pairs n → Bool), (∑ e : Pairs n, xi p (b e)) ^ 2 =
      ∑ e1 : Pairs n, ∑ e2 : Pairs n, xi p (b e1) * xi p (b e2) := fun b => by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [hsq, E_prob_sum]
  have hsum_le : (∑ e1 : Pairs n, ∑ e2 : Pairs n, E_prob n p (fun b => xi p (b e1) * xi p (b e2))) ≤
      (Fintype.card (Pairs n) : ℝ) := by
    calc _ ≤ ∑ e1 : Pairs n, ∑ e2 : Pairs n, (if e1 = e2 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun e1 _ => Finset.sum_le_sum fun e2 _ =>
            E_prob_xi_mul_le hp0 hp1 e1 e2
      _ = (Fintype.card (Pairs n) : ℝ) := by simp
  have hcard_le : (Fintype.card (Pairs n) : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [card_pairs]
    have h2 : n.choose 2 ≤ n ^ 2 := by
      rw [Nat.choose_two_right]
      exact Nat.div_le_self _ 2 |>.trans (by nlinarith [Nat.sub_le n 1])
    exact_mod_cast h2
  nlinarith

private lemma E_prob_delta_four {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin n) :
    E_prob n p (fun b => deltaDeg p b i ^ 4) ≤ 4 * (n : ℝ) ^ 2 := by
  let S := Finset.univ.filter (fun e : Pairs n => e.1.1 = i ∨ e.1.2 = i)
  have hScard : S.card ≤ n := by rw [card_incident_pairs i]; exact Nat.sub_le n 1
  have h4 : ∀ b, deltaDeg p b i ^ 4 =
      ∑ e1 ∈ S, ∑ e2 ∈ S, ∑ e3 ∈ S, ∑ e4 ∈ S,
        xi p (b e1) * xi p (b e2) * xi p (b e3) * xi p (b e4) := fun b => by
    have hdel : deltaDeg p b i = ∑ e ∈ S, xi p (b e) := by
      unfold deltaDeg; rw [← Finset.sum_filter]
    rw [hdel]
    simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ =>
      Finset.sum_congr rfl fun e3 _ => Finset.sum_congr rfl fun e4 _ => by ring
  let tup (t : (S × S) × (S × S)) (b : Pairs n → Bool) : ℝ :=
    xi p (b t.1.1.1) * xi p (b t.1.2.1) * xi p (b t.2.1.1) * xi p (b t.2.2.1)
  have hsum_eq : E_prob n p (fun b => deltaDeg p b i ^ 4) =
      ∑ t : (S × S) × (S × S), E_prob n p (tup t) := by
    simp_rw [h4]
    have hrew : ∀ (b : Pairs n → Bool), (∑ e1 ∈ S, ∑ e2 ∈ S, ∑ e3 ∈ S, ∑ e4 ∈ S,
          xi p (b e1) * xi p (b e2) * xi p (b e3) * xi p (b e4)) =
        ∑ t : (S × S) × (S × S), tup t b := fun b => by
      have hs : ∀ g : Pairs n → ℝ, (∑ e ∈ S, g e) = ∑ e : S, g e.1 := fun g =>
        (Finset.sum_coe_sort S g).symm
      rw [hs]; simp only [Fintype.sum_prod_type, tup]
      refine Finset.sum_congr rfl fun e1 _ => ?_
      rw [hs]; refine Finset.sum_congr rfl fun e2 _ => ?_
      rw [hs]; refine Finset.sum_congr rfl fun e3 _ => ?_
      rw [hs]
    simp_rw [hrew]
    exact E_prob_sum Finset.univ n p tup
  rw [hsum_eq]
  let mOf (t : (S × S) × (S × S)) (e : Pairs n) : ℕ :=
    (if e = t.1.1.1 then 1 else 0) + (if e = t.1.2.1 then 1 else 0) +
    (if e = t.2.1.1 then 1 else 0) + (if e = t.2.2.1 then 1 else 0)
  have htup_le : ∀ t : (S × S) × (S × S), E_prob n p (tup t) ≤
      (if t.1.1 = t.1.2 ∧ t.1.1 = t.2.1 ∧ t.1.1 = t.2.2 then 1
      else if (t.1.1 = t.1.2 ∧ t.2.1 = t.2.2) ∨ (t.1.1 = t.2.1 ∧ t.1.2 = t.2.2) ∨
        (t.1.1 = t.2.2 ∧ t.1.2 = t.2.1) then 1
      else 0) := by
    intro t
    by_cases hm1 : ∃ e, mOf t e = 1
    · have h0 := E_prob_xi_prod p (mOf t) hm1
      have hprod : ∀ b, (∏ e : Pairs n, xi p (b e) ^ mOf t e) = tup t b := fun b => by
        simp only [tup, mOf, pow_add, Finset.prod_mul_distrib]
        have hs : ∀ v : Pairs n, (∏ e : Pairs n, xi p (b e) ^ (if e = v then 1 else 0)) = xi p (b v) :=
          fun v => by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
            simp only [↓reduceIte, pow_one]
            have hr : ∏ e ∈ Finset.univ.erase v, xi p (b e) ^ (if e = v then 1 else 0) = 1 :=
              Finset.prod_eq_one fun e he => by simp [(Finset.mem_erase.mp he).1]
            rw [hr, mul_one]
        simp_rw [hs]
      simp_rw [hprod] at h0
      rw [h0]
      split_ifs <;> positivity
    · push Not at hm1
      have hgood : (t.1.1 = t.1.2 ∧ t.1.1 = t.2.1 ∧ t.1.1 = t.2.2) ∨
          (t.1.1 = t.1.2 ∧ t.2.1 = t.2.2) ∨ (t.1.1 = t.2.1 ∧ t.1.2 = t.2.2) ∨
          (t.1.1 = t.2.2 ∧ t.1.2 = t.2.1) := by
        rcases t with ⟨⟨w1, w2⟩, ⟨w3, w4⟩⟩
        have hm_w1 : 2 ≤ mOf ((w1, w2), (w3, w4)) w1.1 := by
          have h1 := hm1 w1.1
          have hge1 : 1 ≤ mOf ((w1, w2), (w3, w4)) w1.1 := by simp [mOf]; omega
          omega
        have hdisj : w1 = w2 ∨ w1 = w3 ∨ w1 = w4 := by
          simp only [mOf] at hm_w1
          by_contra hno
          push Not at hno
          have h12 : w1.1 ≠ w2.1 := fun h => hno.1 (Subtype.ext h)
          have h13 : w1.1 ≠ w3.1 := fun h => hno.2.1 (Subtype.ext h)
          have h14 : w1.1 ≠ w4.1 := fun h => hno.2.2 (Subtype.ext h)
          simp [h12, h13, h14] at hm_w1
        rcases hdisj with h12 | h13 | h14
        · by_cases h13 : w1 = w3
          · by_cases h14 : w1 = w4
            · exact Or.inl ⟨h12, h13, h14⟩
            · exfalso
              have hm4 := hm1 w4.1
              have ha : w4.1 ≠ w1.1 := fun h => h14 (Subtype.ext h).symm
              have hb : w4.1 ≠ w2.1 := fun h => h14 (h12 ▸ Subtype.ext h.symm)
              have hc : w4.1 ≠ w3.1 := fun h => h14 (h13 ▸ Subtype.ext h.symm)
              simp [mOf, ha, hb, hc] at hm4
          · by_cases h34 : w3 = w4
            · exact Or.inr (Or.inl ⟨h12, h34⟩)
            · exfalso
              have hm3 := hm1 w3.1
              have ha : w3.1 ≠ w1.1 := fun h => h13 (Subtype.ext h).symm
              have hb : w3.1 ≠ w2.1 := fun h => h13 (h12 ▸ Subtype.ext h.symm)
              have hc : w3.1 ≠ w4.1 := fun h => h34 (Subtype.ext h)
              simp [mOf, ha, hb, hc] at hm3
        · by_cases h12 : w1 = w2
          · by_cases h14 : w1 = w4
            · exact Or.inl ⟨h12, h13, h14⟩
            · exfalso
              have hm4 := hm1 w4.1
              have ha : w4.1 ≠ w1.1 := fun h => h14 (Subtype.ext h).symm
              have hb : w4.1 ≠ w2.1 := fun h => h14 (h12 ▸ Subtype.ext h.symm)
              have hc : w4.1 ≠ w3.1 := fun h => h14 (h13 ▸ Subtype.ext h.symm)
              simp [mOf, ha, hb, hc] at hm4
          · by_cases h24 : w2 = w4
            · exact Or.inr (Or.inr (Or.inl ⟨h13, h24⟩))
            · exfalso
              have hm2 := hm1 w2.1
              have ha : w2.1 ≠ w1.1 := fun h => h12 (Subtype.ext h).symm
              have hb : w2.1 ≠ w3.1 := fun h => h12 (h13 ▸ Subtype.ext h.symm)
              have hc : w2.1 ≠ w4.1 := fun h => h24 (Subtype.ext h)
              simp [mOf, ha, hb, hc] at hm2
        · by_cases h12 : w1 = w2
          · by_cases h13 : w1 = w3
            · exact Or.inl ⟨h12, h13, h14⟩
            · exfalso
              have hm3 := hm1 w3.1
              have ha : w3.1 ≠ w1.1 := fun h => h13 (Subtype.ext h).symm
              have hb : w3.1 ≠ w2.1 := fun h => h13 (h12 ▸ Subtype.ext h.symm)
              have hc : w3.1 ≠ w4.1 := fun h => h13 (h14 ▸ Subtype.ext h.symm)
              simp [mOf, ha, hb, hc] at hm3
          · by_cases h23 : w2 = w3
            · exact Or.inr (Or.inr (Or.inr ⟨h14, h23⟩))
            · exfalso
              have hm2 := hm1 w2.1
              have ha : w2.1 ≠ w1.1 := fun h => h12 (Subtype.ext h).symm
              have hb : w2.1 ≠ w3.1 := fun h => h23 (Subtype.ext h)
              have hc : w2.1 ≠ w4.1 := fun h => h12 (h14 ▸ Subtype.ext h.symm)
              simp [mOf, ha, hb, hc] at hm2
      have hle1 : E_prob n p (tup t) ≤ 1 := by
        calc E_prob n p (tup t) ≤ E_prob n p (fun _ => (1 : ℝ)) := E_prob_mono hp0 hp1 fun b => by
              have h1 := (abs_le.mp (abs_xi_le_one hp0 hp1 (b t.1.1.1))).2
              have h1' := abs_xi_le_one hp0 hp1 (b t.1.1.1)
              have h2' := abs_xi_le_one hp0 hp1 (b t.1.2.1)
              have h3' := abs_xi_le_one hp0 hp1 (b t.2.1.1)
              have h4' := abs_xi_le_one hp0 hp1 (b t.2.2.1)
              have hab : |tup t b| ≤ 1 := by
                dsimp only [tup]
                rw [abs_mul, abs_mul, abs_mul]
                calc |xi p (b t.1.1.1)| * |xi p (b t.1.2.1)| * |xi p (b t.2.1.1)| * |xi p (b t.2.2.1)|
                    ≤ 1 * 1 * 1 * 1 := by gcongr
                  _ = 1 := by ring
              exact (abs_le.mp hab).2
          _ = 1 := E_prob_const n p 1
      rcases hgood with h1 | h2 | h3 | h4
      · rw [← h1.1, ← h1.2.1, ← h1.2.2]; simp; exact hle1
      · simp [h2]; exact hle1
      · simp [h3]; exact hle1
      · simp [h4]; exact hle1
  refine (Finset.sum_le_sum fun t _ => htup_le t).trans ?_
  have hsep : ∀ t : (S × S) × (S × S),
      (if t.1.1 = t.1.2 ∧ t.1.1 = t.2.1 ∧ t.1.1 = t.2.2 then (1 : ℝ)
      else if (t.1.1 = t.1.2 ∧ t.2.1 = t.2.2) ∨ (t.1.1 = t.2.1 ∧ t.1.2 = t.2.2) ∨
        (t.1.1 = t.2.2 ∧ t.1.2 = t.2.1) then 1 else 0) ≤
      (if t.1.1 = t.1.2 ∧ t.2.1 = t.2.2 then 1 else 0) +
      (if t.1.1 = t.2.1 ∧ t.1.2 = t.2.2 then 1 else 0) +
      (if t.1.1 = t.2.2 ∧ t.1.2 = t.2.1 then 1 else 0) := by
    intro t
    by_cases h1 : t.1.1 = t.1.2 ∧ t.2.1 = t.2.2
    · have hnn1 : (0 : ℝ) ≤ if t.1.1 = t.2.1 ∧ t.1.2 = t.2.2 then 1 else 0 := by split_ifs <;> positivity
      have hnn2 : (0 : ℝ) ≤ if t.1.1 = t.2.2 ∧ t.1.2 = t.2.1 then 1 else 0 := by split_ifs <;> positivity
      simp [h1]; split_ifs <;> linarith
    · by_cases h2 : t.1.1 = t.2.1 ∧ t.1.2 = t.2.2
      · have hnn : (0 : ℝ) ≤ if t.1.1 = t.2.2 ∧ t.1.2 = t.2.1 then 1 else 0 := by split_ifs <;> positivity
        simp [h2]; split_ifs <;> linarith
      · by_cases h3 : t.1.1 = t.2.2 ∧ t.1.2 = t.2.1
        · simp [h3]; split_ifs <;> linarith
        · have h0 : ¬ (t.1.1 = t.1.2 ∧ t.1.1 = t.2.1 ∧ t.1.1 = t.2.2) := fun h =>
            h1 ⟨h.1, h.2.1.symm.trans h.2.2⟩
          simp [h0, h1, h2, h3]
  refine (Finset.sum_le_sum fun t _ => hsep t).trans ?_
  simp only [Finset.sum_add_distrib]
  have hc_pair : ∀ (f1 f2 g1 g2 : (S × S) × (S × S) → S)
      (hinj : ∀ t1 t2, f1 t1 = g1 t1 → f2 t1 = g2 t1 → f1 t2 = g1 t2 → f2 t2 = g2 t2 →
        f1 t1 = f1 t2 → f2 t1 = f2 t2 → t1 = t2),
      (∑ t : (S × S) × (S × S), if f1 t = g1 t ∧ f2 t = g2 t then (1 : ℝ) else 0) ≤ (n : ℝ) ^ 2 := by
    intro f1 f2 g1 g2 hinj
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun t : (S × S) × (S × S) =>
        f1 t = g1 t ∧ f2 t = g2 t)).card ≤ n ^ 2 := by
      calc _ ≤ (Finset.univ : Finset (S × S)).card :=
            Finset.card_le_card_of_injOn (fun t => (f1 t, f2 t)) (fun _ _ => Finset.mem_univ _)
              (fun t1 ht1 t2 ht2 h => by
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
                rw [Prod.mk.injEq] at h
                exact hinj t1 t2 ht1.1 ht1.2 ht2.1 ht2.2 h.1 h.2)
        _ = S.card ^ 2 := by simp [sq]
        _ ≤ n ^ 2 := Nat.pow_le_pow_left hScard 2
    exact_mod_cast hcard
  have hc1 := hc_pair (fun t => t.1.1) (fun t => t.2.1) (fun t => t.1.2) (fun t => t.2.2)
    (fun t1 t2 h1 h2 h3 h4 ha hb => by
      rcases t1 with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩; rcases t2 with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
      dsimp at h1 h2 h3 h4 ha hb; subst ha hb h1 h2 h3 h4; rfl)
  have hc2 := hc_pair (fun t => t.1.1) (fun t => t.1.2) (fun t => t.2.1) (fun t => t.2.2)
    (fun t1 t2 h1 h2 h3 h4 ha hb => by
      rcases t1 with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩; rcases t2 with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
      dsimp at h1 h2 h3 h4 ha hb; subst ha hb h1 h2 h3 h4; rfl)
  have hc3 := hc_pair (fun t => t.1.1) (fun t => t.1.2) (fun t => t.2.2) (fun t => t.2.1)
    (fun t1 t2 h1 h2 h3 h4 ha hb => by
      rcases t1 with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩; rcases t2 with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
      dsimp at h1 h2 h3 h4 ha hb; subst ha hb h1 h2 h3 h4; rfl)
  linarith [sq_nonneg (n : ℝ)]

private lemma E_prob_S2_bounds {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    E_prob n p (fun b => (∑ i : Fin n, deltaDeg p b i ^ 2) ^ 2) ≤ 4 * (n : ℝ) ^ 4 ∧
    E_prob n p (fun b => ∑ i : Fin n, deltaDeg p b i ^ 2) ≤ (n : ℝ) ^ 2 := by
  have hsq : E_prob n p (fun b => (∑ i : Fin n, deltaDeg p b i ^ 2) ^ 2) ≤ 4 * (n : ℝ) ^ 4 := by
    have hcs : ∀ b, (∑ i : Fin n, deltaDeg p b i ^ 2) ^ 2 ≤
        (n : ℝ) * ∑ i : Fin n, deltaDeg p b i ^ 4 := fun b => by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ => (1 : ℝ)) (fun i => deltaDeg p b i ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h
      have h4 : ∀ i : Fin n, (deltaDeg p b i ^ 2) ^ 2 = deltaDeg p b i ^ 4 := fun i => by ring
      simpa [h4] using h
    calc E_prob n p (fun b => (∑ i : Fin n, deltaDeg p b i ^ 2) ^ 2)
        ≤ E_prob n p (fun b => (n : ℝ) * ∑ i : Fin n, deltaDeg p b i ^ 4) :=
          E_prob_mono hp0 hp1 hcs
      _ = (n : ℝ) * ∑ i : Fin n, E_prob n p (fun b => deltaDeg p b i ^ 4) := by
          rw [E_prob_smul, E_prob_sum]
      _ ≤ (n : ℝ) * ∑ _i : Fin n, 4 * (n : ℝ) ^ 2 := by
          gcongr
          exact E_prob_delta_four hp0 hp1 _
      _ = 4 * (n : ℝ) ^ 4 := by simp; ring
  have hl2 : E_prob n p (fun b => ∑ i : Fin n, deltaDeg p b i ^ 2) ≤ (n : ℝ) ^ 2 := by
    rw [E_prob_sum]
    have hi : ∀ i : Fin n, E_prob n p (fun b => deltaDeg p b i ^ 2) ≤ (n : ℝ) := fun i => by
      let Si := Finset.univ.filter (fun e : Pairs n => e.1.1 = i ∨ e.1.2 = i)
      have hSicard : Si.card ≤ n := by rw [card_incident_pairs i]; exact Nat.sub_le n 1
      have h2 : ∀ (b : Pairs n → Bool), deltaDeg p b i ^ 2 =
          ∑ e1 ∈ Si, ∑ e2 ∈ Si, xi p (b e1) * xi p (b e2) := fun b => by
        have hdel : deltaDeg p b i = ∑ e ∈ Si, xi p (b e) := by
          unfold deltaDeg; rw [← Finset.sum_filter]
        rw [hdel, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e1 _ => ?_
        rw [Finset.mul_sum]
      simp_rw [h2, E_prob_sum]
      calc ∑ e1 ∈ Si, ∑ e2 ∈ Si, E_prob n p (fun b => xi p (b e1) * xi p (b e2))
          ≤ ∑ e1 ∈ Si, ∑ e2 ∈ Si, (if e1 = e2 then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun e1 _ => Finset.sum_le_sum fun e2 _ =>
              E_prob_xi_mul_le hp0 hp1 e1 e2
        _ = (Si.card : ℝ) := by simp
        _ ≤ (n : ℝ) := by exact_mod_cast hSicard
    calc ∑ i : Fin n, E_prob n p (fun b => deltaDeg p b i ^ 2)
        ≤ ∑ _i : Fin n, (n : ℝ) := Finset.sum_le_sum fun i _ => hi i
      _ = (n : ℝ) ^ 2 := by simp [sq]
  exact ⟨hsq, hl2⟩

private lemma E_prob_E2'_sq {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let E2' := fun b : Pairs n → Bool =>
      ∑ i : Fin n, ∑ j : Fin n,
        if h : i ≠ j then xi p (b (mkPair i j h)) * deltaDeg p b i * deltaDeg p b j else 0
    E_prob n p (fun b => (E2' b) ^ 2) ≤ 4 ^ 8 * (n : ℝ) ^ 4 := by
  intro E2'
  let Tup4 := {t : (Fin n × Fin n) × (Fin n × Fin n) //
    t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2.1 ∧ t.1.2 ≠ t.2.2}
  have hE2'_eq : ∀ b, E2' b = ∑ t : Tup4,
      xi p (b (mkPair t.1.1.1 t.1.1.2 t.2.1)) *
      xi p (b (mkPair t.1.1.1 t.1.2.1 t.2.2.1)) *
      xi p (b (mkPair t.1.1.2 t.1.2.2 t.2.2.2)) := fun b => by
    dsimp only [E2']
    have hinner : ∀ i j : Fin n, ∀ h : i ≠ j,
        xi p (b (mkPair i j h)) * deltaDeg p b i * deltaDeg p b j =
        ∑ k : Fin n, ∑ l : Fin n,
          if hk : i ≠ k then if hl : j ≠ l then
            xi p (b (mkPair i j h)) * xi p (b (mkPair i k hk)) * xi p (b (mkPair j l hl))
          else 0 else 0 := by
      intro i j h
      rw [deltaDeg_eq_sum_ne, deltaDeg_eq_sum_ne]
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hk : i ≠ k <;> by_cases hl : j ≠ l <;> simp [hk, hl]
    have hsum1 : (∑ i : Fin n, ∑ j : Fin n,
          if h : i ≠ j then xi p (b (mkPair i j h)) * deltaDeg p b i * deltaDeg p b j else 0) =
        ∑ x : (Fin n × Fin n) × (Fin n × Fin n),
          if h : x.1.1 ≠ x.1.2 ∧ x.1.1 ≠ x.2.1 ∧ x.1.2 ≠ x.2.2 then
            xi p (b (mkPair x.1.1 x.1.2 h.1)) *
            xi p (b (mkPair x.1.1 x.2.1 h.2.1)) *
            xi p (b (mkPair x.1.2 x.2.2 h.2.2)) else 0 := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i ≠ j
      · rw [dif_pos hij, hinner i j hij]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        by_cases hk : i ≠ k <;> by_cases hl : j ≠ l <;> simp [hij, hk, hl]
      · rw [dif_neg hij]
        symm
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
        simp [hij]
    have hfilt : (∑ x : (Fin n × Fin n) × (Fin n × Fin n),
          if h : x.1.1 ≠ x.1.2 ∧ x.1.1 ≠ x.2.1 ∧ x.1.2 ≠ x.2.2 then
            xi p (b (mkPair x.1.1 x.1.2 h.1)) *
            xi p (b (mkPair x.1.1 x.2.1 h.2.1)) *
            xi p (b (mkPair x.1.2 x.2.2 h.2.2)) else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : (Fin n × Fin n) × (Fin n × Fin n) =>
            x.1.1 ≠ x.1.2 ∧ x.1.1 ≠ x.2.1 ∧ x.1.2 ≠ x.2.2),
          if h : x.1.1 ≠ x.1.2 ∧ x.1.1 ≠ x.2.1 ∧ x.1.2 ≠ x.2.2 then
            xi p (b (mkPair x.1.1 x.1.2 h.1)) *
            xi p (b (mkPair x.1.1 x.2.1 h.2.1)) *
            xi p (b (mkPair x.1.2 x.2.2 h.2.2)) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : x.1.1 ≠ x.1.2 ∧ x.1.1 ≠ x.2.1 ∧ x.1.2 ≠ x.2.2 <;> simp [h]
    rw [hsum1, hfilt, ← Finset.sum_coe_sort (Finset.univ.filter
      (fun x : (Fin n × Fin n) × (Fin n × Fin n) => x.1.1 ≠ x.1.2 ∧ x.1.1 ≠ x.2.1 ∧ x.1.2 ≠ x.2.2))]
    symm
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun x => by simp)).symm _ _ fun t => ?_
    simp [t.2.1, t.2.2.1, t.2.2.2]
  have hsq : ∀ b, (E2' b) ^ 2 = ∑ q : Tup4 × Tup4,
      (xi p (b (mkPair q.1.1.1.1 q.1.1.1.2 q.1.2.1)) *
       xi p (b (mkPair q.1.1.1.1 q.1.1.2.1 q.1.2.2.1)) *
       xi p (b (mkPair q.1.1.1.2 q.1.1.2.2 q.1.2.2.2))) *
      (xi p (b (mkPair q.2.1.1.1 q.2.1.1.2 q.2.2.1)) *
       xi p (b (mkPair q.2.1.1.1 q.2.1.2.1 q.2.2.2.1)) *
       xi p (b (mkPair q.2.1.1.2 q.2.1.2.2 q.2.2.2.2))) := fun b => by
    rw [hE2'_eq b, sq, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hsq, E_prob_sum]
  let pairMult (q : Tup4 × Tup4) (e : Pairs n) : ℕ :=
    (if e = mkPair q.1.1.1.1 q.1.1.1.2 q.1.2.1 then 1 else 0) +
    (if e = mkPair q.1.1.1.1 q.1.1.2.1 q.1.2.2.1 then 1 else 0) +
    (if e = mkPair q.1.1.1.2 q.1.1.2.2 q.1.2.2.2 then 1 else 0) +
    (if e = mkPair q.2.1.1.1 q.2.1.1.2 q.2.2.1 then 1 else 0) +
    (if e = mkPair q.2.1.1.1 q.2.1.2.1 q.2.2.2.1 then 1 else 0) +
    (if e = mkPair q.2.1.1.2 q.2.1.2.2 q.2.2.2.2 then 1 else 0)
  let verts (q : Tup4 × Tup4) : Finset (Fin n) :=
    {q.1.1.1.1, q.1.1.1.2, q.1.1.2.1, q.1.1.2.2, q.2.1.1.1, q.2.1.1.2, q.2.1.2.1, q.2.1.2.2}
  have hterm_le : ∀ q : Tup4 × Tup4,
      E_prob n p (fun b =>
        (xi p (b (mkPair q.1.1.1.1 q.1.1.1.2 q.1.2.1)) *
         xi p (b (mkPair q.1.1.1.1 q.1.1.2.1 q.1.2.2.1)) *
         xi p (b (mkPair q.1.1.1.2 q.1.1.2.2 q.1.2.2.2))) *
        (xi p (b (mkPair q.2.1.1.1 q.2.1.1.2 q.2.2.1)) *
         xi p (b (mkPair q.2.1.1.1 q.2.1.2.1 q.2.2.2.1)) *
         xi p (b (mkPair q.2.1.1.2 q.2.1.2.2 q.2.2.2.2)))) ≤
      if (verts q).card ≤ 4 then 1 else 0 := by
    intro q
    by_cases hm1 : ∃ e, pairMult q e = 1
    · have h0 := E_prob_xi_prod p (pairMult q) hm1
      have hprod : ∀ (b : Pairs n → Bool), (∏ e : Pairs n, xi p (b e) ^ pairMult q e) =
          (xi p (b (mkPair q.1.1.1.1 q.1.1.1.2 q.1.2.1)) *
           xi p (b (mkPair q.1.1.1.1 q.1.1.2.1 q.1.2.2.1)) *
           xi p (b (mkPair q.1.1.1.2 q.1.1.2.2 q.1.2.2.2))) *
          (xi p (b (mkPair q.2.1.1.1 q.2.1.1.2 q.2.2.1)) *
           xi p (b (mkPair q.2.1.1.1 q.2.1.2.1 q.2.2.2.1)) *
           xi p (b (mkPair q.2.1.1.2 q.2.1.2.2 q.2.2.2.2))) := fun b => by
        simp only [pairMult, pow_add, Finset.prod_mul_distrib]
        have hs : ∀ v : Pairs n, (∏ e : Pairs n, xi p (b e) ^ (if e = v then 1 else 0)) = xi p (b v) :=
          fun v => by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
            simp only [↓reduceIte, pow_one]
            have hr : ∏ e ∈ Finset.univ.erase v, xi p (b e) ^ (if e = v then 1 else 0) = 1 :=
              Finset.prod_eq_one fun e he => by simp [(Finset.mem_erase.mp he).1]
            rw [hr, mul_one]
        simp_rw [hs]; ring
      simp_rw [hprod] at h0
      rw [h0]
      split_ifs <;> positivity
    · push Not at hm1
      have hcard4 : (verts q).card ≤ 4 := by
        let e1 := mkPair q.1.1.1.1 q.1.1.1.2 q.1.2.1
        let e2 := mkPair q.1.1.1.1 q.1.1.2.1 q.1.2.2.1
        let e3 := mkPair q.1.1.1.2 q.1.1.2.2 q.1.2.2.2
        let e4 := mkPair q.2.1.1.1 q.2.1.1.2 q.2.2.1
        let e5 := mkPair q.2.1.1.1 q.2.1.2.1 q.2.2.2.1
        let e6 := mkPair q.2.1.1.2 q.2.1.2.2 q.2.2.2.2
        let S1 : Finset (Pairs n) := {e1, e2, e3}
        let S2 : Finset (Pairs n) := {e4, e5, e6}
        let S : Finset (Pairs n) := S1 ∪ S2
        let ep (e : Pairs n) : Finset (Fin n) := {e.1.1, e.1.2}
        have hverts_eq : verts q = S.biUnion ep := by
          ext v
          simp only [verts, S, S1, S2, Finset.mem_biUnion, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, ep]
          have hmem : ∀ a b (h : a ≠ b), v = a ∨ v = b ↔
              v = (mkPair a b h).1.1 ∨ v = (mkPair a b h).1.2 := by
            intro a b h
            rcases lt_trichotomy a b with hlt | rfl | hgt
            · simp [mkPair, hlt]
            · exact absurd rfl h
            · have hn : ¬ (a < b) := not_lt.mpr hgt.le
              simp [mkPair, hn, or_comm]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
            · exact ⟨e1, Or.inl (Or.inl rfl), (hmem _ _ _).mp (Or.inl rfl)⟩
            · exact ⟨e1, Or.inl (Or.inl rfl), (hmem _ _ _).mp (Or.inr rfl)⟩
            · exact ⟨e2, Or.inl (Or.inr (Or.inl rfl)), (hmem _ _ _).mp (Or.inr rfl)⟩
            · exact ⟨e3, Or.inl (Or.inr (Or.inr rfl)), (hmem _ _ _).mp (Or.inr rfl)⟩
            · exact ⟨e4, Or.inr (Or.inl rfl), (hmem _ _ _).mp (Or.inl rfl)⟩
            · exact ⟨e4, Or.inr (Or.inl rfl), (hmem _ _ _).mp (Or.inr rfl)⟩
            · exact ⟨e5, Or.inr (Or.inr (Or.inl rfl)), (hmem _ _ _).mp (Or.inr rfl)⟩
            · exact ⟨e6, Or.inr (Or.inr (Or.inr rfl)), (hmem _ _ _).mp (Or.inr rfl)⟩
          · rintro ⟨e, he, hv⟩
            rcases he with (rfl | rfl | rfl) | (rfl | rfl | rfl)
            · rcases (hmem _ _ _).mpr hv with rfl | rfl <;> simp
            · rcases (hmem _ _ _).mpr hv with rfl | rfl <;> simp
            · rcases (hmem _ _ _).mpr hv with rfl | rfl <;> simp
            · rcases (hmem _ _ _).mpr hv with rfl | rfl <;> simp
            · rcases (hmem _ _ _).mpr hv with rfl | rfl <;> simp
            · rcases (hmem _ _ _).mpr hv with rfl | rfl <;> simp
        have hsum_mult : ∑ e ∈ S, pairMult q e = 6 := by
          have h1 : ∀ x ∈ ({e1, e2, e3, e4, e5, e6} : Finset (Pairs n)), x ∈ S := by
            intro x hx; simp [S, S1, S2] at hx ⊢; tauto
          have hmult_sum : ∀ v : Pairs n, v ∈ S →
              ∑ e ∈ S, (if e = v then (1 : ℕ) else 0) = 1 := fun v hv => by simp [hv]
          have hsplit : ∑ e ∈ S, pairMult q e =
              (∑ e ∈ S, if e = e1 then 1 else 0) + (∑ e ∈ S, if e = e2 then 1 else 0) +
              (∑ e ∈ S, if e = e3 then 1 else 0) + (∑ e ∈ S, if e = e4 then 1 else 0) +
              (∑ e ∈ S, if e = e5 then 1 else 0) + (∑ e ∈ S, if e = e6 then 1 else 0) := by
            simp only [pairMult, Finset.sum_add_distrib]
            rfl
          rw [hsplit]
          rw [hmult_sum e1 (by simp [S, S1]), hmult_sum e2 (by simp [S, S1]),
            hmult_sum e3 (by simp [S, S1]), hmult_sum e4 (by simp [S, S2]),
            hmult_sum e5 (by simp [S, S2]), hmult_sum e6 (by simp [S, S2])]
        have hmult_ge2 : ∀ e ∈ S, 2 ≤ pairMult q e := fun e he => by
          have hm := hm1 e
          have hge1 : 1 ≤ pairMult q e := by
            simp only [S, S1, S2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
              simp [pairMult, e1, e2, e3, e4, e5, e6] <;> omega
          omega
        have hS_le3 : S.card ≤ 3 := by
          have h2 : 2 * S.card ≤ ∑ e ∈ S, pairMult q e := by
            calc 2 * S.card = ∑ _e ∈ S, 2 := by simp [mul_comm]
              _ ≤ ∑ e ∈ S, pairMult q e := Finset.sum_le_sum hmult_ge2
          omega
        by_contra hbig
        push Not at hbig
        have hS_eq3 : S.card = 3 := by
          have hcard_le : (verts q).card ≤ 2 * S.card := by
            rw [hverts_eq]
            calc (S.biUnion ep).card ≤ ∑ e ∈ S, (ep e).card := Finset.card_biUnion_le
              _ ≤ ∑ _e ∈ S, 2 := Finset.sum_le_sum fun e _ => Finset.card_le_two
              _ = 2 * S.card := by simp [mul_comm]
          omega
        have hex_disj : ∃ x ∈ S, Disjoint (ep x) ((S.erase x).biUnion ep) := by
          by_contra hno
          push Not at hno
          rcases Finset.card_eq_three.mp hS_eq3 with ⟨a, b, c, hab, hac, hbc, hS_abc⟩
          rw [hS_abc] at hno hverts_eq
          have hab_nd : ¬ Disjoint (ep a) (ep b) ∨ ¬ Disjoint (ep a) (ep c) := by
            have := hno a (by simp)
            rw [Finset.erase_insert (by simp [hab, hac]), Finset.biUnion_insert,
              Finset.singleton_biUnion, Finset.disjoint_union_right] at this
            exact not_and_or.mp this
          have hc_nd : ¬ Disjoint (ep c) (ep a ∪ ep b) := by
            have := hno c (by simp)
            have her : ({a, b, c} : Finset (Pairs n)).erase c = {a, b} := by
              ext x
              simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hx, rfl | rfl | rfl⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd rfl hx
              · rintro (rfl | rfl)
                · exact ⟨hac, Or.inl rfl⟩
                · exact ⟨hbc, Or.inr (Or.inl rfl)⟩
            rw [her, Finset.biUnion_insert, Finset.singleton_biUnion] at this
            exact this
          have h_nd_card : ∀ A B : Finset (Fin n), ¬ Disjoint A B → (A ∪ B).card ≤ A.card + B.card - 1 := by
            intro A B hnd
            rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨v, hvA, hvB⟩ := hnd
            have h1 : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvA, hvB⟩⟩
            have hu := Finset.card_union_add_card_inter A B
            omega
          have ha2 : (ep a).card ≤ 2 := Finset.card_le_two
          have hb2 : (ep b).card ≤ 2 := Finset.card_le_two
          have hc2 : (ep c).card ≤ 2 := Finset.card_le_two
          have hunion_le : (ep a ∪ ep b ∪ ep c).card ≤ 4 := by
            rcases hab_nd with h_ab | h_ac
            · have h1 : (ep a ∪ ep b).card ≤ 3 := by
                have := h_nd_card (ep a) (ep b) h_ab; omega
              have h2 := h_nd_card (ep a ∪ ep b) (ep c) (fun h => hc_nd h.symm)
              omega
            · have h1 : (ep a ∪ ep c).card ≤ 3 := by
                have := h_nd_card (ep a) (ep c) h_ac; omega
              have hbc_nd : ¬ Disjoint (ep b) (ep a ∪ ep c) := by
                have := hno b (by simp)
                have her : ({a, b, c} : Finset (Pairs n)).erase b = {a, c} := by
                  ext x
                  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨hx, rfl | rfl | rfl⟩
                    · exact Or.inl rfl
                    · exact absurd rfl hx
                    · exact Or.inr rfl
                  · rintro (rfl | rfl)
                    · exact ⟨hab, Or.inl rfl⟩
                    · exact ⟨hbc.symm, Or.inr (Or.inr rfl)⟩
                rw [her, Finset.biUnion_insert, Finset.singleton_biUnion] at this
                exact this
              have h2 := h_nd_card (ep a ∪ ep c) (ep b) (fun h => hbc_nd h.symm)
              have heq : ep a ∪ ep b ∪ ep c = ep a ∪ ep c ∪ ep b := by ac_rfl
              rw [heq]; omega
          have hsub : verts q = ep a ∪ ep b ∪ ep c := by
            rw [hverts_eq, Finset.biUnion_insert, Finset.biUnion_insert,
              Finset.singleton_biUnion, ← Finset.union_assoc]
          rw [hsub] at hbig
          omega
        obtain ⟨x, hxS, hx_disj⟩ := hex_disj
        have hep_mem : ∀ a b (hab : a ≠ b),
            a ∈ ep (mkPair a b hab) ∧ b ∈ ep (mkPair a b hab) := fun a b hab => by
          rcases (mkPair_endpoints (mkPair a b hab)).mp rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            simp [ep, h1, h2]
        have hconn1 : x ∈ S1 → S1 = {x} := by
          intro hx1
          have hdisj1 : ∀ y ∈ S1, y ≠ x → Disjoint (ep y) (ep x) := fun y hy hyx => by
            rw [Finset.disjoint_left] at hx_disj ⊢
            intro v hvy hvx
            exact hx_disj hvx (Finset.mem_biUnion.mpr
              ⟨y, Finset.mem_erase.mpr ⟨hyx, Finset.mem_union_left S2 hy⟩, hvy⟩)
          have h12 : ¬ Disjoint (ep e1) (ep e2) := Finset.not_disjoint_iff.mpr
            ⟨q.1.1.1.1, (hep_mem _ _ _).1, (hep_mem _ _ _).1⟩
          have h13 : ¬ Disjoint (ep e1) (ep e3) := Finset.not_disjoint_iff.mpr
            ⟨q.1.1.1.2, (hep_mem _ _ _).2, (hep_mem _ _ _).1⟩
          have he1 : e1 = x := by
            by_contra hne
            rcases (by simpa [S1] using hx1 : x = e1 ∨ x = e2 ∨ x = e3) with rfl | rfl | rfl
            · exact hne rfl
            · exact h12 (hdisj1 e1 (by simp [S1]) hne)
            · exact h13 (hdisj1 e1 (by simp [S1]) hne)
          have he2 : e2 = x := by
            by_contra hne
            exact h12 (he1 ▸ (hdisj1 e2 (by simp [S1]) hne).symm)
          have he3 : e3 = x := by
            by_contra hne
            exact h13 (he1 ▸ (hdisj1 e3 (by simp [S1]) hne).symm)
          ext y; simp [S1, he1, he2, he3]
        have hconn2 : x ∈ S2 → S2 = {x} := by
          intro hx2
          have hdisj2 : ∀ y ∈ S2, y ≠ x → Disjoint (ep y) (ep x) := fun y hy hyx => by
            rw [Finset.disjoint_left] at hx_disj ⊢
            intro v hvy hvx
            exact hx_disj hvx (Finset.mem_biUnion.mpr
              ⟨y, Finset.mem_erase.mpr ⟨hyx, Finset.mem_union_right S1 hy⟩, hvy⟩)
          have h45 : ¬ Disjoint (ep e4) (ep e5) := Finset.not_disjoint_iff.mpr
            ⟨q.2.1.1.1, (hep_mem _ _ _).1, (hep_mem _ _ _).1⟩
          have h46 : ¬ Disjoint (ep e4) (ep e6) := Finset.not_disjoint_iff.mpr
            ⟨q.2.1.1.2, (hep_mem _ _ _).2, (hep_mem _ _ _).1⟩
          have he4 : e4 = x := by
            by_contra hne
            rcases (by simpa [S2] using hx2 : x = e4 ∨ x = e5 ∨ x = e6) with rfl | rfl | rfl
            · exact hne rfl
            · exact h45 (hdisj2 e4 (by simp [S2]) hne)
            · exact h46 (hdisj2 e4 (by simp [S2]) hne)
          have he5 : e5 = x := by
            by_contra hne
            exact h45 (he4 ▸ (hdisj2 e5 (by simp [S2]) hne).symm)
          have he6 : e6 = x := by
            by_contra hne
            exact h46 (he4 ▸ (hdisj2 e6 (by simp [S2]) hne).symm)
          ext y; simp [S2, he4, he5, he6]
        rcases Finset.mem_union.mp hxS with hx1 | hx2
        · have hS1_eq := hconn1 hx1
          by_cases hx2 : x ∈ S2
          · have hS2_eq := hconn2 hx2
            have hS_eq : S = {x} := by rw [← Finset.union_self {x}]; exact congrArg₂ (· ∪ ·) hS1_eq hS2_eq
            rw [hS_eq, Finset.card_singleton] at hS_eq3; omega
          · have hS2_sub : S.erase x ⊆ S2 := fun y hy => by
              rcases Finset.mem_union.mp (Finset.mem_erase.mp hy).2 with h1 | h2
              · exfalso; rw [hS1_eq, Finset.mem_singleton] at h1; exact (Finset.mem_erase.mp hy).1 h1
              · exact h2
            have h2_card : (S.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxS, hS_eq3]
            have hsum_er : ∑ e ∈ S.erase x, pairMult q e ≤ 3 := by
              have hle : ∀ e ∈ S.erase x, pairMult q e ≤
                  (if e = e4 then 1 else 0) + (if e = e5 then 1 else 0) + (if e = e6 then 1 else 0) := by
                intro e he
                have he_ne : e ≠ x := (Finset.mem_erase.mp he).1
                have hn1 : e ≠ mkPair q.1.1.1.1 q.1.1.1.2 q.1.2.1 :=
                  fun h => he_ne (Finset.mem_singleton.mp (hS1_eq ▸ h ▸ (by simp [S1] : e1 ∈ S1)))
                have hn2 : e ≠ mkPair q.1.1.1.1 q.1.1.2.1 q.1.2.2.1 :=
                  fun h => he_ne (Finset.mem_singleton.mp (hS1_eq ▸ h ▸ (by simp [S1] : e2 ∈ S1)))
                have hn3 : e ≠ mkPair q.1.1.1.2 q.1.1.2.2 q.1.2.2.2 :=
                  fun h => he_ne (Finset.mem_singleton.mp (hS1_eq ▸ h ▸ (by simp [S1] : e3 ∈ S1)))
                simp only [pairMult, hn1, hn2, hn3, ↓reduceIte, zero_add]
                dsimp only [e4, e5, e6]; omega
              refine (Finset.sum_le_sum hle).trans ?_
              simp only [Finset.sum_add_distrib]
              have h1 : ∀ v, (∑ e ∈ S.erase x, if e = v then 1 else 0) ≤ 1 := fun v => by
                by_cases hv : v ∈ S.erase x <;> simp [hv]
              linarith [h1 e4, h1 e5, h1 e6]
            have hge4 : 4 ≤ ∑ e ∈ S.erase x, pairMult q e := by
              have := Finset.sum_le_sum (s := S.erase x) (fun e he => hmult_ge2 e (Finset.mem_erase.mp he).2)
              rw [Finset.sum_const, smul_eq_mul, h2_card] at this; exact this
            omega
        · have hS2_eq := hconn2 hx2
          by_cases hx1 : x ∈ S1
          · have hS1_eq := hconn1 hx1
            have hS_eq : S = {x} := by rw [← Finset.union_self {x}]; exact congrArg₂ (· ∪ ·) hS1_eq hS2_eq
            rw [hS_eq, Finset.card_singleton] at hS_eq3; omega
          · have h2_card : (S.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxS, hS_eq3]
            have hsum_er : ∑ e ∈ S.erase x, pairMult q e ≤ 3 := by
              have hle : ∀ e ∈ S.erase x, pairMult q e ≤
                  (if e = e1 then 1 else 0) + (if e = e2 then 1 else 0) + (if e = e3 then 1 else 0) := by
                intro e he
                have he_ne : e ≠ x := (Finset.mem_erase.mp he).1
                have hn4 : e ≠ mkPair q.2.1.1.1 q.2.1.1.2 q.2.2.1 :=
                  fun h => he_ne (Finset.mem_singleton.mp (hS2_eq ▸ h ▸ (by simp [S2] : e4 ∈ S2)))
                have hn5 : e ≠ mkPair q.2.1.1.1 q.2.1.2.1 q.2.2.2.1 :=
                  fun h => he_ne (Finset.mem_singleton.mp (hS2_eq ▸ h ▸ (by simp [S2] : e5 ∈ S2)))
                have hn6 : e ≠ mkPair q.2.1.1.2 q.2.1.2.2 q.2.2.2.2 :=
                  fun h => he_ne (Finset.mem_singleton.mp (hS2_eq ▸ h ▸ (by simp [S2] : e6 ∈ S2)))
                simp only [pairMult, hn4, hn5, hn6, ↓reduceIte, add_zero]
                dsimp only [e1, e2, e3]; omega
              refine (Finset.sum_le_sum hle).trans ?_
              simp only [Finset.sum_add_distrib]
              have h1 : ∀ v, (∑ e ∈ S.erase x, if e = v then 1 else 0) ≤ 1 := fun v => by
                by_cases hv : v ∈ S.erase x <;> simp [hv]
              linarith [h1 e1, h1 e2, h1 e3]
            have hge4 : 4 ≤ ∑ e ∈ S.erase x, pairMult q e := by
              have := Finset.sum_le_sum (s := S.erase x) (fun e he => hmult_ge2 e (Finset.mem_erase.mp he).2)
              rw [Finset.sum_const, smul_eq_mul, h2_card] at this; exact this
            omega
      simp only [hcard4, ↓reduceIte]
      refine (E_prob_mono hp0 hp1 fun b => ?_).trans_eq (E_prob_const n p 1)
      have hab : |(xi p (b (mkPair q.1.1.1.1 q.1.1.1.2 q.1.2.1)) *
          xi p (b (mkPair q.1.1.1.1 q.1.1.2.1 q.1.2.2.1)) *
          xi p (b (mkPair q.1.1.1.2 q.1.1.2.2 q.1.2.2.2))) *
          (xi p (b (mkPair q.2.1.1.1 q.2.1.1.2 q.2.2.1)) *
          xi p (b (mkPair q.2.1.1.1 q.2.1.2.1 q.2.2.2.1)) *
          xi p (b (mkPair q.2.1.1.2 q.2.1.2.2 q.2.2.2.2)))| ≤ 1 := by
        simp only [abs_mul]
        have ha1 := abs_xi_le_one hp0 hp1 (b (mkPair q.1.1.1.1 q.1.1.1.2 q.1.2.1))
        have ha2 := abs_xi_le_one hp0 hp1 (b (mkPair q.1.1.1.1 q.1.1.2.1 q.1.2.2.1))
        have ha3 := abs_xi_le_one hp0 hp1 (b (mkPair q.1.1.1.2 q.1.1.2.2 q.1.2.2.2))
        have ha4 := abs_xi_le_one hp0 hp1 (b (mkPair q.2.1.1.1 q.2.1.1.2 q.2.2.1))
        have ha5 := abs_xi_le_one hp0 hp1 (b (mkPair q.2.1.1.1 q.2.1.2.1 q.2.2.2.1))
        have ha6 := abs_xi_le_one hp0 hp1 (b (mkPair q.2.1.1.2 q.2.1.2.2 q.2.2.2.2))
        have hmul1 : |xi p (b (mkPair q.1.1.1.1 q.1.1.1.2 q.1.2.1))| *
            |xi p (b (mkPair q.1.1.1.1 q.1.1.2.1 q.1.2.2.1))| *
            |xi p (b (mkPair q.1.1.1.2 q.1.1.2.2 q.1.2.2.2))| ≤ 1 := by
          have h12 : |xi p (b (mkPair q.1.1.1.1 q.1.1.1.2 q.1.2.1))| *
              |xi p (b (mkPair q.1.1.1.1 q.1.1.2.1 q.1.2.2.1))| ≤ 1 :=
            mul_le_one₀ ha1 (abs_nonneg _) ha2
          exact mul_le_one₀ h12 (abs_nonneg _) ha3
        have hmul2 : |xi p (b (mkPair q.2.1.1.1 q.2.1.1.2 q.2.2.1))| *
            |xi p (b (mkPair q.2.1.1.1 q.2.1.2.1 q.2.2.2.1))| *
            |xi p (b (mkPair q.2.1.1.2 q.2.1.2.2 q.2.2.2.2))| ≤ 1 := by
          have h45 : |xi p (b (mkPair q.2.1.1.1 q.2.1.1.2 q.2.2.1))| *
              |xi p (b (mkPair q.2.1.1.1 q.2.1.2.1 q.2.2.2.1))| ≤ 1 :=
            mul_le_one₀ ha4 (abs_nonneg _) ha5
          exact mul_le_one₀ h45 (abs_nonneg _) ha6
        exact mul_le_one₀ hmul1 (by positivity) hmul2
      exact (abs_le.mp hab).2
  refine (Finset.sum_le_sum fun q _ => hterm_le q).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  let toFin8 : Tup4 × Tup4 → (Fin 8 → Fin n) := fun q r =>
    match r with
    | 0 => q.1.1.1.1 | 1 => q.1.1.1.2 | 2 => q.1.1.2.1 | 3 => q.1.1.2.2
    | 4 => q.2.1.1.1 | 5 => q.2.1.1.2 | 6 => q.2.1.2.1 | 7 => q.2.1.2.2
  have hinj8 : Function.Injective toFin8 := by
    rintro ⟨⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ha⟩, ⟨⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩, ha'⟩⟩
           ⟨⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, hb⟩, ⟨⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩, hb'⟩⟩ h
    have e0 := congrFun h 0; have e1 := congrFun h 1; have e2 := congrFun h 2; have e3 := congrFun h 3
    have e4 := congrFun h 4; have e5 := congrFun h 5; have e6 := congrFun h 6; have e7 := congrFun h 7
    dsimp [toFin8] at e0 e1 e2 e3 e4 e5 e6 e7
    subst e0 e1 e2 e3 e4 e5 e6 e7; rfl
  let Good8 : Finset (Fin 8 → Fin n) :=
    Finset.univ.filter (fun f => (Finset.univ.image f).card ≤ 4)
  have himg_sub : (Finset.univ.filter (fun q : Tup4 × Tup4 => (verts q).card ≤ 4)).image toFin8 ⊆
      Good8 := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Good8, Finset.mem_filter, Finset.mem_univ, true_and]
    have himg : Finset.univ.image (toFin8 q) = verts q := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, verts, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨r, rfl⟩; fin_cases r <;> simp [toFin8]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
    rwa [himg]
  have hGood_sub : Good8 ⊆
      (Finset.univ : Finset ((Fin 4 → Fin n) × (Fin 8 → Fin 4))).image (fun gh => gh.1 ∘ gh.2) := by
    intro f hf
    simp only [Good8, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let L := (Finset.univ.image f).toList
    have hLlen : L.length ≤ 4 := by rwa [Finset.length_toList]
    have hmemL : ∀ x : Fin 8, f x ∈ L := fun x =>
      Finset.mem_toList.mpr (Finset.mem_image_of_mem f (Finset.mem_univ x))
    let g : Fin 4 → Fin n := fun r => if hr : r.1 < L.length then L[r.1] else f 0
    let h : Fin 8 → Fin 4 := fun x =>
      ⟨L.idxOf (f x), lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr (hmemL x)) hLlen⟩
    refine Finset.mem_image.mpr ⟨(g, h), Finset.mem_univ _, ?_⟩
    ext x
    simp only [Function.comp_apply, g, h]
    have hlt : L.idxOf (f x) < L.length := List.idxOf_lt_length_iff.mpr (hmemL x)
    simp [hlt, List.getElem_idxOf]
  have hcard_le : (Finset.univ.filter (fun q : Tup4 × Tup4 => (verts q).card ≤ 4)).card ≤
      4 ^ 8 * n ^ 4 := by
    calc _ = ((Finset.univ.filter (fun q : Tup4 × Tup4 => (verts q).card ≤ 4)).image toFin8).card :=
          (Finset.card_image_of_injective _ hinj8).symm
      _ ≤ Good8.card := Finset.card_le_card himg_sub
      _ ≤ ((Finset.univ : Finset ((Fin 4 → Fin n) × (Fin 8 → Fin 4))).image
            (fun gh => gh.1 ∘ gh.2)).card := Finset.card_le_card hGood_sub
      _ ≤ (Finset.univ : Finset ((Fin 4 → Fin n) × (Fin 8 → Fin 4))).card := Finset.card_image_le
      _ = n ^ 4 * 4 ^ 8 := by simp
      _ = 4 ^ 8 * n ^ 4 := mul_comm _ _
  exact_mod_cast hcard_le

private lemma E_prob_abs_numerator_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    E_prob n p (fun b => |numerator (edgeMap.symm b)|) ≤ 281 * (n : ℝ) ^ 4 := by
  let μ := (n - 1 : ℝ) * p
  have hμ_nn : 0 ≤ μ := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hμ_le : μ ≤ (n : ℝ) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  let S1 : (Pairs n → Bool) → ℝ := fun b => ∑ i : Fin n, deltaDeg p b i
  let S2 : (Pairs n → Bool) → ℝ := fun b => ∑ i : Fin n, deltaDeg p b i ^ 2
  let E2 : (Pairs n → Bool) → ℝ := fun b =>
    ∑ i : Fin n, ∑ j : Fin n, if (edgeMap.symm b).Adj i j then deltaDeg p b i * deltaDeg p b j else 0
  let E2' : (Pairs n → Bool) → ℝ := fun b =>
    ∑ i : Fin n, ∑ j : Fin n, if h : i ≠ j then xi p (b (mkPair i j h)) * deltaDeg p b i * deltaDeg p b j else 0
  have hpt : ∀ b, |numerator (edgeMap.symm b)| ≤
      μ ^ 2 * S1 b ^ 2 + 2 * μ * (|S1 b| * S2 b) + S2 b ^ 2 + |S1 b| * ((n : ℝ) * S2 b) +
      (n : ℝ) * μ * (p * (S1 b ^ 2 + S2 b) + |E2' b|) := by
    intro b
    obtain ⟨hE2, hnum⟩ := numerator_decomp hn p b
    have hS2_nn : 0 ≤ S2 b := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hE2_abs : |E2 b| ≤ (n : ℝ) * S2 b := by
      dsimp only [E2]
      calc |∑ i : Fin n, ∑ j : Fin n, if (edgeMap.symm b).Adj i j then deltaDeg p b i * deltaDeg p b j else 0|
          ≤ ∑ i : Fin n, |∑ j : Fin n, if (edgeMap.symm b).Adj i j then deltaDeg p b i * deltaDeg p b j else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |if (edgeMap.symm b).Adj i j then deltaDeg p b i * deltaDeg p b j else 0| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            (if (edgeMap.symm b).Adj i j then (deltaDeg p b i ^ 2 + deltaDeg p b j ^ 2) / 2 else 0) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            split_ifs
            · rw [abs_mul]; nlinarith [sq_nonneg (|deltaDeg p b i| - |deltaDeg p b j|),
                sq_abs (deltaDeg p b i), sq_abs (deltaDeg p b j)]
            · simp
        _ = ∑ i : Fin n, degree (edgeMap.symm b) i * deltaDeg p b i ^ 2 := by
            have hexp : ∀ i j,
                (if (edgeMap.symm b).Adj i j then (deltaDeg p b i ^ 2 + deltaDeg p b j ^ 2) / 2 else 0) =
                (if (edgeMap.symm b).Adj i j then deltaDeg p b i ^ 2 / 2 else 0) +
                (if (edgeMap.symm b).Adj i j then deltaDeg p b j ^ 2 / 2 else 0) := fun i j => by
              split_ifs <;> ring
            simp_rw [hexp, Finset.sum_add_distrib]
            have h1 : (∑ i : Fin n, ∑ j : Fin n, if (edgeMap.symm b).Adj i j then deltaDeg p b i ^ 2 / 2 else 0) =
                ∑ i : Fin n, degree (edgeMap.symm b) i * (deltaDeg p b i ^ 2 / 2) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have hdeg : (Finset.univ.filter (fun j : Fin n => (edgeMap.symm b).Adj i j)).card =
                  (edgeMap.symm b).degree i := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                congr 1; ext j; simp
              rw [hdeg]; rfl
            have h2 : (∑ i : Fin n, ∑ j : Fin n, if (edgeMap.symm b).Adj i j then deltaDeg p b j ^ 2 / 2 else 0) =
                ∑ j : Fin n, degree (edgeMap.symm b) j * (deltaDeg p b j ^ 2 / 2) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have heq : (Finset.univ.filter (fun i : Fin n => (edgeMap.symm b).Adj i j)).card =
                  (Finset.univ.filter (fun i : Fin n => (edgeMap.symm b).Adj j i)).card := by
                congr 1; ext i; simp [SimpleGraph.adj_comm]
              have hdeg : (Finset.univ.filter (fun i : Fin n => (edgeMap.symm b).Adj j i)).card =
                  (edgeMap.symm b).degree j := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                congr 1; ext i; simp
              rw [heq, hdeg]; rfl
            rw [h1, h2, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i : Fin n, (n : ℝ) * deltaDeg p b i ^ 2 := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hle_n : (edgeMap.symm b).degree i ≤ n := by
              simpa using ((edgeMap.symm b).degree_lt_card_verts i).le
            change ((edgeMap.symm b).degree i : ℝ) ≤ (n : ℝ)
            exact_mod_cast hle_n
        _ = (n : ℝ) * S2 b := (Finset.mul_sum _ _ _).symm
    have hE2_abs2 : |E2 b| ≤ p * (S1 b ^ 2 + S2 b) + |E2' b| := by
      dsimp only [E2, S1, S2, E2']
      rw [hE2]
      calc |p * ((∑ i, deltaDeg p b i) ^ 2 - ∑ i, deltaDeg p b i ^ 2) +
              ∑ i, ∑ j, if h : i ≠ j then xi p (b (mkPair i j h)) * deltaDeg p b i * deltaDeg p b j else 0|
          ≤ |p * ((∑ i, deltaDeg p b i) ^ 2 - ∑ i, deltaDeg p b i ^ 2)| +
              |∑ i, ∑ j, if h : i ≠ j then xi p (b (mkPair i j h)) * deltaDeg p b i * deltaDeg p b j else 0| :=
            abs_add_le _ _
        _ = p * |(∑ i, deltaDeg p b i) ^ 2 - ∑ i, deltaDeg p b i ^ 2| +
              |∑ i, ∑ j, if h : i ≠ j then xi p (b (mkPair i j h)) * deltaDeg p b i * deltaDeg p b j else 0| := by
            rw [abs_mul, abs_of_nonneg hp0]
        _ ≤ p * ((∑ i, deltaDeg p b i) ^ 2 + ∑ i, deltaDeg p b i ^ 2) +
              |∑ i, ∑ j, if h : i ≠ j then xi p (b (mkPair i j h)) * deltaDeg p b i * deltaDeg p b j else 0| := by
            gcongr
            calc |(∑ i, deltaDeg p b i) ^ 2 - ∑ i, deltaDeg p b i ^ 2|
                ≤ |(∑ i, deltaDeg p b i) ^ 2| + |∑ i, deltaDeg p b i ^ 2| := abs_sub _ _
              _ = (∑ i, deltaDeg p b i) ^ 2 + ∑ i, deltaDeg p b i ^ 2 := by
                  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hS2_nn]
    rw [hnum]
    calc |-(μ ^ 2 * S1 b ^ 2) - 2 * μ * S1 b * S2 b - S2 b ^ 2 + S1 b * E2 b + (n : ℝ) * μ * E2 b|
        ≤ |-(μ ^ 2 * S1 b ^ 2)| + |2 * μ * S1 b * S2 b| + |S2 b ^ 2| + |S1 b * E2 b| + |(n : ℝ) * μ * E2 b| := by
          have hA : |-(μ ^ 2 * S1 b ^ 2) - 2 * μ * S1 b * S2 b - S2 b ^ 2 + S1 b * E2 b + (n : ℝ) * μ * E2 b| ≤
              |-(μ ^ 2 * S1 b ^ 2) - 2 * μ * S1 b * S2 b - S2 b ^ 2 + S1 b * E2 b| + |(n : ℝ) * μ * E2 b| := abs_add_le _ _
          have hB : |-(μ ^ 2 * S1 b ^ 2) - 2 * μ * S1 b * S2 b - S2 b ^ 2 + S1 b * E2 b| ≤
              |-(μ ^ 2 * S1 b ^ 2) - 2 * μ * S1 b * S2 b - S2 b ^ 2| + |S1 b * E2 b| := abs_add_le _ _
          have hC : |-(μ ^ 2 * S1 b ^ 2) - 2 * μ * S1 b * S2 b - S2 b ^ 2| ≤
              |-(μ ^ 2 * S1 b ^ 2) - 2 * μ * S1 b * S2 b| + |S2 b ^ 2| := abs_sub _ _
          have hD : |-(μ ^ 2 * S1 b ^ 2) - 2 * μ * S1 b * S2 b| ≤
              |-(μ ^ 2 * S1 b ^ 2)| + |2 * μ * S1 b * S2 b| := abs_sub _ _
          linarith
      _ = μ ^ 2 * S1 b ^ 2 + 2 * μ * (|S1 b| * S2 b) + S2 b ^ 2 + |S1 b| * |E2 b| + (n : ℝ) * μ * |E2 b| := by
          rw [abs_neg, abs_of_nonneg (mul_nonneg (sq_nonneg μ) (sq_nonneg (S1 b))),
            show |2 * μ * S1 b * S2 b| = 2 * μ * (|S1 b| * S2 b) by
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * μ), abs_of_nonneg hS2_nn]
              ring,
            abs_of_nonneg (sq_nonneg (S2 b)), abs_mul, abs_mul,
            abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hμ_nn)]
      _ ≤ μ ^ 2 * S1 b ^ 2 + 2 * μ * (|S1 b| * S2 b) + S2 b ^ 2 + |S1 b| * ((n : ℝ) * S2 b) +
            (n : ℝ) * μ * (p * (S1 b ^ 2 + S2 b) + |E2' b|) := by
          have := mul_le_mul_of_nonneg_left hE2_abs (abs_nonneg (S1 b))
          have := mul_le_mul_of_nonneg_left hE2_abs2 (mul_nonneg (Nat.cast_nonneg n) hμ_nn)
          linarith
  have hS1_2 := E_prob_S1_sq (n := n) hp0 hp1
  obtain ⟨hS2_2, hS2_1⟩ := E_prob_S2_bounds (n := n) hp0 hp1
  have hS1S2 : E_prob n p (fun b => |S1 b| * S2 b) ≤ 4 * (n : ℝ) ^ 3 := by
    have hcs := E_prob_cauchy_schwarz hp0 hp1 (fun b => |S1 b|) S2
    have h1 : (fun b => |S1 b| ^ 2) = (fun b => S1 b ^ 2) := funext fun b => sq_abs _
    rw [h1] at hcs
    have hnn : 0 ≤ E_prob n p (fun b => |S1 b| * S2 b) :=
      E_prob_nonneg hp0 hp1 fun b => mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hprod : (E_prob n p (fun b => |S1 b| * S2 b)) ^ 2 ≤ (4 * (n : ℝ) ^ 3) ^ 2 := by
      calc (E_prob n p (fun b => |S1 b| * S2 b)) ^ 2
          ≤ E_prob n p (fun b => S1 b ^ 2) * E_prob n p (fun b => S2 b ^ 2) := hcs
        _ ≤ (4 * (n : ℝ) ^ 2) * (4 * (n : ℝ) ^ 4) := by
            refine mul_le_mul hS1_2 hS2_2 (E_prob_nonneg hp0 hp1 fun _ => sq_nonneg _) (by positivity)
        _ = (4 * (n : ℝ) ^ 3) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' hprod (by positivity)).2
  have hE2' : E_prob n p (fun b => |E2' b|) ≤ 256 * (n : ℝ) ^ 2 := by
    have hsq := E_prob_E2'_sq (n := n) hp0 hp1
    have hcs := E_prob_cauchy_schwarz hp0 hp1 (fun _ => (1 : ℝ)) (fun b => |E2' b|)
    simp only [one_mul, one_pow, E_prob_const] at hcs
    have h1 : (fun b => |E2' b| ^ 2) = (fun b => E2' b ^ 2) := funext fun b => sq_abs _
    rw [h1] at hcs
    have hprod : (E_prob n p (fun b => |E2' b|)) ^ 2 ≤ (256 * (n : ℝ) ^ 2) ^ 2 := by
      calc (E_prob n p (fun b => |E2' b|)) ^ 2 ≤ E_prob n p (fun b => E2' b ^ 2) := hcs
        _ ≤ 4 ^ 8 * (n : ℝ) ^ 4 := hsq
        _ = (256 * (n : ℝ) ^ 2) ^ 2 := by norm_num; ring
    exact (abs_le_of_sq_le_sq' hprod (by positivity)).2
  calc E_prob n p (fun b => |numerator (edgeMap.symm b)|)
      ≤ E_prob n p (fun b => μ ^ 2 * S1 b ^ 2 + 2 * μ * (|S1 b| * S2 b) + S2 b ^ 2 +
          |S1 b| * ((n : ℝ) * S2 b) + (n : ℝ) * μ * (p * (S1 b ^ 2 + S2 b) + |E2' b|)) :=
        E_prob_mono hp0 hp1 hpt
    _ = μ ^ 2 * E_prob n p (fun b => S1 b ^ 2) + 2 * μ * E_prob n p (fun b => |S1 b| * S2 b) +
          E_prob n p (fun b => S2 b ^ 2) + (n : ℝ) * E_prob n p (fun b => |S1 b| * S2 b) +
          (n : ℝ) * μ * (p * (E_prob n p (fun b => S1 b ^ 2) + E_prob n p S2) +
            E_prob n p (fun b => |E2' b|)) := by
        simp only [E_prob_add, E_prob_smul]
        have heq : (fun b => |S1 b| * ((n : ℝ) * S2 b)) = (fun b => (n : ℝ) * (|S1 b| * S2 b)) :=
          funext fun b => by ring
        rw [heq, E_prob_smul]
    _ ≤ (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2) + 2 * (n : ℝ) * (4 * (n : ℝ) ^ 3) + 4 * (n : ℝ) ^ 4 +
          (n : ℝ) * (4 * (n : ℝ) ^ 3) +
          (n : ℝ) * (n : ℝ) * (1 * (4 * (n : ℝ) ^ 2 + (n : ℝ) ^ 2) + 256 * (n : ℝ) ^ 2) := by
        have hμ2 : μ ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hμ_nn hμ_le 2
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hS1_nn : 0 ≤ E_prob n p (fun b => S1 b ^ 2) := E_prob_nonneg hp0 hp1 fun _ => sq_nonneg _
        have hS1S2_nn : 0 ≤ E_prob n p (fun b => |S1 b| * S2 b) :=
          E_prob_nonneg hp0 hp1 fun b => mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hS2_nn : 0 ≤ E_prob n p S2 :=
          E_prob_nonneg hp0 hp1 fun b => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hE2'_nn : 0 ≤ E_prob n p (fun b => |E2' b|) :=
          E_prob_nonneg hp0 hp1 fun _ => abs_nonneg _
        have h1 : μ ^ 2 * E_prob n p (fun b => S1 b ^ 2) ≤ (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2) :=
          mul_le_mul hμ2 hS1_2 hS1_nn (by positivity)
        have h2 : 2 * μ * E_prob n p (fun b => |S1 b| * S2 b) ≤ 2 * (n : ℝ) * (4 * (n : ℝ) ^ 3) :=
          mul_le_mul (by linarith) hS1S2 hS1S2_nn (by positivity)
        have h3 : (n : ℝ) * E_prob n p (fun b => |S1 b| * S2 b) ≤ (n : ℝ) * (4 * (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hS1S2 hn0
        have h4 : p * (E_prob n p (fun b => S1 b ^ 2) + E_prob n p S2) + E_prob n p (fun b => |E2' b|) ≤
            1 * (4 * (n : ℝ) ^ 2 + (n : ℝ) ^ 2) + 256 * (n : ℝ) ^ 2 := by
          have hp_mul : p * (E_prob n p (fun b => S1 b ^ 2) + E_prob n p S2) ≤
              1 * (4 * (n : ℝ) ^ 2 + (n : ℝ) ^ 2) :=
            mul_le_mul hp1 (add_le_add hS1_2 hS2_1) (add_nonneg hS1_nn hS2_nn) zero_le_one
          linarith
        have h5 : (n : ℝ) * μ * (p * (E_prob n p (fun b => S1 b ^ 2) + E_prob n p S2) +
              E_prob n p (fun b => |E2' b|)) ≤
            (n : ℝ) * (n : ℝ) * (1 * (4 * (n : ℝ) ^ 2 + (n : ℝ) ^ 2) + 256 * (n : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hμ_le hn0) h4
            (add_nonneg (mul_nonneg hp0 (add_nonneg hS1_nn hS2_nn)) hE2'_nn) (by positivity)
        linarith
    _ = 281 * (n : ℝ) ^ 4 := by ring

end OMA.P_mo_182290

open OMA.S_mo_182290 OMA.P_mo_182290

theorem OMA.solution : type_of% @OMA.S_mo_182290.main := by
  intro p hp0 hp1
  let cD : ℝ := p ^ 3 * (1 - p) / 524288
  have hcD_pos : 0 < cD := by
    have : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  let q : ℕ → ℝ := fun n =>
    E_prob n p (fun b => if denominator (edgeMap.symm b) < cD * (n : ℝ) ^ 5 then 1 else 0)
  have hq_nn : ∀ n, 0 ≤ q n := fun n =>
    E_prob_nonneg hp0.le hp1.le fun _ => by split_ifs <;> positivity
  have hq_le1 : ∀ n, q n ≤ 1 := fun n => by
    refine (E_prob_mono hp0.le hp1.le fun _ => ?_).trans_eq (E_prob_const n p 1)
    split_ifs <;> norm_num
  let N0 : ℕ := max 8 (2 * Nat.ceil (1 / (p * (1 - p))) + 2)
  have hq_bound : ∀ n, N0 ≤ n →
      q n ≤ (n : ℝ) * Real.exp (-(n - 1 : ℝ) * p ^ 2 / 16) + ((114399 : ℝ) / 114688) ^ (n / 4) := by
    intro n hn
    have hn8 : 8 ≤ n := le_trans (le_max_left _ _) hn
    have hceil : 2 * Nat.ceil (1 / (p * (1 - p))) + 2 ≤ n := le_trans (le_max_right _ _) hn
    have hN_big : 1 ≤ ((n - n / 2 : ℕ) : ℝ) * p * (1 - p) := by
      have hdiv : Nat.ceil (1 / (p * (1 - p))) ≤ n - n / 2 := by omega
      have hc1 : 1 / (p * (1 - p)) ≤ ((n - n / 2 : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hdiv)
      have hp1p : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
      have hmul := (div_le_iff₀ hp1p).mp hc1
      linarith
    exact prob_denominator_small hp0 hp1 hn8 hN_big
  have hterm1 : Tendsto (fun n : ℕ => (n : ℝ) ^ 7 * Real.exp (-(n - 1 : ℝ) * p ^ 2 / 16))
      atTop (𝓝 0) := by
    let c : ℝ := p ^ 2 / 16
    have hc : 0 < c := by positivity
    have hbd : ∀ n : ℕ, 2 ≤ n →
        |(n : ℝ) ^ 7 * Real.exp (-(n - 1 : ℝ) * p ^ 2 / 16)| ≤
          ((Nat.factorial 8 : ℝ) * 2 ^ 8 / c ^ 8) / (n : ℝ) := by
      intro n hn2
      have hpos_x : 0 ≤ (n - 1 : ℝ) * p ^ 2 / 16 := by
        have h2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        have hn1R : 0 ≤ (n - 1 : ℝ) := by linarith
        positivity
      have hexp_ge := Real.pow_div_factorial_le_exp ((n - 1 : ℝ) * p ^ 2 / 16) hpos_x 8
      have hn2R : (n : ℝ) / 2 ≤ (n - 1 : ℝ) := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      have hx_ge : c * (n : ℝ) / 2 ≤ (n - 1 : ℝ) * p ^ 2 / 16 := by
        dsimp only [c]; nlinarith
      have hx8 : (c * (n : ℝ) / 2) ^ 8 / (Nat.factorial 8 : ℝ) ≤
          Real.exp ((n - 1 : ℝ) * p ^ 2 / 16) :=
        le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx_ge 8)
          (by positivity)) hexp_ge
      rw [abs_of_nonneg (by positivity),
        show -(n - 1 : ℝ) * p ^ 2 / 16 = -((n - 1 : ℝ) * p ^ 2 / 16) by ring,
        Real.exp_neg, ← div_eq_mul_inv]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hx8_pos : (0 : ℝ) < (c * (n : ℝ) / 2) ^ 8 / (Nat.factorial 8 : ℝ) := by positivity
      calc (n : ℝ) ^ 7 / Real.exp ((n - 1 : ℝ) * p ^ 2 / 16)
          ≤ (n : ℝ) ^ 7 / ((c * (n : ℝ) / 2) ^ 8 / (Nat.factorial 8 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hx8_pos hx8
        _ = ((Nat.factorial 8 : ℝ) * 2 ^ 8 / c ^ 8) / (n : ℝ) := by field_simp
    have ht0 : Tendsto (fun n : ℕ => ((Nat.factorial 8 : ℝ) * 2 ^ 8 / c ^ 8) / (n : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_atTop.mpr ⟨2, fun n hn => by simpa [Real.norm_eq_abs] using hbd n hn⟩) ht0
  have hterm2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 6 * ((114399 : ℝ) / 114688) ^ (n / 4))
      atTop (𝓝 0) := by
    let r : ℝ := 114399 / 114688
    let δ : ℝ := 289 / 114399
    have hδ : 0 < δ := by norm_num
    have hinv : r⁻¹ = 1 + δ := by norm_num [r, δ]
    have hbd : ∀ n : ℕ, 56 ≤ n →
        |(n : ℝ) ^ 6 * r ^ (n / 4)| ≤ (Nat.factorial 7 : ℝ) * 16 ^ 7 / δ ^ 7 / (n : ℝ) := by
      intro n hn56
      let m := n / 4
      have hm12 : 12 ≤ m := by dsimp [m]; omega
      have hbin : ((m.choose 7 : ℕ) : ℝ) * δ ^ 7 ≤ (1 + δ) ^ m := by
        have hadd := add_pow δ 1 m
        have h1 : (1 + δ) ^ m = ∑ k ∈ Finset.range (m + 1), δ ^ k * 1 ^ (m - k) * (m.choose k : ℝ) := by
          rw [add_comm, hadd]
        rw [h1]
        have h7 : 7 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum (f := fun k => δ ^ k * 1 ^ (m - k) * (m.choose k : ℝ))
          (fun k _ => by positivity) h7
        simpa [mul_comm] using hle
      have hdesc : (m : ℝ) ^ 7 / (2 ^ 7 * (Nat.factorial 7 : ℝ)) ≤ (m.choose 7 : ℝ) := by
        have hfac : m.choose 7 * Nat.factorial 7 = Nat.descFactorial m 7 := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
        have hm_half : ∀ j < 7, (m : ℝ) / 2 ≤ ((m - j : ℕ) : ℝ) := fun j hj => by
          have : m ≤ 2 * (m - j) := by omega
          have : (m : ℝ) ≤ 2 * ((m - j : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hprod_ge : ((m : ℝ) / 2) ^ 7 ≤ (Nat.descFactorial m 7 : ℝ) := by
          simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul,
            mul_one, Nat.sub_zero]
          have h1 := hm_half 1 (by omega)
          have h2 := hm_half 2 (by omega)
          have h3 := hm_half 3 (by omega)
          have h4 := hm_half 4 (by omega)
          have h5 := hm_half 5 (by omega)
          have h6 := hm_half 6 (by omega)
          have hm0 : (m : ℝ) / 2 ≤ (m : ℝ) := by
            have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
          calc ((m : ℝ) / 2) ^ 7
              = ((m : ℝ) / 2) * ((m : ℝ) / 2) * ((m : ℝ) / 2) * ((m : ℝ) / 2) *
                ((m : ℝ) / 2) * ((m : ℝ) / 2) * ((m : ℝ) / 2) := by ring
            _ ≤ (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * ((m - 3 : ℕ) : ℝ) *
                ((m - 4 : ℕ) : ℝ) * ((m - 5 : ℕ) : ℝ) * ((m - 6 : ℕ) : ℝ) := by gcongr
            _ = _ := by ring
        have hfacR : (m.choose 7 : ℝ) * (Nat.factorial 7 : ℝ) = (Nat.descFactorial m 7 : ℝ) := by
          exact_mod_cast hfac
        rw [div_le_iff₀ (by positivity)]
        calc (m : ℝ) ^ 7 = ((m : ℝ) / 2) ^ 7 * 2 ^ 7 := by ring
          _ ≤ (Nat.descFactorial m 7 : ℝ) * 2 ^ 7 := by gcongr
          _ = (m.choose 7 : ℝ) * (2 ^ 7 * (Nat.factorial 7 : ℝ)) := by rw [← hfacR]; ring
      have hr_pow : r ^ m = ((1 + δ) ^ m)⁻¹ := by
        rw [← hinv, inv_pow, inv_inv]
      have hn_le_8m : (n : ℝ) ≤ 8 * (m : ℝ) := by
        have : n ≤ 8 * m := by omega
        exact_mod_cast this
      have hm_ge_n8 : (n : ℝ) / 8 ≤ (m : ℝ) := by linarith
      have hpow_m_ge : ((n : ℝ) / 16) ^ 7 * δ ^ 7 / (Nat.factorial 7 : ℝ) ≤ (1 + δ) ^ m := by
        calc ((n : ℝ) / 16) ^ 7 * δ ^ 7 / (Nat.factorial 7 : ℝ)
            = (((n : ℝ) / 8) ^ 7 / (2 ^ 7 * (Nat.factorial 7 : ℝ))) * δ ^ 7 := by ring
          _ ≤ ((m : ℝ) ^ 7 / (2 ^ 7 * (Nat.factorial 7 : ℝ))) * δ ^ 7 := by gcongr
          _ ≤ (m.choose 7 : ℝ) * δ ^ 7 := by gcongr
          _ ≤ (1 + δ) ^ m := hbin
      rw [abs_of_nonneg (by positivity)]
      change (n : ℝ) ^ 6 * r ^ m ≤ _
      rw [hr_pow, ← div_eq_mul_inv]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hden_pos : (0 : ℝ) < ((n : ℝ) / 16) ^ 7 * δ ^ 7 / (Nat.factorial 7 : ℝ) := by positivity
      calc (n : ℝ) ^ 6 / (1 + δ) ^ m
          ≤ (n : ℝ) ^ 6 / (((n : ℝ) / 16) ^ 7 * δ ^ 7 / (Nat.factorial 7 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hpow_m_ge
        _ = (Nat.factorial 7 : ℝ) * 16 ^ 7 / δ ^ 7 / (n : ℝ) := by field_simp
    have ht0 : Tendsto (fun n : ℕ => (Nat.factorial 7 : ℝ) * 16 ^ 7 / δ ^ 7 / (n : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_atTop.mpr ⟨56, fun n hn => by
        simpa [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r)] using hbd n hn⟩) ht0
  have hqn6 : Tendsto (fun n : ℕ => (n : ℝ) ^ 6 * q n) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ =>
        (n : ℝ) ^ 7 * Real.exp (-(n - 1 : ℝ) * p ^ 2 / 16) +
        (n : ℝ) ^ 6 * ((114399 : ℝ) / 114688) ^ (n / 4)) atTop (𝓝 0) := by
      simpa using hterm1.add hterm2
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity) (hq_nn n)) ?_ hsum
    refine eventually_atTop.mpr ⟨N0, fun n hn => ?_⟩
    have hqn := mul_le_mul_of_nonneg_left (hq_bound n hn) (by positivity : 0 ≤ (n : ℝ) ^ 6)
    calc (n : ℝ) ^ 6 * q n
        ≤ (n : ℝ) ^ 6 * ((n : ℝ) * Real.exp (-(n - 1 : ℝ) * p ^ 2 / 16) +
            ((114399 : ℝ) / 114688) ^ (n / 4)) := hqn
      _ = (n : ℝ) ^ 7 * Real.exp (-(n - 1 : ℝ) * p ^ 2 / 16) +
            (n : ℝ) ^ 6 * ((114399 : ℝ) / 114688) ^ (n / 4) := by ring
  have hq0 : Tendsto q atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ => (n : ℝ) ^ 6 * q n / (n : ℝ) ^ 6) atTop (𝓝 0) := by
      have hinv6 : Tendsto (fun n : ℕ => ((n : ℝ) ^ 6)⁻¹) atTop (𝓝 0) :=
        (tendsto_pow_atTop (show 6 ≠ 0 by decide) |>.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      simpa [div_eq_mul_inv] using hqn6.mul hinv6
    refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hn0]
  have hq_half : ∀ᶠ n in atTop, q n ≤ 1 / 2 := hq0 (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hratio_ED : Tendsto (fun n : ℕ => expected n p numerator / expected n p denominator)
      atTop (𝓝 0) := by
    have hbd : ∀ᶠ n in atTop,
        |expected n p numerator / expected n p denominator| ≤ (562 / cD) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (max N0 1), hq_half] with n hn hqh
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hnum_le : |expected n p numerator| ≤ 281 * (n : ℝ) ^ 4 := by
        rw [expected_eq_E_prob]
        exact (abs_E_prob_le hp0.le hp1.le _).trans (E_prob_abs_numerator_le hn1 hp0.le hp1.le)
      have hden_ge : cD * (n : ℝ) ^ 5 / 2 ≤ expected n p denominator := by
        rw [expected_eq_E_prob]
        have hpt : ∀ b : Pairs n → Bool,
            cD * (n : ℝ) ^ 5 * (1 - if denominator (edgeMap.symm b) < cD * (n : ℝ) ^ 5 then 1 else 0) ≤
              denominator (edgeMap.symm b) := fun b => by
          by_cases h : denominator (edgeMap.symm b) < cD * (n : ℝ) ^ 5
          · simp [h]; exact denominator_nonneg _
          · simp only [not_lt] at h; simp [not_lt.mpr h]; linarith
        have hE := E_prob_mono hp0.le hp1.le hpt
        rw [E_prob_smul, E_prob_sub, E_prob_const] at hE
        change cD * (n : ℝ) ^ 5 * (1 - q n) ≤ _ at hE
        have h1q : 1 / 2 ≤ 1 - q n := by linarith
        calc cD * (n : ℝ) ^ 5 / 2 = cD * (n : ℝ) ^ 5 * (1 / 2) := by ring
          _ ≤ cD * (n : ℝ) ^ 5 * (1 - q n) := mul_le_mul_of_nonneg_left h1q (by positivity)
          _ ≤ _ := hE
      have hden_pos : 0 < expected n p denominator := lt_of_lt_of_le (by positivity) hden_ge
      rw [abs_div, abs_of_pos hden_pos]
      calc |expected n p numerator| / expected n p denominator
          ≤ (281 * (n : ℝ) ^ 4) / (cD * (n : ℝ) ^ 5 / 2) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = (562 / cD) / (n : ℝ) := by field_simp [hn_pos.ne', hcD_pos.ne']; ring
    have ht0 : Tendsto (fun n : ℕ => (562 / cD) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hbd.mono fun n h => by simp only [Real.norm_eq_abs]; exact h) ht0
  have hcond_0 : Tendsto (fun n : ℕ => conditionalRatio n p) atTop (𝓝 0) := by
    have hbd : ∀ᶠ n in atTop,
        |conditionalRatio n p| ≤ 2 * ((281 / cD) / (n : ℝ) + (n : ℝ) ^ 6 * q n) := by
      filter_upwards [eventually_ge_atTop (max N0 1), hq_half] with n hn hqh
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hprob_ne : 1 / 2 ≤ expected n p (fun G => if denominator G ≠ 0 then 1 else 0) := by
        rw [expected_eq_E_prob]
        have hpt : ∀ b : Pairs n → Bool,
            1 - (if denominator (edgeMap.symm b) < cD * (n : ℝ) ^ 5 then (1 : ℝ) else 0) ≤
              (if denominator (edgeMap.symm b) ≠ 0 then (1 : ℝ) else 0) := fun b => by
          by_cases h : denominator (edgeMap.symm b) < cD * (n : ℝ) ^ 5
          · simp [h]; split_ifs <;> positivity
          · simp only [not_lt] at h
            have hne : denominator (edgeMap.symm b) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) h)
            simp [not_lt.mpr h, hne]
        have hE := E_prob_mono hp0.le hp1.le hpt
        rw [E_prob_sub, E_prob_const] at hE
        change 1 - q n ≤ _ at hE
        linarith
      have hnum_split : |expected n p (fun G => if denominator G ≠ 0 then numerator G / denominator G else 0)| ≤
          (281 / cD) / (n : ℝ) + (n : ℝ) ^ 6 * q n := by
        rw [expected_eq_E_prob]
        refine (abs_E_prob_le hp0.le hp1.le _).trans ?_
        have hpt : ∀ b : Pairs n → Bool,
            |if denominator (edgeMap.symm b) ≠ 0 then numerator (edgeMap.symm b) / denominator (edgeMap.symm b) else 0| ≤
              |numerator (edgeMap.symm b)| / (cD * (n : ℝ) ^ 5) +
              (n : ℝ) ^ 6 * (if denominator (edgeMap.symm b) < cD * (n : ℝ) ^ 5 then 1 else 0) := fun b => by
          by_cases hne : denominator (edgeMap.symm b) ≠ 0
          · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, abs_div]
            by_cases hlt : denominator (edgeMap.symm b) < cD * (n : ℝ) ^ 5
            · simp only [hlt, ↓reduceIte, mul_one]
              have h1 : 1 ≤ denominator (edgeMap.symm b) := denominator_ge_one_of_ne_zero hne
              have habs_den : |denominator (edgeMap.symm b)| = denominator (edgeMap.symm b) :=
                abs_of_nonneg (denominator_nonneg _)
              rw [habs_den]
              have hle1 : |numerator (edgeMap.symm b)| / denominator (edgeMap.symm b) ≤
                  |numerator (edgeMap.symm b)| := div_le_self (abs_nonneg _) h1
              have hle2 : |numerator (edgeMap.symm b)| ≤ (n : ℝ) ^ 6 := abs_numerator_le_pow_six _
              have hnn : 0 ≤ |numerator (edgeMap.symm b)| / (cD * (n : ℝ) ^ 5) := by positivity
              linarith
            · simp only [not_lt] at hlt
              simp only [not_lt.mpr hlt, ↓reduceIte, mul_zero, add_zero]
              have hpos_d : 0 < cD * (n : ℝ) ^ 5 := by positivity
              have habs_den : |denominator (edgeMap.symm b)| = denominator (edgeMap.symm b) :=
                abs_of_nonneg (denominator_nonneg _)
              rw [habs_den]
              exact div_le_div_of_nonneg_left (abs_nonneg _) hpos_d hlt
          · simp only [hne, ↓reduceIte, abs_zero]
            split_ifs <;> positivity
        have hE := E_prob_mono hp0.le hp1.le hpt
        rw [E_prob_add, E_prob_smul] at hE
        have hdiv_eq : (fun b : Pairs n → Bool => |numerator (edgeMap.symm b)| / (cD * (n : ℝ) ^ 5)) =
            (fun b => (cD * (n : ℝ) ^ 5)⁻¹ * |numerator (edgeMap.symm b)|) := by
          ext b; rw [div_eq_mul_inv, mul_comm]
        rw [hdiv_eq, E_prob_smul] at hE
        change _ ≤ (cD * (n : ℝ) ^ 5)⁻¹ * E_prob n p (fun b => |numerator (edgeMap.symm b)|) + (n : ℝ) ^ 6 * q n at hE
        have hnum_le := E_prob_abs_numerator_le hn1 hp0.le hp1.le
        calc E_prob n p (fun b => |if denominator (edgeMap.symm b) ≠ 0 then
                numerator (edgeMap.symm b) / denominator (edgeMap.symm b) else 0|)
            ≤ (cD * (n : ℝ) ^ 5)⁻¹ * E_prob n p (fun b => |numerator (edgeMap.symm b)|) +
                (n : ℝ) ^ 6 * q n := hE
          _ ≤ (cD * (n : ℝ) ^ 5)⁻¹ * (281 * (n : ℝ) ^ 4) + (n : ℝ) ^ 6 * q n := by gcongr
          _ = (281 / cD) / (n : ℝ) + (n : ℝ) ^ 6 * q n := by
                congr 1; field_simp [hn_pos.ne', hcD_pos.ne']
      unfold conditionalRatio
      rw [abs_div, abs_of_pos (lt_of_lt_of_le (by norm_num) hprob_ne)]
      have hq_n : 0 ≤ q n := hq_nn n
      calc |expected n p (fun G => if denominator G ≠ 0 then numerator G / denominator G else 0)| /
              expected n p (fun G => if denominator G ≠ 0 then 1 else 0)
          ≤ ((281 / cD) / (n : ℝ) + (n : ℝ) ^ 6 * q n) / (1 / 2) :=
            div_le_div₀ (by positivity) hnum_split (by norm_num) hprob_ne
        _ = 2 * ((281 / cD) / (n : ℝ) + (n : ℝ) ^ 6 * q n) := by ring
    have ht0 : Tendsto (fun n : ℕ => 2 * ((281 / cD) / (n : ℝ) + (n : ℝ) ^ 6 * q n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (281 / cD) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (h1.add hqn6).const_mul 2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hbd.mono fun n h => by simp only [Real.norm_eq_abs]; exact h) ht0
  simpa using hcond_0.sub hratio_ED
