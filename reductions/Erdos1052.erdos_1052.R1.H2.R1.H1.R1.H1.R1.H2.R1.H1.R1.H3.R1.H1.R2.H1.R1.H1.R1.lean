import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1

-- Credit: @lifei-eric
-- Refines the path endpoint bounds in the registered Erdős 1052 reduction.

/-! The bounds for primes at least 31 reuse the endpoint weights from the
accepted least-31 branch of the same reduction. -/
namespace Erdos1052LeastNineteen

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (B_anti B_step exists_child one_add_le_B path_bound two_mul_le two_pow_of_no_odd_prime)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
theorem least19_contains_one {a C : ℕ} {R : Finset ℕ}
    (h : (∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
      Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ) ∧
      5 ∈ R ∧ C * 257 = 2^a+1 ∧
      C * 2^18 * (∏ q ∈ R, (q+1)) = 2^(a+1) * 3^6 * (∏ q ∈ R,q) ∧
      (∑ q ∈ R, (q+1).factorization 3) ≤ 6)
    (ha : 262 ≤ a) (h19 : 19 ∈ R.erase 5) (hsize : ∀ q ∈ R.erase 5, 19 ≤ q) :
    23 ∈ R ∨ 31 ∈ R ∨ 37 ∈ R := by
  let B (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

  let sharp (q : ℕ) : ℚ := 2 * ((q : ℚ) + 1) / (2 * (q : ℚ) - 1)

  let beta (q : ℕ) : ℚ :=
    if q = 31 then 256 / 243
    else if q = 61 then 248 / 243
    else if 3 ∣ q + 1 then sharp q
    else B q

  have beta_bounds {q : ℕ} (hq : 31 ≤ q) :
      1 + 1 / (q : ℚ) ≤ beta q ∧ beta q ≤ B q := by
    by_cases a : q = 31
    · subst q
      norm_num [beta, B]
    by_cases b : q = 61
    · subst q
      norm_num [beta, B]
    by_cases c : 3 ∣ q + 1
    · have hq' : (31 : ℚ) ≤ q := by exact_mod_cast hq
      simp only [beta, if_neg a, if_neg b, if_pos c]
      constructor
      · have e : 1 + 1 / (q : ℚ) = ((q : ℚ) + 1) / q := by
          have nz : (q : ℚ) ≠ 0 := by linarith
          field_simp
        simp only [e, sharp]
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      · simp only [sharp, B]
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
    · simp only [beta, if_neg a, if_neg b, if_neg c]
      exact ⟨one_add_le_B (show 2 ≤ q by omega), le_rfl⟩

  have beta_one {q : ℕ} (hq : 31 ≤ q) : 1 ≤ beta q := by
    have hn : 0 ≤ 1 / (q : ℚ) := by positivity
    exact (show (1 : ℚ) ≤ 1 + 1 / (q : ℚ) by linarith).trans (beta_bounds hq).1

  have sharp_anti {q r : ℕ} (hq : 31 ≤ q) (hqr : q ≤ r) : sharp r ≤ sharp q := by
    have hq' : (31 : ℚ) ≤ q := by exact_mod_cast hq
    have hqr' : (q : ℚ) ≤ r := by exact_mod_cast hqr
    simp only [sharp]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

  have parent_multiple {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
      (hp : p.Prime) (hp2 : p ≠ 2) (d : q ∣ p+1) : 2*q ∣ p+1 := by
    have even : 2 ∣ p+1 := by
      obtain e | o := hp.eq_two_or_odd
      · exact (hp2 e).elim
      · omega
    exact ((Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm).mul_dvd_of_dvd_of_dvd even d

  have parent_thirty_one {p : ℕ} (d : 62 ∣ p + 1) (hne : p ≠ 61) : 123 ≤ p := by
    obtain ⟨k, hk⟩ := d
    omega

  have parent_sixty_one {p : ℕ} (pr : p.Prime) (d : 122 ∣ p + 1) : 487 ≤ p := by
    obtain ⟨k, hk⟩ := d
    by_contra! low
    have opts : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases opts with rfl | rfl | rfl
    · have e : p = 121 := by omega
      subst p
      exact (by decide : 11 ≠ 121) ((Nat.prime_dvd_prime_iff_eq
        (by decide : Nat.Prime 11) pr).mp (by decide))
    · have e : p = 243 := by omega
      subst p
      exact (by decide : 3 ≠ 243) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (by decide))
    · have e : p = 365 := by omega
      subst p
      exact (by decide : 5 ≠ 365) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pr).mp (by decide))

  have parent_ternary {q p : ℕ} (hq : 31 ≤ q) (hp : p.Prime)
      (d : 2*q ∣ p+1) (c : 3 ∣ q+1) : 4*q ≤ p+1 := by
    obtain ⟨k, hk⟩ := d
    have hk0 : k ≠ 0 := by
      intro e
      simp [e] at hk
    have hk1 : k ≠ 1 := by
      intro e
      have hline : p + 1 = 2*q := by simpa [e] using hk
      have hd : 3 ∣ p := by omega
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
      omega
    have low : 2 ≤ k := by omega
    calc
      4*q = (2*q)*2 := by omega
      _ ≤ (2*q)*k := Nat.mul_le_mul_left _ low
      _ = p+1 := hk.symm

  have step {q p : ℕ} (hq : 31 ≤ q) (hp : 31 ≤ p) (prq : q.Prime) (prp : p.Prime)
      (d : q ∣ p+1) : (1 + 1 / (q : ℚ)) * beta p ≤ beta q := by
    have mul_d := parent_multiple prq (by omega) prp (by omega) d
    have bp := (beta_bounds hp).2
    by_cases h31 : q = 31
    · subst q
      by_cases h61 : p = 61
      · subst p
        norm_num [beta]
      have low : 123 ≤ p := parent_thirty_one mul_d h61
      have bv : beta p ≤ B 123 := bp.trans (B_anti (by decide : 2 ≤ 123) low)
      calc
        _ ≤ (1 + 1 / (31 : ℚ)) * B 123 := mul_le_mul_of_nonneg_left bv (by norm_num)
        _ ≤ beta 31 := by norm_num [B, beta]
    by_cases h61 : q = 61
    · subst q
      have low : 487 ≤ p := parent_sixty_one prp mul_d
      have bv : beta p ≤ B 487 := bp.trans (B_anti (by decide : 2 ≤ 487) low)
      calc
        _ ≤ (1 + 1 / (61 : ℚ)) * B 487 := mul_le_mul_of_nonneg_left bv (by norm_num)
        _ ≤ beta 61 := by norm_num [B, beta]
    have fac_nonneg : 0 ≤ 1 + 1 / (q : ℚ) := by positivity
    by_cases hc : 3 ∣ q + 1
    · have low : 4*q - 1 ≤ p := by have := parent_ternary hq prp mul_d hc; omega
      have bv : beta p ≤ B (4*q-1) := bp.trans (B_anti (by omega) low)
      have hcq : (31 : ℚ) ≤ q := by exact_mod_cast hq
      have hcast : ((4*q-1 : ℕ) : ℚ) = 4*(q : ℚ)-1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast <;> rfl
      have h0 : (q : ℚ) ≠ 0 := by linarith
      have h2 : 2 * (q : ℚ) - 1 ≠ 0 := by linarith
      have hde : 4 * (q : ℚ) - 1 - 1 = 2 * (2 * (q : ℚ) - 1) := by ring
      calc
        _ ≤ (1 + 1 / (q : ℚ)) * B (4*q-1) := mul_le_mul_of_nonneg_left bv fac_nonneg
        _ = sharp q := by simp only [B, sharp, hcast, hde]; field_simp [h0, h2] <;> ring
        _ = beta q := by simp [beta, h31, h61, hc]
    · calc
        _ ≤ (1 + 1 / (q : ℚ)) * B p := mul_le_mul_of_nonneg_left bp fac_nonneg
        _ ≤ B q := B_step (by omega) (two_mul_le prq (by omega) prp (by omega) d)
        _ = beta q := by simp [beta, h31, h61, hc]

  have pure_small :
      ∀ q : Fin 143, 31 ≤ q.val → q.val.Prime → q.val ≠ 47 → 3 ∣ q.val+1 →
        (∀ r ∈ (q.val+1).primeFactors, r = 2 ∨ r = 3) →
        sharp q.val ≤ (95/94 : ℚ)^(q.val+1).factorization 3 := by decide +kernel

  have pure_price {q : ℕ} (lo : 31 ≤ q) (pr : q.Prime) (not47 : q ≠ 47)
      (d3 : 3 ∣ q+1) (support : ∀ r ∈ (q+1).primeFactors, r = 2 ∨ r = 3) :
      beta q ≤ (95/94 : ℚ)^(q+1).factorization 3 := by
    have n31 : q ≠ 31 := by rintro rfl; exact (by decide : ¬3 ∣ 31+1) d3
    have n61 : q ≠ 61 := by rintro rfl; exact (by decide : ¬3 ∣ 61+1) d3
    simp only [beta, if_neg n31, if_neg n61, if_pos d3]
    by_cases large : 143 ≤ q
    · have hv := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) d3
      calc
        _ ≤ sharp 143 := sharp_anti (by decide) large
        _ ≤ (95/94 : ℚ)^1 := by norm_num [sharp]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv
    · exact pure_small ⟨q, by omega⟩ lo pr not47 d3 support

  have ternary_price (Z : Finset ℕ) (lo : ∀ q ∈ Z, 31 ≤ q) (pr : ∀ q ∈ Z, q.Prime)
      (d3 : ∀ q ∈ Z, 3 ∣ q+1)
      (support : ∀ q ∈ Z, ∀ r ∈ (q+1).primeFactors, r = 2 ∨ r = 3)
      (cost : (∑ q ∈ Z, (q+1).factorization 3) ≤ 5) :
      (∏ q ∈ Z, beta q) ≤ (96/93 : ℚ)*(95/94)^4 := by
    classical
    let t : ℚ := 95/94
    let b : ℚ := (96/93)/t
    have ht : 1 ≤ t := by norm_num [t]
    have hb : 1 ≤ b := by norm_num [b, t]
    have hp (q : ℕ) (hq : q ∈ Z) : beta q ≤
        t^(q+1).factorization 3 * (if q=47 then b else 1) := by
      by_cases h : q = 47
      · subst q
        decide +kernel
      · simpa [h, t] using pure_price (lo q hq) (pr q hq) h (d3 q hq) (support q hq)
    have hprod := prod_le_prod (fun q hq => (show 0 ≤ (1:ℚ) by norm_num).trans
      (beta_one (lo q hq))) hp
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_ite_eq'] at hprod
    calc
      _ ≤ t^(∑ q ∈ Z, (q+1).factorization 3) * (if 47 ∈ Z then b else 1) := hprod
      _ ≤ t^5 * b := by
        apply mul_le_mul (pow_le_pow_right₀ ht cost) _ _ (by positivity)
        · split <;> first | exact le_rfl | exact hb
        · split <;> positivity
      _ = _ := by norm_num [b, t]

  have mersenne_small_table :
      ∀ e : Fin 10, 31 ≤ 2^e.val-1 → (2^e.val-1).Prime →
        2^e.val-1 = 31 ∨ 2^e.val-1 = 127 := by decide +kernel

  have mersenne_small {q e : ℕ} (lo : 31 ≤ q) (hi : q ≤ 512) (pr : q.Prime)
      (eq : q+1 = 2^e) : q = 31 ∨ q = 127 := by
    have el : e < 10 := by
      by_contra! er
      have pw : 2^10 ≤ 2^e := Nat.pow_le_pow_right (by decide) er
      norm_num at pw
      omega
    have eql : 2^e-1 = q := by omega
    simpa [eql] using mersenne_small_table ⟨e, el⟩ (by simpa [eql] using lo) (by simpa [eql] using pr)

  have min_nineteen_small :
      ∀ q : Fin 31, 19 ≤ q.val → q.val.Prime →
        q.val = 19 ∨ q.val = 23 ∨ q.val = 29 := by decide +kernel

  have parent_nineteen {p : ℕ} (pr : p.Prime) (d : 38 ∣ p+1) (n37 : p ≠ 37) : 113 ≤ p := by
    obtain ⟨k, hk⟩ := d
    by_contra! low
    have e : p = 75 := by omega
    subst p
    exact (by decide : 3 ≠ 75) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (by decide))

  have mersenne_price_no31 (M : Finset ℕ) (lo : ∀ q ∈ M, 31 ≤ q) (pr : ∀ q ∈ M, q.Prime)
      (shape : ∀ q ∈ M, ∃ e : ℕ, q+1=2^e) (n31 : 31 ∉ M) :
      (∏ q ∈ M, beta q) ≤ (128/126 : ℚ)*(2048/2045) := by
    classical
    let S := M.filter (fun q => q ≤ 512)
    let T := M.filter (fun q => ¬ q ≤ 512)
    have hs : S ⊆ ({127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hm, hi⟩ := mem_filter.mp hq
      obtain ⟨e, eq⟩ := shape q hm
      rcases mersenne_small (lo q hm) hi (pr q hm) eq with rfl | rfl
      · exact (n31 hm).elim
      · simp
    have sb : (∏ q ∈ S, beta q) ≤ (128/126 : ℚ) := by
      calc
        _ ≤ ∏ q ∈ ({127} : Finset ℕ), beta q := by
          apply prod_le_prod_of_subset_of_one_le hs
          · intro q hq
            exact (show 0 ≤ (1:ℚ) by norm_num).trans (beta_one (lo q (mem_filter.mp hq).1))
          · intro q hq _
            obtain rfl := Finset.mem_singleton.mp hq
            exact beta_one (by decide)
        _ = _ := by decide +kernel
    have tb : (∏ q ∈ T, beta q) ≤ (2048/2045 : ℚ) := by
      calc
        _ ≤ ∏ q ∈ T, B q := prod_le_prod (fun q hq => (show 0 ≤ (1:ℚ) by norm_num).trans
          (beta_one (lo q (mem_filter.mp hq).1))) (fun q hq => (beta_bounds (lo q (mem_filter.mp hq).1)).2)
        _ ≤ _ := by
          have bound := E11EightMod48.ForestMersenneTail.leaf_bound (b := 9) (by decide) (by decide) T
            (fun q hq => ⟨pr q (mem_filter.mp hq).1, by
              have nq := (mem_filter.mp hq).2
              norm_num at nq ⊢
              omega, shape q (mem_filter.mp hq).1⟩)
          norm_num [B] at bound ⊢
          exact bound
    have tse : (∏ q ∈ S, beta q) * (∏ q ∈ T, beta q) = ∏ q ∈ M, beta q :=
      prod_filter_mul_prod_filter_not _ _ _
    rw [← tse]
    apply mul_le_mul sb tb _ (by positivity)
    exact prod_nonneg fun q hq => (show 0 ≤ (1:ℚ) by norm_num).trans (beta_one (lo q (mem_filter.mp hq).1))

  have abundance_without_three {R : Finset ℕ}
      (valid : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (h5 : 5 ∈ R)
      (closed : ∀ p ∈ R, ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → q ∈ R)
      (unique : ∀ q ∈ R, ∀ p ∈ R, ∀ r ∈ R, q ∣ p+1 → q ∣ r+1 → p = r)
      (h19 : 19 ∈ R.erase 5) (hsize : ∀ q ∈ R.erase 5, 19 ≤ q)
      (hcost : (∑ q ∈ R, (q+1).factorization 3) ≤ 6)
      (n23 : 23 ∉ R) (n31 : 31 ∉ R) (n37 : 37 ∉ R) :
      (∏ q ∈ R, ((q : ℚ) + 1) / q) ≤
        (6/5 : ℚ)*(15/14)*((96/93)*(95/94)^4)*((128/126)*(2048/2045)) := by
    classical
    let Q := R.erase 5
    let w (q : ℕ) := if q = 19 then (15/14 : ℚ) else beta q
    let N : Finset ℕ := {3,5}
    obtain ⟨g, hg⟩ := exists_child N
    let L := Q.filter (fun q => g q ∉ Q)
    let P := L.filter (fun q => 5 ∣ q+1)
    let V := L.filter (fun q => ¬ 5 ∣ q+1)
    let Z := V.filter (fun q => 3 ∣ q+1)
    let M := V.filter (fun q => ¬ 3 ∣ q+1)
    have qR : Q ⊆ R := fun _ hq => mem_of_mem_erase hq
    have lQ : L ⊆ Q := filter_subset _ _
    have pL : P ⊆ L := filter_subset _ _
    have vL : V ⊆ L := filter_subset _ _
    have zV : Z ⊆ V := filter_subset _ _
    have mV : M ⊆ V := filter_subset _ _
    have r19 : 19 ∈ R := qR h19
    have n29 : 29 ∉ R := fun r29 => (by decide : 29 ≠ 19)
      (unique 5 h5 29 r29 19 r19 (by decide) (by decide))
    have qlarge (q : ℕ) (hq : q ∈ Q) (s : q ≠ 19) : 31 ≤ q := by
      by_contra! b
      have tab := min_nineteen_small ⟨q, b⟩ (hsize q hq) (valid q (qR hq)).1
      rcases tab with e | e | e
      · exact s e
      · exact n23 (e ▸ qR hq)
      · exact n29 (e ▸ qR hq)
    have w_eq (q : ℕ) (hq : 31 ≤ q) : w q = beta q := by
      simp [w, show q ≠ 19 by omega]
    have wlow (q : ℕ) (hq : q ∈ Q) : 1 + 1/(q : ℚ) ≤ w q := by
      by_cases e : q = 19
      · subst q
        norm_num [w]
      · rw [w_eq q (qlarge q hq e)]
        exact (beta_bounds (qlarge q hq e)).1
    have lpos (q : ℕ) (hq : q ∈ L) : 0 ≤ w q := by
      exact (by positivity : (0:ℚ) ≤ 1 + 1/(q:ℚ)).trans (wlow q (lQ hq))
    have lt_child {p q : ℕ} (hp : p ∈ Q) (hq : q ∈ Q) (d : q ∣ p+1) : q < p := by
      have twice := two_mul_le (valid q (qR hq)).1 (valid q (qR hq)).2.1
        (valid p (qR hp)).1 (valid p (qR hp)).2.1 d
      have := hsize q hq
      omega
    have step_w {p q : ℕ} (hp : p ∈ Q) (hq : q ∈ Q) (d : q ∣ p+1) :
        (1 + 1 / (q : ℚ)) * w p ≤ w q := by
      have hlo : 31 ≤ p := qlarge p hp (by have := lt_child hp hq d; have := hsize q hq; omega)
      rw [w_eq p hlo]
      by_cases e : q = 19
      · subst q
        have twice : 38 ∣ p+1 := parent_multiple (by decide : Nat.Prime 19) (by decide)
          (valid p (qR hp)).1 (valid p (qR hp)).2.1 d
        have low := parent_nineteen (valid p (qR hp)).1 twice (fun pe => n37 (pe ▸ qR hp))
        have bp : beta p ≤ B 113 := (beta_bounds hlo).2.trans (B_anti (by decide : 2 ≤ 113) low)
        calc
          _ ≤ (1 + 1 / (19:ℚ)) * B 113 := mul_le_mul_of_nonneg_left bp (by norm_num)
          _ = w 19 := by norm_num [B,w]
      · have loq := qlarge q hq e
        rw [w_eq q loq]
        exact step loq hlo (valid q (qR hq)).1 (valid p (qR hp)).1 d
    have path : (∏ p ∈ Q, (1 + 1 / (p:ℚ))) ≤ ∏ q ∈ L, w q := by
      apply path_bound g w Q.card Q rfl
      · intro p hp
        exact (valid p (qR hp)).1.pos
      · intro p hp hq
        exact lt_child hp hq (hg p).1
      · intro p hp r hr hq eq
        exact unique _ (qR hq) p (qR hp) r (qR hr) (hg p).1 (eq ▸ (hg r).1)
      · exact wlow
      · intro p hp hq
        exact step_w hp hq (hg p).1
    have support (p : ℕ) (hp : p ∈ L) (q : ℕ) (pr : q.Prime) (q2 : q ≠ 2)
        (d : q ∣ p+1) : q ∈ N := by
      obtain ⟨hpQ, hout⟩ := mem_filter.mp hp
      have he : g p=1 := by
        by_contra hn
        obtain ⟨gp, g2, gn⟩ := (hg p).2.2.1 hn
        have sep : g p ≠ 3 ∧ g p ≠ 5 := by simpa [N] using gn
        have hi := closed p (qR hpQ) _ gp g2 sep.1 (hg p).1
        exact hout (mem_erase.mpr ⟨sep.2, hi⟩)
      exact (hg p).2.1 he q pr q2 d
    have ponly (q : ℕ) (hq : q ∈ P) : q = 19 :=
      unique 5 h5 q (qR (lQ (pL hq))) 19 r19 (mem_filter.mp hq).2 (by decide)
    have pcard : P.card ≤ 1 := by
      apply card_le_one.mpr
      intro q hq r hr
      exact (ponly q hq).trans (ponly r hr).symm
    have pbound : (∏ q ∈ P, w q) ≤ (15/14 : ℚ) := by
      calc
        _ ≤ ∏ _q ∈ P, (15/14 : ℚ) := prod_le_prod (fun q hq => lpos q (pL hq))
          (fun q hq => by rw [ponly q hq]; norm_num [w])
        _ = (15/14 : ℚ)^P.card := prod_const _
        _ ≤ (15/14 : ℚ)^1 := pow_le_pow_right₀ (by norm_num) pcard
        _ = 15/14 := pow_one _
    have vlo (q : ℕ) (hq : q ∈ V) : 31 ≤ q := by
       apply qlarge q (lQ (vL hq))
       intro eq
       subst q
       exact (mem_filter.mp hq).2 (by decide)
    have costQ : (∑ q ∈ Q, (q+1).factorization 3) ≤ 5 := by
      rw [← sum_erase_add _ _ h5, show (5+1 : ℕ).factorization 3=1 by decide +kernel] at hcost
      change (∑ q ∈ R.erase 5, (q+1).factorization 3) ≤ 5
      omega
    have costZ : (∑ q ∈ Z, (q+1).factorization 3) ≤ 5 :=
      (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q+1).factorization 3)
        (zV.trans (vL.trans lQ)) (fun _ _ _ => Nat.zero_le _)).trans costQ
    have supZ (q : ℕ) (hq : q ∈ Z) (r : ℕ) (hr : r ∈ (q+1).primeFactors) : r=2 ∨ r=3 := by
      by_cases h2 : r=2
      · exact Or.inl h2
      have d := Nat.dvd_of_mem_primeFactors hr
      have hN := support q (vL (zV hq)) r (Nat.prime_of_mem_primeFactors hr) h2 d
      rcases (show r = 3 ∨ r = 5 by simpa [N] using hN) with rfl | rfl
      · exact Or.inr rfl
      · exact ((mem_filter.mp (zV hq)).2 d).elim
    have zbound : (∏ q ∈ Z, w q) ≤ (96/93 : ℚ)*(95/94)^4 := by
      calc
        _ = ∏ q ∈ Z, beta q := prod_congr rfl (fun q hq => w_eq q (vlo q (zV hq)))
        _ ≤ _ := ternary_price Z (fun q hq => vlo q (zV hq))
          (fun q hq => (valid q (qR (lQ (vL (zV hq))))).1) (fun q hq => (mem_filter.mp hq).2) supZ costZ
    have shM (q : ℕ) (hq : q ∈ M) : ∃ e : ℕ, q+1=2^e := by
      apply two_pow_of_no_odd_prime
      intro r pr h2 d
      have hN := support q (vL (mV hq)) r pr h2 d
      rcases (show r = 3 ∨ r = 5 by simpa [N] using hN) with rfl | rfl
      · exact (mem_filter.mp hq).2 d
      · exact (mem_filter.mp (mV hq)).2 d
    have mbound : (∏ q ∈ M, w q) ≤ (128/126 : ℚ)*(2048/2045) := by
      calc
        _ = ∏ q ∈ M, beta q := prod_congr rfl (fun q hq => w_eq q (vlo q (mV hq)))
        _ ≤ _ := mersenne_price_no31 M (fun q hq => vlo q (mV hq))
          (fun q hq => (valid q (qR (lQ (vL (mV hq))))).1) shM (fun h31 => n31 (qR (lQ (vL (mV h31)))))
    have star : (∏ q ∈ P, w q) * (∏ q ∈ V, w q) = ∏ q ∈ L, w q :=
      prod_filter_mul_prod_filter_not _ _ _
    have stv : (∏ q ∈ Z, w q) * (∏ q ∈ M, w q) = ∏ q ∈ V, w q :=
      prod_filter_mul_prod_filter_not _ _ _
    have vbound : (∏ q ∈ V, w q) ≤ ((96/93 : ℚ)*(95/94)^4)*((128/126)*(2048/2045)) := by
      rw [← stv]
      apply mul_le_mul zbound mbound _ (by positivity)
      exact prod_nonneg fun q hq => lpos q (vL (mV hq))
    have vnon : 0 ≤ ∏ q ∈ V, w q := prod_nonneg fun q hq => lpos q (vL hq)
    have ub := mul_le_mul pbound vbound vnon (by norm_num : (0 : ℚ) ≤ 15/14)
    rw [star] at ub
    have ident : (∏ p ∈ Q, ((p:ℚ)+1)/p) = ∏ p ∈ Q, (1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      have nz : (p : ℚ) ≠ 0 := by exact_mod_cast (valid p (qR hp)).1.ne_zero
      field_simp
    have mul5 : (((5:ℚ)+1)/5) * (∏ p ∈ R.erase 5, ((p:ℚ)+1)/p) = ∏ p ∈ R, ((p:ℚ)+1)/p :=
      mul_prod_erase R (fun p : ℕ => ((p:ℚ)+1)/p) h5
    rw [← mul5]
    change (((5:ℚ)+1)/5) * (∏ p ∈ Q, ((p:ℚ)+1)/p) ≤ _
    rw [ident, show ((5:ℚ)+1)/5 = 6/5 by norm_num]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (path.trans ub) (by norm_num : 0 ≤ (6/5 : ℚ))

  by_contra! no
  obtain ⟨_, closed, unique, _, _, _, _⟩ := E11EightMod48.ElevenEight.forest_rules h
  have upper := abundance_without_three h.1 h.2.2.1 closed unique h19 hsize h.2.2.2.2.2 no.1 no.2.1 no.2.2
  have lower := Erdos1052EightPrime.normalized_lower h ha
  exact (not_lt_of_ge (lower.trans upper)) (by decide +kernel)

end Erdos1052LeastNineteen

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∃ A : ℕ, ∀ n p a : ℕ, a = padicValNat 2 n →
    Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3) →
    n.factorization 3 = 11 → a % 16 = 8 → 40000 < a → a % 48 = 8 →
    p.Prime → p % 3 = 1 → a = 8 * p →
    (∃ C : ℕ, ∃ R : Finset ℕ,
      (((∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
    Disjoint R ({3, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) ∧
    5 ∈ R ∧ C * 257 = 2 ^ a + 1 ∧
    C * 2 ^ 18 * (∏ q ∈ R, (q + 1)) = 2 ^ (a + 1) * 3 ^ 6 * (∏ q ∈ R, q) ∧
    (∑ q ∈ R, (q + 1).factorization 3) ≤ 6)) ∧ 19 ∈ R.erase 5 ∧
      (∀ r ∈ R.erase 5, 19 ≤ r) ∧ 23 ∈ R) →
    a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n p a : ℕ, a = padicValNat 2 n →
    Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3) →
    n.factorization 3 = 11 → a % 16 = 8 → 40000 < a → a % 48 = 8 →
    p.Prime → p % 3 = 1 → a = 8 * p →
    (∃ C : ℕ, ∃ R : Finset ℕ,
      (((∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
    Disjoint R ({3, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) ∧
    5 ∈ R ∧ C * 257 = 2 ^ a + 1 ∧
    C * 2 ^ 18 * (∏ q ∈ R, (q + 1)) = 2 ^ (a + 1) * 3 ^ 6 * (∏ q ∈ R, q) ∧
    (∑ q ∈ R, (q + 1).factorization 3) ≤ 6)) ∧ 19 ∈ R.erase 5 ∧
      (∀ r ∈ R.erase 5, 19 ≤ r) ∧ 23 ∉ R ∧ 31 ∈ R) →
    a ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n p a : ℕ, a = padicValNat 2 n →
    Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3) →
    n.factorization 3 = 11 → a % 16 = 8 → 40000 < a → a % 48 = 8 →
    p.Prime → p % 3 = 1 → a = 8 * p →
    (∃ C : ℕ, ∃ R : Finset ℕ,
      (((∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
    Disjoint R ({3, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) ∧
    5 ∈ R ∧ C * 257 = 2 ^ a + 1 ∧
    C * 2 ^ 18 * (∏ q ∈ R, (q + 1)) = 2 ^ (a + 1) * 3 ^ 6 * (∏ q ∈ R, q) ∧
    (∑ q ∈ R, (q + 1).factorization 3) ≤ 6)) ∧ 19 ∈ R.erase 5 ∧
      (∀ r ∈ R.erase 5, 19 ≤ r) ∧ 23 ∉ R ∧ 31 ∉ R ∧ 37 ∈ R) →
    a ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨A23, bound23⟩ ⟨A31, bound31⟩ ⟨A37, bound37⟩
  refine ⟨max A23 (max A31 A37), ?_⟩
  intro n p a hv hunit hrepeat he h16 hlarge h48 hprime h3 h8 packet
  obtain ⟨C, R, normalized, has19, minimum⟩ := packet
  have choices := Erdos1052LeastNineteen.least19_contains_one normalized (show 262 ≤ a by omega) has19 minimum
  by_cases has23 : 23 ∈ R
  · have result := bound23 n p a hv hunit hrepeat he h16 hlarge h48 hprime h3 h8
      ⟨C, R, normalized, has19, minimum, has23⟩
    omega
  by_cases has31 : 31 ∈ R
  · have result := bound31 n p a hv hunit hrepeat he h16 hlarge h48 hprime h3 h8
      ⟨C, R, normalized, has19, minimum, has23, has31⟩
    omega
  have has37 : 37 ∈ R := (choices.resolve_left has23).resolve_left has31
  have result := bound37 n p a hv hunit hrepeat he h16 hlarge h48 hprime h3 h8
    ⟨C, R, normalized, has19, minimum, has23, has31, has37⟩
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H1_R1
