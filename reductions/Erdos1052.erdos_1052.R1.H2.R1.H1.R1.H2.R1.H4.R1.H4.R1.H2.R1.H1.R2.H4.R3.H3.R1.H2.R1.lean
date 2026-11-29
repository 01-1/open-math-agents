import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H3.R1.H2
-- Credit: @qtyan0721

/-!
With 17 the sole repeated odd prime, the simple components form chains through
prime factors of p + 1. The factor 19 + 1 forces 5, and 5 + 1 forces 3.
If 37 is missing, the two excluded supports give strict upper bounds for the
unitary abundancy (each below 1997/1000). If 37 occurs, lower bounds for the
same product give gaps in the possible prime divisors. The structural theorem
does not require the exponent congruences from the assigned problem.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts fiber_bound zleaf_bound two_pow_mul_pow_of_odd_primes_eq one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (far_step lower_kill)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3 (seven_mem)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1 (weights_close_gen)

/-- Split a product bound into two covering families. The families may overlap. -/
lemma cover_product {S : Finset ℕ} {w : ℕ → ℚ} {u v : ℚ} {A B : ℕ → Prop}
    (hu : 0 ≤ u) (hw : ∀ x ∈ S, 0 ≤ w x) (cover : ∀ x ∈ S, A x ∨ B x)
    (left : ∀ T ⊆ S, (∀ x ∈ T, A x) → ∏ x ∈ T, w x ≤ u)
    (right : ∀ T ⊆ S, (∀ x ∈ T, B x) → ∏ x ∈ T, w x ≤ v) :
    ∏ x ∈ S, w x ≤ u * v := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not S A]
  apply mul_le_mul (left _ (Finset.filter_subset _ _) (fun _ hx => (Finset.mem_filter.mp hx).2))
    (right _ (Finset.filter_subset _ _) ?_) (Finset.prod_nonneg fun _ hx => hw _ (Finset.mem_filter.mp hx).1) hu
  intro x hx
  exact (cover x (Finset.mem_filter.mp hx).1).resolve_left (Finset.mem_filter.mp hx).2

/-- Among the 17-leaves, separate the first two 17-adic exponents from the
geometric tail. Each of the five small primes may be assigned its own weight. -/
lemma leaf_seventeen {L : Finset ℕ} {w : ℕ → ℚ}
    (hp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (leaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ ({17} : Finset ℕ))
    (bounds : ∀ x ∈ L, 0 ≤ w x ∧ w x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1))
    (hw : ∀ x ∈ ({67, 271, 577, 1087, 2311} : Finset ℕ), 1 ≤ w x) :
    ∏ x ∈ L.filter (fun x => 17 ∣ x + 1), w x ≤
      (∏ x ∈ ({67, 271, 577, 1087, 2311} : Finset ℕ), w x) *
      ((8704 / 8702 : ℚ) * ((9248 / 9246 : ℚ) * (4913 / 4910 : ℚ))) := by
  classical
  let U : Finset ℕ := {67, 271, 577, 1087, 2311}
  let E := L.filter (fun x => 17 ∣ x + 1)
  let A : ℕ → Prop := fun x => ∃ k : ℕ, 1 ≤ k ∧ x + 1 = 2^k * 8704
  let B : ℕ → Prop := fun x => ∃ k : ℕ, 1 ≤ k ∧ x + 1 = 2^k * 9248
  let C : ℕ → Prop := fun x => ∃ k j : ℕ, 1 ≤ k ∧ 3 ≤ j ∧ x + 1 = 2^k * 17^j
  have shape (x : ℕ) (hx : x ∈ E) : x ∈ U ∨ A x ∨ B x ∨ C x := by
    obtain ⟨hxL, hx17⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, h⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x+1) (z := 17) (by omega)
      (fun c hc h2 hd => Finset.mem_singleton.mp (leaf x hxL c hc h2 hd))
    have hxprime := (hp x hxL).1
    have hk : 1 ≤ k := by
      by_contra!
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, one_mul] at h
      have hodd : Odd (17 ^ j : ℕ) := Odd.pow (by decide : Odd (17 : ℕ))
      rw [← h] at hodd
      have := hxprime.odd_of_ne_two (hp x hxL).2
      obtain ⟨a, ha⟩ := this
      obtain ⟨b, hb⟩ := hodd
      omega
    have hj : 1 ≤ j := by
      by_contra!
      have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at h
      rw [h] at hx17
      have ht := (show Nat.Prime 17 by decide).dvd_of_dvd_pow hx17
      exact (by decide : ¬ 17 ∣ 2) ht
    rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | hj3
    · by_cases hk9 : k ≤ 9
      · left
        have he : x = 2^k * 17 - 1 := by simpa [pow_one] using congrArg (fun v : ℕ => v - 1) h
        subst x
        interval_cases k <;> first | (norm_num [U]; done) | (exfalso; norm_num at hxprime)
      · right; left
        refine ⟨k-9, by omega, ?_⟩
        rw [h, pow_one]
        have he : k = (k-9)+9 := by omega
        conv_lhs => rw [he, pow_add]
        ring
    · by_cases hk5 : k ≤ 5
      · left
        have he : x = 2^k * 17^2 - 1 := by simpa using congrArg (fun v : ℕ => v - 1) h
        subst x
        interval_cases k <;> first | (norm_num [U]; done) | (exfalso; norm_num at hxprime)
      · right; right; left
        refine ⟨k-5, by omega, ?_⟩
        rw [h]
        have he : k = (k-5)+5 := by omega
        conv_lhs => rw [he, pow_add]
        ring
    · exact Or.inr (Or.inr (Or.inr ⟨k,j,hk,hj3,h⟩))
  have nonneg (x : ℕ) (hx : x ∈ E) := (bounds x (Finset.mem_filter.mp hx).1).1
  have envelope (T : Finset ℕ) (ht : T ⊆ E) :
      ∏ x ∈ T, w x ≤ ∏ x ∈ T, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => nonneg x (ht hx))
      (fun x hx => (bounds x (Finset.mem_filter.mp (ht hx)).1).2)
  apply cover_product (A := (· ∈ U)) (B := fun x => A x ∨ B x ∨ C x)
    (Finset.prod_nonneg (fun x hx => (zero_le_one.trans (hw x hx)))) nonneg shape
  · intro T ht hT
    exact Finset.prod_le_prod_of_subset_of_one_le (fun {_} hx => hT _ hx)
      (fun x hx => nonneg x (ht hx)) (fun x hx _ => hw x hx)
  · intro T ht hT
    apply cover_product (A := A) (B := fun x => B x ∨ C x) (by norm_num)
      (fun x hx => nonneg x (ht hx)) hT
    · intro V hv hV
      exact (envelope V (hv.trans ht)).trans (by
        exact (fiber_bound (u := 8704) (by decide) V hV).trans (by norm_num))
    · intro V hv hV
      apply cover_product (A := B) (B := C) (by norm_num) (fun x hx => nonneg x (ht (hv hx))) hV
      · intro W hs hW
        exact (envelope W ((hs.trans hv).trans ht)).trans (by
          exact (fiber_bound (u := 9248) (by decide) W hW).trans (by norm_num))
      · intro W hs hW
        exact (envelope W ((hs.trans hv).trans ht)).trans (by
          exact (zleaf_bound (z := 17) (by decide) 3 (by decide) W hW).trans (by norm_num))

/-- For a fixed edge c | p+1, check the short multipliers. The alternative
bound c*M-1 handles every larger multiplier independently of the size of n. -/
lemma edge_candidates {c p M : ℕ} {allowed forbidden smaller : Finset ℕ}
    (hp : p.Prime) (hd : c ∣ p+1) (hsq : ¬ c*c ∣ p+1)
    (hp0 : p ∉ forbidden) (hf : ∀ d ∈ forbidden, ¬d ∣ p+1)
    (hl : ∀ d ∈ smaller, d ∣ p+1 → c ≤ d)
    (cert : ∀ i : Fin M, let v := c*(i : ℕ)-1
      v.Prime → v ∉ forbidden → ¬ c*c ∣ v+1 →
      (∀ d ∈ forbidden, ¬ d ∣ v+1) → (∀ d ∈ smaller, d ∣ v+1 → c ≤ d) → v ∈ allowed) :
    p ∈ allowed ∨ c*M-1 ≤ p := by
  obtain ⟨k, hk⟩ := hd
  by_cases h : k < M
  · left
    have hval : c*k-1 = p := by omega
    have hcert := cert ⟨k,h⟩
    change (c*k-1).Prime → c*k-1 ∉ forbidden → ¬ c*c ∣ (c*k-1)+1 →
      (∀ d ∈ forbidden, ¬d ∣ (c*k-1)+1) →
      (∀ d ∈ smaller, d ∣ (c*k-1)+1 → c ≤ d) → c*k-1 ∈ allowed at hcert
    rw [hval] at hcert
    exact hcert hp hp0 hsq hf hl
  · right
    have := Nat.mul_le_mul_left c (show M ≤ k by omega)
    omega

/-- Recheck a table using small divisibility witnesses. A proper divisor
certifies compositeness, so no primality search is needed for the table. -/
private lemma edge_table {c M : ℕ} {allowed forbidden smaller : Finset ℕ}
    (check : ∀ i : Fin M, let v := c*(i : ℕ)-1
      v ∈ allowed ∨ v ∈ forbidden ∨ c*c ∣ v+1 ∨
      (∃ d ∈ forbidden, d ∣ v+1) ∨ (∃ d ∈ smaller, d ∣ v+1 ∧ d < c) ∨
      v < 2 ∨ ∃ d ∈ ({2,3,5,7,11,17} : Finset ℕ), d ∣ v ∧ 1 < d ∧ d < v) :
    ∀ i : Fin M, let v := c*(i : ℕ)-1
      v.Prime → v ∉ forbidden → ¬ c*c ∣ v+1 →
      (∀ d ∈ forbidden, ¬ d ∣ v+1) → (∀ d ∈ smaller, d ∣ v+1 → c ≤ d) →
      v ∈ allowed := by
  intro i
  dsimp only
  intro hp hf hsq hnone least
  rcases check i with keep | banned | square | ⟨d, hd, dv⟩ | ⟨d, hd, dv, lt⟩ |
    tiny | ⟨d, _, dv, h1, hlt⟩
  · exact keep
  · exact (hf banned).elim
  · exact (hsq square).elim
  · exact (hnone d hd dv).elim
  · exact (lt.not_ge (least d hd dv)).elim
  · exact (tiny.not_ge hp.two_le).elim
  · rcases hp.eq_one_or_self_of_dvd d dv with h | h <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
/-- If 37 is absent, the equality of abundancies requires 67 and at least
one of 127 and 271. The conclusion also holds without any congruences on a or e. -/
private lemma sparse_impossible {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 11 ≤ a) (he : 4 ≤ e) (h5 : 5 ∈ P) (h19 : 19 ∈ P)
    (h13 : 13 ∉ P) (h31 : 31 ∉ P) (h37 : 37 ∉ P)
    (mode : Bool) (h67 : mode = false → 67 ∉ P)
    (h127 : mode = true → 127 ∉ P) (h271 : mode = true → 271 ∉ P) : False := by
  classical
  have hK : ∀ d : ℕ, d.Prime → d ∣ 17^e → d ∈ ({17} : Finset ℕ) :=
    fun d hd h => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hd (by decide)).mp (hd.dvd_of_dvd_pow h))
  obtain ⟨close, _, unique, _, _, sqfree, _, _⟩ := facts hP hK E
  have h11 : 11 ∉ P := fun h => by
    have := unique 3 (by decide) (by decide) (by decide) 11 h 5 h5 (by decide) (by decide)
    omega
  let forbidden : Finset ℕ := {11, 13, 31, 37}
  let smaller : Finset ℕ := {3, 5, 7, 11, 13, 19, 23, 29, 31}
  have hblocked (d : ℕ) (hd : d ∈ forbidden) : d ∉ P := by
    simp only [forbidden, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> assumption
  have forbPrime : ∀ d ∈ forbidden, d.Prime ∧ d ≠ 2 ∧ d ∉ ({17} : Finset ℕ) := by decide
  have smallPrime : ∀ d ∈ smaller, d.Prime ∧ d ≠ 2 ∧ d ∉ ({17} : Finset ℕ) := by decide
  have candidates (c p M : ℕ) (S : Finset ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc17 : c ∉ ({17} : Finset ℕ))
      (hp : p ∈ P) (hd : c ∣ p+1)
      (least : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p+1 → c ≤ d)
      (cert : ∀ i : Fin M, let v := c*(i : ℕ)-1
        v.Prime → v ∉ forbidden → ¬ c*c ∣ v+1 → (∀ d ∈ forbidden, ¬d ∣ v+1) →
        (∀ d ∈ smaller, d ∣ v+1 → c ≤ d) → v ∈ S) : p ∈ S ∨ c*M-1 ≤ p := by
    apply edge_candidates (hP p hp).1 hd (sqfree c hc hc2 hc17 p hp)
      (fun h => hblocked p h hp) (fun d hfd hdv => ?_) (fun d hsd hdv => ?_) cert
    · obtain ⟨hpr,h2,h17⟩ := forbPrime d hfd
      exact hblocked d hfd (close d hpr h2 h17 p hp hdv)
    · obtain ⟨hpr,h2,h17⟩ := smallPrime d hsd
      exact least d hpr h2 h17 hdv
  let w151 : ℚ := (152/151)*(4077/4075)
  let w19 : ℚ := (20/19)*w151
  let w5 : ℚ := (6/5)*w19
  let w223 : ℚ := (224/223)*(1784/1782)
  let β (p : ℕ) : ℚ :=
    if p = 3 then (4/3)*w5 else if p = 5 then w5 else
    if p = 7 then (8/7)*w223 else if p = 19 then w19 else
    if p = 31 then 1 else if p = 67 then (if mode then (68/67)*(2144/2142) else 1) else
    if p = 127 then (if mode then 1 else (128/127)*(4064/4062)) else
    if p = 151 then w151 else if p = 223 then w223 else
    if p = 271 then (if mode then 1 else 272/270) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have bounds (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
    by_cases e3 : p = 3
    · subst p
      norm_num [β, w5, w19, w151, w223]
    by_cases e5 : p = 5
    · subst p
      norm_num [β, w5, w19, w151, w223]
    by_cases e7 : p = 7
    · subst p
      norm_num [β, w5, w19, w151, w223]
    by_cases e19 : p = 19
    · subst p
      norm_num [β, w5, w19, w151, w223]
    by_cases e31 : p = 31
    · subst p
      exact (h31 hp).elim
    by_cases e67 : p = 67
    · subst p
      cases mode
      · exact (h67 rfl hp).elim
      · norm_num [β, w5, w19, w151, w223]
    by_cases e127 : p = 127
    · subst p
      cases mode
      · norm_num [β, w5, w19, w151, w223]
      · exact (h127 rfl hp).elim
    by_cases e151 : p = 151
    · subst p
      norm_num [β, w5, w19, w151, w223]
    by_cases e223 : p = 223
    · subst p
      norm_num [β, w5, w19, w151, w223]
    by_cases e271 : p = 271
    · subst p
      cases mode
      · norm_num [β, w5, w19, w151, w223]
      · exact (h271 rfl hp).elim
    simp only [β, if_neg e3, if_neg e5, if_neg e7, if_neg e19, if_neg e31, if_neg e67, if_neg e127, if_neg e151, if_neg e223, if_neg e271]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have edge : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p+1 → c ≤ d) →
      β c ≠ ((c : ℚ)+1)/((c : ℚ)-1) → (1+1/(c : ℚ))*β p ≤ β c := by
    intro p hp c hc hd least changed
    have hb := (bounds p hp).2
    by_cases e3 : c = 3
    · subst c
      have eq := unique 3 (by decide) (by decide) (by decide) p hp 5 h5 hd (by decide)
      subst p
      norm_num [β, w5, w19, w151, w223]
    by_cases e5 : c = 5
    · subst c
      have eq := unique 5 (by decide) (by decide) (by decide) p hp 19 h19 hd (by decide)
      subst p
      norm_num [β, w5, w19, w151, w223]
    by_cases e7 : c = 7
    · subst c
      obtain hnear | hfar := candidates 7 p 58 {223} (by decide) (by decide) (by decide) hp hd least (edge_table (by decide +kernel))
      · have eq : p = 223 := Finset.mem_singleton.mp hnear
        subst p
        norm_num [β, w5, w19, w151, w223]
      · exact far_step (c := 7) (N := 405) (by decide) hfar hb (by norm_num [β, w5, w19, w151, w223])
    by_cases e19 : c = 19
    · subst c
      obtain hnear | hfar := candidates 19 p 27 {151} (by decide) (by decide) (by decide) hp hd least (edge_table (by decide +kernel))
      · have eq : p = 151 := Finset.mem_singleton.mp hnear
        subst p
        norm_num [β, w5, w19, w151, w223]
      · exact far_step (c := 19) (N := 512) (by decide) hfar hb (by norm_num [β, w5, w19, w151, w223])
    by_cases e31 : c = 31
    · subst c
      exact (h31 hc).elim
    by_cases e67 : c = 67
    · subst c
      by_cases hm : mode = true
      · subst mode
        obtain hnear | hfar := candidates 67 p 32 ∅ (by decide) (by decide) (by decide) hp hd least (edge_table (by decide +kernel))
        · exact (Finset.notMem_empty _ hnear).elim
        · exact far_step (c := 67) (N := 2143) (by decide) hfar hb (by norm_num [β, w5, w19, w151, w223])
      · exact (h67 (by cases mode <;> first | rfl | exact False.elim (hm rfl)) hc).elim
    by_cases e127 : c = 127
    · subst c
      by_cases hm : mode = false
      · subst mode
        obtain hnear | hfar := candidates 127 p 32 ∅ (by decide) (by decide) (by decide) hp hd least (edge_table (by decide +kernel))
        · exact (Finset.notMem_empty _ hnear).elim
        · exact far_step (c := 127) (N := 4063) (by decide) hfar hb (by norm_num [β, w5, w19, w151, w223])
      · exact (h127 (by cases mode <;> first | rfl | exact False.elim (hm rfl)) hc).elim
    by_cases e151 : c = 151
    · subst c
      obtain hnear | hfar := candidates 151 p 27 ∅ (by decide) (by decide) (by decide) hp hd least (edge_table (by decide +kernel))
      · exact (Finset.notMem_empty _ hnear).elim
      · exact far_step (c := 151) (N := 4076) (by decide) hfar hb (by norm_num [β, w5, w19, w151, w223])
    by_cases e223 : c = 223
    · subst c
      obtain hnear | hfar := candidates 223 p 8 ∅ (by decide) (by decide) (by decide) hp hd least (edge_table (by decide +kernel))
      · exact (Finset.notMem_empty _ hnear).elim
      · exact far_step (c := 223) (N := 1783) (by decide) hfar hb (by norm_num [β, w5, w19, w151, w223])
    by_cases e271 : c = 271
    · subst c
      cases mode
      · exact (changed (by norm_num [β])).elim
      · exact (h271 rfl hc).elim
    exact (changed (by simp only [β, if_neg e3, if_neg e5, if_neg e7, if_neg e19, if_neg e31, if_neg e67, if_neg e127, if_neg e151, if_neg e223, if_neg e271])).elim
  let Z : ℚ := (∏ x ∈ ({67, 271, 577, 1087, 2311} : Finset ℕ), β x) *
    ((8704/8702) * ((9248/9246) * (4913/4910)))
  have small : ∀ x ∈ ({67, 271, 577, 1087, 2311} : Finset ℕ), 1 ≤ β x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> cases mode <;> norm_num [β, w5, w19, w151, w223]
  have Zpos : 0 ≤ Z := by
    dsimp only [Z]
    apply mul_nonneg (Finset.prod_nonneg (fun x hx => zero_le_one.trans (small x hx))) (by norm_num)
  refine weights_close_gen hP E ha he β bounds edge ?_ Z Zpos ?_ ?_
  · cases mode <;> norm_num [β, w5, w19, w151, w223]
  · intro L sub leaf
    exact leaf_seventeen (fun p hp => hP p (sub hp)) leaf (fun p hp =>
      ⟨(show (0 : ℚ) ≤ 1+1/(p : ℚ) by positivity).trans (bounds p (sub hp)).1, (bounds p (sub hp)).2⟩) small
  · cases mode <;> norm_num [Z, β, w5, w19, w151, w223, Finset.prod_insert, Finset.prod_singleton]

/-- A fixed set of simple odd prime factors spends a calculable fraction of
the total abundancy. Any additional simple factor must exceed the threshold. -/
lemma component_gap {a e z B : ℕ} {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2^a+1)*(1+z^e)*∏ p ∈ P, (p+1) = 2^(a+1)*z^e*∏ p ∈ P, p)
    (hS : S ⊆ P)
    (crit : 2 ≤ (1+1/(B : ℚ))*∏ q ∈ S, (1+1/(q : ℚ))) :
    ∀ p ∈ P, p ∉ S → B < p := by
  classical
  intro p hp hn
  by_contra! hs
  have hpos : 0 < (p : ℚ) := by exact_mod_cast (hP p hp).1.pos
  have hle : (p : ℚ) ≤ B := by exact_mod_cast hs
  apply lower_kill hP hz E (S := insert p S) (Finset.insert_subset hp hS)
  rw [Finset.prod_insert hn]
  exact crit.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (one_div_le_one_div_of_le hpos hle) 1)
    (Finset.prod_nonneg fun _ _ => by positivity))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
/-- Structural restriction with only size assumptions on the two exponents.
In the 37 branch a second source for 19 is impossible. If both 127 and 271
also occur, the strict abundancy bound creates a gap through 8051. -/
theorem forced_prime_alternatives {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ha : 11 ≤ padicValNat 2 n) (he : 4 ≤ n.factorization 17)
    (h19n : 19 ∣ n) (h13n : ¬13 ∣ n) (h31n : ¬31 ∣ n) :
    (37 ∣ n ∧ ¬67 ∣ n ∧ ¬151 ∣ n ∧
      (∀ p ∈ n.primeFactors, p ∉ ({2,17,3,5,7,19,37} : Finset ℕ) → 85 < p) ∧
      (127 ∣ n → 271 ∣ n → ∀ p ∈ n.primeFactors,
        p ∉ ({2,17,3,5,7,19,37,127,271} : Finset ℕ) → 8051 < p)) ∨
    (67 ∣ n ∧ ¬37 ∣ n ∧ (127 ∣ n ∨ 271 ∣ n)) := by
  classical
  have hz : Nat.Prime 17 := by decide
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hrep
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  have in_n {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2.1
  have in_P (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using h17⟩
  have hK : ∀ d : ℕ, d.Prime → d ∣ 17^n.factorization 17 → d ∈ ({17} : Finset ℕ) :=
    fun d hd h => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hd hz).mp (hd.dvd_of_dvd_pow h))
  obtain ⟨close, _, unique, _⟩ := facts hP hK E
  have h19 : 19 ∈ P := in_P _ (by decide) (by decide) (by decide) h19n
  have h5 : 5 ∈ P := close 5 (by decide) (by decide) (by decide) 19 h19 (by decide)
  have h3 : 3 ∈ P := close 3 (by decide) (by decide) (by decide) 5 h5 (by decide)
  have h7 : 7 ∈ P := seven_mem hP E ha he
  have h13 : 13 ∉ P := fun hp => h13n (in_n hp)
  have h31 : 31 ∉ P := fun hp => h31n (in_n hp)
  by_cases h37 : 37 ∈ P
  · left
    have gap (S : Finset ℕ) (B : ℕ) (hS : S ⊆ P)
        (crit : 2 ≤ (1+1/(B : ℚ))*∏ q ∈ S, (1+1/(q : ℚ))) :
        ∀ p ∈ n.primeFactors, p ∉ insert 2 (insert 17 S) → B < p := by
      intro p hp hnot
      simp only [Finset.mem_insert, not_or] at hnot
      have hm := Nat.mem_primeFactors.mp hp
      exact component_gap hP hz E hS crit p (in_P _ hm.1 hnot.1 hnot.2.1 hm.2.1) hnot.2.2
    have sub : ({3,5,7,19,37} : Finset ℕ) ⊆ P := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
    have gap85 := gap _ 85 sub (by norm_num [Finset.prod_insert, Finset.prod_singleton])
    have ex67 : ¬67 ∣ n := by
      intro hd
      have hp := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 67), hd, h.2.ne'⟩
      exact (by decide : ¬85 < 67) (gap85 67 hp (by decide))
    have ex151 : ¬151 ∣ n := by
      intro hd
      have := unique 19 (by decide) (by decide) (by decide) 37 h37 151
        (in_P 151 (by decide) (by decide) (by decide) hd) (by decide) (by decide)
      omega
    refine ⟨in_n h37, ex67, ex151, gap85, ?_⟩
    intro h127 h271
    have hp127 := in_P 127 (by decide) (by decide) (by decide) h127
    have hp271 := in_P 271 (by decide) (by decide) (by decide) h271
    apply gap ({3,5,7,19,37,127,271} : Finset ℕ) 8051
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · norm_num [Finset.prod_insert, Finset.prod_singleton]
  · right
    have in67 : 67 ∈ P := by
      by_contra hn
      exact sparse_impossible hP E ha he h5 h19 h13 h31 h37 false (fun _ => hn) (by simp) (by simp)
    refine ⟨in_n in67, fun hd => h37 (in_P 37 (by decide) (by decide) (by decide) hd), ?_⟩
    by_contra! hno
    exact sparse_impossible hP E ha he h5 h19 h13 h31 h37 true (by simp)
      (fun _ hp => hno.1 (in_n hp)) (fun _ hp => hno.2 (in_n hp))


def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → ¬ 13 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 139 ≤ p ∧ 7 ∣ p + 1) →
    19 ∣ n → ¬ 31 ∣ n →
    37 ∣ n → ¬67 ∣ n → ¬151 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2,17,3,5,7,19,37} : Finset ℕ) → 85 < p) →
    (127 ∣ n → 271 ∣ n → ∀ p ∈ n.primeFactors,
      p ∉ ({2,17,3,5,7,19,37,127,271} : Finset ℕ) → 8051 < p) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → ¬ 13 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 139 ≤ p ∧ 7 ∣ p + 1) →
    19 ∣ n → ¬ 31 ∣ n →
    67 ∣ n → ¬37 ∣ n → (127 ∣ n ∨ 271 ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 10 (max A B), ?_⟩
  intro n h hrep he ha cop h7 h5 h13 hs h19 h31 _
  by_cases low : padicValNat 2 n ≤ 10
  · exact low.trans (le_max_left _ _)
  have hz : Nat.Prime 17 := by decide
  have he2 := (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hrep 17).mpr rfl).2.2
  have hd := Nat.dvd_of_mod_eq_zero he
  have h256 := Nat.le_of_dvd (show 0 < n.factorization 17 by omega) hd
  rcases forced_prime_alternatives h hrep (by omega) (by omega) h19 h13 h31 with hleft | hright
  · obtain ⟨h37, ex67, ex151, gap, wide⟩ := hleft
    have := hA n h hrep he ha cop h7 h5 h13 hs h19 h31 h37 ex67 ex151 gap wide
    omega
  · obtain ⟨h67, ex37, pick⟩ := hright
    have := hB n h hrep he ha cop h7 h5 h13 hs h19 h31 h67 ex37 pick
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1_H2_R1
