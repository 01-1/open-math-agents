import OMAStatements.S_oeis_a386671

/-!
Proof of OEIS A386671 (`OMA.S_oeis_a386671.main`).

We prove all four conjuncts elementarily:
1. **Prime factors `≡ 1 (mod 4)`**: For any primitive segment `(a, b)` with `a² + b² = k²` and
   `gcd(a, b) = 1`, no prime `p ∣ k` can be `2` (else `a² + b² ≡ 0 (mod 4)` forces `2 ∣ a, b`) or
   `≡ 3 (mod 4)` (else `(a b⁻¹)² ≡ -1 (mod p)` in `ZMod p`, impossible).
2. **Even walk length**: Every primitive segment `(a, b)` has `a + b` odd (both even contradicts
   `gcd(a, b) = 1`; both odd gives `a² + b² ≡ 2 (mod 4)`). Summing `v.1 + v.2` over a closed walk
   `l` yields `0 ≡ l.length (mod 2)`.
3. **Length at least `6`**: Since `l ≠ []` and `Even l.length`, it suffices to rule out lengths `2`
   and `4`. Length `2` forces `v₂ = -v₁`, hence `Congr v₁ v₂`. Length `4` forms a closed
   equilateral quadrilateral (`v₁ + v₂ + v₃ + v₄ = 0`, `|vᵢ|² = k²`), i.e. a rhombus: algebraic
   orthogonality of `v₁ - v₂` and `v₃ - v₄` to `v₁ + v₂ = -(v₃ + v₄)` and equal squared lengths
   force `v₁ - v₂ = ±(v₃ - v₄)`, so `v₁ = -v₃` or `v₁ = -v₄`, contradicting noncongruence.
4. **At least `4` distinct prime factors**: Fix a reference segment `(a₀, b₀)` and a prime
   `p₀ ∣ k`. For every segment `(a, b)` of length `k`, `(a b₀ - b a₀)(a b₀ + b a₀) = k²(a² - a₀²)`,
   and for each odd prime `p ∣ k` with `pᵉ ∥ k`, `p` cannot divide both factors, so `p^(2e)` divides
   exactly one of `a b₀ ± b a₀`. Swapping `(a, b)` to `(b, a)` flips the sign at every prime, so we
   can normalize each segment in `l` to satisfy `p₀^(2e₀) ∣ a b₀ - b a₀` and record its signs on the
   remaining `r - 1` primes in `k.primeFactors.erase p₀`. Two segments with identical signs satisfy
   `k² ∣ a₁ b₂ - b₁ a₂` with `|a₁ b₂ - b₁ a₂| < k²`, hence `a₁ b₂ = b₁ a₂` and `Congr`. Thus
   `6 ≤ l.length ≤ 2^(r - 1)`, forcing `r ≥ 4`.
-/

namespace OMA.P_oeis_a386671

open OMA.S_oeis_a386671

lemma congr_refl (v : ℤ × ℤ) : Congr v v := Or.inl ⟨rfl, rfl⟩

lemma congr_symm {v w : ℤ × ℤ} (h : Congr v w) : Congr w v := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

lemma congr_of_neg {v w : ℤ × ℤ} (h1 : v.1 = -w.1) (h2 : v.2 = -w.2) : Congr v w := by
  left
  simp [h1, h2]

lemma isSeg_pos_k {k : ℕ} {v : ℤ × ℤ} (hv : IsSeg k v) : 0 < k := by
  rcases hv with ⟨hsq, ha, _, _⟩
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  have : v.1 ^ 2 > 0 := sq_pos_of_ne_zero ha
  have : v.2 ^ 2 ≥ 0 := sq_nonneg v.2
  simp at hsq
  linarith

lemma isSeg_odd_sum {k : ℕ} {v : ℤ × ℤ} (hv : IsSeg k v) : (v.1 + v.2) % 2 = 1 := by
  rcases hv with ⟨hsq, _, _, hgcd⟩
  have hnot_both_even : ¬ (v.1 % 2 = 0 ∧ v.2 % 2 = 0) := by
    rintro ⟨h1, h2⟩
    have hd1 : (2 : ℤ) ∣ v.1 := Int.dvd_of_emod_eq_zero h1
    have hd2 : (2 : ℤ) ∣ v.2 := Int.dvd_of_emod_eq_zero h2
    have h2 : 2 ∣ Int.gcd v.1 v.2 := by
      rw [Int.gcd_def]
      exact Nat.dvd_gcd (Int.natCast_dvd.mp hd1) (Int.natCast_dvd.mp hd2)
    rw [hgcd] at h2
    omega
  have hnot_both_odd : ¬ (v.1 % 2 = 1 ∧ v.2 % 2 = 1) := by
    rintro ⟨h1, h2⟩
    have hsq1 : v.1 ^ 2 % 4 = 1 := by
      have : v.1 = 2 * (v.1 / 2) + 1 := by omega
      rw [this]
      ring_nf
      omega
    have hsq2 : v.2 ^ 2 % 4 = 1 := by
      have : v.2 = 2 * (v.2 / 2) + 1 := by omega
      rw [this]
      ring_nf
      omega
    have hksq : ((k : ℤ) ^ 2) % 4 = 0 ∨ ((k : ℤ) ^ 2) % 4 = 1 := by
      have hkmod : (k : ℤ) % 2 = 0 ∨ (k : ℤ) % 2 = 1 := by omega
      rcases hkmod with h | h
      · left
        have : (k : ℤ) = 2 * ((k : ℤ) / 2) := by omega
        rw [this]; ring_nf; omega
      · right
        have : (k : ℤ) = 2 * ((k : ℤ) / 2) + 1 := by omega
        rw [this]; ring_nf; omega
    omega
  omega

lemma sq_mod_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hx with h | h
  · left
    have hq : x = 2 * (x / 2) := by omega
    rw [hq]; ring_nf; omega
  · right
    have hq : x = 2 * (x / 2) + 1 := by omega
    rw [hq]; ring_nf; omega

lemma isSeg_prime_mod_four {k p : ℕ} {v : ℤ × ℤ} (hv : IsSeg k v)
    (hp : p.Prime) (hpk : p ∣ k) : p % 4 = 1 := by
  rcases hv with ⟨hsq, _, _, hgcd⟩
  have h2ne : p ≠ 2 := by
    intro hp2
    subst hp2
    have hk2 : (2 : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr hpk
    have hk4 : (4 : ℤ) ∣ (k : ℤ) ^ 2 := by
      rcases hk2 with ⟨c, hc⟩
      exact ⟨c ^ 2, by rw [hc]; ring⟩
    rw [← hsq] at hk4
    have hboth : v.1 % 2 = 0 ∧ v.2 % 2 = 0 := by
      have h1 := sq_mod_four v.1
      have h2 := sq_mod_four v.2
      have h40 : (v.1 ^ 2 + v.2 ^ 2) % 4 = 0 := Int.emod_eq_zero_of_dvd hk4
      have hsq10 : v.1 ^ 2 % 4 = 0 := by omega
      have hsq20 : v.2 ^ 2 % 4 = 0 := by omega
      constructor
      · by_contra ho
        have hq : v.1 = 2 * (v.1 / 2) + 1 := by omega
        rw [hq] at hsq10; ring_nf at hsq10; omega
      · by_contra ho
        have hq : v.2 = 2 * (v.2 / 2) + 1 := by omega
        rw [hq] at hsq20; ring_nf at hsq20; omega
    have h2 : 2 ∣ Int.gcd v.1 v.2 := by
      rw [Int.gcd_def]
      exact Nat.dvd_gcd (Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hboth.1))
        (Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hboth.2))
    rw [hgcd] at h2
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hcast : ((v.1 : ZMod p) ^ 2 + (v.2 : ZMod p) ^ 2) = 0 := by
    have h1 : ((v.1 ^ 2 + v.2 ^ 2 : ℤ) : ZMod p) = (((k : ℤ) ^ 2 : ℤ) : ZMod p) := by
      rw [hsq]
    have hk0 : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).mpr hpk
    push_cast at h1
    rw [hk0, zero_pow (by norm_num)] at h1
    exact h1
  have hbne : (v.2 : ZMod p) ≠ 0 := by
    intro hb0
    have ha0 : (v.1 : ZMod p) = 0 := by
      rw [hb0, zero_pow (by norm_num), add_zero] at hcast
      exact sq_eq_zero_iff.mp hcast
    have hd1 : (p : ℤ) ∣ v.1 := (ZMod.intCast_zmod_eq_zero_iff_dvd v.1 p).mp ha0
    have hd2 : (p : ℤ) ∣ v.2 := (ZMod.intCast_zmod_eq_zero_iff_dvd v.2 p).mp hb0
    have hpd : p ∣ Int.gcd v.1 v.2 := by
      rw [Int.gcd_def]
      exact Nat.dvd_gcd (Int.natCast_dvd.mp hd1) (Int.natCast_dvd.mp hd2)
    rw [hgcd] at hpd
    exact hp.not_dvd_one hpd
  have hex : IsSquare (-1 : ZMod p) := by
    refine ⟨(v.1 : ZMod p) * (v.2 : ZMod p)⁻¹, ?_⟩
    rw [← sq, mul_pow, inv_pow]
    have hb2 : (v.2 : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hbne
    have hsq_eq : (v.1 : ZMod p) ^ 2 = -((v.2 : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left hcast
    rw [hsq_eq, neg_mul, mul_inv_cancel₀ hb2]
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hex
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2ne
  omega

lemma sum_mod_two_of_all_odd (l : List (ℤ × ℤ)) (h : ∀ v ∈ l, (v.1 + v.2) % 2 = 1) :
    ((l.map Prod.fst).sum + (l.map Prod.snd).sum) % 2 = (l.length : ℤ) % 2 := by
  induction l with
  | nil => simp
  | cons v t ih =>
    have hv := h v (List.mem_cons_self ..)
    have ht := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

lemma walk_even_length {k : ℕ} {l : List (ℤ × ℤ)} (hl : IsWalk k l) : Even l.length := by
  rcases hl with ⟨_, hseg, _, hsum1, hsum2⟩
  have hmod := sum_mod_two_of_all_odd l (fun v hv => isSeg_odd_sum (hseg v hv))
  rw [hsum1, hsum2] at hmod
  have hev : l.length % 2 = 0 := by omega
  exact Nat.even_iff.mpr hev

lemma walk_len_ne_two {k : ℕ} {l : List (ℤ × ℤ)} (hl : IsWalk k l) : l.length ≠ 2 := by
  intro hlen
  rcases hl with ⟨_, _, hpair, hsum1, hsum2⟩
  match l, hlen with
  | [v1, v2], _ =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum1 hsum2
    have hnc : ¬ Congr v1 v2 := by
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at hpair
      exact hpair.1
    exact hnc (congr_of_neg (by omega) (by omega))

lemma walk_len_ne_four {k : ℕ} {l : List (ℤ × ℤ)} (hl : IsWalk k l) : l.length ≠ 4 := by
  intro hlen
  rcases hl with ⟨_, hseg, hpair, hsum1, hsum2⟩
  match l, hlen with
  | [v1, v2, v3, v4], _ =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum1 hsum2
    have hs1 := (hseg v1 (by simp)).1
    have hs2 := (hseg v2 (by simp)).1
    have hs3 := (hseg v3 (by simp)).1
    have hs4 := (hseg v4 (by simp)).1
    have hnc12 : ¬ Congr v1 v2 := (List.pairwise_cons.mp hpair).1 v2 (by simp)
    have hnc13 : ¬ Congr v1 v3 := (List.pairwise_cons.mp hpair).1 v3 (by simp)
    have hnc14 : ¬ Congr v1 v4 := (List.pairwise_cons.mp hpair).1 v4 (by simp)
    set s1 : ℤ := v1.1 + v2.1
    set s2 : ℤ := v1.2 + v2.2
    have hs34_1 : v3.1 + v4.1 = -s1 := by omega
    have hs34_2 : v3.2 + v4.2 = -s2 := by omega
    by_cases hs : s1 = 0 ∧ s2 = 0
    · exact hnc12 (congr_of_neg (by omega) (by omega))
    · set d1 : ℤ := v1.1 - v2.1
      set d2 : ℤ := v1.2 - v2.2
      set e1 : ℤ := v3.1 - v4.1
      set e2 : ℤ := v3.2 - v4.2
      have hort1 : d1 * s1 + d2 * s2 = 0 := by
        linear_combination hs1 - hs2
      have hort2 : e1 * s1 + e2 * s2 = 0 := by
        linear_combination -(hs3 - hs4) + e1 * hs34_1 + e2 * hs34_2
      have hcross : d1 * e2 - d2 * e1 = 0 := by
        have hmul1 : (d1 * e2 - d2 * e1) * s1 = 0 := by
          linear_combination e2 * hort1 - d2 * hort2
        have hmul2 : (d1 * e2 - d2 * e1) * s2 = 0 := by
          linear_combination -e1 * hort1 + d1 * hort2
        rcases not_and_or.mp hs with hs1ne | hs2ne
        · exact (mul_eq_zero.mp hmul1).resolve_right hs1ne
        · exact (mul_eq_zero.mp hmul2).resolve_right hs2ne
      have hnorm : d1 ^ 2 + d2 ^ 2 = e1 ^ 2 + e2 ^ 2 := by
        linear_combination 2 * hs1 + 2 * hs2 - 2 * hs3 - 2 * hs4 +
          (v3.1 + v4.1 - s1) * hs34_1 + (v3.2 + v4.2 - s2) * hs34_2
      have hlag : (d1 * e1 + d2 * e2) ^ 2 + (d1 * e2 - d2 * e1) ^ 2 =
          (d1 ^ 2 + d2 ^ 2) * (e1 ^ 2 + e2 ^ 2) := by ring
      rw [hcross, zero_pow (by norm_num), add_zero, ← hnorm] at hlag
      have hdot : d1 * e1 + d2 * e2 = d1 ^ 2 + d2 ^ 2 ∨
                  d1 * e1 + d2 * e2 = -(d1 ^ 2 + d2 ^ 2) := by
        have : (d1 * e1 + d2 * e2 - (d1 ^ 2 + d2 ^ 2)) *
               (d1 * e1 + d2 * e2 + (d1 ^ 2 + d2 ^ 2)) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      rcases hdot with hpos | hneg
      · have hdiff : (d1 - e1) ^ 2 + (d2 - e2) ^ 2 = 0 := by
          linear_combination -hnorm - 2 * hpos
        have hde1 : d1 = e1 := by
          have : (d1 - e1) ^ 2 = 0 := by linarith [sq_nonneg (d1 - e1), sq_nonneg (d2 - e2)]
          have : d1 - e1 = 0 := sq_eq_zero_iff.mp this
          omega
        have hde2 : d2 = e2 := by
          have : (d2 - e2) ^ 2 = 0 := by linarith [sq_nonneg (d1 - e1), sq_nonneg (d2 - e2)]
          have : d2 - e2 = 0 := sq_eq_zero_iff.mp this
          omega
        exact hnc14 (congr_of_neg (by omega) (by omega))
      · have hsum_de : (d1 + e1) ^ 2 + (d2 + e2) ^ 2 = 0 := by
          linear_combination -hnorm + 2 * hneg
        have hde1 : d1 = -e1 := by
          have : (d1 + e1) ^ 2 = 0 := by linarith [sq_nonneg (d1 + e1), sq_nonneg (d2 + e2)]
          have : d1 + e1 = 0 := sq_eq_zero_iff.mp this
          omega
        have hde2 : d2 = -e2 := by
          have : (d2 + e2) ^ 2 = 0 := by linarith [sq_nonneg (d1 + e1), sq_nonneg (d2 + e2)]
          have : d2 + e2 = 0 := sq_eq_zero_iff.mp this
          omega
        exact hnc13 (congr_of_neg (by omega) (by omega))

lemma walk_length_ge_six {k : ℕ} {l : List (ℤ × ℤ)} (hl : IsWalk k l) : 6 ≤ l.length := by
  have hev := walk_even_length hl
  have hne0 : l.length ≠ 0 := by
    intro h0
    exact hl.1 (List.eq_nil_of_length_eq_zero h0)
  have hne2 := walk_len_ne_two hl
  have hne4 := walk_len_ne_four hl
  rcases hev with ⟨m, hm⟩
  omega

/-- Normalized positive legs `(a, b)` of a primitive segment of hypotenuse `k`. -/
def IsPosSeg (k : ℕ) (a b : ℕ) : Prop :=
  a ^ 2 + b ^ 2 = k ^ 2 ∧ 0 < a ∧ 0 < b ∧ Nat.Coprime a b

lemma isPosSeg_of_isSeg {k : ℕ} {v : ℤ × ℤ} (hv : IsSeg k v) :
    IsPosSeg k v.1.natAbs v.2.natAbs := by
  rcases hv with ⟨hsq, ha, hb, hgcd⟩
  refine ⟨?_, Int.natAbs_pos.mpr ha, Int.natAbs_pos.mpr hb, ?_⟩
  · zify
    simpa [sq_abs] using hsq
  · rwa [Nat.Coprime, ← Int.gcd_def]

lemma isPosSeg_swap {k a b : ℕ} (h : IsPosSeg k a b) : IsPosSeg k b a :=
  ⟨by linarith [h.1], h.2.2.1, h.2.1, h.2.2.2.symm⟩

lemma isPosSeg_lt {k a b : ℕ} (h : IsPosSeg k a b) : a < k ∧ b < k := by
  rcases h with ⟨hsq, ha, hb, _⟩
  constructor <;> nlinarith

lemma prime_not_dvd_leg {k p a b : ℕ} (h : IsPosSeg k a b) (hp : p.Prime) (hpk : p ∣ k) :
    ¬ p ∣ a ∧ ¬ p ∣ b := by
  rcases h with ⟨hsq, _, _, hcop⟩
  have hpk2 : p ∣ k ^ 2 := dvd_trans hpk (dvd_pow_self k (by norm_num))
  constructor
  · intro hpa
    have hpb2 : p ∣ b ^ 2 := by
      have : p ∣ a ^ 2 + b ^ 2 := hsq ▸ hpk2
      exact (Nat.dvd_add_right (dvd_trans hpa (dvd_pow_self a (by norm_num)))).mp this
    have hpb : p ∣ b := hp.dvd_of_dvd_pow hpb2
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
  · intro hpb
    have hpa2 : p ∣ a ^ 2 := by
      have : p ∣ a ^ 2 + b ^ 2 := hsq ▸ hpk2
      exact (Nat.dvd_add_left (dvd_trans hpb (dvd_pow_self b (by norm_num)))).mp this
    have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)

lemma prime_pow_dvd_diff_or_sum {k p a b a0 b0 : ℕ}
    (h1 : IsPosSeg k a b) (h0 : IsPosSeg k a0 b0)
    (hp : p.Prime) (hpk : p ∣ k) (hp2 : p ≠ 2) :
    ((p ^ (2 * k.factorization p) : ℕ) : ℤ) ∣ ((a : ℤ) * b0 - (b : ℤ) * a0) ∨
    ((p ^ (2 * k.factorization p) : ℕ) : ℤ) ∣ ((a : ℤ) * b0 + (b : ℤ) * a0) := by
  set e := k.factorization p
  have hpe : p ^ e ∣ k := Nat.ordProj_dvd k p
  have hp2e : p ^ (2 * e) ∣ k ^ 2 := by
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd hpe 2
  have hprod : ((a : ℤ) * b0 - (b : ℤ) * a0) * ((a : ℤ) * b0 + (b : ℤ) * a0) =
      (k : ℤ) ^ 2 * ((a : ℤ) ^ 2 - (a0 : ℤ) ^ 2) := by
    have hsq1 : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (k : ℤ) ^ 2 := by exact_mod_cast h1.1
    have hsq0 : (a0 : ℤ) ^ 2 + (b0 : ℤ) ^ 2 = (k : ℤ) ^ 2 := by exact_mod_cast h0.1
    linear_combination (a : ℤ) ^ 2 * hsq0 - (a0 : ℤ) ^ 2 * hsq1
  have hdvd_prod : p ^ (2 * e) ∣
      ((a : ℤ) * b0 - (b : ℤ) * a0).natAbs * ((a : ℤ) * b0 + (b : ℤ) * a0).natAbs := by
    rw [← Int.natAbs_mul, ← Int.natCast_dvd, hprod]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp2e) _
  by_cases hpd : p ∣ ((a : ℤ) * b0 - (b : ℤ) * a0).natAbs
  · left
    rw [Int.natCast_dvd]
    have hnot : ¬ p ∣ ((a : ℤ) * b0 + (b : ℤ) * a0).natAbs := by
      intro hpd2
      have hz1 : (p : ℤ) ∣ ((a : ℤ) * b0 - (b : ℤ) * a0) := Int.natCast_dvd.mpr hpd
      have hz2 : (p : ℤ) ∣ ((a : ℤ) * b0 + (b : ℤ) * a0) := Int.natCast_dvd.mpr hpd2
      have hsum : (p : ℤ) ∣ 2 * ((a : ℤ) * b0) := by
        have hadd := dvd_add hz1 hz2
        rwa [show ((a : ℤ) * b0 - (b : ℤ) * a0) + ((a : ℤ) * b0 + (b : ℤ) * a0) =
          2 * ((a : ℤ) * b0) by ring] at hadd
      have hnat : p ∣ 2 * (a * b0) := by
        exact Int.natCast_dvd_natCast.mp (by push_cast; exact hsum)
      have hcop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h =>
        hp2 (Nat.le_antisymm (Nat.le_of_dvd (by norm_num) h) hp.two_le)
      have hab0 : p ∣ a * b0 := hcop2.dvd_of_dvd_mul_left hnat
      rcases hp.dvd_mul.mp hab0 with hpa | hpb0
      · exact (prime_not_dvd_leg h1 hp hpk).1 hpa
      · exact (prime_not_dvd_leg h0 hp hpk).2 hpb0
    have hcop : Nat.Coprime (p ^ (2 * e)) ((a : ℤ) * b0 + (b : ℤ) * a0).natAbs :=
      (hp.coprime_iff_not_dvd.mpr hnot).pow_left _
    exact hcop.dvd_of_dvd_mul_right hdvd_prod
  · right
    rw [Int.natCast_dvd]
    have hcop : Nat.Coprime (p ^ (2 * e)) ((a : ℤ) * b0 - (b : ℤ) * a0).natAbs :=
      (hp.coprime_iff_not_dvd.mpr hpd).pow_left _
    exact hcop.dvd_of_dvd_mul_left hdvd_prod

lemma prime_pow_dvd_swap {k p a b a0 b0 : ℕ}
    (h0 : IsPosSeg k a0 b0) (hp : p.Prime) (hpk : p ∣ k)
    (hsum : ((p ^ (2 * k.factorization p) : ℕ) : ℤ) ∣ ((a : ℤ) * b0 + (b : ℤ) * a0)) :
    ((p ^ (2 * k.factorization p) : ℕ) : ℤ) ∣ ((b : ℤ) * b0 - (a : ℤ) * a0) := by
  set e := k.factorization p
  have hp2e : ((p ^ (2 * e) : ℕ) : ℤ) ∣ (k : ℤ) ^ 2 := by
    apply Int.natCast_dvd_natCast.mpr
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd k p) 2
  have hsq0 : (a0 : ℤ) ^ 2 + (b0 : ℤ) ^ 2 = (k : ℤ) ^ 2 := by exact_mod_cast h0.1
  have hid : ((b : ℤ) * b0 - (a : ℤ) * a0) * a0 =
      b0 * ((a : ℤ) * b0 + (b : ℤ) * a0) - a * (k : ℤ) ^ 2 := by
    linear_combination -((a : ℤ)) * hsq0
  have hdvd_mul : ((p ^ (2 * e) : ℕ) : ℤ) ∣ ((b : ℤ) * b0 - (a : ℤ) * a0) * a0 := by
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hsum _) (dvd_mul_of_dvd_right hp2e _)
  rw [Int.natCast_dvd] at hdvd_mul ⊢
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd_mul
  have hcop : Nat.Coprime (p ^ (2 * e)) a0 :=
    (hp.coprime_iff_not_dvd.mpr (prime_not_dvd_leg h0 hp hpk).1).pow_left _
  exact hcop.dvd_of_dvd_mul_right hdvd_mul

lemma prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (hcop : Set.Pairwise (s : Set ι) fun i j => Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : f a ∣ n := hdvd a (Finset.mem_insert_self a s)
    have h2 : (∏ i ∈ s, f i) ∣ n := ih (hcop.mono (Finset.subset_insert a s))
      (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    have hc : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi => hcop (Finset.mem_insert_self a s)
        (Finset.mem_insert_of_mem hi) (fun heq => ha (heq ▸ hi))
    exact hc.mul_dvd_of_dvd_of_dvd h1 h2

lemma eq_of_same_signs {k a1 b1 a2 b2 a0 b0 : ℕ}
    (h1 : IsPosSeg k a1 b1) (h2 : IsPosSeg k a2 b2) (h0 : IsPosSeg k a0 b0)
    (hprime_odd : ∀ p ∈ k.primeFactors, p ≠ 2)
    (hsame : ∀ p ∈ k.primeFactors,
      (((p ^ (2 * k.factorization p) : ℕ) : ℤ) ∣ ((a1 : ℤ) * b0 - (b1 : ℤ) * a0) ↔
       ((p ^ (2 * k.factorization p) : ℕ) : ℤ) ∣ ((a2 : ℤ) * b0 - (b2 : ℤ) * a0))) :
    a1 = a2 ∧ b1 = b2 := by
  have hkpos : 0 < k := by
    have := h0.1
    have := h0.2.1
    nlinarith
  have hdvd_each : ∀ p ∈ k.primeFactors,
      p ^ (2 * k.factorization p) ∣ ((a1 : ℤ) * b2 - (b1 : ℤ) * a2).natAbs := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hp_mem
    have hp2 : p ≠ 2 := hprime_odd p hp_mem
    set e := k.factorization p
    have hcop_b0 : Nat.Coprime (p ^ (2 * e)) b0 :=
      (hp.coprime_iff_not_dvd.mpr (prime_not_dvd_leg h0 hp hpk).2).pow_left _
    have hdvd_z : ((p ^ (2 * e) : ℕ) : ℤ) ∣ ((a1 : ℤ) * b2 - (b1 : ℤ) * a2) * b0 := by
      rcases prime_pow_dvd_diff_or_sum h1 h0 hp hpk hp2 with h1d | h1s
      · have h2d := (hsame p hp_mem).mp h1d
        have hid : ((a1 : ℤ) * b2 - (b1 : ℤ) * a2) * b0 =
            b2 * ((a1 : ℤ) * b0 - (b1 : ℤ) * a0) - b1 * ((a2 : ℤ) * b0 - (b2 : ℤ) * a0) := by
          ring
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_right h1d _) (dvd_mul_of_dvd_right h2d _)
      · by_cases h1d : ((p ^ (2 * e) : ℕ) : ℤ) ∣ ((a1 : ℤ) * b0 - (b1 : ℤ) * a0)
        · have h2d := (hsame p hp_mem).mp h1d
          have hid : ((a1 : ℤ) * b2 - (b1 : ℤ) * a2) * b0 =
              b2 * ((a1 : ℤ) * b0 - (b1 : ℤ) * a0) - b1 * ((a2 : ℤ) * b0 - (b2 : ℤ) * a0) := by
            ring
          rw [hid]
          exact dvd_sub (dvd_mul_of_dvd_right h1d _) (dvd_mul_of_dvd_right h2d _)
        · have h2nd : ¬ ((p ^ (2 * e) : ℕ) : ℤ) ∣ ((a2 : ℤ) * b0 - (b2 : ℤ) * a0) :=
            fun h2d => h1d ((hsame p hp_mem).mpr h2d)
          have h2s : ((p ^ (2 * e) : ℕ) : ℤ) ∣ ((a2 : ℤ) * b0 + (b2 : ℤ) * a0) :=
            (prime_pow_dvd_diff_or_sum h2 h0 hp hpk hp2).resolve_left h2nd
          have hid : ((a1 : ℤ) * b2 - (b1 : ℤ) * a2) * b0 =
              b2 * ((a1 : ℤ) * b0 + (b1 : ℤ) * a0) - b1 * ((a2 : ℤ) * b0 + (b2 : ℤ) * a0) := by
            ring
          rw [hid]
          exact dvd_sub (dvd_mul_of_dvd_right h1s _) (dvd_mul_of_dvd_right h2s _)
    rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hdvd_z
    exact hcop_b0.dvd_of_dvd_mul_right hdvd_z
  have hprod_eq : (∏ p ∈ k.primeFactors, p ^ (2 * k.factorization p)) = k ^ 2 := by
    have hprod_f : (∏ p ∈ k.primeFactors, p ^ k.factorization p) = k := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hkpos)
    calc
      (∏ p ∈ k.primeFactors, p ^ (2 * k.factorization p))
          = ∏ p ∈ k.primeFactors, (p ^ k.factorization p) ^ 2 := by
            refine Finset.prod_congr rfl fun p _ => ?_
            rw [mul_comm, pow_mul]
      _ = (∏ p ∈ k.primeFactors, p ^ k.factorization p) ^ 2 := by
            rw [Finset.prod_pow]
      _ = k ^ 2 := by rw [hprod_f]
  have hdvd_k2 : k ^ 2 ∣ ((a1 : ℤ) * b2 - (b1 : ℤ) * a2).natAbs := by
    rw [← hprod_eq]
    refine prod_dvd_of_pairwise_coprime k.primeFactors _ _ ?_ hdvd_each
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hlt : ((a1 : ℤ) * b2 - (b1 : ℤ) * a2).natAbs < k ^ 2 := by
    have ⟨ha1, hb1⟩ := isPosSeg_lt h1
    have ⟨ha2, hb2⟩ := isPosSeg_lt h2
    have h1p : (0 : ℤ) < (a1 : ℤ) * b2 := by
      have : (0 : ℤ) < a1 := by exact_mod_cast h1.2.1
      have : (0 : ℤ) < b2 := by exact_mod_cast h2.2.2.1
      positivity
    have h2p : (0 : ℤ) < (b1 : ℤ) * a2 := by
      have : (0 : ℤ) < b1 := by exact_mod_cast h1.2.2.1
      have : (0 : ℤ) < a2 := by exact_mod_cast h2.2.1
      positivity
    have h1l : (a1 : ℤ) * b2 < (k : ℤ) ^ 2 := by nlinarith
    have h2l : (b1 : ℤ) * a2 < (k : ℤ) ^ 2 := by nlinarith
    zify
    rw [abs_lt]
    constructor <;> linarith
  have hzero : ((a1 : ℤ) * b2 - (b1 : ℤ) * a2).natAbs = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd_k2 hlt
  have heq : a1 * b2 = b1 * a2 := by
    have hz : (a1 : ℤ) * b2 - (b1 : ℤ) * a2 = 0 := Int.natAbs_eq_zero.mp hzero
    exact_mod_cast sub_eq_zero.mp hz
  have hd12 : a1 ∣ a2 := h1.2.2.2.dvd_of_dvd_mul_left ⟨b2, by linarith⟩
  have hd21 : a2 ∣ a1 := h2.2.2.2.dvd_of_dvd_mul_left ⟨b1, by linarith⟩
  have ha_eq : a1 = a2 := Nat.dvd_antisymm hd12 hd21
  have hb_eq : b1 = b2 := by
    rw [ha_eq, mul_comm b1 a2] at heq
    exact (Nat.eq_of_mul_eq_mul_left h2.2.1 heq).symm
  exact ⟨ha_eq, hb_eq⟩

lemma walk_primeFactors_ge_four {k : ℕ} {l : List (ℤ × ℤ)} (hl : IsWalk k l) :
    4 ≤ k.primeFactors.card := by
  have hlen6 : 6 ≤ l.length := walk_length_ge_six hl
  have hne : l ≠ [] := hl.1
  have h0_lt : 0 < l.length := by omega
  let v0 : ℤ × ℤ := l[0]
  have hv0 : IsSeg k v0 := hl.2.1 v0 (List.getElem_mem h0_lt)
  have hp0_seg : IsPosSeg k v0.1.natAbs v0.2.natAbs := isPosSeg_of_isSeg hv0
  have hk_gt1 : 1 < k := by
    have ⟨ha, hb⟩ := isPosSeg_lt hp0_seg
    have := hp0_seg.2.1
    omega
  have hpf_ne : k.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpk, by omega⟩⟩
  obtain ⟨p0, hp0_mem⟩ := hpf_ne
  have hp0 : p0.Prime := Nat.prime_of_mem_primeFactors hp0_mem
  have hp0k : p0 ∣ k := Nat.dvd_of_mem_primeFactors hp0_mem
  have hprime_odd : ∀ p ∈ k.primeFactors, p ≠ 2 := by
    intro p hp_mem
    have hm4 := isSeg_prime_mod_four hv0 (Nat.prime_of_mem_primeFactors hp_mem)
      (Nat.dvd_of_mem_primeFactors hp_mem)
    omega
  set a0 := v0.1.natAbs
  set b0 := v0.2.natAbs
  let canon : ℤ × ℤ → ℕ × ℕ := fun v =>
    if ((p0 ^ (2 * k.factorization p0) : ℕ) : ℤ) ∣ ((v.1.natAbs : ℤ) * b0 - (v.2.natAbs : ℤ) * a0)
    then (v.1.natAbs, v.2.natAbs)
    else (v.2.natAbs, v.1.natAbs)
  have hcanon_seg : ∀ v ∈ l, IsPosSeg k (canon v).1 (canon v).2 := by
    intro v hv
    have hs := isPosSeg_of_isSeg (hl.2.1 v hv)
    dsimp only [canon]
    split_ifs
    · exact hs
    · exact isPosSeg_swap hs
  have hcanon_p0 : ∀ v ∈ l,
      ((p0 ^ (2 * k.factorization p0) : ℕ) : ℤ) ∣
        (((canon v).1 : ℤ) * b0 - ((canon v).2 : ℤ) * a0) := by
    intro v hv
    have hs := isPosSeg_of_isSeg (hl.2.1 v hv)
    dsimp only [canon]
    split_ifs with h
    · exact h
    · have hsum := (prime_pow_dvd_diff_or_sum hs hp0_seg hp0 hp0k (hprime_odd p0 hp0_mem)).resolve_left h
      exact prime_pow_dvd_swap hp0_seg hp0 hp0k hsum
  have hcanon_congr : ∀ v : ℤ × ℤ, Congr ((canon v).1, (canon v).2) v := by
    intro v
    dsimp only [canon]
    split_ifs
    · left; simp
    · right; simp
  let sig : Fin l.length → (↥(k.primeFactors.erase p0) → Bool) := fun i p =>
    decide (((p.1 ^ (2 * k.factorization p.1) : ℕ) : ℤ) ∣
      (((canon l[i.val]).1 : ℤ) * b0 - ((canon l[i.val]).2 : ℤ) * a0))
  have hsig_inj : Function.Injective sig := by
    intro i j hij
    by_contra hne_ij
    have hi_mem : l[i.val] ∈ l := List.getElem_mem i.isLt
    have hj_mem : l[j.val] ∈ l := List.getElem_mem j.isLt
    have hsame : ∀ p ∈ k.primeFactors,
        (((p ^ (2 * k.factorization p) : ℕ) : ℤ) ∣
          (((canon l[i.val]).1 : ℤ) * b0 - ((canon l[i.val]).2 : ℤ) * a0) ↔
         ((p ^ (2 * k.factorization p) : ℕ) : ℤ) ∣
          (((canon l[j.val]).1 : ℤ) * b0 - ((canon l[j.val]).2 : ℤ) * a0)) := by
      intro p hp_mem
      by_cases hpp0 : p = p0
      · subst hpp0
        exact ⟨fun _ => hcanon_p0 _ hj_mem, fun _ => hcanon_p0 _ hi_mem⟩
      · have hp_er : p ∈ k.primeFactors.erase p0 := Finset.mem_erase.mpr ⟨hpp0, hp_mem⟩
        have hbool := congrFun hij ⟨p, hp_er⟩
        simp only [sig, decide_eq_decide] at hbool
        exact hbool
    obtain ⟨ha_eq, hb_eq⟩ := eq_of_same_signs (hcanon_seg _ hi_mem) (hcanon_seg _ hj_mem)
      hp0_seg hprime_odd hsame
    have hcongr_ij : Congr l[i.val] l[j.val] := by
      have hc1 := hcanon_congr l[i.val]
      have hc2 := hcanon_congr l[j.val]
      rw [ha_eq, hb_eq] at hc1
      rcases hc1 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases hc2 with ⟨h21, h22⟩ | ⟨h21, h22⟩
      · exact Or.inl ⟨h11.symm.trans h21, h12.symm.trans h22⟩
      · exact Or.inr ⟨h11.symm.trans h21, h12.symm.trans h22⟩
      · exact Or.inr ⟨h12.symm.trans h22, h11.symm.trans h21⟩
      · exact Or.inl ⟨h12.symm.trans h22, h11.symm.trans h21⟩
    have hpw := List.pairwise_iff_getElem.mp hl.2.2.1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hgt
    · exact hpw i.val j.val i.isLt j.isLt hlt hcongr_ij
    · exact hpw j.val i.val j.isLt i.isLt hgt (congr_symm hcongr_ij)
  have hcard := Fintype.card_le_of_injective sig hsig_inj
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Finset.card_erase_of_mem hp0_mem] at hcard
  have hpow : 6 ≤ 2 ^ (k.primeFactors.card - 1) := le_trans hlen6 hcard
  by_contra hlt4
  have hle3 : k.primeFactors.card - 1 ≤ 2 := by omega
  have hle4 : 2 ^ (k.primeFactors.card - 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hle3
  omega

end OMA.P_oeis_a386671

open OMA.P_oeis_a386671 OMA.S_oeis_a386671 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386671.main := by
  refine ⟨?_, fun k l hl => ⟨walk_even_length hl, walk_length_ge_six hl⟩⟩
  rintro k ⟨l, hl⟩
  refine ⟨?_, walk_primeFactors_ge_four hl⟩
  intro p hp hpk
  have h0_lt : 0 < l.length := by
    have := walk_length_ge_six hl
    omega
  exact isSeg_prime_mod_four (hl.2.1 l[0] (List.getElem_mem h0_lt)) hp hpk
