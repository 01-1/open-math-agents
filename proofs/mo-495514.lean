import OMAStatements.S_mo_495514

noncomputable section

private abbrev F2 : Type := ZMod 2
private abbrev F2T : Type := Polynomial F2
private abbrev K : Type := RatFunc F2

private def t0 : K := algebraMap F2T K Polynomial.X

private lemma charP_F2T : CharP F2T 2 := inferInstance

private lemma charP_K : CharP K 2 :=
  IsFractionRing.charP_of_isFractionRing F2T 2

private lemma two_eq_zero_K : (2 : K) = 0 := by
  have h := CharP.cast_eq_zero K 2
  simpa using h

private lemma t0_not_sq_ratio (c d : K) (h : c ^ 2 * t0 + d ^ 2 = 0) : c = 0 ∧ d = 0 := by
  have hc0 : c = 0 := by
    by_contra hne
    obtain ⟨p1, q1, hq1, hc_eq⟩ := IsFractionRing.div_surjective F2T c
    obtain ⟨p2, q2, hq2, hd_eq⟩ := IsFractionRing.div_surjective F2T d
    have hq1_ne : (q1 : F2T) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq1
    have hq2_ne : (q2 : F2T) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq2
    have hq1K : algebraMap F2T K q1 ≠ 0 := by
      simpa using (IsFractionRing.injective F2T K).ne hq1_ne
    have hq2K : algebraMap F2T K q2 ≠ 0 := by
      simpa using (IsFractionRing.injective F2T K).ne hq2_ne
    have hp1_ne : p1 ≠ 0 := by
      intro hp1; apply hne; rw [← hc_eq, hp1, map_zero, zero_div]
    have h_alg : algebraMap F2T K ((p1 * q2) ^ 2 * Polynomial.X + (p2 * q1) ^ 2) = 0 := by
      have hmul := congr_arg (fun z => z * (algebraMap F2T K q1) ^ 2 * (algebraMap F2T K q2) ^ 2) h
      rw [zero_mul, zero_mul] at hmul
      rw [← hc_eq, ← hd_eq] at hmul
      simp only [map_add, map_mul, map_pow]
      have hd1 : (algebraMap F2T K p1 / algebraMap F2T K q1) ^ 2 * t0 *
          (algebraMap F2T K q1) ^ 2 * (algebraMap F2T K q2) ^ 2 =
          (algebraMap F2T K p1) ^ 2 * (algebraMap F2T K q2) ^ 2 * algebraMap F2T K Polynomial.X := by
        dsimp [t0]; field_simp [hq1K, hq2K]
      have hd2 : (algebraMap F2T K p2 / algebraMap F2T K q2) ^ 2 *
          (algebraMap F2T K q1) ^ 2 * (algebraMap F2T K q2) ^ 2 =
          (algebraMap F2T K p2) ^ 2 * (algebraMap F2T K q1) ^ 2 := by
        field_simp [hq1K, hq2K]
      rw [add_mul, add_mul, hd1, hd2] at hmul
      simpa [mul_pow, mul_assoc] using hmul
    have h_poly : (p1 * q2) ^ 2 * Polynomial.X + (p2 * q1) ^ 2 = 0 :=
      (IsFractionRing.injective F2T K) (by simpa using h_alg)
    have h_eq : (p1 * q2) ^ 2 * Polynomial.X = (p2 * q1) ^ 2 := by
      have h2 := CharP.cast_eq_zero F2T 2
      have hchar : ∀ u : F2T, u + u = 0 := fun u => by
        calc u + u = (2 : F2T) * u := by ring
          _ = 0 * u := by rw [show (2 : F2T) = 0 by simpa using h2]
          _ = 0 := zero_mul u
      calc (p1 * q2) ^ 2 * Polynomial.X
          = (p1 * q2) ^ 2 * Polynomial.X + ((p2 * q1) ^ 2 + (p2 * q1) ^ 2) := by
            rw [hchar, add_zero]
        _ = ((p1 * q2) ^ 2 * Polynomial.X + (p2 * q1) ^ 2) + (p2 * q1) ^ 2 := by ring
        _ = (p2 * q1) ^ 2 := by rw [h_poly, zero_add]
    have h1_ne : p1 * q2 ≠ 0 := mul_ne_zero hp1_ne hq2_ne
    have h2_ne : p2 * q1 ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at h_eq
      exact mul_ne_zero (pow_ne_zero 2 h1_ne) Polynomial.X_ne_zero h_eq
    have hdeg1 : ((p1 * q2) ^ 2 * Polynomial.X).natDegree = 2 * (p1 * q2).natDegree + 1 := by
      rw [Polynomial.natDegree_mul (pow_ne_zero 2 h1_ne) Polynomial.X_ne_zero,
        Polynomial.natDegree_pow, Polynomial.natDegree_X]
    have hdeg2 : ((p2 * q1) ^ 2).natDegree = 2 * (p2 * q1).natDegree := by
      rw [Polynomial.natDegree_pow]
    have hdeg := congr_arg Polynomial.natDegree h_eq
    rw [hdeg1, hdeg2] at hdeg
    omega
  refine ⟨hc0, ?_⟩
  rw [hc0, zero_pow (by norm_num), zero_mul, zero_add] at h
  exact sq_eq_zero_iff.mp h

private def m10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
private def m01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
private def m20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
private def m02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
private def m21 : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
private def m03 : Fin 2 →₀ ℕ := Finsupp.single 1 3
private def m40 : Fin 2 →₀ ℕ := Finsupp.single 0 4
private def m04 : Fin 2 →₀ ℕ := Finsupp.single 1 4

private lemma m10_ne_m01 : m10 ≠ m01 := fun h => by
  have := congr_arg (fun f => f 0) h; simp [m10, m01] at this

private lemma fin2_eq_iff (a b : Fin 2 →₀ ℕ) : a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption

private lemma X0_sq_eq :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 2 = MvPolynomial.monomial m20 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, m20]; simp

private lemma X1_sq_eq :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ 2 = MvPolynomial.monomial m02 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, m02]; simp

private lemma X0_p4_eq :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 4 = MvPolynomial.monomial m40 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, m40]; simp

private lemma X1_p4_eq :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ 4 = MvPolynomial.monomial m04 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, m04]; simp

private def cexGen : Set (MvPolynomial (Fin 2) K) :=
  { (MvPolynomial.X 0) ^ 2 - MvPolynomial.C t0 * (MvPolynomial.X 1) ^ 2,
    (MvPolynomial.X 0) ^ 4,
    (MvPolynomial.X 1) ^ 4 }

private def cexI : Ideal (MvPolynomial (Fin 2) K) := Ideal.span cexGen

private abbrev cexA : Type := MvPolynomial (Fin 2) K ⧸ cexI

private def mkA : MvPolynomial (Fin 2) K →ₐ[K] cexA := Ideal.Quotient.mkₐ K cexI

private def Xbar : cexA := mkA (MvPolynomial.X 0)
private def Ybar : cexA := mkA (MvPolynomial.X 1)

private lemma charP_cexA : CharP cexA 2 := by
  have h2 : (2 : cexA) = 0 := by
    calc (2 : cexA) = algebraMap K cexA (2 : K) := (map_ofNat (algebraMap K cexA) 2).symm
      _ = algebraMap K cexA 0 := by rw [two_eq_zero_K]
      _ = 0 := map_zero _
  have hpi0 : cexI ≤ RingHom.ker (MvPolynomial.aeval (0 : Fin 2 → K)).toRingHom := by
    rw [cexI, Ideal.span_le]
    intro g hg
    rcases hg with rfl | rfl | rfl <;> simp [RingHom.mem_ker]
  have : Nontrivial cexA := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have h' := congr_arg (Ideal.Quotient.liftₐ cexI (MvPolynomial.aeval (0 : Fin 2 → K))
      (fun a ha => hpi0 ha)) h
    simp at h'
  exact (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)

private lemma cexA_sq_add (a b : cexA) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : cexA) = 0 := by
    have : CharP cexA 2 := charP_cexA
    have := CharP.cast_eq_zero cexA 2
    simpa using this
  calc (a + b) ^ 2 = a ^ 2 + (2 : cexA) * (a * b) + b ^ 2 := by ring
    _ = a ^ 2 + b ^ 2 := by rw [h2, zero_mul, add_zero]

private lemma cexA_p4_add (a b : cexA) : (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
  calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
    _ = (a ^ 2 + b ^ 2) ^ 2 := by rw [cexA_sq_add]
    _ = (a ^ 2) ^ 2 + (b ^ 2) ^ 2 := by rw [cexA_sq_add]
    _ = a ^ 4 + b ^ 4 := by ring

private lemma Xbar_sq_eq : Xbar ^ 2 = algebraMap K cexA t0 * Ybar ^ 2 := by
  dsimp [Xbar, Ybar]
  have hmem : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 2 -
      MvPolynomial.C t0 * (MvPolynomial.X 1) ^ 2 ∈ cexI :=
    Ideal.subset_span (Or.inl rfl)
  have h0 : mkA ((MvPolynomial.X 0) ^ 2 - MvPolynomial.C t0 * (MvPolynomial.X 1) ^ 2) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  rw [map_sub, map_pow, map_mul, map_pow, ← MvPolynomial.algebraMap_eq, mkA.commutes] at h0
  exact sub_eq_zero.mp h0

private lemma Xbar_p4_eq : Xbar ^ 4 = 0 := by
  dsimp [Xbar]
  rw [← map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Or.inr (Or.inl rfl)))

private lemma Ybar_p4_eq : Ybar ^ 4 = 0 := by
  dsimp [Ybar]
  rw [← map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Or.inr (Or.inr rfl)))

private def piA : cexA →ₐ[K] K :=
  Ideal.Quotient.liftₐ cexI (MvPolynomial.aeval (0 : Fin 2 → K)) <| by
    have hle : cexI ≤ RingHom.ker (MvPolynomial.aeval (0 : Fin 2 → K)).toRingHom := by
      rw [cexI, Ideal.span_le]
      intro g hg
      rcases hg with rfl | rfl | rfl <;> simp [RingHom.mem_ker]
    exact fun a ha => hle ha

private lemma piA_mkA (p : MvPolynomial (Fin 2) K) : piA (mkA p) = p.coeff 0 := by
  change (MvPolynomial.aeval (0 : Fin 2 → K)) p = p.coeff 0
  simp [MvPolynomial.constantCoeff_eq]

private lemma factor_const_zero (p : MvPolynomial (Fin 2) K) (hp : p.coeff 0 = 0) :
    ∃ q0 q1 : MvPolynomial (Fin 2) K,
      p = MvPolynomial.X 0 * q0 + MvPolynomial.X 1 * q1 := by
  let s0 := p.support.filter (fun d : Fin 2 →₀ ℕ => d 0 ≠ 0)
  let s1 := p.support.filter (fun d : Fin 2 →₀ ℕ => d 0 = 0 ∧ d 1 ≠ 0)
  refine ⟨∑ d ∈ s0, MvPolynomial.monomial (d - m10) (p.coeff d),
    ∑ d ∈ s1, MvPolynomial.monomial (d - m01) (p.coeff d), ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum]
  have hsum0 : ∑ d ∈ s0, MvPolynomial.X 0 * MvPolynomial.monomial (d - m10) (p.coeff d) =
      ∑ d ∈ s0, MvPolynomial.monomial d (p.coeff d) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d 0 ≠ 0 := (Finset.mem_filter.mp hd).2
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    refine congrArg (fun e => MvPolynomial.monomial e (p.coeff d)) ?_
    ext j; (fin_cases j <;> simp [m10]); omega
  have hsum1 : ∑ d ∈ s1, MvPolynomial.X 1 * MvPolynomial.monomial (d - m01) (p.coeff d) =
      ∑ d ∈ s1, MvPolynomial.monomial d (p.coeff d) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : d 1 ≠ 0 := (Finset.mem_filter.mp hd).2.2
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    refine congrArg (fun e => MvPolynomial.monomial e (p.coeff d)) ?_
    ext j; (fin_cases j <;> simp [m01]); omega
  rw [hsum0, hsum1, ← Finset.sum_union]
  · conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [s0, s1, Finset.mem_union, Finset.mem_filter, MvPolynomial.mem_support_iff]
    constructor
    · intro hne
      by_cases h0 : d 0 = 0
      · right; refine ⟨hne, h0, ?_⟩
        intro h1
        apply hne
        have hd0 : d = 0 := by rw [fin2_eq_iff]; exact ⟨h0, h1⟩
        rw [hd0, hp]
      · left; exact ⟨hne, h0⟩
    · rintro (⟨h, _⟩ | ⟨h, _, _⟩) <;> exact h
  · rw [Finset.disjoint_left]
    intro d hd0 hd1
    exact (Finset.mem_filter.mp hd0).2 (Finset.mem_filter.mp hd1).2.1

private lemma ker_piA_nilpotent (w : cexA) (hw : piA w = 0) : w ^ 4 = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
  change piA (mkA p) = 0 at hw
  rw [piA_mkA] at hw
  obtain ⟨q0, q1, rfl⟩ := factor_const_zero p hw
  change (Xbar * mkA q0 + Ybar * mkA q1) ^ 4 = 0
  rw [cexA_p4_add, mul_pow, mul_pow, Xbar_p4_eq, Ybar_p4_eq, zero_mul, zero_mul, add_zero]

private lemma isUnit_cexA_iff (z : cexA) : IsUnit z ↔ piA z ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 := congr_arg piA u.mul_inv
    rw [map_mul, map_one, h0, zero_mul] at h1
    exact one_ne_zero h1.symm
  · intro hne
    let w : cexA := z - algebraMap K cexA (piA z)
    have hw : piA w = 0 := by simp [w]
    have hw4 : w ^ 4 = 0 := ker_piA_nilpotent w hw
    let c : K := piA z
    let u : cexA := algebraMap K cexA c⁻¹ * w
    have hu4 : u ^ 4 = 0 := by
      dsimp [u]; rw [mul_pow, hw4, mul_zero]
    have hz_eq : z = algebraMap K cexA c * (1 + u) := by
      dsimp [u, c, w]
      rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul]
      ring
    have h1u : (1 + u) * (1 + u + u ^ 2 + u ^ 3) = 1 := by
      have h2 : ∀ a b : cexA, a + a = 0 := fun a b => by
        calc a + a = (2 : cexA) * a := by ring
          _ = 0 * a := by
            have : CharP cexA 2 := charP_cexA
            have hc := CharP.cast_eq_zero cexA 2
            rw [show (2 : cexA) = 0 by simpa using hc]
          _ = 0 := zero_mul a
      calc (1 + u) * (1 + u + u ^ 2 + u ^ 3)
          = 1 + (u + u) + (u ^ 2 + u ^ 2) + (u ^ 3 + u ^ 3) + u ^ 4 := by ring
        _ = 1 + 0 + 0 + 0 + 0 := by rw [h2 u u, h2 (u^2) (u^2), h2 (u^3) (u^3), hu4]
        _ = 1 := by ring
    rw [hz_eq]
    exact IsUnit.mul (IsUnit.map (algebraMap K cexA) (Ne.isUnit hne))
      ⟨⟨1 + u, 1 + u + u ^ 2 + u ^ 3, h1u, mul_comm (1 + u) _ ▸ h1u⟩, rfl⟩

private lemma isLocalRing_cexA : IsLocalRing cexA := by
  have : Nontrivial cexA := ⟨⟨1, 0, fun h => one_ne_zero (α := K) (by simpa using congr_arg piA h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : piA a = 0
  · right
    rw [isUnit_cexA_iff, map_sub, map_one, ha, sub_zero]
    exact one_ne_zero
  · left
    exact (isUnit_cexA_iff a).mpr ha

private lemma mod_p4_lt (p : MvPolynomial (Fin 2) K) :
    ∃ r : MvPolynomial (Fin 2) K, (∀ d ∈ r.support, d 0 < 4 ∧ d 1 < 4) ∧ mkA p = mkA r := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r1, hr1, hmk1⟩ := hp
    obtain ⟨r2, hr2, hmk2⟩ := hq
    refine ⟨r1 + r2, fun d hd => ?_, by simp [hmk1, hmk2]⟩
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
    · exact hr1 d h
    · exact hr2 d h
  | monomial d c =>
    by_cases hd0 : d 0 < 4
    · by_cases hd1 : d 1 < 4
      · refine ⟨MvPolynomial.monomial d c, fun e he => ?_, rfl⟩
        have := MvPolynomial.support_monomial_subset he
        rw [Finset.mem_singleton] at this
        subst this
        exact ⟨hd0, hd1⟩
      · refine ⟨0, by simp, ?_⟩
        rw [map_zero]
        have hd1ge : 4 ≤ d 1 := Nat.le_of_not_lt hd1
        let d' : Fin 2 →₀ ℕ := d - m04
        have hd_eq : d = m04 + d' := by
          ext j; (fin_cases j <;> simp [d', m04]); omega
        have hmem : MvPolynomial.monomial d c ∈ cexI := by
          rw [hd_eq, show MvPolynomial.monomial (m04 + d') c =
              (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ 4 * MvPolynomial.monomial d' c by
            rw [X1_p4_eq, MvPolynomial.monomial_mul, one_mul]]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr (Or.inr rfl)))
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    · refine ⟨0, by simp, ?_⟩
      rw [map_zero]
      have hd0ge : 4 ≤ d 0 := Nat.le_of_not_lt hd0
      let d' : Fin 2 →₀ ℕ := d - m40
      have hd_eq : d = m40 + d' := by
        ext j; (fin_cases j <;> simp [d', m40]); omega
      have hmem : MvPolynomial.monomial d c ∈ cexI := by
        rw [hd_eq, show MvPolynomial.monomial (m40 + d') c =
            (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 4 * MvPolynomial.monomial d' c by
          rw [X0_p4_eq, MvPolynomial.monomial_mul, one_mul]]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr (Or.inl rfl)))
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem

private lemma moduleFinite_cexA : Module.Finite K cexA := by
  classical
  let basisFin : Finset cexA :=
    (Finset.range 4 ×ˢ Finset.range 4).image fun ab => Xbar ^ ab.1 * Ybar ^ ab.2
  have hspan : Submodule.span K (basisFin : Set cexA) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨r, hr, hmk⟩ := mod_p4_lt p
    change mkA p ∈ Submodule.span K (basisFin : Set cexA)
    rw [hmk, show mkA r = ∑ d ∈ r.support, mkA (MvPolynomial.monomial d (r.coeff d)) by
      conv_lhs => rw [r.as_sum, map_sum]]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hlt := hr d hd
    have hmon : mkA (MvPolynomial.monomial d (r.coeff d)) =
        r.coeff d • (Xbar ^ (d 0) * Ybar ^ (d 1)) := by
      have hd_eq : MvPolynomial.monomial d (r.coeff d) =
          MvPolynomial.C (r.coeff d) *
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ d 0 *
              (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ d 1) := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_pow,
          one_pow, one_pow, MvPolynomial.monomial_mul, one_mul, MvPolynomial.C_mul_monomial, mul_one]
        refine congrArg (fun e => MvPolynomial.monomial e (r.coeff d)) ?_
        ext j; fin_cases j <;> simp
      have hsmul : ∀ (c : K) (x : cexA), c • x = algebraMap K cexA c * x :=
        fun c x => Algebra.smul_def c x
      rw [hd_eq, map_mul, map_mul, map_pow, map_pow, ← MvPolynomial.algebraMap_eq, mkA.commutes,
        hsmul]
      rfl
    rw [hmon]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(d 0, d 1),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt.1, Finset.mem_range.mpr hlt.2⟩, rfl⟩)
  exact Module.Finite.of_fg_top (hspan ▸ Submodule.fg_span basisFin.finite_toSet)

private lemma isArtinianRing_cexA : IsArtinianRing cexA := by
  have : Module.Finite K cexA := moduleFinite_cexA
  exact IsArtinianRing.of_finite K cexA

private lemma factor_deg2 (q : MvPolynomial (Fin 2) K)
    (hq0 : q.coeff 0 = 0) (hq10 : q.coeff m10 = 0) (hq01 : q.coeff m01 = 0) :
    ∃ r0 r1 r2 : MvPolynomial (Fin 2) K,
      q = (MvPolynomial.X 0) ^ 2 * r0 + MvPolynomial.X 0 * MvPolynomial.X 1 * r1 +
        (MvPolynomial.X 1) ^ 2 * r2 := by
  let s0 := q.support.filter (fun d : Fin 2 →₀ ℕ => 2 ≤ d 0)
  let s1 := q.support.filter (fun d : Fin 2 →₀ ℕ => d 0 = 1 ∧ 1 ≤ d 1)
  let s2 := q.support.filter (fun d : Fin 2 →₀ ℕ => d 0 = 0 ∧ 2 ≤ d 1)
  refine ⟨∑ d ∈ s0, MvPolynomial.monomial (d - m20) (q.coeff d),
    ∑ d ∈ s1, MvPolynomial.monomial (d - (m10 + m01)) (q.coeff d),
    ∑ d ∈ s2, MvPolynomial.monomial (d - m02) (q.coeff d), ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hs0 : ∑ d ∈ s0, (MvPolynomial.X 0) ^ 2 * MvPolynomial.monomial (d - m20) (q.coeff d) =
      ∑ d ∈ s0, MvPolynomial.monomial d (q.coeff d) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : 2 ≤ d 0 := (Finset.mem_filter.mp hd).2
    rw [X0_sq_eq, MvPolynomial.monomial_mul, one_mul]
    refine congrArg (fun e => MvPolynomial.monomial e (q.coeff d)) ?_
    ext j; (fin_cases j <;> simp [m20]); omega
  have hs1 : ∑ d ∈ s1, MvPolynomial.X 0 * MvPolynomial.X 1 *
        MvPolynomial.monomial (d - (m10 + m01)) (q.coeff d) =
      ∑ d ∈ s1, MvPolynomial.monomial d (q.coeff d) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_spec := (Finset.mem_filter.mp hd).2
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
      MvPolynomial.monomial_mul, one_mul]
    refine congrArg (fun e => MvPolynomial.monomial e (q.coeff d)) ?_
    ext j; fin_cases j <;> simp [m10, m01] <;> omega
  have hs2 : ∑ d ∈ s2, (MvPolynomial.X 1) ^ 2 * MvPolynomial.monomial (d - m02) (q.coeff d) =
      ∑ d ∈ s2, MvPolynomial.monomial d (q.coeff d) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 2 ≤ d 1 := (Finset.mem_filter.mp hd).2.2
    rw [X1_sq_eq, MvPolynomial.monomial_mul, one_mul]
    refine congrArg (fun e => MvPolynomial.monomial e (q.coeff d)) ?_
    ext j; (fin_cases j <;> simp [m02]); omega
  rw [hs0, hs1, hs2]
  have hd01 : Disjoint s0 s1 := Finset.disjoint_left.mpr fun d h0 h1 => by
    have := (Finset.mem_filter.mp h0).2
    have := (Finset.mem_filter.mp h1).2.1
    omega
  have hd012 : Disjoint (s0 ∪ s1) s2 := Finset.disjoint_left.mpr fun d h01 h2 => by
    have := (Finset.mem_filter.mp h2).2.1
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (Finset.mem_filter.mp h0).2; omega
    · have := (Finset.mem_filter.mp h1).2.1; omega
  rw [← Finset.sum_union hd01, ← Finset.sum_union hd012]
  conv_lhs => rw [q.as_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [s0, s1, s2, Finset.mem_union, Finset.mem_filter, MvPolynomial.mem_support_iff]
  constructor
  · intro hne
    have hdeg : 2 ≤ d 0 + d 1 := by
      by_contra hlt
      apply hne
      have hd01_cases : d = 0 ∨ d = m10 ∨ d = m01 := by
        rw [fin2_eq_iff, fin2_eq_iff, fin2_eq_iff]
        simp [m10, m01]
        omega
      rcases hd01_cases with rfl | rfl | rfl <;> assumption
    by_cases h2 : 2 ≤ d 0
    · left; left; exact ⟨hne, h2⟩
    · by_cases h1 : d 0 = 1
      · left; right; exact ⟨hne, h1, by omega⟩
      · right; exact ⟨hne, by omega, by omega⟩
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h

private lemma deg2_sq_eq_zero (q : MvPolynomial (Fin 2) K)
    (hq0 : q.coeff 0 = 0) (hq10 : q.coeff m10 = 0) (hq01 : q.coeff m01 = 0) :
    (mkA q) ^ 2 = 0 := by
  obtain ⟨r0, r1, r2, rfl⟩ := factor_deg2 q hq0 hq10 hq01
  change (Xbar ^ 2 * mkA r0 + Xbar * Ybar * mkA r1 + Ybar ^ 2 * mkA r2) ^ 2 = 0
  rw [cexA_sq_add, cexA_sq_add, mul_pow, mul_pow, mul_pow, mul_pow]
  have hx4 : (Xbar ^ 2) ^ 2 = 0 := by
    calc (Xbar ^ 2) ^ 2 = Xbar ^ 4 := by ring
      _ = 0 := Xbar_p4_eq
  have hy4 : (Ybar ^ 2) ^ 2 = 0 := by
    calc (Ybar ^ 2) ^ 2 = Ybar ^ 4 := by ring
      _ = 0 := Ybar_p4_eq
  have hxy2 : Xbar ^ 2 * Ybar ^ 2 = 0 := by
    rw [Xbar_sq_eq, mul_assoc, show Ybar ^ 2 * Ybar ^ 2 = Ybar ^ 4 by ring, Ybar_p4_eq, mul_zero]
  rw [hx4, hy4, hxy2, zero_mul, zero_mul, zero_mul, add_zero, add_zero]

private lemma coeff_vanish_of_mem_cexI_aux (L : MvPolynomial (Fin 2) K →ₗ[K] K)
    (h1 : ∀ q, L (q * ((MvPolynomial.X 0) ^ 2 - MvPolynomial.C t0 * (MvPolynomial.X 1) ^ 2)) = 0)
    (h2 : ∀ q, L (q * (MvPolynomial.X 0) ^ 4) = 0)
    (h3 : ∀ q, L (q * (MvPolynomial.X 1) ^ 4) = 0) :
    ∀ p ∈ cexI, L p = 0 := by
  intro p hp
  dsimp [cexI, cexGen] at hp
  rw [Ideal.mem_span_insert] at hp
  obtain ⟨q1, z1, hz1, hp1⟩ := hp
  rw [Ideal.mem_span_insert] at hz1
  obtain ⟨q2, z2, hz2, hp2⟩ := hz1
  rw [Ideal.mem_span_singleton] at hz2
  obtain ⟨q3, rfl⟩ := hz2
  have hp_eq : p = q1 * ((MvPolynomial.X 0) ^ 2 - MvPolynomial.C t0 * (MvPolynomial.X 1) ^ 2) +
      q2 * (MvPolynomial.X 0) ^ 4 + (MvPolynomial.X 1) ^ 4 * q3 := by
    rw [hp1, hp2]; ring
  rw [hp_eq, map_add, map_add, h1 q1, h2 q2, mul_comm ((MvPolynomial.X 1) ^ 4) q3, h3 q3]
  simp

private def mkFunctional (L : MvPolynomial (Fin 2) K →ₗ[K] K)
    (hL : ∀ p ∈ cexI, L p = 0) : cexA →ₗ[K] K where
  toFun := Quotient.lift L fun a b hab => by
    have hmk : Ideal.Quotient.mk cexI a = Ideal.Quotient.mk cexI b := Quotient.sound hab
    rw [Ideal.Quotient.eq] at hmk
    have h0 := hL (a - b) hmk
    rwa [map_sub, sub_eq_zero] at h0
  map_add' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change L (a + b) = L a + L b
    exact map_add L a b
  map_smul' c x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change L (c • a) = c • L a
    exact map_smul L c a

private lemma coeff_monomial_mul_eq_zero'
    (a α : Fin 2 →₀ ℕ) (p : MvPolynomial (Fin 2) K)
    (h : ∃ i : Fin 2, α i < a i) :
    (MvPolynomial.monomial a (1 : K) * p).coeff α = 0 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ⟨x, y⟩ hxy => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
  dsimp only at hxy
  have hxa : x ≠ a := by
    rintro rfl
    rcases h with ⟨i, hi⟩
    have := congr_arg (fun f : Fin 2 →₀ ℕ => f i) hxy
    simp at this
    omega
  rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hxa), zero_mul]

private lemma coeff_monomial_mul_add'
    (a b : Fin 2 →₀ ℕ) (p : MvPolynomial (Fin 2) K) :
    (MvPolynomial.monomial a (1 : K) * p).coeff (a + b) = p.coeff b := by
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (a, b)]
  · simp [MvPolynomial.coeff_monomial]
  · rintro ⟨x, y⟩ hxy hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    dsimp only at hxy
    by_cases hxa : x = a
    · subst hxa
      have hyb : y = b := add_left_cancel hxy
      subst hyb
      exact absurd rfl hne
    · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hxa), zero_mul]
  · intro hab
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by rfl : (a, b).1 + (a, b).2 = a + b)) hab

private lemma coeff_g1_decomp (q : MvPolynomial (Fin 2) K) (α : Fin 2 →₀ ℕ) :
    (q * ((MvPolynomial.X 0) ^ 2 - MvPolynomial.C t0 * (MvPolynomial.X 1) ^ 2)).coeff α =
      (MvPolynomial.monomial m20 (1 : K) * q).coeff α -
        t0 * (MvPolynomial.monomial m02 (1 : K) * q).coeff α := by
  have heq : q * ((MvPolynomial.X 0) ^ 2 - MvPolynomial.C t0 * (MvPolynomial.X 1) ^ 2) =
      MvPolynomial.monomial m20 1 * q - MvPolynomial.C t0 * (MvPolynomial.monomial m02 1 * q) := by
    rw [← X0_sq_eq, ← X1_sq_eq]; ring
  rw [heq, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul]

private def L10 : cexA →ₗ[K] K :=
  mkFunctional (MvPolynomial.lcoeff K m10) <| coeff_vanish_of_mem_cexI_aux _
    (fun q => by
      simp only [MvPolynomial.lcoeff_apply]
      rw [coeff_g1_decomp, coeff_monomial_mul_eq_zero' m20 m10 q ⟨0, by simp [m20, m10]⟩,
        coeff_monomial_mul_eq_zero' m02 m10 q ⟨1, by simp [m02, m10]⟩]
      simp)
    (fun q => by
      simp only [MvPolynomial.lcoeff_apply]
      rw [mul_comm, X0_p4_eq]
      exact coeff_monomial_mul_eq_zero' m40 m10 q ⟨0, by simp [m40, m10]⟩)
    (fun q => by
      simp only [MvPolynomial.lcoeff_apply]
      rw [mul_comm, X1_p4_eq]
      exact coeff_monomial_mul_eq_zero' m04 m10 q ⟨1, by simp [m04, m10]⟩)

private lemma L10_mkA (p : MvPolynomial (Fin 2) K) : L10 (mkA p) = p.coeff m10 := rfl

private def L01 : cexA →ₗ[K] K :=
  mkFunctional (MvPolynomial.lcoeff K m01) <| coeff_vanish_of_mem_cexI_aux _
    (fun q => by
      simp only [MvPolynomial.lcoeff_apply]
      rw [coeff_g1_decomp, coeff_monomial_mul_eq_zero' m20 m01 q ⟨0, by simp [m20, m01]⟩,
        coeff_monomial_mul_eq_zero' m02 m01 q ⟨1, by simp [m02, m01]⟩]
      simp)
    (fun q => by
      simp only [MvPolynomial.lcoeff_apply]
      rw [mul_comm, X0_p4_eq]
      exact coeff_monomial_mul_eq_zero' m40 m01 q ⟨0, by simp [m40, m01]⟩)
    (fun q => by
      simp only [MvPolynomial.lcoeff_apply]
      rw [mul_comm, X1_p4_eq]
      exact coeff_monomial_mul_eq_zero' m04 m01 q ⟨1, by simp [m04, m01]⟩)

private lemma L01_mkA (p : MvPolynomial (Fin 2) K) : L01 (mkA p) = p.coeff m01 := rfl

private def L02 : cexA →ₗ[K] K :=
  mkFunctional (t0 • MvPolynomial.lcoeff K m20 + MvPolynomial.lcoeff K m02) <|
    coeff_vanish_of_mem_cexI_aux _
      (fun q => by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, MvPolynomial.lcoeff_apply]
        rw [coeff_g1_decomp, coeff_g1_decomp]
        have h20a : (MvPolynomial.monomial m20 (1 : K) * q).coeff m20 = q.coeff 0 := by
          simpa using coeff_monomial_mul_add' m20 0 q
        have h02a : (MvPolynomial.monomial m02 (1 : K) * q).coeff m02 = q.coeff 0 := by
          simpa using coeff_monomial_mul_add' m02 0 q
        rw [h20a, coeff_monomial_mul_eq_zero' m02 m20 q ⟨1, by simp [m02, m20]⟩,
          coeff_monomial_mul_eq_zero' m20 m02 q ⟨0, by simp [m20, m02]⟩, h02a]
        ring)
      (fun q => by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, MvPolynomial.lcoeff_apply]
        simp_rw [mul_comm q, X0_p4_eq]
        rw [coeff_monomial_mul_eq_zero' m40 m20 q ⟨0, by simp [m40, m20]⟩,
          coeff_monomial_mul_eq_zero' m40 m02 q ⟨0, by simp [m40, m02]⟩]
        simp)
      (fun q => by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, MvPolynomial.lcoeff_apply]
        simp_rw [mul_comm q, X1_p4_eq]
        rw [coeff_monomial_mul_eq_zero' m04 m20 q ⟨1, by simp [m04, m20]⟩,
          coeff_monomial_mul_eq_zero' m04 m02 q ⟨1, by simp [m04, m02]⟩]
        simp)

private lemma L02_mkA (p : MvPolynomial (Fin 2) K) :
    L02 (mkA p) = t0 * p.coeff m20 + p.coeff m02 := rfl

private def L03 : cexA →ₗ[K] K :=
  mkFunctional (t0 • MvPolynomial.lcoeff K m21 + MvPolynomial.lcoeff K m03) <|
    coeff_vanish_of_mem_cexI_aux _
      (fun q => by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, MvPolynomial.lcoeff_apply]
        rw [coeff_g1_decomp, coeff_g1_decomp]
        have h20a : (MvPolynomial.monomial m20 (1 : K) * q).coeff m21 = q.coeff m01 := by
          rw [show m21 = m20 + m01 by rw [fin2_eq_iff]; simp [m20, m01, m21]]
          exact coeff_monomial_mul_add' m20 m01 q
        have h02a : (MvPolynomial.monomial m02 (1 : K) * q).coeff m03 = q.coeff m01 := by
          rw [show m03 = m02 + m01 by rw [fin2_eq_iff]; simp [m02, m01, m03]]
          exact coeff_monomial_mul_add' m02 m01 q
        rw [h20a, coeff_monomial_mul_eq_zero' m02 m21 q ⟨1, by simp [m02, m21]⟩,
          coeff_monomial_mul_eq_zero' m20 m03 q ⟨0, by simp [m20, m03]⟩, h02a]
        ring)
      (fun q => by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, MvPolynomial.lcoeff_apply]
        simp_rw [mul_comm q, X0_p4_eq]
        rw [coeff_monomial_mul_eq_zero' m40 m21 q ⟨0, by simp [m40, m21]⟩,
          coeff_monomial_mul_eq_zero' m40 m03 q ⟨0, by simp [m40, m03]⟩]
        simp)
      (fun q => by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, MvPolynomial.lcoeff_apply]
        simp_rw [mul_comm q, X1_p4_eq]
        rw [coeff_monomial_mul_eq_zero' m04 m21 q ⟨1, by simp [m04, m21]⟩,
          coeff_monomial_mul_eq_zero' m04 m03 q ⟨1, by simp [m04, m03]⟩]
        simp)

private lemma L03_mkA (p : MvPolynomial (Fin 2) K) :
    L03 (mkA p) = t0 * p.coeff m21 + p.coeff m03 := rfl

private lemma functional_evals :
    L10 Xbar = 1 ∧ L10 Ybar = 0 ∧ L01 Xbar = 0 ∧ L01 Ybar = 1 ∧
    L02 (Ybar ^ 2) = 1 ∧ L03 (Ybar ^ 2) = 0 ∧ L03 (Ybar ^ 3) = 1 := by
  have hx10 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K).coeff m10 = 1 := by
    rw [MvPolynomial.coeff_X]; simp [m10]
  have hy10 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) K).coeff m10 = 0 := by
    rw [MvPolynomial.coeff_X, if_neg]; intro h; have := congr_arg (fun f => f 0) h; simp [m10] at this
  have hx01 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K).coeff m01 = 0 := by
    rw [MvPolynomial.coeff_X, if_neg]; intro h; have := congr_arg (fun f => f 1) h; simp [m01] at this
  have hy01 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) K).coeff m01 = 1 := by
    rw [MvPolynomial.coeff_X]; simp [m01]
  have hy2_20 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ 2).coeff m20 = 0 := by
    rw [X1_sq_eq, MvPolynomial.coeff_monomial, if_neg]
    intro h; have := congr_arg (fun f => f 0) h; simp [m02, m20] at this
  have hy2_02 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ 2).coeff m02 = 1 := by
    rw [X1_sq_eq, MvPolynomial.coeff_monomial, if_pos rfl]
  have hy2_21 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ 2).coeff m21 = 0 := by
    rw [X1_sq_eq, MvPolynomial.coeff_monomial, if_neg]
    intro h; have := congr_arg (fun f => f 0) h; simp [m02, m21] at this
  have hy2_03 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ 2).coeff m03 = 0 := by
    rw [X1_sq_eq, MvPolynomial.coeff_monomial, if_neg]
    intro h; have := congr_arg (fun f => f 1) h; simp [m02, m03] at this
  have hy3_eq : (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ 3 = MvPolynomial.monomial m03 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, m03]; simp
  have hy3_21 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ 3).coeff m21 = 0 := by
    rw [hy3_eq, MvPolynomial.coeff_monomial, if_neg]
    intro h; have := congr_arg (fun f => f 0) h; simp [m03, m21] at this
  have hy3_03 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ 3).coeff m03 = 1 := by
    rw [hy3_eq, MvPolynomial.coeff_monomial, if_pos rfl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show Xbar = mkA (MvPolynomial.X 0) from rfl, L10_mkA, hx10]
  · rw [show Ybar = mkA (MvPolynomial.X 1) from rfl, L10_mkA, hy10]
  · rw [show Xbar = mkA (MvPolynomial.X 0) from rfl, L01_mkA, hx01]
  · rw [show Ybar = mkA (MvPolynomial.X 1) from rfl, L01_mkA, hy01]
  · rw [show Ybar ^ 2 = mkA ((MvPolynomial.X 1) ^ 2) by simp [Ybar], L02_mkA, hy2_20, hy2_02]
    simp
  · rw [show Ybar ^ 2 = mkA ((MvPolynomial.X 1) ^ 2) by simp [Ybar], L03_mkA, hy2_21, hy2_03]
    simp
  · rw [show Ybar ^ 3 = mkA ((MvPolynomial.X 1) ^ 3) by simp [Ybar], L03_mkA, hy3_21, hy3_03]
    simp

private lemma ker_piA_sq_formula (w : cexA) (hw : piA w = 0) :
    w ^ 2 = ((L10 w) ^ 2 * t0 + (L01 w) ^ 2) • Ybar ^ 2 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
  change piA (mkA p) = 0 at hw
  rw [piA_mkA] at hw
  let a : K := p.coeff m10
  let b : K := p.coeff m01
  let q : MvPolynomial (Fin 2) K := p - MvPolynomial.C a * MvPolynomial.X 0 -
    MvPolynomial.C b * MvPolynomial.X 1
  have hq0 : q.coeff 0 = 0 := by
    dsimp [q]
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
    simp [hw]
  have hq10 : q.coeff m10 = 0 := by
    dsimp [q, a]
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X,
      show Finsupp.single (0 : Fin 2) 1 = m10 from rfl,
      show Finsupp.single (1 : Fin 2) 1 = m01 from rfl,
      if_pos rfl, if_neg m10_ne_m01.symm]
    simp
  have hq01 : q.coeff m01 = 0 := by
    dsimp [q, b]
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X,
      show Finsupp.single (0 : Fin 2) 1 = m10 from rfl,
      show Finsupp.single (1 : Fin 2) 1 = m01 from rfl,
      if_neg m10_ne_m01, if_pos rfl]
    simp
  have hp_eq : mkA p = a • Xbar + b • Ybar + mkA q := by
    have hpq : p = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 + q := by
      dsimp [q]; ring
    conv_lhs => rw [hpq]
    simp [map_add, map_mul, Xbar, Ybar, ← Algebra.smul_def]
  have ha_eq : L10 (mkA p) = a := L10_mkA p
  have hb_eq : L01 (mkA p) = b := L01_mkA p
  change (mkA p) ^ 2 = (L10 (mkA p) ^ 2 * t0 + L01 (mkA p) ^ 2) • Ybar ^ 2
  rw [ha_eq, hb_eq, hp_eq, cexA_sq_add, cexA_sq_add, deg2_sq_eq_zero q hq0 hq10 hq01, add_zero]
  have hsmul : ∀ (r : K) (x : cexA), r • x = algebraMap K cexA r * x :=
    fun r x => Algebra.smul_def r x
  rw [hsmul a Xbar, hsmul b Ybar, hsmul _ (Ybar ^ 2)]
  rw [mul_pow, mul_pow, ← map_pow, ← map_pow, Xbar_sq_eq, ← mul_assoc, ← map_mul, ← add_mul,
    ← map_add]

private lemma L10_mul_of_ker (u v : cexA) (hu : piA u = 0) (hv : piA v = 0) :
    L10 (u * v) = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
  change piA (mkA p) = 0 at hu
  change piA (mkA q) = 0 at hv
  rw [piA_mkA] at hu hv
  change L10 (mkA (p * q)) = 0
  rw [L10_mkA, MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ⟨x, y⟩ hxy => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
  dsimp only at hxy
  have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hxy
  have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hxy
  simp only [Finsupp.coe_add, Pi.add_apply, show m10 0 = 1 by simp [m10],
    show m10 1 = 0 by simp [m10]] at h0 h1
  by_cases hx0 : x 0 = 0
  · have hx : x = 0 := by rw [fin2_eq_iff]; simp; omega
    rw [hx, hu, zero_mul]
  · have hy : y = 0 := by rw [fin2_eq_iff]; simp; omega
    rw [hy, hv, mul_zero]

private lemma L10_mul_left_ker (z u : cexA) (hu : piA u = 0) :
    L10 (z * u) = piA z * L10 u := by
  let w : cexA := z - algebraMap K cexA (piA z)
  have hw : piA w = 0 := by simp [w]
  have hz : z = algebraMap K cexA (piA z) + w := by dsimp [w]; ring
  conv_lhs => rw [hz]
  rw [add_mul, map_add, L10_mul_of_ker w u hw hu, add_zero, ← Algebra.smul_def, map_smul,
    smul_eq_mul]

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495514.main) := by
  intro hmain
  have : IsLocalRing cexA := isLocalRing_cexA
  have : IsArtinianRing cexA := isArtinianRing_cexA
  have hchar_A : CharP cexA 2 := charP_cexA
  have hres_nontriv : Nontrivial (IsLocalRing.ResidueField cexA) := inferInstance
  have h2_res : (2 : IsLocalRing.ResidueField cexA) = 0 := by
    have h2 : (2 : cexA) = 0 := by
      have := CharP.cast_eq_zero cexA 2
      simpa using this
    calc (2 : IsLocalRing.ResidueField cexA) = IsLocalRing.residue cexA 2 :=
          (map_ofNat (IsLocalRing.residue cexA) 2).symm
      _ = IsLocalRing.residue cexA 0 := by rw [h2]
      _ = 0 := map_zero _
  have hchar_res : CharP (IsLocalRing.ResidueField cexA) 2 :=
    (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2_res)
  have heq_char : ringChar cexA = ringChar (IsLocalRing.ResidueField cexA) := by
    rw [ringChar.eq_iff.mpr hchar_A, ringChar.eq_iff.mpr hchar_res]
  have hloc_pi : IsLocalHom piA.toRingHom := ⟨fun a ha => (isUnit_cexA_iff a).mpr ha.ne_zero⟩
  let eFun : IsLocalRing.ResidueField cexA →+* K := IsLocalRing.ResidueField.lift piA.toRingHom
  let eInv : K →+* IsLocalRing.ResidueField cexA :=
    (IsLocalRing.residue cexA).comp (algebraMap K cexA)
  have heFun_comp_res : eFun.comp (IsLocalRing.residue cexA) = piA.toRingHom :=
    IsLocalRing.ResidueField.lift_comp_residue piA.toRingHom
  have heFun_eInv : eFun.comp eInv = RingHom.id K := by
    ext x
    change eFun (IsLocalRing.residue cexA (algebraMap K cexA x)) = x
    have h1 := RingHom.congr_fun heFun_comp_res (algebraMap K cexA x)
    simpa using h1
  let τ0_poly : F2T →+* cexA :=
    Polynomial.eval₂RingHom ((algebraMap K cexA).comp (algebraMap F2 K))
      (algebraMap K cexA t0 + Ybar)
  have h_alg_eval : algebraMap F2T K = Polynomial.eval₂RingHom (algebraMap F2 K) t0 := by
    apply Polynomial.ringHom_ext
    · intro x; simp
    · simp [t0]
  have hpi_τ0_poly : ∀ q : F2T, piA (τ0_poly q) = algebraMap F2T K q := by
    intro q
    change piA.toRingHom (Polynomial.eval₂RingHom ((algebraMap K cexA).comp (algebraMap F2 K))
      (algebraMap K cexA t0 + Ybar) q) = _
    rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
    have hring : piA.toRingHom.comp ((algebraMap K cexA).comp (algebraMap F2 K)) =
        algebraMap F2 K := by
      ext x; simp
    have hpt : piA.toRingHom (algebraMap K cexA t0 + Ybar) = t0 := by
      simp [Ybar, piA_mkA, MvPolynomial.coeff_X]
    rw [hring, hpt, h_alg_eval]
    rfl
  have hτ0_unit : ∀ q : nonZeroDivisors F2T, IsUnit (τ0_poly q) := by
    intro q
    have hq_ne : (q : F2T) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q.2
    rw [isUnit_cexA_iff, hpi_τ0_poly]
    simp
  let τ0 : K →+* cexA := IsLocalization.lift (M := nonZeroDivisors F2T) (S := K) hτ0_unit
  have hπ_τ0 : piA.toRingHom.comp τ0 = RingHom.id K := by
    apply IsLocalization.ringHom_ext (M := nonZeroDivisors F2T)
    refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [IsLocalization.lift_eq (M := nonZeroDivisors F2T) (S := K) hτ0_unit q]
    exact hpi_τ0_poly q
  let σ : IsLocalRing.ResidueField cexA →+* cexA := (algebraMap K cexA).comp eFun
  let τ : IsLocalRing.ResidueField cexA →+* cexA := τ0.comp eFun
  have hσ_sec : (IsLocalRing.residue cexA).comp σ = RingHom.id _ := by
    ext r
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective r
    simp only [RingHom.comp_apply, RingHom.id_apply, σ]
    have h1 := RingHom.congr_fun heFun_comp_res z
    dsimp at h1
    rw [h1]
    have hdiff : z - algebraMap K cexA (piA z) ∈ IsLocalRing.maximalIdeal cexA := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_cexA_iff]
      simp
    have hres_diff := (IsLocalRing.residue_eq_zero_iff _).mpr hdiff
    rw [map_sub, sub_eq_zero] at hres_diff
    exact hres_diff.symm
  have hτ_sec : (IsLocalRing.residue cexA).comp τ = RingHom.id _ := by
    ext r
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective r
    simp only [RingHom.comp_apply, RingHom.id_apply, τ]
    have h1 := RingHom.congr_fun heFun_comp_res z
    dsimp at h1
    rw [h1]
    have hdiff : τ0 (piA z) - z ∈ IsLocalRing.maximalIdeal cexA := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_cexA_iff]
      have h2 := RingHom.congr_fun hπ_τ0 (piA z)
      simp only [RingHom.comp_apply, RingHom.id_apply] at h2
      rw [not_not, map_sub]
      exact sub_eq_zero.mpr h2
    have hres_diff := (IsLocalRing.residue_eq_zero_iff _).mpr hdiff
    rw [map_sub, sub_eq_zero] at hres_diff
    exact hres_diff
  obtain ⟨φ, hφ⟩ := hmain cexA heq_char σ τ hσ_sec hτ_sec
  have hφ_base : ∀ x : K, φ (algebraMap K cexA x) = τ0 x := by
    intro x
    have h1 := RingHom.congr_fun hφ (eInv x)
    have h2 := RingHom.congr_fun heFun_eInv x
    simp only [RingHom.comp_apply, RingHom.id_apply, σ, τ] at h1 h2
    rw [h2] at h1
    exact h1.symm
  have hφ_t0 : φ (algebraMap K cexA t0) = algebraMap K cexA t0 + Ybar := by
    rw [hφ_base t0]
    change τ0 (algebraMap F2T K Polynomial.X) = algebraMap K cexA t0 + Ybar
    rw [IsLocalization.lift_eq (M := nonZeroDivisors F2T) (S := K) hτ0_unit Polynomial.X]
    simp [τ0_poly, t0]
  have hφ_ker : ∀ w : cexA, piA w = 0 → piA (φ w) = 0 := by
    intro w hw
    by_contra hne
    have hu : IsUnit (φ w) := (isUnit_cexA_iff (φ w)).mpr hne
    have hwu : IsUnit w := by
      rw [← φ.symm_apply_apply w]
      exact IsUnit.map φ.symm.toRingHom hu
    exact ((isUnit_cexA_iff w).mp hwu) hw
  have hX_pi : piA Xbar = 0 := by simp [Xbar, piA_mkA, MvPolynomial.coeff_X]
  have hY_pi : piA Ybar = 0 := by simp [Ybar, piA_mkA, MvPolynomial.coeff_X]
  have hφX_pi : piA (φ Xbar) = 0 := hφ_ker Xbar hX_pi
  have hφY_pi : piA (φ Ybar) = 0 := hφ_ker Ybar hY_pi
  have hsq_rel : (φ Xbar) ^ 2 = φ (algebraMap K cexA t0) * (φ Ybar) ^ 2 := by
    rw [← map_pow, ← map_pow, ← map_mul, Xbar_sq_eq]
  rw [ker_piA_sq_formula (φ Xbar) hφX_pi, ker_piA_sq_formula (φ Ybar) hφY_pi, hφ_t0] at hsq_rel
  let a : K := L10 (φ Xbar)
  let b : K := L01 (φ Xbar)
  let c : K := L10 (φ Ybar)
  let d : K := L01 (φ Ybar)
  change (a ^ 2 * t0 + b ^ 2) • Ybar ^ 2 =
      (algebraMap K cexA t0 + Ybar) * ((c ^ 2 * t0 + d ^ 2) • Ybar ^ 2) at hsq_rel
  have hrhs_expand : (algebraMap K cexA t0 + Ybar) * ((c ^ 2 * t0 + d ^ 2) • Ybar ^ 2) =
      (t0 * (c ^ 2 * t0 + d ^ 2)) • Ybar ^ 2 + (c ^ 2 * t0 + d ^ 2) • Ybar ^ 3 := by
    have hsmul : ∀ (r : K) (x : cexA), r • x = algebraMap K cexA r * x :=
      fun r x => Algebra.smul_def r x
    rw [hsmul, hsmul, hsmul, map_mul]
    ring
  rw [hrhs_expand] at hsq_rel
  have hL03 := congr_arg L03 hsq_rel
  rw [map_smul, map_add, map_smul, map_smul, functional_evals.2.2.2.2.2.1,
    functional_evals.2.2.2.2.2.2] at hL03
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hL03
  obtain ⟨hc0, hd0⟩ := t0_not_sq_ratio c d hL03.symm
  rw [hc0, hd0] at hsq_rel
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
    add_zero, zero_smul] at hsq_rel
  have hL02 := congr_arg L02 hsq_rel
  rw [map_smul, functional_evals.2.2.2.2.1, map_zero, smul_eq_mul, mul_one] at hL02
  obtain ⟨ha0, hb0⟩ := t0_not_sq_ratio a b hL02
  obtain ⟨z, hz⟩ := φ.surjective Xbar
  have hz_pi : piA z = 0 := by
    by_contra hne
    have hzu : IsUnit z := (isUnit_cexA_iff z).mpr hne
    have hxu : IsUnit Xbar := hz ▸ IsUnit.map φ.toRingHom hzu
    exact ((isUnit_cexA_iff Xbar).mp hxu) hX_pi
  obtain ⟨p, hpz⟩ := Ideal.Quotient.mk_surjective z
  rw [← hpz] at hz_pi
  change piA (mkA p) = 0 at hz_pi
  rw [piA_mkA] at hz_pi
  let u : K := p.coeff m10
  let v : K := p.coeff m01
  let q : MvPolynomial (Fin 2) K := p - MvPolynomial.C u * MvPolynomial.X 0 -
    MvPolynomial.C v * MvPolynomial.X 1
  have hq0 : q.coeff 0 = 0 := by
    dsimp [q]; rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X]; simp [hz_pi]
  have hq10 : q.coeff m10 = 0 := by
    dsimp [q, u]; rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X,
      show Finsupp.single (0 : Fin 2) 1 = m10 from rfl,
      show Finsupp.single (1 : Fin 2) 1 = m01 from rfl,
      if_pos rfl, if_neg m10_ne_m01.symm]
    simp
  have hq01 : q.coeff m01 = 0 := by
    dsimp [q, v]; rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X,
      show Finsupp.single (0 : Fin 2) 1 = m10 from rfl,
      show Finsupp.single (1 : Fin 2) 1 = m01 from rfl,
      if_neg m10_ne_m01, if_pos rfl]
    simp
  obtain ⟨r0, r1, r2, hq_fac⟩ := factor_deg2 q hq0 hq10 hq01
  have hz_eq : z = algebraMap K cexA u * Xbar + algebraMap K cexA v * Ybar +
      (Xbar * (Xbar * mkA r0) + Xbar * (Ybar * mkA r1) + Ybar * (Ybar * mkA r2)) := by
    rw [← hpz]
    change mkA p = _
    have hp_eq : p = MvPolynomial.C u * MvPolynomial.X 0 + MvPolynomial.C v * MvPolynomial.X 1 +
        ((MvPolynomial.X 0) * ((MvPolynomial.X 0) * r0) +
          (MvPolynomial.X 0) * ((MvPolynomial.X 1) * r1) +
          (MvPolynomial.X 1) * ((MvPolynomial.X 1) * r2)) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_two, ← pow_two, ← hq_fac]
      dsimp [q]; ring
    conv_lhs => rw [hp_eq]
    simp [map_add, map_mul, Xbar, Ybar]
  have hX_eq : Xbar = φ (algebraMap K cexA u) * φ Xbar + φ (algebraMap K cexA v) * φ Ybar +
      (φ Xbar * φ (Xbar * mkA r0) + φ Xbar * φ (Ybar * mkA r1) + φ Ybar * φ (Ybar * mkA r2)) := by
    calc Xbar = φ z := hz.symm
      _ = _ := by rw [hz_eq]; simp [map_add, map_mul]
  have hL10_X := congr_arg L10 hX_eq
  rw [functional_evals.1, map_add, map_add, map_add, map_add,
    L10_mul_left_ker _ _ hφX_pi, L10_mul_left_ker _ _ hφY_pi,
    show L10 (φ Xbar) = 0 from ha0, show L10 (φ Ybar) = 0 from hc0,
    L10_mul_of_ker _ _ hφX_pi (hφ_ker _ (by simp [hX_pi])),
    L10_mul_of_ker _ _ hφX_pi (hφ_ker _ (by simp [hY_pi])),
    L10_mul_of_ker _ _ hφY_pi (hφ_ker _ (by simp [hY_pi]))] at hL10_X
  simp at hL10_X
