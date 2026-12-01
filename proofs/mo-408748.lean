import OMAStatements.S_mo_408748

open OMA.S_mo_408748

namespace OMA.S_mo_408748.Proof

private lemma reduction_surj (p n : ℕ) [Fact p.Prime] (hn : 1 < n) :
    Function.Surjective (reduction p n hn) := by
  intro d
  let a : Series (p ^ n) := fun e => ((MvPowerSeries.coeff e d).val : ZMod (p ^ n))
  refine ⟨a, MvPowerSeries.ext fun e => ?_⟩
  rw [reduction, MvPowerSeries.coeff_map]
  change (ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p))
      ((MvPowerSeries.coeff e d).val : ZMod (p ^ n)) = MvPowerSeries.coeff e d
  rw [map_natCast, ZMod.natCast_zmod_val]

private lemma coeff_natCast_mul_series (m k : ℕ) (g : Series m) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e ((k : Series m) * g) = (k : ZMod m) * MvPowerSeries.coeff e g := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

private lemma reduction_ker (p n : ℕ) [hp : Fact p.Prime] (hn : 1 < n) (a : Series (p ^ n)) :
    reduction p n hn a = 0 ↔ ∃ b : Series (p ^ n), a = (p : Series (p ^ n)) * b := by
  constructor
  · intro ha
    have hdvd : ∀ e, p ∣ (MvPowerSeries.coeff e a).val := by
      intro e
      have h0 : ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p)
          (MvPowerSeries.coeff e a) = 0 := by
        simpa [reduction] using congrArg (MvPowerSeries.coeff e) ha
      have h1 : ((MvPowerSeries.coeff e a).val : ZMod p) = 0 := by
        simpa using h0
      exact (ZMod.natCast_eq_zero_iff _ p).mp h1
    let b : Series (p ^ n) := fun e => ((MvPowerSeries.coeff e a).val / p : ZMod (p ^ n))
    refine ⟨b, MvPowerSeries.ext fun e => ?_⟩
    rw [coeff_natCast_mul_series]
    change MvPowerSeries.coeff e a = (p : ZMod (p ^ n)) * ((MvPowerSeries.coeff e a).val / p : ZMod (p ^ n))
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (hdvd e), ZMod.natCast_zmod_val]
  · rintro ⟨b, rfl⟩
    rw [map_mul, map_natCast]
    have hp0 : ((p : ℕ) : Series p) = 0 := by
      rw [← map_natCast (MvPowerSeries.C (σ := Fin 2) (R := ZMod p)) p, ZMod.natCast_self, map_zero]
    rw [hp0, zero_mul]

private lemma prime_pow_eq_zero_in_series (p n : ℕ) (_hn : 1 < n) :
    (p : Series (p ^ n)) ^ n = 0 := by
  rw [← Nat.cast_pow, ← map_natCast (MvPowerSeries.C (σ := Fin 2) (R := ZMod (p ^ n))) (p ^ n),
    ZMod.natCast_self, map_zero]

private lemma series_infinite (m : ℕ) (hm : 1 < m) : Infinite (Series m) := by
  have : NeZero m := ⟨by omega⟩
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  refine Infinite.of_injective
    (fun k : ℕ => MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) k) (1 : ZMod m)) ?_
  intro k₁ k₂ h
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) k₁)) h
  rw [MvPowerSeries.coeff_monomial_same] at hc
  by_contra hne
  have hne' : Finsupp.single (0 : Fin 2) k₁ ≠ Finsupp.single (0 : Fin 2) k₂ := by
    intro heq
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
    simp only [Finsupp.single_eq_same] at this
    exact hne this
  rw [MvPowerSeries.coeff_monomial_ne hne'] at hc
  exact one_ne_zero hc

private lemma part1 (p n : ℕ) [hp : Fact p.Prime] (hn : 1 < n)
    (M : Type*) [AddCommGroup M] [Module (Series (p ^ n)) M]
    [Module.Finite (Series (p ^ n)) M] :
    Relation.ReflTransGen (PrimeStep (reduction p n hn))
      (⊥ : Submodule (Series (p ^ n)) M) ⊤ := by
  let R := Series (p ^ n)
  let D := Series p
  let ρ := reduction p n hn
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have : IsNoetherianRing (MvPowerSeries (Fin 2) (ZMod (p ^ n))) :=
    MvPowerSeries.isNoetherianRing (ZMod (p ^ n))
  have : IsNoetherian (Series (p ^ n)) M := isNoetherian_of_isNoetherianRing_of_finite R M
  have hD_noeth : IsNoetherianRing D := MvPowerSeries.isNoetherianRing (ZMod p)
  have hstep : ∀ N : Submodule R M, N < ⊤ →
      ∃ L : Submodule R M, N < L ∧ PrimeStep ρ N L := by
    intro N hN
    obtain ⟨y, hy⟩ : ∃ y : M, y ∉ N := by
      by_contra hall
      push Not at hall
      exact hN.ne (eq_top_iff.mpr fun m _ => hall m)
    have hpow : (p : R) ^ n • y ∈ N := by
      rw [prime_pow_eq_zero_in_series p n hn, zero_smul]
      exact N.zero_mem
    let S_k : Set ℕ := {k : ℕ | (p : R) ^ k • y ∈ N}
    have hSk_ne : ∃ k, k ∈ S_k := ⟨n, hpow⟩
    classical
    let k₀ := Nat.find hSk_ne
    have hk₀ : (p : R) ^ k₀ • y ∈ N := Nat.find_spec hSk_ne
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := by omega
      rw [hk0, pow_zero, one_smul] at hk₀
      exact hy hk₀
    let x₀ : M := (p : R) ^ (k₀ - 1) • y
    have hx₀_not : x₀ ∉ N := by
      have := Nat.find_min hSk_ne (by omega : k₀ - 1 < k₀)
      exact this
    have hx₀_p : (p : R) • x₀ ∈ N := by
      dsimp only [x₀]
      rw [smul_smul, ← pow_succ', show k₀ - 1 + 1 = k₀ by omega]
      exact hk₀
    let mkIdeal (x : M) (hx : x ∉ N) (hpx : (p : R) • x ∈ N) : Ideal D :=
      { carrier := {d : D | ∃ a : R, ρ a = d ∧ a • x ∈ N}
        zero_mem' := ⟨0, map_zero ρ, by rw [zero_smul]; exact N.zero_mem⟩
        add_mem' := by
          rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
          exact ⟨a + b, map_add ρ a b, by rw [add_smul]; exact N.add_mem ha hb⟩
        smul_mem' := by
          rintro c _ ⟨a, rfl, ha⟩
          obtain ⟨r, rfl⟩ := reduction_surj p n hn c
          exact ⟨r * a, map_mul ρ r a, by rw [mul_smul]; exact N.smul_mem r ha⟩ }
    have hmk_iff : ∀ (x : M) (hx : x ∉ N) (hpx : (p : R) • x ∈ N) (a : R),
        a • x ∈ N ↔ ρ a ∈ mkIdeal x hx hpx := by
      intro x hx hpx a
      constructor
      · intro ha; exact ⟨a, rfl, ha⟩
      · rintro ⟨a', ha', ha'N⟩
        have hker : ρ (a - a') = 0 := by rw [map_sub, ha', sub_self]
        obtain ⟨b, hb⟩ := (reduction_ker p n hn (a - a')).mp hker
        have hdiff : (a - a') • x ∈ N := by
          rw [hb, mul_smul, smul_comm]
          exact N.smul_mem b hpx
        have hsum : (a - a') • x + a' • x ∈ N := N.add_mem hdiff ha'N
        rwa [← add_smul, sub_add_cancel] at hsum
    let Cand : Set (Ideal D) := {I : Ideal D | ∃ x : M, ∃ (hx : x ∉ N) (hpx : (p : R) • x ∈ N),
      I = mkIdeal x hx hpx}
    have hCand_ne : Cand.Nonempty := ⟨mkIdeal x₀ hx₀_not hx₀_p, x₀, hx₀_not, hx₀_p, rfl⟩
    obtain ⟨q, ⟨x, hx, hpx, rfl⟩, hmax⟩ :=
      set_has_maximal_iff_noetherian.mpr hD_noeth Cand hCand_ne
    have hq_prime : (mkIdeal x hx hpx).IsPrime := by
      constructor
      · intro htop
        have h1 : (1 : D) ∈ mkIdeal x hx hpx := htop ▸ Submodule.mem_top
        rw [← map_one ρ, ← hmk_iff x hx hpx 1, one_smul] at h1
        exact hx h1
      · intro u v huv
        by_cases hu : u ∈ mkIdeal x hx hpx
        · exact Or.inl hu
        · refine Or.inr ?_
          obtain ⟨a, rfl⟩ := reduction_surj p n hn u
          obtain ⟨b, rfl⟩ := reduction_surj p n hn v
          have hax_not : a • x ∉ N := fun h => hu ((hmk_iff x hx hpx a).mp h)
          have hax_p : (p : R) • (a • x) ∈ N := by
            rw [smul_comm]; exact N.smul_mem a hpx
          have hle : mkIdeal x hx hpx ≤ mkIdeal (a • x) hax_not hax_p := by
            rintro _ ⟨c, rfl, hc⟩
            refine ⟨c, rfl, ?_⟩
            rw [smul_comm]
            exact N.smul_mem a hc
          have heq : mkIdeal x hx hpx = mkIdeal (a • x) hax_not hax_p := by
            by_contra hne
            have hlt : mkIdeal x hx hpx < mkIdeal (a • x) hax_not hax_p := lt_of_le_of_ne hle hne
            exact hmax _ ⟨a • x, hax_not, hax_p, rfl⟩ hlt
          rw [heq]
          rw [← map_mul ρ a b, ← hmk_iff x hx hpx (a * b), mul_comm a b, mul_smul] at huv
          exact (hmk_iff (a • x) hax_not hax_p b).mp huv
    refine ⟨N ⊔ Submodule.span R {x}, ?_, x, mkIdeal x hx hpx, hq_prime, rfl, hmk_iff x hx hpx⟩
    rw [lt_iff_le_and_ne]
    refine ⟨le_sup_left, fun heq => hx ?_⟩
    rw [heq]
    exact (le_sup_right : Submodule.span R {x} ≤ _) (Submodule.mem_span_singleton_self x)
  have hall : ∀ N : Submodule R M, Relation.ReflTransGen (PrimeStep ρ) N ⊤ := by
    intro N
    refine WellFounded.induction wellFounded_gt
      (C := fun N => Relation.ReflTransGen (PrimeStep ρ) N ⊤) N fun N ih => ?_
    by_cases htop : N = ⊤
    · rw [htop]
    · have hlt : N < ⊤ := lt_of_le_of_ne le_top htop
      obtain ⟨L, hNL, hstep_NL⟩ := hstep N hlt
      exact Relation.ReflTransGen.head hstep_NL (ih L hNL)
  exact hall ⊥

private lemma part2 (p n : ℕ) [hp : Fact p.Prime] (hn : 1 < n) :
    let := (reduction p n hn).toAlgebra
    Module.Finite (Series (p ^ n)) (Series p) ∧
      ¬ HasElementaryForm (Series (p ^ n)) (Series p) := by
  let := (reduction p n hn).toAlgebra
  let R := Series (p ^ n)
  let D := Series p
  let ρ := reduction p n hn
  have hfin : Module.Finite R D := by
    refine Module.Finite.of_surjective (Algebra.linearMap R D) ?_
    exact reduction_surj p n hn
  refine ⟨hfin, ?_⟩
  rintro ⟨r, s, P, e, hP, f, hker, hcok⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_ne
    let j₀ : Fin r := ⟨0, hr_pos⟩
    have hdvd_prev : p ^ (n - 1) ∣ p ^ n := Nat.pow_dvd_pow p (by omega)
    let ρ_prev : R →+* Series (p ^ (n - 1)) :=
      MvPowerSeries.map (ZMod.castHom hdvd_prev (ZMod (p ^ (n - 1))))
    let := ρ_prev.toAlgebra
    let π : ((Fin r → R) × ((i : Fin s) → R ⧸ P i ^ e i)) →ₗ[R] Series (p ^ (n - 1)) :=
      { toFun := fun uv => ρ_prev (uv.1 j₀)
        map_add' := fun u v => map_add ρ_prev _ _
        map_smul' := fun a uv => by
          change ρ_prev (a * uv.1 j₀) = ρ_prev a * ρ_prev (uv.1 j₀)
          exact map_mul ρ_prev _ _ }
    have hπ_surj : Function.Surjective π := by
      intro d
      let s₀ : R := fun e => ((MvPowerSeries.coeff e d).val : ZMod (p ^ n))
      let u : Fin r → R := fun _ => s₀
      refine ⟨(u, 0), MvPowerSeries.ext fun e => ?_⟩
      change MvPowerSeries.coeff e (ρ_prev s₀) = MvPowerSeries.coeff e d
      rw [MvPowerSeries.coeff_map]
      change (ZMod.castHom hdvd_prev (ZMod (p ^ (n - 1))))
          ((MvPowerSeries.coeff e d).val : ZMod (p ^ n)) = MvPowerSeries.coeff e d
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hrange_le : LinearMap.range f ≤ LinearMap.ker π := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      change ρ_prev ((f x).1 j₀) = 0
      have hp_zero : (p : R) • x = 0 := by
        change ρ (p : R) * x = 0
        have hpD : ρ (p : R) = 0 := by
          rw [map_natCast,
            ← map_natCast (MvPowerSeries.C (σ := Fin 2) (R := ZMod p)) p,
            ZMod.natCast_self, map_zero]
        rw [hpD, zero_mul]
      have hpf : (p : R) * (f x).1 j₀ = 0 := by
        have h1 := congrArg (fun uv : (Fin r → R) × ((i : Fin s) → R ⧸ P i ^ e i) => uv.1 j₀)
          (f.map_smul (p : R) x)
        rw [hp_zero, map_zero] at h1
        exact h1.symm
      refine MvPowerSeries.ext fun e => ?_
      rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_zero]
      have hc0 : (p : ZMod (p ^ n)) * MvPowerSeries.coeff e ((f x).1 j₀) = 0 := by
        have := congrArg (MvPowerSeries.coeff e) hpf
        rwa [coeff_natCast_mul_series, MvPowerSeries.coeff_zero] at this
      have hdvd_val : p ^ (n - 1) ∣ (MvPowerSeries.coeff e ((f x).1 j₀)).val := by
        have hmod : p ^ n ∣ p * (MvPowerSeries.coeff e ((f x).1 j₀)).val := by
          have : ((p * (MvPowerSeries.coeff e ((f x).1 j₀)).val : ℕ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simpa using hc0
          exact (ZMod.natCast_eq_zero_iff _ (p ^ n)).mp this
        have hpn : p ^ n = p * p ^ (n - 1) := by
          conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
        exact (mul_dvd_mul_iff_left hp.out.ne_zero).mp (hpn ▸ hmod)
      have hcast : (ZMod.castHom hdvd_prev (ZMod (p ^ (n - 1))))
          (MvPowerSeries.coeff e ((f x).1 j₀)) = 0 := by
        have h2 : ((MvPowerSeries.coeff e ((f x).1 j₀)).val : ZMod (p ^ (n - 1))) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_val
        simpa using h2
      exact hcast
    let q_map : ((Fin r → R) × ((i : Fin s) → R ⧸ P i ^ e i)) ⧸ LinearMap.range f →ₗ[R]
        Series (p ^ (n - 1)) :=
      (LinearMap.range f).liftQ π hrange_le
    have hq_surj : Function.Surjective q_map := fun d => by
      obtain ⟨uv, huv⟩ := hπ_surj d
      exact ⟨Submodule.Quotient.mk uv, huv⟩
    have : Finite (((Fin r → R) × ((i : Fin s) → R ⧸ P i ^ e i)) ⧸ LinearMap.range f) := hcok
    have hfin_prev : Finite (Series (p ^ (n - 1))) := Finite.of_surjective q_map hq_surj
    have hinf_prev : Infinite (Series (p ^ (n - 1))) :=
      series_infinite (p ^ (n - 1)) (one_lt_pow₀ hp.out.one_lt (by omega))
    exact hinf_prev.not_finite hfin_prev
  subst hr0
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.out.one_lt.ne'
  have : Nontrivial D := by
    refine ⟨⟨1, 0, ?_⟩⟩
    intro h10
    have := congrArg (MvPowerSeries.coeff 0) h10
    simp at this
  have : IsDomain D := NoZeroDivisors.to_isDomain D
  have hz_ex : ∀ i : Fin s, ∃ z : R, z ∈ P i ∧ ρ z ≠ 0 := by
    intro i
    have hPi_prime : (P i).IsPrime := (hP i).1
    have hp_mem : (p : R) ∈ P i := by
      apply hPi_prime.mem_of_pow_mem n
      rw [prime_pow_eq_zero_in_series p n hn]
      exact (P i).zero_mem
    have hker_le : RingHom.ker ρ ≤ P i := by
      intro a ha
      obtain ⟨b, rfl⟩ := (reduction_ker p n hn a).mp ha
      exact (P i).mul_mem_right b hp_mem
    have hker_prime : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
    have hker_ne : RingHom.ker ρ ≠ P i := by
      intro heq
      have hmin : P i ∈ minimalPrimes R := by
        refine ⟨⟨hPi_prime, bot_le⟩, fun Q ⟨hQ_prime, _⟩ hQP => ?_⟩
        rw [← heq]
        intro a ha
        obtain ⟨b, rfl⟩ := (reduction_ker p n hn a).mp ha
        have hpQ : (p : R) ∈ Q := by
          apply hQ_prime.mem_of_pow_mem n
          rw [prime_pow_eq_zero_in_series p n hn]
          exact Q.zero_mem
        exact Q.mul_mem_right b hpQ
      have hht0 : (P i).height = 0 := Ideal.height_eq_zero_iff.mpr hmin
      have hht1 : (P i).height = 1 := (hP i).2.1
      rw [hht1] at hht0
      exact one_ne_zero hht0
    have hlt : RingHom.ker ρ < P i := lt_of_le_of_ne hker_le hker_ne
    obtain ⟨z, hzP, hzker⟩ := SetLike.exists_of_lt hlt
    exact ⟨z, hzP, hzker⟩
  choose z hzP hzρ using hz_ex
  let Z : R := ∏ i : Fin s, (z i) ^ (e i)
  have hZ_ann : ∀ x : D, f (Z • x) = 0 := by
    intro x
    rw [f.map_smul]
    ext1
    · exact Subsingleton.elim _ _
    · ext i
      change Z • (f x).2 i = 0
      have hZi : Z ∈ (P i) ^ (e i) := by
        have hdvd : (z i) ^ (e i) ∣ Z := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        obtain ⟨c, hc⟩ := hdvd
        rw [hc]
        exact Ideal.mul_mem_right c _ (Ideal.pow_mem_pow (hzP i) (e i))
      rw [← Ideal.Quotient.mk_out ((f x).2 i)]
      change Ideal.Quotient.mk (P i ^ e i) (Z * Quotient.out ((f x).2 i)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact (P i ^ e i).mul_mem_right _ hZi
  have hρZ_ne : ρ Z ≠ 0 := by
    simp only [Z, map_prod, map_pow]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact pow_ne_zero (e i) (hzρ i)
  have hinj : Function.Injective (fun x : D => (⟨Z • x, hZ_ann x⟩ : LinearMap.ker f)) := by
    intro x₁ x₂ hx
    have h1 : Z • x₁ = Z • x₂ := congrArg Subtype.val hx
    change ρ Z * x₁ = ρ Z * x₂ at h1
    exact mul_left_cancel₀ hρZ_ne h1
  have hinf_D : Infinite D := series_infinite p hp.out.one_lt
  have hinf_ker : Infinite (LinearMap.ker f) := Infinite.of_injective _ hinj
  exact hinf_ker.not_finite hker

end OMA.S_mo_408748.Proof

theorem OMA.solution : type_of% @OMA.S_mo_408748.main := by
  intro p n hp hn
  exact ⟨OMA.S_mo_408748.Proof.part1 p n hn, OMA.S_mo_408748.Proof.part2 p n hn⟩
