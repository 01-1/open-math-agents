import OMAStatements.S_mo_464580
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Restricted
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The counterexample maps the two-variable Tate algebra to the one-variable Tate
algebra by substituting `T` and an integral formal series, then rescaling
`T` by `p`. The second series is chosen so its reduction is transcendental
over the polynomial ring in the first variable. Reduction of integral
restricted series gives polynomials, which detects a nonzero input after
dividing out its common power of `p`.
-/

open scoped Padic Polynomial Topology
open Filter MvPowerSeries

namespace OMA.S_mo_464580

variable {p : ℕ} [Fact p.Prime]

private def restricted (S : Type*) [NormedCommRing S] [IsUltrametricDist S] (σ : Type) :
    Subalgebra S (MvPowerSeries σ S) where
  __ := MvPowerSeries.IsRestricted.subring (fun _ ↦ 1)
  algebraMap_mem' a := by
    rw [← MvPowerSeries.c_eq_algebraMap]
    exact MvPowerSeries.isRestricted_C _ a

private noncomputable abbrev Integral (p : ℕ) [Fact p.Prime] (σ : Type) := restricted ℤ_[p] σ
private noncomputable abbrev Tate (p : ℕ) [Fact p.Prime] (σ : Type) := restricted ℚ_[p] σ

private theorem restricted_iff {S : Type*} [NormedRing S] {σ : Type}
    (f : MvPowerSeries σ S) :
    f.IsRestricted (fun _ ↦ 1) ↔ Tendsto (fun d ↦ ‖coeff d f‖) cofinite (𝓝 0) := by
  simp [MvPowerSeries.IsRestricted, Finsupp.prod]

private theorem mem_restricted {S : Type*} [NormedCommRing S] [IsUltrametricDist S] {σ : Type}
    (f : MvPowerSeries σ S) :
    f ∈ restricted S σ ↔ Tendsto (fun d ↦ ‖coeff d f‖) cofinite (𝓝 0) :=
  restricted_iff f

private theorem padic_p_pos : 0 < (p : ℝ) :=
  Nat.cast_pos.mpr (Fact.out : p.Prime).pos

private theorem p_pow_tendsto : Tendsto (fun n : ℕ ↦ ‖(p : ℚ_[p]) ^ n‖) atTop (𝓝 0) := by
  simp only [norm_pow, Padic.norm_p]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))

private theorem coeff_p_pow_mul {S : Type*} [CommRing S] {σ : Type}
    (q n : ℕ) (f : MvPowerSeries σ S) (d : σ →₀ ℕ) :
    coeff d ((q : MvPowerSeries σ S) ^ n * f) = (q : S) ^ n * coeff d f := by
  rw [← map_natCast (C (σ := σ) (R := S)) q, ← map_pow, coeff_C_mul]

private theorem integral_mem_iff {σ : Type} (f : MvPowerSeries σ ℤ_[p]) :
    f ∈ restricted ℤ_[p] σ ↔
      ∀ n : ℕ, {d | ¬ (p : ℤ_[p]) ^ n ∣ coeff d f}.Finite := by
  rw [mem_restricted, Metric.tendsto_nhds]
  constructor
  · intro h n
    have hn : 0 < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos padic_p_pos _
    have he := h _ hn
    rw [Filter.eventually_cofinite] at he
    refine he.subset ?_
    intro d hd hd'
    apply hd
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hd'
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp hd'.le)
  · intro h ε hε
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    rw [Filter.eventually_cofinite]
    refine (h n).subset ?_
    intro d hd hdiv
    apply hd
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (Ideal.mem_span_singleton.mpr hdiv)).trans_lt hn

private theorem integral_dvd_iff {σ : Type} (n : ℕ) (f : Integral p σ) :
    (p : Integral p σ) ^ n ∣ f ↔ ∀ d, (p : ℤ_[p]) ^ n ∣ coeff d f.val := by
  constructor
  · rintro ⟨g, rfl⟩ d
    exact ⟨coeff d g.val, coeff_p_pow_mul p n g.val d⟩
  · intro h
    choose g hg using h
    let G : MvPowerSeries σ ℤ_[p] := g
    have hG (d) : coeff d G = g d := rfl
    refine ⟨⟨G, (integral_mem_iff _).2 fun m ↦ ?_⟩, ?_⟩
    · refine ((integral_mem_iff _).mp f.property (n + m)).subset ?_
      intro d
      change (¬ (p : ℤ_[p]) ^ m ∣ coeff d G) →
        ¬ (p : ℤ_[p]) ^ (n + m) ∣ coeff d f.val
      intro hbad hgood
      apply hbad
      obtain ⟨z, hz⟩ := hgood
      refine ⟨z, ?_⟩
      rw [hG]
      apply mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
      rw [← hg d, ← mul_assoc, ← pow_add, ← hz]
    · apply Subtype.ext
      apply MvPowerSeries.ext
      intro d
      change coeff d f.val = coeff d ((p : MvPowerSeries σ ℤ_[p]) ^ n * G)
      rw [coeff_p_pow_mul, hG]
      exact hg d

private theorem adic_congr_iff {R : Type*} [CommRing R] (a x y : R) (n : ℕ) :
    x ≡ y [SMOD ((Ideal.span {a}) ^ n • (⊤ : Submodule R R))] ↔ a ^ n ∣ x - y := by
  simp only [SModEq.sub_mem, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top,
    Ideal.mem_span_singleton]

private instance integralComplete (σ : Type) :
    IsAdicComplete (Ideal.span {(p : Integral p σ)}) (Integral p σ) where
  haus' f hf := by
    apply Subtype.ext
    ext d
    simp only [Subalgebra.coe_zero, map_zero]
    apply IsHausdorff.haus' (I := IsLocalRing.maximalIdeal ℤ_[p])
    intro n
    rw [PadicInt.maximalIdeal_eq_span_p, adic_congr_iff, sub_zero]
    have h := (adic_congr_iff _ _ _ _).mp (hf n)
    rw [sub_zero] at h
    exact (integral_dvd_iff n f).mp h d
  prec' f hf := by
    classical
    have hcoord (d : σ →₀ ℕ) : ∃ a : ℤ_[p], ∀ n, (p : ℤ_[p]) ^ n ∣ coeff d (f n).val - a := by
      have H := IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal ℤ_[p])
        (fun n ↦ coeff d (f n).val)
      simp only [PadicInt.maximalIdeal_eq_span_p, adic_congr_iff] at H
      refine H fun {m n} hmn ↦ ?_
      exact (integral_dvd_iff m (f m - f n)).mp ((adic_congr_iff _ _ _ _).mp (hf hmn)) d
    choose g hg using hcoord
    let G : MvPowerSeries σ ℤ_[p] := g
    have hG (d) : coeff d G = g d := rfl
    refine ⟨⟨G, (integral_mem_iff _).2 fun n ↦ ?_⟩, ?_⟩
    · refine ((integral_mem_iff _).mp (f n).property n).subset ?_
      intro d
      change (¬ (p : ℤ_[p]) ^ n ∣ coeff d G) →
        ¬ (p : ℤ_[p]) ^ n ∣ coeff d (f n).val
      intro hbad hgood
      apply hbad
      rw [hG, ← sub_sub_cancel (coeff d (f n).val) (g d)]
      exact dvd_sub hgood (hg d n)
    · intro n
      rw [adic_congr_iff, integral_dvd_iff]
      intro d
      simpa only [Subalgebra.coe_sub, map_sub, hG] using hg d n

private theorem toZMod_eq_zero {z : ℤ_[p]} : PadicInt.toZMod z = 0 ↔ (p : ℤ_[p]) ∣ z := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private noncomputable def reducePoly {σ : Type} (f : Integral p σ) : MvPolynomial σ (ZMod p) :=
  ⟨Finsupp.ofSupportFinite (fun d ↦ PadicInt.toZMod (coeff d f.val)) (by
    refine ((integral_mem_iff _).mp f.property 1).subset ?_
    intro d hd
    change PadicInt.toZMod (coeff d f.val) ≠ 0 at hd
    change ¬ (p : ℤ_[p]) ^ 1 ∣ coeff d f.val
    simpa only [pow_one, ← toZMod_eq_zero] using hd)⟩

private theorem reducePoly_coe {σ : Type} (f : Integral p σ) :
    (reducePoly f : MvPowerSeries σ (ZMod p)) = f.val.map PadicInt.toZMod := by
  ext d
  rw [MvPolynomial.coeff_coe, coeff_map]
  rfl

private noncomputable def reduction (σ : Type) : Integral p σ →+* MvPolynomial σ (ZMod p) where
  toFun := reducePoly
  map_zero' := MvPolynomial.coe_injective _ _ (by simp [reducePoly_coe])
  map_one' := MvPolynomial.coe_injective _ _ (by simp [reducePoly_coe])
  map_add' f g := MvPolynomial.coe_injective _ _ (by simp [reducePoly_coe])
  map_mul' f g := MvPolynomial.coe_injective _ _ (by simp [reducePoly_coe])

private theorem reduction_surjective (σ : Type) :
    Function.Surjective (reduction (p := p) σ) := by
  classical
  intro f
  obtain ⟨g, hg⟩ := MvPolynomial.map_surjective (σ := σ) PadicInt.toZMod
    (show Function.Surjective (PadicInt.toZMod : ℤ_[p] →+* ZMod p) from by
      intro z
      exact ⟨z.val, by simp⟩) f
  have h : (g : MvPowerSeries σ ℤ_[p]) ∈ restricted ℤ_[p] σ := by
    apply (integral_mem_iff _).2
    intro n
    refine g.support.finite_toSet.subset fun d hd ↦ ?_
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    intro hz
    exact hd (by rw [MvPolynomial.coeff_coe, hz]; exact dvd_zero _)
  refine ⟨⟨g, h⟩, MvPolynomial.coe_injective _ _ ?_⟩
  change ((reducePoly ⟨g, h⟩ : MvPolynomial σ (ZMod p)) : MvPowerSeries σ (ZMod p)) = _
  rw [reducePoly_coe, ← hg]
  ext d
  simp [MvPolynomial.coeff_map]

private theorem reduction_ker (σ : Type) :
    RingHom.ker (reduction (p := p) σ) = Ideal.span {(p : Integral p σ)} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, ← pow_one (p : Integral p σ),
    integral_dvd_iff]
  constructor
  · intro h d
    have H := congrArg (fun g : MvPolynomial σ (ZMod p) ↦ MvPolynomial.coeff d g) h
    change PadicInt.toZMod (coeff d f.val) = _ at H
    simpa only [pow_one] using toZMod_eq_zero.mp (by simpa using H)
  · intro h
    apply MvPolynomial.ext
    intro d
    change PadicInt.toZMod (coeff d f.val) = _
    simpa only [MvPolynomial.coeff_zero] using toZMod_eq_zero.mpr (by simpa only [pow_one] using h d)

-- Lift generators of a prime ideal modulo the principal ideal. For primes
-- avoiding its generator, compute the coefficients by successive approximation.
private theorem isNoetherianRing_of_complete {R S : Type*} [CommRing R] [CommRing S]
    [IsNoetherianRing S] (a : R) [IsAdicComplete (Ideal.span {a}) R]
    (f : R →+* S) (hf : Function.Surjective f) (hker : RingHom.ker f = Ideal.span {a}) :
    IsNoetherianRing R := by
  classical
  refine IsNoetherianRing.of_prime fun P hP ↦ ?_
  obtain ⟨m, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (P.map f).fg_of_isNoetherianRing
  rw [Ideal.submodule_span_eq] at hg
  have hLift (i : Fin m) : ∃ x ∈ P, f x = g i := by
    have hi : g i ∈ P.map f := hg ▸ Ideal.mem_span_range_self
    exact (Ideal.mem_map_iff_of_surjective f hf).mp hi
  choose b hb hfb using hLift
  let J : Ideal R := Ideal.span (Set.range b)
  have hJP : J ≤ P := Ideal.span_le.mpr (Set.range_subset_iff.mpr hb)
  have hJfg : J.FG := Submodule.fg_iff_exists_fin_generating_family.mpr
    ⟨m, b, Ideal.submodule_span_eq⟩
  have hmap : J.map f = P.map f := by
    rw [Ideal.map_span, ← Set.range_comp, show f ∘ b = g from funext hfb, hg]
  have hstep (x : R) (hx : x ∈ P) :
      ∃ c : Fin m → R, ∃ y : R, x = (∑ i, c i * b i) + a * y := by
    have hh : x ∈ J ⊔ RingHom.ker f := by
      change x ∈ J ⊔ Ideal.comap f ⊥
      rw [← Ideal.comap_map_of_surjective _ hf, hmap]
      exact Ideal.mem_map_of_mem f hx
    rw [hker, Submodule.mem_sup] at hh
    obtain ⟨u, hu, v, hv, huv⟩ := hh
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hu
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hv
    exact ⟨c, y, huv.symm.trans (by rw [hc, mul_comm a y])⟩
  by_cases ha : a ∈ P
  · have hEq : P = J ⊔ Ideal.span {a} := by
      refine le_antisymm (fun x hx ↦ ?_) (sup_le hJP (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)))
      rw [Submodule.mem_sup]
      obtain ⟨c, y, hxy⟩ := hstep x hx
      exact ⟨_, Ideal.mem_span_range_iff_exists_fun.mpr ⟨c, rfl⟩, _,
        Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), hxy.symm⟩
    rw [hEq]
    exact Submodule.FG.sup hJfg (Submodule.fg_span_singleton a)
  · have hstep' (x : P) :
        ∃ c : Fin m → R, ∃ y : P, (x : R) = (∑ i, c i * b i) + a * y := by
      obtain ⟨c, y, hxy⟩ := hstep x x.property
      have hy : a * y ∈ P := by
        rw [show a * y = (x : R) - ∑ i, c i * b i by rw [hxy]; ring]
        exact P.sub_mem x.property (P.sum_mem fun i _ ↦ P.mul_mem_left _ (hb i))
      exact ⟨c, ⟨y, (hP.mem_or_mem hy).resolve_left ha⟩, hxy⟩
    choose digits next next_eq using hstep'
    have hPJ : P ≤ J := by
      intro x hx
      let r : ℕ → P := Nat.rec ⟨x, hx⟩ (fun _ y ↦ next y)
      let c : ℕ → Fin m → R := fun n i ↦ ∑ j ∈ Finset.range n, a ^ j * digits (r j) i
      have hCauchy (i : Fin m) {u v : ℕ} (huv : u ≤ v) :
          c u i ≡ c v i [SMOD ((Ideal.span {a}) ^ u • (⊤ : Submodule R R))] := by
        rw [adic_congr_iff]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le huv
        simp only [c, Finset.sum_range_add, sub_add_cancel_left, dvd_neg]
        exact Finset.dvd_sum fun j _ ↦ by rw [pow_add, mul_assoc]; exact dvd_mul_right _ _
      have hLim (i : Fin m) := IsPrecomplete.prec' (I := Ideal.span {a}) (c · i) (hCauchy i)
      choose l hl using hLim
      have hApprox (n : ℕ) : x = (∑ i, c n i * b i) + a ^ n * (r n).val := by
        induction n with
        | zero => simp [c, r]
        | succ n ih =>
          calc
            x = (∑ i, c n i * b i) + a ^ n * (r n).val := ih
            _ = (∑ i, c (n + 1) i * b i) + a ^ (n + 1) * (r (n + 1)).val := by
              have hr : (r n).val = (∑ i, digits (r n) i * b i) + a * (r (n + 1)).val :=
                next_eq (r n)
              rw [hr]
              simp only [c, Finset.sum_range_succ, add_mul, Finset.sum_add_distrib, mul_add,
                Finset.mul_sum, pow_succ, mul_assoc]
              ring
      have hx_eq : x = ∑ i, l i * b i := by
        rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {a})]
        intro n
        rw [adic_congr_iff]
        have H : a ^ n ∣ ∑ i, (c n i - l i) * b i :=
          Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left ((adic_congr_iff _ _ _ _).mp (hl i n)) _
        rw [hApprox n, add_comm _ (a ^ n * (r n).val), add_sub_assoc, ← Finset.sum_sub_distrib]
        simp only [← sub_mul]
        exact dvd_add (dvd_mul_right _ _) H
      exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨l, hx_eq.symm⟩
    exact (le_antisymm hPJ hJP) ▸ hJfg

private instance integralNoetherian (σ : Type) [Finite σ] :
    IsNoetherianRing (Integral p σ) :=
  isNoetherianRing_of_complete (p : Integral p σ) (reduction σ)
    (reduction_surjective σ) (reduction_ker σ)

private noncomputable def integralInclusion (σ : Type) : Integral p σ →+* Tate p σ :=
  ((MvPowerSeries.map PadicInt.Coe.ringHom).comp (restricted ℤ_[p] σ).toSubring.subtype).codRestrict
    (restricted ℚ_[p] σ).toSubring (fun f ↦ by
      change f.val.map PadicInt.Coe.ringHom ∈ restricted ℚ_[p] σ
      rw [mem_restricted]
      simp only [coeff_map]
      exact (mem_restricted _).mp f.property)

private theorem integralInclusion_injective (σ : Type) :
    Function.Injective (integralInclusion (p := p) σ) := by
  intro f g h
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro d
  apply PadicInt.ext
  have H := congrArg (fun v : Tate p σ ↦ coeff d v.val) h
  change coeff d (f.val.map PadicInt.Coe.ringHom) =
    coeff d (g.val.map PadicInt.Coe.ringHom) at H
  rwa [coeff_map, coeff_map] at H

private theorem integralInclusion_range_iff {σ : Type} (f : Tate p σ) :
    f ∈ (integralInclusion σ).range ↔ ∀ d, ‖coeff d f.val‖ ≤ 1 := by
  constructor
  · rintro ⟨g, rfl⟩ d
    change ‖coeff d (g.val.map PadicInt.Coe.ringHom)‖ ≤ 1
    rw [coeff_map]
    exact PadicInt.norm_le_one _
  · intro h
    let g : MvPowerSeries σ ℤ_[p] := fun d ↦ ⟨coeff d f.val, h d⟩
    have hg : g ∈ restricted ℤ_[p] σ := by
      rw [mem_restricted]
      exact (mem_restricted _).mp f.property
    refine ⟨⟨g, hg⟩, Subtype.ext (MvPowerSeries.ext fun d ↦ ?_)⟩
    change coeff d (g.map PadicInt.Coe.ringHom) = _
    rw [coeff_map]
    rfl

private theorem tate_clear_denominators {σ : Type} (f : Tate p σ) :
    ∃ n : ℕ, (p : Tate p σ) ^ n * f ∈ (integralInclusion σ).range := by
  classical
  have h := (Metric.tendsto_nhds.mp ((mem_restricted _).mp f.property)) 1 zero_lt_one
  simp only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    Filter.eventually_cofinite] at h
  let F := h.toFinset
  let M : ℝ := 1 + ∑ d ∈ F, ‖coeff d f.val‖
  have hM (d) : ‖coeff d f.val‖ ≤ M := by
    have hsum : 0 ≤ ∑ d ∈ F, ‖coeff d f.val‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    by_cases hd : d ∈ F
    · exact (Finset.single_le_sum (fun i _ ↦ norm_nonneg (coeff i f.val)) hd).trans
        (by dsimp [M]; linarith)
    · have hd' : ‖coeff d f.val‖ < 1 := by simpa [F] using hd
      dsimp [M]
      linarith
  have ht : Tendsto (fun n : ℕ ↦ ‖(p : ℚ_[p]) ^ n‖ * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using Tendsto.mul_const M (p_pow_tendsto (p := p))
  have hlim := Metric.tendsto_nhds.mp ht 1 zero_lt_one
  obtain ⟨n, hn⟩ := eventually_atTop.mp hlim
  have hn' : ‖(p : ℚ_[p]) ^ n‖ * M < 1 := by
    have hM₀ : 0 ≤ M := by
      dsimp [M]
      positivity
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hM₀)]
      using hn n le_rfl
  refine ⟨n, (integralInclusion_range_iff _).mpr fun d ↦ ?_⟩
  change ‖coeff d ((p : MvPowerSeries σ ℚ_[p]) ^ n * f.val)‖ ≤ 1
  rw [coeff_p_pow_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hM d) (norm_nonneg _)).trans hn'.le

private noncomputable instance integralAlgebra (σ : Type) : Algebra (Integral p σ) (Tate p σ) :=
  (integralInclusion σ).toAlgebra

private theorem padic_p_ne_zero : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private theorem tate_p_unit (σ : Type) : IsUnit (p : Tate p σ) := by
  have h : IsUnit (p : ℚ_[p]) := isUnit_iff_ne_zero.mpr padic_p_ne_zero
  simpa only [map_natCast] using h.map (algebraMap ℚ_[p] (Tate p σ))

private instance tateLocalization (σ : Type) : IsLocalization.Away (p : Integral p σ) (Tate p σ) :=
  IsLocalization.Away.mk _
    (by change IsUnit (integralInclusion σ (p : Integral p σ)); simpa only [map_natCast] using tate_p_unit (p := p) σ)
    (fun f ↦ by
      obtain ⟨n, g, hg⟩ := tate_clear_denominators f
      change integralInclusion σ g = _ at hg
      exact ⟨n, g, by simpa [RingHom.algebraMap_toAlgebra, mul_comm] using hg.symm⟩)
    (fun a b h ↦ ⟨0, by rw [(integralInclusion_injective σ) h]⟩)

private instance tateNoetherian (σ : Type) [Finite σ] : IsNoetherianRing (Tate p σ) :=
  IsLocalization.isNoetherianRing (Submonoid.powers (p : Integral p σ)) _
    (inferInstance : IsNoetherianRing (Integral p σ))

private theorem tate_ringOfDefinition (σ : Type) :
    IsRingOfDefinition p (integralInclusion (p := p) σ).range := by
  refine ⟨?_, tate_clear_denominators, ?_⟩
  · intro z
    exact ⟨algebraMap ℤ_[p] (Integral p σ) z, by
      apply Subtype.ext
      simp [integralInclusion, MvPowerSeries.algebraMap_apply]
      rfl⟩
  · intro f hf
    apply Subtype.ext
    ext d
    simp only [Subalgebra.coe_zero, map_zero]
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨n, hn⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (p_pow_tendsto (p := p))) ε hε)
    obtain ⟨g, hg, hfg⟩ := hf n
    rw [hfg]
    change ‖coeff d ((p : MvPowerSeries σ ℚ_[p]) ^ n * g.val)‖ ≤ 0 + ε
    rw [coeff_p_pow_mul, norm_mul, zero_add]
    have H : ‖(p : ℚ_[p]) ^ n‖ < ε := by
      simpa [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hn n le_rfl
    exact (mul_le_of_le_one_right (norm_nonneg _) ((integralInclusion_range_iff g).mp hg d)).trans H.le

private theorem integral_p_ne_zero (σ : Type) : (p : Integral p σ) ≠ 0 := by
  intro h
  have H := congrArg (integralInclusion (p := p) σ) h
  have H' : (p : Tate p σ) = 0 := by simpa only [map_natCast, map_zero] using H
  exact padic_p_ne_zero (by
    simpa using congrArg (fun f : Tate p σ ↦ constantCoeff f.val) H')

private theorem integral_p_jacobson (σ : Type) :
    (p : Integral p σ) ∈ Ring.jacobson (Integral p σ) := by
  rw [← Ideal.jacobson_bot]
  exact IsAdicComplete.le_jacobson_bot (Ideal.span {(p : Integral p σ)})
    (Ideal.subset_span (Set.mem_singleton _))

private theorem integral_dim_one_variable : ringKrullDim (Integral p Unit) = 2 := by
  let e := RingHom.quotientKerEquivOfSurjective (reduction_surjective (p := p) Unit)
  have h : ringKrullDim (Integral p Unit ⧸ Ideal.span {(p : Integral p Unit)}) = 1 := by
    rw [← reduction_ker, ringKrullDim_eq_of_ringEquiv e,
      ringKrullDim_eq_of_ringEquiv (MvPolynomial.uniqueAlgEquiv (ZMod p) Unit).toRingEquiv,
      Polynomial.ringKrullDim_of_isNoetherianRing]
    simp
  rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson
    (IsSMulRegular.of_ne_zero (M := Integral p Unit) (integral_p_ne_zero Unit))
    (integral_p_jacobson Unit), h]
  norm_num

-- A chain from the localization can be extended by a maximal ideal upstairs,
-- because maximal ideals of the integral ring contain p.
private theorem tate_dim_le_one : ringKrullDim (Tate p Unit) ≤ 1 := by
  rw [ringKrullDim, Order.krullDim_le_one_iff]
  intro q
  by_contra! H
  obtain ⟨r, hr⟩ := not_isMin_iff.mp H.1
  obtain ⟨s, hs⟩ := not_isMax_iff.mp H.2
  let e := IsLocalization.primeSpectrumOrderIso (Submonoid.powers (p : Integral p Unit))
    (Tate p Unit)
  have he : StrictMono (fun x ↦ (e x).val) := fun _ _ h ↦ e.strictMono h
  have hsp : (p : Integral p Unit) ∉ (e s).val.asIdeal := by
    intro h
    exact Set.disjoint_left.mp (e s).property (Submonoid.mem_powers _) h
  obtain ⟨M, hM, hsM⟩ := Ideal.exists_le_maximal (e s).val.asIdeal (e s).val.isPrime.ne_top
  let m : PrimeSpectrum (Integral p Unit) := ⟨M, hM.isPrime⟩
  have hsm : (e s).val < m := lt_of_le_of_ne hsM (fun h ↦ hsp (by
    rw [h]
    exact @Ring.jacobson_le_of_isMaximal _ _ M hM _ (integral_p_jacobson Unit)))
  let l : LTSeries (PrimeSpectrum (Integral p Unit)) :=
    (((RelSeries.singleton {ab | ab.1 < ab.2} (e r).val).snoc (e q).val (he hr)).snoc
      (e s).val (he hs)).snoc m hsm
  have hl := Order.LTSeries.length_le_krullDim l
  change (3 : WithBot ℕ∞) ≤ ringKrullDim (Integral p Unit) at hl
  rw [integral_dim_one_variable] at hl
  norm_num at hl

private noncomputable def tateX {σ : Type} (i : σ) : Tate p σ :=
  ⟨X i, MvPowerSeries.isRestricted_monomial _ _ 1⟩

private def keepVariable : Unit ↪ Option Unit :=
  ⟨some, Option.some_injective _⟩

private noncomputable def projectVariable : Tate p (Option Unit) →ₐ[ℚ_[p]] Tate p Unit :=
  ((killCompl keepVariable).comp (restricted ℚ_[p] (Option Unit)).val).codRestrict
    (restricted ℚ_[p] Unit) (fun f ↦ by
      change killCompl keepVariable f.val ∈ restricted ℚ_[p] Unit
      rw [mem_restricted]
      simp only [coeff_killCompl]
      exact ((mem_restricted _).mp f.property).comp (Finsupp.embDomain_injective _).tendsto_cofinite)

private theorem projectVariable_kills :
    projectVariable (p := p) (tateX none) = 0 := by
  apply Subtype.ext
  exact killCompl_X_eq_zero (by simp [keepVariable])

private theorem projectVariable_keeps :
    projectVariable (p := p) (tateX (some ())) = tateX () := by
  apply Subtype.ext
  exact killCompl_X (e := keepVariable) ()

private noncomputable def evalConstant (σ : Type) : Tate p σ →+* ℚ_[p] :=
  MvPowerSeries.constantCoeff.comp (restricted ℚ_[p] σ).toSubring.subtype

private theorem tateX_ne_zero {σ : Type} (i : σ) : tateX (p := p) i ≠ 0 := by
  classical
  intro h
  have H := congrArg (fun u : Tate p σ ↦ coeff (Finsupp.single i 1) u.val) h
  simp [tateX, coeff_X] at H

private instance formalDomain (σ : Type) [Finite σ] (R : Type) [CommRing R] [IsDomain R] :
    IsDomain (MvPowerSeries σ R) :=
  NoZeroDivisors.to_isDomain _

private instance tateDomain (σ : Type) [Finite σ] : IsDomain (Tate p σ) :=
  Function.Injective.isDomain (restricted ℚ_[p] σ).val Subtype.val_injective

private theorem two_le_tate_dim : 2 ≤ ringKrullDim (Tate p (Option Unit)) := by
  let r : PrimeSpectrum (Tate p (Option Unit)) := ⟨⊥, Ideal.isPrime_bot⟩
  let q : PrimeSpectrum (Tate p (Option Unit)) :=
    ⟨RingHom.ker (projectVariable (p := p)).toRingHom, RingHom.ker_isPrime _⟩
  let s : PrimeSpectrum (Tate p (Option Unit)) :=
    ⟨RingHom.ker ((evalConstant (p := p) Unit).comp (projectVariable (p := p)).toRingHom),
      RingHom.ker_isPrime _⟩
  have hrq : r < q := by
    refine lt_of_le_of_ne (show (⊥ : Ideal _) ≤ q.asIdeal from bot_le) (fun h ↦ ?_)
    have hX : tateX (p := p) (none : Option Unit) ∈ q.asIdeal := projectVariable_kills
    rw [← h] at hX
    exact tateX_ne_zero _ hX
  have hqs : q < s := by
    refine lt_of_le_of_ne (fun f hf ↦ ?_) (fun h ↦ ?_)
    · change projectVariable (p := p) f = 0 at hf
      change evalConstant Unit (projectVariable (p := p) f) = 0
      rw [hf, map_zero]
    · have hX : tateX (p := p) (some ()) ∈ s.asIdeal := by
        change evalConstant Unit (projectVariable (p := p) (tateX (some ()))) = 0
        rw [projectVariable_keeps]
        exact constantCoeff_X ()
      rw [← h] at hX
      change projectVariable (p := p) (tateX (some ())) = 0 at hX
      rw [projectVariable_keeps] at hX
      exact tateX_ne_zero _ hX
  exact Order.LTSeries.length_le_krullDim
    (((RelSeries.singleton {ab | ab.1 < ab.2} r).snoc q hrq).snoc s hqs)

-- Over the finite residue field, only countably many series are algebraic
-- over the polynomial ring. A binary choice in each positive degree gives
-- uncountably many series with zero constant coefficient.
private theorem exists_independent_series :
    ∃ g : PowerSeries (ZMod p), PowerSeries.constantCoeff g = 0 ∧
      AlgebraicIndependent (ZMod p) (fun o : Option Unit ↦
        o.elim g (fun _ ↦ PowerSeries.X)) := by
  classical
  let x : Unit → PowerSeries (ZMod p) := fun _ ↦ PowerSeries.X
  let S := Algebra.adjoin (ZMod p) (Set.range x)
  have hx : AlgebraicIndependent (ZMod p) x := by
    rw [algebraicIndependent_unique_type_iff, transcendental_iff_injective]
    have h : Polynomial.aeval (R := ZMod p) (x default) =
        Polynomial.coeToPowerSeries.algHom (R := ZMod p) (ZMod p) := by
      apply Polynomial.algHom_ext
      simp [x]
    rw [h]
    intro f g hfg
    apply Polynomial.coe_injective (ZMod p)
    simpa only [Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self,
      PowerSeries.map_id, id_eq] using hfg
  have : Countable (MvPolynomial Unit (ZMod p)) :=
    AddMonoidAlgebra.coeff_injective.countable
  have : Countable S := by
    change Countable (Algebra.adjoin (ZMod p) (Set.range x))
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact Set.countable_range (MvPolynomial.aeval x)
  suffices H : ∃ g : PowerSeries (ZMod p),
      PowerSeries.constantCoeff g = 0 ∧ Transcendental S g by
    obtain ⟨g, hg, ht⟩ := H
    exact ⟨g, hg, (hx.option_iff_transcendental g).mpr ht⟩
  by_contra! H
  let series (s : Set ℕ) : PowerSeries (ZMod p) :=
    PowerSeries.mk (fun | 0 => 0 | n + 1 => if n ∈ s then 1 else 0)
  have : IsDomain S := Function.Injective.isDomain S.val Subtype.val_injective
  have : Module.IsTorsionFree S (PowerSeries (ZMod p)) := by
    refine Module.IsTorsionFree.of_smul_eq_zero (fun r m h ↦ ?_)
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun hz ↦ Subtype.ext hz) id
  have : Countable {x : PowerSeries (ZMod p) | IsAlgebraic S x} :=
    Algebraic.countable S _
  let F (s : Set ℕ) : {x : PowerSeries (ZMod p) | IsAlgebraic S x} :=
    ⟨series s, by
      change IsAlgebraic S (series s)
      have hz : PowerSeries.constantCoeff (series s) = 0 := by
        simp [series, PowerSeries.constantCoeff_mk]
      exact not_not.mp (H (series s) hz)⟩
  have hF : Function.Injective F := by
    intro s t h
    have he : series s = series t := congrArg Subtype.val h
    ext n
    have hh := congrArg (PowerSeries.coeff (n + 1)) he
    change n ∈ s ↔ n ∈ t
    simp only [series, PowerSeries.coeff_mk] at hh
    by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp_all
  obtain ⟨e, he⟩ := Countable.exists_injective_nat
    {x : PowerSeries (ZMod p) | IsAlgebraic S x}
  exact Function.cantor_injective (e ∘ F) (he.comp hF)

private theorem exists_integral_coordinates :
    ∃ a : Option Unit → PowerSeries ℤ_[p], ∃ _ : HasSubst a,
      AlgebraicIndependent (ZMod p) (fun i ↦ (a i).map PadicInt.toZMod) := by
  obtain ⟨g, hg, hi⟩ := exists_independent_series (p := p)
  let G : PowerSeries ℤ_[p] := PowerSeries.mk (fun n ↦ (PowerSeries.coeff n g).val)
  have hG : G.map PadicInt.toZMod = g := by
    ext n
    simp [G, PowerSeries.coeff_mk]
  have hG₀ : PowerSeries.constantCoeff G = 0 := by
    simp [G, PowerSeries.constantCoeff_mk, PowerSeries.coeff_zero_eq_constantCoeff, hg]
  let a : Option Unit → PowerSeries ℤ_[p] := fun o ↦ o.elim G (fun _ ↦ PowerSeries.X)
  refine ⟨a, hasSubst_of_constantCoeff_zero (fun o ↦ ?_), ?_⟩
  · cases o
    · exact hG₀
    · exact PowerSeries.constantCoeff_X
  · convert hi using 1
    funext i
    cases i <;> simp [a, hG]

private theorem integral_substitution_injective {a : Option Unit → PowerSeries ℤ_[p]}
    (ha : HasSubst a) (hi : AlgebraicIndependent (ZMod p) (fun i ↦ (a i).map PadicInt.toZMod)) :
    Function.Injective ((substAlgHom ha).comp (restricted ℤ_[p] (Option Unit)).val) := by
  let F : Integral p (Option Unit) →ₐ[ℤ_[p]] PowerSeries ℤ_[p] :=
    (substAlgHom ha).comp (restricted ℤ_[p] (Option Unit)).val
  change Function.Injective F
  have hdiv (f : Integral p (Option Unit)) (hf : F f = 0) :
      (p : Integral p (Option Unit)) ∣ f := by
    change substAlgHom ha f.val = 0 at hf
    have hf' : f.val.subst a = 0 := by simpa only [coe_substAlgHom] using hf
    have h := congrArg (MvPowerSeries.map PadicInt.toZMod) hf'
    rw [MvPowerSeries.map_subst ha, map_zero, ← reducePoly_coe, subst_coe] at h
    have hzero : reducePoly f = 0 := hi (h.trans (map_zero _).symm)
    change reduction (Option Unit) f = 0 at hzero
    have hmem := RingHom.mem_ker.mpr hzero
    rwa [reduction_ker, Ideal.mem_span_singleton] at hmem
  have hPowDiv (f : Integral p (Option Unit)) (hf : F f = 0) (n : ℕ) :
      (p : Integral p (Option Unit)) ^ n ∣ f := by
    induction n generalizing f with
    | zero => simp
    | succ n ih =>
      obtain ⟨g, rfl⟩ := hdiv f hf
      rw [map_mul, map_natCast, mul_eq_zero] at hf
      have hpne : (p : PowerSeries ℤ_[p]) ≠ 0 := by
        intro hh
        have hz := congrArg PowerSeries.constantCoeff hh
        simp only [map_natCast, map_zero] at hz
        exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hz
      have hg := ih g (hf.resolve_left hpne)
      rw [pow_succ']
      exact mul_dvd_mul_left _ hg
  apply (injective_iff_map_eq_zero F).mpr
  intro f hf
  apply IsHausdorff.haus' (I := Ideal.span {(p : Integral p (Option Unit))})
  intro n
  rw [adic_congr_iff, sub_zero]
  exact hPowDiv f hf n

private theorem integral_rescale_restricted (f : PowerSeries ℤ_[p]) :
    PowerSeries.rescale (p : ℤ_[p]) f ∈ restricted ℤ_[p] Unit := by
  change PowerSeries.IsRestricted 1 (PowerSeries.rescale (p : ℤ_[p]) f)
  rw [PowerSeries.isRestricted_iff']
  simp only [one_pow, mul_one, PowerSeries.coeff_rescale, norm_mul]
  refine tendsto_const_nhds.squeeze (p_pow_tendsto (p := p))
    (fun n ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun n ↦ ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

private theorem rescaleAlg_apply {R : Type*} [CommRing R] (r : R) (f : PowerSeries R) :
    PowerSeries.rescaleAlgHom r f = PowerSeries.rescale r f :=
  DFunLike.congr_fun (PowerSeries.coe_rescaleAlgHom r) f

private noncomputable def formalMap {a : Option Unit → PowerSeries ℤ_[p]} (ha : HasSubst a) :
    MvPowerSeries (Option Unit) ℚ_[p] →ₐ[ℚ_[p]] PowerSeries ℚ_[p] :=
  (PowerSeries.rescaleAlgHom (p : ℚ_[p])).comp (substAlgHom (ha.map PadicInt.Coe.ringHom))

private noncomputable def integralMap {a : Option Unit → PowerSeries ℤ_[p]} (ha : HasSubst a) :
    Integral p (Option Unit) →ₐ[ℤ_[p]] Integral p Unit :=
  ((PowerSeries.rescaleAlgHom (p : ℤ_[p])).comp
    ((substAlgHom ha).comp (restricted ℤ_[p] (Option Unit)).val)).codRestrict
    (restricted ℤ_[p] Unit) (fun f ↦ by
      change PowerSeries.rescaleAlgHom (p : ℤ_[p]) (substAlgHom ha f.val) ∈ restricted ℤ_[p] Unit
      simpa only [rescaleAlg_apply, coe_substAlgHom] using
        integral_rescale_restricted (f.val.subst a))

private theorem formalMap_integral {a : Option Unit → PowerSeries ℤ_[p]} (ha : HasSubst a)
    (f : Integral p (Option Unit)) :
    formalMap ha (integralInclusion (Option Unit) f).val =
      (integralInclusion Unit (integralMap ha f)).val := by
  change PowerSeries.rescaleAlgHom (p : ℚ_[p])
    (substAlgHom (ha.map PadicInt.Coe.ringHom) (f.val.map PadicInt.Coe.ringHom)) =
    PowerSeries.map PadicInt.Coe.ringHom
      (PowerSeries.rescaleAlgHom (p : ℤ_[p]) (substAlgHom ha f.val))
  rw [coe_substAlgHom, coe_substAlgHom, ← MvPowerSeries.map_subst ha]
  simp only [rescaleAlg_apply]
  change PowerSeries.rescale (p : ℚ_[p])
      (PowerSeries.map PadicInt.Coe.ringHom (f.val.subst a)) = _
  simpa only [map_natCast] using
    PowerSeries.rescale_map PadicInt.Coe.ringHom (p : ℤ_[p]) (f.val.subst a)

private theorem formalMap_mem {a : Option Unit → PowerSeries ℤ_[p]} (ha : HasSubst a)
    (f : Tate p (Option Unit)) : formalMap ha f.val ∈ restricted ℚ_[p] Unit := by
  obtain ⟨n, g, hg⟩ := tate_clear_denominators f
  have hh := formalMap_integral ha g
  rw [hg] at hh
  change formalMap ha ((p : MvPowerSeries (Option Unit) ℚ_[p]) ^ n * f.val) = _ at hh
  rw [map_mul, map_pow, map_natCast] at hh
  have H : (p : PowerSeries ℚ_[p]) ^ n * formalMap ha f.val ∈ restricted ℚ_[p] Unit :=
    hh ▸ (integralInclusion Unit (integralMap ha g)).property
  have hInv : (algebraMap ℚ_[p] (PowerSeries ℚ_[p])) (((p : ℚ_[p]) ^ n)⁻¹) ∈
      restricted ℚ_[p] Unit := (restricted ℚ_[p] Unit).algebraMap_mem _
  have hMul := (restricted ℚ_[p] Unit).mul_mem hInv H
  rwa [← mul_assoc, ← map_natCast (algebraMap ℚ_[p] (PowerSeries ℚ_[p])) p,
    ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ padic_p_ne_zero), map_one,
    one_mul] at hMul

private noncomputable def tateMap {a : Option Unit → PowerSeries ℤ_[p]} (ha : HasSubst a) :
    Tate p (Option Unit) →ₐ[ℚ_[p]] Tate p Unit :=
  ((formalMap ha).comp (restricted ℚ_[p] (Option Unit)).val).codRestrict
    (restricted ℚ_[p] Unit) (formalMap_mem ha)

private theorem tateMap_integral {a : Option Unit → PowerSeries ℤ_[p]} (ha : HasSubst a)
    (f : Integral p (Option Unit)) :
    tateMap ha (integralInclusion (Option Unit) f) = integralInclusion Unit (integralMap ha f) :=
  Subtype.ext (formalMap_integral ha f)

private theorem integralMap_injective {a : Option Unit → PowerSeries ℤ_[p]} (ha : HasSubst a)
    (hi : AlgebraicIndependent (ZMod p) (fun i ↦ (a i).map PadicInt.toZMod)) :
    Function.Injective (integralMap ha) := by
  intro f g h
  apply integral_substitution_injective ha hi
  change substAlgHom ha f.val = substAlgHom ha g.val
  apply PowerSeries.ext
  intro n
  have H := congrArg (fun u : Integral p Unit ↦ PowerSeries.coeff n u.val) h
  change PowerSeries.coeff n (PowerSeries.rescaleAlgHom (p : ℤ_[p]) (substAlgHom ha f.val)) =
    PowerSeries.coeff n (PowerSeries.rescaleAlgHom (p : ℤ_[p]) (substAlgHom ha g.val)) at H
  simp only [rescaleAlg_apply, PowerSeries.coeff_rescale] at H
  exact mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) H

private theorem tateMap_injective {a : Option Unit → PowerSeries ℤ_[p]} (ha : HasSubst a)
    (hi : AlgebraicIndependent (ZMod p) (fun i ↦ (a i).map PadicInt.toZMod)) :
    Function.Injective (tateMap ha) := by
  apply (injective_iff_map_eq_zero (tateMap ha)).mpr
  intro f hf
  obtain ⟨n, g, hg⟩ := tate_clear_denominators f
  have H := tateMap_integral ha g
  rw [hg, map_mul, hf, mul_zero] at H
  have hg0 : g = 0 := by
    apply integralMap_injective ha hi
    apply integralInclusion_injective Unit
    simpa only [map_zero] using H.symm
  rw [hg0, map_zero] at hg
  exact (mul_eq_zero.mp hg.symm).resolve_left ((tate_p_unit (p := p) (Option Unit)).pow n).ne_zero

private theorem ringOfDefinition_map {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ_[p] A] [Algebra ℚ_[p] B] (e : A ≃ₐ[ℚ_[p]] B) {R : Subring A}
    (hR : IsRingOfDefinition p R) : IsRingOfDefinition p (R.map e.toRingHom) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    exact ⟨_, hR.1 z, e.commutes _⟩
  · intro x
    obtain ⟨n, hn⟩ := hR.2.1 (e.symm x)
    refine ⟨n, ⟨_, hn, ?_⟩⟩
    change e _ = _
    rw [map_mul, map_pow, map_natCast, AlgEquiv.apply_symm_apply]
  · intro x hx
    apply e.symm.injective
    rw [map_zero]
    apply hR.2.2
    intro n
    obtain ⟨_, ⟨r, hr, rfl⟩, h⟩ := hx n
    refine ⟨r, hr, ?_⟩
    rw [h, map_mul, map_pow, map_natCast]
    congr 1
    exact e.symm_apply_apply r

end OMA.S_mo_464580

open OMA.S_mo_464580 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464580.main) := by
  classical
  intro h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha, hi⟩ := exists_integral_coordinates (p := 2)
  let A := ↥(Tate 2 Unit)
  let B := ↥(Tate 2 (Option Unit))
  let eA : ULift A ≃ₐ[ℚ_[2]] A := ULift.algEquiv
  let eB : ULift B ≃ₐ[ℚ_[2]] B := ULift.algEquiv
  have : IsNoetherianRing (ULift A) := isNoetherianRing_of_ringEquiv A eA.symm.toRingEquiv
  have : IsNoetherianRing (ULift B) := isNoetherianRing_of_ringEquiv B eB.symm.toRingEquiv
  let f := eA.symm.toAlgHom.comp ((tateMap ha).comp eB.toAlgHom)
  have hDim : ringKrullDim (ULift A) < ringKrullDim (ULift B) := by
    rw [ringKrullDim_eq_of_ringEquiv eA.toRingEquiv, ringKrullDim_eq_of_ringEquiv eB.toRingEquiv]
    exact (tate_dim_le_one (p := 2)).trans_lt
      ((by norm_num : (1 : WithBot ℕ∞) < 2).trans_le two_le_tate_dim)
  obtain ⟨x, hx, hzero⟩ := h 2 (ULift A) (ULift B)
    ((integralInclusion Unit).range.map eA.symm.toRingHom)
    ((integralInclusion (Option Unit)).range.map eB.symm.toRingHom)
    (ringOfDefinition_map eA.symm (tate_ringOfDefinition Unit))
    (ringOfDefinition_map eB.symm (tate_ringOfDefinition (Option Unit))) hDim f (by
      refine ⟨0, ?_⟩
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      rw [pow_zero, one_mul]
      refine ⟨integralInclusion Unit (integralMap ha g), ⟨integralMap ha g, rfl⟩, ?_⟩
      change eA.symm (integralInclusion Unit (integralMap ha g)) =
        eA.symm (tateMap ha (eB (eB.symm (integralInclusion (Option Unit) g))))
      rw [eB.apply_symm_apply, tateMap_integral])
  have hInj : Function.Injective f :=
    eA.symm.injective.comp ((tateMap_injective ha hi).comp eB.injective)
  exact hx (hInj (hzero.trans (map_zero f).symm))
