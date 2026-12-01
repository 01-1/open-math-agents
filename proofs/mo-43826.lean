import OMAStatements.S_mo_43826
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Ring

open Polynomial

namespace OMA.S_mo_43826

noncomputable section

variable {K : Type*} [Field K]

/-- The power sums of the roots, starting with the first power. -/
private def positiveMoments (s : Multiset K) : PowerSeries K :=
  PowerSeries.mk fun n => (s.map fun c => c ^ (n + 1)).sum

private theorem moments_cons (c : K) (s : Multiset K) :
    positiveMoments (c ::ₘ s) = PowerSeries.mk (fun n => c ^ (n + 1)) + positiveMoments s := by
  ext n
  simp [positiveMoments]

private theorem geometric_mul (c : K) :
    (PowerSeries.mk (fun n => c ^ (n + 1))) * (1 - PowerSeries.C c * PowerSeries.X) =
      PowerSeries.C c := by
  rw [mul_sub, mul_one, ← mul_assoc, ← PowerSeries.X_mul]
  ext (_ | n)
  · simp [PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_X]
  · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul_C, pow_succ]

private theorem reverse_linear (c : K) :
    (X - C c : K[X]).reverse = 1 - C c * X := by
  unfold Polynomial.reverse
  rw [natDegree_X_sub_C]
  rw [sub_eq_add_neg, ← map_neg C, reflect_add, reflect_one_X, reflect_C]
  simp [sub_eq_add_neg]

private theorem derivative_reverse_product (s : Multiset K) :
    let r : K[X] := (s.map fun c => X - C c).prod.reverse
    (r.derivative : PowerSeries K) = -positiveMoments s * (r : PowerSeries K) := by
  induction s using Multiset.induction_on with
  | empty =>
    have hm : positiveMoments (0 : Multiset K) = 0 := by
      ext n
      simp only [positiveMoments, PowerSeries.coeff_mk, Multiset.map_zero, Multiset.sum_zero,
        map_zero]
    simp [hm, show (1 : K[X]).reverse = 1 by simpa using reverse_C (1 : K)]
  | cons c s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, reverse_linear,
      derivative_mul, derivative_sub, derivative_one, derivative_C, derivative_X, zero_sub,
      Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_neg,
      Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X,
      zero_mul, zero_add, mul_one, moments_cons]
    let r : K[X] := (s.map fun c => X - C c).prod.reverse
    let l : PowerSeries K := 1 - PowerSeries.C c * PowerSeries.X
    let g : PowerSeries K := PowerSeries.mk fun n => c ^ (n + 1)
    change -PowerSeries.C c * (r : PowerSeries K) + l * (r.derivative : PowerSeries K) =
      -(g + positiveMoments s) * (l * (r : PowerSeries K))
    have hg : g * l = PowerSeries.C c := geometric_mul c
    rw [ih, ← hg]
    ring

private theorem reverse_map (p : K[X]) {L : Type*} [Field L] (j : K →+* L) :
    (p.map j).reverse = p.reverse.map j := by
  ext n
  simp only [coeff_reverse, coeff_map, natDegree_map_eq_of_injective j.injective]

private theorem map_series_inv {L : Type*} [Field L] (j : K →+* L)
    (p : PowerSeries K) (hp : PowerSeries.constantCoeff p ≠ 0) :
    PowerSeries.map j p⁻¹ = (PowerSeries.map j p)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one _).2
  · rw [← map_mul, PowerSeries.inv_mul_cancel p hp, map_one]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (_root_.map_ne_zero j).2 hp

private theorem trace_pow_eq_root_moment {f : (ZMod 2)[X]} (hf : f.Monic)
    [Fact (Irreducible f)] (n : ℕ) :
    let E := AlgebraicClosure (ZMod 2)
    algebraMap (ZMod 2) E
        (Algebra.trace (ZMod 2) (AdjoinRoot f) ((AdjoinRoot.root f) ^ n)) =
      ((f.aroots E).map fun c => c ^ n).sum := by
  classical
  let E := AlgebraicClosure (ZMod 2)
  let pb := AdjoinRoot.powerBasis hf.ne_zero
  let : Module.Finite (ZMod 2) (AdjoinRoot f) := hf.finite_adjoinRoot
  have hmin : minpoly (ZMod 2) pb.gen = f := AdjoinRoot.minpoly_powerBasis_gen_of_monic hf
  have hs : (f.aroots E).Nodup := by
    exact nodup_roots (PerfectField.separable_of_irreducible (Fact.out : Irreducible f)).map
  change _ = _
  calc
    _ = ∑ σ : AdjoinRoot f →ₐ[ZMod 2] E, (σ pb.gen) ^ n := by
      rw [trace_eq_sum_embeddings E]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_pow]
      rfl
    _ = ∑ c ∈ ((minpoly (ZMod 2) pb.gen).aroots E).toFinset, (c : E) ^ n := by
      rw [← Finset.sum_mem_multiset _ (fun c => (c : E) ^ n) (fun c => c ^ n) (fun _ => rfl)]
      exact Fintype.sum_equiv (pb.liftEquiv' (B := E)) (fun σ => (σ pb.gen) ^ n)
        (fun c => (c : E) ^ n) (fun σ => by rw [PowerBasis.liftEquiv'_apply_coe])
    _ = _ := by
      rw [hmin, Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hs]

private theorem trace_pow_eq_series {f : (ZMod 2)[X]} (hf : f.Monic)
    [Fact (Irreducible f)] (n : ℕ) :
    let r := f.reverse
    Algebra.trace (ZMod 2) (AdjoinRoot f) ((AdjoinRoot.root f) ^ n) =
      PowerSeries.coeff n
        (PowerSeries.C (f.natDegree : ZMod 2) -
          PowerSeries.X * (r.derivative : PowerSeries (ZMod 2)) * (r : PowerSeries (ZMod 2))⁻¹) := by
  let E := AlgebraicClosure (ZMod 2)
  let j : ZMod 2 →+* E := algebraMap (ZMod 2) E
  let p := f.map j
  let s := p.roots
  let r := f.reverse
  let R := p.reverse
  have hp : p.Monic := hf.map j
  have hR : PowerSeries.constantCoeff (R : PowerSeries E) ≠ 0 := by simp [R, hp]
  have hr : PowerSeries.constantCoeff (r : PowerSeries (ZMod 2)) ≠ 0 := by simp [r, hf]
  have hsplit : p.Splits := IsAlgClosed.splits _
  have hcard : s.card = f.natDegree := by
    rw [← hsplit.natDegree_eq_card_roots, natDegree_map_eq_of_injective j.injective]
  have hreverse : r.map j = R := (reverse_map f j).symm
  have hmap : PowerSeries.map j (r : PowerSeries (ZMod 2)) = (R : PowerSeries E) := by
    rw [← Polynomial.polynomial_map_coe, hreverse]
  have hderivMap : PowerSeries.map j (r.derivative : PowerSeries (ZMod 2)) =
      (R.derivative : PowerSeries E) := by
    rw [← Polynomial.polynomial_map_coe, ← derivative_map, hreverse]
  have hderiv : (R.derivative : PowerSeries E) = -positiveMoments s * (R : PowerSeries E) := by
    have hprod := congrArg Polynomial.reverse (hsplit.eq_prod_roots_of_monic hp)
    change R = (s.map fun c => X - C c).prod.reverse at hprod
    rw [hprod]
    exact derivative_reverse_product s
  have hlog : (R.derivative : PowerSeries E) * (R : PowerSeries E)⁻¹ = -positiveMoments s := by
    rw [hderiv, mul_assoc, PowerSeries.mul_inv_cancel _ hR, mul_one]
  change _ = PowerSeries.coeff n
    (PowerSeries.C (f.natDegree : ZMod 2) -
      PowerSeries.X * (r.derivative : PowerSeries (ZMod 2)) * (r : PowerSeries (ZMod 2))⁻¹)
  apply j.injective
  rw [trace_pow_eq_root_moment hf, ← PowerSeries.coeff_map]
  rw [map_sub, map_mul, map_mul, PowerSeries.map_C, PowerSeries.map_X, hderivMap,
    map_series_inv _ _ hr, hmap, mul_assoc, hlog, map_natCast]
  change (s.map fun c => c ^ n).sum = _
  cases n with
  | zero => simp [hcard]
  | succ n =>
    simp only [map_sub, PowerSeries.coeff_succ_C, map_neg,
      PowerSeries.coeff_succ_X_mul, positiveMoments, PowerSeries.coeff_mk, sub_neg_eq_add,
      zero_add]

private theorem coeff_inv_trunc {r : PowerSeries K} {m n : ℕ} (hn : n < m + 1) :
    PowerSeries.coeff n ((r.trunc (m + 1) : PowerSeries K)⁻¹) =
      PowerSeries.coeff n (r⁻¹) := by
  have h0 : PowerSeries.constantCoeff (r.trunc (m + 1) : PowerSeries K) =
      PowerSeries.constantCoeff r := by
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact PowerSeries.coeff_coe_trunc_of_lt (Nat.zero_lt_succ m)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [PowerSeries.coeff_inv, PowerSeries.coeff_inv, h0]
    split_ifs with h
    · rfl
    apply congrArg (fun x : K => -(PowerSeries.constantCoeff r)⁻¹ * x)
    refine Finset.sum_congr rfl fun q hq => ?_
    split_ifs with hq'
    · rw [PowerSeries.coeff_coe_trunc_of_lt
        (lt_of_le_of_lt (Finset.HasAntidiagonal.antidiagonal.fst_le hq) hn), ih q.2 hq' (hq'.trans hn)]
    · rfl

private theorem coeff_log_trunc {r : K[X]} {m n : ℕ} (hn : n < m + 1) :
    let t := PowerSeries.trunc (m + 1) (r : PowerSeries K)
    PowerSeries.coeff n (PowerSeries.X * (t.derivative : PowerSeries K) * (t : PowerSeries K)⁻¹) =
      PowerSeries.coeff n (PowerSeries.X * (r.derivative : PowerSeries K) * (r : PowerSeries K)⁻¹) := by
  dsimp only
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hi := lt_of_le_of_lt (Finset.HasAntidiagonal.antidiagonal.fst_le hq) hn
  have hj := lt_of_le_of_lt (Finset.HasAntidiagonal.antidiagonal.snd_le hq) hn
  rw [coeff_inv_trunc hj]
  congr 1
  obtain ⟨i, j⟩ := q
  change i < m + 1 at hi
  cases i with
  | zero => simp [PowerSeries.constantCoeff_X]
  | succ i =>
    simp only [PowerSeries.coeff_succ_X_mul, Polynomial.coeff_coe, Polynomial.coeff_derivative,
      PowerSeries.coeff_trunc, if_pos hi]

end

end OMA.S_mo_43826

open OMA.S_mo_43826

theorem OMA.solution : type_of% @OMA.S_mo_43826.main := by
  intro a f hirr
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hf : f.Monic := (h01 f.leadingCoeff).resolve_left (leadingCoeff_ne_zero.mpr hirr.ne_zero)
  let : Fact (Irreducible f) := ⟨hirr⟩
  unfold traceFromReciprocal
  conv_lhs => rw [a.as_sum_range_C_mul_X_pow]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [Finset.mem_range] at hn
  rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  change Algebra.trace (ZMod 2) (AdjoinRoot f)
    (algebraMap (ZMod 2) (AdjoinRoot f) (a.coeff n) * AdjoinRoot.root f ^ n) = _
  rw [← Algebra.smul_def, map_smul, smul_eq_mul, trace_pow_eq_series hf]
  apply congrArg (fun x : ZMod 2 => a.coeff n * x)
  rw [map_sub, map_sub, coeff_log_trunc hn]
