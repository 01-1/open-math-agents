import OMAStatements.S_mo_328681

open Function

namespace MO328681Proof

universe u

/-- Dual numbers over `ℂ`, lifted to an arbitrary universe `u`: `ℂ[ε]/(ε²)`. -/
structure DualC : Type u where
  val : ULift.{u} (ℂ × ℂ)

namespace DualC

def mk' (z w : ℂ) : DualC.{u} := ⟨ULift.up (z, w)⟩
def re (x : DualC.{u}) : ℂ := x.val.down.1
def eps (x : DualC.{u}) : ℂ := x.val.down.2

lemma ext {x y : DualC.{u}} (h1 : x.re = y.re) (h2 : x.eps = y.eps) : x = y := by
  cases x with | mk vx =>
  cases y with | mk vy =>
  cases vx with | up px =>
  cases vy with | up py =>
  cases px; cases py
  simp only [re, eps] at h1 h2
  subst h1; subst h2; rfl

@[local simp] lemma mk'_re (z w : ℂ) : (mk'.{u} z w).re = z := rfl
@[local simp] lemma mk'_eps (z w : ℂ) : (mk'.{u} z w).eps = w := rfl

instance : Zero DualC.{u} := ⟨mk' 0 0⟩
instance : One DualC.{u} := ⟨mk' 1 0⟩
instance : Add DualC.{u} := ⟨fun x y => mk' (x.re + y.re) (x.eps + y.eps)⟩
instance : Neg DualC.{u} := ⟨fun x => mk' (-x.re) (-x.eps)⟩
instance : Sub DualC.{u} := ⟨fun x y => mk' (x.re - y.re) (x.eps - y.eps)⟩
instance : Mul DualC.{u} := ⟨fun x y => mk' (x.re * y.re) (x.re * y.eps + x.eps * y.re)⟩

@[local simp] lemma zero_re : (0 : DualC.{u}).re = 0 := rfl
@[local simp] lemma zero_eps : (0 : DualC.{u}).eps = 0 := rfl
@[local simp] lemma one_re : (1 : DualC.{u}).re = 1 := rfl
@[local simp] lemma one_eps : (1 : DualC.{u}).eps = 0 := rfl
@[local simp] lemma add_re (x y : DualC.{u}) : (x + y).re = x.re + y.re := rfl
@[local simp] lemma add_eps (x y : DualC.{u}) : (x + y).eps = x.eps + y.eps := rfl
@[local simp] lemma neg_re (x : DualC.{u}) : (-x).re = -x.re := rfl
@[local simp] lemma neg_eps (x : DualC.{u}) : (-x).eps = -x.eps := rfl
@[local simp] lemma sub_re (x y : DualC.{u}) : (x - y).re = x.re - y.re := rfl
@[local simp] lemma sub_eps (x y : DualC.{u}) : (x - y).eps = x.eps - y.eps := rfl
@[local simp] lemma mul_re (x y : DualC.{u}) : (x * y).re = x.re * y.re := rfl
@[local simp] lemma mul_eps (x y : DualC.{u}) : (x * y).eps = x.re * y.eps + x.eps * y.re := rfl

noncomputable instance : NormedCommRing DualC.{u} where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by apply DualC.ext <;> simp <;> ring
  zero_add a := by apply DualC.ext <;> simp
  add_zero a := by apply DualC.ext <;> simp
  add_comm a b := by apply DualC.ext <;> simp <;> ring
  neg_add_cancel a := by apply DualC.ext <;> simp
  sub_eq_add_neg a b := by apply DualC.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply DualC.ext <;> simp <;> ring
  one_mul a := by apply DualC.ext <;> simp
  mul_one a := by apply DualC.ext <;> simp
  left_distrib a b c := by apply DualC.ext <;> simp <;> ring
  right_distrib a b c := by apply DualC.ext <;> simp <;> ring
  zero_mul a := by apply DualC.ext <;> simp
  mul_zero a := by apply DualC.ext <;> simp
  mul_comm a b := by apply DualC.ext <;> simp <;> ring
  norm x := ‖x.re‖ + ‖x.eps‖
  dist x y := ‖x.re - y.re‖ + ‖x.eps - y.eps‖
  dist_self x := by simp
  dist_comm x y := by simp [norm_sub_rev]
  dist_triangle x y z := by
    have h1 : ‖x.re - z.re‖ ≤ ‖x.re - y.re‖ + ‖y.re - z.re‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h2 : ‖x.eps - z.eps‖ ≤ ‖x.eps - y.eps‖ + ‖y.eps - z.eps‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  eq_of_dist_eq_zero {x y} h := by
    have h1 : 0 ≤ ‖x.re - y.re‖ := norm_nonneg _
    have h2 : 0 ≤ ‖x.eps - y.eps‖ := norm_nonneg _
    have hr : ‖x.re - y.re‖ = 0 := by linarith
    have he : ‖x.eps - y.eps‖ = 0 := by linarith
    apply DualC.ext
    · exact sub_eq_zero.mp (norm_eq_zero.mp hr)
    · exact sub_eq_zero.mp (norm_eq_zero.mp he)
  dist_eq x y := by
    simp only [add_re, add_eps, neg_re, neg_eps]
    have h1 : -x.re + y.re = -(x.re - y.re) := by ring
    have h2 : -x.eps + y.eps = -(x.eps - y.eps) := by ring
    rw [h1, h2, norm_neg, norm_neg]
  norm_mul_le a b := by
    change ‖a.re * b.re‖ + ‖a.re * b.eps + a.eps * b.re‖ ≤
      (‖a.re‖ + ‖a.eps‖) * (‖b.re‖ + ‖b.eps‖)
    have h1 : ‖a.re * b.re‖ = ‖a.re‖ * ‖b.re‖ := norm_mul _ _
    have h2 : ‖a.re * b.eps + a.eps * b.re‖ ≤ ‖a.re‖ * ‖b.eps‖ + ‖a.eps‖ * ‖b.re‖ := by
      calc ‖a.re * b.eps + a.eps * b.re‖
          ≤ ‖a.re * b.eps‖ + ‖a.eps * b.re‖ := norm_add_le _ _
        _ = ‖a.re‖ * ‖b.eps‖ + ‖a.eps‖ * ‖b.re‖ := by rw [norm_mul, norm_mul]
    have h3 : 0 ≤ ‖a.eps‖ * ‖b.eps‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith

lemma norm_def (x : DualC.{u}) : ‖x‖ = ‖x.re‖ + ‖x.eps‖ := rfl
lemma dist_def (x y : DualC.{u}) : dist x y = ‖x.re - y.re‖ + ‖x.eps - y.eps‖ := rfl

def algebraMapC : ℂ →+* DualC.{u} where
  toFun c := mk' c 0
  map_one' := rfl
  map_mul' a b := by apply DualC.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply DualC.ext <;> simp

noncomputable instance : NormedAlgebra ℂ DualC.{u} :=
  { algebraMapC.toAlgebra with
    norm_smul_le := fun c x => by
      change ‖(algebraMapC c * x).re‖ + ‖(algebraMapC c * x).eps‖ ≤
        ‖c‖ * (‖x.re‖ + ‖x.eps‖)
      simp only [mul_re, mul_eps, algebraMapC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        mk'_re, mk'_eps, zero_mul, add_zero, norm_mul]
      linarith }

@[local simp] lemma smul_re (c : ℂ) (x : DualC.{u}) : (c • x).re = c * x.re := by
  change (algebraMapC c * x).re = c * x.re
  simp [algebraMapC]

@[local simp] lemma smul_eps (c : ℂ) (x : DualC.{u}) : (c • x).eps = c * x.eps := by
  change (algebraMapC c * x).eps = c * x.eps
  simp [algebraMapC]

noncomputable instance : CompleteSpace DualC.{u} := by
  refine Metric.complete_of_cauchySeq_tendsto fun s hs => ?_
  have hs_re : CauchySeq (fun n => (s n).re) := by
    rw [Metric.cauchySeq_iff] at hs ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [dist_def] at h
    rw [Complex.dist_eq]
    have : 0 ≤ ‖(s m).eps - (s n).eps‖ := norm_nonneg _
    linarith
  have hs_eps : CauchySeq (fun n => (s n).eps) := by
    rw [Metric.cauchySeq_iff] at hs ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [dist_def] at h
    rw [Complex.dist_eq]
    have : 0 ≤ ‖(s m).re - (s n).re‖ := norm_nonneg _
    linarith
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hs_re
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hs_eps
  refine ⟨mk' z w, ?_⟩
  rw [Metric.tendsto_atTop] at hz hw ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := hz (ε / 2) (half_pos hε)
  obtain ⟨N2, hN2⟩ := hw (ε / 2) (half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  rw [Complex.dist_eq] at h1 h2
  rw [dist_def, mk'_re, mk'_eps]
  linarith

/-- The Euler derivation `D(z + wε) = wε` on `ℂ[ε]/(ε²)`. -/
noncomputable def eulerDeriv : Derivation ℂ DualC.{u} DualC.{u} where
  toFun x := mk' 0 x.eps
  map_add' x y := by apply DualC.ext <;> simp
  map_smul' c x := by apply DualC.ext <;> simp
  map_one_eq_zero' := by apply DualC.ext <;> simp
  leibniz' x y := by
    change mk' 0 (x.re * y.eps + x.eps * y.re) = x * mk' 0 y.eps + y * mk' 0 x.eps
    apply DualC.ext
    · simp
    · simp; ring

def epsElem : DualC.{u} := mk' 0 1

lemma eulerDeriv_epsElem : eulerDeriv.{u} epsElem = epsElem := by
  apply DualC.ext <;> simp [eulerDeriv, epsElem]

lemma eulerDeriv_iterate_epsElem (n : ℕ) :
    ((fun b : DualC.{u} => eulerDeriv b)^[n]) epsElem = epsElem := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    exact eulerDeriv_epsElem

lemma epsElem_ne_zero : epsElem.{u} ≠ 0 := by
  intro h
  have h1 : epsElem.{u}.eps = (0 : DualC.{u}).eps := congrArg DualC.eps h
  simp [epsElem] at h1

lemma epsElem_sq : epsElem.{u} * epsElem.{u} = 0 := by
  apply DualC.ext <;> simp [epsElem]

end DualC

end MO328681Proof

open MO328681Proof in
theorem OMA.solution : type_of% @OMA.S_mo_328681.main := by
  intro h
  have hres := h DualC DualC.eulerDeriv DualC.epsElem (by
    intro φ _
    refine ⟨0, ?_⟩
    simp only [Function.iterate_zero, id_eq]
    have hsq : φ DualC.epsElem * φ DualC.epsElem = 0 := by
      rw [← map_mul, DualC.epsElem_sq, map_zero]
    exact mul_self_eq_zero.mp hsq)
  obtain ⟨k, hk⟩ := hres
  rw [DualC.eulerDeriv_iterate_epsElem k] at hk
  exact DualC.epsElem_ne_zero hk
