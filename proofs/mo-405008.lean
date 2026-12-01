import OMAStatements.S_mo_405008
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RingTheory.Ideal.Maps

namespace OMA.S_mo_405008

open Polynomial

noncomputable section

private abbrev Quat := Quaternion ℚ
private abbrev Ambient := Polynomial Quat

private def quatI : Quat := ⟨0, 1, 0, 0⟩
private def quatJ : Quat := ⟨0, 0, 1, 0⟩

/-- The polynomial variable acts by right multiplication by the quaternion `i`.
Coefficients act by left multiplication, which commutes with this action. -/
private def action : Ambient →+* Module.End ℚ Quat :=
  Polynomial.eval₂RingHom' (Algebra.lmul ℚ Quat).toRingHom (LinearMap.mulRight ℚ quatI)
    (fun a => LinearMap.ext fun b => (mul_assoc a b quatI).symm)

@[simp] private theorem act_C (a b : Quat) : action (C a) b = a * b := by
  change (Polynomial.eval₂ _ _ (C a) : Module.End ℚ Quat) b = _
  rw [eval₂_C]
  rfl

@[simp] private theorem act_X (a : Quat) : action (X : Ambient) a = a * quatI := by
  change (Polynomial.eval₂ _ _ (X : Ambient) : Module.End ℚ Quat) a = _
  rw [eval₂_X]
  rfl

private theorem act_mul (a b : Ambient) (q : Quat) :
    action (a * b) q = action a (action b q) := by
  rw [map_mul]
  rfl

private theorem act_add (a b : Ambient) (q : Quat) :
    action (a + b) q = action a q + action b q := by
  rw [map_add]
  rfl

private theorem act_sub (a b : Ambient) (q : Quat) :
    action (a - b) q = action a q - action b q := by
  rw [map_sub]
  rfl

private theorem act_one (q : Quat) : action (1 : Ambient) q = q := by
  rw [map_one]
  rfl

/-- The unital subring whose operators preserve the rational line through `1`. -/
private def stabilizer : Subring Ambient where
  carrier := {a | ∃ r : ℚ, action a 1 = r • (1 : Quat)}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨r + s, by rw [act_add, hr, hs, add_smul]⟩
  neg_mem' := by
    rintro a ⟨r, hr⟩
    exact ⟨-r, by simp [hr]⟩
  mul_mem' := by
    rintro a b ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨s * r, by rw [act_mul, hs, map_smul, hr, ← mul_smul]⟩

private abbrev R := ↥stabilizer

private instance : IsDomain R := stabilizer.subtype_injective.isDomain stabilizer.subtype

private theorem belongs_of_kills {a : Ambient} (ha : action a 1 = 0) : a ∈ stabilizer :=
  ⟨0, by simp [ha]⟩

private theorem kills_mul_right {a b : Ambient} (ha : action a 1 = 0) (hb : b ∈ stabilizer) :
    action (a * b) 1 = 0 := by
  obtain ⟨s, hs⟩ := hb
  rw [act_mul, hs, map_smul, ha, smul_zero]

/-- A proper left ideal of the stabilizer. -/
private def annihilator : Ideal R where
  carrier := {a | action (a : Ambient) 1 = 0}
  zero_mem' := by change action (0 : Ambient) 1 = 0; simp
  add_mem' := by
    intro a b ha hb
    change action (a : Ambient) 1 = 0 at ha
    change action (b : Ambient) 1 = 0 at hb
    change action ((a : Ambient) + (b : Ambient)) 1 = 0
    rw [act_add, ha, hb, add_zero]
  smul_mem' := by
    intro a b hb
    change action (b : Ambient) 1 = 0 at hb
    change action ((a : Ambient) * (b : Ambient)) 1 = 0
    rw [act_mul, hb, map_zero]

private theorem annihilator_proper : annihilator ≠ ⊤ := by
  intro h
  have hmem : (1 : R) ∈ annihilator := h.symm ▸ Submodule.mem_top
  change action (1 : Ambient) 1 = 0 at hmem
  rw [act_one] at hmem
  exact one_ne_zero hmem

private def shift : Ambient := C quatJ
private def inverseShift : Ambient := C (-quatJ)

private def halfReal : Quat := ⟨1 / 2, 0, 0, 0⟩
private def halfI : Quat := ⟨0, 1 / 2, 0, 0⟩

/-- This operator sends `1` to zero and fixes the quaternion `j`. -/
private def projection : Ambient :=
  C halfReal + C halfI * X

private def offDiagonal : Ambient := (1 - projection) * inverseShift

private theorem projection_one : action projection 1 = 0 := by
  rw [projection, act_add, act_mul, act_X, act_C halfReal, act_C halfI]
  apply Quaternion.ext <;> decide +kernel

private theorem projection_j : action projection quatJ = quatJ := by
  rw [projection, act_add, act_mul, act_X, act_C halfReal, act_C halfI]
  apply Quaternion.ext <;> decide +kernel

private theorem offDiagonal_one : action offDiagonal 1 = 0 := by
  rw [offDiagonal, act_mul, inverseShift, act_C, mul_one, act_sub, act_one, map_neg,
    projection_j, sub_self]

private theorem inverseShift_mul_shift : inverseShift * shift = 1 := by
  have h : -quatJ * quatJ = 1 := by
    apply Quaternion.ext <;> decide +kernel
  rw [inverseShift, shift, ← map_mul, h, map_one]

private theorem offDiagonal_j : action offDiagonal quatJ = 1 := by
  have hshift : action shift 1 = quatJ := by simp [shift]
  have hinv : action inverseShift quatJ = 1 := by
    rw [← hshift, ← act_mul, inverseShift_mul_shift, act_one]
  rw [offDiagonal, act_mul, hinv, act_sub, act_one, projection_one, sub_zero]

private theorem split_identity : offDiagonal * shift + projection = 1 := by
  rw [offDiagonal, mul_assoc, inverseShift_mul_shift, mul_one, sub_add_cancel]

private def x : R := ⟨offDiagonal, belongs_of_kills offDiagonal_one⟩
private def h : R := ⟨projection, belongs_of_kills projection_one⟩

private theorem generators_do_not_commute : x * h ≠ h * x := by
  intro heq
  have heval := congrArg (fun r : R => action (r : Ambient) quatJ) heq
  change action (offDiagonal * projection) quatJ = action (projection * offDiagonal) quatJ at heval
  rw [act_mul, projection_j, offDiagonal_j, act_mul, offDiagonal_j, projection_one] at heval
  exact one_ne_zero heval

/-- The right ideal generated by `x` and `h` is the image of this map. -/
private def fromPair : R × R →ₗ[Rᵐᵒᵖ] R :=
  (LinearMap.mulLeft Rᵐᵒᵖ x).comp (LinearMap.fst _ _ _) +
    (LinearMap.mulLeft Rᵐᵒᵖ h).comp (LinearMap.snd _ _ _)

private abbrev P := ↥(LinearMap.range fromPair)

private theorem p_kills (p : P) : action ((p : R) : Ambient) 1 = 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := LinearMap.mem_range.mp p.property
  change x * a + h * b = (p : R) at hab
  rw [← hab]
  change action (offDiagonal * (a : Ambient) + projection * (b : Ambient)) 1 = 0
  rw [act_add, kills_mul_right offDiagonal_one a.property,
    kills_mul_right projection_one b.property, add_zero]

private theorem leftShift_kills (p : P) : action (shift * ((p : R) : Ambient)) 1 = 0 := by
  rw [act_mul, p_kills, map_zero]

private def leftShift (p : P) : R :=
  ⟨shift * ((p : R) : Ambient), belongs_of_kills (leftShift_kills p)⟩

private theorem split (p : P) : x * leftShift p + h * (p : R) = (p : R) := by
  apply Subtype.ext
  change offDiagonal * (shift * ((p : R) : Ambient)) + projection * ((p : R) : Ambient) = _
  rw [← mul_assoc, ← add_mul, split_identity, one_mul]

/-- The identity `offDiagonal * shift + projection = 1` splits the map onto the right ideal. -/
private def sectionMap : P →ₗ[Rᵐᵒᵖ] R × R where
  toFun p := (leftShift p, p)
  map_add' p q := by
    apply Prod.ext
    · apply Subtype.ext
      exact mul_add _ _ _
    · rfl
  map_smul' r p := by
    apply Prod.ext
    · apply Subtype.ext
      exact (mul_assoc _ _ _).symm
    · rfl

private instance : Module.Projective Rᵐᵒᵖ P := by
  let unopLinear : Rᵐᵒᵖ ≃ₗ[Rᵐᵒᵖ] R :=
    { MulOpposite.opAddEquiv.symm with
      map_smul' := fun _ _ => rfl }
  let : Module.Free Rᵐᵒᵖ R :=
    Module.Free.of_basis ((Module.Free.chooseBasis Rᵐᵒᵖ Rᵐᵒᵖ).map unopLinear)
  apply Module.Projective.of_split sectionMap fromPair.rangeRestrict
  apply LinearMap.ext
  intro p
  exact Subtype.ext (split p)

private def xInP : P := fromPair.rangeRestrict (1, 0)
private def hInP : P := fromPair.rangeRestrict (0, 1)

@[simp] private theorem xInP_val : (xInP : R) = x := by
  change x * 1 + h * 0 = x
  simp

@[simp] private theorem hInP_val : (hInP : R) = h := by
  change x * 0 + h * 1 = h
  simp

private instance : Nontrivial P := by
  refine ⟨⟨hInP, 0, fun heq => generators_do_not_commute ?_⟩⟩
  have hz : h = 0 := hInP_val.symm.trans (congrArg (fun p : P => (p : R)) heq)
  rw [hz, mul_zero, zero_mul]

private theorem products_eq_top : rightProducts (N := P) annihilator = ⊤ := by
  apply top_unique
  intro p _
  have hx : MulOpposite.op (leftShift p) • xInP ∈ rightProducts (N := P) annihilator :=
    AddSubgroup.subset_closure ⟨xInP, leftShift p, leftShift_kills p, rfl⟩
  have hh : MulOpposite.op (p : R) • hInP ∈ rightProducts (N := P) annihilator :=
    AddSubgroup.subset_closure ⟨hInP, p, p_kills p, rfl⟩
  have hp : MulOpposite.op (leftShift p) • xInP + MulOpposite.op (p : R) • hInP = p := by
    apply Subtype.ext
    change (xInP : R) * leftShift p + (hInP : R) * (p : R) = (p : R)
    rw [xInP_val, hInP_val, split]
  rw [← hp]
  exact AddSubgroup.add_mem _ hx hh

universe u v

/-- The ring and the right module can be lifted independently. -/
private theorem liftedCounterexample :
    ∃ (S : Type u) (_ : Ring S) (_ : IsDomain S) (M : Type v)
      (_ : AddCommGroup M) (_ : Module Sᵐᵒᵖ M) (_ : Nontrivial M)
      (_ : Module.Projective Sᵐᵒᵖ M) (I : Ideal S),
      I ≠ ⊤ ∧ rightProducts (N := M) I = ⊤ := by
  let S := ULift.{u} R
  let M := ULift.{v} P
  let e : S ≃+* R := ULift.ringEquiv
  let : IsDomain S := e.isDomain R
  let : Module Sᵐᵒᵖ M := Module.compHom M e.op.toRingHom
  let : RingHomInvPair e.op.toRingHom e.op.symm.toRingHom := RingHomInvPair.of_ringEquiv e.op
  let : RingHomInvPair e.op.symm.toRingHom e.op.toRingHom := RingHomInvPair.of_ringEquiv_symm e.op
  let F : M ≃ₛₗ[e.op.toRingHom] P :=
    { AddEquiv.ulift with map_smul' := fun _ _ => rfl }
  let : Module.Projective Sᵐᵒᵖ M := Module.Projective.of_equiv F.symm
  let I : Ideal S := annihilator.comap e.toRingHom
  refine ⟨S, inferInstance, inferInstance, M, inferInstance, inferInstance, inferInstance,
    inferInstance, I, ?_, ?_⟩
  · intro hI
    apply annihilator_proper
    apply top_unique
    intro r _
    have hr : e.symm r ∈ I := hI.symm ▸ Submodule.mem_top
    show r ∈ annihilator
    have hr' : e (e.symm r) ∈ annihilator := hr
    rwa [e.apply_symm_apply] at hr'
  · have hmap :
        (rightProducts (N := P) annihilator).map AddEquiv.ulift.symm.toAddMonoidHom ≤
          rightProducts (N := M) I := by
      rw [AddSubgroup.map_le_iff_le_comap, rightProducts, AddSubgroup.closure_le]
      rintro _ ⟨p, r, hr, rfl⟩
      exact AddSubgroup.subset_closure ⟨⟨p⟩, ⟨r⟩, hr, rfl⟩
    apply top_unique
    intro m _
    apply hmap
    exact ⟨m.down, products_eq_top.symm ▸ AddSubgroup.mem_top _, rfl⟩

end

end OMA.S_mo_405008

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405008.main) := by
  intro claim
  obtain ⟨S, _, _, M, _, _, _, _, I, hI, hprod⟩ := OMA.S_mo_405008.liftedCounterexample
  exact claim S M I hI hprod
