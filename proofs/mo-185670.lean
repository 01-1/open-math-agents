import OMAStatements.S_mo_185670
import Mathlib

open OMA.S_mo_185670

variable {R V : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup V] [Module R V]

noncomputable section

private def mkForm (f : V → V → V → R)
    (a : ∀ x x' y z, f (x+x') y z = f x y z + f x' y z)
    (b : ∀ r x y z, f (r • x) y z = r * f x y z)
    (c : ∀ x y y' z, f x (y+y') z = f x y z + f x y' z)
    (d : ∀ r x y z, f x (r • y) z = r * f x y z)
    (e : ∀ x y z z', f x y (z+z') = f x y z + f x y z')
    (h : ∀ r x y z, f x y (r • z) = r * f x y z) : Form R V where
  toFun x := {
    toFun y := { toFun := f x y, map_add' := e x y, map_smul' := fun r z => h r x y z }
    map_add' := fun y y' => LinearMap.ext (c x y y')
    map_smul' := fun r y => LinearMap.ext (d r x y) }
  map_add' x x' := LinearMap.ext fun y => LinearMap.ext (a x x' y)
  map_smul' r x := LinearMap.ext fun y => LinearMap.ext (b r x y)

private theorem halves : (2 : R) * algebraMap ℝ R (1/2) = 1 := by
  simpa only [map_mul, map_ofNat, map_one] using
    congrArg (algebraMap ℝ R) (show (2 : ℝ) * (1/2) = 1 by norm_num)

private def project (J : V →ₗ[R] V) (A : Form R V) : Form R V :=
  mkForm (fun x y z => algebraMap ℝ R (1/2) *
    (A x y z - A y x z + A (J x) (J y) z - A (J y) (J x) z))
    (by intros; simp [add_mul]; ring) (by intros; simp [smul_eq_mul]; ring)
    (by intros; simp [add_mul]; ring) (by intros; simp [smul_eq_mul]; ring)
    (by intros; simp; ring) (by intros; simp [smul_eq_mul]; ring)

private def recover (J : V →ₗ[R] V) (B : Form R V) : Form R V :=
  mkForm (fun x y z => algebraMap ℝ R (1/2) * (B x y z + B z x y + B x (J y) (J z) - B x (J z) (J y)))
    (by intros; simp; ring) (by intros; simp [smul_eq_mul]; ring)
    (by intros; simp; ring) (by intros; simp [smul_eq_mul]; ring)
    (by intros; simp; ring) (by intros; simp [smul_eq_mul]; ring)

private theorem bc (J : V →ₗ[R] V) (hJ : ∀ x, J (J x) = -x)
    {B : Form R V} (hb : Torsion11 J B) (u v w : V) : B (J u) v w = - B u (J v) w := by
  simpa only [hJ, map_neg, LinearMap.neg_apply, neg_neg] using congrArg Neg.neg (hb.2 u (J v) w)

private theorem recover_eq (J : V →ₗ[R] V) (hJ : ∀ x, J (J x) = -x)
    {A B : Form R V} (ha : HermitianDifference J A) (hp : Projects J A B) : recover J B = A := by
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  apply LinearMap.ext; intro z
  have cross (u v w : V) : A u (J v) w = - A u v (J w) := by
    simpa only [hJ, map_neg, LinearMap.neg_apply, neg_neg] using congrArg Neg.neg (ha.2 u v (J w))
  have swap (u v w : V) : A u v (J w) = A u w (J v) := by
    rw [ha.1 u v (J w), cross, neg_neg]
  change algebraMap ℝ R (1/2) * (B x y z + B z x y + B x (J y) (J z) - B x (J z) (J y)) = A x y z
  rw [hp x y z, hp z x y, hp x (J y) (J z), hp x (J z) (J y)]
  simp only [hJ, map_neg, LinearMap.neg_apply, ha.2, neg_neg, cross]
  rw [ha.1 y x z, ha.1 x z y, swap (J x) z y]
  linear_combination A x y z * (1 + 2 * algebraMap ℝ R (1/2)) * halves (R := R)

private theorem recover_herm (J : V →ₗ[R] V) (hJ : ∀ x, J (J x) = -x)
    {B : Form R V} (hb : Torsion11 J B) : HermitianDifference J (recover J B) := by
  constructor
  · intro x y z
    change algebraMap ℝ R (1/2) * (B x y z + B z x y + B x (J y) (J z) - B x (J z) (J y)) =
      -(algebraMap ℝ R (1/2) * (B x z y + B y x z + B x (J z) (J y) - B x (J y) (J z)))
    rw [hb.1 z x y, hb.1 y x z]; ring
  · intro x y z
    change algebraMap ℝ R (1/2) * (B x (J y) (J z) + B (J z) x (J y) + B x (J (J y)) (J (J z)) - B x (J (J z)) (J (J y))) =
      algebraMap ℝ R (1/2) * (B x y z + B z x y + B x (J y) (J z) - B x (J z) (J y))
    rw [hb.1 (J z) x (J y), hb.1 z x y]
    simp only [hJ, map_neg, LinearMap.neg_apply, neg_neg]; ring

private theorem projects_recover (J : V →ₗ[R] V) (hJ : ∀ x, J (J x) = -x)
    {B : Form R V} (hb : Torsion11 J B) : Projects J (recover J B) B := by
  have form (x y z : V) : recover J B x y z = algebraMap ℝ R (1/2) * (B x y z + B z x y + B x (J y) (J z) - B x (J z) (J y)) := rfl
  intro x y z
  change B x y z = algebraMap ℝ R (1/2) * (recover J B x y z - recover J B y x z + recover J B (J x) (J y) z - recover J B (J y) (J x) z)
  simp only [form, hJ, map_neg, LinearMap.neg_apply, hb.2]
  rw [hb.1 z (J x) (J y), hb.1 z (J y) (J x), hb.1 y x z, hb.1 z x y, hb.1 z y x,
    bc J hJ hb x y (J z), bc J hJ hb y x (J z), bc J hJ hb x z (J y), bc J hJ hb y z (J x)]
  have mix : B y (J x) (J z) = B x (J y) (J z) := by
    rw [hb.1 y (J x), bc J hJ hb, neg_neg]
  rw [mix]
  linear_combination -(B x y z) * (1 + 2 * algebraMap ℝ R (1/2)) * halves (R := R)

private theorem tensorModel (J : V →ₗ[R] V) (hJ : ∀ x, J (J x) = -x) :
    (∀ A : Form R V, HermitianDifference J A → ∃! B, Torsion11 J B ∧ Projects J A B) ∧
    (∀ B : Form R V, Torsion11 J B → ∃! A, HermitianDifference J A ∧ Projects J A B) := by
  constructor
  · intro A _
    have hp : Projects J A (project J A) := fun _ _ _ => rfl
    refine ⟨project J A, ⟨?_, hp⟩, ?_⟩
    · constructor
      · intro x y z
        rw [hp x y z, hp y x z]; ring
      · intro x y z
        rw [hp (J x) (J y) z, hp x y z]; simp only [hJ, map_neg, LinearMap.neg_apply, neg_neg]; ring
    · intro B hB
      apply LinearMap.ext; intro x
      apply LinearMap.ext; intro y
      apply LinearMap.ext; intro z
      rw [hB.2 x y z, hp x y z]
  · intro B hb
    exact ⟨recover J B, ⟨recover_herm J hJ hb, projects_recover J hJ hb⟩,
      fun _ ha => (recover_eq J hJ ha.1 ha.2).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_185670.main := by
  constructor
  · intro R V _ _ _ _ J hJ
    exact tensorModel J hJ
  · let J : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (-LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ)
    let A : Form ℝ (ℝ × ℝ) := mkForm (fun x y z => x.1 * (y.1*z.2-y.2*z.1))
      (by intros; simp; ring) (by intros; simp; ring)
      (by intros; simp; ring) (by intros; simp; ring)
      (by intros; simp; ring) (by intros; simp; ring)
    refine ⟨J, A, ?_, ⟨?_, ?_⟩, (1,0), (0,1), (1,0), ?_⟩
    · intro x; change (-x.1, -x.2) = -x; rfl
    · intro x y z; change x.1 * (y.1*z.2-y.2*z.1) = -(x.1 * (z.1*y.2-z.2*y.1)); ring
    · intro x y z; change x.1 * (-y.2*z.1-y.1*(-z.2)) = x.1 * (y.1*z.2-y.2*z.1); ring
    · simp [J, A, mkForm]
end
