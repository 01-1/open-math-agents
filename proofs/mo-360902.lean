import OMAStatements.S_mo_360902
import Mathlib.Algebra.Group.Int.Units
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise

private abbrev LevelTwo := S_mo_360902.principalCongruence 2
private abbrev IntPowers := Multiplicative ℤ

private lemma levelTwo_mem {g : SL(2, ℤ)} : g ∈ LevelTwo ↔
    (g.val 0 0 : ZMod 2) = 1 ∧ (g.val 0 1 : ZMod 2) = 0 ∧
      (g.val 1 0 : ZMod 2) = 0 ∧ (g.val 1 1 : ZMod 2) = 1 := by
  change SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) g = 1 ↔ _
  rw [SpecialLinearGroup.ext_iff]
  change (∀ i j, (g.val i j : ZMod 2) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j) ↔ _
  simp [Fin.forall_fin_two, Matrix.one_apply, and_assoc]

private def shearMatrix (upper : Bool) (q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  if upper then !![1, 2 * q; 0, 1] else !![1, 0; 2 * q, 1]

private def shearSL (upper : Bool) (q : ℤ) : SL(2, ℤ) :=
  ⟨shearMatrix upper q, by cases upper <;> simp [shearMatrix, Matrix.det_fin_two_of]⟩

private def shear (upper : Bool) (q : ℤ) : LevelTwo :=
  ⟨shearSL upper q, (levelTwo_mem (g := shearSL upper q)).mpr (by
    have htwo : (2 : ZMod 2) = 0 := by decide
    cases upper <;> simp [shearSL, shearMatrix, Int.cast_mul, htwo])⟩

private lemma levelTwo_ext {g h : LevelTwo}
    (he : ∀ i j, g.val.val i j = h.val.val i j) : g = h :=
  Subtype.ext (SpecialLinearGroup.ext _ _ he)

private def shearHom (upper : Bool) : IntPowers →* LevelTwo where
  toFun q := shear upper q.toAdd
  map_one' := by
    apply levelTwo_ext
    intro i j
    change shearMatrix upper 0 i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
    cases upper <;> fin_cases i <;> fin_cases j <;> simp [shearMatrix]
  map_mul' p q := by
    apply levelTwo_ext
    intro i j
    change shearMatrix upper (p.toAdd + q.toAdd) i j =
      (shearMatrix upper p.toAdd * shearMatrix upper q.toAdd) i j
    cases upper <;> fin_cases i <;> fin_cases j <;>
      simp [shearMatrix, mul_add, add_comm]

local instance : MulAction LevelTwo (Fin 2 → ℤ) :=
  MulAction.compHom _ (S_mo_360902.principalCongruence 2).subtype

private lemma upper_action (q : ℤ) (v : Fin 2 → ℤ) :
    (shear true q • v) 0 = v 0 + 2 * q * v 1 ∧ (shear true q • v) 1 = v 1 := by
  change (shearMatrix true q *ᵥ v) 0 = _ ∧ (shearMatrix true q *ᵥ v) 1 = _
  simp [shearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma lower_action (q : ℤ) (v : Fin 2 → ℤ) :
    (shear false q • v) 0 = v 0 ∧ (shear false q • v) 1 = v 1 + 2 * q * v 0 := by
  change (shearMatrix false q *ᵥ v) 0 = _ ∧ (shearMatrix false q *ᵥ v) 1 = _
  simp [shearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]

private lemma abs_lt_shear {x y q : ℤ} (hxy : |x| < |y|) (hq : q ≠ 0) :
    |y| < |x + 2 * q * y| := by
  have h : |2 * q * y| ≤ |x + 2 * q * y| + |x| := by
    simpa only [add_comm x, add_neg_cancel_right, abs_neg] using abs_add_le (x + 2 * q * y) (-x)
  rw [abs_mul, abs_mul, abs_of_nonneg (by decide : 0 ≤ (2 : ℤ))] at h
  have hq' : 1 ≤ |q| := by
    have := abs_pos.mpr hq
    omega
  have hmul := mul_le_mul_of_nonneg_right hq' (abs_nonneg y)
  nlinarith only [h, hxy, hmul]

private abbrev ShearWords := Monoid.CoprodI (fun _ : Bool => IntPowers)

private def shearLift : ShearWords →* LevelTwo := Monoid.CoprodI.lift shearHom

private def dominant (upper : Bool) : Set (Fin 2 → ℤ) :=
  if upper then {v | |v 1| < |v 0|} else {v | |v 0| < |v 1|}

/- The two shears act on the two regions of the plane by the ping-pong lemma. -/
private lemma shearLift_injective : Function.Injective shearLift := by
  have hcard : (3 : Cardinal) ≤ Cardinal.mk IntPowers := by
    change (3 : Cardinal) ≤ Cardinal.mk ℤ
    rw [Cardinal.mk_int]
    exact Cardinal.ofNat_le_aleph0
  apply Monoid.CoprodI.lift_injective_of_ping_pong shearHom (Or.inr ⟨true, hcard⟩) dominant
  · intro i
    cases i
    · exact ⟨![0, 1], by change |(0 : ℤ)| < |(1 : ℤ)|; decide⟩
    · exact ⟨![1, 0], by change |(0 : ℤ)| < |(1 : ℤ)|; decide⟩
  · intro i j hij
    change Disjoint (dominant i) (dominant j)
    rw [Set.disjoint_left]
    intro v hi hj
    cases i <;> cases j
    · exact hij rfl
    · exact lt_asymm (show |v 0| < |v 1| from hi) (show |v 1| < |v 0| from hj)
    · exact lt_asymm (show |v 1| < |v 0| from hi) (show |v 0| < |v 1| from hj)
    · exact hij rfl
  · intro i j hij q hq
    have hq' : q.toAdd ≠ 0 := hq
    rintro _ ⟨v, hv, rfl⟩
    change shear i q.toAdd • v ∈ dominant i
    cases i <;> cases j
    · exact (hij rfl).elim
    · have ha := lower_action q.toAdd v
      simpa [dominant, ha.1, ha.2] using
        (abs_lt_shear (show |v 1| < |v 0| from hv) hq')
    · have ha := upper_action q.toAdd v
      simpa [dominant, ha.1, ha.2] using
        (abs_lt_shear (show |v 0| < |v 1| from hv) hq')
    · exact (hij rfl).elim


private def minusIdentity : LevelTwo :=
  ⟨-1, by
    have hneg : (-1 : ZMod 2) = 1 := by decide
    simp [levelTwo_mem, hneg]⟩

private lemma minus_commute (g : LevelTwo) : Commute g minusIdentity := by
  change g * minusIdentity = minusIdentity * g
  apply Subtype.ext
  change g.val * (-1) = (-1) * g.val
  simp

private abbrev Signs := Subgroup.zpowers minusIdentity

private lemma sign_square (s : Signs) : s.val ^ 2 = 1 := by
  obtain ⟨q, hq⟩ := s.property
  have hm : minusIdentity ^ (2 : ℕ) = 1 := by
    apply Subtype.ext
    change (-(1 : SL(2, ℤ))) ^ 2 = 1
    simp [pow_two]
  rw [← hq, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hm, one_zpow]

private def shearWithSign : ShearWords × Signs →* LevelTwo :=
  shearLift.noncommCoprod (Subgroup.zpowers minusIdentity).subtype (by
    intro w s
    obtain ⟨q, hq⟩ := s.property
    change Commute (shearLift w) s.val
    rw [← hq]
    exact (minus_commute _).zpow_right q)

private lemma shear_mem_range (i : Bool) (q : ℤ) : shear i q ∈ shearWithSign.range := by
  refine ⟨(Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd q), 1), ?_⟩
  simp [shearWithSign, shearLift, shearHom]

private lemma minus_mem_range : minusIdentity ∈ shearWithSign.range := by
  refine ⟨(1, ⟨minusIdentity, Subgroup.mem_zpowers _⟩), ?_⟩
  simp [shearWithSign]

private def entry (g : LevelTwo) (i j : Fin 2) : ℤ := g.val.val i j

private lemma levelTwo_parity (g : LevelTwo) :
    entry g 0 0 % 2 = 1 ∧ entry g 1 0 % 2 = 0 ∧ entry g 0 1 % 2 = 0 := by
  obtain ⟨ha, hb, hc, _⟩ := levelTwo_mem.mp g.property
  exact ⟨Int.odd_iff.mp (ZMod.intCast_eq_one_iff_odd.mp ha),
    Int.even_iff.mp (ZMod.intCast_eq_zero_iff_even.mp hc),
    Int.even_iff.mp (ZMod.intCast_eq_zero_iff_even.mp hb)⟩

private lemma upper_mul (q : ℤ) (g : LevelTwo) (j : Fin 2) :
    entry (shear true q * g) 0 j = entry g 0 j + 2 * q * entry g 1 j ∧
      entry (shear true q * g) 1 j = entry g 1 j := by
  change (shearMatrix true q * g.val.val) 0 j = _ ∧
    (shearMatrix true q * g.val.val) 1 j = _
  simp [entry, shearMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private lemma lower_mul (q : ℤ) (g : LevelTwo) (j : Fin 2) :
    entry (shear false q * g) 0 j = entry g 0 j ∧
      entry (shear false q * g) 1 j = entry g 1 j + 2 * q * entry g 0 j := by
  change (shearMatrix false q * g.val.val) 0 j = _ ∧
    (shearMatrix false q * g.val.val) 1 j = _
  simp [entry, shearMatrix, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/- A centered remainder gives a smaller entry. Opposite parity excludes the endpoint. -/
private lemma reduce_by_shear {x y : ℤ} (hy : y ≠ 0) (hpar : x % 2 ≠ y % 2) :
    ∃ q : ℤ, (x + 2 * q * y).natAbs < y.natAbs := by
  let u := x + |y|
  let b := 2 * y
  let q := -(u / b)
  have hb : b ≠ 0 := mul_ne_zero (by decide) hy
  have hr : x + 2 * q * y = u % b - |y| := by
    calc
      x + 2 * q * y = x - (u / b) * b := by dsimp [q, b]; ring
      _ = u % b - |y| := by
        have hd := Int.emod_add_ediv_mul u b
        dsimp [u] at hd ⊢
        linarith only [hd]
  have hl := Int.emod_nonneg u hb
  have hh := Int.emod_lt u hb
  rw [Int.natCast_natAbs, show |b| = 2 * |y| by simp [b, abs_mul]] at hh
  have he : u % b ≠ 0 := by
    intro hz
    have hmultiple : (2 * q * y) % 2 = 0 := by rw [mul_assoc]; simp
    have heq : x + 2 * q * y = -|y| := by simpa [hz] using hr
    rcases le_total 0 y with hs | hs
    · rw [abs_of_nonneg hs] at heq
      omega
    · rw [abs_of_nonpos hs] at heq
      omega
  have habs : |x + 2 * q * y| < |y| := by
    rw [hr, abs_lt]
    constructor <;> omega
  refine ⟨q, ?_⟩
  exact Int.ofNat_lt.mp (by simpa only [Int.natCast_natAbs] using habs)

private lemma triangular_mem_range (g : LevelTwo) (hc : entry g 1 0 = 0) :
    g ∈ shearWithSign.range := by
  have hdet := g.val.property
  rw [Matrix.det_fin_two] at hdet
  change entry g 0 0 * entry g 1 1 - entry g 0 1 * entry g 1 0 = 1 at hdet
  rw [hc, mul_zero, sub_zero] at hdet
  have hb : (2 : ℤ) ∣ entry g 0 1 := Int.dvd_iff_emod_eq_zero.mpr (levelTwo_parity g).2.2
  obtain ⟨q, hq⟩ := hb
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨hpos, hd⟩ | ⟨hneg, hd⟩
  · have hg : g = shear true q := by
      apply levelTwo_ext
      intro i j
      change entry g i j = shearMatrix true q i j
      fin_cases i <;> fin_cases j <;> simp [shearMatrix, hpos, hq, hc, hd]
    rw [hg]
    exact shear_mem_range true q
  · have hg : g = minusIdentity * shear true (-q) := by
      apply levelTwo_ext
      intro i j
      change entry g i j = (-(1 : Matrix (Fin 2) (Fin 2) ℤ) * shearMatrix true (-q)) i j
      rw [neg_mul, one_mul]
      fin_cases i <;> fin_cases j <;> simp [shearMatrix, hneg, hq, hc, hd]
    rw [hg]
    exact shearWithSign.range.mul_mem minus_mem_range (shear_mem_range true (-q))

private def height (g : LevelTwo) : ℕ := (entry g 0 0).natAbs + (entry g 1 0).natAbs

/- Even row operations reduce the first column until the matrix is triangular. -/
private lemma shearWithSign_surjective : Function.Surjective shearWithSign := by
  intro g
  change g ∈ shearWithSign.range
  refine (measure height).wf.induction g ?_
  intro g ih
  obtain ⟨ha, hc, _⟩ := levelTwo_parity g
  by_cases hz : entry g 1 0 = 0
  · exact triangular_mem_range g hz
  have hne : entry g 0 0 ≠ 0 := by omega
  by_cases horder : (entry g 1 0).natAbs ≤ (entry g 0 0).natAbs
  · obtain ⟨q, hq⟩ := reduce_by_shear hz (show entry g 0 0 % 2 ≠ entry g 1 0 % 2 by omega)
    have hsmaller : height (shear true q * g) < height g := by
      rw [height, (upper_mul q g 0).1, (upper_mul q g 0).2]
      exact Nat.add_lt_add_right (hq.trans_le horder) _
    have h := shearWithSign.range.mul_mem
      (shearWithSign.range.inv_mem (shear_mem_range true q)) (ih _ hsmaller)
    simpa only [inv_mul_cancel_left] using h
  · obtain ⟨q, hq⟩ := reduce_by_shear hne (show entry g 1 0 % 2 ≠ entry g 0 0 % 2 by omega)
    have hsmaller : height (shear false q * g) < height g := by
      rw [height, (lower_mul q g 0).1, (lower_mul q g 0).2]
      exact Nat.add_lt_add_left (hq.trans_le (Nat.le_of_not_ge horder)) _
    have h := shearWithSign.range.mul_mem
      (shearWithSign.range.inv_mem (shear_mem_range false q)) (ih _ hsmaller)
    simpa only [inv_mul_cancel_left] using h


private def upperExponent : ShearWords →* IntPowers :=
  Monoid.CoprodI.lift (fun (upper : Bool) => if upper then MonoidHom.id _ else 1)

private def upperExponentWithSign : ShearWords × Signs →* IntPowers :=
  upperExponent.comp (MonoidHom.fst _ _)

/- The upper exponent is unchanged when a word represents a matrix up to sign. -/
private lemma upperExponent_kernel : shearWithSign.ker ≤ upperExponentWithSign.ker := by
  rintro ⟨w, s⟩ h
  change shearLift w * s.val = 1 at h
  have hw : shearLift w = s.val⁻¹ := eq_inv_of_mul_eq_one_left h
  have hsq : shearLift (w ^ 2) = shearLift 1 := by
    rw [map_pow, map_one, hw, inv_pow, sign_square, inv_one]
  have he := congrArg upperExponent (shearLift_injective hsq)
  rw [map_pow, map_one, pow_two] at he
  have he' : (upperExponent w).toAdd + (upperExponent w).toAdd = 0 := he
  change (upperExponent w).toAdd = 0
  omega

private noncomputable def levelTwoExponent : LevelTwo →* IntPowers :=
  (QuotientGroup.lift _ upperExponentWithSign upperExponent_kernel).comp
    (QuotientGroup.quotientKerEquivOfSurjective shearWithSign shearWithSign_surjective).symm.toMonoidHom

private lemma levelTwoExponent_upper :
    levelTwoExponent (shear true 1) = Multiplicative.ofAdd 1 := by
  let p : ShearWords × Signs :=
    (Monoid.CoprodI.of (i := true) (Multiplicative.ofAdd 1), 1)
  have hp : shearWithSign p = shear true 1 := by
    simp [p, shearWithSign, shearLift, shearHom]
  let e := QuotientGroup.quotientKerEquivOfSurjective shearWithSign shearWithSign_surjective
  have he : e (QuotientGroup.mk p) = shearWithSign p := rfl
  rw [← hp]
  change (QuotientGroup.lift _ upperExponentWithSign upperExponent_kernel)
    (e.symm (shearWithSign p)) = _
  rw [← he, e.symm_apply_apply]
  simp [p, upperExponentWithSign, upperExponent]

private lemma upperUnipotent_two : S_mo_360902.upperUnipotent 2 = shear true 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change (ModularGroup.T ^ (2 : ℤ)).val = shearMatrix true 1
  rw [ModularGroup.coe_T_zpow]
  norm_num [shearMatrix]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_360902.main := by
  intro n _ m _
  refine ⟨2, by decide, (zpowersHom _ m).comp levelTwoExponent, ?_⟩
  simp [upperUnipotent_two, levelTwoExponent_upper]
