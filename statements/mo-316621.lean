import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.Instances.Int

/-!
# What is the image of $-1$ by the local reciprocity map?

Source: https://mathoverflow.net/questions/316621

For each prime $p$, realize the Weil group as pairs $(g,k)$ where $g$ is an
automorphism of the algebraic closure of $\mathbb Q_p$ and its restriction to
the maximal unramified extension is geometric Frobenius to the power $k$.
The prime-to-$p$ roots of unity generate that extension, and on roots of order
$n$ geometric Frobenius acts by the inverse of $p$ modulo $n$. The integer
coordinate is discrete, so the subgroup topology gives the Weil topology.

The question supplies the reciprocity isomorphism to the topological
abelianization, with $p$ sent to a class of geometric Frobenius degree one.
The value is characterized intrinsically as the unique nonidentity involution.
In the standard coordinates of local Kronecker–Weber, given by geometric
Frobenius degree and the $p$-adic cyclotomic character, the value has degree
zero and cyclotomic coordinate $-1$. The coordinate calculation uses the
injectivity supplied by local Kronecker–Weber. The element fixes all
prime-to-$p$ roots of unity and inverts all $p$-power roots of unity.
-/

namespace OMA.S_mo_316621

open scoped Polynomial

variable (p : ℕ) [Fact p.Prime]

abbrev GalQp := AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]

/-- The character giving the action on roots of unity of order `n`. -/
noncomputable def modCyclotomic (n : ℕ) [NeZero n] : GalQp p →* (ZMod n)ˣ :=
  let K := AlgebraicClosure ℚ_[p]
  have hcard : Nat.card (rootsOfUnity n K) = n := by
    classical
    let f : K[X] := Polynomial.X ^ n - Polynomial.C 1
    have hsep : f.Separable :=
      Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr (NeZero.ne n)) one_ne_zero
    let e : rootsOfUnity n K ≃ f.rootSet K :=
      (rootsOfUnityEquivNthRoots K n).trans
        (Equiv.subtypeEquivRight (fun _ => by
          simp [Polynomial.rootSet, Polynomial.nthRoots, f]))
    rw [Nat.card_congr e, Nat.card_eq_fintype_card,
      Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits_domain f)]
    exact Polynomial.natDegree_X_pow_sub_C
  (modularCyclotomicCharacter K hcard).comp
    (MulSemiringAction.toRingAut _ _)

abbrev WeilAmbient := GalQp p × Multiplicative ℤ

/-- The Weil group with a discrete geometric Frobenius degree. -/
noncomputable def weilGroup : Subgroup (WeilAmbient p) :=
  ⨅ n : {n : ℕ // n ≠ 0 ∧ p.Coprime n},
    letI : NeZero n.val := ⟨n.property.1⟩
    ((modCyclotomic p n.val).comp (MonoidHom.fst _ _)).eqLocus
      ((zpowersHom _ (ZMod.unitOfCoprime p n.property.2)⁻¹).comp (MonoidHom.snd _ _))

abbrev WeilAbelianization := TopologicalAbelianization (weilGroup p)

/-- A continuous character of the Weil group factors through its Hausdorff abelianization. -/
noncomputable def descend {A : Type*} [CommGroup A] [TopologicalSpace A] [T1Space A]
    (f : weilGroup p →* A) (hf : Continuous f) : WeilAbelianization p →* A :=
  QuotientGroup.lift _ f <| fun _ hx =>
    (commutator (weilGroup p)).topologicalClosure_minimal
      (Abelianization.commutator_subset_ker f) (isClosed_singleton.preimage hf) hx

/-- Geometric Frobenius degree on the abelianization. Multiplicative one means degree zero. -/
noncomputable def geometricDegree : WeilAbelianization p →* Multiplicative ℤ :=
  descend p ((MonoidHom.snd _ _).comp (weilGroup p).subtype)
    (continuous_snd.comp continuous_subtype_val)

/-- The action of an abelianized Weil element on the full $p$-power cyclotomic tower. -/
noncomputable def cyclotomicCoordinate : WeilAbelianization p →* ℤ_[p]ˣ :=
  descend p (((cyclotomicCharacter _ p).comp (MulSemiringAction.toRingAut _ _)).comp
    ((MonoidHom.fst _ _).comp (weilGroup p).subtype))
    ((cyclotomicCharacter.continuous p ℚ_[p] (AlgebraicClosure ℚ_[p])).comp
      (continuous_fst.comp continuous_subtype_val))

/-- The two standard local Kronecker–Weber coordinates on the abelianized Weil group. -/
noncomputable def weilCoordinates : WeilAbelianization p →* Multiplicative ℤ × ℤ_[p]ˣ :=
  (geometricDegree p).prod (cyclotomicCoordinate p)

/-- The uniformizer $p$ as a unit of the field $\mathbb Q_p$. -/
noncomputable def uniformizer : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- The exact image in the Weil abelianization, also expressed in its cyclotomic coordinates. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (rec : ℚ_[p]ˣ ≃* WeilAbelianization p),
    geometricDegree p (rec (uniformizer p)) = Multiplicative.ofAdd 1 →
    (∀ σ : WeilAbelianization p,
      rec (-1) = σ ↔ σ ≠ 1 ∧ σ ^ 2 = 1 ∧ geometricDegree p σ = 1) ∧
    (∀ g : weilGroup p, QuotientGroup.mk g = rec (-1) →
      ∀ (n : ℕ) [NeZero n], p.Coprime n → modCyclotomic p n g.val.1 = 1) ∧
    (Function.Injective (weilCoordinates p) →
      weilCoordinates p (rec (-1)) = (1, -1)) := by sorry

end OMA.S_mo_316621
