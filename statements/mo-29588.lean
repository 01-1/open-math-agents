import Mathlib

/-!
# Is the tensor product of a torsion free module with a module of depth at least 2 torsion free?

Source: https://mathoverflow.net/questions/29588

Question (MathOverflow 29588, asked 2010-06-26, titled `torsion freeness of tensor product`).
`Let f : A -> B be a morphism of local noetherian rings, M (resp. N) a B (resp. A)-module of finite
type. We assume that prof_A(M) >= 2 and N is torsion free. Then it is true that N (x)_A M is
torsion free?`
The post then gives a motivation from complex geometry (a proper flat morphism of reduced complex
spaces, `M` the relative canonical sheaf, `N` the pullback of a torsion free coherent sheaf) and
repeats the question for coherent sheaves, `fiber wise or on all of X`. That second question is the
same algebraic question at the level of local rings, so only the algebraic question is formalized:
it is the one precise yes/no claim of the post.

`main` is the AFFIRMATIVE claim, for ALL data as in the question, with no extra hypothesis on
`M`, `N` or `f` (in particular `M` is not assumed torsion free or flat, `f` is not assumed flat,
and `A`, `B` are not assumed to be domains).

Conventions and reading choices.
* Local ring: `IsLocalRing` (commutative, nontrivial, one maximal ideal). Noetherian:
  `IsNoetherianRing`. Of finite type: `Module.Finite` (finitely generated).
* Morphism of local rings `f : A -> B`: a local homomorphism, encoded as an `Algebra A B` structure
  with `f = algebraMap A B` and `IsLocalHom (algebraMap A B)`.
* `M` is a `B`-module. Its `A`-module structure is the one induced by `f`: the instances
  `[Module A M] [Module B M] [IsScalarTower A B M]` say exactly `a • m = (f a) • m`. `M` is finite
  over `B` but is not required to be finite over `A`.
* Depth. `prof_A(M) >= 2` is read as `HasDepthGeTwo A M`: there is an `M`-regular sequence of
  length 2 consisting of elements of the maximal ideal of `A`, acting on `M` through `f`. That is,
  `a₁` is a nonzerodivisor on `M`, `a₂` is a nonzerodivisor on `M / a₁ M`, and `M / (a₁, a₂) M` is
  not zero (Mathlib's `RingTheory.Sequence.IsRegular`). For `M` finite over `A` this is the usual
  `depth_A M >= 2`. The zero module has no regular sequence in this sense, so it does not satisfy
  the hypothesis (this does not matter: the conclusion holds trivially for `M = 0`).
* Torsion free. A module `X` over a commutative ring `R` is torsion free if every regular element
  (nonzerodivisor) of `R` acts injectively on `X` (Mathlib's `Module.IsTorsionFree`). Over a domain
  this is the usual notion, and over a reduced noetherian ring it says that the associated primes
  of `X` are minimal primes of `R`. `N` torsion free means torsion free over `A`.
* `N (x)_A M` is a module over `B` (through `M`), and torsion freeness of it is understood over
  `B`: the geometric motivation is a coherent sheaf on `X`, a module over `O_X`, not over the base.
  Mathlib puts the module structure of a tensor product on its LEFT factor, so this module is
  written `TensorProduct A M N`, that is `M (x)_A N`; the swap `N (x)_A M ≃ M (x)_A N` is
  `B`-linear, so it is the same `B`-module.
* All rings and modules are in `Type` (universe 0). Quantifying over smaller universes only
  restricts the claim to fewer rings, so a counterexample is a counterexample in any universe.
* Only the first, algebraic question is formalized; the geometric second question is not.
-/

namespace OMA.S_mo_29588

/-- `prof_A(M) >= 2`: the module `M` over the local ring `A` has an `M`-regular sequence of length
`2` made of elements of the maximal ideal of `A`. Here `RingTheory.Sequence.IsRegular M [a₁, a₂]`
means that `a₁` is a nonzerodivisor on `M`, `a₂` is a nonzerodivisor on `M / a₁ M`, and
`M / (a₁, a₂) M ≠ 0`. -/
def HasDepthGeTwo (A : Type) [CommRing A] [IsLocalRing A] (M : Type) [AddCommGroup M]
    [Module A M] : Prop :=
  ∃ a₁ a₂ : A, a₁ ∈ IsLocalRing.maximalIdeal A ∧ a₂ ∈ IsLocalRing.maximalIdeal A ∧
    RingTheory.Sequence.IsRegular M [a₁, a₂]

/-- Let `f : A → B` be a morphism of local noetherian rings, `M` a finite `B`-module and `N` a
finite `A`-module, with `prof_A(M) ≥ 2` and `N` torsion free over `A`. Then `N ⊗_A M` (written
`M ⊗_A N`) is torsion free over `B`. -/
theorem main :
    ∀ (A B : Type) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
      [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
      (M : Type) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
      [Module.Finite B M]
      (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N],
      HasDepthGeTwo A M → Module.IsTorsionFree A N →
        Module.IsTorsionFree B (TensorProduct A M N) := by
  sorry

end OMA.S_mo_29588
