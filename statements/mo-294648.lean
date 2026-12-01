import Mathlib

/-!
# Representing meet-semilattices with vector spaces of specified dimensions

Source: https://mathoverflow.net/questions/294648
Credit: @lucataco

The question fixes a field `K` and a finite meet-semilattice `L`, and asks which functions
`n : L → ℤ≥0` admit a map `V` from `L` to vector spaces over `K` with `dim V(a) = n(a)` for every
`a` and `V(a ∧ b) = V(a) ∩ V(b)` for all `a, b`. It notes the necessary conditions that `n` is
monotone and supermodular, `n(a) + n(b) ≤ n(a ∨ b) + n(a ∧ b)`, and asks: for which `L` and `K`
are these the only conditions needed? In particular, can it be done for `L` the semilattice
associated to a modular arguesian lattice and `K` algebraically closed?

Status on the page: no answer and no comment.

`main` states the affirmative answer to that particular question, read as a claim about every
algebraically closed field: for every algebraically closed field `K` and every finite lattice `L`
that is modular and arguesian, every monotone supermodular `n : L → ℕ` is realized, that is,
there are a `K`-vector space `W` and subspaces `V a` of `W` with `Module.rank K (V a) = n a` for
every `a` and `V (a ⊓ b) = V a ⊓ V b` for all `a, b`. The intersection in the question only makes
sense for subspaces of one ambient space, which is `W`. As in the question, `V` is only required
to preserve meets (the semilattice associated to `L`); the joins of `L` enter only through the
supermodularity condition. Arguesian is Jónsson's Arguesian law, stated in `IsArguesian` below in
its usual lattice form

  `(a₀ ⊔ b₀) ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂) ≤ a₀ ⊔ (b₀ ⊓ (c ⊔ b₁))`, with `c = c₂ ⊓ (c₀ ⊔ c₁)` and
  `cᵢ = (aⱼ ⊔ aₖ) ⊓ (bⱼ ⊔ bₖ)` for `{i, j, k} = {0, 1, 2}`.

Not stated here: the general question of which `L` and `K` work, the question whether the monoid
of realizable `n` is finitely generated when `K` is finite, and the variant for lattices where
`V` must also send joins to sums of subspaces.
-/

namespace OMA.S_mo_294648

/-- Jónsson's Arguesian law for a lattice. -/
def IsArguesian (L : Type) [Lattice L] : Prop :=
  ∀ a₀ a₁ a₂ b₀ b₁ b₂ : L,
    (a₀ ⊔ b₀) ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂) ≤
      a₀ ⊔ (b₀ ⊓ ((((a₀ ⊔ a₁) ⊓ (b₀ ⊔ b₁)) ⊓
        (((a₁ ⊔ a₂) ⊓ (b₁ ⊔ b₂)) ⊔ ((a₀ ⊔ a₂) ⊓ (b₀ ⊔ b₂)))) ⊔ b₁))

/-- `n` is realized over `K`: there are subspaces `V a` of one `K`-vector space `W` with
`dim V a = n a` and `V (a ⊓ b) = V a ∩ V b`. -/
def Realizable (K : Type) [Field K] (L : Type) [Lattice L] (n : L → ℕ) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W) (V : L → Submodule K W),
    (∀ a, Module.rank K (V a) = n a) ∧ ∀ a b, V (a ⊓ b) = V a ⊓ V b

theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (L : Type) [Lattice L] [Finite L]
      [IsModularLattice L], IsArguesian L →
      ∀ n : L → ℕ, Monotone n → (∀ a b : L, n a + n b ≤ n (a ⊔ b) + n (a ⊓ b)) →
        Realizable K L n := by
  sorry

end OMA.S_mo_294648
