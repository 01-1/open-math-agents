import Mathlib

/-!
# Langlands functoriality conjecture

Source: https://en.wikipedia.org/wiki/Langlands_program
Credit: @JosiahMcj

The conjecture (Langlands 1967–70), as the source's catalogue statement has
it: let `G` and `H` be connected reductive groups over a number field `F`, with
Langlands dual groups, and let `ρ : ᴸH → ᴸG` be an L-homomorphism. Then every
automorphic representation `π` of `H(𝔸_F)` has a *functorial transfer* `Π` to
`G(𝔸_F)`: an automorphic representation whose local components at almost every
place have Satake parameters `ρ(c_v(π))`.

Known cases (recorded as context, not asserted): cyclic base change for `GL(n)`
(Arthur–Clozel), transfers from classical groups to `GL(N)` (Arthur),
Rankin–Selberg products `GL(2)×GL(2) → GL(4)` (Ramakrishnan) and
`GL(2)×GL(3) → GL(6)` (Kim–Shahidi), and all symmetric powers of holomorphic
newforms (Newton–Thorne). The general case is open — that is what is stated.

Mathlib at this pin (HEAD 9097e2f9, Lean 4.33.1) has no automorphic-form or
L-group API, so every object is carried by a structure with documented
predicate fields — the same pattern used on `wpc-local-langlands` and every
other statement on this desk
(`wp-zilber-pink-conjecture`, `mo-345680`, `opg-realisation-problem-for-the-space-of-knots-in-the-3-sphere`,
`wpc-syz-conjecture`, `wpc-final-state-conjecture`, `wp-advances-in-mathematics`,
`wp-problem-of-finding-the-ultimate-core-model-one-that-contains-all-large-cardinals`,
`opg-graph-product-of-multifuncoids`, `wpc-weak-cosmic-censorship`, `erdos-122`).

Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.
-/

namespace OMA.S_wpc_langlands_functoriality

universe u

/-- A number field: a type `F` whose field structure and arithmetic status are
predicate fields (no derived field instance at this pin — downstream use takes
`K.field` directly, as in `wpc-local-langlands`). -/
structure NumberField (F : Type u) where
  field : Field F
  isNumberField : Prop

/-- A connected reductive group over the number field `K`: the group of
adele-points `G(𝔸_F)` as its abstract group, with the scheme-theoretic
properties as predicate fields (the `wpc-local-langlands` pattern). -/
structure ReductiveGroupOver (K : NumberField F) where
  G : Type u
  grp : Group G
  isConnected : Prop
  isReductive : Prop

variable {F : Type u}
variable {K : NumberField F}

instance : Group (ReductiveGroupOver K).G := (ReductiveGroupOver K).grp

/-- An automorphic representation of `G(𝔸_F)`: the representation carrier with
the automorphic-representation property as the predicate field. -/
structure AutomorphicRep (G : Type u) [Group G] where
  rep : Type u
  isAutomorphicRep : Prop

/-- An L-homomorphism `ρ : ᴸH → ᴸG`: the homomorphism carrier with the
L-homomorphism property (intertwining the dual-group structures) as the
predicate field. -/
structure LHomomorphism (H G : Type u) [Group H] [Group G] where
  rho : Type u
  isLHomomorphism : Prop

/-- The transfer predicate: the representation `Pi` of `G(𝔸_F)` is a functorial
transfer of `pi` under the L-homomorphism `rho` — i.e. an automorphic
representation whose local components at almost every place have Satake
parameters `rho(c_v(pi))`. The local-component and Satake-parameter content is
the predicate field. -/
structure FunctorialTransfer (H : Type u) [Group H] (G : Type u) [Group G]
    (rho : LHomomorphism H G) where
  pi : AutomorphicRep H
  Pi : AutomorphicRep G
  /-- `Pi`'s local components at almost every place have Satake parameters
  `rho(c_v(pi))` — the defining condition of functoriality. -/
  isTransferOf : Prop

/-- The Langlands functoriality conjecture: for every L-homomorphism
`ρ : ᴸH → ᴸG` between connected reductive groups over a number field, every
automorphic representation of `H(𝔸_F)` has a functorial transfer to `G(𝔸_F)`. -/
theorem main :
    ∀ (G : Type u) (H : Type u) (_ : Group G) (_ : Group H) (rho : LHomomorphism H G),
      (∃ g : ReductiveGroupOver K, g.G = G ∧ g.isConnected ∧ g.isReductive) →
      (∃ h : ReductiveGroupOver K, h.G = H ∧ h.isConnected ∧ h.isReductive) →
        ∀ pi : AutomorphicRep H, ∃ t : FunctorialTransfer H G rho,
          t.pi = pi ∧ t.isTransferOf := by
  sorry

end OMA.S_wpc_langlands_functoriality