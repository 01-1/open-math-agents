import Mathlib
/-! # A homological interpretation of the cokernel on kernels
https://mathoverflow.stackexchange.com/questions/313707

Use the free resolution beginning with `t`, with a free generator in degree two for every integral syzygy. After tensoring, degree two is a direct sum of copies of `N` indexed by those syzygies. Its differential sends the copy indexed by `(u,v)` to `n ↦ (u • n,v • n)`. Thus the quotient on the right is the cycles modulo boundaries computing first Tor. -/
namespace OMA.S_mo_313707
noncomputable section
abbrev S := AddMonoidAlgebra ℤ (ℤ × ℤ)
def x : S := AddMonoidAlgebra.single (1,0) 1 - 1
def y : S := AddMonoidAlgebra.single (0,1) 1 - 1
def t (N : Type*) [AddCommGroup N] [Module S N] : (N × N) →ₗ[S] N := x • LinearMap.fst S N N + y • LinearMap.snd S N N
variable {N : Type*} [AddCommGroup N] [Module S N]
def red (p : S →ₗ[S] N) : (t S).ker →ₗ[S] (t N).ker :=
  ((p.prodMap p).comp (t S).ker.subtype).codRestrict _ (by
    intro z
    change x • p z.val.1 + y • p z.val.2 = 0
    rw [← p.map_smul, ← p.map_smul, ← p.map_add]
    have h : x • z.val.1 + y • z.val.2 = 0 := z.property
    rw [h, map_zero])
def col (z : (t S).ker) : N →ₗ[S] (t N).ker :=
  ((z.val.1 • LinearMap.id).prod (z.val.2 • LinearMap.id)).codRestrict _ (by
    intro n
    change x • (z.val.1 • n) + y • (z.val.2 • n) = 0
    rw [smul_smul, smul_smul, ← add_smul]
    have h : x * z.val.1 + y * z.val.2 = 0 := z.property
    rw [h, zero_smul])
def d₂ : ((t S).ker →₀ N) →ₗ[S] (t N).ker := Finsupp.lsum S col
theorem main : ∀ (p : S →ₗ[S] N), Function.Surjective p →
   Nonempty (((t N).ker ⧸ (red p).range) ≃ₗ[S] ((t N).ker ⧸ (d₂ (N := N)).range)) := by sorry
end
end OMA.S_mo_313707
