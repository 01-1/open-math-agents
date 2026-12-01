import OMAStatements.S_mo_314403
import Mathlib
open OMA.S_mo_314403
private theorem polar {n} (c : ℝ) (x y : V n) : B c (x-y) (x-y) = B c x x + B c y y - 2 * B c x y := by
  unfold B
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]; ring

theorem OMA.solution : type_of% @OMA.S_mo_314403.main := by
  intro n c hc f hf
  let g := fun x : V n => f x - f 0
  have hq (x : V n) : B c (g x) (g x) = B c x x := by simpa [g] using hf x 0
  have hg (x y : V n) : B c (g x) (g y) = B c x y := by
    have h : g x - g y = f x - f y := by dsimp [g]; abel
    have h' := hf x y
    rw [← h, polar c (g x) (g y), polar c x y, hq x, hq y] at h'
    linarith
  let e := fun (i j : Fin (n+1)) => if j = i then (1:ℝ) else 0
  have hw (i : Fin (n+1)) : w n c i ≠ 0 := by unfold w; split <;> simp [hc.ne']
  let A : V n →ₗ[ℝ] V n := {
    toFun := fun z i => B c z (g (e i)) / w n c i
    map_add' := by intro x y; ext i; simp [B, add_mul, mul_add, Finset.sum_add_distrib, add_div]
    map_smul' := by
      intro a x; funext i
      change (∑ j, w n c j * (a * x j) * g (e i) j) / w n c i = a * ((∑ j, w n c j * x j * g (e i) j) / w n c i)
      rw [← mul_div_assoc, Finset.mul_sum]; congr 1
      apply Finset.sum_congr rfl; intro j _; ring }
  have hA (x : V n) : A (g x) = x := by
    funext i
    change B c (g x) (g (e i)) / w n c i = x i
    rw [hg]; simp [B, e, mul_ite, hw]
  have hi : Function.Injective A := (LinearMap.injective_iff_surjective).2 (fun x => ⟨g x, hA x⟩)
  let L : V n →ₗ[ℝ] V n := {
    toFun := g
    map_add' := by intro x y; apply hi; rw [map_add, hA, hA, hA]
    map_smul' := by intro a x; apply hi; simp [hA] }
  refine ⟨(f 0,L), ⟨?_, hg⟩, ?_⟩
  · intro x; change f x = f 0 + (f x - f 0); abel
  · rintro ⟨b,M⟩ ⟨h,_⟩
    have hb : f 0 = b := by simpa using h 0
    apply Prod.ext hb.symm
    apply LinearMap.ext
    intro x
    change M x = f x - f 0
    rw [h x, hb]; simp
