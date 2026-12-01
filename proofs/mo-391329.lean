import OMAStatements.S_mo_391329
import Mathlib
open OMA.S_mo_391329
private def e : ℤ ⊕ ℤ ≃ ℤ where
 toFun := Sum.elim (fun k => 2*k) (fun k => 2*k+1)
 invFun n := if n%2=0 then .inl (n/2) else .inr (n/2)
 left_inv := by rintro (k|k) <;> simp <;> omega
 right_inv := by intro n; dsimp only; split <;> simp <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_391329.main := by
 intro f t h
 let g := fun n : ℤ => K ((n : ℝ)/2) t * f n
 change Summable g at h
 have he : Function.Injective (fun k : ℤ => 2*k) := by intro a b h; dsimp at h; omega
 have ho : Function.Injective (fun k : ℤ => 2*k+1) := by intro a b h; dsimp at h; omega
 constructor
 · have H := (e.hasSum_iff (f := g)).mp (HasSum.sum (f := g ∘ e) (h.comp_injective he).hasSum (h.comp_injective ho).hasSum)
   calc _ = (∑' k : ℤ, g (2*k)) + (∑' k : ℤ, g (2*k+1)) := H.tsum_eq
        _ = _ := by
          congr 1 <;> apply tsum_congr <;> intro k <;> dsimp [g] <;> push_cast <;> ring_nf
 · rw [← tsum_mul_left]
   apply tsum_congr
   intro k
   unfold K
   push_cast
   rw [show -Complex.I * ((k : ℂ) + 1 / 2) * (t : ℂ) = -Complex.I * (1/2) * t + -Complex.I * k * t by ring, Complex.exp_add, mul_assoc]
