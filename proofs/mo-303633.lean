import OMAStatements.S_mo_303633
import Mathlib

open OMA.S_mo_303633
namespace OMA
variable {G : Type*} [Fintype G]
private def avg (f : G → ℚ) := (∑ a, f a) / Fintype.card G
private theorem plus (f g : G → ℚ) : avg (fun a => f a + g a) = avg f + avg g := by simp [avg, Finset.sum_add_distrib, add_div]
private theorem minus (f g : G → ℚ) : avg (fun a => f a - g a) = avg f - avg g := by simp [avg, Finset.sum_sub_distrib, sub_div]
variable [Group G]
private theorem constAvg (v : ℚ) : avg (fun _ : G => v) = v := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [avg, nsmul_eq_mul, mul_div_cancel_left₀, hn]
private theorem shift (g : G) (f : G → ℚ) : avg (fun a => f (a*g)) = avg f := by
  exact congrArg (fun z : ℚ => z / Fintype.card G) (Equiv.sum_comp (Equiv.mulRight g) f)
private theorem commute (n : ℕ) (F : G → C G n) (x : Tuple G (n+1)) : avg (fun a => d n (F a) x) = d n (fun t => avg (fun a => F a t)) x := by
  induction n with
  | zero => simp only [d, minus]
  | succ n ih => simp only [d, minus, plus, ih]
private def s (n : ℕ) : C G (n+1) →ₗ[ℚ] C G n where
  toFun f t := avg (fun a => f (a,t))
  map_add' f g := by funext t; exact plus _ _
  map_smul' c f := by
    funext t
    change (∑ a : G, c * f (a,t)) / _ = c * ((∑ a : G, f (a,t)) / _)
    rw [← Finset.mul_sum, mul_div_assoc]
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_303633.main := by
  intro G _ _
  constructor
  · refine ⟨OMA.s, fun _ _ _ => rfl, ?_⟩
    intro n f
    funext x
    change d n (fun t => OMA.avg (fun a => f (a,t))) x + OMA.avg (fun a => d (n+1) f (a,x)) = f x
    simp only [d, OMA.minus, OMA.plus, OMA.constAvg, OMA.commute]
    rw [OMA.shift x.1 (fun b => f (b,x.2))]
    ring
  · rintro ⟨u, hu⟩
    let f : C G 0 := fun _ => 1
    have hz : d 0 f = 0 := by funext x; simp [d]
    have he := hu f
    rw [hz, map_zero] at he
    have hv := congrFun he (PUnit.unit : Tuple G 0)
    change (0 : ℚ) = 1 at hv
    norm_num at hv
