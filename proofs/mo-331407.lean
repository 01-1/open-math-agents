import OMAStatements.S_mo_331407
import Mathlib
open Filter
open scoped Topology
namespace OMA.S_mo_331407
private noncomputable def F (t : ℝ) (a b : ℤ) (p q x : ℝ) := (1-x)^a * (1-x*t)^b * (p*Real.log (1-x)+q)
private theorem smZ {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ⊤ f x) (h : f x ≠ 0) (a : ℤ) : ContDiffAt ℝ ⊤ (fun y => f y ^ a) x := by
 cases a with
 | ofNat m => exact hf.pow m
 | negSucc m => simp_rw [zpow_negSucc]; exact (hf.pow (m+1)).inv (pow_ne_zero _ h)
private theorem sm (t x : ℝ) (a b : ℤ) (p q : ℝ) (h : 1-x ≠ 0) (j : 1-x*t ≠ 0) : ContDiffAt ℝ ⊤ (F t a b p q) x := by
 have A : ContDiffAt ℝ ⊤ (fun y : ℝ => 1-y) x := by fun_prop
 have B : ContDiffAt ℝ ⊤ (fun y : ℝ => 1-y*t) x := by fun_prop
 exact ((smZ A h a).mul (smZ B j b)).mul ((contDiffAt_const.mul (A.log h)).add contDiffAt_const)
private theorem step (t x : ℝ) (a b : ℤ) (p q : ℝ) (h : 1-x ≠ 0) (j : 1-x*t ≠ 0) : deriv (F t a b p q) x = F t (a-1) b (-(a:ℝ)*p) (-a*q-p) x + F t a (b-1) (-(b:ℝ)*t*p) (-b*t*q) x := by
 have A : HasDerivAt (fun y : ℝ => 1-y) (0-1) x := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
 have B : HasDerivAt (fun y : ℝ => 1-y*t) (0-1*t) x := (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).mul_const t)
 have P := (hasDerivAt_zpow a _ (Or.inl h)).comp x A
 have Q := (hasDerivAt_zpow b _ (Or.inl j)).comp x B
 have D := ((P.mul Q).mul (((A.log h).const_mul p).add_const q)).deriv
 unfold F
 rw [show deriv (fun x : ℝ => (1-x)^a * (1-x*t)^b * (p*Real.log (1-x)+q)) x = _ from D]
 simp only [Function.comp_apply, Pi.mul_apply, zpow_sub_one₀ h, zpow_sub_one₀ j, div_eq_mul_inv]
 ring
private theorem major (t u : ℝ) (h : 1-u ≠ 0) (j : 1-u*t ≠ 0) (k : ℕ) : ∀ a b p q, |iteratedDeriv k (F t a b p q) u| ≤ bound t u k a b p q := by
 induction k with
 | zero => intros; simp [bound,F]
 | succ k ih =>
   intro a b p q
   let G := F t (a-1) b (-(a:ℝ)*p) (-a*q-p)
   let H := F t a (b-1) (-(b:ℝ)*t*p) (-b*t*q)
   have e : deriv (F t a b p q) =ᶠ[𝓝 u] G + H := by
     have A : Continuous (fun x : ℝ => 1-x) := by fun_prop
     have B : Continuous (fun x : ℝ => 1-x*t) := by fun_prop
     filter_upwards [A.continuousAt.eventually_ne h, B.continuousAt.eventually_ne j] with x hx hj
     exact step t x a b p q hx hj
   have sG : ContDiffAt ℝ (k:WithTop ℕ∞) G u := (sm _ _ _ _ _ _ h j).of_le le_top
   have sH : ContDiffAt ℝ (k:WithTop ℕ∞) H u := (sm _ _ _ _ _ _ h j).of_le le_top
   rw [iteratedDeriv_succ', e.iteratedDeriv_eq, iteratedDeriv_add sG sH]
   exact (abs_add_le ..).trans (add_le_add (ih ..) (ih ..))
end OMA.S_mo_331407
open OMA.S_mo_331407 in
theorem OMA.solution : type_of% @OMA.S_mo_331407.main := by
 intro t u n ht ht' hu hu' hn
 have H := major t u (by linarith) (by nlinarith [mul_lt_mul_of_pos_left ht' hu]) n (n:ℤ) (-((n:ℤ)+1)) 1 0
 have e : F t (n:ℤ) (-((n:ℤ)+1)) 1 0 = (fun x : ℝ => (1-x)^n * Real.log (1-x) / (1-x*t)^(n+1)) := by
   funext x
   change (1-x)^(n:ℤ) * (1-x*t)^(-((n+1:ℕ):ℤ)) * (1*Real.log (1-x)+0) = _
   simp only [zpow_neg, zpow_natCast, one_mul, add_zero, div_eq_mul_inv]
   ring
 rwa [e] at H
