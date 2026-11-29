import OMAStatements.S_oeis_a143020

namespace Mathar

open OMA.S_oeis_a143020
open PowerSeries
open scoped PowerSeries

lemma parameter_zero : constantCoeff parameter = 0 := by
  simp [parameter]

lemma branch_zero : constantCoeff branch = 0 := by
  simp [branch]

lemma branch_hasSubst : HasSubst branch := by
  exact HasSubst.substInvOfIsUnit _ _

lemma parameter_subst_branch : parameter.subst branch = X := by
  exact subst_substInvOfIsUnit_right parameter parameter_zero _

lemma branch_geometry : X * (1+branch)^3 = branch * (1-branch) := by
  have clear : parameter * (1 + X : Series)^3 = X * (1 - X) := by
    unfold parameter
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]
  have clearSubst := congrArg (fun f : Series => f.subst branch) clear
  rw [subst_mul branch_hasSubst, subst_mul branch_hasSubst, parameter_subst_branch,
    subst_pow branch_hasSubst, subst_add branch_hasSubst, subst_sub branch_hasSubst] at clearSubst
  simpa [subst_X branch_hasSubst, ← coe_substAlgHom branch_hasSubst] using clearSubst

noncomputable def euler (s : Series) : Series := X * PowerSeries.derivative ℚ s

lemma euler_mul (a b : Series) : euler (a*b) = euler a*b + a*euler b := by
  unfold euler
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

lemma euler_add (a b : Series) : euler (a+b) = euler a + euler b := by
  unfold euler
  rw [map_add,mul_add]

lemma euler_sub (a b : Series) : euler (a-b) = euler a - euler b := by
  unfold euler
  rw [map_sub,mul_sub]

lemma euler_pow (a : Series) (n : ℕ) : euler (a^n) = n*a^(n-1)*euler a := by
  unfold euler
  rw [PowerSeries.derivative_pow]
  ring

@[simp] lemma euler_x : euler (X : Series) = X := by simp [euler]
@[simp] lemma euler_one : euler (1 : Series) = 0 := by simp [euler]

lemma euler_aeval (p : Polynomial ℚ) :
    euler (Polynomial.aeval branch p) = Polynomial.aeval branch p.derivative * euler branch := by
  unfold euler
  rw [← PowerSeries.subst_coe branch_hasSubst, PowerSeries.derivative_subst branch_hasSubst,
    PowerSeries.derivative_coe, PowerSeries.subst_coe branch_hasSubst]
  ring

lemma coeff_euler (n : ℕ) (p : Series) : coeff n (euler p) = (n : ℚ) * coeff n p := by
  cases n with
  | zero => simp [euler, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [euler, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

lemma branch_euler : (1 - 4*branch + branch^2)*euler branch = branch*(1-branch)*(1+branch) := by
  have h := congrArg euler branch_geometry
  simp only [euler_mul, euler_pow, euler_add, euler_sub, euler_x, euler_one] at h
  linear_combination - (1+branch) * h +
    (1+branch+3*euler branch) * branch_geometry

private noncomputable abbrev seriesX : Series := PowerSeries.X
private noncomputable abbrev polynomialX : Polynomial ℚ := Polynomial.X
private noncomputable abbrev atBranch : Polynomial ℚ →ₐ[ℚ] Series := Polynomial.aeval branch

private noncomputable def D : Polynomial ℚ := 1 - 4*polynomialX + polynomialX^2
private noncomputable def H : Polynomial ℚ := polynomialX*(1-polynomialX)*(1+polynomialX)
private noncomputable def U : Polynomial ℚ := polynomialX*(1-polynomialX)
private noncomputable def V : Polynomial ℚ := (1+polynomialX)^3
private noncomputable def B : Polynomial ℚ := polynomialX+polynomialX^2

private noncomputable def d : Series := atBranch D
private noncomputable def b : Series := atBranch B

private lemma parameter_identity : seriesX * atBranch V = atBranch U := by
  simpa [V, U] using branch_geometry

private lemma d_euler_branch : d * euler branch = atBranch H := by
  simpa [d, D, H, map_ofNat] using branch_euler

private lemma d_euler_d : d * euler d = atBranch D.derivative * atBranch H := by
  change d * euler (atBranch D) = _
  rw [euler_aeval]
  linear_combination atBranch D.derivative * d_euler_branch

private noncomputable def numer : ℕ → Polynomial ℚ
  | 0 => B
  | 1 => H * B.derivative
  | k+2 => H * (D*(numer (k+1)).derivative - (2*(k : Polynomial ℚ)+1)*D.derivative*numer (k+1))

/-- Repeated applications of the Euler derivative. -/
noncomputable def iter (f : Series) : ℕ → Series
  | 0 => f
  | k+1 => euler (iter f k)

lemma coeff_iter (k n : ℕ) : coeff n (iter b k) = (n : ℚ)^k * coeff n b := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter, coeff_euler, ih, pow_succ]
    ring

set_option maxHeartbeats 1000000 in
private lemma clear_next {e : ℕ} {f : Series} {p : Polynomial ℚ}
    (hf : d^(e+1)*f = atBranch p) :
    d^(e+3)*euler f = atBranch (H * (D*p.derivative - ((e : Polynomial ℚ)+1)*D.derivative*p)) := by
  have hd := congrArg euler hf
  rw [euler_mul, euler_pow, euler_aeval, Nat.add_sub_cancel] at hd
  simp only [map_mul, map_sub, map_add, map_natCast, map_one]
  push_cast at hd
  change d^(e+3)*euler f = atBranch H * (d * atBranch p.derivative - ((e : Series)+1)*atBranch D.derivative*atBranch p)
  rw [show e+3 = (e+1)+2 by omega, pow_add]
  rw [pow_succ d e] at hd hf ⊢
  linear_combination d^2*hd + d*(atBranch p.derivative)*d_euler_branch -
    ((e : Series)+1)*(d^e*d)*f*d_euler_d - ((e : Series)+1)*(atBranch D.derivative)*(atBranch H)*hf

private lemma jet (k : ℕ) : d^(2*k+1)*iter b (k+1) = atBranch (numer (k+1)) := by
  induction k with
  | zero =>
    rw [iter, iter, b, euler_aeval]
    simp only [Nat.mul_zero, Nat.zero_add, pow_one, numer, map_mul]
    linear_combination atBranch B.derivative * d_euler_branch
  | succ k ih =>
    rw [iter, numer]
    rw [show 2*(k+1)+1 = 2*k+3 by omega]
    simpa [Nat.cast_mul] using clear_next ih

private def exponent (k : ℕ) : ℕ := if k=0 then 0 else 2*k-1
private noncomputable def scaled (k : ℕ) : Polynomial ℚ := D^(7-exponent k) * numer k

private lemma scaled_ev (k : ℕ) (hk : k ≤ 4) : atBranch (scaled k) = d^7 * iter b k := by
  cases k with
  | zero => simp [scaled, exponent, numer, iter, d, b]
  | succ k =>
    have he : exponent (k+1) = 2*k+1 := by simp [exponent]; omega
    unfold scaled
    rw [he, map_mul, map_pow, ← jet k]
    change d^(7-(2*k+1))*(d^(2*k+1)*iter b (k+1)) = d^7*iter b (k+1)
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : 2*k+1 ≤ 7)]

def pOp {R : Type*} [Ring R] (f : ℕ → R) : R := 74*f 1+153*f 2-20*f 3-39*f 4
def qOp {R : Type*} [Ring R] (f : ℕ → R) : R := 2100*f 0-900*f 1-1080*f 2
def rOp {R : Type*} [Ring R] (f : ℕ → R) : R :=
  3360*f 0+19344*f 1+35064*f 2+23220*f 3+4212*f 4

set_option maxHeartbeats 1500000 in
private lemma certificate :
    V^2 * pOp scaled + U*V*qOp scaled + U^2*rOp scaled = 168*U*V*D^7 := by
  simp [pOp, qOp, rOp, scaled, exponent, numer, D, H, U, V, B,
    Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.C_ofNat]
  ring

lemma differential : pOp (iter b) + seriesX*qOp (iter b) + seriesX^2*rOp (iter b) = 168*seriesX := by
  have hc := congrArg atBranch certificate
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, pOp, qOp, rOp] at hc
  have hu : atBranch U = seriesX*atBranch V := parameter_identity.symm
  rw [hu] at hc
  rw [scaled_ev 0 (by decide), scaled_ev 1 (by decide), scaled_ev 2 (by decide),
    scaled_ev 3 (by decide), scaled_ev 4 (by decide)] at hc
  have nonzero_d : d ≠ 0 := by
    intro hz
    have h := congrArg constantCoeff hz
    simp [d, D, branch_zero] at h
  have nonzero_v : atBranch V ≠ 0 := by
    intro hz
    have h := congrArg constantCoeff hz
    simp [V, branch_zero] at h
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 nonzero_v) (pow_ne_zero 7 nonzero_d))
  unfold pOp qOp rOp
  unfold d at hc ⊢
  linear_combination hc


private lemma coeff_numberMul (n a : ℕ) [a.AtLeastTwo] (f : Series) :
    coeff n ((ofNat(a) : Series)*f) = (ofNat(a) : ℚ)*coeff n f := by
  rw [← map_ofNat (C (R := ℚ))]
  exact coeff_C_mul n f _

private lemma distanceSucc (n : ℕ) : distanceSum (n+1) = coeff n b := by
  unfold distanceSum distanceSeries
  rw [coeff_succ_X_mul]
  simp [b, B]

/-- Mathar's recurrence on the normalized algebraic series from the OEIS entry. -/
theorem recurrence (n : ℕ) (hn : 4 ≤ n) :
    -((n : ℚ)-1)*((n : ℚ)+1)*(39*(n : ℚ)^2-136*n+60)*distanceSum n
    + 60*(-18*(n : ℚ)^2+57*n-7)*distanceSum (n-1)
    + 12*(3*(n : ℚ)-7)*(3*n-8)*(39*(n : ℚ)^2-58*n-37)*distanceSum (n-2) = 0 := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+4 := ⟨n-4, by omega⟩
  have he := congrArg (coeff (k+3)) differential
  simp only [map_add, coeff_succ_X_mul, coeff_X_pow_mul (rOp (iter b)) 2 (k+1)] at he
  simp only [pOp,qOp,rOp,map_add,map_sub,coeff_numberMul,coeff_iter,coeff_X,
    if_neg (by omega : k+3 ≠ 1),mul_zero] at he
  rw [show k+4-1 = k+3 by omega, show k+4-2 = k+2 by omega,
    distanceSucc (k+3), distanceSucc (k+2), distanceSucc (k+1)]
  push_cast at he ⊢
  linear_combination he

end Mathar

theorem OMA.solution : type_of% @OMA.S_oeis_a143020.main := Mathar.recurrence
