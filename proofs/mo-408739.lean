import OMAStatements.S_mo_408739
import Mathlib
open OMA.S_mo_408739
private theorem lor_comb (a b : ℝ) (x v : Ambient) :
    lorentz (a • x + b • v) (a • x + b • v) =
    a ^ 2 * lorentz x x + 2 * a * b * lorentz x v + b ^ 2 * lorentz v v := by
  simp [lorentz]; ring
private theorem lor_sym (x y : Ambient) : lorentz x y = lorentz y x := by
  simp [lorentz]; ring
private theorem lor_add (x y z : Ambient) : lorentz x (y + z) = lorentz x y + lorentz x z := by
  simp [lorentz]; ring
private theorem lor_smul (a : ℝ) (x y : Ambient) : lorentz x (a • y) = a * lorentz x y := by
  simp [lorentz]; ring
private theorem trans_tan {x y v : Ambient} (hy : lorentz y y = -1)
    (h : 1 - lorentz x y ≠ 0) : lorentz y (transport x y v) = 0 := by
  rw [transport, lor_add, lor_smul, lor_add, hy, lor_sym y x]
  field_simp
  <;> ring
private theorem trans_q {x y v : Ambient} (hx : lorentz x x = -1)
    (hy : lorentz y y = -1) (hv : lorentz x v = 0)
    (h : 1 - lorentz x y ≠ 0) : lorentz (transport x y v) (transport x y v) = lorentz v v := by
  have hc := lor_comb 1 (lorentz y v / (1 - lorentz x y)) v (x + y)
  simp only [one_smul, one_pow, one_mul] at hc
  rw [transport, hc, lor_add, lor_sym v x, hv, lor_sym v y]
  have hxy : lorentz (x + y) (x + y) = 2 * (lorentz x y - 1) := by
    have hh := lor_comb 1 1 x y
    simp only [one_smul, one_pow, one_mul, mul_one, hx, hy] at hh
    linarith
  rw [hxy]
  field_simp
  <;> ring
private theorem trans_inv {x y v : Ambient} (hx : lorentz x x = -1)
    (hv : lorentz x v = 0) (h : 1 - lorentz x y ≠ 0) :
    transport y x (transport x y v) = v := by
  have ha : lorentz x (transport x y v) = -(lorentz y v) := by
    rw [transport, lor_add, lor_smul, lor_add, hx, hv]
    field_simp
    <;> ring
  change transport x y v + (lorentz x (transport x y v) / (1 - lorentz y x)) • (y+x) = v
  rw [ha, lor_sym y x, add_comm y x, neg_div, neg_smul, transport]
  abel
private theorem time_bound {x v : Ambient} {r : ℝ} (hx : OnPlane x)
    (hv : lorentz x v = 0) (hr : lorentz v v = r ^ 2) (h0 : 0 ≤ r) :
    -(r * x.1) ≤ v.1 := by
  have he : (r * x.1)^2 - v.1^2 =
      r^2 + (x.2.1 * v.2.2 - x.2.2 * v.2.1)^2 := by
    have hx' := hx.2
    simp only [lorentz] at hx' hv hr
    linear_combination (v.2.1^2 + v.2.2^2) * (-hx') + x.1^2 * (-hr) +
      (x.1 * v.1 + x.2.1 * v.2.1 + x.2.2 * v.2.2) * hv + hr
  have hab : v.1^2 ≤ (r*x.1)^2 := by
    linarith [sq_nonneg r, sq_nonneg (x.2.1 * v.2.2 - x.2.2 * v.2.1)]
  exact (abs_le.mp ((sq_le_sq.mp hab).trans_eq (abs_of_nonneg (mul_nonneg h0 hx.1.le)))).1
private theorem step {x v : Ambient} {r : ℝ} (hx : OnPlane x)
    (hv : lorentz x v = 0) (hr : lorentz v v = r ^ 2) (h0 : 0 < r) :
    OnPlane (expMap x v) ∧ x.1 * Real.exp (-r) ≤ (expMap x v).1 := by
  have hs : speed v = r := by simp [speed, hr, Real.sqrt_sq h0.le]
  have he : Real.cosh r - Real.sinh r = Real.exp (-r) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hb := time_bound hx hv hr h0.le
  have hsin : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr h0.le
  have hmul := mul_le_mul_of_nonneg_left hb (div_nonneg hsin h0.le)
  have hcalc : (Real.sinh r / r) * -(r * x.1) = -(Real.sinh r * x.1) := by
    field_simp
  rw [hcalc] at hmul
  have hlow : x.1 * Real.exp (-r) ≤ (expMap x v).1 := by
    simp [expMap, hs, h0.ne']
    rw [← he]
    linarith
  refine ⟨⟨lt_of_lt_of_le (mul_pos hx.1 (Real.exp_pos _)) hlow, ?_⟩, hlow⟩
  simp only [expMap, hs, if_neg h0.ne', lor_comb, hx.2, hv]
  have hh : (Real.sinh r / r)^2 * r^2 = Real.sinh r ^ 2 := by field_simp
  rw [hr, hh]
  nlinarith [Real.cosh_sq_sub_sinh_sq r]
theorem OMA.solution : type_of% @OMA.S_mo_408739.main := by
  intro R
  let L := 2 * (|R| + 5)
  have hL : 0 < L := by dsimp [L]; positivity
  let c := Real.cosh L
  let s := Real.sinh L
  have hc : 0 < c := Real.cosh_pos _
  have hcs : c^2 - s^2 = 1 := Real.cosh_sq_sub_sinh_sq _
  let o : Ambient := (1, 0, 0)
  let p : Ambient := (c, s, 0)
  let q : Ambient := (c*c, c*s, s)
  let v : Ambient := (0, L, 0)
  let w : Ambient := (0, 0, L)
  let a : Ambient := (0, -L, -L)
  let u := transport o q a
  let r := Real.sqrt 2 * L
  have hr : 0 < r := by dsimp [r]; positivity
  have hrt : r^2 = 2 * L^2 := by
    dsimp [r]; rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have ho : OnPlane o := by norm_num [OnPlane, o, lorentz]
  have hp : OnPlane p := by
    refine ⟨hc, ?_⟩
    dsimp [p, lorentz]; nlinarith
  have hq : OnPlane q := by
    refine ⟨mul_pos hc hc, ?_⟩
    dsimp [q, lorentz]
    linear_combination -c^2 * hcs - hcs
  have hv : lorentz o v = 0 := by simp [o, v, lorentz]
  have hw : lorentz p w = 0 := by simp [p, w, lorentz]
  have ha : lorentz o a = 0 := by simp [o, a, lorentz]
  have hd : 1 - lorentz o q ≠ 0 := by
    simp [o, q, lorentz]; positivity
  have hu : lorentz q u = 0 := trans_tan hq.2 hd
  have huq : lorentz u u = r^2 := by
    change lorentz (transport o q a) (transport o q a) = r^2
    rw [trans_q ho.2 hq.2 ha hd, hrt]
    simp [a, lorentz]; ring
  have hpu : expMap o v = p := by
    have hh : speed v = L := by
      simp [speed, lorentz, v, ← pow_two, Real.sqrt_sq hL.le]
    simp [expMap, hh, hL.ne', o, v, p, c, s]
  have hqu : expMap p w = q := by
    have hh : speed w = L := by
      simp [speed, lorentz, w, ← pow_two, Real.sqrt_sq hL.le]
    simp [expMap, hh, hL.ne', p, q, w, c, s]
  have hpw : transport p o w = w := by simp [transport, p, o, w, lorentz]
  obtain ⟨hz, hb⟩ := step hq hu huq hr
  refine ⟨o, p, q, expMap q u, v, w, u, ho, hp, hq, hz, hv, hw, hu, hpu.symm, hqu.symm, rfl, ?_, ?_⟩
  · rw [hpw, show transport q o u = a from trans_inv ho.2 ha hd]
    simp [v, w, a]
  · have hsqrt : Real.sqrt 2 ≤ (3:ℝ)/2 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hR : |R| + 2 < 2 * L - r := by
      have hh := mul_le_mul_of_nonneg_right hsqrt hL.le
      rw [← show r = Real.sqrt 2 * L by rfl] at hh
      dsimp [L] at *
      linarith
    have he := Real.exp_lt_exp.mpr hR
    have he2 : 4 < Real.exp 2 := by
      have hh : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)]
      rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [sq_nonneg (Real.exp 1 - 2)]
    rw [Real.exp_add, Real.exp_sub, show Real.exp (2 * L) = Real.exp L ^ 2 from Real.exp_nat_mul L 2] at he
    have hC : Real.exp L / 2 ≤ c := by
      dsimp [c]; rw [Real.cosh_eq]; linarith [Real.exp_pos (-L)]
    have hC2 : Real.exp L ^ 2 / 4 ≤ c * c := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hC) (add_nonneg hc.le (by positivity : 0 ≤ Real.exp L / 2))]
    have hlarge : Real.exp |R| < (expMap q u).1 := by
      have h1 := (lt_div_iff₀ (Real.exp_pos r)).mp he
      rw [Real.exp_neg] at hb
      have h2 := mul_le_mul_of_nonneg_right hC2 (inv_nonneg.mpr (Real.exp_pos r).le)
      have h3 := mul_lt_mul_of_pos_left he2 (Real.exp_pos |R|)
      have h4 := mul_lt_mul_of_pos_right h3 (Real.exp_pos r)
      have h5 : Real.exp |R| < Real.exp L ^ 2 / 4 * (Real.exp r)⁻¹ := by
        rw [← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos r)]
        linarith
      exact h5.trans_le (h2.trans hb)
    have h1 : 1 ≤ (expMap q u).1 := by
      have he0 : 1 ≤ Real.exp |R| := by simpa using (Real.exp_le_exp.mpr (abs_nonneg R))
      exact he0.trans hlarge.le
    have hh : Real.cosh (hdist o (expMap q u)) = (expMap q u).1 := by
      simpa [hdist, lorentz, o] using Real.cosh_arcosh h1
    have hn : 0 ≤ hdist o (expMap q u) := by
      simpa [hdist, lorentz, o] using Real.arcosh_nonneg h1
    have hce : Real.cosh (hdist o (expMap q u)) ≤ Real.exp (hdist o (expMap q u)) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (show -(hdist o (expMap q u)) ≤ hdist o (expMap q u) by linarith)]
    rw [hh] at hce
    exact (le_abs_self R).trans_lt (Real.exp_lt_exp.mp (hlarge.trans_le hce))
