import OMAStatements.S_mo_423552
import Mathlib

/-!
# mo-423552: square configurations are the only critical points

Sort the four points counterclockwise, with gaps `a, b, c, d > 0`, `a + b + c + d = 2π`.
With `g u = -cos (u/2) / (4 sin² (u/2))` (the derivative of `1 / (2 sin (u/2))`), the four
critical-point equations read `g d = g a + g (a + b)` and its cyclic shifts.  Since `g` is
strictly increasing on `(0, 2π)` and `g (2π - u) = -g u`, all gaps equal `π / 2`.
-/

namespace OMA

theorem mo423552_key (mo423552_g : ℝ → ℝ) (T : ℝ)
    (hmono : StrictMonoOn mo423552_g (Set.Ioo 0 (2 * T)))
    (hodd : ∀ u ∈ Set.Ioo 0 (2 * T), mo423552_g (2 * T - u) = - mo423552_g u)
    (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hsum : a + b + c + d = 2 * T)
    (e1 : mo423552_g d = mo423552_g a + mo423552_g (a + b))
    (e3 : mo423552_g b = mo423552_g c + mo423552_g (c + d)) : a + b = T := by
  have hT : 0 < T := by linarith
  have mT : T ∈ Set.Ioo 0 (2 * T) := ⟨hT, by linarith⟩
  have gT : mo423552_g T = 0 := by
    have h := hodd T mT
    have h2 : 2 * T - T = T := by ring
    rw [h2] at h; linarith
  have ma : a ∈ Set.Ioo 0 (2 * T) := ⟨ha, by linarith⟩
  have mb : b ∈ Set.Ioo 0 (2 * T) := ⟨hb, by linarith⟩
  have mc : c ∈ Set.Ioo 0 (2 * T) := ⟨hc, by linarith⟩
  have md : d ∈ Set.Ioo 0 (2 * T) := ⟨hd, by linarith⟩
  have mab : a + b ∈ Set.Ioo 0 (2 * T) := ⟨by linarith, by linarith⟩
  have hcd : mo423552_g (c + d) = - mo423552_g (a + b) := by
    have h := hodd (a + b) mab
    have h2 : 2 * T - (a + b) = c + d := by linarith
    rw [h2] at h; exact h
  rcases lt_trichotomy (a + b) T with h | h | h
  · exfalso
    have h1 := hmono mab mT h
    rw [gT] at h1
    have h3 : d < a := (hmono.lt_iff_lt md ma).1 (by linarith)
    have h4 : c < b := (hmono.lt_iff_lt mc mb).1 (by linarith)
    linarith
  · exact h
  · exfalso
    have h1 := hmono mT mab h
    rw [gT] at h1
    have h3 : a < d := (hmono.lt_iff_lt ma md).1 (by linarith)
    have h4 : b < c := (hmono.lt_iff_lt mb mc).1 (by linarith)
    linarith

/-- The four critical-point equations force all four gaps to equal `T / 2`. -/
theorem mo423552_gaps_eq (mo423552_g : ℝ → ℝ) (T : ℝ)
    (hmono : StrictMonoOn mo423552_g (Set.Ioo 0 (2 * T)))
    (hodd : ∀ u ∈ Set.Ioo 0 (2 * T), mo423552_g (2 * T - u) = - mo423552_g u)
    (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hsum : a + b + c + d = 2 * T)
    (e1 : mo423552_g d = mo423552_g a + mo423552_g (a + b))
    (e2 : mo423552_g a = mo423552_g b + mo423552_g (b + c))
    (e3 : mo423552_g b = mo423552_g c + mo423552_g (c + d))
    (e4 : mo423552_g c = mo423552_g d + mo423552_g (d + a)) :
    a = T / 2 ∧ b = T / 2 ∧ c = T / 2 ∧ d = T / 2 := by
  have hT : 0 < T := by linarith
  have mT : T ∈ Set.Ioo 0 (2 * T) := ⟨hT, by linarith⟩
  have gT : mo423552_g T = 0 := by
    have h := hodd T mT
    have h2 : 2 * T - T = T := by ring
    rw [h2] at h; linarith
  have ma : a ∈ Set.Ioo 0 (2 * T) := ⟨ha, by linarith⟩
  have mb : b ∈ Set.Ioo 0 (2 * T) := ⟨hb, by linarith⟩
  have mc : c ∈ Set.Ioo 0 (2 * T) := ⟨hc, by linarith⟩
  have md : d ∈ Set.Ioo 0 (2 * T) := ⟨hd, by linarith⟩
  have hab : a + b = T := mo423552_key mo423552_g T hmono hodd a b c d ha hb hc hd hsum e1 e3
  have hbc : b + c = T :=
    mo423552_key mo423552_g T hmono hodd b c d a hb hc hd ha (by linarith) e2 e4
  have hda : d = a := by
    apply hmono.injOn md ma
    rw [hab, gT] at e1; linarith
  have hab' : a = b := by
    apply hmono.injOn ma mb
    rw [hbc, gT] at e2; linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- `g = f'` for `f u = 1 / (2 sin (u/2))`. -/
noncomputable def mo423552_g (u : ℝ) : ℝ := - Real.cos (u / 2) / (4 * Real.sin (u / 2) ^ 2)

theorem mo423552_g_odd (u : ℝ) : mo423552_g (2 * Real.pi - u) = - mo423552_g u := by
  unfold mo423552_g
  have h : (2 * Real.pi - u) / 2 = Real.pi - u / 2 := by ring
  rw [h, Real.cos_pi_sub, Real.sin_pi_sub]
  ring

theorem mo423552_g_strictMonoOn : StrictMonoOn mo423552_g (Set.Ioo 0 (2 * Real.pi)) := by
  intro u hu v hv huv
  unfold mo423552_g
  have hx : u / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hy : v / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hcos : Real.cos (v / 2) < Real.cos (u / 2) :=
    Real.strictAntiOn_cos hx hy (by linarith)
  have hsu : 0 < Real.sin (u / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2])
  have hsv : 0 < Real.sin (v / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hv.1]) (by linarith [hv.2])
  have e1 := Real.sin_sq_add_cos_sq (u / 2)
  have e2 := Real.sin_sq_add_cos_sq (v / 2)
  set s := Real.cos (u / 2)
  set t := Real.cos (v / 2)
  set p := Real.sin (u / 2)
  set q := Real.sin (v / 2)
  have hp : 0 < 4 * p ^ 2 := by positivity
  have hq : 0 < 4 * q ^ 2 := by positivity
  rw [div_lt_div_iff₀ hp hq]
  have hp2 : p ^ 2 = 1 - s ^ 2 := by linarith
  have hq2 : q ^ 2 = 1 - t ^ 2 := by linarith
  rw [hp2, hq2]
  have hs1 : s ^ 2 < 1 := by nlinarith [sq_pos_of_pos hsu]
  have ht1 : t ^ 2 < 1 := by nlinarith [sq_pos_of_pos hsv]
  have hst : 0 < 1 + s * t := by nlinarith [sq_nonneg (s + t), sq_nonneg (s - t)]
  nlinarith [mul_pos (sub_pos.2 hcos) hst]

/-- Concrete conclusion: all gaps equal `π / 2`. -/
theorem mo423552_square_gaps (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hsum : a + b + c + d = 2 * Real.pi)
    (e1 : mo423552_g d = mo423552_g a + mo423552_g (a + b))
    (e2 : mo423552_g a = mo423552_g b + mo423552_g (b + c))
    (e3 : mo423552_g b = mo423552_g c + mo423552_g (c + d))
    (e4 : mo423552_g c = mo423552_g d + mo423552_g (d + a)) :
    a = Real.pi / 2 ∧ b = Real.pi / 2 ∧ c = Real.pi / 2 ∧ d = Real.pi / 2 :=
  mo423552_gaps_eq mo423552_g Real.pi mo423552_g_strictMonoOn (fun u _ => mo423552_g_odd u) a b c d ha hb hc hd hsum e1 e2 e3 e4


open OMA.S_mo_423552

/-- The derivative of `(euclidDist (rotate t p) q)⁻¹` at `t = 0`. -/
noncomputable def mo423552_hh (p q : ℝ × ℝ) : ℝ :=
  (p.1 * q.2 - p.2 * q.1) / (euclidDist p q) ^ 3

/-- The point of the unit circle at angle `t`. -/
noncomputable def mo423552_pt (t : ℝ) : ℝ × ℝ := (Real.cos t, Real.sin t)

lemma mo423552_dcomm (p q : ℝ × ℝ) : euclidDist p q = euclidDist q p := by
  unfold euclidDist
  congr 1
  ring

lemma mo423552_hh_self (p : ℝ × ℝ) : mo423552_hh p p = 0 := by
  unfold mo423552_hh
  rw [show p.1 * p.2 - p.2 * p.1 = 0 by ring, zero_div]

lemma mo423552_hh_anti (p q : ℝ × ℝ) : mo423552_hh q p = - mo423552_hh p q := by
  unfold mo423552_hh
  rw [mo423552_dcomm q p]
  ring

lemma mo423552_deriv (p q : ℝ × ℝ) (hpq : p ≠ q) :
    HasDerivAt (fun t => (euclidDist (rotate t p) q)⁻¹) (mo423552_hh p q) 0 := by
  have hS : 0 < (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2) := by
    rcases lt_or_eq_of_le (show 0 ≤ (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2) by
      nlinarith [mul_self_nonneg (p.1 - q.1), mul_self_nonneg (p.2 - q.2)]) with h | h
    · exact h
    · exfalso
      apply hpq
      have h1 : p.1 - q.1 = 0 := mul_self_eq_zero.1
        (by nlinarith [mul_self_nonneg (p.1 - q.1), mul_self_nonneg (p.2 - q.2)])
      have h2 : p.2 - q.2 = 0 := mul_self_eq_zero.1
        (by nlinarith [mul_self_nonneg (p.1 - q.1), mul_self_nonneg (p.2 - q.2)])
      exact Prod.ext (by linarith) (by linarith)
  have hsq : Real.sqrt ((p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)) ≠ 0 :=
    (Real.sqrt_pos.2 hS).ne'
  have hc := Real.hasDerivAt_cos (0 : ℝ)
  have hs := Real.hasDerivAt_sin (0 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ => Real.cos t * p.1 - Real.sin t * p.2 - q.1)
      (-Real.sin 0 * p.1 - Real.cos 0 * p.2) 0 :=
    ((hc.mul_const p.1).sub (hs.mul_const p.2)).sub_const q.1
  have h2 : HasDerivAt (fun t : ℝ => Real.sin t * p.1 + Real.cos t * p.2 - q.2)
      (Real.cos 0 * p.1 + -Real.sin 0 * p.2) 0 :=
    ((hs.mul_const p.1).add (hc.mul_const p.2)).sub_const q.2
  have e0 : (Real.cos 0 * p.1 - Real.sin 0 * p.2 - q.1) * (Real.cos 0 * p.1 - Real.sin 0 * p.2 - q.1)
      + (Real.sin 0 * p.1 + Real.cos 0 * p.2 - q.2) * (Real.sin 0 * p.1 + Real.cos 0 * p.2 - q.2)
      = ((p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)) := by
    rw [Real.cos_zero, Real.sin_zero]; ring
  have h3 : HasDerivAt (fun t : ℝ => (Real.cos t * p.1 - Real.sin t * p.2 - q.1) * (Real.cos t * p.1 - Real.sin t * p.2 - q.1)
      + (Real.sin t * p.1 + Real.cos t * p.2 - q.2) * (Real.sin t * p.1 + Real.cos t * p.2 - q.2))
      ((-Real.sin 0 * p.1 - Real.cos 0 * p.2) * (Real.cos 0 * p.1 - Real.sin 0 * p.2 - q.1) + (Real.cos 0 * p.1 - Real.sin 0 * p.2 - q.1) * (-Real.sin 0 * p.1 - Real.cos 0 * p.2)
        + ((Real.cos 0 * p.1 + -Real.sin 0 * p.2) * (Real.sin 0 * p.1 + Real.cos 0 * p.2 - q.2) + (Real.sin 0 * p.1 + Real.cos 0 * p.2 - q.2) * (Real.cos 0 * p.1 + -Real.sin 0 * p.2))) 0 :=
    (h1.mul h1).add (h2.mul h2)
  have v3 : (-Real.sin 0 * p.1 - Real.cos 0 * p.2) * (Real.cos 0 * p.1 - Real.sin 0 * p.2 - q.1) + (Real.cos 0 * p.1 - Real.sin 0 * p.2 - q.1) * (-Real.sin 0 * p.1 - Real.cos 0 * p.2)
        + ((Real.cos 0 * p.1 + -Real.sin 0 * p.2) * (Real.sin 0 * p.1 + Real.cos 0 * p.2 - q.2) + (Real.sin 0 * p.1 + Real.cos 0 * p.2 - q.2) * (Real.cos 0 * p.1 + -Real.sin 0 * p.2))
      = (2 * (p.2 * q.1 - p.1 * q.2)) := by
    rw [Real.cos_zero, Real.sin_zero]; ring
  rw [v3] at h3
  have hne : (Real.cos 0 * p.1 - Real.sin 0 * p.2 - q.1) * (Real.cos 0 * p.1 - Real.sin 0 * p.2 - q.1)
      + (Real.sin 0 * p.1 + Real.cos 0 * p.2 - q.2) * (Real.sin 0 * p.1 + Real.cos 0 * p.2 - q.2) ≠ 0 := by
    rw [e0]; exact hS.ne'
  have h4 : HasDerivAt (fun t : ℝ => Real.sqrt ((Real.cos t * p.1 - Real.sin t * p.2 - q.1) * (Real.cos t * p.1 - Real.sin t * p.2 - q.1) + (Real.sin t * p.1 + Real.cos t * p.2 - q.2) * (Real.sin t * p.1 + Real.cos t * p.2 - q.2)))
      ((2 * (p.2 * q.1 - p.1 * q.2)) / (2 * Real.sqrt ((p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)))) 0 := by
    have h := h3.sqrt hne
    simp only [e0] at h
    exact h
  have h5 : HasDerivAt (fun t : ℝ => (Real.sqrt ((Real.cos t * p.1 - Real.sin t * p.2 - q.1) * (Real.cos t * p.1 - Real.sin t * p.2 - q.1) + (Real.sin t * p.1 + Real.cos t * p.2 - q.2) * (Real.sin t * p.1 + Real.cos t * p.2 - q.2)))⁻¹)
      (-((2 * (p.2 * q.1 - p.1 * q.2)) / (2 * Real.sqrt ((p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)))) / Real.sqrt ((p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)) ^ 2) 0 := by
    have hne2 : Real.sqrt ((Real.cos 0 * p.1 - Real.sin 0 * p.2 - q.1) * (Real.cos 0 * p.1 - Real.sin 0 * p.2 - q.1) + (Real.sin 0 * p.1 + Real.cos 0 * p.2 - q.2) * (Real.sin 0 * p.1 + Real.cos 0 * p.2 - q.2)) ≠ 0 := by
      rw [e0]; exact hsq
    have h := h4.inv hne2
    simp only [e0] at h
    exact h
  have hfun : (fun t => (euclidDist (rotate t p) q)⁻¹)
      = (fun t : ℝ => (Real.sqrt ((Real.cos t * p.1 - Real.sin t * p.2 - q.1) * (Real.cos t * p.1 - Real.sin t * p.2 - q.1) + (Real.sin t * p.1 + Real.cos t * p.2 - q.2) * (Real.sin t * p.1 + Real.cos t * p.2 - q.2)))⁻¹) := by
    funext t
    unfold euclidDist rotate
    simp only [sq]
  have hval : mo423552_hh p q
      = -((2 * (p.2 * q.1 - p.1 * q.2)) / (2 * Real.sqrt ((p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)))) / Real.sqrt ((p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)) ^ 2 := by
    unfold mo423552_hh euclidDist
    rw [show (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = ((p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)) by ring]
    field_simp
    ring
  rw [hfun, hval]
  exact h5

lemma mo423552_crit_aux (p q r s : ℝ × ℝ) (C : ℝ) (hq : p ≠ q) (hr : p ≠ r) (hs : p ≠ s)
    {F : ℝ → ℝ} (h : HasDerivAt F 0 0)
    (hF : ∀ t, F t = (euclidDist (rotate t p) q)⁻¹ + (euclidDist (rotate t p) r)⁻¹
      + (euclidDist (rotate t p) s)⁻¹ + C) :
    mo423552_hh p q + mo423552_hh p r + mo423552_hh p s = 0 := by
  have hd : HasDerivAt (fun t => (euclidDist (rotate t p) q)⁻¹ + (euclidDist (rotate t p) r)⁻¹
      + (euclidDist (rotate t p) s)⁻¹ + C)
      (mo423552_hh p q + mo423552_hh p r + mo423552_hh p s) 0 :=
    (((mo423552_deriv p q hq).add (mo423552_deriv p r hr)).add (mo423552_deriv p s hs)).add_const C
  have hFe : F = fun t => (euclidDist (rotate t p) q)⁻¹ + (euclidDist (rotate t p) r)⁻¹
      + (euclidDist (rotate t p) s)⁻¹ + C := funext hF
  rw [hFe] at h
  have := h.unique hd
  linarith

lemma mo423552_energy_eq (y : Fin 4 → ℝ × ℝ) :
    energy y = (euclidDist (y 0) (y 1))⁻¹ + (euclidDist (y 0) (y 2))⁻¹
      + (euclidDist (y 0) (y 3))⁻¹ + (euclidDist (y 1) (y 2))⁻¹
      + (euclidDist (y 1) (y 3))⁻¹ + (euclidDist (y 2) (y 3))⁻¹ := by
  simp [energy, Fin.sum_univ_four]; ring

lemma mo423552_upd_ne (x : Fin 4 → ℝ × ℝ) (i j : Fin 4) (v : ℝ × ℝ) (h : j ≠ i) :
    Function.update x i v j = x j := by
  simp [Function.update, h]

lemma mo423552_upd_self (x : Fin 4 → ℝ × ℝ) (i : Fin 4) (v : ℝ × ℝ) :
    Function.update x i v i = v := by
  simp

lemma mo423552_exists_angle (p : ℝ × ℝ) (hp : onUnitCircle p) :
    ∃ t, -Real.pi ≤ t ∧ t ≤ Real.pi ∧ p = mo423552_pt t := by
  unfold onUnitCircle at hp
  have h1 : -1 ≤ p.1 := by nlinarith [sq_nonneg p.2]
  have h2 : p.1 ≤ 1 := by nlinarith [sq_nonneg p.2]
  have hs : Real.sin (Real.arccos p.1) = |p.2| := by
    rw [Real.sin_arccos, show 1 - p.1 ^ 2 = p.2 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases h : 0 ≤ p.2
  · refine ⟨Real.arccos p.1, by linarith [Real.arccos_nonneg p.1, Real.pi_pos],
      Real.arccos_le_pi _, ?_⟩
    refine Prod.ext ?_ ?_
    · show p.1 = Real.cos (Real.arccos p.1)
      rw [Real.cos_arccos h1 h2]
    · show p.2 = Real.sin (Real.arccos p.1)
      rw [hs, abs_of_nonneg h]
  · push Not at h
    refine ⟨-Real.arccos p.1, by linarith [Real.arccos_le_pi p.1],
      by linarith [Real.arccos_nonneg p.1, Real.pi_pos], ?_⟩
    refine Prod.ext ?_ ?_
    · show p.1 = Real.cos (-Real.arccos p.1)
      rw [Real.cos_neg, Real.cos_arccos h1 h2]
    · show p.2 = Real.sin (-Real.arccos p.1)
      rw [Real.sin_neg, hs, abs_of_neg h, neg_neg]

lemma mo423552_hh_eq (p q : ℝ × ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hsq : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = D ^ 2) :
    mo423552_hh p q = (p.1 * q.2 - p.2 * q.1) / D ^ 3 := by
  unfold mo423552_hh euclidDist
  rw [hsq, Real.sqrt_sq hD]

lemma mo423552_hh_mu (m u : ℝ) (hu0 : 0 < u) (hu1 : u < Real.pi) :
    mo423552_hh (mo423552_pt (m - u)) (mo423552_pt (m + u)) = - mo423552_g (2 * u) := by
  have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 hu1
  have hsu' : Real.sin u ≠ 0 := hsu.ne'
  have hm := Real.sin_sq_add_cos_sq m
  have hsq : ((mo423552_pt (m - u)).1 - (mo423552_pt (m + u)).1) ^ 2
      + ((mo423552_pt (m - u)).2 - (mo423552_pt (m + u)).2) ^ 2 = (2 * Real.sin u) ^ 2 := by
    show (Real.cos (m - u) - Real.cos (m + u)) ^ 2 + (Real.sin (m - u) - Real.sin (m + u)) ^ 2
      = (2 * Real.sin u) ^ 2
    rw [Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]
    linear_combination (4 * Real.sin u ^ 2) * hm
  rw [mo423552_hh_eq _ _ (2 * Real.sin u) (by linarith) hsq]
  have hnum : (mo423552_pt (m - u)).1 * (mo423552_pt (m + u)).2
      - (mo423552_pt (m - u)).2 * (mo423552_pt (m + u)).1 = 2 * Real.cos u * Real.sin u := by
    show Real.cos (m - u) * Real.sin (m + u) - Real.sin (m - u) * Real.cos (m + u)
      = 2 * Real.cos u * Real.sin u
    rw [Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]
    linear_combination (2 * Real.cos u * Real.sin u) * hm
  rw [hnum]
  unfold mo423552_g
  rw [show 2 * u / 2 = u by ring]
  field_simp
  ring

lemma mo423552_hh_lt (α β : ℝ) (h0 : α < β) (h1 : β - α < 2 * Real.pi) :
    mo423552_hh (mo423552_pt α) (mo423552_pt β) = - mo423552_g (β - α) := by
  have h := mo423552_hh_mu ((α + β) / 2) ((β - α) / 2) (by linarith) (by linarith)
  rw [show (α + β) / 2 - (β - α) / 2 = α by ring, show (α + β) / 2 + (β - α) / 2 = β by ring,
    show 2 * ((β - α) / 2) = β - α by ring] at h
  exact h

lemma mo423552_hh_gt (α β : ℝ) (h0 : α < β) (h1 : β - α < 2 * Real.pi) :
    mo423552_hh (mo423552_pt β) (mo423552_pt α) = mo423552_g (β - α) := by
  rw [mo423552_hh_anti (mo423552_pt α) (mo423552_pt β), mo423552_hh_lt α β h0 h1, neg_neg]

lemma mo423552_ordered (t0 t1 t2 t3 : ℝ) (h01 : t0 < t1) (h12 : t1 < t2) (h23 : t2 < t3)
    (h30 : t3 - t0 < 2 * Real.pi)
    (S0 : mo423552_hh (mo423552_pt t0) (mo423552_pt t0) + mo423552_hh (mo423552_pt t0) (mo423552_pt t1)
      + mo423552_hh (mo423552_pt t0) (mo423552_pt t2) + mo423552_hh (mo423552_pt t0) (mo423552_pt t3) = 0)
    (S1 : mo423552_hh (mo423552_pt t1) (mo423552_pt t0) + mo423552_hh (mo423552_pt t1) (mo423552_pt t1)
      + mo423552_hh (mo423552_pt t1) (mo423552_pt t2) + mo423552_hh (mo423552_pt t1) (mo423552_pt t3) = 0)
    (S2 : mo423552_hh (mo423552_pt t2) (mo423552_pt t0) + mo423552_hh (mo423552_pt t2) (mo423552_pt t1)
      + mo423552_hh (mo423552_pt t2) (mo423552_pt t2) + mo423552_hh (mo423552_pt t2) (mo423552_pt t3) = 0)
    (S3 : mo423552_hh (mo423552_pt t3) (mo423552_pt t0) + mo423552_hh (mo423552_pt t3) (mo423552_pt t1)
      + mo423552_hh (mo423552_pt t3) (mo423552_pt t2) + mo423552_hh (mo423552_pt t3) (mo423552_pt t3) = 0) :
    t1 = t0 + Real.pi / 2 ∧ t2 = t0 + 2 * (Real.pi / 2) ∧ t3 = t0 + 3 * (Real.pi / 2) := by
  rw [mo423552_hh_self, mo423552_hh_lt t0 t1 h01 (by linarith),
    mo423552_hh_lt t0 t2 (by linarith) (by linarith),
    mo423552_hh_lt t0 t3 (by linarith) (by linarith)] at S0
  rw [mo423552_hh_self, mo423552_hh_gt t0 t1 h01 (by linarith),
    mo423552_hh_lt t1 t2 h12 (by linarith),
    mo423552_hh_lt t1 t3 (by linarith) (by linarith)] at S1
  rw [mo423552_hh_self, mo423552_hh_gt t0 t2 (by linarith) (by linarith),
    mo423552_hh_gt t1 t2 h12 (by linarith),
    mo423552_hh_lt t2 t3 h23 (by linarith)] at S2
  rw [mo423552_hh_self, mo423552_hh_gt t0 t3 (by linarith) (by linarith),
    mo423552_hh_gt t1 t3 (by linarith) (by linarith),
    mo423552_hh_gt t2 t3 h23 (by linarith)] at S3
  have o30 := mo423552_g_odd (t3 - t0)
  have o20 := mo423552_g_odd (t2 - t0)
  have o31 := mo423552_g_odd (t3 - t1)
  have hsq := mo423552_square_gaps (t1 - t0) (t2 - t1) (t3 - t2) (2 * Real.pi - (t3 - t0))
    (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
    (by rw [show t1 - t0 + (t2 - t1) = t2 - t0 by ring]; linarith)
    (by rw [show t2 - t1 + (t3 - t2) = t3 - t1 by ring]; linarith)
    (by rw [show t3 - t2 + (2 * Real.pi - (t3 - t0)) = 2 * Real.pi - (t2 - t0) by ring]; linarith)
    (by rw [show 2 * Real.pi - (t3 - t0) + (t1 - t0) = 2 * Real.pi - (t3 - t1) by ring]; linarith)
  obtain ⟨ha, hb, hc, -⟩ := hsq
  refine ⟨by linarith, by linarith, by linarith⟩

end OMA

open OMA OMA.S_mo_423552 in
theorem OMA.solution : type_of% @OMA.S_mo_423552.main := by
  intro x hx
  obtain ⟨hcirc, hinj, hder⟩ := hx
  have ne : ∀ i j : Fin 4, i ≠ j → x i ≠ x j := fun i j hij h => hij (hinj h)
  -- critical-point equations in terms of the points
  have c0 := mo423552_crit_aux (x 0) (x 1) (x 2) (x 3)
    ((euclidDist (x 1) (x 2))⁻¹ + (euclidDist (x 1) (x 3))⁻¹ + (euclidDist (x 2) (x 3))⁻¹)
    (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 0 3 (by decide)) (hder 0) (fun t => by
      show energy (Function.update x 0 (rotate t (x 0))) = _
      rw [mo423552_energy_eq, mo423552_upd_self x 0, mo423552_upd_ne x 0 1 _ (by decide),
        mo423552_upd_ne x 0 2 _ (by decide), mo423552_upd_ne x 0 3 _ (by decide)]
      ring)
  have c1 := mo423552_crit_aux (x 1) (x 0) (x 2) (x 3)
    ((euclidDist (x 0) (x 2))⁻¹ + (euclidDist (x 0) (x 3))⁻¹ + (euclidDist (x 2) (x 3))⁻¹)
    (ne 1 0 (by decide)) (ne 1 2 (by decide)) (ne 1 3 (by decide)) (hder 1) (fun t => by
      show energy (Function.update x 1 (rotate t (x 1))) = _
      rw [mo423552_energy_eq, mo423552_upd_self x 1, mo423552_upd_ne x 1 0 _ (by decide),
        mo423552_upd_ne x 1 2 _ (by decide), mo423552_upd_ne x 1 3 _ (by decide),
        mo423552_dcomm (x 0) (rotate t (x 1))]
      ring)
  have c2 := mo423552_crit_aux (x 2) (x 0) (x 1) (x 3)
    ((euclidDist (x 0) (x 1))⁻¹ + (euclidDist (x 0) (x 3))⁻¹ + (euclidDist (x 1) (x 3))⁻¹)
    (ne 2 0 (by decide)) (ne 2 1 (by decide)) (ne 2 3 (by decide)) (hder 2) (fun t => by
      show energy (Function.update x 2 (rotate t (x 2))) = _
      rw [mo423552_energy_eq, mo423552_upd_self x 2, mo423552_upd_ne x 2 0 _ (by decide),
        mo423552_upd_ne x 2 1 _ (by decide), mo423552_upd_ne x 2 3 _ (by decide),
        mo423552_dcomm (x 0) (rotate t (x 2)), mo423552_dcomm (x 1) (rotate t (x 2))]
      ring)
  have c3 := mo423552_crit_aux (x 3) (x 0) (x 1) (x 2)
    ((euclidDist (x 0) (x 1))⁻¹ + (euclidDist (x 0) (x 2))⁻¹ + (euclidDist (x 1) (x 2))⁻¹)
    (ne 3 0 (by decide)) (ne 3 1 (by decide)) (ne 3 2 (by decide)) (hder 3) (fun t => by
      show energy (Function.update x 3 (rotate t (x 3))) = _
      rw [mo423552_energy_eq, mo423552_upd_self x 3, mo423552_upd_ne x 3 0 _ (by decide),
        mo423552_upd_ne x 3 1 _ (by decide), mo423552_upd_ne x 3 2 _ (by decide),
        mo423552_dcomm (x 0) (rotate t (x 3)), mo423552_dcomm (x 1) (rotate t (x 3)),
        mo423552_dcomm (x 2) (rotate t (x 3))]
      ring)
  have a0 : ∑ j : Fin 4, mo423552_hh (x 0) (x j) = 0 := by
    rw [Fin.sum_univ_four, mo423552_hh_self (x 0)]; linarith
  have a1 : ∑ j : Fin 4, mo423552_hh (x 1) (x j) = 0 := by
    rw [Fin.sum_univ_four, mo423552_hh_self (x 1)]; linarith
  have a2 : ∑ j : Fin 4, mo423552_hh (x 2) (x j) = 0 := by
    rw [Fin.sum_univ_four, mo423552_hh_self (x 2)]; linarith
  have a3 : ∑ j : Fin 4, mo423552_hh (x 3) (x j) = 0 := by
    rw [Fin.sum_univ_four, mo423552_hh_self (x 3)]; linarith
  have hcrit : ∀ i : Fin 4, ∑ j : Fin 4, mo423552_hh (x i) (x j) = 0 := by
    intro i
    fin_cases i
    · exact a0
    · exact a1
    · exact a2
    · exact a3
  -- angles
  have hex : ∀ i, ∃ t, -Real.pi ≤ t ∧ t ≤ Real.pi ∧ x i = mo423552_pt t :=
    fun i => mo423552_exists_angle (x i) (hcirc i)
  choose θ hlo hhi hθ using hex
  have hinjθ : ∀ i j, θ i = θ j → i = j := by
    intro i j h
    apply hinj
    rw [hθ i, hθ j, h]
  have hmono : Monotone (θ ∘ Tuple.sort θ) := Tuple.monotone_sort θ
  set σ : Equiv.Perm (Fin 4) := Tuple.sort θ with hσ
  have lt : ∀ a b : Fin 4, a < b → θ (σ a) < θ (σ b) := by
    intro a b hab
    refine lt_of_le_of_ne (hmono hab.le) ?_
    intro h
    exact hab.ne (σ.injective (hinjθ _ _ h))
  have h30 : θ (σ 3) - θ (σ 0) < 2 * Real.pi := by
    rcases lt_or_eq_of_le (show θ (σ 3) - θ (σ 0) ≤ 2 * Real.pi by
      linarith [hlo (σ 0), hhi (σ 3)]) with h | h
    · exact h
    · exfalso
      have e : θ (σ 3) = θ (σ 0) + 2 * Real.pi := by linarith
      have hx : x (σ 3) = x (σ 0) := by
        rw [hθ (σ 3), hθ (σ 0), e]
        unfold mo423552_pt
        rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
      have := σ.injective (hinj hx)
      exact absurd this (by decide)
  have hs : ∀ m : Fin 4, ∑ k : Fin 4, mo423552_hh (x (σ m)) (x (σ k)) = 0 := by
    intro m
    rw [Equiv.sum_comp σ (fun j => mo423552_hh (x (σ m)) (x j))]
    exact hcrit (σ m)
  have S0 := hs 0
  have S1 := hs 1
  have S2 := hs 2
  have S3 := hs 3
  rw [Fin.sum_univ_four] at S0 S1 S2 S3
  simp only [hθ] at S0 S1 S2 S3
  obtain ⟨e1, e2, e3⟩ := mo423552_ordered (θ (σ 0)) (θ (σ 1)) (θ (σ 2)) (θ (σ 3))
    (lt 0 1 (by decide)) (lt 1 2 (by decide)) (lt 2 3 (by decide)) h30 S0 S1 S2 S3
  have key : ∀ k : Fin 4, θ (σ k) = θ (σ 0) + ((k : ℕ) : ℝ) * (Real.pi / 2) := by
    intro k
    fin_cases k
    · simp
    · simpa using e1
    · simpa using e2
    · simpa using e3
  refine ⟨σ, θ (σ 0), ?_⟩
  intro k
  rw [hθ (σ k), key k]
  rfl
