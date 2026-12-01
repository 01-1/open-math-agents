import OMAStatements.S_mo_484890

/-!
# A product counterexample for the polynomial facet bound

Fix a small radial error and approximate the ball in an even dimension by finitely many
halfspaces. Take a Cartesian power of this polytope and scale each block by the inverse
square root of the number of blocks. The squared norms add, the volumes multiply, and the
number of inequalities grows linearly in the number of blocks. Extra coordinates use a
fixed small polytope. Stirling's bounds show that every prescribed normalized volume radius
below one is exceeded in all sufficiently large dimensions using a linear facet budget.
-/


open OMA.S_mo_484890 Set Metric
open scoped BigOperators

namespace PolytopeGrid

/-- Grid in the coordinate cube [-1,1]^d, with mesh 1/q. -/
private noncomputable def point {d q : ℕ} (a : Fin d → Fin (2*q+1)) : Space d :=
  WithLp.toLp 2 (fun i => ((a i).val : ℝ) / q - 1)

private theorem grid_coord {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : |t| ≤ 1) :
    ∃ a : Fin (2*q+1), |t - ((a.val : ℝ)/q - 1)| ≤ 1/(q:ℝ) := by
  have hpos : (0:ℝ) < q := by exact_mod_cast hq
  have hlo := (abs_le.mp ht).1
  have hhi := (abs_le.mp ht).2
  let s := (t+1)*(q:ℝ)
  have hs : 0 ≤ s := mul_nonneg (by linarith) hpos.le
  have hs' : s ≤ (2*q:ℕ) := by push_cast; dsimp [s]; nlinarith
  let a : Fin (2*q+1) := ⟨⌊s⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hs')⟩
  refine ⟨a,?_⟩
  have hf := Nat.floor_le hs
  have hg := Nat.lt_floor_add_one s
  change |t - ((⌊s⌋₊ : ℝ)/q - 1)| ≤ 1/(q:ℝ)
  have hz : 0 ≤ t - ((⌊s⌋₊ : ℝ)/q - 1) := by
    have := (div_le_iff₀ hpos).mpr (show (⌊s⌋₊:ℝ) ≤ (t+1)*q from hf)
    linarith
  rw [abs_of_nonneg hz, ← sub_nonpos]
  field_simp
  dsimp [s] at hg
  linarith

/-- Every unit direction lies within 1/d of a point in this explicitly sized grid. -/
private theorem grid_covers (d : ℕ) (hd : 2 ≤ d) (x : Space d) (hx : ‖x‖ = 1) :
    ∃ a : Fin d → Fin (2*d^2+1), ‖x - point a‖ ≤ 1/(d:ℝ) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hp : 0 < d := by omega
  have hxcoord (i : Fin d) : |x i| ≤ 1 := by
    simpa [Real.norm_eq_abs,hx] using PiLp.norm_apply_le x i
  choose a ha using fun i => grid_coord (Nat.pow_pos hp) (hxcoord i)
  refine ⟨a,?_⟩
  have hsum : ‖x-point a‖^2 ≤ d * (1/((d:ℝ)^2))^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin d, (1/((d:ℝ)^2))^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : |(x - point a) i| ≤ 1/((d:ℝ)^2) := by
          simpa only [point,PiLp.sub_apply,Nat.cast_pow] using ha i
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi' 2
      _ = _ := by simp
  have hsmall : (d:ℝ)*(1/(d:ℝ)^2)^2 ≤ (1/(d:ℝ))^2 := by
    have hpos : (0:ℝ) < d := by linarith
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (d:ℝ) by positivity) (sub_nonneg.mpr hd')]
  have hb := hsum.trans hsmall
  nlinarith [norm_nonneg (x-point a), show 0 ≤ 1/(d:ℝ) by positivity]

private theorem unit_close {d : ℕ} {x w : Space d} (hx : ‖x‖ = 1) (hw : w ≠ 0) :
    ‖x - NormedSpace.normalize w‖ ≤ 2 * ‖x-w‖ := by
  have hn := NormedSpace.norm_normalize hw
  have h : ‖w-NormedSpace.normalize w‖ = |‖w‖-1| := by
    calc
      _ = ‖(‖w‖-1) • NormedSpace.normalize w‖ := by
        rw [sub_smul, NormedSpace.norm_smul_normalize, one_smul]
      _ = _ := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
  have htri := dist_triangle x w (NormedSpace.normalize w)
  simp only [dist_eq_norm] at htri
  have hd := abs_norm_sub_norm_le w x
  rw [hx, norm_sub_rev w x] at hd
  linarith

/-- At most (2d²+1)^d halfspaces realize an explicit inner approximation to the
unit ball; all positive radii use the same normals. -/
theorem explicitBlock (d : ℕ) (hd : 3 ≤ d) :
    ∃ m ≤ (2*d^2+1)^d, ∃ u : Fin m → Space d, ∀ r : ℝ, 0 < r →
      closedBall 0 (r*(1-2/(d:ℝ))) ⊆ region u (fun _ => r*(1-2/(d:ℝ))) ∧
      region u (fun _ => r*(1-2/(d:ℝ))) ⊆ closedBall 0 r := by
  classical
  let A := Fin d → Fin (2*d^2+1)
  let e := Fintype.equivFin A
  let u (i : Fin (Fintype.card A)) := NormedSpace.normalize (point (e.symm i))
  have hd' : (2:ℝ) < d := by exact_mod_cast (by omega : 2 < d)
  have hdpos : (0:ℝ) < d := by linarith
  have ht : 0 < 1-2/(d:ℝ) := sub_pos.mpr ((div_lt_one hdpos).mpr hd')
  refine ⟨_,by simp [A],u,?_⟩
  intro r hr
  have hu (i) : ‖u i‖ ≤ 1 := by
    by_cases h : point (e.symm i) = 0
    · simp [u,h]
    · exact (NormedSpace.norm_normalize h).le
  constructor
  · intro x hx i
    change inner ℝ (u i) x ≤ _
    exact (real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg x) (hu i)).trans
      (by simpa [mem_closedBall] using hx))
  · intro x hx
    rw [mem_closedBall, dist_zero_right]
    by_contra! h
    have hne : x ≠ 0 := by rintro rfl; simp at h; linarith
    let z := NormedSpace.normalize x
    have hz : ‖z‖ = 1 := NormedSpace.norm_normalize hne
    obtain ⟨a,ha⟩ := grid_covers d (by omega) z hz
    have hw : point a ≠ 0 := by
      intro he
      rw [he,sub_zero,hz] at ha
      have := (le_div_iff₀ hdpos).mp ha
      linarith
    have hnear := (unit_close hz hw).trans (mul_le_mul_of_nonneg_left ha (by positivity))
    have hip := real_inner_le_norm (z-NormedSpace.normalize (point a)) z
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hz, one_pow, mul_one] at hip
    have he : 2 * (1/(d:ℝ)) = 2/d := by ring
    rw [he] at hnear
    have lower : 1-2/(d:ℝ) ≤ inner ℝ (NormedSpace.normalize (point a)) z := by linarith
    have upper := hx (e a)
    change inner ℝ (u (e a)) x ≤ r*(1-2/(d:ℝ)) at upper
    have hid : u (e a) = NormedSpace.normalize (point a) := by simp [u]
    rw [hid, ← NormedSpace.norm_smul_normalize x, real_inner_smul_right] at upper
    exact (not_lt_of_ge upper) ((mul_lt_mul_of_pos_right h ht).trans_le
      (mul_le_mul_of_nonneg_left lower (norm_nonneg x)))
end PolytopeGrid

namespace PolytopeVolume

open OMA.S_mo_484890 MeasureTheory Set Metric

/-- A finite family of directions cuts out an approximation at every positive scale. -/
private lemma finiteApproximation {n : ℕ} {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    ∃ m : ℕ, ∃ u : Fin m → Space n, ∀ r : ℝ, 0 < r →
      closedBall 0 (r * t) ⊆ region u (fun _ => r * t) ∧ region u (fun _ => r * t) ⊆ closedBall 0 r := by
  classical
  let S := sphere (0 : Space n) 1
  let U (v : S) := {x : Space n | t < inner ℝ (v : Space n) x}
  have unit (v : S) : ‖(v : Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hcov : S ⊆ ⋃ v : S, U v := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    change t < inner ℝ x x
    rw [real_inner_self_eq_norm_sq, unit ⟨x, hx⟩, one_pow]
    exact ht₁
  have hcompact : IsCompact S := isCompact_sphere _ _
  obtain ⟨T, hT⟩ := hcompact.elim_finite_subcover U
    (fun _ => isOpen_lt continuous_const (continuous_const.inner continuous_id)) hcov
  let e := Fintype.equivFin (↥T)
  let u (i : Fin (Fintype.card (↥T))) : Space n := ((e.symm i).val : Space n)
  refine ⟨_, u, ?_⟩
  intro r hr
  constructor
  · intro x hx i
    have hv : ‖u i‖ = 1 := unit (e.symm i).val
    exact (real_inner_le_norm (u i) x).trans (by simpa [hv, mem_closedBall] using hx)
  · intro x hx
    rw [mem_closedBall, dist_zero_right]
    by_contra! h
    have hne : x ≠ 0 := by intro hh; rw [hh, norm_zero] at h; linarith
    have hs : NormedSpace.normalize x ∈ S := by
      simpa [S, mem_sphere] using NormedSpace.norm_normalize hne
    obtain ⟨v, hv, hvx⟩ := mem_iUnion₂.mp (hT hs)
    change t < inner ℝ (v : Space n) (NormedSpace.normalize x) at hvx
    have hf := hx (e ⟨v, hv⟩)
    change inner ℝ (u (e ⟨v, hv⟩)) x ≤ r * t at hf
    have hu : u (e ⟨v, hv⟩) = (v : Space n) := by simp [u]
    rw [hu, ← NormedSpace.norm_smul_normalize x, real_inner_smul_right] at hf
    exact (not_lt_of_ge hf) ((mul_lt_mul_of_pos_right h ht).trans_le
      (mul_le_mul_of_nonneg_left hvx.le (norm_nonneg x)))

/-- The intersection has a prescribed volume and squared circumradius bound. -/
private def realizes (n m : ℕ) (s V : ℝ) : Prop :=
  ∃ (u : Fin m → Space n) (b : Fin m → ℝ),
    (∀ x ∈ region u b, ‖x‖ ^ 2 ≤ s) ∧ volume.real (region u b) = V

private lemma measurableRegion {n m : ℕ} (u : Fin m → Space n) (b : Fin m → ℝ) :
    MeasurableSet (region u b) := by
  change MeasurableSet {x | ∀ i, inner ℝ (u i) x ≤ b i}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (isClosed_le (continuous_const.inner continuous_id)
    continuous_const).measurableSet

private noncomputable def splitSpace (n d : ℕ) :
    Space (n + d) ≃ₗᵢ[ℝ] WithLp 2 (Space n × Space d) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 fun _ => ℝ)

/-- Cartesian product adds dimensions, facet counts and squared radius bounds. -/
private lemma realizes_product {n d f g : ℕ} {s t V W : ℝ} (hP : realizes n f s V)
    (hQ : realizes d g t W) : realizes (n + d) (f + g) (s + t) (V * W) := by
  classical
  obtain ⟨u, b, hu, hv⟩ := hP
  obtain ⟨v, c, hw, hz⟩ := hQ
  let e := splitSpace n d
  let L (i : Fin f) := e.symm (WithLp.toLp 2 (u i, 0))
  let R (j : Fin g) := e.symm (WithLp.toLp 2 (0, v j))
  let a := (Sum.elim L R) ∘ finSumFinEquiv.symm
  let h := (Sum.elim b c) ∘ finSumFinEquiv.symm
  have hL (i : Fin f) (x : Space (n + d)) : inner ℝ (L i) x = inner ℝ (u i) (e x).ofLp.1 := by
    rw [← e.inner_map_map, show e (L i) = WithLp.toLp 2 (u i, 0) by simp [L], WithLp.prod_inner_apply]
    simp
  have hR (j : Fin g) (x : Space (n + d)) : inner ℝ (R j) x = inner ℝ (v j) (e x).ofLp.2 := by
    rw [← e.inner_map_map, show e (R j) = WithLp.toLp 2 (0, v j) by simp [R], WithLp.prod_inner_apply]
    simp
  let proj (x : Space (n + d)) := (e x).ofLp
  have hreg : region a h = proj ⁻¹' ((region u b) ×ˢ (region v c)) := by
    ext x
    constructor
    · intro hx
      constructor
      · intro i
        simpa [a, h, hL, proj] using hx (finSumFinEquiv (Sum.inl i))
      · intro j
        simpa [a, h, hR, proj] using hx (finSumFinEquiv (Sum.inr j))
    · rintro ⟨h₁, h₂⟩ z
      obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective z
      · simpa [a, h, hL, proj] using h₁ i
      · simpa [a, h, hR, proj] using h₂ j
  refine ⟨a, h, ?_, ?_⟩
  · intro x hx
    rw [hreg] at hx
    rw [← e.norm_map x, WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add (hu _ hx.1) (hw _ hx.2)
  · have hp : MeasurePreserving proj volume volume :=
      (WithLp.volume_preserving_ofLp (Space n) (Space d)).comp e.measurePreserving
    rw [hreg, Measure.real, hp.measure_preimage ((measurableRegion u b).prod (measurableRegion v c)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, ← hv, ← hz]
    rfl

private lemma realizes_repeat {d f : ℕ} {s V : ℝ} (hP : realizes d f s V) {k : ℕ} (hk : 0 < k) :
    realizes (k * d) (k * f) (k * s) (V ^ k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · simpa [h] using hP
    · simpa [Nat.succ_mul, Nat.cast_succ, add_mul, pow_succ] using
        realizes_product (ih (by omega)) hP

open Real Filter

private lemma factorialLower {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) / exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hpos : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hroot : 1 ≤ √(2 * π * (n : ℝ)) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_left hpos (show 0 ≤ 2 * π by positivity)]
  exact (le_mul_of_one_le_left (by positivity) hroot).trans (Stirling.le_factorial_stirling n)

private lemma factorialUpper {s : ℕ} (hs : 0 < s) :
    (s.factorial : ℝ) ≤ (2 * exp 1 * s) * ((s : ℝ) / exp 1) ^ s := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let a : ℝ := (s + 1 : ℕ)
  have ha : 1 ≤ a := by simp [a]
  have hseq : Stirling.stirlingSeq (s + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le s)
  rw [Stirling.stirlingSeq_one] at hseq
  have hrt : 1 ≤ √(2 : ℝ) := by norm_num
  have hseq' : Stirling.stirlingSeq (s + 1) ≤ exp 1 := hseq.trans
    ((div_le_iff₀ (by positivity)).2 (le_mul_of_one_le_right (by positivity) hrt))
  rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hseq'
  have hsqrt : √(2 * a) ≤ 2 * a := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by nlinarith [sq_nonneg (a-1)]⟩
  calc (↑(s + 1).factorial : ℝ) ≤ exp 1 * (√(2 * a) * (a / exp 1) ^ (s + 1)) := hseq'
    _ ≤ exp 1 * (2 * a * (a / exp 1) ^ (s + 1)) := by gcongr
    _ = 2 * exp 1 * a * (a / exp 1) ^ (s + 1) := by ring

/-- This uniform factorial estimate controls volume loss from taking equal-sized blocks. -/
private lemma factorialBlocks {s k : ℕ} (hs : 0 < s) (hk : 0 < k) :
    (k : ℝ) ^ (k * s) * (s.factorial : ℝ) ^ k ≤
      (2 * exp 1 * s) ^ k * ((k * s).factorial : ℝ) := by
  have hbottom := factorialLower (Nat.mul_pos hk hs)
  have htop := factorialUpper hs
  calc (k : ℝ) ^ (k * s) * (s.factorial : ℝ) ^ k
      ≤ (k : ℝ) ^ (k * s) * ((2 * exp 1 * s) * ((s : ℝ) / exp 1) ^ s) ^ k := by gcongr
    _ = (2 * exp 1 * s) ^ k * (((k * s : ℕ) : ℝ) / exp 1) ^ (k * s) := by
      rw [Nat.cast_mul, show (k:ℝ) * s / exp 1 = k * (s / exp 1) by ring, mul_pow, mul_pow,
        ← pow_mul, Nat.mul_comm s k]
      ring
    _ ≤ (2 * exp 1 * s) ^ k * ((k * s).factorial : ℝ) := by gcongr

/-- Exponential decay lets a sufficiently large block dimension overcome the Stirling factor. -/
private lemma chooseBlock {c t : ℝ} (hc : 0 < c) (hct : c < t) :
    ∃ s : ℕ, 0 < s ∧ (c / t) ^ (2 * s) * (2 * exp 1 * s) < 1 := by
  have ht : 0 < t := hc.trans hct
  let r := (c / t) ^ 2
  have hr₀ : 0 ≤ r := sq_nonneg _
  have hr₁ : r < 1 := by
    have h0 : 0 < c / t := by positivity
    have h1 : c / t < 1 := (div_lt_one ht).2 hct
    exact (sq_lt_one_iff_abs_lt_one _).2 (by simpa [abs_of_pos h0] using h1)
  have hlim := (tendsto_self_mul_const_pow_of_lt_one hr₀ hr₁).const_mul (2 * exp 1)
  have hev : ∀ᶠ i : ℕ in atTop, 2 * exp 1 * (i * r ^ i) < 1 := hlim.eventually_lt_const (by norm_num)
  obtain ⟨s, hs, h₁⟩ := (hev.and (eventually_gt_atTop 0)).exists
  refine ⟨s, h₁, ?_⟩
  rw [pow_mul]
  dsimp [r] at hs
  linarith only [hs]


open MeasureTheory Metric

private noncomputable def ballVol (n : ℕ) (r : ℝ) := volume.real (closedBall (0 : Space n) r)

private lemma evenBallVol {s : ℕ} (hs : 0 < s) {r : ℝ} (hr : 0 ≤ r) :
    ballVol (2 * s) r = r ^ (2 * s) * (π ^ s / (s.factorial:ℝ)) := by
  have : Nonempty (Fin (2 * s)) := Fin.pos_iff_nonempty.mp (by omega)
  rw [ballVol, Measure.real, InnerProductSpace.volume_closedBall_of_dim_even (k := s) (by simp [Space])]
  simp [Space, ENNReal.toReal_ofReal, hr, show 0 ≤ π ^ s / (s.factorial:ℝ) by positivity]

/-- In even dimensions, the ball volumes reduce to factorials and powers of pi. -/
private lemma volumeComparison {s k : ℕ} (hs : 0 < s) (hk : 0 < k) {c t r : ℝ}
    (hc : 0 < c) (ht : 0 < t) (hr : 0 < r) (hscale : r ^ 2 = (k:ℝ)⁻¹)
    (hgap : (c / t) ^ (2 * s) * (2 * exp 1 * s) < 1) :
    c ^ (k * (2 * s)) * ballVol (k * (2 * s)) 1 < (ballVol (2 * s) (r * t)) ^ k := by
  have hn : k * (2 * s) = 2 * (k * s) := by ac_rfl
  have hfact := factorialBlocks hs hk
  have hfpos : 0 < ((k * s).factorial : ℝ) := by positivity
  have hkpos : 0 < (k : ℝ) := by positivity
  have htp : 0 < t ^ (2 * s) := by positivity
  rw [div_pow] at hgap
  have hgap' : c ^ (2 * s) * (2 * exp 1 * s) < t ^ (2 * s) := by
    rw [div_mul_eq_mul_div, div_lt_one htp] at hgap
    exact hgap
  have hpow : (c ^ (2 * s) * (2 * exp 1 * s)) ^ k < (t ^ (2 * s)) ^ k :=
    pow_lt_pow_left₀ hgap' (by positivity) hk.ne'
  have hratio : (c ^ (2 * s)) ^ k * ((k:ℝ) ^ (k * s) * (s.factorial:ℝ) ^ k) <
      (t ^ (2 * s)) ^ k * ((k * s).factorial:ℝ) := by
    calc (c ^ (2 * s)) ^ k * ((k:ℝ) ^ (k * s) * (s.factorial:ℝ) ^ k)
        ≤ (c ^ (2 * s)) ^ k * ((2 * exp 1 * s) ^ k * ((k * s).factorial:ℝ)) := by gcongr
      _ = (c ^ (2 * s) * (2 * exp 1 * s)) ^ k * ((k * s).factorial:ℝ) := by rw [mul_pow]; ring
      _ < _ := mul_lt_mul_of_pos_right hpow hfpos
  have hrad : (r * t) ^ (2 * s) = t ^ (2 * s) / (k:ℝ) ^ s := by
    rw [mul_pow, pow_mul r, hscale, inv_pow]
    ring
  rw [show ballVol (k * (2 * s)) 1 = π ^ (k * s) / ((k * s).factorial:ℝ) by
      rw [hn, evenBallVol (Nat.mul_pos hk hs) zero_le_one, one_pow, one_mul],
    evenBallVol hs (mul_pos hr ht).le, hrad]
  have e₁ : c ^ (k * (2 * s)) = (c ^ (2 * s)) ^ k := by rw [← pow_mul, Nat.mul_comm]
  have e₂ : π ^ (k * s) = (π ^ s) ^ k := by rw [← pow_mul, Nat.mul_comm]
  have e₃ : ((k:ℝ) ^ s) ^ k = (k:ℝ) ^ (k * s) := by rw [← pow_mul, Nat.mul_comm]
  rw [e₁, e₂, mul_pow, div_pow, div_pow, e₃]
  field_simp
  nlinarith only [hratio]


private lemma ballVol_pos (n : ℕ) {r : ℝ} (hr : 0 < r) : 0 < ballVol n r :=
  ENNReal.toReal_pos (measure_closedBall_pos volume (0 : Space n) hr).ne' measure_closedBall_lt_top.ne

private lemma ballVol_add_le (n d : ℕ) : ballVol (n + d) 1 ≤ ballVol n 1 * ballVol d 1 := by
  let e := splitSpace n d
  let proj (x : Space (n + d)) := (e x).ofLp
  let P := closedBall (0 : Space n) 1
  let Q := closedBall (0 : Space d) 1
  have hp : MeasurePreserving proj volume volume :=
    (WithLp.volume_preserving_ofLp (Space n) (Space d)).comp e.measurePreserving
  have hsub : closedBall 0 1 ⊆ proj ⁻¹' (P ×ˢ Q) := by
    intro x hx
    have hx' : ‖x‖ ≤ 1 := by simpa [mem_closedBall] using hx
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (e x)
    rw [e.norm_map] at hsq
    have hxsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    change (proj x).1 ∈ closedBall 0 1 ∧ (proj x).2 ∈ closedBall 0 1
    simp only [mem_closedBall, dist_zero_right]
    change ‖(e x).fst‖ ≤ 1 ∧ ‖(e x).snd‖ ≤ 1
    constructor <;> nlinarith [sq_nonneg ‖(e x).fst‖, sq_nonneg ‖(e x).snd‖]
  unfold ballVol Measure.real
  rw [← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne)
  calc volume (closedBall (0 : Space (n + d)) 1) ≤ volume (proj ⁻¹' (P ×ˢ Q)) := measure_mono hsub
    _ = _ := by rw [hp.measure_preimage ((isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet).nullMeasurableSet), Measure.volume_eq_prod, Measure.prod_prod]

/-- Replicate any explicit halfspace approximation of a 2s-dimensional ball.
A separate outer radius q allows the same construction to be padded by a small block. -/
private lemma repeatApproximation {a q t : ℝ} {s f : ℕ}
    (ha : 0 < a) (hq : 0 < q) (ht0 : 0 < t) (hs : 0 < s)
    (hgap : (a/(q*t))^(2*s) * (2*exp 1*s) < 1)
    (u : Fin f → Space (2*s))
    (happrox : ∀ r : ℝ, 0 < r →
      closedBall 0 (r*t) ⊆ region u (fun _ => r*t) ∧ region u (fun _ => r*t) ⊆ closedBall 0 r)
    {k : ℕ} (hk : 0 < k) : ∃ V : ℝ,
      realizes (k*(2*s)) (k*f) (q^2) V ∧ a^(k*(2*s)) * ballVol (k*(2*s)) 1 < V := by
  have hk' : 0 < (k:ℝ) := by positivity
  let r : ℝ := (√(k:ℝ))⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hrs : r ^ 2 = (k:ℝ)⁻¹ := by simp [r, inv_pow, Real.sq_sqrt hk'.le]
  obtain ⟨hinner, houter⟩ := happrox (q * r) (mul_pos hq hr)
  let P := region u (fun _ => (q * r) * t)
  have hsmall : realizes (2 * s) f ((q * r) ^ 2) (volume.real P) := by
    refine ⟨u, fun _ => (q * r) * t, ?_, rfl⟩
    intro x hx
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [mem_closedBall] using houter hx) 2
  have hvolP : ballVol (2 * s) ((q * r) * t) ≤ volume.real P :=
    measureReal_mono hinner ((measure_mono houter).trans_lt measure_closedBall_lt_top).ne
  have hsize : (k:ℝ) * (q * r) ^ 2 = q ^ 2 := by rw [mul_pow, hrs]; field_simp
  refine ⟨(volume.real P) ^ k, hsize ▸ realizes_repeat hsmall hk, ?_⟩
  have hcmp := volumeComparison hs hk ha (mul_pos hq ht0) hr hrs hgap
  rw [show r * (q * t) = (q * r) * t by ring] at hcmp
  exact hcmp.trans_le (pow_le_pow_left₀ ENNReal.toReal_nonneg hvolP k)

/-- The normals for a fixed block are independent of the number of factors. Keeping the
whole product in a ball of radius `q` reserves room for additional coordinates. -/
private lemma blockFamily {a q : ℝ} (ha : 0 < a) (haq : a < q) :
    ∃ d f : ℕ, 0 < d ∧ ∀ k : ℕ, 0 < k → ∃ V : ℝ,
      realizes (k * d) (k * f) (q ^ 2) V ∧ a ^ (k * d) * ballVol (k * d) 1 < V := by
  have hq := ha.trans haq
  let t : ℝ := (a / q + 1) / 2
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by dsimp [t]; have h := (div_lt_one hq).2 haq; linarith
  have hat : a < q * t := by dsimp [t]; field_simp; linarith
  obtain ⟨s, hs, hgap⟩ := chooseBlock ha hat
  obtain ⟨f, u, happrox⟩ := finiteApproximation (n := 2 * s) ht0 ht1
  exact ⟨2*s, f, by positivity, fun _ hk =>
    repeatApproximation ha hq ht0 hs hgap u happrox hk⟩

/-- Some inscribed polytope presented by at most `F` closed halfspaces has volume radius
strictly greater than `c` in dimension `n`. -/
def AdmitsRadius (n F : ℕ) (c : ℝ) : Prop :=
  ∃ m : ℕ, m ≤ F ∧ ∃ (u : Fin m → Space n) (b : Fin m → ℝ),
    region u b ⊆ closedBall 0 1 ∧ c < volumeRadius (region u b)

private lemma AdmitsRadius.mono {n F G : ℕ} {c a : ℝ} (h : AdmitsRadius n F a)
    (hFG : F ≤ G) (hca : c ≤ a) : AdmitsRadius n G c := by
  obtain ⟨m, hm, u, b, hu, hv⟩ := h
  exact ⟨m, hm.trans hFG, u, b, hu, hca.trans_lt hv⟩

private lemma admitsOfVolume {n m : ℕ} (hn : 0 < n) {c V s : ℝ}
    (hP : realizes n m s V) (hs : s ≤ 1) (hV : c ^ n * ballVol n 1 < V) :
    AdmitsRadius n m c := by
  obtain ⟨u, b, hsize, hv⟩ := hP
  refine ⟨m, le_rfl, u, b, ?_, ?_⟩
  · intro x hx
    rw [mem_closedBall, dist_zero_right]
    nlinarith [(hsize _ hx).trans hs]
  · have hB := ballVol_pos n zero_lt_one
    have hratio : 0 ≤ volume.real (region u b) / ballVol n 1 := by positivity
    have hpow : c ^ n < volume.real (region u b) / ballVol n 1 := (lt_div_iff₀ hB).2 (hv ▸ hV)
    change c < (volume.real (region u b) / ballVol n 1) ^ (1 / (n:ℝ))
    rw [one_div]
    apply lt_of_pow_lt_pow_left₀ n (Real.rpow_nonneg hratio _)
    rwa [Real.rpow_inv_natCast_pow hratio hn.ne']

/-- In a fixed number of extra coordinates, any positive-volume block of sufficiently
small radius costs a fixed factor in volume. A strict margin from the repeated blocks
absorbs that factor as the number of blocks tends to infinity. -/
private lemma padResidue {c a q : ℝ} (hc : 0 < c) (hca : c < a) (haq : a < q) (hq1 : q < 1)
    {d f : ℕ} (hd : 0 < d)
    (hblocks : ∀ k : ℕ, 0 < k → ∃ V : ℝ, realizes (k * d) (k * f) (q ^ 2) V ∧
      a ^ (k * d) * ballVol (k * d) 1 < V) (j : ℕ) :
    ∃ F M : ℕ, ∀ k ≥ M, AdmitsRadius (k * d + j) (k * f + F) c := by
  have ha := hc.trans hca
  have hq := ha.trans haq
  let p := 1-q
  have hp : 0 < p := sub_pos.mpr hq1
  obtain ⟨g, u, hu⟩ := finiteApproximation (n := j) (t := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hinner, houter⟩ := hu p hp
  let P := region u (fun _ => p * (1 / 2))
  let W := volume.real P
  have hw : 0 < W := (ballVol_pos j (mul_pos hp (by norm_num : (0:ℝ) < 1 / 2))).trans_le
    (measureReal_mono hinner ((measure_mono houter).trans_lt measure_closedBall_lt_top).ne)
  have hP : realizes j g (p ^ 2) W := by
    refine ⟨u, fun _ => p * (1 / 2), ?_, rfl⟩
    intro x hx
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [mem_closedBall] using houter hx) 2
  have hsq : q ^ 2 + p ^ 2 ≤ 1 := by dsimp [p]; nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq1.le)]
  have hr : 0 ≤ (c / a) ^ d := by positivity
  have hr₁ : (c / a) ^ d < 1 := pow_lt_one₀ (by positivity) ((div_lt_one ha).2 hca) hd.ne'
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr₁).mul_const (c ^ j * ballVol j 1)
  have hev : ∀ᶠ k : ℕ in atTop, ((c / a) ^ d) ^ k * (c ^ j * ballVol j 1) < W :=
    hlim.eventually_lt_const (by simpa using hw)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  refine ⟨g, M + 1, ?_⟩
  intro k hk
  have hk' : 0 < k := by omega
  have h := hM k (by omega)
  rw [← pow_mul, Nat.mul_comm d k, div_pow, div_mul_eq_mul_div,
    div_lt_iff₀ (by positivity : 0 < a ^ (k * d))] at h
  obtain ⟨V, hV, hmain⟩ := hblocks k hk'
  refine admitsOfVolume (by positivity) (realizes_product hV hP) hsq ?_
  calc c ^ (k * d + j) * ballVol (k * d + j) 1
      ≤ c ^ (k * d + j) * (ballVol (k * d) 1 * ballVol j 1) := by
        gcongr; exact ballVol_add_le _ _
    _ = (c ^ (k * d) * (c ^ j * ballVol j 1)) * ballVol (k * d) 1 := by rw [pow_add]; ring
    _ < (W * a ^ (k * d)) * ballVol (k * d) 1 := mul_lt_mul_of_pos_right h (ballVol_pos _ zero_lt_one)
    _ = (a ^ (k * d) * ballVol (k * d) 1) * W := by ring
    _ < V * W := mul_lt_mul_of_pos_right hmain hw

private lemma linearBoundPositive {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∃ L N : ℕ, ∀ n ≥ N, AdmitsRadius n (L * n) c := by
  classical
  let a := (c + 1) / 2
  let q := (a + 1) / 2
  have hca : c < a := by dsimp [a]; linarith
  have haq : a < q := by dsimp [a, q]; linarith
  have hq : q < 1 := by dsimp [a, q]; linarith
  obtain ⟨d, f, hd, hblocks⟩ := blockFamily (hc.trans hca) haq
  choose F M hM using fun j : Fin d => padResidue hc hca haq hq hd hblocks j.val
  let A := ∑ j : Fin d, M j
  let B := ∑ j : Fin d, F j
  have hA (j : Fin d) : M j ≤ A := Finset.single_le_sum (f := M) (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
  have hB (j : Fin d) : F j ≤ B := Finset.single_le_sum (f := F) (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
  refine ⟨f + B, (A + 1) * d, ?_⟩
  intro n hn
  have hdiv : A + 1 ≤ n / d := (Nat.le_div_iff_mul_le hd).2 hn
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.mul_pos (by omega) hd) hn
  let j : Fin d := ⟨n%d, Nat.mod_lt _ hd⟩
  have hwork := hM j (n / d) ((hA j).trans (by omega))
  have he : n / d * d + j.val = n := by simpa [j, Nat.mul_comm d] using Nat.div_add_mod n d
  rw [he] at hwork
  apply hwork.mono ?_ le_rfl
  calc (n / d) * f + F j ≤ n * f + B * n := Nat.add_le_add
        (Nat.mul_le_mul_right f (Nat.div_le_self n d))
        ((hB j).trans (by simpa using Nat.mul_le_mul_left B hnpos))
    _ = (f + B) * n := by ring

/-- For every fixed finite block size, a numerical facet and volume-radius bound
valid at all positive replication counts. -/
theorem explicitProducts (s k : ℕ) (hs₂ : 2 ≤ s) (hk : 0 < k) (c : ℝ) (hc : 0 < c)
    (hgap : (c / (1 - 1/(s:ℝ)))^(2*s) * (2 * exp 1 * s) < 1) :
    AdmitsRadius (k*(2*s)) (k * (2*(2*s)^2+1)^(2*s)) c := by
  let t : ℝ := 1-1/(s:ℝ)
  have hs : 0 < s := by omega
  have hsR : (1:ℝ) < s := by exact_mod_cast (by omega : 1 < s)
  have ht : 0 < t := sub_pos.mpr ((div_lt_one (by positivity)).mpr hsR)
  obtain ⟨f, hf, u, hpre⟩ := PolytopeGrid.explicitBlock (2*s) (by omega)
  have hratio : 1-2/((2*s:ℕ):ℝ) = t := by dsimp [t]; push_cast; field_simp
  simp only [hratio] at hpre
  obtain ⟨V, hP, hV⟩ := repeatApproximation hc (q := 1) zero_lt_one ht hs
    (by simpa only [one_mul] using hgap) u hpre hk
  exact (admitsOfVolume (by positivity) hP (by norm_num) hV).mono
    (Nat.mul_le_mul_left k hf) le_rfl

/-- A closed-form lower bound with no auxiliary radius parameter. -/
theorem explicitVolumeRadius (s k : ℕ) (hs : 2 ≤ s) (hk : 0 < k) :
    AdmitsRadius (k*(2*s)) (k * (2*(2*s)^2+1)^(2*s))
      ((1-1/(s:ℝ)) / (4*exp 1*s)^((2*s : ℕ):ℝ)⁻¹) := by
  let t : ℝ := 1-1/(s:ℝ)
  let D : ℝ := (4*exp 1*s)^((2*s : ℕ):ℝ)⁻¹
  have hsR : (1:ℝ) < s := by exact_mod_cast (by omega : 1 < s)
  have ht : 0 < t := sub_pos.mpr ((div_lt_one (by positivity)).mpr hsR)
  have hD : 0 < D := by dsimp [D]; positivity
  have hp : D^(2*s) = 4*exp 1*s := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  apply explicitProducts s k hs hk (t/D) (div_pos ht hD)
  change ((t/D)/t)^(2*s) * (2*exp 1*s) < 1
  rw [show (t/D)/t = 1/D by field_simp, div_pow, one_pow, hp]
  have hse : 0 < exp 1 * s := by positivity
  field_simp
  linarith

/-- For every target radius below one, a fixed linear number of facets suffices in every
sufficiently large dimension. The linear coefficient may depend on the target radius. -/
theorem linearFacetBudget {c : ℝ} (hc : c < 1) :
    ∃ L N : ℕ, ∀ n ≥ N, AdmitsRadius n (L * n) c := by
  have hpos : 0 < max c (1 / 2 : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨L, N, h⟩ := linearBoundPositive hpos (max_lt hc (by norm_num))
  exact ⟨L, N, fun n hn => (h n hn).mono le_rfl (le_max_left _ _)⟩

/-- In particular, if the available facet count eventually exceeds every fixed linear
function, then every fixed volume radius below one is achievable in all large dimensions. -/
theorem superlinearFacetBudget (budget : ℕ → ℕ)
    (hbudget : ∀ L : ℕ, ∀ᶠ n in atTop, L * n ≤ budget n) {c : ℝ} (hc : c < 1) :
    ∀ᶠ n in atTop, AdmitsRadius n (budget n) c := by
  obtain ⟨L, N, h⟩ := linearFacetBudget hc
  filter_upwards [hbudget L, eventually_ge_atTop N] with n hL hn
  exact (h n hn).mono hL le_rfl

end PolytopeVolume

open PolytopeVolume OMA.S_mo_484890

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484890.main) := by
  intro h
  obtain ⟨c, _, hc, N, hN⟩ := h 2
  obtain ⟨L, M, hM⟩ := linearFacetBudget hc
  let n := max 1 (max L (max N M))
  have hn : 0 < n := by dsimp [n]; omega
  have hL : L ≤ n := by dsimp [n]; omega
  obtain ⟨m, hm, u, b, hsub, hlarge⟩ := hM n (by dsimp [n]; omega)
  have hquad : m ≤ n ^ 2 := hm.trans (by simpa [sq] using Nat.mul_le_mul_right n hL)
  exact (not_lt_of_ge (hN n hn (by dsimp [n]; omega) m hquad u b hsub)) hlarge
