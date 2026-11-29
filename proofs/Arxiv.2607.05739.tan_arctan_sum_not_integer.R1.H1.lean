import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.List.Defs

/-!
Finite arctangent nonintegrality through 2^200, with a512-term anchor.
The two large correction identities are proved over integer polynomials and
transferred by evaluation, with every identity checked by the Lean kernel.
All new code and exact witnesses independently written by MattGaiser/d5.
Methods credit @mattdorman PR7215/9451/12274, @AlfredMelson PR29104,
@HudZah PR327, and @rodolfoquint note107626. The actual file calls the
merged public signed-residue lemma; the research model proves its own input.
The unrestricted conjecture remains open; see the PR body for full citations.
-/

/- The coordinate and complementary-angle method is prior art: @HudZah PR327,
@mattdorman PR9451, and @AlfredMelson PR29104. This generic implementation uses
only the two integer-coordinate recurrences and Mathlib trigonometry. -/
noncomputable section
namespace D5ArctanPhase

def theta (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, Real.arctan (k:ℝ)
def sigma (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, Real.arctan (1/(k:ℝ))

def d5serial_theta_step : PLift (∀ (n : ℕ),
  theta (n+1)= theta n+Real.arctan ((n:ℝ)+1)) := ⟨by
  intro n
  unfold theta
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
  simp only [Nat.cast_succ]
⟩

structure d5cert_theta_step : Prop where
  down :
    ∀ (n : ℕ),
      theta (n+1)= theta n+Real.arctan ((n:ℝ)+1)

theorem d5checked_theta_step : d5cert_theta_step := ⟨d5serial_theta_step.down⟩

lemma theta_step (n : ℕ) : theta (n+1)= theta n+Real.arctan ((n:ℝ)+1) := by
  exact @d5cert_theta_step.down d5checked_theta_step n

def d5serial_sigma_step : PLift (∀ (n : ℕ),
  sigma (n+1)= sigma n+Real.arctan (1/((n:ℝ)+1))) := ⟨by
  intro n
  unfold sigma
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
  simp only [Nat.cast_succ]
⟩

structure d5cert_sigma_step : Prop where
  down :
    ∀ (n : ℕ),
      sigma (n+1)= sigma n+Real.arctan (1/((n:ℝ)+1))

theorem d5checked_sigma_step : d5cert_sigma_step := ⟨d5serial_sigma_step.down⟩

lemma sigma_step (n : ℕ) : sigma (n+1)= sigma n+Real.arctan (1/((n:ℝ)+1)) := by
  exact @d5cert_sigma_step.down d5checked_sigma_step n

def d5serial_sigma_monotone : PLift (Monotone sigma) := ⟨by
  apply monotone_nat_of_le_succ
  intro n
  rw [sigma_step]
  apply le_add_of_nonneg_right
  exact Real.arctan_nonneg.mpr (by positivity)
⟩

structure d5cert_sigma_monotone : Prop where
  down :
    Monotone sigma

theorem d5checked_sigma_monotone : d5cert_sigma_monotone := ⟨d5serial_sigma_monotone.down⟩

theorem sigma_monotone : Monotone sigma := by
  exact @d5cert_sigma_monotone.down d5checked_sigma_monotone

def d5serial_complementary : PLift (∀ (n : ℕ),
  theta n+sigma n=(n:ℝ)*(Real.pi/2)) := ⟨by
  intro n
  unfold theta sigma
  rw [←Finset.sum_add_distrib]
  calc
    _ = ∑ _k ∈ Finset.Icc 1 n, Real.pi/2 := by
      apply Finset.sum_congr rfl
      intro k hk
      have hp : 0<(k:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      rw [one_div,Real.arctan_inv_of_pos hp]
      ring
    _ = _ := by simp [Nat.card_Icc,nsmul_eq_mul]
⟩

structure d5cert_complementary : Prop where
  down :
    ∀ (n : ℕ),
      theta n+sigma n=(n:ℝ)*(Real.pi/2)

theorem d5checked_complementary : d5cert_complementary := ⟨d5serial_complementary.down⟩

theorem complementary (n : ℕ) : theta n+sigma n=(n:ℝ)*(Real.pi/2) := by
  exact @d5cert_complementary.down d5checked_complementary n

def d5serial_scaled_coordinates : PLift (∀ (a b : ℕ → ℤ) (_ha0 : a 0=1) (_hb0 : b 0=0)
    (_ha : ∀ n, a (n+1)= a n-((n:ℤ)+1)*b n)
    (_hb : ∀ n, b (n+1)=((n:ℤ)+1)*a n+b n) (n : ℕ),
  ∃ c : ℝ, 0< c ∧ Real.cos (theta n)= c*(a n:ℝ) ∧
      Real.sin (theta n)= c*(b n:ℝ)) := ⟨by
  intro a b ha0 hb0 ha hb n
  induction n with
  | zero => exact ⟨1,by norm_num,by norm_num [theta,ha0],by norm_num [theta,hb0]⟩
  | succ n ih =>
    obtain ⟨c,hc,hcos,hsin⟩ := ih
    let t : ℝ := (n:ℝ)+1
    have ht := Real.cos_arctan_pos t
    have hst : Real.sin (Real.arctan t)= t*Real.cos (Real.arctan t) := by
      apply (div_eq_iff ht.ne').mp
      rw [←Real.tan_eq_sin_div_cos,Real.tan_arctan]
    have ha' : (a (n+1):ℝ)=(a n:ℝ)-t*(b n:ℝ) := by
      dsimp [t]
      exact_mod_cast ha n
    have hb' : (b (n+1):ℝ)= t*(a n:ℝ)+(b n:ℝ) := by
      dsimp [t]
      exact_mod_cast hb n
    refine ⟨c*Real.cos (Real.arctan t),mul_pos hc ht,?_,?_⟩
    · rw [theta_step,Real.cos_add,hcos,hsin,ha']
      change c*(a n:ℝ)*Real.cos (Real.arctan t)-
        c*(b n:ℝ)*Real.sin (Real.arctan t)= _
      rw [hst]
      ring
    · rw [theta_step,Real.sin_add,hcos,hsin,hb']
      change c*(b n:ℝ)*Real.cos (Real.arctan t)+
        c*(a n:ℝ)*Real.sin (Real.arctan t)= _
      rw [hst]
      ring
⟩

structure d5cert_scaled_coordinates : Prop where
  down :
    ∀ (a b : ℕ → ℤ) (_ha0 : a 0=1) (_hb0 : b 0=0)
        (_ha : ∀ n, a (n+1)= a n-((n:ℤ)+1)*b n)
        (_hb : ∀ n, b (n+1)=((n:ℤ)+1)*a n+b n) (n : ℕ),
      ∃ c : ℝ, 0< c ∧ Real.cos (theta n)= c*(a n:ℝ) ∧
          Real.sin (theta n)= c*(b n:ℝ)

theorem d5checked_scaled_coordinates : d5cert_scaled_coordinates := ⟨d5serial_scaled_coordinates.down⟩

theorem scaled_coordinates (a b : ℕ → ℤ) (ha0 : a 0=1) (hb0 : b 0=0)
    (ha : ∀ n, a (n+1)= a n-((n:ℤ)+1)*b n)
    (hb : ∀ n, b (n+1)=((n:ℤ)+1)*a n+b n) (n : ℕ) : ∃ c : ℝ, 0< c ∧ Real.cos (theta n)= c*(a n:ℝ) ∧
      Real.sin (theta n)= c*(b n:ℝ) := by
  exact @d5cert_scaled_coordinates.down d5checked_scaled_coordinates a b ha0 hb0 ha hb n

def d5serial_arctan_upper : PLift (∀ {t : ℝ} (_ht : 0 ≤ t),
  Real.arctan t ≤ t) := ⟨by
  intro t ht
  simpa only [Real.tan_arctan] using
    Real.le_tan (Real.arctan_nonneg.mpr ht) (Real.arctan_lt_pi_div_two t)
⟩

structure d5cert_arctan_upper : Prop where
  down :
    ∀ {t : ℝ} (_ht : 0 ≤ t),
      Real.arctan t ≤ t

theorem d5checked_arctan_upper : d5cert_arctan_upper := ⟨d5serial_arctan_upper.down⟩

lemma arctan_upper {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  exact @d5cert_arctan_upper.down d5checked_arctan_upper t ht

def d5serial_arctan_abs : PLift (∀ (t : ℝ),
  |Real.arctan t| ≤ |t|) := ⟨by
  intro t
  rcases le_or_gt 0 t with ht | ht
  · simpa only [abs_of_nonneg ht,abs_of_nonneg (Real.arctan_nonneg.mpr ht)] using
      arctan_upper ht
  · simpa [abs_of_nonpos ht.le,abs_of_nonpos (Real.arctan_le_zero.mpr ht.le)] using
      arctan_upper (neg_nonneg.mpr ht.le)
⟩

structure d5cert_arctan_abs : Prop where
  down :
    ∀ (t : ℝ),
      |Real.arctan t| ≤ |t|

theorem d5checked_arctan_abs : d5cert_arctan_abs := ⟨d5serial_arctan_abs.down⟩

lemma arctan_abs (t : ℝ) : |Real.arctan t| ≤ |t| := by
  exact @d5cert_arctan_abs.down d5checked_arctan_abs t

def d5serial_integer_near_grid : PLift (∀ (a b : ℕ → ℤ) (_ha0 : a 0=1) (_hb0 : b 0=0)
    (_ha : ∀ n, a (n+1)= a n-((n:ℤ)+1)*b n)
    (_hb : ∀ n, b (n+1)=((n:ℤ)+1)*a n+b n)
    (n : ℕ) (m : ℤ) (_hm : b n= a n*m) (_hm0 : m≠0),
  ∃ j : ℤ, |sigma n-(j:ℝ)*(Real.pi/2)| ≤ 1/|(m:ℝ)|) := ⟨by
  intro a b ha0 hb0 ha hb n m hm hm0
  obtain ⟨c,_hc,hcos,hsin⟩ := scaled_coordinates a b ha0 hb0 ha hb n
  let eps := Real.arctan (1/(m:ℝ))
  have heps : Real.sin eps=(1/(m:ℝ))*Real.cos eps := by
    apply (div_eq_iff (Real.cos_arctan_pos _).ne').mp
    exact (Real.tan_eq_sin_div_cos _).symm.trans (Real.tan_arctan _)
  have hmR : (m:ℝ)≠0 := Int.cast_ne_zero.mpr hm0
  have hzero : Real.cos (theta n+eps)=0 := by
    rw [Real.cos_add,heps,hcos,hsin,hm,Int.cast_mul]
    field_simp [hmR] <;> ring
  obtain ⟨r,hr⟩ := Real.cos_eq_zero_iff.mp hzero
  let j : ℤ := (n:ℤ)-(2*r+1)
  have hs := complementary n
  have he : sigma n-(j:ℝ)*(Real.pi/2)= eps := by
    dsimp only [j]
    push_cast
    linarith only [hs,hr]
  refine ⟨j,?_⟩
  rw [he]
  simpa only [eps,abs_div,abs_one] using arctan_abs (1/(m:ℝ))
⟩

structure d5cert_integer_near_grid : Prop where
  down :
    ∀ (a b : ℕ → ℤ) (_ha0 : a 0=1) (_hb0 : b 0=0)
        (_ha : ∀ n, a (n+1)= a n-((n:ℤ)+1)*b n)
        (_hb : ∀ n, b (n+1)=((n:ℤ)+1)*a n+b n)
        (n : ℕ) (m : ℤ) (_hm : b n= a n*m) (_hm0 : m≠0),
      ∃ j : ℤ, |sigma n-(j:ℝ)*(Real.pi/2)| ≤ 1/|(m:ℝ)|

theorem d5checked_integer_near_grid : d5cert_integer_near_grid := ⟨d5serial_integer_near_grid.down⟩

theorem integer_near_grid (a b : ℕ → ℤ) (ha0 : a 0=1) (hb0 : b 0=0)
    (ha : ∀ n, a (n+1)= a n-((n:ℤ)+1)*b n)
    (hb : ∀ n, b (n+1)=((n:ℤ)+1)*a n+b n)
    (n : ℕ) (m : ℤ) (hm : b n= a n*m) (hm0 : m≠0) : ∃ j : ℤ, |sigma n-(j:ℝ)*(Real.pi/2)| ≤ 1/|(m:ℝ)| := by
  exact @d5cert_integer_near_grid.down d5checked_integer_near_grid a b ha0 hb0 ha hb n m hm hm0

end D5ArctanPhase


noncomputable section
namespace D5ArctanPhase
open Filter Finset
open scoped Topology

def d5serial_quotient_real_bounds : PLift (∀ (S d : ℕ) (_hd : 0< d),
  ((S/d:ℕ):ℝ) ≤ (S:ℝ)/(d:ℝ) ∧ (S:ℝ)/(d:ℝ)<((S/d:ℕ):ℝ)+1) := ⟨by
  intro S d hd
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hdR).mpr
    exact_mod_cast Nat.div_mul_le_self S d
  · apply (div_lt_iff₀ hdR).mpr
    have h : S<(S/d+1)*d := by
      have hm := Nat.mod_lt S hd
      have he := Nat.div_add_mod S d
      nlinarith only [hm,he]
    exact_mod_cast h
⟩

structure d5cert_quotient_real_bounds : Prop where
  down :
    ∀ (S d : ℕ) (_hd : 0< d),
      ((S/d:ℕ):ℝ) ≤ (S:ℝ)/(d:ℝ) ∧ (S:ℝ)/(d:ℝ)<((S/d:ℕ):ℝ)+1

theorem d5checked_quotient_real_bounds : d5cert_quotient_real_bounds := ⟨d5serial_quotient_real_bounds.down⟩

lemma quotient_real_bounds (S d : ℕ) (hd : 0< d) : ((S/d:ℕ):ℝ) ≤ (S:ℝ)/(d:ℝ) ∧ (S:ℝ)/(d:ℝ)<((S/d:ℕ):ℝ)+1 := by
  exact @d5cert_quotient_real_bounds.down d5checked_quotient_real_bounds S d hd

def atanTerm (x : ℝ) (j : ℕ) : ℝ :=
  (-1:ℝ)^j*(x^(2*j+1)/((2*j+1:ℕ):ℝ))

def atanPartial (x : ℝ) (N : ℕ) : ℝ := ∑ j ∈ range N, atanTerm x j

def inverseApproxTerm (S k j : ℕ) : ℤ :=
  (-1:ℤ)^j*((S/(k^(2*j+1)*(2*j+1)):ℕ):ℤ)

def inverseApprox (S k N : ℕ) : ℤ := ∑ j ∈ range N, inverseApproxTerm S k j

def d5serial_inverseApproxTerm_error : PLift (∀ (S k j : ℕ) (_hk : 1 ≤ k),
  |(S:ℝ)*atanTerm (1/(k:ℝ)) j-(inverseApproxTerm S k j:ℝ)| ≤ 1) := ⟨by
  intro S k j hk
  let d : ℕ := k^(2*j+1)*(2*j+1)
  have hk0 : 0< k := by omega
  have hd : 0< d := by dsimp [d]; positivity
  have hkR : (k:ℝ)≠0 := by exact_mod_cast hk0.ne'
  have hjR : ((2*j+1:ℕ):ℝ)≠0 := by positivity
  have h := quotient_real_bounds S d hd
  have hnonneg : 0 ≤ (S:ℝ)/(d:ℝ)-((S/d:ℕ):ℝ) := sub_nonneg.mpr h.1
  have habs : |(S:ℝ)/(d:ℝ)-((S/d:ℕ):ℝ)| ≤ 1 := by
    rw [abs_of_nonneg hnonneg]
    linarith only [h.2]
  have he : (S:ℝ)*atanTerm (1/(k:ℝ)) j-(inverseApproxTerm S k j:ℝ)=
      (-1:ℝ)^j*((S:ℝ)/(d:ℝ)-((S/d:ℕ):ℝ)) := by
    simp only [atanTerm,inverseApproxTerm,Int.cast_mul,Int.cast_pow,
      Int.cast_neg,Int.cast_one,Int.cast_natCast]
    dsimp only [d]
    simp only [div_pow,one_pow]
    push_cast
    field_simp [hkR,hjR] <;> ring
  rw [he,abs_mul]
  simpa using habs
⟩

structure d5cert_inverseApproxTerm_error : Prop where
  down :
    ∀ (S k j : ℕ) (_hk : 1 ≤ k),
      |(S:ℝ)*atanTerm (1/(k:ℝ)) j-(inverseApproxTerm S k j:ℝ)| ≤ 1

theorem d5checked_inverseApproxTerm_error : d5cert_inverseApproxTerm_error := ⟨d5serial_inverseApproxTerm_error.down⟩

lemma inverseApproxTerm_error (S k j : ℕ) (hk : 1 ≤ k) : |(S:ℝ)*atanTerm (1/(k:ℝ)) j-(inverseApproxTerm S k j:ℝ)| ≤ 1 := by
  exact @d5cert_inverseApproxTerm_error.down d5checked_inverseApproxTerm_error S k j hk

def d5serial_inverseApprox_partial_error : PLift (∀ (S k N : ℕ) (_hk : 1 ≤ k),
  |(S:ℝ)*atanPartial (1/(k:ℝ)) N-(inverseApprox S k N:ℝ)| ≤ (N:ℝ)) := ⟨by
  intro S k N hk
  have he : (S:ℝ)*atanPartial (1/(k:ℝ)) N-(inverseApprox S k N:ℝ)=
      ∑ j ∈ range N, ((S:ℝ)*atanTerm (1/(k:ℝ)) j-(inverseApproxTerm S k j:ℝ)) := by
    simp only [atanPartial,inverseApprox,Int.cast_sum,mul_sum,sum_sub_distrib]
  rw [he]
  calc
    _  ≤  ∑ j ∈ range N, |(S:ℝ)*atanTerm (1/(k:ℝ)) j-(inverseApproxTerm S k j:ℝ)| :=
      abs_sum_le_sum_abs _ _
    _  ≤  ∑ _j ∈ range N, (1:ℝ) :=
      sum_le_sum fun j _ => inverseApproxTerm_error S k j hk
    _ = _ := by simp
⟩

structure d5cert_inverseApprox_partial_error : Prop where
  down :
    ∀ (S k N : ℕ) (_hk : 1 ≤ k),
      |(S:ℝ)*atanPartial (1/(k:ℝ)) N-(inverseApprox S k N:ℝ)| ≤ (N:ℝ)

theorem d5checked_inverseApprox_partial_error : d5cert_inverseApprox_partial_error := ⟨d5serial_inverseApprox_partial_error.down⟩

theorem inverseApprox_partial_error (S k N : ℕ) (hk : 1 ≤ k) : |(S:ℝ)*atanPartial (1/(k:ℝ)) N-(inverseApprox S k N:ℝ)| ≤ (N:ℝ) := by
  exact @d5cert_inverseApprox_partial_error.down d5checked_inverseApprox_partial_error S k N hk

def d5serial_atan_even_remainder : PLift (∀ {x : ℝ} (_h0 : 0 ≤ x) (_h1 : x<1) (n : ℕ),
  0 ≤ Real.arctan x-atanPartial x (2*n) ∧
      Real.arctan x-atanPartial x (2*n) ≤ x^(4*n+1)) := ⟨by
  intro x h0 h1 n
  let f (j : ℕ) : ℝ := x^(2*j+1)/((2*j+1:ℕ):ℝ)
  have ha : Antitone f := by
    intro i j hij
    dsimp only [f]
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · exact pow_le_pow_of_le_one h0 h1.le (by omega)
    · exact_mod_cast (by omega : 2*i+1 ≤ 2*j+1)
  have hc : Tendsto (fun N => ∑ j ∈ range N, (-1:ℝ)^j*f j)
      atTop (𝓝 (Real.arctan x)) := by
    simpa only [f,←mul_div_assoc] using
      (Real.hasSum_arctan (by simpa only [Real.norm_eq_abs,abs_of_nonneg h0] using h1)).tendsto_sum_nat
  have hlo : atanPartial x (2*n) ≤ Real.arctan x := by
    simpa only [atanPartial,atanTerm,f] using ha.alternating_series_le_tendsto hc n
  have hhi := ha.tendsto_le_alternating_series hc n
  rw [sum_range_succ] at hhi
  have hsign : (-1:ℝ)^(2*n)=1 := by rw [pow_mul]; norm_num
  have hhi' : Real.arctan x ≤ atanPartial x (2*n)+f (2*n) := by
    simpa only [atanPartial,atanTerm,f,hsign,one_mul] using hhi
  have hf : f (2*n) ≤ x^(4*n+1) := by
    have he : 2*(2*n)+1=4*n+1 := by omega
    have hd : (1:ℝ) ≤ ((4*n+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 4*n+1)
    dsimp only [f]
    rw [he]
    apply (div_le_iff₀ (by positivity : 0<((4*n+1:ℕ):ℝ))).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (pow_nonneg h0 (4*n+1))
  exact ⟨sub_nonneg.mpr hlo,by linarith only [hhi',hf]⟩
⟩

structure d5cert_atan_even_remainder : Prop where
  down :
    ∀ {x : ℝ} (_h0 : 0 ≤ x) (_h1 : x<1) (n : ℕ),
      0 ≤ Real.arctan x-atanPartial x (2*n) ∧
          Real.arctan x-atanPartial x (2*n) ≤ x^(4*n+1)

theorem d5checked_atan_even_remainder : d5cert_atan_even_remainder := ⟨d5serial_atan_even_remainder.down⟩

theorem atan_even_remainder {x : ℝ} (h0 : 0 ≤ x) (h1 : x<1) (n : ℕ) : 0 ≤ Real.arctan x-atanPartial x (2*n) ∧
      Real.arctan x-atanPartial x (2*n) ≤ x^(4*n+1) := by
  exact @d5cert_atan_even_remainder.down d5checked_atan_even_remainder x h0 h1 n

end D5ArctanPhase


/- Exact integer certificates after clearing fixed denominators and doubling
the midpoint variable. These identities are unproved until Lean accepts them.
The scripts only supply integer witnesses, with no trusted numeric oracle. -/
noncomputable section
namespace D5ArctanInteger12
open Polynomial

def denominator : ℤ := 203233154826240

def numeratorZ : Polynomial ℤ :=
  C (23835436467312103769348505600 : ℤ) * X^3 +
  C (-153738565214163069312297861120 : ℤ) * X^5 +
  C (483816797007029792046757969920 : ℤ) * X^7 +
  C (-994948578572805195868479160320 : ℤ) * X^9 +
  C (1514930378376418327342790737920 : ℤ) * X^11 +
  C (-1841897077250783078129986437120 : ℤ) * X^13 +
  C (1893191859740479248614880706560 : ℤ) * X^15 +
  C (-1730038069643973971107444162560 : ℤ) * X^17 +
  C (1473793766434669245048721244160 : ℤ) * X^19 +
  C (-1220759315810797245218905128960 : ℤ) * X^21 +
  C (1014122242203035817691431567360 : ℤ) * X^23 +
  C (-858620221826820043127635574784 : ℤ) * X^25 +
  C (-3474932024870844491484877240869584896 : ℤ) * X^27 +
  C (-22066656127327135696656951878671663104 : ℤ) * X^29 +
  C (-47059889949963631378855862738066866176 : ℤ) * X^31 +
  C (-44995333072775163550809733357092470784 : ℤ) * X^33 +
  C (-21506263673432137793509550801117249536 : ℤ) * X^35 +
  C (-5363907062077695818949316807747436544 : ℤ) * X^37 +
  C (-699852435038853447235288001398439936 : ℤ) * X^39 +
  C (-46130023059588874410366557543727104 : ℤ) * X^41 +
  C (-1410764589944977441857408992280576 : ℤ) * X^43 +
  C (-16733406251153795008913599365120 : ℤ) * X^45 +
  C (-49437604370419185733211258880 : ℤ) * X^47

def errorZ : Polynomial ℤ :=
  C (375292738989384056237470155033437798400 : ℤ) * X^0 +
  C (3007998361715912946491970369947676180480 : ℤ) * X^2 +
  C (8887398503509031115653803409553626234880 : ℤ) * X^4 +
  C (12994094914970060896144409284172662702080 : ℤ) * X^6 +
  C (10425209005127879045515897398704451092480 : ℤ) * X^8 +
  C (4759246583314237754636549711472969646080 : ℤ) * X^10 +
  C (1241619630491033124514762060272951623680 : ℤ) * X^12 +
  C (182043953246038003977868415352470241280 : ℤ) * X^14 +
  C (14429557368009917433520791774277140480 : ℤ) * X^16 +
  C (575627506962590679552882024466350080 : ℤ) * X^18 +
  C (10125330563307674990224135925268480 : ℤ) * X^20 +
  C (59543925979470513578403409428480 : ℤ) * X^22 +
  C (49437604370420201898985390080 : ℤ) * X^24

def inverseScaledZ : Polynomial ℤ :=
  C (190683491738496830154788044800 : ℤ) * X^45 +
  C (-4919634086853218217993531555840 : ℤ) * X^43 +
  C (61928550016899813381985020149760 : ℤ) * X^41 +
  C (-509413672229276260284661330083840 : ℤ) * X^39 +
  C (3102577414914904734398035431260160 : ℤ) * X^37 +
  C (-15088820856838414976040848892887040 : ℤ) * X^35 +
  C (62036110859976024018612410992558080 : ℤ) * X^33 +
  C (-226759549864374956340994921275064320 : ℤ) * X^31 +
  C (772692386216499869148103963658158080 : ℤ) * X^29 +
  C (-2560117840671245064405317329008721920 : ℤ) * X^27 +
  C (8507073953922323884572884377408634880 : ℤ) * X^25 +
  C (-28810513847112948913363315214870642688 : ℤ) * X^23 +
  C (-466397481332604241088415569628424429044236288 : ℤ) * X^21 +
  C (-11846945799868507463811973106242569119201230848 : ℤ) * X^19 +
  C (-101060344144226436580792658178931102243564290048 : ℤ) * X^17 +
  C (-386506968040393030823558078174384903330230960128 : ℤ) * X^15 +
  C (-738949593092350847187912974035593496148729397248 : ℤ) * X^13 +
  C (-737209773133028651309544088666187500298088480768 : ℤ) * X^11 +
  C (-384747945026283525787190218642880229189162631168 : ℤ) * X^9 +
  C (-101440993487185958296563531787473920833940881408 : ℤ) * X^7 +
  C (-12409216565593146474977921263905567490135031808 : ℤ) * X^5 +
  C (-588754391854182496907853314153158763442339840 : ℤ) * X^3 +
  C (-6957724269397182792829899176299383635312640 : ℤ) * X^1

def correctionScaledZ : Polynomial ℤ :=
  C (169360962355200 : ℤ) * X^22 +
  C (-321785828474880 : ℤ) * X^20 +
  C (1217785967411200 : ℤ) * X^18 +
  C (-7161146024919040 : ℤ) * X^16 +
  C (60831378387763200 : ℤ) * X^14 +
  C (-722584997734645760 : ℤ) * X^12 +
  C (11693737330815795200 : ℤ) * X^10 +
  C (-250759647250738053120 : ℤ) * X^8 +
  C (6927021107542438707200 : ℤ) * X^6 +
  C (-240192520226717864820736 : ℤ) * X^4 +
  C (10223175653254453474099200 : ℤ) * X^2 +
  C (-524151164016505223884308480 : ℤ) * X^0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def d5serial_derivative_certificate_Z : PLift (C (5*denominator) * X^2 * (4-X^2)^24 -
      (1+X^2) * ((4-X^2)*numeratorZ.derivative + 48*X*numeratorZ) =
        X^26*errorZ) := ⟨by
  norm_num [numeratorZ, errorZ, denominator, Polynomial.derivative_C_mul_X_pow] <;> ring
⟩

structure d5cert_derivative_certificate_Z : Prop where
  down :
    C (5*denominator) * X^2 * (4-X^2)^24 -
          (1+X^2) * ((4-X^2)*numeratorZ.derivative + 48*X*numeratorZ) =
            X^26*errorZ

theorem d5checked_derivative_certificate_Z : d5cert_derivative_certificate_Z := ⟨d5serial_derivative_certificate_Z.down⟩

theorem derivative_certificate_Z : C (5*denominator) * X^2 * (4-X^2)^24 -
      (1+X^2) * ((4-X^2)*numeratorZ.derivative + 48*X*numeratorZ) =
        X^26*errorZ := by
  exact @d5cert_derivative_certificate_Z.down d5checked_derivative_certificate_Z

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def d5serial_midpoint_certificate_Z : PLift (inverseScaledZ = (2 : Polynomial ℤ)^48 *
      (correctionScaledZ.comp (X-1) * (X+1)^24 -
       correctionScaledZ.comp (X+1) * (X-1)^24)) := ⟨by
  norm_num [inverseScaledZ, correctionScaledZ, Polynomial.add_comp,
    Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp,
    Polynomial.X_comp] <;> ring
⟩

structure d5cert_midpoint_certificate_Z : Prop where
  down :
    inverseScaledZ = (2 : Polynomial ℤ)^48 *
          (correctionScaledZ.comp (X-1) * (X+1)^24 -
           correctionScaledZ.comp (X+1) * (X-1)^24)

theorem d5checked_midpoint_certificate_Z : d5cert_midpoint_certificate_Z := ⟨d5serial_midpoint_certificate_Z.down⟩

theorem midpoint_certificate_Z : inverseScaledZ = (2 : Polynomial ℤ)^48 *
      (correctionScaledZ.comp (X-1) * (X+1)^24 -
       correctionScaledZ.comp (X+1) * (X-1)^24) := by
  exact @d5cert_midpoint_certificate_Z.down d5checked_midpoint_certificate_Z

def d5serial_derivative_scale : PLift (∀ {R : Type*} [CommRing R]
    (D a b c e f g h : R),
  (5*D)*a*b-c*(e*(D*f)+48*g*(D*h)) =
      D*(5*a*b-c*(e*f+48*g*h))) := ⟨by
  intro R _ D a b c e f g h
  ring
⟩

structure d5cert_derivative_scale : Prop where
  down :
    ∀ {R : Type*} [CommRing R]
        (D a b c e f g h : R),
      (5*D)*a*b-c*(e*(D*f)+48*g*(D*h)) =
          D*(5*a*b-c*(e*f+48*g*h))

theorem d5checked_derivative_scale : d5cert_derivative_scale := ⟨d5serial_derivative_scale.down⟩

lemma derivative_scale {R : Type*} [CommRing R]
    (D a b c e f g h : R) : (5*D)*a*b-c*(e*(D*f)+48*g*(D*h)) =
      D*(5*a*b-c*(e*f+48*g*h)) := by
  exact @d5cert_derivative_scale.down d5checked_derivative_scale R (by infer_instance) D a b c e f g h

def d5serial_midpoint_scale : PLift (∀ {R : Type*} [CommRing R] (D q a b c d : R),
  q^2*((D*q*a)*(q*b)-(D*q*c)*(q*d)) =
      (D*q^2)*(q^2*(a*b-c*d))) := ⟨by
  intro R _ D q a b c d
  ring
⟩

structure d5cert_midpoint_scale : Prop where
  down :
    ∀ {R : Type*} [CommRing R] (D q a b c d : R),
      q^2*((D*q*a)*(q*b)-(D*q*c)*(q*d)) =
          (D*q^2)*(q^2*(a*b-c*d))

theorem d5checked_midpoint_scale : d5cert_midpoint_scale := ⟨d5serial_midpoint_scale.down⟩

lemma midpoint_scale {R : Type*} [CommRing R] (D q a b c d : R) : q^2*((D*q*a)*(q*b)-(D*q*c)*(q*d)) =
      (D*q^2)*(q^2*(a*b-c*d)) := by
  exact @d5cert_midpoint_scale.down d5checked_midpoint_scale R (by infer_instance) D q a b c d

end D5ArctanInteger12


/- A degree-independent tail estimate from the elementary Bernoulli
inequality already proved in Mathlib. No high-degree polynomial expansion
is needed. The original fixed-degree certificates remain frozen. -/
namespace D5ArctanGeneral

def d5serial_inverse_power_step : PLift (∀ (r : ℕ) {u : ℝ} (_hu : 0 < u),
  (r : ℝ) * (1 / (u + 1)) ^ (r + 1)  ≤ 
      1 / u ^ r - 1 / (u + 1) ^ r) := ⟨by
  intro r u hu
  have hu1 : 0 < u + 1 := by linarith
  have hnonneg : 0  ≤  1 / u := by positivity
  have hb := one_add_mul_le_pow (show (-2 : ℝ)  ≤  1 / u by linarith) r
  have he : 1 + 1 / u = (u + 1) / u := by
    field_simp <;> ring
  rw [he, div_pow] at hb
  simp only [mul_one_div] at hb
  have hs : (r : ℝ) / (u + 1)  ≤  (r : ℝ) / u :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg r) hu (by linarith)
  have hbr : (r : ℝ) / (u + 1)  ≤  (u + 1) ^ r / u ^ r - 1 := by
    linarith only [hb, hs]
  calc
    (r : ℝ) * (1 / (u + 1)) ^ (r + 1) =
        ((r : ℝ) / (u + 1)) * (1 / (u + 1) ^ r) := by
      rw [pow_succ, div_pow, one_pow]
      ring
    _  ≤  ((u + 1) ^ r / u ^ r - 1) * (1 / (u + 1) ^ r) :=
      mul_le_mul_of_nonneg_right hbr (by positivity)
    _ = 1 / u ^ r - 1 / (u + 1) ^ r := by
      field_simp [pow_ne_zero r hu.ne', pow_ne_zero r hu1.ne'] <;> ring
⟩

structure d5cert_inverse_power_step : Prop where
  down :
    ∀ (r : ℕ) {u : ℝ} (_hu : 0 < u),
      (r : ℝ) * (1 / (u + 1)) ^ (r + 1)  ≤ 
          1 / u ^ r - 1 / (u + 1) ^ r

theorem d5checked_inverse_power_step : d5cert_inverse_power_step := ⟨d5serial_inverse_power_step.down⟩

lemma inverse_power_step (r : ℕ) {u : ℝ} (hu : 0 < u) : (r : ℝ) * (1 / (u + 1)) ^ (r + 1)  ≤ 
      1 / u ^ r - 1 / (u + 1) ^ r := by
  exact @d5cert_inverse_power_step.down d5checked_inverse_power_step r u hu

end D5ArctanGeneral


/- Twelfth midpoint correction, independently derived from a triangular
binomial-coefficient recurrence. Exact algebraic data still require these
kernel proofs; the frozen eighth-order finite proofs remain separate. -/
noncomputable section
namespace D5ArctanPhase12
open Polynomial

def numeratorPoly : Polynomial ℝ :=
  C ((351843720888320:ℝ)/3) * X^3 +
  C ((-756463999909888:ℝ)) * X^5 +
  C ((16664198230573056:ℝ)/7) * X^7 +
  C ((-102807635731939328:ℝ)/21) * X^9 +
  C ((573969533832790016:ℝ)/77) * X^11 +
  C ((-697849103752626176:ℝ)/77) * X^13 +
  C ((307407181790052352:ℝ)/33) * X^15 +
  C ((-8512577936031744:ℝ)) * X^17 +
  C ((137783038334468096:ℝ)/19) * X^19 +
  C ((-342381542326140928:ℝ)/57) * X^21 +
  C ((2180605916498362368:ℝ)/437) * X^23 +
  C ((-9231196486102941696:ℝ)/2185) * X^25 +
  C ((-102333047905659854985887744:ℝ)/5985) * X^27 +
  C ((-216613175205868063400394752:ℝ)/1995) * X^29 +
  C ((-89149123558242993326260224:ℝ)/385) * X^31 +
  C ((-255714230010788439060840448:ℝ)/1155) * X^33 +
  C ((-366668537385815235268427776:ℝ)/3465) * X^35 +
  C ((-579191621455344581404168192:ℝ)/21945) * X^37 +
  C ((-20609908985021246493666304:ℝ)/5985) * X^39 +
  C ((-1358480058274393802880256:ℝ)/5985) * X^41 +
  C ((-152333554792336951331968:ℝ)/21945) * X^43 +
  C ((-8311572795686023935136:ℝ)/100947) * X^45 +
  C ((-24555923725376122064:ℝ)/100947) * X^47

def numerator (x : ℝ) : ℝ := numeratorPoly.eval x
def numeratorD (x : ℝ) : ℝ := numeratorPoly.derivative.eval x

def errorPolynomial (x : ℝ) : ℝ :=
  (12926282501355446856581120:ℝ)/7 +
  (14800726605300632179965952:ℝ)*x^2 +
  (10101644370308810653954998272:ℝ)/231*x^4 +
  (14769420510764685884839165952:ℝ)/231*x^6 +
  (35548677314636769520867803136:ℝ)/693*x^8 +
  (9343649604642182617312657408:ℝ)/399*x^10 +
  (11491661028194067682860449792:ℝ)/1881*x^12 +
  (1072200115290307739376246784:ℝ)/1197*x^14 +
  (311619072893605660561219328:ℝ)/4389*x^16 +
  (122535975269460397012080896:ℝ)/43263*x^18 +
  (1676435365164888400207648:ℝ)/33649*x^20 +
  (896235999125882133968:ℝ)/3059*x^22 +
  (24555923725376626799:ℝ)/100947*x^24

def errorConstant : ℝ := 1663116591

def defect (x : ℝ) : ℝ :=
  Real.log (1+x/2)-Real.log (1-x/2)-Real.arctan x

def localError (x : ℝ) : ℝ := defect x-numerator x/(4-x^2)^24

def errorSlope (x : ℝ) : ℝ :=
  x^26*errorPolynomial x/((4-x^2)^25*(1+x^2))

open Polynomial D5ArctanInteger12

def d5serial_numeratorZ_eval : PLift (∀ (x : ℝ),
  numeratorZ.eval₂ (Int.castRingHom ℝ) x = (denominator : ℝ) * numerator x) := ⟨by
  intro x
  norm_num [numeratorZ, denominator, numerator, numeratorPoly] <;> ring
⟩

structure d5cert_numeratorZ_eval : Prop where
  down :
    ∀ (x : ℝ),
      numeratorZ.eval₂ (Int.castRingHom ℝ) x = (denominator : ℝ) * numerator x

theorem d5checked_numeratorZ_eval : d5cert_numeratorZ_eval := ⟨d5serial_numeratorZ_eval.down⟩

lemma numeratorZ_eval (x : ℝ) : numeratorZ.eval₂ (Int.castRingHom ℝ) x = (denominator : ℝ) * numerator x := by
  exact @d5cert_numeratorZ_eval.down d5checked_numeratorZ_eval x

def d5serial_numeratorZ_derivative_eval : PLift (∀ (x : ℝ),
  numeratorZ.derivative.eval₂ (Int.castRingHom ℝ) x =
      (denominator : ℝ) * numeratorD x) := ⟨by
  intro x
  norm_num [numeratorZ, denominator, numeratorD, numeratorPoly,
    Polynomial.derivative_C_mul_X_pow] <;> ring
⟩

structure d5cert_numeratorZ_derivative_eval : Prop where
  down :
    ∀ (x : ℝ),
      numeratorZ.derivative.eval₂ (Int.castRingHom ℝ) x =
          (denominator : ℝ) * numeratorD x

theorem d5checked_numeratorZ_derivative_eval : d5cert_numeratorZ_derivative_eval := ⟨d5serial_numeratorZ_derivative_eval.down⟩

lemma numeratorZ_derivative_eval (x : ℝ) : numeratorZ.derivative.eval₂ (Int.castRingHom ℝ) x =
      (denominator : ℝ) * numeratorD x := by
  exact @d5cert_numeratorZ_derivative_eval.down d5checked_numeratorZ_derivative_eval x

def d5serial_errorZ_eval : PLift (∀ (x : ℝ),
  errorZ.eval₂ (Int.castRingHom ℝ) x = (denominator : ℝ) * errorPolynomial x) := ⟨by
  intro x
  norm_num [errorZ, denominator, errorPolynomial] <;> ring
⟩

structure d5cert_errorZ_eval : Prop where
  down :
    ∀ (x : ℝ),
      errorZ.eval₂ (Int.castRingHom ℝ) x = (denominator : ℝ) * errorPolynomial x

theorem d5checked_errorZ_eval : d5cert_errorZ_eval := ⟨d5serial_errorZ_eval.down⟩

lemma errorZ_eval (x : ℝ) : errorZ.eval₂ (Int.castRingHom ℝ) x = (denominator : ℝ) * errorPolynomial x := by
  exact @d5cert_errorZ_eval.down d5checked_errorZ_eval x

def d5serial_derivative_via_integer : PLift (∀ (x : ℝ),
  5*x^2*(4-x^2)^24-(1+x^2)*((4-x^2)*numeratorD x+48*x*numerator x)=
      x^26*errorPolynomial x) := ⟨by
  intro x
  have h := congrArg (fun p : Polynomial ℤ => p.eval₂ (Int.castRingHom ℝ) x)
    derivative_certificate_Z
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_ofNat, Polynomial.eval₂_one, map_mul, map_ofNat,
    Int.coe_castRingHom, numeratorZ_derivative_eval, numeratorZ_eval,
    errorZ_eval] at h
  rw [derivative_scale, mul_left_comm (x^26) (denominator : ℝ)] at h
  exact mul_left_cancel₀ (by norm_num [denominator] : (denominator : ℝ) ≠ 0) h
⟩

structure d5cert_derivative_via_integer : Prop where
  down :
    ∀ (x : ℝ),
      5*x^2*(4-x^2)^24-(1+x^2)*((4-x^2)*numeratorD x+48*x*numerator x)=
          x^26*errorPolynomial x

theorem d5checked_derivative_via_integer : d5cert_derivative_via_integer := ⟨d5serial_derivative_via_integer.down⟩

lemma derivative_via_integer (x : ℝ) : 5*x^2*(4-x^2)^24-(1+x^2)*((4-x^2)*numeratorD x+48*x*numerator x)=
      x^26*errorPolynomial x := by
  exact @d5cert_derivative_via_integer.down d5checked_derivative_via_integer x


set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def d5serial_derivative_certificate : PLift (∀ (x : ℝ),
  5*x^2*(4-x^2)^24-(1+x^2)*((4-x^2)*numeratorD x+48*x*numerator x)=
      x^26*errorPolynomial x) := ⟨by
  intro x
  exact (
    derivative_via_integer x
  )
⟩

structure d5cert_derivative_certificate : Prop where
  down :
    ∀ (x : ℝ),
      5*x^2*(4-x^2)^24-(1+x^2)*((4-x^2)*numeratorD x+48*x*numerator x)=
          x^26*errorPolynomial x

theorem d5checked_derivative_certificate : d5cert_derivative_certificate := ⟨d5serial_derivative_certificate.down⟩

lemma derivative_certificate (x : ℝ) : 5*x^2*(4-x^2)^24-(1+x^2)*((4-x^2)*numeratorD x+48*x*numerator x)=
      x^26*errorPolynomial x := by
  exact @d5cert_derivative_certificate.down d5checked_derivative_certificate x

def d5serial_errorPolynomial_nonneg : PLift (∀ (x : ℝ),
  0 ≤ errorPolynomial x) := ⟨by
  intro x
  dsimp [errorPolynomial]
  positivity
⟩

structure d5cert_errorPolynomial_nonneg : Prop where
  down :
    ∀ (x : ℝ),
      0 ≤ errorPolynomial x

theorem d5checked_errorPolynomial_nonneg : d5cert_errorPolynomial_nonneg := ⟨d5serial_errorPolynomial_nonneg.down⟩

lemma errorPolynomial_nonneg (x : ℝ) : 0 ≤ errorPolynomial x := by
  exact @d5cert_errorPolynomial_nonneg.down d5checked_errorPolynomial_nonneg x

def d5serial_errorPolynomial_small_bound : PLift (∀ {x : ℝ} (_h0 : 0 ≤ x) (_h1 : x ≤ 1/32),
  errorPolynomial x ≤ errorConstant*((4095:ℝ)/1024)^25) := ⟨by
  intro x h0 h1
  have hp (k : ℕ) : x^k ≤ ((1:ℝ)/32)^k :=
    pow_le_pow_left₀ h0 h1 k
  norm_num [errorPolynomial,errorConstant]
  linarith only [hp 2,hp 4,hp 6,hp 8,hp 10,hp 12,hp 14,hp 16,hp 18,hp 20,hp 22,hp 24]
⟩

structure d5cert_errorPolynomial_small_bound : Prop where
  down :
    ∀ {x : ℝ} (_h0 : 0 ≤ x) (_h1 : x ≤ 1/32),
      errorPolynomial x ≤ errorConstant*((4095:ℝ)/1024)^25

theorem d5checked_errorPolynomial_small_bound : d5cert_errorPolynomial_small_bound := ⟨d5serial_errorPolynomial_small_bound.down⟩

lemma errorPolynomial_small_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/32) : errorPolynomial x ≤ errorConstant*((4095:ℝ)/1024)^25 := by
  exact @d5cert_errorPolynomial_small_bound.down d5checked_errorPolynomial_small_bound x h0 h1

def d5serial_errorSlope_small_bounds : PLift (∀ {x : ℝ} (_h0 : 0 ≤ x) (_h1 : x ≤ 1/32),
  0 ≤ errorSlope x ∧ errorSlope x ≤ errorConstant*x^26) := ⟨by
  intro x h0 h1
  have hsq : x^2 ≤ 1/1024 := by
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hg : 0 ≤ 4-x^2 := by linarith
  have hp : ((4095:ℝ)/1024)^25 ≤ (4-x^2)^25 :=
    pow_le_pow_left₀ (by norm_num [errorConstant]) (by linarith) 25
  have hd : ((4095:ℝ)/1024)^25 ≤ (4-x^2)^25*(1+x^2) := by
    calc
      _  ≤  (4-x^2)^25 := hp
      _ = (4-x^2)^25*1 := by ring
      _  ≤  _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x])
        (pow_nonneg hg 25)
  have hdpos : 0<(4-x^2)^25*(1+x^2) :=
    lt_of_lt_of_le (by positivity) hd
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (errorPolynomial_nonneg x)) hdpos.le
  · apply (div_le_iff₀ hdpos).mpr
    have hP : errorPolynomial x ≤ errorConstant*((4-x^2)^25*(1+x^2)) :=
      (errorPolynomial_small_bound h0 h1).trans
        (mul_le_mul_of_nonneg_left hd (by norm_num [errorConstant]))
    calc
      _  ≤  x^26*(errorConstant*((4-x^2)^25*(1+x^2))) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
      _ = _ := by ring
⟩

structure d5cert_errorSlope_small_bounds : Prop where
  down :
    ∀ {x : ℝ} (_h0 : 0 ≤ x) (_h1 : x ≤ 1/32),
      0 ≤ errorSlope x ∧ errorSlope x ≤ errorConstant*x^26

theorem d5checked_errorSlope_small_bounds : d5cert_errorSlope_small_bounds := ⟨d5serial_errorSlope_small_bounds.down⟩

lemma errorSlope_small_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/32) : 0 ≤ errorSlope x ∧ errorSlope x ≤ errorConstant*x^26 := by
  exact @d5cert_errorSlope_small_bounds.down d5checked_errorSlope_small_bounds x h0 h1

def d5serial_defect_hasDerivAt : PLift (∀ {x : ℝ} (_h0 : 0 ≤ x) (_h1 : x ≤ 1),
  HasDerivAt defect (5*x^2/((4-x^2)*(1+x^2))) x) := ⟨by
  intro x h0 h1
  have hp : 1+x/2≠0 := by linarith
  have hm : 1-x/2≠0 := by linarith
  have hfirst : HasDerivAt (fun y : ℝ => 1+y/2) (1/2) x :=
    ((hasDerivAt_id x).div_const 2).const_add 1
  have hsecond : HasDerivAt (fun y : ℝ => 1-y/2) (-(1/2)) x :=
    ((hasDerivAt_id x).div_const 2).const_sub 1
  have hsq : x^2 ≤ 1 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hg : 4-x^2≠0 := by linarith
  have hx : 1+x^2≠0 := by positivity
  have h2m : 2-x≠0 := by linarith
  have h2p : 2+x≠0 := by linarith
  have h := ((hfirst.log hp).sub (hsecond.log hm)).sub (Real.hasDerivAt_arctan x)
  convert h using 1 <;> first | rfl | skip
  field_simp [hp,hm,hg,hx,h2m,h2p] <;> ring
⟩

structure d5cert_defect_hasDerivAt : Prop where
  down :
    ∀ {x : ℝ} (_h0 : 0 ≤ x) (_h1 : x ≤ 1),
      HasDerivAt defect (5*x^2/((4-x^2)*(1+x^2))) x

theorem d5checked_defect_hasDerivAt : d5cert_defect_hasDerivAt := ⟨d5serial_defect_hasDerivAt.down⟩

lemma defect_hasDerivAt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : HasDerivAt defect (5*x^2/((4-x^2)*(1+x^2))) x := by
  exact @d5cert_defect_hasDerivAt.down d5checked_defect_hasDerivAt x h0 h1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def d5serial_localError_hasDerivAt : PLift (∀ {x : ℝ} (_h0 : 0 ≤ x) (_h1 : x ≤ 1),
  HasDerivAt localError (errorSlope x) x) := ⟨by
  intro x h0 h1
  have hsq : x^2 ≤ 1 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hg : 4-x^2≠0 := by linarith
  have hx : 1+x^2≠0 := by positivity
  have hn : HasDerivAt numerator (numeratorD x) x := numeratorPoly.hasDerivAt x
  have hden : HasDerivAt (fun y : ℝ => (4-y^2)^24)
      (24*(4-x^2)^23*(-(2*x))) x := by
    convert ((hasDerivAt_pow 2 x).const_sub 4).pow 24 using 1 <;> first | rfl | ring
  have hratio := hn.div hden (pow_ne_zero 24 hg)
  have hratio' : HasDerivAt (fun y : ℝ => numerator y/(4-y^2)^24)
      (((4-x^2)*numeratorD x+48*x*numerator x)/(4-x^2)^25) x := by
    convert hratio using 1 <;> first | rfl | skip
    field_simp [hg] <;> ring
  have he := (defect_hasDerivAt h0 h1).sub hratio'
  convert he using 1 <;> first | rfl | skip
  dsimp only [errorSlope]
  have hc := derivative_certificate x
  have halg : 5*x^2/((4-x^2)*(1+x^2))-
      ((4-x^2)*numeratorD x+48*x*numerator x)/(4-x^2)^25 =
      (5*x^2*(4-x^2)^24-(1+x^2)*((4-x^2)*numeratorD x+48*x*numerator x))/
        ((4-x^2)^25*(1+x^2)) := by
    field_simp [hg,hx] <;> ring
  rw [halg,hc]
⟩

structure d5cert_localError_hasDerivAt : Prop where
  down :
    ∀ {x : ℝ} (_h0 : 0 ≤ x) (_h1 : x ≤ 1),
      HasDerivAt localError (errorSlope x) x

theorem d5checked_localError_hasDerivAt : d5cert_localError_hasDerivAt := ⟨d5serial_localError_hasDerivAt.down⟩

lemma localError_hasDerivAt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : HasDerivAt localError (errorSlope x) x := by
  exact @d5cert_localError_hasDerivAt.down d5checked_localError_hasDerivAt x h0 h1

def d5serial_localError_zero : PLift (localError 0=0) := ⟨by
  norm_num [localError,defect,numerator,numeratorPoly]
⟩

structure d5cert_localError_zero : Prop where
  down :
    localError 0=0

theorem d5checked_localError_zero : d5cert_localError_zero := ⟨d5serial_localError_zero.down⟩

lemma localError_zero : localError 0=0 := by
  exact @d5cert_localError_zero.down d5checked_localError_zero

def d5serial_nonneg_on_interval : PLift (∀ {f g : ℝ → ℝ} {b : ℝ} (_hb : 0 ≤ b)
    (_hzero : f 0=0)
    (_hd : ∀ x ∈ Set.Icc (0:ℝ) b, HasDerivAt f (g x) x)
    (_hpos : ∀ x ∈ Set.Icc (0:ℝ) b, 0 ≤ g x)
    {x : ℝ} (_h0 : 0 ≤ x) (_h1 : x ≤ b),
  0 ≤ f x) := ⟨by
  intro f g b hb hzero hd hpos x h0 h1
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) b)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hpos y (interior_subset hy))
  simpa only [hzero] using hm (show (0:ℝ)∈Set.Icc 0 b from ⟨le_rfl,hb⟩)
    ⟨h0,h1⟩ h0
⟩

structure d5cert_nonneg_on_interval : Prop where
  down :
    ∀ {f g : ℝ → ℝ} {b : ℝ} (_hb : 0 ≤ b)
        (_hzero : f 0=0)
        (_hd : ∀ x ∈ Set.Icc (0:ℝ) b, HasDerivAt f (g x) x)
        (_hpos : ∀ x ∈ Set.Icc (0:ℝ) b, 0 ≤ g x)
        {x : ℝ} (_h0 : 0 ≤ x) (_h1 : x ≤ b),
      0 ≤ f x

theorem d5checked_nonneg_on_interval : d5cert_nonneg_on_interval := ⟨d5serial_nonneg_on_interval.down⟩

lemma nonneg_on_interval {f g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hzero : f 0=0)
    (hd : ∀ x ∈ Set.Icc (0:ℝ) b, HasDerivAt f (g x) x)
    (hpos : ∀ x ∈ Set.Icc (0:ℝ) b, 0 ≤ g x)
    {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ b) : 0 ≤ f x := by
  exact @d5cert_nonneg_on_interval.down d5checked_nonneg_on_interval f g b hb hzero hd hpos x h0 h1

def d5serial_localError_small_bounds : PLift (∀ {x : ℝ} (_h0 : 0 ≤ x) (_h1 : x ≤ 1/32),
  0 ≤ localError x ∧ localError x ≤ (errorConstant/27)*x^27) := ⟨by
  intro x h0 h1
  constructor
  · exact nonneg_on_interval (b:=(1:ℝ)/32) (by norm_num) localError_zero
      (fun y hy => localError_hasDerivAt hy.1 (by linarith [hy.2]))
      (fun y hy => (errorSlope_small_bounds hy.1 hy.2).1) h0 h1
  · apply sub_nonneg.mp
    apply nonneg_on_interval (b:=(1:ℝ)/32) (by norm_num)
      (f:= fun y : ℝ => (errorConstant/27)*y^27-localError y)
      (g:= fun y : ℝ => errorConstant*y^26-errorSlope y)
      (by norm_num [localError_zero]) _ _ h0 h1
    · intro y hy
      convert ((hasDerivAt_pow 27 y).const_mul ((errorConstant:ℝ)/27)).sub
        (localError_hasDerivAt hy.1 (by linarith [hy.2])) using 1 <;>
        first | rfl | ring
    · intro y hy
      exact sub_nonneg.mpr (errorSlope_small_bounds hy.1 hy.2).2
⟩

structure d5cert_localError_small_bounds : Prop where
  down :
    ∀ {x : ℝ} (_h0 : 0 ≤ x) (_h1 : x ≤ 1/32),
      0 ≤ localError x ∧ localError x ≤ (errorConstant/27)*x^27

theorem d5checked_localError_small_bounds : d5cert_localError_small_bounds := ⟨d5serial_localError_small_bounds.down⟩

theorem localError_small_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/32) : 0 ≤ localError x ∧ localError x ≤ (errorConstant/27)*x^27 := by
  exact @d5cert_localError_small_bounds.down d5checked_localError_small_bounds x h0 h1

end D5ArctanPhase12


/- Fixed twelfth-order finite midpoint correction; proof code adapted only
from our own checked eighth-order library. All new identities require Lean. -/
noncomputable section
namespace D5ArctanPhase12
open D5ArctanInteger12

noncomputable def correctionNumerator (t : ℝ) : ℝ :=
  (5:ℝ)/24*t^22 +
  (-19:ℝ)/192*t^20 +
  (755:ℝ)/8064*t^18 +
  (-2537:ℝ)/18432*t^16 +
  (6585:ℝ)/22528*t^14 +
  (-895973:ℝ)/1032192*t^12 +
  (7249855:ℝ)/2064384*t^10 +
  (-19741633:ℝ)/1048576*t^8 +
  (81597358195:ℝ)/627572736*t^6 +
  (-16380537581029:ℝ)/14533263360*t^4 +
  (76359492893315:ℝ)/6366953472*t^2 +
  (-433282628663911:ℝ)/2818572288

noncomputable def correction (t : ℝ) : ℝ := correctionNumerator t/t^24

noncomputable def correctionPower (u : ℝ) : ℝ :=
  (5:ℝ)/24*u^1 +
  (-19:ℝ)/192*u^2 +
  (755:ℝ)/8064*u^3 +
  (-2537:ℝ)/18432*u^4 +
  (6585:ℝ)/22528*u^5 +
  (-895973:ℝ)/1032192*u^6 +
  (7249855:ℝ)/2064384*u^7 +
  (-19741633:ℝ)/1048576*u^8 +
  (81597358195:ℝ)/627572736*u^9 +
  (-16380537581029:ℝ)/14533263360*u^10 +
  (76359492893315:ℝ)/6366953472*u^11 +
  (-433282628663911:ℝ)/2818572288*u^12

noncomputable def inverseNumerator (u : ℝ) : ℝ :=
  (351843720888320:ℝ)/3*u^45 +
  (-756463999909888:ℝ)*u^43 +
  (16664198230573056:ℝ)/7*u^41 +
  (-102807635731939328:ℝ)/21*u^39 +
  (573969533832790016:ℝ)/77*u^37 +
  (-697849103752626176:ℝ)/77*u^35 +
  (307407181790052352:ℝ)/33*u^33 +
  (-8512577936031744:ℝ)*u^31 +
  (137783038334468096:ℝ)/19*u^29 +
  (-342381542326140928:ℝ)/57*u^27 +
  (2180605916498362368:ℝ)/437*u^25 +
  (-9231196486102941696:ℝ)/2185*u^23 +
  (-102333047905659854985887744:ℝ)/5985*u^21 +
  (-216613175205868063400394752:ℝ)/1995*u^19 +
  (-89149123558242993326260224:ℝ)/385*u^17 +
  (-255714230010788439060840448:ℝ)/1155*u^15 +
  (-366668537385815235268427776:ℝ)/3465*u^13 +
  (-579191621455344581404168192:ℝ)/21945*u^11 +
  (-20609908985021246493666304:ℝ)/5985*u^9 +
  (-1358480058274393802880256:ℝ)/5985*u^7 +
  (-152333554792336951331968:ℝ)/21945*u^5 +
  (-8311572795686023935136:ℝ)/100947*u^3 +
  (-24555923725376122064:ℝ)/100947*u^1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def d5serial_numerator_inv : PLift (∀ (u : ℝ) (_hu : u≠0),
  numerator (1/u)= inverseNumerator u/u^48) := ⟨by
  intro u hu
  norm_num [numerator,numeratorPoly,inverseNumerator] <;>
    (field_simp [hu] <;> ring)
⟩

structure d5cert_numerator_inv : Prop where
  down :
    ∀ (u : ℝ) (_hu : u≠0),
      numerator (1/u)= inverseNumerator u/u^48

theorem d5checked_numerator_inv : d5cert_numerator_inv := ⟨d5serial_numerator_inv.down⟩

lemma numerator_inv (u : ℝ) (hu : u≠0) : numerator (1/u)= inverseNumerator u/u^48 := by
  exact @d5cert_numerator_inv.down d5checked_numerator_inv u hu

def d5serial_inverseScaledZ_eval : PLift (∀ (u : ℝ),
  inverseScaledZ.eval₂ (Int.castRingHom ℝ) (2*u) =
      (denominator : ℝ)*2^48*inverseNumerator u) := ⟨by
  intro u
  norm_num [inverseScaledZ, denominator, inverseNumerator] <;> ring
⟩

structure d5cert_inverseScaledZ_eval : Prop where
  down :
    ∀ (u : ℝ),
      inverseScaledZ.eval₂ (Int.castRingHom ℝ) (2*u) =
          (denominator : ℝ)*2^48*inverseNumerator u

theorem d5checked_inverseScaledZ_eval : d5cert_inverseScaledZ_eval := ⟨d5serial_inverseScaledZ_eval.down⟩

lemma inverseScaledZ_eval (u : ℝ) : inverseScaledZ.eval₂ (Int.castRingHom ℝ) (2*u) =
      (denominator : ℝ)*2^48*inverseNumerator u := by
  exact @d5cert_inverseScaledZ_eval.down d5checked_inverseScaledZ_eval u

def d5serial_correctionScaledZ_eval : PLift (∀ (t : ℝ),
  correctionScaledZ.eval₂ (Int.castRingHom ℝ) (2*t) =
      (denominator : ℝ)*2^24*correctionNumerator t) := ⟨by
  intro t
  norm_num [correctionScaledZ, denominator, correctionNumerator] <;> ring
⟩

structure d5cert_correctionScaledZ_eval : Prop where
  down :
    ∀ (t : ℝ),
      correctionScaledZ.eval₂ (Int.castRingHom ℝ) (2*t) =
          (denominator : ℝ)*2^24*correctionNumerator t

theorem d5checked_correctionScaledZ_eval : d5cert_correctionScaledZ_eval := ⟨d5serial_correctionScaledZ_eval.down⟩

lemma correctionScaledZ_eval (t : ℝ) : correctionScaledZ.eval₂ (Int.castRingHom ℝ) (2*t) =
      (denominator : ℝ)*2^24*correctionNumerator t := by
  exact @d5cert_correctionScaledZ_eval.down d5checked_correctionScaledZ_eval t

def d5serial_midpoint_via_integer : PLift (∀ (u : ℝ),
  inverseNumerator u = (4 : ℝ)^24 *
      (correctionNumerator (u-1/2)*(u+1/2)^24-
       correctionNumerator (u+1/2)*(u-1/2)^24)) := ⟨by
  intro u
  have h := congrArg (fun p : Polynomial ℤ => p.eval₂ (Int.castRingHom ℝ) (2*u))
    midpoint_certificate_Z
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
    Polynomial.eval₂_add, Polynomial.eval₂_comp, Polynomial.eval₂_X,
    Polynomial.eval₂_one, Polynomial.eval₂_ofNat, inverseScaledZ_eval] at h
  rw [show 2*u-1=2*(u-1/2) by ring,
    show 2*u+1=2*(u+1/2) by ring, correctionScaledZ_eval,
    correctionScaledZ_eval, mul_pow, mul_pow] at h
  have hpow : (2 : ℝ)^48=((2 : ℝ)^24)^2 := by norm_num
  rw [hpow, midpoint_scale] at h
  have he := mul_left_cancel₀
    (by norm_num [denominator] : (denominator : ℝ)*((2 : ℝ)^24)^2 ≠ 0) h
  have hcoef : ((2 : ℝ)^24)^2=(4 : ℝ)^24 := by norm_num
  simpa only [hcoef] using he
⟩

structure d5cert_midpoint_via_integer : Prop where
  down :
    ∀ (u : ℝ),
      inverseNumerator u = (4 : ℝ)^24 *
          (correctionNumerator (u-1/2)*(u+1/2)^24-
           correctionNumerator (u+1/2)*(u-1/2)^24)

theorem d5checked_midpoint_via_integer : d5cert_midpoint_via_integer := ⟨d5serial_midpoint_via_integer.down⟩

lemma midpoint_via_integer (u : ℝ) : inverseNumerator u = (4 : ℝ)^24 *
      (correctionNumerator (u-1/2)*(u+1/2)^24-
       correctionNumerator (u+1/2)*(u-1/2)^24) := by
  exact @d5cert_midpoint_via_integer.down d5checked_midpoint_via_integer u


set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def d5serial_midpoint_numerator_identity : PLift (∀ (u : ℝ),
  inverseNumerator u = (4:ℝ)^24*
      (correctionNumerator (u-1/2)*(u+1/2)^24-
       correctionNumerator (u+1/2)*(u-1/2)^24)) := ⟨by
  intro u
  exact (
    midpoint_via_integer u
  )
⟩

structure d5cert_midpoint_numerator_identity : Prop where
  down :
    ∀ (u : ℝ),
      inverseNumerator u = (4:ℝ)^24*
          (correctionNumerator (u-1/2)*(u+1/2)^24-
           correctionNumerator (u+1/2)*(u-1/2)^24)

theorem d5checked_midpoint_numerator_identity : d5cert_midpoint_numerator_identity := ⟨d5serial_midpoint_numerator_identity.down⟩

lemma midpoint_numerator_identity (u : ℝ) : inverseNumerator u = (4:ℝ)^24*
      (correctionNumerator (u-1/2)*(u+1/2)^24-
       correctionNumerator (u+1/2)*(u-1/2)^24) := by
  exact @d5cert_midpoint_numerator_identity.down d5checked_midpoint_numerator_identity u

def d5serial_correction_difference : PLift (∀ (u : ℝ) (_hu : 1 ≤ u),
  correction (u-1/2)-correction (u+1/2)=
      numerator (1/u)/(4-(1/u)^2)^24) := ⟨by
  intro u hu
  have hu0 : u≠0 := by linarith
  have hm : u-1/2≠0 := by linarith
  have hp : u+1/2≠0 := by linarith
  have hs : 1 ≤ u^2 := by nlinarith [sq_nonneg (u-1)]
  have hg : 4*u^2-1≠0 := by linarith
  have hprod : (u-1/2)^24*(u+1/2)^24=((4*u^2-1)/4)^24 := by
    rw [←mul_pow]
    congr 1
    ring
  have hden : 4-(1/u)^2=(4*u^2-1)/u^2 := by
    field_simp [hu0] <;> ring
  calc
    correction (u-1/2)-correction (u+1/2) =
        (correctionNumerator (u-1/2)*(u+1/2)^24-
          correctionNumerator (u+1/2)*(u-1/2)^24)/((u-1/2)^24*(u+1/2)^24) := by
      dsimp only [correction]
      rw [div_sub_div _ _ (pow_ne_zero 24 hm) (pow_ne_zero 24 hp)]
      ring
    _ = ((4:ℝ)^24*(correctionNumerator (u-1/2)*(u+1/2)^24-
          correctionNumerator (u+1/2)*(u-1/2)^24))/(4*u^2-1)^24 := by
      rw [hprod,div_pow]
      field_simp [hg] <;> ring
    _ = inverseNumerator u/(4*u^2-1)^24 := by
      rw [←midpoint_numerator_identity]
    _ = numerator (1/u)/(4-(1/u)^2)^24 := by
      rw [numerator_inv u hu0,hden,div_pow]
      field_simp [hu0,hg] <;> ring
⟩

structure d5cert_correction_difference : Prop where
  down :
    ∀ (u : ℝ) (_hu : 1 ≤ u),
      correction (u-1/2)-correction (u+1/2)=
          numerator (1/u)/(4-(1/u)^2)^24

theorem d5checked_correction_difference : d5cert_correction_difference := ⟨d5serial_correction_difference.down⟩

lemma correction_difference (u : ℝ) (hu : 1 ≤ u) : correction (u-1/2)-correction (u+1/2)=
      numerator (1/u)/(4-(1/u)^2)^24 := by
  exact @d5cert_correction_difference.down d5checked_correction_difference u hu

def d5serial_correction_as_power : PLift (∀ (t : ℝ) (_ht : t≠0),
  correction t= correctionPower (1/t^2)) := ⟨by
  intro t ht
  dsimp [correction,correctionNumerator,correctionPower]
  field_simp [ht] <;> ring
⟩

structure d5cert_correction_as_power : Prop where
  down :
    ∀ (t : ℝ) (_ht : t≠0),
      correction t= correctionPower (1/t^2)

theorem d5checked_correction_as_power : d5cert_correction_as_power := ⟨d5serial_correction_as_power.down⟩

lemma correction_as_power (t : ℝ) (ht : t≠0) : correction t= correctionPower (1/t^2) := by
  exact @d5cert_correction_as_power.down d5checked_correction_as_power t ht

def d5serial_correctionPower_bounds : PLift (∀ {u : ℝ} (_h0 : 0 ≤ u) (_hu : u ≤ 1/256),
  0 ≤ correctionPower u ∧ correctionPower u ≤ u) := ⟨by
  intro u h0 hu
  have hp (j : ℕ) (hj : 1 ≤ j) : u^j ≤ u*((1:ℝ)/256)^(j-1) := by
    calc
      u^j = u*u^(j-1) := by rw [←pow_succ',Nat.sub_add_cancel hj]
      _  ≤  u*((1:ℝ)/256)^(j-1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hu (j-1)) h0
  have hn (j : ℕ) : 0 ≤ u^j := pow_nonneg h0 j
  norm_num [correctionPower]
  constructor <;> linarith only [h0,hp 2 (by decide),hp 3 (by decide),hp 4 (by decide),hp 5 (by decide),hp 6 (by decide),hp 7 (by decide),hp 8 (by decide),hp 9 (by decide),hp 10 (by decide),hp 11 (by decide),hp 12 (by decide),hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,hn 10,hn 11,hn 12]
⟩

structure d5cert_correctionPower_bounds : Prop where
  down :
    ∀ {u : ℝ} (_h0 : 0 ≤ u) (_hu : u ≤ 1/256),
      0 ≤ correctionPower u ∧ correctionPower u ≤ u

theorem d5checked_correctionPower_bounds : d5cert_correctionPower_bounds := ⟨d5serial_correctionPower_bounds.down⟩

lemma correctionPower_bounds {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ 1/256) : 0 ≤ correctionPower u ∧ correctionPower u ≤ u := by
  exact @d5cert_correctionPower_bounds.down d5checked_correctionPower_bounds u h0 hu

def d5serial_correction_bounds : PLift (∀ (t : ℝ) (_ht : 16 ≤ t),
  0 ≤ correction t ∧ correction t ≤ 1/t^2) := ⟨by
  intro t ht
  have ht0 : 0< t := by linarith
  have hs : 256 ≤ t^2 := by nlinarith [sq_nonneg (t-16)]
  have hu0 : 0 ≤ 1/t^2 := by positivity
  have hu : 1/t^2 ≤ 1/256 := by
    apply (div_le_iff₀ (pow_pos ht0 2)).mpr
    linarith
  rw [correction_as_power t ht0.ne']
  exact correctionPower_bounds hu0 hu
⟩

structure d5cert_correction_bounds : Prop where
  down :
    ∀ (t : ℝ) (_ht : 16 ≤ t),
      0 ≤ correction t ∧ correction t ≤ 1/t^2

theorem d5checked_correction_bounds : d5cert_correction_bounds := ⟨d5serial_correction_bounds.down⟩

lemma correction_bounds (t : ℝ) (ht : 16 ≤ t) : 0 ≤ correction t ∧ correction t ≤ 1/t^2 := by
  exact @d5cert_correction_bounds.down d5checked_correction_bounds t ht

noncomputable def phaseRemainder (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  s n-Real.log ((n:ℝ)+1/2)-correction ((n:ℝ)+1/2)

def d5serial_phaseRemainder_step : PLift (∀ (s : ℕ → ℝ)
    (_step : ∀ n : ℕ, s (n+1)= s n+Real.arctan (1/((n:ℝ)+1))) (n : ℕ),
  phaseRemainder s (n+1)-phaseRemainder s n=
      -localError (1/((n:ℝ)+1))) := ⟨by
  intro s step n
  let u : ℝ := (n:ℝ)+1
  have hu : 1 ≤ u := by
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    dsimp [u]
    linarith
  have hu0 : 0< u := by linarith
  have hum : 0< u-1/2 := by linarith
  have hplus : 1+(1/u)/2=(u+1/2)/u := by field_simp [hu0.ne'] <;> ring
  have hminus : 1-(1/u)/2=(u-1/2)/u := by field_simp [hu0.ne'] <;> ring
  have hlog : defect (1/u)= Real.log (u+1/2)-Real.log (u-1/2)-Real.arctan (1/u) := by
    dsimp only [defect]
    rw [hplus,hminus,Real.log_div (by linarith : u+1/2≠0) hu0.ne',
      Real.log_div hum.ne' hu0.ne']
    ring
  have hF := correction_difference u hu
  have hc : (n:ℝ)+1/2= u-1/2 := by dsimp [u]; ring
  have hc' : ((n+1:ℕ):ℝ)+1/2= u+1/2 := by dsimp [u]; push_cast; ring
  dsimp only [phaseRemainder]
  rw [step,hc,hc']
  change (s n+Real.arctan (1/u)-Real.log (u+1/2)-correction (u+1/2))-
    (s n-Real.log (u-1/2)-correction (u-1/2)) = -localError (1/u)
  dsimp only [localError]
  rw [hlog]
  linear_combination hF
⟩

structure d5cert_phaseRemainder_step : Prop where
  down :
    ∀ (s : ℕ → ℝ)
        (_step : ∀ n : ℕ, s (n+1)= s n+Real.arctan (1/((n:ℝ)+1))) (n : ℕ),
      phaseRemainder s (n+1)-phaseRemainder s n=
          -localError (1/((n:ℝ)+1))

theorem d5checked_phaseRemainder_step : d5cert_phaseRemainder_step := ⟨d5serial_phaseRemainder_step.down⟩

lemma phaseRemainder_step (s : ℕ → ℝ)
    (step : ∀ n : ℕ, s (n+1)= s n+Real.arctan (1/((n:ℝ)+1))) (n : ℕ) : phaseRemainder s (n+1)-phaseRemainder s n=
      -localError (1/((n:ℝ)+1)) := by
  exact @d5cert_phaseRemainder_step.down d5checked_phaseRemainder_step s step n

def tailConstant : ℝ := errorConstant/(27*26)

def d5serial_inverse_power_tail_sharp : PLift (∀ {u : ℝ} (_hu : 0< u),
  26*(1/(u+1))^27  ≤  1/u^26-1/(u+1)^26) := ⟨by
  intro u hu
  simpa using D5ArctanGeneral.inverse_power_step 26 hu
⟩

structure d5cert_inverse_power_tail_sharp : Prop where
  down :
    ∀ {u : ℝ} (_hu : 0< u),
      26*(1/(u+1))^27  ≤  1/u^26-1/(u+1)^26

theorem d5checked_inverse_power_tail_sharp : d5cert_inverse_power_tail_sharp := ⟨d5serial_inverse_power_tail_sharp.down⟩

lemma inverse_power_tail_sharp {u : ℝ} (hu : 0< u) : 26*(1/(u+1))^27  ≤  1/u^26-1/(u+1)^26 := by
  exact @d5cert_inverse_power_tail_sharp.down d5checked_inverse_power_tail_sharp u hu

def d5serial_scaled_inverse_power_tail_sharp : PLift (∀ {u : ℝ} (_hu : 0< u),
  (errorConstant/27)/(u+1)^27 ≤ tailConstant/u^26-tailConstant/(u+1)^26) := ⟨by
  intro u hu
  have h := mul_le_mul_of_nonneg_left (inverse_power_tail_sharp hu)
    (by norm_num [tailConstant,errorConstant] : 0 ≤ tailConstant)
  have hC : tailConstant*26= errorConstant/27 := by dsimp [tailConstant]; ring
  rw [←mul_assoc,hC,mul_sub] at h
  simpa only [div_pow,one_pow,mul_one_div] using h
⟩

structure d5cert_scaled_inverse_power_tail_sharp : Prop where
  down :
    ∀ {u : ℝ} (_hu : 0< u),
      (errorConstant/27)/(u+1)^27 ≤ tailConstant/u^26-tailConstant/(u+1)^26

theorem d5checked_scaled_inverse_power_tail_sharp : d5cert_scaled_inverse_power_tail_sharp := ⟨d5serial_scaled_inverse_power_tail_sharp.down⟩

lemma scaled_inverse_power_tail_sharp {u : ℝ} (hu : 0< u) : (errorConstant/27)/(u+1)^27 ≤ tailConstant/u^26-tailConstant/(u+1)^26 := by
  exact @d5cert_scaled_inverse_power_tail_sharp.down d5checked_scaled_inverse_power_tail_sharp u hu

def d5serial_phaseRemainder_step_bounds_sharp : PLift (∀ (s : ℕ → ℝ)
    (_step : ∀ n : ℕ, s (n+1)= s n+Real.arctan (1/((n:ℝ)+1)))
    (n : ℕ) (_hn : 31 ≤ n),
  -((errorConstant/27)/((n:ℝ)+1)^27) ≤ phaseRemainder s (n+1)-phaseRemainder s n ∧
    phaseRemainder s (n+1)-phaseRemainder s n ≤ 0) := ⟨by
  intro s step n hn
  have hu : 0<(n:ℝ)+1 := by positivity
  have h0 : 0 ≤ 1/((n:ℝ)+1) := by positivity
  have h1 : 1/((n:ℝ)+1) ≤ 1/32 := by
    apply (div_le_iff₀ hu).mpr
    have hnR : (31:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h := localError_small_bounds h0 h1
  rw [phaseRemainder_step s step n]
  constructor
  · simpa only [div_pow,one_pow,mul_one_div] using neg_le_neg h.2
  · exact neg_nonpos.mpr h.1
⟩

structure d5cert_phaseRemainder_step_bounds_sharp : Prop where
  down :
    ∀ (s : ℕ → ℝ)
        (_step : ∀ n : ℕ, s (n+1)= s n+Real.arctan (1/((n:ℝ)+1)))
        (n : ℕ) (_hn : 31 ≤ n),
      -((errorConstant/27)/((n:ℝ)+1)^27) ≤ phaseRemainder s (n+1)-phaseRemainder s n ∧
        phaseRemainder s (n+1)-phaseRemainder s n ≤ 0

theorem d5checked_phaseRemainder_step_bounds_sharp : d5cert_phaseRemainder_step_bounds_sharp := ⟨d5serial_phaseRemainder_step_bounds_sharp.down⟩

lemma phaseRemainder_step_bounds_sharp (s : ℕ → ℝ)
    (step : ∀ n : ℕ, s (n+1)= s n+Real.arctan (1/((n:ℝ)+1)))
    (n : ℕ) (hn : 31 ≤ n) : -((errorConstant/27)/((n:ℝ)+1)^27) ≤ phaseRemainder s (n+1)-phaseRemainder s n ∧
    phaseRemainder s (n+1)-phaseRemainder s n ≤ 0 := by
  exact @d5cert_phaseRemainder_step_bounds_sharp.down d5checked_phaseRemainder_step_bounds_sharp s step n hn

def d5serial_phaseRemainder_window_sharp : PLift (∀ (s : ℕ → ℝ)
    (_step : ∀ n : ℕ, s (n+1)= s n+Real.arctan (1/((n:ℝ)+1)))
    (M n : ℕ) (_hM : 32 ≤ M) (_hMn : M ≤ n),
  phaseRemainder s n ≤ phaseRemainder s M ∧
    phaseRemainder s M-tailConstant/(M:ℝ)^26+tailConstant/(n:ℝ)^26 ≤ 
      phaseRemainder s n) := ⟨by
  intro s step M n hM hMn
  induction n,hMn using Nat.le_induction with
  | base => constructor <;> linarith
  | succ n hMn ih =>
    have hn : 0<(n:ℝ) := by exact_mod_cast (by omega : 0< n)
    have hs := phaseRemainder_step_bounds_sharp s step n (by omega)
    have ht := scaled_inverse_power_tail_sharp hn
    constructor
    · linarith only [ih.1,hs.2]
    · simp only [Nat.cast_succ]
      linarith only [ih.2,hs.1,ht]
⟩

structure d5cert_phaseRemainder_window_sharp : Prop where
  down :
    ∀ (s : ℕ → ℝ)
        (_step : ∀ n : ℕ, s (n+1)= s n+Real.arctan (1/((n:ℝ)+1)))
        (M n : ℕ) (_hM : 32 ≤ M) (_hMn : M ≤ n),
      phaseRemainder s n ≤ phaseRemainder s M ∧
        phaseRemainder s M-tailConstant/(M:ℝ)^26+tailConstant/(n:ℝ)^26 ≤ 
          phaseRemainder s n

theorem d5checked_phaseRemainder_window_sharp : d5cert_phaseRemainder_window_sharp := ⟨d5serial_phaseRemainder_window_sharp.down⟩

theorem phaseRemainder_window_sharp (s : ℕ → ℝ)
    (step : ∀ n : ℕ, s (n+1)= s n+Real.arctan (1/((n:ℝ)+1)))
    (M n : ℕ) (hM : 32 ≤ M) (hMn : M ≤ n) : phaseRemainder s n ≤ phaseRemainder s M ∧
    phaseRemainder s M-tailConstant/(M:ℝ)^26+tailConstant/(n:ℝ)^26 ≤ 
      phaseRemainder s n := by
  exact @d5cert_phaseRemainder_window_sharp.down d5checked_phaseRemainder_window_sharp s step M n hM hMn

def d5serial_finite_phase_enclosure_sharp : PLift (∀ (s : ℕ → ℝ)
    (_step : ∀ n : ℕ, s (n+1)= s n+Real.arctan (1/((n:ℝ)+1)))
    (M n : ℕ) (_hM : 32 ≤ M) (_hMn : M ≤ n),
  phaseRemainder s M-tailConstant/(M:ℝ)^26 ≤ s n-Real.log ((n:ℝ)+1/2) ∧
    s n-Real.log ((n:ℝ)+1/2) ≤ phaseRemainder s M+1/((n:ℝ)+1/2)^2) := ⟨by
  intro s step M n hM hMn
  have hw := phaseRemainder_window_sharp s step M n hM hMn
  have hn : (16:ℝ) ≤ n := by exact_mod_cast (by omega : 16 ≤ n)
  have hc := correction_bounds ((n:ℝ)+1/2) (by linarith)
  have hp : 0 ≤ tailConstant/(n:ℝ)^26 := by
    apply div_nonneg (by norm_num [tailConstant,errorConstant])
    positivity
  dsimp only [phaseRemainder] at hw ⊢
  constructor <;> linarith only [hw.1,hw.2,hc.1,hc.2,hp]
⟩

structure d5cert_finite_phase_enclosure_sharp : Prop where
  down :
    ∀ (s : ℕ → ℝ)
        (_step : ∀ n : ℕ, s (n+1)= s n+Real.arctan (1/((n:ℝ)+1)))
        (M n : ℕ) (_hM : 32 ≤ M) (_hMn : M ≤ n),
      phaseRemainder s M-tailConstant/(M:ℝ)^26 ≤ s n-Real.log ((n:ℝ)+1/2) ∧
        s n-Real.log ((n:ℝ)+1/2) ≤ phaseRemainder s M+1/((n:ℝ)+1/2)^2

theorem d5checked_finite_phase_enclosure_sharp : d5cert_finite_phase_enclosure_sharp := ⟨d5serial_finite_phase_enclosure_sharp.down⟩

theorem finite_phase_enclosure_sharp (s : ℕ → ℝ)
    (step : ∀ n : ℕ, s (n+1)= s n+Real.arctan (1/((n:ℝ)+1)))
    (M n : ℕ) (hM : 32 ≤ M) (hMn : M ≤ n) : phaseRemainder s M-tailConstant/(M:ℝ)^26 ≤ s n-Real.log ((n:ℝ)+1/2) ∧
    s n-Real.log ((n:ℝ)+1/2) ≤ phaseRemainder s M+1/((n:ℝ)+1/2)^2 := by
  exact @d5cert_finite_phase_enclosure_sharp.down d5checked_finite_phase_enclosure_sharp s step M n hM hMn

end D5ArctanPhase12


/- Independent finite witnesses. Public Mathlib Lucas criterion is by Bolton Bailey;
modular reduction proof generation is from Mathlib's reduce_mod_char tactic.
No private lemma from any reduction is referenced or copied. -/
namespace D5ArctanPhase

def d5serial_lucas_from_factors : PLift (∀ (p g : ℕ) (fs : List ℕ) (_hprod : fs.prod= p-1)
    (_hprime : ∀ q ∈ fs, q.Prime)
    (_hfull : (g:ZMod p)^(p-1)=1)
    (_htest : ∀ q ∈ fs, (g:ZMod p)^((p-1)/q)≠1),
  p.Prime) := ⟨by
  intro p g fs hprod hprime hfull htest
  apply lucas_primality p (g:ZMod p) hfull
  intro q hq hd
  apply htest q
  exact mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (fun t ht => Nat.prime_iff.mp (hprime t ht)) (by simpa only [hprod] using hd)
⟩

structure d5cert_lucas_from_factors : Prop where
  down :
    ∀ (p g : ℕ) (fs : List ℕ) (_hprod : fs.prod= p-1)
        (_hprime : ∀ q ∈ fs, q.Prime)
        (_hfull : (g:ZMod p)^(p-1)=1)
        (_htest : ∀ q ∈ fs, (g:ZMod p)^((p-1)/q)≠1),
      p.Prime

theorem d5checked_lucas_from_factors : d5cert_lucas_from_factors := ⟨d5serial_lucas_from_factors.down⟩

lemma lucas_from_factors (p g : ℕ) (fs : List ℕ) (hprod : fs.prod= p-1)
    (hprime : ∀ q ∈ fs, q.Prime)
    (hfull : (g:ZMod p)^(p-1)=1)
    (htest : ∀ q ∈ fs, (g:ZMod p)^((p-1)/q)≠1) : p.Prime := by
  exact @d5cert_lucas_from_factors.down d5checked_lucas_from_factors p g fs hprod hprime hfull htest

def d5serial_mul_dvd_via_bezout : PLift (∀ (p q u v z : ℤ) (_hb : u*p+v*q=1)
    (_hp : p ∣ z) (_hq : q ∣ z),
  p*q ∣ z) := ⟨by
  intro p q u v z hb hp hq
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb'⟩ := hq
  refine ⟨u*b+v*a,?_⟩
  linear_combination -z*hb+u*p*hb'+v*q*ha
⟩

structure d5cert_mul_dvd_via_bezout : Prop where
  down :
    ∀ (p q u v z : ℤ) (_hb : u*p+v*q=1)
        (_hp : p ∣ z) (_hq : q ∣ z),
      p*q ∣ z

theorem d5checked_mul_dvd_via_bezout : d5cert_mul_dvd_via_bezout := ⟨d5serial_mul_dvd_via_bezout.down⟩

lemma mul_dvd_via_bezout (p q u v z : ℤ) (hb : u*p+v*q=1)
    (hp : p ∣ z) (hq : q ∣ z) : p*q ∣ z := by
  exact @d5cert_mul_dvd_via_bezout.down d5checked_mul_dvd_via_bezout p q u v z hb hp hq

def d5serial_residue_min_abs : PLift (∀ (M R L m : ℤ) (_hL : 0 ≤ L) (_hlo : L ≤ R)
    (_hhi : L ≤ M-R) (_hd : M ∣ m-R),
  L ≤ |m|) := ⟨by
  intro M R L m hL hlo hhi hd
  have hM : 0 ≤ M := by linarith
  obtain ⟨k,hk⟩ := hd
  by_cases h : 0 ≤ k
  · have hm : R ≤ m := by nlinarith only [hk,mul_nonneg hM h]
    exact hlo.trans (hm.trans (le_abs_self m))
  · have hk' : k ≤ -1 := by omega
    have hm : m ≤ R-M := by nlinarith only [hk,mul_nonneg hM (show 0 ≤ -1-k by omega)]
    exact hhi.trans ((by linarith : M-R ≤ -m).trans (neg_le_abs m))
⟩

structure d5cert_residue_min_abs : Prop where
  down :
    ∀ (M R L m : ℤ) (_hL : 0 ≤ L) (_hlo : L ≤ R)
        (_hhi : L ≤ M-R) (_hd : M ∣ m-R),
      L ≤ |m|

theorem d5checked_residue_min_abs : d5cert_residue_min_abs := ⟨d5serial_residue_min_abs.down⟩

lemma residue_min_abs (M R L m : ℤ) (hL : 0 ≤ L) (hlo : L ≤ R)
    (hhi : L ≤ M-R) (hd : M ∣ m-R) : L ≤ |m| := by
  exact @d5cert_residue_min_abs.down d5checked_residue_min_abs M R L m hL hlo hhi hd

def d5serial_crt_min_abs : PLift (∀ (p q a b R L u v m : ℤ) (_hb : u*p+v*q=1)
    (_hR1 : p ∣ R-a) (_hR2 : q ∣ R-b) (_hL : 0 ≤ L)
    (_hlo : L ≤ R) (_hhi : L ≤ p*q-R)
    (_h1 : p ∣ m-a) (_h2 : q ∣ m-b),
  L ≤ |m|) := ⟨by
  intro p q a b R L u v m hb hR1 hR2 hL hlo hhi h1 h2
  have hp : p ∣ m-R := by
    obtain ⟨x,hx⟩ := h1
    obtain ⟨y,hy⟩ := hR1
    exact ⟨x-y,by linear_combination hx-hy⟩
  have hq : q ∣ m-R := by
    obtain ⟨x,hx⟩ := h2
    obtain ⟨y,hy⟩ := hR2
    exact ⟨x-y,by linear_combination hx-hy⟩
  exact residue_min_abs _ _ _ _ hL hlo hhi
    (mul_dvd_via_bezout p q u v (m-R) hb hp hq)
⟩

structure d5cert_crt_min_abs : Prop where
  down :
    ∀ (p q a b R L u v m : ℤ) (_hb : u*p+v*q=1)
        (_hR1 : p ∣ R-a) (_hR2 : q ∣ R-b) (_hL : 0 ≤ L)
        (_hlo : L ≤ R) (_hhi : L ≤ p*q-R)
        (_h1 : p ∣ m-a) (_h2 : q ∣ m-b),
      L ≤ |m|

theorem d5checked_crt_min_abs : d5cert_crt_min_abs := ⟨d5serial_crt_min_abs.down⟩

lemma crt_min_abs (p q a b R L u v m : ℤ) (hb : u*p+v*q=1)
    (hR1 : p ∣ R-a) (hR2 : q ∣ R-b) (hL : 0 ≤ L)
    (hlo : L ≤ R) (hhi : L ≤ p*q-R)
    (h1 : p ∣ m-a) (h2 : q ∣ m-b) : L ≤ |m| := by
  exact @d5cert_crt_min_abs.down d5checked_crt_min_abs p q a b R L u v m hb hR1 hR2 hL hlo hhi h1 h2


set_option maxHeartbeats 4000000 in
def d5serial_prime_0_0 : PLift (Nat.Prime 614657) := ⟨by
  apply lucas_from_factors 614657 3 (List.replicate 8 2 ++ List.replicate 4 7)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_0_0 : Prop where
  down :
    Nat.Prime 614657

theorem d5checked_prime_0_0 : d5cert_prime_0_0 := ⟨d5serial_prime_0_0.down⟩

theorem prime_0_0 : Nat.Prime 614657 := by
  exact @d5cert_prime_0_0.down d5checked_prime_0_0

set_option maxHeartbeats 4000000 in
def d5serial_prime_0_1 : PLift (Nat.Prime 665857) := ⟨by
  apply lucas_from_factors 665857 5 (List.replicate 8 2 ++ List.replicate 2 3 ++ List.replicate 2 17)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_0_1 : Prop where
  down :
    Nat.Prime 665857

theorem d5checked_prime_0_1 : d5cert_prime_0_1 := ⟨d5serial_prime_0_1.down⟩

theorem prime_0_1 : Nat.Prime 665857 := by
  exact @d5cert_prime_0_1.down d5checked_prime_0_1

def d5serial_crt_bound_0 : PLift (∀ (m : ℤ) (_h1 : (614657:ℤ) ∣ m-784)
    (_h2 : (665857:ℤ) ∣ m-816),
  (2:ℤ)^32 ≤ |m|) := ⟨by
  intro m h1 h2
  apply crt_min_abs 614657 665857 784 816 49368636367 ((2:ℤ)^32) 23318 (-21525) m
  all_goals first | exact h1 | exact h2 | decide +kernel
⟩

structure d5cert_crt_bound_0 : Prop where
  down :
    ∀ (m : ℤ) (_h1 : (614657:ℤ) ∣ m-784)
        (_h2 : (665857:ℤ) ∣ m-816),
      (2:ℤ)^32 ≤ |m|

theorem d5checked_crt_bound_0 : d5cert_crt_bound_0 := ⟨d5serial_crt_bound_0.down⟩

theorem crt_bound_0 (m : ℤ) (h1 : (614657:ℤ) ∣ m-784)
    (h2 : (665857:ℤ) ∣ m-816) : (2:ℤ)^32 ≤ |m| := by
  exact @d5cert_crt_bound_0.down d5checked_crt_bound_0 m h1 h2

set_option maxHeartbeats 4000000 in
def d5serial_prime_1_0 : PLift (Nat.Prime 53794308097) := ⟨by
  apply lucas_from_factors 53794308097 10 (List.replicate 18 2 ++ List.replicate 2 3 ++ List.replicate 2 151)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_1_0 : Prop where
  down :
    Nat.Prime 53794308097

theorem d5checked_prime_1_0 : d5cert_prime_1_0 := ⟨d5serial_prime_1_0.down⟩

theorem prime_1_0 : Nat.Prime 53794308097 := by
  exact @d5cert_prime_1_0.down d5checked_prime_1_0

set_option maxHeartbeats 4000000 in
def d5serial_prime_1_1 : PLift (Nat.Prime 64751927297) := ⟨by
  apply lucas_from_factors 64751927297 5 (List.replicate 18 2 ++ List.replicate 2 7 ++ List.replicate 2 71)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_1_1 : Prop where
  down :
    Nat.Prime 64751927297

theorem d5checked_prime_1_1 : d5cert_prime_1_1 := ⟨d5serial_prime_1_1.down⟩

theorem prime_1_1 : Nat.Prime 64751927297 := by
  exact @d5cert_prime_1_1.down d5checked_prime_1_1

def d5serial_crt_bound_1 : PLift (∀ (m : ℤ) (_h1 : (53794308097:ℤ) ∣ m-231936)
    (_h2 : (64751927297:ℤ) ∣ m-254464),
  (2:ℤ)^64 ≤ |m|) := ⟨by
  intro m h1 h2
  apply crt_min_abs 53794308097 64751927297 231936 254464 1598651703805290092462 ((2:ℤ)^64) 60574033812 (-50323416979) m
  all_goals first | exact h1 | exact h2 | decide +kernel
⟩

structure d5cert_crt_bound_1 : Prop where
  down :
    ∀ (m : ℤ) (_h1 : (53794308097:ℤ) ∣ m-231936)
        (_h2 : (64751927297:ℤ) ∣ m-254464),
      (2:ℤ)^64 ≤ |m|

theorem d5checked_crt_bound_1 : d5cert_crt_bound_1 := ⟨d5serial_crt_bound_1.down⟩

theorem crt_bound_1 (m : ℤ) (h1 : (53794308097:ℤ) ∣ m-231936)
    (h2 : (64751927297:ℤ) ∣ m-254464) : (2:ℤ)^64 ≤ |m| := by
  exact @d5cert_crt_bound_1.down d5checked_crt_bound_1 m h1 h2

set_option maxHeartbeats 4000000 in
def d5serial_prime_2_0 : PLift (Nat.Prime 254031166481367040001) := ⟨by
  apply lucas_from_factors 254031166481367040001 3 (List.replicate 50 2 ++ List.replicate 4 5 ++ List.replicate 2 19)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_2_0 : Prop where
  down :
    Nat.Prime 254031166481367040001

theorem d5checked_prime_2_0 : d5cert_prime_2_0 := ⟨d5serial_prime_2_0.down⟩

theorem prime_2_0 : Nat.Prime 254031166481367040001 := by
  exact @d5cert_prime_2_0.down d5checked_prime_2_0

set_option maxHeartbeats 4000000 in
def d5serial_prime_2_1 : PLift (Nat.Prime 278107410089289711617) := ⟨by
  apply lucas_from_factors 278107410089289711617 3 (List.replicate 50 2 ++ List.replicate 2 7 ++ List.replicate 2 71)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_2_1 : Prop where
  down :
    Nat.Prime 278107410089289711617

theorem d5checked_prime_2_1 : d5cert_prime_2_1 := ⟨d5serial_prime_2_1.down⟩

theorem prime_2_1 : Nat.Prime 278107410089289711617 := by
  exact @d5cert_prime_2_1.down d5checked_prime_2_1

def d5serial_crt_bound_2 : PLift (∀ (m : ℤ) (_h1 : (254031166481367040001:ℤ) ∣ m-15938355200)
    (_h2 : (278107410089289711617:ℤ) ∣ m-16676552704),
  (2:ℤ)^100 ≤ |m|) := ⟨by
  intro m h1 h2
  apply crt_min_abs 254031166481367040001 278107410089289711617 15938355200 16676552704 13664418274711087450310832561928655696597 ((2:ℤ)^100) 225136427986143574544 (-205645974698790910479) m
  all_goals first | exact h1 | exact h2 | decide +kernel
⟩

structure d5cert_crt_bound_2 : Prop where
  down :
    ∀ (m : ℤ) (_h1 : (254031166481367040001:ℤ) ∣ m-15938355200)
        (_h2 : (278107410089289711617:ℤ) ∣ m-16676552704),
      (2:ℤ)^100 ≤ |m|

theorem d5checked_crt_bound_2 : d5cert_crt_bound_2 := ⟨d5serial_crt_bound_2.down⟩

theorem crt_bound_2 (m : ℤ) (h1 : (254031166481367040001:ℤ) ∣ m-15938355200)
    (h2 : (278107410089289711617:ℤ) ∣ m-16676552704) : (2:ℤ)^100 ≤ |m| := by
  exact @d5cert_crt_bound_2.down d5checked_crt_bound_2 m h1 h2

set_option maxHeartbeats 4000000 in
def d5serial_prime_3_0 : PLift (Nat.Prime 894243326461160688323664730299931033601) := ⟨by
  apply lucas_from_factors 894243326461160688323664730299931033601 3 (List.replicate 112 2 ++ List.replicate 2 5 ++ List.replicate 2 83)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_3_0 : Prop where
  down :
    Nat.Prime 894243326461160688323664730299931033601

theorem d5checked_prime_3_0 : d5cert_prime_3_0 := ⟨d5serial_prime_3_0.down⟩

theorem prime_3_0 : Nat.Prime 894243326461160688323664730299931033601 := by
  exact @d5cert_prime_3_0.down d5checked_prime_3_0

set_option maxHeartbeats 4000000 in
def d5serial_prime_3_1 : PLift (Nat.Prime 1251764118952434779513760585544709963777) := ⟨by
  apply lucas_from_factors 1251764118952434779513760585544709963777 3 (List.replicate 112 2 ++ List.replicate 2 491)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_3_1 : Prop where
  down :
    Nat.Prime 1251764118952434779513760585544709963777

theorem d5checked_prime_3_1 : d5cert_prime_3_1 := ⟨d5serial_prime_3_1.down⟩

theorem prime_3_1 : Nat.Prime 1251764118952434779513760585544709963777 := by
  exact @d5cert_prime_3_1.down d5checked_prime_3_1

def d5serial_crt_bound_3 : PLift (∀ (m : ℤ) (_h1 : (894243326461160688323664730299931033601:ℤ) ∣ m-29903901525740093440)
    (_h2 : (1251764118952434779513760585544709963777:ℤ) ∣ m-35380278672622616576),
  (2:ℤ)^160 ≤ |m|) := ⟨by
  intro m h1 h2
  apply crt_min_abs 894243326461160688323664730299931033601 1251764118952434779513760585544709963777 29903901525740093440 35380278672622616576 894516951220713581253010664887375986862209378880568525299932975312348861121634 ((2:ℤ)^160) 235296604385984712316233926726867390807 (-168092706145968438320163712737771688278) m
  all_goals first | exact h1 | exact h2 | decide +kernel
⟩

structure d5cert_crt_bound_3 : Prop where
  down :
    ∀ (m : ℤ) (_h1 : (894243326461160688323664730299931033601:ℤ) ∣ m-29903901525740093440)
        (_h2 : (1251764118952434779513760585544709963777:ℤ) ∣ m-35380278672622616576),
      (2:ℤ)^160 ≤ |m|

theorem d5checked_crt_bound_3 : d5cert_crt_bound_3 := ⟨d5serial_crt_bound_3.down⟩

theorem crt_bound_3 (m : ℤ) (h1 : (894243326461160688323664730299931033601:ℤ) ∣ m-29903901525740093440)
    (h2 : (1251764118952434779513760585544709963777:ℤ) ∣ m-35380278672622616576) : (2:ℤ)^160 ≤ |m| := by
  exact @d5cert_crt_bound_3.down d5checked_crt_bound_3 m h1 h2

set_option maxHeartbeats 4000000 in
def d5serial_prime_4_0 : PLift (Nat.Prime 52614058943912505055332653977786188707613571547137) := ⟨by
  apply lucas_from_factors 52614058943912505055332653977786188707613571547137 5 (List.replicate 162 2 ++ List.replicate 2 3)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_4_0 : Prop where
  down :
    Nat.Prime 52614058943912505055332653977786188707613571547137

theorem d5checked_prime_4_0 : d5cert_prime_4_0 := ⟨d5serial_prime_4_0.down⟩

theorem prime_4_0 : Nat.Prime 52614058943912505055332653977786188707613571547137 := by
  exact @d5cert_prime_4_0.down d5checked_prime_4_0

set_option maxHeartbeats 4000000 in
def d5serial_prime_4_1 : PLift (Nat.Prime 6366301132213413111695251131312128833621242157203457) := ⟨by
  apply lucas_from_factors 6366301132213413111695251131312128833621242157203457 7 (List.replicate 162 2 ++ List.replicate 2 3 ++ List.replicate 2 11)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_4_1 : Prop where
  down :
    Nat.Prime 6366301132213413111695251131312128833621242157203457

theorem d5checked_prime_4_1 : d5cert_prime_4_1 := ⟨d5serial_prime_4_1.down⟩

theorem prime_4_1 : Nat.Prime 6366301132213413111695251131312128833621242157203457 := by
  exact @d5cert_prime_4_1.down d5checked_prime_4_1

def d5serial_crt_bound_4 : PLift (∀ (m : ℤ) (_h1 : (52614058943912505055332653977786188707613571547137:ℤ) ∣ m-7253554917687775048237056)
    (_h2 : (6366301132213413111695251131312128833621242157203457:ℤ) ∣ m-79789104094565525530607616),
  (2:ℤ)^200 ≤ |m|) := ⟨by
  intro m h1 h2
  apply crt_min_abs 52614058943912505055332653977786188707613571547137 6366301132213413111695251131312128833621242157203457 7253554917687775048237056 79789104094565525530607616 3848192907087321069832421956618076527472259927395178484355862679255443832832 ((2:ℤ)^200) 2493467943450253468747306693097250459834986511571355 (-20607173086365731146671956141299590577148648855962) m
  all_goals first | exact h1 | exact h2 | decide +kernel
⟩

structure d5cert_crt_bound_4 : Prop where
  down :
    ∀ (m : ℤ) (_h1 : (52614058943912505055332653977786188707613571547137:ℤ) ∣ m-7253554917687775048237056)
        (_h2 : (6366301132213413111695251131312128833621242157203457:ℤ) ∣ m-79789104094565525530607616),
      (2:ℤ)^200 ≤ |m|

theorem d5checked_crt_bound_4 : d5cert_crt_bound_4 := ⟨d5serial_crt_bound_4.down⟩

theorem crt_bound_4 (m : ℤ) (h1 : (52614058943912505055332653977786188707613571547137:ℤ) ∣ m-7253554917687775048237056)
    (h2 : (6366301132213413111695251131312128833621242157203457:ℤ) ∣ m-79789104094565525530607616) : (2:ℤ)^200 ≤ |m| := by
  exact @d5cert_crt_bound_4.down d5checked_crt_bound_4 m h1 h2

set_option maxHeartbeats 4000000 in
def d5serial_prime_5_0 : PLift (Nat.Prime 3043525229221302695569831000058075494016068257075869315249587250790401) := ⟨by
  apply lucas_from_factors 3043525229221302695569831000058075494016068257075869315249587250790401 3 (List.replicate 218 2 ++ List.replicate 2 5 ++ List.replicate 2 17)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_5_0 : Prop where
  down :
    Nat.Prime 3043525229221302695569831000058075494016068257075869315249587250790401

theorem d5checked_prime_5_0 : d5cert_prime_5_0 := ⟨d5serial_prime_5_0.down⟩

theorem prime_5_0 : Nat.Prime 3043525229221302695569831000058075494016068257075869315249587250790401 := by
  exact @d5cert_prime_5_0.down d5checked_prime_5_0

set_option maxHeartbeats 4000000 in
def d5serial_prime_5_1 : PLift (Nat.Prime 3225188932349563842623739597812406989766162296641816532163273687040001) := ⟨by
  apply lucas_from_factors 3225188932349563842623739597812406989766162296641816532163273687040001 3 (List.replicate 216 2 ++ List.replicate 4 5 ++ List.replicate 2 7)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_5_1 : Prop where
  down :
    Nat.Prime 3225188932349563842623739597812406989766162296641816532163273687040001

theorem d5checked_prime_5_1 : d5cert_prime_5_1 := ⟨d5serial_prime_5_1.down⟩

theorem prime_5_1 : Nat.Prime 3225188932349563842623739597812406989766162296641816532163273687040001 := by
  exact @d5cert_prime_5_1.down d5checked_prime_5_1

def d5serial_crt_bound_5 : PLift (∀ (m : ℤ) (_h1 : (3043525229221302695569831000058075494016068257075869315249587250790401:ℤ) ∣ m-55168154121932543553136523497963520)
    (_h2 : (3225188932349563842623739597812406989766162296641816532163273687040001:ℤ) ∣ m-56790746890224677187052303600844800),
  (2:ℤ)^256 ≤ |m|) := ⟨by
  intro m h1 h2
  apply crt_min_abs 3043525229221302695569831000058075494016068257075869315249587250790401 3225188932349563842623739597812406989766162296641816532163273687040001 55168154121932543553136523497963520 56790746890224677187052303600844800 9673683828312501548555488339826863008169855584781876669797046652345333551123849719582766533465277485207783576515924658815497272161420242292 ((2:ℤ)^256) 607644291602091738465342243066105664738552316758603114755399390311902 (-573417796809810652788518884068912774234911410753424653597748322612701) m
  all_goals first | exact h1 | exact h2 | decide +kernel
⟩

structure d5cert_crt_bound_5 : Prop where
  down :
    ∀ (m : ℤ) (_h1 : (3043525229221302695569831000058075494016068257075869315249587250790401:ℤ) ∣ m-55168154121932543553136523497963520)
        (_h2 : (3225188932349563842623739597812406989766162296641816532163273687040001:ℤ) ∣ m-56790746890224677187052303600844800),
      (2:ℤ)^256 ≤ |m|

theorem d5checked_crt_bound_5 : d5cert_crt_bound_5 := ⟨d5serial_crt_bound_5.down⟩

theorem crt_bound_5 (m : ℤ) (h1 : (3043525229221302695569831000058075494016068257075869315249587250790401:ℤ) ∣ m-55168154121932543553136523497963520)
    (h2 : (3225188932349563842623739597812406989766162296641816532163273687040001:ℤ) ∣ m-56790746890224677187052303600844800) : (2:ℤ)^256 ≤ |m| := by
  exact @d5cert_crt_bound_5.down d5checked_crt_bound_5 m h1 h2

end D5ArctanPhase


namespace D5ArctanPhase
open Arxiv.«2607.05739»

def d5serial_canonical_initial : PLift (A 0=1 ∧ B 0=0) := ⟨by
  simp [A,B,gaussProd]
⟩

structure d5cert_canonical_initial : Prop where
  down :
    A 0=1 ∧ B 0=0

theorem d5checked_canonical_initial : d5cert_canonical_initial := ⟨d5serial_canonical_initial.down⟩

lemma canonical_initial : A 0=1 ∧ B 0=0 := by
  exact @d5cert_canonical_initial.down d5checked_canonical_initial

def d5serial_canonical_recurrences : PLift (∀ (n : ℕ),
  A (n+1)= A n-((n:ℤ)+1)*B n ∧ B (n+1)=((n:ℤ)+1)*A n+B n) := ⟨by
  intro n
  have hg : gaussProd (n+1)= gaussProd n*(⟨1,((n+1:ℕ):ℤ)⟩:GaussianInt) :=
    Finset.prod_Icc_succ_top (by omega : 1 ≤ n+1) _
  constructor <;> simp [A,B,hg,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
⟩

structure d5cert_canonical_recurrences : Prop where
  down :
    ∀ (n : ℕ),
      A (n+1)= A n-((n:ℤ)+1)*B n ∧ B (n+1)=((n:ℤ)+1)*A n+B n

theorem d5checked_canonical_recurrences : d5cert_canonical_recurrences := ⟨d5serial_canonical_recurrences.down⟩

lemma canonical_recurrences (n : ℕ) : A (n+1)= A n-((n:ℤ)+1)*B n ∧ B (n+1)=((n:ℤ)+1)*A n+B n := by
  exact @d5cert_canonical_recurrences.down d5checked_canonical_recurrences n

end D5ArctanPhase

namespace D5ArctanPhase

/-- Integer-neighbor brackets suffice for every point of a finite index band. -/
def d5serial_grid_gap_from_cells : PLift (∀ (lo hi : ℕ) (jlo jhi : ℤ) (delta : ℝ)
    (cell : ℤ → ℕ)
    (_hlow : ((jlo-1:ℤ):ℝ)*(Real.pi/2)+delta< sigma lo)
    (_hhigh : sigma hi+delta<((jhi+1:ℤ):ℝ)*(Real.pi/2))
    (_hcells : ∀ j : ℤ, jlo ≤ j → j ≤ jhi →
      sigma (cell j)+delta<(j:ℝ)*(Real.pi/2) ∧
      (j:ℝ)*(Real.pi/2)+delta< sigma (cell j+1)),
  ∀ n, lo ≤ n → n ≤ hi → ∀ j : ℤ, delta < |sigma n-(j:ℝ)*(Real.pi/2)|) := ⟨by
  intro lo hi jlo jhi delta cell hlow hhigh hcells
  intro n hnlo hnhi j
  have hp : 0 ≤ Real.pi/2 := by linarith [Real.pi_pos]
  have hslo := sigma_monotone hnlo
  have hshi := sigma_monotone hnhi
  by_cases hjlo : j< jlo
  · have hj : j ≤ jlo-1 := by omega
    have hjR : (j:ℝ) ≤ ((jlo-1:ℤ):ℝ) := by exact_mod_cast hj
    have hmul := mul_le_mul_of_nonneg_right hjR hp
    have habs := le_abs_self (sigma n-(j:ℝ)*(Real.pi/2))
    linarith only [hlow,hslo,hmul,habs]
  by_cases hjhi : jhi< j
  · have hj : jhi+1 ≤ j := by omega
    have hjR : ((jhi+1:ℤ):ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
    have hmul := mul_le_mul_of_nonneg_right hjR hp
    have habs := neg_le_abs (sigma n-(j:ℝ)*(Real.pi/2))
    linarith only [hhigh,hshi,hmul,habs]
  have hc := hcells j (by omega) (by omega)
  by_cases hn : n ≤ cell j
  · have hs := sigma_monotone hn
    have habs := neg_le_abs (sigma n-(j:ℝ)*(Real.pi/2))
    linarith only [hc.1,hs,habs]
  · have hs := sigma_monotone (by omega : cell j+1 ≤ n)
    have habs := le_abs_self (sigma n-(j:ℝ)*(Real.pi/2))
    linarith only [hc.2,hs,habs]
⟩

structure d5cert_grid_gap_from_cells : Prop where
  down :
    ∀ (lo hi : ℕ) (jlo jhi : ℤ) (delta : ℝ)
        (cell : ℤ → ℕ)
        (_hlow : ((jlo-1:ℤ):ℝ)*(Real.pi/2)+delta< sigma lo)
        (_hhigh : sigma hi+delta<((jhi+1:ℤ):ℝ)*(Real.pi/2))
        (_hcells : ∀ j : ℤ, jlo ≤ j → j ≤ jhi →
          sigma (cell j)+delta<(j:ℝ)*(Real.pi/2) ∧
          (j:ℝ)*(Real.pi/2)+delta< sigma (cell j+1)),
      ∀ n, lo ≤ n → n ≤ hi → ∀ j : ℤ, delta < |sigma n-(j:ℝ)*(Real.pi/2)|

theorem d5checked_grid_gap_from_cells : d5cert_grid_gap_from_cells := ⟨d5serial_grid_gap_from_cells.down⟩

theorem grid_gap_from_cells (lo hi : ℕ) (jlo jhi : ℤ) (delta : ℝ)
    (cell : ℤ → ℕ)
    (hlow : ((jlo-1:ℤ):ℝ)*(Real.pi/2)+delta< sigma lo)
    (hhigh : sigma hi+delta<((jhi+1:ℤ):ℝ)*(Real.pi/2))
    (hcells : ∀ j : ℤ, jlo ≤ j → j ≤ jhi →
      sigma (cell j)+delta<(j:ℝ)*(Real.pi/2) ∧
      (j:ℝ)*(Real.pi/2)+delta< sigma (cell j+1)) : ∀ n, lo ≤ n → n ≤ hi → ∀ j : ℤ, delta < |sigma n-(j:ℝ)*(Real.pi/2)| := by
  exact @d5cert_grid_gap_from_cells.down d5checked_grid_gap_from_cells lo hi jlo jhi delta cell hlow hhigh hcells

end D5ArctanPhase


namespace D5ArctanPhase

def d5serial_integer_congruence_iff : PLift (∀ (p : ℕ) (m : ℤ) (a : ℕ),
  (m:ZMod p)=(a:ZMod p) ↔ (p:ℤ) ∣ m-(a:ℤ)) := ⟨by
  intro p m a
  constructor
  · intro h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (m-(a:ℤ)) p).mp
    simpa only [Int.cast_sub,Int.cast_natCast,sub_eq_zero] using h
  · intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (m-(a:ℤ)) p).mpr h
    simpa only [Int.cast_sub,Int.cast_natCast,sub_eq_zero] using hz
⟩

structure d5cert_integer_congruence_iff : Prop where
  down :
    ∀ (p : ℕ) (m : ℤ) (a : ℕ),
      (m:ZMod p)=(a:ZMod p) ↔ (p:ℤ) ∣ m-(a:ℤ)

theorem d5checked_integer_congruence_iff : d5cert_integer_congruence_iff := ⟨d5serial_integer_congruence_iff.down⟩

lemma integer_congruence_iff (p : ℕ) (m : ℤ) (a : ℕ) : (m:ZMod p)=(a:ZMod p) ↔ (p:ℤ) ∣ m-(a:ℤ) := by
  exact @d5cert_integer_congruence_iff.down d5checked_integer_congruence_iff p m a

/-- Generic closure of a finite band from checked quotient and grid bounds.
The actual application supplies the public signed-residue theorem and the
finite arithmetic certificates; no hypothesis is being submitted as a reduction. -/
def d5serial_exclude_band : PLift (∀ (a b : ℕ → ℤ) (_ha0 : a 0=1) (_hb0 : b 0=0)
    (_ha : ∀ n, a (n+1)= a n-((n:ℤ)+1)*b n)
    (_hb : ∀ n, b (n+1)=((n:ℤ)+1)*a n+b n)
    (lo hi : ℕ) (L : ℤ) (delta : ℝ) (_hL : 0< L)
    (_hinv : 1/(L:ℝ)< delta)
    (_lower : ∀ n, lo ≤ n → n ≤ hi → ∀ m : ℤ, b n= a n*m → L ≤ |m|)
    (_gap : ∀ n, lo ≤ n → n ≤ hi → ∀ j : ℤ, delta < |sigma n-(j:ℝ)*(Real.pi/2)|),
  ∀ n, lo ≤ n → n ≤ hi → ¬∃ m : ℤ, b n= a n*m) := ⟨by
  intro a b ha0 hb0 ha hb lo hi L delta hL hinv lower gap
  intro n hnlo hnhi hvalue
  obtain ⟨m,hm⟩ := hvalue
  have hlow := lower n hnlo hnhi m hm
  have hm0 : m≠0 := by
    intro hz
    rw [hz,abs_zero] at hlow
    omega
  obtain ⟨j,hj⟩ := integer_near_grid a b ha0 hb0 ha hb n m hm hm0
  have hLr : 0<(L:ℝ) := by exact_mod_cast hL
  have hmR : (L:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast hlow
  have hinvm : 1/|(m:ℝ)| ≤ 1/(L:ℝ) := one_div_le_one_div_of_le hLr hmR
  have hgap := gap n hnlo hnhi j
  linarith only [hj,hinvm,hinv,hgap]
⟩

structure d5cert_exclude_band : Prop where
  down :
    ∀ (a b : ℕ → ℤ) (_ha0 : a 0=1) (_hb0 : b 0=0)
        (_ha : ∀ n, a (n+1)= a n-((n:ℤ)+1)*b n)
        (_hb : ∀ n, b (n+1)=((n:ℤ)+1)*a n+b n)
        (lo hi : ℕ) (L : ℤ) (delta : ℝ) (_hL : 0< L)
        (_hinv : 1/(L:ℝ)< delta)
        (_lower : ∀ n, lo ≤ n → n ≤ hi → ∀ m : ℤ, b n= a n*m → L ≤ |m|)
        (_gap : ∀ n, lo ≤ n → n ≤ hi → ∀ j : ℤ, delta < |sigma n-(j:ℝ)*(Real.pi/2)|),
      ∀ n, lo ≤ n → n ≤ hi → ¬∃ m : ℤ, b n= a n*m

theorem d5checked_exclude_band : d5cert_exclude_band := ⟨d5serial_exclude_band.down⟩

theorem exclude_band (a b : ℕ → ℤ) (ha0 : a 0=1) (hb0 : b 0=0)
    (ha : ∀ n, a (n+1)= a n-((n:ℤ)+1)*b n)
    (hb : ∀ n, b (n+1)=((n:ℤ)+1)*a n+b n)
    (lo hi : ℕ) (L : ℤ) (delta : ℝ) (hL : 0< L)
    (hinv : 1/(L:ℝ)< delta)
    (lower : ∀ n, lo ≤ n → n ≤ hi → ∀ m : ℤ, b n= a n*m → L ≤ |m|)
    (gap : ∀ n, lo ≤ n → n ≤ hi → ∀ j : ℤ, delta < |sigma n-(j:ℝ)*(Real.pi/2)|) : ∀ n, lo ≤ n → n ≤ hi → ¬∃ m : ℤ, b n= a n*m := by
  exact @d5cert_exclude_band.down d5checked_exclude_band a b ha0 hb0 ha hb lo hi L delta hL hinv lower gap

end D5ArctanPhase


noncomputable section
namespace D5ArctanPhase
open Finset

/-- Fixed-scale integer powers; each step rounds downward. -/
def logPower (S a b : ℕ) : ℕ → ℕ
  | 0 => S*a/b
  | j+1 => logPower S a b j*a^2/b^2

def logApproxTerm (S a b j : ℕ) : ℕ := 2*logPower S a b j/(2*j+1)

def logApprox (S a b N : ℕ) : ℕ := ∑ j ∈ range N, logApproxTerm S a b j

def d5serial_logPower_error : PLift (∀ (S a b : ℕ) (_hb : 0< b) (_hab : a ≤ b) (j : ℕ),
  0 ≤ (S:ℝ)*((a:ℝ)/(b:ℝ))^(2*j+1)-(logPower S a b j:ℝ) ∧
    (S:ℝ)*((a:ℝ)/(b:ℝ))^(2*j+1)-(logPower S a b j:ℝ) ≤ (j:ℝ)+1) := ⟨by
  intro S a b hb hab j
  let x : ℝ := (a:ℝ)/(b:ℝ)
  have hbR : 0<(b:ℝ) := by exact_mod_cast hb
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    exact (div_le_one hbR).mpr (by exact_mod_cast hab)
  have hx2 : x^2 ≤ 1 := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  change 0 ≤ (S:ℝ)*x^(2*j+1)-(logPower S a b j:ℝ) ∧
    (S:ℝ)*x^(2*j+1)-(logPower S a b j:ℝ) ≤ (j:ℝ)+1
  induction j with
  | zero =>
    have hq := quotient_real_bounds (S*a) b hb
    have he : ((S*a:ℕ):ℝ)/(b:ℝ)=(S:ℝ)*x := by
      dsimp [x]
      push_cast
      ring
    rw [he] at hq
    simpa only [logPower,Nat.cast_zero,mul_zero,zero_add,pow_one] using
      (show 0 ≤ (S:ℝ)*x-((S*a/b:ℕ):ℝ) ∧
          (S:ℝ)*x-((S*a/b:ℕ):ℝ) ≤ 1 by constructor <;> linarith [hq.1,hq.2])
  | succ j ih =>
    have hq := quotient_real_bounds (logPower S a b j*a^2) (b^2) (pow_pos hb 2)
    have he : ((logPower S a b j*a^2:ℕ):ℝ)/((b^2:ℕ):ℝ)=
        (logPower S a b j:ℝ)*x^2 := by
      dsimp [x]
      push_cast
      rw [div_pow]
      ring
    rw [he] at hq
    change (logPower S a b (j+1):ℝ) ≤ (logPower S a b j:ℝ)*x^2 ∧
      (logPower S a b j:ℝ)*x^2<(logPower S a b (j+1):ℝ)+1 at hq
    have hi : 0 ≤ ((S:ℝ)*x^(2*j+1)-(logPower S a b j:ℝ))*x^2 :=
      mul_nonneg ih.1 (sq_nonneg x)
    have hi' : ((S:ℝ)*x^(2*j+1)-(logPower S a b j:ℝ))*x^2 ≤ (j:ℝ)+1 := by
      calc
        _  ≤  ((S:ℝ)*x^(2*j+1)-(logPower S a b j:ℝ))*1 :=
          mul_le_mul_of_nonneg_left hx2 ih.1
        _  ≤  _ := by simpa only [mul_one] using ih.2
    have he' : (S:ℝ)*x^(2*(j+1)+1)-(logPower S a b (j+1):ℝ)=
        ((S:ℝ)*x^(2*j+1)-(logPower S a b j:ℝ))*x^2+
        ((logPower S a b j:ℝ)*x^2-(logPower S a b (j+1):ℝ)) := by
      have hexp : 2*(j+1)+1=(2*j+1)+2 := by omega
      rw [hexp,pow_add]
      ring
    rw [he']
    constructor
    · linarith only [hi,hq.1]
    · push_cast
      linarith only [hi',hq.2]
⟩

structure d5cert_logPower_error : Prop where
  down :
    ∀ (S a b : ℕ) (_hb : 0< b) (_hab : a ≤ b) (j : ℕ),
      0 ≤ (S:ℝ)*((a:ℝ)/(b:ℝ))^(2*j+1)-(logPower S a b j:ℝ) ∧
        (S:ℝ)*((a:ℝ)/(b:ℝ))^(2*j+1)-(logPower S a b j:ℝ) ≤ (j:ℝ)+1

theorem d5checked_logPower_error : d5cert_logPower_error := ⟨d5serial_logPower_error.down⟩

lemma logPower_error (S a b : ℕ) (hb : 0< b) (hab : a ≤ b) (j : ℕ) : 0 ≤ (S:ℝ)*((a:ℝ)/(b:ℝ))^(2*j+1)-(logPower S a b j:ℝ) ∧
    (S:ℝ)*((a:ℝ)/(b:ℝ))^(2*j+1)-(logPower S a b j:ℝ) ≤ (j:ℝ)+1 := by
  exact @d5cert_logPower_error.down d5checked_logPower_error S a b hb hab j

def d5serial_logApproxTerm_error : PLift (∀ (S a b j : ℕ) (_hb : 0< b) (_hab : a ≤ b),
  0 ≤ 2*(S:ℝ)*((a:ℝ)/(b:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ)-
        (logApproxTerm S a b j:ℝ) ∧
    2*(S:ℝ)*((a:ℝ)/(b:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ)-
        (logApproxTerm S a b j:ℝ) ≤ 3) := ⟨by
  intro S a b j hb hab
  let e : ℝ := (S:ℝ)*((a:ℝ)/(b:ℝ))^(2*j+1)-(logPower S a b j:ℝ)
  let d : ℝ := ((2*j+1:ℕ):ℝ)
  have hd : 0< d := by dsimp [d]; positivity
  have hp := logPower_error S a b hb hab j
  have he0 : 0 ≤ e := hp.1
  have he1 : e ≤ (j:ℝ)+1 := hp.2
  have hq := quotient_real_bounds (2*logPower S a b j) (2*j+1) (by omega)
  have hq0 : 0 ≤ 2*(logPower S a b j:ℝ)/d-(logApproxTerm S a b j:ℝ) := by
    simpa only [logApproxTerm,Nat.cast_mul,Nat.cast_ofNat,d] using sub_nonneg.mpr hq.1
  have hq1 : 2*(logPower S a b j:ℝ)/d-(logApproxTerm S a b j:ℝ) ≤ 1 := by
    dsimp only [logApproxTerm]
    push_cast at hq
    dsimp only [d]
    push_cast
    linarith only [hq.2]
  have hsmall0 : 0 ≤ 2*e/d := by positivity
  have hsmall1 : 2*e/d ≤ 2 := by
    apply (div_le_iff₀ hd).mpr
    dsimp only [d]
    push_cast
    have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
    linarith only [he1,hj]
  have heq : 2*(S:ℝ)*((a:ℝ)/(b:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ)-
      (logApproxTerm S a b j:ℝ)=
      2*e/d+(2*(logPower S a b j:ℝ)/d-(logApproxTerm S a b j:ℝ)) := by
    dsimp only [e,d]
    ring
  rw [heq]
  constructor <;> linarith only [hq0,hq1,hsmall0,hsmall1]
⟩

structure d5cert_logApproxTerm_error : Prop where
  down :
    ∀ (S a b j : ℕ) (_hb : 0< b) (_hab : a ≤ b),
      0 ≤ 2*(S:ℝ)*((a:ℝ)/(b:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ)-
            (logApproxTerm S a b j:ℝ) ∧
        2*(S:ℝ)*((a:ℝ)/(b:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ)-
            (logApproxTerm S a b j:ℝ) ≤ 3

theorem d5checked_logApproxTerm_error : d5cert_logApproxTerm_error := ⟨d5serial_logApproxTerm_error.down⟩

lemma logApproxTerm_error (S a b j : ℕ) (hb : 0< b) (hab : a ≤ b) : 0 ≤ 2*(S:ℝ)*((a:ℝ)/(b:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ)-
        (logApproxTerm S a b j:ℝ) ∧
    2*(S:ℝ)*((a:ℝ)/(b:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ)-
        (logApproxTerm S a b j:ℝ) ≤ 3 := by
  exact @d5cert_logApproxTerm_error.down d5checked_logApproxTerm_error S a b j hb hab

def d5serial_logApprox_sum_error : PLift (∀ (S a b N : ℕ) (_hb : 0< b) (_hab : a ≤ b),
  0 ≤ 2*(S:ℝ)*(∑ j ∈ range N, ((a:ℝ)/(b:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ))-
        (logApprox S a b N:ℝ) ∧
    2*(S:ℝ)*(∑ j ∈ range N, ((a:ℝ)/(b:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ))-
        (logApprox S a b N:ℝ) ≤ 3*(N:ℝ)) := ⟨by
  intro S a b N hb hab
  have he : 2*(S:ℝ)*(∑ j ∈ range N, ((a:ℝ)/(b:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ))-
      (logApprox S a b N:ℝ)=
      ∑ j ∈ range N, (2*(S:ℝ)*((a:ℝ)/(b:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ)-
        (logApproxTerm S a b j:ℝ)) := by
    simp only [logApprox,Nat.cast_sum,mul_sum,sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro j hj
    ring
  rw [he]
  constructor
  · exact sum_nonneg fun j _ => (logApproxTerm_error S a b j hb hab).1
  · calc
      _  ≤  ∑ _j ∈ range N, (3:ℝ) :=
        sum_le_sum fun j _ => (logApproxTerm_error S a b j hb hab).2
      _ = _ := by simp [mul_comm]
⟩

structure d5cert_logApprox_sum_error : Prop where
  down :
    ∀ (S a b N : ℕ) (_hb : 0< b) (_hab : a ≤ b),
      0 ≤ 2*(S:ℝ)*(∑ j ∈ range N, ((a:ℝ)/(b:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ))-
            (logApprox S a b N:ℝ) ∧
        2*(S:ℝ)*(∑ j ∈ range N, ((a:ℝ)/(b:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ))-
            (logApprox S a b N:ℝ) ≤ 3*(N:ℝ)

theorem d5checked_logApprox_sum_error : d5cert_logApprox_sum_error := ⟨d5serial_logApprox_sum_error.down⟩

lemma logApprox_sum_error (S a b N : ℕ) (hb : 0< b) (hab : a ≤ b) : 0 ≤ 2*(S:ℝ)*(∑ j ∈ range N, ((a:ℝ)/(b:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ))-
        (logApprox S a b N:ℝ) ∧
    2*(S:ℝ)*(∑ j ∈ range N, ((a:ℝ)/(b:ℝ))^(2*j+1)/((2*j+1:ℕ):ℝ))-
        (logApprox S a b N:ℝ) ≤ 3*(N:ℝ) := by
  exact @d5cert_logApprox_sum_error.down d5checked_logApprox_sum_error S a b N hb hab

def d5serial_log_series_tail : PLift (∀ {x : ℝ} (_hx0 : 0 ≤ x) (_hx : x ≤ 1/3) (N : ℕ),
  2*x^(2*N+1)/(1-x^2) ≤ 1/(3:ℝ)^(2*N)) := ⟨by
  intro x hx0 hx N
  have hx2 : x^2 ≤ 1/9 := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx)]
  have hd : 0<1-x^2 := by linarith
  have hpow : x^(2*N+1) ≤ (1/3:ℝ)^(2*N+1) :=
    pow_le_pow_left₀ hx0 hx (2*N+1)
  calc
    _  ≤  3*x^(2*N+1) := by
      apply (div_le_iff₀ hd).mpr
      nlinarith only [hx2,pow_nonneg hx0 (2*N+1)]
    _  ≤  3*(1/3:ℝ)^(2*N+1) := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = _ := by rw [pow_succ,div_pow]; ring
⟩

structure d5cert_log_series_tail : Prop where
  down :
    ∀ {x : ℝ} (_hx0 : 0 ≤ x) (_hx : x ≤ 1/3) (N : ℕ),
      2*x^(2*N+1)/(1-x^2) ≤ 1/(3:ℝ)^(2*N)

theorem d5checked_log_series_tail : d5cert_log_series_tail := ⟨d5serial_log_series_tail.down⟩

lemma log_series_tail {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1/3) (N : ℕ) : 2*x^(2*N+1)/(1-x^2) ≤ 1/(3:ℝ)^(2*N) := by
  exact @d5cert_log_series_tail.down d5checked_log_series_tail x hx0 hx N

def d5serial_rounded_log_bounds : PLift (∀ (S a b N : ℕ) (_hS : 0< S) (_hb : 0< b) (_hab : 3*a ≤ b),
  (logApprox S a b N:ℝ)/(S:ℝ) ≤ Real.log ((1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ))) ∧
    Real.log ((1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ))) ≤ 
      ((logApprox S a b N+3*N:ℕ):ℝ)/(S:ℝ)+1/(3:ℝ)^(2*N)) := ⟨by
  intro S a b N hS hb hab
  let x : ℝ := (a:ℝ)/(b:ℝ)
  let P : ℝ := ∑ j ∈ range N, x^(2*j+1)/(2*(j:ℝ)+1)
  have hSR : 0<(S:ℝ) := by exact_mod_cast hS
  have hbR : 0<(b:ℝ) := by exact_mod_cast hb
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx : x ≤ 1/3 := by
    dsimp [x]
    apply (div_le_iff₀ hbR).mpr
    have hh : 3*(a:ℝ) ≤ (b:ℝ) := by exact_mod_cast hab
    linarith only [hh]
  have hx1 : x<1 := lt_of_le_of_lt hx (by norm_num)
  have hlo := Real.sum_range_le_log_div hx0 hx1 N
  have hhi := Real.log_div_le_sum_range_add hx0 hx1 N
  change P ≤ 1/2*Real.log ((1+x)/(1-x)) at hlo
  change 1/2*Real.log ((1+x)/(1-x)) ≤ P+x^(2*N+1)/(1-x^2) at hhi
  have hab' : a ≤ b := by omega
  have he := logApprox_sum_error S a b N hb hab'
  push_cast at he
  have hp0 : (logApprox S a b N:ℝ)/(S:ℝ) ≤ 2*P := by
    apply (div_le_iff₀ hSR).mpr
    dsimp only [P,x]
    nlinarith only [he.1]
  have hp1 : 2*P ≤ ((logApprox S a b N+3*N:ℕ):ℝ)/(S:ℝ) := by
    apply (le_div_iff₀ hSR).mpr
    dsimp only [P,x]
    push_cast
    nlinarith only [he.2]
  have ht := log_series_tail hx0 hx N
  rw [mul_div_assoc] at ht
  change _ ≤ Real.log ((1+x)/(1-x)) ∧ Real.log ((1+x)/(1-x)) ≤ _
  constructor
  · linarith only [hp0,hlo]
  · linarith only [hp1,hhi,ht]
⟩

structure d5cert_rounded_log_bounds : Prop where
  down :
    ∀ (S a b N : ℕ) (_hS : 0< S) (_hb : 0< b) (_hab : 3*a ≤ b),
      (logApprox S a b N:ℝ)/(S:ℝ) ≤ Real.log ((1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ))) ∧
        Real.log ((1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ))) ≤ 
          ((logApprox S a b N+3*N:ℕ):ℝ)/(S:ℝ)+1/(3:ℝ)^(2*N)

theorem d5checked_rounded_log_bounds : d5cert_rounded_log_bounds := ⟨d5serial_rounded_log_bounds.down⟩

theorem rounded_log_bounds (S a b N : ℕ) (hS : 0< S) (hb : 0< b) (hab : 3*a ≤ b) : (logApprox S a b N:ℝ)/(S:ℝ) ≤ Real.log ((1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ))) ∧
    Real.log ((1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ))) ≤ 
      ((logApprox S a b N+3*N:ℕ):ℝ)/(S:ℝ)+1/(3:ℝ)^(2*N) := by
  exact @d5cert_rounded_log_bounds.down d5checked_rounded_log_bounds S a b N hS hb hab


def d5serial_half_integer_log_identity : PLift (∀ (n k a b : ℕ) (_hb : 0< b)
    (_hsum : a+b=4*n+2) (_hdiff : a+2^(k+2)= b),
  Real.log ((n:ℝ)+1/2)=(k:ℝ)*Real.log 2+
      Real.log ((1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ)))) := ⟨by
  intro n k a b hb hsum hdiff
  have hbR : 0<(b:ℝ) := by exact_mod_cast hb
  have hsumR : (a:ℝ)+(b:ℝ)=4*(n:ℝ)+2 := by exact_mod_cast hsum
  have hdiffR : (b:ℝ)-(a:ℝ)=4*(2:ℝ)^k := by
    have h : (a:ℝ)+(2:ℝ)^(k+2)=(b:ℝ) := by exact_mod_cast hdiff
    rw [pow_add] at h
    norm_num at h
    linarith only [h]
  have hp : 0<(2:ℝ)^k := by positivity
  have hd : (b:ℝ)-(a:ℝ)≠0 := ne_of_gt (by linarith only [hdiffR,hp])
  have hfrac : 1-(a:ℝ)/(b:ℝ)≠0 := by
    intro hz
    have h : (a:ℝ)/(b:ℝ)=1 := by linarith only [hz]
    have ha : (a:ℝ)=(b:ℝ) := (div_eq_one_iff_eq hbR.ne').mp h
    exact hd (by rw [ha]; ring)
  have hratio : (1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ))=
      ((a:ℝ)+(b:ℝ))/((b:ℝ)-(a:ℝ)) := by
    field_simp [hbR.ne',hfrac,hd] <;> ring
  have hid : ((1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ)))*(2:ℝ)^k=(n:ℝ)+1/2 := by
    rw [hratio,hsumR,hdiffR]
    field_simp [hp.ne'] <;> ring
  have hpos : 0<(1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ)) := by
    rw [hratio,hsumR,hdiffR]
    positivity
  rw [←hid,Real.log_mul hpos.ne' hp.ne',Real.log_pow]
  ring
⟩

structure d5cert_half_integer_log_identity : Prop where
  down :
    ∀ (n k a b : ℕ) (_hb : 0< b)
        (_hsum : a+b=4*n+2) (_hdiff : a+2^(k+2)= b),
      Real.log ((n:ℝ)+1/2)=(k:ℝ)*Real.log 2+
          Real.log ((1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ)))

theorem d5checked_half_integer_log_identity : d5cert_half_integer_log_identity := ⟨d5serial_half_integer_log_identity.down⟩

theorem half_integer_log_identity (n k a b : ℕ) (hb : 0< b)
    (hsum : a+b=4*n+2) (hdiff : a+2^(k+2)= b) : Real.log ((n:ℝ)+1/2)=(k:ℝ)*Real.log 2+
      Real.log ((1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ))) := by
  exact @d5cert_half_integer_log_identity.down d5checked_half_integer_log_identity n k a b hb hsum hdiff

end D5ArctanPhase

noncomputable section
namespace D5ArctanPhase

def d5serial_compact_log_bounds : PLift (∀ (S a b : ℕ) (_hS : 0< S) (_hb : 0< b) (_hab : 3*a ≤ b)
    (_hscale : S ≤ 3^192),
  (logApprox S a b 96:ℝ)/(S:ℝ) ≤ 
      Real.log ((1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ))) ∧
    Real.log ((1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ))) ≤ 
      ((logApprox S a b 96:ℝ)+289)/(S:ℝ)) := ⟨by
  intro S a b hS hb hab hscale
  have hbds := rounded_log_bounds S a b 96 hS hb hab
  have hSR : 0<(S:ℝ) := by exact_mod_cast hS
  have ht : 1/(3:ℝ)^192 ≤ 1/(S:ℝ) :=
    one_div_le_one_div_of_le hSR (by exact_mod_cast hscale)
  constructor
  · exact hbds.1
  · have he : ((logApprox S a b 96+3*96:ℕ):ℝ)/(S:ℝ)+1/(S:ℝ)=
        ((logApprox S a b 96:ℝ)+289)/(S:ℝ) := by push_cast; ring
    rw [←he]
    norm_num only [show 2*96=192 by decide] at hbds
    linarith only [hbds.2,ht]
⟩

structure d5cert_compact_log_bounds : Prop where
  down :
    ∀ (S a b : ℕ) (_hS : 0< S) (_hb : 0< b) (_hab : 3*a ≤ b)
        (_hscale : S ≤ 3^192),
      (logApprox S a b 96:ℝ)/(S:ℝ) ≤ 
          Real.log ((1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ))) ∧
        Real.log ((1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ))) ≤ 
          ((logApprox S a b 96:ℝ)+289)/(S:ℝ)

theorem d5checked_compact_log_bounds : d5cert_compact_log_bounds := ⟨d5serial_compact_log_bounds.down⟩

lemma compact_log_bounds (S a b : ℕ) (hS : 0< S) (hb : 0< b) (hab : 3*a ≤ b)
    (hscale : S ≤ 3^192) : (logApprox S a b 96:ℝ)/(S:ℝ) ≤ 
      Real.log ((1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ))) ∧
    Real.log ((1+(a:ℝ)/(b:ℝ))/(1-(a:ℝ)/(b:ℝ))) ≤ 
      ((logApprox S a b 96:ℝ)+289)/(S:ℝ) := by
  exact @d5cert_compact_log_bounds.down d5checked_compact_log_bounds S a b hS hb hab hscale

structure HalfLogData where
  n : ℕ
  k : ℕ
  a : ℕ
  b : ℕ
  value : ℕ
  deriving DecidableEq

def logDataValid (S : ℕ) (d : HalfLogData) : Bool := decide
  (0< d.b ∧ 3*d.a ≤ d.b ∧ d.a+d.b=4*d.n+2 ∧ d.a+2^(d.k+2)= d.b ∧
    logApprox S d.a d.b 96= d.value)

def d5serial_half_log_data_bounds : PLift (∀ (S V : ℕ) (_hS : 0< S) (_hscale : S ≤ 3^192)
    (_h2 : logApprox S 1 3 96= V) (d : HalfLogData) (_hd : logDataValid S d= true),
  ((d.k*V+d.value:ℕ):ℝ)/(S:ℝ) ≤ Real.log ((d.n:ℝ)+1/2) ∧
    Real.log ((d.n:ℝ)+1/2) ≤ ((d.k*(V+289)+d.value+289:ℕ):ℝ)/(S:ℝ)) := ⟨by
  intro S V hS hscale h2 d hd
  obtain ⟨hb,hab,hsum,hdiff,hvalue⟩ := of_decide_eq_true hd
  have hunit := compact_log_bounds S d.a d.b hS hb hab hscale
  rw [hvalue] at hunit
  have htwo := compact_log_bounds S 1 3 hS (by decide) (by decide) hscale
  rw [h2] at htwo
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at htwo
  rw [half_integer_log_identity d.n d.k d.a d.b hb hsum hdiff]
  have hk : 0 ≤ (d.k:ℝ) := Nat.cast_nonneg d.k
  have hlo := mul_le_mul_of_nonneg_left htwo.1 hk
  have hhi := mul_le_mul_of_nonneg_left htwo.2 hk
  have hlid : ((d.k*V+d.value:ℕ):ℝ)/(S:ℝ)=
      (d.k:ℝ)*((V:ℝ)/(S:ℝ))+(d.value:ℝ)/(S:ℝ) := by push_cast; ring
  have hhid : ((d.k*(V+289)+d.value+289:ℕ):ℝ)/(S:ℝ)=
      (d.k:ℝ)*(((V:ℝ)+289)/(S:ℝ))+((d.value:ℝ)+289)/(S:ℝ) := by push_cast; ring
  rw [hlid,hhid]
  constructor <;> linarith only [hunit.1,hunit.2,hlo,hhi]
⟩

structure d5cert_half_log_data_bounds : Prop where
  down :
    ∀ (S V : ℕ) (_hS : 0< S) (_hscale : S ≤ 3^192)
        (_h2 : logApprox S 1 3 96= V) (d : HalfLogData) (_hd : logDataValid S d= true),
      ((d.k*V+d.value:ℕ):ℝ)/(S:ℝ) ≤ Real.log ((d.n:ℝ)+1/2) ∧
        Real.log ((d.n:ℝ)+1/2) ≤ ((d.k*(V+289)+d.value+289:ℕ):ℝ)/(S:ℝ)

theorem d5checked_half_log_data_bounds : d5cert_half_log_data_bounds := ⟨d5serial_half_log_data_bounds.down⟩

theorem half_log_data_bounds (S V : ℕ) (hS : 0< S) (hscale : S ≤ 3^192)
    (h2 : logApprox S 1 3 96= V) (d : HalfLogData) (hd : logDataValid S d= true) : ((d.k*V+d.value:ℕ):ℝ)/(S:ℝ) ≤ Real.log ((d.n:ℝ)+1/2) ∧
    Real.log ((d.n:ℝ)+1/2) ≤ ((d.k*(V+289)+d.value+289:ℕ):ℝ)/(S:ℝ) := by
  exact @d5cert_half_log_data_bounds.down d5checked_half_log_data_bounds S V hS hscale h2 d hd

end D5ArctanPhase


noncomputable section
namespace D5ArctanPhase
open Finset

def d5serial_rounded_inverse_arctan : PLift (∀ (S D k r : ℕ) (_hS : 0< S) (_hD : 0< D)
    (_hk : 2 ≤ k) (_ht : D ≤ k^(4*r+1)),
  ((inverseApprox S k (2*r):ℝ)-(2*r:ℕ))/(S:ℝ)-1/(D:ℝ) ≤ 
        Real.arctan (1/(k:ℝ)) ∧
    Real.arctan (1/(k:ℝ)) ≤ 
      ((inverseApprox S k (2*r):ℝ)+(2*r:ℕ))/(S:ℝ)+1/(D:ℝ)) := ⟨by
  intro S D k r hS hD hk ht
  have hSR : 0<(S:ℝ) := by exact_mod_cast hS
  have hDR : 0<(D:ℝ) := by exact_mod_cast hD
  have hkR : 1<(k:ℝ) := by exact_mod_cast (by omega : 1< k)
  have hx0 : 0 ≤ 1/(k:ℝ) := by positivity
  have hx1 : 1/(k:ℝ)<1 := (div_lt_one (by linarith : 0<(k:ℝ))).mpr hkR
  have hr := inverseApprox_partial_error S k (2*r) (by omega)
  have he := atan_even_remainder hx0 hx1 r
  have hpower : 1/(k:ℝ)^(4*r+1) ≤ 1/(D:ℝ) :=
    one_div_le_one_div_of_le hDR (by exact_mod_cast ht)
  have htail : (1/(k:ℝ))^(4*r+1) ≤ 1/(D:ℝ) := by
    simpa only [div_pow,one_pow] using hpower
  have hlo : ((inverseApprox S k (2*r):ℝ)-(2*r:ℕ))/(S:ℝ) ≤ 
      atanPartial (1/(k:ℝ)) (2*r) := by
    apply (div_le_iff₀ hSR).mpr
    linarith only [(abs_le.mp hr).1]
  have hhi : atanPartial (1/(k:ℝ)) (2*r) ≤ 
      ((inverseApprox S k (2*r):ℝ)+(2*r:ℕ))/(S:ℝ) := by
    apply (le_div_iff₀ hSR).mpr
    linarith only [(abs_le.mp hr).2]
  constructor
  · have hpos : 0 ≤ 1/(D:ℝ) := by positivity
    linarith only [hlo,he.1,hpos]
  · linarith only [hhi,he.2,htail]
⟩

structure d5cert_rounded_inverse_arctan : Prop where
  down :
    ∀ (S D k r : ℕ) (_hS : 0< S) (_hD : 0< D)
        (_hk : 2 ≤ k) (_ht : D ≤ k^(4*r+1)),
      ((inverseApprox S k (2*r):ℝ)-(2*r:ℕ))/(S:ℝ)-1/(D:ℝ) ≤ 
            Real.arctan (1/(k:ℝ)) ∧
        Real.arctan (1/(k:ℝ)) ≤ 
          ((inverseApprox S k (2*r):ℝ)+(2*r:ℕ))/(S:ℝ)+1/(D:ℝ)

theorem d5checked_rounded_inverse_arctan : d5cert_rounded_inverse_arctan := ⟨d5serial_rounded_inverse_arctan.down⟩

theorem rounded_inverse_arctan (S D k r : ℕ) (hS : 0< S) (hD : 0< D)
    (hk : 2 ≤ k) (ht : D ≤ k^(4*r+1)) : ((inverseApprox S k (2*r):ℝ)-(2*r:ℕ))/(S:ℝ)-1/(D:ℝ) ≤ 
        Real.arctan (1/(k:ℝ)) ∧
    Real.arctan (1/(k:ℝ)) ≤ 
      ((inverseApprox S k (2*r):ℝ)+(2*r:ℕ))/(S:ℝ)+1/(D:ℝ) := by
  exact @d5cert_rounded_inverse_arctan.down d5checked_rounded_inverse_arctan S D k r hS hD hk ht

def scale : ℕ := 2^240
def tailDenominator : ℕ := 2^260
def atanOrder (k : ℕ) : ℕ := (260/Nat.log2 k+2)/4+1

def atanLower (k : ℕ) : ℝ :=
  ((inverseApprox scale k (2*atanOrder k):ℝ)-(2*atanOrder k:ℕ))/(scale:ℝ)-1/(tailDenominator:ℝ)
def atanUpper (k : ℕ) : ℝ :=
  ((inverseApprox scale k (2*atanOrder k):ℝ)+(2*atanOrder k:ℕ))/(scale:ℝ)+1/(tailDenominator:ℝ)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def d5serial_anchor_tail_certificate : PLift (∀ k ∈ Icc 2 512,
    tailDenominator ≤ k^(4*atanOrder k+1)) := ⟨by
  decide +kernel
⟩

structure d5cert_anchor_tail_certificate : Prop where
  down :
    ∀ k ∈ Icc 2 512,
        tailDenominator ≤ k^(4*atanOrder k+1)

theorem d5checked_anchor_tail_certificate : d5cert_anchor_tail_certificate := ⟨d5serial_anchor_tail_certificate.down⟩

lemma anchor_tail_certificate : ∀ k ∈ Icc 2 512,
    tailDenominator ≤ k^(4*atanOrder k+1) := by
  exact @d5cert_anchor_tail_certificate.down d5checked_anchor_tail_certificate

def d5serial_anchor_term_bounds : PLift (∀ (k : ℕ) (_hk : k∈Icc 2 512),
  atanLower k ≤ Real.arctan (1/(k:ℝ)) ∧
    Real.arctan (1/(k:ℝ)) ≤ atanUpper k) := ⟨by
  intro k hk
  exact rounded_inverse_arctan scale tailDenominator k (atanOrder k)
    (by norm_num [scale]) (by norm_num [tailDenominator])
    (mem_Icc.mp hk).1 (anchor_tail_certificate k hk)
⟩

structure d5cert_anchor_term_bounds : Prop where
  down :
    ∀ (k : ℕ) (_hk : k∈Icc 2 512),
      atanLower k ≤ Real.arctan (1/(k:ℝ)) ∧
        Real.arctan (1/(k:ℝ)) ≤ atanUpper k

theorem d5checked_anchor_term_bounds : d5cert_anchor_term_bounds := ⟨d5serial_anchor_term_bounds.down⟩

lemma anchor_term_bounds (k : ℕ) (hk : k∈Icc 2 512) : atanLower k ≤ Real.arctan (1/(k:ℝ)) ∧
    Real.arctan (1/(k:ℝ)) ≤ atanUpper k := by
  exact @d5cert_anchor_term_bounds.down d5checked_anchor_term_bounds k hk

def piLower : ℝ := 16*atanLower 5-4*atanUpper 239
def piUpper : ℝ := 16*atanUpper 5-4*atanLower 239

def d5serial_rounded_pi_bounds : PLift (piLower ≤ Real.pi ∧ Real.pi ≤ piUpper) := ⟨by
  have h5 := anchor_term_bounds 5 (by decide)
  have h239 := anchor_term_bounds 239 (by decide)
  have hmachin := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  simp only [←one_div] at hmachin
  dsimp only [piLower,piUpper]
  constructor <;> linarith only [h5.1,h5.2,h239.1,h239.2,hmachin]
⟩

structure d5cert_rounded_pi_bounds : Prop where
  down :
    piLower ≤ Real.pi ∧ Real.pi ≤ piUpper

theorem d5checked_rounded_pi_bounds : d5cert_rounded_pi_bounds := ⟨d5serial_rounded_pi_bounds.down⟩

theorem rounded_pi_bounds : piLower ≤ Real.pi ∧ Real.pi ≤ piUpper := by
  exact @d5cert_rounded_pi_bounds.down d5checked_rounded_pi_bounds

end D5ArctanPhase


noncomputable section
namespace D5ArctanPhase
open Finset

def d5serial_rounded_inverse_arctan_compact : PLift (∀ (S D k r : ℕ) (_hS : 0< S) (_hD : 0< D)
    (_hk : 2 ≤ k) (_ht : D ≤ k^(4*r+1)) (_hSD : S ≤ D),
  ((inverseApprox S k (2*r):ℝ)-(2*r+1:ℕ))/(S:ℝ) ≤ Real.arctan (1/(k:ℝ)) ∧
    Real.arctan (1/(k:ℝ)) ≤ ((inverseApprox S k (2*r):ℝ)+(2*r+1:ℕ))/(S:ℝ)) := ⟨by
  intro S D k r hS hD hk ht hSD
  have hb := rounded_inverse_arctan S D k r hS hD hk ht
  have hSR : 0<(S:ℝ) := by exact_mod_cast hS
  have hi : 1/(D:ℝ) ≤ 1/(S:ℝ) :=
    one_div_le_one_div_of_le hSR (by exact_mod_cast hSD)
  have hlo : ((inverseApprox S k (2*r):ℝ)-(2*r+1:ℕ))/(S:ℝ)=
      ((inverseApprox S k (2*r):ℝ)-(2*r:ℕ))/(S:ℝ)-1/(S:ℝ) := by
    push_cast
    ring
  have hhi : ((inverseApprox S k (2*r):ℝ)+(2*r+1:ℕ))/(S:ℝ)=
      ((inverseApprox S k (2*r):ℝ)+(2*r:ℕ))/(S:ℝ)+1/(S:ℝ) := by
    push_cast
    ring
  rw [hlo,hhi]
  constructor <;> linarith only [hb.1,hb.2,hi]
⟩

structure d5cert_rounded_inverse_arctan_compact : Prop where
  down :
    ∀ (S D k r : ℕ) (_hS : 0< S) (_hD : 0< D)
        (_hk : 2 ≤ k) (_ht : D ≤ k^(4*r+1)) (_hSD : S ≤ D),
      ((inverseApprox S k (2*r):ℝ)-(2*r+1:ℕ))/(S:ℝ) ≤ Real.arctan (1/(k:ℝ)) ∧
        Real.arctan (1/(k:ℝ)) ≤ ((inverseApprox S k (2*r):ℝ)+(2*r+1:ℕ))/(S:ℝ)

theorem d5checked_rounded_inverse_arctan_compact : d5cert_rounded_inverse_arctan_compact := ⟨d5serial_rounded_inverse_arctan_compact.down⟩

theorem rounded_inverse_arctan_compact (S D k r : ℕ) (hS : 0< S) (hD : 0< D)
    (hk : 2 ≤ k) (ht : D ≤ k^(4*r+1)) (hSD : S ≤ D) : ((inverseApprox S k (2*r):ℝ)-(2*r+1:ℕ))/(S:ℝ) ≤ Real.arctan (1/(k:ℝ)) ∧
    Real.arctan (1/(k:ℝ)) ≤ ((inverseApprox S k (2*r):ℝ)+(2*r+1:ℕ))/(S:ℝ) := by
  exact @d5cert_rounded_inverse_arctan_compact.down d5checked_rounded_inverse_arctan_compact S D k r hS hD hk ht hSD

def anchorInteger : ℤ := ∑ k ∈ Icc 2 512, inverseApprox scale k (2*atanOrder k)
def anchorCount : ℕ := ∑ k ∈ Icc (2:ℕ) 512, (2*atanOrder k+1)

def anchorBlock (lo hi : ℕ) : ℤ :=
  ∑ k ∈ Finset.Ico lo hi, inverseApprox scale k (2*atanOrder k)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def anchorPiece0 : PLift (anchorBlock 2 130=7738676112568531182075862836657686458073681179077268787676520770771737287) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def anchorPiece1 : PLift (anchorBlock 130 258=1214406212949153190360371356019217410916232539803006428029750366842288631) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def anchorPiece2 : PLift (anchorBlock 258 386=712957655492924555769603009451572068090378098853100740505155479383424802) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def anchorPiece3 : PLift (anchorBlock 386 513=503125443090240654004911961341737253400300724485599391080758095667499862) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def d5serial_anchor_integer_by_chunks : PLift (anchorInteger=10169165424100849582210749163470213190480592542218975347292184712664950582) := ⟨by
  unfold anchorInteger
  rw [←Finset.Ico_add_one_right_eq_Icc]
  let f : ℕ → ℤ := fun k => inverseApprox scale k (2*atanOrder k)
  change (∑ k ∈ Finset.Ico 2 513, f k)=10169165424100849582210749163470213190480592542218975347292184712664950582
  rw [←Finset.sum_Ico_consecutive f (m:=2) (n:=130) (k:=513) (by decide) (by decide)]
  rw [←Finset.sum_Ico_consecutive f (m:=130) (n:=258) (k:=513) (by decide) (by decide)]
  rw [←Finset.sum_Ico_consecutive f (m:=258) (n:=386) (k:=513) (by decide) (by decide)]
  change anchorBlock 2 130+(anchorBlock 130 258+(anchorBlock 258 386+(anchorBlock 386 513)))=10169165424100849582210749163470213190480592542218975347292184712664950582
  rw [anchorPiece0.down,anchorPiece1.down,anchorPiece2.down,anchorPiece3.down]
  decide +kernel
⟩

structure d5cert_anchor_integer_by_chunks : Prop where
  down :
    anchorInteger=10169165424100849582210749163470213190480592542218975347292184712664950582

theorem d5checked_anchor_integer_by_chunks : d5cert_anchor_integer_by_chunks := ⟨d5serial_anchor_integer_by_chunks.down⟩

lemma anchor_integer_by_chunks : anchorInteger=10169165424100849582210749163470213190480592542218975347292184712664950582 := by
  exact @d5cert_anchor_integer_by_chunks.down d5checked_anchor_integer_by_chunks


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def d5serial_anchor_integer_value : PLift (anchorInteger=
    10169165424100849582210749163470213190480592542218975347292184712664950582) := ⟨by
  exact (
    anchor_integer_by_chunks
  )
⟩

structure d5cert_anchor_integer_value : Prop where
  down :
    anchorInteger=
        10169165424100849582210749163470213190480592542218975347292184712664950582

theorem d5checked_anchor_integer_value : d5cert_anchor_integer_value := ⟨d5serial_anchor_integer_value.down⟩

lemma anchor_integer_value : anchorInteger=
    10169165424100849582210749163470213190480592542218975347292184712664950582 := by
  exact @d5cert_anchor_integer_value.down d5checked_anchor_integer_value

set_option maxRecDepth 20000 in
def d5serial_anchor_count_value : PLift (anchorCount=11575) := ⟨by
  decide +kernel
⟩

structure d5cert_anchor_count_value : Prop where
  down :
    anchorCount=11575

theorem d5checked_anchor_count_value : d5cert_anchor_count_value := ⟨d5serial_anchor_count_value.down⟩

lemma anchor_count_value : anchorCount=11575 := by
  exact @d5cert_anchor_count_value.down d5checked_anchor_count_value

set_option maxRecDepth 10000 in
def d5serial_atan_five_value : PLift (inverseApprox scale 5 68=
    348767765521047709192684964720371576261281361318196574866983466813294323) := ⟨by
  decide +kernel
⟩

structure d5cert_atan_five_value : Prop where
  down :
    inverseApprox scale 5 68=
        348767765521047709192684964720371576261281361318196574866983466813294323

theorem d5checked_atan_five_value : d5cert_atan_five_value := ⟨d5serial_atan_five_value.down⟩

lemma atan_five_value : inverseApprox scale 5 68=
    348767765521047709192684964720371576261281361318196574866983466813294323 := by
  exact @d5cert_atan_five_value.down d5checked_atan_five_value

set_option maxRecDepth 10000 in
def d5serial_atan_239_value : PLift (inverseApprox scale 239 20=
    7392622403075402962470576434701855836318921650683829227256410901176512) := ⟨by
  decide +kernel
⟩

structure d5cert_atan_239_value : Prop where
  down :
    inverseApprox scale 239 20=
        7392622403075402962470576434701855836318921650683829227256410901176512

theorem d5checked_atan_239_value : d5cert_atan_239_value := ⟨d5serial_atan_239_value.down⟩

lemma atan_239_value : inverseApprox scale 239 20=
    7392622403075402962470576434701855836318921650683829227256410901176512 := by
  exact @d5cert_atan_239_value.down d5checked_atan_239_value

def piLowNumerator : ℤ :=
  16*(348767765521047709192684964720371576261281361318196574866983466813294323-69)-
  4*(7392622403075402962470576434701855836318921650683829227256410901176512+21)
def piHighNumerator : ℤ :=
  16*(348767765521047709192684964720371576261281361318196574866983466813294323+69)-
  4*(7392622403075402962470576434701855836318921650683829227256410901176512-21)

def d5serial_compact_pi_bounds : PLift ((piLowNumerator:ℝ)/(scale:ℝ) ≤ Real.pi ∧
    Real.pi ≤ (piHighNumerator:ℝ)/(scale:ℝ)) := ⟨by
  have h5 := rounded_inverse_arctan_compact scale tailDenominator 5 34
    (by norm_num [scale]) (by norm_num [tailDenominator]) (by omega)
    (by decide +kernel) (by decide +kernel)
  have h239 := rounded_inverse_arctan_compact scale tailDenominator 239 10
    (by norm_num [scale]) (by norm_num [tailDenominator]) (by omega)
    (by decide +kernel) (by decide +kernel)
  change _ ≤ Real.pi ∧ Real.pi ≤ _
  norm_num only [show 2*34=68 by decide,show 2*10=20 by decide,
    show 2*34+1=69 by decide,show 2*10+1=21 by decide] at h5 h239
  rw [atan_five_value] at h5
  rw [atan_239_value] at h239
  have hm := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  simp only [←one_div] at hm
  dsimp only [piLowNumerator,piHighNumerator]
  push_cast
  norm_num [scale] at h5 h239 ⊢
  constructor <;> linarith only [h5.1,h5.2,h239.1,h239.2,hm]
⟩

structure d5cert_compact_pi_bounds : Prop where
  down :
    (piLowNumerator:ℝ)/(scale:ℝ) ≤ Real.pi ∧
        Real.pi ≤ (piHighNumerator:ℝ)/(scale:ℝ)

theorem d5checked_compact_pi_bounds : d5cert_compact_pi_bounds := ⟨d5serial_compact_pi_bounds.down⟩

theorem compact_pi_bounds : (piLowNumerator:ℝ)/(scale:ℝ) ≤ Real.pi ∧
    Real.pi ≤ (piHighNumerator:ℝ)/(scale:ℝ) := by
  exact @d5cert_compact_pi_bounds.down d5checked_compact_pi_bounds

def anchorNumerator : ℤ :=
  10169165424100849582210749163470213190480592542218975347292184712664950582+
  4*348767765521047709192684964720371576261281361318196574866983466813294323-
  7392622403075402962470576434701855836318921650683829227256410901176512

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def d5serial_compact_anchor_bounds : PLift (((anchorNumerator:ℝ)-11872)/(scale:ℝ) ≤ sigma 512 ∧
    sigma 512 ≤ ((anchorNumerator:ℝ)+11872)/(scale:ℝ)) := ⟨by
  have hterm (k : ℕ) (hk : k∈Icc 2 512) :=
    rounded_inverse_arctan_compact scale tailDenominator k (atanOrder k)
      (by norm_num [scale]) (by norm_num [tailDenominator]) (mem_Icc.mp hk).1
      (anchor_tail_certificate k hk) (by decide +kernel)
  have hlo := sum_le_sum fun k hk => (hterm k hk).1
  have hhi := sum_le_sum fun k hk => (hterm k hk).2
  have hlowsum : (∑ k ∈ Icc 2 512,
      ((inverseApprox scale k (2*atanOrder k):ℝ)-(2*atanOrder k+1:ℕ))/(scale:ℝ))=
      ((anchorInteger:ℝ)-(anchorCount:ℝ))/(scale:ℝ) := by
    simp only [div_eq_mul_inv]
    rw [←sum_mul]
    congr 1
    simp only [sum_sub_distrib,anchorInteger,anchorCount,Int.cast_sum,Nat.cast_sum]
  have hhighsum : (∑ k ∈ Icc 2 512,
      ((inverseApprox scale k (2*atanOrder k):ℝ)+(2*atanOrder k+1:ℕ))/(scale:ℝ))=
      ((anchorInteger:ℝ)+(anchorCount:ℝ))/(scale:ℝ) := by
    simp only [div_eq_mul_inv]
    rw [←sum_mul]
    congr 1
    simp only [sum_add_distrib,anchorInteger,anchorCount,Int.cast_sum,Nat.cast_sum,Nat.cast_add]
  rw [hlowsum,anchor_integer_value,anchor_count_value] at hlo
  rw [hhighsum,anchor_integer_value,anchor_count_value] at hhi
  have hset : Icc (1:ℕ) 512= insert 1 (Icc (2:ℕ) 512) := by
    ext k
    simp only [mem_Icc,mem_insert]
    omega
  have hsigma : sigma 512= Real.pi/4+∑ k ∈ Icc (2:ℕ) 512, Real.arctan (1/(k:ℝ)) := by
    rw [sigma,hset,sum_insert (by simp only [mem_Icc]; omega)]
    norm_num only [Nat.cast_one,div_one,Real.arctan_one]
  have hp := compact_pi_bounds
  rw [hsigma]
  dsimp only [anchorNumerator,piLowNumerator,piHighNumerator] at hp ⊢
  push_cast at hlo hhi hp ⊢
  norm_num [scale] at hlo hhi hp ⊢
  constructor <;> linarith only [hlo,hhi,hp.1,hp.2]
⟩

structure d5cert_compact_anchor_bounds : Prop where
  down :
    ((anchorNumerator:ℝ)-11872)/(scale:ℝ) ≤ sigma 512 ∧
        sigma 512 ≤ ((anchorNumerator:ℝ)+11872)/(scale:ℝ)

theorem d5checked_compact_anchor_bounds : d5cert_compact_anchor_bounds := ⟨d5serial_compact_anchor_bounds.down⟩

theorem compact_anchor_bounds : ((anchorNumerator:ℝ)-11872)/(scale:ℝ) ≤ sigma 512 ∧
    sigma 512 ≤ ((anchorNumerator:ℝ)+11872)/(scale:ℝ) := by
  exact @d5cert_compact_anchor_bounds.down d5checked_compact_anchor_bounds

end D5ArctanPhase


noncomputable section
namespace D5ArctanPhase

def logTwoInteger : ℕ :=
  1224685061431752149387114016819916847747660333428801675508466606222838658

set_option maxRecDepth 10000 in
def d5serial_log_two_integer_value : PLift (logApprox scale 1 3 96= logTwoInteger) := ⟨by
  decide +kernel
⟩

structure d5cert_log_two_integer_value : Prop where
  down :
    logApprox scale 1 3 96= logTwoInteger

theorem d5checked_log_two_integer_value : d5cert_log_two_integer_value := ⟨d5serial_log_two_integer_value.down⟩

lemma log_two_integer_value : logApprox scale 1 3 96= logTwoInteger := by
  exact @d5cert_log_two_integer_value.down d5checked_log_two_integer_value

def logLowerQ (d : HalfLogData) : ℚ := ((d.k*logTwoInteger+d.value:ℕ):ℚ)/(scale:ℚ)
def logUpperQ (d : HalfLogData) : ℚ :=
  ((d.k*(logTwoInteger+289)+d.value+289:ℕ):ℚ)/(scale:ℚ)

def d5serial_log_data_bounds : PLift (∀ (d : HalfLogData) (_hd : logDataValid scale d= true),
  (logLowerQ d:ℝ) ≤ Real.log ((d.n:ℝ)+1/2) ∧
    Real.log ((d.n:ℝ)+1/2) ≤ (logUpperQ d:ℝ)) := ⟨by
  intro d hd
  have h := half_log_data_bounds scale logTwoInteger (by norm_num [scale])
    (by decide +kernel) log_two_integer_value d hd
  simpa only [logLowerQ,logUpperQ,Rat.cast_div,Rat.cast_natCast] using h
⟩

structure d5cert_log_data_bounds : Prop where
  down :
    ∀ (d : HalfLogData) (_hd : logDataValid scale d= true),
      (logLowerQ d:ℝ) ≤ Real.log ((d.n:ℝ)+1/2) ∧
        Real.log ((d.n:ℝ)+1/2) ≤ (logUpperQ d:ℝ)

theorem d5checked_log_data_bounds : d5cert_log_data_bounds := ⟨d5serial_log_data_bounds.down⟩

theorem log_data_bounds (d : HalfLogData) (hd : logDataValid scale d= true) : (logLowerQ d:ℝ) ≤ Real.log ((d.n:ℝ)+1/2) ∧
    Real.log ((d.n:ℝ)+1/2) ≤ (logUpperQ d:ℝ) := by
  exact @d5cert_log_data_bounds.down d5checked_log_data_bounds d hd

def piLowerQ : ℚ := (piLowNumerator:ℚ)/(scale:ℚ)
def piUpperQ : ℚ := (piHighNumerator:ℚ)/(scale:ℚ)

def d5serial_pi_rational_bounds : PLift ((piLowerQ:ℝ) ≤ Real.pi ∧ Real.pi ≤ (piUpperQ:ℝ)) := ⟨by
  simpa only [piLowerQ,piUpperQ,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
    using compact_pi_bounds
⟩

structure d5cert_pi_rational_bounds : Prop where
  down :
    (piLowerQ:ℝ) ≤ Real.pi ∧ Real.pi ≤ (piUpperQ:ℝ)

theorem d5checked_pi_rational_bounds : d5cert_pi_rational_bounds := ⟨d5serial_pi_rational_bounds.down⟩

theorem pi_rational_bounds : (piLowerQ:ℝ) ≤ Real.pi ∧ Real.pi ≤ (piUpperQ:ℝ) := by
  exact @d5cert_pi_rational_bounds.down d5checked_pi_rational_bounds

def anchorLog : HalfLogData :=
  ⟨512,9,1,2049,1724594636464390685253498908861252718146689500014781221715822086760165⟩

set_option maxRecDepth 10000 in
def d5serial_anchor_log_valid : PLift (logDataValid scale anchorLog= true) := ⟨by
  decide +kernel
⟩

structure d5cert_anchor_log_valid : Prop where
  down :
    logDataValid scale anchorLog= true

theorem d5checked_anchor_log_valid : d5cert_anchor_log_valid := ⟨d5serial_anchor_log_valid.down⟩

lemma anchor_log_valid : logDataValid scale anchorLog= true := by
  exact @d5cert_anchor_log_valid.down d5checked_anchor_log_valid

def correctionAnchorQ : ℚ :=
  6951486143486562877048273278097567193646568525804090250343845550793919563/
  8764102004760663090994398615299513437545999806843610713258385658264160156250000

def d5serial_correction_anchor_value : PLift (D5ArctanPhase12.correction ((512:ℝ)+1/2)=(correctionAnchorQ:ℝ)) := ⟨by
  norm_num [D5ArctanPhase12.correction,D5ArctanPhase12.correctionNumerator,correctionAnchorQ]
⟩

structure d5cert_correction_anchor_value : Prop where
  down :
    D5ArctanPhase12.correction ((512:ℝ)+1/2)=(correctionAnchorQ:ℝ)

theorem d5checked_correction_anchor_value : d5cert_correction_anchor_value := ⟨d5serial_correction_anchor_value.down⟩

lemma correction_anchor_value : D5ArctanPhase12.correction ((512:ℝ)+1/2)=(correctionAnchorQ:ℝ) := by
  exact @d5cert_correction_anchor_value.down d5checked_correction_anchor_value

def phaseLowQ : ℚ := 8132206952466922556038332387701645397757939823877852235818118357370/(2:ℚ)^224
def phaseHighQ : ℚ := 8132206952466922556038332387701645397757939823877852235818118359685/(2:ℚ)^224

def d5serial_phase_low_certificate : PLift (phaseLowQ ≤ 
    ((anchorNumerator:ℚ)-11872)/(scale:ℚ)-logUpperQ anchorLog-correctionAnchorQ-
      (554372197/234)/(512:ℚ)^26) := ⟨by
  decide +kernel
⟩

structure d5cert_phase_low_certificate : Prop where
  down :
    phaseLowQ ≤ 
        ((anchorNumerator:ℚ)-11872)/(scale:ℚ)-logUpperQ anchorLog-correctionAnchorQ-
          (554372197/234)/(512:ℚ)^26

theorem d5checked_phase_low_certificate : d5cert_phase_low_certificate := ⟨d5serial_phase_low_certificate.down⟩

lemma phase_low_certificate : phaseLowQ ≤ 
    ((anchorNumerator:ℚ)-11872)/(scale:ℚ)-logUpperQ anchorLog-correctionAnchorQ-
      (554372197/234)/(512:ℚ)^26 := by
  exact @d5cert_phase_low_certificate.down d5checked_phase_low_certificate

def d5serial_phase_high_certificate : PLift (((anchorNumerator:ℚ)+11872)/(scale:ℚ)-logLowerQ anchorLog-correctionAnchorQ ≤ phaseHighQ) := ⟨by
  decide +kernel
⟩

structure d5cert_phase_high_certificate : Prop where
  down :
    ((anchorNumerator:ℚ)+11872)/(scale:ℚ)-logLowerQ anchorLog-correctionAnchorQ ≤ phaseHighQ

theorem d5checked_phase_high_certificate : d5cert_phase_high_certificate := ⟨d5serial_phase_high_certificate.down⟩

lemma phase_high_certificate : ((anchorNumerator:ℚ)+11872)/(scale:ℚ)-logLowerQ anchorLog-correctionAnchorQ ≤ phaseHighQ := by
  exact @d5cert_phase_high_certificate.down d5checked_phase_high_certificate

def d5serial_uniform_sigma_bounds : PLift (∀ (n : ℕ) (_hn : 1024 ≤ n),
  Real.log ((n:ℝ)+1/2)+(phaseLowQ:ℝ) ≤ sigma n ∧
    sigma n ≤ Real.log ((n:ℝ)+1/2)+(phaseHighQ:ℝ)+1/((n:ℝ)+1/2)^2) := ⟨by
  intro n hn
  have hw := D5ArctanPhase12.finite_phase_enclosure_sharp sigma sigma_step 512 n (by decide) (by omega)
  dsimp only [D5ArctanPhase12.phaseRemainder,D5ArctanPhase12.tailConstant,D5ArctanPhase12.errorConstant] at hw
  simp only [Nat.cast_ofNat] at hw
  rw [correction_anchor_value] at hw
  have ha := compact_anchor_bounds
  have hl := log_data_bounds anchorLog anchor_log_valid
  have hanchorN : anchorLog.n=512 := rfl
  rw [hanchorN] at hl
  simp only [Nat.cast_ofNat] at hl
  have hlc : (phaseLowQ:ℝ) ≤ 
      ((anchorNumerator:ℝ)-11872)/(scale:ℝ)-(logUpperQ anchorLog:ℝ)-
        (correctionAnchorQ:ℝ)-(554372197/234)/(512:ℝ)^26 := by
    have h := (Rat.cast_mono (K:=ℝ)) phase_low_certificate
    simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,
      Rat.cast_ofNat,Rat.cast_pow] using h
  have hhc : ((anchorNumerator:ℝ)+11872)/(scale:ℝ)-(logLowerQ anchorLog:ℝ)-
      (correctionAnchorQ:ℝ) ≤ (phaseHighQ:ℝ) := by
    have h := (Rat.cast_mono (K:=ℝ)) phase_high_certificate
    simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,
      Rat.cast_ofNat,Rat.cast_pow] using h
  constructor <;> linarith only [hw.1,hw.2,ha.1,ha.2,hl.1,hl.2,hlc,hhc]
⟩

structure d5cert_uniform_sigma_bounds : Prop where
  down :
    ∀ (n : ℕ) (_hn : 1024 ≤ n),
      Real.log ((n:ℝ)+1/2)+(phaseLowQ:ℝ) ≤ sigma n ∧
        sigma n ≤ Real.log ((n:ℝ)+1/2)+(phaseHighQ:ℝ)+1/((n:ℝ)+1/2)^2

theorem d5checked_uniform_sigma_bounds : d5cert_uniform_sigma_bounds := ⟨d5serial_uniform_sigma_bounds.down⟩

theorem uniform_sigma_bounds (n : ℕ) (hn : 1024 ≤ n) : Real.log ((n:ℝ)+1/2)+(phaseLowQ:ℝ) ≤ sigma n ∧
    sigma n ≤ Real.log ((n:ℝ)+1/2)+(phaseHighQ:ℝ)+1/((n:ℝ)+1/2)^2 := by
  exact @d5cert_uniform_sigma_bounds.down d5checked_uniform_sigma_bounds n hn

end D5ArctanPhase


noncomputable section
namespace D5ArctanPhase
open Finset

def deltaQ (bits : ℕ) : ℚ := 1/(2:ℚ)^bits
def midpointQ (n : ℕ) : ℚ := (n:ℚ)+1/2
def lowerSigmaQ (d : HalfLogData) : ℚ := logLowerQ d+phaseLowQ
def upperSigmaQ (d : HalfLogData) : ℚ := logUpperQ d+phaseHighQ+1/(midpointQ d.n)^2

def d5serial_sigma_log_data_bounds : PLift (∀ (d : HalfLogData) (_hd : logDataValid scale d= true)
    (_hn : 1024 ≤ d.n),
  (lowerSigmaQ d:ℝ) ≤ sigma d.n ∧ sigma d.n ≤ (upperSigmaQ d:ℝ)) := ⟨by
  intro d hd hn
  have hl := log_data_bounds d hd
  have hs := uniform_sigma_bounds d.n hn
  have hmid : ((1/(midpointQ d.n)^2:ℚ):ℝ)=1/((d.n:ℝ)+1/2)^2 := by
    simp only [midpointQ,Rat.cast_div,Rat.cast_pow,Rat.cast_add,Rat.cast_natCast,
      Rat.cast_one,Rat.cast_ofNat]
  simp only [lowerSigmaQ,upperSigmaQ,Rat.cast_add,hmid]
  constructor <;> linarith only [hl.1,hl.2,hs.1,hs.2]
⟩

structure d5cert_sigma_log_data_bounds : Prop where
  down :
    ∀ (d : HalfLogData) (_hd : logDataValid scale d= true)
        (_hn : 1024 ≤ d.n),
      (lowerSigmaQ d:ℝ) ≤ sigma d.n ∧ sigma d.n ≤ (upperSigmaQ d:ℝ)

theorem d5checked_sigma_log_data_bounds : d5cert_sigma_log_data_bounds := ⟨d5serial_sigma_log_data_bounds.down⟩

theorem sigma_log_data_bounds (d : HalfLogData) (hd : logDataValid scale d= true)
    (hn : 1024 ≤ d.n) : (lowerSigmaQ d:ℝ) ≤ sigma d.n ∧ sigma d.n ≤ (upperSigmaQ d:ℝ) := by
  exact @d5cert_sigma_log_data_bounds.down d5checked_sigma_log_data_bounds d hd hn

structure PoleData where
  j : ℕ
  before : HalfLogData
  after : HalfLogData
  deriving DecidableEq

def poleValid (bits : ℕ) (d : PoleData) : Bool :=
  logDataValid scale d.before && logDataValid scale d.after && decide
    (1024 ≤ d.before.n ∧ d.after.n= d.before.n+1 ∧
      upperSigmaQ d.before+deltaQ bits<(d.j:ℚ)*piLowerQ/2 ∧
      (d.j:ℚ)*piUpperQ/2+deltaQ bits< lowerSigmaQ d.after)

def d5serial_pole_bounds : PLift (∀ (bits : ℕ) (d : PoleData) (_hd : poleValid bits d= true),
  sigma d.before.n+(deltaQ bits:ℝ)<(d.j:ℝ)*(Real.pi/2) ∧
    (d.j:ℝ)*(Real.pi/2)+(deltaQ bits:ℝ)< sigma (d.before.n+1)) := ⟨by
  intro bits d hd
  have ht : logDataValid scale d.before= true ∧ logDataValid scale d.after= true ∧
      (1024 ≤ d.before.n ∧ d.after.n= d.before.n+1 ∧
        upperSigmaQ d.before+deltaQ bits<(d.j:ℚ)*piLowerQ/2 ∧
        (d.j:ℚ)*piUpperQ/2+deltaQ bits< lowerSigmaQ d.after) := by
    simpa only [poleValid,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hd
  obtain ⟨hb,ha,hn,he,hbq,haq⟩ := ht
  have hbds := sigma_log_data_bounds d.before hb hn
  have hads := sigma_log_data_bounds d.after ha (by omega)
  have hbqR : (upperSigmaQ d.before:ℝ)+(deltaQ bits:ℝ)<
      (d.j:ℝ)*(piLowerQ:ℝ)/2 := by exact_mod_cast hbq
  have haqR : (d.j:ℝ)*(piUpperQ:ℝ)/2+(deltaQ bits:ℝ)<
      (lowerSigmaQ d.after:ℝ) := by exact_mod_cast haq
  have hlo := mul_le_mul_of_nonneg_left pi_rational_bounds.1 (Nat.cast_nonneg d.j : (0:ℝ) ≤ d.j)
  have hhi := mul_le_mul_of_nonneg_left pi_rational_bounds.2 (Nat.cast_nonneg d.j : (0:ℝ) ≤ d.j)
  rw [he] at hads
  constructor <;> linarith only [hbds.2,hads.1,hbqR,haqR,hlo,hhi]
⟩

structure d5cert_pole_bounds : Prop where
  down :
    ∀ (bits : ℕ) (d : PoleData) (_hd : poleValid bits d= true),
      sigma d.before.n+(deltaQ bits:ℝ)<(d.j:ℝ)*(Real.pi/2) ∧
        (d.j:ℝ)*(Real.pi/2)+(deltaQ bits:ℝ)< sigma (d.before.n+1)

theorem d5checked_pole_bounds : d5cert_pole_bounds := ⟨d5serial_pole_bounds.down⟩

theorem pole_bounds (bits : ℕ) (d : PoleData) (hd : poleValid bits d= true) : sigma d.before.n+(deltaQ bits:ℝ)<(d.j:ℝ)*(Real.pi/2) ∧
    (d.j:ℝ)*(Real.pi/2)+(deltaQ bits:ℝ)< sigma (d.before.n+1) := by
  exact @d5cert_pole_bounds.down d5checked_pole_bounds bits d hd

structure BandData where
  lo : ℕ
  hi : ℕ
  jlo : ℕ
  jhi : ℕ
  bits : ℕ
  lowLog : HalfLogData
  highLog : HalfLogData
  poles : List PoleData

def bandValid (d : BandData) : Bool :=
  logDataValid scale d.lowLog && logDataValid scale d.highLog &&
    d.poles.all (poleValid d.bits) && decide
      (1024 ≤ d.lo ∧ d.lowLog.n= d.lo ∧ d.highLog.n= d.hi ∧ d.lo ≤ d.hi ∧ 1 ≤ d.jlo ∧
        (((d.jlo-1:ℕ):ℚ)*piUpperQ/2+deltaQ d.bits< lowerSigmaQ d.lowLog) ∧
        (upperSigmaQ d.highLog+deltaQ d.bits<((d.jhi+1:ℕ):ℚ)*piLowerQ/2) ∧
        ∀ j ∈ Icc d.jlo d.jhi, ∃ p ∈ d.poles, p.j= j)

def d5serial_grid_gap_from_brackets : PLift (∀ (lo hi : ℕ) (jlo jhi : ℤ) (delta : ℝ)
    (_hlow : ((jlo-1:ℤ):ℝ)*(Real.pi/2)+delta< sigma lo)
    (_hhigh : sigma hi+delta<((jhi+1:ℤ):ℝ)*(Real.pi/2))
    (_hcells : ∀ j : ℤ, jlo ≤ j → j ≤ jhi → ∃ b : ℕ,
      sigma b+delta<(j:ℝ)*(Real.pi/2) ∧
      (j:ℝ)*(Real.pi/2)+delta< sigma (b+1)),
  ∀ n, lo ≤ n → n ≤ hi → ∀ j : ℤ, delta < |sigma n-(j:ℝ)*(Real.pi/2)|) := ⟨by
  intro lo hi jlo jhi delta hlow hhigh hcells
  classical
  let cell (j : ℤ) : ℕ := if h : jlo ≤ j ∧ j ≤ jhi then
    Classical.choose (hcells j h.1 h.2) else 0
  apply grid_gap_from_cells lo hi jlo jhi delta cell hlow hhigh
  intro j hjlo hjhi
  dsimp only [cell]
  rw [dif_pos ⟨hjlo,hjhi⟩]
  exact Classical.choose_spec (hcells j hjlo hjhi)
⟩

structure d5cert_grid_gap_from_brackets : Prop where
  down :
    ∀ (lo hi : ℕ) (jlo jhi : ℤ) (delta : ℝ)
        (_hlow : ((jlo-1:ℤ):ℝ)*(Real.pi/2)+delta< sigma lo)
        (_hhigh : sigma hi+delta<((jhi+1:ℤ):ℝ)*(Real.pi/2))
        (_hcells : ∀ j : ℤ, jlo ≤ j → j ≤ jhi → ∃ b : ℕ,
          sigma b+delta<(j:ℝ)*(Real.pi/2) ∧
          (j:ℝ)*(Real.pi/2)+delta< sigma (b+1)),
      ∀ n, lo ≤ n → n ≤ hi → ∀ j : ℤ, delta < |sigma n-(j:ℝ)*(Real.pi/2)|

theorem d5checked_grid_gap_from_brackets : d5cert_grid_gap_from_brackets := ⟨d5serial_grid_gap_from_brackets.down⟩

theorem grid_gap_from_brackets (lo hi : ℕ) (jlo jhi : ℤ) (delta : ℝ)
    (hlow : ((jlo-1:ℤ):ℝ)*(Real.pi/2)+delta< sigma lo)
    (hhigh : sigma hi+delta<((jhi+1:ℤ):ℝ)*(Real.pi/2))
    (hcells : ∀ j : ℤ, jlo ≤ j → j ≤ jhi → ∃ b : ℕ,
      sigma b+delta<(j:ℝ)*(Real.pi/2) ∧
      (j:ℝ)*(Real.pi/2)+delta< sigma (b+1)) : ∀ n, lo ≤ n → n ≤ hi → ∀ j : ℤ, delta < |sigma n-(j:ℝ)*(Real.pi/2)| := by
  exact @d5cert_grid_gap_from_brackets.down d5checked_grid_gap_from_brackets lo hi jlo jhi delta hlow hhigh hcells

def d5serial_band_phase_gap : PLift (∀ (d : BandData) (_hd : bandValid d= true),
  ∀ n, d.lo ≤ n → n ≤ d.hi → ∀ j : ℤ,
      (deltaQ d.bits:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)|) := ⟨by
  intro d hd
  have ht : logDataValid scale d.lowLog= true ∧ logDataValid scale d.highLog= true ∧
      d.poles.all (poleValid d.bits)= true ∧
      (1024 ≤ d.lo ∧ d.lowLog.n= d.lo ∧ d.highLog.n= d.hi ∧ d.lo ≤ d.hi ∧ 1 ≤ d.jlo ∧
        (((d.jlo-1:ℕ):ℚ)*piUpperQ/2+deltaQ d.bits< lowerSigmaQ d.lowLog) ∧
        (upperSigmaQ d.highLog+deltaQ d.bits<((d.jhi+1:ℕ):ℚ)*piLowerQ/2) ∧
        ∀ j ∈ Icc d.jlo d.jhi, ∃ p ∈ d.poles, p.j= j) := by
    simpa only [bandValid,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hd
  obtain ⟨hll,hhl,hpoles,hlo,hln,hhn,hlh,hjlo,hqlo,hqhi,hcomplete⟩ := ht
  have hlow := sigma_log_data_bounds d.lowLog hll (by omega)
  have hhigh := sigma_log_data_bounds d.highLog hhl (by omega)
  rw [hln] at hlow
  rw [hhn] at hhigh
  have hqloR : ((d.jlo-1:ℕ):ℝ)*(piUpperQ:ℝ)/2+(deltaQ d.bits:ℝ)<
      (lowerSigmaQ d.lowLog:ℝ) := by exact_mod_cast hqlo
  have hqhiR : (upperSigmaQ d.highLog:ℝ)+(deltaQ d.bits:ℝ)<
      ((d.jhi+1:ℕ):ℝ)*(piLowerQ:ℝ)/2 := by exact_mod_cast hqhi
  have hpiLo := mul_le_mul_of_nonneg_left pi_rational_bounds.2
    (Nat.cast_nonneg (d.jlo-1) : (0:ℝ) ≤ (d.jlo-1:ℕ))
  have hpiHi := mul_le_mul_of_nonneg_left pi_rational_bounds.1
    (Nat.cast_nonneg (d.jhi+1) : (0:ℝ) ≤ (d.jhi+1:ℕ))
  have hjloR : ((d.jlo-1:ℕ):ℝ)=((d.jlo:ℤ)-1:ℤ) := by
    push_cast [Nat.cast_sub hjlo] <;> ring
  have hjhiR : ((d.jhi+1:ℕ):ℝ)=((d.jhi:ℤ)+1:ℤ) := by push_cast <;> rfl
  apply grid_gap_from_brackets d.lo d.hi d.jlo d.jhi (deltaQ d.bits:ℝ)
  · rw [←hjloR]
    linarith only [hqloR,hlow.1,hpiLo]
  · rw [←hjhiR]
    linarith only [hqhiR,hhigh.2,hpiHi]
  · intro j hjlow hjhigh
    have hj0 : 0 ≤ j := by have hn := Int.natCast_nonneg d.jlo; omega
    have hjn : j.toNat∈Icc d.jlo d.jhi := by
      simp only [mem_Icc]
      omega
    obtain ⟨p,hp,hpj⟩ := hcomplete j.toNat hjn
    have hpv : poleValid d.bits p= true := (List.all_eq_true.mp hpoles) p hp
    have hb := pole_bounds d.bits p hpv
    have hjeq : (p.j:ℤ)= j := by omega
    have hjR : (p.j:ℝ)=(j:ℝ) := by exact_mod_cast hjeq
    rw [hjR] at hb
    exact ⟨p.before.n,hb⟩
⟩

structure d5cert_band_phase_gap : Prop where
  down :
    ∀ (d : BandData) (_hd : bandValid d= true),
      ∀ n, d.lo ≤ n → n ≤ d.hi → ∀ j : ℤ,
          (deltaQ d.bits:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)|

theorem d5checked_band_phase_gap : d5cert_band_phase_gap := ⟨d5serial_band_phase_gap.down⟩

theorem band_phase_gap (d : BandData) (hd : bandValid d= true) : ∀ n, d.lo ≤ n → n ≤ d.hi → ∀ j : ℤ,
      (deltaQ d.bits:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)| := by
  exact @d5cert_band_phase_gap.down d5checked_band_phase_gap d hd

end D5ArctanPhase

namespace D5ArctanPhase

def band0 : BandData :=
  ⟨1024,262144,5,8,31,
   ⟨1024,10,1,4097,862507737303074644480244325086012746242016712589695442999080744541190⟩,⟨262144,18,1,1048577,3369990119521828105282470543202514074611175018006087655259790425793⟩,
   [
  ⟨5,⟨1904,10,1761,5857,1096333869463228061366157313501891748800001436213402277982005271433036191⟩,⟨1905,10,1763,5859,1097261348258687647119723436837000406656244408850874831899724098515105479⟩⟩,
  ⟨6,⟨9164,13,1945,34713,198203589426930785498764060235684196375129690761240766648884839458968140⟩,⟨9165,13,1947,34715,198396371430916739313216989602271435672348256894276168515516233592384447⟩⟩,
  ⟨7,⟨44087,15,22639,153711,524265691948213245898500580336190014270303292210601769018921811474123859⟩,⟨44088,15,22641,153713,524305767412395203195994815315237155823597924739838222804403938705171970⟩⟩,
  ⟨8,⟨212081,17,162019,686307,850248936664199644983514846051727793336738255086897689451570619038221382⟩,⟨212082,17,162021,686309,850257267626114289591791857113012362877786468605685011068284001143111607⟩⟩]⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
def band0_certificate : PLift (bandValid band0= true) := ⟨by decide +kernel⟩

def d5serial_band0_gap : PLift (∀ n, 1024 ≤ n → n ≤ 262144 →
    ∀ j : ℤ, (deltaQ 31:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)|) := ⟨by
  exact (
    band_phase_gap band0 band0_certificate.down
  )
⟩

structure d5cert_band0_gap : Prop where
  down :
    ∀ n, 1024 ≤ n → n ≤ 262144 →
        ∀ j : ℤ, (deltaQ 31:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)|

theorem d5checked_band0_gap : d5cert_band0_gap := ⟨d5serial_band0_gap.down⟩

theorem band0_gap : ∀ n, 1024 ≤ n → n ≤ 262144 →
    ∀ j : ℤ, (deltaQ 31:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)| := by
  exact @d5cert_band0_gap.down d5checked_band0_gap


def band1 : BandData :=
  ⟨262144,17179869184,9,15,63,
   ⟨262144,18,1,1048577,3369990119521828105282470543202514074611175018006087655259790425793⟩,⟨17179869184,34,1,68719476737,51422017415539399979043883375118559774817479866249877173724774⟩,
   [
  ⟨9,⟨1020217,19,991859,3089011,1176243038454407929374911442222288941402339258917305639057568871267660004⟩,⟨1020218,19,991861,3089013,1176244770287275785583867727260526389739060588410583188376322115410545633⟩⟩,
  ⟨10,⟨4907733,22,1426859,18204075,277544838855734937774531862036490608461679464223420096498203571269412103⟩,⟨4907734,22,1426861,18204077,277545198868536116157558041001375412394571001218306061968971092454891395⟩⟩,
  ⟨11,⟨23608544,24,13662657,80771521,603531857774319410497674820762023552353432309101615637218582871939890080⟩,⟨23608545,24,13662659,80771523,603531932613622924474694317335239863685654372041042860332229688219287443⟩⟩,
  ⟨12,⟨113568370,26,92919013,361354469,929518632712430329397531910967654804131949090557168237033515410865964880⟩,⟨113568371,26,92919015,361354471,929518648269993136901254413062954858462465587129087050610712454934223608⟩⟩,
  ⟨13,⟨546318079,29,18894335,2166377983,30820334301475248708384512526647854734468774761408759563925625999911627⟩,⟨546318080,29,18894337,2166377985,30820337535574813523051327281552271098574701382014721750973322449311084⟩⟩,
  ⟨14,⟨2628050765,31,961134235,9551068827,356807091642476253213331511793073478836520112154056826105341142538384255⟩,⟨2628050766,31,961134237,9551068829,356807092314779500790088683767968154468035263865791646997690859223993209⟩⟩,
  ⟨15,⟨12642178764,33,8104488345,42464226713,682793848285652959066005751889850868132949630006189609841087221029438516⟩,⟨12642178765,33,8104488347,42464226715,682793848425411073361139619946985459918464039231450520203251782376928070⟩⟩]⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
def band1_certificate : PLift (bandValid band1= true) := ⟨by decide +kernel⟩

def d5serial_band1_gap : PLift (∀ n, 262144 ≤ n → n ≤ 17179869184 →
    ∀ j : ℤ, (deltaQ 63:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)|) := ⟨by
  exact (
    band_phase_gap band1 band1_certificate.down
  )
⟩

structure d5cert_band1_gap : Prop where
  down :
    ∀ n, 262144 ≤ n → n ≤ 17179869184 →
        ∀ j : ℤ, (deltaQ 63:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)|

theorem d5checked_band1_gap : d5cert_band1_gap := ⟨d5serial_band1_gap.down⟩

theorem band1_gap : ∀ n, 262144 ≤ n → n ≤ 17179869184 →
    ∀ j : ℤ, (deltaQ 63:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)| := by
  exact @d5cert_band1_gap.down d5checked_band1_gap


def band2 : BandData :=
  ⟨17179869184,36893488147419103232,16,28,99,
   ⟨17179869184,34,1,68719476737,51422017415539399979043883375118559774817479866249877173724774⟩,⟨36893488147419103232,65,1,147573952589676412929,23945242826029513411686913022394367630652686789334354⟩,
   [
  ⟨16,⟨60814914994,35,52910353253,190349306725,1008780604835287536813318571134086108237700895765945478794484895821339278⟩,⟨60814914995,35,52910353255,190349306727,1008780604864340394404645445759167335176136830015009755790126152510330862⟩⟩,
  ⟨17,⟨292548773007,38,35341732127,1134853359903,110082299909069354084421809797006171941875240834853514836405121542624318⟩,⟨292548773008,38,35341732129,1134853359905,110082299915108849812301920795660944399665965099545000294033755836005513⟩⟩,
  ⟨18,⟨1407299255385,40,615575255219,5013621766323,436069056412509322130928918604993306603634438228283678911978139330187770⟩,⟨1407299255386,40,615575255221,5013621766325,436069056413764809944211222967228137809641209557858666043467322102069250⟩⟩,
  ⟨19,⟨6769781236283,42,4743469450359,22335655494775,762055812911802345329756014870553817616372727563465548159915371097313109⟩,⟨6769781236284,42,4743469450361,22335655494777,762055812912063335604494674548501129968109490392797188876247113855479356⟩⟩,
  ⟨20,⟨32565879511227,44,29947386933623,100316131111287,1088042569410641137486878407146442406924461157403629841559125088829612803⟩,⟨32565879511228,44,29947386933625,100316131111289,1088042569410695392034622748406057699483592601910270705509722265340309409⟩⟩,
  ⟨21,⟨156657426780003,47,31839876849351,594789830270663,189344264477622656905140971099588541370721260314426570507025400522014160⟩,⟨156657426780004,47,31839876849353,594789830270665,189344264477633935317541167037595213745587118501962025844054651266899174⟩⟩,
  ⟨22,⟨753597008085443,49,381294109328263,2633093923013511,515331020976351384247029105231680206187375159826048079728270575186872049⟩,⟨753597008085444,49,381294109328265,2633093923013513,515331020976353728798620767146112044452959182936996489701133672318643930⟩⟩,
  ⟨23,⟨3625161361758188,51,2746723096145881,11753922350886873,841317777475077620043579378272929115585904237177479642888454852109323686⟩,⟨3625161361758189,51,2746723096145883,11753922350886875,841317777475078107427970985456575552735088845402706845051349800968836217⟩⟩,
  ⟨24,⟨17438756733087322,53,16863114956692661,52891911975656629,1167304533973804611281979810359048928082335450896821787202230198237780117⟩,⟨17438756733087323,53,16863114956692663,52891911975656631,1167304533973804712599240657634210147244855884903157622538930774984693038⟩⟩,
  ⟨25,⟨83888744816673797,56,23662301557491723,311892677709203467,268606229040779080596909188487599121765560192012952400745470606343778765⟩,⟨83888744816673798,56,23662301557491725,311892677709203469,268606229040779101658698450438796058865925021354019712305597962876359473⟩⟩,
  ⟨26,⟨403544909458183689,58,230629066612943891,1383550571219790867,594592985539505654269458126621628133751489869091233995098857416770953228⟩,⟨403544909458183690,58,230629066612943893,1383550571219790869,594592985539505658647773955585069293365819572189894462871656494018062822⟩⟩,
  ⟨27,⟨1941243659152303443,60,1576644309090912935,6188330327518300839,920579742038232225725875850948120396327692599945542325438519839983104607⟩,⟨1941243659152303444,60,1576644309090912937,6188330327518300841,920579742038232226636038290602875480024497159871930695212384399102974362⟩⟩,
  ⟨28,⟨9338308713294568469,63,229873352879585323,37123361500298688555,21881437105206645106891546138416675727447901364217605595237205573603197⟩,⟨9338308713294568470,63,229873352879585325,37123361500298688557,21881437105206645296095728504223063377785257781032795303736446015106180⟩⟩]⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
def band2_certificate : PLift (bandValid band2= true) := ⟨by decide +kernel⟩

def d5serial_band2_gap : PLift (∀ n, 17179869184 ≤ n → n ≤ 36893488147419103232 →
    ∀ j : ℤ, (deltaQ 99:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)|) := ⟨by
  exact (
    band_phase_gap band2 band2_certificate.down
  )
⟩

structure d5cert_band2_gap : Prop where
  down :
    ∀ n, 17179869184 ≤ n → n ≤ 36893488147419103232 →
        ∀ j : ℤ, (deltaQ 99:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)|

theorem d5checked_band2_gap : d5cert_band2_gap := ⟨d5serial_band2_gap.down⟩

theorem band2_gap : ∀ n, 17179869184 ≤ n → n ≤ 36893488147419103232 →
    ∀ j : ℤ, (deltaQ 99:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)| := by
  exact @d5cert_band2_gap.down d5checked_band2_gap


def band3 : BandData :=
  ⟨36893488147419103232,340282366920938463463374607431768211456,29,56,159,
   ⟨36893488147419103232,65,1,147573952589676412929,23945242826029513411686913022394367630652686789334354⟩,⟨340282366920938463463374607431768211456,128,1,1361129467683753853853498429727072845825,2596148429267413814265248164610046⟩,
   [
  ⟨29,⟨44921722841775178678,65,16056469388712150893,163630421978388563821,347868193603933214083395684346289035800270118427417468880572337971850950⟩,⟨44921722841775178679,65,16056469388712150895,163630421978388563823,347868193603933214122727369620285164673491252873975130423408998119280904⟩⟩,
  ⟨30,⟨216094931644354075590,67,137041958109355325325,727337768468060977037,673854950102659782926596680645253702302468109705690718571510851345362954⟩,⟨216094931644354075591,67,137041958109355325327,727337768468060977039,673854950102659782934772934717173518391417714794174106915558882686368086⟩⟩,
  ⟨31,⟨1039519780816419085340,69,898447940915426867257,3259631182350249474105,999841706601386351767853274571787994429188089393515747580816323952689083⟩,⟨1039519780816419085341,69,898447940915426867259,3259631182350249474107,999841706601386351769552950804394877786792452660087634496505571498126880⟩⟩,
  ⟨32,⟨5000586392683444083942,72,556439819627597740493,19445905751106178595277,101143401668360771224335127044516307805726148568092334829075582045379296⟩,⟨5000586392683444083943,72,556439819627597740495,19445905751106178595279,101143401668360771224688455019684085772047367249043321528625349170732052⟩⟩,
  ⟨33,⟨24055207733566829618814,74,10331483604176497528061,85889347330090820947197,427130158167087340066747325395264378186747627568443841795336245081154749⟩,⟨24055207733566829618815,74,10331483604176497528063,85889347330090820947199,427130158167087340066820775065055128394161507519902485337119788833148499⟩⟩,
  ⟨34,⟨115717032696746035207971,76,80318337941663423577671,382549792845320717254215,753116914665813908909116123183556669692592642222693139535089047222355235⟩,⟨115717032696746035207972,76,80318337941663423577673,382549792845320717254217,753116914665813908909131391869795874200789698604555569655168303769640319⟩⟩,
  ⟨35,⟨556654168380124831052861,78,508845426952935074752635,1717771246567564249458811,1079103671164540477751426088351958310552628691386940609094478063847539128⟩,⟨556654168380124831052862,78,508845426952935074752637,1717771246567564249458813,1079103671164540477751429262399985149093896252015374330208521208245192921⟩⟩,
  ⟨36,⟨2677772286012668764327834,81,519841293566820829830965,10191247850483854227480373,180405366231514897206624727108808555409680888928148818612372827928808158⟩,⟨2677772286012668764327835,81,519841293566820829830967,10191247850483854227480375,180405366231514897206625386928567691577403761519166911262358795709680041⟩⟩,
  ⟨37,⟨12881363013239825393513743,83,6419912912645583991728671,45105539140313717582326303,506392122730241466048935229854665546480481010262416638685648110159261274⟩,⟨12881363013239825393513744,83,6419912912645583991728673,45105539140313717582326305,506392122730241466048935367017717543568791517496909622120275985074136746⟩⟩,
  ⟨38,⟨61965505411193865680227662,85,46559758367051464179260061,201302263277723998541650589,832378879228968034891245880225012126537926996625746507824524175526874153⟩,⟨61965505411193865680227663,85,46559758367051464179260063,201302263277723998541650591,832378879228968034891245908738409266670172120050005157724253961728118293⟩⟩,
  ⟨39,⟨298083662180634192880412831,87,286682314539923317036044607,905652334182613454485606719,1158365635727694603733556410698685195438234125589738541461442844684016248⟩,⟨298083662180634192880412832,87,286682314539923317036044609,905652334182613454485606721,1158365635727694603733556416626038113249951425805333616417197389183222881⟩⟩,
  ⟨40,⟨1433924714555257815661323305,90,391969350539755081524398163,5343729507681276181120895059,259667330794669023188752929553138502242801514622398500189567308986313628⟩,⟨1433924714555257815661323306,90,391969350539755081524398165,5343729507681276181120895061,259667330794669023188752930785314115678953776906085245635951650607777932⟩⟩,
  ⟨41,⟨6897862405375266079326623760,92,3892204496467489959460253729,23699245125033574357846241313,585654087293395592031063461798747604156352371682214858853998576638609529⟩,⟨6897862405375266079326623761,92,3892204496467489959460253731,23699245125033574357846241315,585654087293395592031063462054891748667199876871069031230825588544566987⟩⟩,
  ⟨42,⟨33182011078068970778336238179,94,26749940899005772759900501191,105978103413270110353444451527,911640843792122160873373993070741247184286111456814925596679978480790215⟩,⟨33182011078068970778336238180,94,26749940899005772759900501193,105978103413270110353444451529,911640843792122160873373993123988383429929427227883807823826135173561415⟩⟩,
  ⟨43,⟨159621313745992507335205957676,97,2329977434927664296236114009,636155277549042365044587716697,12942538859096580328570507524716374648511228792815051064030172392001980⟩,⟨159621313745992507335205957677,97,2329977434927664296236114011,636155277549042365044587716699,12942538859096580328570507535785366773146860256720589905189108323003655⟩⟩,
  ⟨44,⟨767854719295070721658967028187,99,268058838361912041821230850999,2803360038818370844814637261751,338929295357823149170881038782688653949720558952838387708323586570682167⟩,⟨767854719295070721658967028188,99,268058838361912041821230851001,2803360038818370844814637261753,338929295357823149170881038784989671343219733979375745772218349169402229⟩⟩,
  ⟨45,⟨3693747759036437076475016586834,101,2316893117159956546963220352165,12458097918985791758936845995173,664916051856549718013191570038218696172345824134331511613348061022085750⟩,⟨3693747759036437076475016586835,101,2316893117159956546963220352167,12458097918985791758936845995175,664916051856549718013191570038697030693282167047741398179277048865794715⟩⟩,
  ⟨46,⟨17768690045836236666262037597005,103,15254970488020802908576823907995,55819789695324143756471326480027,990902808355276286855502101292274336907865018994112016499857527437013745⟩,⟨17768690045836236666262037597006,103,15254970488020802908576823907997,55819789695324143756471326480029,990902808355276286855502101292373772885431210611429793774628069769884624⟩⟩,
  ⟨47,⟨85475881554879414018715402080139,106,8692486280545464645852793872151,333211039938972191429008814448407,92204503422250706310698615726120358819493445653216368853820931093634898⟩,⟨85475881554879414018715402080140,106,8692486280545464645852793872153,333211039938972191429008814448409,92204503422250706310698615726141029528383929431828492285690269847134395⟩⟩,
  ⟨48,⟨411179794837820933526705294630926,108,173322482358788413487098548109341,1471396696992495320619722630414365,418191259920977275153009146979868957814976498518072730528463920257018677⟩,⟨411179794837820933526705294630927,108,173322482358788413487098548109343,1471396696992495320619722630414367,418191259920977275153009146979873254833183522213706941229563244240146899⟩⟩,
  ⟨49,⟨1977971102577311464864453048908214,110,1359793775887209115463657933206381,6552090634422036743994154262426477,744178016419703843995319678233607048341260339965081274446943336927609310⟩,⟨1977971102577311464864453048908215,110,1359793775887209115463657933206383,6552090634422036743994154262426479,744178016419703843995319678233607941603584787561459023867321258980671378⟩⟩,
  ⟨50,⟨9514985249151254181295949425130951,112,8645376781232853105530906191821711,29414564215372163619652891508702095,1070164772918430412837630209487342886293447914783706385195529337248630049⟩,⟨9514985249151254181295949425130952,112,8645376781232853105530906191821713,29414564215372163619652891508702097,1070164772918430412837630209487343071984441491046873367209671562189176577⟩⟩,
  ⟨51,⟨45771621321261079199824261755465562,115,8466492905964916343160582243409589,174619992379079400456136464778452661,171466467985404832292826723921161267607973524469500457540862331140192694⟩,⟨45771621321261079199824261755465563,115,8466492905964916343160582243409591,174619992379079400456136464778452663,171466467985404832292826723921161306209338601255138580969706292876495003⟩⟩,
  ⟨52,⟨220183349056037844981307390050320727,117,108059699165846721736663015030555311,772673697058304658188566545170727599,497453224484131401135137255174896494895052218926663688052113374154467818⟩,⟨220183349056037844981307390050320728,117,108059699165846721736663015030555313,772673697058304658188566545170727601,497453224484131401135137255174896502919487637649958070891067620311402898⟩⟩,
  ⟨53,⟨1059187020299268766225369121377049124,119,789146044813621659546931182473753673,3447602036383453405354545303034442825,823439980982857969977447786428631700820273280668682613079925472502776034⟩,⟨1059187020299268766225369121377049125,119,789146044813621659546931182473753675,3447602036383453405354545303034442827,823439980982857969977447786428631702488389515966929793190840667521110263⟩⟩,
  ⟨54,⟨5095195203361721173969097077611548482,121,4873478423583778856322965914101718661,15507302389863105839553422396344475269,1149426737481584538819758317682366904284624126304309806883336730864489795⟩,⟨5095195203361721173969097077611548483,121,4873478423583778856322965914101718663,15507302389863105839553422396344475271,1149426737481584538819758317682366904631391422601937298599365093962526773⟩⟩,
  ⟨55,⟨24510321277374714789768894469822453568,124,6485346689632121646615963010673880705,91555938419866737512459614868615933569,250728432548558958274954832116185259455464168658479601599740797880100990⟩,⟨24510321277374714789768894469822453569,124,6485346689632121646615963010673880707,91555938419866737512459614868615933571,250728432548558958274954832116185259527550007305129533054635762757431849⟩⟩,
  ⟨56,⟨117906346105004850501424373418712479847,126,65671508749540469271161443121540853967,405953875670478932734536050553309065423,576715189047285527117265363369920462385945426505126242145604146723516389⟩,⟨117906346105004850501424373418712479848,126,65671508749540469271161443121540853969,405953875670478932734536050553309065425,576715189047285527117265363369920462400930600103881210059783597470241675⟩⟩]⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
def band3_certificate : PLift (bandValid band3= true) := ⟨by decide +kernel⟩

def d5serial_band3_gap : PLift (∀ n, 36893488147419103232 ≤ n → n ≤ 340282366920938463463374607431768211456 →
    ∀ j : ℤ, (deltaQ 159:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)|) := ⟨by
  exact (
    band_phase_gap band3 band3_certificate.down
  )
⟩

structure d5cert_band3_gap : Prop where
  down :
    ∀ n, 36893488147419103232 ≤ n → n ≤ 340282366920938463463374607431768211456 →
        ∀ j : ℤ, (deltaQ 159:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)|

theorem d5checked_band3_gap : d5cert_band3_gap := ⟨d5serial_band3_gap.down⟩

theorem band3_gap : ∀ n, 36893488147419103232 ≤ n → n ≤ 340282366920938463463374607431768211456 →
    ∀ j : ℤ, (deltaQ 159:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)| := by
  exact @d5cert_band3_gap.down d5checked_band3_gap


def band4 : BandData :=
  ⟨340282366920938463463374607431768211456,22300745198530623141535718272648361505980416,57,63,199,
   ⟨340282366920938463463374607431768211456,128,1,1361129467683753853853498429727072845825,2596148429267413814265248164610046⟩,⟨22300745198530623141535718272648361505980416,144,1,89202980794122492566142873090593446023921665,39614081257132168796771975166⟩,
   [
  ⟨57,⟨567185811010398024530626749364361119359,128,453806888178919122134504283865185815807,1814936355862672975988002713592258661631,902701945546012095959575894623655665313858954856075046662077961833138888⟩,⟨567185811010398024530626749364361119360,128,453806888178919122134504283865185815809,1814936355862672975988002713592258661633,902701945546012095959575894623655665316974066395326851611377934326379168⟩⟩,
  ⟨58,⟨2728434514670008403420969168485817598585,131,12351158605001391427944618063343813875,10901386900075032222255932055879926580467,4003640612986515414772409057474020490088261753652227809421369561507024⟩,⟨2728434514670008403420969168485817598586,131,12351158605001391427944618063343813877,10901386900075032222255932055879926580469,4003640612986515414772409057474020490735829820717262848361157099480345⟩⟩,
  ⟨59,⟨13125072518265252364652948033489451447255,133,4472073553590443067649921191345737361327,48028216519470566390961870942612068427695,329990397111713084257082940311209223412838203614660350912102987192311701⟩,⟨13125072518265252364652948033489451447256,133,4472073553590443067649921191345737361329,48028216519470566390961870942612068427697,329990397111713084257082940311209223412972819790100112171540728359087949⟩⟩,
  ⟨60,⟨63137864472644943823865524593840637181989,135,39163443013529641001107149685148612231243,213388014877050134294354948690213936496715,655977153610439653099393471564944426335147065553519710874697265806147180⟩,⟨63137864472644943823865524593840637181990,135,39163443013529641001107149685148612231245,213388014877050134294354948690213936496717,655977153610439653099393471564944426335175049507040088285468951910396708⟩⟩,
  ⟨61,⟨303723268928114373027775770783328545481494,137,258997394129187759469055943556526442432045,955895681583269732642047139576787739493933,981963910109166221941704002818679629257465052012229777677766807143613121⟩,⟨303723268928114373027775770783328545481495,137,258997394129187759469055943556526442432047,955895681583269732642047139576787739493935,981963910109166221941704002818679629257470869304632213146223499961895152⟩⟩,
  ⟨62,⟨1461053915251550797968434682107795736938101,140,134514680686773703244904580134546285628651,5709700980319429488628834148296636662123755,83265605176140641396900517252497984432097596217915969924721087891828896⟩,⟨1461053915251550797968434682107795736938102,140,134514680686773703244904580134546285628653,5709700980319429488628834148296636662123757,83265605176140641396900517252497984432098805514196096715856880538790086⟩⟩,
  ⟨63,⟨7028366811688452939371549909313704206579256,142,2906361024111594307975240682303227660168305,25207106222642217449510958954951589166148721,409252361674867210239211048506233187354390118813393726660262368243282346⟩,⟨7028366811688452939371549909313704206579257,142,2906361024111594307975240682303227660168307,25207106222642217449510958954951589166148723,409252361674867210239211048506233187354390370201392121969901133384293726⟩⟩]⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
def band4_certificate : PLift (bandValid band4= true) := ⟨by decide +kernel⟩

def d5serial_band4_gap : PLift (∀ n, 340282366920938463463374607431768211456 ≤ n → n ≤ 22300745198530623141535718272648361505980416 →
    ∀ j : ℤ, (deltaQ 199:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)|) := ⟨by
  exact (
    band_phase_gap band4 band4_certificate.down
  )
⟩

structure d5cert_band4_gap : Prop where
  down :
    ∀ n, 340282366920938463463374607431768211456 ≤ n → n ≤ 22300745198530623141535718272648361505980416 →
        ∀ j : ℤ, (deltaQ 199:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)|

theorem d5checked_band4_gap : d5cert_band4_gap := ⟨d5serial_band4_gap.down⟩

theorem band4_gap : ∀ n, 340282366920938463463374607431768211456 ≤ n → n ≤ 22300745198530623141535718272648361505980416 →
    ∀ j : ℤ, (deltaQ 199:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)| := by
  exact @d5cert_band4_gap.down d5checked_band4_gap


def band5 : BandData :=
  ⟨22300745198530623141535718272648361505980416,1606938044258990275541962092341162602522202993782792835301376,64,88,255,
   ⟨22300745198530623141535718272648361505980416,144,1,89202980794122492566142873090593446023921665,39614081257132168796771975166⟩,⟨1606938044258990275541962092341162602522202993782792835301376,200,1,6427752177035961102167848369364650410088811975131171341205505,549755813886⟩,
   [
  ⟨64,⟨33809799572754868008976541824312707081804327,144,23018108748448489734881647103328691151647823,112221089542570982301024520193922137175569487,735239118173593779081521579759968390276682641861559940644124927486360453⟩,⟨33809799572754868008976541824312707081804328,144,23018108748448489734881647103328691151647825,112221089542570982301024520193922137175569489,735239118173593779081521579759968390276682694119990546727107125634863106⟩⟩,
  ⟨65,⟨162641276099709302830837737220273342349147954,146,146876590611173620529389728259359792650452581,503688513787663590793961220621733576746139237,1061225874672320347923832111013703593198975041388901592717547937124125133⟩,⟨162641276099709302830837737220273342349147955,146,146876590611173620529389728259359792650452583,503688513787663590793961220621733576746139239,1061225874672320347923832111013703593198975052252362007865768154349089392⟩⟩,
  ⟨66,⟨782382179888992250974416346328542575757944659,149,137516667072024620890546723207590015133142695,2992012052483944383007118662106580287898635943,162527569739294767379028625447521948373607092629179625684041849574953598⟩,⟨782382179888992250974416346328542575757944660,149,137516667072024620890546723207590015133142697,2992012052483944383007118662106580287898635945,162527569739294767379028625447521948373607094887471174488325954127999617⟩⟩,
  ⟨67,⟨3763631779626362066876153854557016042849589562,151,1818272788428884609519163831316051540168192629,13236254330076563657985451586912012631230165621,488514326238021336221339156701257151295899472850726678825644624975288695⟩,⟨3763631779626362066876153854557016042849589563,151,1818272788428884609519163831316051540168192631,13236254330076563657985451586912012631230165623,488514326238021336221339156701257151295899473320179369267585165327366636⟩⟩,
  ⟨68,⟨18104865546174987743451021349737741531454029072,153,13373768009054617389969467188283560880784112161,59045694175645333583834618210667405245032004129,814501082736747905063649687954992354218191853624279335361824500223173329⟩,⟨18104865546174987743451021349737741531454029073,153,13373768009054617389969467188283560880784112163,59045694175645333583834618210667405245032004131,814501082736747905063649687954992354218191853721868961767620474040692398⟩⟩,
  ⟨69,⟨87093046195293685988765131822773776640759049184,155,82842240057405939589799961600779864553022314433,265529944723768804365260565690315242010013882305,1140487839235474473905960219208727557140484234074822372465307495036909828⟩,⟨87093046195293685988765131822773776640759049185,155,82842240057405939589799961600779864553022314435,265529944723768804365260565690315242010013882307,1140487839235474473905960219208727557140484234095109262658773489629084167⟩⟩,
  ⟨70,⟨418959128761830755230593930918734638606719138263,158,107167438858210051359345445479327767385472005039,1568669076189112969563030278195610787041404548015,241789534302448893361156733642545912315116281042250979457457668830445440⟩,⟨418959128761830755230593930918734638606719138264,158,107167438858210051359345445479327767385472005041,1568669076189112969563030278195610787041404548017,241789534302448893361156733642545912315116281046468209596349806079427586⟩⟩,
  ⟨71,⟨2015393412457737143950862819837119035191381767860,160,1107783550253668451494355974241672031070898449769,6953790099577280124309095305106804109694628621673,567776290801175462203467264896281115237408661432123555954389066301683047⟩,⟨2015393412457737143950862819837119035191381767861,160,1107783550253668451494355974241672031070898449771,6953790099577280124309095305106804109694628621675,567776290801175462203467264896281115237408661433000231969035628595034811⟩⟩,
  ⟨72,⟨9695004424374518104106956562309874098101314208994,162,7697995750101812862584434462889484038955168074181,31082021947396259553843391786350012353450088761797,893763047299902031045777796150016318159701041819059672557166117210838162⟩,⟨9695004424374518104106956562309874098101314208995,162,7697995750101812862584434462889484038955168074183,31082021947396259553843391786350012353450088761799,893763047299902031045777796150016318159701041819241915595687718922312482⟩⟩,
  ⟨73,⟨46637599491812628559095345916841934793182568094865,164,46507146589036363735672777186762812957375294814499,140043251378214150500708606480604926215354977564963,1219749803798628599888088327403751521081993422205807985031654149810468586⟩,⟨46637599491812628559095345916841934793182568094866,164,46507146589036363735672777186762812957375294814501,140043251378214150500708606480604926215354977564965,1219749803798628599888088327403751521081993422205845869637294895957101974⟩⟩,
  ⟨74,⟨224349117457885828758579882694742381596977990220936,167,74553815759060510457016448214116310162037249440017,822842654072482804577303082564853216225874711443729,321051498865603019343284841837569876256625469163623504003019981336226909⟩,⟨224349117457885828758579882694742381596977990220937,167,74553815759060510457016448214116310162037249440019,822842654072482804577303082564853216225874711443731,321051498865603019343284841837569876256625469163631379438790795330091790⟩⟩,
  ⟨75,⟨1079226354970698673807586618570360947510702551808683,169,661875033314552759374599968439248082893730179609943,3655030386568241935855746505842195707149080027624791,647038255364329588185595373091305079178917849550228210304405891525433232⟩,⟨1079226354970698673807586618570360947510702551808684,169,661875033314552759374599968439248082893730179609945,3655030386568241935855746505842195707149080027624793,647038255364329588185595373091305079178917849550229847446657505974534342⟩⟩,
  ⟨76,⟨5191593969528229481548487900637780287379937276848877,171,4396877232549080610134682726469665326249174857668059,16369498645563837316059268876081455823270574249727451,973025011863056157027905904345040282101210229936829990053191378321362875⟩,⟨5191593969528229481548487900637780287379937276848878,171,4396877232549080610134682726469665326249174857668061,16369498645563837316059268876081455823270574249727453,973025011863056157027905904345040282101210229936830330381629069865498230⟩⟩,
  ⟨77,⟨24974045361571671025466033433085739956605779438657641,174,2057605071084315227233722267724317925125961309077715,97838576375202368874630411464618641901297156445552851,74326706930030576483102418778858637275842276894629940057322689576281095⟩,⟨24974045361571671025466033433085739956605779438657642,174,2057605071084315227233722267724317925125961309077717,97838576375202368874630411464618641901297156445552853,74326706930030576483102418778858637275842276894630010804654137011147074⟩⟩,
  ⟨78,⟨120137080323043180750457658011634704818438097089872253,176,48712218037850254206121937629480761684533803906794235,431836103254322468795708694417058057589218584452694779,400313463428757145325412950032593840198134657281231531710823398738387349⟩,⟨120137080323043180750457658011634704818438097089872254,176,48712218037850254206121937629480761684533803906794237,431836103254322468795708694417058057589218584452694781,400313463428757145325412950032593840198134657281231546417748687978082579⟩⟩,
  ⟨79,⟨577916707509216843136874781573125649513234724045186742,178,389585644585489257094576049571096707217099886998572397,1922081185451378115452923076721405890835839009182174573,726300219927483714167723481286329043120427037667833130519785347487591621⟩,⟨577916707509216843136874781573125649513234724045186743,178,389585644585489257094576049571096707217099886998572399,1922081185451378115452923076721405890835839009182174575,726300219927483714167723481286329043120427037667833133577054746037046010⟩⟩,
  ⟨80,⟨2780055249555056615744493002961925728371599123159509597,180,2495119417378335514772291951623233089505720001951814843,8625101580841890948205680060224469823980676490686223547,1052286976426210283010034012540064246042719418054434722246184145334058240⟩,⟨2780055249555056615744493002961925728371599123159509598,180,2495119417378335514772291951623233089505720001951814845,8625101580841890948205680060224469823980676490686223549,1052286976426210283010034012540064246042719418054434722881728012694667484⟩⟩,
  ⟨81,⟨13373392895818585852122712656391029482844961249046748959,183,2226857137782949970511872878377112027790096543155863103,51266714445491393437978977747187005903589748453031132735,153588671493184702465230526973882601217351465012234636700220939345641063⟩,⟨13373392895818585852122712656391029482844961249046748960,183,2226857137782949970511872878377112027790096543155863105,51266714445491393437978977747187005903589748453031132737,153588671493184702465230526973882601217351465012234636832337529244889333⟩⟩,
  ⟨82,⟨64332404032098030796494140474480855994120451681669587691,185,30585093448779174658054071211341924236641599543588636119,226744522679612948527922490686581499739840207183089714647,479575427991911271307541058227617804139643845398836226259492008166278811⟩,⟨64332404032098030796494140474480855994120451681669587692,185,30585093448779174658054071211341924236641599543588636121,226744522679612948527922490686581499739840207183089714649,479575427991911271307541058227617804139643845398836226286956348903441893⟩⟩,
  ⟨83,⟨309469574459531763822024474838653066140811733318655651961,187,226620290457395979904312110726826981275226251358309146867,1011258007380731075383785788627785283288020681916313460979,805562184490637840149851589481353007061936225785437815739257670034051988⟩,⟨309469574459531763822024474838653066140811733318655651962,187,226620290457395979904312110726826981275226251358309146869,1011258007380731075383785788627785283288020681916313460981,805562184490637840149851589481353007061936225785437815744966945551246421⟩⟩,
  ⟨84,⟨1488696388034550241280395947227396312636212402637531036056,189,1408117342222430291601844538652876021246835944159053443889,4546668209915770673519739250256709229298013666391070700337,1131548940989364408992162120735088209984228606172039405206025968235463690⟩,⟨1488696388034550241280395947227396312636212402637531036057,189,1408117342222430291601844538652876021246835944159053443891,4546668209915770673519739250256709229298013666391070700339,1131548940989364408992162120735088209984228606172039405207212810011247847⟩⟩,
  ⟨85,⟨7161340301765022116838768702615254962373812877301782408836,192,1768477132756682706005958558815177092542914865675495791881,26876884074303405761349116251645842756952336643531633843465,232850636056338828447358635168906565158860653129839319162830666879123723⟩,⟨7161340301765022116838768702615254962373812877301782408837,192,1768477132756682706005958558815177092542914865675495791883,26876884074303405761349116251645842756952336643531633843467,232850636056338828447358635168906565158860653129839319163077387044669117⟩⟩,
  ⟨86,⟨34449465539036224683967246856722986320942579167912836857853,194,18682117194979003257248178327784641313066314780113397612539,119115744961165895478620809099107303970704001891537949818875,558837392555065397289669166422641768081153033516440908627389618545418175⟩,⟨34449465539036224683967246856722986320942579167912836857854,194,18682117194979003257248178327784641313066314780113397612541,119115744961165895478620809099107303970704001891537949818877,558837392555065397289669166422641768081153033516440908627440906628908941⟩⟩,
  ⟨87,⟨165718374761879114431092002167610384916191185374271115743003,196,130569493991384444419438742792575444517106996525693127073335,532304005056132013304929265877866095147657744971391335898679,884824149053791966131979697676376971003445413903042498091836315008457502⟩,⟨165718374761879114431092002167610384916191185374271115743004,196,130569493991384444419438742792575444517106996525693127073337,532304005056132013304929265877866095147657744971391335898681,884824149053791966131979697676376971003445413903042498091846976753525408⟩⟩,
  ⟨88,⟨797184493402358873683880581042750933157550347797954017095781,198,790899964675222609596780115914920565053999198704511616540875,2397838008934212885138742208256083167576202192487304451842251,1210810905552518534974290228930112173925737794289644087556267920978745263⟩,⟨797184493402358873683880581042750933157550347797954017095782,198,790899964675222609596780115914920565053999198704511616540877,2397838008934212885138742208256083167576202192487304451842253,1210810905552518534974290228930112173925737794289644087556270137337793141⟩⟩]⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
def band5_certificate : PLift (bandValid band5= true) := ⟨by decide +kernel⟩

def d5serial_band5_gap : PLift (∀ n, 22300745198530623141535718272648361505980416 ≤ n → n ≤ 1606938044258990275541962092341162602522202993782792835301376 →
    ∀ j : ℤ, (deltaQ 255:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)|) := ⟨by
  exact (
    band_phase_gap band5 band5_certificate.down
  )
⟩

structure d5cert_band5_gap : Prop where
  down :
    ∀ n, 22300745198530623141535718272648361505980416 ≤ n → n ≤ 1606938044258990275541962092341162602522202993782792835301376 →
        ∀ j : ℤ, (deltaQ 255:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)|

theorem d5checked_band5_gap : d5cert_band5_gap := ⟨d5serial_band5_gap.down⟩

theorem band5_gap : ∀ n, 22300745198530623141535718272648361505980416 ≤ n → n ≤ 1606938044258990275541962092341162602522202993782792835301376 →
    ∀ j : ℤ, (deltaQ 255:ℝ) < |sigma n-(j:ℝ)*(Real.pi/2)| := by
  exact @d5cert_band5_gap.down d5checked_band5_gap


end D5ArctanPhase


/- Independently check the short prefix with exact Gaussian coordinates.
This avoids the rounded-coordinate window theorem for the small prefix only.
Research module: the definitions imported above exactly match the public ones.
-/
namespace D5ArctanExact
open Arxiv.«2607.05739»

def step (k : ℕ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (z.1-(k:ℤ)*z.2,(k:ℤ)*z.1+z.2)

def good (z : ℤ × ℤ) : Bool := decide (¬z.1∣z.2)

def scan : ℕ → ℕ → (ℤ × ℤ) → Bool
  | _,0,_ => true
  | a,c+1,z =>
    let next := step (a+1) z
    good next && scan (a+1) c next

def d5serial_scan_sound : PLift (∀ (w : ℕ → ℤ × ℤ) (_ws : ∀ j, w (j+1)= step (j+1) (w j))
    {a c : ℕ} {z : ℤ × ℤ} (_ha : w a= z) (_hc : scan a c z= true),
  ∀ n, a< n → n ≤ a+c → good (w n)= true) := ⟨by
  intro w ws a c z ha hc
  induction c generalizing a z with
  | zero =>
    intro n hn hle
    omega
  | succ c ih =>
    have hh : good (step (a+1) z)= true ∧ scan (a+1) c (step (a+1) z)= true :=
      Bool.and_eq_true_iff.mp hc
    have hnext : w (a+1)= step (a+1) z := by rw [ws,ha]
    have hall := ih hnext hh.2
    intro n hn hle
    by_cases h : n= a+1
    · rw [h,hnext]
      exact hh.1
    · exact hall n (by omega) (by omega)
⟩

structure d5cert_scan_sound : Prop where
  down :
    ∀ (w : ℕ → ℤ × ℤ) (_ws : ∀ j, w (j+1)= step (j+1) (w j))
        {a c : ℕ} {z : ℤ × ℤ} (_ha : w a= z) (_hc : scan a c z= true),
      ∀ n, a< n → n ≤ a+c → good (w n)= true

theorem d5checked_scan_sound : d5cert_scan_sound := ⟨d5serial_scan_sound.down⟩

lemma scan_sound (w : ℕ → ℤ × ℤ) (ws : ∀ j, w (j+1)= step (j+1) (w j))
    {a c : ℕ} {z : ℤ × ℤ} (ha : w a= z) (hc : scan a c z= true) : ∀ n, a< n → n ≤ a+c → good (w n)= true := by
  exact @d5cert_scan_sound.down d5checked_scan_sound w ws a c z ha hc

def coords (n : ℕ) : ℤ × ℤ := (A n,B n)

def d5serial_coords_step : PLift (∀ (n : ℕ),
  coords (n+1)= step (n+1) (coords n)) := ⟨by
  intro n
  have h := D5ArctanPhase.canonical_recurrences n
  apply Prod.ext
  · change A (n+1)= A n-((n+1:ℕ):ℤ)*B n
    simpa only [Nat.cast_succ] using h.1
  · change B (n+1)=((n+1:ℕ):ℤ)*A n+B n
    simpa only [Nat.cast_succ] using h.2
⟩

structure d5cert_coords_step : Prop where
  down :
    ∀ (n : ℕ),
      coords (n+1)= step (n+1) (coords n)

theorem d5checked_coords_step : d5cert_coords_step := ⟨d5serial_coords_step.down⟩

lemma coords_step (n : ℕ) : coords (n+1)= step (n+1) (coords n) := by
  exact @d5cert_coords_step.down d5checked_coords_step n

def d5serial_initial_four : PLift (coords 4=(-10,-40)) := ⟨by
  decide +kernel
⟩

structure d5cert_initial_four : Prop where
  down :
    coords 4=(-10,-40)

theorem d5checked_initial_four : d5cert_initial_four := ⟨d5serial_initial_four.down⟩

lemma initial_four : coords 4=(-10,-40) := by
  exact @d5cert_initial_four.down d5checked_initial_four

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def prefix_certificate : PLift (scan 4 1024 (-10,-40)= true) := ⟨by decide +kernel⟩

def d5serial_initial_interval : PLift (∀ (n : ℕ) (_hn : 5 ≤ n) (_hN : n ≤ 1028),
  ¬IsIntegerValue n) := ⟨by
  intro n hn hN
  have h := scan_sound coords coords_step initial_four prefix_certificate.down n
    (by omega) (by omega)
  change ¬(A n∣B n)
  exact of_decide_eq_true h
⟩

structure d5cert_initial_interval : Prop where
  down :
    ∀ (n : ℕ) (_hn : 5 ≤ n) (_hN : n ≤ 1028),
      ¬IsIntegerValue n

theorem d5checked_initial_interval : d5cert_initial_interval := ⟨d5serial_initial_interval.down⟩

theorem initial_interval (n : ℕ) (hn : 5 ≤ n) (hN : n ≤ 1028) : ¬IsIntegerValue n := by
  exact @d5cert_initial_interval.down d5checked_initial_interval n hn hN

end D5ArctanExact

namespace D5ArctanPhase
open Arxiv.«2607.05739»

def SignedResidueProperty : Prop := ∀ {n p k : ℕ}, p.Prime → 1 ≤ k → k ≤ n →
  n+k< p → p ∣ 1+k^2 → ∀ {m : ℤ}, B n= A n*m → (m:ZMod p)=(k:ZMod p)

def d5serial_finite_u200_from_bounds : PLift (∀ (_residue : SignedResidueProperty)
    (_initial : ∀ n : ℕ, 5 ≤ n → n ≤ 1028 → ¬IsIntegerValue n)
    (n : ℕ) (_hn : 5 ≤ n) (_hN : n ≤ 2^200),
  ¬IsIntegerValue n) := ⟨by
  intro residue initial n hn hN
  
  have quotient_lower_0 (n : ℕ) (hnlo : 1024 ≤ n) (hnhi : n ≤ 262144)
      (m : ℤ) (hm : B n= A n*m) : (2:ℤ)^32 ≤ |m| := by
    apply crt_bound_0 m
    · apply (integer_congruence_iff 614657 m 784).mp
      exact residue prime_0_0 (by decide) (by omega) (by omega) (by decide +kernel) hm
    · apply (integer_congruence_iff 665857 m 816).mp
      exact residue prime_0_1 (by decide) (by omega) (by omega) (by decide +kernel) hm
  have band0_exclusion (n : ℕ) (hnlo : 1024 ≤ n) (hnhi : n ≤ 262144) :
      ¬IsIntegerValue n := by
    change ¬∃ m : ℤ, B n= A n*m
    exact exclude_band A B canonical_initial.1 canonical_initial.2
      (fun n => (canonical_recurrences n).1) (fun n => (canonical_recurrences n).2)
      1024 262144 ((2:ℤ)^32) (deltaQ 31:ℝ) (by norm_num)
      (by norm_num [deltaQ])
      (fun n hlo hhi m hm => quotient_lower_0 n hlo hhi m hm)
      band0_gap n hnlo hnhi
  
  have quotient_lower_1 (n : ℕ) (hnlo : 262144 ≤ n) (hnhi : n ≤ 17179869184)
      (m : ℤ) (hm : B n= A n*m) : (2:ℤ)^64 ≤ |m| := by
    apply crt_bound_1 m
    · apply (integer_congruence_iff 53794308097 m 231936).mp
      exact residue prime_1_0 (by decide) (by omega) (by omega) (by decide +kernel) hm
    · apply (integer_congruence_iff 64751927297 m 254464).mp
      exact residue prime_1_1 (by decide) (by omega) (by omega) (by decide +kernel) hm
  have band1_exclusion (n : ℕ) (hnlo : 262144 ≤ n) (hnhi : n ≤ 17179869184) :
      ¬IsIntegerValue n := by
    change ¬∃ m : ℤ, B n= A n*m
    exact exclude_band A B canonical_initial.1 canonical_initial.2
      (fun n => (canonical_recurrences n).1) (fun n => (canonical_recurrences n).2)
      262144 17179869184 ((2:ℤ)^64) (deltaQ 63:ℝ) (by norm_num)
      (by norm_num [deltaQ])
      (fun n hlo hhi m hm => quotient_lower_1 n hlo hhi m hm)
      band1_gap n hnlo hnhi
  
  have quotient_lower_2 (n : ℕ) (hnlo : 17179869184 ≤ n) (hnhi : n ≤ 36893488147419103232)
      (m : ℤ) (hm : B n= A n*m) : (2:ℤ)^100 ≤ |m| := by
    apply crt_bound_2 m
    · apply (integer_congruence_iff 254031166481367040001 m 15938355200).mp
      exact residue prime_2_0 (by decide) (by omega) (by omega) (by decide +kernel) hm
    · apply (integer_congruence_iff 278107410089289711617 m 16676552704).mp
      exact residue prime_2_1 (by decide) (by omega) (by omega) (by decide +kernel) hm
  have band2_exclusion (n : ℕ) (hnlo : 17179869184 ≤ n) (hnhi : n ≤ 36893488147419103232) :
      ¬IsIntegerValue n := by
    change ¬∃ m : ℤ, B n= A n*m
    exact exclude_band A B canonical_initial.1 canonical_initial.2
      (fun n => (canonical_recurrences n).1) (fun n => (canonical_recurrences n).2)
      17179869184 36893488147419103232 ((2:ℤ)^100) (deltaQ 99:ℝ) (by norm_num)
      (by norm_num [deltaQ])
      (fun n hlo hhi m hm => quotient_lower_2 n hlo hhi m hm)
      band2_gap n hnlo hnhi
  
  have quotient_lower_3 (n : ℕ) (hnlo : 36893488147419103232 ≤ n) (hnhi : n ≤ 340282366920938463463374607431768211456)
      (m : ℤ) (hm : B n= A n*m) : (2:ℤ)^160 ≤ |m| := by
    apply crt_bound_3 m
    · apply (integer_congruence_iff 894243326461160688323664730299931033601 m 29903901525740093440).mp
      exact residue prime_3_0 (by decide) (by omega) (by omega) (by decide +kernel) hm
    · apply (integer_congruence_iff 1251764118952434779513760585544709963777 m 35380278672622616576).mp
      exact residue prime_3_1 (by decide) (by omega) (by omega) (by decide +kernel) hm
  have band3_exclusion (n : ℕ) (hnlo : 36893488147419103232 ≤ n) (hnhi : n ≤ 340282366920938463463374607431768211456) :
      ¬IsIntegerValue n := by
    change ¬∃ m : ℤ, B n= A n*m
    exact exclude_band A B canonical_initial.1 canonical_initial.2
      (fun n => (canonical_recurrences n).1) (fun n => (canonical_recurrences n).2)
      36893488147419103232 340282366920938463463374607431768211456 ((2:ℤ)^160) (deltaQ 159:ℝ) (by norm_num)
      (by norm_num [deltaQ])
      (fun n hlo hhi m hm => quotient_lower_3 n hlo hhi m hm)
      band3_gap n hnlo hnhi
  
  have quotient_lower_4 (n : ℕ) (hnlo : 340282366920938463463374607431768211456 ≤ n) (hnhi : n ≤ 22300745198530623141535718272648361505980416)
      (m : ℤ) (hm : B n= A n*m) : (2:ℤ)^200 ≤ |m| := by
    apply crt_bound_4 m
    · apply (integer_congruence_iff 52614058943912505055332653977786188707613571547137 m 7253554917687775048237056).mp
      exact residue prime_4_0 (by decide) (by omega) (by omega) (by decide +kernel) hm
    · apply (integer_congruence_iff 6366301132213413111695251131312128833621242157203457 m 79789104094565525530607616).mp
      exact residue prime_4_1 (by decide) (by omega) (by omega) (by decide +kernel) hm
  have band4_exclusion (n : ℕ) (hnlo : 340282366920938463463374607431768211456 ≤ n) (hnhi : n ≤ 22300745198530623141535718272648361505980416) :
      ¬IsIntegerValue n := by
    change ¬∃ m : ℤ, B n= A n*m
    exact exclude_band A B canonical_initial.1 canonical_initial.2
      (fun n => (canonical_recurrences n).1) (fun n => (canonical_recurrences n).2)
      340282366920938463463374607431768211456 22300745198530623141535718272648361505980416 ((2:ℤ)^200) (deltaQ 199:ℝ) (by norm_num)
      (by norm_num [deltaQ])
      (fun n hlo hhi m hm => quotient_lower_4 n hlo hhi m hm)
      band4_gap n hnlo hnhi
  
  have quotient_lower_5 (n : ℕ) (hnlo : 22300745198530623141535718272648361505980416 ≤ n) (hnhi : n ≤ 1606938044258990275541962092341162602522202993782792835301376)
      (m : ℤ) (hm : B n= A n*m) : (2:ℤ)^256 ≤ |m| := by
    apply crt_bound_5 m
    · apply (integer_congruence_iff 3043525229221302695569831000058075494016068257075869315249587250790401 m 55168154121932543553136523497963520).mp
      exact residue prime_5_0 (by decide) (by omega) (by omega) (by decide +kernel) hm
    · apply (integer_congruence_iff 3225188932349563842623739597812406989766162296641816532163273687040001 m 56790746890224677187052303600844800).mp
      exact residue prime_5_1 (by decide) (by omega) (by omega) (by decide +kernel) hm
  have band5_exclusion (n : ℕ) (hnlo : 22300745198530623141535718272648361505980416 ≤ n) (hnhi : n ≤ 1606938044258990275541962092341162602522202993782792835301376) :
      ¬IsIntegerValue n := by
    change ¬∃ m : ℤ, B n= A n*m
    exact exclude_band A B canonical_initial.1 canonical_initial.2
      (fun n => (canonical_recurrences n).1) (fun n => (canonical_recurrences n).2)
      22300745198530623141535718272648361505980416 1606938044258990275541962092341162602522202993782792835301376 ((2:ℤ)^256) (deltaQ 255:ℝ) (by norm_num)
      (by norm_num [deltaQ])
      (fun n hlo hhi m hm => quotient_lower_5 n hlo hhi m hm)
      band5_gap n hnlo hnhi
  
  by_cases h0 : n ≤ 1028
  · exact initial n hn h0
  have hnlo : 1024 ≤ n := by omega
  by_cases h1 : n ≤ 262144
  · exact band0_exclusion n hnlo h1
  by_cases h2 : n ≤ 17179869184
  · exact band1_exclusion n (by omega) h2
  by_cases h3 : n ≤ 36893488147419103232
  · exact band2_exclusion n (by omega) h3
  by_cases h4 : n ≤ 340282366920938463463374607431768211456
  · exact band3_exclusion n (by omega) h4
  by_cases h5 : n ≤ 22300745198530623141535718272648361505980416
  · exact band4_exclusion n (by omega) h5
  exact band5_exclusion n (by omega) hN
⟩

structure d5cert_finite_u200_from_bounds : Prop where
  down :
    ∀ (_residue : SignedResidueProperty)
        (_initial : ∀ n : ℕ, 5 ≤ n → n ≤ 1028 → ¬IsIntegerValue n)
        (n : ℕ) (_hn : 5 ≤ n) (_hN : n ≤ 2^200),
      ¬IsIntegerValue n

theorem d5checked_finite_u200_from_bounds : d5cert_finite_u200_from_bounds := ⟨d5serial_finite_u200_from_bounds.down⟩

theorem finite_u200_from_bounds (residue : SignedResidueProperty)
    (initial : ∀ n : ℕ, 5 ≤ n → n ≤ 1028 → ¬IsIntegerValue n)
    (n : ℕ) (hn : 5 ≤ n) (hN : n ≤ 2^200) : ¬IsIntegerValue n := by
  exact @d5cert_finite_u200_from_bounds.down d5checked_finite_u200_from_bounds residue initial n hn hN

end D5ArctanPhase

namespace D5ArctanPhase
open Arxiv.«2607.05739»

def d5serial_finite_u200 : PLift (∀ (n : ℕ) (_hn : 5 ≤ n) (_hN : n ≤ 2^200),
  ¬IsIntegerValue n) := ⟨by
  intro n hn hN
  exact (
    finite_u200_from_bounds (@ArctanCert.signed_residue) D5ArctanExact.initial_interval n hn hN
  )
⟩

structure d5cert_finite_u200 : Prop where
  down :
    ∀ (n : ℕ) (_hn : 5 ≤ n) (_hN : n ≤ 2^200),
      ¬IsIntegerValue n

theorem d5checked_finite_u200 : d5cert_finite_u200 := ⟨d5serial_finite_u200.down⟩

theorem finite_u200 (n : ℕ) (hn : 5 ≤ n) (hN : n ≤ 2^200) : ¬IsIntegerValue n := by
  exact @d5cert_finite_u200.down d5checked_finite_u200 n hn hN

end D5ArctanPhase

theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1.H1 := by
  intro n hn hN
  exact D5ArctanPhase.finite_u200 n hn (hN.trans (by decide +kernel))

