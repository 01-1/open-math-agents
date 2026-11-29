import OMAStatements.S_mo_116970
import Mathlib

/-!
# A star dominated by every longest tour on a circle

The longest tour dominates the cutoff counts of a star centered at one of the given points.
We use chord lengths' circular-cut decomposition, a canonical odd cycle / even ladder,
and one-dimensional uncrossing on the opposite halves of the even ladder.

Problem: https://mathoverflow.net/questions/116970
-/
/-! ## MonotoneNeighbor -/
/-! The ordered-neighbor lemma used in the even case of MO 116970. -/
namespace LongestCircleTour

private theorem abs_uncross {x X y Y : ℝ} (hx : x ≤ X) (hy : y ≤ Y) :
    |x-y| + |X-Y| ≤ |x-Y| + |X-y| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

private theorem least_minimizer {k : ℕ} (d : Fin (k+1) → ℝ) :
    ∃ i, (∀ u, d i ≤ d u) ∧ (∀ u, d u ≤ d i → i ≤ u) := by
  classical
  obtain ⟨q, -, hq⟩ := (Finset.univ : Finset (Fin (k+1))).exists_min_image d
    ⟨0, Finset.mem_univ 0⟩
  let s := Finset.univ.filter fun i => d i ≤ d q
  have hs : s.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  let i := s.min' hs
  have hi : d i ≤ d q := (Finset.mem_filter.mp (s.min'_mem hs)).2
  refine ⟨i, fun u => hi.trans (hq u (Finset.mem_univ _)), fun u hu => ?_⟩
  exact s.min'_le u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.trans hi⟩)

private theorem finite_fixed {k : ℕ} (F : Fin (k+1) → Fin (k+1)) (hF : Monotone F) :
    ∃ i, F i = i := by
  classical
  let s := Finset.univ.filter fun i => i ≤ F i
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_le _⟩⟩
  let i := s.max' hs
  have hi : i ≤ F i := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hm : F i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF hi⟩
  exact ⟨i, le_antisymm (s.le_max' _ hm) hi⟩

/-- Given two nondecreasing real lists and order-preserving neighbor choices,
there is a single position in the first list at least as far from each entry
of the second as its chosen neighbor. -/
theorem monotoneNeighbor {k : ℕ} (a b : Fin (k+1) → ℝ) (ha : Monotone a) (hb : Monotone b)
    (f : Fin (k+1) → Fin (k+1)) (hf : Monotone f) :
    ∃ j, ∀ i, |a (f i) - b i| ≤ |a j - b i| := by
  classical
  let W (j i : Fin (k+1)) : ℝ := |a j - b i| - |a (f i) - b i|
  have hm (j) := least_minimizer (W j)
  choose h hmin hleast using hm
  have hh : Monotone h := by
    intro j l hjl
    by_contra! rev
    have hc := abs_uncross (ha hjl) (hb rev.le)
    have h₁ := hmin j (h l)
    have h₂ := hmin l (h j)
    have ht : W j (h l) ≤ W j (h j) := by
      dsimp only [W] at h₁ h₂ ⊢
      linarith
    exact (not_le_of_gt rev) (hleast j (h l) ht)
  obtain ⟨j, hj⟩ := finite_fixed (fun j => f (h j)) (hf.comp hh)
  refine ⟨j, fun i => ?_⟩
  have hi := hmin j i
  dsimp only [W] at hi
  rw [hj, sub_self] at hi
  exact sub_nonneg.mp hi

end LongestCircleTour

/-! ## EvenTransport -/
namespace LongestCircleTour

/-- The unit circle with real angles in radians. -/
noncomputable def point (a : ℝ) : ℂ := Complex.exp (Complex.I * (a : ℂ))

@[simp] theorem norm_point (a : ℝ) : ‖point a‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem chord_sin (a b : ℝ) :
    ‖point a - point b‖ = |2 * Real.sin ((b-a)/2)| := by
  rw [norm_sub_rev]
  have he : point a * point (b-a) = point b := by
    unfold point
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  rw [show point b - point a = point a * (point (b-a) - 1) by
    rw [mul_sub, he, mul_one], norm_mul, norm_point, one_mul]
  exact Complex.norm_exp_I_mul_ofReal_sub_one _

theorem chord_le_chord_of_span {a b u v : ℝ} (h : |b-a| ≤ v-u) (hπ : v-u ≤ Real.pi) :
    ‖point a - point b‖ ≤ ‖point u - point v‖ := by
  have ordered {a b : ℝ} (hab : a ≤ b) (hab' : b-a ≤ v-u) :
      ‖point a - point b‖ ≤ ‖point u - point v‖ := by
    have hp := Real.pi_pos
    have hz : 0 ≤ Real.sin ((b-a)/2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hu : 0 ≤ Real.sin ((v-u)/2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hh : Real.sin ((b-a)/2) ≤ Real.sin ((v-u)/2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [chord_sin, chord_sin, abs_of_nonneg (mul_nonneg (by norm_num) hz),
        abs_of_nonneg (mul_nonneg (by norm_num) hu)]
    linarith
  by_cases hab : a ≤ b
  · exact ordered hab ((le_abs_self _).trans h)
  · rw [norm_sub_rev]
    exact ordered (le_of_not_ge hab) (by rw [abs_of_nonpos (by linarith : b-a ≤ 0)] at h; linarith)

theorem chord_cos_antipode {a y : ℝ} (h₀ : a ≤ y) (h₁ : y-a ≤ 2*Real.pi) :
    ‖point a - point y‖ = 2 * Real.cos (|a - (y-Real.pi)| / 2) := by
  have hsin : 0 ≤ Real.sin ((y-a)/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [chord_sin, abs_of_nonneg (mul_nonneg (by norm_num) hsin)]
  have e : |a - (y-Real.pi)| / 2 = |(a - (y-Real.pi))/2| := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  rw [e, Real.cos_abs, show (a - (y-Real.pi))/2 = Real.pi/2 - (y-a)/2 by ring,
    Real.cos_pi_div_two_sub]

/-- For two consecutive ordered blocks of circle points, monotone neighbor
choices in the first block imply a single input point whose distances to
the whole second block are termwise dominated by the chosen chords. -/
theorem separated_block_chords {k : ℕ} (a y : Fin (k+1) → ℝ)
    (ha : Monotone a) (hy : Monotone y) (h₀ : ∀ i j, a j ≤ y i)
    (h₁ : ∀ i j, y i - a j ≤ 2 * Real.pi)
    (f : Fin (k+1) → Fin (k+1)) (hf : Monotone f) :
    ∃ j, ∀ i, ‖point (a j) - point (y i)‖ ≤ ‖point (a (f i)) - point (y i)‖ := by
  obtain ⟨j,hj⟩ := monotoneNeighbor a (fun i => y i - Real.pi) ha
    (fun _ _ hij => sub_le_sub_right (hy hij) _) f hf
  refine ⟨j, fun i => ?_⟩
  rw [chord_cos_antipode (h₀ i j) (h₁ i j), chord_cos_antipode (h₀ i (f i)) (h₁ i (f i))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · positivity
  · have h := h₀ i j
    have h' := h₁ i j
    have hp := Real.pi_pos
    have h'' : |a j - (y i - Real.pi)| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · exact div_le_div_of_nonneg_right (hj i) (by norm_num)

/-- Finite threshold-count bookkeeping. Distances on the first block are
paid by the global lower bound; only the other block requires edge witnesses. -/
theorem threshold_payment {n h : ℕ} (star len : Fin n → ℝ)
    (X Y : Fin h → Fin n) (e : Fin h → Fin n) (L : ℝ)
    (cover : ∀ v, (∃ i, X i = v) ∨ ∃ i, Y i = v)
    (hX : ∀ i, star (X i) ≤ L) (hL : ∀ u, L ≤ len u)
    (he : Function.Injective e) (pay : ∀ i, star (Y i) ≤ len (e i)) (t : ℝ) :
    (Finset.univ.filter (fun v => t ≤ star v)).card ≤
      (Finset.univ.filter (fun u => t ≤ len u)).card := by
  classical
  by_cases ht : t ≤ L
  · simpa [fun u => ht.trans (hL u)] using
      (Finset.card_le_card (Finset.filter_subset (fun v => t ≤ star v) Finset.univ))
  let S := Finset.univ.filter (fun i => t ≤ star (Y i))
  have hs : Finset.univ.filter (fun v => t ≤ star v) ⊆ S.image Y := by
    intro v hv
    have gv := (Finset.mem_filter.mp hv).2
    rcases cover v with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (ht (gv.trans (hX i))).elim
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, gv⟩, rfl⟩
  calc
    _ ≤ (S.image Y).card := Finset.card_le_card hs
    _ ≤ S.card := Finset.card_image_le
    _ ≤ _ := Finset.card_le_card_of_injOn e
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((Finset.mem_filter.mp hi).2).trans (pay i)⟩) he.injOn

/-- The complete transport-to-stars conclusion, parametrized only by the
geometric/combinatorial facts supplied by a shortest canonical ladder edge.
If len is an edge ordering with the same multiset as the input tour,
the conclusion is exactly the domination required by the OMA statement. -/
theorem evenTransport {n k : ℕ} (p : Fin n → ℂ) (len : Fin n → ℝ)
    (X Y : Fin (k+1) → Fin n) (e : Fin (k+1) → Fin n) (f : Fin (k+1) → Fin (k+1))
    (a y : Fin (k+1) → ℝ) (u v : ℝ)
    (cover : ∀ w, (∃ i, X i = w) ∨ ∃ i, Y i = w)
    (hX : ∀ i, p (X i) = point (a i)) (hY : ∀ i, p (Y i) = point (y i))
    (ha : Monotone a) (hy : Monotone y) (h₀ : ∀ i j, a j ≤ y i)
    (h₁ : ∀ i j, y i - a j ≤ 2*Real.pi)
    (hspan : ∀ i j, |a i-a j| ≤ v-u) (hπ : v-u ≤ Real.pi)
    (hlow : ∀ w, ‖point u - point v‖ ≤ len w)
    (hf : Monotone f) (he : Function.Injective e)
    (hedge : ∀ i, ‖p (X (f i)) - p (Y i)‖ ≤ len (e i)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ t : ℝ,
      (Finset.univ.filter (fun w => t ≤ ‖z - p w‖)).card ≤
        (Finset.univ.filter (fun w => t ≤ len w)).card := by
  obtain ⟨j, hj⟩ := separated_block_chords a y ha hy h₀ h₁ f hf
  refine ⟨point (a j), norm_point _, fun t => ?_⟩
  apply threshold_payment (fun w => ‖point (a j) - p w‖) len X Y e ‖point u - point v‖ cover
  · intro i
    rw [hX i]
    exact chord_le_chord_of_span (hspan i j) hπ
  · exact hlow
  · exact he
  · intro i
    rw [hY i]
    apply (hj i).trans
    rw [← hX, ← hY]
    exact hedge i

end LongestCircleTour

/-! ## KalmansonGaps -/
/-! Exact nonnegative cut weights for Euclidean chord length in cyclic order. -/

namespace LongestCircleTour
open Real

private theorem chord_forward {a b : ℝ} (hab : a ≤ b) (hp : b-a ≤ 2*Real.pi) :
    ‖point a - point b‖ = 2*sin ((b-a)/2) := by
  rw [chord_sin, abs_of_nonneg (mul_nonneg (by norm_num)
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))]

/-- The unscaled split coefficient of disjoint (possibly touching) gaps in
cyclic order. All angles are lifted to a single real period. -/
noncomputable def gapWeight (a b c d : ℝ) : ℝ :=
  ‖point a - point c‖ + ‖point b - point d‖ -
  ‖point a - point d‖ - ‖point b - point c‖

theorem gapWeight_eq {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hp : d-a ≤ 2*Real.pi) :
    gapWeight a b c d =
      8*sin ((b-a)/4)*sin ((d-c)/4)*sin ((c+d-a-b)/4) := by
  have S (t : ℝ) : sin ((t-a)/2) - sin ((t-b)/2) =
      2*sin ((b-a)/4)*cos ((2*t-a-b)/4) := by
    rw [sin_sub_sin, show ((t-a)/2-(t-b)/2)/2 = (b-a)/4 by ring,
      show ((t-a)/2+(t-b)/2)/2 = (2*t-a-b)/4 by ring]
  have K : cos ((2*c-a-b)/4) - cos ((2*d-a-b)/4) =
      2*sin ((c+d-a-b)/4)*sin ((d-c)/4) := by
    rw [cos_sub_cos,
      show ((2*c-a-b)/4 + (2*d-a-b)/4)/2 = (c+d-a-b)/4 by ring,
      show ((2*c-a-b)/4 - (2*d-a-b)/4)/2 = -((d-c)/4) by ring, sin_neg]
    ring
  unfold gapWeight
  rw [chord_forward (hab.trans hbc) (by linarith), chord_forward (hbc.trans hcd) (by linarith),
    chord_forward (hab.trans (hbc.trans hcd)) hp, chord_forward hbc (by linarith)]
  calc
    _ = 2*((sin ((c-a)/2)-sin ((c-b)/2))-(sin ((d-a)/2)-sin ((d-b)/2))) := by ring
    _ = 4*sin ((b-a)/4)*(cos ((2*c-a-b)/4)-cos ((2*d-a-b)/4)) := by rw [S,S]; ring
    _ = _ := by rw [K]; ring

theorem gapWeight_nonneg {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hp : d-a ≤ 2*Real.pi) :
    0 ≤ gapWeight a b c d := by
  rw [gapWeight_eq hab hbc hcd hp]
  have h₁ : 0 ≤ sin ((b-a)/4) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have h₂ : 0 ≤ sin ((d-c)/4) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have h₃ : 0 ≤ sin ((c+d-a-b)/4) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  positivity

theorem gapWeight_pos {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) (hp : d-a ≤ 2*Real.pi) :
    0 < gapWeight a b c d := by
  rw [gapWeight_eq hab.le hbc hcd.le hp]
  have h₁ : 0 < sin ((b-a)/4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have h₂ : 0 < sin ((d-c)/4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have h₃ : 0 < sin ((c+d-a-b)/4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

/-- Rectangle telescoping for the gap kernel of an arbitrary distance table. -/
theorem gap_rectangle (D : ℕ → ℕ → ℝ) (r s : ℕ) :
    (∑ i ∈ Finset.range r, ∑ j ∈ Finset.range s,
      (D i j + D (i+1) (j+1) - D i (j+1) - D (i+1) j)) =
    D 0 0 + D r s - D 0 s - D r 0 := by
  have C (i : ℕ) : (∑ j ∈ Finset.range s,
      (D i j + D (i+1) (j+1) - D i (j+1) - D (i+1) j)) =
      (D (i+1) s - D (i+1) 0) - (D i s - D i 0) := by
    calc
      _ = ∑ j ∈ Finset.range s, ((D (i+1) (j+1) - D (i+1) j) -
          (D i (j+1) - D i j)) := Finset.sum_congr rfl (fun j _ => by ring)
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_range_sub, Finset.sum_range_sub]
  simp_rw [C]
  rw [Finset.sum_range_sub (fun i => D i s - D i 0)]
  ring

/-- Every chord is the sum of its separating split weights, rotated so
the first endpoint is at 0 and the second endpoint is at r.  We multiply
by two because gapWeight is the difference rather than its half. -/
theorem gap_sum_chord (θ : ℕ → ℝ) (r s : ℕ)
    (hcycle : point (θ (r+s)) = point (θ 0)) :
    (∑ i ∈ Finset.range r, ∑ j ∈ Finset.range s,
      gapWeight (θ i) (θ (i+1)) (θ (r+j)) (θ (r+j+1))) =
    2 * ‖point (θ 0) - point (θ r)‖ := by
  have H := gap_rectangle (fun i j => ‖point (θ i) - point (θ (r+j))‖) r s
  simp only [← Nat.add_assoc, Nat.add_zero, hcycle, sub_self, norm_zero, sub_zero] at H
  unfold gapWeight
  rw [H, norm_sub_rev (point (θ r)) (point (θ 0))]
  ring

end LongestCircleTour

/-! ## ThresholdCuts -/
namespace LongestCircleTour
open Finset

/-- Unscaled mixed difference across two gaps of a square table. -/
def Delta (D : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  D i j + D (i+1) (j+1) - D i (j+1) - D (i+1) j

/-- The physical edge [u,v] crosses the circular cut indexed by gaps i,j
exactly when one gap, but not the other, is between the two site ranks. -/
def gapSeparates (u v i j : ℕ) : Prop :=
  ((min u v ≤ i ∧ i < max u v) ∧ ¬ (min u v ≤ j ∧ j < max u v)) ∨
  (¬ (min u v ≤ i ∧ i < max u v) ∧ (min u v ≤ j ∧ j < max u v))
instance (u v i j : ℕ) : Decidable (gapSeparates u v i j) := by unfold gapSeparates; infer_instance

theorem gapSeparates_as_cut (u v i j : ℕ) :
    gapSeparates u v i j ↔
      ((min i j < u ∧ u ≤ max i j) ∧ ¬ (min i j < v ∧ v ≤ max i j)) ∨
      (¬ (min i j < u ∧ u ≤ max i j) ∧ (min i j < v ∧ v ≤ max i j)) := by
  unfold gapSeparates; omega

private theorem delta_symm (D : ℕ → ℕ → ℝ) (sym : ∀ i j, D i j=D j i) (i j : ℕ) :
    Delta D i j = Delta D j i := by unfold Delta; rw [sym i j,sym (i+1) (j+1),sym i (j+1),sym (i+1) j]; ring

private theorem delta_row (D : ℕ → ℕ → ℝ) (i a b : ℕ) (hab : a ≤ b) :
    (∑ j ∈ Ico a b, Delta D i j) =
    (D (i+1) b-D (i+1) a) - (D i b-D i a) := by
  calc
    _ = ∑ j ∈ Ico a b, ((D (i+1) (j+1)-D (i+1) j) - (D i (j+1)-D i j)) :=
      sum_congr rfl (fun j _ => by unfold Delta; ring)
    _ = _ := by rw [sum_sub_distrib, sum_Ico_sub _ hab, sum_Ico_sub _ hab]

private theorem delta_square (D : ℕ → ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∑ i ∈ Ico a b, ∑ j ∈ Ico a b, Delta D i j) = D b b - D b a - D a b + D a a := by
  simp_rw [delta_row D _ a b hab]
  rw [sum_Ico_sub (fun i => D i b-D i a) hab]
  ring

private theorem splitSum {α : Type*} [DecidableEq α] (U A : Finset α) (h : A⊆U) (g : α→ℝ) :
    (∑ i ∈ U, g i) = (∑ i ∈ A, g i) + ∑ i ∈ U \ A, g i := by
  rw [sum_sdiff_eq_sub h]
  ring

/-- A single common set of circular split coefficients reconstructs EVERY
table entry. Ordered gap pairs count each physical separating cut twice. -/
theorem globalCutDecomposition (D : ℕ → ℕ → ℝ) (N u v : ℕ)
    (hu : u ≤ N) (hv : v ≤ N) (sym : ∀ i j, D i j = D j i)
    (diag : ∀ i, D i i=0) (wrap : ∀ i, D i N=D i 0) :
    (∑ i ∈ range N, ∑ j ∈ range N, if gapSeparates u v i j then Delta D i j else 0)
    = 4 * D u v := by
  classical
  let a := min u v
  let b := max u v
  let A := Ico a b
  let U := range N
  let B := U \ A
  have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
  have hAU : A⊆U := by
    intro i hi
    have hib := (mem_Ico.mp hi).2
    exact mem_range.mpr (lt_of_lt_of_le hib (max_le hu hv))
  have sA (i : ℕ) : i ∈ A ↔ a ≤ i ∧ i<b := mem_Ico
  have htot (i : ℕ) : (∑ j ∈ U, Delta D i j) = 0 := by
    have h := delta_row D i 0 N (Nat.zero_le _)
    simpa [U, Nat.Ico_zero_eq_range, wrap] using h
  have hsB (i : ℕ) : (∑ j ∈ B, Delta D i j) = -(∑ j ∈ A, Delta D i j) := by
    dsimp only [B]; rw [sum_sdiff_eq_sub hAU, htot, zero_sub]
  let g i j := if gapSeparates u v i j then Delta D i j else 0
  have hg (i j : ℕ) : gapSeparates u v i j ↔ (i∈A ∧ j∉A) ∨ (i∉A ∧ j∈A) := by
    simp only [sA]; rfl
  have ha (i) (hi : i∈A) : (∑ j ∈ U, g i j) = ∑ j ∈ B, Delta D i j := by
    rw [splitSum U A hAU]
    have h₁ : (∑ j ∈ A, g i j)=0 := sum_eq_zero (fun j hj => by simp [g,hg,hi,hj])
    rw [h₁,zero_add]
    exact sum_congr rfl (fun j hj => by simp [g,hg,hi,(mem_sdiff.mp hj).2])
  have hb (i) (hi : i∈B) : (∑ j ∈ U, g i j) = ∑ j ∈ A, Delta D i j := by
    rw [splitSum U A hAU]
    have hnot := (mem_sdiff.mp hi).2
    have h₁ : (∑ j ∈ B, g i j)=0 := sum_eq_zero (fun j hj => by
      simp [g,hg,hnot,(mem_sdiff.mp hj).2])
    change (∑ j ∈ A, g i j) + (∑ j ∈ B, g i j) = _
    rw [h₁,add_zero]
    exact sum_congr rfl (fun j hj => by simp [g,hg,hnot,hj])
  have hs : (∑ i ∈ B, ∑ j ∈ A, Delta D i j) = ∑ i ∈ A, ∑ j ∈ B, Delta D i j := by
    rw [sum_comm]; exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => delta_symm D sym j i))
  change (∑ i ∈ U, ∑ j ∈ U, g i j) = _
  rw [splitSum U A hAU]
  change (∑ i ∈ A, ∑ j ∈ U, g i j) + (∑ i ∈ B, ∑ j ∈ U, g i j) = _
  rw [sum_congr rfl ha, sum_congr rfl hb, hs]
  simp_rw [hsB]
  rw [sum_neg_distrib]
  have hsq := delta_square D a b hab
  have heq : D a b = D u v := by
    rcases le_total u v with huv|hvu
    · simp [a,b,huv]
    · simp [a,b,hvu,sym v u]
  change -(∑ i ∈ Ico a b, ∑ j ∈ Ico a b, Delta D i j) + _ = _
  rw [hsq,diag,diag,sym b a,heq]
  ring

/-- A second, possibly signed system of weights transfers across a global
tie provided it vanishes wherever the positive weights are zero. -/
theorem transfer_from_positive_support {γ : Type*} (G : Finset γ) (w q H C : γ → ℝ)
    (nonneg : ∀ g ∈ G, 0 ≤ w g) (dom : ∀ g ∈ G, H g ≤ C g)
    (optimal : (∑ g ∈ G, w g*C g) ≤ ∑ g ∈ G, w g*H g)
    (support : ∀ g ∈ G, w g=0 → q g=0) :
    (∑ g ∈ G, q g*H g) = ∑ g ∈ G, q g*C g := by
  have hterm (g) (hg : g ∈ G) : w g*H g ≤ w g*C g :=
    mul_le_mul_of_nonneg_left (dom g hg) (nonneg g hg)
  have hsum := le_antisymm (sum_le_sum hterm) optimal
  have heq := (sum_eq_sum_iff_of_le hterm).mp hsum
  apply sum_congr rfl
  intro g hg
  rcases (nonneg g hg).eq_or_lt with hz|hp
  · simp [support g hg hz.symm]
  · rw [mul_left_cancel₀ hp.ne' (heq g hg)]

/-- When a geometric mixed difference vanishes, every masked chord matrix
also has zero mixed difference there; the mask need not be monotone. -/
theorem gap_mask_support (F : ℝ → ℝ) {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hp : d-a ≤ 2*Real.pi) (hzero : gapWeight a b c d = 0) :
    F ‖point a - point c‖ + F ‖point b - point d‖ -
      F ‖point a - point d‖ - F ‖point b - point c‖ = 0 := by
  rcases hab.eq_or_lt with rfl|hab'
  · ring
  rcases hcd.eq_or_lt with rfl|hcd'
  · ring
  exact (ne_of_gt (gapWeight_pos hab' hbc hcd' hp) hzero).elim

end LongestCircleTour

/-! ## CutProfile -/
namespace LongestCircleTour
open Finset

/-- Finite family of oriented edges on natural-number ranks. -/
abbrev Edges (m : ℕ) := Fin m → ℕ × ℕ

/-- Number (as a real) of edges cut by the interval between two gaps. -/
def profile {m : ℕ} (H : Edges m) (i j : ℕ) : ℝ :=
  ∑ e, if gapSeparates (H e).1 (H e).2 i j then (1:ℝ) else 0

private theorem profile_diag {m : ℕ} (H : Edges m) (i : ℕ) : profile H i i=0 := by
  unfold profile
  exact sum_eq_zero (fun e _ => if_neg (by unfold gapSeparates; tauto))

/-- Diagonal gap pairs never separate vertices; set their coefficient to zero. -/
def splitCoef (D : ℕ→ℕ→ℝ) (g : ℕ×ℕ) : ℝ :=
  if g.1=g.2 then 0 else Delta D g.1 g.2

theorem additiveEdgeProfile {m : ℕ} (D : ℕ→ℕ→ℝ) (N : ℕ) (H : Edges m)
    (bound : ∀ e, (H e).1 ≤ N ∧ (H e).2 ≤ N)
    (sym : ∀ i j, D i j = D j i) (diag : ∀ i, D i i=0) (wrap : ∀ i, D i N=D i 0) :
    4*(∑ e, D (H e).1 (H e).2) =
    ∑ g ∈ (range N) ×ˢ (range N), splitCoef D g * profile H g.1 g.2 := by
  classical
  let Z (e : Fin m) i j := if gapSeparates (H e).1 (H e).2 i j then Delta D i j else 0
  rw [mul_sum]
  calc
    _ = ∑ e, ∑ i ∈ range N, ∑ j ∈ range N, Z e i j := sum_congr rfl (fun e _ =>
      (globalCutDecomposition D N _ _ (bound e).1 (bound e).2 sym diag wrap).symm)
    _ = ∑ i ∈ range N, ∑ e, ∑ j ∈ range N, Z e i j := sum_comm
    _ = ∑ i ∈ range N, ∑ j ∈ range N, ∑ e, Z e i j :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      rw [sum_product]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      by_cases h : i=j
      · subst j
        rw [profile_diag, mul_zero]
        exact sum_eq_zero (fun e _ => if_neg (by unfold gapSeparates; tauto))
      · simp only [splitCoef, h, if_false, profile, mul_sum]
        apply sum_congr rfl
        intro e _
        simp [Z, mul_ite]

noncomputable def masked (F : ℝ→ℝ) (θ : ℕ→ℝ) (i j : ℕ) : ℝ := F ‖point (θ i)-point (θ j)‖

private theorem masked_sym (F : ℝ→ℝ) (θ : ℕ→ℝ) (i j : ℕ) :
    masked F θ i j = masked F θ j i := by simp only [masked, norm_sub_rev (point (θ i))]

private theorem coef_sym (F : ℝ→ℝ) (θ : ℕ→ℝ) (i j : ℕ) :
    splitCoef (masked F θ) (i,j) = splitCoef (masked F θ) (j,i) := by
  by_cases h : i=j
  · subst j; rfl
  simp only [splitCoef,h,Ne.symm h,if_false,Delta]
  rw [masked_sym F θ i j,masked_sym F θ (i+1) (j+1),masked_sym F θ i (j+1),masked_sym F θ (i+1) j]
  ring

private theorem commonSupport (F : ℝ→ℝ) (θ : ℕ→ℝ) (N : ℕ)
    (mon : ∀ x y, x ≤ y → y ≤ N → θ x ≤ θ y) (width : θ N - θ 0 ≤ 2*Real.pi)
    (i j : ℕ) (hi : i<N) (hj : j<N) :
    0 ≤ splitCoef (masked id θ) (i,j) ∧
      (splitCoef (masked id θ) (i,j)=0 → splitCoef (masked F θ) (i,j)=0) := by
  have ordered (i j : ℕ) (hij : i<j) (hj : j<N) :
      0 ≤ splitCoef (masked id θ) (i,j) ∧
      (splitCoef (masked id θ) (i,j)=0 → splitCoef (masked F θ) (i,j)=0) := by
    have hab := mon i (i+1) (by omega) (by omega)
    have hbc := mon (i+1) j (by omega) (by omega)
    have hcd := mon j (j+1) (by omega) (by omega)
    have hp : θ (j+1)-θ i ≤ 2*Real.pi := by
      have h₁ := mon 0 i (by omega) (by omega)
      have h₂ := mon (j+1) N (by omega) le_rfl
      linarith
    simp only [splitCoef,hij.ne,if_false,Delta,masked,id_eq]
    exact ⟨gapWeight_nonneg hab hbc hcd hp, gap_mask_support F hab hbc hcd hp⟩
  rcases lt_trichotomy i j with h|rfl|h
  · exact ordered _ _ h hj
  · simp [splitCoef]
  · rw [coef_sym id θ i j,coef_sym F θ i j]
    exact ordered _ _ h hi

/-- Cut domination implies the usual chord-length domination. -/
theorem length_le_of_profile {m : ℕ} (θ : ℕ→ℝ) (N : ℕ) (H C : Edges m)
    (mon : ∀ x y, x ≤ y → y ≤ N → θ x ≤ θ y) (width : θ N-θ 0 ≤ 2*Real.pi)
    (wrap : point (θ N)=point (θ 0))
    (hH : ∀ e,(H e).1 ≤ N ∧ (H e).2 ≤ N) (hC : ∀ e,(C e).1 ≤ N ∧ (C e).2 ≤ N)
    (dom : ∀ i j, i<N → j<N → profile H i j ≤ profile C i j) :
    (∑ e, masked id θ (H e).1 (H e).2) ≤ ∑ e, masked id θ (C e).1 (C e).2 := by
  have T (E : Edges m) (hE : ∀ e, (E e).1 ≤ N ∧ (E e).2 ≤ N) :=
    additiveEdgeProfile (masked id θ) N E hE (masked_sym id θ)
      (by intro i; simp [masked]) (by intro i; simp [masked,wrap])
  have h : (∑ g ∈ (range N) ×ˢ (range N), splitCoef (masked id θ) g * profile H g.1 g.2) ≤
      ∑ g ∈ (range N) ×ˢ (range N), splitCoef (masked id θ) g * profile C g.1 g.2 := by
    apply sum_le_sum
    intro g hg
    have hi := mem_range.mp (mem_product.mp hg).1
    have hj := mem_range.mp (mem_product.mp hg).2
    exact mul_le_mul_of_nonneg_left (dom _ _ hi hj) (commonSupport id θ N mon width _ _ hi hj).1
  rw [← T H hH,← T C hC] at h
  linarith

/-- Equality of total Euclidean length for a pointwise cut-dominated family
forces equality for every masked chord-length sum (including arbitrary
thresholds), even with repeated physical points. -/
theorem allMasksTransfer {m : ℕ} (θ : ℕ→ℝ) (N : ℕ) (H C : Edges m)
    (mon : ∀ x y, x ≤ y → y ≤ N → θ x ≤ θ y) (width : θ N-θ 0 ≤ 2*Real.pi)
    (wrap : point (θ N)=point (θ 0))
    (hH : ∀ e, (H e).1 ≤ N ∧ (H e).2 ≤ N) (hC : ∀ e, (C e).1 ≤ N ∧ (C e).2 ≤ N)
    (dom : ∀ i j, i<N → j<N → profile H i j ≤ profile C i j)
    (opt : (∑ e, masked id θ (C e).1 (C e).2) ≤ ∑ e, masked id θ (H e).1 (H e).2)
    (F : ℝ→ℝ) (hF : F 0=0) :
    (∑ e, masked F θ (H e).1 (H e).2) = ∑ e, masked F θ (C e).1 (C e).2 := by
  classical
  let G := (range N) ×ˢ (range N)
  have T (W : ℝ→ℝ) (hW : W 0=0) (E : Edges m) (hE : ∀ e,(E e).1 ≤ N ∧ (E e).2 ≤ N) :
      4*(∑ e, masked W θ (E e).1 (E e).2) =
      ∑ g ∈ G, splitCoef (masked W θ) g * profile E g.1 g.2 :=
    additiveEdgeProfile _ _ E hE (masked_sym W θ) (by intro i; simp [masked,hW])
      (by intro i; simp [masked,wrap])
  have eqt := transfer_from_positive_support G (splitCoef (masked id θ)) (splitCoef (masked F θ))
    (fun g => profile H g.1 g.2) (fun g => profile C g.1 g.2)
    (fun g hg => (commonSupport F θ N mon width _ _ (mem_range.mp (mem_product.mp hg).1)
      (mem_range.mp (mem_product.mp hg).2)).1)
    (fun g hg => dom _ _ (mem_range.mp (mem_product.mp hg).1) (mem_range.mp (mem_product.mp hg).2))
    (by rw [← T id rfl C hC, ← T id rfl H hH]; linarith)
    (fun g hg => (commonSupport F θ N mon width _ _ (mem_range.mp (mem_product.mp hg).1)
      (mem_range.mp (mem_product.mp hg).2)).2)
  rw [← T F hF H hH,← T F hF C hC] at eqt
  linarith

/-- The exact consequence for real thresholds and cardinalities, in the
form needed to transfer from a canonical even tour to an arbitrary longest
tour, including ties and repeated locations. -/
theorem thresholdCountsEqual {m : ℕ} (θ : ℕ→ℝ) (N : ℕ) (H C : Edges m)
    (mon : ∀ x y, x ≤ y → y ≤ N → θ x ≤ θ y) (width : θ N-θ 0 ≤ 2*Real.pi)
    (wrap : point (θ N)=point (θ 0))
    (hH : ∀ e, (H e).1 ≤ N ∧ (H e).2 ≤ N) (hC : ∀ e, (C e).1 ≤ N ∧ (C e).2 ≤ N)
    (dom : ∀ i j, i<N → j<N → profile H i j ≤ profile C i j)
    (opt : (∑ e, masked id θ (C e).1 (C e).2) ≤ ∑ e, masked id θ (H e).1 (H e).2)
    (t : ℝ) :
    (Finset.univ.filter (fun e => t ≤ ‖point (θ (H e).1)-point (θ (H e).2)‖)).card =
    (Finset.univ.filter (fun e => t ≤ ‖point (θ (C e).1)-point (θ (C e).2)‖)).card := by
  classical
  by_cases ht : t ≤ 0
  · simp [fun x y => ht.trans (norm_nonneg (point x-point y))]
  let F (x : ℝ) : ℝ := if t ≤ x then 1 else 0
  have he := allMasksTransfer θ N H C mon width wrap hH hC dom opt F (by simp [F,ht])
  have hs (E : Edges m) : (∑ e, masked F θ (E e).1 (E e).2) =
      ((Finset.univ.filter (fun e => t ≤ ‖point (θ (E e).1)-point (θ (E e).2)‖)).card : ℝ) := by
    simp [masked,F]
  rw [hs,hs] at he
  exact_mod_cast he

end LongestCircleTour

/-! ## CircleChart -/
namespace LongestCircleTour

theorem point_period (x : ℝ) : point (x+2*Real.pi) = point x := by
  unfold point
  have h : Complex.I * ((x+2*Real.pi : ℝ) : ℂ) =
      Complex.I*(x : ℂ) + 2*(Real.pi : ℂ)*Complex.I := by push_cast; ring
  rw [h,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

theorem point_arg (z : ℂ) (hz : ‖z‖=1) : point z.arg = z := by
  simpa [point,hz,mul_comm] using Complex.norm_mul_exp_arg_mul_I z

/-- A one-turn ordered angular chart with rank N closing the circle again.
Repeated sites are kept as separate labels, ordered stably by angle. -/
structure Chart {m : ℕ} (p : Fin (m+1) → ℂ) where
  order : Equiv.Perm (Fin (m+1))
  θ : ℕ → ℝ
  mono : ∀ x y, x ≤ y → y ≤ m+1 → θ x ≤ θ y
  period : θ (m+1) = θ 0+2*Real.pi
  value : ∀ i : Fin (m+1), p (order i) = point (θ i.val)

noncomputable def chartOfUnit {m : ℕ} (p : Fin (m+1) → ℂ) (unit : ∀ i, ‖p i‖=1) :
    Chart p := by
  classical
  let A : Fin (m+1) → ℝ := fun i => (p i).arg
  let π := Tuple.sort A
  let θ (i : ℕ) := if hi : i < m+1 then A (π ⟨i,hi⟩) else A (π 0)+2*Real.pi
  refine ⟨π,θ,?_,?_,?_⟩
  · intro x y hxy hy
    by_cases h : y < m+1
    · have hx : x < m+1 := lt_of_le_of_lt hxy h
      simp only [θ,dif_pos h,dif_pos hx]
      exact Tuple.monotone_sort A (show (⟨x,hx⟩ : Fin (m+1)) ≤ ⟨y,h⟩ from hxy)
    by_cases hx : x < m+1
    · simp only [θ,dif_pos hx,dif_neg h]
      have hl := Complex.neg_pi_lt_arg (p (π 0))
      have hu := Complex.arg_le_pi (p (π ⟨x,hx⟩))
      dsimp only [A]; linarith
    · simp only [θ,dif_neg hx,dif_neg h,le_refl]
  · simp [θ]
  · intro i
    simp only [θ,dif_pos i.isLt]
    exact (point_arg _ (unit _)).symm

/-- Radian angles for the rank order cyclically shifted forward by s.
Its inputs are used only for offsets 0,…,N. -/
noncomputable def shiftedAngle (θ : ℕ→ℝ) (N s i : ℕ) : ℝ :=
  if s+i < N then θ (s+i) else θ (s+i-N) + 2*Real.pi

theorem shiftedAngle_monotone (θ : ℕ→ℝ) (N s : ℕ) (hs : s<N)
    (mono : ∀ x y, x ≤ y → y ≤ N → θ x ≤ θ y)
    (period : θ N = θ 0 + 2*Real.pi) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
    shiftedAngle θ N s i ≤ shiftedAngle θ N s j := by
  unfold shiftedAngle
  split <;> split
  · apply mono <;> omega
  · rename_i hx hy
    have h₁ := mono (s+i) N (by omega) le_rfl
    have h₂ := mono 0 (s+j-N) (Nat.zero_le _) (by omega)
    linarith
  · omega
  · apply add_le_add_left
    apply mono <;> omega

theorem shiftedAngle_period (θ : ℕ→ℝ) (N s : ℕ) (hs : s<N) :
    shiftedAngle θ N s N = shiftedAngle θ N s 0 + 2*Real.pi := by
  simp [shiftedAngle,hs]

theorem shiftedAngle_point (θ : ℕ→ℝ) (N s i : ℕ) (hs : s<N) (hi : i ≤ N) :
    point (shiftedAngle θ N s i) = point (θ ((s+i)%N)) := by
  unfold shiftedAngle
  split
  · rename_i h; rw [Nat.mod_eq_of_lt h]
  · rename_i h
    rw [point_period, Nat.mod_eq_sub_mod (by omega : N ≤ s+i),
      Nat.mod_eq_of_lt (by omega : s+i-N < N)]

end LongestCircleTour

/-! ## AssignmentColumn -/
namespace LongestCircleTour
open Function

private theorem has_periodic {α : Type*} [Finite α] [Nonempty α] (f : α → α) :
    ∃ x, x ∈ periodicPts f := by
  classical
  let x := Classical.choice ‹Nonempty α›
  obtain ⟨m, n, he, hne⟩ : ∃ m n, f^[m] x = f^[n] x ∧ m ≠ n := by
    simpa [Injective] using not_injective_infinite_finite (f^[·] x)
  have aux (m n : ℕ) (hmn : m<n) (h : f^[m] x=f^[n] x) : ∃ y, y ∈ periodicPts f := by
    refine ⟨f^[m] x, mk_mem_periodicPts (n := n-m) (by omega) ?_⟩
    change f^[n-m] (f^[m] x) = f^[m] x
    rw [← iterate_add_apply, Nat.sub_add_cancel hmn.le, ← h]
  rcases lt_or_gt_of_ne hne with hl|hg
  · exact aux m n hl he
  · exact aux n m hg he.symm

/-- A finite matrix with maximum-weight diagonal has a column dominated
pointwise by the diagonal. -/
theorem maximumDiagonal {α : Type*} [Fintype α] [Nonempty α] (W : α → α → ℝ)
    (hmax : ∀ σ : Equiv.Perm α, (∑ j, W (σ j) j) ≤ ∑ j, W j j) :
    ∃ j, ∀ i, W i j ≤ W i i := by
  classical
  by_contra! bad
  choose f hf using bad
  let S := periodicPts f
  let τ : Equiv.Perm S := Set.BijOn.equiv f (bijOn_periodicPts f)
  let σ : Equiv.Perm α := Equiv.Perm.ofSubtype τ
  have hon (j : α) (hj : j ∈ S) : σ j = f j := by
    apply (Equiv.Perm.ofSubtype_apply_of_mem τ hj).trans
    rfl
  have hoff (j : α) (hj : j ∉ S) : σ j = j :=
    Equiv.Perm.ofSubtype_apply_of_not_mem τ hj
  have hu (j : α) : W (σ j) (σ j) ≤ W (σ j) j := by
    by_cases h : j ∈ S
    · simpa only [hon j h] using (hf j).le
    · rw [hoff j h]
  obtain ⟨u,huS⟩ := has_periodic f
  have ht : W (σ u) (σ u) < W (σ u) u := by rw [hon u huS]; apply hf
  have hsum : (∑ j, W (σ j) (σ j)) < ∑ j, W (σ j) j :=
    Finset.sum_lt_sum (fun j _ => hu j) ⟨u, Finset.mem_univ _, ht⟩
  have heq : (∑ j, W (σ j) (σ j)) = ∑ j, W j j := Equiv.sum_comp σ (fun j => W j j)
  exact (not_lt_of_ge (hmax σ)) (heq ▸ hsum)

/-- The column lemma in the indexing convention of the original tour. -/
theorem maximumAssignmentColumn {α : Type*} [Fintype α] [Nonempty α]
    (W : α → α → ℝ) (π : Equiv.Perm α)
    (hmax : ∀ σ : Equiv.Perm α, (∑ i, W i (σ i)) ≤ ∑ i, W i (π i)) :
    ∃ j, ∀ i, W i j ≤ W i (π i) := by
  have hb (σ : Equiv.Perm α) : (∑ i, W (σ i) (π i)) ≤ ∑ i, W i (π i) := by
    have he := Equiv.sum_comp σ (fun i => W i (π (σ.symm i)))
    simpa using he.trans_le (hmax (σ.symm.trans π))
  obtain ⟨j,hj⟩ := maximumDiagonal (fun i j => W i (π j)) hb
  exact ⟨π j, hj⟩

end LongestCircleTour

/-! ## TourGlue -/
namespace LongestCircleTour

/-- Rank-indexed directed edge list, arbitrary permutations are allowed. -/
def permEdges {N : ℕ} (σ : Equiv.Perm (Fin N)) : Edges N := fun i => (i.val,(σ i).val)

/-- Edge list obtained by traversing rank order q(0),...,q(m),q(0). -/
def tourEdges {m : ℕ} (q : Equiv.Perm (Fin (m+1))) : Edges (m+1) :=
  fun i => ((q i).val,(q (i+1)).val)

/-- Reindexing edge slots has no effect on a cut profile. -/
theorem profile_reindex {m : ℕ} (H : Edges m) (q : Equiv.Perm (Fin m)) (i j : ℕ) :
    profile (H ∘ q) i j = profile H i j := by
  exact Equiv.sum_comp q (fun e => if gapSeparates (H e).1 (H e).2 i j then (1:ℝ) else 0)

/-- The permutation giving the successor of each rank in the tour q. -/
def tourSucc {m : ℕ} (q : Equiv.Perm (Fin (m+1))) : Equiv.Perm (Fin (m+1)) :=
  q.symm.trans ((finRotate (m+1)).trans q)

theorem tourSucc_apply {m : ℕ} (q : Equiv.Perm (Fin (m+1))) (i : Fin (m+1)) :
    tourSucc q (q i) = q (i+1) := by simp [tourSucc,finRotate_apply]

theorem profile_tourSucc {m : ℕ} (q : Equiv.Perm (Fin (m+1))) (i j : ℕ) :
    profile (tourEdges q) i j = profile (permEdges (tourSucc q)) i j := by
  have he : tourEdges q = permEdges (tourSucc q) ∘ q := by
    funext x
    simp [tourEdges,permEdges,tourSucc_apply]
  rw [he,profile_reindex]

noncomputable abbrev site (θ : ℕ→ℝ) {N : ℕ} (i : Fin N) := point (θ i.val)

noncomputable def rankLength {N : ℕ} (θ : ℕ→ℝ) (H : Edges N) : ℝ :=
  ∑ e, masked id θ (H e).1 (H e).2

/-- A family of single-cycle witnesses that dominates the cut profiles of
all assignments supplies the odd-case star conclusion for every longest q. -/
theorem oddRankFinish {m : ℕ} (θ : ℕ→ℝ)
    (mon : ∀ x y, x ≤ y → y ≤ m+1 → θ x ≤ θ y) (width : θ (m+1)-θ 0 ≤ 2*Real.pi)
    (wrap : point (θ (m+1))=point (θ 0))
    (q : Equiv.Perm (Fin (m+1)))
    (optimal : ∀ r : Equiv.Perm (Fin (m+1)), rankLength θ (tourEdges r) ≤ rankLength θ (tourEdges q))
    (realize : ∀ σ : Equiv.Perm (Fin (m+1)), ∃ r : Equiv.Perm (Fin (m+1)),
      ∀ i j, i < m+1 → j < m+1 → profile (permEdges σ) i j ≤ profile (tourEdges r) i j) :
    ∃ z : ℂ, ‖z‖=1 ∧ ∀ t : ℝ,
       (Finset.univ.filter (fun i : Fin (m+1) => t ≤ ‖z - site θ (q i)‖)).card ≤
       (Finset.univ.filter (fun i : Fin (m+1) => t ≤ ‖site θ (q i) - site θ (q (i+1))‖)).card := by
  let W (i j : Fin (m+1)) := ‖site θ i-site θ j‖
  have hm (σ : Equiv.Perm (Fin (m+1))) : (∑ i, W i (σ i)) ≤ ∑ i, W i (tourSucc q i) := by
    obtain ⟨r,hr⟩ := realize σ
    have h₁ : rankLength θ (permEdges σ) ≤ rankLength θ (tourEdges r) :=
      length_le_of_profile θ _ (permEdges σ) (tourEdges r) mon width wrap
        (fun i => ⟨i.isLt.le,(σ i).isLt.le⟩)
        (fun i => ⟨(r i).isLt.le,(r (i+1)).isLt.le⟩) hr
    have he := Equiv.sum_comp q (fun i => W i (tourSucc q i))
    simp only [tourSucc_apply] at he
    change (∑ i, W i (σ i)) ≤ _
    exact (h₁.trans (optimal r)).trans_eq he
  obtain ⟨j,hj⟩ := maximumAssignmentColumn W (tourSucc q) hm
  refine ⟨site θ j,norm_point _,fun t => Finset.card_le_card ?_⟩
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans (by
    simpa only [W,tourSucc_apply,norm_sub_rev (site θ (q i)) (site θ j)] using hj (q i))⟩

end LongestCircleTour

/-! ## ShortestArc -/
namespace LongestCircleTour

/-- At least k forward rank steps of a short arc, whichever cyclic
orientation is geometrically shorter. The shortest chosen chord itself
is left unchanged, including the zero-length case. -/
theorem shortArc {N k : ℕ} (θ : ℕ→ℝ) (u v : ℕ) (hu : u<N) (hv : v<N)
    (_mon : ∀ x y, x ≤ y → y ≤ N → θ x ≤ θ y)
    (_period : θ N=θ 0+2*Real.pi)
    (hk₁ : k ≤ max u v-min u v) (hk₂ : k ≤ N-(max u v-min u v)) :
    ∃ s d, s<N ∧ d ≤ N ∧ k ≤ d ∧
    shiftedAngle θ N s d - shiftedAngle θ N s 0 ≤ Real.pi ∧
    ‖point (shiftedAngle θ N s 0) - point (shiftedAngle θ N s d)‖ =
        ‖point (θ u) - point (θ v)‖ := by
  let a := min u v
  let b := max u v
  have ha : a<N := lt_of_le_of_lt (min_le_left _ _) hu
  have hb : b<N := max_lt hu hv
  have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
  have normeq : ‖point (θ a)-point (θ b)‖=‖point (θ u)-point (θ v)‖ := by
    rcases le_total u v with h|h
    · simp [a,b,h]
    · simp [a,b,h,norm_sub_rev (point (θ v)) (point (θ u))]
  have hdir : a+(b-a)=b := by omega
  by_cases h : θ b-θ a ≤ Real.pi
  · refine ⟨a,b-a,ha,by omega,hk₁,?_,?_⟩
    · simpa [shiftedAngle,hdir,ha,hb] using h
    · simpa [shiftedAngle,hdir,ha,hb] using normeq
  · have hwr : b+(N-(b-a))-N=a := by omega
    have hn : ¬ b+(N-(b-a))<N := by omega
    refine ⟨b,N-(b-a),hb,by omega,hk₂,?_,?_⟩
    · simp [shiftedAngle,hwr,hn,hb]; linarith
    · simp only [shiftedAngle,Nat.add_zero,if_pos hb,if_neg hn,hwr,point_period]
      exact (norm_sub_rev _ _).trans normeq

/-- Rank after cyclic shift, with the actual Fin N point type. -/
def atRank {N : ℕ} (s : Fin N) (i : ℕ) : Fin N :=
  ⟨(s.val+i)%N,Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩

theorem firstSecondCover {k : ℕ} (s : Fin (2*(k+1))) (v : Fin (2*(k+1))) :
    (∃ i : Fin (k+1), atRank s i.val = v) ∨
    ∃ i : Fin (k+1), atRank s (k+1+i.val) = v := by
  have hs := s.isLt
  have hv := v.isLt
  obtain ⟨d,hd,he⟩ : ∃ d, d<2*(k+1) ∧ (s.val+d)%(2*(k+1))=v.val := by
    by_cases h : s.val ≤ v.val
    · refine ⟨v.val-s.val,by omega,?_⟩
      rw [show s.val+(v.val-s.val)=v.val by omega,Nat.mod_eq_of_lt hv]
    · refine ⟨2*(k+1)+v.val-s.val,by omega,?_⟩
      rw [show s.val+(2*(k+1)+v.val-s.val)=v.val+2*(k+1) by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt hv]
  by_cases h : d<k+1
  · exact Or.inl ⟨⟨d,h⟩,Fin.ext he⟩
  · refine Or.inr ⟨⟨d-(k+1),by omega⟩,Fin.ext ?_⟩
    change (s.val+(k+1+(d-(k+1))))%(2*(k+1))=_
    rwa [show k+1+(d-(k+1))=d by omega]

private theorem card_perm_filter {α : Type*} [Fintype α] (q : Equiv.Perm α)
    (P : α→Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i => P (q i))).card=(Finset.univ.filter P).card := by
  classical
  simpa using Equiv.sum_comp q (fun i => if P i then (1:ℕ) else 0)

/-- The even-case reduction, parametrized by a completely finite canonical
traversal r, its rank separation, its crossing-edge selections on rotated
half blocks, and its profile dominance over the given traversal q. -/
theorem evenRankFinish {k : ℕ} (θ : ℕ→ℝ) (q r : Equiv.Perm (Fin (2*(k+1))))
    (mon : ∀ x y, x ≤ y → y ≤ 2*(k+1) → θ x ≤ θ y)
    (period : θ (2*(k+1))=θ 0+2*Real.pi)
    (opt : rankLength θ (tourEdges r) ≤ rankLength θ (tourEdges q))
    (dom : ∀ i j, i<2*(k+1) → j<2*(k+1) → profile (tourEdges q) i j ≤ profile (tourEdges r) i j)
    (span : ∀ e, let uv := tourEdges r e
      k ≤ max uv.1 uv.2-min uv.1 uv.2 ∧ k ≤ 2*(k+1)-(max uv.1 uv.2-min uv.1 uv.2))
    (neighbor : ∀ s : Fin (2*(k+1)), ∃ f : Fin (k+1)→Fin (k+1), ∃ e : Fin (k+1)→Fin (2*(k+1)),
      Monotone f ∧ Function.Injective e ∧ ∀ i,
      (tourEdges r (e i) = ((atRank s (f i).val).val,(atRank s (k+1+i.val)).val)) ∨
      (tourEdges r (e i) = ((atRank s (k+1+i.val)).val,(atRank s (f i).val).val))) :
    ∃ z : ℂ, ‖z‖=1 ∧ ∀ t : ℝ,
       (Finset.univ.filter (fun i : Fin (2*(k+1)) => t ≤ ‖z - site θ (q i)‖)).card ≤
       (Finset.univ.filter (fun i : Fin (2*(k+1)) => t ≤ ‖site θ (q i) - site θ (q (i+1))‖)).card := by
  classical
  let N := 2*(k+1)
  let L (e : Fin N) := ‖point (θ (tourEdges r e).1)-point (θ (tourEdges r e).2)‖
  obtain ⟨e₀,-,he₀⟩ := (Finset.univ : Finset (Fin N)).exists_min_image L
    ⟨⟨0,by dsimp only [N]; omega⟩,Finset.mem_univ _⟩
  let uv := tourEdges r e₀
  have bnd (o : Equiv.Perm (Fin (2*(k+1)))) (i : Fin N) :
       (tourEdges o i).1<N ∧ (tourEdges o i).2<N := ⟨(o i).isLt,(o (i+1)).isLt⟩
  obtain ⟨s,d,hs,hd,hk,hδ,hL⟩ := shortArc θ uv.1 uv.2
    (bnd r e₀).1 (bnd r e₀).2 mon period (span e₀).1 (span e₀).2
  let z₀ : Fin N := ⟨s,hs⟩
  let b := shiftedAngle θ N s
  let X (i : Fin (k+1)) := atRank z₀ i.val
  let Y (i : Fin (k+1)) := atRank z₀ (k+1+i.val)
  have bmono {x y : ℕ} (hxy : x ≤ y) (hy : y ≤ N) : b x ≤ b y :=
    shiftedAngle_monotone θ N s hs mon period x y hxy hy
  have hθ (i : ℕ) (hi : i ≤ N) : site θ (atRank z₀ i) = point (b i) :=
    (shiftedAngle_point θ N s i hs hi).symm
  obtain ⟨f,e,hf,he,hE⟩ := neighbor z₀
  have XX (i : Fin (k+1)) : site θ (X i)=point (b i.val) := hθ _ (by have := i.isLt; dsimp [N]; omega)
  have YY (i : Fin (k+1)) : site θ (Y i)=point (b (k+1+i.val)) := hθ _ (by have := i.isLt; dsimp [N]; omega)
  obtain ⟨z,hz,hzstar⟩ := evenTransport (site θ) L X Y e f
    (fun i => b i.val) (fun i => b (k+1+i.val)) (b 0) (b d)
    (firstSecondCover z₀) XX YY
    (fun i j h => bmono h (by have := j.isLt; dsimp [N]; omega))
    (fun i j h => bmono (by have : i.val ≤ j.val := h; omega)
                         (by have := j.isLt; dsimp [N]; omega))
    (fun i j => bmono (by have := j.isLt; omega)
                      (by have := i.isLt; dsimp [N]; omega))
    (fun i j => by
      have h₁ := bmono (Nat.zero_le j.val) (by have := j.isLt; dsimp [N]; omega)
      have h₂ := bmono (show k+1+i.val ≤ N by have := i.isLt;dsimp [N];omega) (le_refl N)
      have h₃ : b N = b 0+2*Real.pi := shiftedAngle_period θ N s hs
      linarith)
    (fun i j => by
      have h₁ := bmono (show i.val ≤ d by have := i.isLt; omega) hd
      have h₂ := bmono (show j.val ≤ d by have := j.isLt; omega) hd
      have h₃ := bmono (Nat.zero_le i.val) (by have := i.isLt; dsimp [N]; omega)
      have h₄ := bmono (Nat.zero_le j.val) (by have := j.isLt; dsimp [N]; omega)
      exact abs_le.mpr ⟨by linarith,by linarith⟩)
    hδ (fun w => hL.trans_le (he₀ w (Finset.mem_univ _))) hf he
    (fun i => by
      rcases hE i with ha|hb
      · simp only [L,ha,site,X,Y,le_refl]
      · simp only [L,hb,site,X,Y,norm_sub_rev (point (θ (atRank z₀ (f i).val).val))
            (point (θ (atRank z₀ (k+1+i.val)).val)),le_refl])
  refine ⟨z,hz,fun t => ?_⟩
  rw [card_perm_filter q (fun i => t ≤ ‖z-site θ i‖)]
  have eqc := thresholdCountsEqual θ N (tourEdges q) (tourEdges r) mon
    (by rw [period]; linarith) (by rw [period,point_period])
    (fun i => ⟨(bnd q i).1.le,(bnd q i).2.le⟩)
    (fun i => ⟨(bnd r i).1.le,(bnd r i).2.le⟩) dom opt t
  exact (hzstar t).trans_eq eqc.symm

end LongestCircleTour

/-! ## CanonicalTour -/
namespace LongestCircleTour
open Finset

/-- Forward displacement from the first rank of a cyclic interval. -/
def arcRank (N a i : ℕ) : ℕ := if a ≤ i then i-a else N+i-a

/-- A cyclic interval contains precisely the ranks at forward displacement < r. -/
def arc {N : ℕ} (a : Fin N) (r : ℕ) (i : Fin N) : Prop :=
  arcRank N a.val i.val < r
instance {N : ℕ} (a : Fin N) (r : ℕ) (i : Fin N) : Decidable (arc a r i) := by
  unfold arc; infer_instance

theorem rotate_val {N : ℕ} (a i : Fin N) :
    (finCycle a i).val = if i.val+a.val<N then i.val+a.val else i.val+a.val-N := by
  haveI := a.neZero
  change (i+a).val = _
  rw [Fin.val_add]
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega : N ≤ i.val+a.val)]
    exact Nat.mod_eq_of_lt (by omega)

theorem arcRank_rotate {N : ℕ} (a i : Fin N) :
    arcRank N a.val (finCycle a i).val = i.val := by
  rw [rotate_val]
  unfold arcRank
  split <;> split <;> omega

theorem arcRank_symm {N : ℕ} (a i : Fin N) :
    arcRank N a.val i.val = ((finCycle a).symm i).val := by
  nth_rw 1 [← (finCycle a).apply_symm_apply i]
  exact arcRank_rotate a _

theorem arc_compl {N : ℕ} (a : Fin N) (r : ℕ) (hr : r<N) (i : Fin N) :
    ¬ arc a r i ↔ arc (finCycle a ⟨r,hr⟩) (N-r) i := by
  have ha := a.isLt
  have hi := i.isLt
  unfold arc
  rw [rotate_val]
  simp only [Fin.val_mk]
  unfold arcRank
  split <;> split <;> split <;> omega

/-- Rotation preserves symmetric bounds on both directions' rank separations. -/
theorem rotate_span {N l : ℕ} (a i j : Fin N)
    (h : l ≤ max i.val j.val-min i.val j.val)
    (h' : max i.val j.val-min i.val j.val ≤ N-l) :
    l ≤ max (finCycle a i).val (finCycle a j).val -
        min (finCycle a i).val (finCycle a j).val ∧
      max (finCycle a i).val (finCycle a j).val -
        min (finCycle a i).val (finCycle a j).val ≤ N-l := by
  rw [rotate_val, rotate_val]
  split <;> split <;> omega

theorem arc_span {N l : ℕ} (a i j : Fin N)
    (h : l ≤ max i.val j.val - min i.val j.val)
    (h' : max i.val j.val - min i.val j.val ≤ N-l) :
    l ≤ max (arcRank N a.val i.val) (arcRank N a.val j.val) -
      min (arcRank N a.val i.val) (arcRank N a.val j.val) := by
  have hi := i.isLt
  have hj := j.isLt
  have ha := a.isLt
  unfold arcRank
  split <;> split <;> omega

private def χ {α : Type*} (P : α → Prop) [DecidablePred P] (i : α) : ℕ :=
  if P i then 1 else 0

def cutCount {N : ℕ} (p : Equiv.Perm (Fin N)) (P : Fin N → Prop) [DecidablePred P] : ℕ :=
  ∑ i, if ((P i ∧ ¬P (p i)) ∨ (¬P i ∧ P (p i))) then 1 else 0

def internalCount {N : ℕ} (p : Equiv.Perm (Fin N)) (P : Fin N → Prop) [DecidablePred P] : ℕ :=
  ∑ i, if P i ∧ P (p i) then 1 else 0

theorem cutCount_compl {N : ℕ} (p : Equiv.Perm (Fin N)) (P : Fin N → Prop) [DecidablePred P] :
    cutCount p (fun i => ¬ P i) = cutCount p P := by
  unfold cutCount
  apply sum_congr rfl
  intro i _
  by_cases h : P i <;> by_cases h' : P (p i) <;> simp [h,h']

theorem cutCount_congr {N : ℕ} (p : Equiv.Perm (Fin N)) (P Q : Fin N → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ i, P i ↔ Q i) :
    cutCount p P = cutCount p Q := by
  unfold cutCount
  simp only [h]

theorem cutCount_add_internal {N : ℕ} (p : Equiv.Perm (Fin N)) (P : Fin N → Prop)
    [DecidablePred P] :
    cutCount p P + 2 * internalCount p P = 2 * ∑ i, χ P i := by
  unfold cutCount internalCount
  rw [mul_sum, ← sum_add_distrib]
  have H : (∑ i, χ P (p i)) = ∑ i, χ P i := Equiv.sum_comp p _
  calc
    _ = ∑ i, (χ P i + χ P (p i)) := by
      apply sum_congr rfl
      intro i _
      by_cases h : P i <;> by_cases h' : P (p i) <;> simp [χ,h,h']
    _ = _ := by rw [sum_add_distrib, H, two_mul]

theorem sum_χ_arc {N : ℕ} (a : Fin N) (r : ℕ) (hr : r<N) :
    (∑ i, χ (arc a r) i) = r := by
  rw [← Equiv.sum_comp (finCycle a) (χ (arc a r))]
  simp only [χ, arc, arcRank_rotate]
  have he : (∑ i : Fin N, if i.val < r then 1 else 0 : ℕ) =
      (Iio (⟨r,hr⟩ : Fin N)).card := by
    have E : (univ.filter (fun i : Fin N => i.val < r)) = Iio (⟨r,hr⟩ : Fin N) := by
      ext i
      simp [Fin.lt_def]
    simpa [E] using (sum_boole (R := ℕ) (fun i : Fin N => i.val < r) (univ : Finset (Fin N)))
  rw [he]
  exact Fin.card_Iio _

theorem cut_arc_add_internal {N : ℕ} (p : Equiv.Perm (Fin N)) (a : Fin N) (r : ℕ)
    (hr : r<N) :
    cutCount p (arc a r) + 2 * internalCount p (arc a r) = 2*r := by
  rw [cutCount_add_internal, sum_χ_arc _ _ hr]

theorem no_internal_of_span {N l r : ℕ} (p : Equiv.Perm (Fin N)) (a : Fin N) (hr : r≤l)
    (span : ∀ i, l ≤ max i.val (p i).val-min i.val (p i).val ∧
      max i.val (p i).val-min i.val (p i).val ≤ N-l) :
    internalCount p (arc a r) = 0 := by
  unfold internalCount
  apply sum_eq_zero
  intro i _
  have h := arc_span a i (p i) (span i).1 (span i).2
  by_cases hi : arc a r i <;> by_cases hj : arc a r (p i) <;>
    simp only [hi,hj,and_true,and_false,false_and,if_false,if_true]
  unfold arc at hi hj
  omega


/-- Conjugation of the standard successor permutation by an order of visiting. -/
def visitNext {N : ℕ} (o : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N) :=
  o.symm.trans ((finRotate N).trans o)

theorem visitNext_apply {N : ℕ} (o : Equiv.Perm (Fin N)) (i : Fin N) :
    visitNext o (o i) = o (finRotate N i) := by simp [visitNext]

theorem succ_val {N : ℕ} (i : Fin N) :
    (finRotate N i).val = if i.val+1 < N then i.val+1 else 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by have := i.isLt; omega⟩
  have hi := i.isLt
  rw [coe_finRotate]
  by_cases h : i = Fin.last n
  · subst i; simp
  · have hm : i.val ≠ n := fun e => h (Fin.ext e)
    simp [h, show i.val+1 < n+1 by omega]

theorem visitNext_noTwo {N : ℕ} (o : Equiv.Perm (Fin N)) (hN : 2<N) (i : Fin N) :
    visitNext o (visitNext o i) ≠ i := by
  obtain ⟨t,rfl⟩ := o.surjective i
  rw [visitNext_apply, visitNext_apply]
  intro h
  have he := congrArg Fin.val (o.injective h)
  have hi := t.isLt
  rw [succ_val, succ_val] at he
  split at he <;> split at he <;> omega

/-- Two fully crossed cuts of a Hamiltonian tour are identical or complements. -/
theorem fullCut_unique {N : ℕ} (o : Equiv.Perm (Fin N)) (P Q : Fin N → Prop)
    (hP : ∀ i, P (visitNext o i) ↔ ¬ P i)
    (hQ : ∀ i, Q (visitNext o i) ↔ ¬ Q i) :
    (∀ i, P i ↔ Q i) ∨ ∀ i, P i ↔ ¬ Q i := by
  by_cases hN : N=0
  · subst N; exact Or.inl (fun i => i.elim0)
  have hNp : 0<N := Nat.pos_of_ne_zero hN
  let B : Fin N → Prop := fun t => (P (o t) ↔ Q (o t))
  have bt (i : Fin N) : B (finRotate N i) ↔ B i := by
    have pp := hP (o i)
    have qq := hQ (o i)
    rw [visitNext_apply] at pp qq
    unfold B
    tauto
  have hb (t : ℕ) : ∀ (ht : t<N), B ⟨t,ht⟩ ↔ B ⟨0,hNp⟩ := by
    induction t with
    | zero => intro h; rfl
    | succ t ih =>
      intro ht
      let i : Fin N := ⟨t,by omega⟩
      have e : finRotate N i = ⟨t+1,ht⟩ := by
        apply Fin.ext
        rw [succ_val]
        simp [i,ht]
      exact (e ▸ bt i).trans (ih _)
  classical
  by_cases hh : B ⟨0,hNp⟩
  · left
    intro i
    obtain ⟨t,rfl⟩ := o.surjective i
    exact (hb t.val t.isLt).mpr hh
  · right
    intro i
    obtain ⟨t,rfl⟩ := o.surjective i
    have hh' : ¬ B t := fun h => hh ((hb t.val t.isLt).mp h)
    unfold B at hh'
    tauto

theorem fullCut_iff {N : ℕ} (p : Equiv.Perm (Fin N)) (P : Fin N → Prop)
    [DecidablePred P] : cutCount p P=N ↔ ∀ i, P (p i) ↔ ¬ P i := by
  have E : (∑ i : Fin N, (1:ℕ)) = N := by simp
  unfold cutCount
  constructor
  · intro h
    have hw := sum_eq_sum_iff_of_le (s := (univ : Finset (Fin N)))
        (f := fun i => if P i ∧ ¬P (p i) ∨ ¬P i ∧ P (p i) then (1:ℕ) else 0)
        (g := fun _ => (1:ℕ)) (fun i _ => by split <;> omega)
    intro i
    have he := hw.mp (h.trans E.symm) i (mem_univ _)
    by_cases h₁ : P i <;> by_cases h₂ : P (p i) <;> simp_all
  · intro h
    apply Eq.trans _ E
    apply sum_congr rfl
    intro i _
    have hi := h i
    by_cases h₁ : P i <;> by_cases h₂ : P (p i) <;> simp_all

/-- The reflected traversal alternates halves while visiting every rank exactly once. -/
def ladderStep {k : ℕ} (t : Fin (2*k)) : Fin (2*k) :=
  ⟨(if t.val < k then t.val else 2*k-1-t.val) +
    (if t.val % 2 = 0 then 0 else k), by
      have ht := t.isLt
      split <;> split <;> omega⟩

theorem ladderStep_inj {k : ℕ} : Function.Injective (@ladderStep k) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  have he := congrArg Fin.val h
  simp only [ladderStep, Fin.val_mk] at he
  split at he <;> split at he <;> split at he <;> split at he <;> omega

noncomputable def ladderOrder {k : ℕ} (a : Fin (2*k)) : Equiv.Perm (Fin (2*k)) :=
  (Equiv.ofBijective ladderStep (Finite.injective_iff_bijective.mp ladderStep_inj)).trans (finCycle a)

private theorem ladderStep_edge {k : ℕ} (hK : 1<k) (t : Fin (2*k)) :
    (ladderStep t).val < k ↔ ¬ (ladderStep (finRotate _ t)).val < k := by
  have ht := t.isLt
  simp only [ladderStep, Fin.val_mk, succ_val]
  split <;> split <;> split <;> split <;> split <;> omega

private theorem ladderStep_span {k : ℕ} (hK : 1<k) (t : Fin (2*k)) :
    k-1 ≤ max (ladderStep t).val (ladderStep (finRotate _ t)).val -
        min (ladderStep t).val (ladderStep (finRotate _ t)).val ∧
      max (ladderStep t).val (ladderStep (finRotate _ t)).val -
        min (ladderStep t).val (ladderStep (finRotate _ t)).val ≤ 2*k-(k-1) := by
  have ht := t.isLt
  simp only [ladderStep, Fin.val_mk, succ_val]
  split <;> split <;> split <;> split <;> split <;> omega

theorem ladder_span {k : ℕ} (hK : 1<k) (a i : Fin (2*k)) :
    k-1 ≤ max i.val (visitNext (ladderOrder a) i).val -
      min i.val (visitNext (ladderOrder a) i).val ∧
    max i.val (visitNext (ladderOrder a) i).val -
      min i.val (visitNext (ladderOrder a) i).val ≤ 2*k-(k-1) := by
  obtain ⟨t,rfl⟩ := (ladderOrder a).surjective i
  rw [visitNext_apply]
  exact rotate_span a _ _ (ladderStep_span hK t).1 (ladderStep_span hK t).2

theorem ladder_full {k : ℕ} (hK : 1<k) (a : Fin (2*k)) :
    cutCount (visitNext (ladderOrder a)) (arc a k) = 2*k := by
  apply (fullCut_iff _ _).mpr
  intro i
  obtain ⟨t,rfl⟩ := (ladderOrder a).surjective i
  rw [visitNext_apply]
  change arc a k (finCycle a (ladderStep (finRotate _ t))) ↔
      ¬arc a k (finCycle a (ladderStep t))
  simp only [arc,arcRank_rotate]
  have h := ladderStep_edge hK t
  tauto


private theorem internalAtMostOne {N : ℕ} (p : Equiv.Perm (Fin N)) (P : Fin N → Prop)
    [DecidablePred P] (uniq : ∀ i j, (P i ∧ P (p i)) → (P j ∧ P (p j)) → i=j) :
    internalCount p P ≤ 1 := by
  classical
  unfold internalCount
  by_cases h : ∃ i, P i ∧ P (p i)
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single i]
    · simp [hi]
    · intro j _ hn
      exact if_neg (fun hj => hn (uniq j i hj hi))
    · simp
  · rw [sum_eq_zero]
    · omega
    · exact fun i _ => if_neg (fun hi => h ⟨i,hi⟩)

theorem ladder_internal {k : ℕ} (hK : 1<k) (a b : Fin (2*k)) :
    internalCount (visitNext (ladderOrder a)) (arc b k) ≤ 1 := by
  let p := visitNext (ladderOrder a)
  apply internalAtMostOne
  intro i j hi hj
  let r (u : Fin (2*k)) := arcRank (2*k) b.val u.val
  have L (u : Fin (2*k)) :
      k-1 ≤ max (r u) (r (p u)) - min (r u) (r (p u)) :=
    arc_span b u (p u) (ladder_span hK a u).1 (ladder_span hK a u).2
  have ep (u : Fin (2*k)) (h : arc b k u ∧ arc b k (p u)) :
      (r u=0 ∧ r (p u)=k-1) ∨ (r u=k-1 ∧ r (p u)=0) := by
    have h₁ : r u < k := h.1
    have h₂ : r (p u) < k := h.2
    have h₃ := L u
    omega
  have iq : Function.Injective r := by
    intro u v he
    have E : ((finCycle b).symm u).val = ((finCycle b).symm v).val := by
      simpa only [r, arcRank_symm] using he
    exact (finCycle b).symm.injective (Fin.ext E)
  have hn := visitNext_noTwo (ladderOrder a) (by omega)
  rcases ep i hi with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rcases ep j hj with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · exact iq (by omega)
  · have he₁ : p i=j := iq (by omega)
    have he₂ : p j=i := iq (by omega)
    exact (hn i (by change p (p i)=i; rw [he₁,he₂])).elim
  · have he₁ : p i=j := iq (by omega)
    have he₂ : p j=i := iq (by omega)
    exact (hn i (by change p (p i)=i; rw [he₁,he₂])).elim
  · exact iq (by omega)

theorem evenCutDom {k : ℕ} (hK : 1<k) (o : Equiv.Perm (Fin (2*k))) :
    ∃ a : Fin (2*k), ∀ (b : Fin (2*k)) (r : ℕ), r≤k →
      cutCount (visitNext o) (arc b r) ≤ cutCount (visitNext (ladderOrder a)) (arc b r) := by
  classical
  let H := visitNext o
  have claim (a : Fin (2*k))
      (chosen : ∀ b, cutCount H (arc b k)=2*k →
        cutCount (visitNext (ladderOrder a)) (arc b k)=2*k) :
      ∀ (b : Fin (2*k)) (r : ℕ), r≤k →
      cutCount H (arc b r) ≤ cutCount (visitNext (ladderOrder a)) (arc b r) := by
    intro b r hr
    let C := visitNext (ladderOrder a)
    change cutCount H (arc b r) ≤ cutCount C (arc b r)
    have hHr := cut_arc_add_internal H b r (by omega)
    have hCr := cut_arc_add_internal C b r (by omega)
    by_cases hk : r=k
    · subst r
      by_cases hfull : cutCount H (arc b k)=2*k
      · rw [hfull, chosen b hfull]
      · have hinternal := ladder_internal hK a b
        change internalCount C (arc b k) ≤ 1 at hinternal
        omega
    · have hz := no_internal_of_span C b (by omega : r≤k-1) (ladder_span hK a)
      omega
  by_cases h : ∃ a, cutCount H (arc a k)=2*k
  · obtain ⟨a,ha⟩ := h
    refine ⟨a,claim a (fun b hb => ?_)⟩
    rcases fullCut_unique o (arc b k) (arc a k) ((fullCut_iff _ _).mp hb) ((fullCut_iff _ _).mp ha) with eq|opp
    · rw [cutCount_congr _ _ _ eq]; exact ladder_full hK a
    · rw [cutCount_congr _ _ _ opp, cutCount_compl]; exact ladder_full hK a
  · exact ⟨⟨0,by omega⟩,claim _ (fun b hb => (h ⟨b,hb⟩).elim)⟩

def oddStep {k : ℕ} (t : Fin (2*k+1)) : Fin (2*k+1) :=
  ⟨if t.val % 2 = 0 then (if t.val=0 then 0 else 2*k+1-t.val/2) else k-t.val/2, by
      have ht := t.isLt
      split <;> (try split) <;> omega⟩

theorem oddStep_inj {k : ℕ} : Function.Injective (@oddStep k) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  have he := congrArg Fin.val h
  simp only [oddStep, Fin.val_mk] at he
  split at he <;> split at he <;> (try split at he) <;> (try split at he) <;> omega

noncomputable def oddOrder (k : ℕ) : Equiv.Perm (Fin (2*k+1)) :=
  Equiv.ofBijective oddStep (Finite.injective_iff_bijective.mp oddStep_inj)

theorem odd_next {k : ℕ} (hk : 0<k) (t : Fin (2*k+1)) :
    oddStep (finRotate _ t) = finCycle ⟨k,by omega⟩ (oddStep t) := by
  have ht := t.isLt
  apply Fin.ext
  rw [rotate_val]
  simp only [oddStep, Fin.val_mk, succ_val]
  split <;> split <;> (try split) <;> (try split) <;>
    (try split) <;> (try split) <;> omega

theorem odd_span {k : ℕ} (hk : 0<k) (i : Fin (2*k+1)) :
    k ≤ max i.val (visitNext (oddOrder k) i).val -
      min i.val (visitNext (oddOrder k) i).val ∧
    max i.val (visitNext (oddOrder k) i).val -
      min i.val (visitNext (oddOrder k) i).val ≤ 2*k+1-k := by
  obtain ⟨t,rfl⟩ := (oddOrder k).surjective i
  rw [visitNext_apply]
  change _ ≤ max (oddStep t).val (oddStep (finRotate _ t)).val -
    min (oddStep t).val (oddStep (finRotate _ t)).val ∧
      max (oddStep t).val (oddStep (finRotate _ t)).val -
      min (oddStep t).val (oddStep (finRotate _ t)).val ≤ 2*k+1-k
  rw [odd_next hk t, rotate_val]
  simp only [Fin.val_mk]
  have ht := (oddStep t).isLt
  split <;> omega

theorem oddCutDom {k : ℕ} (hk : 0<k) (H : Equiv.Perm (Fin (2*k+1)))
    (b : Fin (2*k+1)) (r : ℕ) (hr : r≤k) :
    cutCount H (arc b r) ≤ cutCount (visitNext (oddOrder k)) (arc b r) := by
  have hh := cut_arc_add_internal H b r (by omega)
  have hc := cut_arc_add_internal (visitNext (oddOrder k)) b r (by omega)
  rw [no_internal_of_span _ b hr (odd_span hk), mul_zero, add_zero] at hc
  omega

def canonPermEdges {N : ℕ} (p : Equiv.Perm (Fin N)) : Edges N :=
  fun i => (i.val,(p i).val)

theorem profile_cut {N : ℕ} (p : Equiv.Perm (Fin N)) (i j : ℕ) :
    profile (canonPermEdges p) i j =
      (cutCount p (fun u => min i j < u.val ∧ u.val ≤ max i j) : ℝ) := by
  unfold profile cutCount
  push_cast
  simp only [canonPermEdges,gapSeparates_as_cut]

theorem arc_interval {N : ℕ} (l u : ℕ) (hl : l≤u) (hu : u<N) (x : Fin N) :
    arc (finRotate N ⟨l,by omega⟩) (u-l) x ↔ (l<x.val ∧ x.val≤u) := by
  have hx := x.isLt
  unfold arc
  rw [succ_val]
  simp only [Fin.val_mk]
  unfold arcRank
  split <;> split <;> omega

theorem profileDom_of_arcDom {N k : ℕ} (hN : N=2*k ∨ N=2*k+1) (hp : 0<N)
    (H C : Equiv.Perm (Fin N))
    (dom : ∀ (b : Fin N) (r : ℕ), r≤k → cutCount H (arc b r) ≤ cutCount C (arc b r)) :
    ∀ i j, i<N → j<N → profile (canonPermEdges H) i j ≤ profile (canonPermEdges C) i j := by
  intro i j hi hj
  rw [profile_cut,profile_cut]
  norm_cast
  let l := min i j
  let u := max i j
  have hl : l≤u := by omega
  have hu : u<N := by omega
  have hr : u-l<N := by omega
  let b : Fin N := finRotate N ⟨l,by omega⟩
  have E (x : Fin N) : arc b (u-l) x ↔ (l<x.val ∧ x.val≤u) := arc_interval l u hl hu x
  rw [← cutCount_congr H _ _ E, ← cutCount_congr C _ _ E]
  by_cases hs : u-l≤k
  · exact dom b _ hs
  · rw [← cutCount_compl H (arc b (u-l)), ← cutCount_compl C (arc b (u-l)),
        cutCount_congr H _ _ (arc_compl b (u-l) hr), cutCount_congr C _ _ (arc_compl b (u-l) hr)]
    exact dom _ _ (by omega)

theorem evenProfileDom {k : ℕ} (hk : 1<k) (o : Equiv.Perm (Fin (2*k))) :
    ∃ a : Fin (2*k), ∀ i j, i<2*k → j<2*k →
      profile (canonPermEdges (visitNext o)) i j ≤ profile (canonPermEdges (visitNext (ladderOrder a))) i j := by
  obtain ⟨a,h⟩ := evenCutDom hk o
  exact ⟨a,profileDom_of_arcDom (Or.inl rfl) (by omega) _ _ h⟩

theorem oddProfileDom {k : ℕ} (hk : 0<k) (H : Equiv.Perm (Fin (2*k+1))) :
    ∀ i j, i<2*k+1 → j<2*k+1 →
      profile (canonPermEdges H) i j ≤ profile (canonPermEdges (visitNext (oddOrder k))) i j :=
  profileDom_of_arcDom (Or.inr rfl) (by omega) _ _ (oddCutDom hk H)

end LongestCircleTour

/-! ## LadderSelection -/
namespace LongestCircleTour
/-- Relative to any split into two consecutive halves, every row of a
canonical circular ladder either has its opposite-index edge or has its
two adjacent-index edges wherever those indices exist; some row has the
opposite-index edge. These are enough to select a monotone neighbor. -/
theorem ladderSelection {k : ℕ} (R : Fin (k+1) → Fin (k+1) → Prop)
    (pivot : ∃ s, R s s)
    (up : ∀ i j, j.val = i.val + 1 → ¬ R i i → R i j)
    (down : ∀ i j, i.val = j.val + 1 → ¬ R i i → R i j) :
    ∃ f : Fin (k+1) → Fin (k+1), Monotone f ∧ ∀ i, R i (f i) := by
  classical
  obtain ⟨s, hs⟩ := pivot
  let g (i : Fin (k+1)) : ℕ := if R i i then i.val else
    if i.val < s.val then i.val+1 else i.val-1
  have hbd (i : Fin (k+1)) : g i < k+1 := by
    have hi := i.isLt
    have hst := s.isLt
    dsimp only [g]; split <;> try omega
    split <;> omega
  let f (i : Fin (k+1)) : Fin (k+1) := ⟨g i,hbd i⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    have hi : i.val<j.val := hij
    change g i ≤ g j
    by_cases hist : i.val = s.val
    · have hh : i = s := Fin.ext hist
      subst i
      simp only [g, hs, if_true]
      split <;> (try split) <;> omega
    by_cases hjst : j.val = s.val
    · have hh : j = s := Fin.ext hjst
      subst j
      simp only [g, hs, if_true]
      split <;> omega
    dsimp only [g]
    split <;> split <;> (try split) <;> (try split) <;> omega
  · intro i
    by_cases h : R i i
    · have he : f i = i := Fin.ext (by simp [f,g,h])
      simpa [he] using h
    by_cases hlt : i.val < s.val
    · apply up i (f i) _ h
      simp only [f,g,if_neg h,if_pos hlt]
    · apply down i (f i) _ h
      have hne : i.val ≠ s.val := fun e => h (by simpa [Fin.ext e] using hs)
      have hg : (f i).val = i.val-1 := by simp only [f,g,if_neg h,if_neg hlt]
      omega

end LongestCircleTour

/-! ## CanonicalAdjacency -/
namespace LongestCircleTour

/-- The two halves starting at b. -/
def splitX {k : ℕ} (b : Fin (2*k)) (i : Fin k) : Fin (2*k) :=
  finCycle b ⟨i.val,by have := i.isLt; omega⟩
def splitY {k : ℕ} (b : Fin (2*k)) (i : Fin k) : Fin (2*k) :=
  finCycle b ⟨k+i.val,by have := i.isLt; omega⟩

theorem splitX_inj {k : ℕ} (b : Fin (2*k)) : Function.Injective (splitX b) := by
  intro i j h
  have he : i.val=j.val := congrArg (fun x : Fin (2*k) => x.val) ((finCycle b).injective h)
  exact Fin.ext he

theorem splitY_inj {k : ℕ} (b : Fin (2*k)) : Function.Injective (splitY b) := by
  intro i j h
  have e : k+i.val=k+j.val := congrArg Fin.val ((finCycle b).injective h)
  exact Fin.ext (by omega)

theorem split_disjoint {k : ℕ} (b : Fin (2*k)) (i j : Fin k) : splitX b i ≠ splitY b j := by
  intro h
  have h' : i.val=k+j.val := congrArg Fin.val ((finCycle b).injective h)
  have := i.isLt
  omega

theorem split_cover {k : ℕ} (b u : Fin (2*k)) :
    (∃ i, splitX b i=u) ∨ ∃ i, splitY b i=u := by
  obtain ⟨t,rfl⟩ := (finCycle b).surjective u
  have ht := t.isLt
  by_cases hi : t.val<k
  · exact Or.inl ⟨⟨t.val,hi⟩,by rfl⟩
  · right
    refine ⟨⟨t.val-k,by omega⟩,(finCycle b).congr_arg ?_⟩
    apply Fin.ext
    change k+(t.val-k)=t.val
    omega

private def level (k u : ℕ) : ℕ := if u<k then u else u-k
private def tri (k t : ℕ) : ℕ := if t<k then t else 2*k-1-t

private theorem level_step {k : ℕ} (t : Fin (2*k)) :
    level k (ladderStep t).val = tri k t.val := by
  have ht := t.isLt
  simp only [level,tri,ladderStep,Fin.val_mk]
  split <;> split <;> split <;> omega

private theorem side_step {k : ℕ} (t : Fin (2*k)) :
    (ladderStep t).val<k ↔ t.val % 2=0 := by
  have ht := t.isLt
  simp only [ladderStep,Fin.val_mk]
  split <;> split <;> omega

private theorem vertex_by_level {k : ℕ} (u v : Fin (2*k))
    (lev : level k u.val=level k v.val) (side : u.val<k ↔ v.val<k) :
    u=v := by
  have hu := u.isLt
  have hv := v.isLt
  apply Fin.ext
  unfold level at lev
  split at lev <;> split at lev <;> omega

private def stepEdge {k : ℕ} (u v : Fin (2*k)) : Prop :=
  ∃ t : Fin (2*k), (ladderStep t=u ∧ ladderStep (finRotate _ t)=v) ∨
                    (ladderStep t=v ∧ ladderStep (finRotate _ t)=u)

private theorem stepEdge_symm {k : ℕ} {u v : Fin (2*k)} : stepEdge u v ↔ stepEdge v u := by
  unfold stepEdge
  simp only [or_comm]

private theorem stepEdge_of_inc {k : ℕ} (hk : 1<k) (u v : Fin (2*k))
    (sides : u.val<k ↔ ¬v.val<k) (inc : level k v.val=level k u.val+1) :
    stepEdge u v := by
  let l := level k u.val
  have lu : l < k := by
    have hu := u.isLt
    unfold l level
    split <;> omega
  have lv : level k v.val < k := by
    have hv := v.isLt
    unfold level
    split <;> omega
  have hl : l+1 < k := inc ▸ lv
  classical
  by_cases h : u.val<k ↔ l%2=0
  · let t : Fin (2*k) := ⟨l,by omega⟩
    have e : (finRotate _ t).val=l+1 := by
      rw [succ_val]
      change (if l+1<2*k then l+1 else 0)=l+1
      rw [if_pos (by omega)]
    refine ⟨t,Or.inl ⟨?_,?_⟩⟩
    · apply vertex_by_level
      · simp [level_step,tri,t,lu,l]
      · exact (side_step t).trans h.symm
    · apply vertex_by_level
      · simp only [level_step,tri,e,if_pos hl]
        exact inc.symm
      · rw [side_step,e]
        omega
  · let t : Fin (2*k) := ⟨2*k-2-l,by omega⟩
    have e : (finRotate _ t).val=2*k-1-l := by
      rw [succ_val]
      simp only [t,Fin.val_mk]
      rw [if_pos (by omega)]
      omega
    refine ⟨t,Or.inr ⟨?_,?_⟩⟩
    · apply vertex_by_level
      · rw [level_step]
        change tri k (2*k-2-l) = level k v.val
        unfold tri
        rw [if_neg (by omega)]
        omega
      · rw [side_step]; change (2*k-2-l)%2=0 ↔ v.val<k; omega
    · apply vertex_by_level
      · rw [level_step,e]
        unfold tri
        rw [if_neg (by omega)]
        omega
      · rw [side_step,e]; omega

private theorem stepEdge_of_end {k : ℕ} (hk : 1<k) (u v : Fin (2*k))
    (sides : u.val<k ↔ ¬v.val<k) (same : level k u.val=level k v.val)
    (atEnd : level k u.val=0 ∨ level k u.val=k-1) : stepEdge u v := by
  obtain ⟨t,ht₁,ht₂⟩ : ∃ t : Fin (2*k),
      level k (ladderStep t).val=level k u.val ∧
      level k (ladderStep (finRotate _ t)).val=level k u.val := by
    rcases atEnd with h0|hend
    · refine ⟨⟨2*k-1,by omega⟩, ?_, ?_⟩
      · rw [level_step,h0]; simp only [Fin.val_mk]; unfold tri; split <;> omega
      · rw [level_step,succ_val,h0]; simp only [Fin.val_mk]; unfold tri; split <;> split <;> omega
    · refine ⟨⟨k-1,by omega⟩, ?_, ?_⟩
      · rw [level_step,hend]; simp only [Fin.val_mk]; unfold tri; split <;> omega
      · rw [level_step,succ_val,hend]; simp only [Fin.val_mk]; unfold tri; split <;> split <;> omega
  have alternate : (ladderStep t).val<k ↔ ¬(ladderStep (finRotate _ t)).val<k := by
    rw [side_step,side_step,succ_val]
    have ht := t.isLt
    split <;> omega
  by_cases h : (ladderStep t).val<k ↔ u.val<k
  · exact ⟨t,Or.inl ⟨vertex_by_level _ _ ht₁ h,
      vertex_by_level _ _ (ht₂.trans same) (by tauto)⟩⟩
  · exact ⟨t,Or.inr ⟨vertex_by_level _ _ (ht₁.trans same) (by tauto),
      vertex_by_level _ _ ht₂ (by tauto)⟩⟩

private theorem ladder_connect {k : ℕ} (a u v : Fin (2*k)) (h : stepEdge u v) :
    visitNext (ladderOrder a) (finCycle a u) = finCycle a v ∨
      visitNext (ladderOrder a) (finCycle a v) = finCycle a u := by
  obtain ⟨t,ht⟩ := h
  rcases ht with ⟨hu,hv⟩|⟨hu,hv⟩
  · have eu : (ladderOrder a) t = finCycle a u := congrArg (finCycle a) hu
    have ev : (ladderOrder a) (finRotate _ t) = finCycle a v := congrArg (finCycle a) hv
    exact Or.inl (by rw [← eu,visitNext_apply,ev])
  · have eu : (ladderOrder a) t = finCycle a v := congrArg (finCycle a) hu
    have ev : (ladderOrder a) (finRotate _ t) = finCycle a u := congrArg (finCycle a) hv
    exact Or.inr (by rw [← eu,visitNext_apply,ev])

private theorem relative_translate {N : ℕ} (a b x : Fin N) :
    finCycle a (finCycle ((finCycle a).symm b) x) = finCycle b x := by
  haveI := a.neZero
  have h : (finCycle a).symm b + a = b := (finCycle a).apply_symm_apply b
  change (x+(finCycle a).symm b)+a=x+b
  rw [add_assoc,h]

private theorem split_pair {k : ℕ} (c : Fin (2*k)) (i : Fin k) :
    ((splitX c i).val < k ↔ ¬(splitY c i).val < k) ∧
      level k (splitX c i).val = level k (splitY c i).val := by
  have hc := c.isLt
  have hi := i.isLt
  unfold splitX splitY
  rw [rotate_val,rotate_val]
  simp only [Fin.val_mk]
  unfold level
  split <;> split <;> split <;> split <;> omega

private theorem splitX_inc {k : ℕ} (c : Fin (2*k)) (i j : Fin k)
    (inc : j.val=i.val+1)
    (hend : level k (splitX c i).val ≠ k-1) :
    ((splitX c i).val < k ↔ (splitX c j).val < k) ∧
      level k (splitX c j).val = level k (splitX c i).val+1 := by
  have hc := c.isLt
  have hi := i.isLt
  have hj := j.isLt
  unfold splitX at *
  rw [rotate_val] at hend
  rw [rotate_val,rotate_val]
  simp only [Fin.val_mk] at *
  unfold level at *
  split at hend <;> split at hend <;> split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem splitX_dec {k : ℕ} (c : Fin (2*k)) (i j : Fin k)
    (dec : i.val=j.val+1)
    (hzero : level k (splitX c i).val ≠ 0) :
    ((splitX c i).val < k ↔ (splitX c j).val < k) ∧
      level k (splitX c i).val = level k (splitX c j).val+1 := by
  have hc := c.isLt
  have hi := i.isLt
  have hj := j.isLt
  unfold splitX at *
  rw [rotate_val] at hzero
  rw [rotate_val,rotate_val]
  simp only [Fin.val_mk] at *
  unfold level at *
  split at hzero <;> split at hzero <;> split <;> (try split) <;> (try split) <;> (try split) <;> omega

def ladderR {k : ℕ} (a b : Fin (2*k)) (i j : Fin k) : Prop :=
  visitNext (ladderOrder a) (splitX b j) = splitY b i ∨
    visitNext (ladderOrder a) (splitY b i) = splitX b j

private theorem ladder_relative {k : ℕ} (a b : Fin (2*k)) (i j : Fin k)
    (h : stepEdge (splitX ((finCycle a).symm b) j) (splitY ((finCycle a).symm b) i)) :
    ladderR a b i j := by
  have he := ladder_connect a _ _ h
  simpa only [ladderR,splitX,splitY,relative_translate] using he

theorem ladder_pivot_adj {k : ℕ} (hk : 1<k) (a b : Fin (2*k)) :
    (∃ s, ladderR a b s s) ∧
    (∀ i j : Fin k, j.val=i.val+1 → ¬ ladderR a b i i → ladderR a b i j) ∧
    (∀ i j : Fin k, i.val=j.val+1 → ¬ ladderR a b i i → ladderR a b i j) := by
  let c := (finCycle a).symm b
  have hdiag (i : Fin k) (h : level k (splitX c i).val=0 ∨ level k (splitX c i).val=k-1) :
      ladderR a b i i :=
    ladder_relative a b i i (stepEdge_of_end hk _ _ (split_pair c i).1 (split_pair c i).2 h)
  refine ⟨?_,?_,?_⟩
  · let z : Fin (2*k) := ⟨0, by omega⟩
    have hz : level k z.val=0 := by simp [level,z]
    rcases split_cover c z with ⟨i,hi⟩|⟨i,hi⟩
    · exact ⟨i,hdiag i (Or.inl (hi ▸ hz))⟩
    · have hi' := (split_pair c i).2
      rw [hi,hz] at hi'
      exact ⟨i,hdiag i (Or.inl hi')⟩
  · intro i j hinc hnot
    have hi : level k (splitX c i).val≠k-1 := fun h => hnot (hdiag i (Or.inr h))
    have he := splitX_inc c i j hinc hi
    have hs := (split_pair c i).1
    have hl := (split_pair c i).2
    apply ladder_relative
    apply stepEdge_symm.mpr
    apply stepEdge_of_inc hk
    · tauto
    · rw [he.2,hl]
  · intro i j hdec hnot
    have hi : level k (splitX c i).val≠0 := fun h => hnot (hdiag i (Or.inl h))
    have he := splitX_dec c i j hdec hi
    have hs := (split_pair c i).1
    have hl := (split_pair c i).2
    apply ladder_relative
    apply stepEdge_of_inc hk
    · tauto
    · rw [← hl,he.2]

noncomputable def ladderSlot {k : ℕ} (a b : Fin (2*k)) (i j : Fin k) : Fin (2*k) :=
  if visitNext (ladderOrder a) (splitX b j) = splitY b i then splitX b j else splitY b i

theorem ladderSlot_ends {k : ℕ} (a b : Fin (2*k)) (i j : Fin k) (h : ladderR a b i j) :
    ((ladderSlot a b i j) = splitX b j ∧
      visitNext (ladderOrder a) (ladderSlot a b i j) = splitY b i) ∨
    ((ladderSlot a b i j) = splitY b i ∧
      visitNext (ladderOrder a) (ladderSlot a b i j) = splitX b j) := by
  unfold ladderSlot
  split
  · exact Or.inl ⟨rfl,‹_›⟩
  · exact Or.inr ⟨rfl,h.resolve_left ‹_›⟩

theorem ladderSlot_owned {k : ℕ} (a b : Fin (2*k)) (i j i' j' : Fin k)
    (h : ladderR a b i j) (h' : ladderR a b i' j')
    (e : ladderSlot a b i j=ladderSlot a b i' j') : i=i' := by
  rcases ladderSlot_ends a b i j h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
  rcases ladderSlot_ends a b i' j' h' with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · exact splitY_inj b (h₂.symm.trans ((congrArg (visitNext (ladderOrder a)) e).trans h₄))
  · exact (split_disjoint b j i' (h₁.symm.trans (e.trans h₃))).elim
  · exact (split_disjoint b j' i (h₃.symm.trans (e.symm.trans h₁))).elim
  · exact splitY_inj b (h₁.symm.trans (e.trans h₃))

end LongestCircleTour

/-! ## CanonicalConnect -/
namespace LongestCircleTour

theorem profile_eq_canonicalEdges {m : ℕ} (q : Equiv.Perm (Fin (m+1))) (i j : ℕ) :
    profile (tourEdges q) i j = profile (canonPermEdges (visitNext q)) i j :=
  profile_tourSucc q i j

theorem oddCanonicalRankFinish {k : ℕ} (hk : 0<k) (θ : ℕ→ℝ)
    (mon : ∀ x y, x ≤ y → y ≤ 2*k+1 → θ x ≤ θ y)
    (period : θ (2*k+1)=θ 0+2*Real.pi)
    (q : Equiv.Perm (Fin (2*k+1)))
    (optimal : ∀ r : Equiv.Perm (Fin (2*k+1)), rankLength θ (tourEdges r) ≤ rankLength θ (tourEdges q)) :
    ∃ z : ℂ, ‖z‖=1 ∧ ∀ t : ℝ,
       (Finset.univ.filter (fun i : Fin (2*k+1) => t ≤ ‖z - site θ (q i)‖)).card ≤
       (Finset.univ.filter (fun i : Fin (2*k+1) => t ≤ ‖site θ (q i) - site θ (q (i+1))‖)).card := by
  apply oddRankFinish θ mon (by rw [period]; linarith) (by rw [period,point_period]) q optimal
  intro σ
  refine ⟨oddOrder k, fun i j hi hj => ?_⟩
  rw [profile_eq_canonicalEdges]
  exact oddProfileDom hk σ i j hi hj

private theorem splitX_atRank {k : ℕ} (s : Fin (2*k)) (j : Fin k) :
    splitX s j = atRank s j.val := by
  have := s.neZero
  apply Fin.ext
  simp only [splitX,atRank,finCycle_apply,Fin.val_add,Fin.val_mk, Nat.add_comm j.val s.val]

private theorem splitY_atRank {k : ℕ} (s : Fin (2*k)) (i : Fin k) :
    splitY s i = atRank s (k+i.val) := by
  have := s.neZero
  apply Fin.ext
  simp only [splitY,atRank,finCycle_apply,Fin.val_add,Fin.val_mk, Nat.add_comm (k+i.val) s.val]

theorem canonicalNeighbors {k : ℕ} (a s : Fin (2*(k+1))) (hk : 1<k+1) :
    ∃ f : Fin (k+1)→Fin (k+1), ∃ e : Fin (k+1)→Fin (2*(k+1)),
      Monotone f ∧ Function.Injective e ∧ ∀ i,
      (tourEdges (ladderOrder a) (e i) =
        ((atRank s (f i).val).val,(atRank s (k+1+i.val)).val)) ∨
      (tourEdges (ladderOrder a) (e i) =
        ((atRank s (k+1+i.val)).val,(atRank s (f i).val).val)) := by
  have hz := ladder_pivot_adj hk a s
  obtain ⟨f,hf,hE⟩ := ladderSelection (ladderR a s) hz.1 hz.2.1 hz.2.2
  let r := ladderOrder a
  let e (i : Fin (k+1)) := r.symm (ladderSlot a s i (f i))
  refine ⟨f,e,hf, (fun {i j} hj => ladderSlot_owned a s i (f i) j (f j) (hE i) (hE j)
    (r.symm.injective hj)), ?_⟩
  intro i
  have h := ladderSlot_ends a s i (f i) (hE i)
  have he : r (e i)=ladderSlot a s i (f i) := r.apply_symm_apply _
  have hs : visitNext r (r (e i)) = r (finRotate _ (e i)) := visitNext_apply _ _
  rw [he,finRotate_apply] at hs
  have e₀ : r (e i+1)=visitNext r (ladderSlot a s i (f i)) := hs.symm
  change ((r (e i)).val,(r (e i+1)).val) = _ ∨ ((r (e i)).val,(r (e i+1)).val) = _
  rw [he,e₀]
  rcases h with ⟨hu,hv⟩|⟨hu,hv⟩
  · left
    change visitNext r (ladderSlot a s i (f i)) = _ at hv
    rw [hv,hu,splitX_atRank,splitY_atRank]
  · right
    change visitNext r (ladderSlot a s i (f i)) = _ at hv
    rw [hv,hu,splitX_atRank,splitY_atRank]

theorem evenCanonicalRankFinish {k : ℕ} (hk : 1<k+1) (θ : ℕ→ℝ)
    (mon : ∀ x y, x ≤ y → y ≤ 2*(k+1) → θ x ≤ θ y)
    (period : θ (2*(k+1))=θ 0+2*Real.pi)
    (q : Equiv.Perm (Fin (2*(k+1))))
    (optimal : ∀ r : Equiv.Perm (Fin (2*(k+1))), rankLength θ (tourEdges r) ≤ rankLength θ (tourEdges q)) :
    ∃ z : ℂ, ‖z‖=1 ∧ ∀ t : ℝ,
       (Finset.univ.filter (fun i : Fin (2*(k+1)) => t ≤ ‖z - site θ (q i)‖)).card ≤
       (Finset.univ.filter (fun i : Fin (2*(k+1)) => t ≤ ‖site θ (q i) - site θ (q (i+1))‖)).card := by
  obtain ⟨a,hDom⟩ := evenProfileDom hk q
  let r := ladderOrder a
  apply evenRankFinish θ q r mon period (optimal r)
  · intro i j hi hj
    rw [profile_eq_canonicalEdges,profile_eq_canonicalEdges]
    exact hDom i j hi hj
  · intro e
    have hs := ladder_span hk a (r e)
    change _ ≤ max (r e).val (r (e+1)).val-min (r e).val (r (e+1)).val ∧
      _ ≤ _ - (max (r e).val (r (e+1)).val-min (r e).val (r (e+1)).val)
    have hn : visitNext r (r e) = r (e+1) := (visitNext_apply r e).trans (by rw [finRotate_apply])
    rw [hn] at hs
    omega
  · intro s
    exact canonicalNeighbors a s hk

end LongestCircleTour

/-! ## SourceFinish -/
namespace LongestCircleTour

abbrev starClaim {m : ℕ} (p : Fin (m+1) → ℂ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ t : ℝ,
    (Finset.univ.filter (fun i => t ≤ ‖z-p i‖)).card ≤
      (Finset.univ.filter (fun i => t ≤ ‖p i-p (i+1)‖)).card

noncomputable def inputTour {m : ℕ} (x : Fin (m+1) → ℂ) (π : Equiv.Perm (Fin (m+1))) : ℝ :=
  ∑ i, ‖x (π i)-x (π (i+1))‖

abbrev rankCriterion (m : ℕ) : Prop :=
  ∀ (θ : ℕ → ℝ), (∀ x y, x ≤ y → y ≤ m+1 → θ x ≤ θ y) →
    θ (m+1) = θ 0+2*Real.pi → ∀ q : Equiv.Perm (Fin (m+1)),
    (∀ r : Equiv.Perm (Fin (m+1)), rankLength θ (tourEdges r) ≤ rankLength θ (tourEdges q)) →
    starClaim (fun i => site θ (q i))

theorem small_sites {m : ℕ} (h : m<2) (p : Fin (m+1) → ℂ) (unit : ∀ i, ‖p i‖=1) :
    starClaim p := by
  refine ⟨p 0,unit _,fun t => Finset.card_le_card ?_⟩
  intro i hi
  have h₂ : i=0 ∨ i+1=0 := by
    rcases (by omega : m=0 ∨ m=1) with rfl|rfl
    · left; apply Fin.ext; have := i.isLt; simp at this; omega
    · fin_cases i <;> decide
  have hle : ‖p 0-p i‖ ≤ ‖p i-p (i+1)‖ := by
    rcases h₂ with rfl|hz
    · simp
    · rw [hz,norm_sub_rev (p i) (p 0)]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hi).2).trans hle⟩

theorem parityComplete
    (odd_case : ∀ k : ℕ, 0<k → rankCriterion (2*k))
    (even_case : ∀ k : ℕ, 0<k → rankCriterion (2*k+1)) : ∀ m, rankCriterion m := by
  intro m
  by_cases hm : m<2
  · intro θ _ _ q _
    exact small_sites hm _ (fun i => norm_point _)
  have he : (∃ k, m=2*k ∧ 0<k) ∨ (∃ k, m=2*k+1 ∧ 0<k) := by
    rcases Nat.mod_two_eq_zero_or_one m with h|h
    · exact Or.inl ⟨m/2,by omega,by omega⟩
    · exact Or.inr ⟨m/2,by omega,by omega⟩
  rcases he with ⟨k,rfl,hk⟩ | ⟨k,rfl,hk⟩
  · exact odd_case k hk
  · exact even_case k hk

/-- Transfer from sorted ranks, including arbitrary coincident inputs, to the
original labeled problem, with exactly its all-permutations maximality premise. -/
theorem sourceFinish {m : ℕ} (rankedProof : rankCriterion m) (p : Fin (m+1) → ℂ)
    (unit : ∀ i, ‖p i‖=1)
    (maxTour : ∀ π : Equiv.Perm (Fin (m+1)), inputTour p π ≤ inputTour p (Equiv.refl _)) :
    starClaim p := by
  let T := chartOfUnit p unit
  let q := T.order.symm
  have vl (i : Fin (m+1)) : p i = site T.θ (q i) := by
    simpa [q,site] using T.value (q i)
  have hc (r : Equiv.Perm (Fin (m+1))) :
      rankLength T.θ (tourEdges r)=inputTour p (r.trans T.order) := by
    simp only [rankLength,tourEdges,masked,inputTour,Equiv.trans_apply,T.value,id_eq]
  have hq : inputTour p (Equiv.refl _) = rankLength T.θ (tourEdges q) := by
    rw [hc]
    simp [q]
  have hs := rankedProof T.θ T.mono T.period q (fun r => (hc r).trans_le ((maxTour _).trans_eq hq))
  have fun_eq : (fun i => site T.θ (q i))=p := funext (fun i => (vl i).symm)
  rwa [fun_eq] at hs

end LongestCircleTour

/-! ## Result -/
namespace LongestCircleTour

/-- Sorted-star domination for an arbitrary longest closed labeled tour
on the complex unit circle. -/
theorem everyCircleTour (m : ℕ) (x : Fin (m+1) → ℂ) (hnorm : ∀ i, ‖x i‖=1)
    (hlong : ∀ π : Equiv.Perm (Fin (m+1)), inputTour x π ≤ inputTour x (Equiv.refl _)) :
    starClaim x := by
  apply sourceFinish _ x hnorm hlong
  apply parityComplete _ _ m
  · intro k hk θ mon period q opt
    exact oddCanonicalRankFinish hk θ mon period q opt
  · intro k hk θ mon period q opt
    exact evenCanonicalRankFinish (by omega : 1<k+1) θ mon period q opt

end LongestCircleTour

theorem OMA.solution : type_of% @OMA.S_mo_116970.main :=
  LongestCircleTour.everyCircleTour
