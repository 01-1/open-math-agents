import OMAStatements.S_oeis_a106369

/-!
Václav Kotěšovec's A106369 circular Carlitz asymptotic (6 September 2017).
Petros Hadjicostas, J. Integer Sequences 20 (2017), Article 17.8.5, proved
the rooted circular and cyclic rotation-quotient generating functions.
Knopfmacher and Prodinger, European J. Combinatorics 19 (1998), p. 580,
identified the dominant simple pole for ordinary linear Carlitz compositions.
The two remaining inputs below are exact enumerative identities for the
positive circular lists. The real root, dominant complex zero, derivative,
holomorphic removal of the pole, coefficient transfer, and exponentially
small normalized contribution of proper rotations are proved here.
-/

namespace Carlitz
open Filter

private noncomputable def realAtom (r : ℝ) (n : ℕ) := r^(n+1)/(1+r^(n+1))
private noncomputable def profile (r : ℝ) := ∑' n, realAtom r n

private theorem geom {r : ℝ} (h0 : 0≤r) (h1 : r<1) :
    Summable (fun n : ℕ => r^(n+1)) := by
  simpa only [pow_succ] using (summable_geometric_of_lt_one h0 h1).mul_right r

private theorem atom_bound {r : ℝ} (hr : 0≤r) (n : ℕ) : ‖realAtom r n‖ ≤ r^(n+1) := by
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold realAtom; positivity)]
  unfold realAtom
  have hp : 0 ≤ r^(n+1) := by positivity
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [sq_nonneg (r^(n+1))]

theorem real_summable {r : ℝ} (h0 : 0≤r) (h1 : r<1) : Summable (realAtom r) :=
  (geom h0 h1).of_norm_bounded (atom_bound h0)

theorem continuous_interval {l b : ℝ} (hl : 0≤l) (hb : l≤b) (h1 : b<1) :
    ContinuousOn profile (Set.Icc l b) := by
  change ContinuousOn (fun x => ∑' n, realAtom x n) _
  refine continuousOn_tsum (u := fun n => b^(n+1)) ?_ (geom (hl.trans hb) h1) ?_
  · intro n
    unfold realAtom
    refine (show ContinuousOn (fun x : ℝ => x^(n+1)) _ by fun_prop).div (show ContinuousOn (fun x : ℝ => 1+x^(n+1)) _ by fun_prop) ?_
    intro x hx
    have hh : 0≤x := hl.trans hx.1
    positivity
  · intro n x hx
    have hh : 0≤x := hl.trans hx.1
    exact (atom_bound hh n).trans (by gcongr; exact hx.2)

theorem profile_strict {r s : ℝ} (hr : 0≤r) (hrs : r<s) (hs : s<1) :
    profile r < profile s := by
  have h0 : 0 ≤ s := hr.trans hrs.le
  have h (i : ℕ) : realAtom r i < realAtom s i := by
    unfold realAtom
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    have := pow_lt_pow_left₀ hrs hr (show i+1≠0 by omega)
    linarith
  exact (real_summable hr (hrs.trans hs)).tsum_lt_tsum (fun i => (h i).le) (h 0)
    (real_summable h0 hs)

theorem root_exists : ∃ r : ℝ, 1/2 < r ∧ r < 125/216 ∧ profile r = 1 := by
  have small : profile (1/2) < 1 := by
    have hs := geom (by norm_num : (0:ℝ)≤1/2) (by norm_num)
    have he : (∑' n : ℕ, (1/2:ℝ)^(n+1)) = 1 := by
      simp_rw [pow_succ]
      rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    apply lt_of_lt_of_eq _ he
    apply (real_summable (by norm_num : (0:ℝ)≤1/2) (by norm_num)).tsum_lt_tsum (i:=0) _ _ hs
    · intro n
      exact (le_abs_self _).trans (atom_bound (by norm_num : (0:ℝ)≤1/2) n)
    · norm_num [realAtom]
  have large : 1 < profile (125/216) := by
    have h := (real_summable (by norm_num : (0:ℝ)≤125/216) (by norm_num)).sum_le_tsum
      (Finset.range 8) (fun n _ => by unfold realAtom; positivity)
    change _ ≤ profile _ at h
    apply lt_of_lt_of_le _ h
    norm_num [Finset.sum_range_succ,realAtom]
  have hi := intermediate_value_Icc (by norm_num : (1/2:ℝ) ≤ 125/216)
    (continuous_interval (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨r,hr,he⟩ := hi (show (1:ℝ)∈Set.Icc (profile (1/2)) (profile (125/216)) from ⟨small.le,large.le⟩)
  refine ⟨r,?_,?_,he⟩
  · rcases hr.1.lt_or_eq with h|h
    · exact h
    · rw [←h] at he; linarith
  · rcases hr.2.lt_or_eq with h|h
    · exact h
    · rw [h] at he; linarith

end Carlitz

namespace Carlitz
open Complex

private noncomputable def complexAtom (z : ℂ) (n : ℕ) := z^(n+1)/(1+z^(n+1))
private noncomputable def complexProfile (z : ℂ) := ∑' n, complexAtom z n

private theorem compareAtom (w : ℂ) (hw : ‖w‖<1) :
    (w/(1+w)).re ≤ ‖w‖/(1+‖w‖) ∧
    (w.re < ‖w‖ → (w/(1+w)).re < ‖w‖/(1+‖w‖)) := by
  have hr := Complex.re_le_norm w
  have hnorm : w.re*w.re+w.im*w.im = ‖w‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hn : 1+w ≠ 0 := by
    intro h
    have he : w = -1 := by linear_combination h
    simp [he] at hw
  have hpos : 0 < Complex.normSq (1+w) := Complex.normSq_pos.mpr hn
  have hd : Complex.normSq (1+w)=1+2*w.re+‖w‖^2 := by
    simp [Complex.normSq_apply,←hnorm]; ring
  have hx : (w/(1+w)).re = (w.re+‖w‖^2)/Complex.normSq (1+w) := by
    rw [Complex.div_re, ← add_div]
    simp [←hnorm]; ring
  rw [hx]
  have hp : 0 < 1+‖w‖ := by positivity
  constructor
  · apply (div_le_div_iff₀ hpos hp).2
    rw [hd]; nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hw.le)]
  · intro h
    apply (div_lt_div_iff₀ hpos hp).2
    rw [hd]; nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hw)]

theorem complex_summable {z : ℂ} (hz : ‖z‖<1) : Summable (complexAtom z) := by
  have hg : Summable (fun n : ℕ => ‖z‖^(n+1)) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_right ‖z‖
  apply (hg.div_const (1-‖z‖)).of_norm_bounded
  intro n
  have hh := norm_sub_norm_le (1:ℂ) (-(z^(n+1)))
  simp only [norm_one,norm_neg,sub_neg_eq_add, norm_pow] at hh
  have hle : ‖z‖^(n+1) ≤ ‖z‖ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le)
  unfold complexAtom
  rw [norm_div,norm_pow]
  apply div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

private theorem re_sum {z : ℂ} (hz : ‖z‖<1) :
   Summable (fun n => (complexAtom z n).re) :=
  (Complex.reCLM.summable (complex_summable hz))

theorem dominant_root {r : ℝ} (hu : r<1) (hroot : profile r=1)
    {z : ℂ} (hz : ‖z‖ ≤ r) (hzero : complexProfile z=1) : z=(r:ℂ) := by
  have hz1 := lt_of_le_of_lt hz hu
  have hs := re_sum hz1
  have ht := real_summable (norm_nonneg z) hz1
  have hterm (n : ℕ) : (complexAtom z n).re ≤ realAtom ‖z‖ n := by
    have hp : ‖z^(n+1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz1 (by omega)
    simpa only [complexAtom,realAtom,norm_pow] using (compareAtom (z^(n+1)) hp).1
  have he : (∑' n, (complexAtom z n).re) = 1 := by
    rw [←Complex.re_tsum (complex_summable hz1)]; simpa [complexProfile] using congrArg Complex.re hzero
  have htot := hs.tsum_le_tsum hterm ht
  change _ ≤ profile ‖z‖ at htot
  rw [he] at htot
  have hrad : ‖z‖=r := by
    apply le_antisymm hz
    by_contra! h
    have hh := profile_strict (norm_nonneg _) h hu
    rw [hroot] at hh; linarith
  have hreal : z.re = ‖z‖ := by
    apply le_antisymm (Complex.re_le_norm z)
    by_contra! h
    have h0 : (complexAtom z 0).re < realAtom ‖z‖ 0 := by
      simpa only [complexAtom,realAtom,Nat.zero_add,pow_one] using (compareAtom z hz1).2 h
    have hlt := hs.tsum_lt_tsum hterm h0 ht
    change _ < profile ‖z‖ at hlt
    rw [he,hrad,hroot] at hlt; linarith
  have him : z.im=0 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply,hreal] at h
    nlinarith [sq_nonneg z.im]
  exact Complex.ext (by simpa using hreal.trans hrad) (by simpa using him)

end Carlitz

namespace Carlitz
open Complex

theorem atom_est {b : ℝ} (hb : b<1) {z : ℂ} (hz : ‖z‖<b) (n : ℕ) :
    ‖complexAtom z n‖ ≤ b^(n+1)/(1-b) := by
  have h0 : 0 ≤ b := (norm_nonneg z).trans hz.le
  have hp : ‖z^(n+1)‖ ≤ b^(n+1) := by rw [norm_pow]; gcongr
  have hb' : b^(n+1) ≤ b := by
    rw [pow_succ]; exact mul_le_of_le_one_left h0 (pow_le_one₀ h0 hb.le)
  have hh := norm_sub_norm_le (1:ℂ) (-(z^(n+1)))
  simp only [norm_one,norm_neg,sub_neg_eq_add] at hh
  unfold complexAtom
  rw [norm_div]
  exact div_le_div₀ (by positivity) hp (by linarith) (by linarith)

private theorem denom_ne {z : ℂ} (hz : ‖z‖<1) (n : ℕ) : 1+z^(n+1)≠0 := by
  intro h
  have h1 : z^(n+1) = -1 := by linear_combination h
  have hp : ‖z^(n+1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by omega)
  simp [h1] at hp

private theorem atom_deriv {z : ℂ} (hz : ‖z‖<1) (n : ℕ) :
    HasDerivAt (fun w => complexAtom w n) ((n+1:ℕ)*z^n/(1+z^(n+1))^2) z := by
  have hp := hasDerivAt_pow (n+1) z
  have hd := hp.div (hp.const_add 1) (denom_ne hz n)
  apply hd.congr_deriv
  simp only [Nat.add_sub_cancel]
  ring

theorem atom_diff {b : ℝ} (hb : b<1) (n : ℕ) :
    DifferentiableOn ℂ (fun z => complexAtom z n) (Metric.ball 0 b) := by
  intro z hz
  have h : ‖z‖ < b := by simpa using hz
  exact (atom_deriv (h.trans hb) n).differentiableAt.differentiableWithinAt

private theorem majorant {b : ℝ} (h0 : 0≤b) (h1 : b<1) :
    Summable (fun n : ℕ => b^(n+1)/(1-b)) := by
  simpa only [pow_succ] using ((summable_geometric_of_lt_one h0 h1).mul_right b).div_const (1-b)

theorem profile_holomorphic {b : ℝ} (h0 : 0≤b) (h1 : b<1) :
    DifferentiableOn ℂ complexProfile (Metric.ball 0 b) := by
  apply Complex.differentiableOn_tsum_of_summable_norm (majorant h0 h1) (atom_diff h1) Metric.isOpen_ball
  intro n z hz; exact atom_est h1 (by simpa using hz) n

theorem positive_derivative {r : ℝ} (hr : 0<r) (hu : r<1) :
    0 < (deriv complexProfile (r:ℂ)).re := by
  let b := (r+1)/2
  have rb : r < b := by dsimp [b]; linarith
  have b1 : b < 1 := by dsimp [b]; linarith
  have hh := Complex.hasSum_deriv_of_summable_norm (majorant (hr.le.trans rb.le) b1) (atom_diff b1)
    Metric.isOpen_ball (fun n z hz => atom_est b1 (by simpa using hz) n)
    (z:=(r:ℂ)) (by simpa [Complex.norm_real,abs_of_pos hr] using rb)
  have hd (n : ℕ) : deriv (fun w => complexAtom w n) (r:ℂ) =
      (((n+1:ℕ):ℝ)*r^n/(1+r^(n+1))^2:ℝ) := by
    rw [(atom_deriv (by simpa [Complex.norm_real,abs_of_pos hr] using hu) n).deriv]; push_cast; rfl
  simp_rw [hd] at hh
  have hR := Complex.reCLM.hasSum hh
  simp only [Complex.reCLM_apply,Complex.ofReal_re] at hR
  change HasSum _ (deriv complexProfile (r:ℂ)).re at hR
  rw [←hR.tsum_eq]
  apply hR.summable.tsum_pos (fun _ => by positivity) 0
  positivity

end Carlitz

namespace Carlitz
open Filter Topology Complex Metric

theorem real_profile_agrees {r : ℝ} (hr : 0 ≤ r) (hb : r<1) :
    complexProfile (r:ℂ) = (profile r:ℂ) := by
  have h := Complex.ofRealCLM.hasSum (real_summable hr hb).hasSum
  convert h.tsum_eq using 1
  · apply tsum_congr
    intro n
    simp [complexAtom,realAtom]
  · rfl

/-- A nonvanishing function on a closed complex disk stays nonvanishing on a slightly
larger closed disk when it is continuous past the boundary. -/
private theorem enlarge {q : ℂ → ℂ} {r b : ℝ} (hb : r<b)
    (hc : ContinuousOn q (closedBall 0 b)) (hn : ∀ z : ℂ, ‖z‖≤r → q z≠0) :
    ∃ R : ℝ, r<R ∧ R≤b ∧ ∀ z : ℂ, ‖z‖≤R → q z≠0 := by
  let S := closedBall (0:ℂ) b ∩ q ⁻¹' {0}
  have hclosed : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  have hcompact : IsCompact S := (isCompact_closedBall (0:ℂ) b).of_isClosed_subset hclosed Set.inter_subset_left
  by_cases hne : S.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hcompact.exists_isMinOn hne continuous_norm.continuousOn
    have hqr : q z=0 := hz.2
    have hx : r<‖z‖ := lt_of_not_ge (fun h => hn z h hqr)
    have hzb : ‖z‖≤b := by simpa using hz.1
    refine ⟨(r+‖z‖)/2,by linarith,by linarith,?_⟩
    intro x hle hzero
    have hxS : x ∈ S := ⟨by simp only [mem_closedBall,dist_zero_right]; linarith, hzero⟩
    have hm := hmin hxS
    dsimp at hm
    linarith
  · refine ⟨b,hb,le_rfl,?_⟩
    intro x hx hzero
    exact hne ⟨x, (show x ∈ closedBall 0 b by simpa using hx), hzero⟩

/-- Removing the simple zero by divided differences gives a holomorphic nonvanishing
factor on a closed disk of radius strictly larger than the dominant root. -/
theorem regular_factor {r : ℝ} (hr : 0<r) (hb : r<1) (hroot : profile r=1) :
    ∃ R : ℝ, r<R ∧ R<1 ∧
      DifferentiableOn ℂ (dslope complexProfile (r:ℂ)) (closedBall 0 R) ∧
      ∀ z : ℂ, ‖z‖≤R → dslope complexProfile (r:ℂ) z≠0 := by
  let u := (r+1)/2
  let b := (r+u)/2
  have hu : r<u := by dsimp [u]; linarith
  have hu1 : u<1 := by dsimp [u]; linarith
  have hru : r<b := by dsimp [b]; linarith
  have hbu : b<u := by dsimp [b]; linarith
  have hh := profile_holomorphic (hr.le.trans hu.le) hu1
  have hq := (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds
    (show (r:ℂ) ∈ ball 0 u by simpa [Complex.norm_real,abs_of_pos hr] using hu))).2 hh
  have hbase : complexProfile (r:ℂ)=1 := by rw [real_profile_agrees hr.le hb,hroot,Complex.ofReal_one]
  have hn (z : ℂ) (hz : ‖z‖ ≤ r) : dslope complexProfile (r:ℂ) z≠0 := by
    by_cases e : z=(r:ℂ)
    · subst z; rw [dslope_same]
      have hh := positive_derivative hr hb
      intro x; rw [x] at hh; simp at hh
    · intro h
      have hh := sub_smul_dslope complexProfile (r:ℂ) z
      rw [h,smul_zero, hbase] at hh
      exact e (dominant_root hb hroot hz (by linear_combination -hh))
  obtain ⟨R,hR,hRb,hqR⟩ := enlarge hru (hq.continuousOn.mono (closedBall_subset_ball hbu)) hn
  exact ⟨R,hR,(hRb.trans_lt hbu).trans hu1,hq.mono (closedBall_subset_ball (hRb.trans_lt hbu)),hqR⟩

end Carlitz

namespace Carlitz
open Filter Topology Complex Metric

/-- Multiplying a logarithmic derivative by the variable produces a pole of coefficient one. -/
theorem remove_pole {r : ℝ} (hr : 0<r) (hb : r<1) (hroot : profile r=1) :
    ∃ R : ℝ, r<R ∧ R<1 ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) ∧
      (fun z => z*deriv complexProfile z/(1-complexProfile z) - (1-z/(r:ℂ))⁻¹) =ᶠ[𝓝 0] g := by
  obtain ⟨R,hR,hbR,hd,hn⟩ := regular_factor hr hb hroot
  let q := dslope complexProfile (r:ℂ)
  have hq : DifferentiableOn ℂ q (ball 0 R) := hd.mono ball_subset_closedBall
  have hq' := hq.deriv isOpen_ball
  have hrz : complexProfile (r:ℂ)=1 := by rw [real_profile_agrees hr.le hb,hroot,ofReal_one]
  have he : complexProfile = fun z => (z-(r:ℂ))*q z+1 := by
    funext z
    have h := sub_smul_dslope complexProfile (r:ℂ) z
    rw [smul_eq_mul,hrz] at h
    linear_combination -h
  refine ⟨R,hR,hbR,fun z => -1-z*deriv q z/q z,?_,?_⟩
  · refine (show DifferentiableOn ℂ (fun _ : ℂ => (-1:ℂ)) _ by fun_prop).sub ((differentiableOn_id.mul hq').div hq ?_)
    intro z hz
    exact hn z (by simpa using (ball_subset_closedBall hz))
  · have hball : ball (0:ℂ) R ∈ 𝓝 0 := ball_mem_nhds _ (hr.trans hR)
    have haway : {z : ℂ | z ≠ (r:ℂ)} ∈ 𝓝 0 :=
      (isClosed_singleton (X:=ℂ) (x:=(r:ℂ))).isOpen_compl.mem_nhds
        (by simpa using (Ne.symm (show (r:ℂ)≠0 by exact_mod_cast hr.ne')))
    filter_upwards [hball,haway] with z hz hne
    have hzq : q z ≠ 0 := hn z (by simpa using (ball_subset_closedBall hz))
    have hdiff := (hq z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have hdif := (((hasDerivAt_id z).sub_const (r:ℂ)).mul hdiff.hasDerivAt).add_const 1
    have hd' : deriv complexProfile z = q z+(z-r)*deriv q z := by
      rw [he]; simpa using hdif.deriv
    rw [hd',congrFun he z]
    have hh : 1-((z-(r:ℂ))*q z+1) = -(z-r)*q z := by ring
    rw [hh]
    have hr₀ : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
    have hzr : z-(r:ℂ)≠0 := sub_ne_zero.mpr hne
    have ha : 1-z/(r:ℂ) = -(z-r)/r := by field_simp; ring
    rw [ha,inv_div]
    field_simp
    ring

end Carlitz
open scoped NNReal

namespace Carlitz
open Complex Metric Filter Topology

private noncomputable def weighted (z : ℂ) := ∑' n : ℕ, (n+1:ℂ)*complexAtom z n
private noncomputable def jet (z : ℂ) := z * deriv complexProfile z/(1-complexProfile z)-weighted z

private theorem weighted_holomorphic {b : ℝ} (hb : 0≤b) (h1 : b<1) :
    DifferentiableOn ℂ weighted (ball 0 b) := by
  have hu : Summable (fun n : ℕ => (n:ℝ)*b^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖b‖<1 by simpa [Real.norm_eq_abs,abs_of_nonneg hb] using h1)
  have hw := (summable_nat_add_iff (f:=fun n : ℕ => (n:ℝ)*b^n) 1).2 hu
  apply Complex.differentiableOn_tsum_of_summable_norm (hw.div_const (1-b)) _ isOpen_ball
  · intro n z hz
    have h := atom_est h1 (by simpa using hz) n
    rw [norm_mul,show (n:ℂ)+1=((n+1:ℕ):ℂ) by push_cast; rfl,Complex.norm_natCast]
    calc
      _ ≤ ((n+1:ℕ):ℝ)*(b^(n+1)/(1-b)) := by gcongr
      _ = _ := by ring
  · intro n; exact (atom_diff h1 n).const_mul _

theorem jet_extension {r : ℝ} (hr : 0<r) (hb : r<1) (hroot : profile r=1) :
    ∃ (R : ℝ≥0) (g : ℂ → ℂ), r < R ∧ DifferentiableOn ℂ g (closedBall 0 R) ∧
       (fun z => jet z-(1-z/(r:ℂ))⁻¹) =ᶠ[𝓝 0] g := by
  obtain ⟨U,hU,hu,g,hg,hf⟩ := remove_pole hr hb hroot
  let R : ℝ≥0 := ⟨(r+U)/2,(by linarith)⟩
  have hR : (R:ℝ)<U := by change (r+U)/2<U; linarith
  refine ⟨R,fun z => g z-weighted z,(by change r < (r+U)/2; linarith),?_,?_⟩
  · exact (hg.sub (weighted_holomorphic (hr.le.trans hU.le) hu)).mono (closedBall_subset_ball hR)
  · filter_upwards [hf] with z hz
    unfold jet
    linear_combination hz

end Carlitz

namespace Carlitz
open Filter Topology FormalMultilinearSeries
open scoped NNReal ENNReal

private theorem pole_series {r : ℝ} (hr : 0<r) :
    HasFPowerSeriesAt (fun z : ℂ => (1-z/(r:ℂ))⁻¹)
      (ofScalars ℂ (fun n : ℕ => ((r:ℂ)⁻¹)^n)) 0 := by
  let R : ℝ≥0 := ⟨r,hr.le⟩
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨(R:ℝ≥0∞), ?_, by exact_mod_cast (show 0 < R from hr), ?_⟩
  · apply le_radius_of_bound _ 1
    intro n
    simp only [ofScalars_norm,norm_pow, norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    change (r⁻¹)^n*r^n ≤ 1
    rw [←mul_pow,inv_mul_cancel₀ hr.ne',one_pow]
  · intro z hz
    rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right] at hz
    change ‖z‖ < r at hz
    have hn : ‖z/(r:ℂ)‖ < 1 := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact (div_lt_one hr).2 hz
    simpa only [ofScalars_apply_eq, smul_eq_mul, div_pow, mul_pow, inv_pow, div_eq_mul_inv, mul_comm, zero_add]
      using hasSum_geometric_of_norm_lt_one hn

theorem analytic_transfer {a : ℕ → ℝ} {f : ℂ → ℂ} {r : ℝ} (hr : 0<r)
    (hgen : HasFPowerSeriesAt f (ofScalars ℂ fun n => (a n:ℂ)) 0)
    (hext : ∃ (R : ℝ≥0) (g : ℂ → ℂ), r < R ∧
      DifferentiableOn ℂ g (Metric.closedBall 0 R) ∧
      (fun z => f z-(1-z/(r:ℂ))⁻¹) =ᶠ[𝓝 0] g) :
    Tendsto (fun n => a n*r^n) atTop (𝓝 1) := by
  obtain ⟨R,g,hR,hg,he⟩ := hext
  have h0 : 0 < R := by exact_mod_cast (hr.trans hR)
  have hh := (hgen.sub (pole_series hr)).eq_formalMultilinearSeries_of_eventually
    (hg.hasFPowerSeriesOnBall h0).hasFPowerSeriesAt he
  have hm : (r:ℂ) ∈ Metric.eball 0 (R:ℝ≥0∞) := by
    simpa [Metric.eball_coe,Metric.mem_ball,Complex.norm_real,abs_of_pos hr] using hR
  have hsum := (hg.hasFPowerSeriesOnBall h0).hasSum hm
  rw [←hh,←ofScalars_sub] at hsum
  have hT := Complex.continuous_re.continuousAt.tendsto.comp hsum.summable.tendsto_atTop_zero
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have ht : Tendsto (fun n => a n*r^n-1) atTop (𝓝 0) := by
    convert hT using 1
    · funext n
      simp only [Function.comp_apply, ofScalars_apply_eq, Pi.sub_apply, smul_eq_mul,sub_mul]
      rw [show ((r:ℂ)⁻¹)^n*(r:ℂ)^n=1 by rw [←mul_pow,inv_mul_cancel₀ hr0,one_pow]]
      simp only [Complex.sub_re, Complex.one_re, ←Complex.ofReal_mul, ←Complex.ofReal_pow, Complex.ofReal_re]
    · simp
  simpa using ht.add_const 1

end Carlitz

namespace Carlitz
open Filter Topology

private noncomputable def rotations (b : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ n.divisors.erase 1, (k.totient:ℝ)*b (n/k)

/-- Nontrivial stabilizers contribute exponentially less in the rotation formula. -/
theorem orbit_transfer {a : ℕ → ℕ} {b : ℕ → ℝ} {r : ℝ} (hr : 0<r) (hu : r<1)
    (h0 : ∀ n, 0≤b n) (hb : Tendsto (fun n => b n*r^n) atTop (𝓝 1))
    (hcount : ∀ n : ℕ, 0<n → (a n:ℝ)*n =
      n+b n+∑ k ∈ n.divisors.erase 1, (k.totient:ℝ)*b (n/k)) :
    Tendsto (fun n => (a n:ℝ)*n*r^n) atTop (𝓝 1) := by
  obtain ⟨C,hC⟩ := hb.bddAbove_range
  have hB (n : ℕ) : b n*r^n ≤ C := hC ⟨n,rfl⟩
  have hC0 : 0≤ C := by have h := hB 0; simp at h; exact (h0 0).trans h
  let q := Real.sqrt r
  have hq0 : 0≤q := Real.sqrt_nonneg _
  have hq : q^2=r := Real.sq_sqrt hr.le
  have hq1 : q<1 := by nlinarith
  have small (n k : ℕ) (hk : k ∈ n.divisors.erase 1) : b (n/k)*r^n ≤ C*q^n := by
    have hp := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hk)
    have hk2 : 2 ≤ k := by have := Finset.ne_of_mem_erase hk; omega
    have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hk)
    have hm : 2*(n/k) ≤ n := by
      calc
        _ ≤ k*(n/k) := Nat.mul_le_mul_right _ hk2
        _ = n := Nat.mul_div_cancel' hdiv
    have he : r^(n-n/k) ≤ q^n := by
      rw [←hq,←pow_mul]
      exact pow_le_pow_of_le_one hq0 hq1.le (by omega)
    calc
      _ = (b (n/k)*r^(n/k))*r^(n-n/k) := by
        rw [mul_assoc,←pow_add,Nat.add_sub_of_le (Nat.div_le_self _ _)]
      _ ≤ C*q^n := mul_le_mul (hB _) he (by positivity) hC0
  have bound (n : ℕ) : rotations b n*r^n ≤ C*((n:ℝ)^2*q^n) := by
    rw [rotations,Finset.sum_mul]
    calc
      _ ≤ ∑ k ∈ n.divisors.erase 1, (n:ℝ)*(C*q^n) := by
        apply Finset.sum_le_sum
        intro k hk
        have hd := Nat.mem_divisors.mp (Finset.mem_of_mem_erase hk)
        have hn := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.2) hd.1
        rw [mul_assoc]
        exact mul_le_mul (by exact_mod_cast (Nat.totient_le k).trans hn) (small n k hk)
          (mul_nonneg (h0 _) (pow_nonneg hr.le _)) (by positivity)
      _ = ((n.divisors.erase 1).card:ℝ)*((n:ℝ)*(C*q^n)) := by simp
      _ ≤ (n:ℝ)*(n*(C*q^n)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (Finset.card_le_card (Finset.erase_subset 1 n.divisors)).trans
          (Nat.card_divisors_le_self n)
      _ = _ := by ring
  have hlim : Tendsto (fun n : ℕ => rotations b n*r^n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => mul_nonneg (Finset.sum_nonneg (fun k _ => mul_nonneg (by positivity) (h0 _))) (pow_nonneg hr.le _)) bound
    simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by simpa [abs_of_nonneg hq0] using hq1)).const_mul C
  have hsingle : Tendsto (fun n : ℕ => (n:ℝ)*r^n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (by simpa [abs_of_pos hr] using hu)
  have htotal := (hsingle.add hb).add hlim
  simp only [zero_add,add_zero] at htotal
  apply htotal.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [hcount n hn]
  unfold rotations
  ring

end Carlitz

namespace Carlitz

/-- A rooted circular list of total n and length at least two contributes its
total divided by its length, once per distinct ordered list. -/
private noncomputable def rooted (n : ℕ) : ℝ := ∑' w : List ℕ,
  if 2 ≤ w.length ∧ w.sum=n ∧ (∀ x ∈ w, 0<x) ∧
      (w ++ w.take 1).IsChain (· ≠ ·)
  then (n:ℝ)/w.length else 0

theorem rooted_nonneg (n : ℕ) : 0 ≤ rooted n := by
  apply tsum_nonneg
  intro w
  split <;> positivity

end Carlitz

namespace OMA.R_oeis_a106369_R1
open Filter Topology FormalMultilinearSeries Carlitz

/-- Rotation enumeration for the registered least representatives. After the
singleton and identity rotation, summation runs over the other divisors of n. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → (OMA.S_oeis_a106369.circularCarlitz n:ℝ)*n =
  n + rooted n + ∑ k ∈ n.divisors.erase 1, (k.totient:ℝ)*rooted (n/k)

/-- The rooted circular Carlitz enumeration. The positive logarithmic derivative
of the reciprocal denominator is corrected by the elementary log(1+z^j) factors. -/
def H2 : Prop := HasFPowerSeriesAt jet
  (ofScalars ℂ fun n => (rooted n:ℂ)) 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a106369.main := by
  intro h1 h2
  obtain ⟨r,hl,hu,hr⟩ := root_exists
  have hp : 0 < r := by linarith
  have hq : r < 1 := by linarith
  have h := analytic_transfer hp h2 (jet_extension hp hq hr)
  exact ⟨r,hp,hq,hr,orbit_transfer hp hq rooted_nonneg h h1⟩
end OMA.R_oeis_a106369_R1
