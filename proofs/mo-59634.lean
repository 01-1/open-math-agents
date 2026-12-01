import OMAStatements.S_mo_59634
import Mathlib

/-!
# An explicit volume bound for partition flow polytopes

A centered circulation on the graph of blocks has each of its edge flows
bounded by the sum of the absolute free flows. For a dependent edge, remove
it from the dependent edges; its two endpoints must then lie in different
components by uniqueness of the free-coordinate extension. Test conservation
against the component indicator. The centered ℓ¹ ball of radius 1/2 therefore
lies in every free-coordinate region and has volume 1/d!.
-/
open scoped BigOperators
namespace FlowVolume

variable {E V I : Type*} [Fintype E] [Fintype I]
private def test (s t : E → V) (x : E → ℝ) (w : V → ℝ) : ℝ :=
  ∑ j, x j * (w (t j) - w (s j))

private lemma test_add (s t : E → V) (x y : E → ℝ) (w : V → ℝ) :
    test s t (x+y) w = test s t x w + test s t y w := by
  simp [test, add_mul, Finset.sum_add_distrib]

private lemma test_neg (s t : E → V) (x : E → ℝ) (w : V → ℝ) :
    test s t (-x) w = -test s t x w := by simp [test, Finset.sum_neg_distrib]

variable [DecidableEq E]

private lemma test_delta (s t : E → V) (j : E) (w : V → ℝ) :
    test s t (Pi.single j 1) w = w (t j) - w (s j) := by
  simp [test, Pi.single_apply, ite_mul]

private theorem cut_bound {s t : E → V} {c : I → E} (hc : Function.Injective c)
    (hu : ∀ x : E → ℝ, (∀ w, test s t x w = 0) → (∀ i, x (c i) = 0) → x = 0)
    {x : E → ℝ} (hx : ∀ w, test s t x w = 0) (e : E) :
    |x e| ≤ ∑ i, |x (c i)| := by
  classical
  by_cases he : e ∈ Set.range c
  · obtain ⟨i,rfl⟩ := he
    exact Finset.single_le_sum (fun j _ => abs_nonneg (x (c j))) (Finset.mem_univ i)
  let R (a b : V) : Prop := ∃ j : E, j ≠ e ∧ j ∉ Set.range c ∧ s j = a ∧ t j = b
  have lift {a b : V} (h : Relation.EqvGen R a b) :
      ∃ y : E → ℝ, y e = 0 ∧ (∀ i, y (c i) = 0) ∧ ∀ w, test s t y w = w b - w a := by
    induction h with
    | rel a b h =>
      obtain ⟨j,hj,hc',rfl,rfl⟩ := h
      refine ⟨Pi.single j 1, by simp [hj.symm], ?_, test_delta s t j⟩
      intro i
      have hne : c i ≠ j := fun h => hc' ⟨i,h⟩
      simp [hne]
    | refl a => exact ⟨0, rfl, fun _ => rfl, by simp [test]⟩
    | symm a b _ ih =>
      obtain ⟨y,hy,hyc,hytest⟩ := ih
      exact ⟨-y, by simp [hy], fun i => by simp [hyc],
        fun w => by rw [test_neg, hytest]; ring⟩
    | trans a b d _ _ ih1 ih2 =>
      obtain ⟨y,hy,hyc,ht⟩ := ih1
      obtain ⟨z,hz,hzc,hs⟩ := ih2
      exact ⟨y+z, by simp [hy,hz], fun i => by simp [hyc,hzc],
        fun w => by rw [test_add, ht, hs]; ring⟩
  have hsep : ¬ Relation.EqvGen R (s e) (t e) := by
    intro h
    obtain ⟨y,hy,hyc,hs⟩ := lift h
    have hzero := hu (Pi.single e 1 + -y) (fun w => by rw [test_add, test_neg, test_delta, hs]; ring)
      (fun i => by
        have hne : c i ≠ e := fun h => he ⟨i,h⟩
        simp [hne, hyc])
    have heq := congrFun hzero e
    simp [hy] at heq
  let w (v : V) : ℝ := if Relation.EqvGen R (s e) v then 0 else 1
  have we : w (t e) - w (s e) = 1 := by simp [w, hsep, Relation.EqvGen.refl]
  have wj {j : E} (hje : j ≠ e) (hjc : j ∉ Set.range c) : w (t j) = w (s j) := by
    have hj : Relation.EqvGen R (s j) (t j) := .rel _ _ ⟨j,hje,hjc,rfl,rfl⟩
    have iff' : Relation.EqvGen R (s e) (t j) ↔ Relation.EqvGen R (s e) (s j) :=
      ⟨fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hj), fun h => Relation.EqvGen.trans _ _ _ h hj⟩
    simp [w, iff']
  let f (j : E) := x j * (w (t j) - w (s j))
  let free := Finset.univ.image c
  have he' : e ∉ free := by simpa [free] using he
  have hs : ∑ j, f j = f e + ∑ j ∈ free, f j := by
    rw [← Finset.sum_insert he']
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j hj hj'
    have hje : j ≠ e := fun h => hj' (by simp [h])
    have hjc : j ∉ Set.range c := by
      rintro ⟨i,rfl⟩
      exact hj' (by simp [free])
    simp [f, wj hje hjc]
  have sumfree : ∑ j ∈ free, f j = ∑ i, f (c i) := Finset.sum_image (fun _ _ _ _ h => hc h)
  have hsum := hx w
  change ∑ j, f j = 0 at hsum
  rw [hs, sumfree, show f e = x e by simp [f, we]] at hsum
  rw [show x e = -(∑ i, f (c i)) by linarith, abs_neg]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  change |x (c i) * (w (t (c i)) - w (s (c i)))| ≤ _
  rw [abs_mul]
  have hw : |w (t (c i)) - w (s (c i))| ≤ 1 := by
    simp only [w]; split_ifs <;> norm_num
  exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans_eq (mul_one _)
open OMA.S_mo_59634
open MeasureTheory

private lemma balance_test {n k : ℕ} [NeZero n] (b : Fin n → Fin k) (x : Fin n → ℝ) :
    balanced b x ↔ ∀ w, test b (fun j => b (j + 1)) x w = 0 := by
  classical
  have shift (w : Fin k → ℝ) :
      ∑ j, x j * w (b (j+1)) = ∑ j, x (j-1) * w (b j) := by
    simpa using
      Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun j => x (j-1) * w (b j))
  have calc_test (w : Fin k → ℝ) : test b (fun j => b (j+1)) x w =
      (∑ j, x (j-1) * w (b j)) - ∑ j, x j * w (b j) := by
    simp only [test, mul_sub, Finset.sum_sub_distrib, shift]
  constructor
  · intro h w
    rw [calc_test, sub_eq_zero]
    have group (z : Fin n → ℝ) :
        ∑ j, z j * w (b j) = ∑ a, (∑ j, if b j = a then z j else 0) * w a := by
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp
    rw [group, group x]
    exact Finset.sum_congr rfl (fun a _ => by rw [h a])
  · intro h a
    specialize h (fun z => if z = a then 1 else 0)
    rw [calc_test, sub_eq_zero] at h
    simpa [mul_ite] using h

private lemma centered {n k : ℕ} [NeZero n] {b : Fin n → Fin k} {x : Fin n → ℝ}
    (h : balanced b x) : balanced b (fun j => x j - 1/2) := by
  intro a
  have form (v : Fin n → ℝ) :
      (∑ j, if b j = a then v j - 1/2 else 0) =
        (∑ j, if b j = a then v j else 0) - ∑ j, if b j = a then (1/2 : ℝ) else 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [form, form, h a]

private lemma cross_subset {n k d : ℕ} [NeZero n] {b : Fin n → Fin k} {c : Fin d → Fin n}
    (hf : freeCoordinates b c) :
    {y : Fin d → ℝ | ∑ i, |y i - 1/2| ≤ 1/2} ⊆ region b c := by
  intro y hy
  obtain ⟨x, ⟨hx,hxy⟩, _⟩ := hf.2 y
  refine ⟨x, ?_, hx, hxy⟩
  have uniq (z : Fin n → ℝ) (hz : ∀ w, test b (fun j => b (j+1)) z w = 0)
      (hzc : ∀ i, z (c i) = 0) : z = 0 := by
    obtain ⟨v,_,hv⟩ := hf.2 0
    exact (hv z ⟨(balance_test b z).mpr hz,hzc⟩).trans
      (hv 0 ⟨by simp [balanced], fun _ => rfl⟩).symm
  have small (e : Fin n) : |x e - 1/2| ≤ 1/2 := by
    have H := cut_bound hf.1 uniq ((balance_test _ _).mp (centered hx)) e
    simp only [hxy] at H
    exact H.trans hy
  constructor
  · intro j; have := (abs_le.mp (small j)).1; change 0 ≤ x j; linarith
  · intro j; have := (abs_le.mp (small j)).2; change x j ≤ 1; linarith

private lemma region_subset_unit {n k d : ℕ} [NeZero n] (b : Fin n → Fin k) (c : Fin d → Fin n) :
    region b c ⊆ Set.Icc 0 1 := by
  rintro y ⟨x, hx, _, hxy⟩
  exact ⟨fun i => hxy i ▸ hx.1 (c i), fun i => hxy i ▸ hx.2 (c i)⟩


theorem cross_volume (d : ℕ) :
    volume.real {y : Fin d → ℝ | (∑ i, |y i - 1/2|) ≤ 1/2} = 1 / (d.factorial : ℝ) := by
  cases d with
  | zero =>
    simp [Measure.real, volume_pi]
  | succ d =>
    let c : Fin (d+1) → ℝ := fun _ => -(1/2)
    let S := {y : Fin (d+1) → ℝ | (∑ i, |y i|) ≤ 1/2}
    have trans : {y : Fin (d+1) → ℝ | (∑ i, |y i - 1/2|) ≤ 1/2} =
        (fun y => y+c) ⁻¹' S := by
      ext x
      simp [S,c,sub_eq_add_neg]
    rw [Measure.real, trans, measure_preimage_add_right]
    have vol := volume_sum_rpow_le (Fin (d+1)) (p := (1:ℝ)) (by norm_num) (1/2)
    simp only [Real.rpow_one, div_one, Fintype.card_fin] at vol
    have gamma_two : Real.Gamma (1 + 1) = 1 := by
      simpa only [Nat.cast_one, Nat.factorial_one] using Real.Gamma_nat_eq_factorial 1
    rw [show volume S = _ from vol, gamma_two, mul_one, Real.Gamma_nat_eq_factorial,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    rw [← mul_div_assoc, ← mul_pow]
    norm_num

private theorem finite_region {n k d : ℕ} [NeZero n] (b : Fin n → Fin k) (c : Fin d → Fin n) :
    volume (region b c) ≠ ⊤ :=
  ((measure_mono (region_subset_unit b c)).trans_lt
    (by simp [Real.volume_Icc_pi] : volume (Set.Icc (0 : Fin d → ℝ) 1) < ⊤)).ne

private lemma three_singletons_free :
    freeCoordinates (id : Fin 3 → Fin 3) (fun _ : Fin 1 => (0 : Fin 3)) := by
  constructor
  · intro i j _; exact Subsingleton.elim _ _
  · intro y
    refine ⟨fun _ => y 0, ⟨by simp [balanced], fun i => by rw [Subsingleton.elim i 0]⟩, ?_⟩
    rintro x ⟨hx,h0⟩
    have h (v : Fin 3) : x (v-1) = x v := by simpa [balanced] using hx v
    have h1 := h 1
    have h2 := h 2
    have he := h0 0
    change x 0 = y 0 at he
    norm_num at h1 h2
    funext i
    fin_cases i <;> simp_all

end FlowVolume

open OMA.S_mo_59634 FlowVolume MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_59634.main := by
  constructor
  · intro n k _ _ b _ c h
    rw [← cross_volume (n + 1 - k)]
    exact measureReal_mono (cross_subset h) (finite_region b c)
  · refine ⟨3,3,inferInstance,inferInstance,id,fun _ => 0,Function.surjective_id,
      three_singletons_free, ?_⟩
    have hle := measureReal_mono (μ := volume)
      (region_subset_unit (id : Fin 3 → Fin 3) (fun _ : Fin 1 => (0 : Fin 3)))
      (by simp [Real.volume_Icc_pi])
    simp [Measure.real, Real.volume_Icc_pi] at hle
    apply lt_of_le_of_lt hle
    norm_num
    have hp := Real.pi_pos
    have ht := Real.pi_lt_four
    field_simp
    linarith
