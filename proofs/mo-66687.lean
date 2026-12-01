import OMAStatements.S_mo_66687
import Mathlib

-- Disproof: keep the usual topology on [0, 1/2] and make every other real isolated. The map
-- t to 1/4 + t/2 on [0, 1/2], glued with a bijection of (1/2, 1] onto (0, 1/4) and (1/2, 1)
-- (both of continuum size), is a continuous bijection of [0,1] onto (0,1), yet 0 is not isolated.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_66687

/-- The witness topology: a set is open when its trace on `[0, 1/2]` is relatively open there,
so `[0, 1/2]` keeps its usual topology and every point outside it is isolated. -/
abbrev tau : TopologicalSpace ℝ where
  IsOpen U := ∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) (1/2) →
    ∃ ε > 0, ∀ y ∈ Set.Icc (0 : ℝ) (1/2), |y - x| < ε → y ∈ U
  isOpen_univ := fun _ _ _ => ⟨1, one_pos, fun _ _ _ => Set.mem_univ _⟩
  isOpen_inter := by
    intro s t hs ht x hx hA
    obtain ⟨e1, he1, h1⟩ := hs x hx.1 hA
    obtain ⟨e2, he2, h2⟩ := ht x hx.2 hA
    exact ⟨min e1 e2, lt_min he1 he2, fun y hy hyx =>
      ⟨h1 y hy (hyx.trans_le (min_le_left _ _)), h2 y hy (hyx.trans_le (min_le_right _ _))⟩⟩
  isOpen_sUnion := by
    intro S hS x hx hA
    obtain ⟨t, ht, hxt⟩ := hx
    obtain ⟨e, he, h⟩ := hS t ht x hxt hA
    exact ⟨e, he, fun y hy hyx => ⟨t, ht, h y hy hyx⟩⟩

lemma tau_isOpen (U : Set ℝ) : @IsOpen ℝ tau U ↔ ∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) (1/2) →
    ∃ ε > 0, ∀ y ∈ Set.Icc (0 : ℝ) (1/2), |y - x| < ε → y ∈ U := Iff.rfl

lemma tau_Ioo (a b : ℝ) : @IsOpen ℝ tau (Set.Ioo a b) := by
  rw [tau_isOpen]
  intro x hx _
  refine ⟨min (x - a) (b - x), lt_min (by linarith [hx.1]) (by linarith [hx.2]), fun y _ hy => ?_⟩
  have h1 := abs_lt.1 hy
  have h2 : min (x - a) (b - x) ≤ x - a := min_le_left _ _
  have h3 : min (x - a) (b - x) ≤ b - x := min_le_right _ _
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

lemma not_isOpen_zero : ¬ @IsOpen ℝ tau {0} := by
  rw [tau_isOpen]
  intro h
  obtain ⟨ε, hε, hy⟩ := h 0 rfl ⟨le_rfl, by norm_num⟩
  have hpos : 0 < min (ε/2) (1/2 : ℝ) := lt_min (by linarith) (by norm_num)
  have hmem : min (ε/2) (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) (1/2) := ⟨hpos.le, min_le_right _ _⟩
  have hlt : |min (ε/2) (1/2 : ℝ) - 0| < ε := by
    rw [sub_zero, abs_of_pos hpos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have h0 := hy _ hmem hlt
  rw [Set.mem_singleton_iff] at h0
  exact hpos.ne' h0

/-- The two leftover pieces have the cardinality of the continuum, so they are in bijection. -/
lemma leftover_equiv :
    Nonempty (Set.Ioc (1/2 : ℝ) 1 ≃ ↥(Set.Ioo (0 : ℝ) (1/4) ∪ Set.Ioo (1/2) 1)) := by
  apply Cardinal.eq.1
  rw [Cardinal.mk_Ioc_real (by norm_num)]
  apply le_antisymm
  · rw [← Cardinal.mk_Ioo_real (show (0 : ℝ) < 1/4 by norm_num)]
    exact Cardinal.mk_le_mk_of_subset Set.subset_union_left
  · exact (Cardinal.mk_set_le _).trans Cardinal.mk_real.le

/-- The witness map: affine from `[0, 1/2]` onto `[1/4, 1/2]`, and the bijection `e` from
`(1/2, 1]` onto `(0, 1/4)` together with `(1/2, 1)`. -/
noncomputable def fw (e : Set.Ioc (1/2 : ℝ) 1 ≃ ↥(Set.Ioo (0 : ℝ) (1/4) ∪ Set.Ioo (1/2) 1))
    (x : ℝ) : ℝ :=
  if x ≤ 1/2 then 1/4 + x/2 else if h : x ∈ Set.Ioc (1/2 : ℝ) 1 then (e ⟨x, h⟩ : ℝ) else 0

section
variable (e : Set.Ioc (1/2 : ℝ) 1 ≃ ↥(Set.Ioo (0 : ℝ) (1/4) ∪ Set.Ioo (1/2) 1))

lemma fw_low {x : ℝ} (hx : x ≤ 1/2) : fw e x = 1/4 + x/2 := by
  unfold fw
  rw [if_pos hx]

lemma fw_high {x : ℝ} (hx : x ∈ Set.Ioc (1/2 : ℝ) 1) : fw e x = e ⟨x, hx⟩ := by
  unfold fw
  rw [if_neg (not_le.2 hx.1), dif_pos hx]

lemma fw_bij : Set.BijOn (fw e) (Set.Icc 0 1) (Set.Ioo 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    by_cases h : x ≤ 1/2
    · rw [fw_low e h]
      constructor <;> linarith [hx.1]
    · have hx' : x ∈ Set.Ioc (1/2 : ℝ) 1 := ⟨not_le.1 h, hx.2⟩
      rw [fw_high e hx']
      rcases (e ⟨x, hx'⟩).2 with h1 | h1
      · exact ⟨h1.1, by linarith [h1.2]⟩
      · exact ⟨by linarith [h1.1], h1.2⟩
  · intro x hx y hy hxy
    by_cases h1 : x ≤ 1/2 <;> by_cases h2 : y ≤ 1/2
    · rw [fw_low e h1, fw_low e h2] at hxy
      linarith
    · exfalso
      have hy' : y ∈ Set.Ioc (1/2 : ℝ) 1 := ⟨not_le.1 h2, hy.2⟩
      rw [fw_low e h1, fw_high e hy'] at hxy
      rcases (e ⟨y, hy'⟩).2 with h3 | h3
      · linarith [h3.2, hx.1]
      · linarith [h3.1]
    · exfalso
      have hx' : x ∈ Set.Ioc (1/2 : ℝ) 1 := ⟨not_le.1 h1, hx.2⟩
      rw [fw_high e hx', fw_low e h2] at hxy
      rcases (e ⟨x, hx'⟩).2 with h3 | h3
      · linarith [h3.2, hy.1]
      · linarith [h3.1]
    · have hx' : x ∈ Set.Ioc (1/2 : ℝ) 1 := ⟨not_le.1 h1, hx.2⟩
      have hy' : y ∈ Set.Ioc (1/2 : ℝ) 1 := ⟨not_le.1 h2, hy.2⟩
      rw [fw_high e hx', fw_high e hy'] at hxy
      exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  · intro y hy
    by_cases h : y ∈ Set.Icc (1/4 : ℝ) (1/2)
    · refine ⟨2 * y - 1/2, ⟨by linarith [h.1], by linarith [h.2]⟩, ?_⟩
      rw [fw_low e (by linarith [h.2])]
      ring
    · have hu : y ∈ Set.Ioo (0 : ℝ) (1/4) ∪ Set.Ioo (1/2) 1 := by
        rcases lt_or_ge y (1/4) with h1 | h1
        · exact Or.inl ⟨hy.1, h1⟩
        · refine Or.inr ⟨?_, hy.2⟩
          by_contra h2
          exact h ⟨h1, not_lt.1 h2⟩
      obtain ⟨z, hz⟩ : ∃ z, e z = ⟨y, hu⟩ := ⟨e.symm _, e.apply_symm_apply _⟩
      refine ⟨z.1, ⟨by linarith [z.2.1], z.2.2⟩, ?_⟩
      rw [fw_high e z.2]
      have hzz : (⟨z.1, z.2⟩ : Set.Ioc (1/2 : ℝ) 1) = z := rfl
      rw [hzz, hz]

lemma Icc_open : @IsOpen ℝ tau (Set.Icc 0 1) := by
  rw [tau_isOpen]
  intro x _ _
  exact ⟨1, one_pos, fun y hy _ => ⟨hy.1, by linarith [hy.2]⟩⟩

lemma fw_cont : @ContinuousOn ℝ ℝ tau tau (fw e) (Set.Icc 0 1) := by
  rw [@continuousOn_open_iff ℝ ℝ tau tau _ _ Icc_open]
  intro t ht
  rw [tau_isOpen] at ht ⊢
  intro x hx hA
  have hfx : fw e x = 1/4 + x/2 := fw_low e hA.2
  have hfA : fw e x ∈ Set.Icc (0 : ℝ) (1/2) := by
    rw [hfx]
    exact ⟨by linarith [hA.1], by linarith [hA.2]⟩
  obtain ⟨ε, hε, hball⟩ := ht (fw e x) hx.2 hfA
  refine ⟨2 * ε, by linarith, fun y hy hyx => ⟨⟨hy.1, by linarith [hy.2]⟩, ?_⟩⟩
  have hfy : fw e y = 1/4 + y/2 := fw_low e hy.2
  show fw e y ∈ t
  apply hball (fw e y) (by rw [hfy]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rw [hfy, hfx]
  have hd : 1/4 + y/2 - (1/4 + x/2) = (y - x)/2 := by ring
  rw [hd, abs_div, abs_two]
  linarith

end

theorem solution : ¬ (∀ τ : TopologicalSpace ℝ,
      (∀ a b : ℝ, @IsOpen ℝ τ (Set.Ioo a b)) →
      (∃ f : ℝ → ℝ, Set.BijOn f (Set.Icc 0 1) (Set.Ioo 0 1) ∧
        @ContinuousOn ℝ ℝ τ τ f (Set.Icc 0 1)) →
      @IsOpen ℝ τ {0} ∧ @IsOpen ℝ τ {1} ∧
        ∃ x : ℕ → ℝ, StrictAnti x ∧ ∀ n, x n ∈ Set.Ioo 0 1 ∧ @IsOpen ℝ τ {x n}) := by
  intro h
  obtain ⟨e⟩ := leftover_equiv
  exact not_isOpen_zero (h tau tau_Ioo ⟨fw e, fw_bij e, fw_cont e⟩).1

end OMA.P_mo_66687

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_66687.main) := OMA.P_mo_66687.solution
