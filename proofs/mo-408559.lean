import OMAStatements.S_mo_408559
import Mathlib
open OMA.S_mo_408559 Set
private def sheets : ℕ → Set ℝ
 | 0 => Ioi 0
 | _+1 => univ

theorem OMA.solution : type_of% @OMA.S_mo_408559.main := by
  refine ⟨sheets, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact isOpen_Ioi
    | succ n => exact isOpen_univ
  · intro x
    let g : ℕ → {n : ℕ // x ∈ sheets n} := fun n => ⟨n+1, trivial⟩
    have hg : Function.Injective g := fun a b h => Nat.succ.inj (congrArg Subtype.val h)
    exact Function.Embedding.antisymm ⟨Subtype.val, Subtype.val_injective⟩ ⟨g,hg⟩
  · intro H
    obtain ⟨V,ho,hz,h,hp⟩ := H 0
    obtain ⟨ε,he,hball⟩ := Metric.isOpen_iff.mp ho 0 hz
    let r := ε/2
    have hr : 0 < r := by dsimp [r]; linarith
    have hV (t : Icc 0 r) : t.val ∈ V := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
      have ht := t.property.2
      dsimp [r] at *
      linarith
    let a : Icc 0 r := ⟨0,le_rfl,hr.le⟩
    let b : Icc 0 r := ⟨r,hr.le,le_rfl⟩
    let p : {p : Total sheets // proj p ∈ V} := ⟨⟨(r,0),hr⟩,hV b⟩
    let s (t : Icc 0 r) := h.symm (⟨t.val,hV t⟩, (h p).2)
    have hs : Continuous s := h.symm.continuous.comp ((continuous_subtype_val.subtype_mk hV).prodMk continuous_const)
    have hsb : s b = p := by
      apply h.injective
      rw [show h (s b) = _ from h.apply_symm_apply _]
      exact Prod.ext (Subtype.ext (hp p).symm) rfl
    let k (t : Icc 0 r) := (s t).val.val.2
    have hk : Continuous k := continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp hs))
    letI : PreconnectedSpace (Icc (0 : ℝ) r) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have heq : k a = k b :=
      ((IsLocallyConstant.iff_continuous k).mpr hk).apply_eq_of_preconnectedSpace a b
    have hb : k b = 0 := by simp [k,hsb,p]
    have ha := (s a).val.property
    change proj (s a).val ∈ sheets (k a) at ha
    rw [heq,hb] at ha
    have hx := hp (s a)
    rw [show h (s a) = _ from h.apply_symm_apply _] at hx
    change 0 = proj (s a).val at hx
    change 0 < proj (s a).val at ha
    linarith
