import OMAStatements.S_mo_47118
import Mathlib
open OMA.S_mo_47118
private noncomputable def bundle : TG ℝ (ℝ × ℤ) where
  s := Prod.fst
  t := Prod.fst
  e := fun x => (x,0)
  inv := fun a => (a.1,-a.2)
  mul := fun a b => (a.1,a.2+b.2)
  se := by simp
  te := by simp
  si := by simp
  ti := by simp
  sm := by simp
  tm := by simp
  assoc := by simp [add_assoc]
  left := by simp
  right := by simp
  li := by simp
  ri := by simp
  cs := continuous_fst
  ct := continuous_fst
  ce := by fun_prop
  ci := by fun_prop
  cm := by fun_prop
private noncomputable def spike : Normal bundle where
  mem := fun a => a.1 = 0 ∨ a.2 = 0
  loops := by simp [bundle]
  units := by simp [bundle]
  inv := by simp [bundle]
  mul := by
    rintro ⟨x,i⟩ ⟨y,j⟩ (h : x = y) hi hj
    subst y
    rcases hi with hx | hi <;> rcases hj with hx' | hj
    · exact Or.inl hx
    · exact Or.inl hx
    · exact Or.inl hx'
    · right
      change i = 0 at hi
      change j = 0 at hj
      change i + j = 0
      rw [hi,hj,zero_add]
  conj := by
    rintro ⟨x,i⟩ ⟨y,j⟩ (h : x = y) hj
    subst y
    simp_all [bundle]
private noncomputable def label (a : ℝ × ℤ) : ℤ := if a.1 = 0 then 0 else a.2
private noncomputable def desc : Quot (Rel bundle spike) → ℤ := Quot.lift label (by
  rintro ⟨x,i⟩ ⟨y,j⟩ ⟨(h : x = y),_,hn⟩; subst y
  change x = 0 ∨ -i+j = 0 at hn
  simp only [label]; split <;> simp_all <;> omega)
theorem OMA.solution : type_of% @OMA.S_mo_47118.main := by
  constructor
  · refine ⟨ℝ, ℝ × ℤ, inferInstance, inferInstance, bundle, spike, ?_⟩
    intro ho
    let q := Quot.mk (Rel bundle spike)
    let U : Set (ℝ × ℤ) := Prod.snd ⁻¹' {0}
    have hu : IsOpen U := (isOpen_discrete _).preimage continuous_snd
    have hc : Continuous (fun x : ℝ => q (x,1)) := continuous_quot_mk.comp (continuous_id.prodMk continuous_const)
    have hopen := (ho U hu).preimage hc
    have he : (fun x : ℝ => q (x,1)) ⁻¹' (q '' U) = {0} := by
      ext x; constructor
      · rintro ⟨⟨y,j⟩,hj,h⟩
        change j = 0 at hj; subst j
        have hh := congrArg desc h
        change label (y,0) = label (x,1) at hh
        by_contra hn
        change x ≠ 0 at hn
        simp [label,hn] at hh
      · rintro (rfl : x = 0)
        refine ⟨(0,0),rfl,Quot.sound ?_⟩
        exact ⟨rfl,rfl,Or.inl rfl⟩
    change IsOpen ((fun x : ℝ => q (x,1)) ⁻¹' (q '' U)) at hopen
    rw [he] at hopen
    exact (not_isOpen_singleton 0) hopen
  · intro X A _ _ G N H U hu
    let q := Quot.mk (Rel G N)
    change IsOpen (q ⁻¹' (q '' U))
    apply isOpen_iff_forall_mem_open.mpr
    rintro b ⟨a,ha,hab⟩
    obtain ⟨h,rfl,hh⟩ := H a b hab
    refine ⟨h '' U, ?_, h.isOpenMap _ hu, ⟨a,ha,rfl⟩⟩
    rintro _ ⟨c,hc,rfl⟩
    exact ⟨c,hc,(hh c).symm⟩