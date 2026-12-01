import OMAStatements.S_mo_250188

namespace OMA.X_mo_250188

open OMA.S_mo_250188

variable {A G : Type*} [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G]

theorem cocycle_one (φ : G →* MulAut A) (f : Cocycles φ) : f.1 1 = 1 := by
  have h := f.2.2 1 1
  simp only [mul_one, map_one, MulAut.one_apply] at h
  have : f.1 1 * f.1 1 = f.1 1 * 1 := by rw [mul_one]; exact h.symm
  exact (mul_left_cancel this)

def toSec (φ : G →* MulAut A) (f : Cocycles φ) : Sections φ :=
  ⟨{ toFun := fun g => ⟨f.1 g, g⟩
     map_one' := by
       apply SemidirectProduct.ext
       · simp [cocycle_one]
       · rfl
     map_mul' := by
       intro g h
       apply SemidirectProduct.ext
       · simp [f.2.2 g h]
       · simp }, fun _ => rfl, f.2.1⟩

def toCoc (φ : G →* MulAut A) (s : Sections φ) : Cocycles φ :=
  ⟨fun g => (s.1 g).left, s.2.2, by
    intro g h
    have e1 : s.val (g * h) = s.val g * s.val h := map_mul s.val g h
    have e2 := s.property.1 g
    change (s.val (g * h)).left = (s.val g).left * φ g (s.val h).left
    rw [e1, SemidirectProduct.mul_left, e2]⟩

def eqv (φ : G →* MulAut A) : Cocycles φ ≃ Sections φ where
  toFun := toSec φ
  invFun := toCoc φ
  left_inv := fun f => Subtype.ext rfl
  right_inv := by
    intro s
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    apply SemidirectProduct.ext
    · rfl
    · exact (s.2.1 g).symm

theorem rel_iff (φ : G →* MulAut A) (f h : Cocycles φ) :
    CocycleRelated φ f h ↔ SectionRelated φ (eqv φ f) (eqv φ h) := by
  unfold CocycleRelated SectionRelated
  apply exists_congr
  intro a
  apply forall_congr'
  intro g
  have e : (eqv φ h).1 g = ⟨h.1 g, g⟩ := rfl
  have e2 : (eqv φ f).1 g = ⟨f.1 g, g⟩ := rfl
  rw [e, e2, SemidirectProduct.ext_iff]
  simp [mul_assoc]

end OMA.X_mo_250188

open OMA.X_mo_250188 in
theorem OMA.solution : type_of% @OMA.S_mo_250188.main := by
  intro A G _ _ _ _ φ
  refine ⟨Quot.congr (eqv φ) (rel_iff φ), ?_, ?_⟩
  · rw [Quot.congr_mk]
    congr 1
  · intro f s hfs
    rw [Quot.congr_mk]
    congr 1
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    apply SemidirectProduct.ext
    · exact (hfs g).symm
    · exact (s.2.1 g).symm
