import OMAStatements.S_mo_237475
import Mathlib
open OMA.S_mo_237475
namespace Ex237475
abbrev T := ℚ × ℚ × ℚ
def cross (u v : T) : T := (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
def dot (u v : T) := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
def br (x y : V) : V := (0,cross x.1 y.1)
def form (x y : V) := dot x.1 y.2 + dot x.2 y.1
def A : Submodule ℚ V where
 carrier := {x | x.1.2.2 = 0 ∧ x.2.1 = 0 ∧ x.2.2.1 = 0}
 zero_mem' := by decide
 add_mem' := by rintro x y ⟨h,i,j⟩ ⟨k,l,m⟩; exact ⟨by simp [h,k], by simp [i,l], by simp [j,m]⟩
 smul_mem' := by rintro r x ⟨h,i,j⟩; exact ⟨by simp [h], by simp [i], by simp [j]⟩
def B : Submodule ℚ V where
 carrier := {x | x.1.1 = 0 ∧ x.1.2.1 = 0 ∧ x.2.2.2 = 0}
 zero_mem' := by decide
 add_mem' := by rintro x y ⟨h,i,j⟩ ⟨k,l,m⟩; exact ⟨by simp [h,k], by simp [i,l], by simp [j,m]⟩
 smul_mem' := by rintro r x ⟨h,i,j⟩; exact ⟨by simp [h], by simp [i], by simp [j]⟩
end Ex237475
open Ex237475
theorem OMA.solution : type_of% @OMA.S_mo_237475.main := by
 refine ⟨br, form, A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · unfold Bilin; refine ⟨?_,?_,?_,?_⟩ <;> intros <;> ext <;> simp [br,cross] <;> ring
 · intro x; ext <;> simp [br,cross] <;> ring
 · intros; ext <;> simp [br,cross]
 · intros; ext <;> simp [br,cross]
 · refine ⟨((1,0,0),0), ((0,1,0),0), ?_⟩
   intro h
   have hh := congrArg Prod.snd h
   simp [br,cross] at hh
 · unfold Bilin; refine ⟨?_,?_,?_,?_⟩ <;> intros <;> simp [form,dot] <;> ring
 · intros; simp [form,dot]; ring
 · rintro ⟨⟨a,b,c⟩,d,e,f⟩ h
   have h1 := h (0,1,0,0); have h2 := h (0,0,1,0); have h3 := h (0,0,0,1)
   have h4 := h ((1,0,0),0); have h5 := h ((0,1,0),0); have h6 := h ((0,0,1),0)
   simp [form,dot] at h1 h2 h3 h4 h5 h6
   subst_vars; rfl
 · intros; simp [form,dot,br,cross]; ring
 · constructor
   · apply Submodule.disjoint_def.mpr
     rintro ⟨⟨a,b,c⟩,d,e,f⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩; rfl
   · apply codisjoint_iff.mpr; apply top_unique
     rintro ⟨⟨a,b,c⟩,d,e,f⟩ _
     exact Submodule.mem_sup.mpr ⟨((a,b,0),0,0,f),⟨rfl,rfl,rfl⟩,((0,0,c),d,e,0),⟨rfl,rfl,rfl⟩,by ext <;> simp⟩
 · rintro ⟨⟨a,b,c⟩,d,e,f⟩ ⟨rfl,rfl,rfl⟩ ⟨⟨g,h,i⟩,j,k,l⟩ ⟨rfl,rfl,rfl⟩
   exact ⟨⟨rfl,by simp [br,cross],by simp [br,cross]⟩,by simp [form,dot]⟩
 · rintro ⟨⟨a,b,c⟩,d,e,f⟩ ⟨rfl,rfl,rfl⟩ ⟨⟨g,h,i⟩,j,k,l⟩ ⟨rfl,rfl,rfl⟩
   exact ⟨⟨rfl,rfl,by simp [br,cross]⟩,by simp [form,dot]⟩
