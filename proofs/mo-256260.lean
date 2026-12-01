import OMAStatements.S_mo_256260
import Mathlib
open OMA.S_mo_256260 TopologicalSpace
theorem OMA.solution : type_of% @OMA.S_mo_256260.main := by
  intro K G _ _ _ _ _ v
  have tri (x y a : K) : v (y-a) ≤ max (v (y-x)) (v (x-a)) := by
    convert v.map_add (y-x) (x-a) using 1 <;> congr 1 <;> ring
  apply le_antisymm
  · letI : TopologicalSpace K := generateFrom (balls v (· < ·))
    apply le_generateFrom
    rintro s ⟨a,g,rfl⟩
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    refine ⟨{y | v (y-x) < (g : WithZero G)}, ?_, isOpen_generateFrom_of_mem (g := balls v (· < ·)) ⟨x,g,rfl⟩, ?_⟩
    · intro y hy
      exact (tri x y a).trans (max_le (le_of_lt hy) hx)
    · simp [zero_lt_iff]
  · letI : TopologicalSpace K := generateFrom (balls v (· ≤ ·))
    apply le_generateFrom
    rintro s ⟨a,g,rfl⟩
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨h,hh⟩ := exists_lt g
    refine ⟨{y | v (y-x) ≤ (h : WithZero G)}, ?_, isOpen_generateFrom_of_mem (g := balls v (· ≤ ·)) ⟨x,h,rfl⟩, ?_⟩
    · intro y hy
      exact lt_of_le_of_lt (tri x y a) (max_lt (lt_of_le_of_lt hy (WithZero.coe_lt_coe.mpr hh)) hx)
    · simp
