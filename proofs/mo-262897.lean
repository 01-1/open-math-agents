import OMAStatements.S_mo_262897
import Mathlib
open OMA.S_mo_262897
private def p : Fin 6 → Fin 3 × Fin 3 := ![(0,0),(0,1),(1,1),(0,2),(1,2),(2,2)]
private lemma diag (i j : Fin 6) : compressed i (p j).1 (p j).2 = if i=j then 1 else 0 := by
 fin_cases i <;> fin_cases j <;> norm_num [compressed,G,w,p]
private def van (i j : Fin 3) : Submodule ℂ V where
 carrier := {v | v i j = 0}
 zero_mem' := rfl
 add_mem' := by intro x y hx hy; change x i j + y i j = 0; rw [show x i j = 0 from hx, show y i j = 0 from hy]; simp
 smul_mem' := by intro c x hx; change c * x i j = 0; rw [show x i j = 0 from hx]; simp
private lemma memflag (v : ℕ → V) {n k : ℕ} (h : k ≤ n) : v k ∈ flag v n := Submodule.subset_span ⟨k,h,rfl⟩
theorem OMA.solution : type_of% @OMA.S_mo_262897.main := by
 refine ⟨?_, ?_, ?_⟩
 · rw [Fintype.linearIndependent_iff]; intro c h j
   have e := congrArg (fun v : V => v (p j).1 (p j).2) h
   simpa [Finset.sum_apply, Pi.smul_apply, diag] using e
 · funext i j; fin_cases i <;> fin_cases j <;> rfl
 · rintro ⟨a,b,h0,h⟩
   have low (k : ℕ) (hk : k ≤ 2) (i j : Fin 3) (hh : i = 2 ∨ j = 2) : J a b k i j = 0 := by
     have le : flag compressed 2 ≤ van i j := by
       apply Submodule.span_le.mpr; rintro _ ⟨n,hn,rfl⟩; change n ≤ 2 at hn
       change compressed n i j = 0
       rcases hh with rfl | rfl
       · interval_cases n <;> fin_cases j <;> norm_num [compressed,G,w]
       · interval_cases n <;> fin_cases i <;> norm_num [compressed,G,w]
     apply le; rw [← h 2 (by decide) (by decide)]; exact memflag _ hk
   obtain ⟨i,j,hij⟩ : ∃ i j, J a b 0 i j ≠ 0 := by by_contra! hh; exact h0 (by funext i j; exact hh i j)
   have ab : a 0 i * b 0 j ≠ 0 := by simpa [J] using hij
   have A := left_ne_zero_of_mul ab; have B := right_ne_zero_of_mul ab
   have a0 := low 0 (by decide) 2 j (Or.inl rfl); have b0 := low 0 (by decide) i 2 (Or.inr rfl)
   simp [J,B,A] at a0 b0
   have a1 := low 1 (by decide) 2 j (Or.inl rfl); have b1 := low 1 (by decide) i 2 (Or.inr rfl)
   norm_num [J, Finset.sum_range_succ,a0,b0,A,B] at a1 b1
   have a2 := low 2 (by decide) 2 j (Or.inl rfl); have b2 := low 2 (by decide) i 2 (Or.inr rfl)
   norm_num [J, Finset.sum_range_succ,a0,b0,a1,b1,A,B] at a2 b2
   have le : flag (J a b) 5 ≤ van 2 2 := by
     apply Submodule.span_le.mpr; rintro _ ⟨n,hn,rfl⟩; change n ≤ 5 at hn; change J a b n 2 2 = 0
     interval_cases n <;> norm_num [J,Finset.sum_range_succ,a0,b0,a1,b1,a2,b2]
   rw [h 5 (by decide) (by decide)] at le
   have bad := le (memflag compressed (le_refl 5)); change (1 : ℂ) = 0 at bad; exact one_ne_zero bad
