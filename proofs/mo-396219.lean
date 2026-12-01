import OMAStatements.S_mo_396219
import Mathlib
open OMA.S_mo_396219
theorem OMA.solution : type_of% @OMA.S_mo_396219.main := by
 intro K V _ _ _ _ _ A B C D
 constructor
 · constructor
   · intro h v hv
     let W := words A B v
     have inc (i : ℕ) : W i ≤ W (i+1) := le_sup_of_le_left le_sup_left
     have mem (i : ℕ) : v ∈ W i := by
       induction i with
       | zero => exact Submodule.subset_span (Set.mem_singleton v)
       | succ i ih => exact inc i ih
     have bound (i : ℕ) : W i = ⊤ ∨ i+1 ≤ Module.finrank K (W i) := by
       induction i with
       | zero =>
         right
         have hn : W 0 ≠ ⊥ := fun e => hv (by simpa [e] using mem 0)
         have hz : Module.finrank K (W 0) ≠ 0 := by
           intro e
           apply hn
           exact Submodule.finrank_eq_zero.mp e
         omega
       | succ i ih =>
         by_cases eq : W i = W (i+1)
         · have a : (W i).map A ≤ W i := (show (W i).map A ≤ W (i+1) from le_sup_of_le_left le_sup_right).trans eq.ge
           have b : (W i).map B ≤ W i := (show (W i).map B ≤ W (i+1) from le_sup_right).trans eq.ge
           rcases h _ a b with z|t
           · exact (hv (by simpa [z] using mem i)).elim
           · exact Or.inl (eq.symm.trans t)
         · right
           have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (inc i) eq)
           rcases ih with t|r
           · exact (eq (le_antisymm (inc i) (t ▸ le_top))).elim
           · omega
     rcases bound (Module.finrank K V - 1) with h|h
     · exact h
     · change W _ = ⊤
       apply Submodule.eq_top_of_finrank_eq
       have ht := (W (Module.finrank K V - 1)).finrank_le
       omega
   · intro h S a b
     by_cases z : S = ⊥
     · exact Or.inl z
     · right
       obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
       have sub (i : ℕ) : words A B v i ≤ S := by
         induction i with
         | zero => exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
         | succ i ih => exact sup_le (sup_le ih ((Submodule.map_mono ih).trans a)) ((Submodule.map_mono ih).trans b)
       exact top_unique (h v hn ▸ sub (Module.finrank K V - 1))
 · intro h _
   constructor
   · rintro ⟨e, a, b⟩
     refine ⟨e.toLinearMap, ?_, a, b⟩
     intro z
     obtain ⟨v,hv⟩ := exists_ne (0 : V)
     apply hv
     apply e.injective
     simpa using LinearMap.congr_fun z v
   · rintro ⟨f, hn, a, b⟩
     have inv {X Y : Endo K V} (p : f.comp X = Y.comp f) : f.ker.map X ≤ f.ker := by
       rintro _ ⟨x,hx,rfl⟩
       change f (X x) = 0
       change f x = 0 at hx
       simpa [hx] using LinearMap.congr_fun p x
     rcases h _ (inv a) (inv b) with z|t
     · have inj := LinearMap.ker_eq_bot.mp z
       exact ⟨LinearEquiv.ofBijective f ⟨inj, (LinearMap.injective_iff_surjective.mp inj)⟩, a, b⟩
     · exact (hn (LinearMap.ker_eq_top.mp t)).elim
