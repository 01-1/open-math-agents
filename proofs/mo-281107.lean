import OMAStatements.S_mo_281107

open Finset OMA.S_mo_281107

theorem OMA.solution : type_of% @OMA.S_mo_281107.main := by
  refine ⟨1, by decide, ?_⟩
  intro r k n i B _ _ hi hir V hr
  classical
  let row (a : Fin k) (j : Fin n) : ℚ := B a j
  let M := univ.sup (fun a : Fin k => univ.sup (fun j : Fin n => (B a j).natAbs))
  let LZ := (Submodule.span ℤ (Set.range fun a : Fin k => B a) : Set (Fin n → ℤ))
  let LQ : Set (Fin n → ℤ) := {v | (fun j => (v j : ℚ)) ∈ Submodule.span ℚ (Set.range row)}
  change minimumRadius i LZ - minimumRadius i LQ ≤ 2 ^ (1 * (i + Nat.log 2 M))
  change Module.finrank ℚ (Submodule.span ℚ (Set.range row)) = r at hr
  obtain ⟨f, hf, _, hfli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range row)
  have hif : i ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range row)) := by
    rw [hr]
    exact hir
  choose ix hix using hf
  let z (a : Fin i) : Fin n → ℤ := B (ix (Fin.castLE hif a))
  have hz : LinearIndependent ℚ (fun a : Fin i => fun j => (z a j : ℚ)) := by
    have heq : (fun a : Fin i => fun j => (z a j : ℚ)) = f ∘ Fin.castLE hif := by
      funext a
      exact hix (Fin.castLE hif a)
    rw [heq]
    exact hfli.comp _ (Fin.castLE_injective hif)
  have hrad : minimumRadius i LZ ≤ M := by
    unfold minimumRadius
    apply Nat.sInf_le
    refine ⟨z, hz, fun a => ⟨?_, fun j => ?_⟩⟩
    · exact Submodule.subset_span (Set.mem_range_self (ix (Fin.castLE hif a)))
    · exact (le_sup (f := fun j : Fin n => (z a j).natAbs) (mem_univ j)).trans
        (le_sup (f := fun a : Fin k => univ.sup fun j : Fin n => (B a j).natAbs) (mem_univ (ix (Fin.castLE hif a))))
  calc
    minimumRadius i LZ - minimumRadius i LQ ≤ minimumRadius i LZ := Nat.sub_le _ _
    _ ≤ M := hrad
    _ ≤ 2 ^ (Nat.log 2 M).succ := (Nat.lt_pow_succ_log_self (by decide) M).le
    _ ≤ 2 ^ (1 * (i + Nat.log 2 M)) := by
      exact pow_le_pow_right' (by decide : (1 : ℕ) ≤ 2) (by omega)
