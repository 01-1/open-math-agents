import OMAStatements.S_mo_273643

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_273643.main := by
  intro M N d A hs rows
  let bad (i : Fin M) := (univ : Finset (Fin N)).filter fun j => A i j = true
  let U := rows.biUnion bad
  have hU : U.card ≤ rows.card * d :=
    card_biUnion_le_card_mul rows bad d fun i _ => hs i
  refine ⟨univ \ U, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin]
    omega
  · intro i hi j hj
    cases he : A i j
    · rfl
    · exact ((mem_sdiff.mp hj).2
        (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ j, he⟩⟩)).elim
