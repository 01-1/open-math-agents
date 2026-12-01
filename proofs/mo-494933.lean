import OMAStatements.S_mo_494933
import Mathlib
open OMA.S_mo_494933
private theorem congrP {n k} {G H : List (Edge n)} (h : G.toFinset = H.toFinset) (v : Fin k → Fin n) (e : Fin k → Edge n) : Pattern G v e ↔ Pattern H v e := by
  have hm (x : Edge n) : x ∈ G ↔ x ∈ H := by simpa using (show x ∈ G.toFinset ↔ x ∈ H.toFinset by rw [h])
  simp only [Pattern, hm]
theorem OMA.solution : type_of% @OMA.S_mo_494933.main := by
  intro n H
  let A := (List.finRange n).sublists.map List.toFinset
  have ha (x : Edge n) : x ∈ A := by
    apply List.mem_map.mpr
    refine ⟨(List.finRange n).filter (· ∈ x), List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩
    ext i
    simp
  constructor
  · intro hb
    let G := A.filter (· ∈ H)
    have he : G.toFinset = H.toFinset := by ext x; simp [G, ha]
    refine ⟨G, List.mem_filter.mpr ⟨List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩, he⟩
    apply decide_eq_true
    rintro ⟨k,hk,v,e,hp⟩
    exact hb ⟨k.val,hk,v,e,(congrP he v e).mp hp⟩
  · rintro ⟨G,hG,he⟩ ⟨k,hk,v,e,hp⟩
    have hle : k ≤ n := by simpa using Fintype.card_le_of_injective v hp.1
    exact (of_decide_eq_true (List.mem_filter.mp hG).2) ⟨⟨k,by omega⟩,hk,v,e,(congrP he v e).mpr hp⟩
