import OMAStatements.S_mo_412664

namespace OMA.X_mo_412664

open OMA.S_mo_412664

private theorem suffix_bound {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f) (k : ℕ)
    (hk : k < m) : (f ⟨m - 1 - k, by omega⟩).val + k < n := by
  induction k with
  | zero => exact (f ⟨m - 1, by omega⟩).isLt
  | succ k ih =>
    have hp := ih (by omega)
    have hlt : f ⟨m - 1 - (k + 1), by omega⟩ < f ⟨m - 1 - k, by omega⟩ :=
      hf (Fin.mk_lt_mk.mpr (by omega))
    exact (by change _ < _ at hlt; omega)

private theorem prec_of_subset {n : ℕ} {x y : Finset (Fin n)} (h : x ⊆ y) : prec x y := by
  refine ⟨Finset.card_le_card h, ?_⟩
  let f (i : Fin x.card) : Fin y.card :=
    (y.orderIsoOfFin rfl).symm ⟨x.orderEmbOfFin rfl i, h (x.orderEmbOfFin_mem rfl i)⟩
  have hfe (i : Fin x.card) : y.orderEmbOfFin rfl (f i) = x.orderEmbOfFin rfl i :=
    congrArg Subtype.val ((y.orderIsoOfFin rfl).apply_symm_apply _)
  have hf : StrictMono f := by
    intro i j hij
    apply (y.orderEmbOfFin rfl).strictMono.lt_iff_lt.mp
    rw [hfe, hfe]
    exact (x.orderEmbOfFin rfl).strictMono hij
  intro k hx hy
  rw [← hfe]
  apply (y.orderEmbOfFin rfl).monotone
  change (f ⟨x.card - 1 - k, _⟩).val ≤ y.card - 1 - k
  have hb := suffix_bound hf k hx
  omega

end OMA.X_mo_412664

open OMA.X_mo_412664 in
theorem OMA.solution : type_of% @OMA.S_mo_412664.main := by
  intro n A hA
  have hB : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) :=
    fun _ ha _ hb hne hsub => hA ha hb hne (prec_of_subset hsub)
  simpa using hB.sperner
