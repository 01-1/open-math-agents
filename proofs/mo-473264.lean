import OMAStatements.S_mo_473264

namespace OMA.P_mo_473264

open OMA.S_mo_473264

/-- Control: the cell holding the entry `x` in `σ t` is the cell holding `σ⁻¹ x` in `t`. -/
theorem ctrl_cell {μ : YoungDiagram} {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : Tableau μ n)
    (x : Fin n) : cellOf (actOn σ t) x = cellOf t (σ.symm x) := rfl

/-- Control: the entry of `σ t` in a cell `c` is `σ` of the entry of `t` in `c`. -/
theorem ctrl_act {μ : YoungDiagram} {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : Tableau μ n)
    (c : {c : ℕ × ℕ // c ∈ μ}) : actOn σ t c = σ (t c) := rfl

/-- An entry lying in column `k` sits in a cell `(i, k)` of the diagram, so `i < colLen k`. -/
theorem rowOf_lt_colLen {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (x : Fin n) :
    rowOf t x < μ.colLen (colOf t x) := by
  have h : cellOf t x ∈ μ := (t.symm x).2
  exact (YoungDiagram.mem_iff_lt_colLen (i := (cellOf t x).1) (j := (cellOf t x).2)).mp h

/-- A column stabilizer element `σ` and its inverse keep every column's entry set. -/
theorem symm_mem_column {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (σ : Equiv.Perm (Fin n))
    (hσ : σ ∈ colStab t) (k : ℕ) (a : Fin n) (ha : a ∈ column t k) : σ.symm a ∈ column t k := by
  have h : (column t k).image σ = column t k := hσ k
  rw [← h] at ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
  simpa using hy

/-- The entry of `t` in the cell `c` lies in the column of `c`. -/
theorem mem_column_apply {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n)
    (c : {c : ℕ × ℕ // c ∈ μ}) : t c ∈ column t c.1.2 :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [colOf, cellOf]⟩

/-- Column `j` has at least `colLen j` entries. -/
theorem colLen_le_card {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (j : ℕ) :
    μ.colLen j ≤ (column t j).card := by
  have h : (Finset.range (μ.colLen j)).card ≤ (column t j).card := by
    apply Finset.card_le_card_of_surjOn (rowOf t)
    intro i hi
    have hi' : i < μ.colLen j := by simpa using hi
    refine ⟨t ⟨(i, j), YoungDiagram.mem_iff_lt_colLen.mpr hi'⟩, ?_, ?_⟩
    · rw [Finset.mem_coe]
      exact mem_column_apply t ⟨(i, j), YoungDiagram.mem_iff_lt_colLen.mpr hi'⟩
    · simp [rowOf, cellOf]
  simpa using h

/-- An entry of column `k ≥ j` of `t` sits, in `σ t`, in one of the first `colLen j` rows. -/
theorem row_lt {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (σ : Equiv.Perm (Fin n))
    (hσ : σ ∈ colStab t) (j k : ℕ) (hk : j ≤ k) (a : Fin n) (ha : a ∈ column t k) :
    rowOf (actOn σ t) a < μ.colLen j := by
  have h1 : σ.symm a ∈ column t k := symm_mem_column t σ hσ k a ha
  have h3 : colOf t (σ.symm a) = k := (Finset.mem_filter.mp h1).2
  have h2 := rowOf_lt_colLen t (σ.symm a)
  rw [h3] at h2
  exact lt_of_lt_of_le h2 (μ.colLen_anti j k hk)

/-- Control: every Young diagram has a tableau. -/
theorem exists_tableau (μ : YoungDiagram) : ∃ n : ℕ, Nonempty (Tableau μ n) := by
  classical
  let inst : Fintype {c : ℕ × ℕ // c ∈ μ} :=
    Fintype.ofFinset μ.cells (fun c => YoungDiagram.mem_cells c)
  exact ⟨_, ⟨Fintype.equivFin _⟩⟩

/-- Control (non-vacuity): the hypotheses of the claim are satisfiable, already for the one-row
diagram with two cells. -/
theorem ctrl_hyp_sat :
    ∃ (μ : YoungDiagram) (n : ℕ) (t : Tableau μ n) (j : ℕ) (A B : Finset (Fin n)),
      A ⊆ column t j ∧ B ⊆ column t (j + 1) ∧ (column t j).card < (A ∪ B).card := by
  let μ : YoungDiagram := YoungDiagram.ofRowLens [2] (by decide)
  have h01 : ((0, 1) : ℕ × ℕ) ∈ μ := YoungDiagram.mem_ofRowLens.mpr ⟨by simp, by simp⟩
  obtain ⟨n, ⟨t⟩⟩ := exists_tableau μ
  refine ⟨μ, n, t, 0, column t 0, {t ⟨(0, 1), h01⟩}, subset_rfl, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact mem_column_apply t ⟨(0, 1), h01⟩
  · have hd : Disjoint (column t 0) {t ⟨(0, 1), h01⟩} := by
      rw [Finset.disjoint_singleton_right]
      intro h
      have h' : colOf t (t ⟨(0, 1), h01⟩) = 0 := (Finset.mem_filter.mp h).2
      simp [colOf, cellOf] at h'
    rw [Finset.card_union_of_disjoint hd]
    simp

end OMA.P_mo_473264

open OMA.S_mo_473264 OMA.P_mo_473264

theorem OMA.solution : type_of% @OMA.S_mo_473264.main := by
  intro μ n t j A B hA hB hcard σ hσ
  have hmaps : Set.MapsTo (rowOf (actOn σ t)) (↑(A ∪ B) : Set (Fin n))
      (↑(Finset.range (μ.colLen j)) : Set ℕ) := by
    intro a ha
    rw [Finset.mem_coe, Finset.mem_range]
    rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with haA | haB
    · exact row_lt t σ hσ j j le_rfl a (hA haA)
    · exact row_lt t σ hσ j (j + 1) (Nat.le_succ j) a (hB haB)
  exact Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simpa using lt_of_le_of_lt (colLen_le_card t j) hcard) hmaps
