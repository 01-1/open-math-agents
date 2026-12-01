import OMAStatements.S_mo_172770

namespace OMA.S_mo_172770

universe u v

variable {V : Type u} {G : SimpleGraph V} {s t : V} {ι : Type v}

private theorem nonAdjacent_symm {vertices : G.Path s t → Set V} {p q : G.Path s t}
    (h : NonAdjacent vertices p q) : NonAdjacent vertices q p := by
  intro a b ha hb hab
  exact h hb ha hab.symm

private theorem packing_all_vertices :
    HasPacking (G := G) (s := s) (t := t) pathVertices ι ↔
      Subsingleton ι ∧ (Nonempty ι → G.Reachable s t) := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨?_⟩, fun ⟨i⟩ => (f i).val.reachable⟩
    intro i j
    by_contra hij
    by_cases hst : s = t
    · subst t
      apply hij
      apply f.injective
      apply Subtype.ext
      exact ((f i).property.nil_iff_eq.mpr rfl).eq_nil.trans
        ((f j).property.nil_iff_eq.mpr rfl).eq_nil.symm
    · have hn : ¬ (f j).val.Nil := SimpleGraph.Walk.not_nil_of_ne hst
      exact hf hij (f i).val.start_mem_support ((f j).val.getVert_mem_support 1)
        (SimpleGraph.Walk.adj_snd hn)
  · rintro ⟨hs, hr⟩
    let p (i : ι) : G.Path s t := Classical.choice ((hr ⟨i⟩).elim_path fun q => ⟨q⟩)
    exact ⟨⟨p, fun i j _ => hs.elim i j⟩, fun i j hij => (hij (hs.elim i j)).elim⟩

private theorem packing_iff_independent (vertices : G.Path s t → Set V) :
    HasPacking vertices ι ↔ HasIndependentSet (conflictGraph vertices) ι := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hpq ⟨_, hconflict⟩
    have hgood := hf (fun hij => hpq (congrArg f hij))
    exact hconflict.elim (fun h => h hgood) (fun h => h (nonAdjacent_symm hgood))
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    intro i j hij
    by_contra hbad
    have hpq : f i ≠ f j := fun h => hij (f.injective h)
    exact hf (Set.mem_range_self i) (Set.mem_range_self j) hpq ⟨hpq, Or.inl hbad⟩

private theorem internal_getVert (p : G.Path s t) {i : ℕ}
    (hi : 0 < i) (hl : i < p.val.length) : p.val.getVert i ∈ internalVertices p :=
  ⟨p.val.getVert_mem_support i,
    fun h => hi.ne' ((p.property.getVert_eq_start_iff hl.le).mp h),
    fun h => hl.ne ((p.property.getVert_eq_end_iff hl.le).mp h)⟩

private theorem internal_index {p : G.Path s t} {a : V} (ha : a ∈ internalVertices p) :
    ∃ i, 0 < i ∧ i < p.val.length ∧ p.val.getVert i = a := by
  obtain ⟨i, hi, hl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ha.1
  have h0 : i ≠ 0 := by
    intro h
    apply ha.2.1
    simpa [h] using hi.symm
  have hL : i ≠ p.val.length := by
    intro h
    apply ha.2.2
    simpa [h, p.val.getVert_length] using hi.symm
  exact ⟨i, Nat.pos_of_ne_zero h0, lt_of_le_of_ne hl hL, hi⟩

/-- Any interior vertex of a path of length at least three has an interior neighbor. -/
private theorem length_two_of_no_internal_neighbor {p : G.Path s t} {a : V}
    (ha : a ∈ internalVertices p)
    (h : ∀ ⦃b⦄, b ∈ internalVertices p → ¬ G.Adj a b) : p.val.length = 2 := by
  obtain ⟨i, hi, hl, he⟩ := internal_index ha
  by_contra htwo
  by_cases hfirst : i = 1
  · subst i
    have hadj := p.val.adj_getVert_succ hl
    rw [he] at hadj
    exact h (internal_getVert p (i := 2) (by decide) (by omega)) hadj
  · have hprev : i - 1 + 1 = i := by omega
    have hadj := p.val.adj_getVert_succ (i := i - 1) (by omega)
    rw [hprev, he] at hadj
    exact h (internal_getVert p (i := i - 1) (by omega) (by omega)) hadj.symm

private theorem internal_disjoint {p q : G.Path s t} (hpq : p ≠ q)
    (h : NonAdjacent internalVertices p q) :
    Disjoint (internalVertices p) (internalVertices q) := by
  apply Set.disjoint_left.mpr
  intro a ha hb
  have hp := length_two_of_no_internal_neighbor ha (by
    intro b hc hadj
    exact h hc hb hadj.symm)
  have hq := length_two_of_no_internal_neighbor hb (by
    intro b hc hadj
    exact h ha hc hadj)
  obtain ⟨i, hi, hil, hai⟩ := internal_index ha
  obtain ⟨j, hj, hjl, haj⟩ := internal_index hb
  have hi1 : i = 1 := by omega
  have hj1 : j = 1 := by omega
  subst i
  subst j
  apply hpq
  apply Subtype.ext
  apply SimpleGraph.Walk.ext_getVert_le_length (hp.trans hq.symm)
  intro k hk
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp
  · exact hai.trans haj.symm
  · exact (p.val.getVert_of_length_le hp.le).trans (q.val.getVert_of_length_le hq.le).symm

private theorem extension_adj_original (G : SimpleGraph V) (a b : V) :
    (terminalExtension G).Adj (Sum.inl a) (Sum.inl b) ↔ G.Adj a b := by
  change (Sum.inl a : V ⊕ Bool) ≠ Sum.inl b ∧ (G.Adj a b ∨ G.Adj b a) ↔ G.Adj a b
  exact ⟨fun h => h.2.elim id (fun hba => hba.symm),
    fun h => ⟨fun he => h.ne (Sum.inl.inj he), Or.inl h⟩⟩

private theorem extension_adj_terminal (G : SimpleGraph V) (b : Bool) (a : V) :
    (terminalExtension G).Adj (Sum.inr b) (Sum.inl a) := by
  simp [terminalExtension]

private def through (G : SimpleGraph V) (a : V) :
    (terminalExtension G).Path (Sum.inr false) (Sum.inr true) := by
  refine ⟨.cons (extension_adj_terminal G false a)
    (.cons (extension_adj_terminal G true a).symm .nil), ?_⟩
  apply SimpleGraph.Walk.IsPath.mk'
  simp

private theorem through_injective (G : SimpleGraph V) : Function.Injective (through G) := by
  intro a b h
  exact Sum.inl.inj (congrArg (fun p => p.val.snd) h)

private theorem through_internal (G : SimpleGraph V) (a : V) {x : V ⊕ Bool} :
    x ∈ internalVertices (through G a) ↔ x = Sum.inl a := by
  rcases x with x | x
  · simp [through, internalVertices]
  · cases x <;> simp [internalVertices]

private theorem exists_original_internal {G : SimpleGraph V}
    (p : (terminalExtension G).Path (Sum.inr false) (Sum.inr true)) :
    ∃ a : V, Sum.inl a ∈ internalVertices p := by
  have hn : ¬ p.val.Nil := SimpleGraph.Walk.not_nil_of_ne (by simp)
  have ha := SimpleGraph.Walk.adj_snd hn
  generalize he : p.val.snd = x at ha
  rcases x with a | b
  · exact ⟨a, he ▸ p.val.getVert_mem_support 1, by simp, by simp⟩
  · simp [terminalExtension] at ha

private theorem independent_iff_extension_packing (G : SimpleGraph V) :
    HasIndependentSet G ι ↔
      HasPacking (G := terminalExtension G) (s := Sum.inr false) (t := Sum.inr true)
        internalVertices ι := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨fun i => through G (f i), (through_injective G).comp f.injective⟩, ?_⟩
    intro i j hij a b ha hb hadj
    obtain rfl := (through_internal G (f i)).mp ha
    obtain rfl := (through_internal G (f j)).mp hb
    exact hf (Set.mem_range_self i) (Set.mem_range_self j)
      (fun h => hij (f.injective h)) ((extension_adj_original G _ _).mp hadj)
  · rintro ⟨f, hf⟩
    let a (i : ι) : V := Classical.choose (exists_original_internal (f i))
    have ha (i : ι) : Sum.inl (a i) ∈ internalVertices (f i) :=
      Classical.choose_spec (exists_original_internal (f i))
    have hai : Function.Injective a := by
      intro i j he
      by_contra hij
      have hd := internal_disjoint (fun h => hij (f.injective h)) (hf hij)
      exact Set.disjoint_left.mp hd (ha i) (by rw [he]; exact ha j)
    refine ⟨⟨a, hai⟩, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hn hadj
    exact hf (fun h => hn (congrArg a h)) (ha i) (ha j)
      ((extension_adj_original G _ _).mpr hadj)

end OMA.S_mo_172770

open OMA.S_mo_172770 in
theorem OMA.solution : type_of% @OMA.S_mo_172770.main :=
  ⟨fun _ _ _ _ _ => packing_all_vertices,
    fun _ _ _ _ => ⟨fun _ _ => internal_disjoint, fun _ => packing_iff_independent _⟩,
    fun _ G _ => independent_iff_extension_packing G⟩
