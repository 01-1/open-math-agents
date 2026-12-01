import OMAStatements.S_mo_292165
import Mathlib

open Finset Relation OMA.S_mo_292165

theorem OMA.solution : type_of% @OMA.S_mo_292165.main := by
  intro V _ _ A _ hacyc
  have trans_inst : Trans (TransGen A) (TransGen A) (TransGen A) := ⟨TransGen.trans⟩
  have pw : ∀ p : List V, p.IsChain A → p.Pairwise (TransGen A) := by
    intro p hp
    exact List.isChain_iff_pairwise.1 (hp.imp fun a b h => TransGen.single h)
  have nodup : ∀ p : List V, p.IsChain A → p.Nodup := by
    intro p hp
    show List.Pairwise (· ≠ ·) p
    refine (pw p hp).imp ?_
    intro a b h heq
    subst heq
    exact hacyc a h
  have memTable : ∀ p : List V, p ∈ pathTable A ↔ Path A p := by
    intro p
    constructor
    · intro hp
      simp only [pathTable, Finset.mem_filter] at hp
      exact hp.2
    · rintro ⟨hne, hnd, hch⟩
      simp only [pathTable, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_Icc, Finset.mem_univ, true_and]
      refine ⟨⟨p.length, ⟨?_, hnd.length_le_card⟩, p.get, List.ofFn_get p⟩, hne, hnd, hch⟩
      exact List.length_pos_iff.2 hne
  have extend : ∀ p : List V, Path A p → ∃ q ∈ maximalPaths A, p <:+: q := by
    intro p hp
    classical
    set S := (pathTable A).filter (fun q => p <:+: q) with hS
    have hpS : p ∈ S := Finset.mem_filter.2 ⟨(memTable p).2 hp, List.infix_refl p⟩
    obtain ⟨q, hqS, hqmax⟩ := Finset.exists_max_image S List.length ⟨p, hpS⟩
    obtain ⟨hqT, hpq⟩ := Finset.mem_filter.1 hqS
    refine ⟨q, ?_, hpq⟩
    simp only [maximalPaths, Finset.mem_filter]
    refine ⟨hqT, fun q' hq' hqq' => hqmax q' (Finset.mem_filter.2 ⟨hq', hpq.trans hqq'⟩)⟩
  have maxProp : ∀ q ∈ maximalPaths A, MaximalPath A q := by
    intro q hq
    simp only [maximalPaths, Finset.mem_filter] at hq
    exact ⟨(memTable q).1 hq.1, fun q' hq' hinf => hq.2 q' ((memTable q').2 hq') hinf⟩
  have pairsMono : ∀ p q : List V, p <:+: q → pathPairs p ⊆ pathPairs q := by
    intro p q h
    apply Finset.powersetCard_mono
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact h.subset hx
  -- Part 1
  have part1 : ∀ e, e ∈ dependentPairs A ↔ Dependent A e := by
    intro e
    constructor
    · intro he
      simp only [dependentPairs, Finset.mem_biUnion] at he
      obtain ⟨p, hp, he⟩ := he
      obtain ⟨-, hnd, hch⟩ := (memTable p).1 hp
      rw [pathPairs, Finset.mem_powersetCard] at he
      obtain ⟨hsub, hcard⟩ := he
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hcard
      refine ⟨x, y, hxy, rfl, ?_⟩
      have hx : x ∈ p := List.mem_toFinset.1 (hsub (Finset.mem_insert_self _ _))
      have hy : y ∈ p := List.mem_toFinset.1 (hsub (by simp))
      have hsym : Std.Symm (fun a b => TransGen A a b ∨ TransGen A b a) :=
        ⟨fun a b h => h.symm⟩
      have hpw2 : p.Pairwise (fun a b => TransGen A a b ∨ TransGen A b a) :=
        (pw p hch).imp (fun h => Or.inl h)
      exact List.Pairwise.forall (R := fun a b => TransGen A a b ∨ TransGen A b a) hpw2 hx hy hxy
    · rintro ⟨x, y, hxy, rfl, hrel⟩
      have key : ∀ a b : V, a ≠ b → TransGen A a b → {a, b} ∈ dependentPairs A := by
        intro a b hab h
        obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen h.to_reflTransGen
        have hpath : Path A (a :: l) := ⟨List.cons_ne_nil _ _, nodup _ hl, hl⟩
        simp only [dependentPairs, Finset.mem_biUnion]
        refine ⟨a :: l, (memTable _).2 hpath, ?_⟩
        rw [pathPairs, Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair hab⟩
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [List.mem_toFinset]
        rcases hz with rfl | rfl
        · exact List.mem_cons_self
        · rw [← hlast]
          exact List.getLast_mem _
      rcases hrel with h | h
      · exact key x y hxy h
      · rw [Finset.pair_comm]
        exact key y x hxy.symm h
  -- Covering by hyperedges
  have coverOf : ∀ e ∈ dependentPairs A, ∃ q ∈ maximalPaths A, e ∈ pathPairs q := by
    intro e he
    simp only [dependentPairs, Finset.mem_biUnion] at he
    obtain ⟨p, hp, hep⟩ := he
    obtain ⟨q, hq, hpq⟩ := extend p ((memTable p).1 hp)
    exact ⟨q, hq, pairsMono p q hpq hep⟩
  have hallCover : hyperedges A ∈ edgeCovers A := by
    simp only [edgeCovers, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨subset_refl _, fun e he => ?_⟩
    obtain ⟨q, hq, heq⟩ := coverOf e he
    rw [Finset.mem_biUnion]
    exact ⟨pathPairs q, Finset.mem_image.2 ⟨q, hq, rfl⟩, heq⟩
  refine ⟨part1, ?_, ?_⟩
  · obtain ⟨C, hC, hCmin⟩ := Finset.exists_min_image (edgeCovers A) Finset.card ⟨_, hallCover⟩
    refine ⟨C, ?_⟩
    simp only [minimumEdgeCovers, Finset.mem_filter]
    exact ⟨hC, hCmin⟩
  · intro C hC
    simp only [minimumEdgeCovers, Finset.mem_filter] at hC
    obtain ⟨hCcov, hCmin⟩ := hC
    have hCcov' := hCcov
    simp only [edgeCovers, Finset.mem_filter, Finset.mem_powerset] at hCcov'
    obtain ⟨hCsub, hCcover⟩ := hCcov'
    have hchoose : ∀ i : (↑C : Set (Finset (Finset V))),
        ∃ q, q ∈ maximalPaths A ∧ pathPairs q = i.1 := by
      intro i
      obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 (hCsub i.2)
      exact ⟨q, hq, hqe⟩
    choose P hPmax hPpairs using hchoose
    refine ⟨P, fun i => ⟨maxProp _ (hPmax i), hPpairs i⟩, ⟨fun i => (maxProp _ (hPmax i)).1, ?_⟩, ?_⟩
    · intro e he
      have he' := hCcover ((part1 e).2 he)
      rw [Finset.mem_biUnion] at he'
      obtain ⟨h, hhC, heh⟩ := he'
      refine ⟨⟨h, hhC⟩, ?_⟩
      have : e ∈ pathPairs (P ⟨h, hhC⟩) := by rw [hPpairs]; exact heh
      rw [pathPairs, Finset.mem_powersetCard] at this
      exact this.1
    · intro m Q hQ
      obtain ⟨hQpath, hQcov⟩ := hQ
      have hext : ∀ j, ∃ q, q ∈ maximalPaths A ∧ Q j <:+: q := fun j => by
        obtain ⟨q, hq, h⟩ := extend (Q j) (hQpath j)
        exact ⟨q, hq, h⟩
      choose q hqmax hqinf using hext
      set D := (Finset.univ : Finset (Fin m)).image (fun j => pathPairs (q j)) with hD
      have hDcov : D ∈ edgeCovers A := by
        simp only [edgeCovers, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, fun e he => ?_⟩
        · intro h hh
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hh
          exact Finset.mem_image.2 ⟨q j, hqmax j, rfl⟩
        · have hdep := (part1 e).1 he
          obtain ⟨j, hj⟩ := hQcov e hdep
          obtain ⟨x, y, hxy, rfl, -⟩ := hdep
          rw [Finset.mem_biUnion]
          refine ⟨pathPairs (q j), Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
          show {x, y} ∈ pathPairs (q j)
          rw [pathPairs, Finset.mem_powersetCard]
          refine ⟨fun z hz => ?_, Finset.card_pair hxy⟩
          have := hj hz
          rw [List.mem_toFinset] at this ⊢
          exact (hqinf j).subset this
      calc C.card ≤ D.card := hCmin D hDcov
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := by simp
