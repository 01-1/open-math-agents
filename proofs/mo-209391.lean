import OMAStatements.S_mo_209391
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209391.main := by
  intro X _ D hlt hd e
  let f : X → X := Subtype.val ∘ e
  have he : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  have hr : Set.range f = D := by
    change Set.range (Subtype.val ∘ e) = D
    rw [e.surjective.range_comp]
    exact Subtype.range_coe
  have hf : DenseRange f := by change Dense (Set.range f); rwa [hr]
  have hi (n : ℕ) : Topology.IsEmbedding f^[n] ∧ DenseRange f^[n] := by
    induction n with
    | zero => exact ⟨Topology.IsEmbedding.id, Function.surjective_id.denseRange⟩
    | succ n ih => rw [Function.iterate_succ]; exact ⟨ih.1.comp he, ih.2.comp hf ih.1.continuous⟩
  constructor
  · refine ⟨fun n => Set.range f^[n], Set.range_id, ?_, ?_⟩
    · simpa using hr
    · intro n
      refine ⟨?_, (hi n).2, ⟨(hi n).1.toHomeomorph⟩⟩
      change Set.range (f^[n.succ]) ⊂ Set.range (f^[n])
      rw [Function.iterate_succ]
      have hsub : Set.range (f^[n] ∘ f) ⊆ Set.range f^[n] := by rintro _ ⟨x, rfl⟩; exact ⟨f x, rfl⟩
      apply (Set.ssubset_iff_of_subset hsub).2
      obtain ⟨x, _, hx⟩ := (Set.ssubset_iff_of_subset (Set.subset_univ D)).1 hlt
      refine ⟨f^[n] x, ⟨x, rfl⟩, ?_⟩
      rintro ⟨y, hy⟩
      have hxy : f y = x := (hi n).1.injective hy
      apply hx
      rw [← hr, ← hxy]
      exact ⟨y, rfl⟩
  constructor
  · intro hcompact
    have hc : IsCompact D := isCompact_iff_compactSpace.mpr e.compactSpace
    have hn : ¬ IsClosed D := fun h => hlt.ne (h.closure_eq.symm.trans hd.closure_eq)
    exact ⟨hc, hn, fun ht => hn hc.isClosed⟩
  · intro ht U hU ⟨x, hx, hx'⟩ hfin
    have ho : IsOpen (U \ (U ∩ D)) := hU.sdiff hfin.isClosed
    obtain ⟨y, ⟨hyU, hyNot⟩, hyD⟩ := hd.inter_open_nonempty _ ho ⟨x, hx, fun h => hx' h.2⟩
    exact hyNot ⟨hyU, hyD⟩
