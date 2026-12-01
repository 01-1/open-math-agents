import OMAStatements.S_mo_403044
import Mathlib
open OMA.S_mo_403044
private abbrev K := ZMod 2
private abbrev C := Multiplicative (Fin 3)
private def a : C → K := fun i => ![1,1,0] i.toAdd
private def b : C → K := fun i => ![0,1,1] i.toAdd
private def line (v : C → K) := Submodule.span K {v}
private lemma memline (v x : C → K) : x ∈ line v ↔ x = 0 ∨ x = v := by
  rw [line, Submodule.mem_span_singleton]; constructor
  · rintro ⟨c,rfl⟩; fin_cases c
    · exact Or.inl (zero_smul K v)
    · exact Or.inr (one_smul K v)
  · rintro (rfl|rfl); exact ⟨0, zero_smul ..⟩; exact ⟨1, one_smul ..⟩
private lemma adec (x : C → K) : x ∈ aug K C ↔ x = 0 ∨ x = a ∨ x = b ∨ x = a+b := by
  change (∑ i, x i = 0) ↔ _
  revert x; decide
private def P (M : Submodule K (C → K)) := ∃! x : M, x ≠ 0
private lemma transP {A B : Submodule K (C → K)} (e : A ≃ₗ[K] B) (h : P A) : P B := by
  obtain ⟨x,hx,hu⟩ := h
  refine ⟨e x, by simpa using hx, ?_⟩
  intro y hy; rw [← e.apply_symm_apply y, hu (e.symm y) (by simpa using hy)]
private lemma pline (v : C → K) (hv : v ≠ 0) : P (line v) := by
  refine ⟨⟨v,(memline ..).2 (Or.inr rfl)⟩, fun h => hv (congrArg Subtype.val h), ?_⟩
  intro y hy; rcases (memline ..).1 y.property with h|h
  · exact (hy (Subtype.ext h)).elim
  · exact Subtype.ext h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403044.main) := by
  intro h
  have hu : IsUnit (Fintype.card C : K) := by
    have hc : (Fintype.card C : K) = 1 := by decide
    simpa [hc]
  let M : Fin 2 → Submodule K (C → K) := ![line a,line b]
  have ha : a ∈ M 0 := (memline ..).2 (Or.inr rfl)
  have hb : b ∈ M 1 := (memline ..).2 (Or.inr rfl)
  have hex : iSupIndep M ∧ iSup M = aug K C ∧ ∀ i, P (M i) := by
    refine ⟨(iSupIndep_pair (i := (0 : Fin 2)) (j := 1) (by decide) (by decide)).2 ?_, le_antisymm ?_ ?_, ?_⟩
    · apply Submodule.disjoint_def.2; intro x hx hy
      rcases (memline a x).1 hx with h|rfl; exact h
      rcases (memline b a).1 hy with h|h; exact h; exact ((by decide : a ≠ b) h).elim
    · apply iSup_le; intro i x hx; apply (adec x).2; fin_cases i
      · rcases (memline a x).1 hx with h|h <;> tauto
      · rcases (memline b x).1 hx with h|h <;> tauto
    · intro x hx; have h1 := le_iSup M 0 ha; have h2 := le_iSup M 1 hb
      rcases (adec x).1 hx with rfl|rfl|rfl|rfl
      · exact (iSup M).zero_mem
      · exact h1
      · exact h2
      · exact (iSup M).add_mem h1 h2
    · intro i; fin_cases i; exact pline a (by decide); exact pline b (by decide)
  obtain ⟨N,_,hs,hp⟩ := h K C hu 2 P (by intro A B ⟨e⟩; exact ⟨transP e, transP e.symm⟩) ⟨M,hex⟩
  obtain ⟨⟨x,hx,uniq⟩,hsb⟩ := hp 0
  let g : C := Multiplicative.ofAdd 1
  let y : N 0 := ⟨fun i => x.val (g⁻¹ * i),hsb g x.val x.property⟩
  have hy : y ≠ 0 := by
    intro he; apply hx; apply Subtype.ext; funext i; simpa [y] using congrFun (congrArg Subtype.val he) (g*i)
  have hh := congrArg Subtype.val (uniq y hy)
  have haug : x.val ∈ aug K C := hs ▸ le_iSup N 0 x.property
  have hc : ∀ z : C → K, (∑ i, z i) = 0 → (fun i => z (g⁻¹ * i)) = z → z = 0 := by dsimp [g]; decide
  exact hx (Subtype.ext (hc x.val haug hh))
