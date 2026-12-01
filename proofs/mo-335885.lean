import OMAStatements.S_mo_335885
import Mathlib
open OMA.S_mo_335885
private theorem core {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (h : ∀ c : ℕ → Submodule R M, Antitone c → ∃ n, ∀ i ≥ n, Nonempty (c n ≃ₗ[R] c i)) (Q : Submodule R M) (hq : Q ≠ ⊥) : ∃ P ≤ Q, IsoSimple P := by
  classical
  by_contra! hn
  let T := {P : Submodule R M // P ≤ Q ∧ P ≠ ⊥}
  have step (P : T) : ∃ U : T, U.val ≤ P.val ∧ ¬ Nonempty (U.val ≃ₗ[R] P.val) := by
    by_contra hh
    apply hn P.val P.property.1
    refine ⟨P.property.2, fun U hu hnz => ?_⟩
    by_contra he
    exact hh ⟨⟨U, hu.trans P.property.1, hnz⟩, hu, he⟩
  choose f hf he using step
  let c : ℕ → T := Nat.rec ⟨Q, le_rfl, hq⟩ (fun _ P => f P)
  obtain ⟨n, hh⟩ := h (fun i => (c i).val) (antitone_nat_of_succ_le (fun i => hf (c i)))
  exact he (c n) ((hh (n+1) (by omega)).map LinearEquiv.symm)
theorem OMA.solution : type_of% @OMA.S_mo_335885.main := by
  intro R M _ _ _ h
  classical
  let A : Set (Set (Submodule R M)) := {S | (∀ P ∈ S, IsoSimple P) ∧ sSupIndep S}
  have hc : ∀ c ⊆ A, IsChain (· ⊆ ·) c → ∃ ub ∈ A, ∀ s ∈ c, s ⊆ ub := by
    intro c hca hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro P ⟨s, hs, hp⟩; exact (hca hs).1 P hp
    · rintro P ⟨s, hs, hp⟩
      let F := fun t : Set (Submodule R M) => sSup (t \ {P})
      have monoF : Monotone F := fun _ _ h => sSup_le_sSup (Set.sdiff_subset_sdiff_left h)
      have hd : DirectedOn (· ≤ ·) (F '' c) := by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        obtain ⟨w, hw, huw, hvw⟩ := hch.directedOn u hu v hv
        exact ⟨F w, ⟨w, hw, rfl⟩, monoF huw, monoF hvw⟩
      have hle : sSup ((⋃₀ c) \ {P}) ≤ sSup (F '' c) := by
        apply sSup_le
        rintro U ⟨⟨t, ht, hut⟩, hne⟩
        exact (le_sSup (s := t \ {P}) ⟨hut,hne⟩).trans (le_sSup (Set.mem_image_of_mem F ht))
      apply Submodule.disjoint_def.mpr
      intro x hx hy
      obtain ⟨_, ⟨t, ht, rfl⟩, hxt⟩ := (Submodule.mem_sSup_of_directed ⟨_, Set.mem_image_of_mem F hs⟩ hd).mp (hle hy)
      obtain ⟨w, hw, hsw, htw⟩ := hch.directedOn s hs t ht
      exact Submodule.disjoint_def.mp ((hca hw).2 (hsw hp)) x hx (monoF htw hxt)
  obtain ⟨S, hs⟩ := zorn_subset A hc
  refine ⟨S, hs.prop.1, hs.prop.2, ?_⟩
  intro Q hd
  by_contra hn
  obtain ⟨P, hp, hi⟩ := core h Q hn
  have hd' := hd.mono_left hp
  have hins : insert P S ∈ A := by
    constructor
    · intro U hu; rcases hu with rfl | hu; exact hi; exact hs.prop.1 U hu
    · intro U hu
      rcases hu with rfl | hu
      · apply hd'.mono_right (sSup_le_sSup ?_)
        intro X hx; exact (Set.mem_insert_iff.mp hx.1).resolve_left hx.2
      · apply Submodule.disjoint_def.mpr
        intro x hx hy
        have hle : sSup (insert P S \ {U}) ≤ P ⊔ sSup (S \ {U}) := by
          apply sSup_le
          rintro V ⟨hV, hne⟩
          rcases hV with rfl | hV
          · exact le_sup_left
          · exact (le_sSup (s := S \ {U}) ⟨hV,hne⟩).trans le_sup_right
        obtain ⟨p, hpp, y, hyy, he⟩ := Submodule.mem_sup.mp (hle hy)
        have hsub : sSup (S \ {U}) ≤ sSup S := sSup_le_sSup Set.sdiff_subset
        have hyS := hsub hyy
        have hxS : x ∈ sSup S := le_sSup hu hx
        have hpS : p ∈ sSup S := by simpa [← he] using (sSup S).sub_mem hxS hyS
        have hp0 := Submodule.disjoint_def.mp hd' p hpp hpS
        have hyx : y = x := by simpa [hp0] using he
        exact Submodule.disjoint_def.mp (hs.prop.2 hu) x hx (hyx ▸ hyy)
  have hm := hs.eq_of_le hins (Set.subset_insert P S)
  have hpS : P ∈ S := hm ▸ Set.mem_insert P S
  exact hi.1 (disjoint_self.mp (hd'.mono_right (le_sSup hpS)))
