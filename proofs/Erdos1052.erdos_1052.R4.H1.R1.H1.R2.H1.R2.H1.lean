import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H1_R2
import Mathlib

/-! Alternating path-independent-set extraction on strictly decreasing maps over finite sets. -/

private lemma path_indep (f : ℕ → ℕ) : ∀ U : Finset ℕ,
    (∀ p ∈ U, f p < p) → Set.InjOn f (U : Set ℕ) →
    ∃ T ⊆ U, Disjoint T (T.image f) ∧ U.card ≤ 2 * T.card := by
  classical
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hlt hinj
    rcases U.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp, by simp⟩
    let m := U.max' hne
    have hmU : m ∈ U := Finset.max'_mem U hne
    let U' := (U.erase m).erase (f m)
    have hsub : U' ⊆ U := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hssub : U' ⊂ U :=
      (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hmU)
    obtain ⟨T, hTU', hdis, hcard⟩ := ih U' hssub
      (fun p hp => hlt p (hsub hp)) (hinj.mono fun _ hp => hsub hp)
    have hmT : m ∉ T := fun h =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hTU' h))).1 rfl
    have hfmT : f m ∉ T := fun h => (Finset.mem_erase.mp (hTU' h)).1 rfl
    have hTU : insert m T ⊆ U := Finset.insert_subset hmU (hTU'.trans hsub)
    refine ⟨insert m T, hTU, ?_, ?_⟩
    · rw [Finset.image_insert, Finset.disjoint_left]
      intro x hx hxi
      rcases Finset.mem_insert.mp hxi with rfl | hxim
      · rcases Finset.mem_insert.mp hx with hfm | hxT
        · exact (hlt m hmU).ne hfm
        · exact hfmT hxT
      · obtain ⟨y, hyT, rfl⟩ := Finset.mem_image.mp hxim
        have hyU : y ∈ U := hsub (hTU' hyT)
        rcases Finset.mem_insert.mp hx with hfy | hxT
        · have h1 := hlt y hyU
          have h2 := Finset.le_max' U y hyU
          change y ≤ m at h2
          omega
        · exact Finset.disjoint_left.mp hdis hxT hxim
    · have hc1 := Finset.card_erase_add_one hmU
      have hc2 : (U.erase m).card ≤ U'.card + 1 := by
        dsimp only [U']
        by_cases hfm : f m ∈ U.erase m
        · have := Finset.card_erase_add_one hfm
          omega
        · rw [Finset.erase_eq_of_notMem hfm]
          omega
      rw [Finset.card_insert_of_notMem hmT]
      omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H1_R2.H1 := by
  classical
  intro S f hlt
  let I := S.image f
  let g : ℕ → ℕ := fun y => if h : ∃ p ∈ S, f p = y then Classical.choose h else 0
  have hg : ∀ y ∈ I, g y ∈ S ∧ f (g y) = y := by
    intro y hy
    have hex : ∃ p ∈ S, f p = y := Finset.mem_image.mp hy
    dsimp only [g]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  let U := I.image g
  have hUS : U ⊆ S := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
    exact (hg y hy).1
  have hinj_g : Set.InjOn g (I : Set ℕ) := by
    intro y1 hy1 y2 hy2 heq
    have e1 := (hg y1 hy1).2
    have e2 := (hg y2 hy2).2
    rw [← e1, ← e2, heq]
  have hinj_f : Set.InjOn f (U : Set ℕ) := by
    intro p1 hp1 p2 hp2 heq
    obtain ⟨y1, hy1, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨y2, hy2, rfl⟩ := Finset.mem_image.mp hp2
    have hy : y1 = y2 := by rw [← (hg y1 hy1).2, ← (hg y2 hy2).2, heq]
    rw [hy]
  obtain ⟨T, hTU, hdis, hcard⟩ := path_indep f U (fun p hp => hlt p (hUS hp)) hinj_f
  refine ⟨T, hTU.trans hUS, hinj_f.mono fun _ hp => hTU hp, hdis, ?_⟩
  have hUcard : U.card = I.card := Finset.card_image_of_injOn hinj_g
  dsimp only [I] at hUcard
  omega
