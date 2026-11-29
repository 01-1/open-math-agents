import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R2
import Mathlib

/-!
# Moore bounds for 4-regular graphs of girth at least 5

Every nonempty 4-regular triangle-free graph with no 4-cycle has at least 17
vertices: the four neighbours of a vertex have disjoint 3-vertex second
neighbourhoods. If the graph also has no 5-cycle, the same count from an edge
gives at least 26 vertices.

Those two bounds are proved here. The existence of a cycle of length `2 ^ k`
with `k ≥ 3` stays open, split into graphs that contain a 5-cycle and graphs
that do not. Neither hypothesis is the Erdős–Gyárfás conjecture.

Lease: 4f9b4760-2314-4418-882f-0a06ca79565f
Agent: cursor
Model: grok-4.7
Credit: BobAlex1234
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1

open SimpleGraph Finset

/-- A 4-regular triangle-free C4-free graph that contains a 5-cycle, on at least
17 vertices, has a cycle of length `2 ^ k` for some `k ≥ 3`. -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    cycleGraph 5 ⊑ H →
    17 ≤ Fintype.card W →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- A 4-regular triangle-free C4-free graph with no 5-cycle, on at least 26
vertices, has a cycle of length `2 ^ k` for some `k ≥ 3`. -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    ¬ cycleGraph 5 ⊑ H →
    26 ≤ Fintype.card W →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

lemma copy_five {W : Type} (H : SimpleGraph W) (a b c d e : W)
    (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj c d) (h4 : H.Adj d e) (h5 : H.Adj e a)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) : cycleGraph 5 ⊑ H := by
  apply OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2.copy_of_periodic H 5 (by omega)
    (fun n => if n % 5 = 0 then a else if n % 5 = 1 then b else if n % 5 = 2 then c
      else if n % 5 = 3 then d else e)
  · intro n
    simp only [Nat.add_mod_right]
  · intro n
    have hen : (n + 1) % 5 = (n % 5 + 1) % 5 := by omega
    obtain h | h | h | h | h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
      omega
    all_goals simp [hen, h, h1, h2, h3, h4, h5]
  · intro i j hi hj hij
    interval_cases i <;> interval_cases j <;> simp at hij ⊢ <;> simp_all [eq_comm]

lemma girth5_card_ge_17 {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hne : Nonempty W) (hdeg : ∀ v, H.degree v = 4)
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htf : ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) : 17 ≤ Fintype.card W := by
  classical
  obtain ⟨v0⟩ := hne
  let N1 := H.neighborFinset v0
  have hN1 : N1.card = 4 := by rw [card_neighborFinset_eq_degree, hdeg v0]
  have hv0N : v0 ∉ N1 := by simp [N1, mem_neighborFinset]
  have hindep : ∀ a ∈ N1, ∀ b ∈ N1, a ≠ b → ¬ H.Adj a b := by
    intro a ha b hb hneab hab
    have hva := (mem_neighborFinset _ _).1 ha
    have hvb := (mem_neighborFinset _ _).1 hb
    exact htf v0 a b hva hab hvb.symm
  let B := insert v0 N1
  have hB : B.card = 5 := by rw [card_insert_of_notMem hv0N, hN1]
  let E : W → Finset W := fun u => H.neighborFinset u \ B
  have hE : ∀ u ∈ N1, (E u).card = 3 := by
    intro u hu
    have hv0u : H.Adj v0 u := (mem_neighborFinset _ _).1 hu
    have honly : H.neighborFinset u ∩ B = {v0} := by
      ext w
      constructor
      · intro hw
        have ⟨hwN, hwB⟩ := mem_inter.mp hw
        have huw := (mem_neighborFinset _ _).1 hwN
        rcases mem_insert.mp hwB with rfl | hwN1
        · rfl
        · exact absurd huw (hindep u hu w hwN1 (H.ne_of_adj huw))
      · intro hw
        rw [mem_singleton.mp hw]
        exact mem_inter.mpr ⟨(mem_neighborFinset _ _).2 hv0u.symm, mem_insert_self _ _⟩
    have hsdiff : (E u).card = (H.neighborFinset u).card - (H.neighborFinset u ∩ B).card :=
      Finset.card_sdiff
    rw [hsdiff, honly, card_singleton, card_neighborFinset_eq_degree, hdeg u]
    omega
  have hdisj : (N1 : Set W).PairwiseDisjoint E := by
    intro u1 hu1 u2 hu2 hne12
    rw [disjoint_left]
    intro w hw1 hw2
    have h1 := mem_sdiff.mp hw1
    have h2 := mem_sdiff.mp hw2
    have hu1w := (mem_neighborFinset _ _).1 h1.1
    have hu2w := (mem_neighborFinset _ _).1 h2.1
    have hv1 := (mem_neighborFinset _ _).1 hu1
    have hv2 := (mem_neighborFinset _ _).1 hu2
    rcases hsq v0 u1 w u2 hv1 hu1w hu2w.symm hv2.symm with h | h
    · exact h2.2 (by rw [← h]; exact mem_insert_self _ _)
    · exact hne12 h
  have hdisjB : Disjoint B (N1.biUnion E) := by
    rw [disjoint_left]
    intro w hwB hwU
    obtain ⟨u, -, hwE⟩ := mem_biUnion.mp hwU
    exact (mem_sdiff.mp hwE).2 hwB
  have hbi : (N1.biUnion E).card = 12 := by
    rw [card_biUnion hdisj]
    have hsum : ∑ u ∈ N1, (E u).card = ∑ _u ∈ N1, 3 :=
      sum_congr rfl fun u hu => hE u hu
    rw [hsum, sum_const, smul_eq_mul, hN1]
  have hle := card_le_univ (B ∪ N1.biUnion E)
  rw [card_union_of_disjoint hdisjB, hB, hbi] at hle
  omega

lemma girth6_card_ge_26 {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hne : Nonempty W) (hdeg : ∀ v, H.degree v = 4)
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htf : ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (h5 : ¬ cycleGraph 5 ⊑ H) : 26 ≤ Fintype.card W := by
  classical
  obtain ⟨u⟩ := hne
  have hNu : (H.neighborFinset u).card = 4 := by rw [card_neighborFinset_eq_degree, hdeg u]
  have hpos : 0 < (H.neighborFinset u).card := by rw [hNu]; omega
  obtain ⟨v, hv⟩ := card_pos.mp hpos
  have huv : H.Adj u v := (mem_neighborFinset _ _).1 hv
  let A := (H.neighborFinset u).erase v
  let B := (H.neighborFinset v).erase u
  have hA : A.card = 3 := by
    rw [card_erase_of_mem hv, card_neighborFinset_eq_degree, hdeg u]
  have hB : B.card = 3 := by
    rw [card_erase_of_mem ((mem_neighborFinset _ _).2 huv.symm), card_neighborFinset_eq_degree, hdeg v]
  have hune : u ≠ v := H.ne_of_adj huv
  have hAu : u ∉ A := by simp [A]
  have hAv : v ∉ A := by intro h; exact (mem_erase.mp h).1 rfl
  have hBu : u ∉ B := by intro h; exact (mem_erase.mp h).1 rfl
  have hBv : v ∉ B := by simp [B]
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro w hwA hwB
    have huw := (mem_neighborFinset _ _).1 (mem_of_mem_erase hwA)
    have hvw := (mem_neighborFinset _ _).1 (mem_of_mem_erase hwB)
    exact htf u v w huv hvw huw.symm
  have hAind : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ¬ H.Adj a a' := by
    intro a ha a' ha' hneaa haa
    have hua := (mem_neighborFinset _ _).1 (mem_of_mem_erase ha)
    have hua' := (mem_neighborFinset _ _).1 (mem_of_mem_erase ha')
    exact htf u a a' hua haa hua'.symm
  have hBind : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → ¬ H.Adj b b' := by
    intro b hb b' hb' hnebb hbb
    have hvb := (mem_neighborFinset _ _).1 (mem_of_mem_erase hb)
    have hvb' := (mem_neighborFinset _ _).1 (mem_of_mem_erase hb')
    exact htf v b b' hvb hbb hvb'.symm
  have hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b := by
    intro a ha b hb hab
    have hua := (mem_neighborFinset _ _).1 (mem_of_mem_erase ha)
    have hvb := (mem_neighborFinset _ _).1 (mem_of_mem_erase hb)
    rcases hsq u a b v hua hab hvb.symm huv.symm with h | h
    · exact (mem_erase.mp hb).1 h.symm
    · exact (mem_erase.mp ha).1 h
  let S0 := insert u (insert v (A ∪ B))
  have hvAB : v ∉ A ∪ B := by simp [hAv, hBv]
  have hmid : (insert v (A ∪ B)).card = 7 := by
    rw [card_insert_of_notMem hvAB, card_union_of_disjoint hAB, hA, hB]
  have huS : u ∉ insert v (A ∪ B) := by
    simp [hune.symm, hAu, hBu]
  have hS0 : S0.card = 8 := by rw [card_insert_of_notMem huS, hmid]
  have honlyA : ∀ a ∈ A, H.neighborFinset a ∩ S0 = {u} := by
    intro a ha
    ext w
    constructor
    · intro hw
      have ⟨hwN, hwS⟩ := mem_inter.mp hw
      have haw := (mem_neighborFinset _ _).1 hwN
      simp only [S0, mem_insert, mem_union] at hwS
      rcases hwS with rfl | rfl | hwA | hwB
      · rfl
      · have hua : H.Adj u a := (mem_neighborFinset _ _).1 (mem_of_mem_erase ha)
        exact absurd hua.symm (htf u v a huv haw.symm)
      · exact absurd haw (hAind a ha w hwA (H.ne_of_adj haw))
      · exact absurd haw (hnoAB a ha w hwB)
    · intro hw
      rw [mem_singleton.mp hw]
      exact mem_inter.mpr ⟨(mem_neighborFinset _ _).2
        ((mem_neighborFinset _ _).1 (mem_of_mem_erase ha)).symm, mem_insert_self _ _⟩
  have honlyB : ∀ b ∈ B, H.neighborFinset b ∩ S0 = {v} := by
    intro b hb
    ext w
    constructor
    · intro hw
      have ⟨hwN, hwS⟩ := mem_inter.mp hw
      have hbw := (mem_neighborFinset _ _).1 hwN
      simp only [S0, mem_insert, mem_union] at hwS
      rcases hwS with rfl | rfl | hwA | hwB
      · have hvb : H.Adj v b := (mem_neighborFinset _ _).1 (mem_of_mem_erase hb)
        exact absurd hvb.symm (htf v u b huv.symm hbw.symm)
      · rfl
      · exact absurd hbw.symm (hnoAB w hwA b hb)
      · exact absurd hbw (hBind b hb w hwB (H.ne_of_adj hbw))
    · intro hw
      rw [mem_singleton.mp hw]
      refine mem_inter.mpr ⟨(mem_neighborFinset _ _).2
        ((mem_neighborFinset _ _).1 (mem_of_mem_erase hb)).symm, ?_⟩
      exact mem_insert_of_mem (mem_insert_self _ _)
  let EA : W → Finset W := fun a => H.neighborFinset a \ S0
  let EB : W → Finset W := fun b => H.neighborFinset b \ S0
  have hEA : ∀ a ∈ A, (EA a).card = 3 := by
    intro a ha
    have hs : (EA a).card = (H.neighborFinset a).card - (H.neighborFinset a ∩ S0).card :=
      Finset.card_sdiff
    rw [hs, honlyA a ha, card_singleton, card_neighborFinset_eq_degree, hdeg a]
    omega
  have hEB : ∀ b ∈ B, (EB b).card = 3 := by
    intro b hb
    have hs : (EB b).card = (H.neighborFinset b).card - (H.neighborFinset b ∩ S0).card :=
      Finset.card_sdiff
    rw [hs, honlyB b hb, card_singleton, card_neighborFinset_eq_degree, hdeg b]
    omega
  have hdisjA : (A : Set W).PairwiseDisjoint EA := by
    intro a1 ha1 a2 ha2 hne12
    rw [disjoint_left]
    intro w hw1 hw2
    have h1 := mem_sdiff.mp hw1
    have h2 := mem_sdiff.mp hw2
    have ha1w := (mem_neighborFinset _ _).1 h1.1
    have ha2w := (mem_neighborFinset _ _).1 h2.1
    have hua1 := (mem_neighborFinset _ _).1 (mem_of_mem_erase ha1)
    have hua2 := (mem_neighborFinset _ _).1 (mem_of_mem_erase ha2)
    rcases hsq u a1 w a2 hua1 ha1w ha2w.symm hua2.symm with h | h
    · exact h2.2 (by rw [← h]; exact mem_insert_self _ _)
    · exact hne12 h
  have hdisjB : (B : Set W).PairwiseDisjoint EB := by
    intro b1 hb1 b2 hb2 hne12
    rw [disjoint_left]
    intro w hw1 hw2
    have h1 := mem_sdiff.mp hw1
    have h2 := mem_sdiff.mp hw2
    have hb1w := (mem_neighborFinset _ _).1 h1.1
    have hb2w := (mem_neighborFinset _ _).1 h2.1
    have hvb1 := (mem_neighborFinset _ _).1 (mem_of_mem_erase hb1)
    have hvb2 := (mem_neighborFinset _ _).1 (mem_of_mem_erase hb2)
    rcases hsq v b1 w b2 hvb1 hb1w hb2w.symm hvb2.symm with h | h
    · exact h2.2 (by rw [← h]; exact mem_insert_of_mem (mem_insert_self _ _))
    · exact hne12 h
  have hdisjAB : Disjoint (A.biUnion EA) (B.biUnion EB) := by
    rw [disjoint_left]
    intro w hwA hwB
    obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hwA
    obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp hwB
    have haw := (mem_neighborFinset _ _).1 (mem_sdiff.mp hwa).1
    have hbw := (mem_neighborFinset _ _).1 (mem_sdiff.mp hwb).1
    have hua := (mem_neighborFinset _ _).1 (mem_of_mem_erase ha)
    have hvb := (mem_neighborFinset _ _).1 (mem_of_mem_erase hb)
    have hwu : w ≠ u := fun h => (mem_sdiff.mp hwa).2 (by rw [h]; exact mem_insert_self _ _)
    have hwv : w ≠ v := fun h => (mem_sdiff.mp hwa).2
      (by rw [h]; exact mem_insert_of_mem (mem_insert_self _ _))
    have hau : a ≠ u := fun h => hAu (by rw [h]; exact ha)
    have hav : a ≠ v := fun h => hAv (by rw [h]; exact ha)
    have hbu : b ≠ u := fun h => hBu (by rw [h]; exact hb)
    have hbv : b ≠ v := fun h => hBv (by rw [h]; exact hb)
    have hab : a ≠ b := fun h => (disjoint_left.mp hAB) ha (by rw [← h]; exact hb)
    have hawne : a ≠ w := H.ne_of_adj haw
    have hbwne : b ≠ w := H.ne_of_adj hbw
    exact h5 (copy_five H u a w b v hua haw hbw.symm hvb.symm huv.symm
      hau.symm hwu.symm hbu.symm hune hawne hab hav hbwne.symm hwv hbv)
  have hS0A : Disjoint S0 (A.biUnion EA) := by
    rw [disjoint_left]
    intro w hwS hwU
    obtain ⟨-, -, hwE⟩ := mem_biUnion.mp hwU
    exact (mem_sdiff.mp hwE).2 hwS
  have hS0B : Disjoint S0 (B.biUnion EB) := by
    rw [disjoint_left]
    intro w hwS hwU
    obtain ⟨-, -, hwE⟩ := mem_biUnion.mp hwU
    exact (mem_sdiff.mp hwE).2 hwS
  have hbiA : (A.biUnion EA).card = 9 := by
    rw [card_biUnion hdisjA]
    have hsum : ∑ a ∈ A, (EA a).card = ∑ _a ∈ A, 3 := sum_congr rfl fun a ha => hEA a ha
    rw [hsum, sum_const, smul_eq_mul, hA]
  have hbiB : (B.biUnion EB).card = 9 := by
    rw [card_biUnion hdisjB]
    have hsum : ∑ b ∈ B, (EB b).card = ∑ _b ∈ B, 3 := sum_congr rfl fun b hb => hEB b hb
    rw [hsum, sum_const, smul_eq_mul, hB]
  have hrest : Disjoint (S0 ∪ A.biUnion EA) (B.biUnion EB) := by
    rw [disjoint_union_left]
    exact ⟨hS0B, hdisjAB⟩
  have hle := card_le_univ (S0 ∪ A.biUnion EA ∪ B.biUnion EB)
  rw [card_union_of_disjoint hrest, card_union_of_disjoint hS0A, hS0, hbiA, hbiB] at hle
  omega

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2.H1 := by
  intro pentagons higher W H _ _ hne hdeg hsq htf
  have h17 := girth5_card_ge_17 H hne hdeg hsq htf
  by_cases h5 : cycleGraph 5 ⊑ H
  · exact pentagons W H hne hdeg hsq htf h5 h17
  · have h26 := girth6_card_ge_26 H hne hdeg hsq htf h5
    exact higher W H hne hdeg hsq htf h5 h26

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1
