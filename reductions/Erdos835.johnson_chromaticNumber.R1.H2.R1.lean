import OMAReductions.R_Erdos835_johnson_chromaticNumber_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace OMA.R_Erdos835_johnson_chromaticNumber_R1_H2_R1

open SimpleGraph
open scoped SimpleGraph

private theorem listedCover
    (B : Fin 70 → ℕ) (options : Fin 56 → List (Fin 70))
    (fits : ∀ i, B i < 2 ^ 56)
    (allowed : ∀ i (t : Fin 56), (B i).testBit t.val = true → i ∈ options t)
    (go : ℕ → ℕ → List (Finset (Fin 70)))
    (zero : ∀ C, go 0 C =
      if (List.finRange 56).find? (fun t => !(C.testBit t.val)) = none then [∅] else [])
    (succ : ∀ fuel C, go (fuel + 1) C =
      match (List.finRange 56).find? (fun t => !(C.testBit t.val)) with
      | none => [∅]
      | some t => (options t).flatMap fun i =>
        if C &&& B i = 0 then (go fuel (C ||| B i)).map (insert i) else []) :
    ∀ (fuel C : ℕ) (S : Finset (Fin 70)), S.card ≤ fuel →
      (∀ i ∈ S, ∀ t : Fin 56, C.testBit t.val = true → (B i).testBit t.val = false) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ t : Fin 56,
        (B i).testBit t.val = true → (B j).testBit t.val = false) →
      (∀ t : Fin 56, C.testBit t.val = false → ∃ i ∈ S, (B i).testBit t.val = true) →
      ∃ D ∈ go fuel C, D ⊆ S := by
  intro fuel
  induction fuel with
  | zero =>
    intro C S hcard _ _ cover
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have full : (List.finRange 56).find? (fun t => !(C.testBit t.val)) = none := by
      apply List.find?_eq_none.mpr
      intro t _ h
      have hf : C.testBit t.val = false := by simpa using h
      obtain ⟨i, hi, _⟩ := cover t hf
      simp [hS] at hi
    exact ⟨∅, by rw [zero, if_pos full]; simp, Finset.empty_subset _⟩
  | succ fuel ih =>
    intro C S hcard hc pairs cover
    rw [succ]
    cases search : (List.finRange 56).find? (fun t => !(C.testBit t.val)) with
    | none => exact ⟨∅, by simp, Finset.empty_subset _⟩
    | some t =>
      have ht' : (!(C.testBit t.val)) = true :=
        List.find?_some (p := fun x : Fin 56 => !(C.testBit x.val)) search
      have ht : C.testBit t.val = false := by simpa using ht'
      obtain ⟨i, hi, hti⟩ := cover t ht
      have smaller : (S.erase i).card ≤ fuel := by
        rw [Finset.card_erase_of_mem hi]
        omega
      have clear : ∀ j ∈ S.erase i, ∀ t : Fin 56,
          (C ||| B i).testBit t.val = true → (B j).testBit t.val = false := by
        intro j hj t h
        obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
        rw [Nat.testBit_lor, Bool.or_eq_true_iff] at h
        rcases h with h | h
        · exact hc j hj t h
        · exact pairs i hi j hj (Ne.symm hne) t h
      have pair' : ∀ j ∈ S.erase i, ∀ k ∈ S.erase i, j ≠ k → ∀ t : Fin 56,
          (B j).testBit t.val = true → (B k).testBit t.val = false := by
        intro j hj k hk
        exact pairs j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk)
      have cover' : ∀ t : Fin 56, (C ||| B i).testBit t.val = false →
          ∃ j ∈ S.erase i, (B j).testBit t.val = true := by
        intro t ht
        rw [Nat.testBit_lor, Bool.or_eq_false_iff] at ht
        obtain ⟨j, hj, htt⟩ := cover t ht.1
        have hne : j ≠ i := by
          intro h
          rw [h, ht.2] at htt
          contradiction
        exact ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, htt⟩
      obtain ⟨D, hm, hs⟩ := ih (C ||| B i) (S.erase i) smaller clear pair' cover'
      refine ⟨insert i D, List.mem_flatMap.mpr ⟨i, allowed i t hti, ?_⟩, ?_⟩
      · have separate : C &&& B i = 0 := by
          apply Nat.eq_of_testBit_eq
          intro j
          rw [Nat.testBit_land, Nat.zero_testBit]
          by_cases hj : j < 56
          · cases e : C.testBit j
            · simp
            · have hb := hc i hi ⟨j, hj⟩ e
              simp [hb]
          · have hb := Nat.testBit_lt_two_pow ((fits i).trans_le
                (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 56 ≤ j)))
            simp [hb]
        rw [if_pos separate]
        exact List.mem_map.mpr ⟨D, hm, rfl⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact Finset.mem_of_mem_erase (hs hj)

/- A color class covers every triple once. The thirty possible covers lie in two
classes, and covers on the same side share a block. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem noFiveColors : ¬ (johnson 8 4).Colorable 5 := by
  rintro ⟨C⟩
  let B (i : Fin 70) : ℕ :=
    (#[2097219, 4194437, 8388873, 16777745, 33555489,
      67110918, 134221834, 268443666, 536887330, 1073774604,
      2147549204, 4295098404, 8590196760, 17180393512, 34360786992,
      68719478976, 137438957888, 274877915712, 549755831360, 1099511660928,
      2199023321728, 4398046643328, 8796093285120, 17592186569984, 35184373138944,
      70368744216576, 140737488431104, 281474976860160, 562949953695744, 1125899907387392,
      2251799814758400, 4503599627730944, 9007199255429120, 18014398510727168, 36028797020798976,
      68792877056, 137583656960, 275165216768, 550328336384, 1100597952512,
      2201191710720, 4402379227136, 8804708122624, 17609407856640, 35218782158848,
      70370019246080, 140739971383296, 281479875657728, 562958946009088, 1125917757800448,
      2251834978729984, 4503611438530560, 9007221803319296, 18014439311671296, 36028857148506112,
      71674414235648, 143280108994560, 286491498512384, 572158363303936, 1144179287654400,
      2287808819494912, 4515694255276032, 9030288998924288, 18056179951337472, 36090369670119424,
      5277655813324800, 10484942882471936, 20688410788233216, 39969446692913152, 67553994410557440] : Array ℕ)[i.val]!
  let options (t : Fin 56) : List (Fin 70) :=
    (#[[0, 1, 2, 3, 4], [0, 5, 6, 7, 8], [1, 5, 9, 10, 11], [2, 6, 9, 12, 13], [3, 7, 10, 12, 14],
        [4, 8, 11, 13, 14], [0, 15, 16, 17, 18], [1, 15, 19, 20, 21], [2, 16, 19, 22, 23], [3, 17, 20, 22, 24],
        [4, 18, 21, 23, 24], [5, 15, 25, 26, 27], [6, 16, 25, 28, 29], [7, 17, 26, 28, 30], [8, 18, 27, 29, 30],
        [9, 19, 25, 31, 32], [10, 20, 26, 31, 33], [11, 21, 27, 32, 33], [12, 22, 28, 31, 34], [13, 23, 29, 32, 34],
        [14, 24, 30, 33, 34], [0, 35, 36, 37, 38], [1, 35, 39, 40, 41], [2, 36, 39, 42, 43], [3, 37, 40, 42, 44],
        [4, 38, 41, 43, 44], [5, 35, 45, 46, 47], [6, 36, 45, 48, 49], [7, 37, 46, 48, 50], [8, 38, 47, 49, 50],
        [9, 39, 45, 51, 52], [10, 40, 46, 51, 53], [11, 41, 47, 52, 53], [12, 42, 48, 51, 54], [13, 43, 49, 52, 54],
        [14, 44, 50, 53, 54], [15, 35, 55, 56, 57], [16, 36, 55, 58, 59], [17, 37, 56, 58, 60], [18, 38, 57, 59, 60],
        [19, 39, 55, 61, 62], [20, 40, 56, 61, 63], [21, 41, 57, 62, 63], [22, 42, 58, 61, 64], [23, 43, 59, 62, 64],
        [24, 44, 60, 63, 64], [25, 45, 55, 65, 66], [26, 46, 56, 65, 67], [27, 47, 57, 66, 67], [28, 48, 58, 65, 68],
        [29, 49, 59, 66, 68], [30, 50, 60, 67, 68], [31, 51, 61, 65, 69], [32, 52, 62, 66, 69], [33, 53, 63, 67, 69],
        [34, 54, 64, 68, 69]] : Array (List (Fin 70)))[t.val]!
  let pick (C : ℕ) := (List.finRange 56).find? (fun t => !(C.testBit t.val))
  let go : ℕ → ℕ → List (Finset (Fin 70)) := Nat.rec
    (fun C => if pick C = none then [∅] else [])
    (fun _ prev C => match pick C with
      | none => [∅]
      | some t => (options t).flatMap fun i =>
        if C &&& B i = 0 then (prev (C ||| B i)).map (insert i) else [])
  let D (i : Fin 30) : Finset (Fin 70) :=
    (#[{0, 9, 14, 20, 23, 27, 28, 41, 42, 46, 49, 55, 60, 69}, {0, 9, 14, 21, 22, 26, 29, 40, 43, 47, 48, 55, 60, 69}, {0, 10, 13, 19, 24, 27, 28, 41, 42, 45, 50, 56, 59, 69},
        {0, 10, 13, 21, 22, 25, 30, 39, 44, 47, 48, 56, 59, 69}, {0, 11, 12, 19, 24, 26, 29, 40, 43, 45, 50, 57, 58, 69}, {0, 11, 12, 20, 23, 25, 30, 39, 44, 46, 49, 57, 58, 69},
        {1, 6, 14, 17, 23, 27, 31, 38, 42, 46, 52, 55, 63, 68}, {1, 6, 14, 18, 22, 26, 32, 37, 43, 47, 51, 55, 63, 68}, {1, 7, 13, 16, 24, 27, 31, 38, 42, 45, 53, 56, 62, 68},
        {1, 7, 13, 18, 22, 25, 33, 36, 44, 47, 51, 56, 62, 68}, {1, 8, 12, 16, 24, 26, 32, 37, 43, 45, 53, 57, 61, 68}, {1, 8, 12, 17, 23, 25, 33, 36, 44, 46, 52, 57, 61, 68},
        {2, 5, 14, 17, 21, 29, 31, 38, 40, 48, 52, 55, 64, 67}, {2, 5, 14, 18, 20, 28, 32, 37, 41, 49, 51, 55, 64, 67}, {2, 7, 11, 15, 24, 29, 31, 38, 40, 45, 54, 58, 62, 67},
        {2, 7, 11, 18, 20, 25, 34, 35, 44, 49, 51, 58, 62, 67}, {2, 8, 10, 15, 24, 28, 32, 37, 41, 45, 54, 59, 61, 67}, {2, 8, 10, 17, 21, 25, 34, 35, 44, 48, 52, 59, 61, 67},
        {3, 5, 13, 16, 21, 30, 31, 38, 39, 48, 53, 56, 64, 66}, {3, 5, 13, 18, 19, 28, 33, 36, 41, 50, 51, 56, 64, 66}, {3, 6, 11, 15, 23, 30, 31, 38, 39, 46, 54, 58, 63, 66},
        {3, 6, 11, 18, 19, 26, 34, 35, 43, 50, 51, 58, 63, 66}, {3, 8, 9, 15, 23, 28, 33, 36, 41, 46, 54, 60, 61, 66}, {3, 8, 9, 16, 21, 26, 34, 35, 43, 48, 53, 60, 61, 66},
        {4, 5, 12, 16, 20, 30, 32, 37, 39, 49, 53, 57, 64, 65}, {4, 5, 12, 17, 19, 29, 33, 36, 40, 50, 52, 57, 64, 65}, {4, 6, 10, 15, 22, 30, 32, 37, 39, 47, 54, 59, 63, 65},
        {4, 6, 10, 17, 19, 27, 34, 35, 42, 50, 52, 59, 63, 65}, {4, 7, 9, 15, 22, 29, 33, 36, 40, 47, 54, 60, 62, 65}, {4, 7, 9, 16, 20, 27, 34, 35, 42, 49, 53, 60, 62, 65}] : Array (Finset (Fin 70)))[i.val]!
  have enum : go 70 0 = List.ofFn D := by
    dsimp only [go, pick, options, B, D]
    decide +kernel
  let side (i : Fin 30) : Bool :=
    (#[false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true] : Array Bool)[i.val]!
  have sameSide : ∀ i j : Fin 30, side i = side j → ¬ Disjoint (D i) (D j) := by
    dsimp only [side, D]
    decide +kernel
  let idx (t : Fin 56) (i : Fin 5) : Fin 70 := (options t)[i.val]!
  have exactOptions : ∀ t : Fin 56, ∀ b : Fin 70,
      b ∈ options t ↔ ∃ i : Fin 5, idx t i = b := by
    dsimp only [idx, options]
    decide +kernel
  have fits : ∀ i : Fin 70, B i < 2 ^ 56 := by
    dsimp only [B]
    decide +kernel
  have allowed : ∀ i : Fin 70, ∀ t : Fin 56,
      (B i).testBit t.val = true → i ∈ options t := by
    dsimp only [B, options]
    decide +kernel
  have chosen : ∀ t : Fin 56, ∀ i : Fin 5, (B (idx t i)).testBit t.val = true := by
    dsimp only [B, idx, options]
    decide +kernel
  let sets : Array (Finset (Fin 8)) := #[
    {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 2, 6}, {0, 1, 2, 7},
    {0, 1, 3, 4}, {0, 1, 3, 5}, {0, 1, 3, 6}, {0, 1, 3, 7}, {0, 1, 4, 5},
    {0, 1, 4, 6}, {0, 1, 4, 7}, {0, 1, 5, 6}, {0, 1, 5, 7}, {0, 1, 6, 7},
    {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 3, 6}, {0, 2, 3, 7}, {0, 2, 4, 5},
    {0, 2, 4, 6}, {0, 2, 4, 7}, {0, 2, 5, 6}, {0, 2, 5, 7}, {0, 2, 6, 7},
    {0, 3, 4, 5}, {0, 3, 4, 6}, {0, 3, 4, 7}, {0, 3, 5, 6}, {0, 3, 5, 7},
    {0, 3, 6, 7}, {0, 4, 5, 6}, {0, 4, 5, 7}, {0, 4, 6, 7}, {0, 5, 6, 7},
    {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 3, 6}, {1, 2, 3, 7}, {1, 2, 4, 5},
    {1, 2, 4, 6}, {1, 2, 4, 7}, {1, 2, 5, 6}, {1, 2, 5, 7}, {1, 2, 6, 7},
    {1, 3, 4, 5}, {1, 3, 4, 6}, {1, 3, 4, 7}, {1, 3, 5, 6}, {1, 3, 5, 7},
    {1, 3, 6, 7}, {1, 4, 5, 6}, {1, 4, 5, 7}, {1, 4, 6, 7}, {1, 5, 6, 7},
    {2, 3, 4, 5}, {2, 3, 4, 6}, {2, 3, 4, 7}, {2, 3, 5, 6}, {2, 3, 5, 7},
    {2, 3, 6, 7}, {2, 4, 5, 6}, {2, 4, 5, 7}, {2, 4, 6, 7}, {2, 5, 6, 7},
    {3, 4, 5, 6}, {3, 4, 5, 7}, {3, 4, 6, 7}, {3, 5, 6, 7}, {4, 5, 6, 7}]
  have cards : ∀ i : Fin 70, (sets[i.val]!).card = 4 := by
    dsimp only [sets]
    decide +kernel
  let v (i : Fin 70) : {s : Finset (Fin 8) // s.card = 4} := ⟨sets[i.val]!, cards i⟩
  have close : ∀ (t : Fin 56) (i j : Fin 5), i ≠ j →
      (sets[(idx t i).val]! ∩ sets[(idx t j).val]!).card = 3 := by
    dsimp only [idx, options, sets]
    decide +kernel
  have adj (t : Fin 56) (i j : Fin 5) (hne : i ≠ j) :
      (johnson 8 4).Adj (v (idx t i)) (v (idx t j)) := by
    change (sets[(idx t i).val]! ∩ sets[(idx t j).val]!).card + 1 = 4
    rw [close t i j hne]
  let S (x : Fin 5) : Finset (Fin 70) := Finset.univ.filter (fun i => C (v i) = x)
  have mem (x : Fin 5) (i : Fin 70) : i ∈ S x ↔ C (v i) = x := by
    simp [S]
  have pairing (x : Fin 5) : ∀ i ∈ S x, ∀ j ∈ S x, i ≠ j → ∀ t : Fin 56,
      (B i).testBit t.val = true → (B j).testBit t.val = false := by
    intro i hi j hj hne t hti
    by_contra hfalse
    have htj : (B j).testBit t.val = true := by simpa using hfalse
    obtain ⟨u, hu⟩ := (exactOptions t i).mp (allowed i t hti)
    obtain ⟨w, hw⟩ := (exactOptions t j).mp (allowed j t htj)
    have huw : u ≠ w := fun h => hne (hu.symm.trans ((congrArg (idx t) h).trans hw))
    exact C.valid (adj t u w huw) (by rw [hu, hw, (mem x i).mp hi, (mem x j).mp hj])
  have coverage (x : Fin 5) (t : Fin 56) : ∃ i ∈ S x, (B i).testBit t.val = true := by
    have inj : Function.Injective (fun j : Fin 5 => C (v (idx t j))) := by
      intro i j h
      by_contra hne
      exact C.valid (adj t i j hne) h
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj x
    exact ⟨idx t i, (mem x (idx t i)).mpr hi, chosen t i⟩
  have obtainDesign (x : Fin 5) : ∃ i : Fin 30, D i ⊆ S x := by
    have card : (S x).card ≤ 70 := by simpa using Finset.card_le_univ (S x)
    obtain ⟨F, hF, hsub⟩ := listedCover B options fits allowed go (fun _ => rfl) (fun _ _ => rfl)
      70 0 (S x) card (by simp) (pairing x) (fun t _ => coverage x t)
    rw [enum, List.mem_ofFn] at hF
    obtain ⟨i, rfl⟩ := hF
    exact ⟨i, hsub⟩
  have incompatible {x y : Fin 5} {i j : Fin 30} (hxy : x ≠ y)
      (hi : D i ⊆ S x) (hj : D j ⊆ S y) : side i ≠ side j := by
    intro hside
    apply sameSide i j hside
    exact Finset.disjoint_left.mpr fun n hn hnj =>
      hxy (((mem x n).mp (hi hn)).symm.trans ((mem y n).mp (hj hnj)))
  obtain ⟨i, hi⟩ := obtainDesign 0
  obtain ⟨j, hj⟩ := obtainDesign 1
  obtain ⟨k, hk⟩ := obtainDesign 2
  have hij := incompatible (by decide : (0 : Fin 5) ≠ 1) hi hj
  have hik := incompatible (by decide : (0 : Fin 5) ≠ 2) hi hk
  have hjk := incompatible (by decide : (1 : Fin 5) ≠ 2) hj hk
  generalize side i = a at hij hik
  generalize side j = b at hij hjk
  generalize side k = c at hik hjk
  exact (show ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False from by decide) a b c hij hik hjk

private theorem lower_of_no_coloring (k : ℕ) (h : ¬ (johnson (2 * k) k).Colorable (k + 1)) :
    k + 2 ≤ (johnson (2 * k) k).chromaticNumber := by
  by_contra hn
  apply h
  apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
  apply Order.le_of_lt_add_one
  push_cast
  exact lt_of_not_ge hn

/-- The remaining finite case with k + 1 prime below nine. -/
def H1 : Prop := ¬ (johnson 12 6).Colorable 7

/-- Larger prime-shift parameters. -/
def H2 : Prop := ∀ k : ℕ, 8 ≤ k → (k + 1).Prime → ¬ (johnson (2 * k) k).Colorable (k + 1)

theorem main : H1 → H2 → OMA.R_Erdos835_johnson_chromaticNumber_R1.H2 := by
  intro small large k hk hp
  have h3 : k ≠ 3 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
  have h5 : k ≠ 5 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hp
  have h7 : k ≠ 7 := by rintro rfl; exact (by decide : ¬ Nat.Prime 8) hp
  by_cases h4 : k = 4
  · subst k
    exact lower_of_no_coloring 4 noFiveColors
  by_cases h6 : k = 6
  · subst k
    exact lower_of_no_coloring 6 small
  exact lower_of_no_coloring k (large k (by omega) hp)

end OMA.R_Erdos835_johnson_chromaticNumber_R1_H2_R1
