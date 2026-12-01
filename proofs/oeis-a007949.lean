import OMAStatements.S_oeis_a007949

/-!
Hasler's proposed ternary ruler construction (OEIS A286940) forces a cube
in its 36th group. Its period consists of the last 154 bits of group 27,
two full ordinary groups, and the first 1589 bits of a group of exponent one.
Groups 30 and 33 both end in the same 154 bits. Group 36 still has the
required common prefix, although its exponent is two.
-/

namespace OMA.P_oeis_a007949

open OMA.S_oeis_a007949

private def bits (w : Word) (e : ℕ) : List Bool :=
  (group e).flatMap (chunk w)

private def beforeCube (w : Word) : List Bool :=
  (C.take 52).flatMap (chunk w) ++ (chunk w 39).take 36

private def commonPrefix (w : Word) : List Bool :=
  (C.take 56).flatMap (chunk w) ++ (chunk w 7).take 4

private def commonTail (w : Word) : List Bool :=
  (chunk w 7).drop 4 ++ [35, 7, 32, 7, 35, 7, 28].flatMap (chunk w)

private def afterCube (w : Word) : List Bool :=
  (chunk w 7).drop 4 ++ [35, 7, 32, 7, 28].flatMap (chunk w)

private def periodWord (w : Word) : List Bool :=
  commonTail w ++ bits w 0 ++ bits w 0 ++ commonPrefix w

private theorem initial_length (w : Word) : (prediction w 0).length = 43 := by
  rfl

private theorem initial_overlap (w : Word) (h : HasPrefix w (prediction w 0)) :
    (chunk w 39).drop 36 = (chunk w 7).drop 4 := by
  have h0 := h 0 (by rw [initial_length]; decide)
  have h1 := h 1 (by rw [initial_length]; decide)
  have h4 := h 4 (by rw [initial_length]; decide)
  have h5 := h 5 (by rw [initial_length]; decide)
  have h6 := h 6 (by rw [initial_length]; decide)
  have h7 := h 7 (by rw [initial_length]; decide)
  have h36 := h 36 (by rw [initial_length]; decide)
  have h37 := h 37 (by rw [initial_length]; decide)
  change w 0 = false at h0
  change w 1 = false at h1
  change w 4 = w 1 at h4
  change w 5 = true at h5
  change w 6 = w 0 at h6
  change w 7 = true at h7
  change w 36 = w 6 at h36
  change w 37 = w 7 at h37
  change [w 36, w 37, true] = [w 4, w 5, true]
  rw [h36, h37, h4, h5, h6, h7, h0, h1]

private theorem split_one (w : Word) : bits w 1 = commonPrefix w ++ commonTail w := by
  have h : group 1 = C.take 56 ++ [7] ++ [35, 7, 32, 7, 35, 7, 28] := by decide
  unfold bits commonPrefix commonTail
  rw [h]
  simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc] using
    congrArg (fun xs => (C.take 56).flatMap (chunk w) ++ xs ++
      [35, 7, 32, 7, 35, 7, 28].flatMap (chunk w))
      (List.take_append_drop 4 (chunk w 7)).symm

private theorem split_two (w : Word) : bits w 2 = commonPrefix w ++ afterCube w := by
  have h : group 2 = C.take 56 ++ [7] ++ [35, 7, 32, 7, 28] := by decide
  unfold bits commonPrefix afterCube
  rw [h]
  simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc] using
    congrArg (fun xs => (C.take 56).flatMap (chunk w) ++ xs ++
      [35, 7, 32, 7, 28].flatMap (chunk w))
      (List.take_append_drop 4 (chunk w 7)).symm

private theorem split_three (w : Word) (h0 : HasPrefix w (prediction w 0)) :
    bits w 3 = beforeCube w ++ commonTail w := by
  have h : group 3 = C.take 52 ++ [39] ++ [35, 7, 32, 7, 35, 7, 28] := by decide
  unfold bits beforeCube commonTail
  rw [h, ← initial_overlap w h0]
  simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc] using
    congrArg (fun xs => (C.take 52).flatMap (chunk w) ++ xs ++
      [35, 7, 32, 7, 35, 7, 28].flatMap (chunk w))
      (List.take_append_drop 36 (chunk w 39)).symm

private theorem prediction_succ (w : Word) (j : ℕ) :
    prediction w (j + 1) = prediction w j ++ bits w (padicValNat 3 (j + 1)) := by
  simp [prediction, lengths, bits, List.flatMap_append]

private theorem value_of_three {a e : ℕ} (ha : a ≠ 0)
    (hd : (3 : ℕ) ^ e ∣ a) (hn : ¬ (3 : ℕ) ^ (e + 1) ∣ a) :
    padicValNat 3 a = e := by
  have hlo := (padicValNat_dvd_iff_le_of_ne_one (by decide : (3 : ℕ) ≠ 1) ha).mp hd
  have hhi : ¬ e + 1 ≤ padicValNat 3 a := fun le =>
    hn ((padicValNat_dvd_iff_le_of_ne_one (by decide : (3 : ℕ) ≠ 1) ha).mpr le)
  omega

private theorem cube_in_prediction (w : Word) (h0 : HasPrefix w (prediction w 0)) :
    prediction w 36 = (prediction w 26 ++ beforeCube w) ++
      periodWord w ++ periodWord w ++ periodWord w ++ afterCube w := by
  have v27 : padicValNat 3 (26 + 1) = 3 := by apply value_of_three <;> decide
  have v28 : padicValNat 3 (27 + 1) = 0 := by apply value_of_three <;> decide
  have v29 : padicValNat 3 (28 + 1) = 0 := by apply value_of_three <;> decide
  have v30 : padicValNat 3 (29 + 1) = 1 := by apply value_of_three <;> decide
  have v31 : padicValNat 3 (30 + 1) = 0 := by apply value_of_three <;> decide
  have v32 : padicValNat 3 (31 + 1) = 0 := by apply value_of_three <;> decide
  have v33 : padicValNat 3 (32 + 1) = 1 := by apply value_of_three <;> decide
  have v34 : padicValNat 3 (33 + 1) = 0 := by apply value_of_three <;> decide
  have v35 : padicValNat 3 (34 + 1) = 0 := by apply value_of_three <;> decide
  have v36 : padicValNat 3 (35 + 1) = 2 := by apply value_of_three <;> decide
  rw [prediction_succ w 35, prediction_succ w 34, prediction_succ w 33,
    prediction_succ w 32, prediction_succ w 31, prediction_succ w 30,
    prediction_succ w 29, prediction_succ w 28, prediction_succ w 27,
    prediction_succ w 26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36]
  simp only [split_three w h0, split_one w, split_two w, periodWord, List.append_assoc]

private theorem period_nonempty (w : Word) : periodWord w ≠ [] := by
  intro h
  have ht := (List.append_eq_nil_iff.mp ((List.append_eq_nil_iff.mp
    ((List.append_eq_nil_iff.mp h).1)).1)).1
  have hs := (List.append_eq_nil_iff.mp ht).1
  change [w 4, w 5, true] = [] at hs
  contradiction

private theorem prefix_of_append (w : Word) {u v : List Bool} (h : HasPrefix w (u ++ v)) :
    HasPrefix w u := by
  intro i hi
  have hab : i < (u ++ v).length := by simp only [List.length_append]; omega
  simpa only [List.getElem_append_left hi] using h i hab

theorem refutation : ¬ Statement := by
  rintro ⟨w, hFree, _, hw⟩
  have h0 := hw 0 (by decide)
  have h36 := hw 36 (by decide)
  rw [cube_in_prediction w h0] at h36
  exact hFree (prediction w 26 ++ beforeCube w) (periodWord w) (period_nonempty w)
    (prefix_of_append w h36)

end OMA.P_oeis_a007949

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a007949.main) :=
  OMA.P_oeis_a007949.refutation
