import OMAStatements.S_oeis_a119485
import Mathlib

theorem OMA.len_step (L : List ℕ) (i : ℕ) (hi : i < L.length) :
    (L.drop (i + 1) ++ L.take i).length = L.length - 1 := by
  rw [List.length_append, List.length_drop, List.length_take]
  omega

theorem OMA.outs_succ (k m : ℕ) (L : List ℕ) :
    OMA.S_oeis_a119485.outs k (m + 1) L
      = L.getD ((k - 1) % L.length) 0 ::
        OMA.S_oeis_a119485.outs k m
          (L.drop ((k - 1) % L.length + 1) ++ L.take ((k - 1) % L.length)) := rfl

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem OMA.core :
    ∀ i1 < 64, (List.range' 1 64).getD i1 0 ∈ [1, 3, 14, 23, 33] →
    ∀ i2 < 63, (List.foldl (fun L i => List.drop (i + 1) L ++ List.take i L)
        (List.range' 1 64) [i1]).getD i2 0 ∈ [1, 3, 14, 23, 33] →
    ∀ i3 < 62, i3 % 2 = i1 % 2 →
      (List.foldl (fun L i => List.drop (i + 1) L ++ List.take i L)
        (List.range' 1 64) [i1, i2]).getD i3 0 ∈ [1, 3, 14, 23, 33] →
    ∀ i4 < 61, (List.foldl (fun L i => List.drop (i + 1) L ++ List.take i L)
        (List.range' 1 64) [i1, i2, i3]).getD i4 0 ∈ [1, 3, 14, 23, 33] →
    ∀ i5 < 60, i5 % 4 = i1 % 4 → i5 % 3 = i2 % 3 →
      (List.foldl (fun L i => List.drop (i + 1) L ++ List.take i L)
        (List.range' 1 64) [i1, i2, i3, i4]).getD i5 0 ∈ [1, 3, 14, 23, 33] → False := by
  decide +kernel

theorem OMA.core2 (i1 i2 i3 i4 i5 : ℕ) (h1 : i1 < 64) (h2 : i2 < 63) (h3 : i3 < 62)
    (h4 : i4 < 61) (h5 : i5 < 60) (c1 : i3 % 2 = i1 % 2) (c2 : i5 % 4 = i1 % 4)
    (c3 : i5 % 3 = i2 % 3)
    (hall : ∀ y ∈ [(List.range' 1 64).getD i1 0,
       (List.foldl (fun L i => List.drop (i + 1) L ++ List.take i L)
         (List.range' 1 64) [i1]).getD i2 0,
       (List.foldl (fun L i => List.drop (i + 1) L ++ List.take i L)
         (List.range' 1 64) [i1, i2]).getD i3 0,
       (List.foldl (fun L i => List.drop (i + 1) L ++ List.take i L)
         (List.range' 1 64) [i1, i2, i3]).getD i4 0,
       (List.foldl (fun L i => List.drop (i + 1) L ++ List.take i L)
         (List.range' 1 64) [i1, i2, i3, i4]).getD i5 0],
      y ∈ [1, 3, 14, 23, 33]) : False :=
  OMA.core i1 h1 (hall _ (by simp only [List.mem_cons, eq_self, true_or, or_true]))
    i2 h2 (hall _ (by simp only [List.mem_cons, eq_self, true_or, or_true]))
    i3 h3 c1 (hall _ (by simp only [List.mem_cons, eq_self, true_or, or_true]))
    i4 h4 (hall _ (by simp only [List.mem_cons, eq_self, true_or, or_true]))
    i5 h5 c2 c3 (hall _ (by simp only [List.mem_cons, eq_self, true_or, or_true]))

theorem OMA.outs5 (k : ℕ) (L0 : List ℕ) (hl0 : L0.length = 64) :
    OMA.S_oeis_a119485.outs k 5 L0 =
      [L0.getD ((k - 1) % 64) 0,
       (List.foldl (fun L i => List.drop (i + 1) L ++ List.take i L)
         L0 [(k - 1) % 64]).getD ((k - 1) % 63) 0,
       (List.foldl (fun L i => List.drop (i + 1) L ++ List.take i L)
         L0 [(k - 1) % 64, (k - 1) % 63]).getD ((k - 1) % 62) 0,
       (List.foldl (fun L i => List.drop (i + 1) L ++ List.take i L)
         L0 [(k - 1) % 64, (k - 1) % 63, (k - 1) % 62]).getD ((k - 1) % 61) 0,
       (List.foldl (fun L i => List.drop (i + 1) L ++ List.take i L)
         L0 [(k - 1) % 64, (k - 1) % 63, (k - 1) % 62, (k - 1) % 61]).getD ((k - 1) % 60) 0] := by
  simp only [List.foldl_cons, List.foldl_nil]
  rw [show OMA.S_oeis_a119485.outs k 5 L0 = _ from OMA.outs_succ k 4 L0, hl0]
  have h1 : (L0.drop ((k - 1) % 64 + 1) ++ L0.take ((k - 1) % 64)).length = 63 := by
    rw [OMA.len_step L0 _ (by rw [hl0]; exact Nat.mod_lt _ (by norm_num)), hl0]
  generalize L0.drop ((k - 1) % 64 + 1) ++ L0.take ((k - 1) % 64) = L1 at h1 ⊢
  rw [show OMA.S_oeis_a119485.outs k 4 L1 = _ from OMA.outs_succ k 3 L1, h1]
  have h2 : (L1.drop ((k - 1) % 63 + 1) ++ L1.take ((k - 1) % 63)).length = 62 := by
    rw [OMA.len_step L1 _ (by rw [h1]; exact Nat.mod_lt _ (by norm_num)), h1]
  generalize L1.drop ((k - 1) % 63 + 1) ++ L1.take ((k - 1) % 63) = L2 at h2 ⊢
  rw [show OMA.S_oeis_a119485.outs k 3 L2 = _ from OMA.outs_succ k 2 L2, h2]
  have h3 : (L2.drop ((k - 1) % 62 + 1) ++ L2.take ((k - 1) % 62)).length = 61 := by
    rw [OMA.len_step L2 _ (by rw [h2]; exact Nat.mod_lt _ (by norm_num)), h2]
  generalize L2.drop ((k - 1) % 62 + 1) ++ L2.take ((k - 1) % 62) = L3 at h3 ⊢
  rw [show OMA.S_oeis_a119485.outs k 2 L3 = _ from OMA.outs_succ k 1 L3, h3]
  have h4 : (L3.drop ((k - 1) % 61 + 1) ++ L3.take ((k - 1) % 61)).length = 60 := by
    rw [OMA.len_step L3 _ (by rw [h3]; exact Nat.mod_lt _ (by norm_num)), h3]
  generalize L3.drop ((k - 1) % 61 + 1) ++ L3.take ((k - 1) % 61) = L4 at h4 ⊢
  rw [show OMA.S_oeis_a119485.outs k 1 L4 = _ from OMA.outs_succ k 0 L4, h4]
  try rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a119485.main) := by
  intro h
  have hg : OMA.S_oeis_a119485.Good 64 :=
    (h 64 (by norm_num)).mpr (Or.inl ⟨6, by norm_num⟩)
  obtain ⟨k, hk, hS⟩ := hg {1, 3, 14, 23, 33} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega)
  have hcard : ({1, 3, 14, 23, 33} : Finset ℕ).card = 5 := by decide
  rw [hcard, OMA.outs5 k _ (List.length_range' ..)] at hS
  refine OMA.core2 ((k - 1) % 64) ((k - 1) % 63) ((k - 1) % 62) ((k - 1) % 61) ((k - 1) % 60)
    (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (by omega) (by omega) (by omega) ?_
  intro y hy
  have h1 : y ∈ ({1, 3, 14, 23, 33} : Finset ℕ) := by
    rw [← hS]; exact List.mem_toFinset.mpr hy
  simpa using h1
