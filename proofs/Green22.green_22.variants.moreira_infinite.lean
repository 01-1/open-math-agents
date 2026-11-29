import FormalConjectures.GreensOpenProblems.«22»

/-!
# Moreira's theorem: monochromatic `{x, x + y, x * y}`

For every finite colouring of `ℕ` there are infinitely many pairs `(x, y)` such that `x`, `x + y`
and `x * y` have the same colour (J. Moreira, *Monochromatic sums and products in `ℕ`*,
Ann. of Math. 185 (2017), 1069–1090).

We follow Moreira's elementary argument with piecewise syndetic sets.

* `PS S` says that `S` is piecewise syndetic. This notion is partition regular (`PS.union`,
  `PS.exists_mem`), and by van der Waerden's theorem, used in every window in the form of the
  Hales–Jewett theorem of Mathlib, for every `K` there is a step `y` such that
  `{z | z, z + y, …, z + K * y ∈ B}` is again piecewise syndetic (`PS.vdw`).
* `main` is an induction on the set `U` of colours not used yet. It keeps a multiplier `m`, a
  piecewise syndetic set `B` and, for every used colour `t`, a factorisation `m = u * Y` such that
  `u * z` and `u * z + Y` have colour `t` for all `z ∈ B`. Some colour `t` of `m * z` occurs on a
  piecewise syndetic `B₁ ⊆ B`. If `t` was used, then `x = u * z`, `y = Y` is as wanted, because
  `x * y = m * z`. Otherwise `PS.vdw` gives a step `y` for `K = m * m`, and we continue with
  `m * (m * y)` and `{z | ∀ i ≤ m * m, z + i * y ∈ B₁}`: the colour `t` is recorded with
  `(m, m * y)`, and an old pair `(u, Y)` becomes `(u, Y * (m * y))`, since
  `u * z + Y * (m * y) = u * (z + Y * Y * y)`.
-/

namespace OMA.Moreira

open Combinatorics

/-- `S` is piecewise syndetic: for some `b` there are arbitrarily long intervals `[a, a + L)` all
of whose points `a + i` have an element of `S` in `[a + i, a + i + b)`. -/
def PS (S : Set ℕ) : Prop := ∃ b, ∀ L, ∃ a, ∀ i < L, ∃ j < b, a + i + j ∈ S

theorem PS.mono {S T : Set ℕ} (h : PS S) (hST : S ⊆ T) : PS T :=
  h.imp fun _ hb L => (hb L).imp fun _ ha i hi => (ha i hi).imp fun _ hj => ⟨hj.1, hST hj.2⟩

theorem PS.exists_gt {S : Set ℕ} (h : PS S) (N : ℕ) : ∃ z ∈ S, N < z := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨a, ha⟩ := hb (N + 2)
  obtain ⟨j, -, hj⟩ := ha (N + 1) (by omega)
  exact ⟨_, hj, by omega⟩

/-- Piecewise syndeticity is partition regular. -/
theorem PS.union {A B : Set ℕ} (h : PS (A ∪ B)) : PS A ∨ PS B := by
  obtain ⟨b, hb⟩ := h
  refine or_iff_not_imp_left.2 fun hA => ?_
  obtain ⟨M, hM⟩ := not_forall.1 (not_exists.1 hA b)
  refine ⟨M + b, fun L => ?_⟩
  obtain ⟨a, ha⟩ := hb (L + M)
  refine ⟨a, fun i hi => by_contra fun hc => hM ⟨a + i, fun k hk => ?_⟩⟩
  obtain ⟨j, hj, hm | hm⟩ := ha (i + k) (by omega)
  · exact ⟨j, hj, (add_assoc a i k).symm ▸ hm⟩
  · exact (hc ⟨k + j, by omega, (by omega : a + (i + k) + j = a + i + (k + j)) ▸ hm⟩).elim

theorem PS.exists_mem {κ : Type*} {T : Finset κ} {E : κ → Set ℕ} (h : PS (⋃ t ∈ T, E t)) :
    ∃ t ∈ T, PS (E t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using h.exists_gt 0
  | insert t T _ ih =>
    rw [Finset.set_biUnion_insert] at h
    rcases h.union with h | h
    · exact ⟨t, Finset.mem_insert_self _ _, h⟩
    · exact (ih h).imp fun s hs => ⟨Finset.mem_insert_of_mem hs.1, hs.2⟩

/-- The sum of the coordinates maps a combinatorial line of `ι → Fin (K + 1)` onto an arithmetic
progression with `K + 1` terms whose common difference `d` satisfies `1 ≤ d ≤ card ι`. -/
theorem line_sum {K : ℕ} {ι : Type*} [Fintype ι] (l : Line (Fin (K + 1)) ι) :
    ∃ d, 0 < d ∧ d ≤ Fintype.card ι ∧
      ∀ x (hx : x < K + 1), ∑ k, (l ⟨x, hx⟩ k : ℕ) = ∑ k, (l 0 k : ℕ) + x * d := by
  refine ⟨(Finset.univ.filter fun k => l.idxFun k = none).card, Finset.card_pos.2
    (l.proper.imp fun k hk => by simp [hk]), Finset.card_le_univ _, fun x hx => ?_⟩
  rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by cases h : l.idxFun k <;> simp [h]

/-- Van der Waerden's theorem for piecewise syndetic sets. By the Hales–Jewett theorem, every
window of bounded length inside an interval on which `B` has bounded gaps contains some `z` with
`z + i * d ∈ B` for all `i ≤ K`, where `1 ≤ d ≤ card ι`. So the union over these `d` is piecewise
syndetic, and `PS.exists_mem` selects one `d`. -/
theorem PS.vdw {B : Set ℕ} (hB : PS B) (K : ℕ) :
    ∃ y, 0 < y ∧ PS {z | ∀ i ≤ K, z + i * y ∈ B} := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨ι, _, hι⟩ := Line.exists_mono_in_high_dimension (Fin (K + 1)) (Fin b)
  have hσ (v : ι → Fin (K + 1)) : ∑ k, (v k : ℕ) ≤ Fintype.card ι * K :=
    (Finset.sum_le_card_nsmul _ _ _ fun k _ => Nat.lt_succ_iff.1 (v k).2).trans_eq (by simp)
  suffices h : PS (⋃ d ∈ Finset.Icc 1 (Fintype.card ι), {z | ∀ i ≤ K, z + i * d ∈ B}) by
    obtain ⟨d, hd, h⟩ := h.exists_mem
    exact ⟨d, (Finset.mem_Icc.1 hd).1, h⟩
  refine ⟨Fintype.card ι * K + b, fun L => ?_⟩
  obtain ⟨a, ha⟩ := hb (L + Fintype.card ι * K)
  refine ⟨a, fun i hi => ?_⟩
  -- colour `v : ι → Fin (K + 1)` by some `f v < b` with `a + (i + ∑ k, v k) + f v ∈ B`
  choose f hf hfB using fun v : ι → Fin (K + 1) =>
    ha (i + ∑ k, (v k : ℕ)) (by have := hσ v; omega)
  obtain ⟨l, j, hl⟩ := hι fun v => ⟨f v, hf v⟩
  obtain ⟨d, hd, hdι, key⟩ := line_sum l
  refine ⟨∑ k, (l 0 k : ℕ) + j, by have := hσ (l 0); omega,
    Set.mem_iUnion₂.2 ⟨d, Finset.mem_Icc.2 ⟨hd, hdι⟩, fun x hx => ?_⟩⟩
  have h := hfB (l ⟨x, Nat.lt_succ_of_le hx⟩)
  rw [show f (l ⟨x, Nat.lt_succ_of_le hx⟩) = j from congrArg Fin.val (hl _), key] at h
  convert h using 1
  omega

/-- The induction on the set `U` of colours that have not been used yet. -/
theorem main {r : ℕ} (c : ℕ → Fin r) (N : ℕ) (U : Finset (Fin r)) :
    ∀ (m : ℕ) (B : Set ℕ), 0 < m → PS B →
      (∀ t ∉ U, ∃ u Y, u * Y = m ∧ ∀ z ∈ B, c (u * z) = t ∧ c (u * z + Y) = t) →
      ∃ x y, N < x ∧ 0 < y ∧ c x = c (x * y) ∧ c x = c (x + y) := by
  induction U using Finset.strongInduction with
  | H U ih =>
    intro m B hm hB hU
    have hB' : PS (⋃ t ∈ (Finset.univ : Finset (Fin r)), {z | z ∈ B ∧ c (m * z) = t}) :=
      hB.mono fun z hz => Set.mem_iUnion₂.2 ⟨_, Finset.mem_univ _, hz, rfl⟩
    obtain ⟨t, -, hB₁⟩ := hB'.exists_mem
    by_cases ht : t ∈ U
    · -- `t` is new: refine by van der Waerden and continue with the multiplier `m * (m * y)`
      obtain ⟨y, hy, hD⟩ := hB₁.vdw (m * m)
      refine ih _ (Finset.erase_ssubset ht) (m * (m * y)) _ (by positivity) hD fun s hs => ?_
      rcases eq_or_ne s t with rfl | hst
      · refine ⟨m, m * y, rfl, fun z hz => ⟨?_, ?_⟩⟩
        · simpa using (hz 0 (Nat.zero_le _)).2
        · simpa [mul_add] using (hz 1 (Nat.mul_pos hm hm)).2
      · obtain ⟨u, Y, hu, h⟩ := hU s fun h => hs (Finset.mem_erase.2 ⟨hst, h⟩)
        have hY : Y ≤ m := Nat.le_of_dvd hm (Dvd.intro_left u hu)
        refine ⟨u, Y * (m * y), by rw [← mul_assoc, hu], fun z hz => ⟨?_, ?_⟩⟩
        · exact (h z (by simpa using (hz 0 (Nat.zero_le _)).1)).1
        · have := (h _ (hz (Y * Y) (Nat.mul_le_mul hY hY)).1).1
          rwa [show u * (z + Y * Y * y) = u * z + Y * (m * y) by rw [← hu]; ring] at this
    · -- `t` was used before: `x = u * z`, `y = Y` works since `x * y = m * z`
      obtain ⟨u, Y, rfl, h⟩ := hU t ht
      obtain ⟨z, ⟨hzB, hzt⟩, hzN⟩ := hB₁.exists_gt N
      exact ⟨u * z, Y, hzN.trans_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right hm)),
        Nat.pos_of_mul_pos_left hm, (h z hzB).1.trans (by rw [mul_right_comm, hzt]),
        (h z hzB).1.trans (h z hzB).2.symm⟩

end OMA.Moreira

theorem OMA.solution : type_of% @Green22.green_22.variants.moreira_infinite := by
  intro r c
  refine Set.Infinite.of_image Prod.fst (Set.infinite_of_forall_exists_gt fun N => ?_)
  obtain ⟨x, y, hx, hy, h⟩ := Moreira.main c N Finset.univ 1 Set.univ one_pos
    ⟨1, fun _ => ⟨0, fun _ _ => ⟨0, one_pos, trivial⟩⟩⟩ fun t ht => (ht (Finset.mem_univ t)).elim
  exact ⟨x, ⟨(x, y), ⟨Nat.zero_lt_of_lt hx, hy, h⟩, rfl⟩, hx⟩
