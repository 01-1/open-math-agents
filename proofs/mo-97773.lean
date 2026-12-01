import OMAStatements.S_mo_97773
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Zorn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

open scoped BigOperators

namespace OMA.S_mo_97773

private theorem mean_ext {G : Type*} [Group G] {μ ν : LeftInvariantMean G}
    (h : ∀ s, μ s = ν s) : μ = ν := by
  cases μ
  cases ν
  congr
  exact funext h

private theorem mean_empty {G : Type*} [Group G] (μ : LeftInvariantMean G) :
    μ ∅ = 0 := by
  have h := μ.union ∅ ∅ (by simp)
  change μ (∅ ∪ ∅) = μ ∅ + μ ∅ at h
  simp only [Set.empty_union] at h
  linarith

private theorem mean_mono {G : Type*} [Group G] (μ : LeftInvariantMean G)
    {s t : Set G} (h : s ⊆ t) : μ s ≤ μ t := by
  have he := μ.union s (t \ s) Set.disjoint_sdiff_right
  change μ (s ∪ (t \ s)) = μ s + μ (t \ s) at he
  rw [Set.union_sdiff_cancel h] at he
  exact he.ge.trans' (le_add_of_nonneg_right (μ.nonneg _))

private theorem mean_iUnion {G : Type*} [Group G] {ι : Type*} [Fintype ι]
    (μ : LeftInvariantMean G) (s : ι → Set G)
    (hd : Pairwise (fun i j ↦ Disjoint (s i) (s j))) :
    μ (⋃ i, s i) = ∑ i, μ (s i) := by
  classical
  have aux (a : Finset ι) : μ (⋃ i ∈ a, s i) = ∑ i ∈ a, μ (s i) := by
    induction a using Finset.induction_on with
    | empty => simp [mean_empty]
    | @insert i a hi ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
      have hh : Disjoint (s i) (⋃ j ∈ a, s j) := by
        refine Set.disjoint_iUnion₂_right.mpr fun j hj ↦ hd ?_
        rintro rfl
        exact hi hj
      exact (μ.union _ _ hh).trans (congrArg (μ (s i) + ·) ih)
  simpa using aux Finset.univ

private def fiber {G ι : Type*} (f : G → ι) (i : ι) : Set G := f ⁻¹' {i}

private theorem disjoint_fibers {G ι : Type*} (f : G → ι) :
    Pairwise (fun i j ↦ Disjoint (fiber f i) (fiber f j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  change f x = i at hi
  change f x = j at hj
  exact hij (hi.symm.trans hj)

private theorem union_fibers {G ι : Type*} (f : G → ι) :
    (⋃ i, fiber f i) = Set.univ := by
  ext x
  exact iff_of_true (Set.mem_iUnion.mpr ⟨f x, rfl⟩) (Set.mem_univ x)

private theorem sum_fiber_means {G ι : Type*} [Group G] [Fintype ι]
    (μ : LeftInvariantMean G) (f : G → ι) : ∑ i, μ (fiber f i) = 1 := by
  rw [← mean_iUnion μ _ (disjoint_fibers f), union_fibers]
  exact μ.univ

/-- Translates of a maximal separated set give a finite cover by uniformly small sets. -/
private theorem small_fibers {G : Type*} [Group G] [Infinite G] (m : ℕ) :
    ∃ f : G → Fin (m+1) × Fin (m+1), ∀ (μ : LeftInvariantMean G) i,
      μ (fiber f i) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
  classical
  let g : Fin (m + 1) ↪ G :=
    ⟨fun i ↦ Infinite.natEmbedding G (i : ℕ), by
      intro i j h
      exact Fin.ext ((Infinite.natEmbedding G).injective h)⟩
  let separated : Set (Set G) :=
    {A | ∀ ⦃x y⦄, x ∈ A → y ∈ A → ∀ a b : Fin (m+1), g a * x = g b * y → a = b}
  obtain ⟨A, hA, hmax⟩ := zorn_subset separated (by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    intro x y hx hy a b hab
    obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
    obtain ⟨t, ht, hyt⟩ := Set.mem_sUnion.mp hy
    rcases hchain.total hs ht with hst | hts
    · exact hc ht (hst hxs) hyt a b hab
    · exact hc hs hxs (hts hyt) a b hab)
  have cover (x : G) : ∃ i : Fin (m+1) × Fin (m+1),
      x ∈ (fun y ↦ (g i.1)⁻¹ * g i.2 * y) '' A := by
    by_contra hn
    have hmiss (a b : Fin (m+1)) {y : G} (hy : y ∈ A) :
        g a * x ≠ g b * y := by
      intro h
      exact hn ⟨(a, b), y, hy, by simpa [mul_assoc] using congrArg ((g a)⁻¹ * ·) h.symm⟩
    have hins : insert x A ∈ separated := by
      intro y z hy hz a b hab
      rcases Set.mem_insert_iff.mp hy with hyx | hyA
      · subst y
        rcases Set.mem_insert_iff.mp hz with hzx | hzA
        · subst z
          exact g.injective (mul_right_cancel hab)
        · exact (hmiss a b hzA hab).elim
      · rcases Set.mem_insert_iff.mp hz with hzx | hzA
        · subst z
          exact (hmiss b a hyA hab.symm).elim
        · exact hA hyA hzA a b hab
    have hxA : x ∈ A := hmax hins (Set.subset_insert x A) (Set.mem_insert x A)
    exact hn ⟨(0, 0), x, hxA, by simp⟩
  choose f hf using cover
  refine ⟨f, fun μ i ↦ ?_⟩
  have hdis : Pairwise (fun a b : Fin (m+1) ↦
      Disjoint ((fun x ↦ g a * x) '' A) ((fun x ↦ g b * x) '' A)) := by
    intro a b hab
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    exact hab (hA hx hy a b h.symm)
  have hmass : ((m + 1 : ℕ) : ℝ) * μ A ≤ 1 := by
    calc
      _ = ∑ _ : Fin (m + 1), μ A := by simp [nsmul_eq_mul]
      _ = ∑ a : Fin (m + 1), μ ((fun x ↦ g a * x) '' A) :=
        Finset.sum_congr rfl fun a _ ↦ (μ.translate (g a) A).symm
      _ = μ (⋃ a : Fin (m+1), (fun x ↦ g a * x) '' A) := (mean_iUnion μ _ hdis).symm
      _ ≤ 1 := (mean_mono μ (Set.subset_univ _)).trans_eq μ.univ
  calc
    μ (fiber f i) ≤ μ ((fun y ↦ (g i.1)⁻¹ * g i.2 * y) '' A) :=
      mean_mono μ (by
        intro x hx
        change f x = i at hx
        exact hx ▸ hf x)
    _ = μ A := μ.translate _ _
    _ ≤ _ := (le_div_iff₀ (by positivity)).2 (by rw [mul_comm]; exact hmass)

/-- Rounding a fractional assignment by minimizing the total squared error. -/
private theorem round_assignment {C J : Type*} [Fintype C] [Fintype J]
    [DecidableEq J] [Nonempty J]
    (w : C → J → ℝ) (p : C → J → ℝ) {δ ε : ℝ}
    (hw : ∀ c j, 0 ≤ w c j) (hsmall : ∀ c j, w c j ≤ δ)
    (hweight : ∀ j, ∑ c, w c j = 1)
    (hp : ∀ c j, 0 ≤ p c j) (hprob : ∀ c, ∑ j, p c j = 1)
    (hε : 0 < ε) (hδ : δ * (Fintype.card (J × J) : ℝ) < ε ^ 2) :
    ∃ f : C → J, ∀ j k,
      |(∑ c, if f c = k then w c j else 0) - ∑ c, p c k * w c j| < ε := by
  classical
  let v (c : C) (a : J) (i : J × J) : ℝ := if a = i.2 then w c i.1 else 0
  let err (f : C → J) (i : J × J) : ℝ :=
    ∑ c, (v c (f c) i - p c i.2 * w c i.1)
  let cost (f : C → J) : ℝ := ∑ i, err f i ^ 2
  obtain ⟨f, _, hf⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (C → J)) cost Finset.univ_nonempty
  let d (c : C) (a : J) (i : J × J) : ℝ := v c (f c) i - v c a i
  have update_err (c : C) (a : J) (i : J × J) :
      err (Function.update f c a) i = err f i - d c a i := by
    let s := (Finset.univ : Finset C).erase c
    have hs (b : C) (hb : b ∈ s) : Function.update f c a b = f b :=
      Function.update_of_ne (Finset.ne_of_mem_erase hb) a f
    have hsum : ∑ b ∈ s, (v b (Function.update f c a b) i - p b i.2 * w b i.1) =
        ∑ b ∈ s, (v b (f b) i - p b i.2 * w b i.1) :=
      Finset.sum_congr rfl fun b hb ↦ by rw [hs b hb]
    unfold err d
    rw [← Finset.sum_erase_add Finset.univ
        (fun b ↦ v b (Function.update f c a b) i - p b i.2 * w b i.1) (Finset.mem_univ c),
      ← Finset.sum_erase_add Finset.univ (fun b ↦ v b (f b) i - p b i.2 * w b i.1)
        (Finset.mem_univ c), hsum, Function.update_self]
    ring
  have local_bound (c : C) (a : J) :
      ∑ i, (2 * (err f i * d c a i)) ≤ ∑ i, d c a i ^ 2 := by
    have hmin := hf (Function.update f c a) (Finset.mem_univ _)
    change (∑ i, err f i ^ 2) ≤ ∑ i, err (Function.update f c a) i ^ 2 at hmin
    simp only [update_err, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hmin
    have hr : ∑ i, 2 * (err f i * d c a i) = ∑ i, 2 * err f i * d c a i :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hr]
    linarith only [hmin]
  have d_sq (c : C) (a : J) (i : J × J) : d c a i ^ 2 ≤ δ * w c i.1 := by
    have h := mul_le_mul_of_nonneg_right (hsmall c i.1) (hw c i.1)
    have h0 := h.trans' (mul_self_nonneg (w c i.1))
    unfold d v
    split_ifs <;> nlinarith only [h, h0]
  have expected (c : C) (i : J × J) :
      ∑ a, p c a * d c a i = v c (f c) i - p c i.2 * w c i.1 := by
    unfold d
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob, one_mul]
    congr 1
    simp [v, mul_ite]
  have weighted (c : C) :
      ∑ a, p c a * (∑ i, 2 * (err f i * d c a i)) ≤ ∑ i : J × J, δ * w c i.1 := by
    calc
      _ ≤ ∑ a, p c a * (∑ i : J × J, δ * w c i.1) := by
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left
          ((local_bound c a).trans (Finset.sum_le_sum fun i _ ↦ d_sq c a i)) (hp c a)
      _ = _ := by rw [← Finset.sum_mul, hprob, one_mul]
  have total := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset C)) ↦ weighted c)
  have left_eq :
      (∑ c, ∑ a, p c a * (∑ i, 2 * (err f i * d c a i))) =
        ∑ i, 2 * (err f i ^ 2) := by
    calc
      _ = ∑ c, ∑ i : J × J, ∑ a, p c a * (2 * (err f i * d c a i)) := by
        apply Finset.sum_congr rfl
        intro c _
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ i : J × J, ∑ c, ∑ a, (2 * err f i) * (p c a * d c a i) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [← Finset.mul_sum, expected]
        change (2 * err f i) * err f i = 2 * (err f i ^ 2)
        ring
  have right_eq : (∑ c, ∑ i : J × J, δ * w c i.1) =
      δ * (Fintype.card (J × J) : ℝ) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hweight, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  rw [left_eq, right_eq] at total
  refine ⟨f, fun j k ↦ ?_⟩
  have hle : 2 * (err f (j, k) ^ 2) ≤ ∑ i, 2 * (err f i ^ 2) :=
    Finset.single_le_sum (f := fun i : J × J ↦ 2 * err f i ^ 2)
      (fun i _ ↦ by positivity) (Finset.mem_univ (j, k))
  have habs : |err f (j, k)| < ε := by
    rw [abs_lt]
    constructor <;> by_contra! hbad
    · have := mul_self_le_mul_self (by positivity : 0 ≤ ε) (show ε ≤ -err f (j, k) by linarith)
      nlinarith only [hle, total, hδ, this, sq_nonneg (err f (j, k))]
    · have := mul_self_le_mul_self (by positivity : 0 ≤ ε) hbad
      nlinarith only [hle, total, hδ, this, sq_nonneg (err f (j, k))]
  simpa [err, v, Finset.sum_sub_distrib] using habs

/-- Quadratic scores give a strictly preferred fractional piece for each distinct row. -/
private theorem fractional_shares {A J : Type*} [Fintype A] [Fintype J] [Nonempty J]
    (q : J → A → ℝ) (hq : Function.Injective q)
    (hq0 : ∀ j a, 0 ≤ q j a) (hq1 : ∀ j, ∑ a, q j a = 1) :
    ∃ p : A → J → ℝ, (∀ a j, 0 ≤ p a j) ∧ (∀ a, ∑ j, p a j = 1) ∧
      ∀ j k, k ≠ j → (∑ a, p a k * q j a) < ∑ a, p a j * q j a := by
  classical
  let N : ℝ := Fintype.card J
  have hN : 0 < N := by
    change 0 < (Fintype.card J : ℝ)
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hq_le (j : J) (a : A) : q j a ≤ 1 := by
    rw [← hq1 j]
    exact Finset.single_le_sum (fun b _ ↦ hq0 j b) (Finset.mem_univ a)
  let sq (j : J) : ℝ := ∑ b, q j b ^ 2
  have hs0 (j : J) : 0 ≤ sq j := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs1 (j : J) : sq j ≤ 1 := by
    rw [← hq1 j]
    exact Finset.sum_le_sum fun a _ ↦ by
      nlinarith only [mul_nonneg (hq0 j a) (sub_nonneg.mpr (hq_le j a))]
  let score (j : J) (a : A) : ℝ := 2 * q j a - sq j
  let avg (a : A) : ℝ := (∑ j, score j a) / N
  have havg (a : A) : avg a ≤ 2 := by
    apply (div_le_iff₀ hN).mpr
    calc
      _ ≤ ∑ _ : J, (2 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        dsimp [score]
        linarith only [hq_le j a, hs0 j]
      _ = _ := by simp [N, nsmul_eq_mul, mul_comm]
  let p (a : A) (j : J) : ℝ := (3 + score j a - avg a) / (3 * N)
  refine ⟨p, ?_, ?_, ?_⟩
  · intro a j
    apply div_nonneg _ (by positivity)
    dsimp only [score]
    linarith only [havg a, hs1 j, hq0 j a]
  · intro a
    unfold p
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (N * 3 + (∑ j, score j a) - N * avg a) / (3 * N) = 1
    unfold avg
    (field_simp [ne_of_gt hN]; ring)
  · intro j k hkj
    have hscore (l : J) :
        (∑ a, score l a * q j a) = 2 * (∑ a, q l a * q j a) - sq l := by
      simp only [score, sub_mul, Finset.sum_sub_distrib, mul_assoc,
        ← Finset.mul_sum, hq1, mul_one]
    have hgap : (∑ a, p a j * q j a) - (∑ a, p a k * q j a) =
        (∑ a, (q j a - q k a) ^ 2) / (3 * N) := by
      have hs :
          (∑ a, (score j a - score k a) * q j a) =
            ∑ a, (q j a - q k a) ^ 2 := by
        simp only [sub_mul, Finset.sum_sub_distrib, hscore, sub_sq, Finset.sum_add_distrib]
        have hcross : (∑ a, 2 * q j a * q k a) = 2 * (∑ a, q k a * q j a) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
        rw [hcross]
        simp only [sq, pow_two]
        ring
      rw [← Finset.sum_sub_distrib, ← hs, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ ↦ by unfold p; ring
    have hex : ∃ a, q j a ≠ q k a := by
      by_contra! h
      exact hkj (hq (funext h)).symm
    obtain ⟨a, ha⟩ := hex
    have hpos : 0 < ∑ b, (q j b - q k b) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr ha))
        (Finset.single_le_sum (fun b _ ↦ sq_nonneg (q j b - q k b)) (Finset.mem_univ a))
    exact sub_pos.mp (hgap.symm ▸ div_pos hpos (by positivity))

/-- The mean of a coarser fiber is the sum of the means of its constituent fibers. -/
private theorem mean_comp_fiber {G C A : Type*} [Group G] [Fintype C] [DecidableEq A]
    (μ : LeftInvariantMean G) (f : G → C) (h : C → A) (a : A) :
    μ (fiber (h ∘ f) a) = ∑ c, if h c = a then μ (fiber f c) else 0 := by
  classical
  let S (c : C) : Set G := if h c = a then fiber f c else ∅
  have hu : fiber (h ∘ f) a = ⋃ c, S c := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨f x, by simp [S, show h (f x) = a from hx, fiber]⟩
    · intro hx
      obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hx
      by_cases hh : h c = a
      · have hx' : f x = c := by simpa [S, hh, fiber] using hc
        exact show h (f x) = a from hx' ▸ hh
      · simp [S, hh] at hc
  have hd : Pairwise (fun c d ↦ Disjoint (S c) (S d)) := by
    intro c d hcd
    by_cases hc : h c = a <;> by_cases hd : h d = a <;>
      simp [S, hc, hd, disjoint_fibers f hcd]
  rw [hu, mean_iUnion μ S hd]
  exact Finset.sum_congr rfl fun c _ ↦ by
    by_cases hc : h c = a <;> simp [S, hc, mean_empty]

private theorem mean_fiber_sum {G C A : Type*} [Group G] [Fintype C] [Fintype A]
    [DecidableEq A] (μ : LeftInvariantMean G) (f : G → C) (h : C → A) (p : A → ℝ) :
    (∑ a, p a * μ (fiber (h ∘ f) a)) = ∑ c, p (h c) * μ (fiber f c) := by
  simp only [mean_comp_fiber, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp

private theorem envy_free {G : Type*} [Group G] [Infinite G]
    {n : ℕ} (hn : 0 < n) (μ : Fin n → LeftInvariantMean G) (hμ : Function.Injective μ) :
    ∃ K : Fin n → Set G, (∀ i, (K i).Nonempty) ∧ (⋃ i, K i) = Set.univ ∧
      Pairwise (fun i j ↦ Disjoint (K i) (K j)) ∧
      ∀ j l, l ≠ j → μ j (K l) ≤ μ j (K j) := by
  classical
  let J := Fin n
  let _ : Nonempty J := ⟨⟨0, hn⟩⟩
  have distinguish (j k : J) : ∃ s : Set G, j ≠ k → μ j s ≠ μ k s := by
    by_cases h : j = k
    · exact ⟨∅, fun hne ↦ (hne h).elim⟩
    · by_contra he
      apply h (hμ (mean_ext _))
      intro s
      by_contra hs
      exact he ⟨s, fun _ ↦ hs⟩
  choose witness hwitness using distinguish
  let A := J × J → Bool
  let coarse (x : G) : A := fun i ↦ decide (x ∈ witness i.1 i.2)
  let q (j : J) (a : A) : ℝ := μ j (fiber coarse a)
  have hq : Function.Injective q := by
    intro j k h
    by_contra hne
    let hbit : A → Bool := fun a ↦ a (j, k)
    have hset : fiber (hbit ∘ coarse) true = witness j k := by
      ext x
      simp [fiber, hbit, coarse]
    apply hwitness j k hne
    rw [← hset, mean_comp_fiber, mean_comp_fiber]
    exact Finset.sum_congr rfl fun a _ ↦ by
      change (if hbit a = true then q j a else 0) = (if hbit a = true then q k a else 0)
      rw [congrFun h a]
  obtain ⟨p, hp, hprob, hpref⟩ := fractional_shares q hq
    (fun j a ↦ (μ j).nonneg _) (fun j ↦ sum_fiber_means (μ j) coarse)
  let value (j k : J) : ℝ := ∑ a, p a k * q j a
  let gap (i : J × J) : ℝ := if i.1 = i.2 then 1 else value i.1 i.1 - value i.1 i.2
  obtain ⟨jk, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (J × J)) gap Finset.univ_nonempty
  have hgap : 0 < gap jk := by
    unfold gap
    split_ifs with he
    · norm_num
    · exact sub_pos.mpr (hpref jk.1 jk.2 (Ne.symm he))
  let ε : ℝ := gap jk / 3
  have hε : 0 < ε := by positivity
  have hmargin (j k : J) (hne : k ≠ j) : 2 * ε < value j j - value j k := by
    have hh : gap jk ≤ value j j - value j k := by
      simpa [gap, Ne.symm hne] using hmin (j, k) (Finset.mem_univ _)
    dsimp [ε]
    linarith
  have hc : 0 < (Fintype.card (J × J) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (J × J))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show
      0 < ε ^ 2 / (Fintype.card (J × J) : ℝ) by positivity)
  obtain ⟨fine, hfine⟩ := small_fibers (G := G) m
  let C := A × (Fin (m+1) × Fin (m+1))
  let full (x : G) : C := (coarse x, fine x)
  let w (c : C) (j : J) := μ j (fiber full c)
  have hsmall (c : C) (j : J) : w c j ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
    calc
      w c j ≤ μ j (fiber fine c.2) := mean_mono (μ j) (by
        intro x hx
        change full x = c at hx
        exact congrArg Prod.snd hx)
      _ ≤ _ := hfine (μ j) c.2
  obtain ⟨f, hf⟩ := round_assignment w (fun c k ↦ p c.1 k)
    (fun c j ↦ (μ j).nonneg _) hsmall (fun j ↦ sum_fiber_means (μ j) full)
    (fun c k ↦ hp c.1 k) (fun c ↦ hprob c.1) hε
    ((lt_div_iff₀ hc).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hm))
  let K (k : J) : Set G := fiber (f ∘ full) k
  have close (j k : J) : |μ j (K k) - value j k| < ε := by
    have hval : value j k = ∑ c : C, p c.1 k * w c j :=
      mean_fiber_sum (μ j) full Prod.fst (p · k)
    rw [hval]
    exact (mean_comp_fiber (μ j) full f k).symm ▸ hf j k
  have pref (j k : J) : μ j (K k) ≤ μ j (K j) := by
    by_cases h : k = j
    · rw [h]
    · have a := (abs_lt.mp (close j j)).1
      have b := (abs_lt.mp (close j k)).2
      linarith only [hmargin j k h, a, b]
  refine ⟨K, ?_, union_fibers _, disjoint_fibers _, fun j k _ ↦ pref j k⟩
  intro j
  by_contra he
  have hempty : K j = ∅ := Set.not_nonempty_iff_eq_empty.mp he
  have hz : μ j (K j) = 0 := by rw [hempty, mean_empty]
  have hall (k : J) : μ j (K k) = 0 :=
    le_antisymm ((pref j k).trans_eq hz) ((μ j).nonneg _)
  have hsum := sum_fiber_means (μ j) (f ∘ full)
  change (∑ k, μ j (K k)) = 1 at hsum
  simp [hall] at hsum

end OMA.S_mo_97773

theorem OMA.solution : type_of% @OMA.S_mo_97773.main := by
  intro G _ _ _ n hn μ hμ
  exact OMA.S_mo_97773.envy_free hn μ hμ
