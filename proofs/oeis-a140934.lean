import OMAStatements.S_oeis_a140934

namespace OMA.Proof_oeis_a140934

open OMA.S_oeis_a140934 Filter Topology

/-! ### Part 1: Lindström–Gessel–Viennot determinant for 2 × 11 nondecreasing matrices -/

private def countTrue {L : ℕ} (p : Fin L → Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : Fin L => u.val < t ∧ p u = true)).card

private def countFalse {L : ℕ} (p : Fin L → Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : Fin L => u.val < t ∧ p u = false)).card

private def height {L : ℕ} (i : ℕ) (p : Fin L → Bool) (t : ℕ) : ℕ :=
  i + countTrue p t

private lemma countTrue_zero {L : ℕ} (p : Fin L → Bool) : countTrue p 0 = 0 := by
  simp [countTrue]

private lemma countTrue_succ {L : ℕ} (p : Fin L → Bool) (t : ℕ) :
    countTrue p (t + 1) =
      countTrue p t + if h : t < L then (if p ⟨t, h⟩ = true then 1 else 0) else 0 := by
  unfold countTrue
  by_cases h : t < L
  · simp only [h, ↓reduceDIte]
    by_cases hp : p ⟨t, h⟩ = true
    · simp only [hp, ↓reduceIte]
      have hset : Finset.univ.filter (fun u : Fin L => u.val < t + 1 ∧ p u = true) =
          insert ⟨t, h⟩ (Finset.univ.filter (fun u : Fin L => u.val < t ∧ p u = true)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hlt, hpu⟩
          by_cases hu : u.val = t
          · exact Or.inl hu
          · exact Or.inr ⟨by omega, hpu⟩
        · rintro (hu | ⟨hlt, hpu⟩)
          · have hu' : u = ⟨t, h⟩ := Fin.ext hu
            exact ⟨by omega, by rw [hu']; exact hp⟩
          · exact ⟨by omega, hpu⟩
      rw [hset, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg hp, add_zero]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hpu⟩
        refine ⟨?_, hpu⟩
        by_contra hge
        have hu : u = ⟨t, h⟩ := Fin.ext (show u.val = t by omega)
        rw [hu] at hpu
        exact hp hpu
      · rintro ⟨hlt, hpu⟩
        exact ⟨by omega, hpu⟩
  · simp only [h, ↓reduceDIte, add_zero]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hlt, hpu⟩ <;> exact ⟨by omega, hpu⟩

private lemma countTrue_add_countFalse {L : ℕ} (p : Fin L → Bool) (t : ℕ) (ht : t ≤ L) :
    countTrue p t + countFalse p t = t := by
  unfold countTrue countFalse
  have hunion :
      (Finset.univ.filter (fun u : Fin L => u.val < t ∧ p u = true)) ∪
      (Finset.univ.filter (fun u : Fin L => u.val < t ∧ p u = false)) =
      Finset.univ.filter (fun u : Fin L => u.val < t) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases p u <;> simp
  have hdisj :
      Disjoint (Finset.univ.filter (fun u : Fin L => u.val < t ∧ p u = true))
        (Finset.univ.filter (fun u : Fin L => u.val < t ∧ p u = false)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rw [h1.2.2] at h2
    exact Bool.noConfusion h2.2.2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hbij : (Finset.univ.filter (fun u : Fin L => u.val < t)).card =
      (Finset.univ : Finset (Fin t)).card := by
    refine Finset.card_bij (fun u hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ _ u₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
    · intro v _
      exact ⟨⟨v.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma card_paths_countFalse (L k : ℕ) :
    (Finset.univ.filter (fun p : Fin L → Bool => countFalse p L = k)).card = Nat.choose L k := by
  have hbij : (Finset.univ.filter (fun p : Fin L → Bool => countFalse p L = k)).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin L))).card := by
    refine Finset.card_bij
      (fun p _ => Finset.univ.filter (fun u : Fin L => p u = false)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have heq : Finset.univ.filter (fun u : Fin L => u.val < L ∧ p u = false) =
          Finset.univ.filter (fun u : Fin L => p u = false) := by
        ext u; simp [u.isLt]
      rw [← heq]
      exact hp.2
    · intro p₁ _ p₂ _ heq
      funext u
      have hu : u ∈ Finset.univ.filter (fun v : Fin L => p₁ v = false) ↔
          u ∈ Finset.univ.filter (fun v : Fin L => p₂ v = false) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      cases h1 : p₁ u <;> cases h2 : p₂ u <;> simp_all
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨fun u => decide (u ∉ S), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold countFalse
        have heq : Finset.univ.filter (fun u : Fin L => u.val < L ∧ decide (u ∉ S) = false) = S := by
          ext u
          simp [u.isLt]
        rw [heq]
        exact hS.2
      · ext u; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private def swapTail {L : ℕ} (p q : Fin L → Bool) (t₀ : ℕ) : Fin L → Bool :=
  fun u => if u.val < t₀ then p u else q u

private lemma countTrue_swapTail_le {L : ℕ} (p q : Fin L → Bool) (t₀ t : ℕ) (ht : t ≤ t₀) :
    countTrue (swapTail p q t₀) t = countTrue p t := by
  unfold countTrue swapTail
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hlt, h⟩
  · have hlt0 : u.val < t₀ := by omega
    simp only [hlt0, ↓reduceIte] at h
    exact ⟨hlt, h⟩
  · have hlt0 : u.val < t₀ := by omega
    simp only [hlt0, ↓reduceIte]
    exact ⟨hlt, h⟩

private lemma countTrue_split {L : ℕ} (p : Fin L → Bool) (t₀ : ℕ) :
    countTrue p L = countTrue p t₀ +
      (Finset.univ.filter (fun u : Fin L => t₀ ≤ u.val ∧ p u = true)).card := by
  unfold countTrue
  have hunion :
      (Finset.univ.filter (fun u : Fin L => u.val < t₀ ∧ p u = true)) ∪
      (Finset.univ.filter (fun u : Fin L => t₀ ≤ u.val ∧ p u = true)) =
      Finset.univ.filter (fun u : Fin L => u.val < L ∧ p u = true) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hlt : u.val < t₀
    · simp [hlt, u.isLt]
    · simp [hlt, u.isLt, show t₀ ≤ u.val by omega]
  have hdisj :
      Disjoint (Finset.univ.filter (fun u : Fin L => u.val < t₀ ∧ p u = true))
        (Finset.univ.filter (fun u : Fin L => t₀ ≤ u.val ∧ p u = true)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma countTrue_swapTail_full {L : ℕ} (p q : Fin L → Bool) (t₀ : ℕ) :
    countTrue (swapTail p q t₀) L + countTrue q t₀ = countTrue p t₀ + countTrue q L := by
  rw [countTrue_split (swapTail p q t₀) t₀, countTrue_split q t₀, countTrue_swapTail_le p q t₀ t₀ le_rfl]
  have hge : Finset.univ.filter (fun u : Fin L => t₀ ≤ u.val ∧ swapTail p q t₀ u = true) =
      Finset.univ.filter (fun u : Fin L => t₀ ≤ u.val ∧ q u = true) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold swapTail
    constructor <;> rintro ⟨hge, h⟩
    · have hnot : ¬ u.val < t₀ := by omega
      simp only [hnot, ↓reduceIte] at h
      exact ⟨hge, h⟩
    · have hnot : ¬ u.val < t₀ := by omega
      simp only [hnot, ↓reduceIte]
      exact ⟨hge, h⟩
  rw [hge]
  ring

private lemma swapTail_swapTail {L : ℕ} (p q : Fin L → Bool) (t₀ : ℕ) :
    swapTail (swapTail p q t₀) (swapTail q p t₀) t₀ = p := by
  funext u
  unfold swapTail
  split_ifs <;> rfl

private def HasCross2 (n : ℕ) (p q : Fin (n + 11) → Bool) : Prop :=
  ∃ t : Fin (n + 12), height 0 p t.val = height 1 q t.val

private instance (n : ℕ) (p q : Fin (n + 11) → Bool) : Decidable (HasCross2 n p q) := by
  unfold HasCross2
  infer_instance

private lemma noCross2_lt (n : ℕ) (p q : Fin (n + 11) → Bool) (hnc : ¬ HasCross2 n p q) :
    ∀ t : ℕ, t ≤ n + 11 → height 0 p t < height 1 q t := by
  intro t
  induction t with
  | zero =>
    intro _
    simp [height, countTrue_zero]
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hne : height 0 p (t + 1) ≠ height 1 q (t + 1) := fun h => hnc ⟨⟨t + 1, by omega⟩, h⟩
    have ha := countTrue_succ p t
    have hb := countTrue_succ q t
    unfold height at hprev hne ⊢
    split_ifs at ha hb <;> omega

private lemma swapped_hasCross2 (n : ℕ) (p q : Fin (n + 11) → Bool)
    (hp : countFalse p (n + 11) = 10) (hq : countFalse q (n + 11) = 12) :
    HasCross2 n p q := by
  by_contra hnc
  have hlt := noCross2_lt n p q hnc (n + 11) le_rfl
  have htp := countTrue_add_countFalse p (n + 11) le_rfl
  have htq := countTrue_add_countFalse q (n + 11) le_rfl
  unfold height at hlt
  omega

private lemma card_cross2_eq (n : ℕ) :
    ((Finset.univ : Finset ((Fin (n + 11) → Bool) × (Fin (n + 11) → Bool))).filter
      (fun pq => countFalse pq.1 (n + 11) = 11 ∧ countFalse pq.2 (n + 11) = 11 ∧
        HasCross2 n pq.1 pq.2)).card =
    Nat.choose (n + 11) 10 * Nat.choose (n + 11) 12 := by
  let A := (Finset.univ : Finset ((Fin (n + 11) → Bool) × (Fin (n + 11) → Bool))).filter
    (fun pq => countFalse pq.1 (n + 11) = 11 ∧ countFalse pq.2 (n + 11) = 11 ∧
      HasCross2 n pq.1 pq.2)
  let B := (Finset.univ : Finset ((Fin (n + 11) → Bool) × (Fin (n + 11) → Bool))).filter
    (fun pq => countFalse pq.1 (n + 11) = 10 ∧ countFalse pq.2 (n + 11) = 12)
  have hB : B.card = Nat.choose (n + 11) 10 * Nat.choose (n + 11) 12 := by
    have heq : B =
        (Finset.univ.filter (fun p : Fin (n + 11) → Bool => countFalse p (n + 11) = 10)) ×ˢ
        (Finset.univ.filter (fun q : Fin (n + 11) → Bool => countFalse q (n + 11) = 12)) := by
      ext ⟨p, q⟩
      simp [B]
    rw [heq, Finset.card_product, card_paths_countFalse, card_paths_countFalse]
  rw [← hB]
  classical
  let f : (Fin (n + 11) → Bool) × (Fin (n + 11) → Bool) →
      (Fin (n + 11) → Bool) × (Fin (n + 11) → Bool) := fun pq =>
    if h : ∃ t, height 0 pq.1 t = height 1 pq.2 t then
      let t₀ := Nat.find h
      (swapTail pq.1 pq.2 t₀, swapTail pq.2 pq.1 t₀)
    else pq
  have hf_prop : ∀ p q : Fin (n + 11) → Bool, HasCross2 n p q →
      let pq' := f (p, q)
      HasCross2 n pq'.1 pq'.2 ∧
      f pq' = (p, q) ∧
      height 0 pq'.1 (n + 11) = height 1 q (n + 11) ∧
      height 1 pq'.2 (n + 11) = height 0 p (n + 11) := by
    intro p q ⟨t_w, ht_w⟩
    have hex : ∃ t, height 0 p t = height 1 q t := ⟨t_w.val, ht_w⟩
    set t₀ := Nat.find hex
    have ht₀_eq : height 0 p t₀ = height 1 q t₀ := Nat.find_spec hex
    have ht₀_le : t₀ ≤ t_w.val := Nat.find_min' hex ht_w
    have ht₀_lt : t₀ < n + 12 := lt_of_le_of_lt ht₀_le t_w.isLt
    set p' := swapTail p q t₀
    set q' := swapTail q p t₀
    have hf_eq : f (p, q) = (p', q') := by simp only [f, dif_pos hex, t₀, p', q']
    rw [hf_eq]
    have hsame_p : ∀ t ≤ t₀, height 0 p' t = height 0 p t := fun t ht => by
      unfold height; rw [countTrue_swapTail_le p q t₀ t ht]
    have hsame_q : ∀ t ≤ t₀, height 1 q' t = height 1 q t := fun t ht => by
      unfold height; rw [countTrue_swapTail_le q p t₀ t ht]
    have hc' : HasCross2 n p' q' :=
      ⟨⟨t₀, ht₀_lt⟩, by rw [hsame_p t₀ le_rfl, hsame_q t₀ le_rfl]; exact ht₀_eq⟩
    have hex' : ∃ t, height 0 p' t = height 1 q' t :=
      ⟨t₀, by rw [hsame_p t₀ le_rfl, hsame_q t₀ le_rfl]; exact ht₀_eq⟩
    have ht₀' : Nat.find hex' = t₀ := by
      apply le_antisymm
      · exact Nat.find_min' hex' (by rw [hsame_p t₀ le_rfl, hsame_q t₀ le_rfl]; exact ht₀_eq)
      · by_contra hlt
        have hlt' : Nat.find hex' < t₀ := Nat.lt_of_not_ge hlt
        have hs := Nat.find_spec hex'
        rw [hsame_p _ (le_of_lt hlt'), hsame_q _ (le_of_lt hlt')] at hs
        exact Nat.find_min hex hlt' hs
    have hinvol : f (p', q') = (p, q) := by
      simp only [f, dif_pos hex', ht₀']
      exact Prod.ext (swapTail_swapTail p q t₀) (swapTail_swapTail q p t₀)
    have hfull1 : countTrue p' (n + 11) + countTrue q t₀ = countTrue p t₀ + countTrue q (n + 11) :=
      countTrue_swapTail_full p q t₀
    have hfull2 : countTrue q' (n + 11) + countTrue p t₀ = countTrue q t₀ + countTrue p (n + 11) :=
      countTrue_swapTail_full q p t₀
    have hend1 : height 0 p' (n + 11) = height 1 q (n + 11) := by
      unfold height at ht₀_eq ⊢; omega
    have hend2 : height 1 q' (n + 11) = height 0 p (n + 11) := by
      unfold height at ht₀_eq ⊢; omega
    exact ⟨hc', hinvol, hend1, hend2⟩
  refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
  · intro ⟨p, q⟩ hx
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hp := hf_prop p q hx.2.2
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := countTrue_add_countFalse p (n + 11) le_rfl
    have h2 := countTrue_add_countFalse q (n + 11) le_rfl
    have h3 := countTrue_add_countFalse (f (p, q)).1 (n + 11) le_rfl
    have h4 := countTrue_add_countFalse (f (p, q)).2 (n + 11) le_rfl
    have he1 := hp.2.2.1; have he2 := hp.2.2.2
    unfold height at he1 he2
    omega
  · intro ⟨p₁, q₁⟩ hx₁ ⟨p₂, q₂⟩ hx₂ heq
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have h1 := (hf_prop p₁ q₁ hx₁.2.2).2.1
    have h2 := (hf_prop p₂ q₂ hx₂.2.2).2.1
    rw [← h1, ← h2, heq]
  · intro ⟨p, q⟩ hy
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hc := swapped_hasCross2 n p q hy.1 hy.2
    have hp := hf_prop p q hc
    refine ⟨f (p, q), ?_, hp.2.1⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := countTrue_add_countFalse p (n + 11) le_rfl
    have h2 := countTrue_add_countFalse q (n + 11) le_rfl
    have h3 := countTrue_add_countFalse (f (p, q)).1 (n + 11) le_rfl
    have h4 := countTrue_add_countFalse (f (p, q)).2 (n + 11) le_rfl
    have he1 := hp.2.2.1; have he2 := hp.2.2.2
    unfold height at he1 he2
    exact ⟨by omega, by omega, hp.1⟩

private def rowToPath {n : ℕ} (r : Fin 11 → Fin (n + 1)) : Fin (n + 11) → Bool :=
  fun u => !decide (∃ j : Fin 11, j.val + (r j).val = u.val)

private lemma rowToPath_countFalse {n : ℕ} (r : Fin 11 → Fin (n + 1)) (hr : Monotone r) (t : ℕ) :
    countFalse (rowToPath r) t = (Finset.univ.filter (fun j : Fin 11 => j.val + (r j).val < t)).card := by
  unfold countFalse rowToPath
  symm
  refine Finset.card_bij (fun j _ => ⟨j.val + (r j).val, by have := j.isLt; have := (r j).isLt; omega⟩) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, hj.2, ?_⟩
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    exact ⟨j, rfl⟩
  · intro j₁ _ j₂ _ heq
    have hv : j₁.val + (r j₁).val = j₂.val + (r j₂).val := Fin.mk.inj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (r j₁).val ≤ (r j₂).val := hr (le_of_lt hlt)
      omega
    · have hle : (r j₂).val ≤ (r j₁).val := hr (le_of_lt hgt)
      omega
  · intro u hu
    rw [Finset.mem_filter] at hu
    have hmem := hu.2.2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, Fin.ext hj⟩

private lemma le_of_countFalse_le {n : ℕ} {f g : Fin 11 → Fin (n + 1)}
    (hf : Monotone f) (hg : Monotone g)
    (hcf : ∀ t ≤ n + 11, countFalse (rowToPath g) t ≤ countFalse (rowToPath f) t) :
    ∀ j : Fin 11, f j ≤ g j := by
  intro j
  have ht_le : j.val + (g j).val + 1 ≤ n + 11 := by have := j.isLt; have := (g j).isLt; omega
  have h1 := hcf (j.val + (g j).val + 1) ht_le
  rw [rowToPath_countFalse f hf, rowToPath_countFalse g hg] at h1
  have hsub : Finset.univ.filter (fun k : Fin 11 => k ≤ j) ⊆
      Finset.univ.filter (fun k : Fin 11 => k.val + (g k).val < j.val + (g j).val + 1) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    have hgk : (g k).val ≤ (g j).val := hg hk.2
    exact ⟨Finset.mem_univ _, by have : k.val ≤ j.val := hk.2; omega⟩
  have hcard_le : j.val + 1 ≤ (Finset.univ.filter (fun k : Fin 11 => k ≤ j)).card := by
    have hbij : (Finset.univ.filter (fun k : Fin 11 => k ≤ j)).card =
        (Finset.univ : Finset (Fin (j.val + 1))).card := by
      refine Finset.card_bij (fun k hk => ⟨k.val, by
          have : k.val ≤ j.val := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ _ k₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro v _
        exact ⟨⟨v.val, by have := j.isLt; have := v.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change v.val ≤ j.val; have := v.isLt; omega⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hcard_f : j.val + 1 ≤ (Finset.univ.filter (fun k : Fin 11 =>
      k.val + (f k).val < j.val + (g j).val + 1)).card :=
    le_trans hcard_le (le_trans (Finset.card_le_card hsub) h1)
  by_contra hgt
  have hgt' : (g j).val < (f j).val := not_le.mp hgt
  have hsub_lt : Finset.univ.filter (fun k : Fin 11 =>
      k.val + (f k).val < j.val + (g j).val + 1) ⊆
      Finset.univ.filter (fun k : Fin 11 => k.val < j.val) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    have hjk : j ≤ k := by change j.val ≤ k.val; omega
    have hfk : (f j).val ≤ (f k).val := hf hjk
    omega
  have hcard_lt : (Finset.univ.filter (fun k : Fin 11 => k.val < j.val)).card = j.val := by
    have hbij : (Finset.univ.filter (fun k : Fin 11 => k.val < j.val)).card =
        (Finset.univ : Finset (Fin j.val)).card := by
      refine Finset.card_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ _ k₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro v _
        exact ⟨⟨v.val, by have := j.isLt; have := v.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have := Finset.card_le_card hsub_lt
  omega

private lemma path_to_row {n : ℕ} (p : Fin (n + 11) → Bool) (hp : countFalse p (n + 11) = 11) :
    ∃ r : Fin 11 → Fin (n + 1), Monotone r ∧ rowToPath r = p := by
  let S := Finset.univ.filter (fun u : Fin (n + 11) => p u = false)
  have hScard : S.card = 11 := by
    have heq : Finset.univ.filter (fun u : Fin (n + 11) => u.val < n + 11 ∧ p u = false) = S := by
      ext u; simp [S, u.isLt]
    rw [← heq]
    exact hp
  let e : Fin 11 ↪o Fin (n + 11) := S.orderEmbOfFin hScard
  have he_ge : ∀ j : Fin 11, j.val ≤ (e j).val := by
    intro j
    induction' hj : j.val with k ih generalizing j
    · omega
    · have hlt : (⟨k, by omega⟩ : Fin 11) < j := by change k < j.val; omega
      have h1 := ih ⟨k, by omega⟩ rfl
      have h2 : (e ⟨k, by omega⟩).val < (e j).val := e.strictMono hlt
      omega
  have he_le : ∀ j : Fin 11, (e j).val ≤ j.val + n := by
    intro j
    suffices ∀ d : ℕ, ∀ j : Fin 11, j.val + d = 10 → (e j).val + d ≤ n + 10 by
      have := this (10 - j.val) j (by have := j.isLt; omega)
      omega
    intro d
    induction d with
    | zero =>
      intro j hj
      have := (e j).isLt
      omega
    | succ d ih =>
      intro j hj
      have hj1 : j.val + 1 < 11 := by omega
      have hlt : j < ⟨j.val + 1, hj1⟩ := by change j.val < j.val + 1; omega
      have h1 := ih ⟨j.val + 1, hj1⟩ (by dsimp only; omega)
      have h2 : (e j).val < (e ⟨j.val + 1, hj1⟩).val := e.strictMono hlt
      omega
  refine ⟨fun j => ⟨(e j).val - j.val, by have := he_le j; omega⟩, ?_, ?_⟩
  · intro j₁ j₂ h12
    change (e j₁).val - j₁.val ≤ (e j₂).val - j₂.val
    suffices ∀ d : ℕ, ∀ a b : Fin 11, a.val + d = b.val → (e a).val - a.val ≤ (e b).val - b.val by
      exact this (j₂.val - j₁.val) j₁ j₂
        (by change j₁.val + (j₂.val - j₁.val) = j₂.val; have : j₁.val ≤ j₂.val := h12; omega)
    intro d
    induction d with
    | zero =>
      intro a b hab
      have : a = b := Fin.ext (by omega)
      subst this; exact le_rfl
    | succ d ih =>
      intro a b hab
      have ha1 : a.val + 1 < 11 := by have := b.isLt; omega
      have hlt : a < ⟨a.val + 1, ha1⟩ := by change a.val < a.val + 1; omega
      have hstep : (e a).val < (e ⟨a.val + 1, ha1⟩).val := e.strictMono hlt
      have hrest := ih ⟨a.val + 1, ha1⟩ b (by dsimp only; omega)
      have hga := he_ge a
      have hga1 := he_ge ⟨a.val + 1, ha1⟩
      dsimp only at hga1 hstep hrest
      omega
  · funext u
    unfold rowToPath
    have hiff : (∃ j : Fin 11, j.val + ((e j).val - j.val) = u.val) ↔ u ∈ S := by
      constructor
      · rintro ⟨j, hj⟩
        have hgj := he_ge j
        have hu : u = e j := Fin.ext (by omega)
        rw [hu]
        exact Finset.orderEmbOfFin_mem S hScard j
      · intro hu
        have hmem : u ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin S hScard]
          exact hu
        obtain ⟨j, hj⟩ := hmem
        refine ⟨j, ?_⟩
        have hgj := he_ge j
        have := congrArg Fin.val hj
        omega
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
    cases hpu : p u
    · simp only [Bool.not_eq_false', decide_eq_true_eq]
      exact hiff.mpr hpu
    · simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hex
      have := hiff.mp hex
      rw [hpu] at this
      exact Bool.noConfusion this

private lemma a_add_cross (n : ℕ) :
    a n + Nat.choose (n + 11) 10 * Nat.choose (n + 11) 12 = (Nat.choose (n + 11) 11) ^ 2 := by
  have ha_bij : a n =
      ((Finset.univ : Finset ((Fin (n + 11) → Bool) × (Fin (n + 11) → Bool))).filter
        (fun pq => countFalse pq.1 (n + 11) = 11 ∧ countFalse pq.2 (n + 11) = 11 ∧
          ¬ HasCross2 n pq.1 pq.2)).card := by
    unfold a
    refine Finset.card_bij (fun M _ => (rowToPath (M 0), rowToPath (M 1))) ?_ ?_ ?_
    · intro M hM
      rw [Finset.mem_filter] at hM ⊢
      obtain ⟨hrow, hcol⟩ := hM.2
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · rw [rowToPath_countFalse (M 0) (hrow 0)]
        have hall : Finset.univ.filter (fun j : Fin 11 => j.val + (M 0 j).val < n + 11) = Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := j.isLt; have := (M 0 j).isLt; omega
        rw [hall, Finset.card_univ, Fintype.card_fin]
      · rw [rowToPath_countFalse (M 1) (hrow 1)]
        have hall : Finset.univ.filter (fun j : Fin 11 => j.val + (M 1 j).val < n + 11) = Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := j.isLt; have := (M 1 j).isLt; omega
        rw [hall, Finset.card_univ, Fintype.card_fin]
      · rintro ⟨t, heq⟩
        have hta := countTrue_add_countFalse (rowToPath (M 0)) t.val (by have := t.isLt; omega)
        have htb := countTrue_add_countFalse (rowToPath (M 1)) t.val (by have := t.isLt; omega)
        have hcf_le : countFalse (rowToPath (M 1)) t.val ≤ countFalse (rowToPath (M 0)) t.val := by
          rw [rowToPath_countFalse (M 1) (hrow 1), rowToPath_countFalse (M 0) (hrow 0)]
          refine Finset.card_le_card fun j hj => ?_
          rw [Finset.mem_filter] at hj ⊢
          have hle : (M 0 j).val ≤ (M 1 j).val := hcol j (by decide)
          exact ⟨Finset.mem_univ _, by omega⟩
        dsimp only at heq
        unfold height at heq
        omega
    · intro M₁ hM₁ M₂ hM₂ heq
      rw [Finset.mem_filter] at hM₁ hM₂
      have h0 : rowToPath (M₁ 0) = rowToPath (M₂ 0) := congrArg Prod.fst heq
      have h1 : rowToPath (M₁ 1) = rowToPath (M₂ 1) := congrArg Prod.snd heq
      funext i
      fin_cases i
      · funext j
        apply le_antisymm
        · exact le_of_countFalse_le (hM₁.2.1 0) (hM₂.2.1 0) (fun t _ => by rw [h0]) j
        · exact le_of_countFalse_le (hM₂.2.1 0) (hM₁.2.1 0) (fun t _ => by rw [h0]) j
      · funext j
        apply le_antisymm
        · exact le_of_countFalse_le (hM₁.2.1 1) (hM₂.2.1 1) (fun t _ => by rw [h1]) j
        · exact le_of_countFalse_le (hM₂.2.1 1) (hM₁.2.1 1) (fun t _ => by rw [h1]) j
    · intro ⟨p, q⟩ hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      obtain ⟨r₀, hr₀, hp₀⟩ := path_to_row p hS.1
      obtain ⟨r₁, hr₁, hp₁⟩ := path_to_row q hS.2.1
      let M : Fin 2 → Fin 11 → Fin (n + 1) := ![r₀, r₁]
      refine ⟨M, ?_, Prod.ext hp₀ hp₁⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i; fin_cases i <;> assumption
      · intro j a b hab
        have hle01 : r₀ j ≤ r₁ j := by
          refine le_of_countFalse_le hr₀ hr₁ (fun t ht => ?_) j
          have hlt := noCross2_lt n p q hS.2.2 t ht
          rw [← hp₀, ← hp₁] at hlt
          have hta := countTrue_add_countFalse (rowToPath r₀) t ht
          have htb := countTrue_add_countFalse (rowToPath r₁) t ht
          unfold height at hlt
          omega
        fin_cases a <;> fin_cases b
        · exact le_rfl
        · exact hle01
        · exact absurd hab (by decide)
        · exact le_rfl
  rw [ha_bij, ← card_cross2_eq n]
  let S := (Finset.univ : Finset ((Fin (n + 11) → Bool) × (Fin (n + 11) → Bool))).filter
    (fun pq => countFalse pq.1 (n + 11) = 11 ∧ countFalse pq.2 (n + 11) = 11)
  have hS : S.card = (Nat.choose (n + 11) 11) ^ 2 := by
    have heq : S =
        (Finset.univ.filter (fun p : Fin (n + 11) → Bool => countFalse p (n + 11) = 11)) ×ˢ
        (Finset.univ.filter (fun q : Fin (n + 11) → Bool => countFalse q (n + 11) = 11)) := by
      ext ⟨p, q⟩; simp [S]
    rw [heq, Finset.card_product, card_paths_countFalse, sq]
  rw [← hS]
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun pq => HasCross2 n pq.1 pq.2)
  have h1 : S.filter (fun pq => HasCross2 n pq.1 pq.2) =
      (Finset.univ : Finset ((Fin (n + 11) → Bool) × (Fin (n + 11) → Bool))).filter
        (fun pq => countFalse pq.1 (n + 11) = 11 ∧ countFalse pq.2 (n + 11) = 11 ∧
          HasCross2 n pq.1 pq.2) := by
    ext pq; simp [S, and_assoc]
  have h2 : S.filter (fun pq => ¬ HasCross2 n pq.1 pq.2) =
      (Finset.univ : Finset ((Fin (n + 11) → Bool) × (Fin (n + 11) → Bool))).filter
        (fun pq => countFalse pq.1 (n + 11) = 11 ∧ countFalse pq.2 (n + 11) = 11 ∧
          ¬ HasCross2 n pq.1 pq.2) := by
    ext pq; simp [S, and_assoc]
  rw [h1, h2] at hpart
  linarith

/-! ### Part 2: Closed forms (Berselli, Narayana, pronic product, Hardin's 6 empirical formulas) -/

private lemma a_berselli_closed (n : ℕ) :
    (a n : ℚ) = (((n : ℚ) + 12) / (12 * (n : ℚ) + 12)) * (Nat.choose (n + 11) 11 : ℚ) ^ 2 := by
  have hadd : (a n : ℚ) + (Nat.choose (n + 11) 10 : ℚ) * (Nat.choose (n + 11) 12 : ℚ) =
      (Nat.choose (n + 11) 11 : ℚ) ^ 2 := by exact_mod_cast a_add_cross n
  have h10 : (Nat.choose (n + 11) 10 : ℚ) * ((n : ℚ) + 1) =
      11 * (Nat.choose (n + 11) 11 : ℚ) := by
    have h := Nat.choose_succ_right_eq (n + 11) 10
    have hsub : n + 11 - 10 = n + 1 := by omega
    rw [hsub] at h
    have : Nat.choose (n + 11) 10 * (n + 1) = 11 * Nat.choose (n + 11) 11 := by linarith
    exact_mod_cast this
  have h12 : 12 * (Nat.choose (n + 11) 12 : ℚ) = (n : ℚ) * (Nat.choose (n + 11) 11 : ℚ) := by
    have h := Nat.choose_succ_right_eq (n + 11) 11
    have hsub : n + 11 - 11 = n := by omega
    rw [hsub] at h
    have : 12 * Nat.choose (n + 11) 12 = n * Nat.choose (n + 11) 11 := by linarith
    exact_mod_cast this
  have hne : (12 * (n : ℚ) + 12) ≠ 0 := by positivity
  have hprod : (12 * (n : ℚ) + 12) *
      ((Nat.choose (n + 11) 10 : ℚ) * (Nat.choose (n + 11) 12 : ℚ)) =
      11 * (n : ℚ) * (Nat.choose (n + 11) 11 : ℚ) ^ 2 := by
    calc
      (12 * (n : ℚ) + 12) * ((Nat.choose (n + 11) 10 : ℚ) * (Nat.choose (n + 11) 12 : ℚ))
        = ((Nat.choose (n + 11) 10 : ℚ) * ((n : ℚ) + 1)) * (12 * (Nat.choose (n + 11) 12 : ℚ)) := by ring
      _ = (11 * (Nat.choose (n + 11) 11 : ℚ)) * ((n : ℚ) * (Nat.choose (n + 11) 11 : ℚ)) := by
          rw [h10, h12]
      _ = 11 * (n : ℚ) * (Nat.choose (n + 11) 11 : ℚ) ^ 2 := by ring
  field_simp
  nlinarith

private lemma a_narayana (n : ℕ) :
    (n + 12) * a n = Nat.choose (n + 12) 12 * Nat.choose (n + 12) 11 := by
  have h1 := a_berselli_closed n
  have hc12 : 12 * (Nat.choose (n + 12) 12 : ℚ) =
      ((n : ℚ) + 12) * (Nat.choose (n + 11) 11 : ℚ) := by
    have h := Nat.add_one_mul_choose_eq (n + 11) 11
    have hnat : (n + 12) * Nat.choose (n + 11) 11 = Nat.choose (n + 12) 12 * 12 := by
      simpa [Nat.add_assoc] using h
    have : 12 * Nat.choose (n + 12) 12 = (n + 12) * Nat.choose (n + 11) 11 := by linarith
    exact_mod_cast this
  have hc11 : ((n : ℚ) + 1) * (Nat.choose (n + 12) 11 : ℚ) =
      ((n : ℚ) + 12) * (Nat.choose (n + 11) 11 : ℚ) := by
    have h := Nat.choose_succ_right_eq (n + 12) 11
    have hsub : n + 12 - 11 = n + 1 := by omega
    rw [hsub] at h
    have h12' : 12 * Nat.choose (n + 12) 12 = (n + 1) * Nat.choose (n + 12) 11 := by linarith
    have h12Q : 12 * (Nat.choose (n + 12) 12 : ℚ) =
        ((n : ℚ) + 1) * (Nat.choose (n + 12) 11 : ℚ) := by exact_mod_cast h12'
    linarith
  have hne : (12 * (n : ℚ) + 12) ≠ 0 := by positivity
  have hQ : ((n : ℚ) + 12) * (a n : ℚ) =
      (Nat.choose (n + 12) 12 : ℚ) * (Nat.choose (n + 12) 11 : ℚ) := by
    have h1' : (12 * (n : ℚ) + 12) * (a n : ℚ) =
        ((n : ℚ) + 12) * (Nat.choose (n + 11) 11 : ℚ) ^ 2 := by
      rw [h1]; field_simp
    have h2 : (12 * (n : ℚ) + 12) * (((n : ℚ) + 12) * (a n : ℚ)) =
        (12 * (n : ℚ) + 12) * ((Nat.choose (n + 12) 12 : ℚ) * (Nat.choose (n + 12) 11 : ℚ)) := by
      calc
        (12 * (n : ℚ) + 12) * (((n : ℚ) + 12) * (a n : ℚ))
          = ((n : ℚ) + 12) * ((12 * (n : ℚ) + 12) * (a n : ℚ)) := by ring
        _ = ((n : ℚ) + 12) * (((n : ℚ) + 12) * (Nat.choose (n + 11) 11 : ℚ) ^ 2) := by rw [h1']
        _ = (((n : ℚ) + 12) * (Nat.choose (n + 11) 11 : ℚ)) *
            (((n : ℚ) + 12) * (Nat.choose (n + 11) 11 : ℚ)) := by ring
        _ = (12 * (Nat.choose (n + 12) 12 : ℚ)) * (((n : ℚ) + 1) * (Nat.choose (n + 12) 11 : ℚ)) := by
            rw [hc12, hc11]
        _ = (12 * (n : ℚ) + 12) * ((Nat.choose (n + 12) 12 : ℚ) * (Nat.choose (n + 12) 11 : ℚ)) := by
            ring
    exact mul_left_cancel₀ hne h2
  exact_mod_cast hQ

private lemma a_succ_ratio (n : ℕ) :
    (a (n + 1) : ℚ) = (a n : ℚ) * ((((n : ℚ) + 12) * ((n : ℚ) + 13)) / (((n : ℚ) + 1) * ((n : ℚ) + 2))) := by
  have h0 := a_berselli_closed n
  have h1 := a_berselli_closed (n + 1)
  have hc : ((n : ℚ) + 1) * (Nat.choose (n + 12) 11 : ℚ) =
      ((n : ℚ) + 12) * (Nat.choose (n + 11) 11 : ℚ) := by
    have h := Nat.add_one_mul_choose_eq (n + 11) 11
    have h2 := Nat.choose_succ_right_eq (n + 12) 11
    have hsub : n + 12 - 11 = n + 1 := by omega
    rw [hsub] at h2
    have : (n + 1) * Nat.choose (n + 12) 11 = (n + 12) * Nat.choose (n + 11) 11 := by
      have : (n + 12) * Nat.choose (n + 11) 11 = Nat.choose (n + 12) 12 * 12 := by
        simpa [Nat.add_assoc] using h
      linarith
    exact_mod_cast this
  rw [h0, h1]
  rw [show n + 1 + 11 = n + 12 by omega]
  push_cast
  have hne1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hne2 : ((n : ℚ) + 2) ≠ 0 := by positivity
  have hne3 : (12 * ((n : ℚ) + 1) + 12) ≠ 0 := by positivity
  have hne4 : (12 * (n : ℚ) + 12) ≠ 0 := by positivity
  have hsq : ((n : ℚ) + 1) ^ 2 * (Nat.choose (n + 12) 11 : ℚ) ^ 2 =
      ((n : ℚ) + 12) ^ 2 * (Nat.choose (n + 11) 11 : ℚ) ^ 2 := by
    calc
      ((n : ℚ) + 1) ^ 2 * (Nat.choose (n + 12) 11 : ℚ) ^ 2
        = (((n : ℚ) + 1) * (Nat.choose (n + 12) 11 : ℚ)) ^ 2 := by ring
      _ = (((n : ℚ) + 12) * (Nat.choose (n + 11) 11 : ℚ)) ^ 2 := by rw [hc]
      _ = ((n : ℚ) + 12) ^ 2 * (Nat.choose (n + 11) 11 : ℚ) ^ 2 := by ring
  field_simp
  nlinarith

private lemma a_zero : (a 0 : ℚ) = 1 := by
  have h := a_berselli_closed 0
  norm_num at h
  exact_mod_cast h

private lemma a_pronic_prod (n : ℕ) :
    (a n : ℚ) = ∏ i ∈ Finset.Icc 1 11,
      ((((n + i) * (n + i + 1) : ℕ) : ℚ) / (((i * (i + 1) : ℕ) : ℚ))) := by
  induction n with
  | zero =>
    rw [a_zero]
    symm
    refine Finset.prod_eq_one fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hne : (((i * (i + 1) : ℕ) : ℚ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    simp only [zero_add]
    exact div_self hne
  | succ n ih =>
    rw [a_succ_ratio n, ih]
    have hshift :
        (∏ i ∈ Finset.Icc 1 11,
          ((((n + 1 + i) * (n + 1 + i + 1) : ℕ) : ℚ) / (((i * (i + 1) : ℕ) : ℚ)))) =
        (∏ i ∈ Finset.Icc 1 11,
          ((((n + i) * (n + i + 1) : ℕ) : ℚ) / (((i * (i + 1) : ℕ) : ℚ)))) *
        ((((n : ℚ) + 12) * ((n : ℚ) + 13)) / (((n : ℚ) + 1) * ((n : ℚ) + 2))) := by
      have h1 : (∏ i ∈ Finset.Icc 1 11, ((((n + 1 + i) * (n + 1 + i + 1) : ℕ) : ℚ))) =
          (∏ i ∈ Finset.Icc 2 12, ((((n + i) * (n + i + 1) : ℕ) : ℚ))) := by
        refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
        · intro _ _ _ _ h; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro i _; congr 1; ring_nf
      rw [Finset.prod_div_distrib, Finset.prod_div_distrib, h1]
      have hsplit1 : (∏ i ∈ Finset.Icc 2 12, ((((n + i) * (n + i + 1) : ℕ) : ℚ))) *
          ((((n + 1) * (n + 1 + 1) : ℕ) : ℚ)) =
          (∏ i ∈ Finset.Icc 1 12, ((((n + i) * (n + i + 1) : ℕ) : ℚ))) := by
        have h : Finset.Icc 1 12 = insert 1 (Finset.Icc 2 12) := by decide
        rw [h, Finset.prod_insert (by decide), mul_comm]
      have hsplit2 : (∏ i ∈ Finset.Icc 1 12, ((((n + i) * (n + i + 1) : ℕ) : ℚ))) =
          (∏ i ∈ Finset.Icc 1 11, ((((n + i) * (n + i + 1) : ℕ) : ℚ))) *
          ((((n + 12) * (n + 12 + 1) : ℕ) : ℚ)) := by
        have h : Finset.Icc 1 12 = insert 12 (Finset.Icc 1 11) := by decide
        rw [h, Finset.prod_insert (by decide), mul_comm]
      have hne1 : ((n : ℚ) + 1) ≠ 0 := by positivity
      have hne2 : ((n : ℚ) + 2) ≠ 0 := by positivity
      have hden : (∏ i ∈ Finset.Icc 1 11, (((i * (i + 1) : ℕ) : ℚ))) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        rw [Finset.mem_Icc] at hi
        exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      have hrel : (∏ i ∈ Finset.Icc 2 12, ((((n + i) * (n + i + 1) : ℕ) : ℚ))) *
          (((n : ℚ) + 1) * ((n : ℚ) + 2)) =
          (∏ i ∈ Finset.Icc 1 11, ((((n + i) * (n + i + 1) : ℕ) : ℚ))) *
          (((n : ℚ) + 12) * ((n : ℚ) + 13)) := by
        have h := hsplit1.trans hsplit2
        have hc1 : ((((n + 1) * (n + 1 + 1) : ℕ) : ℚ)) = ((n : ℚ) + 1) * ((n : ℚ) + 2) := by
          push_cast; ring
        have hc2 : ((((n + 12) * (n + 12 + 1) : ℕ) : ℚ)) = ((n : ℚ) + 12) * ((n : ℚ) + 13) := by
          push_cast; ring
        rw [hc1, hc2] at h
        exact h
      field_simp
      nlinarith
    rw [hshift]

private def polyA (x : ℚ) : ℚ :=
  (x + 1) * (x + 2) ^ 2 * (x + 3) ^ 2 * (x + 4) ^ 2 * (x + 5) ^ 2 * (x + 6) ^ 2 *
  (x + 7) ^ 2 * (x + 8) ^ 2 * (x + 9) ^ 2 * (x + 10) ^ 2 * (x + 11) ^ 2 * (x + 12) /
    19120211066880000

private lemma a_eq_polyA (n : ℕ) : (a n : ℚ) = polyA (n : ℚ) := by
  rw [a_pronic_prod n]
  have hIcc : Finset.Icc 1 11 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
  rw [hIcc]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  unfold polyA
  push_cast
  ring

private lemma empFormula_succ_right (p q r : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    empFormula p q (r + 1) =
      empFormula p q r *
        ((Nat.factorial (p + q + r) * Nat.factorial r : ℚ) /
          ((Nat.factorial (p + r) * Nat.factorial (q + r) : ℚ))) := by
  unfold empFormula
  have hs1 : p + q + (r + 1) - 1 = p + q + r := by omega
  simp only [hs1]
  rw [Finset.prod_range_succ]
  have hlast :
      ((Nat.choose (p + q + r) (p + r) * Nat.factorial r : ℚ) /
        (((p + q + r : ℕ) : ℚ) - (r : ℚ)) ^ (r + 1 - r - 1)) =
      (Nat.factorial (p + q + r) * Nat.factorial r : ℚ) /
        (Nat.factorial (p + r) * Nat.factorial q : ℚ) := by
    have hexp : r + 1 - r - 1 = 0 := by omega
    rw [hexp, pow_zero, div_one]
    have hch := Nat.choose_mul_factorial_mul_factorial (show p + r ≤ p + q + r by omega)
    have hsub : p + q + r - (p + r) = q := by omega
    rw [hsub] at hch
    have hchQ : (Nat.choose (p + q + r) (p + r) : ℚ) *
        (Nat.factorial (p + r) : ℚ) * (Nat.factorial q : ℚ) =
        (Nat.factorial (p + q + r) : ℚ) := by exact_mod_cast hch
    have hne1 : (Nat.factorial (p + r) : ℚ) ≠ 0 := by positivity
    have hne2 : (Nat.factorial q : ℚ) ≠ 0 := by positivity
    field_simp
    nlinarith
  rw [hlast]
  have hnum_ratio : ∀ i ∈ Finset.range r,
      (Nat.choose (p + q + r) (p + i) : ℚ) =
        (Nat.choose (p + q + r - 1) (p + i) : ℚ) *
          (((p + q + r : ℕ) : ℚ) / ((q + r - i : ℕ) : ℚ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 := Nat.choose_mul_factorial_mul_factorial (show p + i ≤ p + q + r by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show p + i ≤ p + q + r - 1 by omega)
    have hs1' : p + q + r - (p + i) = q + r - i := by omega
    have hs2' : p + q + r - 1 - (p + i) = q + r - i - 1 := by omega
    rw [hs1'] at h1
    rw [hs2'] at h2
    have hf1 : (p + q + r).factorial = (p + q + r) * (p + q + r - 1).factorial := by
      have : p + q + r = (p + q + r - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      rw [← this]
    have hf2 : (q + r - i).factorial = (q + r - i) * (q + r - i - 1).factorial := by
      have : q + r - i = (q + r - i - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      rw [← this]
    have h1Q : (Nat.choose (p + q + r) (p + i) : ℚ) * ((p + i).factorial : ℚ) *
        ((q + r - i : ℕ) : ℚ) * ((q + r - i - 1).factorial : ℚ) =
        ((p + q + r : ℕ) : ℚ) * ((p + q + r - 1).factorial : ℚ) := by
      rw [hf1, hf2] at h1
      have : Nat.choose (p + q + r) (p + i) * (p + i).factorial * (q + r - i) *
          (q + r - i - 1).factorial = (p + q + r) * (p + q + r - 1).factorial := by linarith
      exact_mod_cast this
    have h2Q : (Nat.choose (p + q + r - 1) (p + i) : ℚ) * ((p + i).factorial : ℚ) *
        ((q + r - i - 1).factorial : ℚ) = ((p + q + r - 1).factorial : ℚ) := by
      exact_mod_cast h2
    have hne1 : ((p + i).factorial : ℚ) ≠ 0 := by positivity
    have hne2 : ((q + r - i - 1).factorial : ℚ) ≠ 0 := by positivity
    have hne3 : ((q + r - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne12 : ((p + i).factorial : ℚ) * ((q + r - i - 1).factorial : ℚ) ≠ 0 := mul_ne_zero hne1 hne2
    field_simp
    apply mul_right_cancel₀ hne12
    calc
      (Nat.choose (p + q + r) (p + i) : ℚ) * ((q + r - i : ℕ) : ℚ) *
          (((p + i).factorial : ℚ) * ((q + r - i - 1).factorial : ℚ))
        = (Nat.choose (p + q + r) (p + i) : ℚ) * ((p + i).factorial : ℚ) *
            ((q + r - i : ℕ) : ℚ) * ((q + r - i - 1).factorial : ℚ) := by ring
      _ = ((p + q + r : ℕ) : ℚ) * ((p + q + r - 1).factorial : ℚ) := h1Q
      _ = ((p + q + r : ℕ) : ℚ) * ((Nat.choose (p + q + r - 1) (p + i) : ℚ) *
            ((p + i).factorial : ℚ) * ((q + r - i - 1).factorial : ℚ)) := by rw [← h2Q]
      _ = (Nat.choose (p + q + r - 1) (p + i) : ℚ) * ((p + q + r : ℕ) : ℚ) *
            (((p + i).factorial : ℚ) * ((q + r - i - 1).factorial : ℚ)) := by ring
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
  have hnum_eq :
      (∏ i ∈ Finset.range r, (Nat.choose (p + q + r) (p + i) * Nat.factorial i : ℚ)) =
      (∏ i ∈ Finset.range r, (Nat.choose (p + q + r - 1) (p + i) * Nat.factorial i : ℚ)) *
        ((((p + q + r : ℕ) : ℚ) ^ r) / (∏ i ∈ Finset.range r, ((q + r - i : ℕ) : ℚ))) := by
    have hcongr :
        (∏ i ∈ Finset.range r, (Nat.choose (p + q + r) (p + i) * Nat.factorial i : ℚ)) =
        ∏ i ∈ Finset.range r,
          ((Nat.choose (p + q + r - 1) (p + i) * Nat.factorial i : ℚ) *
            (((p + q + r : ℕ) : ℚ) / ((q + r - i : ℕ) : ℚ))) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [hnum_ratio i hi]; ring
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_range]
  have hden_eq :
      (∏ i ∈ Finset.range r, (((p + q + r : ℕ) : ℚ) - (i : ℚ)) ^ (r + 1 - i - 1)) =
      (∏ i ∈ Finset.range r, (((p + q + r - 1 : ℕ) : ℚ) - (i : ℚ)) ^ (r - i - 1)) *
        (((p + q + r : ℕ) : ℚ) ^ r) := by
    have href1 := Finset.prod_range_reflect
      (fun i => (((p + q + r : ℕ) : ℚ) - (i : ℚ)) ^ (r + 1 - i - 1)) r
    have href2 := Finset.prod_range_reflect
      (fun i => (((p + q + r - 1 : ℕ) : ℚ) - (i : ℚ)) ^ (r - i - 1)) r
    rw [← href1, ← href2]
    have h1 : (∏ j ∈ Finset.range r,
        (((p + q + r : ℕ) : ℚ) - ((r - 1 - j : ℕ) : ℚ)) ^ (r + 1 - (r - 1 - j) - 1)) =
        ∏ j ∈ Finset.range r, (((p + q + j + 1 : ℕ) : ℚ) ^ (j + 1)) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hsub : ((p + q + r : ℕ) : ℚ) - ((r - 1 - j : ℕ) : ℚ) = ((p + q + j + 1 : ℕ) : ℚ) := by
        have : ((r - 1 - j : ℕ) : ℚ) + ((p + q + j + 1 : ℕ) : ℚ) = ((p + q + r : ℕ) : ℚ) := by
          exact_mod_cast (by omega : r - 1 - j + (p + q + j + 1) = p + q + r)
        linarith
      rw [hsub, show r + 1 - (r - 1 - j) - 1 = j + 1 by omega]
    have h2 : (∏ j ∈ Finset.range r,
        (((p + q + r - 1 : ℕ) : ℚ) - ((r - 1 - j : ℕ) : ℚ)) ^ (r - (r - 1 - j) - 1)) =
        ∏ j ∈ Finset.range r, (((p + q + j : ℕ) : ℚ) ^ j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hsub : ((p + q + r - 1 : ℕ) : ℚ) - ((r - 1 - j : ℕ) : ℚ) = ((p + q + j : ℕ) : ℚ) := by
        have : ((r - 1 - j : ℕ) : ℚ) + ((p + q + j : ℕ) : ℚ) = ((p + q + r - 1 : ℕ) : ℚ) := by
          exact_mod_cast (by omega : r - 1 - j + (p + q + j) = p + q + r - 1)
        linarith
      rw [hsub, show r - (r - 1 - j) - 1 = j by omega]
    rw [h1, h2]
    have hshift : (∏ j ∈ Finset.range (r + 1), (((p + q + j : ℕ) : ℚ) ^ j)) =
        ∏ j ∈ Finset.range r, (((p + q + j + 1 : ℕ) : ℚ) ^ (j + 1)) := by
      rw [Finset.prod_range_succ']
      simp only [pow_zero, mul_one]
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
    rw [← hshift, Finset.prod_range_succ]
  have hfall : (∏ i ∈ Finset.range r, ((q + r - i : ℕ) : ℚ)) * (Nat.factorial q : ℚ) =
      (Nat.factorial (q + r) : ℚ) := by
    have hnat : ∀ k : ℕ, (∏ i ∈ Finset.range k, (q + k - i)) * Nat.factorial q =
        Nat.factorial (q + k) := by
      intro k
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [Finset.prod_range_succ']
        have hcongr : (∏ i ∈ Finset.range m, (q + (m + 1) - (i + 1))) =
            ∏ i ∈ Finset.range m, (q + m - i) :=
          Finset.prod_congr rfl fun i _ => by omega
        rw [hcongr, show q + (m + 1) - 0 = q + m + 1 by omega]
        calc
          ((∏ i ∈ Finset.range m, (q + m - i)) * (q + m + 1)) * q.factorial
            = (q + m + 1) * ((∏ i ∈ Finset.range m, (q + m - i)) * q.factorial) := by ring
          _ = (q + m + 1) * (q + m).factorial := by rw [ihm]
          _ = (q + (m + 1)).factorial := by
              rw [show q + (m + 1) = (q + m) + 1 by omega, Nat.factorial_succ]
    exact_mod_cast hnat r
  have hden0_ne : (∏ i ∈ Finset.range r, (((p + q + r - 1 : ℕ) : ℚ) - (i : ℚ)) ^ (r - i - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [Finset.mem_range] at hi
    refine pow_ne_zero _ ?_
    have : (i : ℚ) < ((p + q + r - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : i < p + q + r - 1)
    linarith
  have hpow_ne : (((p + q + r : ℕ) : ℚ) ^ r) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have hfall_ne : (∏ i ∈ Finset.range r, ((q + r - i : ℕ) : ℚ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact Nat.cast_ne_zero.mpr (by omega)
  have hfq_ne : (Nat.factorial q : ℚ) ≠ 0 := by positivity
  have hfpn_ne : (Nat.factorial (p + r) : ℚ) ≠ 0 := by positivity
  have hfqn_ne : (Nat.factorial (q + r) : ℚ) ≠ 0 := by positivity
  rw [hnum_eq, hden_eq]
  field_simp
  rw [← hfall]
  ring

private def boxProd (p q r : ℕ) : ℚ :=
  ∏ i ∈ Finset.range p, ∏ j ∈ Finset.range q, ∏ k ∈ Finset.range r,
    (((i + j + k + 2 : ℕ) : ℚ) / ((i + j + k + 1 : ℕ) : ℚ))

private lemma prod_ratio_range (a m : ℕ) :
    (∏ i ∈ Finset.range m, (((a + i + 2 : ℕ) : ℚ) / ((a + i + 1 : ℕ) : ℚ))) =
      ((a + m + 1 : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ) := by
  induction m with
  | zero =>
    simp only [Finset.prod_range_zero, add_zero]
    exact (div_self (Nat.cast_ne_zero.mpr (by omega))).symm
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : ((a + m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((a + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    push_cast; ring

private lemma prod_factorial_shift (a m : ℕ) :
    (∏ i ∈ Finset.range m, ((a + i + 1 : ℕ) : ℚ)) * (Nat.factorial a : ℚ) =
      (Nat.factorial (a + m) : ℚ) := by
  have hnat : (∏ i ∈ Finset.range m, (a + i + 1)) * Nat.factorial a = Nat.factorial (a + m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, show a + (m + 1) = (a + m) + 1 by omega, Nat.factorial_succ]
      calc
        (∏ i ∈ Finset.range m, (a + i + 1)) * (a + m + 1) * a.factorial
          = (a + m + 1) * ((∏ i ∈ Finset.range m, (a + i + 1)) * a.factorial) := by ring
        _ = (a + m + 1) * (a + m).factorial := by rw [ih]
  exact_mod_cast hnat

private lemma boxProd_succ_right (p q r : ℕ) :
    boxProd p q (r + 1) =
      boxProd p q r *
        ((Nat.factorial (p + q + r) * Nat.factorial r : ℚ) /
          ((Nat.factorial (p + r) * Nat.factorial (q + r) : ℚ))) := by
  unfold boxProd
  have hstep :
      (∏ i ∈ Finset.range p, ∏ j ∈ Finset.range q, ∏ k ∈ Finset.range (r + 1),
        (((i + j + k + 2 : ℕ) : ℚ) / ((i + j + k + 1 : ℕ) : ℚ))) =
      (∏ i ∈ Finset.range p, ∏ j ∈ Finset.range q, ∏ k ∈ Finset.range r,
        (((i + j + k + 2 : ℕ) : ℚ) / ((i + j + k + 1 : ℕ) : ℚ))) *
      (∏ i ∈ Finset.range p, ∏ j ∈ Finset.range q,
        (((i + j + r + 2 : ℕ) : ℚ) / ((i + j + r + 1 : ℕ) : ℚ))) := by
    simp_rw [Finset.prod_range_succ, Finset.prod_mul_distrib]
  rw [hstep]
  congr 1
  have hinner : ∀ i : ℕ,
      (∏ j ∈ Finset.range q, (((i + j + r + 2 : ℕ) : ℚ) / ((i + j + r + 1 : ℕ) : ℚ))) =
      ((q + r + i + 1 : ℕ) : ℚ) / ((r + i + 1 : ℕ) : ℚ) := fun i => by
    have h := prod_ratio_range (i + r) q
    have hc : (∏ j ∈ Finset.range q, (((i + j + r + 2 : ℕ) : ℚ) / ((i + j + r + 1 : ℕ) : ℚ))) =
        ∏ j ∈ Finset.range q, (((i + r + j + 2 : ℕ) : ℚ) / ((i + r + j + 1 : ℕ) : ℚ)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [show i + j + r = i + r + j by omega]
    rw [hc, h]
    rw [show i + r + q + 1 = q + r + i + 1 by omega, show i + r + 1 = r + i + 1 by omega]
  simp_rw [hinner]
  rw [Finset.prod_div_distrib]
  have hf1 := prod_factorial_shift (q + r) p
  have hf2 := prod_factorial_shift r p
  have hne1 : (Nat.factorial (q + r) : ℚ) ≠ 0 := by positivity
  have hne2 : (Nat.factorial r : ℚ) ≠ 0 := by positivity
  have hne3 : (Nat.factorial (p + r) : ℚ) ≠ 0 := by positivity
  have hne4 : (∏ i ∈ Finset.range p, ((r + i + 1 : ℕ) : ℚ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (by omega)
  rw [show q + r + p = p + q + r by omega] at hf1
  rw [show r + p = p + r by omega] at hf2
  field_simp
  calc
    (∏ i ∈ Finset.range p, ((q + r + i + 1 : ℕ) : ℚ)) * ((p + r).factorial : ℚ) * ((q + r).factorial : ℚ)
      = ((∏ i ∈ Finset.range p, ((q + r + i + 1 : ℕ) : ℚ)) * ((q + r).factorial : ℚ)) *
        ((p + r).factorial : ℚ) := by ring
    _ = ((p + q + r).factorial : ℚ) * ((p + r).factorial : ℚ) := by rw [hf1]
    _ = ((p + q + r).factorial : ℚ) * ((∏ i ∈ Finset.range p, ((r + i + 1 : ℕ) : ℚ)) * (r.factorial : ℚ)) := by
        rw [← hf2]
    _ = (∏ i ∈ Finset.range p, ((r + i + 1 : ℕ) : ℚ)) * ((p + q + r).factorial : ℚ) * (r.factorial : ℚ) := by
        ring

private lemma empFormula_eq_boxProd (p q r : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    empFormula p q r = boxProd p q r := by
  induction r with
  | zero =>
    unfold empFormula boxProd
    simp
  | succ r ih =>
    rw [empFormula_succ_right p q r hp hq, boxProd_succ_right p q r, ih]

private lemma boxProd_comm12 (p q r : ℕ) : boxProd p q r = boxProd q p r := by
  unfold boxProd
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ =>
    Finset.prod_congr rfl fun k _ => by rw [show i + j = j + i by omega]

private lemma boxProd_comm23 (p q r : ℕ) : boxProd p q r = boxProd p r q := by
  unfold boxProd
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun j _ => by
    rw [show i + j + k = i + k + j by omega]

private lemma boxProd_11_2_eq_a (n : ℕ) : boxProd 11 2 n = (a n : ℚ) := by
  induction n with
  | zero =>
    unfold boxProd; rw [a_zero]; simp
  | succ n ih =>
    rw [boxProd_succ_right 11 2 n, ih, a_succ_ratio n]
    have hf1 : (11 + 2 + n).factorial = (n + 13) * (n + 12) * (11 + n).factorial := by
      have h1 : 11 + 2 + n = (n + 12) + 1 := by omega
      have h2 : n + 12 = (11 + n) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]; ring
    have hf2 : (2 + n).factorial = (n + 2) * (n + 1) * n.factorial := by
      have h1 : 2 + n = (n + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]; ring
    rw [hf1, hf2]
    push_cast
    have h1 : ((11 + n).factorial : ℚ) ≠ 0 := by positivity
    have h2 : (n.factorial : ℚ) ≠ 0 := by positivity
    have h3 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have h4 : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp

private lemma emp_all (n : ℕ) :
    (a n : ℚ) = empFormula n 11 2 ∧
    (a n : ℚ) = empFormula n 2 11 ∧
    (a n : ℚ) = empFormula 11 n 2 ∧
    (a n : ℚ) = empFormula 11 2 n ∧
    (a n : ℚ) = empFormula 2 n 11 ∧
    (a n : ℚ) = empFormula 2 11 n := by
  cases n with
  | zero =>
    rw [a_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold empFormula; norm_num [Finset.prod_range_succ, Nat.choose, Nat.factorial])
  | succ m =>
    have hm : 1 ≤ m + 1 := by omega
    have h1 := empFormula_eq_boxProd (m + 1) 11 2 hm (by decide)
    have h2 := empFormula_eq_boxProd (m + 1) 2 11 hm (by decide)
    have h3 := empFormula_eq_boxProd 11 (m + 1) 2 (by decide) hm
    have h4 := empFormula_eq_boxProd 11 2 (m + 1) (by decide) (by decide)
    have h5 := empFormula_eq_boxProd 2 (m + 1) 11 (by decide) hm
    have h6 := empFormula_eq_boxProd 2 11 (m + 1) (by decide) (by decide)
    have ha := (boxProd_11_2_eq_a (m + 1)).symm
    rw [ha, h1, h2, h3, h4, h5, h6]
    have b1 : boxProd 11 2 (m + 1) = boxProd (m + 1) 11 2 := by
      rw [boxProd_comm23, boxProd_comm12]
    have b2 : boxProd 11 2 (m + 1) = boxProd (m + 1) 2 11 := by
      rw [b1, boxProd_comm23]
    have b3 : boxProd 11 2 (m + 1) = boxProd 11 (m + 1) 2 := boxProd_comm23 11 2 (m + 1)
    have b5 : boxProd 11 2 (m + 1) = boxProd 2 (m + 1) 11 := by
      rw [b2, boxProd_comm12]
    have b6 : boxProd 11 2 (m + 1) = boxProd 2 11 (m + 1) := boxProd_comm12 11 2 (m + 1)
    exact ⟨b1, b2, b3, rfl, b5, b6⟩

/-! ### Part 3: Control terms and Berselli's generating function -/

private lemma a_val_0 : a 0 = 1 := by
  have h := a_eq_polyA 0
  push_cast at h
  rw [show polyA 0 = (1 : ℚ) by unfold polyA; norm_num] at h
  exact_mod_cast h

private lemma a_val_1 : a 1 = 78 := by
  have h := a_eq_polyA 1
  push_cast at h
  rw [show polyA 1 = (78 : ℚ) by unfold polyA; norm_num] at h
  exact_mod_cast h

private lemma a_val_2 : a 2 = 2366 := by
  have h := a_eq_polyA 2
  push_cast at h
  rw [show polyA 2 = (2366 : ℚ) by unfold polyA; norm_num] at h
  exact_mod_cast h

private lemma a_val_3 : a 3 = 41405 := by
  have h := a_eq_polyA 3
  push_cast at h
  rw [show polyA 3 = (41405 : ℚ) by unfold polyA; norm_num] at h
  exact_mod_cast h

private lemma alt_sum_choose_pow_eq_zero : ∀ (d m : ℕ), m < d → ∀ x : ℚ,
    ∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * (Nat.choose d j : ℚ) * (x - (j : ℚ)) ^ m = 0
  | 0, _, hm, _ => by omega
  | d + 1, m, hm, x => by
    have hsplit :
        ∑ j ∈ Finset.range (d + 2), (-1 : ℚ) ^ j * (Nat.choose (d + 1) j : ℚ) * (x - (j : ℚ)) ^ m =
        (∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * (Nat.choose d j : ℚ) * (x - (j : ℚ)) ^ m) -
        (∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * (Nat.choose d j : ℚ) *
          ((x - 1) - (j : ℚ)) ^ m) := by
      have hl :
          ∑ j ∈ Finset.range (d + 2), (-1 : ℚ) ^ j * (Nat.choose (d + 1) j : ℚ) * (x - (j : ℚ)) ^ m =
          (∑ k ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (k + 1) * ((Nat.choose d k : ℚ) + (Nat.choose d (k + 1) : ℚ)) *
              (x - ((k + 1 : ℕ) : ℚ)) ^ m) + x ^ m := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.cast_zero, sub_zero,
          Nat.choose_succ_succ, Nat.cast_add]
      have hr :
          ∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * (Nat.choose d j : ℚ) * (x - (j : ℚ)) ^ m =
          (∑ k ∈ Finset.range d,
            (-1 : ℚ) ^ (k + 1) * (Nat.choose d (k + 1) : ℚ) * (x - ((k + 1 : ℕ) : ℚ)) ^ m) + x ^ m := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.cast_zero, sub_zero]
      have h1 :
          ∑ k ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (k + 1) * ((Nat.choose d k : ℚ) + (Nat.choose d (k + 1) : ℚ)) *
              (x - ((k + 1 : ℕ) : ℚ)) ^ m =
          (∑ k ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (k + 1) * (Nat.choose d k : ℚ) * (x - ((k + 1 : ℕ) : ℚ)) ^ m) +
          (∑ k ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (k + 1) * (Nat.choose d (k + 1) : ℚ) * (x - ((k + 1 : ℕ) : ℚ)) ^ m) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hlast :
          ∑ k ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (k + 1) * (Nat.choose d (k + 1) : ℚ) * (x - ((k + 1 : ℕ) : ℚ)) ^ m =
          ∑ k ∈ Finset.range d,
            (-1 : ℚ) ^ (k + 1) * (Nat.choose d (k + 1) : ℚ) * (x - ((k + 1 : ℕ) : ℚ)) ^ m := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : d < d + 1)]
        simp
      have hneg :
          ∑ k ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (k + 1) * (Nat.choose d k : ℚ) * (x - ((k + 1 : ℕ) : ℚ)) ^ m =
          - ∑ k ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ k * (Nat.choose d k : ℚ) * ((x - 1) - (k : ℚ)) ^ m := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ]; push_cast; ring
      rw [hl, hr, h1, hlast, hneg]
      ring
    rw [hsplit]
    by_cases hmd : m < d
    · rw [alt_sum_choose_pow_eq_zero d m hmd x, alt_sum_choose_pow_eq_zero d m hmd (x - 1),
        sub_self]
    · have hmeq : m = d := by omega
      subst hmeq
      rw [← Finset.sum_sub_distrib]
      have hsub : ∀ j : ℕ,
          (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) * (x - (j : ℚ)) ^ m -
          (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) * ((x - 1) - (j : ℚ)) ^ m =
          ∑ r ∈ Finset.range m,
            (- (Nat.choose m r : ℚ) * (-1 : ℚ) ^ (m - r)) *
              ((-1 : ℚ) ^ j * (Nat.choose m j : ℚ) * (x - (j : ℚ)) ^ r) := by
        intro j
        have hbin : ((x - 1) - (j : ℚ)) ^ m =
            ∑ r ∈ Finset.range (m + 1), (x - (j : ℚ)) ^ r * (-1 : ℚ) ^ (m - r) * (Nat.choose m r : ℚ) := by
          rw [show (x - 1) - (j : ℚ) = (x - (j : ℚ)) + (-1) by ring, add_pow]
        rw [hbin, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero]
        simp only [Nat.cast_one, mul_one]
        have hstep : (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) * (x - (j : ℚ)) ^ m -
            (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) *
              ((∑ r ∈ Finset.range m, (x - (j : ℚ)) ^ r * (-1 : ℚ) ^ (m - r) * (Nat.choose m r : ℚ)) +
                (x - (j : ℚ)) ^ m) =
            ∑ r ∈ Finset.range m,
              - ((-1 : ℚ) ^ j * (Nat.choose m j : ℚ) *
                ((x - (j : ℚ)) ^ r * (-1 : ℚ) ^ (m - r) * (Nat.choose m r : ℚ))) := by
          calc
            (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) * (x - (j : ℚ)) ^ m -
                (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) *
                  ((∑ r ∈ Finset.range m, (x - (j : ℚ)) ^ r * (-1 : ℚ) ^ (m - r) * (Nat.choose m r : ℚ)) +
                    (x - (j : ℚ)) ^ m)
              = - ((-1 : ℚ) ^ j * (Nat.choose m j : ℚ) *
                  ∑ r ∈ Finset.range m, (x - (j : ℚ)) ^ r * (-1 : ℚ) ^ (m - r) * (Nat.choose m r : ℚ)) := by
                ring
            _ = ∑ r ∈ Finset.range m,
                  - ((-1 : ℚ) ^ j * (Nat.choose m j : ℚ) *
                    ((x - (j : ℚ)) ^ r * (-1 : ℚ) ^ (m - r) * (Nat.choose m r : ℚ))) := by
                rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        rw [hstep]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hsub]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.mul_sum, alt_sum_choose_pow_eq_zero m r (Finset.mem_range.mp hr) x, mul_zero]

private lemma diff23_polyA (n : ℕ) :
    ∑ j ∈ Finset.range 24, (-1 : ℚ) ^ j * (Nat.choose 23 j : ℚ) * polyA ((n + 23 - j : ℕ) : ℚ) = 0 := by
  let P : Polynomial ℚ :=
    (Polynomial.X + 1) * (Polynomial.X + 2) ^ 2 * (Polynomial.X + 3) ^ 2 *
    (Polynomial.X + 4) ^ 2 * (Polynomial.X + 5) ^ 2 * (Polynomial.X + 6) ^ 2 *
    (Polynomial.X + 7) ^ 2 * (Polynomial.X + 8) ^ 2 * (Polynomial.X + 9) ^ 2 *
    (Polynomial.X + 10) ^ 2 * (Polynomial.X + 11) ^ 2 * (Polynomial.X + 12)
  have hdeg : P.natDegree ≤ 22 := by
    simp only [P]
    compute_degree!
  have hterm : ∀ j ∈ Finset.range 24,
      (-1 : ℚ) ^ j * (Nat.choose 23 j : ℚ) * polyA ((n + 23 - j : ℕ) : ℚ) =
      (1 / 19120211066880000 : ℚ) *
        (∑ m ∈ Finset.range 23,
          ((-1 : ℚ) ^ j * (Nat.choose 23 j : ℚ) * (((n + 23 : ℕ) : ℚ) - (j : ℚ)) ^ m) *
            P.coeff m) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have heval : P.eval (((n + 23 : ℕ) : ℚ) - (j : ℚ)) =
        ∑ m ∈ Finset.range 23, P.coeff m * (((n + 23 : ℕ) : ℚ) - (j : ℚ)) ^ m :=
      Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (by decide : 22 < 23)) _
    have hsub : ((n + 23 - j : ℕ) : ℚ) = ((n + 23 : ℕ) : ℚ) - (j : ℚ) := Nat.cast_sub (by omega)
    have hPval : polyA ((n + 23 - j : ℕ) : ℚ) =
        (1 / 19120211066880000 : ℚ) * P.eval (((n + 23 : ℕ) : ℚ) - (j : ℚ)) := by
      unfold polyA
      rw [hsub]
      simp only [P, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
      ring
    rw [hPval, heval, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  have hzero : ∀ m ∈ Finset.range 23,
      ∑ j ∈ Finset.range 24,
        ((-1 : ℚ) ^ j * (Nat.choose 23 j : ℚ) * (((n + 23 : ℕ) : ℚ) - (j : ℚ)) ^ m) *
          P.coeff m = 0 := by
    intro m hm
    rw [← Finset.sum_mul, alt_sum_choose_pow_eq_zero 23 m (Finset.mem_range.mp hm), zero_mul]
  rw [Finset.sum_eq_zero hzero, mul_zero]

private lemma gf_eq :
    gf * (1 - PowerSeries.X) ^ 23 =
      1 + 55 * PowerSeries.X + 825 * PowerSeries.X ^ 2 + 4950 * PowerSeries.X ^ 3 +
        13860 * PowerSeries.X ^ 4 + 19404 * PowerSeries.X ^ 5 + 13860 * PowerSeries.X ^ 6 +
        4950 * PowerSeries.X ^ 7 + 825 * PowerSeries.X ^ 8 + 55 * PowerSeries.X ^ 9 +
        PowerSeries.X ^ 10 := by
  have hpow : (1 - PowerSeries.X : PowerSeries ℤ) ^ 23 =
      ∑ j ∈ Finset.range 24,
        PowerSeries.C ((-1 : ℤ) ^ j * (Nat.choose 23 j : ℤ)) * PowerSeries.X ^ j := by
    rw [show (1 - PowerSeries.X : PowerSeries ℤ) = (-PowerSeries.X) + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  have hnum : (1 + 55 * PowerSeries.X + 825 * PowerSeries.X ^ 2 + 4950 * PowerSeries.X ^ 3 +
      13860 * PowerSeries.X ^ 4 + 19404 * PowerSeries.X ^ 5 + 13860 * PowerSeries.X ^ 6 +
      4950 * PowerSeries.X ^ 7 + 825 * PowerSeries.X ^ 8 + 55 * PowerSeries.X ^ 9 +
      PowerSeries.X ^ 10 : PowerSeries ℤ) =
      PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C 55 * PowerSeries.X ^ 1 +
      PowerSeries.C 825 * PowerSeries.X ^ 2 + PowerSeries.C 4950 * PowerSeries.X ^ 3 +
      PowerSeries.C 13860 * PowerSeries.X ^ 4 + PowerSeries.C 19404 * PowerSeries.X ^ 5 +
      PowerSeries.C 13860 * PowerSeries.X ^ 6 + PowerSeries.C 4950 * PowerSeries.X ^ 7 +
      PowerSeries.C 825 * PowerSeries.X ^ 8 + PowerSeries.C 55 * PowerSeries.X ^ 9 +
      PowerSeries.C 1 * PowerSeries.X ^ 10 := by
    simp only [map_one, map_ofNat, pow_zero, pow_one, mul_one, one_mul]
  rw [hpow, hnum]
  ext n
  have hlhs : PowerSeries.coeff n (gf * ∑ j ∈ Finset.range 24,
      PowerSeries.C ((-1 : ℤ) ^ j * (Nat.choose 23 j : ℤ)) * PowerSeries.X ^ j) =
      ∑ j ∈ Finset.range 24,
        (-1 : ℤ) ^ j * (Nat.choose 23 j : ℤ) * (if j ≤ n then (a (n - j) : ℤ) else 0) := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, mul_comm gf, mul_assoc, PowerSeries.coeff_C_mul, mul_comm gf,
      PowerSeries.coeff_X_pow_mul']
    simp [gf]
  have hrhs : ∀ c : ℤ, ∀ k : ℕ,
      PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ k) = if n = k then c else 0 := by
    intro c k
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> ring
  rw [hlhs]
  simp only [map_add, hrhs]
  by_cases hn : n < 23
  · have hZ : ∀ m : ℕ, (a m : ℤ) =
        ((Nat.choose (m + 12) 12 * Nat.choose (m + 12) 11) / (m + 12) : ℕ) := by
      intro m
      have h := a_narayana m
      have hdiv : a m = (Nat.choose (m + 12) 12 * Nat.choose (m + 12) 11) / (m + 12) := by
        rw [← h, Nat.mul_div_right _ (by omega)]
      exact_mod_cast hdiv
    simp_rw [hZ]
    interval_cases n <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 23 := ⟨n - 23, by omega⟩
    have hr0 : (if k + 23 = 0 then (1 : ℤ) else 0) + (if k + 23 = 1 then 55 else 0) +
        (if k + 23 = 2 then 825 else 0) + (if k + 23 = 3 then 4950 else 0) +
        (if k + 23 = 4 then 13860 else 0) + (if k + 23 = 5 then 19404 else 0) +
        (if k + 23 = 6 then 13860 else 0) + (if k + 23 = 7 then 4950 else 0) +
        (if k + 23 = 8 then 825 else 0) + (if k + 23 = 9 then 55 else 0) +
        (if k + 23 = 10 then 1 else 0) = 0 := by
      simp [show k + 23 ≠ 1 by omega, show k + 23 ≠ 2 by omega, show k + 23 ≠ 3 by omega,
        show k + 23 ≠ 4 by omega, show k + 23 ≠ 5 by omega, show k + 23 ≠ 6 by omega,
        show k + 23 ≠ 7 by omega, show k + 23 ≠ 8 by omega, show k + 23 ≠ 9 by omega,
        show k + 23 ≠ 10 by omega]
    rw [hr0]
    have hq0 := diff23_polyA k
    have hcast : ((∑ j ∈ Finset.range 24,
        (-1 : ℤ) ^ j * (Nat.choose 23 j : ℤ) *
          (if j ≤ k + 23 then (a (k + 23 - j) : ℤ) else 0) : ℤ) : ℚ) = 0 := by
      push_cast
      rw [← hq0]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hjle : j ≤ k + 23 := by omega
      simp only [hjle, ↓reduceIte, a_eq_polyA]
    exact_mod_cast hcast

/-! ### Part 4: Partial fractions and Amiram Eldar's two infinite series -/

private noncomputable def pfR (x : ℝ) : ℝ :=
  132 * (1 / (x + 1) - 1 / (x + 12)) +
  (1450790 / 21) * (1 / (x + 2) - 1 / (x + 11)) +
  (13935570 / 7) * (1 / (x + 3) - 1 / (x + 10)) +
  (108529740 / 7) * (1 / (x + 4) - 1 / (x + 9)) +
  41207760 * (1 / (x + 5) - 1 / (x + 8)) +
  28174608 * (1 / (x + 6) - 1 / (x + 7)) +
  (-14520) * (1 / (x + 2) ^ 2 + 1 / (x + 11) ^ 2) +
  (-653400) * (1 / (x + 3) ^ 2 + 1 / (x + 10) ^ 2) +
  (-7840800) * (1 / (x + 4) ^ 2 + 1 / (x + 9) ^ 2) +
  (-36590400) * (1 / (x + 5) ^ 2 + 1 / (x + 8) ^ 2) +
  (-76839840) * (1 / (x + 6) ^ 2 + 1 / (x + 7) ^ 2)

private lemma pf_y_identity (y : ℝ)
    (h1 : y - 1 ≠ 0) (h9 : y - 9 ≠ 0) (h25 : y - 25 ≠ 0)
    (h49 : y - 49 ≠ 0) (h81 : y - 81 ≠ 0) (h121 : y - 121 ≠ 0) :
    132 * (44 / (y - 121)) +
    (1450790 / 21) * (36 / (y - 81)) +
    (13935570 / 7) * (28 / (y - 49)) +
    (108529740 / 7) * (20 / (y - 25)) +
    41207760 * (12 / (y - 9)) +
    28174608 * (4 / (y - 1)) +
    (-14520) * (8 * (y + 81) / (y - 81) ^ 2) +
    (-653400) * (8 * (y + 49) / (y - 49) ^ 2) +
    (-7840800) * (8 * (y + 25) / (y - 25) ^ 2) +
    (-36590400) * (8 * (y + 9) / (y - 9) ^ 2) +
    (-76839840) * (8 * (y + 1) / (y - 1) ^ 2) =
    (19120211066880000 * (4 : ℝ) ^ 11) /
      ((y - 121) * (y - 81) ^ 2 * (y - 49) ^ 2 * (y - 25) ^ 2 * (y - 9) ^ 2 * (y - 1) ^ 2) := by
  field_simp
  ring

private lemma inv_a_eq_pfR (n : ℕ) : (1 : ℝ) / (a n : ℝ) = pfR (n : ℝ) := by
  have haR : (a n : ℝ) =
      ((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3) ^ 2 * ((n : ℝ) + 4) ^ 2 *
      ((n : ℝ) + 5) ^ 2 * ((n : ℝ) + 6) ^ 2 * ((n : ℝ) + 7) ^ 2 * ((n : ℝ) + 8) ^ 2 *
      ((n : ℝ) + 9) ^ 2 * ((n : ℝ) + 10) ^ 2 * ((n : ℝ) + 11) ^ 2 * ((n : ℝ) + 12) /
        19120211066880000 := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (a_eq_polyA n)
    unfold polyA at h
    push_cast at h
    exact h
  set x : ℝ := (n : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg n
  set y : ℝ := (2 * x + 13) ^ 2
  have hsub1 : y - 1 = 4 * (x + 6) * (x + 7) := by simp only [y]; ring
  have hsub9 : y - 9 = 4 * (x + 5) * (x + 8) := by simp only [y]; ring
  have hsub25 : y - 25 = 4 * (x + 4) * (x + 9) := by simp only [y]; ring
  have hsub49 : y - 49 = 4 * (x + 3) * (x + 10) := by simp only [y]; ring
  have hsub81 : y - 81 = 4 * (x + 2) * (x + 11) := by simp only [y]; ring
  have hsub121 : y - 121 = 4 * (x + 1) * (x + 12) := by simp only [y]; ring
  have h1 : y - 1 ≠ 0 := by rw [hsub1]; positivity
  have h9 : y - 9 ≠ 0 := by rw [hsub9]; positivity
  have h25 : y - 25 ≠ 0 := by rw [hsub25]; positivity
  have h49 : y - 49 ≠ 0 := by rw [hsub49]; positivity
  have h81 : y - 81 ≠ 0 := by rw [hsub81]; positivity
  have h121 : y - 121 ≠ 0 := by rw [hsub121]; positivity
  have hp1 : 1 / (x + 1) - 1 / (x + 12) = 44 / (y - 121) := by
    rw [hsub121]; field_simp; ring
  have hp2 : 1 / (x + 2) - 1 / (x + 11) = 36 / (y - 81) := by
    rw [hsub81]; field_simp; ring
  have hp3 : 1 / (x + 3) - 1 / (x + 10) = 28 / (y - 49) := by
    rw [hsub49]; field_simp; ring
  have hp4 : 1 / (x + 4) - 1 / (x + 9) = 20 / (y - 25) := by
    rw [hsub25]; field_simp; ring
  have hp5 : 1 / (x + 5) - 1 / (x + 8) = 12 / (y - 9) := by
    rw [hsub9]; field_simp; ring
  have hp6 : 1 / (x + 6) - 1 / (x + 7) = 4 / (y - 1) := by
    rw [hsub1]; field_simp; ring
  have hq2 : 1 / (x + 2) ^ 2 + 1 / (x + 11) ^ 2 = 8 * (y + 81) / (y - 81) ^ 2 := by
    rw [hsub81]; simp only [y]; field_simp; ring
  have hq3 : 1 / (x + 3) ^ 2 + 1 / (x + 10) ^ 2 = 8 * (y + 49) / (y - 49) ^ 2 := by
    rw [hsub49]; simp only [y]; field_simp; ring
  have hq4 : 1 / (x + 4) ^ 2 + 1 / (x + 9) ^ 2 = 8 * (y + 25) / (y - 25) ^ 2 := by
    rw [hsub25]; simp only [y]; field_simp; ring
  have hq5 : 1 / (x + 5) ^ 2 + 1 / (x + 8) ^ 2 = 8 * (y + 9) / (y - 9) ^ 2 := by
    rw [hsub9]; simp only [y]; field_simp; ring
  have hq6 : 1 / (x + 6) ^ 2 + 1 / (x + 7) ^ 2 = 8 * (y + 1) / (y - 1) ^ 2 := by
    rw [hsub1]; simp only [y]; field_simp; ring
  unfold pfR
  rw [hp1, hp2, hp3, hp4, hp5, hp6, hq2, hq3, hq4, hq5, hq6,
    pf_y_identity y h1 h9 h25 h49 h81 h121, haR,
    hsub1, hsub9, hsub25, hsub49, hsub81, hsub121]
  field_simp

private lemma tendsto_inv_add_const (c : ℝ) :
    Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + c)) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => (N : ℝ) + c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop h

private lemma hasSum_inv_sub_inv (k d : ℕ) (hk : 1 ≤ k) :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + (k : ℝ)) - 1 / ((n : ℝ) + (k : ℝ) + (d : ℝ)))
      (∑ j ∈ Finset.range d, (1 : ℝ) / ((k : ℝ) + (j : ℝ))) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + (k : ℝ)) - 1 / ((n : ℝ) + (k : ℝ) + (d : ℝ))) =
        (∑ j ∈ Finset.range d, (1 : ℝ) / ((k : ℝ) + (j : ℝ))) -
        (∑ j ∈ Finset.range d, (1 : ℝ) / ((N : ℝ) + (k : ℝ) + (j : ℝ))) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hstep :
            (∑ j ∈ Finset.range d, (1 : ℝ) / ((N : ℝ) + (k : ℝ) + (j : ℝ))) -
            (∑ j ∈ Finset.range d, (1 : ℝ) / (((N + 1 : ℕ) : ℝ) + (k : ℝ) + (j : ℝ))) =
            (1 : ℝ) / ((N : ℝ) + (k : ℝ)) - 1 / ((N : ℝ) + (k : ℝ) + (d : ℝ)) := by
          cases d with
          | zero => simp
          | succ d' =>
            rw [Finset.sum_range_succ' (n := d'), Finset.sum_range_succ (n := d')]
            have hcongr :
                (∑ j ∈ Finset.range d', (1 : ℝ) / ((N : ℝ) + (k : ℝ) + ((j + 1 : ℕ) : ℝ))) =
                ∑ j ∈ Finset.range d', (1 : ℝ) / (((N + 1 : ℕ) : ℝ) + (k : ℝ) + (j : ℝ)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 1; push_cast; ring
            rw [hcongr]
            push_cast
            ring
        linarith
    simp_rw [hpart]
    have htail : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range d,
        (1 : ℝ) / ((N : ℝ) + (k : ℝ) + (j : ℝ))) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range d, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finset_sum _ fun j _ => ?_
      have := tendsto_inv_add_const ((k : ℝ) + (j : ℝ))
      simpa [add_assoc] using this
    simpa using tendsto_const_nhds.sub htail
  · intro n
    have hpos1 : (0 : ℝ) < (n : ℝ) + (k : ℝ) := by positivity
    have hle : (n : ℝ) + (k : ℝ) ≤ (n : ℝ) + (k : ℝ) + (d : ℝ) :=
      le_add_of_nonneg_right (Nat.cast_nonneg d)
    have := one_div_le_one_div_of_le hpos1 hle
    linarith

private lemma hasSum_inv_sq_shift (k : ℕ) (hk : 1 ≤ k) :
    HasSum (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + (k : ℝ)) ^ 2))
      (Real.pi ^ 2 / 6 - ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) ^ 2)) := by
  have hz := hasSum_zeta_two
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) k).mpr hz
  simpa [Nat.cast_add] using hshift

private lemma eldar_series_1 :
    HasSum (fun n : ℕ => (1 : ℝ) / (a n : ℝ))
      ((3538258540001 : ℝ) / 8820 - 40646320 * Real.pi ^ 2) := by
  simp_rw [inv_a_eq_pfR]
  unfold pfR
  have hp1 := (hasSum_inv_sub_inv 1 11 (by decide)).mul_left (132 : ℝ)
  have hp2 := (hasSum_inv_sub_inv 2 9 (by decide)).mul_left (1450790 / 21 : ℝ)
  have hp3 := (hasSum_inv_sub_inv 3 7 (by decide)).mul_left (13935570 / 7 : ℝ)
  have hp4 := (hasSum_inv_sub_inv 4 5 (by decide)).mul_left (108529740 / 7 : ℝ)
  have hp5 := (hasSum_inv_sub_inv 5 3 (by decide)).mul_left (41207760 : ℝ)
  have hp6 := (hasSum_inv_sub_inv 6 1 (by decide)).mul_left (28174608 : ℝ)
  have hq2 := ((hasSum_inv_sq_shift 2 (by decide)).add (hasSum_inv_sq_shift 11 (by decide))).mul_left (-14520 : ℝ)
  have hq3 := ((hasSum_inv_sq_shift 3 (by decide)).add (hasSum_inv_sq_shift 10 (by decide))).mul_left (-653400 : ℝ)
  have hq4 := ((hasSum_inv_sq_shift 4 (by decide)).add (hasSum_inv_sq_shift 9 (by decide))).mul_left (-7840800 : ℝ)
  have hq5 := ((hasSum_inv_sq_shift 5 (by decide)).add (hasSum_inv_sq_shift 8 (by decide))).mul_left (-36590400 : ℝ)
  have hq6 := ((hasSum_inv_sq_shift 6 (by decide)).add (hasSum_inv_sq_shift 7 (by decide))).mul_left (-76839840 : ℝ)
  have htot := (((((((((hp1.add hp2).add hp3).add hp4).add hp5).add hp6).add hq2).add hq3).add hq4).add hq5).add hq6
  have hfun : (fun n : ℕ =>
      132 * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 12)) +
      (1450790 / 21) * (1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 11)) +
      (13935570 / 7) * (1 / ((n : ℝ) + 3) - 1 / ((n : ℝ) + 10)) +
      (108529740 / 7) * (1 / ((n : ℝ) + 4) - 1 / ((n : ℝ) + 9)) +
      41207760 * (1 / ((n : ℝ) + 5) - 1 / ((n : ℝ) + 8)) +
      28174608 * (1 / ((n : ℝ) + 6) - 1 / ((n : ℝ) + 7)) +
      (-14520) * (1 / ((n : ℝ) + 2) ^ 2 + 1 / ((n : ℝ) + 11) ^ 2) +
      (-653400) * (1 / ((n : ℝ) + 3) ^ 2 + 1 / ((n : ℝ) + 10) ^ 2) +
      (-7840800) * (1 / ((n : ℝ) + 4) ^ 2 + 1 / ((n : ℝ) + 9) ^ 2) +
      (-36590400) * (1 / ((n : ℝ) + 5) ^ 2 + 1 / ((n : ℝ) + 8) ^ 2) +
      (-76839840) * (1 / ((n : ℝ) + 6) ^ 2 + 1 / ((n : ℝ) + 7) ^ 2)) =
      (fun n : ℕ =>
        132 * ((1 : ℝ) / ((n : ℝ) + (1 : ℕ)) - 1 / ((n : ℝ) + (1 : ℕ) + (11 : ℕ))) +
        (1450790 / 21) * ((1 : ℝ) / ((n : ℝ) + (2 : ℕ)) - 1 / ((n : ℝ) + (2 : ℕ) + (9 : ℕ))) +
        (13935570 / 7) * ((1 : ℝ) / ((n : ℝ) + (3 : ℕ)) - 1 / ((n : ℝ) + (3 : ℕ) + (7 : ℕ))) +
        (108529740 / 7) * ((1 : ℝ) / ((n : ℝ) + (4 : ℕ)) - 1 / ((n : ℝ) + (4 : ℕ) + (5 : ℕ))) +
        41207760 * ((1 : ℝ) / ((n : ℝ) + (5 : ℕ)) - 1 / ((n : ℝ) + (5 : ℕ) + (3 : ℕ))) +
        28174608 * ((1 : ℝ) / ((n : ℝ) + (6 : ℕ)) - 1 / ((n : ℝ) + (6 : ℕ) + (1 : ℕ))) +
        (-14520) * ((1 : ℝ) / (((n : ℝ) + (2 : ℕ)) ^ 2) + (1 : ℝ) / (((n : ℝ) + (11 : ℕ)) ^ 2)) +
        (-653400) * ((1 : ℝ) / (((n : ℝ) + (3 : ℕ)) ^ 2) + (1 : ℝ) / (((n : ℝ) + (10 : ℕ)) ^ 2)) +
        (-7840800) * ((1 : ℝ) / (((n : ℝ) + (4 : ℕ)) ^ 2) + (1 : ℝ) / (((n : ℝ) + (9 : ℕ)) ^ 2)) +
        (-36590400) * ((1 : ℝ) / (((n : ℝ) + (5 : ℕ)) ^ 2) + (1 : ℝ) / (((n : ℝ) + (8 : ℕ)) ^ 2)) +
        (-76839840) * ((1 : ℝ) / (((n : ℝ) + (6 : ℕ)) ^ 2) + (1 : ℝ) / (((n : ℝ) + (7 : ℕ)) ^ 2))) := by
    funext n
    simp only [Nat.cast_ofNat, add_assoc]
    norm_num
  have hL :
      132 * ∑ j ∈ Finset.range 11, (1 : ℝ) / (((1 : ℕ) : ℝ) + (j : ℝ)) +
      (1450790 / 21 : ℝ) * ∑ j ∈ Finset.range 9, (1 : ℝ) / (((2 : ℕ) : ℝ) + (j : ℝ)) +
      (13935570 / 7 : ℝ) * ∑ j ∈ Finset.range 7, (1 : ℝ) / (((3 : ℕ) : ℝ) + (j : ℝ)) +
      (108529740 / 7 : ℝ) * ∑ j ∈ Finset.range 5, (1 : ℝ) / (((4 : ℕ) : ℝ) + (j : ℝ)) +
      41207760 * ∑ j ∈ Finset.range 3, (1 : ℝ) / (((5 : ℕ) : ℝ) + (j : ℝ)) +
      28174608 * ∑ j ∈ Finset.range 1, (1 : ℝ) / (((6 : ℕ) : ℝ) + (j : ℝ)) +
      (-14520 : ℝ) * ((Real.pi ^ 2 / 6 - ∑ j ∈ Finset.range 2, (1 : ℝ) / ((j : ℝ) ^ 2)) +
        (Real.pi ^ 2 / 6 - ∑ j ∈ Finset.range 11, (1 : ℝ) / ((j : ℝ) ^ 2))) +
      (-653400 : ℝ) * ((Real.pi ^ 2 / 6 - ∑ j ∈ Finset.range 3, (1 : ℝ) / ((j : ℝ) ^ 2)) +
        (Real.pi ^ 2 / 6 - ∑ j ∈ Finset.range 10, (1 : ℝ) / ((j : ℝ) ^ 2))) +
      (-7840800 : ℝ) * ((Real.pi ^ 2 / 6 - ∑ j ∈ Finset.range 4, (1 : ℝ) / ((j : ℝ) ^ 2)) +
        (Real.pi ^ 2 / 6 - ∑ j ∈ Finset.range 9, (1 : ℝ) / ((j : ℝ) ^ 2))) +
      (-36590400 : ℝ) * ((Real.pi ^ 2 / 6 - ∑ j ∈ Finset.range 5, (1 : ℝ) / ((j : ℝ) ^ 2)) +
        (Real.pi ^ 2 / 6 - ∑ j ∈ Finset.range 8, (1 : ℝ) / ((j : ℝ) ^ 2))) +
      (-76839840 : ℝ) * ((Real.pi ^ 2 / 6 - ∑ j ∈ Finset.range 6, (1 : ℝ) / ((j : ℝ) ^ 2)) +
        (Real.pi ^ 2 / 6 - ∑ j ∈ Finset.range 7, (1 : ℝ) / ((j : ℝ) ^ 2))) =
      (3538258540001 : ℝ) / 8820 - 40646320 * Real.pi ^ 2 := by
    norm_num [Finset.sum_range_succ]
    ring
  rw [hfun, ← hL]
  exact htot

private lemma tendsto_alt_harmonic :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + 1))
      atTop (𝓝 (Real.log 2)) := by
  have hint : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + 1)) =
      Real.log 2 - ∫ x in (0 : ℝ)..1, (-x) ^ N / (1 + x) := by
    intro N
    have hpow_int : ∀ n : ℕ, ∫ x in (0 : ℝ)..1, (-x) ^ n = (-1 : ℝ) ^ n / ((n : ℝ) + 1) := by
      intro n
      have h1 : (fun x : ℝ => (-x) ^ n) = fun x : ℝ => (-1 : ℝ) ^ n * x ^ n := by
        funext x; rw [neg_eq_neg_one_mul, mul_pow]
      rw [h1, intervalIntegral.integral_const_mul, integral_pow]
      simp [div_eq_mul_inv]
    have hsum_int :
        (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + 1)) =
        ∫ x in (0 : ℝ)..1, ∑ n ∈ Finset.range N, (-x) ^ n := by
      simp_rw [← hpow_int]
      rw [intervalIntegral.integral_finsetSum]
      intro n _
      exact ((continuous_neg.pow n).intervalIntegrable 0 1)
    have hgeom : ∀ x : ℝ, (1 + x ≠ 0) →
        ∑ n ∈ Finset.range N, (-x) ^ n = 1 / (1 + x) - (-x) ^ N / (1 + x) := by
      intro x hx
      have h := geom_sum_mul (-x) N
      have h1 : (-x) - 1 = -(1 + x) := by ring
      rw [h1] at h
      have hne : -(1 + x) ≠ 0 := neg_ne_zero.mpr hx
      field_simp
      linarith
    have hcongr : ∫ x in (0 : ℝ)..1, (∑ n ∈ Finset.range N, (-x) ^ n) =
        ∫ x in (0 : ℝ)..1, (1 / (1 + x) - (-x) ^ N / (1 + x)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      exact hgeom x (by linarith [hx.1])
    have hint1 : IntervalIntegrable (fun x : ℝ => 1 / (1 + x)) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun x hx => by linarith [hx.1])
    have hint2 : IntervalIntegrable (fun x : ℝ => (-x) ^ N / (1 + x)) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (continuousOn_id.neg.pow N).div (continuousOn_const.add continuousOn_id)
        (fun x hx => by linarith [hx.1])
    have hlog : ∫ x in (0 : ℝ)..1, (1 : ℝ) / (1 + x) = Real.log 2 := by
      have hcomp := intervalIntegral.integral_comp_add_left (fun u : ℝ => u⁻¹) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      have hinv : ∫ u in (1 : ℝ)..2, u⁻¹ = Real.log 2 := by
        rw [integral_inv_of_pos (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)]
        simp
      have heq : (fun x : ℝ => (1 : ℝ) / (1 + x)) = fun x : ℝ => (1 + x)⁻¹ := by
        funext x; rw [one_div]
      rw [heq, hcomp, show (1 : ℝ) + 0 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
      exact hinv
    rw [hsum_int, hcongr, intervalIntegral.integral_sub hint1 hint2, hlog]
  simp_rw [hint]
  have hrem : Tendsto (fun N : ℕ => ∫ x in (0 : ℝ)..1, (-x) ^ N / (1 + x)) atTop (𝓝 0) := by
    have hbound : ∀ N : ℕ, ‖∫ x in (0 : ℝ)..1, (-x) ^ N / (1 + x)‖ ≤ 1 / ((N : ℝ) + 1) := by
      intro N
      have h1 : ‖∫ x in (0 : ℝ)..1, (-x) ^ N / (1 + x)‖ ≤
          ∫ x in (0 : ℝ)..1, ‖(-x) ^ N / (1 + x)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      have h2 : ∫ x in (0 : ℝ)..1, ‖(-x) ^ N / (1 + x)‖ ≤ ∫ x in (0 : ℝ)..1, x ^ N := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ ((continuous_pow N).intervalIntegrable 0 1) ?_
        · refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          exact ((continuousOn_id.neg.pow N).div (continuousOn_const.add continuousOn_id)
            (fun x hx => by dsimp only [Pi.add_apply, id_eq]; linarith [hx.1])).norm
        · intro x hx
          rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg hx.1,
            abs_of_pos (by linarith [hx.1] : 0 < 1 + x)]
          exact div_le_self (pow_nonneg hx.1 N) (by linarith [hx.1])
      have h3 : ∫ x in (0 : ℝ)..1, x ^ N = 1 / ((N : ℝ) + 1) := by
        rw [integral_pow]; simp
      linarith
    refine squeeze_zero_norm hbound ?_
    simpa using tendsto_inv_add_const 1
  simpa using tendsto_const_nhds.sub hrem

private lemma tendsto_alt_inv_shift (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + (k : ℝ)))
      atTop (𝓝 ((-1 : ℝ) ^ (k - 1) *
        (Real.log 2 - ∑ j ∈ Finset.range (k - 1), (-1 : ℝ) ^ j / ((j : ℝ) + 1)))) := by
  have hshift : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + (k : ℝ))) =
      (-1 : ℝ) ^ (k - 1) *
        ((∑ m ∈ Finset.range (N + (k - 1)), (-1 : ℝ) ^ m / ((m : ℝ) + 1)) -
         (∑ j ∈ Finset.range (k - 1), (-1 : ℝ) ^ j / ((j : ℝ) + 1))) := by
    intro N
    rw [add_comm N (k - 1), Finset.sum_range_add, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hk1 : (k - 1 : ℕ) + n + 1 = n + k := by omega
    have hpow : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1 + n) = (-1 : ℝ) ^ n := by
      rw [← pow_add, show (k - 1) + (k - 1 + n) = 2 * (k - 1) + n by omega, pow_add, pow_mul]
      norm_num
    have hcast : ((k - 1 + n : ℕ) : ℝ) + 1 = (n : ℝ) + (k : ℝ) := by
      exact_mod_cast hk1
    rw [mul_div_assoc', hpow, hcast]
  simp_rw [hshift]
  have hcomp : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range (N + (k - 1)), (-1 : ℝ) ^ m / ((m : ℝ) + 1))
      atTop (𝓝 (Real.log 2)) :=
    tendsto_alt_harmonic.comp (tendsto_add_atTop_nat (k - 1))
  exact (hcomp.sub tendsto_const_nhds).const_mul _

private lemma tendsto_alt_inv_sq_pair (k d : ℕ) (hk : 1 ≤ k) (hodd : Odd d) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (1 / (((n : ℝ) + (k : ℝ)) ^ 2) + 1 / (((n : ℝ) + (k : ℝ) + (d : ℝ)) ^ 2)))
      atTop (𝓝 (∑ j ∈ Finset.range d, (-1 : ℝ) ^ j / (((k : ℝ) + (j : ℝ)) ^ 2))) := by
  have hd_pow : ∀ m : ℕ, (-1 : ℝ) ^ (m + d) = - (-1 : ℝ) ^ m := by
    intro m
    rw [pow_add, Odd.neg_one_pow hodd]
    ring
  have hpart : ∀ N : ℕ,
      (∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (1 / (((n : ℝ) + (k : ℝ)) ^ 2) + 1 / (((n : ℝ) + (k : ℝ) + (d : ℝ)) ^ 2))) =
      (∑ j ∈ Finset.range d, (-1 : ℝ) ^ j / (((k : ℝ) + (j : ℝ)) ^ 2)) -
      (∑ j ∈ Finset.range d, (-1 : ℝ) ^ (N + j) / (((N : ℝ) + (k : ℝ) + (j : ℝ)) ^ 2)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep :
          (∑ j ∈ Finset.range d, (-1 : ℝ) ^ (N + j) / (((N : ℝ) + (k : ℝ) + (j : ℝ)) ^ 2)) -
          (∑ j ∈ Finset.range d, (-1 : ℝ) ^ (N + 1 + j) / ((((N + 1 : ℕ) : ℝ) + (k : ℝ) + (j : ℝ)) ^ 2)) =
          (-1 : ℝ) ^ N * (1 / (((N : ℝ) + (k : ℝ)) ^ 2) + 1 / (((N : ℝ) + (k : ℝ) + (d : ℝ)) ^ 2)) := by
        obtain ⟨m, rfl⟩ := hodd
        rw [Finset.sum_range_succ' (n := 2 * m), Finset.sum_range_succ (n := 2 * m)]
        have hcongr :
            (∑ j ∈ Finset.range (2 * m),
              (-1 : ℝ) ^ (N + (j + 1)) / (((N : ℝ) + (k : ℝ) + ((j + 1 : ℕ) : ℝ)) ^ 2)) =
            ∑ j ∈ Finset.range (2 * m),
              (-1 : ℝ) ^ (N + 1 + j) / ((((N + 1 : ℕ) : ℝ) + (k : ℝ) + (j : ℝ)) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show N + (j + 1) = N + 1 + j by omega]
          congr 2; push_cast; ring
        rw [hcongr]
        have hlast_pow : (-1 : ℝ) ^ (N + 1 + 2 * m) = - (-1 : ℝ) ^ N := by
          rw [show N + 1 + 2 * m = N + (2 * m + 1) by omega]
          exact hd_pow N
        rw [hlast_pow]
        push_cast
        ring
      linarith
  simp_rw [hpart]
  have htail : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range d,
      (-1 : ℝ) ^ (N + j) / (((N : ℝ) + (k : ℝ) + (j : ℝ)) ^ 2)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range d, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum _ fun j _ => ?_
    refine squeeze_zero_norm (fun N => ?_) (tendsto_inv_add_const ((k : ℝ) + (j : ℝ)))
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
    have hge1 : (1 : ℝ) ≤ (N : ℝ) + (k : ℝ) + (j : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) j]
    have hsq : (N : ℝ) + (k : ℝ) + (j : ℝ) ≤ ((N : ℝ) + (k : ℝ) + (j : ℝ)) ^ 2 := by nlinarith
    have hle := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < (N : ℝ) + (k : ℝ) + (j : ℝ)) hsq
    simpa [add_assoc] using hle
  simpa using tendsto_const_nhds.sub htail

private lemma eldar_series_2 :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / (a n : ℝ))
      ((1678950598 : ℝ) / 2205 - 23068672 * Real.log 2 / 21) := by
  have hsum : Summable (fun n : ℕ => (-1 : ℝ) ^ n / (a n : ℝ)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => (1 : ℝ) / (a n : ℝ))
      eldar_series_1.summable fun n => ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (Nat.cast_nonneg (a n))]
  rw [hsum.hasSum_iff_tendsto_nat]
  have hrew : ∀ n : ℕ, (-1 : ℝ) ^ n / (a n : ℝ) = (-1 : ℝ) ^ n * pfR (n : ℝ) := fun n => by
    rw [← inv_a_eq_pfR n]; ring
  simp_rw [hrew]
  unfold pfR
  have hp1 := (tendsto_alt_inv_shift 1 (by decide)).sub (tendsto_alt_inv_shift 12 (by decide)) |>.const_mul (132 : ℝ)
  have hp2 := (tendsto_alt_inv_shift 2 (by decide)).sub (tendsto_alt_inv_shift 11 (by decide)) |>.const_mul (1450790 / 21 : ℝ)
  have hp3 := (tendsto_alt_inv_shift 3 (by decide)).sub (tendsto_alt_inv_shift 10 (by decide)) |>.const_mul (13935570 / 7 : ℝ)
  have hp4 := (tendsto_alt_inv_shift 4 (by decide)).sub (tendsto_alt_inv_shift 9 (by decide)) |>.const_mul (108529740 / 7 : ℝ)
  have hp5 := (tendsto_alt_inv_shift 5 (by decide)).sub (tendsto_alt_inv_shift 8 (by decide)) |>.const_mul (41207760 : ℝ)
  have hp6 := (tendsto_alt_inv_shift 6 (by decide)).sub (tendsto_alt_inv_shift 7 (by decide)) |>.const_mul (28174608 : ℝ)
  have hq2 := (tendsto_alt_inv_sq_pair 2 9 (by decide) ⟨4, by omega⟩).const_mul (-14520 : ℝ)
  have hq3 := (tendsto_alt_inv_sq_pair 3 7 (by decide) ⟨3, by omega⟩).const_mul (-653400 : ℝ)
  have hq4 := (tendsto_alt_inv_sq_pair 4 5 (by decide) ⟨2, by omega⟩).const_mul (-7840800 : ℝ)
  have hq5 := (tendsto_alt_inv_sq_pair 5 3 (by decide) ⟨1, by omega⟩).const_mul (-36590400 : ℝ)
  have hq6 := (tendsto_alt_inv_sq_pair 6 1 (by decide) ⟨0, by omega⟩).const_mul (-76839840 : ℝ)
  have htot := (((((((((hp1.add hp2).add hp3).add hp4).add hp5).add hp6).add hq2).add hq3).add hq4).add hq5).add hq6
  have hfun : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n *
        (132 * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 12)) +
        (1450790 / 21) * (1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 11)) +
        (13935570 / 7) * (1 / ((n : ℝ) + 3) - 1 / ((n : ℝ) + 10)) +
        (108529740 / 7) * (1 / ((n : ℝ) + 4) - 1 / ((n : ℝ) + 9)) +
        41207760 * (1 / ((n : ℝ) + 5) - 1 / ((n : ℝ) + 8)) +
        28174608 * (1 / ((n : ℝ) + 6) - 1 / ((n : ℝ) + 7)) +
        (-14520) * (1 / ((n : ℝ) + 2) ^ 2 + 1 / ((n : ℝ) + 11) ^ 2) +
        (-653400) * (1 / ((n : ℝ) + 3) ^ 2 + 1 / ((n : ℝ) + 10) ^ 2) +
        (-7840800) * (1 / ((n : ℝ) + 4) ^ 2 + 1 / ((n : ℝ) + 9) ^ 2) +
        (-36590400) * (1 / ((n : ℝ) + 5) ^ 2 + 1 / ((n : ℝ) + 8) ^ 2) +
        (-76839840) * (1 / ((n : ℝ) + 6) ^ 2 + 1 / ((n : ℝ) + 7) ^ 2))) =
      132 * ((∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + (1 : ℕ))) -
             (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + (12 : ℕ)))) +
      (1450790 / 21) * ((∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + (2 : ℕ))) -
                        (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + (11 : ℕ)))) +
      (13935570 / 7) * ((∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + (3 : ℕ))) -
                        (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + (10 : ℕ)))) +
      (108529740 / 7) * ((∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + (4 : ℕ))) -
                         (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + (9 : ℕ)))) +
      41207760 * ((∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + (5 : ℕ))) -
                  (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + (8 : ℕ)))) +
      28174608 * ((∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + (6 : ℕ))) -
                  (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + (7 : ℕ)))) +
      (-14520) * (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n *
        (1 / (((n : ℝ) + (2 : ℕ)) ^ 2) + 1 / (((n : ℝ) + (2 : ℕ) + (9 : ℕ)) ^ 2))) +
      (-653400) * (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n *
        (1 / (((n : ℝ) + (3 : ℕ)) ^ 2) + 1 / (((n : ℝ) + (3 : ℕ) + (7 : ℕ)) ^ 2))) +
      (-7840800) * (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n *
        (1 / (((n : ℝ) + (4 : ℕ)) ^ 2) + 1 / (((n : ℝ) + (4 : ℕ) + (5 : ℕ)) ^ 2))) +
      (-36590400) * (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n *
        (1 / (((n : ℝ) + (5 : ℕ)) ^ 2) + 1 / (((n : ℝ) + (5 : ℕ) + (3 : ℕ)) ^ 2))) +
      (-76839840) * (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n *
        (1 / (((n : ℝ) + (6 : ℕ)) ^ 2) + 1 / (((n : ℝ) + (6 : ℕ) + (1 : ℕ)) ^ 2))) := by
    intro N
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Nat.cast_ofNat, add_assoc]
    norm_num
    ring
  simp_rw [hfun]
  convert htot using 2
  norm_num [Finset.sum_range_succ]
  ring

end OMA.Proof_oeis_a140934

theorem OMA.solution : type_of% @OMA.S_oeis_a140934.main :=
  ⟨OMA.Proof_oeis_a140934.emp_all,
   OMA.Proof_oeis_a140934.a_berselli_closed,
   OMA.Proof_oeis_a140934.a_narayana,
   OMA.Proof_oeis_a140934.a_pronic_prod,
   OMA.Proof_oeis_a140934.gf_eq,
   OMA.Proof_oeis_a140934.eldar_series_1,
   OMA.Proof_oeis_a140934.eldar_series_2⟩
