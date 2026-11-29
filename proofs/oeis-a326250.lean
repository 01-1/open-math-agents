import OMAStatements.S_oeis_a326250
import Mathlib

/-!
Proof of the formula A006125(n) = A326250(n) + A000108(n).

Graphs without a weakly nesting pair are the sets of intervals in which no interval contains
another. Let F n p be the family of such sets with right endpoints at most n and left endpoints
at most p. Splitting by the edge with right endpoint n+1 (there is at most one) gives
|F (n+1) p| = |F n p| + sum over k < min p n of |F n k|, and the ballot numbers
g p q = C(p+q, q) - C(p+q, q-1) satisfy the same recurrence, with g n n the Catalan number.
-/

namespace OMA.P_oeis_a326250

open Finset OMA.S_oeis_a326250

/-- Ballot numbers. -/
def g (p q : ℕ) : ℤ :=
  (Nat.choose (p + q) q : ℤ) - (if q = 0 then 0 else (Nat.choose (p + q) (q - 1) : ℤ))

lemma g_zero (p : ℕ) : g p 0 = 1 := by simp [g]

lemma g_succ (p q : ℕ) : g (p + 1) (q + 1) = g (p + 1) q + g p (q + 1) := by
  rcases q with _ | k
  · simp [g]; ring
  · simp only [g, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero _)]
    have h1 : (p + 1 + (k + 1 + 1)).choose (k + 1 + 1)
        = (p + 1 + (k + 1)).choose (k + 1) + (p + (k + 1 + 1)).choose (k + 1 + 1) := by
      have : p + 1 + (k + 1 + 1) = (p + (k + 1 + 1)) + 1 := by ring
      rw [this, Nat.choose_succ_succ]
      congr 2; ring
    have h2 : (p + 1 + (k + 1 + 1)).choose (k + 1)
        = (p + 1 + (k + 1)).choose k + (p + (k + 1 + 1)).choose (k + 1) := by
      have : p + 1 + (k + 1 + 1) = (p + (k + 1 + 1)) + 1 := by ring
      rw [this, Nat.choose_succ_succ]
      congr 2; ring
    rw [h1, h2]
    push_cast
    ring

lemma g_sum (p s : ℕ) : ∑ k ∈ range (s + 1), g p k = g (p + 1) s := by
  induction s with
  | zero => simp [g_zero]
  | succ s ih => rw [sum_range_succ, ih, g_succ]

lemma g_diag (p : ℕ) : g p (p + 1) = 0 := by
  simp only [g, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
  have : p + (p + 1) = 2 * p + 1 := by ring
  rw [this, Nat.choose_symm_half]
  simp

lemma g_diag' (p : ℕ) : g (p + 1) (p + 1) = g (p + 1) p := by
  rw [g_succ, g_diag]; simp

lemma g_cat (n : ℕ) : g n n = ((Nat.choose (2 * n) n / (n + 1) : ℕ) : ℤ) := by
  rcases n with _ | k
  · simp [g]
  · simp only [g, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
    have e : k + 1 + (k + 1) = 2 * (k + 1) := by ring
    rw [e]
    have hs : (2 * (k + 1)).choose k = (2 * (k + 1)).choose (k + 2) :=
      Nat.choose_symm_of_eq_add (by ring)
    have hr := Nat.choose_succ_right_eq (2 * (k + 1)) (k + 1)
    have e2 : 2 * (k + 1) - (k + 1) = k + 1 := by omega
    rw [e2] at hr
    rw [hs]
    set X := (2 * (k + 1)).choose (k + 1)
    set Y := (2 * (k + 1)).choose (k + 2)
    have hYX : Y ≤ X := by
      by_contra h
      rw [not_le] at h
      have : X * (k + 1) < Y * (k + 1 + 1) := by
        calc X * (k + 1) ≤ X * (k + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
          _ < Y * (k + 1 + 1) := Nat.mul_lt_mul_of_pos_right h (by omega)
      omega
    have hd : X / (k + 1 + 1) = X - Y := by
      apply Nat.div_eq_of_eq_mul_left (by omega)
      rw [Nat.sub_mul, hr]
      have : X * (k + 1 + 1) = X * (k + 1) + X := by ring
      omega
    rw [hd]
    push_cast [hYX]
    ring

/-- No interval contains another. -/
def NN (G : Finset (ℕ × ℕ)) : Prop := ∀ e ∈ G, ∀ f ∈ G, e.1 ≤ f.1 → f.2 ≤ e.2 → e = f

/-- Intervals with left endpoint in 1..p and right endpoint at most n. -/
def box (n p : ℕ) : Finset (ℕ × ℕ) := (Icc 1 p ×ˢ Icc 1 n).filter (fun e => e.1 < e.2)

lemma mem_box {n p : ℕ} {e : ℕ × ℕ} :
    e ∈ box n p ↔ 1 ≤ e.1 ∧ e.1 ≤ p ∧ e.2 ≤ n ∧ e.1 < e.2 := by
  simp only [box, mem_filter, mem_product, mem_Icc]; omega

open Classical in
/-- The non-nesting sets of intervals inside box n p. -/
noncomputable def F (n p : ℕ) : Finset (Finset (ℕ × ℕ)) := (box n p).powerset.filter NN

lemma mem_F {n p : ℕ} {G : Finset (ℕ × ℕ)} : G ∈ F n p ↔ (∀ e ∈ G, e ∈ box n p) ∧ NN G := by
  simp only [F, mem_filter, mem_powerset, subset_iff]

lemma F_zero (p : ℕ) : F 0 p = {∅} := by
  ext G
  rw [mem_F, mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    apply eq_empty_of_forall_notMem
    intro e he
    have := mem_box.1 (h e he)
    omega
  · rintro rfl
    exact ⟨fun e he => absurd he (notMem_empty e), fun e he => absurd he (notMem_empty e)⟩

lemma F_succ (n p : ℕ) : F (n + 1) p = F n p ∪
    (range (min p n)).biUnion (fun k => (F n k).image (insert (k + 1, n + 1))) := by
  ext G
  simp only [mem_union, mem_biUnion, mem_image, mem_range]
  constructor
  · intro hG
    obtain ⟨hb, hN⟩ := mem_F.1 hG
    by_cases h : ∃ e ∈ G, e.2 = n + 1
    · obtain ⟨e, he, he2⟩ := h
      have heb := mem_box.1 (hb e he)
      right
      refine ⟨e.1 - 1, by omega, G.erase e, ?_, ?_⟩
      · rw [mem_F]
        refine ⟨?_, ?_⟩
        · intro f hf
          obtain ⟨hfe, hfG⟩ := mem_erase.1 hf
          have hfb := mem_box.1 (hb f hfG)
          rw [mem_box]
          have h1 : f.1 < e.1 := by
            by_contra hc
            exact hfe (hN e he f hfG (by omega) (by omega)).symm
          have h2 : f.2 ≠ n + 1 := by
            intro hc
            exact hfe (hN f hfG e he (by omega) (by omega))
          omega
        · intro f hf f' hf'
          exact hN f (mem_of_mem_erase hf) f' (mem_of_mem_erase hf')
      · have : (e.1 - 1 + 1, n + 1) = e := by
          apply Prod.ext
          · dsimp only; omega
          · dsimp only; omega
        rw [this, insert_erase he]
    · left
      simp only [not_exists, not_and] at h
      rw [mem_F]
      refine ⟨fun e he => ?_, hN⟩
      have := mem_box.1 (hb e he)
      have := h e he
      rw [mem_box]
      omega
  · rintro (hG | ⟨k, hk, G', hG', rfl⟩)
    · obtain ⟨hb, hN⟩ := mem_F.1 hG
      rw [mem_F]
      refine ⟨fun e he => ?_, hN⟩
      have := mem_box.1 (hb e he)
      rw [mem_box]
      omega
    · obtain ⟨hb, hN⟩ := mem_F.1 hG'
      rw [mem_F]
      constructor
      · intro e he
        rcases mem_insert.1 he with rfl | he
        · rw [mem_box]; dsimp only; omega
        · have := mem_box.1 (hb e he)
          rw [mem_box]
          omega
      · intro e he f hf h1 h2
        rcases mem_insert.1 he with rfl | he <;> rcases mem_insert.1 hf with rfl | hf
        · rfl
        · have := mem_box.1 (hb f hf)
          dsimp only at h1 h2
          omega
        · have := mem_box.1 (hb e he)
          dsimp only at h1 h2
          omega
        · exact hN e he f hf h1 h2

lemma card_F_succ (n p : ℕ) :
    #(F (n + 1) p) = #(F n p) + ∑ k ∈ range (min p n), #(F n k) := by
  have key : ∀ k, ∀ G ∈ F n k, ∀ f ∈ G, f.2 ≤ n := fun k G hG f hf =>
    (mem_box.1 ((mem_F.1 hG).1 f hf)).2.2.1
  have key' : ∀ k, ∀ G ∈ F n k, (k + 1, n + 1) ∉ G := fun k G hG hc => by
    have := key k G hG _ hc
    dsimp only at this
    omega
  have hd1 : Disjoint (F n p)
      ((range (min p n)).biUnion (fun k => (F n k).image (insert (k + 1, n + 1)))) := by
    rw [disjoint_left]
    intro G hG hG2
    simp only [mem_biUnion, mem_image, mem_range] at hG2
    obtain ⟨k, -, G', -, rfl⟩ := hG2
    have := key p _ hG (k + 1, n + 1) (mem_insert_self _ _)
    dsimp only at this
    omega
  have hd2 : ((range (min p n) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k => (F n k).image (insert (k + 1, n + 1))) := by
    intro k _ k' _ hne
    simp only [Function.onFun, disjoint_left, mem_image]
    rintro G ⟨G1, h1, rfl⟩ ⟨G2, h2, h⟩
    have hm : (k + 1, n + 1) ∈ insert (k' + 1, n + 1) G2 := by
      rw [h]; exact mem_insert_self _ _
    rcases mem_insert.1 hm with heq | hin
    · simp only [Prod.mk.injEq] at heq
      omega
    · exact absurd (key k' G2 h2 _ hin) (by dsimp only; omega)
  rw [F_succ, card_union_of_disjoint hd1, card_biUnion hd2]
  congr 1
  apply sum_congr rfl
  intro k _
  apply card_image_of_injOn
  intro G1 h1 G2 h2 h
  have h' := congrArg (fun s => s.erase (k + 1, n + 1)) h
  simp only [erase_insert (key' k G1 h1), erase_insert (key' k G2 h2)] at h'
  exact h'

lemma card_F (n : ℕ) : ∀ p : ℕ, (#(F n p) : ℤ) = g n (min p (n - 1)) := by
  induction n with
  | zero => intro p; simp [F_zero, g]
  | succ n ih =>
    intro p
    rw [card_F_succ]
    push_cast
    rw [ih p]
    have hs : ∑ k ∈ range (min p n), (#(F n k) : ℤ) = ∑ k ∈ range (min p n), g n k := by
      apply sum_congr rfl
      intro k hk
      rw [ih k]
      congr 1
      have := mem_range.1 hk
      omega
    rw [hs]
    rcases Nat.eq_zero_or_pos (min p n) with h0 | hpos
    · have : min p (n - 1) = 0 := by omega
      rw [h0, this]
      simp [g_zero]
    · obtain ⟨t, ht⟩ : ∃ t, min p n = t + 1 := ⟨min p n - 1, by omega⟩
      rw [ht, g_sum]
      by_cases hpn : p < n
      · have e1 : min p (n - 1) = t + 1 := by omega
        rw [e1, g_succ]
        ring
      · have e1 : min p (n - 1) = t := by omega
        have e2 : n = t + 1 := by omega
        rw [e1, g_succ, e2, g_diag']
        ring

lemma card_box (n : ℕ) : #(box n n) = n * (n - 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : box (n + 1) (n + 1) = box n n ∪ (Icc 1 n).image (fun i => (i, n + 1)) := by
      ext ⟨i, j⟩
      simp only [mem_union, mem_box, mem_image, mem_Icc, Prod.mk.injEq]
      constructor
      · intro h
        by_cases hj : j = n + 1
        · right; exact ⟨i, by omega, rfl, hj.symm⟩
        · left; omega
      · rintro (h | ⟨i', h, rfl, rfl⟩) <;> omega
    have hd : Disjoint (box n n) ((Icc 1 n).image (fun i => (i, n + 1))) := by
      rw [disjoint_left]
      intro e he he2
      obtain ⟨i, -, rfl⟩ := mem_image.1 he2
      have := mem_box.1 he
      dsimp only at this
      omega
    rw [h, card_union_of_disjoint hd, ih, card_image_of_injOn, Nat.card_Icc, Nat.triangle_succ]
    · omega
    · intro i _ i' _ hii
      simp only [Prod.mk.injEq] at hii
      exact hii.1

lemma nn_iff {n : ℕ} {G : Finset (ℕ × ℕ)} (hG : G ⊆ edges n) : NN G ↔ ¬ WeaklyNesting G := by
  have hb : ∀ e ∈ G, e.1 < e.2 := fun e he => (mem_box.1 (hG he)).2.2.2
  constructor
  · rintro hN ⟨e, he, f, hf, hne, h | h⟩
    · exact hne (hN e he f hf h.1 h.2.2)
    · exact hne (hN f hf e he h.1 h.2.2).symm
  · intro hW e he f hf h1 h2
    by_contra hne
    exact hW ⟨e, he, f, hf, hne, Or.inl ⟨h1, hb f hf, h2⟩⟩

end OMA.P_oeis_a326250

open Finset OMA.S_oeis_a326250 OMA.P_oeis_a326250 in
theorem OMA.solution : type_of% @OMA.S_oeis_a326250.main := by
  intro n
  have hF : (edges n).powerset.filter (fun G => ¬ WeaklyNesting G) = F n n := by
    ext G
    rw [mem_F, mem_filter, mem_powerset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun e he => h1 he, (nn_iff h1).2 h2⟩
    · rintro ⟨h1, h2⟩
      have h1' : G ⊆ edges n := fun e he => h1 e he
      exact ⟨h1', (nn_iff h1').1 h2⟩
  have hsum := card_filter_add_card_filter_not (s := (edges n).powerset)
    (fun G => WeaklyNesting G)
  rw [hF, card_powerset] at hsum
  have hbox : #(edges n) = n * (n - 1) / 2 := card_box n
  have hcat : (#(F n n) : ℤ) = ((Nat.choose (2 * n) n / (n + 1) : ℕ) : ℤ) := by
    rw [card_F, ← g_cat]
    rcases n with _ | t
    · rfl
    · have : min (t + 1) (t + 1 - 1) = t := by omega
      rw [this, g_diag']
  have hcat' : #(F n n) = Nat.choose (2 * n) n / (n + 1) := by exact_mod_cast hcat
  unfold A006125 a A000108
  rw [← hbox, ← hsum, hcat']
