import OMAStatements.S_oeis_a177316
import Mathlib

namespace OMA.S_oeis_a177316_Proof

open Finset

-- Part 1: Weak and positive compositions (stars and bars)

private def weakComp : ℕ → ℕ → Finset (List ℕ)
  | 0, 0 => {[]}
  | _ + 1, 0 => ∅
  | n, s + 1 =>
      (range (n + 1)).biUnion fun a => (weakComp (n - a) s).image (fun t => a :: t)

private lemma mem_weakComp : ∀ (s n : ℕ) (l : List ℕ),
    l ∈ weakComp n s ↔ l.length = s ∧ l.sum = n := by
  intro s
  induction s with
  | zero =>
    intro n l
    cases n with
    | zero =>
      simp only [weakComp, mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    | succ n =>
      simp only [weakComp, notMem_empty, false_iff]
      rintro ⟨hlen, hsum⟩
      have := List.eq_nil_of_length_eq_zero hlen
      subst this
      simp at hsum
  | succ s ih =>
    intro n l
    simp only [weakComp, mem_biUnion, mem_range, mem_image]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      rw [ih (n - a) t] at ht
      exact ⟨by simp [ht.1], by simp [ht.2]; omega⟩
    · rintro ⟨hlen, hsum⟩
      cases l with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.sum_cons] at hsum
        refine ⟨a, by omega, t, ?_, rfl⟩
        rw [ih (n - a) t]
        exact ⟨hlen, by omega⟩

private lemma list_map_id_of_mem {α : Type*} {f : α → α} {l : List α}
    (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private lemma hockey_stick (n s : ℕ) :
    ∑ b ∈ range (n + 1), Nat.choose (b + s) s = Nat.choose (n + s + 1) (s + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h1 : n + 1 + s + 1 = (n + s + 1) + 1 := by omega
    have h2 : n + 1 + s = n + s + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (n + s + 1) s]
    simp only [Nat.succ_eq_add_one]
    omega

private lemma card_weakComp : ∀ (s n : ℕ), 1 ≤ s →
    (weakComp n s).card = Nat.choose (n + s - 1) (s - 1) := by
  intro s
  induction s with
  | zero => intro _ h; omega
  | succ s ih =>
    intro n _
    cases s with
    | zero =>
      simp only [weakComp, Nat.add_sub_cancel, Nat.choose_zero_right]
      have hsub : ((range (n + 1)).biUnion fun a => (weakComp (n - a) 0).image (fun t => a :: t)) = {[n]} := by
        ext l
        simp only [mem_biUnion, mem_range, mem_image, mem_singleton]
        constructor
        · rintro ⟨a, ha, t, ht, rfl⟩
          rw [mem_weakComp] at ht
          have ht0 := List.eq_nil_of_length_eq_zero ht.1
          subst ht0
          simp at ht
          have : a = n := by omega
          subst this; rfl
        · rintro rfl
          refine ⟨n, by omega, [], ?_, rfl⟩
          rw [mem_weakComp]
          simp
      rw [hsub, card_singleton]
    | succ s =>
      have hdef : weakComp n (s + 1 + 1) =
          (range (n + 1)).biUnion fun a => (weakComp (n - a) (s + 1)).image (fun t => a :: t) := by
        cases n <;> rfl
      rw [hdef]
      have hdisj : Set.PairwiseDisjoint (range (n + 1) : Set ℕ)
          (fun a => (weakComp (n - a) (s + 1)).image (fun t => a :: t)) := by
        intro a₁ _ a₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro l hl1 hl2
        rcases mem_image.mp hl1 with ⟨t₁, _, rfl⟩
        rcases mem_image.mp hl2 with ⟨t₂, _, heq⟩
        exact hne (List.cons.inj heq).1.symm
      rw [card_biUnion hdisj]
      have hinj : ∀ a, Function.Injective (fun t : List ℕ => a :: t) :=
        fun _ _ _ h => (List.cons.inj h).2
      have hstep : (∑ a ∈ range (n + 1), ((weakComp (n - a) (s + 1)).image (fun t => a :: t)).card) =
          ∑ a ∈ range (n + 1), Nat.choose (n - a + s) s := by
        refine sum_congr rfl fun a _ => ?_
        rw [card_image_of_injective _ (hinj a), ih (n - a) (by omega)]
        simp
      rw [hstep]
      have hrev : (∑ a ∈ range (n + 1), Nat.choose (n - a + s) s) =
          ∑ b ∈ range (n + 1), Nat.choose (b + s) s := by
        refine sum_bij (fun a _ => n - a) ?_ ?_ ?_ ?_
        · intro a ha; simp only [mem_range] at ha ⊢; omega
        · intro a₁ ha₁ a₂ ha₂ heq; simp only [mem_range] at ha₁ ha₂; omega
        · intro b hb; simp only [mem_range] at hb; exact ⟨n - b, mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [hrev, hockey_stick]
      have h1 : n + (s + 1 + 1) - 1 = n + s + 1 := by omega
      have h2 : s + 1 + 1 - 1 = s + 1 := by omega
      rw [h1, h2]

private def posComp (n r : ℕ) : Finset (List ℕ) :=
  (weakComp (n - r) r).image (List.map (· + 1))

private lemma mem_posComp {n r : ℕ} (hrn : r ≤ n) (l : List ℕ) :
    l ∈ posComp n r ↔ l.length = r ∧ l.sum = n ∧ ∀ x ∈ l, 1 ≤ x := by
  simp only [posComp, mem_image, mem_weakComp]
  constructor
  · rintro ⟨t, ⟨hlen, hsum⟩, rfl⟩
    refine ⟨by simp [hlen], ?_, ?_⟩
    · have hmap : (t.map (· + 1)).sum = t.sum + t.length := by
        induction t with
        | nil => simp
        | cons x xs ih => simp [ih]; omega
      rw [hmap, hlen, hsum]; omega
    · intro x hx
      rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
      omega
  · rintro ⟨hlen, hsum, hpos⟩
    refine ⟨l.map (· - 1), ⟨by simp [hlen], ?_⟩, ?_⟩
    · have hmap : (l.map (· - 1)).sum + l.length = l.sum := by
        clear hlen hsum hrn
        induction l with
        | nil => simp
        | cons x xs ih =>
          have hx : 1 ≤ x := hpos x (by simp)
          have hxs : ∀ y ∈ xs, 1 ≤ y := fun y hy => hpos y (by simp [hy])
          have := ih hxs
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
      omega
    · rw [List.map_map]
      refine list_map_id_of_mem fun x hx => ?_
      have := hpos x hx
      simp; omega

private lemma card_posComp {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (posComp n r).card = Nat.choose (n - 1) (r - 1) := by
  unfold posComp
  rw [card_image_of_injective]
  · rw [card_weakComp r (n - r) hr]
    have : n - r + r - 1 = n - 1 := by omega
    rw [this]
  · intro l₁ l₂ h
    have hlen : l₁.length = l₂.length := by
      have := congrArg List.length h
      simpa using this
    apply List.ext_getElem hlen
    intro i h1 h2
    have hi := congrArg (fun l => l[i]?) h
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2] at hi
    simp at hi
    exact hi

-- Part 2: Encoding a single Bool list via splitTrue / joinTrue

private def splitTrue : List Bool → List ℕ
  | [] => [0]
  | true :: xs => 0 :: splitTrue xs
  | false :: xs =>
      match splitTrue xs with
      | [] => [1]
      | c :: cs => (c + 1) :: cs

private def joinTrue : List ℕ → List Bool
  | [] => []
  | [d] => List.replicate d false
  | d :: d' :: ds => List.replicate d false ++ true :: joinTrue (d' :: ds)

private lemma splitTrue_ne_nil (l : List Bool) : splitTrue l ≠ [] := by
  induction l with
  | nil => simp [splitTrue]
  | cons b xs ih =>
    cases b with
    | true => simp [splitTrue]
    | false =>
      simp only [splitTrue]
      cases h : splitTrue xs with
      | nil => simp
      | cons c cs => simp

private lemma joinTrue_splitTrue (l : List Bool) : joinTrue (splitTrue l) = l := by
  induction l with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | true =>
      simp only [splitTrue]
      cases h : splitTrue xs with
      | nil => exact absurd h (splitTrue_ne_nil xs)
      | cons d ds =>
        simp only [joinTrue, List.replicate_zero, List.nil_append]
        rw [← h, ih]
    | false =>
      simp only [splitTrue]
      cases h : splitTrue xs with
      | nil => exact absurd h (splitTrue_ne_nil xs)
      | cons c cs =>
        cases cs with
        | nil =>
          simp only [joinTrue, List.replicate_succ]
          rw [← ih, h]
          rfl
        | cons d ds =>
          simp only [joinTrue, List.replicate_succ, List.cons_append]
          rw [← ih, h]
          rfl

private lemma splitTrue_replicate_false (d : ℕ) :
    splitTrue (List.replicate d false) = [d] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [List.replicate_succ, splitTrue, ih]

private lemma splitTrue_replicate_false_append_true (d : ℕ) (xs : List Bool) :
    splitTrue (List.replicate d false ++ true :: xs) = d :: splitTrue xs := by
  induction d with
  | zero => simp [splitTrue]
  | succ d ih =>
    simp only [List.replicate_succ, List.cons_append, splitTrue, ih]

private lemma splitTrue_joinTrue (ds : List ℕ) (h : ds ≠ []) :
    splitTrue (joinTrue ds) = ds := by
  induction ds with
  | nil => exact absurd rfl h
  | cons d ds ih =>
    cases ds with
    | nil =>
      simp only [joinTrue]
      exact splitTrue_replicate_false d
    | cons d' ds' =>
      simp only [joinTrue]
      rw [splitTrue_replicate_false_append_true, ih (by simp)]

private lemma splitTrue_length (l : List Bool) :
    (splitTrue l).length = l.count true + 1 := by
  induction l with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | true => simp [splitTrue, ih]
    | false =>
      have hcf : (false :: xs).count true = xs.count true := by simp
      rw [hcf]
      simp only [splitTrue]
      cases h : splitTrue xs with
      | nil => exact absurd h (splitTrue_ne_nil xs)
      | cons c cs =>
        rw [h] at ih
        simpa using ih

private lemma splitTrue_sum (l : List Bool) :
    (splitTrue l).sum = l.count false := by
  induction l with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | true =>
      simp [splitTrue, ih]
    | false =>
      simp only [splitTrue, List.count_cons, beq_self_eq_true, ↓reduceIte]
      cases h : splitTrue xs with
      | nil => exact absurd h (splitTrue_ne_nil xs)
      | cons c cs =>
        rw [h] at ih
        simp only [List.sum_cons] at ih ⊢
        omega

private lemma head?_eq_some_true_iff (l : List Bool) (hl : 1 ≤ l.count true) :
    l.head? = some true ↔ (splitTrue l).head? = some 0 := by
  cases l with
  | nil => simp at hl
  | cons b xs =>
    cases b with
    | true => simp [splitTrue]
    | false =>
      simp only [List.head?_cons, Option.some.injEq, Bool.false_eq_true, false_iff, splitTrue]
      cases h : splitTrue xs with
      | nil => exact absurd h (splitTrue_ne_nil xs)
      | cons c cs => simp

private lemma getLast?_eq_some_true_iff (l : List Bool) (hl : 1 ≤ l.count true) :
    l.getLast? = some true ↔ (splitTrue l).getLast? = some 0 := by
  induction l with
  | nil => simp at hl
  | cons b xs ih =>
    cases xs with
    | nil =>
      cases b with
      | true => simp [splitTrue]
      | false => simp at hl
    | cons y ys =>
      have hlast : (b :: y :: ys).getLast? = (y :: ys).getLast? := rfl
      rw [hlast]
      cases b with
      | true =>
        simp only [splitTrue]
        have hne : splitTrue (y :: ys) ≠ [] := splitTrue_ne_nil _
        have hlast2 : (0 :: splitTrue (y :: ys)).getLast? = (splitTrue (y :: ys)).getLast? := by
          cases h : splitTrue (y :: ys) with
          | nil => exact absurd h hne
          | cons d ds => rfl
        rw [hlast2]
        by_cases hct : 1 ≤ (y :: ys).count true
        · exact ih hct
        · have hall : ∀ z ∈ y :: ys, z = false := by
            intro z hz
            by_contra hne
            have hzt : z = true := by cases z <;> tauto
            subst hzt
            have : 1 ≤ (y :: ys).count true := List.count_pos_iff.mpr hz
            omega
          have hrep : y :: ys = List.replicate (y :: ys).length false := by
            apply List.eq_replicate_iff.mpr
            exact ⟨rfl, hall⟩
          have hpos : 1 ≤ (y :: ys).length := by simp
          rw [hrep]
          rw [splitTrue_replicate_false]
          have hgl1 : (List.replicate (y :: ys).length false).getLast? = some false := by
            cases hlen : (y :: ys).length with
            | zero => omega
            | succ k => simp [List.getLast?_replicate]
          rw [hgl1]
          simp [Nat.ne_of_gt hpos]
      | false =>
        have hct : 1 ≤ (y :: ys).count true := by simpa using hl
        rw [ih hct]
        simp only [splitTrue]
        cases h : splitTrue (y :: ys) with
        | nil => exact absurd h (splitTrue_ne_nil _)
        | cons c cs =>
          cases cs with
          | nil =>
            have hlen := splitTrue_length (y :: ys)
            rw [h] at hlen
            simp at hlen
            omega
          | cons d ds => rfl

-- Part 3: Half-blocks of {0, 1} (or {2, 3}) and their exact count

private def splitBy : List ℕ → List ℕ → List (List ℕ)
  | [], _ => []
  | k :: ks, cs => cs.take k :: splitBy ks (cs.drop k)

private lemma splitBy_length (ks cs : List ℕ) : (splitBy ks cs).length = ks.length := by
  induction ks generalizing cs with
  | nil => rfl
  | cons k ks ih => simp [splitBy, ih]

private lemma splitBy_flatten (ks cs : List ℕ) (h : ks.sum = cs.length) :
    (splitBy ks cs).flatten = cs := by
  induction ks generalizing cs with
  | nil =>
    simp at h
    exact (List.eq_nil_of_length_eq_zero h.symm).symm
  | cons k ks ih =>
    simp only [splitBy, List.flatten_cons]
    simp only [List.sum_cons] at h
    rw [ih (cs.drop k) (by simp; omega), List.take_append_drop]

private lemma splitBy_get_length (ks cs : List ℕ) (h : ks.sum = cs.length)
    (i : ℕ) (hi : i < ks.length) :
    ((splitBy ks cs)[i]'(by rw [splitBy_length]; exact hi)).length = ks[i] := by
  induction ks generalizing cs i with
  | nil => simp at hi
  | cons k ks ih =>
    cases i with
    | zero =>
      simp only [splitBy, List.getElem_cons_zero, List.length_take]
      simp only [List.sum_cons] at h
      omega
    | succ i =>
      simp only [splitBy, List.getElem_cons_succ]
      simp only [List.sum_cons] at h
      exact ih (cs.drop k) (by simp; omega) i (by simpa using hi)

private lemma splitBy_eq_of_flatten (B : List (List ℕ)) :
    splitBy (B.map List.length) B.flatten = B := by
  induction B with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.flatten_cons, splitBy]
    rw [List.take_left, List.drop_left, ih]

private def HalfBlock (lead trail : Bool) (n r : ℕ) : Set (List (List Bool)) :=
  {B | B.length = r ∧
    (∀ b ∈ B, 1 ≤ b.count true) ∧
    B.flatten.count true = n ∧
    B.flatten.count false = n ∧
    (∀ i : Fin B.length, (0 < i.val ∨ lead = false) → B[i].head? = some true) ∧
    (∀ i : Fin B.length, (i.val + 1 < B.length ∨ trail = false) → B[i].getLast? = some true)}

private lemma halfBlock_ncard (lead trail : Bool) (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
    (HalfBlock lead trail n r).ncard =
      Nat.choose (n - 1) (r - 1) *
        let s := n - r + (if lead then 1 else 0) + (if trail then 1 else 0)
        if s = 0 then 0 else Nat.choose (n + s - 1) (s - 1) := by
  set s := n - r + (if lead then 1 else 0) + (if trail then 1 else 0)
  by_cases hs0 : s = 0
  · simp only [hs0, ↓reduceIte, mul_zero]
    have hlead : lead = false := by cases lead <;> simp [s] at hs0 ⊢
    have htrail : trail = false := by cases trail <;> simp [s] at hs0 ⊢
    have hrn_eq : r = n := by omega
    have hempty : HalfBlock lead trail n r = ∅ := by
      ext B
      simp only [HalfBlock, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hlen, hpos, hct, hcf, hhead, hlast⟩
      have heq1 : ∀ b ∈ B, b.count true = 1 := by
        have hsum_t : (B.map (fun b => b.count true)).sum = n := by
          rw [← hct]
          clear hlen hpos hct hcf hhead hlast
          induction B with
          | nil => simp
          | cons b bs ih => simp [List.count_append, ih]
        have hge : ∀ x ∈ B.map (fun b => b.count true), 1 ≤ x := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
          exact hpos b hb
        have hlen_m : (B.map (fun b => b.count true)).length = n := by simp [hlen, hrn_eq]
        have hall1 : ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x) → L.sum = L.length → ∀ x ∈ L, x = 1 := by
          intro L
          induction L with
          | nil => intros; simp_all
          | cons x xs ihL =>
            intro hgeL hsumL y hy
            have hx1 : 1 ≤ x := hgeL x (by simp)
            have hxs : ∀ z ∈ xs, 1 ≤ z := fun z hz => hgeL z (by simp [hz])
            have hxs_le : xs.length ≤ xs.sum := by
              clear hgeL hsumL hy hx1 ihL
              induction xs with
              | nil => simp
              | cons u us ihu =>
                have hu : 1 ≤ u := hxs u (by simp)
                have hus := ihu (fun z hz => hxs z (by simp [hz]))
                simp; omega
            simp only [List.sum_cons, List.length_cons] at hsumL
            have hx_eq : x = 1 := by omega
            have hxs_eq : xs.sum = xs.length := by omega
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hx_eq
            · exact ihL hxs hxs_eq y hy'
        intro b hb
        exact hall1 _ hge (by omega) _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
      have hcf0 : B.flatten.count false = 0 := by
        have hsum_f : B.flatten.count false = (B.map (fun b => b.count false)).sum := by
          clear hlen hpos hct hcf hhead hlast heq1
          induction B with
          | nil => simp
          | cons b bs ih => simp [List.count_append, ih]
        rw [hsum_f]
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        have h1 := heq1 B[i] hb
        have hh := (head?_eq_some_true_iff B[i] (by omega)).mp (hhead ⟨i, hi⟩ (Or.inr hlead))
        have hl := (getLast?_eq_some_true_iff B[i] (by omega)).mp (hlast ⟨i, hi⟩ (Or.inr htrail))
        have hlen_s := splitTrue_length B[i]
        rw [h1] at hlen_s
        cases hsp : splitTrue B[i] with
        | nil => simp [hsp] at hlen_s
        | cons d1 ds1 =>
          cases ds1 with
          | nil => simp [hsp] at hlen_s
          | cons d2 ds2 =>
            cases ds2 with
            | nil =>
              rw [hsp] at hh hl
              simp at hh hl
              have hs := splitTrue_sum B[i]
              rw [hsp, hh, hl] at hs
              simpa using hs.symm
            | cons _ _ => simp [hsp] at hlen_s
      omega
    rw [hempty, Set.ncard_empty]
  · simp only [hs0, ↓reduceIte]
    have hs1 : 1 ≤ s := by omega
    rw [← card_posComp hr hrn, ← card_weakComp s n hs1, ← Finset.card_product, ← Set.ncard_coe_finset]
    -- Bijection from HalfBlock lead trail n r to posComp n r ×ˢ weakComp n s
    let encode : List (List Bool) → List ℕ × List ℕ := fun B =>
      let as := B.map (fun b => b.count true)
      let dLead := match B.head? with
        | some b => (splitTrue b).headD 0
        | none => 0
      let dTrail := match B.getLast? with
        | some b => (splitTrue b).getLast?.getD 0
        | none => 0
      let internals := (B.map (fun b => (splitTrue b).tail.dropLast)).flatten
      let cs := (if lead then [dLead] else []) ++ (if trail then [dTrail] else []) ++ internals
      (as, cs)
    let decode : List ℕ × List ℕ → List (List Bool) := fun ⟨as, cs⟩ =>
      let dLead := if lead then cs.headD 0 else 0
      let cs1 := if lead then cs.tail else cs
      let dTrail := if trail then cs1.headD 0 else 0
      let internals := if trail then cs1.tail else cs1
      let chunks := splitBy (as.map (· - 1)) internals
      (List.finRange as.length).map fun i =>
        let hd := if i.val = 0 ∧ lead then dLead else 0
        let tl := if i.val + 1 = as.length ∧ trail then dTrail else 0
        let mid := chunks.getD i.val []
        joinTrue (hd :: (mid ++ [tl]))
    have hsplit_decomp : ∀ (b : List Bool), 1 ≤ b.count true →
        splitTrue b = (splitTrue b).headD 0 :: ((splitTrue b).tail.dropLast ++ [(splitTrue b).getLast?.getD 0]) := by
      intro b hb
      have hlen := splitTrue_length b
      cases hsp : splitTrue b with
      | nil => simp [hsp] at hlen
      | cons d ds =>
        cases ds with
        | nil => simp [hsp] at hlen; omega
        | cons d' ds' =>
          simp only [List.headD_cons, List.tail_cons]
          congr 1
          have hne : d' :: ds' ≠ [] := by simp
          have hlast_eq : (d :: d' :: ds').getLast?.getD 0 = (d' :: ds').getLast hne := by
            have h1 : (d :: d' :: ds').getLast? = (d' :: ds').getLast? := rfl
            rw [h1, List.getLast?_eq_some_getLast hne]; rfl
          rw [hlast_eq]
          exact (List.dropLast_append_getLast hne).symm
    have hbij_mem : ∀ B ∈ HalfBlock lead trail n r, encode B ∈ ((posComp n r ×ˢ weakComp n s : Finset _) : Set _) := by
      intro B ⟨hlen, hpos, hct, hcf, hhead, hlast⟩
      simp only [Finset.mem_coe, Finset.mem_product, mem_posComp hrn, mem_weakComp, encode]
      refine ⟨⟨by simp [hlen], ?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [← hct]
        clear hlen hpos hct hcf hhead hlast
        induction B with
        | nil => simp
        | cons b bs ih => simp [List.count_append, ih]
      · intro x hx
        rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        exact hpos b hb
      · -- length of cs = s
        have hlen_int : ((B.map (fun b => (splitTrue b).tail.dropLast)).flatten).length = n - r := by
          have h1 : ∀ L : List (List ℕ), L.flatten.length = (L.map List.length).sum := by
            intro L; induction L with | nil => rfl | cons x xs ih => simp [ih]
          rw [h1, List.map_map]
          have h2 : (B.map (fun b => ((splitTrue b).tail.dropLast).length)).sum + B.length =
              (B.map (fun b => b.count true)).sum := by
            clear hlen hct hcf hhead hlast
            induction B with
            | nil => simp
            | cons b bs ih =>
              have hb := hpos b (by simp)
              have hbs := ih (fun x hx => hpos x (by simp [hx]))
              have hsp := splitTrue_length b
              have hdl : ((splitTrue b).tail.dropLast).length = b.count true - 1 := by
                rw [List.length_dropLast, List.length_tail, hsp]; omega
              simp only [List.map_cons, List.sum_cons, List.length_cons, hdl]
              omega
          have hsum_t : (B.map (fun b => b.count true)).sum = n := by
            rw [← hct]
            clear hlen hpos hct hcf hhead hlast h2
            induction B with
            | nil => simp
            | cons b bs ih => simp [List.count_append, ih]
          simp only [Function.comp_def]
          omega
        simp only [List.length_append, hlen_int]
        cases lead <;> cases trail <;> simp [s] <;> omega
      · -- sum of cs = n
        have hBne : B ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
        have hsum_all : (B.map (fun b => (splitTrue b).sum)).sum = n := by
          rw [← hcf]
          have h1 : ∀ L : List (List Bool), L.flatten.count false = (L.map (fun b => b.count false)).sum := by
            intro L; induction L with | nil => simp | cons x xs ih => simp [List.count_append, ih]
          rw [h1]
          congr 1
          refine List.map_congr_left fun b _ => splitTrue_sum b
        have hsum_split : (B.map (fun b => (splitTrue b).sum)).sum =
            (B.map (fun b => (splitTrue b).headD 0)).sum +
            ((B.map (fun b => (splitTrue b).tail.dropLast)).flatten).sum +
            (B.map (fun b => (splitTrue b).getLast?.getD 0)).sum := by
          clear hlen hct hcf hhead hlast hBne hsum_all
          induction B with
          | nil => simp
          | cons b bs ih =>
            have hb := hpos b (by simp)
            have hbs := ih (fun x hx => hpos x (by simp [hx]))
            have hdec := hsplit_decomp b hb
            have hsum_b : (splitTrue b).sum =
                (splitTrue b).headD 0 + (splitTrue b).tail.dropLast.sum + (splitTrue b).getLast?.getD 0 := by
              conv_lhs => rw [hdec]
              simp [List.sum_append]
              omega
            simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.sum_append, hsum_b]
            omega
        have hsum_heads : (B.map (fun b => (splitTrue b).headD 0)).sum =
            if lead then (match B.head? with | some b => (splitTrue b).headD 0 | none => 0) else 0 := by
          cases hB : B with
          | nil => exact absurd hB hBne
          | cons b₀ bs =>
            simp only [List.head?_cons, List.map_cons, List.sum_cons]
            have hrest : (bs.map (fun b => (splitTrue b).headD 0)).sum = 0 := by
              apply List.sum_eq_zero
              intro x hx
              rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
              have hi : j + 1 < B.length := by rw [hB]; simp; omega
              have hget : B[j + 1] = bs[j] := by simp [hB]
              have h1 : B[j + 1].head? = some true := hhead ⟨j + 1, hi⟩ (Or.inl (by dsimp; omega))
              rw [hget] at h1
              have h2 := (head?_eq_some_true_iff bs[j] (hpos bs[j] (by rw [hB]; exact List.mem_cons_of_mem _ hb))).mp h1
              cases hsp : splitTrue bs[j] with
              | nil => simp [hsp] at h2
              | cons c cs => rw [hsp] at h2; simp at h2; exact h2
            rw [hrest, add_zero]
            cases lead with
            | true => simp
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hi0 : 0 < B.length := by rw [hB]; simp
              have h1 : B[0].head? = some true := hhead ⟨0, hi0⟩ (Or.inr rfl)
              have hget : B[0] = b₀ := by simp [hB]
              rw [hget] at h1
              have h2 := (head?_eq_some_true_iff b₀ (hpos b₀ (by rw [hB]; simp))).mp h1
              cases hsp : splitTrue b₀ with
              | nil => simp [hsp] at h2
              | cons c cs => rw [hsp] at h2; simp at h2; exact h2
        have hsum_lasts : (B.map (fun b => (splitTrue b).getLast?.getD 0)).sum =
            if trail then (match B.getLast? with | some b => (splitTrue b).getLast?.getD 0 | none => 0) else 0 := by
          have hdrop := List.dropLast_append_getLast hBne
          have hgl : B.getLast? = some (B.getLast hBne) := List.getLast?_eq_some_getLast hBne
          rw [hgl]
          conv_lhs => rw [← hdrop]
          rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          have hinit : (B.dropLast.map (fun b => (splitTrue b).getLast?.getD 0)).sum = 0 := by
            apply List.sum_eq_zero
            intro x hx
            rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
            have hj' : j + 1 < B.length := by simp at hj; omega
            have hjlen : j < B.length := by omega
            have hget : B[j] = B.dropLast[j] := (List.getElem_dropLast (by omega)).symm
            have h1 : B[j].getLast? = some true := hlast ⟨j, hjlen⟩ (Or.inl hj')
            rw [hget] at h1
            have h2 := (getLast?_eq_some_true_iff B.dropLast[j]
              (hpos _ (List.dropLast_subset B hb))).mp h1
            rw [h2]
            rfl
          rw [hinit, zero_add]
          cases trail with
          | true => simp
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hlt : B.length - 1 < B.length := by omega
            have h1 : B[B.length - 1].getLast? = some true := hlast ⟨B.length - 1, hlt⟩ (Or.inr rfl)
            have hget : B[B.length - 1] = B.getLast hBne := (List.getLast_eq_getElem hBne).symm
            rw [hget] at h1
            have h2 := (getLast?_eq_some_true_iff (B.getLast hBne)
              (hpos _ (List.getLast_mem hBne))).mp h1
            simp [h2]
        rw [hsum_heads, hsum_lasts] at hsum_split
        simp only [List.sum_append]
        cases lead <;> cases trail <;> simp at hsum_split ⊢ <;> omega
    have hdec_enc : ∀ B ∈ HalfBlock lead trail n r, decode (encode B) = B := by
      intro B ⟨hlen, hpos, hct, hcf, hhead, hlast⟩
      have hBne : B ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
      have hchunks : splitBy ((B.map (fun b => b.count true)).map (· - 1))
          (B.map (fun b => (splitTrue b).tail.dropLast)).flatten =
          B.map (fun b => (splitTrue b).tail.dropLast) := by
        have hlen_eq : (B.map (fun b => b.count true)).map (· - 1) =
            (B.map (fun b => (splitTrue b).tail.dropLast)).map List.length := by
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun b hb => ?_
          simp only [Function.comp_def, List.length_dropLast, List.length_tail, splitTrue_length]
          omega
        rw [hlen_eq, splitBy_eq_of_flatten]
      have hdec_step : decode (encode B) = (List.finRange B.length).map fun i =>
          let hd := if i.val = 0 ∧ lead then (match B.head? with | some b => (splitTrue b).headD 0 | none => 0) else 0
          let tl := if i.val + 1 = B.length ∧ trail then (match B.getLast? with | some b => (splitTrue b).getLast?.getD 0 | none => 0) else 0
          let mid := (B.map (fun b => (splitTrue b).tail.dropLast)).getD i.val []
          joinTrue (hd :: (mid ++ [tl])) := by
        apply List.ext_getElem (by simp [decode, encode])
        intro i h1 h2
        cases lead <;> cases trail <;>
          simp only [decode, encode, List.getElem_map, List.getElem_finRange, Fin.val_cast,
            List.length_map, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.cons_append,
            List.headD_cons, List.tail_cons, hchunks]
        all_goals simp only [and_false, and_true, ↓reduceIte]
      rw [hdec_step]
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
      have hmid : (B.map (fun b => (splitTrue b).tail.dropLast)).getD i [] = (splitTrue B[i]).tail.dropLast := by
        have hi' : i < (B.map (fun b => (splitTrue b).tail.dropLast)).length := by simpa using h2
        rw [List.getD_eq_getElem _ _ hi', List.getElem_map]
      have hhd : (if i = 0 ∧ lead = true then
          (match B.head? with | some b => (splitTrue b).headD 0 | none => 0) else 0) =
          (splitTrue B[i]).headD 0 := by
        by_cases hcond : i = 0 ∧ lead = true
        · rw [if_pos hcond]
          rcases hcond with ⟨rfl, _⟩
          have hhdB : B.head? = some B[0] := List.head?_eq_some_head hBne ▸ by simp [List.head_eq_getElem]
          rw [hhdB]
        · rw [if_neg hcond]
          have hor : 0 < i ∨ lead = false := by
            cases hld : lead
            · exact Or.inr rfl
            · left; by_contra h0; exact hcond ⟨by omega, hld⟩
          have h1' := (head?_eq_some_true_iff B[i] (hpos B[i] (List.getElem_mem h2))).mp (hhead ⟨i, h2⟩ hor)
          cases hsp : splitTrue B[i] with
          | nil => simp [hsp] at h1'
          | cons c cs => rw [hsp] at h1'; simp at h1'; exact h1'.symm
      have htl : (if i + 1 = B.length ∧ trail = true then
          (match B.getLast? with | some b => (splitTrue b).getLast?.getD 0 | none => 0) else 0) =
          (splitTrue B[i]).getLast?.getD 0 := by
        by_cases hcond : i + 1 = B.length ∧ trail = true
        · rw [if_pos hcond]
          have hglB : B.getLast? = some B[i] := by
            rw [List.getLast?_eq_getElem?]
            have hsub : B.length - 1 = i := by omega
            rw [hsub, List.getElem?_eq_getElem h2]
          rw [hglB]
        · rw [if_neg hcond]
          have hor : i + 1 < B.length ∨ trail = false := by
            cases htr : trail
            · exact Or.inr rfl
            · left; by_contra h0; exact hcond ⟨by omega, htr⟩
          have h1' := (getLast?_eq_some_true_iff B[i] (hpos B[i] (List.getElem_mem h2))).mp (hlast ⟨i, h2⟩ hor)
          simp [h1']
      rw [hmid, hhd, htl, ← hsplit_decomp B[i] (hpos B[i] (List.getElem_mem h2)), joinTrue_splitTrue]
    have henc_dec : ∀ p ∈ ((posComp n r ×ˢ weakComp n s : Finset _) : Set _),
        decode p ∈ HalfBlock lead trail n r ∧ encode (decode p) = p := by
      rintro ⟨as, cs⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product, mem_posComp hrn, mem_weakComp] at hp
      rcases hp with ⟨⟨has_len, has_sum, has_pos⟩, ⟨hcs_len, hcs_sum⟩⟩
      let dLead := if lead then cs.headD 0 else 0
      let cs1 := if lead then cs.tail else cs
      let dTrail := if trail then cs1.headD 0 else 0
      let internals := if trail then cs1.tail else cs1
      let chunks := splitBy (as.map (· - 1)) internals
      have hcs_decomp : cs = (if lead then [dLead] else []) ++ (if trail then [dTrail] else []) ++ internals := by
        cases lead <;> cases trail <;> simp only [dLead, cs1, dTrail, internals, ↓reduceIte,
          Bool.false_eq_true, List.nil_append, List.cons_append]
        · cases cs with
          | nil => simp [s] at hcs_len
          | cons c cs' => rfl
        · cases cs with
          | nil => simp [s] at hcs_len
          | cons c cs' => rfl
        · cases cs with
          | nil => simp [s] at hcs_len
          | cons c1 cs' =>
            cases cs' with
            | nil => simp [s] at hcs_len
            | cons c2 cs'' => rfl
      have hint_len : internals.length = n - r := by
        have := congrArg List.length hcs_decomp
        simp only [List.length_append] at this
        cases lead <;> cases trail <;> simp [s] at this hcs_len <;> omega
      have hks_sum : (as.map (· - 1)).sum = internals.length := by
        have hmap : (as.map (· - 1)).sum + as.length = as.sum := by
          clear has_len has_sum hcs_len hcs_sum hcs_decomp hint_len
          induction as with
          | nil => simp
          | cons a as' ih =>
            have ha := has_pos a (by simp)
            have has' := ih (fun x hx => has_pos x (by simp [hx]))
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            omega
        omega
      have hchunks_len : chunks.length = r := by
        simp [chunks, splitBy_length, has_len]
      have hchunks_flat : chunks.flatten = internals := splitBy_flatten _ _ hks_sum
      let B := decode (as, cs)
      have hB_len : B.length = r := by simp [B, decode, has_len]
      have hB_get : ∀ (i : ℕ) (hi : i < r),
          splitTrue (B[i]'(by rw [hB_len]; exact hi)) =
            (if i = 0 ∧ lead then dLead else 0) ::
              (chunks[i]'(by rw [hchunks_len]; exact hi) ++ [if i + 1 = r ∧ trail then dTrail else 0]) := by
        intro i hi
        have hia : i < as.length := by omega
        have hget : B[i]'(by rw [hB_len]; exact hi) =
            joinTrue ((if i = 0 ∧ lead then dLead else 0) ::
              (chunks.getD i [] ++ [if i + 1 = as.length ∧ trail then dTrail else 0])) := by
          simp [B, decode, dLead, cs1, dTrail, internals, chunks, has_len]
        rw [hget, splitTrue_joinTrue _ (by simp)]
        have hcd : chunks.getD i [] = chunks[i]'(by rw [hchunks_len]; exact hi) :=
          List.getD_eq_getElem _ _ (by rw [hchunks_len]; exact hi)
        rw [hcd, has_len]
      have hB_ct : ∀ (i : ℕ) (hi : i < r), (B[i]'(by rw [hB_len]; exact hi)).count true = as[i]'(by omega) := by
        intro i hi
        have hsp := splitTrue_length (B[i]'(by rw [hB_len]; exact hi))
        rw [hB_get i hi] at hsp
        simp only [List.length_cons, List.length_append, List.length_nil] at hsp
        have hct1 : (B[i]'(by rw [hB_len]; exact hi)).count true =
            (chunks[i]'(by rw [hchunks_len]; exact hi)).length + 1 := by omega
        have hcl : (chunks[i]'(by rw [hchunks_len]; exact hi)).length = as[i]'(by omega) - 1 := by
          have := splitBy_get_length (as.map (· - 1)) internals hks_sum i (by simp; omega)
          rw [List.getElem_map] at this
          exact this
        have ha1 : 1 ≤ as[i]'(by omega) := has_pos _ (List.getElem_mem (by omega))
        rw [hct1, hcl]
        omega
      have hB_as : B.map (fun b => b.count true) = as := by
        apply List.ext_getElem (by simp [hB_len, has_len])
        intro i h1 h2
        rw [List.getElem_map]
        exact hB_ct i (by omega)
      have hB_int : B.map (fun b => (splitTrue b).tail.dropLast) = chunks := by
        apply List.ext_getElem (by simp [hB_len, hchunks_len])
        intro i h1 h2
        rw [List.getElem_map, hB_get i (by omega)]
        simp
      have hB_mem : B ∈ HalfBlock lead trail n r := by
        refine ⟨hB_len, ?_, ?_, ?_, ?_, ?_⟩
        · intro b hb
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
          rw [hB_ct i (by omega)]
          exact has_pos _ (List.getElem_mem (by omega))
        · have h1 : ∀ L : List (List Bool), L.flatten.count true = (L.map (fun b => b.count true)).sum := by
            intro L; induction L with | nil => simp | cons x xs ih => simp [List.count_append, ih]
          rw [h1, hB_as, has_sum]
        · have h1 : ∀ L : List (List Bool), L.flatten.count false = (L.map (fun b => (splitTrue b).sum)).sum := by
            intro L; induction L with | nil => simp | cons x xs ih => simp [List.count_append, splitTrue_sum, ih]
          rw [h1]
          have hsum_B : (B.map (fun b => (splitTrue b).sum)).sum =
              (if lead then dLead else 0) + internals.sum + (if trail then dTrail else 0) := by
            have hparts : (B.map (fun b => (splitTrue b).sum)).sum =
                (∑ i : Fin r, (if i.val = 0 ∧ lead then dLead else 0)) +
                (∑ i : Fin r, (chunks[i.val]'(by rw [hchunks_len]; exact i.isLt)).sum) +
                (∑ i : Fin r, (if i.val + 1 = r ∧ trail then dTrail else 0)) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              have hmap_fin : B.map (fun b => (splitTrue b).sum) =
                  List.ofFn fun i : Fin r =>
                    (if i.val = 0 ∧ lead then dLead else 0) +
                    (chunks[i.val]'(by rw [hchunks_len]; exact i.isLt)).sum +
                    (if i.val + 1 = r ∧ trail then dTrail else 0) := by
                apply List.ext_getElem (by simp [hB_len])
                intro i h1' h2'
                have hi : i < r := by simp [hB_len] at h1'; exact h1'
                simp only [List.getElem_map, List.getElem_ofFn]
                rw [hB_get i hi]
                simp only [List.sum_cons, List.sum_append, List.sum_nil]
                ring
              rw [hmap_fin, List.sum_ofFn]
            rw [hparts]
            have hs1' : (∑ i : Fin r, (if i.val = 0 ∧ lead then dLead else 0)) = if lead then dLead else 0 := by
              rw [Finset.sum_eq_single ⟨0, by omega⟩]
              · simp
              · intro i _ hne
                have : i.val ≠ 0 := fun h => hne (Fin.ext h)
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hs2' : (∑ i : Fin r, (chunks[i.val]'(by rw [hchunks_len]; exact i.isLt)).sum) = internals.sum := by
              rw [← hchunks_flat]
              have hfl : ∀ L : List (List ℕ), L.flatten.sum = (L.map List.sum).sum := by
                intro L; induction L with | nil => simp | cons c cs' ih => simp [ih]
              rw [hfl chunks]
              have hof : chunks.map List.sum = List.ofFn fun i : Fin r =>
                  (chunks[i.val]'(by rw [hchunks_len]; exact i.isLt)).sum := by
                apply List.ext_getElem (by simp [hchunks_len])
                intro i _ _; simp
              rw [hof, List.sum_ofFn]
            have hs3' : (∑ i : Fin r, (if i.val + 1 = r ∧ trail then dTrail else 0)) = if trail then dTrail else 0 := by
              rw [Finset.sum_eq_single ⟨r - 1, by omega⟩]
              · have : r - 1 + 1 = r := by omega
                simp [this]
              · intro i _ hne
                have : i.val + 1 ≠ r := fun h => hne (Fin.ext (by dsimp; omega))
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hs1', hs2', hs3']
          rw [hsum_B]
          have hcs_s := congrArg List.sum hcs_decomp
          rw [hcs_sum] at hcs_s
          simp only [List.sum_append] at hcs_s
          cases lead <;> cases trail <;> simp at hcs_s ⊢ <;> omega
        · intro i hor
          have hi : i.val < r := hB_len ▸ i.isLt
          have hct1 : 1 ≤ (B[i.val]'i.isLt).count true := by
            rw [hB_ct i.val hi]
            exact has_pos _ (List.getElem_mem (by omega))
          change (B[i.val]'i.isLt).head? = some true
          rw [head?_eq_some_true_iff _ hct1, hB_get i.val hi]
          have hcond : ¬ (i.val = 0 ∧ lead = true) := by
            rcases hor with h0 | hl
            · intro h; omega
            · intro h; rw [hl] at h; exact Bool.false_ne_true h.2
          simp [hcond]
        · intro i hor
          have hi : i.val < r := hB_len ▸ i.isLt
          have hct1 : 1 ≤ (B[i.val]'i.isLt).count true := by
            rw [hB_ct i.val hi]
            exact has_pos _ (List.getElem_mem (by omega))
          change (B[i.val]'i.isLt).getLast? = some true
          rw [getLast?_eq_some_true_iff _ hct1, hB_get i.val hi]
          have hcond : ¬ (i.val + 1 = r ∧ trail = true) := by
            rcases hor with h0 | ht
            · intro h; omega
            · intro h; rw [ht] at h; exact Bool.false_ne_true h.2
          rw [if_neg hcond, ← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
          rfl
      refine ⟨hB_mem, ?_⟩
      apply Prod.ext
      · exact hB_as
      · change (if lead then [match B.head? with | some b => (splitTrue b).headD 0 | none => 0] else []) ++
          (if trail then [match B.getLast? with | some b => (splitTrue b).getLast?.getD 0 | none => 0] else []) ++
          (B.map (fun b => (splitTrue b).tail.dropLast)).flatten = cs
        rw [hB_int, hchunks_flat]
        have hhd_eq : (if lead then [match B.head? with | some b => (splitTrue b).headD 0 | none => 0] else []) =
            (if lead then [dLead] else []) := by
          cases lead with
          | false => rfl
          | true =>
            have hB0 : B.head? = some (B[0]'(by omega)) := by
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
            rw [hB0, if_pos rfl, if_pos rfl]
            dsimp only
            rw [hB_get 0 (by omega)]
            simp
        have htl_eq : (if trail then [match B.getLast? with | some b => (splitTrue b).getLast?.getD 0 | none => 0] else []) =
            (if trail then [dTrail] else []) := by
          cases trail with
          | false => rfl
          | true =>
            have hBl : B.getLast? = some (B[r - 1]'(by omega)) := by
              rw [List.getLast?_eq_getElem?]
              have hsub : B.length - 1 = r - 1 := by omega
              rw [hsub, List.getElem?_eq_getElem (by omega)]
            rw [hBl, if_pos rfl, if_pos rfl]
            dsimp only
            rw [hB_get (r - 1) (by omega)]
            have hr1 : r - 1 + 1 = r := by omega
            have hgl_app : ((if r - 1 = 0 ∧ lead = true then dLead else 0) ::
                (chunks[r - 1]'(by rw [hchunks_len]; omega) ++ [if r - 1 + 1 = r ∧ true = true then dTrail else 0])).getLast? =
                some dTrail := by
              have hne : chunks[r - 1]'(by rw [hchunks_len]; omega) ++ [dTrail] ≠ [] := by simp
              simp only [hr1, and_self, ↓reduceIte]
              have : ∀ (x : ℕ) (xs : List ℕ), xs ≠ [] → (x :: xs).getLast? = xs.getLast? := by
                intro x xs hxs; cases xs with | nil => exact absurd rfl hxs | cons _ _ => rfl
              rw [this _ _ hne, List.getLast?_append_of_ne_nil _ (by simp)]
              rfl
            rw [hgl_app]
            rfl
        rw [hhd_eq, htl_eq, ← hcs_decomp]
    exact Set.ncard_congr (fun B _ => encode B) hbij_mem
      (fun B₁ B₂ hB₁ hB₂ heq => by rw [← hdec_enc B₁ hB₁, ← hdec_enc B₂ hB₂, heq])
      (fun p hp => ⟨decode p, (henc_dec p hp).1, (henc_dec p hp).2⟩)

-- Part 4: Splitting a valid Fin 4 list into alternating low ({0,1}) and high ({2,3}) runs

private def isLow (x : Fin 4) : Bool := decide (x.val < 2)

private def splitRuns : List (Fin 4) → List (List (Fin 4))
  | [] => []
  | [x] => [[x]]
  | x :: y :: rest =>
      match splitRuns (y :: rest) with
      | [] => [[x]]
      | r :: rs => if isLow x = isLow y then (x :: r) :: rs else [x] :: r :: rs

private lemma splitRuns_flatten (l : List (Fin 4)) : (splitRuns l).flatten = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y rest =>
      simp only [splitRuns]
      cases h : splitRuns (y :: rest) with
      | nil =>
        rw [h] at ih
        simp at ih
      | cons r rs =>
        rw [h] at ih
        split_ifs <;> simpa using ih

private lemma splitRuns_ne_nil_mem (l : List (Fin 4)) : ∀ r ∈ splitRuns l, r ≠ [] := by
  induction l with
  | nil => simp [splitRuns]
  | cons x xs ih =>
    cases xs with
    | nil => simp [splitRuns]
    | cons y rest =>
      simp only [splitRuns]
      cases h : splitRuns (y :: rest) with
      | nil => simp
      | cons r rs =>
        split_ifs
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · simp
          · exact ih u (by rw [h]; exact List.mem_cons_of_mem _ hu')
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · simp
          · exact ih u (by rw [h]; exact hu')

private lemma splitRuns_head_low (x : Fin 4) (xs : List (Fin 4)) :
    ∃ r rs, splitRuns (x :: xs) = r :: rs ∧ r.head? = some x ∧ ∀ y ∈ r, isLow y = isLow x := by
  induction xs generalizing x with
  | nil => exact ⟨[x], [], rfl, rfl, by simp⟩
  | cons y rest ih =>
    obtain ⟨r, rs, hsp, hhd, hall⟩ := ih y
    simp only [splitRuns, hsp]
    by_cases hxy : isLow x = isLow y
    · rw [if_pos hxy]
      refine ⟨x :: r, rs, rfl, rfl, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · rfl
      · rw [hall z hz', hxy]
    · rw [if_neg hxy]
      exact ⟨[x], r :: rs, rfl, rfl, by simp⟩

private lemma splitRuns_alt (l : List (Fin 4)) :
    ∀ i : ℕ, (hi : i + 1 < (splitRuns l).length) →
      ∀ x ∈ (splitRuns l)[i], ∀ y ∈ (splitRuns l)[i + 1], isLow x ≠ isLow y := by
  induction l with
  | nil => simp [splitRuns]
  | cons x xs ih =>
    cases xs with
    | nil => simp [splitRuns]
    | cons y rest =>
      obtain ⟨r, rs, hsp, hhd, hall⟩ := splitRuns_head_low y rest
      have ih' : ∀ i : ℕ, (hi : i + 1 < (r :: rs).length) →
          ∀ u ∈ (r :: rs)[i], ∀ v ∈ (r :: rs)[i + 1], isLow u ≠ isLow v := by
        simpa [hsp] using ih
      by_cases hxy : isLow x = isLow y
      · have hsp2 : splitRuns (x :: y :: rest) = (x :: r) :: rs := by
          simp [splitRuns, hsp, hxy]
        intro i hi u hu v hv
        have hi' : i + 1 < ((x :: r) :: rs).length := by simpa [hsp2] using hi
        have hu' : u ∈ ((x :: r) :: rs)[i]'(by omega) := by simpa [hsp2] using hu
        have hv' : v ∈ ((x :: r) :: rs)[i + 1]'hi' := by simpa [hsp2] using hv
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hu' hv'
          have hy_mem : y ∈ r := List.mem_of_head? hhd
          have h1 := ih' 0 hi' y hy_mem v hv'
          rcases List.mem_cons.mp hu' with rfl | hu''
          · rw [hxy]; exact h1
          · rw [hall u hu'']; exact h1
        | succ i =>
          exact ih' (i + 1) hi' u hu' v hv'
      · have hsp2 : splitRuns (x :: y :: rest) = [x] :: r :: rs := by
          simp [splitRuns, hsp, hxy]
        intro i hi u hu v hv
        have hi' : i + 1 < ([x] :: r :: rs).length := by simpa [hsp2] using hi
        have hu' : u ∈ ([x] :: r :: rs)[i]'(by omega) := by simpa [hsp2] using hu
        have hv' : v ∈ ([x] :: r :: rs)[i + 1]'hi' := by simpa [hsp2] using hv
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.mem_singleton] at hu' hv'
          subst hu'
          rw [hall v hv']
          exact hxy
        | succ i =>
          exact ih' i (by simpa using hi') u hu' v hv'

private lemma splitRuns_of_alt (R : List (List (Fin 4)))
    (hne : ∀ r ∈ R, r ≠ [])
    (hconst : ∀ r ∈ R, ∀ x ∈ r, ∀ y ∈ r, isLow x = isLow y)
    (halt : ∀ i : ℕ, (hi : i + 1 < R.length) →
      ∀ x ∈ R[i], ∀ y ∈ R[i + 1], isLow x ≠ isLow y) :
    splitRuns R.flatten = R := by
  induction R with
  | nil => rfl
  | cons r rs ih =>
    cases hr : r with
    | nil => exact absurd hr (hne r (by simp))
    | cons a as =>
      have hrest : splitRuns rs.flatten = rs := by
        apply ih
        · intro u hu; exact hne u (by simp [hu])
        · intro u hu; exact hconst u (by simp [hu])
        · intro i hi; exact halt (i + 1) (by simp; omega)
      -- Inner induction on as
      have hpre : ∀ (u : List (Fin 4)) (a : Fin 4),
          (∀ z ∈ u, isLow z = isLow a) →
          (∀ s ∈ rs.head?, ∀ y ∈ s, isLow a ≠ isLow y) →
          splitRuns ((a :: u) ++ rs.flatten) = (a :: u) :: rs := by
        intro u
        induction u with
        | nil =>
          intro a _ hdiff
          simp only [List.singleton_append]
          cases hrs : rs with
          | nil => rfl
          | cons s ss =>
            cases hs : s with
            | nil => exact absurd hs (hne s (by rw [hrs]; simp))
            | cons b bs =>
              have hflat : (b :: bs) ++ ss.flatten = b :: (bs ++ ss.flatten) := rfl
              simp only [List.flatten_cons, hs, hflat, splitRuns]
              have hrest' : splitRuns (b :: (bs ++ ss.flatten)) = (b :: bs) :: ss := by
                simpa [hrs, hs] using hrest
              rw [hrest']
              dsimp only
              have hne_ab : isLow a ≠ isLow b := hdiff (b :: bs) (by simp [hrs, hs]) b (by simp)
              rw [if_neg hne_ab]
        | cons a2 u' ihu =>
          intro a hsame hdiff
          have ha2 : isLow a2 = isLow a := hsame a2 (by simp)
          have hstep := ihu a2 (fun z hz => by rw [hsame z (by simp [hz]), ha2])
            (fun s hs y hy => by rw [ha2]; exact hdiff s hs y hy)
          rw [List.cons_append] at hstep
          simp only [List.cons_append, splitRuns]
          rw [hstep]
          dsimp only
          rw [if_pos ha2.symm]
      rw [List.flatten_cons]
      apply hpre as a
      · intro z hz
        exact hconst (a :: as) (by simp [← hr]) z (by simp [hz]) a (by simp)
      · intro s hs y hy
        cases hrs : rs with
        | nil => simp [hrs] at hs
        | cons s' ss =>
          rw [hrs] at hs; simp at hs; subst hs
          exact halt 0 (by simp [hrs]) a (by simp [hr]) y (by simp [hrs, hy])

private def interleave : List (List (Fin 4)) → List (List (Fin 4)) → List (List (Fin 4))
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => x :: y :: interleave xs ys

private lemma interleave_length (xs ys : List (List (Fin 4))) :
    (interleave xs ys).length = xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [interleave]
  | cons x xs ih =>
    cases ys with
    | nil => simp [interleave]
    | cons y ys =>
      simp only [interleave, List.length_cons, ih ys]
      omega

private lemma interleave_even (xs ys : List (List (Fin 4))) (h : xs.length = ys.length ∨ xs.length = ys.length + 1) :
    ∀ i : ℕ, (hi : i < xs.length) →
      (interleave xs ys)[2 * i]'(by rw [interleave_length]; omega) = xs[i] := by
  induction xs generalizing ys with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    cases ys with
    | nil =>
      have hi0 : i = 0 := by
        simp only [List.length_cons, List.length_nil] at h hi
        omega
      subst hi0; rfl
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i =>
        have h' : xs.length = ys.length ∨ xs.length = ys.length + 1 := by simp at h; omega
        have := ih ys h' i (by simpa using hi)
        simpa [interleave, Nat.mul_succ] using this

private lemma interleave_odd (xs ys : List (List (Fin 4))) (h : xs.length = ys.length ∨ xs.length = ys.length + 1) :
    ∀ i : ℕ, (hi : i < ys.length) →
      (interleave xs ys)[2 * i + 1]'(by rw [interleave_length]; omega) = ys[i] := by
  induction xs generalizing ys with
  | nil => intro i hi; simp at h hi; omega
  | cons x xs ih =>
    intro i hi
    cases ys with
    | nil => simp at hi
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i =>
        have h' : xs.length = ys.length ∨ xs.length = ys.length + 1 := by
          simp only [List.length_cons] at h; omega
        have hi' : i < ys.length := by simp only [List.length_cons] at hi; omega
        have := ih ys h' i hi'
        simpa [interleave, Nat.mul_succ] using this

private def evens {α : Type*} : List α → List α
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: evens xs

private def odds {α : Type*} : List α → List α
  | [] => []
  | [_] => []
  | _ :: y :: xs => y :: odds xs

private lemma interleave_evens_odds (R : List (List (Fin 4))) :
    interleave (evens R) (odds R) = R := by
  match R with
  | [] => rfl
  | [x] => rfl
  | x :: y :: rest =>
    simp only [evens, odds, interleave]
    rw [interleave_evens_odds rest]

private lemma evens_interleave (xs ys : List (List (Fin 4)))
    (h : xs.length = ys.length ∨ xs.length = ys.length + 1) :
    evens (interleave xs ys) = xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases xs with
      | nil => rfl
      | cons _ _ => simp at h
    | cons y ys =>
      simp only [interleave, evens]
      rw [ih ys (by simp at h; omega)]

private lemma odds_interleave (xs ys : List (List (Fin 4)))
    (h : xs.length = ys.length ∨ xs.length = ys.length + 1) :
    odds (interleave xs ys) = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases xs with
      | nil => rfl
      | cons _ _ => simp at h
    | cons y ys =>
      simp only [interleave, odds]
      rw [ih ys (by simp at h; omega)]

private lemma evens_odds_length (R : List (List (Fin 4))) :
    (evens R).length = (odds R).length ∨ (evens R).length = (odds R).length + 1 := by
  match R with
  | [] => left; rfl
  | [_] => right; rfl
  | _ :: _ :: rest =>
    simp only [evens, odds, List.length_cons]
    rcases evens_odds_length rest with h | h <;> omega

private lemma adjOk_append_iff : ∀ (l₁ l₂ : List (Fin 4)),
    OMA.S_oeis_a177316.adjOk (l₁ ++ l₂) ↔
      OMA.S_oeis_a177316.adjOk l₁ ∧ OMA.S_oeis_a177316.adjOk l₂ ∧
      ∀ a b, l₁.getLast? = some a → l₂.head? = some b → Nat.dist a.val b.val ≤ 1 := by
  intro l₁
  induction l₁ with
  | nil => intro l₂; simp [OMA.S_oeis_a177316.adjOk]
  | cons x xs ih =>
    intro l₂
    cases xs with
    | nil =>
      cases l₂ with
      | nil => simp [OMA.S_oeis_a177316.adjOk]
      | cons y ys =>
        simp only [List.singleton_append, OMA.S_oeis_a177316.adjOk, true_and,
          List.getLast?_singleton, List.head?_cons, Option.some.injEq]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, fun a b ha hb => by subst ha; subst hb; exact h1⟩,
          fun ⟨h2, hbd⟩ => ⟨hbd x y rfl rfl, h2⟩⟩
    | cons y ys =>
      have hcons : (x :: y :: ys) ++ l₂ = x :: ((y :: ys) ++ l₂) := rfl
      have hcons2 : (y :: ys) ++ l₂ = y :: (ys ++ l₂) := rfl
      rw [hcons, hcons2]
      simp only [OMA.S_oeis_a177316.adjOk]
      rw [← hcons2, ih l₂]
      have hlast : (x :: y :: ys).getLast? = (y :: ys).getLast? := rfl
      rw [hlast]
      tauto

private lemma adjOk_of_const_low (l : List (Fin 4)) (h : ∀ x ∈ l, isLow x = true) :
    OMA.S_oeis_a177316.adjOk l := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      refine ⟨?_, ih (fun z hz => h z (by simp [hz]))⟩
      have hx : x.val < 2 := of_decide_eq_true (h x (by simp))
      have hy : y.val < 2 := of_decide_eq_true (h y (by simp))
      rw [Nat.dist]; omega

private lemma adjOk_of_const_high (l : List (Fin 4)) (h : ∀ x ∈ l, isLow x = false) :
    OMA.S_oeis_a177316.adjOk l := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      refine ⟨?_, ih (fun z hz => h z (by simp [hz]))⟩
      have hx : ¬ x.val < 2 := of_decide_eq_false (h x (by simp))
      have hy : ¬ y.val < 2 := of_decide_eq_false (h y (by simp))
      have hx4 : x.val < 4 := x.isLt
      have hy4 : y.val < 4 := y.isLt
      rw [Nat.dist]; omega

private def lowToFin4 (b : Bool) : Fin 4 := if b then 1 else 0
private def highToFin4 (b : Bool) : Fin 4 := if b then 2 else 3
private def fin4ToLow (x : Fin 4) : Bool := decide (x = 1)
private def fin4ToHigh (x : Fin 4) : Bool := decide (x = 2)

private lemma adjOk_flatten_alt (R : List (List (Fin 4)))
    (hne : ∀ r ∈ R, r ≠ [])
    (hlow_or_high : ∀ r ∈ R, (∀ x ∈ r, isLow x = true) ∨ (∀ x ∈ r, isLow x = false))
    (halt : ∀ i : ℕ, (hi : i + 1 < R.length) →
      ∀ x ∈ R[i], ∀ y ∈ R[i + 1], isLow x ≠ isLow y) :
    OMA.S_oeis_a177316.adjOk R.flatten ↔
      ∀ i : ℕ, (hi : i + 1 < R.length) →
        ((∀ x ∈ R[i], isLow x = true) → R[i].getLast? = some 1 ∧ R[i + 1].head? = some 2) ∧
        ((∀ x ∈ R[i], isLow x = false) → R[i].getLast? = some 2 ∧ R[i + 1].head? = some 1) := by
  induction R with
  | nil => simp [OMA.S_oeis_a177316.adjOk]
  | cons r rs ih =>
    have hrok : OMA.S_oeis_a177316.adjOk r := by
      rcases hlow_or_high r (by simp) with h | h
      · exact adjOk_of_const_low r h
      · exact adjOk_of_const_high r h
    rw [List.flatten_cons, adjOk_append_iff]
    have hih := ih (fun u hu => hne u (by simp [hu]))
      (fun u hu => hlow_or_high u (by simp [hu]))
      (fun i hi => halt (i + 1) (by simp; omega))
    rw [hih]
    cases rs with
    | nil =>
      simp [hrok, OMA.S_oeis_a177316.adjOk]
    | cons s ss =>
      have hsne : s ≠ [] := hne s (by simp)
      have hrne : r ≠ [] := hne r (by simp)
      have hflat_hd : (s :: ss).flatten.head? = s.head? := by
        cases hs : s with
        | nil => exact absurd hs hsne
        | cons b bs => rfl
      rw [hflat_hd]
      obtain ⟨a, ha⟩ : ∃ a, r.getLast? = some a := Option.ne_none_iff_exists'.mp (by simp [hrne])
      obtain ⟨b, hb⟩ : ∃ b, s.head? = some b := Option.ne_none_iff_exists'.mp (by simp [hsne])
      have hamem : a ∈ r := List.mem_of_getLast? ha
      have hbmem : b ∈ s := List.mem_of_head? hb
      have hdiff : isLow a ≠ isLow b := halt 0 (by simp) a (by simp [hamem]) b (by simp [hbmem])
      constructor
      · rintro ⟨_, hrest, hbd⟩ i hi
        cases i with
        | zero =>
          have hd : Nat.dist a.val b.val ≤ 1 := hbd a b ha hb
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, ha, hb, Option.some.injEq]
          constructor
          · intro hrlow
            have hal : isLow a = true := hrlow a hamem
            have hbl : isLow b = false := by
              cases h : isLow b
              · rfl
              · exact absurd (hal.trans h.symm) hdiff
            have ha2 : a.val < 2 := of_decide_eq_true hal
            have hb2 : ¬ b.val < 2 := of_decide_eq_false hbl
            have hb4 : b.val < 4 := b.isLt
            rw [Nat.dist] at hd
            exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
          · intro hrhigh
            have hal : isLow a = false := hrhigh a hamem
            have hbl : isLow b = true := by
              cases h : isLow b
              · exact absurd (hal.trans h.symm) hdiff
              · rfl
            have ha2 : ¬ a.val < 2 := of_decide_eq_false hal
            have ha4 : a.val < 4 := a.isLt
            have hb2 : b.val < 2 := of_decide_eq_true hbl
            rw [Nat.dist] at hd
            exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        | succ i =>
          exact hrest i (Nat.lt_of_succ_lt_succ hi)
      · intro hall
        refine ⟨hrok, fun i hi => hall (i + 1) (Nat.succ_lt_succ hi), fun a' b' ha' hb' => ?_⟩
        rw [ha] at ha'; rw [hb] at hb'
        simp only [Option.some.injEq] at ha' hb'
        subst ha'; subst hb'
        have h0 := hall 0 (by simp)
        rcases hlow_or_high r (by simp) with h | h
        · obtain ⟨h1, h2⟩ := h0.1 h
          dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
          rw [ha] at h1; rw [hb] at h2
          simp only [Option.some.injEq] at h1 h2
          subst h1; subst h2; simp [Nat.dist]
        · obtain ⟨h1, h2⟩ := h0.2 h
          dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
          rw [ha] at h1; rw [hb] at h2
          simp only [Option.some.injEq] at h1 h2
          subst h1; subst h2; simp [Nat.dist]

-- Part 5: Counting Valid4 n via the 4 (startLow, endLow) cases

private def Valid4 (n : ℕ) : Set (List (Fin 4)) :=
  {l | l.length = 4 * n ∧ (∀ v : Fin 4, l.count v = n) ∧ OMA.S_oeis_a177316.adjOk l}

open Classical in
private lemma a177316_eq_ncard_valid4 (n : ℕ) :
    OMA.S_oeis_a177316.a177316 n = (Valid4 n).ncard := by
  unfold OMA.S_oeis_a177316.a177316
  rw [← Set.ncard_coe_finset]
  let φ : (Fin (4 * n) → Fin 4) → List (Fin 4) := fun s => (List.finRange (4 * n)).map s
  have hcount : ∀ (s : Fin (4 * n) → Fin 4) (v : Fin 4),
      ((Finset.univ : Finset (Fin (4 * n))).filter fun i => ((List.finRange (4 * n)).map s).getD i 0 = v).card =
        ((List.finRange (4 * n)).map s).count v := by
    intro s v
    have hget : ∀ i : Fin (4 * n), ((List.finRange (4 * n)).map s).getD i.val 0 = s i := by
      intro i
      have hlt : i.val < ((List.finRange (4 * n)).map s).length := by simp [i.isLt]
      rw [List.getD_eq_getElem _ _ hlt]
      simp
    have hcoe : ((Finset.univ : Finset (Fin (4 * n))) : Finset ℕ) =
        (Finset.univ : Finset (Fin (4 * n))).image Fin.val := by
      ext i
      simp only [Bind.bind, Pure.pure, Finset.mem_sup, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and, eq_comm]
    have hcard_fin :
        ((Finset.univ : Finset (Fin (4 * n))).filter fun i => ((List.finRange (4 * n)).map s).getD i 0 = v).card =
          ((Finset.univ : Finset (Fin (4 * n))).filter fun i : Fin (4 * n) => s i = v).card := by
      rw [hcoe]
      refine Finset.card_bij (fun (i : ℕ) (hi : i ∈ _) => (⟨i, by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hi).1 with ⟨a, _, rfl⟩
        exact a.isLt⟩ : Fin (4 * n))) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases Finset.mem_image.mp hi.1 with ⟨a, _, rfl⟩
        have h1 := hi.2
        rw [hget a] at h1
        exact h1
      · intro i₁ _ i₂ _ h
        exact congrArg Fin.val h
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine ⟨a.val, ?_, Fin.ext rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩, ?_⟩
        rw [hget a]
        exact ha
    rw [hcard_fin]
    rw [List.count_eq_length_filter]
    have hmap_filt : ((List.finRange (4 * n)).map s).filter (· == v) =
        ((List.finRange (4 * n)).filter (fun i => s i == v)).map s := by
      rw [List.filter_map]
      rfl
    rw [hmap_filt, List.length_map]
    have hnodup : (List.finRange (4 * n)).Nodup := List.nodup_finRange _
    rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
    congr 1
    ext i
    simp [List.mem_finRange]
  refine Set.ncard_congr (fun s _ => φ s) ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_filter] at hs
    obtain ⟨_, hct, hadj⟩ := hs
    refine ⟨hct.1, fun v => ?_, hadj⟩
    change ((List.finRange (4 * n)).map s).count v = n
    rw [← hcount s v]
    exact hct.2 v
  · intro s₁ s₂ _ _ heq
    funext i
    have h1 := congrArg (fun l => l.getD i.val 0) heq
    have hlt1 : i.val < (φ s₁).length := by simp [φ, i.isLt]
    have hlt2 : i.val < (φ s₂).length := by simp [φ, i.isLt]
    rw [List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2] at h1
    simpa [φ] using h1
  · intro l ⟨hlen, hct, hadj⟩
    let s : Fin (4 * n) → Fin 4 := fun i => l[i.val]'(by omega)
    have hφs : (List.finRange (4 * n)).map s = l := by
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      simp [s]
    refine ⟨s, ?_, hφs⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ⟨by rw [hφs]; exact hlen, fun v => ?_⟩, by rw [hφs]; exact hadj⟩
    change ((Finset.univ : Finset (Fin (4 * n))).filter fun i => ((List.finRange (4 * n)).map s).getD i 0 = v).card = n
    rw [hcount s v, hφs]
    exact hct v

private def Valid4Case (n : ℕ) (startLow endLow : Bool) (r : ℕ) : Set (List (Fin 4)) :=
  {l ∈ Valid4 n |
    (∃ x, l.head? = some x ∧ isLow x = startLow) ∧
    (∃ y, l.getLast? = some y ∧ isLow y = endLow) ∧
    (odds (splitRuns l)).length = r}

private lemma valid4_finite (n : ℕ) : (Valid4 n).Finite := by
  have hsub : Valid4 n ⊆ {l : List (Fin 4) | l.length = 4 * n} := fun _ hl => hl.1
  have hfin : ({l : List (Fin 4) | l.length = 4 * n}).Finite := by
    have heq : {l : List (Fin 4) | l.length = 4 * n} =
        Set.range (fun s : Fin (4 * n) → Fin 4 => (List.finRange (4 * n)).map s) := by
      ext l
      simp only [Set.mem_setOf_eq, Set.mem_range]
      constructor
      · intro hlen
        refine ⟨fun i => l[i.val]'(by omega), ?_⟩
        apply List.ext_getElem (by simp [hlen])
        intro i _ _; simp
      · rintro ⟨s, rfl⟩; simp
    rw [heq]
    exact Set.finite_range _
  exact hfin.subset hsub

private lemma splitRuns_const (l : List (Fin 4)) :
    ∀ u ∈ splitRuns l, (∀ x ∈ u, isLow x = true) ∨ (∀ x ∈ u, isLow x = false) := by
  induction l with
  | nil => simp [splitRuns]
  | cons a as ih =>
    cases as with
    | nil =>
      intro u hu; simp only [splitRuns, List.mem_singleton] at hu; subst hu
      cases h : isLow a <;> [right; left] <;> simp [h]
    | cons b bs =>
      obtain ⟨r0, rs0, hsp, _, hall⟩ := splitRuns_head_low b bs
      intro u hu
      simp only [splitRuns, hsp] at hu
      split_ifs at hu with hab
      · rcases List.mem_cons.mp hu with rfl | hu'
        · cases h : isLow a with
          | true =>
            left; intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact h
            · rw [hall z hz', ← hab, h]
          | false =>
            right; intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact h
            · rw [hall z hz', ← hab, h]
        · exact ih u (by rw [hsp]; exact List.mem_cons_of_mem _ hu')
      · rcases List.mem_cons.mp hu with rfl | hu'
        · cases h : isLow a <;> [right; left] <;> simp [h]
        · exact ih u (by rw [hsp]; exact hu')

private lemma splitRuns_head_elem (l : List (Fin 4)) (x0 : Fin 4) (hhd : l.head? = some x0)
    (hi : 0 < (splitRuns l).length) : ((splitRuns l)[0]'hi).head? = some x0 := by
  have hflat := splitRuns_flatten l
  have hne := splitRuns_ne_nil_mem l
  have hRne : splitRuns l ≠ [] := List.ne_nil_of_length_pos hi
  obtain ⟨u, us, hRc⟩ := List.exists_cons_of_ne_nil hRne
  have hget : (splitRuns l)[0]'hi = u := by simp [hRc]
  rw [hget]
  cases hu : u with
  | nil => exact absurd hu (hne u (by rw [hRc]; simp))
  | cons a as =>
    have : l = a :: (as ++ us.flatten) := by rw [← hflat, hRc, hu]; rfl
    rw [this] at hhd; simp at hhd; subst hhd; simp

private lemma splitRuns_last_elem (l : List (Fin 4)) (y0 : Fin 4) (hlt : l.getLast? = some y0)
    (hpos : 0 < (splitRuns l).length) :
    ((splitRuns l)[(splitRuns l).length - 1]'(by omega)).getLast? = some y0 := by
  have hflat := splitRuns_flatten l
  have hne := splitRuns_ne_nil_mem l
  have hRne : splitRuns l ≠ [] := by intro h; rw [h] at hpos; simp at hpos
  have hdrop := List.dropLast_append_getLast hRne
  have hgl : (splitRuns l)[(splitRuns l).length - 1]'(by omega) = (splitRuns l).getLast hRne :=
    (List.getLast_eq_getElem hRne).symm
  rw [hgl]
  have hfl : l = (splitRuns l).dropLast.flatten ++ (splitRuns l).getLast hRne := by
    conv_lhs => rw [← hflat, ← hdrop]
    simp
  rw [hfl, List.getLast?_append_of_ne_nil _ (hne _ (List.getLast_mem hRne))] at hlt
  exact hlt

private lemma splitRuns_parity (l : List (Fin 4)) (startLow : Bool) (x0 : Fin 4)
    (hhd : l.head? = some x0) (hx0 : isLow x0 = startLow) :
    ∀ (i : ℕ) (hi : i < (splitRuns l).length),
      ∀ x ∈ (splitRuns l)[i], isLow x = if i % 2 = 0 then startLow else !startLow := by
  intro i
  induction i with
  | zero =>
    intro hi x hx
    have hhd0 := splitRuns_head_elem l x0 hhd hi
    have hx0_mem : x0 ∈ (splitRuns l)[0] := List.mem_of_head? hhd0
    rcases splitRuns_const l _ (List.getElem_mem hi) with h | h
    · rw [h x hx, ← hx0, h x0 hx0_mem]; simp
    · rw [h x hx, ← hx0, h x0 hx0_mem]; simp
  | succ i ih =>
    intro hi x hx
    have hne0 := splitRuns_ne_nil_mem l _ (List.getElem_mem (by omega : i < (splitRuns l).length))
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne0
    have hprev := ih (by omega) a ha
    have hne := splitRuns_alt l i hi a ha x hx
    rw [hprev] at hne
    by_cases hev : i % 2 = 0
    · have hodd : (i + 1) % 2 ≠ 0 := by omega
      simp only [hev, ↓reduceIte] at hne
      simp only [hodd, ↓reduceIte]
      cases h1 : isLow x <;> cases h2 : startLow <;> simp_all
    · have hev2 : (i + 1) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte] at hne
      simp only [hev2, ↓reduceIte]
      cases h1 : isLow x <;> cases h2 : startLow <;> simp_all

private lemma count_interleave (xs ys : List (List (Fin 4))) (v : Fin 4) :
    (interleave xs ys).flatten.count v = xs.flatten.count v + ys.flatten.count v := by
  induction xs generalizing ys with
  | nil => simp [interleave]
  | cons x xs ih =>
    cases ys with
    | nil => simp [interleave]
    | cons y ys =>
      simp only [interleave, List.flatten_cons, List.count_append, ih ys]
      omega

private lemma build_count (B : List (List Bool)) (f : Bool → Fin 4) (hf : Function.Injective f) (b : Bool) :
    ((B.map (List.map f)).flatten).count (f b) = B.flatten.count b := by
  induction B with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, List.count_append, ih]
    congr 1
    clear ih xs
    induction x with
    | nil => simp
    | cons a as iha =>
      simp only [List.map_cons, List.count_cons, iha]
      congr 1
      by_cases hab : a = b
      · subst hab; simp
      · have hne : f a ≠ f b := fun h => hab (hf h)
        simp [hab, hne]

private lemma build_count_other (B : List (List Bool)) (f : Bool → Fin 4) (v : Fin 4)
    (hne : ∀ b, f b ≠ v) : ((B.map (List.map f)).flatten).count v = 0 := by
  rw [List.count_eq_zero]
  intro hv
  rcases List.mem_flatten.mp hv with ⟨u, hu, hvu⟩
  rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
  rcases List.mem_map.mp hvu with ⟨b, _, hfb⟩
  exact hne b hfb

private lemma lowToFin4_inj : Function.Injective lowToFin4 := by
  intro a b h; cases a <;> cases b <;> simp [lowToFin4] at h ⊢

private lemma highToFin4_inj : Function.Injective highToFin4 := by
  intro a b h; cases a <;> cases b <;> simp [highToFin4] at h ⊢

private lemma pack_inv_low (l : List (Fin 4)) (hl : ∀ x ∈ l, isLow x = true) :
    (l.map fin4ToLow).map lowToFin4 = l := by
  rw [List.map_map]
  refine list_map_id_of_mem fun x hx => ?_
  have hlt : x.val < 2 := of_decide_eq_true (hl x hx)
  fin_cases x <;> simp [fin4ToLow, lowToFin4] at hlt ⊢

private lemma pack_inv_high (l : List (Fin 4)) (hl : ∀ x ∈ l, isLow x = false) :
    (l.map fin4ToHigh).map highToFin4 = l := by
  rw [List.map_map]
  refine list_map_id_of_mem fun x hx => ?_
  have hlt : ¬ x.val < 2 := of_decide_eq_false (hl x hx)
  fin_cases x <;> simp [fin4ToHigh, highToFin4] at hlt ⊢

private lemma unpack_inv_low (b : List Bool) : (b.map lowToFin4).map fin4ToLow = b := by
  rw [List.map_map]; refine list_map_id_of_mem fun x _ => by cases x <;> rfl

private lemma unpack_inv_high (b : List Bool) : (b.map highToFin4).map fin4ToHigh = b := by
  rw [List.map_map]; refine list_map_id_of_mem fun x _ => by cases x <;> rfl

private lemma splitRuns_case_lens {n : ℕ} (hn : 1 ≤ n) {startLow endLow : Bool} {r : ℕ}
    {l : List (Fin 4)} (hl : l ∈ Valid4Case n startLow endLow r) :
    2 ≤ (splitRuns l).length ∧
    (evens (splitRuns l)).length = (if startLow = endLow then r + 1 else r) ∧
    (odds (splitRuns l)).length = r := by
  obtain ⟨⟨hlen, hct, _⟩, ⟨x0, hhd, hx0⟩, ⟨y0, hlt, hy0⟩, hrodds⟩ := hl
  have hflat := splitRuns_flatten l
  have hRpos : 2 ≤ (splitRuns l).length := by
    by_contra hlt2
    cases hRc : splitRuns l with
    | nil =>
      rw [hRc] at hflat; have := congrArg List.length hflat; simp at this; omega
    | cons u us =>
      cases us with
      | nil =>
        rw [hRc] at hflat; simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hflat
        have h1 : (1 : Fin 4) ∈ l := List.count_pos_iff.mp (by rw [hct 1]; omega)
        have h2 : (2 : Fin 4) ∈ l := List.count_pos_iff.mp (by rw [hct 2]; omega)
        rw [← hflat] at h1 h2
        rcases splitRuns_const l u (by rw [hRc]; simp) with h | h
        · have := h 2 h2; simp [isLow] at this
        · have := h 1 h1; simp [isLow] at this
      | cons _ _ => rw [hRc] at hlt2; simp at hlt2
  have hpar := splitRuns_parity l startLow x0 hhd hx0
  have hgl := splitRuns_last_elem l y0 hlt (by omega)
  have hy0_mem := List.mem_of_getLast? hgl
  have hlast_isLow : isLow y0 = if ((splitRuns l).length - 1) % 2 = 0 then startLow else !startLow :=
    hpar ((splitRuns l).length - 1) (by omega) y0 hy0_mem
  rw [hy0] at hlast_isLow
  have hlast_par : (((splitRuns l).length - 1) % 2 = 0) ↔ (startLow = endLow) := by
    by_cases hp : ((splitRuns l).length - 1) % 2 = 0
    · simp only [hp, ↓reduceIte, true_iff] at hlast_isLow ⊢; exact hlast_isLow.symm
    · simp only [hp, ↓reduceIte, false_iff] at hlast_isLow ⊢
      cases startLow <;> cases endLow <;> simp at hlast_isLow ⊢
  have hsum_len : (evens (splitRuns l)).length + (odds (splitRuns l)).length = (splitRuns l).length := by
    rw [← interleave_length, interleave_evens_odds]
  have hev_len : (evens (splitRuns l)).length = if startLow = endLow then r + 1 else r := by
    rcases evens_odds_length (splitRuns l) with heq | heq
    · have hodd_par : ¬ (((splitRuns l).length - 1) % 2 = 0) := by omega
      have hne : startLow ≠ endLow := fun h => hodd_par (hlast_par.mpr h)
      rw [if_neg hne, heq, hrodds]
    · have hev_par : ((splitRuns l).length - 1) % 2 = 0 := by omega
      have heq_se : startLow = endLow := hlast_par.mp hev_par
      rw [if_pos heq_se, heq, hrodds]
  exact ⟨hRpos, hev_len, hrodds⟩

private def toPair (startLow : Bool) (l : List (Fin 4)) : List (List Bool) × List (List Bool) :=
  let R := splitRuns l
  if startLow then
    ((evens R).map (List.map fin4ToLow), (odds R).map (List.map fin4ToHigh))
  else
    ((odds R).map (List.map fin4ToLow), (evens R).map (List.map fin4ToHigh))

private def fromPair (startLow : Bool) (p : List (List Bool) × List (List Bool)) : List (Fin 4) :=
  let RL := p.1.map (List.map lowToFin4)
  let RH := p.2.map (List.map highToFin4)
  (if startLow then interleave RL RH else interleave RH RL).flatten

private lemma valid4Case_toPair_mem {n : ℕ} (hn : 1 ≤ n) {startLow endLow : Bool} {r : ℕ}
    {l : List (Fin 4)} (hl : l ∈ Valid4Case n startLow endLow r) :
    let rL := if startLow && endLow then r + 1 else r
    let rH := if (!startLow) && (!endLow) then r + 1 else r
    toPair startLow l ∈ HalfBlock startLow endLow n rL ×ˢ HalfBlock (!startLow) (!endLow) n rH ∧
    1 ≤ r ∧ rL ≤ n ∧ rH ≤ n := by
  dsimp only
  set rL := if startLow && endLow then r + 1 else r
  set rH := if (!startLow) && (!endLow) then r + 1 else r
  obtain ⟨hRpos, hev_len, hrodds⟩ := splitRuns_case_lens hn hl
  obtain ⟨⟨hlen, hct, hadj⟩, ⟨x0, hhd, hx0⟩, ⟨y0, hlt, hy0⟩, _⟩ := hl
  set R := splitRuns l
  have hflat : R.flatten = l := splitRuns_flatten l
  have hR_inter : interleave (evens R) (odds R) = R := interleave_evens_odds R
  have hR_sum : (evens R).length + (odds R).length = R.length := by
    rw [← interleave_length, hR_inter]
  have hpar : ∀ (i : ℕ) (hi : i < R.length), ∀ x ∈ R[i], isLow x = if i % 2 = 0 then startLow else !startLow :=
    splitRuns_parity l startLow x0 hhd hx0
  have hadj_R := (adjOk_flatten_alt R (splitRuns_ne_nil_mem l) (splitRuns_const l) (splitRuns_alt l)).mp
    (by rw [hflat]; exact hadj)
  have hev_idx : ∀ (i : ℕ) (hi : i < (evens R).length),
      (evens R)[i] = R[2 * i]'(by have := evens_odds_length R; omega) := by
    intro i hi
    have h := interleave_even (evens R) (odds R) (evens_odds_length R) i hi
    simp only [hR_inter] at h; exact h.symm
  have hod_idx : ∀ (i : ℕ) (hi : i < (odds R).length),
      (odds R)[i] = R[2 * i + 1]'(by have := evens_odds_length R; omega) := by
    intro i hi
    have h := interleave_odd (evens R) (odds R) (evens_odds_length R) i hi
    simp only [hR_inter] at h; exact h.symm
  have hr1 : 1 ≤ r := by
    have := evens_odds_length R; omega
  -- Low side
  let RL := if startLow then evens R else odds R
  let RH := if startLow then odds R else evens R
  have hRL_len : RL.length = rL := by
    cases startLow <;> cases endLow <;> simp [RL, rL, hev_len, hrodds]
  have hRH_len : RH.length = rH := by
    cases startLow <;> cases endLow <;> simp [RH, rH, hev_len, hrodds]
  have hRL_low : ∀ u ∈ RL, ∀ x ∈ u, isLow x = true := by
    intro u hu x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    cases hs : startLow with
    | true =>
      have hi' : i < (evens R).length := by simpa [RL, hs] using hi
      have hget : RL[i] = (evens R)[i]'hi' := by simp [RL, hs]
      rw [hget, hev_idx i hi'] at hx
      simpa [hs] using hpar (2 * i) (by have := evens_odds_length R; omega) x hx
    | false =>
      have hi' : i < (odds R).length := by simpa [RL, hs] using hi
      have hget : RL[i] = (odds R)[i]'hi' := by simp [RL, hs]
      rw [hget, hod_idx i hi'] at hx
      simpa [hs] using hpar (2 * i + 1) (by have := evens_odds_length R; omega) x hx
  have hRH_high : ∀ u ∈ RH, ∀ x ∈ u, isLow x = false := by
    intro u hu x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    cases hs : startLow with
    | true =>
      have hi' : i < (odds R).length := by simpa [RH, hs] using hi
      have hget : RH[i] = (odds R)[i]'hi' := by simp [RH, hs]
      rw [hget, hod_idx i hi'] at hx
      simpa [hs] using hpar (2 * i + 1) (by have := evens_odds_length R; omega) x hx
    | false =>
      have hi' : i < (evens R).length := by simpa [RH, hs] using hi
      have hget : RH[i] = (evens R)[i]'hi' := by simp [RH, hs]
      rw [hget, hev_idx i hi'] at hx
      simpa [hs] using hpar (2 * i) (by have := evens_odds_length R; omega) x hx
  have hcnt_RL_RH : ∀ v : Fin 4, RL.flatten.count v + RH.flatten.count v = n := by
    intro v
    have htot : (evens R).flatten.count v + (odds R).flatten.count v = n := by
      rw [← count_interleave, hR_inter, hflat, hct v]
    cases hs : startLow <;> simp only [RL, RH, hs, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hRL_pack : (RL.map (List.map fin4ToLow)).map (List.map lowToFin4) = RL := by
    rw [List.map_map]; exact list_map_id_of_mem fun u hu => pack_inv_low u (hRL_low u hu)
  have hRH_pack : (RH.map (List.map fin4ToHigh)).map (List.map highToFin4) = RH := by
    rw [List.map_map]; exact list_map_id_of_mem fun u hu => pack_inv_high u (hRH_high u hu)
  have hRL_zero : ∀ v, isLow v = false → RL.flatten.count v = 0 := by
    intro v hv; rw [List.count_eq_zero]; intro hm
    rcases List.mem_flatten.mp hm with ⟨u, hu, hvu⟩
    have := hRL_low u hu v hvu; rw [hv] at this; exact Bool.false_ne_true this
  have hRH_zero : ∀ v, isLow v = true → RH.flatten.count v = 0 := by
    intro v hv; rw [List.count_eq_zero]; intro hm
    rcases List.mem_flatten.mp hm with ⟨u, hu, hvu⟩
    have := hRH_high u hu v hvu; rw [hv] at this; exact Bool.false_ne_true this.symm
  -- Boundary lemmas for RL and RH
  have hRL_hd : ∀ i : Fin (RL.map (List.map fin4ToLow)).length,
      (0 < i.val ∨ startLow = false) → (RL.map (List.map fin4ToLow))[i].head? = some true := by
    intro i hor
    have hi : i.val < RL.length := by simpa using i.isLt
    simp only [Fin.getElem_fin, List.getElem_map]
    rw [List.head?_map]
    by_cases hs : startLow = true
    · have hi0 : 0 < i.val := by rcases hor with h | h; exact h; rw [hs] at h; exact absurd h.symm Bool.false_ne_true
      have hi' : i.val < (evens R).length := by simpa [RL, hs] using hi
      have hget : RL[i.val] = R[2 * i.val]'(by have := evens_odds_length R; omega) := by
        have : RL[i.val] = (evens R)[i.val]'hi' := by simp [RL, hs]
        rw [this, hev_idx i.val hi']
      rw [hget]
      have hlt' : (2 * i.val - 1) + 1 < R.length := by have := evens_odds_length R; omega
      have hprev : ∀ x ∈ R[2 * i.val - 1]'(by omega), isLow x = false := by
        intro x hx; have := hpar (2 * i.val - 1) (by omega) x hx
        have hm : (2 * i.val - 1) % 2 ≠ 0 := by omega
        simp [hm, hs] at this; exact this
      have h1 := ((hadj_R (2 * i.val - 1) hlt').2 hprev).2
      have hidx : 2 * i.val - 1 + 1 = 2 * i.val := by omega
      simp only [hidx] at h1; rw [h1]; rfl
    · have hsf : startLow = false := Bool.eq_false_iff.mpr hs
      have hi' : i.val < (odds R).length := by simpa [RL, hsf] using hi
      have hget : RL[i.val] = R[2 * i.val + 1]'(by have := evens_odds_length R; omega) := by
        have : RL[i.val] = (odds R)[i.val]'hi' := by simp [RL, hsf]
        rw [this, hod_idx i.val hi']
      rw [hget]
      have hlt' : 2 * i.val + 1 < R.length := by have := evens_odds_length R; omega
      have hprev : ∀ x ∈ R[2 * i.val]'(by omega), isLow x = false := by
        intro x hx; simpa [hsf] using hpar (2 * i.val) (by omega) x hx
      have h1 := ((hadj_R (2 * i.val) hlt').2 hprev).2
      rw [h1]; rfl
  have hRL_tl : ∀ i : Fin (RL.map (List.map fin4ToLow)).length,
      (i.val + 1 < (RL.map (List.map fin4ToLow)).length ∨ endLow = false) →
        (RL.map (List.map fin4ToLow))[i].getLast? = some true := by
    intro i hor
    have hi : i.val < RL.length := by simpa using i.isLt
    simp only [Fin.getElem_fin, List.getElem_map]
    rw [List.getLast?_map]
    by_cases hs : startLow = true
    · have hi' : i.val < (evens R).length := by simpa [RL, hs] using hi
      have hget : RL[i.val] = R[2 * i.val]'(by have := evens_odds_length R; omega) := by
        have : RL[i.val] = (evens R)[i.val]'hi' := by simp [RL, hs]
        rw [this, hev_idx i.val hi']
      rw [hget]
      have hlt' : 2 * i.val + 1 < R.length := by
        rcases hor with h | h
        · simp only [List.length_map, hRL_len] at h; cases endLow <;> simp [rL, hs] at h hev_len <;> omega
        · simp [hs, h] at hev_len; omega
      have hcur : ∀ x ∈ R[2 * i.val]'(by omega), isLow x = true := by
        intro x hx; simpa [hs] using hpar (2 * i.val) (by omega) x hx
      have h1 := ((hadj_R (2 * i.val) hlt').1 hcur).1
      rw [h1]; rfl
    · have hsf : startLow = false := Bool.eq_false_iff.mpr hs
      have hi' : i.val < (odds R).length := by simpa [RL, hsf] using hi
      have hget : RL[i.val] = R[2 * i.val + 1]'(by have := evens_odds_length R; omega) := by
        have : RL[i.val] = (odds R)[i.val]'hi' := by simp [RL, hsf]
        rw [this, hod_idx i.val hi']
      rw [hget]
      have hlt' : (2 * i.val + 1) + 1 < R.length := by
        rcases hor with h | h
        · simp only [List.length_map, hRL_len] at h; cases endLow <;> simp [rL, hsf] at h hev_len <;> omega
        · simp [hsf, h] at hev_len; omega
      have hcur : ∀ x ∈ R[2 * i.val + 1]'(by omega), isLow x = true := by
        intro x hx; simpa [hsf] using hpar (2 * i.val + 1) (by omega) x hx
      have h1 := ((hadj_R (2 * i.val + 1) hlt').1 hcur).1
      rw [h1]; rfl
  have hRH_hd : ∀ i : Fin (RH.map (List.map fin4ToHigh)).length,
      (0 < i.val ∨ (!startLow) = false) → (RH.map (List.map fin4ToHigh))[i].head? = some true := by
    intro i hor
    have hi : i.val < RH.length := by simpa using i.isLt
    simp only [Fin.getElem_fin, List.getElem_map]
    rw [List.head?_map]
    by_cases hs : startLow = true
    · have hi' : i.val < (odds R).length := by simpa [RH, hs] using hi
      have hget : RH[i.val] = R[2 * i.val + 1]'(by have := evens_odds_length R; omega) := by
        have : RH[i.val] = (odds R)[i.val]'hi' := by simp [RH, hs]
        rw [this, hod_idx i.val hi']
      rw [hget]
      have hlt' : 2 * i.val + 1 < R.length := by have := evens_odds_length R; omega
      have hprev : ∀ x ∈ R[2 * i.val]'(by omega), isLow x = true := by
        intro x hx; simpa [hs] using hpar (2 * i.val) (by omega) x hx
      have h1 := ((hadj_R (2 * i.val) hlt').1 hprev).2
      rw [h1]; rfl
    · have hsf : startLow = false := Bool.eq_false_iff.mpr hs
      have hi0 : 0 < i.val := by rcases hor with h | h; exact h; rw [hsf] at h; exact absurd h.symm Bool.false_ne_true
      have hi' : i.val < (evens R).length := by simpa [RH, hsf] using hi
      have hget : RH[i.val] = R[2 * i.val]'(by have := evens_odds_length R; omega) := by
        have : RH[i.val] = (evens R)[i.val]'hi' := by simp [RH, hsf]
        rw [this, hev_idx i.val hi']
      rw [hget]
      have hlt' : (2 * i.val - 1) + 1 < R.length := by have := evens_odds_length R; omega
      have hprev : ∀ x ∈ R[2 * i.val - 1]'(by omega), isLow x = true := by
        intro x hx; have := hpar (2 * i.val - 1) (by omega) x hx
        have hm : (2 * i.val - 1) % 2 ≠ 0 := by omega
        simp [hm, hsf] at this; exact this
      have h1 := ((hadj_R (2 * i.val - 1) hlt').1 hprev).2
      have hidx : 2 * i.val - 1 + 1 = 2 * i.val := by omega
      simp only [hidx] at h1; rw [h1]; rfl
  have hRH_tl : ∀ i : Fin (RH.map (List.map fin4ToHigh)).length,
      (i.val + 1 < (RH.map (List.map fin4ToHigh)).length ∨ (!endLow) = false) →
        (RH.map (List.map fin4ToHigh))[i].getLast? = some true := by
    intro i hor
    have hi : i.val < RH.length := by simpa using i.isLt
    simp only [Fin.getElem_fin, List.getElem_map]
    rw [List.getLast?_map]
    by_cases hs : startLow = true
    · have hi' : i.val < (odds R).length := by simpa [RH, hs] using hi
      have hget : RH[i.val] = R[2 * i.val + 1]'(by have := evens_odds_length R; omega) := by
        have : RH[i.val] = (odds R)[i.val]'hi' := by simp [RH, hs]
        rw [this, hod_idx i.val hi']
      rw [hget]
      have hlt' : (2 * i.val + 1) + 1 < R.length := by
        rcases hor with h | h
        · simp only [List.length_map, hRH_len] at h; cases endLow <;> simp [rH, hs] at h hev_len <;> omega
        · cases he : endLow <;> simp [he] at h; simp [hs, he] at hev_len; omega
      have hcur : ∀ x ∈ R[2 * i.val + 1]'(by omega), isLow x = false := by
        intro x hx; simpa [hs] using hpar (2 * i.val + 1) (by omega) x hx
      have h1 := ((hadj_R (2 * i.val + 1) hlt').2 hcur).1
      rw [h1]; rfl
    · have hsf : startLow = false := Bool.eq_false_iff.mpr hs
      have hi' : i.val < (evens R).length := by simpa [RH, hsf] using hi
      have hget : RH[i.val] = R[2 * i.val]'(by have := evens_odds_length R; omega) := by
        have : RH[i.val] = (evens R)[i.val]'hi' := by simp [RH, hsf]
        rw [this, hev_idx i.val hi']
      rw [hget]
      have hlt' : 2 * i.val + 1 < R.length := by
        rcases hor with h | h
        · simp only [List.length_map, hRH_len] at h; cases endLow <;> simp [rH, hsf] at h hev_len <;> omega
        · cases he : endLow <;> simp [he] at h; simp [hsf, he] at hev_len; omega
      have hcur : ∀ x ∈ R[2 * i.val]'(by omega), isLow x = false := by
        intro x hx; simpa [hsf] using hpar (2 * i.val) (by omega) x hx
      have h1 := ((hadj_R (2 * i.val) hlt').2 hcur).1
      rw [h1]; rfl
  have hL_pos : ∀ b ∈ RL.map (List.map fin4ToLow), 1 ≤ b.count true := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hlen_m : (RL.map (List.map fin4ToLow)).length = rL := by simp [hRL_len]
    by_cases h1 : 0 < i ∨ startLow = false
    · exact List.count_pos_iff.mpr (List.mem_of_head? (hRL_hd ⟨i, hi⟩ h1))
    · have h2 : i + 1 < (RL.map (List.map fin4ToLow)).length ∨ endLow = false := by
        cases hs : startLow
        · exact absurd (Or.inr hs) h1
        · cases he : endLow
          · exact Or.inr rfl
          · left; rw [hlen_m]; simp [rL, hs, he]; omega
      exact List.count_pos_iff.mpr (List.mem_of_getLast? (hRL_tl ⟨i, hi⟩ h2))
  have hH_pos : ∀ b ∈ RH.map (List.map fin4ToHigh), 1 ≤ b.count true := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hlen_m : (RH.map (List.map fin4ToHigh)).length = rH := by simp [hRH_len]
    by_cases h1 : 0 < i ∨ (!startLow) = false
    · exact List.count_pos_iff.mpr (List.mem_of_head? (hRH_hd ⟨i, hi⟩ h1))
    · have h2 : i + 1 < (RH.map (List.map fin4ToHigh)).length ∨ (!endLow) = false := by
        cases hs : startLow
        · cases he : endLow
          · left; rw [hlen_m]; simp [rH, hs, he]; omega
          · exact Or.inr (by simp [he])
        · exact absurd (Or.inr (by simp [hs])) h1
      exact List.count_pos_iff.mpr (List.mem_of_getLast? (hRH_tl ⟨i, hi⟩ h2))
  have hL_t : (RL.map (List.map fin4ToLow)).flatten.count true = n := by
    have := build_count (RL.map (List.map fin4ToLow)) lowToFin4 lowToFin4_inj true
    rw [hRL_pack] at this; rw [← this]
    change RL.flatten.count 1 = n
    have h1 := hcnt_RL_RH 1; have h2 := hRH_zero 1 (by decide); omega
  have hL_f : (RL.map (List.map fin4ToLow)).flatten.count false = n := by
    have := build_count (RL.map (List.map fin4ToLow)) lowToFin4 lowToFin4_inj false
    rw [hRL_pack] at this; rw [← this]
    change RL.flatten.count 0 = n
    have h1 := hcnt_RL_RH 0; have h2 := hRH_zero 0 (by decide); omega
  have hH_t : (RH.map (List.map fin4ToHigh)).flatten.count true = n := by
    have := build_count (RH.map (List.map fin4ToHigh)) highToFin4 highToFin4_inj true
    rw [hRH_pack] at this; rw [← this]
    change RH.flatten.count 2 = n
    have h1 := hcnt_RL_RH 2; have h2 := hRL_zero 2 (by decide); omega
  have hH_f : (RH.map (List.map fin4ToHigh)).flatten.count false = n := by
    have := build_count (RH.map (List.map fin4ToHigh)) highToFin4 highToFin4_inj false
    rw [hRH_pack] at this; rw [← this]
    change RH.flatten.count 3 = n
    have h1 := hcnt_RL_RH 3; have h2 := hRL_zero 3 (by decide); omega
  have hlen_le_ct : ∀ S : List (List Bool), (∀ b ∈ S, 1 ≤ b.count true) → S.length ≤ S.flatten.count true := by
    intro S hS; induction S with
    | nil => simp
    | cons b bs ih =>
      have hb := hS b (by simp); have hbs := ih (fun x hx => hS x (by simp [hx]))
      simp [List.count_append]; omega
  have hrL_le : rL ≤ n := by
    have := hlen_le_ct _ hL_pos; simp only [List.length_map, hRL_len, hL_t] at this; exact this
  have hrH_le : rH ≤ n := by
    have := hlen_le_ct _ hH_pos; simp only [List.length_map, hRH_len, hH_t] at this; exact this
  have hmem : (RL.map (List.map fin4ToLow), RH.map (List.map fin4ToHigh)) ∈
      HalfBlock startLow endLow n rL ×ˢ HalfBlock (!startLow) (!endLow) n rH :=
    ⟨⟨by simp [hRL_len], hL_pos, hL_t, hL_f, hRL_hd, hRL_tl⟩,
     ⟨by simp [hRH_len], hH_pos, hH_t, hH_f, hRH_hd, hRH_tl⟩⟩
  have hpair : toPair startLow l = (RL.map (List.map fin4ToLow), RH.map (List.map fin4ToHigh)) := by
    cases hs : startLow <;> simp [toPair, RL, RH, R, hs]
  rw [hpair]
  exact ⟨hmem, hr1, hrL_le, hrH_le⟩

private lemma valid4Case_fromPair_toPair {n : ℕ} {startLow endLow : Bool} {r : ℕ}
    {l : List (Fin 4)} (hl : l ∈ Valid4Case n startLow endLow r) :
    fromPair startLow (toPair startLow l) = l := by
  obtain ⟨_, ⟨x0, hhd, hx0⟩, _, _⟩ := hl
  set R := splitRuns l
  have hflat : R.flatten = l := splitRuns_flatten l
  have hR_inter : interleave (evens R) (odds R) = R := interleave_evens_odds R
  have hR_sum : (evens R).length + (odds R).length = R.length := by
    rw [← interleave_length, hR_inter]
  have hpar : ∀ (i : ℕ) (hi : i < R.length), ∀ x ∈ R[i], isLow x = if i % 2 = 0 then startLow else !startLow :=
    splitRuns_parity l startLow x0 hhd hx0
  have hev_idx : ∀ (i : ℕ) (hi : i < (evens R).length),
      (evens R)[i] = R[2 * i]'(by have := evens_odds_length R; omega) := by
    intro i hi
    have h := interleave_even (evens R) (odds R) (evens_odds_length R) i hi
    simp only [hR_inter] at h; exact h.symm
  have hod_idx : ∀ (i : ℕ) (hi : i < (odds R).length),
      (odds R)[i] = R[2 * i + 1]'(by have := evens_odds_length R; omega) := by
    intro i hi
    have h := interleave_odd (evens R) (odds R) (evens_odds_length R) i hi
    simp only [hR_inter] at h; exact h.symm
  cases hs : startLow with
  | true =>
    simp only [fromPair, toPair, hs, ↓reduceIte, List.map_map]
    have h1 : (evens R).map (List.map lowToFin4 ∘ List.map fin4ToLow) = evens R := by
      refine list_map_id_of_mem fun u hu => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      simp only [Function.comp_def]
      exact pack_inv_low _ fun x hx => by
        rw [hev_idx i hi] at hx; simpa [hs] using hpar (2 * i) (by have := evens_odds_length R; omega) x hx
    have h2 : (odds R).map (List.map highToFin4 ∘ List.map fin4ToHigh) = odds R := by
      refine list_map_id_of_mem fun u hu => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      simp only [Function.comp_def]
      exact pack_inv_high _ fun x hx => by
        rw [hod_idx i hi] at hx; simpa [hs] using hpar (2 * i + 1) (by have := evens_odds_length R; omega) x hx
    rw [h1, h2, hR_inter, hflat]
  | false =>
    simp only [fromPair, toPair, hs, ↓reduceIte, Bool.false_eq_true, List.map_map]
    have h1 : (odds R).map (List.map lowToFin4 ∘ List.map fin4ToLow) = odds R := by
      refine list_map_id_of_mem fun u hu => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      simp only [Function.comp_def]
      exact pack_inv_low _ fun x hx => by
        rw [hod_idx i hi] at hx; simpa [hs] using hpar (2 * i + 1) (by have := evens_odds_length R; omega) x hx
    have h2 : (evens R).map (List.map highToFin4 ∘ List.map fin4ToHigh) = evens R := by
      refine list_map_id_of_mem fun u hu => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      simp only [Function.comp_def]
      exact pack_inv_high _ fun x hx => by
        rw [hev_idx i hi] at hx; simpa [hs] using hpar (2 * i) (by have := evens_odds_length R; omega) x hx
    rw [h1, h2, hR_inter, hflat]

private lemma valid4Case_toPair_fromPair {n : ℕ} {startLow endLow : Bool} {r : ℕ}
    (hr1 : 1 ≤ r) (p : List (List Bool) × List (List Bool))
    (hp : p ∈ HalfBlock startLow endLow n (if startLow && endLow then r + 1 else r) ×ˢ
        HalfBlock (!startLow) (!endLow) n (if (!startLow) && (!endLow) then r + 1 else r)) :
    fromPair startLow p ∈ Valid4Case n startLow endLow r ∧ toPair startLow (fromPair startLow p) = p := by
  rcases p with ⟨BL, BH⟩
  set rL := if startLow && endLow then r + 1 else r
  set rH := if (!startLow) && (!endLow) then r + 1 else r
  rcases hp with ⟨⟨hLlen, hLpos, hLt, hLf, hLhd, hLtl⟩, ⟨hHlen, hHpos, hHt, hHf, hHhd, hHtl⟩⟩
  let RL := BL.map (List.map lowToFin4)
  let RH := BH.map (List.map highToFin4)
  let R := if startLow then interleave RL RH else interleave RH RL
  have hRL_len : RL.length = rL := by simp [RL, hLlen]
  have hRH_len : RH.length = rH := by simp [RH, hHlen]
  have hlen_pair : (if startLow then RL else RH).length = (if startLow then RH else RL).length ∨
      (if startLow then RL else RH).length = (if startLow then RH else RL).length + 1 := by
    cases startLow <;> cases endLow <;> simp [hRL_len, hRH_len, rL, rH]
  have hR_len : R.length = rL + rH := by
    cases startLow <;> simp [R, interleave_length, hRL_len, hRH_len]; omega
  have hRL_low : ∀ u ∈ RL, ∀ x ∈ u, isLow x = true := by
    intro u hu x hx
    rcases List.mem_map.mp hu with ⟨b, _, rfl⟩
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    cases a <;> decide
  have hRH_high : ∀ u ∈ RH, ∀ x ∈ u, isLow x = false := by
    intro u hu x hx
    rcases List.mem_map.mp hu with ⟨b, _, rfl⟩
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    cases a <;> decide
  have hR_ne : ∀ u ∈ R, u ≠ [] := by
    intro u hu
    have hsub : ∀ xs ys, ∀ w ∈ interleave xs ys, w ∈ xs ∨ w ∈ ys := by
      intro xs; induction xs with
      | nil => intro ys w hw; right; exact hw
      | cons x xs ih =>
        intro ys w hw
        cases ys with
        | nil => left; exact hw
        | cons y ys =>
          simp only [interleave, List.mem_cons] at hw
          rcases hw with rfl | rfl | hw'
          · left; simp
          · right; simp
          · rcases ih ys w hw' with h | h <;> [left; right] <;> simp [h]
    have hor : u ∈ RL ∨ u ∈ RH := by
      cases hs : startLow <;> simp only [R, hs, ↓reduceIte, Bool.false_eq_true] at hu
      · exact (hsub RH RL u hu).symm
      · exact hsub RL RH u hu
    rcases hor with h | h
    · rcases List.mem_map.mp h with ⟨b, hb, rfl⟩
      intro hn; have hbn : b = [] := List.map_eq_nil_iff.mp hn
      have := hLpos b hb; rw [hbn] at this; simp at this
    · rcases List.mem_map.mp h with ⟨b, hb, rfl⟩
      intro hn; have hbn : b = [] := List.map_eq_nil_iff.mp hn
      have := hHpos b hb; rw [hbn] at this; simp at this
  have hR_even : ∀ (i : ℕ) (hi : 2 * i < R.length),
      R[2 * i] = if hs : startLow then RL[i]'(by rw [hRL_len]; rw [hR_len] at hi; cases endLow <;> simp [rL, rH, hs] at hi ⊢ <;> omega)
        else RH[i]'(by rw [hRH_len]; rw [hR_len] at hi; have hsf : startLow = false := Bool.eq_false_iff.mpr hs; cases endLow <;> simp [rL, rH, hsf] at hi ⊢ <;> omega) := by
    intro i hi
    by_cases hs : startLow = true
    · simp only [R, hs, ↓reduceDIte, ↓reduceIte]
      exact interleave_even RL RH (by simpa [hs] using hlen_pair) i (by rw [hRL_len]; rw [hR_len] at hi; cases endLow <;> simp [rL, rH, hs] at hi ⊢ <;> omega)
    · have hsf : startLow = false := Bool.eq_false_iff.mpr hs
      simp only [R, hs, ↓reduceDIte, ↓reduceIte]
      exact interleave_even RH RL (by simpa [hsf] using hlen_pair) i (by rw [hRH_len]; rw [hR_len] at hi; cases endLow <;> simp [rL, rH, hsf] at hi ⊢ <;> omega)
  have hR_odd : ∀ (i : ℕ) (hi : 2 * i + 1 < R.length),
      R[2 * i + 1] = if hs : startLow then RH[i]'(by rw [hRH_len]; rw [hR_len] at hi; cases endLow <;> simp [rL, rH, hs] at hi ⊢ <;> omega)
        else RL[i]'(by rw [hRL_len]; rw [hR_len] at hi; have hsf : startLow = false := Bool.eq_false_iff.mpr hs; cases endLow <;> simp [rL, rH, hsf] at hi ⊢ <;> omega) := by
    intro i hi
    by_cases hs : startLow = true
    · simp only [R, hs, ↓reduceDIte, ↓reduceIte]
      exact interleave_odd RL RH (by simpa [hs] using hlen_pair) i (by rw [hRH_len]; rw [hR_len] at hi; cases endLow <;> simp [rL, rH, hs] at hi ⊢ <;> omega)
    · have hsf : startLow = false := Bool.eq_false_iff.mpr hs
      simp only [R, hs, ↓reduceDIte, ↓reduceIte]
      exact interleave_odd RH RL (by simpa [hsf] using hlen_pair) i (by rw [hRL_len]; rw [hR_len] at hi; cases endLow <;> simp [rL, rH, hsf] at hi ⊢ <;> omega)
  have hR_const : ∀ u ∈ R, (∀ x ∈ u, isLow x = true) ∨ (∀ x ∈ u, isLow x = false) := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · rw [hR_even i hk]; cases startLow <;> [right; left]
      · simp only [Bool.false_eq_true, ↓reduceDIte]; exact hRH_high _ (List.getElem_mem _)
      · simp only [↓reduceDIte]; exact hRL_low _ (List.getElem_mem _)
    · rw [hR_odd i hk]; cases startLow <;> [left; right]
      · simp only [Bool.false_eq_true, ↓reduceDIte]; exact hRL_low _ (List.getElem_mem _)
      · simp only [↓reduceDIte]; exact hRH_high _ (List.getElem_mem _)
  have hR_alt : ∀ i : ℕ, (hi : i + 1 < R.length) → ∀ x ∈ R[i], ∀ y ∈ R[i + 1], isLow x ≠ isLow y := by
    intro i hi x hx y hy
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · rw [hR_even j (by omega)] at hx; rw [hR_odd j hi] at hy
      cases startLow <;> simp only [↓reduceDIte, Bool.false_eq_true] at hx hy
      · rw [hRH_high _ (List.getElem_mem _) x hx, hRL_low _ (List.getElem_mem _) y hy]; decide
      · rw [hRL_low _ (List.getElem_mem _) x hx, hRH_high _ (List.getElem_mem _) y hy]; decide
    · rw [hR_odd j (by omega)] at hx
      have h2 : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
      have hy' : y ∈ R[2 * (j + 1)]'(by omega) := by simpa [h2] using hy
      rw [hR_even (j + 1) (by omega)] at hy'
      cases startLow <;> simp only [↓reduceDIte, Bool.false_eq_true] at hx hy'
      · rw [hRL_low _ (List.getElem_mem _) x hx, hRH_high _ (List.getElem_mem _) y hy']; decide
      · rw [hRH_high _ (List.getElem_mem _) x hx, hRL_low _ (List.getElem_mem _) y hy']; decide
  have hsp_R : splitRuns R.flatten = R :=
    splitRuns_of_alt R hR_ne
      (fun u hu x hx y hy => by rcases hR_const u hu with h | h <;> rw [h x hx, h y hy])
      hR_alt
  have hadj_R : OMA.S_oeis_a177316.adjOk R.flatten := by
    rw [adjOk_flatten_alt R hR_ne hR_const hR_alt]
    intro i hi
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · constructor
      · intro hlow
        cases hs : startLow with
        | false =>
          exfalso; obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (hR_ne _ (List.getElem_mem (by omega : 2 * j < R.length)))
          have h1 := hlow z hz; rw [hR_even j (by omega)] at hz; simp only [hs, Bool.false_eq_true, ↓reduceDIte] at hz
          have h2 := hRH_high _ (List.getElem_mem _) z hz; rw [h1] at h2; exact Bool.false_ne_true h2.symm
        | true =>
          rw [hR_even j (by omega), hR_odd j hi]; simp only [hs, ↓reduceDIte]
          have hjL : j < BL.length := by rw [hLlen]; rw [hR_len] at hi; cases endLow <;> simp [rL, rH, hs] at hi ⊢ <;> omega
          have hjH : j < BH.length := by rw [hHlen]; rw [hR_len] at hi; cases endLow <;> simp [rL, rH, hs] at hi ⊢ <;> omega
          have hcond : j + 1 < BL.length ∨ endLow = false := by
            cases he : endLow
            · exact Or.inr rfl
            · left; rw [hLlen]; rw [hR_len] at hi; simp [rL, rH, hs, he] at hi ⊢; omega
          have h1 := hLtl ⟨j, hjL⟩ hcond
          have h2 := hHhd ⟨j, hjH⟩ (Or.inr (by simp [hs]))
          simp only [Fin.getElem_fin] at h1 h2
          simp only [RL, RH, List.getElem_map, List.getLast?_map, List.head?_map, h1, h2]; exact ⟨rfl, rfl⟩
      · intro hhigh
        cases hs : startLow with
        | true =>
          exfalso; obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (hR_ne _ (List.getElem_mem (by omega : 2 * j < R.length)))
          have h1 := hhigh z hz; rw [hR_even j (by omega)] at hz; simp only [hs, ↓reduceDIte] at hz
          have h2 := hRL_low _ (List.getElem_mem _) z hz; rw [h1] at h2; exact Bool.false_ne_true h2
        | false =>
          rw [hR_even j (by omega), hR_odd j hi]; simp only [hs, Bool.false_eq_true, ↓reduceDIte]
          have hjH : j < BH.length := by rw [hHlen]; rw [hR_len] at hi; cases endLow <;> simp [rL, rH, hs] at hi ⊢ <;> omega
          have hjL : j < BL.length := by rw [hLlen]; rw [hR_len] at hi; cases endLow <;> simp [rL, rH, hs] at hi ⊢ <;> omega
          have hcond : j + 1 < BH.length ∨ (!endLow) = false := by
            cases he : endLow
            · left; rw [hHlen]; rw [hR_len] at hi; simp [rL, rH, hs, he] at hi ⊢; omega
            · exact Or.inr (by simp [he])
          have h1 := hHtl ⟨j, hjH⟩ hcond
          have h2 := hLhd ⟨j, hjL⟩ (Or.inr hs)
          simp only [Fin.getElem_fin] at h1 h2
          simp only [RL, RH, List.getElem_map, List.getLast?_map, List.head?_map, h1, h2]; exact ⟨rfl, rfl⟩
    · have h2j : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
      constructor
      · intro hlow
        cases hs : startLow with
        | true =>
          exfalso; obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (hR_ne _ (List.getElem_mem (by omega : 2 * j + 1 < R.length)))
          have h1 := hlow z hz; rw [hR_odd j (by omega)] at hz; simp only [hs, ↓reduceDIte] at hz
          have h2 := hRH_high _ (List.getElem_mem _) z hz; rw [h1] at h2; exact Bool.false_ne_true h2.symm
        | false =>
          rw [hR_odd j (by omega)]
          have hget2 : R[2 * j + 1 + 1] = R[2 * (j + 1)]'(by omega) := by congr 1
          rw [hget2, hR_even (j + 1) (by omega)]; simp only [hs, Bool.false_eq_true, ↓reduceDIte]
          have hjL : j < BL.length := by rw [hLlen]; rw [hR_len] at hi; cases endLow <;> simp [rL, rH, hs] at hi ⊢ <;> omega
          have hjH : j + 1 < BH.length := by rw [hHlen]; rw [hR_len] at hi; cases endLow <;> simp [rL, rH, hs] at hi ⊢ <;> omega
          have hcond : j + 1 < BL.length ∨ endLow = false := by
            cases he : endLow
            · exact Or.inr rfl
            · left; rw [hLlen]; rw [hR_len] at hi; simp [rL, rH, hs, he] at hi ⊢; omega
          have h1 := hLtl ⟨j, hjL⟩ hcond
          have h2 := hHhd ⟨j + 1, hjH⟩ (Or.inl (by dsimp; omega))
          simp only [Fin.getElem_fin] at h1 h2
          simp only [RL, RH, List.getElem_map, List.getLast?_map, List.head?_map, h1, h2]; exact ⟨rfl, rfl⟩
      · intro hhigh
        cases hs : startLow with
        | false =>
          exfalso; obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (hR_ne _ (List.getElem_mem (by omega : 2 * j + 1 < R.length)))
          have h1 := hhigh z hz; rw [hR_odd j (by omega)] at hz; simp only [hs, Bool.false_eq_true, ↓reduceDIte] at hz
          have h2 := hRL_low _ (List.getElem_mem _) z hz; rw [h1] at h2; exact Bool.false_ne_true h2
        | true =>
          rw [hR_odd j (by omega)]
          have hget2 : R[2 * j + 1 + 1] = R[2 * (j + 1)]'(by omega) := by congr 1
          rw [hget2, hR_even (j + 1) (by omega)]; simp only [hs, ↓reduceDIte]
          have hjH : j < BH.length := by rw [hHlen]; rw [hR_len] at hi; cases endLow <;> simp [rL, rH, hs] at hi ⊢ <;> omega
          have hjL : j + 1 < BL.length := by rw [hLlen]; rw [hR_len] at hi; cases endLow <;> simp [rL, rH, hs] at hi ⊢ <;> omega
          have hcond : j + 1 < BH.length ∨ (!endLow) = false := by
            cases he : endLow
            · left; rw [hHlen]; rw [hR_len] at hi; simp [rL, rH, hs, he] at hi ⊢; omega
            · exact Or.inr (by simp [he])
          have h1 := hHtl ⟨j, hjH⟩ hcond
          have h2 := hLhd ⟨j + 1, hjL⟩ (Or.inl (by dsimp; omega))
          simp only [Fin.getElem_fin] at h1 h2
          simp only [RL, RH, List.getElem_map, List.getLast?_map, List.head?_map, h1, h2]; exact ⟨rfl, rfl⟩
  have hct_R : ∀ v : Fin 4, R.flatten.count v = n := by
    intro v
    have htot : R.flatten.count v = RL.flatten.count v + RH.flatten.count v := by
      cases startLow <;> simp only [R, ↓reduceIte, Bool.false_eq_true, count_interleave] <;> omega
    rw [htot]
    fin_cases v
    · change RL.flatten.count 0 + RH.flatten.count 0 = n
      have h1 : RL.flatten.count 0 = BL.flatten.count false := build_count BL lowToFin4 lowToFin4_inj false
      have h2 : RH.flatten.count 0 = 0 := build_count_other BH highToFin4 0 (fun b => by cases b <;> decide)
      rw [h1, h2, hLf, add_zero]
    · change RL.flatten.count 1 + RH.flatten.count 1 = n
      have h1 : RL.flatten.count 1 = BL.flatten.count true := build_count BL lowToFin4 lowToFin4_inj true
      have h2 : RH.flatten.count 1 = 0 := build_count_other BH highToFin4 1 (fun b => by cases b <;> decide)
      rw [h1, h2, hLt, add_zero]
    · change RL.flatten.count 2 + RH.flatten.count 2 = n
      have h1 : RL.flatten.count 2 = 0 := build_count_other BL lowToFin4 2 (fun b => by cases b <;> decide)
      have h2 : RH.flatten.count 2 = BH.flatten.count true := build_count BH highToFin4 highToFin4_inj true
      rw [h1, h2, hHt, zero_add]
    · change RL.flatten.count 3 + RH.flatten.count 3 = n
      have h1 : RL.flatten.count 3 = 0 := build_count_other BL lowToFin4 3 (fun b => by cases b <;> decide)
      have h2 : RH.flatten.count 3 = BH.flatten.count false := build_count BH highToFin4 highToFin4_inj false
      rw [h1, h2, hHf, zero_add]
  have hlen_R : R.flatten.length = 4 * n := by
    have hsum_ct : ∀ L : List (Fin 4), L.length = ∑ v : Fin 4, L.count v := by
      intro L; induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.length_cons, List.count_cons, Finset.sum_add_distrib, ← ih]
        have : (∑ v : Fin 4, if (x == v) = true then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro v _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        omega
    rw [hsum_ct]; simp [hct_R]
  have hRne0 : R ≠ [] := by
    intro h; rw [h] at hR_len; cases startLow <;> cases endLow <;> simp [rL, rH] at hR_len <;> omega
  have hhd_R : ∃ x, R.flatten.head? = some x ∧ isLow x = startLow := by
    have h0lt : 0 < R.length := List.length_pos_of_ne_nil hRne0
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (show R[0].head? ≠ none by simp [hR_ne _ (List.getElem_mem h0lt)])
    have hflat_hd : R.flatten.head? = R[0].head? := by
      obtain ⟨u, us, hRc⟩ := List.exists_cons_of_ne_nil hRne0
      have hget0 : R[0]'h0lt = u := by simp [hRc]
      rw [hget0, hRc]
      cases hu : u with
      | nil => exact absurd hu (hR_ne u (by rw [hRc]; simp))
      | cons _ _ => rfl
    refine ⟨x, by rw [hflat_hd, hx], ?_⟩
    have hxmem : x ∈ R[0] := List.mem_of_head? hx
    rw [hR_even 0 h0lt] at hxmem
    cases hs : startLow <;> simp only [hs, ↓reduceDIte, Bool.false_eq_true] at hxmem
    · exact hRH_high _ (List.getElem_mem _) x hxmem
    · exact hRL_low _ (List.getElem_mem _) x hxmem
  have hlt_R : ∃ y, R.flatten.getLast? = some y ∧ isLow y = endLow := by
    have h0lt : 0 < R.length := List.length_pos_of_ne_nil hRne0
    have hlt_len : R.length - 1 < R.length := by omega
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (show R[R.length - 1].getLast? ≠ none by simp [hR_ne _ (List.getElem_mem hlt_len)])
    have hflat_tl : R.flatten.getLast? = R[R.length - 1].getLast? := by
      have hdrop := List.dropLast_append_getLast hRne0
      have hgl : R[R.length - 1] = R.getLast hRne0 := (List.getLast_eq_getElem hRne0).symm
      rw [hgl]; conv_lhs => rw [← hdrop]
      rw [List.flatten_append, List.flatten_singleton, List.getLast?_append_of_ne_nil _ (hR_ne _ (List.getLast_mem hRne0))]
    refine ⟨y, by rw [hflat_tl, hy], ?_⟩
    have hymem : y ∈ R[R.length - 1] := List.mem_of_getLast? hy
    cases hs : startLow <;> cases he : endLow
    · have hev : R.length - 1 = 2 * r := by simp [hR_len, rL, rH, hs, he]; omega
      have hymem' : y ∈ R[2 * r]'(by omega) := by simpa [hev] using hymem
      rw [hR_even r (by omega)] at hymem'; simp only [hs, Bool.false_eq_true, ↓reduceDIte] at hymem'
      exact hRH_high _ (List.getElem_mem _) y hymem'
    · have hodd : R.length - 1 = 2 * (r - 1) + 1 := by simp [hR_len, rL, rH, hs, he]; omega
      have hymem' : y ∈ R[2 * (r - 1) + 1]'(by omega) := by simpa [hodd] using hymem
      rw [hR_odd (r - 1) (by omega)] at hymem'; simp only [hs, Bool.false_eq_true, ↓reduceDIte] at hymem'
      exact hRL_low _ (List.getElem_mem _) y hymem'
    · have hodd : R.length - 1 = 2 * (r - 1) + 1 := by simp [hR_len, rL, rH, hs, he]; omega
      have hymem' : y ∈ R[2 * (r - 1) + 1]'(by omega) := by simpa [hodd] using hymem
      rw [hR_odd (r - 1) (by omega)] at hymem'; simp only [hs, ↓reduceDIte] at hymem'
      exact hRH_high _ (List.getElem_mem _) y hymem'
    · have hev : R.length - 1 = 2 * r := by simp [hR_len, rL, rH, hs, he]; omega
      have hymem' : y ∈ R[2 * r]'(by omega) := by simpa [hev] using hymem
      rw [hR_even r (by omega)] at hymem'; simp only [hs, ↓reduceDIte] at hymem'
      exact hRL_low _ (List.getElem_mem _) y hymem'
  have hodds_R : (odds (splitRuns R.flatten)).length = r := by
    rw [hsp_R]
    cases hs : startLow with
    | true =>
      simp only [R, hs, ↓reduceIte]
      rw [odds_interleave RL RH (by simpa [hs] using hlen_pair), hRH_len]
      cases endLow <;> simp [rH, hs]
    | false =>
      simp only [R, hs, ↓reduceIte, Bool.false_eq_true]
      rw [odds_interleave RH RL (by simpa [hs] using hlen_pair), hRL_len]
      cases endLow <;> simp [rL, hs]
  refine ⟨⟨⟨hlen_R, hct_R, hadj_R⟩, hhd_R, hlt_R, hodds_R⟩, ?_⟩
  change toPair startLow R.flatten = (BL, BH)
  dsimp only [toPair]
  rw [hsp_R]
  cases hs : startLow with
  | true =>
    simp only [R, hs, ↓reduceIte]
    rw [evens_interleave RL RH (by simpa [hs] using hlen_pair),
      odds_interleave RL RH (by simpa [hs] using hlen_pair)]
    apply Prod.ext
    · simp only [RL, List.map_map]; exact list_map_id_of_mem fun b _ => unpack_inv_low b
    · simp only [RH, List.map_map]; exact list_map_id_of_mem fun b _ => unpack_inv_high b
  | false =>
    simp only [R, hs, ↓reduceIte, Bool.false_eq_true]
    rw [evens_interleave RH RL (by simpa [hs] using hlen_pair),
      odds_interleave RH RL (by simpa [hs] using hlen_pair)]
    apply Prod.ext
    · simp only [RL, List.map_map]; exact list_map_id_of_mem fun b _ => unpack_inv_low b
    · simp only [RH, List.map_map]; exact list_map_id_of_mem fun b _ => unpack_inv_high b

private lemma valid4Case_ncard (n : ℕ) (hn : 1 ≤ n) (startLow endLow : Bool) (r : ℕ) :
    (Valid4Case n startLow endLow r).ncard =
      let rL := if startLow && endLow then r + 1 else r
      let rH := if (!startLow) && (!endLow) then r + 1 else r
      if 1 ≤ r ∧ rL ≤ n ∧ rH ≤ n then
        (HalfBlock startLow endLow n rL).ncard * (HalfBlock (!startLow) (!endLow) n rH).ncard
      else 0 := by
  dsimp only
  set rL := if startLow && endLow then r + 1 else r
  set rH := if (!startLow) && (!endLow) then r + 1 else r
  by_cases hcond : 1 ≤ r ∧ rL ≤ n ∧ rH ≤ n
  · rw [if_pos hcond, ← Set.ncard_prod]
    exact Set.ncard_congr (fun l _ => toPair startLow l)
      (fun l hl => (valid4Case_toPair_mem hn hl).1)
      (fun l₁ l₂ h₁ h₂ heq => by
        rw [← valid4Case_fromPair_toPair h₁, ← valid4Case_fromPair_toPair h₂, heq])
      (fun p hp => ⟨fromPair startLow p, (valid4Case_toPair_fromPair hcond.1 p hp).1,
        (valid4Case_toPair_fromPair hcond.1 p hp).2⟩)
  · rw [if_neg hcond]
    have hempty : Valid4Case n startLow endLow r = ∅ := by
      ext l
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hl
      exact hcond (valid4Case_toPair_mem hn hl).2
    rw [hempty, Set.ncard_empty]

-- Part 6: Algebraic binomial identity closing the sum

private def fTerm (n k : ℕ) : ℕ :=
  Nat.choose (n - 1) k * Nat.choose (n + k) k

private lemma fTerm_add_eq (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    (if k = 0 then 0 else fTerm n (k - 1)) + fTerm n k =
      Nat.choose n k * Nat.choose (n + k - 1) k := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [fTerm]
  · simp only [hk0, ↓reduceIte, fTerm]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hsub : m + 1 + (j + 1) - 1 = m + 1 + j := by omega
    rw [hsub]
    -- Multiply both sides by (m + 1) ^ 2 and verify by exact choose identities
    have hsucc_choose : ∀ a b : ℕ, (a + 1) * Nat.choose a b = (b + 1) * Nat.choose (a + 1) (b + 1) := by
      intro a
      induction a with
      | zero =>
        intro b
        cases b with
        | zero => simp
        | succ b =>
          simp only [Nat.choose_zero_succ, mul_zero]
          rw [Nat.choose_eq_zero_of_lt (by omega : 1 < b + 1 + 1), mul_zero]
      | succ a iha =>
        intro b
        cases b with
        | zero => simp
        | succ b =>
          rw [Nat.choose_succ_succ a b, Nat.choose_succ_succ (a + 1) (b + 1)]
          have h1' := iha b
          have h2' := iha (b + 1)
          have hpas := Nat.choose_succ_succ a b
          simp only [Nat.succ_eq_add_one] at h1' h2' hpas ⊢
          linarith
    have h1 : (m + 1) * Nat.choose m j = (j + 1) * Nat.choose (m + 1) (j + 1) := hsucc_choose m j
    have h2 : (m + 1) * Nat.choose (m + 1 + j) j = (j + 1) * Nat.choose (m + 1 + j) (j + 1) := by
      have := Nat.choose_succ_right_eq (m + 1 + j) j
      have hsub2 : m + 1 + j - j = m + 1 := by omega
      rw [hsub2] at this
      linarith
    have h3 : (m + 1) * Nat.choose m (j + 1) = (m - j) * Nat.choose (m + 1) (j + 1) := by
      have hpas : Nat.choose (m + 1) (j + 1) = Nat.choose m j + Nat.choose m (j + 1) :=
        Nat.choose_succ_succ m j
      have hz1 : ((m + 1 : ℤ) * (Nat.choose m j : ℤ)) = (j + 1 : ℤ) * (Nat.choose (m + 1) (j + 1) : ℤ) := by
        exact_mod_cast h1
      have hzpas : (Nat.choose (m + 1) (j + 1) : ℤ) = (Nat.choose m j : ℤ) + (Nat.choose m (j + 1) : ℤ) := by
        exact_mod_cast hpas
      have hz3 : ((m + 1 : ℤ) * (Nat.choose m (j + 1) : ℤ)) =
          ((m - j : ℕ) : ℤ) * (Nat.choose (m + 1) (j + 1) : ℤ) := by
        have hmj : ((m - j : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) := by omega
        rw [hmj]
        nlinarith
      exact_mod_cast hz3
    have h4 : (m + 1) * Nat.choose (m + 1 + (j + 1)) (j + 1) =
        (m + j + 2) * Nat.choose (m + 1 + j) (j + 1) := by
      have heq : m + 1 + (j + 1) = (m + 1 + j) + 1 := by omega
      rw [heq, Nat.choose_succ_succ]
      have hz2 : ((m + 1 : ℤ) * (Nat.choose (m + 1 + j) j : ℤ)) =
          (j + 1 : ℤ) * (Nat.choose (m + 1 + j) (j + 1) : ℤ) := by exact_mod_cast h2
      have hz4 : ((m + 1 : ℤ) * ((Nat.choose (m + 1 + j) j : ℤ) + (Nat.choose (m + 1 + j) (j + 1) : ℤ))) =
          ((m + j + 2 : ℤ) * (Nat.choose (m + 1 + j) (j + 1) : ℤ)) := by linarith
      exact_mod_cast hz4
    have hmul : ((m + 1) * (m + 1)) *
        (Nat.choose m j * Nat.choose (m + 1 + j) j +
          Nat.choose m (j + 1) * Nat.choose (m + 1 + (j + 1)) (j + 1)) =
        ((m + 1) * (m + 1)) * (Nat.choose (m + 1) (j + 1) * Nat.choose (m + 1 + j) (j + 1)) := by
      have hz1 : ((m + 1 : ℤ) * (Nat.choose m j : ℤ)) = (j + 1 : ℤ) * (Nat.choose (m + 1) (j + 1) : ℤ) := by
        exact_mod_cast h1
      have hz2 : ((m + 1 : ℤ) * (Nat.choose (m + 1 + j) j : ℤ)) =
          (j + 1 : ℤ) * (Nat.choose (m + 1 + j) (j + 1) : ℤ) := by exact_mod_cast h2
      have hz3 : ((m + 1 : ℤ) * (Nat.choose m (j + 1) : ℤ)) =
          ((m - j : ℕ) : ℤ) * (Nat.choose (m + 1) (j + 1) : ℤ) := by exact_mod_cast h3
      have hz4 : ((m + 1 : ℤ) * (Nat.choose (m + 1 + (j + 1)) (j + 1) : ℤ)) =
          (m + j + 2 : ℤ) * (Nat.choose (m + 1 + j) (j + 1) : ℤ) := by exact_mod_cast h4
      have hmj : ((m - j : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) := by omega
      rw [hmj] at hz3
      have hzgoal : (((m + 1 : ℤ) * (m + 1 : ℤ)) *
          ((Nat.choose m j : ℤ) * (Nat.choose (m + 1 + j) j : ℤ) +
            (Nat.choose m (j + 1) : ℤ) * (Nat.choose (m + 1 + (j + 1)) (j + 1) : ℤ))) =
          ((m + 1 : ℤ) * (m + 1 : ℤ)) *
            ((Nat.choose (m + 1) (j + 1) : ℤ) * (Nat.choose (m + 1 + j) (j + 1) : ℤ)) := by
        calc (((m + 1 : ℤ) * (m + 1 : ℤ)) *
              ((Nat.choose m j : ℤ) * (Nat.choose (m + 1 + j) j : ℤ) +
                (Nat.choose m (j + 1) : ℤ) * (Nat.choose (m + 1 + (j + 1)) (j + 1) : ℤ)))
            = ((m + 1 : ℤ) * (Nat.choose m j : ℤ)) * ((m + 1 : ℤ) * (Nat.choose (m + 1 + j) j : ℤ)) +
              ((m + 1 : ℤ) * (Nat.choose m (j + 1) : ℤ)) * ((m + 1 : ℤ) * (Nat.choose (m + 1 + (j + 1)) (j + 1) : ℤ)) := by ring
          _ = ((j + 1 : ℤ) * (Nat.choose (m + 1) (j + 1) : ℤ)) * ((j + 1 : ℤ) * (Nat.choose (m + 1 + j) (j + 1) : ℤ)) +
              (((m : ℤ) - (j : ℤ)) * (Nat.choose (m + 1) (j + 1) : ℤ)) * ((m + j + 2 : ℤ) * (Nat.choose (m + 1 + j) (j + 1) : ℤ)) := by
              rw [hz1, hz2, hz3, hz4]
          _ = ((m + 1 : ℤ) * (m + 1 : ℤ)) *
              ((Nat.choose (m + 1) (j + 1) : ℤ) * (Nat.choose (m + 1 + j) (j + 1) : ℤ)) := by ring
      exact_mod_cast hzgoal
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (m + 1) * (m + 1)) hmul

private lemma sum_squares_fTerm (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1), (Nat.choose n k) ^ 2 * (Nat.choose (n + k - 1) k) ^ 2 =
      2 * (∑ k ∈ range n, (fTerm n k) ^ 2) +
      2 * (∑ k ∈ range (n - 1), fTerm n k * fTerm n (k + 1)) := by
  have h1 : (∑ k ∈ range (n + 1), (Nat.choose n k) ^ 2 * (Nat.choose (n + k - 1) k) ^ 2) =
      ∑ k ∈ range (n + 1), ((if k = 0 then 0 else fTerm n (k - 1)) + fTerm n k) ^ 2 := by
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [fTerm_add_eq n k hn hkn]
    ring
  rw [h1]
  have hexp : ∀ k : ℕ, ((if k = 0 then 0 else fTerm n (k - 1)) + fTerm n k) ^ 2 =
      (if k = 0 then 0 else (fTerm n (k - 1)) ^ 2) + (fTerm n k) ^ 2 +
      2 * ((if k = 0 then 0 else fTerm n (k - 1)) * fTerm n k) := by
    intro k; split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfn : fTerm n n = 0 := by
    simp [fTerm, Nat.choose_eq_zero_of_lt (by omega : n - 1 < n)]
  have hs1 : (∑ k ∈ range (n + 1), if k = 0 then 0 else (fTerm n (k - 1)) ^ 2) =
      ∑ k ∈ range n, (fTerm n k) ^ 2 := by
    rw [Finset.sum_range_succ']
    simp
  have hs2 : (∑ k ∈ range (n + 1), (fTerm n k) ^ 2) = ∑ k ∈ range n, (fTerm n k) ^ 2 := by
    rw [Finset.sum_range_succ, hfn]
    simp
  have hs3 : (∑ k ∈ range (n + 1), (if k = 0 then 0 else fTerm n (k - 1)) * fTerm n k) =
      ∑ k ∈ range (n - 1), fTerm n k * fTerm n (k + 1) := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel]
    have hfn' : fTerm (m + 1) (m + 1) = 0 := hfn
    rw [hfn', mul_zero, add_zero]
  rw [hs1, hs2, hs3]
  ring

private lemma ncard_biUnion_finset {α β : Type*} (s : Finset α) (f : α → Set β)
    (hdisj : Set.PairwiseDisjoint (s : Set α) f) (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ (s : Set α), f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    have hdisj' : Disjoint (f a) (⋃ b ∈ (s : Set α), f b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      have hne : a ≠ b := fun h => ha (h ▸ hb)
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) hne
    have hfin_a : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfin_s : (⋃ b ∈ (s : Set α), f b).Finite :=
      (Finset.finite_toSet s).biUnion fun b hb => hfin b (Finset.mem_insert_of_mem hb)
    rw [Set.ncard_union_eq hdisj' hfin_a hfin_s]
    congr 1
    exact ih (hdisj.subset (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)))
      (fun b hb => hfin b (Finset.mem_insert_of_mem hb))

private lemma main_pos (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a177316.a177316 n =
      ∑ k ∈ range (n + 1), (Nat.choose n k) ^ 2 * (Nat.choose (n + k - 1) k) ^ 2 := by
  rw [a177316_eq_ncard_valid4 n, sum_squares_fTerm n hn]
  -- Partition Valid4 n by (startLow, endLow) ∈ Bool × Bool and r ∈ range (4 * n + 1)
  let P : Finset ((Bool × Bool) × ℕ) := (Finset.univ : Finset (Bool × Bool)) ×ˢ range (4 * n + 1)
  have hpart : Valid4 n =
      ⋃ p ∈ (P : Set ((Bool × Bool) × ℕ)),
        Valid4Case n p.1.1 p.1.2 p.2 := by
    ext l
    simp only [Set.mem_iUnion, P, Finset.mem_coe, Finset.mem_product, Finset.mem_univ,
      mem_range, true_and, Valid4Case, Set.mem_setOf_eq]
    constructor
    · intro hl
      have hlne : l ≠ [] := by intro h; rw [h] at hl; have := hl.1; simp at this; omega
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (show l.head? ≠ none by simp [hlne])
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (show l.getLast? ≠ none by simp [hlne])
      have hrodd_le : (odds (splitRuns l)).length ≤ 4 * n := by
        have hlen_sub : ∀ R : List (List (Fin 4)), (∀ u ∈ R, u ≠ []) → R.length ≤ R.flatten.length := by
          intro R hR
          induction R with
          | nil => simp
          | cons u us ih =>
            have hu : 1 ≤ u.length := List.length_pos_of_ne_nil (hR u (by simp))
            have hus := ih (fun w hw => hR w (by simp [hw]))
            simp only [List.length_cons, List.flatten_cons, List.length_append]
            omega
        have h1 := hlen_sub (splitRuns l) (splitRuns_ne_nil_mem l)
        rw [splitRuns_flatten, hl.1] at h1
        have h2 : (evens (splitRuns l)).length + (odds (splitRuns l)).length = (splitRuns l).length := by
          rw [← interleave_length, interleave_evens_odds]
        omega
      exact ⟨((isLow x, isLow y), (odds (splitRuns l)).length), by omega, hl, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, _, hl, _⟩; exact hl
  have hdisj : Set.PairwiseDisjoint
      (P : Set ((Bool × Bool) × ℕ))
      (fun p => Valid4Case n p.1.1 p.1.2 p.2) := by
    rintro ⟨⟨s₁, e₁⟩, r₁⟩ _ ⟨⟨s₂, e₂⟩, r₂⟩ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro l hl₁ hl₂
    obtain ⟨_, ⟨x₁, hx₁, hs₁⟩, ⟨y₁, hy₁, he₁⟩, hr₁⟩ := hl₁
    obtain ⟨_, ⟨x₂, hx₂, hs₂⟩, ⟨y₂, hy₂, he₂⟩, hr₂⟩ := hl₂
    rw [hx₁] at hx₂; simp at hx₂; subst hx₂
    rw [hy₁] at hy₂; simp at hy₂; subst hy₂
    exact hne (Prod.ext (Prod.ext (hs₁.symm.trans hs₂) (he₁.symm.trans he₂)) (hr₁.symm.trans hr₂))
  have hfin : ∀ p ∈ P,
      (Valid4Case n p.1.1 p.1.2 p.2).Finite :=
    fun _ _ => (valid4_finite n).subset (fun _ h => h.1)
  rw [hpart, ncard_biUnion_finset P _ hdisj hfin, Finset.sum_product]
  have h4bool : (∑ b : Bool × Bool, ∑ r ∈ range (4 * n + 1), (Valid4Case n b.1 b.2 r).ncard) =
      (∑ r ∈ range (4 * n + 1), (Valid4Case n true false r).ncard) +
      (∑ r ∈ range (4 * n + 1), (Valid4Case n false true r).ncard) +
      (∑ r ∈ range (4 * n + 1), (Valid4Case n true true r).ncard) +
      (∑ r ∈ range (4 * n + 1), (Valid4Case n false false r).ncard) := by
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_bool]
    ring
  rw [h4bool]
  have htf : (∑ r ∈ range (4 * n + 1), (Valid4Case n true false r).ncard) =
      ∑ k ∈ range n, (fTerm n k) ^ 2 := by
    have hfilt : (∑ r ∈ range (4 * n + 1), (Valid4Case n true false r).ncard) =
        ∑ r ∈ (range (4 * n + 1)).filter (fun r => 1 ≤ r ∧ r ≤ n), (Valid4Case n true false r).ncard := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [valid4Case_ncard n hn true false r]
      simp only [Bool.and_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, and_self]
      split_ifs <;> rfl
    rw [hfilt]
    refine Finset.sum_bij (fun r _ => n - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [mem_filter, mem_range] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ heq; simp only [mem_filter, mem_range] at hr₁ hr₂; omega
    · intro k hk; simp only [mem_range] at hk
      exact ⟨n - k, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro r hr
      simp only [mem_filter, mem_range] at hr
      rw [valid4Case_ncard n hn true false r]
      simp only [Bool.and_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
        hr.2.1, hr.2.2, and_self]
      rw [halfBlock_ncard true false n r hr.2.1 hr.2.2,
        halfBlock_ncard false true n r hr.2.1 hr.2.2]
      have hs1 : n - r + 1 + 0 ≠ 0 := by omega
      have hs2 : n - r + 0 + 1 ≠ 0 := by omega
      simp only [↓reduceIte, Bool.false_eq_true, hs1, hs2]
      have hsym : Nat.choose (n - 1) (r - 1) = Nat.choose (n - 1) (n - r) := by
        have := Nat.choose_symm (by omega : r - 1 ≤ n - 1)
        have hsub : n - 1 - (r - 1) = n - r := by omega
        rw [hsub] at this
        exact this.symm
      have he1 : n + (n - r + 1 + 0) - 1 = n + (n - r) := by omega
      have he2 : n - r + 1 + 0 - 1 = n - r := by omega
      rw [hsym, he1, he2]
      simp [fTerm, sq]
  have hft : (∑ r ∈ range (4 * n + 1), (Valid4Case n false true r).ncard) =
      ∑ k ∈ range n, (fTerm n k) ^ 2 := by
    have hfilt : (∑ r ∈ range (4 * n + 1), (Valid4Case n false true r).ncard) =
        ∑ r ∈ (range (4 * n + 1)).filter (fun r => 1 ≤ r ∧ r ≤ n), (Valid4Case n false true r).ncard := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [valid4Case_ncard n hn false true r]
      simp only [Bool.false_and, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, and_self]
      split_ifs <;> rfl
    rw [hfilt]
    refine Finset.sum_bij (fun r _ => n - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [mem_filter, mem_range] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ heq; simp only [mem_filter, mem_range] at hr₁ hr₂; omega
    · intro k hk; simp only [mem_range] at hk
      exact ⟨n - k, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro r hr
      simp only [mem_filter, mem_range] at hr
      rw [valid4Case_ncard n hn false true r]
      simp only [Bool.false_and, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        hr.2.1, hr.2.2, and_self]
      rw [halfBlock_ncard false true n r hr.2.1 hr.2.2,
        halfBlock_ncard true false n r hr.2.1 hr.2.2]
      have hs1 : n - r + 1 + 0 ≠ 0 := by omega
      have hs2 : n - r + 0 + 1 ≠ 0 := by omega
      simp only [↓reduceIte, Bool.false_eq_true, hs1, hs2]
      have hsym : Nat.choose (n - 1) (r - 1) = Nat.choose (n - 1) (n - r) := by
        have := Nat.choose_symm (by omega : r - 1 ≤ n - 1)
        have hsub : n - 1 - (r - 1) = n - r := by omega
        rw [hsub] at this
        exact this.symm
      have he1 : n + (n - r + 1 + 0) - 1 = n + (n - r) := by omega
      have he2 : n - r + 1 + 0 - 1 = n - r := by omega
      rw [hsym, he1, he2]
      simp [fTerm, sq]
  have htt : (∑ r ∈ range (4 * n + 1), (Valid4Case n true true r).ncard) =
      ∑ k ∈ range (n - 1), fTerm n k * fTerm n (k + 1) := by
    have hfilt : (∑ r ∈ range (4 * n + 1), (Valid4Case n true true r).ncard) =
        ∑ r ∈ (range (4 * n + 1)).filter (fun r => 1 ≤ r ∧ r + 1 ≤ n), (Valid4Case n true true r).ncard := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [valid4Case_ncard n hn true true r]
      simp only [Bool.and_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      by_cases h : 1 ≤ r ∧ r + 1 ≤ n
      · rw [if_pos ⟨h.1, h.2, by omega⟩, if_pos h]
      · have hnot : ¬ (1 ≤ r ∧ r + 1 ≤ n ∧ r ≤ n) := by omega
        rw [if_neg hnot, if_neg h]
    rw [hfilt]
    refine Finset.sum_bij (fun r _ => n - 1 - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [mem_filter, mem_range] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ heq; simp only [mem_filter, mem_range] at hr₁ hr₂; omega
    · intro k hk; simp only [mem_range] at hk
      exact ⟨n - 1 - k, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro r hr
      simp only [mem_filter, mem_range] at hr
      rw [valid4Case_ncard n hn true true r]
      simp only [Bool.and_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos ⟨hr.2.1, hr.2.2, by omega⟩]
      rw [halfBlock_ncard true true n (r + 1) (by omega) hr.2.2,
        halfBlock_ncard false false n r hr.2.1 (by omega)]
      have hs1 : n - (r + 1) + 1 + 1 ≠ 0 := by omega
      have hs2 : n - r + 0 + 0 ≠ 0 := by omega
      simp only [↓reduceIte, Bool.false_eq_true, hs1, hs2, Nat.add_sub_cancel]
      have hsym1 : Nat.choose (n - 1) r = Nat.choose (n - 1) (n - 1 - r) := by
        exact (Nat.choose_symm (by omega : r ≤ n - 1)).symm
      have hsym2 : Nat.choose (n - 1) (r - 1) = Nat.choose (n - 1) (n - 1 - r + 1) := by
        have := Nat.choose_symm (by omega : r - 1 ≤ n - 1)
        have hsub : n - 1 - (r - 1) = n - 1 - r + 1 := by omega
        rw [hsub] at this
        exact this.symm
      have he1 : n + (n - (r + 1) + 1 + 1) - 1 = n + (n - 1 - r + 1) := by omega
      have he2 : n - (r + 1) + 1 = n - 1 - r + 1 := by omega
      have he3 : n + (n - r + 0 + 0) - 1 = n + (n - 1 - r) := by omega
      have he4 : n - r + 0 + 0 - 1 = n - 1 - r := by omega
      rw [hsym1, hsym2, he1, he2, he3, he4]
      simp only [fTerm]
      ring
  have hff : (∑ r ∈ range (4 * n + 1), (Valid4Case n false false r).ncard) =
      ∑ k ∈ range (n - 1), fTerm n k * fTerm n (k + 1) := by
    have hfilt : (∑ r ∈ range (4 * n + 1), (Valid4Case n false false r).ncard) =
        ∑ r ∈ (range (4 * n + 1)).filter (fun r => 1 ≤ r ∧ r + 1 ≤ n), (Valid4Case n false false r).ncard := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [valid4Case_ncard n hn false false r]
      simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      by_cases h : 1 ≤ r ∧ r + 1 ≤ n
      · rw [if_pos ⟨h.1, by omega, h.2⟩, if_pos h]
      · have hnot : ¬ (1 ≤ r ∧ r ≤ n ∧ r + 1 ≤ n) := by omega
        rw [if_neg hnot, if_neg h]
    rw [hfilt]
    refine Finset.sum_bij (fun r _ => n - 1 - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [mem_filter, mem_range] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ heq; simp only [mem_filter, mem_range] at hr₁ hr₂; omega
    · intro k hk; simp only [mem_range] at hk
      exact ⟨n - 1 - k, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro r hr
      simp only [mem_filter, mem_range] at hr
      rw [valid4Case_ncard n hn false false r]
      simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos ⟨hr.2.1, by omega, hr.2.2⟩]
      rw [halfBlock_ncard false false n r hr.2.1 (by omega),
        halfBlock_ncard true true n (r + 1) (by omega) hr.2.2]
      have hs1 : n - (r + 1) + 1 + 1 ≠ 0 := by omega
      have hs2 : n - r + 0 + 0 ≠ 0 := by omega
      simp only [↓reduceIte, Bool.false_eq_true, hs1, hs2, Nat.add_sub_cancel]
      have hsym1 : Nat.choose (n - 1) r = Nat.choose (n - 1) (n - 1 - r) := by
        exact (Nat.choose_symm (by omega : r ≤ n - 1)).symm
      have hsym2 : Nat.choose (n - 1) (r - 1) = Nat.choose (n - 1) (n - 1 - r + 1) := by
        have := Nat.choose_symm (by omega : r - 1 ≤ n - 1)
        have hsub : n - 1 - (r - 1) = n - 1 - r + 1 := by omega
        rw [hsub] at this
        exact this.symm
      have he1 : n + (n - (r + 1) + 1 + 1) - 1 = n + (n - 1 - r + 1) := by omega
      have he2 : n - (r + 1) + 1 = n - 1 - r + 1 := by omega
      have he3 : n + (n - r + 0 + 0) - 1 = n + (n - 1 - r) := by omega
      have he4 : n - r + 0 + 0 - 1 = n - 1 - r := by omega
      rw [hsym1, hsym2, he1, he2, he3, he4]
      simp only [fTerm]
      ring
  rw [htf, hft, htt, hff]
  ring

end OMA.S_oeis_a177316_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a177316.main := by
  intro n
  cases n with
  | zero =>
    unfold OMA.S_oeis_a177316.a177316
    simp [OMA.S_oeis_a177316.countsOk, OMA.S_oeis_a177316.adjOk]
  | succ m =>
    exact OMA.S_oeis_a177316_Proof.main_pos (m + 1) (by omega)
