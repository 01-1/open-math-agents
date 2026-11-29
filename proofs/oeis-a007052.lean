import OMAStatements.S_oeis_a007052
import Mathlib

namespace Proof_oeis_a007052

open Finset OMA.S_oeis_a007052

/-!
## Shared recurrence lemma
-/

lemma eq_sequence_of_step {f : ℕ → ℕ}
    (h0 : f 0 = 1)
    (hstep : ∀ n, f (n + 1) = 3 * f n + ∑ m ∈ Finset.range n, f m) :
    ∀ n, f n = sequence n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact h0
    | 1 =>
      have h1 := hstep 0
      rw [h0, Finset.sum_range_zero] at h1
      change f 1 = 3
      omega
    | k + 2 =>
      have hk1 := hstep k
      have hk2 : f (k + 2) = 3 * f (k + 1) + (∑ m ∈ Finset.range k, f m) + f k := by
        simpa [Finset.sum_range_succ, add_assoc] using hstep (k + 1)
      have hrec : f (k + 2) = 4 * f (k + 1) - 2 * f k := by omega
      rw [hrec, ih (k + 1) (by omega), ih k (by omega)]
      rfl

/-!
## Part 1: Counting `consecutive n`
-/

def consecutiveOn (a n : ℕ) :=
  {w : List (Finset ℕ) // proper w ∧ covered w = Finset.Icc a (a + n)}

def shiftList (a : ℕ) (w : List (Finset ℕ)) : List (Finset ℕ) :=
  w.map (fun b => b.image (· + a))

def unshiftList (a : ℕ) (w : List (Finset ℕ)) : List (Finset ℕ) :=
  w.map (fun b => b.image (· - a))

lemma covered_shiftList (a : ℕ) : ∀ w : List (Finset ℕ),
    covered (shiftList a w) = (covered w).image (· + a)
  | [] => by simp [shiftList, covered]
  | b :: w => by
    rw [show shiftList a (b :: w) = b.image (· + a) :: shiftList a w from rfl,
      covered, covered, Finset.image_union, covered_shiftList a w]

lemma image_add_Icc (x m a : ℕ) :
    (Finset.Icc x (x + m)).image (· + a) = Finset.Icc (x + a) ((x + a) + m) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩; omega
  · intro ⟨hy1, hy2⟩
    refine ⟨y - a, ⟨by omega, by omega⟩, by omega⟩

lemma image_sub_Icc {x a : ℕ} (hax : a ≤ x) (m : ℕ) :
    (Finset.Icc x (x + m)).image (· - a) = Finset.Icc (x - a) ((x - a) + m) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩; omega
  · intro ⟨hy1, hy2⟩
    refine ⟨y + a, ⟨by omega, by omega⟩, by omega⟩

lemma proper_shiftList (a : ℕ) : ∀ w : List (Finset ℕ), proper w → proper (shiftList a w)
  | [], _ => trivial
  | b :: w, ⟨hb, hdisj, ⟨x, m, hcov⟩, hw⟩ => by
    rw [show shiftList a (b :: w) = b.image (· + a) :: shiftList a w from rfl]
    refine ⟨hb.image _, ?_, ⟨x + a, m, ?_⟩, proper_shiftList a w hw⟩
    · rw [covered_shiftList, Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨z2, hz2, hz12⟩ := Finset.mem_image.mp hy2
      have heq : z2 = z1 := by omega
      exact Finset.disjoint_left.mp hdisj hz1 (heq ▸ hz2)
    · change covered (shiftList a (b :: w)) = _
      rw [covered_shiftList, hcov, image_add_Icc]

lemma covered_unshiftList (a : ℕ) : ∀ w : List (Finset ℕ),
    covered (unshiftList a w) = (covered w).image (· - a)
  | [] => by simp [unshiftList, covered]
  | b :: w => by
    rw [show unshiftList a (b :: w) = b.image (· - a) :: unshiftList a w from rfl,
      covered, covered, Finset.image_union, covered_unshiftList a w]

lemma proper_unshiftList (a : ℕ) : ∀ w : List (Finset ℕ),
    proper w → (∀ y ∈ covered w, a ≤ y) → proper (unshiftList a w)
  | [], _, _ => trivial
  | b :: w, ⟨hb, hdisj, ⟨x, m, hcov⟩, hw⟩, hge => by
    have hge_b : ∀ y ∈ b, a ≤ y := fun y hy => hge y (Finset.mem_union_left _ hy)
    have hge_w : ∀ y ∈ covered w, a ≤ y := fun y hy => hge y (Finset.mem_union_right _ hy)
    have hax : a ≤ x := hge x (by rw [hcov]; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [show unshiftList a (b :: w) = b.image (· - a) :: unshiftList a w from rfl]
    refine ⟨hb.image _, ?_, ⟨x - a, m, ?_⟩, proper_unshiftList a w hw hge_w⟩
    · rw [covered_unshiftList, Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨z2, hz2, hz12⟩ := Finset.mem_image.mp hy2
      have h1 := hge_b z1 hz1
      have h2 := hge_w z2 hz2
      have heq : z2 = z1 := by omega
      exact Finset.disjoint_left.mp hdisj hz1 (heq ▸ hz2)
    · change covered (unshiftList a (b :: w)) = _
      rw [covered_unshiftList, hcov, image_sub_Icc hax m]

lemma unshiftList_shiftList (a : ℕ) : ∀ w : List (Finset ℕ), unshiftList a (shiftList a w) = w
  | [] => rfl
  | b :: w => by
    simp only [shiftList, unshiftList, List.map_cons, List.cons.injEq]
    refine ⟨?_, unshiftList_shiftList a w⟩
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨x + a, ⟨x, hx, rfl⟩, by omega⟩

lemma shiftList_unshiftList (a : ℕ) : ∀ w : List (Finset ℕ),
    (∀ y ∈ covered w, a ≤ y) → shiftList a (unshiftList a w) = w
  | [], _ => rfl
  | b :: w, hge => by
    have hge_b : ∀ y ∈ b, a ≤ y := fun y hy => hge y (Finset.mem_union_left _ hy)
    have hge_w : ∀ y ∈ covered w, a ≤ y := fun y hy => hge y (Finset.mem_union_right _ hy)
    simp only [shiftList, unshiftList, List.map_cons, List.cons.injEq]
    refine ⟨?_, shiftList_unshiftList a w hge_w⟩
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have := hge_b z hz
      rwa [Nat.sub_add_cancel this]
    · intro hx
      have := hge_b x hx
      exact ⟨x - a, ⟨x, hx, rfl⟩, Nat.sub_add_cancel this⟩

def equivConsecutiveOn (a n : ℕ) : consecutive n ≃ consecutiveOn a n where
  toFun x := ⟨shiftList a x.1, proper_shiftList a x.1 x.2.1, by
    rw [covered_shiftList, x.2.2]
    simpa using image_add_Icc 0 n a⟩
  invFun x := ⟨unshiftList a x.1,
    proper_unshiftList a x.1 x.2.1 (fun y hy => by rw [x.2.2] at hy; exact (Finset.mem_Icc.mp hy).1),
    by
      rw [covered_unshiftList, x.2.2]
      simpa using image_sub_Icc (le_refl a) n⟩
  left_inv x := Subtype.ext (unshiftList_shiftList a x.1)
  right_inv x := Subtype.ext (shiftList_unshiftList a x.1 (fun y hy => by
    rw [x.2.2] at hy; exact (Finset.mem_Icc.mp hy).1))

lemma Icc_eq_Icc_iff {a₁ m₁ a₂ m₂ : ℕ} :
    Finset.Icc a₁ (a₁ + m₁) = Finset.Icc a₂ (a₂ + m₂) ↔ a₁ = a₂ ∧ m₁ = m₂ := by
  constructor
  · intro h
    have ha1 : a₁ ∈ Finset.Icc a₂ (a₂ + m₂) := by rw [← h]; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have ha2 : a₂ ∈ Finset.Icc a₁ (a₁ + m₁) := by rw [h]; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hb1 : a₁ + m₁ ∈ Finset.Icc a₂ (a₂ + m₂) := by rw [← h]; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hb2 : a₂ + m₂ ∈ Finset.Icc a₁ (a₁ + m₁) := by rw [h]; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    simp only [Finset.mem_Icc] at ha1 ha2 hb1 hb2
    omega
  · rintro ⟨rfl, rfl⟩; rfl

lemma consecutive_ne_nil {n : ℕ} (x : consecutive n) : x.1 ≠ [] := by
  intro h
  have h0 : (0 : ℕ) ∈ covered x.1 := by rw [x.2.2]; simp
  rw [h] at h0
  simp [covered] at h0

lemma consecutiveOn_ne_nil {a m : ℕ} (x : consecutiveOn a m) : x.1 ≠ [] := by
  intro h
  have h0 : a ∈ covered x.1 := by rw [x.2.2]; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [h] at h0
  simp [covered] at h0

noncomputable def consecutiveDecomp (n : ℕ) :
    consecutive n → Unit ⊕ (Σ m : Fin n, Σ a : Fin (n - m.1 + 1), consecutiveOn a.1 m.1) := fun x =>
  match hw : x.1 with
  | [] => absurd hw (consecutive_ne_nil x)
  | b :: w' =>
    match hw' : w' with
    | [] => Sum.inl ()
    | b' :: w'' =>
      let hprop : proper (b :: b' :: w'') := by
        have h := x.2.1; rw [hw] at h; exact h
      let hcov : b ∪ covered (b' :: w'') = Finset.Icc 0 n := by
        have h := x.2.2; rw [hw, covered] at h; exact h
      let hb_ne := hprop.1
      let hdisj := hprop.2.1
      let hprop' := hprop.2.2.2
      let hex : ∃ a m : ℕ, covered (b' :: w'') = Finset.Icc a (a + m) := hprop'.2.2.1
      let a := Classical.choose hex
      let m := Classical.choose (Classical.choose_spec hex)
      let hcov' : covered (b' :: w'') = Finset.Icc a (a + m) :=
        Classical.choose_spec (Classical.choose_spec hex)
      let ham_le : a + m ≤ n := by
        have hmem : a + m ∈ Finset.Icc 0 n := by
          rw [← hcov]
          exact Finset.mem_union_right _ (by rw [hcov']; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        exact (Finset.mem_Icc.mp hmem).2
      let hm_lt : m < n := by
        by_contra hge
        have hmn : m = n := by omega
        have ha0 : a = 0 := by omega
        obtain ⟨y, hy⟩ := hb_ne
        have hyI : y ∈ Finset.Icc 0 n := by rw [← hcov]; exact Finset.mem_union_left _ hy
        have hyw : y ∈ covered (b' :: w'') := by rw [hcov', ha0, hmn]; simpa using hyI
        exact Finset.disjoint_left.mp hdisj hy hyw
      let ha_lt : a < n - m + 1 := by omega
      Sum.inr ⟨⟨m, hm_lt⟩, ⟨a, ha_lt⟩, ⟨b' :: w'', hprop', hcov'⟩⟩

def consecutiveBuild (n : ℕ) :
    Unit ⊕ (Σ m : Fin n, Σ a : Fin (n - m.1 + 1), consecutiveOn a.1 m.1) → consecutive n
  | Sum.inl () =>
    ⟨[Finset.Icc 0 n],
      ⟨⟨0, by simp⟩, by simp [covered], ⟨0, n, by simp [covered]⟩, trivial⟩,
      by simp [covered]⟩
  | Sum.inr ⟨m, a, ⟨w', hprop', hcov'⟩⟩ =>
    let b := Finset.Icc 0 n \ Finset.Icc a.1 (a.1 + m.1)
    have hsub : Finset.Icc a.1 (a.1 + m.1) ⊆ Finset.Icc 0 n := by
      intro y hy
      simp only [Finset.mem_Icc] at hy ⊢
      have := a.2; have := m.2; omega
    have hb_ne : b.Nonempty := by
      by_cases ha0 : 0 < a.1
      · refine ⟨0, Finset.mem_sdiff.mpr ⟨by simp, ?_⟩⟩
        simp only [Finset.mem_Icc]; omega
      · refine ⟨n, Finset.mem_sdiff.mpr ⟨by simp, ?_⟩⟩
        simp only [Finset.mem_Icc]; have := m.2; omega
    have hdisj : Disjoint b (covered w') := by
      rw [hcov']
      exact Finset.sdiff_disjoint
    have hcov : covered (b :: w') = Finset.Icc 0 n := by
      simp only [covered, hcov', b]
      exact Finset.sdiff_union_of_subset hsub
    ⟨b :: w', ⟨hb_ne, hdisj, ⟨0, n, by simpa using hcov⟩, hprop'⟩, hcov⟩

noncomputable def consecutiveEquiv (n : ℕ) :
    consecutive n ≃ Unit ⊕ (Σ m : Fin n, Σ a : Fin (n - m.1 + 1), consecutiveOn a.1 m.1) where
  toFun := consecutiveDecomp n
  invFun := consecutiveBuild n
  left_inv x := by
    obtain ⟨w, hprop, hcov⟩ := x
    match w with
    | [] => exact absurd rfl (consecutive_ne_nil ⟨[], hprop, hcov⟩)
    | b :: [] =>
      simp only [consecutiveDecomp, consecutiveBuild]
      apply Subtype.ext
      simp only [List.cons.injEq, and_true]
      simpa [covered] using hcov.symm
    | b :: b' :: w'' =>
      have hdec : ∃ (m : Fin n) (a : Fin (n - m.1 + 1)) (y : consecutiveOn a.1 m.1),
          consecutiveDecomp n ⟨b :: b' :: w'', hprop, hcov⟩ = Sum.inr ⟨m, a, y⟩ ∧
          y.1 = b' :: w'' :=
        ⟨_, _, _, rfl, rfl⟩
      obtain ⟨m, a, ⟨w', hprop', hcov'⟩, hdec, hw'⟩ := hdec
      dsimp only at hw'
      subst hw'
      rw [hdec]
      apply Subtype.ext
      dsimp only [consecutiveBuild]
      congr 1
      rw [← hcov']
      simp only [covered] at hcov
      rw [← hcov]
      exact Finset.union_sdiff_cancel_right hprop.2.1
  right_inv y := by
    rcases y with ⟨⟩ | ⟨m, a, ⟨w', hprop', hcov'⟩⟩
    · simp [consecutiveBuild, consecutiveDecomp]
    · match w' with
      | [] => exact absurd rfl (consecutiveOn_ne_nil ⟨[], hprop', hcov'⟩)
      | b' :: w'' =>
        simp only [consecutiveBuild, consecutiveDecomp, Sum.inr.injEq]
        have heq := Icc_eq_Icc_iff.mp (hcov'.symm.trans
          (Classical.choose_spec (Classical.choose_spec hprop'.2.2.1)))
        obtain ⟨ha_eq, hm_eq⟩ := heq
        cases m with
        | mk mv hmlt =>
          cases a with
          | mk av halt =>
            dsimp only at ha_eq hm_eq
            subst hm_eq
            subst ha_eq
            rfl

lemma finite_consecutive : ∀ n : ℕ, Finite (consecutive n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have : ∀ m : Fin n, ∀ a : Fin (n - m.1 + 1), Finite (consecutiveOn a.1 m.1) := fun m a =>
      have := ih m.1 m.2
      Finite.of_equiv (consecutive m.1) (equivConsecutiveOn a.1 m.1)
    exact Finite.of_equiv _ (consecutiveEquiv n).symm

lemma card_consecutive_rec (n : ℕ) :
    Nat.card (consecutive n) =
      1 + ∑ m ∈ Finset.range n, (n - m + 1) * Nat.card (consecutive m) := by
  have : ∀ m : Fin n, ∀ a : Fin (n - m.1 + 1), Finite (consecutiveOn a.1 m.1) := fun m a =>
    have := finite_consecutive m.1
    Finite.of_equiv (consecutive m.1) (equivConsecutiveOn a.1 m.1)
  rw [Nat.card_congr (consecutiveEquiv n), Nat.card_sum, Nat.card_unique, Nat.card_sigma]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun m => (n - m + 1) * Nat.card (consecutive m)) n]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Nat.card_sigma]
  have hconst : ∀ a : Fin (n - m.1 + 1), Nat.card (consecutiveOn a.1 m.1) = Nat.card (consecutive m.1) :=
    fun a => Nat.card_congr (equivConsecutiveOn a.1 m.1).symm
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma card_consecutive (n : ℕ) : Nat.card (consecutive n) = sequence n := by
  refine eq_sequence_of_step (f := fun k => Nat.card (consecutive k)) ?_ ?_ n
  · simpa using card_consecutive_rec 0
  · intro k
    have h1 := card_consecutive_rec k
    have h2 := card_consecutive_rec (k + 1)
    rw [Finset.sum_range_succ] at h2
    have hsplit : ∑ m ∈ Finset.range k, (k + 1 - m + 1) * Nat.card (consecutive m) =
        (∑ m ∈ Finset.range k, (k - m + 1) * Nat.card (consecutive m)) +
        ∑ m ∈ Finset.range k, Nat.card (consecutive m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      have : k + 1 - m + 1 = (k - m + 1) + 1 := by omega
      rw [this, add_mul, one_mul]
    rw [hsplit] at h2
    have hlast : k + 1 - k = 1 := by omega
    rw [hlast] at h2
    omega

/-!
## Part 2: Counting `restricted n`
-/

lemma restricted_val_lt {n : ℕ} (f : restricted n) (i : Fin (n + 1)) : f.1 i < n + 1 := by
  obtain ⟨b, hb⟩ := f.2.1
  have himg : Finset.univ.image f.1 = Finset.range b := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    exact hb j
  have hble : b ≤ n + 1 := by
    calc b = (Finset.range b).card := (Finset.card_range b).symm
      _ = (Finset.univ.image f.1).card := by rw [himg]
      _ ≤ (Finset.univ : Finset (Fin (n + 1))).card := Finset.card_image_le
      _ = n + 1 := by simp
  have hlt : f.1 i < b := (hb (f.1 i)).mp ⟨i, rfl⟩
  omega

lemma finite_restricted (n : ℕ) : Finite (restricted n) := by
  let emb : restricted n → (Fin (n + 1) → Fin (n + 1)) :=
    fun f i => ⟨f.1 i, restricted_val_lt f i⟩
  have hinj : Function.Injective emb := by
    intro f g h
    apply Subtype.ext
    funext i
    exact congr_arg Fin.val (congr_fun h i)
  exact Finite.of_injective emb hinj

lemma restricted_exists_zero {n : ℕ} (f : restricted n) : ∃ i : Fin (n + 1), f.1 i = 0 := by
  obtain ⟨b, hb⟩ := f.2.1
  have hb0 : 0 < b := by
    have : f.1 ⟨0, Nat.zero_lt_succ n⟩ < b := (hb _).mp ⟨⟨0, Nat.zero_lt_succ n⟩, rfl⟩
    omega
  exact (hb 0).mpr hb0

noncomputable def lastZero {n : ℕ} (f : restricted n) : Fin (n + 1) :=
  let Z := Finset.univ.filter (fun i : Fin (n + 1) => f.1 i = 0)
  have hZ : Z.Nonempty := by
    obtain ⟨i, hi⟩ := restricted_exists_zero f
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  Z.max' hZ

lemma lastZero_apply {n : ℕ} (f : restricted n) : f.1 (lastZero f) = 0 := by
  unfold lastZero
  exact (Finset.mem_filter.mp (Finset.max'_mem (Finset.univ.filter (fun i : Fin (n + 1) => f.1 i = 0)) _)).2

lemma le_lastZero_of_eq_zero {n : ℕ} (f : restricted n) {i : Fin (n + 1)} (hi : f.1 i = 0) :
    i ≤ lastZero f := by
  unfold lastZero
  exact Finset.le_max' (Finset.univ.filter (fun j : Fin (n + 1) => f.1 j = 0)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

lemma restricted_le_one_of_le_lastZero {n : ℕ} (f : restricted n) {i : Fin (n + 1)}
    (hi : i ≤ lastZero f) : f.1 i ≤ 1 := by
  by_contra hgt
  have hlt : f.1 (lastZero f) + 1 < f.1 i := by rw [lastZero_apply]; omega
  have := f.2.2 (lastZero f) i hlt
  exact not_lt_of_ge hi this

lemma restricted_pos_of_lastZero_lt {n : ℕ} (f : restricted n) {j : Fin (n + 1)}
    (hj : lastZero f < j) : 1 ≤ f.1 j := by
  by_contra h0
  have : f.1 j = 0 := by omega
  exact not_le_of_gt hj (le_lastZero_of_eq_zero f this)

abbrev PrefixChoice (p : ℕ) :=
  { c : Bool × (Fin p → Bool) // c ≠ (false, fun _ => false) }

lemma card_prefixChoice (p : ℕ) : Nat.card (PrefixChoice p) = 2 ^ (p + 1) - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    show Fintype.card {c : Bool × (Fin p → Bool) // c = (false, fun _ => false)} = 1 from Fintype.card_unique]
  simp [pow_succ']

noncomputable def restrictedDecomp (n : ℕ) (f : restricted n) :
    (Fin n → Bool) ⊕ (Σ p : Fin n, PrefixChoice p.1 × restricted (n - 1 - p.1)) :=
  let p := lastZero f
  if hp : p.1 = n then
    Sum.inl (fun i : Fin n => decide (f.1 ⟨i.1, by omega⟩ = 1))
  else by
    have hplt : p.1 < n := by have := p.2; omega
    let hasOne : Bool := decide (∃ j : Fin (n + 1), p < j ∧ f.1 j = 1)
    let bits : Fin p.1 → Bool := fun i => decide (f.1 ⟨i.1, by omega⟩ = 1)
    have hc_ne : (hasOne, bits) ≠ (false, fun _ => false) := by
      intro heq
      have h1 : hasOne = false := congr_arg Prod.fst heq
      have h2 : bits = (fun _ => false) := congr_arg Prod.snd heq
      have hno1 : ∀ j : Fin (n + 1), p < j → f.1 j ≠ 1 := by
        intro j hj hfj
        have : hasOne = true := decide_eq_true ⟨j, hj, hfj⟩
        rw [h1] at this; exact Bool.false_ne_true this
      have hno1_lt : ∀ i : Fin (n + 1), i.1 < p.1 → f.1 i ≠ 1 := by
        intro i hi hfi
        have : bits ⟨i.1, hi⟩ = true := decide_eq_true hfi
        have hb0 : bits ⟨i.1, hi⟩ = false := congr_fun h2 ⟨i.1, hi⟩
        rw [hb0] at this; exact Bool.false_ne_true this
      have hlast_gt : 2 ≤ f.1 ⟨n, Nat.lt_succ_self n⟩ := by
        have hlt_n : p < ⟨n, Nat.lt_succ_self n⟩ := Fin.mk_lt_mk.mpr hplt
        have hpos := restricted_pos_of_lastZero_lt f hlt_n
        have hne1 := hno1 ⟨n, Nat.lt_succ_self n⟩ hlt_n
        omega
      obtain ⟨b, hb⟩ := f.2.1
      have h1lt : 1 < b := by
        have : f.1 ⟨n, Nat.lt_succ_self n⟩ < b := (hb _).mp ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩
        omega
      obtain ⟨i, hi⟩ := (hb 1).mpr h1lt
      by_cases hip : i.1 < p.1
      · exact hno1_lt i hip hi
      · by_cases hieq : i = p
        · rw [hieq, lastZero_apply] at hi; omega
        · have hpi : p < i := Fin.lt_def.mpr (by
            have hne : i.1 ≠ p.1 := fun h => hieq (Fin.ext h)
            omega)
          exact hno1 i hpi hi
    let shift : ℕ := if hasOne then 1 else 2
    let m : ℕ := n - 1 - p.1
    let gFun : Fin (m + 1) → ℕ := fun t => f.1 ⟨p.1 + 1 + t.1, by omega⟩ - shift
    have hge_shift : ∀ t : Fin (m + 1), shift ≤ f.1 ⟨p.1 + 1 + t.1, by omega⟩ := by
      intro t
      have hpt : p < ⟨p.1 + 1 + t.1, by omega⟩ := Fin.lt_def.mpr (by dsimp only; omega)
      have hpos := restricted_pos_of_lastZero_lt f hpt
      dsimp only [shift]
      split_ifs with h1
      · exact hpos
      · have hne1 : f.1 ⟨p.1 + 1 + t.1, by omega⟩ ≠ 1 := fun heq =>
          h1 (decide_eq_true ⟨⟨p.1 + 1 + t.1, by omega⟩, hpt, heq⟩)
        omega
    have hg_prop : (∃ b' : ℕ, ∀ j : ℕ, (∃ t, gFun t = j) ↔ j < b') ∧
        ∀ s t, gFun s + 1 < gFun t → s < t := by
      obtain ⟨b, hb⟩ := f.2.1
      constructor
      · refine ⟨b - shift, fun j => ?_⟩
        constructor
        · rintro ⟨t, rfl⟩
          have hlt : f.1 ⟨p.1 + 1 + t.1, by omega⟩ < b := (hb _).mp ⟨_, rfl⟩
          have hge := hge_shift t
          dsimp only [gFun]; omega
        · intro hj
          by_cases hj1 : j + shift = 1
          · have hh1 : hasOne = true := by
              by_contra hf
              have hf' : hasOne = false := Bool.eq_false_iff.mpr hf
              simp only [shift, hf', Bool.false_eq_true, ↓reduceIte] at hj1
              omega
            obtain ⟨k, hkp, hk1⟩ := of_decide_eq_true hh1
            have hk_gt : p.1 < k.1 := hkp
            refine ⟨⟨k.1 - p.1 - 1, by omega⟩, ?_⟩
            dsimp only [gFun]
            have hidx : (⟨p.1 + 1 + (k.1 - p.1 - 1), by omega⟩ : Fin (n + 1)) = k :=
              Fin.ext (show p.1 + 1 + (k.1 - p.1 - 1) = k.1 by omega)
            rw [hidx, hk1]; omega
          · have h2le : 2 ≤ j + shift := by
              dsimp only [shift] at hj1 ⊢
              split_ifs at hj1 ⊢ <;> omega
            have hj_lt : j + shift < b := by omega
            obtain ⟨i, hi⟩ := (hb (j + shift)).mpr hj_lt
            have hpi : p.1 < i.1 := by
              by_contra hle
              have hle' : i ≤ p := Fin.le_def.mpr (by omega)
              have hi1 := restricted_le_one_of_le_lastZero f hle'
              omega
            refine ⟨⟨i.1 - p.1 - 1, by omega⟩, ?_⟩
            dsimp only [gFun]
            have hidx : (⟨p.1 + 1 + (i.1 - p.1 - 1), by omega⟩ : Fin (n + 1)) = i :=
              Fin.ext (show p.1 + 1 + (i.1 - p.1 - 1) = i.1 by omega)
            rw [hidx, hi]; omega
      · intro s t hlt
        have hs := hge_shift s
        have ht := hge_shift t
        dsimp only [gFun] at hlt
        have hflt : f.1 ⟨p.1 + 1 + s.1, by omega⟩ + 1 < f.1 ⟨p.1 + 1 + t.1, by omega⟩ := by omega
        have := f.2.2 _ _ hflt
        exact Fin.mk_lt_mk.mpr (by
          have : p.1 + 1 + s.1 < p.1 + 1 + t.1 := this
          omega)
    exact Sum.inr ⟨⟨p.1, hplt⟩, ⟨(hasOne, bits), hc_ne⟩, ⟨gFun, hg_prop⟩⟩

def restrictedBuild (n : ℕ) :
    (Fin n → Bool) ⊕ (Σ p : Fin n, PrefixChoice p.1 × restricted (n - 1 - p.1)) → restricted n
  | Sum.inl bits =>
    let f : Fin (n + 1) → ℕ := fun i =>
      if h : i.1 < n then (if bits ⟨i.1, h⟩ then 1 else 0) else 0
    have hf_le1 : ∀ i, f i ≤ 1 := by
      intro i; dsimp only [f]; split_ifs <;> omega
    have hf_surj : ∃ b : ℕ, ∀ j : ℕ, (∃ i, f i = j) ↔ j < b := by
      by_cases h1 : ∃ i : Fin n, bits i = true
      · refine ⟨2, fun j => ?_⟩
        constructor
        · rintro ⟨i, rfl⟩; have := hf_le1 i; omega
        · intro hj
          interval_cases j
          · exact ⟨⟨n, Nat.lt_succ_self n⟩, by simp [f]⟩
          · obtain ⟨i, hi⟩ := h1
            exact ⟨⟨i.1, by omega⟩, by simp [f, i.2, hi]⟩
      · refine ⟨1, fun j => ?_⟩
        constructor
        · rintro ⟨i, rfl⟩
          have h0 : f i = 0 := by
            dsimp only [f]
            split_ifs with hlt hbt
            · exact absurd ⟨⟨i.1, hlt⟩, hbt⟩ h1
            · rfl
            · rfl
          omega
        · intro hj
          have hj0 : j = 0 := by omega
          subst hj0
          exact ⟨⟨n, Nat.lt_succ_self n⟩, by simp [f]⟩
    ⟨f, hf_surj, fun i j hlt => by have := hf_le1 j; omega⟩
  | Sum.inr ⟨p, ⟨⟨hasOne, bits⟩, hc_ne⟩, g⟩ =>
    let shift : ℕ := if hasOne then 1 else 2
    let f : Fin (n + 1) → ℕ := fun i =>
      if hlt : i.1 < p.1 then (if bits ⟨i.1, hlt⟩ then 1 else 0)
      else if i.1 = p.1 then 0
      else g.1 ⟨i.1 - p.1 - 1, by omega⟩ + shift
    have hf_surj : ∃ b : ℕ, ∀ j : ℕ, (∃ i, f i = j) ↔ j < b := by
      obtain ⟨bg, hbg⟩ := g.2.1
      have hbg_pos : 0 < bg := by
        have := (hbg (g.1 ⟨0, Nat.zero_lt_succ _⟩)).mp ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
        omega
      refine ⟨bg + shift, fun j => ?_⟩
      constructor
      · rintro ⟨i, rfl⟩
        dsimp only [f]
        split_ifs with hlt hbt heq
        · dsimp only [shift]; split_ifs <;> omega
        · omega
        · omega
        · have : g.1 ⟨i.1 - p.1 - 1, by omega⟩ < bg := (hbg _).mp ⟨_, rfl⟩
          omega
      · intro hj
        by_cases hj0 : j = 0
        · subst hj0
          exact ⟨⟨p.1, by omega⟩, by simp [f]⟩
        · by_cases hjs : shift ≤ j
          · obtain ⟨t, ht⟩ := (hbg (j - shift)).mpr (by omega)
            refine ⟨⟨p.1 + 1 + t.1, by omega⟩, ?_⟩
            dsimp only [f]
            have h1 : ¬ (p.1 + 1 + t.1 < p.1) := by omega
            have h2 : p.1 + 1 + t.1 ≠ p.1 := by omega
            rw [dif_neg h1, if_neg h2]
            have hidx : (⟨p.1 + 1 + t.1 - p.1 - 1, by omega⟩ : Fin (n - 1 - p.1 + 1)) = t :=
              Fin.ext (show p.1 + 1 + t.1 - p.1 - 1 = t.1 by omega)
            rw [hidx, ht]; omega
          · -- j = 1 and shift = 2, so hasOne = false and bits has some true!
            have hh1 : hasOne = false := by
              by_contra hne
              have ht : hasOne = true := Bool.eq_true_of_not_eq_false hne
              simp only [shift, ht, ↓reduceIte] at hjs
              omega
            have hj1 : j = 1 := by
              simp only [shift, hh1, Bool.false_eq_true, ↓reduceIte] at hjs
              omega
            subst hj1
            have hex_bit : ∃ i : Fin p.1, bits i = true := by
              by_contra hall
              apply hc_ne
              apply Prod.ext
              · exact hh1
              · funext i
                by_contra hbi
                exact hall ⟨i, Bool.eq_true_of_not_eq_false hbi⟩
            obtain ⟨i, hi⟩ := hex_bit
            exact ⟨⟨i.1, by omega⟩, by simp [f, i.2, hi]⟩
    have hf_ord : ∀ i j : Fin (n + 1), f i + 1 < f j → i < j := by
      intro i j hlt
      by_cases hi : i.1 ≤ p.1
      · by_cases hj : j.1 ≤ p.1
        · have hfj : f j ≤ 1 := by
            dsimp only [f]
            split_ifs <;> omega
          omega
        · exact Fin.mk_lt_mk.mpr (by omega)
      · by_cases hj : j.1 ≤ p.1
        · have hfi : 1 ≤ f i := by
            dsimp only [f]
            have h1 : ¬ (i.1 < p.1) := by omega
            have h2 : i.1 ≠ p.1 := by omega
            rw [dif_neg h1, if_neg h2]
            dsimp only [shift]; split_ifs <;> omega
          have hfj : f j ≤ 1 := by
            dsimp only [f]; split_ifs <;> omega
          omega
        · have hi1 : ¬ (i.1 < p.1) := by omega
          have hi2 : i.1 ≠ p.1 := by omega
          have hj1 : ¬ (j.1 < p.1) := by omega
          have hj2 : j.1 ≠ p.1 := by omega
          dsimp only [f] at hlt
          rw [dif_neg hi1, if_neg hi2, dif_neg hj1, if_neg hj2] at hlt
          have hg_lt : g.1 ⟨i.1 - p.1 - 1, by omega⟩ + 1 < g.1 ⟨j.1 - p.1 - 1, by omega⟩ := by omega
          have := g.2.2 _ _ hg_lt
          exact Fin.mk_lt_mk.mpr (by
            have : i.1 - p.1 - 1 < j.1 - p.1 - 1 := this
            omega)
    ⟨f, hf_surj, hf_ord⟩

lemma lastZero_build_inl {n : ℕ} (bits : Fin n → Bool) :
    (lastZero (restrictedBuild n (Sum.inl bits))).1 = n := by
  have hle : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≤ lastZero (restrictedBuild n (Sum.inl bits)) :=
    le_lastZero_of_eq_zero _ (by simp [restrictedBuild])
  have h1 : n ≤ (lastZero (restrictedBuild n (Sum.inl bits))).1 := hle
  have h2 := (lastZero (restrictedBuild n (Sum.inl bits))).2
  omega

lemma restrictedBuild_inr_apply {n : ℕ} (p : Fin n) (hasOne : Bool) (bits : Fin p.1 → Bool)
    (hc_ne : (hasOne, bits) ≠ (false, fun _ => false)) (g : restricted (n - 1 - p.1))
    (i : Fin (n + 1)) :
    (restrictedBuild n (Sum.inr ⟨p, ⟨(hasOne, bits), hc_ne⟩, g⟩)).1 i =
      if hlt : i.1 < p.1 then (if bits ⟨i.1, hlt⟩ then 1 else 0)
      else if i.1 = p.1 then 0
      else g.1 ⟨i.1 - p.1 - 1, by omega⟩ + (if hasOne then 1 else 2) := rfl

lemma lastZero_build_inr {n : ℕ} (p : Fin n) (c : PrefixChoice p.1) (g : restricted (n - 1 - p.1)) :
    (lastZero (restrictedBuild n (Sum.inr ⟨p, c, g⟩))).1 = p.1 := by
  rcases c with ⟨⟨hasOne, bits⟩, hc_ne⟩
  set f := restrictedBuild n (Sum.inr ⟨p, ⟨(hasOne, bits), hc_ne⟩, g⟩)
  have hp_zero : f.1 ⟨p.1, by omega⟩ = 0 := by
    rw [restrictedBuild_inr_apply]; simp
  have hge' : (⟨p.1, by omega⟩ : Fin (n + 1)) ≤ lastZero f := le_lastZero_of_eq_zero f hp_zero
  have hge : p.1 ≤ (lastZero f).1 := by simpa using Fin.le_def.mp hge'
  have hle : (lastZero f).1 ≤ p.1 := by
    by_contra hgt
    have hpos : 1 ≤ f.1 (lastZero f) := by
      rw [restrictedBuild_inr_apply, dif_neg (by omega), if_neg (by omega)]
      cases hasOne <;> simp
    rw [lastZero_apply] at hpos
    omega
  omega

lemma sigma_inr_eq {n : ℕ} {p₁ p₂ : Fin n} (hp : p₁ = p₂)
    {c₁ : PrefixChoice p₁.1} {c₂ : PrefixChoice p₂.1}
    {g₁ : restricted (n - 1 - p₁.1)} {g₂ : restricted (n - 1 - p₂.1)}
    (hc1 : c₁.1.1 = c₂.1.1)
    (hc2 : ∀ i (hi1 : i < p₁.1) (hi2 : i < p₂.1), c₁.1.2 ⟨i, hi1⟩ = c₂.1.2 ⟨i, hi2⟩)
    (hg : ∀ t (ht1 : t < n - 1 - p₁.1 + 1) (ht2 : t < n - 1 - p₂.1 + 1),
      g₁.1 ⟨t, ht1⟩ = g₂.1 ⟨t, ht2⟩) :
    (⟨p₁, c₁, g₁⟩ : Σ p : Fin n, PrefixChoice p.1 × restricted (n - 1 - p.1)) = ⟨p₂, c₂, g₂⟩ := by
  subst hp
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext hc1
    funext i
    exact hc2 i.1 i.2 i.2
  · apply Subtype.ext
    funext t
    exact hg t.1 t.2 t.2

noncomputable def restrictedEquiv (n : ℕ) :
    restricted n ≃ (Fin n → Bool) ⊕ (Σ p : Fin n, PrefixChoice p.1 × restricted (n - 1 - p.1)) where
  toFun := restrictedDecomp n
  invFun := restrictedBuild n
  left_inv f := by
    dsimp only [restrictedDecomp]
    by_cases hp : (lastZero f).1 = n
    · rw [dif_pos hp]
      apply Subtype.ext
      funext i
      dsimp only [restrictedBuild]
      by_cases hlt : i.1 < n
      · rw [dif_pos hlt]
        have hi_eq : (⟨i.1, by omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
        by_cases hf1 : f.1 i = 1
        · simp only [hi_eq, hf1, decide_true, ite_true]
        · simp only [hi_eq, hf1, decide_false, Bool.false_eq_true, ite_false]
          have hle : i ≤ lastZero f := Fin.le_def.mpr (by omega)
          have h1 := restricted_le_one_of_le_lastZero f hle
          omega
      · rw [dif_neg hlt]
        have hi_eq : i = lastZero f := Fin.ext (by omega)
        rw [hi_eq, lastZero_apply]
    · rw [dif_neg hp]
      apply Subtype.ext
      funext i
      dsimp only [restrictedBuild]
      by_cases hlt : i.1 < (lastZero f).1
      · rw [dif_pos hlt]
        have hi_eq : (⟨i.1, by omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
        by_cases hf1 : f.1 i = 1
        · simp only [hi_eq, hf1, decide_true, ite_true]
        · simp only [hi_eq, hf1, decide_false, Bool.false_eq_true, ite_false]
          have hle : i ≤ lastZero f := Fin.le_def.mpr (by omega)
          have h1 := restricted_le_one_of_le_lastZero f hle
          omega
      · rw [dif_neg hlt]
        by_cases heq : i.1 = (lastZero f).1
        · rw [if_pos heq]
          have hi_eq : i = lastZero f := Fin.ext heq
          rw [hi_eq, lastZero_apply]
        · rw [if_neg heq]
          have hgt : lastZero f < i := Fin.lt_def.mpr (by omega)
          have hidx : (⟨(lastZero f).1 + 1 + (i.1 - (lastZero f).1 - 1), by omega⟩ : Fin (n + 1)) = i :=
            Fin.ext (show (lastZero f).1 + 1 + (i.1 - (lastZero f).1 - 1) = i.1 by omega)
          rw [hidx]
          have hpos := restricted_pos_of_lastZero_lt f hgt
          by_cases hh1 : ∃ j : Fin (n + 1), lastZero f < j ∧ f.1 j = 1
          · simp only [hh1, decide_true, ite_true]; omega
          · simp only [hh1, decide_false, Bool.false_eq_true, ite_false]
            have hne1 : f.1 i ≠ 1 := fun heq' => hh1 ⟨i, hgt, heq'⟩
            omega
  right_inv y := by
    rcases y with bits | ⟨p, ⟨⟨hasOne, bits⟩, hc_ne⟩, g⟩
    · dsimp only [restrictedDecomp]
      rw [dif_pos (lastZero_build_inl bits)]
      congr 1
      funext i
      simp [restrictedBuild, i.2]
    · dsimp only [restrictedDecomp]
      set F := restrictedBuild n (Sum.inr ⟨p, ⟨(hasOne, bits), hc_ne⟩, g⟩)
      have hlp : (lastZero F).1 = p.1 := lastZero_build_inr p ⟨(hasOne, bits), hc_ne⟩ g
      have hne : (lastZero F).1 ≠ n := by rw [hlp]; exact p.2.ne
      rw [dif_neg hne]
      congr 1
      have hhas : decide (∃ j : Fin (n + 1), lastZero F < j ∧ F.1 j = 1) = hasOne := by
        cases hasOne
        · apply decide_eq_false
          rintro ⟨j, hj, hfj⟩
          have hj_gt : p.1 < j.1 := by have : (lastZero F).1 < j.1 := hj; omega
          rw [restrictedBuild_inr_apply, dif_neg (by omega), if_neg (by omega)] at hfj
          simp only [Bool.false_eq_true, ite_false] at hfj
          omega
        · apply decide_eq_true
          obtain ⟨t, ht⟩ := restricted_exists_zero g
          refine ⟨⟨p.1 + 1 + t.1, by omega⟩, Fin.lt_def.mpr (by dsimp only; omega), ?_⟩
          rw [show F.1 ⟨p.1 + 1 + t.1, by omega⟩ = _ from
            restrictedBuild_inr_apply p true bits hc_ne g ⟨p.1 + 1 + t.1, by omega⟩]
          dsimp only
          rw [dif_neg (by omega), if_neg (by omega)]
          have hidx : (⟨p.1 + 1 + t.1 - p.1 - 1, by omega⟩ : Fin (n - 1 - p.1 + 1)) = t :=
            Fin.ext (show p.1 + 1 + t.1 - p.1 - 1 = t.1 by omega)
          rw [hidx, ht]
          simp
      refine sigma_inr_eq (Fin.ext hlp) hhas ?_ ?_
      · intro i hi1 hi2
        dsimp only
        rw [show F.1 ⟨i, by omega⟩ = _ from
          restrictedBuild_inr_apply p hasOne bits hc_ne g ⟨i, by omega⟩]
        dsimp only
        rw [dif_pos hi2]
        cases bits ⟨i, hi2⟩ <;> simp
      · intro t ht1 ht2
        have hsub1 : ¬ ((lastZero F).1 + 1 + t < p.1) := by omega
        have hsub2 : (lastZero F).1 + 1 + t ≠ p.1 := by omega
        have hidx : (⟨(lastZero F).1 + 1 + t - p.1 - 1, by omega⟩ : Fin (n - 1 - p.1 + 1)) = ⟨t, ht2⟩ :=
          Fin.ext (show (lastZero F).1 + 1 + t - p.1 - 1 = t by omega)
        dsimp only
        rw [show F.1 ⟨(lastZero F).1 + 1 + t, by omega⟩ = _ from
          restrictedBuild_inr_apply p hasOne bits hc_ne g ⟨(lastZero F).1 + 1 + t, by omega⟩]
        dsimp only
        rw [dif_neg hsub1, if_neg hsub2, hidx]
        simp only [hhas]
        cases hasOne <;> simp

lemma card_restricted_rec (n : ℕ) :
    Nat.card (restricted n) =
      2 ^ n + ∑ m ∈ Finset.range n, (2 ^ (n - m) - 1) * Nat.card (restricted m) := by
  have : ∀ p : Fin n, Finite (PrefixChoice p.1 × restricted (n - 1 - p.1)) := fun p =>
    have := finite_restricted (n - 1 - p.1)
    inferInstance
  have : Finite (Fin n → Bool) := inferInstance
  have : Finite (Σ p : Fin n, PrefixChoice p.1 × restricted (n - 1 - p.1)) := inferInstance
  rw [Nat.card_congr (restrictedEquiv n), Nat.card_sum, Nat.card_sigma]
  have h1 : Nat.card (Fin n → Bool) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card]; simp
  rw [h1]
  congr 1
  have h2 : ∑ p : Fin n, Nat.card (PrefixChoice p.1 × restricted (n - 1 - p.1)) =
      ∑ p ∈ Finset.range n, (2 ^ (p + 1) - 1) * Nat.card (restricted (n - 1 - p)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun p => (2 ^ (p + 1) - 1) * Nat.card (restricted (n - 1 - p))) n]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := finite_restricted (n - 1 - p.1)
    rw [Nat.card_prod, card_prefixChoice]
  rw [h2]
  have href := Finset.sum_range_reflect (fun m => (2 ^ (n - m) - 1) * Nat.card (restricted m)) n
  rw [← href]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_range] at hp
  have heq : n - (n - 1 - p) = p + 1 := by omega
  rw [heq]

lemma card_restricted (n : ℕ) : Nat.card (restricted n) = sequence n := by
  refine eq_sequence_of_step (f := fun k => Nat.card (restricted k)) ?_ ?_ n
  · simpa using card_restricted_rec 0
  · intro k
    have h1 := card_restricted_rec k
    have h2 := card_restricted_rec (k + 1)
    rw [Finset.sum_range_succ] at h2
    have hsplit : ∑ m ∈ Finset.range k, (2 ^ (k + 1 - m) - 1) * Nat.card (restricted m) =
        2 * (∑ m ∈ Finset.range k, (2 ^ (k - m) - 1) * Nat.card (restricted m)) +
        ∑ m ∈ Finset.range k, Nat.card (restricted m) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      have hpow : 1 ≤ 2 ^ (k - m) := Nat.one_le_pow _ _ (by omega)
      have hexp : k + 1 - m = (k - m) + 1 := by omega
      have hcoeff : 2 ^ (k + 1 - m) - 1 = 2 * (2 ^ (k - m) - 1) + 1 := by
        rw [hexp, pow_succ']; omega
      rw [hcoeff, add_mul, one_mul, mul_assoc]
    rw [hsplit] at h2
    have hlast : k + 1 - k = 1 := by omega
    rw [hlast] at h2
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    omega

end Proof_oeis_a007052

theorem OMA.solution : type_of% @OMA.S_oeis_a007052.main := fun n =>
  ⟨(Proof_oeis_a007052.card_restricted n).trans (Proof_oeis_a007052.card_consecutive n).symm,
   Proof_oeis_a007052.card_restricted n⟩


