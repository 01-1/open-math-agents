import OMAStatements.S_oeis_a188288

namespace OMA.S_oeis_a188288.Proof

open Finset PowerSeries

lemma mem_mask_iff {m x : ℕ} : x ∈ mask m ↔ x ≤ m ∧ x ≠ 1 := by
  simp [mask, mem_erase, mem_range, and_comm]

lemma mem_sumset_iff {A B : Finset ℕ} {s : ℕ} :
    s ∈ sumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = s := by
  simp [sumset, mem_biUnion, mem_image]

lemma zero_mem_mask {m : ℕ} : 0 ∈ mask m := by
  simp [mem_mask_iff]

noncomputable def M_set (l h : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (range h).powerset.filter (fun A =>
    0 ∈ A ∧ (h - 1) ∈ A ∧ sumset A (mask (l - 1)) = mask (h + l - 2))

noncomputable def M (l h : ℕ) : ℕ := (M_set l h).card

lemma mem_M_set_iff {l h : ℕ} {A : Finset ℕ} :
    A ∈ M_set l h ↔ A ⊆ range h ∧ 0 ∈ A ∧ (h - 1) ∈ A ∧
      sumset A (mask (l - 1)) = mask (h + l - 2) := by
  classical
  simp [M_set, mem_filter, mem_powerset]

lemma M_one (l : ℕ) (hl : 3 ≤ l) : M l 1 = 1 := by
  classical
  have hset : M_set l 1 = {{0}} := by
    ext A
    rw [mem_M_set_iff, mem_singleton]
    constructor
    · rintro ⟨hsub, h0, -, -⟩
      ext x
      simp only [mem_singleton]
      constructor
      · intro hx
        have := mem_range.mp (hsub hx)
        omega
      · rintro rfl
        exact h0
    · rintro rfl
      refine ⟨?_, mem_singleton_self 0, mem_singleton_self 0, ?_⟩
      · intro x hx
        rw [mem_singleton] at hx
        subst hx
        simp
      · ext x
        have heq : 1 + l - 2 = l - 1 := by omega
        simp [mem_sumset_iff, mem_mask_iff, heq]
  simp [M, hset]

lemma M_two (l : ℕ) (_hl : 3 ≤ l) : M l 2 = 0 := by
  classical
  have hset : M_set l 2 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro A hA
    rw [mem_M_set_iff] at hA
    rcases hA with ⟨-, -, h1, hsum⟩
    have : 1 ∈ sumset A (mask (l - 1)) :=
      mem_sumset_iff.mpr ⟨1, h1, 0, zero_mem_mask, by omega⟩
    rw [hsum, mem_mask_iff] at this
    exact this.2 rfl
  simp [M, hset]

lemma M_set_char {l h : ℕ} (hl : 3 ≤ l) (hh : 3 ≤ h) {A : Finset ℕ} :
    A ∈ M_set l h ↔
      A ⊆ range h ∧ 0 ∈ A ∧ 1 ∉ A ∧ (h - 1) ∈ A ∧
      ∀ s ∈ Ico l (h + 1), s ∈ sumset A (mask (l - 1)) := by
  rw [mem_M_set_iff]
  constructor
  · rintro ⟨hsub, h0, hh1, hsum⟩
    have h1not : 1 ∉ A := by
      intro h1
      have : 1 ∈ sumset A (mask (l - 1)) :=
        mem_sumset_iff.mpr ⟨1, h1, 0, zero_mem_mask, by omega⟩
      rw [hsum, mem_mask_iff] at this
      exact this.2 rfl
    refine ⟨hsub, h0, h1not, hh1, fun s hs => ?_⟩
    rw [hsum, mem_mask_iff]
    rw [mem_Ico] at hs
    omega
  · rintro ⟨hsub, h0, h1not, hh1, hcov⟩
    refine ⟨hsub, h0, hh1, ?_⟩
    ext s
    rw [mem_mask_iff]
    constructor
    · intro hs
      rcases mem_sumset_iff.mp hs with ⟨a, ha, b, hb, rfl⟩
      have ha_lt := mem_range.mp (hsub ha)
      rw [mem_mask_iff] at hb
      refine ⟨by omega, ?_⟩
      intro hab1
      have : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
      rcases this with ⟨-, hb1⟩ | ⟨ha1, -⟩
      · exact hb.2 hb1
      · exact h1not (ha1 ▸ ha)
    · rintro ⟨hsle, hsne1⟩
      by_cases hsl : s < l
      · exact mem_sumset_iff.mpr ⟨0, h0, s, mem_mask_iff.mpr ⟨by omega, hsne1⟩, by omega⟩
      · by_cases hsh : s ≤ h
        · exact hcov s (mem_Ico.mpr ⟨by omega, by omega⟩)
        · exact mem_sumset_iff.mpr
            ⟨h - 1, hh1, s - (h - 1), mem_mask_iff.mpr ⟨by omega, by omega⟩, by omega⟩

lemma divisors_decomp {n : ℕ} (hn : 3 ≤ n) :
    (divisors (n - 1)).card = 1 + ∑ l ∈ Icc 3 n, M l (n - l + 1) := by
  classical
  have hdisj : (Icc 3 n : Set ℕ).PairwiseDisjoint (fun l => M_set l (n - l + 1)) := by
    intro l₁ hl₁ l₂ hl₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A hA₁ hA₂
    rw [mem_M_set_iff] at hA₁ hA₂
    rw [mem_coe, mem_Icc] at hl₁ hl₂
    have hmem1 : n - l₁ ∈ A := by
      have := hA₁.2.2.1
      have heq : n - l₁ + 1 - 1 = n - l₁ := by omega
      rwa [heq] at this
    have hmem2 : n - l₂ ∈ A := by
      have := hA₂.2.2.1
      have heq : n - l₂ + 1 - 1 = n - l₂ := by omega
      rwa [heq] at this
    have h1 := mem_range.mp (hA₂.1 hmem1)
    have h2 := mem_range.mp (hA₁.1 hmem2)
    omega
  have hnot : mask (n - 1) ∉ (Icc 3 n).biUnion (fun l => M_set l (n - l + 1)) := by
    intro hmem
    rw [mem_biUnion] at hmem
    rcases hmem with ⟨l, hl, hA⟩
    rw [mem_Icc] at hl
    rw [mem_M_set_iff] at hA
    have hm : n - 1 ∈ mask (n - 1) := mem_mask_iff.mpr ⟨le_rfl, by omega⟩
    have := mem_range.mp (hA.1 hm)
    omega
  have hunion : divisors (n - 1) =
      insert (mask (n - 1)) ((Icc 3 n).biUnion (fun l => M_set l (n - l + 1))) := by
    ext A
    simp only [divisors, mem_filter, mem_powerset, mem_insert, mem_biUnion, mem_Icc]
    constructor
    · rintro ⟨hsub, B, hsum⟩
      by_cases hAmask : A = mask (n - 1)
      · exact Or.inl hAmask
      · right
        have h0sum : 0 ∈ sumset A B := by
          rw [hsum, mem_mask_iff]
          omega
        rcases mem_sumset_iff.mp h0sum with ⟨a0, ha0, b0, hb0, hab0⟩
        have ha0_eq : a0 = 0 := by omega
        have hb0_eq : b0 = 0 := by omega
        subst ha0_eq hb0_eq
        have h1notA : 1 ∉ A := by
          intro h1
          have : 1 ∈ sumset A B := mem_sumset_iff.mpr ⟨1, h1, 0, hb0, by omega⟩
          rw [hsum, mem_mask_iff] at this
          exact this.2 rfl
        have h1notB : 1 ∉ B := by
          intro h1
          have : 1 ∈ sumset A B := mem_sumset_iff.mpr ⟨0, ha0, 1, h1, by omega⟩
          rw [hsum, mem_mask_iff] at this
          exact this.2 rfl
        have hBne0 : ∃ b ∈ B, 2 ≤ b := by
          by_contra hnone
          push Not at hnone
          have hBeq : B = {0} := by
            ext x
            simp only [mem_singleton]
            constructor
            · intro hx
              have := hnone x hx
              have : x ≠ 1 := fun h => h1notB (h ▸ hx)
              omega
            · rintro rfl; exact hb0
          rw [hBeq] at hsum
          have : sumset A {0} = A := by ext x; simp [mem_sumset_iff]
          rw [this] at hsum
          exact hAmask hsum
        have hBne : B.Nonempty := ⟨0, hb0⟩
        let bm := B.max' hBne
        have hbm_mem : bm ∈ B := B.max'_mem hBne
        have hbm_ge2 : 2 ≤ bm := by
          rcases hBne0 with ⟨b, hb, hb2⟩
          exact le_trans hb2 (B.le_max' b hb)
        have hbm_le : bm ≤ n - 1 := by
          have : bm ∈ sumset A B := mem_sumset_iff.mpr ⟨0, ha0, bm, hbm_mem, by omega⟩
          rw [hsum, mem_mask_iff] at this
          exact this.1
        refine ⟨bm + 1, ⟨by omega, by omega⟩, ?_⟩
        rw [mem_M_set_iff]
        have hh1 : n - (bm + 1) + 1 - 1 = n - 1 - bm := by omega
        have hhl : n - (bm + 1) + 1 + (bm + 1) - 2 = n - 1 := by omega
        refine ⟨?_, ha0, ?_, ?_⟩
        · intro a ha
          have : a + bm ∈ sumset A B := mem_sumset_iff.mpr ⟨a, ha, bm, hbm_mem, rfl⟩
          rw [hsum, mem_mask_iff] at this
          rw [mem_range]
          omega
        · rw [hh1]
          have hnm : n - 1 ∈ sumset A B := by
            rw [hsum, mem_mask_iff]
            omega
          rcases mem_sumset_iff.mp hnm with ⟨a, ha, b, hb, hab⟩
          have hble : b ≤ bm := B.le_max' b hb
          have ha_sum : a + bm ∈ sumset A B := mem_sumset_iff.mpr ⟨a, ha, bm, hbm_mem, rfl⟩
          rw [hsum, mem_mask_iff] at ha_sum
          have : a = n - 1 - bm := by omega
          rwa [this] at ha
        · rw [hhl]
          ext s
          rw [← hsum]
          constructor
          · intro hs
            rcases mem_sumset_iff.mp hs with ⟨a, ha, b, hb, rfl⟩
            have ha_sum : a + bm ∈ sumset A B := mem_sumset_iff.mpr ⟨a, ha, bm, hbm_mem, rfl⟩
            rw [hsum, mem_mask_iff] at ha_sum
            rw [mem_mask_iff] at hb
            rw [hsum, mem_mask_iff]
            refine ⟨by omega, ?_⟩
            intro hab1
            have : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
            rcases this with ⟨-, hb1⟩ | ⟨ha1, -⟩
            · exact hb.2 hb1
            · exact h1notA (ha1 ▸ ha)
          · intro hs
            rcases mem_sumset_iff.mp hs with ⟨a, ha, b, hb, rfl⟩
            refine mem_sumset_iff.mpr ⟨a, ha, b, mem_mask_iff.mpr ⟨?_, ?_⟩, rfl⟩
            · have := B.le_max' b hb; omega
            · intro hb1; exact h1notB (hb1 ▸ hb)
    · rintro (rfl | ⟨l, ⟨hl3, hln⟩, hA⟩)
      · refine ⟨?_, {0}, ?_⟩
        · intro x hx
          rw [mem_mask_iff] at hx
          rw [mem_range]
          omega
        · ext x; simp [mem_sumset_iff]
      · rw [mem_M_set_iff] at hA
        refine ⟨?_, mask (l - 1), ?_⟩
        · intro x hx
          have := mem_range.mp (hA.1 hx)
          rw [mem_range]
          omega
        · convert hA.2.2.2 using 2
          omega
  rw [hunion, card_insert_of_notMem hnot, card_biUnion hdisj]
  simp [M, add_comm]

noncomputable def D_set (l n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (range n).powerset.filter (fun S =>
    (n = 0 ∨ (n - 1) ∈ S) ∧ ∀ s ∈ Ico (l - 1) (n + 1), s ∈ sumset S (mask (l - 1)))

noncomputable def D (l n : ℕ) : ℕ := (D_set l n).card

lemma mem_D_set_iff {l n : ℕ} {S : Finset ℕ} :
    S ∈ D_set l n ↔ S ⊆ range n ∧ (n = 0 ∨ (n - 1) ∈ S) ∧
      ∀ s ∈ Ico (l - 1) (n + 1), s ∈ sumset S (mask (l - 1)) := by
  classical
  simp [D_set, mem_filter, mem_powerset]

lemma D_zero (l : ℕ) (hl : 3 ≤ l) : D l 0 = 1 := by
  classical
  have hset : D_set l 0 = {∅} := by
    ext S
    rw [mem_D_set_iff, mem_singleton]
    constructor
    · rintro ⟨hsub, -, -⟩
      rw [range_zero, subset_empty] at hsub
      exact hsub
    · rintro rfl
      refine ⟨subset_refl _, Or.inl rfl, fun s hs => ?_⟩
      rw [mem_Ico] at hs
      omega
  simp [D, hset]

lemma sumset_union_left {A₁ A₂ B : Finset ℕ} :
    sumset (A₁ ∪ A₂) B = sumset A₁ B ∪ sumset A₂ B := by
  ext s
  simp only [mem_sumset_iff, mem_union]
  aesop

lemma shift_mem_sumset_union {T S' B : Finset ℕ} {k l s : ℕ}
    (hTk : ∀ t ∈ T, t < k) (hB : ∀ b ∈ B, b ≤ l - 1) (hs : k + l - 1 ≤ s) (hk : k ≤ s) :
    s ∈ sumset (T ∪ S'.image (· + k)) B ↔ s - k ∈ sumset S' B := by
  rw [sumset_union_left, mem_union]
  have hTnot : s ∉ sumset T B := by
    intro h
    rcases mem_sumset_iff.mp h with ⟨t, ht, b, hb, rfl⟩
    have := hTk t ht
    have := hB b hb
    omega
  simp only [hTnot, false_or, mem_sumset_iff, mem_image]
  constructor
  · rintro ⟨a', ⟨a, ha, rfl⟩, b, hb, hab⟩
    exact ⟨a, ha, b, hb, by omega⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨a + k, ⟨a, ha, rfl⟩, b, hb, by omega⟩

lemma card_prefix_block {T : Finset ℕ} {k N l lo : ℕ}
    (hk : 1 ≤ k) (hkN : k ≤ N) (hl : 3 ≤ l) (hlo : lo ≤ k + l - 1)
    (hTk : ∀ t ∈ T, t < k) (hk1 : k - 1 ∈ T)
    (hcovT : ∀ s ∈ Ico lo (min (k + l - 1) (N + 1)), s ∈ sumset T (mask (l - 1)))
    (P : Finset ℕ → Prop) [DecidablePred P]
    (hP : ∀ S : Finset ℕ, S ∩ range k = T → (P S ↔
      S ⊆ range N ∧ (N - 1) ∈ S ∧ ∀ s ∈ Ico lo (N + 1), s ∈ sumset S (mask (l - 1)))) :
    ((range N).powerset.filter (fun S => P S ∧ S ∩ range k = T)).card = D l (N - k) := by
  classical
  let f : Finset ℕ → Finset ℕ := fun S' => T ∪ S'.image (· + k)
  refine (Finset.card_bij (fun S' _ => f S') ?_ ?_ ?_).symm
  · intro S' hS'
    rw [mem_D_set_iff] at hS'
    rcases hS' with ⟨hsub', hlast', hcov'⟩
    rw [mem_filter, mem_powerset]
    have hf_sub : f S' ⊆ range N := by
      intro x hx
      rcases mem_union.mp hx with hxT | hxS'
      · rw [mem_range]; have := hTk x hxT; omega
      · rcases mem_image.mp hxS' with ⟨a, ha, rfl⟩
        rw [mem_range]; have := mem_range.mp (hsub' ha); omega
    have hf_inter : f S' ∩ range k = T := by
      ext x
      simp only [mem_inter, mem_union, mem_image, mem_range, f]
      constructor
      · rintro ⟨hxT | ⟨a, _, rfl⟩, hxk⟩
        · exact hxT
        · omega
      · intro hxT
        exact ⟨Or.inl hxT, hTk x hxT⟩
    refine ⟨hf_sub, (hP (f S') hf_inter).mpr ⟨hf_sub, ?_, ?_⟩, hf_inter⟩
    · by_cases hNk : N = k
      · subst hNk
        exact mem_union.mpr (Or.inl hk1)
      · rcases hlast' with h0 | hmem
        · omega
        · refine mem_union.mpr (Or.inr (mem_image.mpr ⟨N - k - 1, hmem, by omega⟩))
    · intro s hs
      rw [mem_Ico] at hs
      by_cases hslt : s < k + l - 1
      · rw [sumset_union_left, mem_union]
        exact Or.inl (hcovT s (mem_Ico.mpr ⟨hs.1, by omega⟩))
      · rw [shift_mem_sumset_union hTk (fun b hb => (mem_mask_iff.mp hb).1) (by omega) (by omega)]
        exact hcov' (s - k) (mem_Ico.mpr ⟨by omega, by omega⟩)
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [mem_D_set_iff] at hS₁ hS₂
    ext a
    constructor
    · intro ha
      have ha_lt := mem_range.mp (hS₁.1 ha)
      have hmem : a + k ∈ f S₂ := by
        rw [← heq]
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨a, ha, rfl⟩))
      rcases mem_union.mp hmem with hT | him
      · exfalso; have := hTk (a + k) hT; omega
      · rcases mem_image.mp him with ⟨b, hb, hab⟩
        have : a = b := by omega
        rwa [this]
    · intro ha
      have ha_lt := mem_range.mp (hS₂.1 ha)
      have hmem : a + k ∈ f S₁ := by
        rw [heq]
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨a, ha, rfl⟩))
      rcases mem_union.mp hmem with hT | him
      · exfalso; have := hTk (a + k) hT; omega
      · rcases mem_image.mp him with ⟨b, hb, hab⟩
        have : a = b := by omega
        rwa [this]
  · intro S hS
    rw [mem_filter, mem_powerset] at hS
    rcases hS with ⟨_, hPS, hST⟩
    rcases (hP S hST).mp hPS with ⟨hsub, hlast, hcov⟩
    let S' : Finset ℕ := (S.filter (k ≤ ·)).image (· - k)
    have hS_eq : S = f S' := by
      ext x
      rw [mem_union]
      constructor
      · intro hx
        by_cases hxk : x < k
        · left; rw [← hST]; exact mem_inter.mpr ⟨hx, mem_range.mpr hxk⟩
        · right
          exact mem_image.mpr ⟨x - k, mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, by omega⟩, rfl⟩, by omega⟩
      · rintro (hxT | him)
        · rw [← hST] at hxT; exact (mem_inter.mp hxT).1
        · rcases mem_image.mp him with ⟨a, ha, rfl⟩
          rcases mem_image.mp ha with ⟨y, hy, rfl⟩
          rw [mem_filter] at hy
          convert hy.1 using 1; omega
    refine ⟨S', ?_, hS_eq.symm⟩
    · rw [mem_D_set_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        rcases mem_image.mp ha with ⟨x, hx, rfl⟩
        rw [mem_filter] at hx
        have := mem_range.mp (hsub hx.1)
        rw [mem_range]; omega
      · by_cases hNk : N = k
        · left; omega
        · right
          refine mem_image.mpr ⟨N - 1, mem_filter.mpr ⟨hlast, by omega⟩, by omega⟩
      · intro s' hs'
        rw [mem_Ico] at hs'
        have hs_in : s' + k ∈ sumset S (mask (l - 1)) :=
          hcov (s' + k) (mem_Ico.mpr ⟨by omega, by omega⟩)
        rw [hS_eq, shift_mem_sumset_union hTk (fun b hb => (mem_mask_iff.mp hb).1)
          (by omega) (by omega)] at hs_in
        convert hs_in using 2
        omega

lemma D_recurrence {l n : ℕ} (hl : 3 ≤ l) (hn : 1 ≤ n) :
    D l n = (∑ c ∈ Icc 1 (l - 2), if c ≤ n then D l (n - c) else 0) +
      (if l ≤ n then D l (n - l) else 0) +
      (if l + 1 ≤ n then D l (n - (l + 1)) else 0) := by
  classical
  have hP : ∀ S : Finset ℕ, ∀ {T : Finset ℕ} {k : ℕ}, S ∩ range k = T → ((S ∈ D_set l n) ↔
      S ⊆ range n ∧ (n - 1) ∈ S ∧ ∀ s ∈ Ico (l - 1) (n + 1), s ∈ sumset S (mask (l - 1))) := by
    intro S T k _; rw [mem_D_set_iff]
    exact ⟨fun h => ⟨h.1, Or.resolve_left h.2.1 (by omega), h.2.2⟩,
      fun h => ⟨h.1, Or.inr h.2.1, h.2.2⟩⟩
  let B1 (c : ℕ) := (range n).powerset.filter (fun S => S ∈ D_set l n ∧ S ∩ range c = {c - 1})
  let B2 := (range n).powerset.filter (fun S => S ∈ D_set l n ∧ S ∩ range l = {l - 2, l - 1})
  let B3 := (range n).powerset.filter (fun S => S ∈ D_set l n ∧ S ∩ range (l + 1) = {l - 1, l})
  have hB1_card : ∀ c ∈ Icc 1 (l - 2),
      (B1 c).card = if c ≤ n then D l (n - c) else 0 := by
    intro c hc
    rw [mem_Icc] at hc
    split_ifs with hcn
    · exact card_prefix_block hc.1 hcn hl (by omega)
        (fun t ht => by rw [mem_singleton] at ht; omega)
        (mem_singleton_self (c - 1))
        (fun s hs => by
          rw [mem_Ico] at hs
          exact mem_sumset_iff.mpr ⟨c - 1, mem_singleton_self _, s - (c - 1),
            mem_mask_iff.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun S => S ∈ D_set l n) (fun S h => hP S h)
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro S hS
      rw [mem_filter] at hS
      have hc1 : c - 1 ∈ S ∩ range c := by rw [hS.2.2]; exact mem_singleton_self _
      have := mem_range.mp ((mem_D_set_iff.mp hS.2.1).1 (mem_inter.mp hc1).1)
      omega
  have hB2_card : B2.card = if l ≤ n then D l (n - l) else 0 := by
    split_ifs with hln
    · exact card_prefix_block (by omega) hln hl (by omega)
        (fun t ht => by simp only [mem_insert, mem_singleton] at ht; omega)
        (by simp)
        (fun s hs => by
          rw [mem_Ico] at hs
          by_cases hs2 : s = 2 * l - 2
          · exact mem_sumset_iff.mpr ⟨l - 1, by simp, l - 1,
              mem_mask_iff.mpr ⟨by omega, by omega⟩, by omega⟩
          · by_cases hs1 : s = l - 1
            · exact mem_sumset_iff.mpr ⟨l - 1, by simp, 0, zero_mem_mask, by omega⟩
            · exact mem_sumset_iff.mpr ⟨l - 2, by simp, s - (l - 2),
                mem_mask_iff.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun S => S ∈ D_set l n) (fun S h => hP S h)
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro S hS
      rw [mem_filter] at hS
      have hl1 : l - 1 ∈ S ∩ range l := by rw [hS.2.2]; simp
      have := mem_range.mp ((mem_D_set_iff.mp hS.2.1).1 (mem_inter.mp hl1).1)
      omega
  have hB3_card : B3.card = if l + 1 ≤ n then D l (n - (l + 1)) else 0 := by
    split_ifs with hln
    · exact card_prefix_block (by omega) hln hl (by omega)
        (fun t ht => by simp only [mem_insert, mem_singleton] at ht; omega)
        (by simp)
        (fun s hs => by
          rw [mem_Ico] at hs
          by_cases hs2 : s = 2 * l - 1
          · exact mem_sumset_iff.mpr ⟨l, by simp, l - 1,
              mem_mask_iff.mpr ⟨by omega, by omega⟩, by omega⟩
          · by_cases hs1 : s = l - 1
            · exact mem_sumset_iff.mpr ⟨l - 1, by simp, 0, zero_mem_mask, by omega⟩
            · by_cases hs0 : s = l
              · exact mem_sumset_iff.mpr ⟨l, by simp, 0, zero_mem_mask, by omega⟩
              · exact mem_sumset_iff.mpr ⟨l - 1, by simp, s - (l - 1),
                  mem_mask_iff.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun S => S ∈ D_set l n) (fun S h => hP S h)
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro S hS
      rw [mem_filter] at hS
      have hl1 : l ∈ S ∩ range (l + 1) := by rw [hS.2.2]; simp
      have := mem_range.mp ((mem_D_set_iff.mp hS.2.1).1 (mem_inter.mp hl1).1)
      omega
  have hunion : D_set l n = (Icc 1 (l - 2)).biUnion B1 ∪ B2 ∪ B3 := by
    ext S
    simp only [mem_union, mem_biUnion, mem_Icc, B1, B2, B3, mem_filter, mem_powerset]
    constructor
    · intro hS
      have hS' := mem_D_set_iff.mp hS
      have hne : S.Nonempty := ⟨n - 1, Or.resolve_left hS'.2.1 (by omega)⟩
      let m := S.min' hne
      have hm_mem : m ∈ S := S.min'_mem hne
      have hm_lt : m < n := mem_range.mp (hS'.1 hm_mem)
      have hm_le : ∀ x ∈ S, m ≤ x := fun x hx => S.min'_le x hx
      by_cases hm1 : m ≤ l - 3
      · left; left
        refine ⟨m + 1, ⟨by omega, by omega⟩, hS'.1, hS, ?_⟩
        ext x
        simp only [mem_inter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hx, hxm⟩
          have := hm_le x hx
          omega
        · rintro rfl
          exact ⟨by convert hm_mem using 1; omega, by omega⟩
      · by_cases hm2 : m = l - 2
        · left; right
          have hln1 : l - 1 ≤ n := by omega
          have hl1_cov : l - 1 ∈ sumset S (mask (l - 1)) :=
            hS'.2.2 (l - 1) (mem_Ico.mpr ⟨le_rfl, by omega⟩)
          have hl1_mem : l - 1 ∈ S := by
            rcases mem_sumset_iff.mp hl1_cov with ⟨a, ha, b, hb, hab⟩
            have := hm_le a ha
            rw [mem_mask_iff] at hb
            have : a = l - 1 := by omega
            rwa [this] at ha
          refine ⟨hS'.1, hS, ?_⟩
          ext x
          simp only [mem_inter, mem_range, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hx, hxl⟩
            have := hm_le x hx
            omega
          · rintro (rfl | rfl)
            · exact ⟨hm2 ▸ hm_mem, by omega⟩
            · exact ⟨hl1_mem, by omega⟩
        · have hm_ge' : l - 1 ≤ m := by omega
          have hln1 : l - 1 ≤ n := by omega
          have hl1_cov : l - 1 ∈ sumset S (mask (l - 1)) :=
            hS'.2.2 (l - 1) (mem_Ico.mpr ⟨le_rfl, by omega⟩)
          have hm_eq : m = l - 1 := by
            rcases mem_sumset_iff.mp hl1_cov with ⟨a, ha, b, hb, hab⟩
            have := hm_le a ha
            omega
          have hln2 : l ≤ n := by
            by_contra hlt
            omega
          have hl_cov : l ∈ sumset S (mask (l - 1)) :=
            hS'.2.2 l (mem_Ico.mpr ⟨by omega, by omega⟩)
          have hl_mem : l ∈ S := by
            rcases mem_sumset_iff.mp hl_cov with ⟨a, ha, b, hb, hab⟩
            have := hm_le a ha
            rw [mem_mask_iff] at hb
            have : a = l := by omega
            rwa [this] at ha
          right
          refine ⟨hS'.1, hS, ?_⟩
          ext x
          simp only [mem_inter, mem_range, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hx, hxl⟩
            have := hm_le x hx
            omega
          · rintro (rfl | rfl)
            · exact ⟨hm_eq ▸ hm_mem, by omega⟩
            · exact ⟨hl_mem, by omega⟩
    · rintro ((⟨c, _, -, hS, -⟩ | ⟨-, hS, -⟩) | ⟨-, hS, -⟩) <;> exact hS
  have hdisj1 : (Icc 1 (l - 2) : Set ℕ).PairwiseDisjoint B1 := by
    intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    rw [mem_coe, mem_Icc] at hc₁ hc₂
    rw [mem_filter] at hS₁ hS₂
    have h1 : c₁ - 1 ∈ S ∩ range c₁ := by rw [hS₁.2.2]; exact mem_singleton_self _
    have h2 : c₂ - 1 ∈ S ∩ range c₂ := by rw [hS₂.2.2]; exact mem_singleton_self _
    rcases mem_inter.mp h1 with ⟨hc1S, _⟩
    rcases mem_inter.mp h2 with ⟨hc2S, _⟩
    by_cases hlt : c₁ < c₂
    · have : c₁ - 1 ∈ S ∩ range c₂ := mem_inter.mpr ⟨hc1S, mem_range.mpr (by omega)⟩
      rw [hS₂.2.2, mem_singleton] at this
      omega
    · have : c₂ - 1 ∈ S ∩ range c₁ := mem_inter.mpr ⟨hc2S, mem_range.mpr (by omega)⟩
      rw [hS₁.2.2, mem_singleton] at this
      omega
  have hdisj12 : Disjoint ((Icc 1 (l - 2)).biUnion B1) B2 := by
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    rw [mem_biUnion] at hS₁
    rcases hS₁ with ⟨c, hc, hSc⟩
    rw [mem_Icc] at hc
    rw [mem_filter] at hSc hS₂
    have hc1 : c - 1 ∈ S ∩ range c := by rw [hSc.2.2]; exact mem_singleton_self _
    have hc1' : c - 1 ∈ S ∩ range l :=
      mem_inter.mpr ⟨(mem_inter.mp hc1).1, mem_range.mpr (by omega)⟩
    rw [hS₂.2.2, mem_insert, mem_singleton] at hc1'
    omega
  have hdisj123 : Disjoint ((Icc 1 (l - 2)).biUnion B1 ∪ B2) B3 := by
    rw [Finset.disjoint_left]
    intro S hS₁₂ hS₃
    rw [mem_filter] at hS₃
    rcases mem_union.mp hS₁₂ with hS₁ | hS₂
    · rw [mem_biUnion] at hS₁
      rcases hS₁ with ⟨c, hc, hSc⟩
      rw [mem_Icc] at hc
      rw [mem_filter] at hSc
      have hc1 : c - 1 ∈ S ∩ range c := by rw [hSc.2.2]; exact mem_singleton_self _
      have hc1' : c - 1 ∈ S ∩ range (l + 1) :=
        mem_inter.mpr ⟨(mem_inter.mp hc1).1, mem_range.mpr (by omega)⟩
      rw [hS₃.2.2, mem_insert, mem_singleton] at hc1'
      omega
    · rw [mem_filter] at hS₂
      have hl2 : l - 2 ∈ S ∩ range l := by rw [hS₂.2.2]; simp
      have hl2' : l - 2 ∈ S ∩ range (l + 1) :=
        mem_inter.mpr ⟨(mem_inter.mp hl2).1, mem_range.mpr (by omega)⟩
      rw [hS₃.2.2, mem_insert, mem_singleton] at hl2'
      omega
  rw [D, hunion, card_union_of_disjoint hdisj123, card_union_of_disjoint hdisj12, card_biUnion hdisj1]
  rw [sum_congr rfl hB1_card, hB2_card, hB3_card]

lemma M_eq_D {l h : ℕ} (hl : 3 ≤ l) (hh : 3 ≤ h) :
    M l h = (∑ j ∈ Icc 3 (l - 1), if j ≤ h then D l (h - j) else 0) +
      (if l + 1 ≤ h then D l (h - (l + 1)) else 0) +
      (if l + 2 ≤ h then D l (h - (l + 2)) else 0) := by
  classical
  have hP : ∀ (T : Finset ℕ) (k : ℕ), 2 ≤ k → 0 ∈ T → 1 ∉ T →
      ∀ A : Finset ℕ, A ∩ range k = T → ((A ∈ M_set l h) ↔
      A ⊆ range h ∧ (h - 1) ∈ A ∧ ∀ s ∈ Ico l (h + 1), s ∈ sumset A (mask (l - 1))) := by
    intro T k hk2 h0T h1T A hAT
    rw [M_set_char hl hh]
    have h0A : 0 ∈ A := by
      have : 0 ∈ A ∩ range k := hAT ▸ h0T
      exact (mem_inter.mp this).1
    have h1A : 1 ∉ A := by
      intro h1
      have : 1 ∈ A ∩ range k := mem_inter.mpr ⟨h1, mem_range.mpr (by omega)⟩
      rw [hAT] at this
      exact h1T this
    exact ⟨fun ⟨h1, _, _, h4, h5⟩ => ⟨h1, h4, h5⟩, fun ⟨h1, h4, h5⟩ => ⟨h1, h0A, h1A, h4, h5⟩⟩
  let B1 (j : ℕ) := (range h).powerset.filter (fun A => A ∈ M_set l h ∧ A ∩ range j = {0, j - 1})
  let B2 := (range h).powerset.filter (fun A => A ∈ M_set l h ∧ A ∩ range (l + 1) = {0, l - 1, l})
  let B3 := (range h).powerset.filter (fun A => A ∈ M_set l h ∧ A ∩ range (l + 2) = {0, l, l + 1})
  have hB1_card : ∀ j ∈ Icc 3 (l - 1),
      (B1 j).card = if j ≤ h then D l (h - j) else 0 := by
    intro j hj
    rw [mem_Icc] at hj
    split_ifs with hjh
    · exact card_prefix_block (by omega) hjh hl (by omega)
        (fun t ht => by simp only [mem_insert, mem_singleton] at ht; omega)
        (by simp)
        (fun s hs => by
          rw [mem_Ico] at hs
          exact mem_sumset_iff.mpr ⟨j - 1, by simp, s - (j - 1),
            mem_mask_iff.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun A => A ∈ M_set l h)
        (hP {0, j - 1} j (by omega) (by simp) (by simp only [mem_insert, mem_singleton]; omega))
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro A hA
      rw [mem_filter] at hA
      have hj1 : j - 1 ∈ A ∩ range j := by rw [hA.2.2]; simp
      have := mem_range.mp ((mem_M_set_iff.mp hA.2.1).1 (mem_inter.mp hj1).1)
      omega
  have hB2_card : B2.card = if l + 1 ≤ h then D l (h - (l + 1)) else 0 := by
    split_ifs with hlh
    · exact card_prefix_block (by omega) hlh hl (by omega)
        (fun t ht => by simp only [mem_insert, mem_singleton] at ht; omega)
        (by simp)
        (fun s hs => by
          rw [mem_Ico] at hs
          by_cases hs2 : s = 2 * l - 1
          · exact mem_sumset_iff.mpr ⟨l, by simp, l - 1,
              mem_mask_iff.mpr ⟨by omega, by omega⟩, by omega⟩
          · by_cases hs0 : s = l
            · exact mem_sumset_iff.mpr ⟨l, by simp, 0, zero_mem_mask, by omega⟩
            · exact mem_sumset_iff.mpr ⟨l - 1, by simp, s - (l - 1),
                mem_mask_iff.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun A => A ∈ M_set l h)
        (hP {0, l - 1, l} (l + 1) (by omega) (by simp)
          (by simp only [mem_insert, mem_singleton]; omega))
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro A hA
      rw [mem_filter] at hA
      have hl1 : l ∈ A ∩ range (l + 1) := by rw [hA.2.2]; simp
      have := mem_range.mp ((mem_M_set_iff.mp hA.2.1).1 (mem_inter.mp hl1).1)
      omega
  have hB3_card : B3.card = if l + 2 ≤ h then D l (h - (l + 2)) else 0 := by
    split_ifs with hlh
    · exact card_prefix_block (by omega) hlh hl (by omega)
        (fun t ht => by simp only [mem_insert, mem_singleton] at ht; omega)
        (by simp)
        (fun s hs => by
          rw [mem_Ico] at hs
          by_cases hs2 : s = 2 * l
          · exact mem_sumset_iff.mpr ⟨l + 1, by simp, l - 1,
              mem_mask_iff.mpr ⟨by omega, by omega⟩, by omega⟩
          · by_cases hs0 : s = l
            · exact mem_sumset_iff.mpr ⟨l, by simp, 0, zero_mem_mask, by omega⟩
            · by_cases hs1 : s = l + 1
              · exact mem_sumset_iff.mpr ⟨l + 1, by simp, 0, zero_mem_mask, by omega⟩
              · exact mem_sumset_iff.mpr ⟨l, by simp, s - l,
                  mem_mask_iff.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun A => A ∈ M_set l h)
        (hP {0, l, l + 1} (l + 2) (by omega) (by simp)
          (by simp only [mem_insert, mem_singleton]; omega))
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro A hA
      rw [mem_filter] at hA
      have hl1 : l + 1 ∈ A ∩ range (l + 2) := by rw [hA.2.2]; simp
      have := mem_range.mp ((mem_M_set_iff.mp hA.2.1).1 (mem_inter.mp hl1).1)
      omega
  have hunion : M_set l h = (Icc 3 (l - 1)).biUnion B1 ∪ B2 ∪ B3 := by
    ext A
    simp only [mem_union, mem_biUnion, mem_Icc, B1, B2, B3, mem_filter, mem_powerset]
    constructor
    · intro hA
      have hA' := (M_set_char hl hh).mp hA
      rcases hA' with ⟨hsub, h0, h1not, hh1, hcov⟩
      have hne : (A.erase 0).Nonempty := ⟨h - 1, mem_erase.mpr ⟨by omega, hh1⟩⟩
      let m := (A.erase 0).min' hne
      have hm_er : m ∈ A.erase 0 := (A.erase 0).min'_mem hne
      have hm_mem : m ∈ A := (mem_erase.mp hm_er).2
      have hm_ne0 : m ≠ 0 := (mem_erase.mp hm_er).1
      have hm_ge2 : 2 ≤ m := by
        by_contra hlt
        have : m = 1 := by omega
        exact h1not (this ▸ hm_mem)
      have hm_lt : m < h := mem_range.mp (hsub hm_mem)
      have hm_le : ∀ x ∈ A, x ≠ 0 → m ≤ x := fun x hx hx0 =>
        (A.erase 0).min'_le x (mem_erase.mpr ⟨hx0, hx⟩)
      by_cases hm1 : m ≤ l - 2
      · left; left
        refine ⟨m + 1, ⟨by omega, by omega⟩, hsub, hA, ?_⟩
        ext x
        simp only [mem_inter, mem_range, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hx, hxm⟩
          by_cases hx0 : x = 0
          · exact Or.inl hx0
          · right; have := hm_le x hx hx0; omega
        · rintro (rfl | rfl)
          · exact ⟨h0, by omega⟩
          · exact ⟨by convert hm_mem using 1; omega, by omega⟩
      · by_cases hm2 : m = l - 1
        · left; right
          have hlh : l ≤ h := by omega
          have hl_cov : l ∈ sumset A (mask (l - 1)) :=
            hcov l (mem_Ico.mpr ⟨le_rfl, by omega⟩)
          have hl_mem : l ∈ A := by
            rcases mem_sumset_iff.mp hl_cov with ⟨a, ha, b, hb, hab⟩
            rw [mem_mask_iff] at hb
            by_cases ha0 : a = 0
            · omega
            · have := hm_le a ha ha0
              have : a = l := by omega
              rwa [this] at ha
          refine ⟨hsub, hA, ?_⟩
          ext x
          simp only [mem_inter, mem_range, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hx, hxl⟩
            by_cases hx0 : x = 0
            · exact Or.inl hx0
            · right; have := hm_le x hx hx0; omega
          · rintro (rfl | rfl | rfl)
            · exact ⟨h0, by omega⟩
            · exact ⟨hm2 ▸ hm_mem, by omega⟩
            · exact ⟨hl_mem, by omega⟩
        · have hm_ge' : l ≤ m := by omega
          have hlh : l + 1 ≤ h := by omega
          have hl_cov : l ∈ sumset A (mask (l - 1)) :=
            hcov l (mem_Ico.mpr ⟨le_rfl, by omega⟩)
          have hm_eq : m = l := by
            rcases mem_sumset_iff.mp hl_cov with ⟨a, ha, b, hb, hab⟩
            by_cases ha0 : a = 0
            · rw [mem_mask_iff] at hb; omega
            · have := hm_le a ha ha0; omega
          have hl1_cov : l + 1 ∈ sumset A (mask (l - 1)) :=
            hcov (l + 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
          have hl1_mem : l + 1 ∈ A := by
            rcases mem_sumset_iff.mp hl1_cov with ⟨a, ha, b, hb, hab⟩
            rw [mem_mask_iff] at hb
            by_cases ha0 : a = 0
            · omega
            · have := hm_le a ha ha0
              have : a = l + 1 := by omega
              rwa [this] at ha
          right
          refine ⟨hsub, hA, ?_⟩
          ext x
          simp only [mem_inter, mem_range, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hx, hxl⟩
            by_cases hx0 : x = 0
            · exact Or.inl hx0
            · right; have := hm_le x hx hx0; omega
          · rintro (rfl | rfl | rfl)
            · exact ⟨h0, by omega⟩
            · exact ⟨hm_eq ▸ hm_mem, by omega⟩
            · exact ⟨hl1_mem, by omega⟩
    · rintro ((⟨j, _, -, hA, -⟩ | ⟨-, hA, -⟩) | ⟨-, hA, -⟩) <;> exact hA
  have hdisj1 : (Icc 3 (l - 1) : Set ℕ).PairwiseDisjoint B1 := by
    intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A hA₁ hA₂
    rw [mem_coe, mem_Icc] at hj₁ hj₂
    rw [mem_filter] at hA₁ hA₂
    have h1 : j₁ - 1 ∈ A ∩ range j₁ := by rw [hA₁.2.2]; simp
    have h2 : j₂ - 1 ∈ A ∩ range j₂ := by rw [hA₂.2.2]; simp
    rcases mem_inter.mp h1 with ⟨hj1A, _⟩
    rcases mem_inter.mp h2 with ⟨hj2A, _⟩
    by_cases hlt : j₁ < j₂
    · have : j₁ - 1 ∈ A ∩ range j₂ := mem_inter.mpr ⟨hj1A, mem_range.mpr (by omega)⟩
      rw [hA₂.2.2, mem_insert, mem_singleton] at this
      omega
    · have : j₂ - 1 ∈ A ∩ range j₁ := mem_inter.mpr ⟨hj2A, mem_range.mpr (by omega)⟩
      rw [hA₁.2.2, mem_insert, mem_singleton] at this
      omega
  have hdisj12 : Disjoint ((Icc 3 (l - 1)).biUnion B1) B2 := by
    rw [Finset.disjoint_left]
    intro A hA₁ hA₂
    rw [mem_biUnion] at hA₁
    rcases hA₁ with ⟨j, hj, hAj⟩
    rw [mem_Icc] at hj
    rw [mem_filter] at hAj hA₂
    have hj1 : j - 1 ∈ A ∩ range j := by rw [hAj.2.2]; simp
    have hj1' : j - 1 ∈ A ∩ range (l + 1) :=
      mem_inter.mpr ⟨(mem_inter.mp hj1).1, mem_range.mpr (by omega)⟩
    rw [hA₂.2.2, mem_insert, mem_insert, mem_singleton] at hj1'
    omega
  have hdisj123 : Disjoint ((Icc 3 (l - 1)).biUnion B1 ∪ B2) B3 := by
    rw [Finset.disjoint_left]
    intro A hA₁₂ hA₃
    rw [mem_filter] at hA₃
    rcases mem_union.mp hA₁₂ with hA₁ | hA₂
    · rw [mem_biUnion] at hA₁
      rcases hA₁ with ⟨j, hj, hAj⟩
      rw [mem_Icc] at hj
      rw [mem_filter] at hAj
      have hj1 : j - 1 ∈ A ∩ range j := by rw [hAj.2.2]; simp
      have hj1' : j - 1 ∈ A ∩ range (l + 2) :=
        mem_inter.mpr ⟨(mem_inter.mp hj1).1, mem_range.mpr (by omega)⟩
      rw [hA₃.2.2, mem_insert, mem_insert, mem_singleton] at hj1'
      omega
    · rw [mem_filter] at hA₂
      have hl1 : l - 1 ∈ A ∩ range (l + 1) := by rw [hA₂.2.2]; simp
      have hl1' : l - 1 ∈ A ∩ range (l + 2) :=
        mem_inter.mpr ⟨(mem_inter.mp hl1).1, mem_range.mpr (by omega)⟩
      rw [hA₃.2.2, mem_insert, mem_insert, mem_singleton] at hl1'
      omega
  rw [M, hunion, card_union_of_disjoint hdisj123, card_union_of_disjoint hdisj12, card_biUnion hdisj1]
  rw [sum_congr rfl hB1_card, hB2_card, hB3_card]

-- PowerSeries calculations

lemma coeff_X_pow_mul' (k n : ℕ) (f : S) :
    coeff n (X ^ k * f) = if k ≤ n then coeff (n - k) f else 0 := by
  by_cases hkn : k ≤ n
  · rw [if_pos hkn]
    have h : n = (n - k) + k := by omega
    conv_lhs => rw [h]
    rw [PowerSeries.coeff_X_pow_mul]
  · rw [if_neg hkn, PowerSeries.coeff_mul, Finset.sum_eq_zero]
    rintro ⟨a, b⟩ hab
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hak : a ≠ k := by omega
    simp [PowerSeries.coeff_X_pow, hak]

lemma coeff_X_mul' (n : ℕ) (f : S) :
    coeff n (X * f) = if 1 ≤ n then coeff (n - 1) f else 0 := by
  simpa using coeff_X_pow_mul' 1 n f

noncomputable def D_ps (l : ℕ) : S := PowerSeries.mk (fun n => (D l n : ℚ))
noncomputable def M_ps (l : ℕ) : S := PowerSeries.mk (fun d => (M l (d + 1) : ℚ))
noncomputable def P_poly (l : ℕ) : S := 1 - (∑ c ∈ Icc 1 (l - 2), X ^ c) - X ^ l - X ^ (l + 1)
noncomputable def Q_poly (l : ℕ) : S := (∑ j ∈ Icc 3 (l - 1), X ^ j) + X ^ (l + 1) + X ^ (l + 2)

lemma P_poly_mul_D_ps {l : ℕ} (hl : 3 ≤ l) : P_poly l * D_ps l = 1 := by
  ext n
  have hexp : P_poly l * D_ps l = D_ps l - (∑ c ∈ Icc 1 (l - 2), X ^ c * D_ps l) -
      X ^ l * D_ps l - X ^ (l + 1) * D_ps l := by
    simp only [P_poly, sub_mul, one_mul, Finset.sum_mul]
  rw [hexp, map_sub, map_sub, map_sub, map_sum]
  simp only [coeff_X_pow_mul', D_ps, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hD0 : D l 0 = 1 := D_zero l hl
    have hsum0 : (∑ c ∈ Icc 1 (l - 2), if c ≤ 0 then (D l (0 - c) : ℚ) else 0) = 0 :=
      Finset.sum_eq_zero fun c hc => by rw [mem_Icc] at hc; rw [if_neg (by omega)]
    rw [hsum0]
    simp [hD0, show ¬(l ≤ 0) by omega, show ¬(l + 1 ≤ 0) by omega]
  · have hrec := D_recurrence hl hn
    have hq : (D l n : ℚ) = (∑ c ∈ Icc 1 (l - 2), if c ≤ n then (D l (n - c) : ℚ) else 0) +
        (if l ≤ n then (D l (n - l) : ℚ) else 0) +
        (if l + 1 ≤ n then (D l (n - (l + 1)) : ℚ) else 0) := by
      have := congr_arg (Nat.cast : ℕ → ℚ) hrec
      push_cast at this
      exact this
    have h1 : coeff n (1 : S) = 0 := by simp [PowerSeries.coeff_one, Nat.ne_of_gt hn]
    rw [h1, hq]
    ring

lemma one_sub_X_mul_P_poly : ∀ m : ℕ, (1 - X : S) * P_poly (m + 3) = denominator (m + 2) := by
  intro m
  induction m with
  | zero =>
    simp only [P_poly, denominator, Nat.reduceAdd, Nat.reduceSub, Icc_self, sum_singleton, pow_one]
    ring
  | succ m ih =>
    have hP : P_poly (m + 1 + 3) = P_poly (m + 3) - X ^ (m + 2) + X ^ (m + 3) - X ^ (m + 5) := by
      simp only [P_poly]
      have h1 : m + 1 + 3 - 2 = (m + 3 - 2) + 1 := by omega
      rw [h1, Finset.sum_Icc_succ_top (by omega)]
      have h2 : m + 3 - 2 + 1 = m + 2 := by omega
      have h3 : m + 1 + 3 = m + 4 := by omega
      have h4 : m + 1 + 3 + 1 = m + 5 := by omega
      rw [h2, h3, h4]
      ring
    rw [hP]
    simp only [mul_sub, mul_add, ih]
    simp only [denominator]
    have h2 : m + 1 + 2 = m + 3 := by omega
    have h3 : m + 1 + 2 + 1 = m + 4 := by omega
    have h5 : m + 1 + 2 + 3 = m + 6 := by omega
    rw [h2, h3, h5]
    ring

lemma D_ps_mul_denom {l : ℕ} (hl : 3 ≤ l) : D_ps l * denominator (l - 1) = 1 - X := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have h1 : denominator (m + 3 - 1) = (1 - X) * P_poly (m + 3) := by
    rw [show m + 3 - 1 = m + 2 by omega]
    exact (one_sub_X_mul_P_poly m).symm
  rw [h1]
  calc
    D_ps (m + 3) * ((1 - X) * P_poly (m + 3))
        = (1 - X) * (P_poly (m + 3) * D_ps (m + 3)) := by ring
    _ = (1 - X) * 1 := by rw [P_poly_mul_D_ps (by omega)]
    _ = 1 - X := mul_one _

lemma X_mul_M_ps {l : ℕ} (hl : 3 ≤ l) : X * M_ps l = X + Q_poly l * D_ps l := by
  ext n
  have hexp : Q_poly l * D_ps l = (∑ j ∈ Icc 3 (l - 1), X ^ j * D_ps l) +
      X ^ (l + 1) * D_ps l + X ^ (l + 2) * D_ps l := by
    simp only [Q_poly, add_mul, Finset.sum_mul]
  rw [map_add, hexp, map_add, map_add, map_sum, coeff_X_mul']
  simp only [coeff_X_pow_mul', M_ps, D_ps, PowerSeries.coeff_mk, PowerSeries.coeff_X]
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn_eq : n = 0 := by omega
    subst hn_eq
    have hsum0 : (∑ j ∈ Icc 3 (l - 1), if j ≤ 0 then (D l (0 - j) : ℚ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [mem_Icc] at hj; rw [if_neg (by omega)]
    rw [hsum0]
    simp [show ¬(1 ≤ 0) by omega, show ¬(l + 1 ≤ 0) by omega, show ¬(l + 2 ≤ 0) by omega]
  · have hsum0 : (∑ j ∈ Icc 3 (l - 1), if j ≤ 1 then (D l (1 - j) : ℚ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [mem_Icc] at hj; rw [if_neg (by omega)]
    rw [hsum0]
    simp [M_one l hl, show ¬(l + 1 ≤ 1) by omega, show ¬(l + 2 ≤ 1) by omega]
  · by_cases hn_eq : n = 2
    · subst hn_eq
      have hsum0 : (∑ j ∈ Icc 3 (l - 1), if j ≤ 2 then (D l (2 - j) : ℚ) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [mem_Icc] at hj; rw [if_neg (by omega)]
      rw [hsum0]
      simp [M_two l hl, show ¬(l + 1 ≤ 2) by omega, show ¬(l + 2 ≤ 2) by omega]
    · have hn3 : 3 ≤ n := by omega
      have hrec := M_eq_D hl hn3
      have h1le : 1 ≤ n := by omega
      rw [if_pos h1le]
      have hq : (M l n : ℚ) = (∑ j ∈ Icc 3 (l - 1), if j ≤ n then (D l (n - j) : ℚ) else 0) +
          (if l + 1 ≤ n then (D l (n - (l + 1)) : ℚ) else 0) +
          (if l + 2 ≤ n then (D l (n - (l + 2)) : ℚ) else 0) := by
        have := congr_arg (Nat.cast : ℕ → ℚ) hrec
        push_cast at this
        exact this
      have hX0 : (if n = 1 then (1 : ℚ) else 0) = 0 := if_neg (by omega)
      have hnl : (n - 1 + 1) = n := by omega
      rw [hnl, hX0, zero_add, hq]

lemma X_mul_denom_plus_Q :
    ∀ m : ℕ, X * denominator (m + 2) + Q_poly (m + 3) * (1 - X) = X * (1 - X) ^ 2 := by
  intro m
  induction m with
  | zero =>
    have hIcc : Icc 3 (0 + 3 - 1) = ∅ := by simp
    simp only [Q_poly, denominator, hIcc, sum_empty, zero_add]
    ring
  | succ m ih =>
    have hQ : Q_poly (m + 1 + 3) = Q_poly (m + 3) + X ^ (m + 3) - X ^ (m + 4) + X ^ (m + 6) := by
      simp only [Q_poly]
      have h1 : m + 1 + 3 - 1 = m + 3 := by omega
      have h2 : m + 3 - 1 = m + 2 := by omega
      rw [h1, h2, Finset.sum_Icc_succ_top (by omega)]
      have h3 : m + 1 + 3 + 1 = m + 5 := by omega
      have h4 : m + 1 + 3 + 2 = m + 6 := by omega
      rw [h3, h4]
      ring
    rw [hQ, add_mul, sub_mul, add_mul, ← ih]
    simp only [denominator]
    have h2 : m + 1 + 2 = m + 3 := by omega
    have h3 : m + 1 + 2 + 1 = m + 4 := by omega
    have h5 : m + 1 + 2 + 3 = m + 6 := by omega
    rw [h2, h3, h5]
    ring

lemma eq_of_X_mul_eq {f g : S} (h : X * f = X * g) : f = g := by
  ext n
  have := congr_arg (coeff (n + 1)) h
  have h1 : (X : S) = X ^ 1 := (pow_one X).symm
  rw [h1, coeff_X_pow_mul', coeff_X_pow_mul'] at this
  simpa using this

lemma M_ps_eq {l : ℕ} (hl : 3 ≤ l) :
    M_ps l = (1 - X : S) ^ 2 * (denominator (l - 1))⁻¹ := by
  have hmul : X * (M_ps l * denominator (l - 1)) = X * ((1 - X : S) ^ 2) := by
    calc
      X * (M_ps l * denominator (l - 1))
          = (X * M_ps l) * denominator (l - 1) := by ring
      _ = (X + Q_poly l * D_ps l) * denominator (l - 1) := by rw [X_mul_M_ps hl]
      _ = X * denominator (l - 1) + Q_poly l * (D_ps l * denominator (l - 1)) := by ring
      _ = X * denominator (l - 1) + Q_poly l * (1 - X) := by rw [D_ps_mul_denom hl]
      _ = X * (1 - X) ^ 2 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
        rw [show m + 3 - 1 = m + 2 by omega]
        exact X_mul_denom_plus_Q m
  have hMden : M_ps l * denominator (l - 1) = (1 - X : S) ^ 2 := eq_of_X_mul_eq hmul
  have hconst : constantCoeff (denominator (l - 1)) = 1 := by
    have hl1 : l - 1 ≠ 0 := by omega
    simp [denominator, hl1]
  have hinv : denominator (l - 1) * (denominator (l - 1))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel (denominator (l - 1)) (by simp [hconst])
  calc
    M_ps l = M_ps l * 1 := (mul_one _).symm
    _ = M_ps l * (denominator (l - 1) * (denominator (l - 1))⁻¹) := by rw [hinv]
    _ = (M_ps l * denominator (l - 1)) * (denominator (l - 1))⁻¹ := by ring
    _ = (1 - X : S) ^ 2 * (denominator (l - 1))⁻¹ := by rw [hMden]

lemma one_sub_X_inv_eq : (1 - X : S)⁻¹ = PowerSeries.mk (fun _ => (1 : ℚ)) := by
  let u : S := PowerSeries.mk (fun _ => (1 : ℚ))
  have hmul : (1 - X : S) * u = 1 := by
    ext n
    rw [sub_mul, one_mul, map_sub, coeff_X_mul']
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [u, PowerSeries.coeff_mk]
    · simp [u, PowerSeries.coeff_mk, show 1 ≤ n by omega, show n ≠ 0 by omega]
  have hconst : constantCoeff (1 - X : S) = 1 := by simp
  have hinv : (1 - X : S)⁻¹ * (1 - X : S) = 1 := by
    rw [mul_comm]
    exact PowerSeries.mul_inv_cancel (1 - X : S) (by simp [hconst])
  calc
    (1 - X : S)⁻¹ = (1 - X : S)⁻¹ * 1 := (mul_one _).symm
    _ = (1 - X : S)⁻¹ * ((1 - X : S) * u) := by rw [hmul]
    _ = ((1 - X : S)⁻¹ * (1 - X : S)) * u := by ring
    _ = 1 * u := by rw [hinv]
    _ = u := one_mul u

theorem solution_aux :
    PowerSeries.mk (fun n => (count n : ℚ)) = X + X ^ 3 * (1 - X)⁻¹ + contributions := by
  ext n
  rw [map_add, map_add, coeff_X_pow_mul', one_sub_X_inv_eq]
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_X, contributions]
  rcases lt_trichotomy n 3 with hn3 | rfl | hn3
  · have hcc : (∑ l ∈ Icc 3 n, coeff (n - l) (((1 - X : S) ^ 2) * (denominator (l - 1))⁻¹)) = 0 :=
      Finset.sum_eq_zero fun l hl => by rw [mem_Icc] at hl; omega
    have hnot3 : ¬(3 ≤ n) := by omega
    rw [hcc, if_neg hnot3, add_zero]
    interval_cases n <;> simp [count]
  · have hcnt : (count 3 : ℚ) = 1 + ∑ l ∈ Icc 3 3, (M l (3 - l + 1) : ℚ) := by
      simp only [count, show ¬(3 < 3) by omega, ↓reduceIte]
      have := congr_arg (Nat.cast : ℕ → ℚ) (divisors_decomp (n := 3) le_rfl)
      push_cast at this
      exact this
    rw [hcnt, if_neg (by decide), if_pos le_rfl, zero_add]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun l hl => ?_)
    rw [mem_Icc] at hl
    have := congr_arg (coeff (3 - l)) (M_ps_eq hl.1)
    simpa [M_ps, PowerSeries.coeff_mk, show 3 - l + 1 = 3 - l + 1 from rfl] using this
  · have hn3' : 3 ≤ n := by omega
    have hcnt : (count n : ℚ) = 1 + ∑ l ∈ Icc 3 n, (M l (n - l + 1) : ℚ) := by
      simp only [count, show ¬(n < 3) by omega, ↓reduceIte]
      have := congr_arg (Nat.cast : ℕ → ℚ) (divisors_decomp hn3')
      push_cast at this
      exact this
    rw [hcnt, if_neg (by omega), if_pos hn3', zero_add]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun l hl => ?_)
    rw [mem_Icc] at hl
    have := congr_arg (coeff (n - l)) (M_ps_eq hl.1)
    simpa [M_ps, PowerSeries.coeff_mk] using this

end OMA.S_oeis_a188288.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a188288.main :=
  OMA.S_oeis_a188288.Proof.solution_aux
