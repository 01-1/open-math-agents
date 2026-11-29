import OMAStatements.S_oeis_a180987

-- Problem: A180987: T(n,k) = A180986(n-k+1,k) for k <= n (conjecture of R. J. Mathar, 2010).
-- Statement: statements/oeis-a180987.lean (declaration OMA.S_oeis_a180987.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Proof. In a matrix counted by T(n,k) every column has the form 1^c 0^(n-c) (`down`), so the
-- matrix is `i < c j` for a strictly increasing c : Fin k → {0..n}, and every such c gives one.
-- In a matrix counted by A180986(m,k) every column has the form 0^(m-b) 1^b (`up`), so the matrix
-- is `m ≤ i + b j` for a nonincreasing b : Fin k → {0..m}, and every such b gives one.
-- When n + 1 = m + k, the map c ↦ (j ↦ m + j - c j) is a bijection between the two families.
-- (Both numbers are C(n+1,k); the binomial coefficient is never needed.)

namespace OMA.P180987
open OMA.S_oeis_a180987

lemma lex_lt_iff {n : ℕ} (a b : Fin n → Bool) :
    toLex a < toLex b ↔ ∃ r, (∀ i, i < r → a i = b i) ∧ a r = false ∧ b r = true := by
  constructor
  · rintro ⟨r, h1, h2⟩
    exact ⟨r, h1, Bool.lt_iff.1 h2⟩
  · rintro ⟨r, h1, h2⟩
    exact ⟨r, h1, Bool.lt_iff.2 h2⟩

lemma lex_le_iff {n : ℕ} (a b : Fin n → Bool) :
    toLex a ≤ toLex b ↔ a = b ∨ toLex a < toLex b := by
  constructor
  · intro h
    rcases h.eq_or_lt with h | h
    · exact Or.inl (toLex_inj.1 h)
    · exact Or.inr h
  · rintro (h | h)
    · rw [h]
    · exact h.le

lemma lex_le_of_le {n : ℕ} (a b : Fin n → Bool) (h : ∀ i, a i = true → b i = true) :
    toLex a ≤ toLex b := by
  apply Pi.toLex_monotone
  intro i
  by_cases ha : a i = true
  · rw [ha, h i ha]
  · rw [Bool.not_eq_true] at ha
    rw [ha]
    exact Bool.false_le _

/-- Rows nonincreasing and columns nondecreasing: the ones of each column are at the top. -/
lemma down {n k : ℕ} (M : Fin n → Fin k → Bool)
    (hr : ∀ i i' : Fin n, i < i' → toLex (M i') ≤ toLex (M i))
    (hc : ∀ j j' : Fin k, j < j' → toLex (fun i => M i j) ≤ toLex (fun i => M i j')) :
    ∀ j : Fin k, ∀ i i' : Fin n, i ≤ i' → M i' j = true → M i j = true := by
  intro j
  induction j using WellFoundedLT.induction
  rename_i j ih
  intro i i' hii h1
  by_contra h0
  rw [Bool.not_eq_true] at h0
  have hne : i ≠ i' := by
    rintro rfl
    rw [h0] at h1
    cases h1
  have hlt : i < i' := lt_of_le_of_ne hii hne
  rcases (lex_le_iff _ _).1 (hr i i' hlt) with he | hl
  · rw [he, h0] at h1
    cases h1
  · obtain ⟨j0, hb, hf, ht⟩ := (lex_lt_iff _ _).1 hl
    have hj0 : j0 < j := by
      rcases lt_trichotomy j0 j with h | h | h
      · exact h
      · subst h
        rw [hf] at h1
        cases h1
      · have h2 := hb j h
        rw [h1, h0] at h2
        cases h2
    rcases (lex_le_iff _ _).1 (hc j0 j hj0) with he | hl
    · have h2 : M i j0 = M i j := congrFun he i
      rw [ht, h0] at h2
      cases h2
    · obtain ⟨r, hb2, hf2, ht2⟩ := (lex_lt_iff _ _).1 hl
      have hf2' : M r j0 = false := hf2
      have hri : r < i := by
        rcases lt_trichotomy r i with h | h | h
        · exact h
        · subst h
          rw [hf2'] at ht
          cases ht
        · have h2 : M i j0 = M i j := hb2 i h
          rw [ht, h0] at h2
          cases h2
      have h3 := ih j0 hj0 r i hri.le ht
      rw [hf2'] at h3
      cases h3

/-- Rows nondecreasing and columns nonincreasing: the ones of each column are at the bottom. -/
lemma up {n k : ℕ} (M : Fin n → Fin k → Bool)
    (hr : ∀ i i' : Fin n, i < i' → toLex (M i) ≤ toLex (M i'))
    (hc : ∀ j j' : Fin k, j < j' → toLex (fun i => M i j') ≤ toLex (fun i => M i j)) :
    ∀ j : Fin k, ∀ i i' : Fin n, i ≤ i' → M i j = true → M i' j = true := by
  intro j
  induction j using WellFoundedLT.induction
  rename_i j ih
  intro i i' hii h1
  by_contra h0
  rw [Bool.not_eq_true] at h0
  have hne : i ≠ i' := by
    rintro rfl
    rw [h0] at h1
    cases h1
  have hlt : i < i' := lt_of_le_of_ne hii hne
  rcases (lex_le_iff _ _).1 (hr i i' hlt) with he | hl
  · rw [he, h0] at h1
    cases h1
  · obtain ⟨j0, hb, hf, ht⟩ := (lex_lt_iff _ _).1 hl
    have hj0 : j0 < j := by
      rcases lt_trichotomy j0 j with h | h | h
      · exact h
      · subst h
        rw [hf] at h1
        cases h1
      · have h2 := hb j h
        rw [h1, h0] at h2
        cases h2
    rcases (lex_le_iff _ _).1 (hc j0 j hj0) with he | hl
    · have h2 : M i j = M i j0 := congrFun he i
      rw [h1, hf] at h2
      cases h2
    · obtain ⟨r, hb2, hf2, ht2⟩ := (lex_lt_iff _ _).1 hl
      have hf2' : M r j = false := hf2
      have ht2' : M r j0 = true := ht2
      have hri : r < i := by
        rcases lt_trichotomy r i with h | h | h
        · exact h
        · subst h
          rw [hf2'] at h1
          cases h1
        · have h2 : M i j = M i j0 := hb2 i h
          rw [h1, hf] at h2
          cases h2
      have h3 := ih j0 hj0 r i hri.le ht2'
      rw [hf] at h3
      cases h3

lemma cnt_down {n : ℕ} (p : Fin n → Bool)
    (hp : ∀ i i' : Fin n, i ≤ i' → p i' = true → p i = true) (i : Fin n) :
    p i = true ↔ i.val < (Finset.univ.filter (fun x => p x = true)).card := by
  constructor
  · intro h
    have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun x => p x = true) := by
      intro x hx
      rw [Finset.mem_Iic] at hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hp x i hx h⟩
    have h2 := Finset.card_le_card hsub
    rw [Fin.card_Iic] at h2
    omega
  · intro h
    by_contra h0
    have hsub : Finset.univ.filter (fun x => p x = true) ⊆ Finset.Iio i := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_Iio]
      by_contra hxi
      exact h0 (hp i x (not_lt.1 hxi) hx.2)
    have h2 := Finset.card_le_card hsub
    rw [Fin.card_Iio] at h2
    omega

lemma cnt_up {m : ℕ} (p : Fin m → Bool)
    (hp : ∀ i i' : Fin m, i ≤ i' → p i = true → p i' = true) (i : Fin m) :
    p i = true ↔ m ≤ i.val + (Finset.univ.filter (fun x => p x = true)).card := by
  have hi := i.isLt
  constructor
  · intro h
    have hsub : Finset.Ici i ⊆ Finset.univ.filter (fun x => p x = true) := by
      intro x hx
      rw [Finset.mem_Ici] at hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hp i x hx h⟩
    have h2 := Finset.card_le_card hsub
    rw [Fin.card_Ici] at h2
    omega
  · intro h
    by_contra h0
    have hsub : Finset.univ.filter (fun x => p x = true) ⊆ Finset.Ioi i := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_Ioi]
      by_contra hxi
      exact h0 (hp x i (not_lt.1 hxi) hx.2)
    have h2 := Finset.card_le_card hsub
    rw [Fin.card_Ioi] at h2
    omega

/-- Strictly increasing `c : Fin k → {0..n}`. -/
def CS (n k : ℕ) : Set (Fin k → ℕ) := {c | StrictMono c ∧ ∀ j, c j ≤ n}

/-- Nonincreasing `b : Fin k → {0..m}`. -/
def BS (m k : ℕ) : Set (Fin k → ℕ) := {b | Antitone b ∧ ∀ j, b j ≤ m}

def F (n k : ℕ) (c : Fin k → ℕ) : Fin n → Fin k → Bool := fun i j => decide (i.val < c j)

def G (m k : ℕ) (b : Fin k → ℕ) : Fin m → Fin k → Bool := fun i j => decide (m ≤ i.val + b j)

lemma T_eq (n k : ℕ) : T n k = (CS n k).ncard := by
  unfold T
  have himg : {M : Fin n → Fin k → Bool |
      (∀ i i' : Fin n, i < i' → toLex (M i') ≤ toLex (M i)) ∧
      (∀ j j' : Fin k, j < j' → toLex (fun i => M i j) < toLex (fun i => M i j'))}
      = F n k '' CS n k := by
    ext M
    constructor
    · rintro ⟨hr, hc⟩
      have hd := down M hr (fun j j' h => (hc j j' h).le)
      refine ⟨fun j => (Finset.univ.filter (fun x => M x j = true)).card, ⟨?_, ?_⟩, ?_⟩
      · intro j j' hjj
        obtain ⟨r, hb, hf, ht⟩ := (lex_lt_iff _ _).1 (hc j j' hjj)
        have hf' : M r j = false := hf
        have ht' : M r j' = true := ht
        have h1 := (cnt_down (fun x => M x j) (hd j) r).2
        have h2 := (cnt_down (fun x => M x j') (hd j') r).1 ht'
        have h3 : ¬ r.val < (Finset.univ.filter (fun x => M x j = true)).card := by
          intro h
          have h4 : M r j = true := h1 h
          rw [hf'] at h4
          cases h4
        show (Finset.univ.filter (fun x => M x j = true)).card
          < (Finset.univ.filter (fun x => M x j' = true)).card
        omega
      · intro j
        have h := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun x => M x j = true)
        rw [Finset.card_univ, Fintype.card_fin] at h
        exact h
      · funext i j
        have h := cnt_down (fun x => M x j) (hd j) i
        show decide (i.val < (Finset.univ.filter (fun x => M x j = true)).card) = M i j
        by_cases hm : M i j = true
        · rw [hm]
          exact decide_eq_true (h.1 hm)
        · have hm' := hm
          rw [Bool.not_eq_true] at hm'
          rw [hm']
          exact decide_eq_false (fun hh => hm (h.2 hh))
    · rintro ⟨c, ⟨hc, hn⟩, rfl⟩
      constructor
      · intro i i' hii
        have hii' : i.val < i'.val := hii
        apply lex_le_of_le
        intro j h
        simp only [F, decide_eq_true_eq] at h ⊢
        omega
      · intro j j' hjj
        have h1 := hc hjj
        have h2 := hn j'
        rw [lex_lt_iff]
        refine ⟨⟨c j, by omega⟩, ?_, ?_, ?_⟩
        · intro i hi
          have hi' : i.val < c j := hi
          have hi2 : i.val < c j' := by omega
          simp only [F]
          rw [decide_eq_true hi', decide_eq_true hi2]
        · simp only [F]
          exact decide_eq_false (lt_irrefl _)
        · simp only [F]
          exact decide_eq_true h1
  rw [himg]
  apply Set.InjOn.ncard_image
  intro c hc c' hc' h
  funext j
  by_contra hne
  have hn := hc.2 j
  have hn' := hc'.2 j
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h2 := congrFun (congrFun h ⟨c j, by omega⟩) j
    simp only [F, decide_eq_decide] at h2
    omega
  · have h2 := congrFun (congrFun h ⟨c' j, by omega⟩) j
    simp only [F, decide_eq_decide] at h2
    omega

lemma A_eq (m k : ℕ) : A180986 m k = (BS m k).ncard := by
  unfold A180986
  have himg : {M : Fin m → Fin k → Bool |
      (∀ i i' : Fin m, i < i' → toLex (M i) ≤ toLex (M i')) ∧
      (∀ j j' : Fin k, j < j' → toLex (fun i => M i j') ≤ toLex (fun i => M i j))}
      = G m k '' BS m k := by
    ext M
    constructor
    · rintro ⟨hr, hc⟩
      have hu := up M hr hc
      refine ⟨fun j => (Finset.univ.filter (fun x => M x j = true)).card, ⟨?_, ?_⟩, ?_⟩
      · intro j j' hjj
        show (Finset.univ.filter (fun x => M x j' = true)).card
          ≤ (Finset.univ.filter (fun x => M x j = true)).card
        rcases hjj.eq_or_lt with he | hlt
        · rw [he]
        · rcases (lex_le_iff _ _).1 (hc j j' hlt) with he | hl
          · have h2 : ∀ x, M x j' = M x j := fun x => congrFun he x
            simp only [h2]
            exact le_rfl
          · obtain ⟨r, hb, hf, ht⟩ := (lex_lt_iff _ _).1 hl
            have hf' : M r j' = false := hf
            have ht' : M r j = true := ht
            have h1 := (cnt_up (fun x => M x j') (hu j') r).2
            have h2 := (cnt_up (fun x => M x j) (hu j) r).1 ht'
            have h3 : ¬ m ≤ r.val + (Finset.univ.filter (fun x => M x j' = true)).card := by
              intro h
              have h4 : M r j' = true := h1 h
              rw [hf'] at h4
              cases h4
            omega
      · intro j
        have h := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun x => M x j = true)
        rw [Finset.card_univ, Fintype.card_fin] at h
        exact h
      · funext i j
        have h := cnt_up (fun x => M x j) (hu j) i
        show decide (m ≤ i.val + (Finset.univ.filter (fun x => M x j = true)).card) = M i j
        by_cases hm : M i j = true
        · rw [hm]
          exact decide_eq_true (h.1 hm)
        · have hm' := hm
          rw [Bool.not_eq_true] at hm'
          rw [hm']
          exact decide_eq_false (fun hh => hm (h.2 hh))
    · rintro ⟨b, ⟨hb, hm⟩, rfl⟩
      constructor
      · intro i i' hii
        have hii' : i.val < i'.val := hii
        apply lex_le_of_le
        intro j h
        simp only [G, decide_eq_true_eq] at h ⊢
        omega
      · intro j j' hjj
        have h1 := hb hjj.le
        apply lex_le_of_le
        intro i h
        simp only [G, decide_eq_true_eq] at h ⊢
        omega
  rw [himg]
  apply Set.InjOn.ncard_image
  intro b hb b' hb' h
  funext j
  by_contra hne
  have hn := hb.2 j
  have hn' := hb'.2 j
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h2 := congrFun (congrFun h ⟨m - b' j, by omega⟩) j
    simp only [G, decide_eq_decide] at h2
    omega
  · have h2 := congrFun (congrFun h ⟨m - b j, by omega⟩) j
    simp only [G, decide_eq_decide] at h2
    omega

lemma gap {k : ℕ} (c : Fin k → ℕ) (hc : StrictMono c) :
    ∀ d : ℕ, ∀ j j' : Fin k, j'.val = j.val + d → c j + d ≤ c j' := by
  intro d
  induction d with
  | zero =>
    intro j j' h
    have he : j' = j := Fin.ext h
    rw [he]
    exact le_rfl
  | succ d ih =>
    intro j j' h
    have hlt := j'.isLt
    have h1 := ih j ⟨j.val + d, by omega⟩ rfl
    have h2 : (⟨j.val + d, by omega⟩ : Fin k) < j' := by
      show j.val + d < j'.val
      omega
    have h3 := hc h2
    omega

lemma bij (n k m : ℕ) (hnm : n + 1 = m + k) : (CS n k).ncard = (BS m k).ncard := by
  have hlow : ∀ c ∈ CS n k, ∀ j : Fin k, j.val ≤ c j := by
    intro c hc j
    have hj := j.isLt
    have h := gap c hc.1 j.val ⟨0, by omega⟩ j (by simp)
    omega
  have hhigh : ∀ c ∈ CS n k, ∀ j : Fin k, c j ≤ m + j.val := by
    intro c hc j
    have hj := j.isLt
    have h := gap c hc.1 (k - 1 - j.val) j ⟨k - 1, by omega⟩ (by simp; omega)
    have h2 := hc.2 ⟨k - 1, by omega⟩
    omega
  apply Set.ncard_congr (fun c _ => fun j => m + j.val - c j)
  · intro c hc
    refine ⟨?_, ?_⟩
    · intro j j' hjj
      have hjj' : j.val ≤ j'.val := hjj
      have h := gap c hc.1 (j'.val - j.val) j j' (by omega)
      have h1 := hhigh c hc j
      have h2 := hhigh c hc j'
      show m + j'.val - c j' ≤ m + j.val - c j
      omega
    · intro j
      have h := hlow c hc j
      show m + j.val - c j ≤ m
      omega
  · intro c c' hc hc' h
    funext j
    have h0 : m + j.val - c j = m + j.val - c' j := congrFun h j
    have h1 := hhigh c hc j
    have h2 := hhigh c' hc' j
    omega
  · intro b hb
    refine ⟨fun j => m + j.val - b j, ⟨?_, ?_⟩, ?_⟩
    · intro j j' hjj
      have hjj' : j.val < j'.val := hjj
      have h := hb.1 hjj.le
      have h1 := hb.2 j
      have h2 := hb.2 j'
      show m + j.val - b j < m + j'.val - b j'
      omega
    · intro j
      have hj := j.isLt
      show m + j.val - b j ≤ n
      omega
    · funext j
      have h1 := hb.2 j
      show m + j.val - (m + j.val - b j) = b j
      omega

end OMA.P180987

theorem OMA.solution : type_of% @OMA.S_oeis_a180987.main := by
  intro n k hk hkn
  rw [OMA.P180987.T_eq, OMA.P180987.A_eq]
  exact OMA.P180987.bij n k (n - k + 1) (by omega)
