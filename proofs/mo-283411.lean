import OMAStatements.S_mo_283411

open OMA.S_mo_283411

namespace OMA.S_mo_283411_proof

section RegionEquiv

private def atomicConst {X : Type} : AtomicConstraint X → ℕ
  | .lt _ c => c
  | .le _ c => c
  | .eq _ c => c
  | .ge _ c => c
  | .gt _ c => c

private def guardMax {X : Type} : Guard X → ℕ
  | [] => 0
  | a :: g => max (atomicConst a) (guardMax g)

private lemma le_guardMax {X : Type} {g : Guard X} {a : AtomicConstraint X} (ha : a ∈ g) :
    atomicConst a ≤ guardMax g := by
  induction g with
  | nil => cases ha
  | cons b g ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha'
    · exact le_max_left _ _
    · exact le_trans (ih ha') (le_max_right _ _)

private def transListMax {Q X : Type} : List (Transition Q X) → ℕ
  | [] => 0
  | e :: es => max (guardMax e.guard) (transListMax es)

private lemma guardMax_le_transListMax {Q X : Type} {es : List (Transition Q X)}
    {e : Transition Q X} (he : e ∈ es) :
    guardMax e.guard ≤ transListMax es := by
  induction es with
  | nil => cases he
  | cons e' es ih =>
    simp only [List.mem_cons] at he
    rcases he with rfl | he'
    · exact le_max_left _ _
    · exact le_trans (ih he') (le_max_right _ _)

private def automatonMax {Q X : Type} [Fintype Q] (A : TimedAutomaton Q X) : ℕ :=
  max (Finset.univ.sup fun q : Q => guardMax (A.inv q)) (transListMax A.transitions)

private lemma inv_le_automatonMax {Q X : Type} [Fintype Q] (A : TimedAutomaton Q X) (q : Q) :
    guardMax (A.inv q) ≤ automatonMax A :=
  le_trans (Finset.le_sup (f := fun q : Q => guardMax (A.inv q)) (Finset.mem_univ q))
    (le_max_left _ _)

private lemma trans_le_automatonMax {Q X : Type} [Fintype Q] (A : TimedAutomaton Q X)
    {e : Transition Q X} (he : e ∈ A.transitions) :
    guardMax e.guard ≤ automatonMax A :=
  le_trans (guardMax_le_transListMax he) (le_max_right _ _)

private abbrev RegionCode (X : Type) (M : ℕ) : Type :=
  (X → Fin (M + 2)) × (X → Bool) × (X → X → Bool)

private noncomputable def regionCode {X : Type} (M : ℕ) (δ : X → NNReal) : RegionCode X M :=
  letI := Classical.dec
  (fun x => ⟨min ⌊(δ x : ℝ)⌋₊ (M + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
   fun x => decide (⌊(δ x : ℝ)⌋₊ ≤ M ∧ Int.fract (δ x : ℝ) = 0),
   fun x y => decide (⌊(δ x : ℝ)⌋₊ ≤ M ∧ ⌊(δ y : ℝ)⌋₊ ≤ M ∧
     Int.fract (δ x : ℝ) ≤ Int.fract (δ y : ℝ)))

private lemma natFloor_add_fract_nnreal (r : NNReal) :
    (⌊(r : ℝ)⌋₊ : ℝ) + Int.fract (r : ℝ) = (r : ℝ) := by
  have h1 : ⌊(r : ℝ)⌋ = (⌊(r : ℝ)⌋₊ : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · exact_mod_cast Nat.floor_le r.coe_nonneg
    · exact_mod_cast Nat.lt_floor_add_one (r : ℝ)
  have h2 : (⌊(r : ℝ)⌋ : ℝ) = (⌊(r : ℝ)⌋₊ : ℝ) := by exact_mod_cast h1
  rw [← h2, Int.floor_add_fract]

private lemma reg_intPart_eq {X : Type} {M : ℕ} {δ₁ δ₂ : X → NNReal}
    (h : regionCode M δ₁ = regionCode M δ₂) (x : X) :
    min ⌊(δ₁ x : ℝ)⌋₊ (M + 1) = min ⌊(δ₂ x : ℝ)⌋₊ (M + 1) := by
  have h1 := congr_arg (fun r : RegionCode X M => (r.1 x).val) h
  simpa [regionCode] using h1

private lemma reg_le_M_iff {X : Type} {M : ℕ} {δ₁ δ₂ : X → NNReal}
    (h : regionCode M δ₁ = regionCode M δ₂) (x : X) :
    ⌊(δ₁ x : ℝ)⌋₊ ≤ M ↔ ⌊(δ₂ x : ℝ)⌋₊ ≤ M := by
  have h1 := reg_intPart_eq h x
  omega

private lemma reg_floor_eq_of_le {X : Type} {M : ℕ} {δ₁ δ₂ : X → NNReal}
    (h : regionCode M δ₁ = regionCode M δ₂) {x : X} (hx : ⌊(δ₁ x : ℝ)⌋₊ ≤ M) :
    ⌊(δ₁ x : ℝ)⌋₊ = ⌊(δ₂ x : ℝ)⌋₊ := by
  have h1 := reg_intPart_eq h x
  omega

private lemma reg_fract_zero_iff {X : Type} {M : ℕ} {δ₁ δ₂ : X → NNReal}
    (h : regionCode M δ₁ = regionCode M δ₂) {x : X} (hx : ⌊(δ₁ x : ℝ)⌋₊ ≤ M) :
    Int.fract (δ₁ x : ℝ) = 0 ↔ Int.fract (δ₂ x : ℝ) = 0 := by
  have h2 := congr_arg (fun r : RegionCode X M => r.2.1 x) h
  dsimp only [regionCode] at h2
  rw [decide_eq_decide] at h2
  have hx2 : ⌊(δ₂ x : ℝ)⌋₊ ≤ M := (reg_le_M_iff h x).mp hx
  constructor
  · intro hf; exact (h2.mp ⟨hx, hf⟩).2
  · intro hf; exact (h2.mpr ⟨hx2, hf⟩).2

private lemma reg_fract_le_iff {X : Type} {M : ℕ} {δ₁ δ₂ : X → NNReal}
    (h : regionCode M δ₁ = regionCode M δ₂) {x y : X}
    (hx : ⌊(δ₁ x : ℝ)⌋₊ ≤ M) (hy : ⌊(δ₁ y : ℝ)⌋₊ ≤ M) :
    Int.fract (δ₁ x : ℝ) ≤ Int.fract (δ₁ y : ℝ) ↔
      Int.fract (δ₂ x : ℝ) ≤ Int.fract (δ₂ y : ℝ) := by
  have h3 := congr_arg (fun r : RegionCode X M => r.2.2 x y) h
  dsimp only [regionCode] at h3
  rw [decide_eq_decide] at h3
  have hx2 : ⌊(δ₂ x : ℝ)⌋₊ ≤ M := (reg_le_M_iff h x).mp hx
  have hy2 : ⌊(δ₂ y : ℝ)⌋₊ ≤ M := (reg_le_M_iff h y).mp hy
  constructor
  · intro hle; exact (h3.mp ⟨hx, hy, hle⟩).2.2
  · intro hle; exact (h3.mpr ⟨hx2, hy2, hle⟩).2.2

private lemma reg_fract_lt_iff {X : Type} {M : ℕ} {δ₁ δ₂ : X → NNReal}
    (h : regionCode M δ₁ = regionCode M δ₂) {x y : X}
    (hx : ⌊(δ₁ x : ℝ)⌋₊ ≤ M) (hy : ⌊(δ₁ y : ℝ)⌋₊ ≤ M) :
    Int.fract (δ₁ x : ℝ) < Int.fract (δ₁ y : ℝ) ↔
      Int.fract (δ₂ x : ℝ) < Int.fract (δ₂ y : ℝ) := by
  rw [← not_le, ← not_le, reg_fract_le_iff h hy hx]

private lemma reg_fract_eq_iff {X : Type} {M : ℕ} {δ₁ δ₂ : X → NNReal}
    (h : regionCode M δ₁ = regionCode M δ₂) {x y : X}
    (hx : ⌊(δ₁ x : ℝ)⌋₊ ≤ M) (hy : ⌊(δ₁ y : ℝ)⌋₊ ≤ M) :
    Int.fract (δ₁ x : ℝ) = Int.fract (δ₁ y : ℝ) ↔
      Int.fract (δ₂ x : ℝ) = Int.fract (δ₂ y : ℝ) := by
  rw [le_antisymm_iff, le_antisymm_iff, reg_fract_le_iff h hx hy, reg_fract_le_iff h hy hx]

private lemma reg_preserves_atomic {X : Type} {M : ℕ} {δ₁ δ₂ : X → NNReal}
    (h : regionCode M δ₁ = regionCode M δ₂)
    {a : AtomicConstraint X} (ha : atomicConst a ≤ M) :
    a.eval δ₁ ↔ a.eval δ₂ := by
  have hlt_iff : ∀ (x : X) (c : ℕ), c ≤ M → ((δ₁ x : ℝ) < (c : ℝ) ↔ (δ₂ x : ℝ) < (c : ℝ)) := by
    intro x c hc
    have hfl1 : (δ₁ x : ℝ) < (c : ℝ) ↔ ⌊(δ₁ x : ℝ)⌋₊ < c :=
      (Nat.floor_lt (δ₁ x).coe_nonneg).symm
    have hfl2 : (δ₂ x : ℝ) < (c : ℝ) ↔ ⌊(δ₂ x : ℝ)⌋₊ < c :=
      (Nat.floor_lt (δ₂ x).coe_nonneg).symm
    rw [hfl1, hfl2]
    have hmin := reg_intPart_eq h x
    omega
  have heq_iff : ∀ (x : X) (c : ℕ), c ≤ M → ((δ₁ x : ℝ) = (c : ℝ) ↔ (δ₂ x : ℝ) = (c : ℝ)) := by
    intro x c hc
    have hchar : ∀ (r : NNReal), (r : ℝ) = (c : ℝ) ↔ ⌊(r : ℝ)⌋₊ = c ∧ Int.fract (r : ℝ) = 0 := by
      intro r
      constructor
      · intro heq
        rw [heq]
        exact ⟨Nat.floor_natCast c, Int.fract_natCast c⟩
      · rintro ⟨hf, hfr⟩
        rw [← natFloor_add_fract_nnreal r, hf, hfr, add_zero]
    rw [hchar (δ₁ x), hchar (δ₂ x)]
    constructor
    · rintro ⟨hf1, hfr1⟩
      have hle1 : ⌊(δ₁ x : ℝ)⌋₊ ≤ M := by omega
      exact ⟨(reg_floor_eq_of_le h hle1).symm.trans hf1, (reg_fract_zero_iff h hle1).mp hfr1⟩
    · rintro ⟨hf2, hfr2⟩
      have hle2 : ⌊(δ₂ x : ℝ)⌋₊ ≤ M := by omega
      have hle1 : ⌊(δ₁ x : ℝ)⌋₊ ≤ M := (reg_le_M_iff h x).mpr hle2
      exact ⟨(reg_floor_eq_of_le h hle1).trans hf2, (reg_fract_zero_iff h hle1).mpr hfr2⟩
  cases a with
  | lt x c => exact hlt_iff x c ha
  | le x c =>
    simp only [AtomicConstraint.eval, le_iff_lt_or_eq]
    rw [hlt_iff x c ha, heq_iff x c ha]
  | eq x c => exact heq_iff x c ha
  | ge x c =>
    simp only [AtomicConstraint.eval, ← not_lt]
    rw [hlt_iff x c ha]
  | gt x c =>
    change (c : ℝ) < (δ₁ x : ℝ) ↔ (c : ℝ) < (δ₂ x : ℝ)
    rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, hlt_iff x c ha, heq_iff x c ha]

private lemma reg_preserves_guard {X : Type} {M : ℕ} {δ₁ δ₂ : X → NNReal}
    (h : regionCode M δ₁ = regionCode M δ₂)
    {g : Guard X} (hg : guardMax g ≤ M) :
    evalGuard g δ₁ ↔ evalGuard g δ₂ := by
  constructor
  · intro h1 a ha
    exact (reg_preserves_atomic h (le_trans (le_guardMax ha) hg)).mp (h1 a ha)
  · intro h2 a ha
    exact (reg_preserves_atomic h (le_trans (le_guardMax ha) hg)).mpr (h2 a ha)

private lemma evalGuard_convex_delay {X : Type} (g : Guard X) (δ : X → NNReal) (t : NNReal)
    (h0 : evalGuard g δ) (ht : evalGuard g (delay δ t)) :
    ∀ u : NNReal, u ≤ t → evalGuard g (delay δ u) := by
  intro u hu a ha
  have ha0 := h0 a ha
  have hat := ht a ha
  have hu' : (u : ℝ) ≤ (t : ℝ) := hu
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := u.coe_nonneg
  cases a with
  | lt x c =>
    change (δ x : ℝ) + (u : ℝ) < (c : ℝ)
    change (δ x : ℝ) + (t : ℝ) < (c : ℝ) at hat
    linarith
  | le x c =>
    change (δ x : ℝ) + (u : ℝ) ≤ (c : ℝ)
    change (δ x : ℝ) + (t : ℝ) ≤ (c : ℝ) at hat
    linarith
  | eq x c =>
    change (δ x : ℝ) + (u : ℝ) = (c : ℝ)
    change (δ x : ℝ) = (c : ℝ) at ha0
    change (δ x : ℝ) + (t : ℝ) = (c : ℝ) at hat
    linarith
  | ge x c =>
    change (c : ℝ) ≤ (δ x : ℝ) + (u : ℝ)
    change (c : ℝ) ≤ (δ x : ℝ) at ha0
    linarith
  | gt x c =>
    change (c : ℝ) < (δ x : ℝ) + (u : ℝ)
    change (c : ℝ) < (δ x : ℝ) at ha0
    linarith

private lemma reg_preserves_reset {X : Type} {M : ℕ} {δ₁ δ₂ : X → NNReal}
    (h : regionCode M δ₁ = regionCode M δ₂) (r : X → Bool) :
    regionCode M (resetClocks r δ₁) = regionCode M (resetClocks r δ₂) := by
  have hfl : ∀ x : X,
      min ⌊(resetClocks r δ₁ x : ℝ)⌋₊ (M + 1) = min ⌊(resetClocks r δ₂ x : ℝ)⌋₊ (M + 1) := by
    intro x
    unfold resetClocks
    cases r x
    · simpa using reg_intPart_eq h x
    · simp
  have hfr0 : ∀ x : X,
      (⌊(resetClocks r δ₁ x : ℝ)⌋₊ ≤ M ∧ Int.fract (resetClocks r δ₁ x : ℝ) = 0) ↔
      (⌊(resetClocks r δ₂ x : ℝ)⌋₊ ≤ M ∧ Int.fract (resetClocks r δ₂ x : ℝ) = 0) := by
    intro x
    unfold resetClocks
    cases r x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h2 := congr_arg (fun r : RegionCode X M => r.2.1 x) h
      dsimp only [regionCode] at h2
      exact decide_eq_decide.mp h2
    · simp
  have hfrle : ∀ x y : X,
      (⌊(resetClocks r δ₁ x : ℝ)⌋₊ ≤ M ∧ ⌊(resetClocks r δ₁ y : ℝ)⌋₊ ≤ M ∧
        Int.fract (resetClocks r δ₁ x : ℝ) ≤ Int.fract (resetClocks r δ₁ y : ℝ)) ↔
      (⌊(resetClocks r δ₂ x : ℝ)⌋₊ ≤ M ∧ ⌊(resetClocks r δ₂ y : ℝ)⌋₊ ≤ M ∧
        Int.fract (resetClocks r δ₂ x : ℝ) ≤ Int.fract (resetClocks r δ₂ y : ℝ)) := by
    intro x y
    unfold resetClocks
    cases hrx : r x <;> cases hry : r y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h3 := congr_arg (fun r : RegionCode X M => r.2.2 x y) h
      dsimp only [regionCode] at h3
      exact decide_eq_decide.mp h3
    · simp only [Bool.false_eq_true, ↓reduceIte, NNReal.coe_zero, Nat.floor_zero, Nat.zero_le,
        true_and, Int.fract_zero]
      constructor
      · rintro ⟨hx1, hle1⟩
        have hf1 : Int.fract (δ₁ x : ℝ) = 0 := le_antisymm hle1 (Int.fract_nonneg _)
        exact ⟨(reg_le_M_iff h x).mp hx1, le_of_eq ((reg_fract_zero_iff h hx1).mp hf1)⟩
      · rintro ⟨hx2, hle2⟩
        have hx1 : ⌊(δ₁ x : ℝ)⌋₊ ≤ M := (reg_le_M_iff h x).mpr hx2
        have hf2 : Int.fract (δ₂ x : ℝ) = 0 := le_antisymm hle2 (Int.fract_nonneg _)
        exact ⟨hx1, le_of_eq ((reg_fract_zero_iff h hx1).mpr hf2)⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, NNReal.coe_zero, Nat.floor_zero, Nat.zero_le,
        true_and, Int.fract_zero, Int.fract_nonneg, and_true]
      exact reg_le_M_iff h y
    · simp
  refine Prod.ext (funext fun x => Fin.ext (hfl x)) (Prod.ext ?_ ?_)
  · funext x
    dsimp only [regionCode]
    exact decide_eq_decide.mpr (hfr0 x)
  · funext x y
    dsimp only [regionCode]
    exact decide_eq_decide.mpr (hfrle x y)

private lemma reg_preserves_nat_delay {X : Type} {M : ℕ} {δ₁ δ₂ : X → NNReal}
    (h : regionCode M δ₁ = regionCode M δ₂) (k : ℕ) :
    regionCode M (delay δ₁ (k : NNReal)) = regionCode M (delay δ₂ (k : NNReal)) := by
  have hfl_add : ∀ (δ : X → NNReal) (x : X),
      ⌊(delay δ (k : NNReal) x : ℝ)⌋₊ = ⌊(δ x : ℝ)⌋₊ + k := by
    intro δ x
    change ⌊(δ x : ℝ) + (k : ℝ)⌋₊ = ⌊(δ x : ℝ)⌋₊ + k
    exact Nat.floor_add_natCast (δ x).coe_nonneg k
  have hfr_add : ∀ (δ : X → NNReal) (x : X),
      Int.fract (delay δ (k : NNReal) x : ℝ) = Int.fract (δ x : ℝ) := by
    intro δ x
    change Int.fract ((δ x : ℝ) + (k : ℝ)) = Int.fract (δ x : ℝ)
    exact Int.fract_add_natCast (δ x : ℝ) k
  refine Prod.ext (funext fun x => Fin.ext ?_) (Prod.ext ?_ ?_)
  · simp only [regionCode, hfl_add]
    have h1 := reg_intPart_eq h x
    omega
  · funext x
    dsimp only [regionCode]
    rw [decide_eq_decide, hfl_add, hfl_add, hfr_add, hfr_add]
    have h1 := reg_intPart_eq h x
    constructor
    · rintro ⟨hle1, hf1⟩
      have hx1 : ⌊(δ₁ x : ℝ)⌋₊ ≤ M := by omega
      exact ⟨by omega, (reg_fract_zero_iff h hx1).mp hf1⟩
    · rintro ⟨hle2, hf2⟩
      have hx2 : ⌊(δ₂ x : ℝ)⌋₊ ≤ M := by omega
      have hx1 : ⌊(δ₁ x : ℝ)⌋₊ ≤ M := (reg_le_M_iff h x).mpr hx2
      exact ⟨by omega, (reg_fract_zero_iff h hx1).mpr hf2⟩
  · funext x y
    dsimp only [regionCode]
    rw [decide_eq_decide, hfl_add, hfl_add, hfl_add, hfl_add, hfr_add, hfr_add, hfr_add, hfr_add]
    have hx := reg_intPart_eq h x
    have hy := reg_intPart_eq h y
    constructor
    · rintro ⟨hle1x, hle1y, hfr⟩
      have hx1 : ⌊(δ₁ x : ℝ)⌋₊ ≤ M := by omega
      have hy1 : ⌊(δ₁ y : ℝ)⌋₊ ≤ M := by omega
      exact ⟨by omega, by omega, (reg_fract_le_iff h hx1 hy1).mp hfr⟩
    · rintro ⟨hle2x, hle2y, hfr⟩
      have hx1 : ⌊(δ₁ x : ℝ)⌋₊ ≤ M := by omega
      have hy1 : ⌊(δ₁ y : ℝ)⌋₊ ≤ M := by omega
      exact ⟨by omega, by omega, (reg_fract_le_iff h hx1 hy1).mpr hfr⟩

private lemma floor_add_small (r : NNReal) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (Int.fract (r : ℝ) < 1 - s →
      ⌊(r : ℝ) + s⌋₊ = ⌊(r : ℝ)⌋₊ ∧ Int.fract ((r : ℝ) + s) = Int.fract (r : ℝ) + s) ∧
    (1 - s ≤ Int.fract (r : ℝ) →
      ⌊(r : ℝ) + s⌋₊ = ⌊(r : ℝ)⌋₊ + 1 ∧ Int.fract ((r : ℝ) + s) = Int.fract (r : ℝ) + s - 1) := by
  have hsplit : (r : ℝ) + s = (⌊(r : ℝ)⌋₊ : ℝ) + (Int.fract (r : ℝ) + s) := by
    linarith [natFloor_add_fract_nnreal r]
  have hfr0 : 0 ≤ Int.fract (r : ℝ) := Int.fract_nonneg _
  have hfr1 : Int.fract (r : ℝ) < 1 := Int.fract_lt_one _
  constructor
  · intro hlt
    have hfl : ⌊(r : ℝ) + s⌋₊ = ⌊(r : ℝ)⌋₊ := by
      rw [Nat.floor_eq_iff (by linarith [r.coe_nonneg])]
      constructor <;> linarith
    refine ⟨hfl, ?_⟩
    have hflZ : ⌊(r : ℝ) + s⌋ = (⌊(r : ℝ)⌋₊ : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [Int.fract, hflZ]
    push_cast
    linarith
  · intro hge
    have hfl : ⌊(r : ℝ) + s⌋₊ = ⌊(r : ℝ)⌋₊ + 1 := by
      rw [Nat.floor_eq_iff (by linarith [r.coe_nonneg])]
      push_cast
      constructor <;> linarith
    refine ⟨hfl, ?_⟩
    have hflZ : ⌊(r : ℝ) + s⌋ = (⌊(r : ℝ)⌋₊ : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [Int.fract, hflZ]
    push_cast
    linarith

private lemma reg_preserves_small_delay_of_cut {X : Type} {M : ℕ} {δ₁ δ₂ : X → NNReal}
    (h : regionCode M δ₁ = regionCode M δ₂)
    {s₁ s₂ : NNReal} (hs₁ : (s₁ : ℝ) < 1) (hs₂ : (s₂ : ℝ) < 1)
    (hzero : (s₁ : ℝ) = 0 ↔ (s₂ : ℝ) = 0)
    (hlt : ∀ x : X, ⌊(δ₁ x : ℝ)⌋₊ ≤ M →
      (Int.fract (δ₁ x : ℝ) < 1 - (s₁ : ℝ) ↔ Int.fract (δ₂ x : ℝ) < 1 - (s₂ : ℝ)))
    (heq : ∀ x : X, ⌊(δ₁ x : ℝ)⌋₊ ≤ M →
      (Int.fract (δ₁ x : ℝ) = 1 - (s₁ : ℝ) ↔ Int.fract (δ₂ x : ℝ) = 1 - (s₂ : ℝ))) :
    regionCode M (delay δ₁ s₁) = regionCode M (delay δ₂ s₂) := by
  have hfl_eq : ∀ x : X,
      min ⌊(delay δ₁ s₁ x : ℝ)⌋₊ (M + 1) = min ⌊(delay δ₂ s₂ x : ℝ)⌋₊ (M + 1) := by
    intro x
    by_cases hx : ⌊(δ₁ x : ℝ)⌋₊ ≤ M
    · have hflx : ⌊(δ₁ x : ℝ)⌋₊ = ⌊(δ₂ x : ℝ)⌋₊ := reg_floor_eq_of_le h hx
      by_cases hc : Int.fract (δ₁ x : ℝ) < 1 - (s₁ : ℝ)
      · have hc2 : Int.fract (δ₂ x : ℝ) < 1 - (s₂ : ℝ) := (hlt x hx).mp hc
        have h1 := (floor_add_small (δ₁ x) s₁.coe_nonneg hs₁).1 hc
        have h2 := (floor_add_small (δ₂ x) s₂.coe_nonneg hs₂).1 hc2
        change min ⌊(δ₁ x : ℝ) + (s₁ : ℝ)⌋₊ (M + 1) = min ⌊(δ₂ x : ℝ) + (s₂ : ℝ)⌋₊ (M + 1)
        rw [h1.1, h2.1, hflx]
      · push Not at hc
        have hc2 : 1 - (s₂ : ℝ) ≤ Int.fract (δ₂ x : ℝ) := by
          by_contra hlt2
          push Not at hlt2
          exact (not_lt.mpr hc) ((hlt x hx).mpr hlt2)
        have h1 := (floor_add_small (δ₁ x) s₁.coe_nonneg hs₁).2 hc
        have h2 := (floor_add_small (δ₂ x) s₂.coe_nonneg hs₂).2 hc2
        change min ⌊(δ₁ x : ℝ) + (s₁ : ℝ)⌋₊ (M + 1) = min ⌊(δ₂ x : ℝ) + (s₂ : ℝ)⌋₊ (M + 1)
        rw [h1.1, h2.1, hflx]
    · push Not at hx
      have hx2 : M < ⌊(δ₂ x : ℝ)⌋₊ := by
        have := reg_le_M_iff h x
        omega
      have hge1 : M + 1 ≤ ⌊(δ₁ x : ℝ) + (s₁ : ℝ)⌋₊ := by
        have := Nat.floor_mono (show (δ₁ x : ℝ) ≤ (δ₁ x : ℝ) + (s₁ : ℝ) by linarith [s₁.coe_nonneg])
        omega
      have hge2 : M + 1 ≤ ⌊(δ₂ x : ℝ) + (s₂ : ℝ)⌋₊ := by
        have := Nat.floor_mono (show (δ₂ x : ℝ) ≤ (δ₂ x : ℝ) + (s₂ : ℝ) by linarith [s₂.coe_nonneg])
        omega
      change min ⌊(δ₁ x : ℝ) + (s₁ : ℝ)⌋₊ (M + 1) = min ⌊(δ₂ x : ℝ) + (s₂ : ℝ)⌋₊ (M + 1)
      omega
  have hfr0_char : ∀ (δ : X → NNReal) (s : NNReal) (_hs : (s : ℝ) < 1) (x : X),
      Int.fract ((δ x : ℝ) + (s : ℝ)) = 0 ↔
        ((s : ℝ) = 0 ∧ Int.fract (δ x : ℝ) = 0) ∨ Int.fract (δ x : ℝ) = 1 - (s : ℝ) := by
    intro δ s hs x
    by_cases hc : Int.fract (δ x : ℝ) < 1 - (s : ℝ)
    · have h1 := (floor_add_small (δ x) s.coe_nonneg hs).1 hc
      rw [h1.2]
      have hfr0 := Int.fract_nonneg (δ x : ℝ)
      have hs0 := s.coe_nonneg
      constructor
      · intro hsum; left; constructor <;> linarith
      · rintro (⟨h0, hf0⟩ | hbad)
        · linarith
        · linarith
    · push Not at hc
      have h1 := (floor_add_small (δ x) s.coe_nonneg hs).2 hc
      rw [h1.2]
      have hfr1 := Int.fract_lt_one (δ x : ℝ)
      constructor
      · intro hsum; right; linarith
      · rintro (⟨h0, _⟩ | heq')
        · linarith
        · linarith
  have hfr0_iff : ∀ x : X,
      (⌊(delay δ₁ s₁ x : ℝ)⌋₊ ≤ M ∧ Int.fract (delay δ₁ s₁ x : ℝ) = 0) ↔
      (⌊(delay δ₂ s₂ x : ℝ)⌋₊ ≤ M ∧ Int.fract (delay δ₂ s₂ x : ℝ) = 0) := by
    intro x
    have hmin := hfl_eq x
    have hle_iff : ⌊(delay δ₁ s₁ x : ℝ)⌋₊ ≤ M ↔ ⌊(delay δ₂ s₂ x : ℝ)⌋₊ ≤ M := by omega
    by_cases hle1 : ⌊(delay δ₁ s₁ x : ℝ)⌋₊ ≤ M
    · have hx1 : ⌊(δ₁ x : ℝ)⌋₊ ≤ M := by
        have := Nat.floor_mono (show (δ₁ x : ℝ) ≤ (δ₁ x : ℝ) + (s₁ : ℝ) by linarith [s₁.coe_nonneg])
        exact le_trans this hle1
      have hle2 : ⌊(delay δ₂ s₂ x : ℝ)⌋₊ ≤ M := hle_iff.mp hle1
      simp only [hle1, hle2, true_and]
      change Int.fract ((δ₁ x : ℝ) + (s₁ : ℝ)) = 0 ↔ Int.fract ((δ₂ x : ℝ) + (s₂ : ℝ)) = 0
      rw [hfr0_char δ₁ s₁ hs₁ x, hfr0_char δ₂ s₂ hs₂ x, hzero, reg_fract_zero_iff h hx1, heq x hx1]
    · have hle2 : ¬ ⌊(delay δ₂ s₂ x : ℝ)⌋₊ ≤ M := fun h2 => hle1 (hle_iff.mpr h2)
      simp [hle1, hle2]
  have hfrle_char : ∀ (δ : X → NNReal) (s : NNReal) (_hs : (s : ℝ) < 1) (x y : X),
      Int.fract ((δ x : ℝ) + (s : ℝ)) ≤ Int.fract ((δ y : ℝ) + (s : ℝ)) ↔
        (Int.fract (δ x : ℝ) < 1 - (s : ℝ) ∧ Int.fract (δ y : ℝ) < 1 - (s : ℝ) ∧
          Int.fract (δ x : ℝ) ≤ Int.fract (δ y : ℝ)) ∨
        (1 - (s : ℝ) ≤ Int.fract (δ x : ℝ) ∧ 1 - (s : ℝ) ≤ Int.fract (δ y : ℝ) ∧
          Int.fract (δ x : ℝ) ≤ Int.fract (δ y : ℝ)) ∨
        (1 - (s : ℝ) ≤ Int.fract (δ x : ℝ) ∧ Int.fract (δ y : ℝ) < 1 - (s : ℝ)) := by
    intro δ s hs x y
    have hfx0 := Int.fract_nonneg (δ x : ℝ)
    have hfx1 := Int.fract_lt_one (δ x : ℝ)
    have hfy0 := Int.fract_nonneg (δ y : ℝ)
    have hfy1 := Int.fract_lt_one (δ y : ℝ)
    by_cases hx : Int.fract (δ x : ℝ) < 1 - (s : ℝ) <;>
      by_cases hy : Int.fract (δ y : ℝ) < 1 - (s : ℝ)
    · rw [(floor_add_small (δ x) s.coe_nonneg hs).1 hx |>.2,
        (floor_add_small (δ y) s.coe_nonneg hs).1 hy |>.2]
      constructor
      · intro hle; left; exact ⟨hx, hy, by linarith⟩
      · rintro (⟨_, _, hle⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩) <;> linarith
    · push Not at hy
      rw [(floor_add_small (δ x) s.coe_nonneg hs).1 hx |>.2,
        (floor_add_small (δ y) s.coe_nonneg hs).2 hy |>.2]
      constructor
      · intro hle; linarith
      · rintro (⟨_, hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩) <;> linarith
    · push Not at hx
      rw [(floor_add_small (δ x) s.coe_nonneg hs).2 hx |>.2,
        (floor_add_small (δ y) s.coe_nonneg hs).1 hy |>.2]
      constructor
      · intro _; right; right; exact ⟨hx, hy⟩
      · intro _; linarith
    · push Not at hx hy
      rw [(floor_add_small (δ x) s.coe_nonneg hs).2 hx |>.2,
        (floor_add_small (δ y) s.coe_nonneg hs).2 hy |>.2]
      constructor
      · intro hle; right; left; exact ⟨hx, hy, by linarith⟩
      · rintro (⟨hbad, _⟩ | ⟨_, _, hle⟩ | ⟨_, hbad⟩) <;> linarith
  have hfrle_iff : ∀ x y : X,
      (⌊(delay δ₁ s₁ x : ℝ)⌋₊ ≤ M ∧ ⌊(delay δ₁ s₁ y : ℝ)⌋₊ ≤ M ∧
        Int.fract (delay δ₁ s₁ x : ℝ) ≤ Int.fract (delay δ₁ s₁ y : ℝ)) ↔
      (⌊(delay δ₂ s₂ x : ℝ)⌋₊ ≤ M ∧ ⌊(delay δ₂ s₂ y : ℝ)⌋₊ ≤ M ∧
        Int.fract (delay δ₂ s₂ x : ℝ) ≤ Int.fract (delay δ₂ s₂ y : ℝ)) := by
    intro x y
    have hminx := hfl_eq x
    have hminy := hfl_eq y
    have hlex : ⌊(delay δ₁ s₁ x : ℝ)⌋₊ ≤ M ↔ ⌊(delay δ₂ s₂ x : ℝ)⌋₊ ≤ M := by omega
    have hley : ⌊(delay δ₁ s₁ y : ℝ)⌋₊ ≤ M ↔ ⌊(delay δ₂ s₂ y : ℝ)⌋₊ ≤ M := by omega
    by_cases h1 : ⌊(delay δ₁ s₁ x : ℝ)⌋₊ ≤ M ∧ ⌊(delay δ₁ s₁ y : ℝ)⌋₊ ≤ M
    · have h2 : ⌊(delay δ₂ s₂ x : ℝ)⌋₊ ≤ M ∧ ⌊(delay δ₂ s₂ y : ℝ)⌋₊ ≤ M :=
        ⟨hlex.mp h1.1, hley.mp h1.2⟩
      have hx1 : ⌊(δ₁ x : ℝ)⌋₊ ≤ M := le_trans
        (Nat.floor_mono (show (δ₁ x : ℝ) ≤ (δ₁ x : ℝ) + (s₁ : ℝ) by linarith [s₁.coe_nonneg])) h1.1
      have hy1 : ⌊(δ₁ y : ℝ)⌋₊ ≤ M := le_trans
        (Nat.floor_mono (show (δ₁ y : ℝ) ≤ (δ₁ y : ℝ) + (s₁ : ℝ) by linarith [s₁.coe_nonneg])) h1.2
      simp only [h1.1, h1.2, h2.1, h2.2, true_and]
      have hge_x : 1 - (s₁ : ℝ) ≤ Int.fract (δ₁ x : ℝ) ↔ 1 - (s₂ : ℝ) ≤ Int.fract (δ₂ x : ℝ) := by
        rw [← not_lt, ← not_lt, hlt x hx1]
      have hge_y : 1 - (s₁ : ℝ) ≤ Int.fract (δ₁ y : ℝ) ↔ 1 - (s₂ : ℝ) ≤ Int.fract (δ₂ y : ℝ) := by
        rw [← not_lt, ← not_lt, hlt y hy1]
      change Int.fract ((δ₁ x : ℝ) + (s₁ : ℝ)) ≤ Int.fract ((δ₁ y : ℝ) + (s₁ : ℝ)) ↔
        Int.fract ((δ₂ x : ℝ) + (s₂ : ℝ)) ≤ Int.fract ((δ₂ y : ℝ) + (s₂ : ℝ))
      rw [hfrle_char δ₁ s₁ hs₁ x y, hfrle_char δ₂ s₂ hs₂ x y,
        hlt x hx1, hlt y hy1, hge_x, hge_y, reg_fract_le_iff h hx1 hy1]
    · have h2 : ¬ (⌊(delay δ₂ s₂ x : ℝ)⌋₊ ≤ M ∧ ⌊(delay δ₂ s₂ y : ℝ)⌋₊ ≤ M) :=
        fun h2' => h1 ⟨hlex.mpr h2'.1, hley.mpr h2'.2⟩
      constructor
      · intro h'; exact False.elim (h1 ⟨h'.1, h'.2.1⟩)
      · intro h'; exact False.elim (h2 ⟨h'.1, h'.2.1⟩)
  refine Prod.ext (funext fun x => Fin.ext (hfl_eq x)) (Prod.ext ?_ ?_)
  · funext x
    dsimp only [regionCode]
    exact decide_eq_decide.mpr (hfr0_iff x)
  · funext x y
    dsimp only [regionCode]
    exact decide_eq_decide.mpr (hfrle_iff x y)

private lemma exists_small_delay_bisim {X : Type} [Fintype X] {M : ℕ} {δ₁ δ₂ : X → NNReal}
    (h : regionCode M δ₁ = regionCode M δ₂)
    {s₁ : NNReal} (hs₁ : (s₁ : ℝ) < 1) :
    ∃ s₂ : NNReal, (s₂ : ℝ) < 1 ∧ regionCode M (delay δ₁ s₁) = regionCode M (delay δ₂ s₂) := by
  classical
  by_cases hs0 : (s₁ : ℝ) = 0
  · refine ⟨0, by simp, reg_preserves_small_delay_of_cut h hs₁ (by simp) (by simp [hs0]) ?_ ?_⟩
    · intro x _
      have h1 : Int.fract (δ₁ x : ℝ) < 1 := Int.fract_lt_one _
      have h2 : Int.fract (δ₂ x : ℝ) < 1 := Int.fract_lt_one _
      simp [hs0, h1, h2]
    · intro x _
      have h1 : Int.fract (δ₁ x : ℝ) ≠ 1 := (Int.fract_lt_one _).ne
      have h2 : Int.fract (δ₂ x : ℝ) ≠ 1 := (Int.fract_lt_one _).ne
      simp [hs0, h1, h2]
  · have hs₁_pos : 0 < (s₁ : ℝ) := lt_of_le_of_ne s₁.coe_nonneg (Ne.symm hs0)
    by_cases hhit : ∃ x₀ : X, ⌊(δ₁ x₀ : ℝ)⌋₊ ≤ M ∧ Int.fract (δ₁ x₀ : ℝ) = 1 - (s₁ : ℝ)
    · rcases hhit with ⟨x₀, hx₀, hfx₀⟩
      have hfx₀_ne0 : Int.fract (δ₁ x₀ : ℝ) ≠ 0 := by linarith
      have hf2_ne0 : Int.fract (δ₂ x₀ : ℝ) ≠ 0 := fun h0 =>
        hfx₀_ne0 ((reg_fract_zero_iff h hx₀).mpr h0)
      have hf2_pos : 0 < Int.fract (δ₂ x₀ : ℝ) :=
        lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hf2_ne0)
      have hf2_lt1 : Int.fract (δ₂ x₀ : ℝ) < 1 := Int.fract_lt_one _
      let s₂ : NNReal := ⟨1 - Int.fract (δ₂ x₀ : ℝ), by linarith⟩
      have hs₂_lt1 : (s₂ : ℝ) < 1 := by change 1 - Int.fract (δ₂ x₀ : ℝ) < 1; linarith
      have hs₂_ne0 : (s₂ : ℝ) ≠ 0 := by change 1 - Int.fract (δ₂ x₀ : ℝ) ≠ 0; linarith
      have hcut2 : 1 - (s₂ : ℝ) = Int.fract (δ₂ x₀ : ℝ) := by
        change 1 - (1 - Int.fract (δ₂ x₀ : ℝ)) = Int.fract (δ₂ x₀ : ℝ)
        ring
      refine ⟨s₂, hs₂_lt1, reg_preserves_small_delay_of_cut h hs₁ hs₂_lt1
        (by simp [hs0, hs₂_ne0]) ?_ ?_⟩
      · intro x hx
        rw [← hfx₀, hcut2]
        exact reg_fract_lt_iff h hx hx₀
      · intro x hx
        rw [← hfx₀, hcut2]
        exact reg_fract_eq_iff h hx hx₀
    · push Not at hhit
      let L : Finset X := Finset.univ.filter fun x =>
        ⌊(δ₁ x : ℝ)⌋₊ ≤ M ∧ Int.fract (δ₁ x : ℝ) < 1 - (s₁ : ℝ)
      let R : Finset X := Finset.univ.filter fun x =>
        ⌊(δ₁ x : ℝ)⌋₊ ≤ M ∧ 1 - (s₁ : ℝ) < Int.fract (δ₁ x : ℝ)
      let f₂ : X → ℝ := fun x => Int.fract (δ₂ x : ℝ)
      let lo : ℝ := if hL : L.Nonempty then (L.image f₂).max' (hL.image f₂) else 0
      let hi : ℝ := if hR : R.Nonempty then (R.image f₂).min' (hR.image f₂) else 1
      have hlo_ge0 : 0 ≤ lo := by
        dsimp only [lo]
        split_ifs with hL
        · obtain ⟨x, hxL, hfx⟩ := Finset.mem_image.mp (Finset.max'_mem (L.image f₂) (hL.image f₂))
          rw [← hfx]
          exact Int.fract_nonneg _
        · exact le_rfl
      have hhi_le1 : hi ≤ 1 := by
        dsimp only [hi]
        split_ifs with hR
        · obtain ⟨y, _, hfy⟩ := Finset.mem_image.mp (Finset.min'_mem (R.image f₂) (hR.image f₂))
          rw [← hfy]
          exact (Int.fract_lt_one _).le
        · exact le_rfl
      have hlo_lt_hi : lo < hi := by
        by_cases hL : L.Nonempty <;> by_cases hR : R.Nonempty <;>
          simp only [lo, hi, dif_pos, dif_neg, hL, hR, not_false_eq_true]
        · obtain ⟨x, hxL, hfx⟩ := Finset.mem_image.mp (Finset.max'_mem (L.image f₂) (hL.image f₂))
          obtain ⟨y, hyR, hfy⟩ := Finset.mem_image.mp (Finset.min'_mem (R.image f₂) (hR.image f₂))
          rw [← hfx, ← hfy]
          have hx' := (Finset.mem_filter.mp hxL).2
          have hy' := (Finset.mem_filter.mp hyR).2
          exact (reg_fract_lt_iff h hx'.1 hy'.1).mp (lt_trans hx'.2 hy'.2)
        · obtain ⟨x, _, hfx⟩ := Finset.mem_image.mp (Finset.max'_mem (L.image f₂) (hL.image f₂))
          rw [← hfx]
          exact Int.fract_lt_one _
        · obtain ⟨y, hyR, hfy⟩ := Finset.mem_image.mp (Finset.min'_mem (R.image f₂) (hR.image f₂))
          rw [← hfy]
          have hy' := (Finset.mem_filter.mp hyR).2
          have h1ne : Int.fract (δ₁ y : ℝ) ≠ 0 := by linarith
          have h2ne : Int.fract (δ₂ y : ℝ) ≠ 0 := fun h0 =>
            h1ne ((reg_fract_zero_iff h hy'.1).mpr h0)
          exact lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h2ne)
        · norm_num
      let m : ℝ := (lo + hi) / 2
      have hm_gt0 : 0 < m := by dsimp only [m]; linarith
      have hm_lt1 : m < 1 := by dsimp only [m]; linarith
      let s₂ : NNReal := ⟨1 - m, by linarith⟩
      have hs₂_lt1 : (s₂ : ℝ) < 1 := by change 1 - m < 1; linarith
      have hs₂_ne0 : (s₂ : ℝ) ≠ 0 := by change 1 - m ≠ 0; linarith
      have hcut2 : 1 - (s₂ : ℝ) = m := by change 1 - (1 - m) = m; ring
      have hL_lt : ∀ x ∈ L, f₂ x < m := by
        intro x hxL
        have hLne : L.Nonempty := ⟨x, hxL⟩
        have hle : f₂ x ≤ lo := by
          dsimp only [lo]
          rw [dif_pos hLne]
          exact Finset.le_max' (L.image f₂) (f₂ x) (Finset.mem_image_of_mem f₂ hxL)
        dsimp only [m]
        linarith
      have hR_gt : ∀ y ∈ R, m < f₂ y := by
        intro y hyR
        have hRne : R.Nonempty := ⟨y, hyR⟩
        have hle : hi ≤ f₂ y := by
          dsimp only [hi]
          rw [dif_pos hRne]
          exact Finset.min'_le (R.image f₂) (f₂ y) (Finset.mem_image_of_mem f₂ hyR)
        dsimp only [m]
        linarith
      refine ⟨s₂, hs₂_lt1, reg_preserves_small_delay_of_cut h hs₁ hs₂_lt1
        (by simp [hs0, hs₂_ne0]) ?_ ?_⟩
      · intro x hx
        rw [hcut2]
        constructor
        · intro hlt1
          exact hL_lt x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, hlt1⟩)
        · intro hlt2
          by_contra hge1
          push Not at hge1
          have hgt1 : 1 - (s₁ : ℝ) < Int.fract (δ₁ x : ℝ) :=
            lt_of_le_of_ne hge1 (Ne.symm (hhit x hx))
          have hgt2 : m < f₂ x := hR_gt x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, hgt1⟩)
          linarith
      · intro x hx
        rw [hcut2]
        have hne1 : Int.fract (δ₁ x : ℝ) ≠ 1 - (s₁ : ℝ) := hhit x hx
        have hne2 : Int.fract (δ₂ x : ℝ) ≠ m := by
          rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
          · exact (hL_lt x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, hlt1⟩)).ne
          · exact (hR_gt x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, hgt1⟩)).ne'
        exact ⟨fun h1 => False.elim (hne1 h1), fun h2 => False.elim (hne2 h2)⟩

private lemma exists_delay_bisim {X : Type} [Fintype X] {M : ℕ} {δ₁ δ₂ : X → NNReal}
    (h : regionCode M δ₁ = regionCode M δ₂) (t₁ : NNReal) :
    ∃ t₂ : NNReal, regionCode M (delay δ₁ t₁) = regionCode M (delay δ₂ t₂) := by
  let k : ℕ := ⌊(t₁ : ℝ)⌋₊
  let s₁ : NNReal := ⟨Int.fract (t₁ : ℝ), Int.fract_nonneg _⟩
  have ht₁ : t₁ = (k : NNReal) + s₁ := by
    apply Subtype.ext
    change (t₁ : ℝ) = (k : ℝ) + Int.fract (t₁ : ℝ)
    exact (natFloor_add_fract_nnreal t₁).symm
  have hk : regionCode M (delay δ₁ (k : NNReal)) = regionCode M (delay δ₂ (k : NNReal)) :=
    reg_preserves_nat_delay h k
  obtain ⟨s₂, _, hs₂⟩ := exists_small_delay_bisim hk (s₁ := s₁) (Int.fract_lt_one _)
  refine ⟨(k : NNReal) + s₂, ?_⟩
  have hadd : ∀ (δ : X → NNReal) (a b : NNReal), delay (delay δ a) b = delay δ (a + b) := by
    intro δ a b
    funext x
    simp [delay, add_assoc]
  rw [ht₁, ← hadd δ₁ (k : NNReal) s₁, ← hadd δ₂ (k : NNReal) s₂]
  exact hs₂

private lemma step_bisim {Q X : Type} [Fintype Q] [Fintype X]
    (A : TimedAutomaton Q X) {s₁ s₂ s₁' : Q × (X → NNReal)}
    (hq : s₁.1 = s₂.1)
    (hreg : regionCode (automatonMax A) s₁.2 = regionCode (automatonMax A) s₂.2)
    (hstep : Step A s₁ s₁') :
    ∃ s₂' : Q × (X → NNReal),
      s₁'.1 = s₂'.1 ∧
      regionCode (automatonMax A) s₁'.2 = regionCode (automatonMax A) s₂'.2 ∧
      Step A s₂ s₂' := by
  rcases hstep with ⟨e, he, hsrc, hdst, t₁, hinv₁, hguard₁, hreset₁, hinv₁'⟩
  obtain ⟨t₂, ht₂⟩ := exists_delay_bisim hreg t₁
  let δ₂' : X → NNReal := resetClocks e.reset (delay s₂.2 t₂)
  have hreg' : regionCode (automatonMax A) s₁'.2 = regionCode (automatonMax A) δ₂' := by
    rw [hreset₁]
    exact reg_preserves_reset ht₂ e.reset
  have hinv₂_0 : evalGuard (A.inv s₂.1) s₂.2 := by
    rw [← hq]
    have h0 : delay s₁.2 0 = s₁.2 := funext fun x => add_zero (s₁.2 x)
    exact (reg_preserves_guard hreg (inv_le_automatonMax A s₁.1)).mp (h0 ▸ hinv₁ 0 bot_le)
  have hinv₂_t : evalGuard (A.inv s₂.1) (delay s₂.2 t₂) := by
    rw [← hq]
    exact (reg_preserves_guard ht₂ (inv_le_automatonMax A s₁.1)).mp (hinv₁ t₁ le_rfl)
  have hinv₂ : ∀ u : NNReal, u ≤ t₂ → evalGuard (A.inv s₂.1) (delay s₂.2 u) :=
    evalGuard_convex_delay (A.inv s₂.1) s₂.2 t₂ hinv₂_0 hinv₂_t
  have hguard₂ : evalGuard e.guard (delay s₂.2 t₂) :=
    (reg_preserves_guard ht₂ (trans_le_automatonMax A he)).mp hguard₁
  have hinv₂' : evalGuard (A.inv s₁'.1) δ₂' :=
    (reg_preserves_guard hreg' (inv_le_automatonMax A s₁'.1)).mp hinv₁'
  exact ⟨(s₁'.1, δ₂'), rfl, hreg',
    ⟨e, he, hsrc.trans hq, hdst, t₂, hinv₂, hguard₂, rfl, hinv₂'⟩⟩

private lemma exists_inf_trace_of_repeat {Q X : Type} [Fintype Q] [Fintype X]
    (A : TimedAutomaton Q X) (n : ℕ) (c : Fin (n + 1) → Q × (X → NNReal))
    (hc : ∀ k : Fin n, Step A (c k.castSucc) (c k.succ))
    {i j : ℕ} (hij : i < j) (hjn : j ≤ n)
    (hq : (c ⟨i, by omega⟩).1 = (c ⟨j, by omega⟩).1)
    (hreg : regionCode (automatonMax A) (c ⟨i, by omega⟩).2 =
      regionCode (automatonMax A) (c ⟨j, by omega⟩).2) :
    ∃ inf : ℕ → Q × (X → NNReal),
      inf 0 = c 0 ∧ ∀ k : ℕ, Step A (inf k) (inf (k + 1)) := by
  let State : Type :=
    { p : (Q × (X → NNReal)) × Fin j //
      p.1.1 = (c ⟨p.2.val, by omega⟩).1 ∧
      regionCode (automatonMax A) p.1.2 = regionCode (automatonMax A) (c ⟨p.2.val, by omega⟩).2 }
  let init : State := ⟨(c 0, ⟨0, by omega⟩), rfl, rfl⟩
  let nextStep : ∀ st : State, { st' : State // Step A st.1.1 st'.1.1 } := fun st => by
    have hst_step : Step A (c ⟨st.1.2.val, by omega⟩) (c ⟨st.1.2.val + 1, by omega⟩) := by
      have hk := hc ⟨st.1.2.val, by omega⟩
      exact hk
    have hex := step_bisim A st.2.1.symm st.2.2.symm hst_step
    let s' := Classical.choose hex
    have hs' := Classical.choose_spec hex
    by_cases hlt : st.1.2.val + 1 < j
    · exact ⟨⟨(s', ⟨st.1.2.val + 1, hlt⟩), hs'.1.symm, hs'.2.1.symm⟩, hs'.2.2⟩
    · have heqj : st.1.2.val + 1 = j := by omega
      have hidx : (⟨st.1.2.val + 1, by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ := Fin.ext heqj
      have hq' : s'.1 = (c ⟨i, by omega⟩).1 := by
        calc s'.1 = (c ⟨st.1.2.val + 1, by omega⟩).1 := hs'.1.symm
          _ = (c ⟨j, by omega⟩).1 := congrArg (fun idx => (c idx).1) hidx
          _ = (c ⟨i, by omega⟩).1 := hq.symm
      have hreg' : regionCode (automatonMax A) s'.2 =
          regionCode (automatonMax A) (c ⟨i, by omega⟩).2 := by
        calc regionCode (automatonMax A) s'.2
            = regionCode (automatonMax A) (c ⟨st.1.2.val + 1, by omega⟩).2 := hs'.2.1.symm
          _ = regionCode (automatonMax A) (c ⟨j, by omega⟩).2 :=
                congrArg (fun idx => regionCode (automatonMax A) (c idx).2) hidx
          _ = regionCode (automatonMax A) (c ⟨i, by omega⟩).2 := hreg.symm
      exact ⟨⟨(s', ⟨i, hij⟩), hq', hreg'⟩, hs'.2.2⟩
  let seq : ℕ → State := Nat.rec init (fun _ st => (nextStep st).1)
  refine ⟨fun k => (seq k).1.1, rfl, fun k => (nextStep (seq k)).2⟩

end RegionEquiv

end OMA.S_mo_283411_proof

theorem OMA.solution : type_of% @OMA.S_mo_283411.main := by
  classical
  intro Q X _ _ A q₀ δ₀ hterm
  let M : ℕ := OMA.S_mo_283411_proof.automatonMax A
  let B : ℕ := Fintype.card (Q × OMA.S_mo_283411_proof.RegionCode X M)
  have hbound : ∀ (n : ℕ) (c : Fin (n + 1) → Q × (X → NNReal)),
      c 0 = (q₀, δ₀) →
      (∀ i : Fin n, Step A (c i.castSucc) (c i.succ)) →
      n < B := by
    intro n c hc0 hsteps
    by_contra hge
    push Not at hge
    have hlt : Fintype.card (Q × OMA.S_mo_283411_proof.RegionCode X M) <
        Fintype.card (Fin (n + 1)) := by
      rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le hge
    let φ : Fin (n + 1) → Q × OMA.S_mo_283411_proof.RegionCode X M :=
      fun i => ((c i).1, OMA.S_mo_283411_proof.regionCode M (c i).2)
    obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hlt
    have hinf : ∃ inf : ℕ → Q × (X → NNReal),
        inf 0 = c 0 ∧ ∀ k : ℕ, Step A (inf k) (inf (k + 1)) := by
      have hq_ab : (c ⟨a.val, by omega⟩).1 = (c ⟨b.val, by omega⟩).1 := by
        simpa [φ] using congr_arg Prod.fst hab_eq
      have hreg_ab : OMA.S_mo_283411_proof.regionCode M (c ⟨a.val, by omega⟩).2 =
          OMA.S_mo_283411_proof.regionCode M (c ⟨b.val, by omega⟩).2 := by
        simpa [φ] using congr_arg Prod.snd hab_eq
      rcases lt_or_gt_of_ne hab_ne with hlt_ab | hgt_ab
      · exact OMA.S_mo_283411_proof.exists_inf_trace_of_repeat A n c hsteps
          (i := a.val) (j := b.val) hlt_ab (Nat.lt_succ_iff.mp b.isLt) hq_ab hreg_ab
      · exact OMA.S_mo_283411_proof.exists_inf_trace_of_repeat A n c hsteps
          (i := b.val) (j := a.val) hgt_ab (Nat.lt_succ_iff.mp a.isLt) hq_ab.symm hreg_ab.symm
    rcases hinf with ⟨inf, hinf0, hinf_steps⟩
    exact hterm ⟨inf, hinf0.trans hc0, hinf_steps⟩
  have htriv : ∃ c : Fin (0 + 1) → Q × (X → NNReal),
      c 0 = (q₀, δ₀) ∧ ∀ i : Fin 0, Step A (c i.castSucc) (c i.succ) :=
    ⟨fun _ => (q₀, δ₀), rfl, fun i => Fin.elim0 i⟩
  have hB_pos : 0 < B := hbound 0 (fun _ => (q₀, δ₀)) rfl (fun i => Fin.elim0 i)
  let S : Finset ℕ := (Finset.range B).filter fun n =>
    ∃ c : Fin (n + 1) → Q × (X → NNReal),
      c 0 = (q₀, δ₀) ∧ ∀ i : Fin n, Step A (c i.castSucc) (c i.succ)
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hB_pos, htriv⟩⟩
  refine ⟨S.max' hSne, (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, ?_⟩
  intro n c hc0 hsteps
  have hnB : n < B := hbound n c hc0 hsteps
  exact Finset.le_max' S n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnB, ⟨c, hc0, hsteps⟩⟩)
