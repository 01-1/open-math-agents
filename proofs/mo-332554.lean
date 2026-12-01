import OMAStatements.S_mo_332554

/-!
At fixed nonnegative total weight, minimize the positive cut weights with coefficients
`1 + |S| (|V| - |S|)`. Uncrossing makes the positive cuts laminar. The triangle inequality
then allows weight to be transferred from a positive cut to any negative singleton cut,
contradicting minimality. The nonnegative feasible region is compact.
-/

namespace OMA_Mo332554

open Finset OMA.S_mo_332554

noncomputable section

variable {V : Type}

private abbrev Separates (S : Finset V) (a b : V) : Prop := a ∈ S ↔ b ∉ S

private theorem separates_symm (S : Finset V) (a b : V) :
    Separates S a b ↔ Separates S b a := by
  unfold Separates
  tauto

variable [DecidableEq V]

private def indicator (S : Finset V) (a b : V) : ℝ :=
  if Separates S a b then 1 else 0

private theorem indicator_eq_one {S : Finset V} {a b : V} (h : Separates S a b) :
    indicator S a b = 1 := if_pos h

private theorem indicator_eq_zero {S : Finset V} {a b : V} (h : ¬ Separates S a b) :
    indicator S a b = 0 := if_neg h

private theorem indicator_symm (S : Finset V) (a b : V) :
    indicator S a b = indicator S b a := by
  simp only [indicator, separates_symm S a b]

private theorem indicator_nonneg (S : Finset V) (a b : V) :
    0 ≤ indicator S a b := by
  unfold indicator
  split <;> norm_num

private theorem indicator_le_one (S : Finset V) (a b : V) :
    indicator S a b ≤ 1 := by
  unfold indicator
  split <;> norm_num

variable [Fintype V] {v₀ : V}

private abbrev Cut (v₀ : V) := {S : Finset V // IsCut v₀ S}

private def mass (x : Cut v₀ → ℝ) : ℝ := 1 ⬝ᵥ x

private def load (x : Cut v₀ → ℝ) (a b : V) : ℝ :=
  (fun C : Cut v₀ => indicator C.val a b) ⬝ᵥ x

private theorem load_symm (x : Cut v₀ → ℝ) (a b : V) : load x a b = load x b a := by
  unfold load dotProduct
  exact sum_congr rfl fun C _ => congrArg (· * x C) (indicator_symm C.val a b)

private theorem load_diag (x : Cut v₀ → ℝ) (a : V) : load x a a = 0 := by
  unfold load dotProduct
  apply sum_eq_zero
  intro C _
  by_cases ha : a ∈ C.val <;> simp [indicator, Separates, ha]

private theorem mass_restrict (y : Finset V → ℝ) :
    mass (fun C : Cut v₀ => y C.val) = obj v₀ y := by
  simp only [mass, dotProduct, Pi.one_apply, one_mul, obj]
  exact (sum_subtype (univ.filter (IsCut v₀)) (by simp) y).symm

private theorem load_restrict (y : Finset V → ℝ) (a b : V) :
    load (fun C : Cut v₀ => y C.val) a b =
      ∑ S ∈ univ.filter (fun S : Finset V => IsCut v₀ S ∧ Separates S a b), y S := by
  change (∑ C : Cut v₀, indicator C.val a b * y C.val) = _
  rw [← sum_subtype (univ.filter (IsCut v₀)) (by simp) (fun S => indicator S a b * y S)]
  simp_rw [indicator, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, filter_filter]

private def extend (x : Cut v₀ → ℝ) (S : Finset V) : ℝ :=
  if h : IsCut v₀ S then x ⟨S, h⟩ else 0

private theorem extend_apply (x : Cut v₀ → ℝ) (C : Cut v₀) :
    extend x C.val = x C := dif_pos C.property

private theorem edge_of_cut (C : Cut v₀) :
    ∃ a b, Separates C.val a b := by
  have hpos : 0 < C.val.card := by have := C.property.1; omega
  obtain ⟨a, ha⟩ := card_pos.mp hpos
  exact ⟨a, v₀, by simp [Separates, ha, C.property.2]⟩

private theorem trivial_vertex (C : Cut v₀) (h : IsTrivial C.val) :
    ∃ v, ∀ a b, Separates C.val a b ↔ (a = v ∧ b ≠ v ∨ a ≠ v ∧ b = v) := by
  rcases h with h | h
  · obtain ⟨v, hv⟩ := card_eq_one.mp h
    refine ⟨v, fun a b => ?_⟩
    rw [hv]
    by_cases ha : a = v <;> by_cases hb : b = v <;> simp [Separates, ha, hb]
  · have hc : C.valᶜ.card = 1 := by rw [card_compl]; omega
    obtain ⟨v, hv⟩ := card_eq_one.mp hc
    have hC : C.val = ({v} : Finset V)ᶜ := by
      simpa using congrArg (fun S : Finset V => Sᶜ) hv
    refine ⟨v, fun a b => ?_⟩
    rw [hC]
    by_cases ha : a = v <;> by_cases hb : b = v <;> simp [Separates, ha, hb]

private def away (v : V) (S : Finset V) : Finset V :=
  if v ∈ S then Sᶜ else S

private theorem mem_away (v a : V) (S : Finset V) :
    a ∈ away v S ↔ Separates S v a := by
  by_cases h : v ∈ S <;> simp [away, Separates, h]

private def LaminarPair (S T : Finset V) : Prop :=
  S ⊆ T ∨ T ⊆ S ∨ Disjoint S T

private theorem away_laminar (v : V) {S T : Finset V} (h : LaminarPair S T) :
    LaminarPair (away v S) (away v T) := by
  rcases h with h | h | h
  · by_cases hvS : v ∈ S
    · exact Or.inr (Or.inl (by simpa [away, hvS, h hvS] using compl_subset_compl.mpr h))
    · by_cases hvT : v ∈ T
      · exact Or.inr (Or.inr (by simpa [away, hvS, hvT] using
          (disjoint_compl_right_iff.mpr h : Disjoint S Tᶜ)))
      · exact Or.inl (by simpa [away, hvS, hvT] using h)
  · by_cases hvT : v ∈ T
    · exact Or.inl (by simpa [away, hvT, h hvT] using compl_subset_compl.mpr h)
    · by_cases hvS : v ∈ S
      · exact Or.inr (Or.inr (by simpa [away, hvS, hvT] using
          (disjoint_compl_left_iff.mpr h : Disjoint Sᶜ T)))
      · exact Or.inr (Or.inl (by simpa [away, hvS, hvT] using h))
  · by_cases hvS : v ∈ S
    · have hvT : v ∉ T := fun hvT => disjoint_left.mp h hvS hvT
      exact Or.inr (Or.inl (by simpa [away, hvS, hvT, subset_compl_iff_disjoint_right] using h.symm))
    · by_cases hvT : v ∈ T
      · exact Or.inl (by simpa [away, hvS, hvT, subset_compl_iff_disjoint_right] using h)
      · exact Or.inr (Or.inr (by simpa [away, hvS, hvT] using h))

private def cutCost (S : Finset V) : ℝ :=
  1 + (S.card : ℝ) * ((Fintype.card V : ℝ) - S.card)

omit [DecidableEq V] in
private theorem cutCost_pos (S : Finset V) : 0 < cutCost S := by
  have hs : (S.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast card_le_univ S
  unfold cutCost
  positivity

private def potential (x : Cut v₀ → ℝ) : ℝ :=
  (fun C : Cut v₀ => cutCost C.val) ⬝ᵥ (fun C => max (x C) 0)

private theorem continuous_load (a b : V) :
    Continuous (fun x : Cut v₀ → ℝ => load x a b) := by
  unfold load dotProduct
  fun_prop

private theorem continuous_mass : Continuous (mass (v₀ := v₀)) := by
  unfold mass dotProduct
  fun_prop

private theorem continuous_potential : Continuous (potential (v₀ := v₀)) := by
  unfold potential dotProduct
  fun_prop

private def edgeFeasible (w : V → V → ℝ) : Set (Cut v₀ → ℝ) :=
  {x | ∀ a b, load x a b ≤ w a b}

private theorem isClosed_edgeFeasible (w : V → V → ℝ) :
    IsClosed (edgeFeasible (v₀ := v₀) w) := by
  simp only [edgeFeasible, Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_le (continuous_load a b) continuous_const

private def slice (w : V → V → ℝ) (lower : Cut v₀ → ℝ) (t : ℝ) : Set (Cut v₀ → ℝ) :=
  {x | (∀ C, lower C ≤ x C) ∧ x ∈ edgeFeasible w ∧ mass x = t}

private theorem isCompact_slice (w : V → V → ℝ) (lower : Cut v₀ → ℝ) (t : ℝ)
    (hlower : ∀ C, lower C ≤ 0) : IsCompact (slice w lower t) := by
  have hclosed : IsClosed (slice w lower t) := by
    simp only [slice, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_mem_eq]
    exact (isClosed_iInter fun C =>
      isClosed_le continuous_const (continuous_apply C)).inter
        ((isClosed_edgeFeasible w).inter (isClosed_eq continuous_mass continuous_const))
  refine (isCompact_Icc (a := lower) (b := fun _ => t - ∑ D, lower D)).of_isClosed_subset hclosed ?_
  intro x hx
  refine ⟨hx.1, fun C => ?_⟩
  have hsum : (∑ D, (x D - lower D)) = t - ∑ D, lower D := by
    rw [sum_sub_distrib, ← hx.2.2]
    simp [mass, dotProduct]
  have hle : x C - lower C ≤ ∑ D, (x D - lower D) :=
    single_le_sum (fun D _ => sub_nonneg.mpr (hx.1 D)) (mem_univ C)
  change x C ≤ t - ∑ D, lower D
  linarith [hlower C]

omit [Fintype V] in
private theorem indicator_uncross (S T : Finset V) (a b : V) :
    (indicator (S ∩ T) a b + indicator (S ∪ T) a b ≤ indicator S a b + indicator T a b) ∧
    (indicator (S \ T) a b + indicator (T \ S) a b ≤ indicator S a b + indicator T a b) := by
  by_cases haS : a ∈ S <;> by_cases haT : a ∈ T <;>
    by_cases hbS : b ∈ S <;> by_cases hbT : b ∈ T <;>
    norm_num [indicator, Separates, haS, haT, hbS, hbT]

/-- Crossing odd sets can be replaced by two odd sets with no larger cut incidence
and strictly smaller total cut cost. -/
private theorem uncross (A B : Cut v₀) (h : ¬ LaminarPair A.val B.val) :
    ∃ P Q : Cut v₀,
      (∀ a b, indicator P.val a b + indicator Q.val a b ≤
        indicator A.val a b + indicator B.val a b) ∧
      cutCost P.val + cutCost Q.val < cutCost A.val + cutCost B.val := by
  let S := A.val
  let T := B.val
  have hSodd : S.card % 2 = 1 := A.property.1
  have hTodd : T.card % 2 = 1 := B.property.1
  have hSroot : v₀ ∉ S := A.property.2
  have hTroot : v₀ ∉ T := B.property.2
  have hUroot : v₀ ∉ S ∪ T := by simp [hSroot, hTroot]
  change ¬ LaminarPair S T at h
  simp only [LaminarPair, not_or] at h
  have hSdiff : 0 < (S \ T).card := card_pos.mpr (sdiff_nonempty.mpr h.1)
  have hTdiff : 0 < (T \ S).card := card_pos.mpr (sdiff_nonempty.mpr h.2.1)
  have hIpos : 0 < (S ∩ T).card := by
    apply card_pos.mpr ∘ nonempty_iff_ne_empty.mpr
    exact fun he => h.2.2 (disjoint_iff_inter_eq_empty.mpr he)
  have hS := card_sdiff_add_card_inter S T
  have hT : (T \ S).card + (S ∩ T).card = T.card := by
    simpa only [inter_comm] using card_sdiff_add_card_inter T S
  have hU := card_union_add_card_inter S T
  have hSreal : (S.card : ℝ) = ((S \ T).card : ℝ) + ((S ∩ T).card : ℝ) := by
    exact_mod_cast hS.symm
  have hTreal : (T.card : ℝ) = ((T \ S).card : ℝ) + ((S ∩ T).card : ℝ) := by
    exact_mod_cast hT.symm
  have hUreal : ((S ∪ T).card : ℝ) =
      ((S \ T).card : ℝ) + ((T \ S).card : ℝ) + ((S ∩ T).card : ℝ) := by
    exact_mod_cast (show (S ∪ T).card = (S \ T).card + (T \ S).card + (S ∩ T).card by omega)
  by_cases hIodd : (S ∩ T).card % 2 = 1
  · refine ⟨⟨S ∩ T, hIodd, by simp [hSroot]⟩, ⟨S ∪ T, by omega, hUroot⟩,
      fun a b => (indicator_uncross S T a b).1, ?_⟩
    change cutCost (S ∩ T) + cutCost (S ∪ T) < cutCost S + cutCost T
    have hprod := mul_pos (show (0 : ℝ) < ((S \ T).card : ℝ) by exact_mod_cast hSdiff)
      (show (0 : ℝ) < ((T \ S).card : ℝ) by exact_mod_cast hTdiff)
    simp only [cutCost, hSreal, hTreal, hUreal]
    nlinarith only [hprod]
  · refine ⟨⟨S \ T, by omega, by simp [hSroot]⟩, ⟨T \ S, by omega, by simp [hTroot]⟩,
      fun a b => (indicator_uncross S T a b).2, ?_⟩
    change cutCost (S \ T) + cutCost (T \ S) < cutCost S + cutCost T
    have hOutside : (0 : ℝ) < (Fintype.card V : ℝ) - ((S ∪ T).card : ℝ) :=
      sub_pos.mpr (by exact_mod_cast card_lt_univ_of_notMem hUroot)
    rw [hUreal] at hOutside
    have hprod := mul_pos (show (0 : ℝ) < ((S ∩ T).card : ℝ) by exact_mod_cast hIpos) hOutside
    simp only [cutCost, hSreal, hTreal]
    nlinarith only [hprod]

private theorem mass_step (x d : Cut v₀ → ℝ) (ε : ℝ) :
    mass (x + ε • d) = mass x + ε * mass d := by
  simp [mass, dotProduct_add, smul_eq_mul]

private theorem load_step (x d : Cut v₀ → ℝ) (ε : ℝ) (a b : V) :
    load (x + ε • d) a b = load x a b + ε * load d a b := by
  simp [load, dotProduct_add, smul_eq_mul]

private theorem step_mem_slice {w : V → V → ℝ} {lower x d : Cut v₀ → ℝ} {t ε : ℝ}
    (hlower : ∀ C, lower C ≤ 0) (hx : x ∈ slice w lower t) (hε : 0 ≤ ε)
    (hmass : mass d = 0) (hload : ∀ a b, load x a b + ε * load d a b ≤ w a b)
    (hcoord : ∀ C, d C < 0 → 0 ≤ (x + ε • d) C) :
    x + ε • d ∈ slice w lower t := by
  refine ⟨fun C => ?_, fun a b => ?_, ?_⟩
  · by_cases hC : d C < 0
    · exact (hlower C).trans (hcoord C hC)
    · change lower C ≤ x C + ε * d C
      exact (hx.1 C).trans (le_add_of_nonneg_right (mul_nonneg hε (le_of_not_gt hC)))
  · exact (load_step x d ε a b).trans_le (hload a b)
  · rw [mass_step, hmass, mul_zero, add_zero, hx.2.2]

private theorem potential_step_le (x d : Cut v₀ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hcoord : ∀ C, d C < 0 → 0 ≤ (x + ε • d) C) :
    potential (x + ε • d) ≤ potential x +
      ε * ((fun C : Cut v₀ => cutCost C.val) ⬝ᵥ d) := by
  have hpoint (C : Cut v₀) : max ((x + ε • d) C) 0 ≤ max (x C) 0 + ε * d C := by
    have hle : (x + ε • d) C ≤ max (x C) 0 + ε * d C :=
      add_le_add_left (le_max_left _ _) _
    refine max_le hle ?_
    by_cases hC : d C < 0
    · exact (hcoord C hC).trans hle
    · exact add_nonneg (le_max_right _ _) (mul_nonneg hε (le_of_not_gt hC))
  let f : Cut v₀ → ℝ := fun C => cutCost C.val
  calc
    potential (x + ε • d) ≤ f ⬝ᵥ ((fun C => max (x C) 0) + ε • d) := by
      unfold potential dotProduct
      exact sum_le_sum fun C _ => mul_le_mul_of_nonneg_left (hpoint C) (cutCost_pos C.val).le
    _ = _ := by simp [f, potential, dotProduct_add, smul_eq_mul]

/-- Minimizing the weighted positive mass forces the positive cuts to be laminar. -/
private theorem positive_laminar {w : V → V → ℝ} {lower x : Cut v₀ → ℝ} {t : ℝ}
    (hlower : ∀ C, lower C ≤ 0) (hx : x ∈ slice w lower t)
    (hmin : IsMinOn potential (slice w lower t) x) {A B : Cut v₀}
    (hA : 0 < x A) (hB : 0 < x B) : LaminarPair A.val B.val := by
  classical
  by_contra hcross
  have hAB : A ≠ B := by
    rintro rfl
    exact hcross (Or.inl Subset.rfl)
  obtain ⟨P, Q, hinc, hcost⟩ := uncross A B hcross
  let d : Cut v₀ → ℝ := Pi.single P 1 + Pi.single Q 1 - Pi.single A 1 - Pi.single B 1
  let ε := min (x A) (x B)
  have hε : 0 < ε := lt_min hA hB
  have hdot (f : Cut v₀ → ℝ) : f ⬝ᵥ d = f P + f Q - f A - f B := by
    simp [d, dotProduct_add, dotProduct_sub]
  have hcoord (C : Cut v₀) (hC : d C < 0) : 0 ≤ (x + ε • d) C := by
    have hsingle (E : Cut v₀) : (0 : Cut v₀ → ℝ) ≤ Pi.single E 1 :=
      Pi.single_nonneg.mpr zero_le_one
    have hP : 0 ≤ (Pi.single P 1 : Cut v₀ → ℝ) C := hsingle P C
    have hQ : 0 ≤ (Pi.single Q 1 : Cut v₀ → ℝ) C := hsingle Q C
    have hsource : C = A ∨ C = B := by
      by_contra! hne
      simp only [d, Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hne.1,
        Pi.single_eq_of_ne hne.2, sub_zero] at hC
      linarith
    have hge : -1 ≤ d C := by
      rcases hsource with rfl | rfl
      · simp only [d, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hAB, sub_zero]
        linarith
      · simp only [d, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hAB.symm, sub_zero]
        linarith
    have hεC : ε ≤ x C := by
      rcases hsource with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    change 0 ≤ x C + ε * d C
    linarith [mul_le_mul_of_nonneg_left hge hε.le]
  have hmass : mass d = 0 := by rw [mass, hdot]; norm_num
  have hedges (a b : V) : load x a b + ε * load d a b ≤ w a b := by
    have hdir : load d a b ≤ 0 := by
      rw [load, hdot]
      linarith [hinc a b]
    linarith [mul_nonpos_of_nonneg_of_nonpos hε.le hdir, hx.2.1 a b]
  have hz := step_mem_slice hlower hx hε.le hmass hedges hcoord
  have hp := potential_step_le x d hε.le hcoord
  have hc : ((fun C : Cut v₀ => cutCost C.val) ⬝ᵥ d) < 0 := by
    rw [hdot]
    linarith
  have hmin' : potential x ≤ potential (x + ε • d) := hmin hz
  linarith only [hp, hmin', mul_neg_of_pos_of_neg hε hc]

private theorem exists_pos_of_dotProduct_nonneg {ι : Type*} [Fintype ι] {f x : ι → ℝ}
    (hn : ∀ i, 0 ≤ f i) (hs : 0 ≤ f ⬝ᵥ x) {i : ι} (hfi : 0 < f i) (hxi : x i < 0) :
    ∃ j, 0 < f j ∧ 0 < x j := by
  by_contra! h
  have hnonpos (j : ι) : f j * x j ≤ 0 := by
    by_cases hj : 0 < f j
    · exact mul_nonpos_of_nonneg_of_nonpos (hn j) (h j hj)
    · have hzero := le_antisymm (le_of_not_gt hj) (hn j)
      simp [hzero]
  have hlt : (∑ j, f j * x j) < ∑ _j : ι, (0 : ℝ) :=
    sum_lt_sum (fun j _ => hnonpos j) ⟨i, mem_univ i, mul_neg_of_pos_of_neg hfi hxi⟩
  simp at hlt
  exact hlt.not_ge hs

omit [Fintype V] in
private theorem indicator_triangle (S : Finset V) (v a b : V) :
    indicator S v a + indicator S v b - indicator S a b =
      2 * (indicator S v a * indicator S v b) := by
  by_cases hv : v ∈ S <;> by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    norm_num [indicator, Separates, hv, ha, hb]

private theorem triangle_load (x : Cut v₀ → ℝ) (v a b : V) :
    load x v a + load x v b - load x a b =
      2 * ((fun C : Cut v₀ => indicator C.val v a * indicator C.val v b) ⬝ᵥ x) := by
  simp only [load, ← add_dotProduct, ← sub_dotProduct, ← smul_eq_mul, ← smul_dotProduct]
  congr 1
  funext C
  exact indicator_triangle C.val v a b

/-- At a negative singleton, all tight neighbors lie across one positive cut. -/
private theorem positive_cut_covering_tight {w : V → V → ℝ} {x : Cut v₀ → ℝ}
    (hsymm : ∀ a b, w a b = w b a)
    (htriangle : ∀ a b c, w a c ≤ w a b + w b c)
    (hx : x ∈ edgeFeasible w) (hmass : 0 ≤ mass x)
    (hlam : ∀ {A B : Cut v₀}, 0 < x A → 0 < x B → LaminarPair A.val B.val)
    {C : Cut v₀} (hC : x C < 0) {v : V}
    (hv : ∀ a b, Separates C.val a b ↔ (a = v ∧ b ≠ v ∨ a ≠ v ∧ b = v)) :
    ∃ D : Cut v₀, 0 < x D ∧
      ∀ b, b ≠ v → load x v b = w v b → Separates D.val v b := by
  classical
  by_cases ht : ∃ a : V, a ≠ v ∧ load x v a = w v a
  · obtain ⟨a, hav, ha⟩ := ht
    have hCa : Separates C.val v a := (hv v a).2 (Or.inl ⟨rfl, hav⟩)
    have hpairs (b : V) (hbv : b ≠ v) (hb : load x v b = w v b) :
        ∃ D : Cut v₀, 0 < x D ∧ Separates D.val v a ∧ Separates D.val v b := by
      let f : Cut v₀ → ℝ := fun D => indicator D.val v a * indicator D.val v b
      have hgap : load x a b ≤ load x v a + load x v b := by
        calc
          load x a b ≤ w a b := hx a b
          _ ≤ w a v + w v b := htriangle a v b
          _ = load x v a + load x v b := by rw [hsymm a v, ha, hb]
      have hsum : 0 ≤ f ⬝ᵥ x := by
        have h := sub_nonneg.mpr hgap
        rw [triangle_load] at h
        change 0 ≤ 2 * (f ⬝ᵥ x) at h
        linarith
      have hCb : Separates C.val v b := (hv v b).2 (Or.inl ⟨rfl, hbv⟩)
      have hfC : 0 < f C := by simp [f, indicator_eq_one hCa, indicator_eq_one hCb]
      obtain ⟨D, hfD, hDx⟩ := exists_pos_of_dotProduct_nonneg
        (fun D => mul_nonneg (indicator_nonneg D.val v a) (indicator_nonneg D.val v b)) hsum hfC hC
      change 0 < indicator D.val v a * indicator D.val v b at hfD
      refine ⟨D, hDx, ?_, ?_⟩ <;> by_contra hn <;> simp [indicator_eq_zero hn] at hfD
    let supported := univ.filter (fun D : Cut v₀ => 0 < x D ∧ a ∈ away v D.val)
    obtain ⟨D₀, hD₀, hD₀a, _⟩ := hpairs a hav ha
    have hne : supported.Nonempty :=
      ⟨D₀, mem_filter.mpr ⟨mem_univ _, hD₀, (mem_away v a D₀.val).2 hD₀a⟩⟩
    obtain ⟨D, hD, hmax⟩ := exists_max_image supported (fun E => (away v E.val).card) hne
    obtain ⟨hDx, hDa⟩ := (mem_filter.mp hD).2
    refine ⟨D, hDx, fun b hbv hb => ?_⟩
    obtain ⟨E, hEx, hEa, hEb⟩ := hpairs b hbv hb
    have hEma := (mem_away v a E.val).2 hEa
    have hle := hmax E (mem_filter.mpr ⟨mem_univ _, hEx, hEma⟩)
    have hsubset : away v E.val ⊆ away v D.val := by
      rcases away_laminar v (hlam hEx hDx) with hED | hDE | hdisjoint
      · exact hED
      · rw [eq_of_subset_of_card_le hDE hle]
      · exact (disjoint_left.mp hdisjoint hEma hDa).elim
    exact (mem_away v b D.val).1 (hsubset ((mem_away v b E.val).2 hEb))
  · obtain ⟨D, _, hD⟩ := exists_pos_of_dotProduct_nonneg
      (f := (1 : Cut v₀ → ℝ)) (fun _ => zero_le_one) hmass one_pos hC
    exact ⟨D, hD, fun b hb h => (ht ⟨b, hb, h⟩).elim⟩

private theorem finite_small_step {ι : Type*} [Fintype ι] {f d g : ι → ℝ}
    (hfg : ∀ i, f i ≤ g i) (hd : ∀ i, d i ≤ 1) (htight : ∀ i, f i = g i → d i ≤ 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧ ∀ i, f i + ε * d i ≤ g i := by
  classical
  let slack (i : ι) := if f i < g i then g i - f i else r
  let bounds := insert r (univ.image slack)
  have hrmem : r ∈ bounds := mem_insert_self _ _
  obtain ⟨ε, hε, hmin⟩ := exists_min_image bounds id ⟨r, hrmem⟩
  have hpos : 0 < ε := by
    rcases mem_insert.mp hε with h | h
    · exact h.symm ▸ hr
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      by_cases hi : f i < g i
      · simpa only [slack, if_pos hi] using sub_pos.mpr hi
      · simpa only [slack, if_neg hi] using hr
  refine ⟨ε, hpos, hmin r hrmem, fun i => ?_⟩
  by_cases hi : f i < g i
  · have hmem : slack i ∈ bounds := mem_insert_of_mem (mem_image_of_mem slack (mem_univ i))
    have hle : ε ≤ g i - f i := by simpa [slack, hi] using hmin (slack i) hmem
    linarith [mul_le_mul_of_nonneg_left (hd i) hpos.le]
  · have heq : f i = g i := le_antisymm (hfg i) (le_of_not_gt hi)
    linarith [mul_nonpos_of_nonneg_of_nonpos hpos.le (htight i heq)]

/-- Transferring weight from the covering cut to the negative singleton
preserves feasibility and strictly decreases the weighted positive mass. -/
private theorem negative_singleton_contradiction {w : V → V → ℝ}
    {lower x : Cut v₀ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hsymm : ∀ a b, w a b = w b a)
    (htriangle : ∀ a b c, w a c ≤ w a b + w b c)
    (hlower : ∀ C, lower C ≤ 0) (hx : x ∈ slice w lower t)
    (hmin : IsMinOn potential (slice w lower t) x) {C : Cut v₀}
    (hC : x C < 0) (htrivial : IsTrivial C.val) : False := by
  classical
  obtain ⟨v, hv⟩ := trivial_vertex C htrivial
  have hmass : 0 ≤ mass x := hx.2.2.symm ▸ ht
  obtain ⟨D, hD, hcover⟩ := positive_cut_covering_tight hsymm htriangle hx.2.1 hmass
    (fun hA hB => positive_laminar hlower hx hmin hA hB) hC hv
  have hCD : C ≠ D := by
    rintro rfl
    linarith
  let d : Cut v₀ → ℝ := Pi.single C 1 - Pi.single D 1
  have hdC : d C = 1 := by simp [d, Pi.single_eq_of_ne hCD]
  have hdD : d D = -1 := by simp [d, Pi.single_eq_of_ne hCD.symm]
  have hdOther (E : Cut v₀) (hEC : E ≠ C) (hED : E ≠ D) : d E = 0 := by
    simp [d, Pi.single_eq_of_ne hEC, Pi.single_eq_of_ne hED]
  have hload (a b : V) : load d a b = indicator C.val a b - indicator D.val a b := by
    simp [load, d, dotProduct_sub]
  have hdir (a b : V) : load d a b ≤ 1 := by
    rw [hload]
    linarith [indicator_le_one C.val a b, indicator_nonneg D.val a b]
  have htight (a b : V) (hab : load x a b = w a b) : load d a b ≤ 0 := by
    rw [hload]
    by_cases hsep : Separates C.val a b
    · have hDsep : Separates D.val a b := by
        rcases (hv a b).1 hsep with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · subst a
          exact hcover b hb hab
        · subst b
          have hva : load x v a = w v a :=
            (load_symm x v a).trans (hab.trans (hsymm a v))
          exact (separates_symm D.val v a).1 (hcover a ha hva)
      simp [indicator_eq_one hsep, indicator_eq_one hDsep]
    · rw [indicator_eq_zero hsep, zero_sub]
      exact neg_nonpos.mpr (indicator_nonneg D.val a b)
  obtain ⟨ε, hε, hbound, hedges⟩ := finite_small_step
    (ι := V × V) (f := fun e => load x e.1 e.2) (d := fun e => load d e.1 e.2)
    (g := fun e => w e.1 e.2) (fun e => hx.2.1 e.1 e.2) (fun e => hdir e.1 e.2)
    (fun e => htight e.1 e.2) (lt_min (neg_pos.mpr hC) hD)
  have hCnew : x C + ε ≤ 0 := by
    linarith [hbound.trans (min_le_left (-x C) (x D))]
  have hDnew : 0 ≤ x D - ε := sub_nonneg.mpr (hbound.trans (min_le_right (-x C) (x D)))
  have hcoord (E : Cut v₀) (hE : d E < 0) : 0 ≤ (x + ε • d) E := by
    have hED : E = D := by
      by_contra hn
      rcases eq_or_ne E C with rfl | hEC
      · norm_num [hdC] at hE
      · norm_num [hdOther E hEC hn] at hE
    subst E
    change 0 ≤ x D + ε * d D
    rwa [hdD, mul_neg_one, ← sub_eq_add_neg]
  have hdMass : mass d = 0 := by simp [mass, d, dotProduct_sub]
  have hz := step_mem_slice hlower hx hε.le hdMass (fun a b => hedges (a, b)) hcoord
  have hpos : (fun E => max ((x + ε • d) E) 0) =
      (fun E => max (x E) 0) - ε • Pi.single D 1 := by
    funext E
    change max (x E + ε * d E) 0 = max (x E) 0 - ε * (Pi.single D 1 : Cut v₀ → ℝ) E
    rcases eq_or_ne E C with rfl | hEC
    · simp [hdC, max_eq_right hCnew, max_eq_right hC.le, Pi.single_eq_of_ne hCD]
    · rcases eq_or_ne E D with rfl | hED
      · rw [hdD, mul_neg_one, ← sub_eq_add_neg, max_eq_left hDnew, max_eq_left hD.le,
          Pi.single_eq_same, mul_one]
      · simp [hdOther E hEC hED, Pi.single_eq_of_ne hED]
  have hpot : potential (x + ε • d) = potential x - ε * cutCost D.val := by
    unfold potential
    rw [hpos, dotProduct_sub, dotProduct_smul, dotProduct_single_one, smul_eq_mul]
  have hmin' : potential x ≤ potential (x + ε • d) := hmin hz
  linarith only [hpot, hmin', mul_pos hε (cutCost_pos D.val)]

private theorem exists_nonneg_of_feasible {w : V → V → ℝ} {x' : Cut v₀ → ℝ}
    (hsymm : ∀ a b, w a b = w b a)
    (htriangle : ∀ a b c, w a c ≤ w a b + w b c)
    (hx' : x' ∈ edgeFeasible w) (htriv' : ∀ C, ¬ IsTrivial C.val → 0 ≤ x' C)
    (hmass : 0 ≤ mass x') :
    ∃ x : Cut v₀ → ℝ, x ∈ edgeFeasible w ∧ (∀ C, 0 ≤ x C) ∧ mass x = mass x' := by
  let lower : Cut v₀ → ℝ := fun C => min (x' C) 0
  have hlower (C : Cut v₀) : lower C ≤ 0 := min_le_right _ _
  have hmem : x' ∈ slice w lower (mass x') := ⟨fun C => min_le_left (x' C) 0, hx', rfl⟩
  obtain ⟨x, hx, hmin⟩ := (isCompact_slice w lower (mass x') hlower).exists_isMinOn
    ⟨x', hmem⟩ continuous_potential.continuousOn
  refine ⟨x, hx.2.1, fun C => ?_, hx.2.2⟩
  by_contra! hC
  have htriv : IsTrivial C.val := by
    by_contra hn
    have hl0 : lower C = 0 := min_eq_right (htriv' C hn)
    exact (not_le_of_gt hC) (hl0 ▸ hx.1 C)
  exact negative_singleton_contradiction hmass hsymm htriangle hlower hx hmin hC htriv

private theorem exists_nonnegative_max (w : V → V → ℝ) (hw : ∀ a b, 0 ≤ w a b) :
    ∃ x : Cut v₀ → ℝ, x ∈ edgeFeasible w ∧ (∀ C, 0 ≤ x C) ∧
      ∀ y : Cut v₀ → ℝ, y ∈ edgeFeasible w → (∀ C, 0 ≤ y C) → mass y ≤ mass x := by
  let K := Set.Ici (0 : Cut v₀ → ℝ) ∩ edgeFeasible w
  let upper : Cut v₀ → ℝ := fun _ => ∑ a, ∑ b, w a b
  have hclosed : IsClosed K := isClosed_Ici.inter (isClosed_edgeFeasible w)
  have hcompact : IsCompact K := by
    refine (isCompact_Icc (a := 0) (b := upper)).of_isClosed_subset hclosed ?_
    intro x hx
    refine ⟨hx.1, fun C => ?_⟩
    obtain ⟨a, b, hab⟩ := edge_of_cut C
    have hC : indicator C.val a b * x C ≤ load x a b :=
      single_le_sum (fun D _ => mul_nonneg (indicator_nonneg D.val a b) (hx.1 D)) (mem_univ C)
    rw [indicator_eq_one hab, one_mul] at hC
    calc
      x C ≤ load x a b := hC
      _ ≤ w a b := hx.2 a b
      _ ≤ ∑ j, w a j := single_le_sum (fun j _ => hw a j) (mem_univ b)
      _ ≤ upper C := single_le_sum (fun i _ => sum_nonneg (fun j _ => hw i j)) (mem_univ a)
  have hzero : (0 : Cut v₀ → ℝ) ∈ K :=
    ⟨Set.mem_Ici.mpr le_rfl, fun a b => by simpa [load] using hw a b⟩
  obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn ⟨0, hzero⟩ continuous_mass.continuousOn
  exact ⟨x, hx.2, hx.1, fun _ hy hy_nonneg => hmax ⟨hy_nonneg, hy⟩⟩

end

end OMA_Mo332554

open OMA_Mo332554 OMA.S_mo_332554 in
theorem OMA.solution : type_of% @OMA.S_mo_332554.main := by
  intro V _ _ v₀ w _ hdiag hsymm htriangle
  have hw (a b : V) : 0 ≤ w a b := by
    have h := htriangle a b a
    rw [hdiag, hsymm b a] at h
    linarith
  obtain ⟨x, hx, hx_nonneg, hmax⟩ := exists_nonnegative_max (v₀ := v₀) w hw
  have hext : (fun C : Cut v₀ => extend x C.val) = x := funext (extend_apply x)
  have hnonneg (S : Finset V) (hS : IsCut v₀ S) : 0 ≤ extend x S :=
    (extend_apply x ⟨S, hS⟩).symm ▸ hx_nonneg ⟨S, hS⟩
  refine ⟨extend x, ⟨fun S hS _ => hnonneg S hS, ?_⟩, hnonneg, ?_⟩
  · intro a b _
    rw [← load_restrict (v₀ := v₀) (extend x) a b, hext]
    exact hx a b
  · intro y' hy'
    rw [← mass_restrict (v₀ := v₀) y', ← mass_restrict (v₀ := v₀) (extend x), hext]
    let x' : Cut v₀ → ℝ := fun C => y' C.val
    change mass x' ≤ mass x
    by_cases hobj : 0 ≤ mass x'
    · have hfeas : x' ∈ edgeFeasible w := by
        intro a b
        by_cases hab : a = b
        · subst b
          rw [load_diag, hdiag]
        · exact (load_restrict (v₀ := v₀) y' a b).trans_le (hy'.2 a b hab)
      obtain ⟨z, hz, hz_nonneg, hmass⟩ := exists_nonneg_of_feasible hsymm htriangle hfeas
        (fun C hC => hy'.1 C.val C.property hC) hobj
      rw [← hmass]
      exact hmax z hz hz_nonneg
    · have hmass : 0 ≤ mass x := by
        simp only [mass, dotProduct, Pi.one_apply, one_mul]
        exact Finset.sum_nonneg fun C _ => hx_nonneg C
      exact (le_of_not_ge hobj).trans hmass
