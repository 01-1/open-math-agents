import OMAStatements.S_mo_409949

namespace OMA.P_mo_409949

open OMA.S_mo_409949 RootPairing

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- The automorphism given by a word in the simple reflections. -/
noncomputable def au (l : List b.support) : P.Aut :=
  (l.map fun j => Equiv.reflection P j.1).prod

/-- The permutation of the roots induced by an automorphism. -/
noncomputable def pm (g : P.Aut) : ι ≃ ι := Equiv.indexHom P g

/-- The set of positive roots sent to non-positive roots. -/
def ivs (g : P.Aut) : Set ι := {i | b.IsPos i ∧ ¬ b.IsPos (pm g i)}

/-- A word of least length among the words with the same product. -/
def Red (l : List b.support) : Prop := ∀ t, au b t = au b l → l.length ≤ t.length

lemma coe_wordProd (l : List b.support) : (wordProd b l : P.Aut) = au b l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [wordProd, au, List.map_cons, List.prod_cons, Subgroup.coe_mul] at ih ⊢
    rw [ih]
    rfl

lemma au_cons (a : b.support) (l : List b.support) :
    au b (a :: l) = Equiv.reflection P a.1 * au b l := rfl

lemma au_snoc (l : List b.support) (a : b.support) :
    au b (l ++ [a]) = au b l * Equiv.reflection P a.1 := by
  simp [au]

lemma pm_mul (g h : P.Aut) (i : ι) : pm (g * h) i = pm g (pm h i) := by
  simp [pm]

lemma pm_refl (j i : ι) : pm (Equiv.reflection P j) i = P.reflectionPerm j i := rfl

lemma root_pm (g : P.Aut) (i : ι) : P.root (pm g i) = g • P.root i :=
  Equiv.root_indexEquiv_eq_smul P i g

lemma refl_sq (a : ι) : Equiv.reflection P a * Equiv.reflection P a = 1 := by
  rw [mul_eq_one_iff_inv_eq, Equiv.reflection_inv]

lemma pm_neg (g : P.Aut) (i : ι) :
    pm g (P.reflectionPerm i i) = P.reflectionPerm (pm g i) (pm g i) := by
  apply P.root.injective
  rw [root_pm, root_reflectionPerm, reflection_apply_self, root_reflectionPerm,
    reflection_apply_self, smul_neg, root_pm]

lemma root_negpm (g : P.Aut) (k : ι) :
    P.root (P.reflectionPerm (pm g k) (pm g k)) = -(g • P.root k) := by
  rw [root_reflectionPerm, reflection_apply_self, root_pm]

lemma refl_conj (a i : ι) :
    Equiv.reflection P (P.reflectionPerm a i) * Equiv.reflection P a =
      Equiv.reflection P a * Equiv.reflection P i := by
  apply Equiv.weightHom_injective
  simp only [map_mul, Equiv.weightHom_apply, Equiv.reflection_weightEquiv,
    reflection_reflectionPerm, mul_assoc]
  rw [← sq, reflection_sq, mul_one]

lemma conj (l : List b.support) (j : ι) :
    Equiv.reflection P (pm (au b l) j) * au b l = au b l * Equiv.reflection P j := by
  induction l with
  | nil => simp [au, pm]
  | cons a l ih =>
    rw [au_cons, pm_mul, pm_refl, ← mul_assoc, refl_conj, mul_assoc, ih, mul_assoc]

lemma shortest (l : List b.support) : ∃ t, au b t = au b l ∧ Red b t := by
  classical
  have h : ∃ n, ∃ t : List b.support, au b t = au b l ∧ t.length = n := ⟨l.length, l, rfl, rfl⟩
  obtain ⟨t, ht, hn⟩ := Nat.find_spec h
  exact ⟨t, ht, fun u hu => hn ▸ Nat.find_min' h ⟨u, hu.trans ht, rfl⟩⟩

variable [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

lemma neg_iff (i : ι) : b.IsPos (P.reflectionPerm i i) ↔ ¬ b.IsPos i :=
  RootPairing.Base.IsPos.neg_iff_not b i

lemma exchange (l : List b.support) (j : b.support) (h : ¬ b.IsPos (pm (au b l) j)) :
    ∃ t, au b t = au b l * Equiv.reflection P j.1 ∧ t.length + 1 = l.length := by
  induction l with
  | nil =>
    refine (h ?_).elim
    simpa [au, pm] using b.isPos_of_mem_support j.2
  | cons a l ih =>
    by_cases hp : b.IsPos (pm (au b l) j)
    · have he : pm (au b l) j = a := by
        by_contra hn
        apply h
        rw [au_cons, pm_mul, pm_refl]
        exact hp.reflectionPerm a.2 hn
      refine ⟨l, ?_, rfl⟩
      have hc := conj b l j
      rw [he] at hc
      rw [au_cons, mul_assoc, ← hc, ← mul_assoc, refl_sq, one_mul]
    · obtain ⟨t, ht, hl⟩ := ih hp
      exact ⟨a :: t, by rw [au_cons, ht, au_cons, mul_assoc], by simp [hl]⟩

lemma step (g : P.Aut) (a : b.support) (hp : b.IsPos (pm g a)) :
    (ivs b (g * Equiv.reflection P a.1)).ncard = (ivs b g).ncard + 1 := by
  have hs : b.IsPos a.1 := b.isPos_of_mem_support a.2
  have key : ivs b (g * Equiv.reflection P a.1) =
      insert a.1 (P.reflectionPerm a.1 '' ivs b g) := by
    ext i
    simp only [ivs, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_image, pm_mul, pm_refl]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hia : i = a.1
      · exact Or.inl hia
      · exact Or.inr ⟨P.reflectionPerm a.1 i, ⟨h1.reflectionPerm a.2 hia, h2⟩,
          P.reflectionPerm_self _ _⟩
    · rintro (rfl | ⟨k, ⟨h1, h2⟩, rfl⟩)
      · refine ⟨hs, ?_⟩
        rw [pm_neg, neg_iff]
        exact not_not.mpr hp
      · have hka : k ≠ a.1 := by
          rintro rfl
          exact h2 hp
        exact ⟨h1.reflectionPerm a.2 hka, by rwa [P.reflectionPerm_self]⟩
  rw [key, Set.ncard_insert_of_notMem,
    Set.ncard_image_of_injective _ (P.reflectionPerm a.1).injective]
  rintro ⟨k, ⟨h1, h2⟩, hk⟩
  have hka : k = P.reflectionPerm a.1 a.1 := by
    have h3 := P.reflectionPerm_self a.1 k
    rw [hk] at h3
    exact h3.symm
  rw [hka] at h1
  exact (neg_iff b a.1).mp h1 hs

lemma red_count (l : List b.support) (hr : Red b l) : (ivs b (au b l)).ncard = l.length := by
  induction l using List.reverseRecOn with
  | nil =>
    have h0 : ivs b (au b ([] : List b.support)) = ∅ := by
      ext i
      simp [ivs, au, pm]
    simp [h0]
  | append_singleton l a ih =>
    have hr' : Red b l := by
      intro t ht
      have h1 := hr (t ++ [a]) (by rw [au_snoc, au_snoc, ht])
      simpa using h1
    have hp : b.IsPos (pm (au b l) a) := by
      by_contra h
      obtain ⟨t, ht, hl⟩ := exchange b l a h
      have h1 := hr t (by rw [au_snoc, ht])
      simp at h1
      omega
    rw [au_snoc, step b _ a hp, ih hr']
    simp

lemma all_neg (g : P.Aut) (h : ∀ j ∈ b.support, ¬ b.IsPos (pm g j)) :
    ivs b g = {i | b.IsPos i} := by
  ext i
  simp only [ivs, Set.mem_setOf_eq, and_iff_left_iff_imp]
  intro hi
  rw [← neg_iff]
  refine hi.induction_on_add (p := fun k => b.IsPos (P.reflectionPerm (pm g k) (pm g k))) ?_ ?_
  · intro j hj
    exact (neg_iff b _).mpr (h j hj)
  · intro i j k he hi hj
    refine hi.add ((neg_iff b _).mpr (h j hj)) ?_
    rw [root_negpm, root_negpm, root_negpm, he, smul_add, neg_add]

lemma inv_le (g : P.Aut) : (ivs b g).ncard ≤ {i | b.IsPos i}.ncard :=
  Set.ncard_le_ncard (fun _ hi => hi.1) (Set.toFinite _)

lemma exists_red (k : ℕ) (hk : k ≤ {i | b.IsPos i}.ncard) :
    ∃ l, Red b l ∧ l.length = k := by
  induction k with
  | zero => exact ⟨[], fun t _ => Nat.zero_le _, rfl⟩
  | succ k ih =>
    obtain ⟨l, hl, rfl⟩ := ih (by omega)
    have hc := red_count b l hl
    have hex : ∃ j ∈ b.support, b.IsPos (pm (au b l) j) := by
      by_contra hne
      push_neg at hne
      rw [all_neg b _ hne] at hc
      omega
    obtain ⟨j, hj, hp⟩ := hex
    obtain ⟨t, ht, hr⟩ := shortest b (l ++ [⟨j, hj⟩])
    have h1 := red_count b t hr
    rw [ht, au_snoc, step b _ ⟨j, hj⟩ hp, hc] at h1
    refine ⟨l ++ [⟨j, hj⟩], fun u hu => ?_, by simp⟩
    have h2 := hr u (hu.trans ht.symm)
    simp only [List.length_append, List.length_singleton]
    omega

lemma length_red (l : List b.support) (hr : Red b l) : length b (wordProd b l) = l.length := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨l, rfl, rfl⟩
  · refine le_csInf (show Set.Nonempty _ from ⟨l.length, l, rfl, rfl⟩) ?_
    rintro n ⟨t, rfl, ht⟩
    apply hr
    rw [← coe_wordProd, ← coe_wordProd, ht]

lemma length_le (w : P.weylGroup) : length b w ≤ {i | b.IsPos i}.ncard := by
  by_cases hS : {n : ℕ | ∃ l : List b.support, l.length = n ∧ wordProd b l = w}.Nonempty
  · obtain ⟨l, hl, rfl⟩ := Nat.sInf_mem hS
    obtain ⟨t, ht, hr⟩ := shortest b l
    have e : wordProd b t = wordProd b l :=
      Subtype.ext (by rw [coe_wordProd, coe_wordProd, ht])
    rw [← e, length_red b t hr, ← red_count b t hr]
    exact inv_le b _
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    simp [length, hS]

theorem key : ∃ w₀ : P.weylGroup, (∀ w, length b w ≤ length b w₀) ∧
    length b w₀ = Nat.card {i : ι // b.IsPos i} := by
  obtain ⟨l, hl, hk⟩ := exists_red b _ le_rfl
  refine ⟨wordProd b l, fun w => ?_, ?_⟩
  · rw [length_red b l hl, hk]
    exact length_le b w
  · rw [length_red b l hl, hk]
    rfl

end OMA.P_mo_409949

theorem OMA.solution : type_of% @OMA.S_mo_409949.main := by
  intro L _ _ _ _ H _ b
  exact OMA.P_mo_409949.key b
