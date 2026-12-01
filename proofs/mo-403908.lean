import OMAStatements.S_mo_403908

open scoped BigOperators Polynomial
open OMA.S_mo_403908

namespace OMA.Mo403908

private abbrev F₂ := ZMod 2
private abbrev K := AlgebraicClosure F₂
private abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R
private abbrev GL₂ (R : Type) [Semiring R] := Matrix.GeneralLinearGroup (Fin 2) R
private abbrev Γ := ↥(⊤ : Subgroup (GL₂ K))

private def column (i : Fin 3) : Fin 2 → F₂ :=
  ![![1, 0], ![0, 1], ![1, 1]] i

private def row (i : Fin 3) : Fin 2 → F₂ :=
  ![![0, 1], ![1, 0], ![1, 1]] i

private def outer (i j : Fin 3) : Mat F₂ :=
  Matrix.vecMulVec (column i) (row j)

private lemma row_dot_column (i j : Fin 3) :
    row i ⬝ᵥ column j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma outer_mul (i j k l : Fin 3) :
    outer i j * outer k l = if j = k then 0 else outer i l := by
  simp only [outer, Matrix.vecMulVec_mul_vecMulVec, row_dot_column]
  split <;> simp

private lemma outer_ne_zero (i j : Fin 3) : outer i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> decide

private noncomputable def transvection (i : Fin 3) : (Mat F₂)[X] :=
  1 + Polynomial.C (outer i i) * Polynomial.X

private lemma transvection_sq (i : Fin 3) : transvection i * transvection i = 1 := by
  let a := Polynomial.C (outer i i)
  have haa : a * a = 0 := by
    dsimp [a]
    rw [← map_mul, outer_mul, if_pos rfl, map_zero]
  have h : (a * Polynomial.X) * (a * Polynomial.X) = 0 := by
    calc
      _ = (a * a) * (Polynomial.X * Polynomial.X) := by
        simp only [mul_assoc]
        rw [← mul_assoc Polynomial.X a, Polynomial.X_mul, mul_assoc]
      _ = 0 := by rw [haa, zero_mul]
  change (1 + a * Polynomial.X) * (1 + a * Polynomial.X) = 1
  simp only [add_mul, mul_add, one_mul, mul_one, h, add_zero, add_assoc,
    CharTwo.add_self_eq_zero]

private noncomputable def generator (i : Fin 3) : GL₂ (F₂[X]) :=
  let A := (matPolyEquiv.symm (transvection i) : Mat (F₂[X]))
  have hA : A * A = 1 := by
    dsimp [A]
    rw [← map_mul, transvection_sq, map_one]
  ⟨A, A, hA, hA⟩

private lemma generator_sq (i : Fin 3) : generator i * generator i = 1 :=
  Units.ext (generator i).val_inv

private lemma degree_word (word : List (Fin 3)) :
    ((word.map transvection).prod).natDegree ≤ word.length := by
  induction word with
  | nil => simp
  | cons i word ih =>
    have h : (transvection i).natDegree ≤ 1 := by
      unfold transvection
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    simpa [Nat.add_comm] using Polynomial.natDegree_mul_le_of_le h ih

private lemma coeff_word (word : List (Fin 3)) :
    ((word.map transvection).prod).coeff word.length = (word.map fun i => outer i i).prod := by
  induction word with
  | nil => simp
  | cons i word ih =>
    have h : (transvection i).natDegree ≤ 1 := by simpa using degree_word [i]
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [Nat.add_comm word.length 1,
      Polynomial.coeff_mul_add_eq_of_natDegree_le h (degree_word word), ih]
    simp [transvection, Polynomial.coeff_one]

/-- The coefficient of highest degree in a reduced word is a nonzero outer product. -/
private lemma prod_outer (i : Fin 3) (word : List (Fin 3))
    (h : (i :: word).IsChain (· ≠ ·)) :
    ∃ j, ((i :: word).map fun k => outer k k).prod = outer i j := by
  induction word generalizing i with
  | nil => exact ⟨i, by simp⟩
  | cons j word ih =>
    obtain ⟨hij, htail⟩ := List.isChain_cons_cons.mp h
    obtain ⟨k, hk⟩ := ih j htail
    refine ⟨k, ?_⟩
    change outer i i * ((j :: word).map fun a => outer a a).prod = outer i k
    rw [hk, outer_mul, if_neg hij]

private lemma exists_parameter (N : ℕ) :
    ∃ a : GaloisField 2 (N + 1), ∀ p : F₂[X], p.natDegree ≤ N →
      Polynomial.aeval a p = 0 → p = 0 := by
  let L := GaloisField 2 (N + 1)
  obtain ⟨a, ha⟩ := Field.exists_primitive_element_of_finite_top F₂ L
  have ha_int : IsIntegral F₂ a := Algebra.IsIntegral.isIntegral a
  have hdegree : (minpoly F₂ a).natDegree = N + 1 := by
    rw [← IntermediateField.adjoin.finrank ha_int, ha, IntermediateField.finrank_top']
    exact GaloisField.finrank 2 (Nat.succ_ne_zero N)
  refine ⟨a, fun p hp he => ?_⟩
  by_contra hn
  have hdvd := minpoly.dvd F₂ a he
  have := Polynomial.natDegree_le_of_dvd hdvd hn
  omega

private lemma exists_generators (N : ℕ) :
    ∃ (H : Subgroup Γ) (s : Fin 3 → Γ), Finite H ∧
      (∀ i, s i ∈ H) ∧ (∀ i, s i * s i = 1) ∧
      ∀ word : List (Fin 3), word ≠ [] → word.length ≤ N →
        word.IsChain (· ≠ ·) → (word.map s).prod ≠ 1 := by
  let L := GaloisField 2 (N + 1)
  let embedding : L →ₐ[F₂] K := IsAlgClosed.lift
  obtain ⟨a, ha⟩ := exists_parameter N
  let eval : F₂[X] →+* L := (Polynomial.aeval (A := L) a).toRingHom
  let toL : GL₂ (F₂[X]) →* GL₂ L := Matrix.GeneralLinearGroup.map eval
  let toK : GL₂ L →* Γ :=
    (Matrix.GeneralLinearGroup.map embedding.toRingHom).codRestrict ⊤ fun _ => trivial
  let s := fun i => toK (toL (generator i))
  refine ⟨toK.range, s, Finite.of_surjective _ toK.rangeRestrict_surjective,
    fun i => ⟨toL (generator i), rfl⟩, ?_, ?_⟩
  · intro i
    exact (map_mul (toK.comp toL) (generator i) (generator i)).symm.trans
      (by rw [generator_sq, map_one])
  · intro word hword hlen hchain he
    have hdegree := degree_word word
    let P := (word.map transvection).prod
    let A : Mat (F₂[X]) := matPolyEquiv.symm P
    have hA : A = ((word.map generator).prod).val := by
      change matPolyEquiv.symm ((word.map transvection).prod) =
        Units.coeHom (Mat (F₂[X])) ((word.map generator).prod)
      simp only [map_list_prod, List.map_map]
      rfl
    have heUnit : (toK.comp toL) (word.map generator).prod = 1 := by
      rw [map_list_prod, List.map_map]
      exact he
    have he' : (embedding.toRingHom.comp eval).mapMatrix A = 1 := by
      rw [hA]
      exact congrArg (fun g : Γ => g.val.val) heUnit
    obtain ⟨i, tail, rfl⟩ := List.exists_cons_of_ne_nil hword
    obtain ⟨j, hj⟩ := prod_outer i tail hchain
    have hcoeff : P.coeff (i :: tail).length = outer i j := (coeff_word _).trans hj
    have hnz : P.coeff (i :: tail).length ≠ 0 := by rw [hcoeff]; exact outer_ne_zero _ _
    apply hnz
    ext u v
    rw [← matPolyEquiv_symm_apply_coeff]
    have h_entry : (A u v).natDegree ≤ (i :: tail).length := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [matPolyEquiv_symm_apply_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt
        (hdegree.trans_lt hk), Matrix.zero_apply]
    have h_const : (A u v - (1 : Mat (F₂[X])) u v).natDegree ≤ N := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (h_entry.trans hlen) ?_)
      by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
    have h_val : eval (A u v - (1 : Mat (F₂[X])) u v) = 0 := by
      apply embedding.injective
      have h := congrArg (fun M : Mat K => M u v) he'
      simpa [RingHom.mapMatrix_apply, Matrix.one_apply, apply_ite, eval] using sub_eq_zero.mpr h
    have h_entry_eq : A u v = (1 : Mat (F₂[X])) u v :=
      sub_eq_zero.mp (ha _ h_const h_val)
    change (A u v).coeff (i :: tail).length = 0
    rw [h_entry_eq]
    by_cases huv : u = v <;> simp [Matrix.one_apply, huv, Polynomial.coeff_one]

open SimpleGraph

section CayleyGraph

variable {G : Type} [Group G] (s : Fin 3 → G)

private lemma mul_twice (hs : ∀ i, s i * s i = 1) (i : Fin 3) (y : G) :
    s i * (s i * y) = y := by
  rw [← mul_assoc, hs i, one_mul]

private lemma mul_ne_self (hn : ∀ i, s i ≠ 1) (i : Fin 3) (y : G) : s i * y ≠ y := by
  intro h
  apply hn i
  exact mul_right_cancel (h.trans (one_mul y).symm)

private def cayleyOn (hs : ∀ i, s i * s i = 1) (hn : ∀ i, s i ≠ 1)
    (F : Finset G) : SimpleGraph F where
  Adj x y := ∃ i, s i * x.val = y.val
  symm := ⟨by
    rintro x y ⟨i, hi⟩
    exact ⟨i, by rw [← hi, mul_twice s hs]⟩⟩
  loopless := ⟨by
    rintro x ⟨i, hi⟩
    exact mul_ne_self s hn i x.val hi⟩

private lemma word_of_trail (hs : ∀ i, s i * s i = 1) (hn : ∀ i, s i ≠ 1)
    {F : Finset G} {x y : F} (p : (cayleyOn s hs hn F).Walk x y) (hp : p.IsTrail) :
    ∃ word : List (Fin 3), word.length = p.length ∧ word.IsChain (· ≠ ·) ∧
      (word.map s).prod * y.val = x.val ∧
      ∀ i, word.head? = some i → s i * x.val = p.snd.val := by
  induction p with
  | nil => exact ⟨[], by simp⟩
  | @cons x y z h q ih =>
    have hstep : ∃ i, s i * x.val = y.val := h
    obtain ⟨i, hi⟩ := hstep
    have hnd := hp.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    obtain ⟨word, hlen, hchain, hprod, hhead⟩ := ih ⟨hnd.2⟩
    refine ⟨i :: word, by simp [hlen], ?_, ?_, ?_⟩
    · cases word with
      | nil => simp
      | cons j word =>
        refine List.isChain_cons_cons.mpr ⟨?_, hchain⟩
        rintro rfl
        have hback : q.snd = x := Subtype.ext <|
          (hhead i rfl).symm.trans (by rw [← hi, mul_twice s hs])
        apply hnd.1
        cases q with
        | nil => simp at hlen
        | @cons y v z hv r =>
          simp only [Walk.snd_cons] at hback
          subst v
          rw [Walk.edges_cons]
          exact List.mem_cons.mpr (Or.inl Sym2.eq_swap)
    · simp only [List.map_cons, List.prod_cons, mul_assoc, hprod, ← hi, mul_twice s hs]
    · intro j hj
      have hij : i = j := by simpa using hj
      subst j
      simpa only [Walk.snd_cons] using hi

private lemma exists_leaf (hs : ∀ i, s i * s i = 1) (hn : ∀ i, s i ≠ 1)
    (hinj : Function.Injective s) (F : Finset G) (hF : F.Nonempty)
    (hrel : ∀ word : List (Fin 3), word ≠ [] → word.length ≤ F.card →
      word.IsChain (· ≠ ·) → (word.map s).prod ≠ 1) :
    ∃ a ∈ F, ∀ i j, s i * a ∈ F → s j * a ∈ F → i = j := by
  let graph := cayleyOn s hs hn F
  have hac : graph.IsAcyclic := by
    intro x p hp
    obtain ⟨word, hlen, hchain, hprod, _⟩ := word_of_trail s hs hn p hp.isTrail
    have hcard : p.length ≤ F.card := by
      simpa [List.length_tail, Walk.length_support] using hp.support_nodup.length_le_card
    have hnonempty : word ≠ [] := by
      rintro rfl
      have := hp.three_le_length
      simp at hlen
      omega
    exact hrel word hnonempty (hlen.trans_le hcard) hchain
      (mul_right_cancel (hprod.trans (one_mul x.val).symm))
  obtain ⟨x, hx⟩ := hF
  have : Nonempty F := ⟨⟨x, hx⟩⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length graph
  have hneighbor {b : F} (h : graph.Adj u b) : b = p.snd := by
    apply hac.eq_snd_of_adj_start hp h
    by_contra hb
    have hle := hmax _ _ (p.cons h.symm) (hp.cons hb)
    simp only [Walk.length_cons] at hle
    omega
  refine ⟨u.val, u.property, fun i j hi hj => ?_⟩
  have hi' := hneighbor (b := ⟨s i * u.val, hi⟩) ⟨i, rfl⟩
  have hj' := hneighbor (b := ⟨s j * u.val, hj⟩) ⟨j, rfl⟩
  exact hinj (mul_right_cancel (congrArg Subtype.val (hi'.trans hj'.symm)))

private noncomputable def overlapAt (F : Finset G) (p : G → ℝ) (i : Fin 3) (y : G) : ℝ := by
  classical
  exact if s i * y ∈ F then min (p y) (p (s i * y)) else 0

private lemma sum_overlap_erase [DecidableEq G] (hs : ∀ i, s i * s i = 1) (hn : ∀ i, s i ≠ 1)
    (p : G → ℝ) (F : Finset G) (a : G) (ha : a ∈ F) (i : Fin 3) :
    (∑ y ∈ F, overlapAt s F p i y) =
      (∑ y ∈ F.erase a, overlapAt s (F.erase a) p i y) + 2 * overlapAt s F p i a := by
  classical
  have hpoint (y : G) (hy : y ∈ F.erase a) :
      overlapAt s F p i y = overlapAt s (F.erase a) p i y +
        if y = s i * a then overlapAt s F p i a else 0 := by
    by_cases h : y = s i * a
    · subst y
      have hy' := (Finset.mem_erase.mp hy).2
      simp [overlapAt, mul_twice s hs, ha, hy', min_comm]
    · have hnot : s i * y ≠ a := by
        intro he
        apply h
        rw [← he, mul_twice s hs]
      simp [overlapAt, h, hnot]
  have hdelta : (∑ y ∈ F.erase a, if y = s i * a then overlapAt s F p i a else 0) =
      overlapAt s F p i a := by
    rw [Finset.sum_ite_eq']
    by_cases h : s i * a ∈ F
    · simp [Finset.mem_erase, h, mul_ne_self s hn]
    · simp [Finset.mem_erase, h, overlapAt]
  calc
    _ = (∑ y ∈ F.erase a, overlapAt s F p i y) + overlapAt s F p i a :=
      (Finset.sum_erase_add _ _ ha).symm
    _ = _ := by
      rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, hdelta]
      ring

/-- In a forest, the directed sum of the smaller masses at the ends of the edges is bounded
by twice the total vertex mass. -/
private lemma sum_overlaps (hs : ∀ i, s i * s i = 1) (hn : ∀ i, s i ≠ 1)
    (hinj : Function.Injective s) (p : G → ℝ) (hp : ∀ y, 0 ≤ p y) (F : Finset G)
    (hrel : ∀ word : List (Fin 3), word ≠ [] → word.length ≤ F.card →
      word.IsChain (· ≠ ·) → (word.map s).prod ≠ 1) :
    (∑ i, ∑ y ∈ F, overlapAt s F p i y) ≤ 2 * ∑ y ∈ F, p y := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hF : F.Nonempty
    · obtain ⟨a, ha, hleaf⟩ := exists_leaf s hs hn hinj F hF hrel
      have hleaf_sum : (∑ i, overlapAt s F p i a) ≤ p a := by
        by_cases h : ∃ i, s i * a ∈ F
        · obtain ⟨i, hi⟩ := h
          rw [Finset.sum_eq_single i]
          · simp [overlapAt, hi]
          · intro j _ hj
            have hnot : s j * a ∉ F := fun hj' => hj (hleaf j i hj' hi)
            simp [overlapAt, hnot]
          · simp
        · have hnot (i : Fin 3) : s i * a ∉ F := fun hi => h ⟨i, hi⟩
          simpa [overlapAt, hnot] using hp a
      have herase := ih (F.erase a) (Finset.erase_ssubset ha)
        (fun word hw hlen hchain => hrel word hw
          (hlen.trans (Finset.card_le_card (Finset.erase_subset a F))) hchain)
      calc
        _ = (∑ i, ∑ y ∈ F.erase a, overlapAt s (F.erase a) p i y) +
            2 * (∑ i, overlapAt s F p i a) := by
          simp only [sum_overlap_erase s hs hn p F a ha, Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ 2 * (∑ y ∈ F.erase a, p y) + 2 * p a := by linarith
        _ = _ := by rw [← Finset.sum_erase_add F p ha]; ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp hF]

end CayleyGraph

/-- Summing over the finite subgroup turns the equivariance error into translation error. -/
private lemma average_weights {G : Type} [Group G] {E F : Finset G} {ε : ℝ}
    {H : Subgroup G} [Fintype H] (hE : ∀ s ∈ E, s ∈ H) (h : AdmitsWeights E F ε) :
    ∃ p : G → ℝ, (∀ y, 0 ≤ p y) ∧ (∀ y ∉ F, p y = 0) ∧
      (∑ y ∈ F, p y) = (Fintype.card H : ℝ) ∧
      ∀ s ∈ E, (∑ y ∈ F, |p (s⁻¹ * y) - p y|) ≤ (Fintype.card H : ℝ) * ε := by
  classical
  obtain ⟨η, hnonneg, hsupport, hmass, herror⟩ := h
  let p := fun y => ∑ x : H, η x.val y
  refine ⟨p, fun y => Finset.sum_nonneg fun x _ => hnonneg x.val y,
    fun y hy => by simp [p, hsupport _ y hy], ?_, ?_⟩
  · dsimp [p]
    rw [Finset.sum_comm]
    simp [hmass]
  · intro s hs
    have hreindex (y : G) : p y = ∑ x : H, η (s * x.val) y := by
      exact (Equiv.sum_comp (Equiv.mulLeft (⟨s, hE s hs⟩ : H)) (fun x : H => η x.val y)).symm
    calc
      _ = ∑ y ∈ F, |∑ x : H, (η x.val (s⁻¹ * y) - η (s * x.val) y)| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_sub_distrib, ← hreindex]
      _ ≤ ∑ y ∈ F, ∑ x : H, |η x.val (s⁻¹ * y) - η (s * x.val) y| :=
        Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : H, ∑ y ∈ F, |η x.val (s⁻¹ * y) - η (s * x.val) y| := Finset.sum_comm
      _ ≤ ∑ _ : H, ε := by
        refine Finset.sum_le_sum fun x _ => ?_
        exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun y _ _ => abs_nonneg _).trans (herror s hs x.val)
      _ = _ := by simp [nsmul_eq_mul]

private lemma not_uniformlyExact : ¬ UniformlyExact Γ := by
  classical
  rintro ⟨bound, hbound⟩
  let N := bound 3 (1 / 4) + 2
  obtain ⟨H, s, hfinite, hmem, hs, hrel⟩ := exists_generators N
  have : Fintype H := Fintype.ofFinite H
  have hn (i : Fin 3) : s i ≠ 1 := by
    simpa using hrel [i] (by simp) (by simp [N]) (by simp)
  have hinj : Function.Injective s := by
    intro i j hij
    by_contra hne
    apply hrel [i, j] (by simp) (by simp [N]) (by simpa using hne)
    simp [← hij, hs]
  let E := Finset.univ.image s
  have hcard : E.card = 3 := by simp [E, Finset.card_image_of_injective _ hinj]
  have hE (a : Γ) (ha : a ∈ E) : a ∈ H := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hmem i
  obtain ⟨F, hF, hweights⟩ := hbound E (1 / 4) (by norm_num)
  rw [hcard] at hF
  obtain ⟨p, hp, hzero, hmass, herror⟩ := average_weights hE hweights
  have hoverlaps := sum_overlaps s hs hn hinj p hp F
    (fun word hw hlen hchain => hrel word hw (hlen.trans (by dsimp [N]; omega)) hchain)
  have hweight (i : Fin 3) : (∑ y ∈ F, p y) ≤
      (∑ y ∈ F, overlapAt s F p i y) + (Fintype.card H : ℝ) * (1 / 4) := by
    have herr := herror (s i) (Finset.mem_image_of_mem s (Finset.mem_univ i))
    rw [inv_eq_of_mul_eq_one_right (hs i)] at herr
    calc
      _ ≤ ∑ y ∈ F, (overlapAt s F p i y + |p (s i * y) - p y|) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have hover : overlapAt s F p i y = min (p y) (p (s i * y)) := by
          by_cases h : s i * y ∈ F
          · simp [overlapAt, h]
          · simp [overlapAt, h, hzero _ h, min_eq_right (hp y)]
        rw [hover]
        rcases le_total (p y) (p (s i * y)) with hle | hle
        · rw [min_eq_left hle]
          exact le_add_of_nonneg_right (abs_nonneg _)
        · rw [min_eq_right hle, abs_sub_comm]
          linarith [le_abs_self (p y - p (s i * y))]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add_right herr _
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hweight i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hsum
  have hpos : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos (α := H)
  linarith

end OMA.Mo403908

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403908.main) := by
  intro h
  exact OMA.Mo403908.not_uniformlyExact (h 2 (AlgebraicClosure (ZMod 2)) ⊤)
