import OMAReductions.R_mo_490051_R1

/-!
The weighted inequality holds for a family with a singleton or two-element
member, and for a family whose nonempty members all have size greater than n/2.

The entire range n ≤ 7 also holds. For universes of size six or seven,
count incidences between triples and five-element sets. A five-element set
outside the family contains at most five triples of the family: its ten possible
triples pair up by taking unions. For seven elements, distinguish how many
points the triples cover. If they cover the universe, the minimal classes of
points with identical triple incidence control the available six-sets and the
number of triples. If the triples cover five points and the full-universe
balance can be negative, summing the balances over just those five points
gives a witness.
-/

open Finset

namespace OMA.R_mo_490051_R1_H2_R1

namespace SevenCounting

open Finset

private def pairedTriples (i : Fin 5) : Finset (Finset (Fin 5)) :=
  {(univ : Finset (Fin 5)) \ {i, i + 1}, (univ : Finset (Fin 5)) \ {i + 2, i + 4}}

private theorem pairedTriples_cover :
    (univ : Finset (Fin 5)).biUnion pairedTriples = (univ : Finset (Fin 5)).powersetCard 3 := by
  decide +kernel

private theorem pairedTriples_union (i : Fin 5) :
    ∀ A ∈ pairedTriples i, ∀ B ∈ pairedTriples i, A ≠ B → A ∪ B = univ := by
  fin_cases i <;> decide +kernel

private theorem five_joins {α : Type*} [DecidableEq α] (U : Finset α) (hU : U.card = 5)
    (T : Finset (Finset α)) (hT : T ⊆ U.powersetCard 3) (hlarge : 5 < T.card) :
    ∃ A ∈ T, ∃ B ∈ T, A ∪ B = U := by
  classical
  let e := (U.equivFinOfCardEq hU).symm
  let f : Fin 5 ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  have map_top : (univ : Finset (Fin 5)).map f = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact (e i).property
    · intro hx
      exact mem_map.mpr ⟨e.symm ⟨x, hx⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply _)⟩
  let pieces (i : Fin 5) := (pairedTriples i).map (mapEmbedding f).toEmbedding
  have cover : (univ : Finset (Fin 5)).biUnion pieces = U.powersetCard 3 := by
    rw [← map_top, powersetCard_map, ← pairedTriples_cover]
    ext A
    constructor
    · intro hA
      obtain ⟨i, hi, h⟩ := mem_biUnion.mp hA
      obtain ⟨B, hB, rfl⟩ := mem_map.mp h
      exact mem_map.mpr ⟨B, mem_biUnion.mpr ⟨i, hi, hB⟩, rfl⟩
    · intro hA
      obtain ⟨B, hB, rfl⟩ := mem_map.mp hA
      obtain ⟨i, hi, h⟩ := mem_biUnion.mp hB
      exact mem_biUnion.mpr ⟨i, hi, mem_map.mpr ⟨B, h, rfl⟩⟩
  by_contra! noJoin
  let cells (i : Fin 5) := (pieces i).filter (· ∈ T)
  have cellSmall (i : Fin 5) : (cells i).card ≤ 1 := by
    by_contra! big
    obtain ⟨A, hA, B, hB, hne⟩ := one_lt_card.mp big
    obtain ⟨hAp, hAt⟩ := mem_filter.mp hA
    obtain ⟨hBp, hBt⟩ := mem_filter.mp hB
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hAp
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hBp
    have ab : a ≠ b := fun eq => hne (by rw [eq])
    apply noJoin _ hAt _ hBt
    change a.map f ∪ b.map f = U
    rw [← map_union, pairedTriples_union i a ha b hb ab, map_top]
  have sub : T ⊆ (univ : Finset (Fin 5)).biUnion cells := by
    intro A hA
    have part := hT hA
    rw [← cover] at part
    obtain ⟨i, hi, hk⟩ := mem_biUnion.mp part
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hk, hA⟩⟩
  have bound : T.card ≤ 5 := calc
    _ ≤ ((univ : Finset (Fin 5)).biUnion cells).card := card_le_card sub
    _ ≤ ∑ i : Fin 5, (cells i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin 5, 1 := sum_le_sum (fun i _ => cellSmall i)
    _ = _ := by simp
  exact (not_lt_of_ge bound) hlarge

private theorem three_to_five_count {α : Type*} [DecidableEq α] (F T : Finset (Finset α))
    (W : Finset α) (hTF : T ⊆ F)
    (hT : T ⊆ W.powersetCard 3)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    Nat.choose (W.card - 3) 2 * T.card ≤
      5 * Nat.choose W.card 5 + 5 * (F.filter (fun A => A.card = 5)).card := by
  let candidates := W.powersetCard 5
  let contained (U : Finset α) := T.filter (fun A => A ⊆ U)
  have count_fives : candidates.filter (· ∈ F) ⊆ F.filter (fun A => A.card = 5) :=
    fun U hU => mem_filter.mpr ⟨(mem_filter.mp hU).2, (mem_powersetCard.mp (mem_filter.mp hU).1).2⟩
  have count_upper {U : Finset α} (hU : U ∈ candidates) :
      (contained U).card ≤ 5 + (if U ∈ F then 5 else 0) := by
    have sub : contained U ⊆ U.powersetCard 3 := by
      intro A hA
      obtain ⟨hTA, hsub⟩ := mem_filter.mp hA
      exact mem_powersetCard.mpr ⟨hsub, (mem_powersetCard.mp (hT hTA)).2⟩
    have size := (mem_powersetCard.mp hU).2
    by_cases h : U ∈ F
    · simp only [if_pos h]
      have upper := card_le_card sub
      rw [card_powersetCard, size] at upper
      exact upper
    · simp only [if_neg h, Nat.add_zero]
      by_contra! hbig
      obtain ⟨A, hA, B, hB, eq⟩ := five_joins U size (contained U) sub hbig
      have hAF : A ∈ F := hTF (mem_filter.mp hA).1
      have hBF : B ∈ F := hTF (mem_filter.mp hB).1
      exact h (eq ▸ closed A hAF B hBF)
  have count_exact : (∑ U ∈ candidates, (contained U).card) =
      Nat.choose (W.card - 3) 2 * T.card := by
    calc
      _ = ∑ U ∈ candidates, ∑ A ∈ T, if A ⊆ U then (1 : ℕ) else 0 := by
        simp only [contained, ← sum_filter]
        simp
      _ = ∑ A ∈ T, ∑ U ∈ candidates, if A ⊆ U then (1 : ℕ) else 0 := sum_comm
      _ = ∑ _A ∈ T, Nat.choose (W.card - 3) 2 := by
        apply sum_congr rfl
        intro A hA
        obtain ⟨hAW, h3⟩ := mem_powersetCard.mp (hT hA)
        rw [← sum_filter]
        simpa [h3] using card_filter_powersetCard_subset A W 5 hAW (by omega)
      _ = _ := by simp [Nat.mul_comm]
  have count_total : (∑ U ∈ candidates, (5 + if U ∈ F then (5 : ℕ) else 0)) =
      5 * Nat.choose W.card 5 + 5 * (candidates.filter (· ∈ F)).card := by
    rw [sum_add_distrib, ← sum_filter]
    simp [candidates, card_powersetCard, Nat.mul_comm]
  rw [← count_exact]
  apply (sum_le_sum (fun U hU => count_upper hU)).trans
  rw [count_total]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 5 (card_le_card count_fives)) _

end SevenCounting

/-! Minimum incidence classes among the triples of a seven-element universe. -/

namespace SevenTriples

open Finset

private abbrev Ground := Fin 7
private abbrev Family := Finset (Finset Ground)

private def support (T : Family) (x : Ground) : Family :=
  T.filter (x ∈ ·)

private def minimumSupport (T : Family) (x : Ground) : Prop :=
  ∀ y, support T y ⊆ support T x → support T y = support T x

private noncomputable def minima (T : Family) : Finset Family := by
  classical
  exact (univ.filter (minimumSupport T)).image (support T)

private def incidenceClass (T Q : Family) : Finset Ground :=
  univ.filter (fun x => support T x = Q)

private theorem min_below (T : Family) (x : Ground) :
    ∃ i, minimumSupport T i ∧ support T i ⊆ support T x := by
  classical
  let eligible := univ.filter (fun i => support T i ⊆ support T x)
  obtain ⟨i, hi, hleast⟩ := exists_min_image eligible (fun j => (support T j).card)
    ⟨x, mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩⟩
  have hbelow := (mem_filter.mp hi).2
  refine ⟨i, ?_, hbelow⟩
  intro y hy
  exact eq_of_subset_of_card_le hy (hleast y (mem_filter.mpr ⟨mem_univ _, hy.trans hbelow⟩))

private theorem at_least_three_minima (T : Family)
    (hT : ∀ A ∈ T, A.card = 3)
    (cover : ∀ x : Ground, ∃ A ∈ T, x ∈ A) : 3 ≤ (minima T).card := by
  classical
  let above (Q : Family) : Finset Ground := univ.filter (fun x => Q ⊆ support T x)
  have bound {Q : Family} (hQ : Q ∈ minima T) : (above Q).card ≤ 3 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hQ
    obtain ⟨A, hA, hi⟩ := cover i
    have hs : A ∈ support T i := mem_filter.mpr ⟨hA, hi⟩
    have sub : above (support T i) ⊆ A := by
      intro j hj
      exact (mem_filter.mp ((mem_filter.mp hj).2 hs)).2
    exact (card_le_card sub).trans (hT A hA).le
  have covered : (univ : Finset Ground) ⊆ (minima T).biUnion above := by
    intro x _
    obtain ⟨i, hmin, hsub⟩ := min_below T x
    exact mem_biUnion.mpr ⟨support T i, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hmin⟩, rfl⟩,
      mem_filter.mpr ⟨mem_univ x, hsub⟩⟩
  have big : 7 ≤ 3 * (minima T).card := calc
    _ = (univ : Finset Ground).card := by decide
    _ ≤ ((minima T).biUnion above).card := card_le_card covered
    _ ≤ ∑ Q ∈ minima T, (above Q).card := card_biUnion_le
    _ ≤ ∑ _Q ∈ minima T, 3 := sum_le_sum (fun _ hQ => bound hQ)
    _ = _ := by simp [Nat.mul_comm]
  omega

private theorem mem_of_covered {F : Family} {U : Finset Ground} (hU : U.Nonempty)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (cover : ∀ x ∈ U, ∃ A ∈ F, A ⊆ U ∧ x ∈ A) : U ∈ F := by
  classical
  let inside := F.filter (· ⊆ U)
  obtain ⟨i, hi⟩ := hU
  obtain ⟨A, hAF, hAU, _⟩ := cover i hi
  obtain ⟨B, hB, hmax⟩ := exists_max_image inside card ⟨A, mem_filter.mpr ⟨hAF, hAU⟩⟩
  have hBU := (mem_filter.mp hB).2
  have eq : U = B := by
    apply Subset.antisymm ?_ hBU
    intro x hx
    obtain ⟨C, hCF, hCU, hxC⟩ := cover x hx
    have hjoin : B ∪ C ∈ inside := mem_filter.mpr
      ⟨closed B (mem_filter.mp hB).1 C hCF, union_subset hBU hCU⟩
    have heq : B = B ∪ C := eq_of_subset_of_card_le subset_union_left (hmax _ hjoin)
    rw [heq]
    exact mem_union.mpr (Or.inr hxC)
  exact eq.symm ▸ (mem_filter.mp hB).1

private theorem class_nonempty {T : Family} {Q : Family} (hQ : Q ∈ minima T) :
    (incidenceClass T Q).Nonempty := by
  classical
  obtain ⟨i, _, rfl⟩ := mem_image.mp hQ
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

private theorem singleton_count {F T : Family} (hTF : T ⊆ F)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ((minima T).filter (fun Q => (incidenceClass T Q).card = 1)).card ≤
      (F.filter (fun A => A.card = 6)).card := by
  classical
  let I := univ.filter (fun i : Ground => minimumSupport T i ∧
    ∀ j, support T j = support T i → j = i)
  let six := F.filter (fun A => A.card = 6)
  have sub : (minima T).filter (fun Q => (incidenceClass T Q).card = 1) ⊆
      I.image (support T) := by
    intro Q hQ
    obtain ⟨hQ, hcount⟩ := mem_filter.mp hQ
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hQ
    obtain ⟨i, eq⟩ := card_eq_one.mp hcount
    have hj' : j ∈ incidenceClass T (support T j) := mem_filter.mpr ⟨mem_univ _, rfl⟩
    rw [eq] at hj'
    have hij : j = i := mem_singleton.mp hj'
    have unique (k : Ground) (hk : support T k = support T j) : k = j := by
      have hkm : k ∈ incidenceClass T (support T j) := mem_filter.mpr ⟨mem_univ _, hk⟩
      rw [eq] at hkm
      exact (mem_singleton.mp hkm).trans hij.symm
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2, unique⟩, rfl⟩
  let erasePoint (i : Ground) := (univ : Finset Ground).erase i
  have bound (i : Ground) (hi : i ∈ I) : erasePoint i ∈ six := by
    obtain ⟨hmin, huniq⟩ := (mem_filter.mp hi).2
    have hcard : (erasePoint i).card = 6 := by
      dsimp [erasePoint]
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have hne : (erasePoint i).Nonempty := card_pos.mp (hcard.symm ▸ (by decide : 0 < 6))
    refine mem_filter.mpr ⟨mem_of_covered hne closed ?_, hcard⟩
    intro x hx
    have neq : x ≠ i := (mem_erase.mp hx).1
    have noSub : ¬ support T x ⊆ support T i := fun h => neq (huniq x (hmin x h))
    obtain ⟨A, hA, hnot⟩ := not_subset.mp noSub
    obtain ⟨hAT, hxA⟩ := mem_filter.mp hA
    have ni : i ∉ A := fun h => hnot (mem_filter.mpr ⟨hAT, h⟩)
    exact ⟨A, hTF hAT, subset_erase.mpr ⟨subset_univ _, ni⟩, hxA⟩
  have inj : Function.Injective erasePoint := by
    intro i j he
    by_contra neq
    have hm : i ∈ erasePoint j := mem_erase.mpr ⟨neq, mem_univ _⟩
    rw [← he] at hm
    exact notMem_erase _ _ hm
  exact (card_le_card sub).trans (card_image_le.trans
    (card_le_card_of_injOn erasePoint bound inj.injOn))

private theorem class_disjoint {T Q P : Family} (hne : Q ≠ P) :
    Disjoint (incidenceClass T Q) (incidenceClass T P) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact hne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

private theorem class_subset_of_point {T Q : Family} {A : Finset Ground} {x : Ground}
    (hA : A ∈ T) (hxA : x ∈ A) (hxQ : x ∈ incidenceClass T Q) :
    incidenceClass T Q ⊆ A := by
  intro y hy
  have ex := (mem_filter.mp hxQ).2
  have ey := (mem_filter.mp hy).2
  have ha : A ∈ support T x := mem_filter.mpr ⟨hA, hxA⟩
  rw [ex, ← ey] at ha
  exact (mem_filter.mp ha).2

private theorem count_from_large_classes (T : Family) (hT : ∀ A ∈ T, A.card = 3)
    (K : Finset Family) (large : ∀ Q ∈ K, 1 < (incidenceClass T Q).card) :
    ∃ W : Finset Ground,
      W.card + 2 * K.card ≤ 7 ∧
      T.card ≤ Nat.choose W.card 3 + K.card * max 1 W.card ∧
      (W.card = 5 → K.card = 1 → T.card = 15 → W.powersetCard 3 ⊆ T) := by
  classical
  let B := K.biUnion (incidenceClass T)
  let W := (univ : Finset Ground) \ B
  let extras (Q : Family) : Family :=
    if (incidenceClass T Q).card = 2 then W.image (fun a => insert a (incidenceClass T Q))
    else {incidenceClass T Q}
  let allowed := W.powersetCard 3 ∪ K.biUnion extras
  have hdis : (↑K : Set Family).PairwiseDisjoint (incidenceClass T) := by
    intro Q _ P _ hne
    exact class_disjoint hne
  have hK : 2 * K.card ≤ B.card := by
    change _ ≤ (K.biUnion (incidenceClass T)).card
    rw [card_biUnion hdis]
    have h := sum_le_sum (s := K) (f := fun _ => 2)
      (g := fun Q => (incidenceClass T Q).card) (fun Q hQ => large Q hQ)
    simpa [Nat.mul_comm] using h
  have hsum : W.card + 2 * K.card ≤ 7 := by
    change ((univ : Finset Ground) \ B).card + 2 * K.card ≤ 7
    rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin]
    have : B.card ≤ 7 := by simpa using card_le_univ B
    omega
  have sub : T ⊆ allowed := by
    intro A hA
    by_cases hinside : A ⊆ W
    · exact mem_union.mpr (Or.inl (mem_powersetCard.mpr ⟨hinside, hT A hA⟩))
    obtain ⟨x, hxA, hxW⟩ := not_subset.mp hinside
    have hxB : x ∈ B := by
      by_contra h
      exact hxW (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    obtain ⟨Q, hQ, hxQ⟩ := mem_biUnion.mp hxB
    let C := incidenceClass T Q
    have hCA : C ⊆ A := class_subset_of_point hA hxA hxQ
    have hC_le : C.card ≤ 3 := (card_le_card hCA).trans (hT A hA).le
    have hC_ge : 2 ≤ C.card := large Q hQ
    apply mem_union.mpr
    right
    apply mem_biUnion.mpr
    refine ⟨Q, hQ, ?_⟩
    by_cases htwo : C.card = 2
    · have hdif : (A \ C).card = 1 := by
        rw [card_sdiff_of_subset hCA, hT A hA, htwo]
      obtain ⟨z, heq⟩ := card_eq_one.mp hdif
      have hz : z ∈ A \ C := by rw [heq]; simp
      have hzA := (mem_sdiff.mp hz).1
      have hnC := (mem_sdiff.mp hz).2
      have hzW : z ∈ W := by
        apply mem_sdiff.mpr
        refine ⟨mem_univ _, ?_⟩
        intro hzB
        obtain ⟨P, hP, hzP⟩ := mem_biUnion.mp hzB
        have hne : Q ≠ P := by
          intro h
          apply hnC
          change z ∈ incidenceClass T Q
          simpa only [h] using hzP
        have hPA : incidenceClass T P ⊆ A := class_subset_of_point hA hzA hzP
        have big := card_le_card (union_subset hCA hPA)
        rw [card_union_of_disjoint (class_disjoint hne), hT A hA] at big
        have hp := large P hP
        change C.card + (incidenceClass T P).card ≤ 3 at big
        omega
      have eq : insert z C = A := by
        apply eq_of_subset_of_card_le (insert_subset hzA hCA)
        rw [card_insert_of_notMem hnC, htwo, hT A hA]
      change A ∈ (if C.card = 2 then W.image (fun a => insert a C) else {C})
      rw [if_pos htwo]
      exact mem_image.mpr ⟨z, hzW, eq⟩
    · have hsize : C.card = 3 := by omega
      have eq : C = A := eq_of_subset_of_card_le hCA (by rw [hsize, hT A hA])
      change A ∈ (if C.card = 2 then W.image (fun a => insert a C) else {C})
      rw [if_neg htwo]
      exact mem_singleton.mpr eq.symm
  have extra_card (Q : Family) : (extras Q).card ≤ max 1 W.card := by
    by_cases h2 : (incidenceClass T Q).card = 2
    · simp only [extras, if_pos h2]
      exact card_image_le.trans (le_max_right _ _)
    · simp only [extras, if_neg h2, card_singleton]
      exact le_max_left _ _
  have output_card : allowed.card ≤ Nat.choose W.card 3 + K.card * max 1 W.card := calc
    _ ≤ (W.powersetCard 3).card + (K.biUnion extras).card := card_union_le _ _
    _ ≤ Nat.choose W.card 3 + ∑ Q ∈ K, (extras Q).card := by
      rw [card_powersetCard]
      exact Nat.add_le_add_left card_biUnion_le _
    _ ≤ _ := by
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ _Q ∈ K, max 1 W.card := sum_le_sum (fun Q _ => extra_card Q)
        _ = _ := by simp
  refine ⟨W, hsum, (card_le_card sub).trans output_card, ?_⟩
  intro hW hK' ht
  have eq : T = allowed := eq_of_subset_of_card_le sub (by
    rw [ht]
    exact output_card.trans (by rw [hW, hK']; decide))
  rw [eq]
  exact subset_union_left

private theorem union_of_all_triples {F : Family} {W : Finset Ground}
    (hW : 3 ≤ W.card) (hF : W.powersetCard 3 ⊆ F)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) : W ∈ F := by
  classical
  have hne : W.Nonempty := card_pos.mp (by omega)
  apply mem_of_covered hne closed
  intro x hx
  have enough : 2 ≤ (W.erase x).card := by
    rw [card_erase_of_mem hx]
    omega
  obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq enough
  have hn : x ∉ B := fun h => notMem_erase _ _ (hB h)
  have sub : insert x B ⊆ W :=
    insert_subset hx (hB.trans (erase_subset _ _))
  exact ⟨insert x B, hF (mem_powersetCard.mpr
    ⟨sub, by rw [card_insert_of_notMem hn, hcard]⟩), sub, mem_insert_self _ _⟩

private theorem small_support_arithmetic (g k s : ℕ) (hg : g ≤ 2) (hk : k ≤ 3)
    (hs : s ≤ 7) :
    3 ≤ g + k → s + 2 * k ≤ 7 →
    7 * (Nat.choose s 3 + k * max 1 s) ≤ 42 + 29 * g ∨ (g = 2 ∧ k = 1 ∧ s = 5) := by
  have check : ∀ (a : Fin 3) (b : Fin 4) (c : Fin 8),
      3 ≤ a.val + b.val → c.val + 2 * b.val ≤ 7 →
      7 * (Nat.choose c.val 3 + b.val * max 1 c.val) ≤ 42 + 29 * a.val ∨
      (a.val = 2 ∧ b.val = 1 ∧ c.val = 5) := by decide +kernel
  exact check ⟨g, by omega⟩ ⟨k, by omega⟩ ⟨s, by omega⟩

private theorem balance_when_few_sixes {F T : Family}
    (hTF : T ⊆ F) (hT : ∀ A ∈ T, A.card = 3)
    (cover : ∀ x : Ground, ∃ A ∈ T, x ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (few : (F.filter (fun A => A.card = 6)).card ≤ 2) :
    7 * T.card ≤ 42 + 13 * (F.filter (fun A => A.card = 5)).card
      + 29 * (F.filter (fun A => A.card = 6)).card := by
  classical
  let g := (F.filter (fun A => A.card = 6)).card
  let S := (minima T).filter (fun Q => (incidenceClass T Q).card = 1)
  let K := (minima T).filter (fun Q => 1 < (incidenceClass T Q).card)
  have first : 3 ≤ (minima T).card := at_least_three_minima T hT cover
  have single : S.card ≤ g := singleton_count hTF closed
  have partition : minima T = S ∪ K := by
    ext Q
    constructor
    · intro hQ
      have pos := card_pos.mpr (class_nonempty hQ)
      rcases (by omega : (incidenceClass T Q).card = 1 ∨ 1 < (incidenceClass T Q).card) with h | h
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hQ, h⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hQ, h⟩))
    · intro hQ
      rcases mem_union.mp hQ with h | h <;> exact (mem_filter.mp h).1
  have count := card_union_le S K
  rw [← partition] at count
  have hk : 3 ≤ g + K.card := by omega
  obtain ⟨W, hw, ht, strong⟩ := count_from_large_classes T hT K (fun Q hQ => (mem_filter.mp hQ).2)
  have hKs : K.card ≤ 3 := by omega
  have hWs : W.card ≤ 7 := by omega
  rcases small_support_arithmetic g K.card W.card few hKs hWs hk hw with h | ⟨hg, hk1, hw5⟩
  · have h7 := Nat.mul_le_mul_left 7 ht
    change 7 * T.card ≤ 42 + 13 * _ + 29 * g
    omega
  · change 7 * T.card ≤ 42 + 13 * _ + 29 * g
    have ht15 : T.card ≤ 15 := ht.trans (by rw [hk1, hw5]; decide)
    by_cases eq : T.card = 15
    · have hWF : W ∈ F := union_of_all_triples (by omega) ((strong hw5 hk1 eq).trans hTF) closed
      have pos : 1 ≤ (F.filter (fun A => A.card = 5)).card :=
        card_pos.mpr ⟨W, mem_filter.mpr ⟨hWF, hw5⟩⟩
      omega
    · omega

end SevenTriples

namespace SevenFives

open Finset

private abbrev Ground := Fin 7
private abbrev Family := Finset (Finset Ground)

/-- At most `m` candidates can be missing from a subfamily with deficit `m`. -/
private theorem almost_all {α : Type*} [DecidableEq α] {T S P : Finset α}
    (hs : S ⊆ P) (hmiss : (P \ T).card ≤ m) : S.card ≤ (S ∩ T).card + m := by
  have hdiff : S \ T ⊆ P \ T := fun x hx =>
    mem_sdiff.mpr ⟨hs (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have hbound := (card_le_card hdiff).trans hmiss
  have heq := card_sdiff_add_card_inter S T
  omega

private theorem four_subsets_present {F T : Family} {W : Finset Ground}
    (hW : W.card = 5) (hT : T ⊆ W.powersetCard 3) (hTF : T ⊆ F)
    (many : 8 ≤ T.card) (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    W.powersetCard 4 ⊆ F := by
  have hmiss : (W.powersetCard 3 \ T).card ≤ 2 := by
    rw [card_sdiff_of_subset hT, card_powersetCard, hW]
    change 10 - T.card ≤ 2
    omega
  intro A hA
  obtain ⟨hAW, ha⟩ := mem_powersetCard.mp hA
  have hall : A.powersetCard 3 ⊆ W.powersetCard 3 := fun C hc =>
    mem_powersetCard.mpr ⟨(mem_powersetCard.mp hc).1.trans hAW, (mem_powersetCard.mp hc).2⟩
  have htwo := almost_all hall hmiss
  rw [card_powersetCard, ha] at htwo
  have many' : 1 < (A.powersetCard 3 ∩ T).card := by
    norm_num at htwo
    omega
  obtain ⟨B, hb, C, hc, hne⟩ := one_lt_card.mp many'
  obtain ⟨hbA, hbT⟩ := mem_inter.mp hb
  obtain ⟨hcA, hcT⟩ := mem_inter.mp hc
  obtain ⟨hba, hb3⟩ := mem_powersetCard.mp hbA
  obtain ⟨hca, hc3⟩ := mem_powersetCard.mp hcA
  have hu : B ∪ C = A := by
    apply eq_of_subset_of_card_le (union_subset hba hca)
    by_contra! hsmall
    have hB := card_le_card (subset_union_left : B ⊆ B ∪ C)
    have he : (B ∪ C).card = 3 := by omega
    exact hne ((eq_of_subset_of_card_le subset_union_left (by rw [he, hb3])).trans
      (eq_of_subset_of_card_le subset_union_right (by rw [he, hc3])).symm)
  exact hu ▸ closed B (hTF hbT) C (hTF hcT)

private theorem all_proper_inside {F T : Family} {W : Finset Ground}
    (hW : W.card = 5) (hWF : W ∈ F) (hT : T ⊆ W.powersetCard 3) (hTF : T ⊆ F)
    (h3 : ∀ A ∈ F, A.card = 3 → A ∈ T) (many : 9 ≤ T.card)
    (no_small : ∀ A ∈ F, A.card ≠ 1 ∧ A.card ≠ 2)
    (unique_five : ∀ A ∈ F, A.card = 5 → A = W)
    (no_six : ∀ A ∈ F, A.card ≠ 6)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∀ A ∈ F, A ≠ univ → A ⊆ W := by
  have missing : (W.powersetCard 3 \ T).card ≤ 1 := by
    rw [card_sdiff_of_subset hT, card_powersetCard, hW]
    change 10 - T.card ≤ 1
    omega
  intro A hA hproper
  have hcap : A.card ≤ 7 := by simpa using card_le_univ A
  have ne7 : A.card ≠ 7 := fun h => hproper (eq_of_subset_of_card_le (subset_univ A) (by simp [h]))
  obtain ⟨ne1, ne2⟩ := no_small A hA
  rcases (by have := no_six A hA; omega :
      A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5) with h | h | h | h
  · rw [card_eq_zero.mp h]
    exact empty_subset _
  · exact (mem_powersetCard.mp (hT (h3 A hA h))).1
  · by_contra! outside
    have hWU : W ⊂ A ∪ W := Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_union_right, fun he => outside (he ▸ (subset_union_left : A ⊆ A ∪ W))⟩
    have hgt := card_lt_card hWU
    have hcardU : (A ∪ W).card ≤ 7 := by simpa using card_le_univ (A ∪ W)
    have hne6 := no_six _ (closed A hA W hWF)
    have hseven : (A ∪ W).card = 7 := by omega
    let E := A ∩ W
    have he : E.card = 2 := by
      have hp := card_inter_add_card_union A W
      change (A ∩ W).card = 2
      omega
    let P := (W.powersetCard 3).filter (fun B => E ⊆ B)
    have hp : P.card = 3 := by
      change ((W.powersetCard 3).filter (fun B => E ⊆ B)).card = 3
      rw [card_filter_powersetCard_subset E W 3 inter_subset_right (by omega), hW, he]
      decide
    have subP : P ⊆ W.powersetCard 3 := filter_subset _ _
    have enough := almost_all subP missing
    obtain ⟨B, hB⟩ := card_pos.mp (show 0 < (P ∩ T).card by omega)
    obtain ⟨hBP, hBT⟩ := mem_inter.mp hB
    obtain ⟨hB3, hEB⟩ := mem_filter.mp hBP
    obtain ⟨hBW, hb⟩ := mem_powersetCard.mp hB3
    have eq : A ∩ B = E := subset_antisymm
      (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, hBW (mem_inter.mp hx).2⟩)
      (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, hEB hx⟩)
    have h5 : (A ∪ B).card = 5 := by
      have hp := card_inter_add_card_union A B
      rw [eq, he, h, hb] at hp
      omega
    exact outside ((unique_five _ (closed A hA B (hTF hBT)) h5) ▸
      (subset_union_left : A ⊆ A ∪ B))
  · rw [unique_five A hA h]

private theorem balance_over_five {F : Family} {W : Finset Ground}
    (hW : W.card = 5) (htop : univ ∈ F)
    (inside : ∀ A ∈ F, A ≠ univ → A ⊆ W)
    (no_small : ∀ A ∈ F, A.card ≠ 1 ∧ A.card ≠ 2) :
    ∃ x, 0 ≤ ∑ A ∈ F, if x ∈ A then (A.card : ℤ) else -((A.card : ℤ) + 1) := by
  let entry (A : Finset Ground) (x : Ground) : ℤ :=
    if x ∈ A then (A.card : ℤ) else -((A.card : ℤ) + 1)
  let total (A : Finset Ground) : ℤ := ∑ x ∈ W, entry A x
  have top_eq : total univ = 35 := by simp [total, entry, hW]
  have empty_eq : total ∅ = -5 := by simp [total, entry, hW]
  have factor {A : Finset Ground} (hA : A ⊆ W) :
      total A = (A.card : ℤ) * A.card - (5 - (A.card : ℤ)) * ((A.card : ℤ) + 1) := by
    have yes : (W.filter (· ∈ A)) = A := by
      ext x
      exact mem_filter.trans ⟨And.right, fun h => ⟨hA h, h⟩⟩
    have no : (W.filter (· ∉ A)) = W \ A := filter_notMem_eq_sdiff
    have size : A.card ≤ 5 := by simpa [hW] using card_le_card hA
    calc
      _ = (∑ x ∈ W, if x ∈ A then (A.card : ℤ) else 0) -
          ∑ x ∈ W, if x ∉ A then ((A.card : ℤ) + 1) else 0 := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro x _
        by_cases hx : x ∈ A <;> simp [entry, hx]
      _ = _ := by
        rw [← sum_filter, ← sum_filter, yes, no, sum_const, sum_const,
          card_sdiff_of_subset hA, hW, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub size]
        norm_num
  have nonneg {A : Finset Ground} (hA : A ∈ F) (hne : A ≠ ∅) : 0 ≤ total A := by
    by_cases hu : A = univ
    · rw [hu, top_eq]
      decide
    have sub := inside A hA hu
    have hl := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    have hu : A.card ≤ 5 := by simpa [hW] using card_le_card sub
    obtain ⟨h1, h2⟩ := no_small A hA
    rcases (by omega : A.card = 3 ∨ A.card = 4 ∨ A.card = 5) with h | h | h <;>
      rw [factor sub, h] <;> norm_num
  have sum_nonneg' : 0 ≤ ∑ A ∈ F, total A := by
    by_cases hempty : (∅ : Finset Ground) ∈ F
    · have htop' : (univ : Finset Ground) ∈ F.erase ∅ :=
        mem_erase.mpr ⟨by decide, htop⟩
      have rest : 0 ≤ ∑ A ∈ (F.erase ∅).erase univ, total A :=
        sum_nonneg (fun A hA => nonneg (mem_erase.mp (mem_erase.mp hA).2).2
          (mem_erase.mp (mem_erase.mp hA).2).1)
      have eq := (sum_erase_add F total hempty).symm
      rw [eq, ← sum_erase_add (F.erase ∅) total htop', top_eq, empty_eq]
      omega
    · exact sum_nonneg (fun A hA => nonneg hA (fun h => hempty (h ▸ hA)))
  by_contra! fail
  have hneg : (∑ x ∈ W, ∑ A ∈ F, entry A x) < 0 :=
    sum_neg (fun x _ => fail x) (card_pos.mp (by omega))
  rw [sum_comm] at hneg
  exact hneg.not_ge sum_nonneg'

end SevenFives

private theorem sum_le_join_image {α : Type*} [DecidableEq α]
    (S T : Finset (Finset α)) (B : Finset α)
    (disjoint : ∀ A ∈ S, Disjoint A B)
    (closed : ∀ A ∈ S, A ∪ B ∈ T) (f g : Finset α → ℕ)
    (weight : ∀ A ∈ S, f A ≤ g (A ∪ B)) :
    ∑ A ∈ S, f A ≤ ∑ C ∈ T, g C := by
  let join (A : Finset α) := A ∪ B
  have recover {A : Finset α} (hA : A ∈ S) : join A \ B = A := by
    ext x
    simp only [join, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hx | hx, hb⟩
      · exact hx
      · exact (hb hx).elim
    · intro hx
      exact ⟨Or.inl hx, fun hb => disjoint_left.mp (disjoint A hA) hx hb⟩
  have hinj : Set.InjOn join (↑S : Set (Finset α)) := by
    intro A hA C hC h
    rw [← recover hA, ← recover hC, h]
  have hsub : S.image join ⊆ T := by
    intro C hC
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hC
    exact closed A hA
  calc
    ∑ A ∈ S, f A ≤ ∑ A ∈ S, g (join A) := sum_le_sum weight
    _ = ∑ C ∈ S.image join, g C := (sum_image hinj).symm
    _ ≤ ∑ C ∈ T, g C := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

private def balance {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (a : α) : ℤ :=
  ∑ A ∈ F, if a ∈ A then (A.card : ℤ) else -((A.card : ℤ) + 1)

private theorem balance_iff {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (a : α) :
    0 ≤ balance F a ↔
      (∑ A ∈ F.filter (a ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (a ∈ ·), A.card := by
  have eq : balance F a =
      (∑ A ∈ F.filter (a ∈ ·), (A.card : ℤ)) -
      ∑ A ∈ F.filter (a ∉ ·), ((A.card : ℤ) + 1) := by
    simp only [balance, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro A _
    by_cases h : a ∈ A <;> simp [h]
  rw [eq, sub_nonneg]
  exact_mod_cast (Iff.rfl :
    (∑ A ∈ F.filter (a ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (a ∈ ·), A.card ↔
      (∑ A ∈ F.filter (a ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (a ∈ ·), A.card)

private theorem pair_witness {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) {a b : α} (hne : a ≠ b)
    (hp : ({a, b} : Finset α) ∈ F) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  let both := F.filter fun A => a ∈ A ∧ b ∈ A
  let neither := F.filter fun A => a ∉ A ∧ b ∉ A
  let justA := F.filter fun A => a ∈ A ∧ b ∉ A
  let justB := F.filter fun A => a ∉ A ∧ b ∈ A
  have pair_size : ({a, b} : Finset α).card = 2 := by simp [hne]

  have add_neither : ∑ A ∈ neither, (A.card + 1) ≤ ∑ A ∈ both, (A.card - 1) := by
    have hdis (A) (hA : A ∈ neither) : Disjoint A ({a, b} : Finset α) := by
      have h := (mem_filter.mp hA).2
      refine disjoint_left.mpr (fun x hx hmem => ?_)
      rcases (mem_insert.mp hmem) with rfl | hmem
      · exact h.1 hx
      · exact h.2 (mem_singleton.mp hmem ▸ hx)
    refine sum_le_join_image neither both {a, b} hdis ?_ _ _ ?_
    · intro A hA
      exact mem_filter.mpr ⟨closed A (mem_filter.mp hA).1 _ hp, by simp, by simp⟩
    · intro A hA
      rw [card_union_of_disjoint (hdis A hA), pair_size]
      omega

  have count_justA : justA.card ≤ both.card := by
    have bound := sum_le_join_image justA both ({b} : Finset α)
      (fun A hA => by simpa using (mem_filter.mp hA).2.2)
      (fun A hA => by
        have joined := closed A (mem_filter.mp hA).1 _ hp
        have hmem := (mem_filter.mp hA).2.1
        have eq : A ∪ ({b} : Finset α) = A ∪ {a, b} := by
          ext x
          simp only [mem_union, mem_singleton, mem_insert]
          constructor
          · tauto
          · rintro (hx | rfl | hx)
            · exact Or.inl hx
            · exact Or.inl hmem
            · exact Or.inr hx
        exact mem_filter.mpr ⟨eq ▸ joined, by simp [hmem], by simp⟩)
      (fun _ => 1) (fun _ => 1) (fun _ _ => le_rfl)
    simpa using bound

  have count_justB : justB.card ≤ both.card := by
    have bound := sum_le_join_image justB both ({a} : Finset α)
      (fun A hA => by simpa using (mem_filter.mp hA).2.1)
      (fun A hA => by
        have joined := closed A (mem_filter.mp hA).1 _ hp
        have hmem := (mem_filter.mp hA).2.2
        have eq : A ∪ ({a} : Finset α) = A ∪ {a, b} := by
          ext x
          simp only [mem_union, mem_singleton, mem_insert]
          constructor
          · tauto
          · rintro (hx | hx | rfl)
            · exact Or.inl hx
            · exact Or.inr hx
            · exact Or.inl hmem
        exact mem_filter.mpr ⟨eq ▸ joined, by simp, by simp [hmem]⟩)
      (fun _ => 1) (fun _ => 1) (fun _ _ => le_rfl)
    simpa using bound

  have sum_sub_one : (∑ A ∈ both, (A.card - 1)) + both.card = ∑ A ∈ both, A.card := by
    calc
      _ = (∑ A ∈ both, (A.card - 1)) + (∑ _A ∈ both, 1) := by simp
      _ = _ := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro A hA
        have hpos : 0 < A.card := card_pos.mpr ⟨a, (mem_filter.mp hA).2.1⟩
        omega

  have balance_add : balance F a + balance F b =
      2 * (∑ A ∈ both, (A.card : ℤ)) - 2 * (∑ A ∈ neither, ((A.card : ℤ) + 1))
        - (justA.card : ℤ) - (justB.card : ℤ) := by
    have one_sum (S : Finset (Finset α)) : (∑ _A ∈ S, (1 : ℤ)) = S.card := by simp
    rw [← one_sum justA, ← one_sum justB]
    simp only [balance, both, neither, justA, justB, sum_filter, mul_sum,
      ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro A _
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb] <;> ring

  have lower : 2 * (∑ A ∈ neither, (A.card + 1)) + justA.card + justB.card ≤
      2 * (∑ A ∈ both, A.card) := by omega
  have lowerZ : 2 * (∑ A ∈ neither, ((A.card : ℤ) + 1)) + justA.card + justB.card ≤
      2 * (∑ A ∈ both, (A.card : ℤ)) := by exact_mod_cast lower
  have nonneg : 0 ≤ balance F a + balance F b := by rw [balance_add]; omega
  by_cases ha : 0 ≤ balance F a
  · exact ⟨a, (balance_iff F a).mp ha⟩
  · exact ⟨b, (balance_iff F b).mp (by omega)⟩

private theorem singleton_witness {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) {a : α} (hmem : ({a} : Finset α) ∈ F) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  refine ⟨a, ?_⟩
  refine sum_le_join_image _ _ ({a} : Finset α) ?_ ?_ _ _ ?_
  · intro A hA
    simpa using (mem_filter.mp hA).2
  · intro A hA
    exact mem_filter.mpr ⟨closed A (mem_filter.mp hA).1 _ hmem, by simp⟩
  · intro A hA
    have hdis : Disjoint A ({a} : Finset α) := by simpa using (mem_filter.mp hA).2
    rw [card_union_of_disjoint hdis]
    simp

private theorem top_mem {n : ℕ} {F : Finset (Finset (Fin n))} (hn : 0 < n)
    (cover : ∀ i : Fin n, ∃ A ∈ F, i ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) : univ ∈ F := by
  obtain ⟨A, hA, _⟩ := cover ⟨0, hn⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image F card ⟨A, hA⟩
  have eq : (univ : Finset (Fin n)) = S := by
    ext k
    simp only [mem_univ, true_iff]
    obtain ⟨U, hU, hk⟩ := cover k
    have hu : S = S ∪ U := eq_of_subset_of_card_le subset_union_left (hmax _ (closed S hS U hU))
    rw [hu]
    exact mem_union.mpr (Or.inr hk)
  exact eq.symm ▸ hS

/-- Summing all the weighted balances counts a set once per element of the universe. -/
private theorem sum_balance {n : ℕ} (F : Finset (Finset (Fin n))) :
    (∑ k : Fin n, balance F k) =
      ∑ A ∈ F, ((2 * (A.card : ℤ) - n - 1) * ((A.card : ℤ) + 1) + 1) := by
  classical
  unfold balance
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  calc
    _ = (∑ k : Fin n, if k ∈ A then (A.card : ℤ) else 0) -
          ∑ k : Fin n, if k ∉ A then ((A.card : ℤ) + 1) else 0 := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      by_cases h : k ∈ A <;> simp [h]
    _ = _ := by
      rw [← sum_filter, ← sum_filter]
      have hpart : (univ.filter fun k : Fin n => k ∈ A) = A := by
        ext k
        simp
      have hrest : (univ.filter fun k : Fin n => k ∉ A) = univ \ A := by
        ext k
        simp
      rw [hpart, hrest, sum_const, sum_const, card_sdiff_of_subset (subset_univ A), card_univ,
        Fintype.card_fin]
      have hsize : A.card ≤ n := by simpa using (card_le_univ A)
      simp only [nsmul_eq_mul, Nat.cast_sub hsize]
      ring

private theorem large_members_witness {n : ℕ} (F : Finset (Finset (Fin n))) (hn : 0 < n)
    (cover : ∀ i : Fin n, ∃ A ∈ F, i ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (large : ∀ A ∈ F, A.Nonempty → n < 2 * A.card) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  classical
  let w (A : Finset (Fin n)) : ℤ :=
    (2 * (A.card : ℤ) - n - 1) * ((A.card : ℤ) + 1) + 1
  have hw {A : Finset (Fin n)} (hA : A ∈ F) (hne : A ≠ ∅) : 0 ≤ w A := by
    have hgap : (n : ℤ) < 2 * (A.card : ℤ) := by
      exact_mod_cast large A hA (nonempty_iff_ne_empty.mpr hne)
    unfold w
    have hmul : 0 ≤ (2 * (A.card : ℤ) - n - 1) * ((A.card : ℤ) + 1) := by
      apply mul_nonneg
      · omega
      · positivity
    omega
  have hempty : w ∅ = -(n : ℤ) := by simp [w]
  have htop : w univ = (n : ℤ) ^ 2 := by simp [w]; ring
  have hdominates : (n : ℤ) ≤ (n : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  have sum_nonneg' : 0 ≤ ∑ A ∈ F, w A := by
    by_cases he : (∅ : Finset (Fin n)) ∈ F
    · have hne : (univ : Finset (Fin n)) ≠ ∅ := by
        exact nonempty_iff_ne_empty.mp ⟨⟨0, hn⟩, mem_univ _⟩
      have ht : (univ : Finset (Fin n)) ∈ F.erase (∅ : Finset (Fin n)) :=
        mem_erase.mpr ⟨hne, top_mem hn cover closed⟩
      have hrest : 0 ≤ ∑ A ∈ (F.erase (∅ : Finset (Fin n))).erase univ, w A := by
        apply sum_nonneg
        intro A hA
        obtain ⟨ha, hb⟩ := mem_erase.mp (mem_erase.mp hA).2
        exact hw hb ha
      rw [← sum_erase_add _ _ he, ← sum_erase_add _ _ ht, hempty, htop]
      omega
    · apply sum_nonneg
      intro A hA
      exact hw hA (fun h => he (h ▸ hA))
  by_contra! failure
  have hneg (k : Fin n) : balance F k < 0 := by
    exact lt_of_not_ge (fun h => (failure k).not_ge ((balance_iff F k).mp h))
  have hall : (∑ k : Fin n, balance F k) < 0 := by
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
    exact sum_neg (fun k _ => hneg k) hne
  rw [sum_balance] at hall
  exact hall.not_ge sum_nonneg'

theorem small_universe_witness {n : ℕ} (F : Finset (Finset (Fin n))) (hn : 0 < n)
    (hsmall : n ≤ 5) (cover : ∀ i : Fin n, ∃ A ∈ F, i ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  by_cases hs : ∃ B ∈ F, B.card = 1
  · obtain ⟨B, hB, hcard⟩ := hs
    obtain ⟨a, rfl⟩ := card_eq_one.mp hcard
    exact singleton_witness F closed hB
  by_cases hp : ∃ B ∈ F, B.card = 2
  · obtain ⟨B, hB, hcard⟩ := hp
    obtain ⟨a, b, hne, rfl⟩ := card_eq_two.mp hcard
    exact pair_witness F closed hne hB
  apply large_members_witness F hn cover closed
  intro A hA hne
  have hpos := card_pos.mpr hne
  have h1 : A.card ≠ 1 := fun h => hs ⟨A, hA, h⟩
  have h2 : A.card ≠ 2 := fun h => hp ⟨A, hA, h⟩
  omega

private theorem six_universe_witness (F : Finset (Finset (Fin 6)))
    (cover : ∀ i : Fin 6, ∃ A ∈ F, i ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  by_cases hsingle : ∃ B ∈ F, B.card = 1
  · obtain ⟨B, hB, hcard⟩ := hsingle
    obtain ⟨a, rfl⟩ := card_eq_one.mp hcard
    exact singleton_witness F closed hB
  by_cases hpair : ∃ B ∈ F, B.card = 2
  · obtain ⟨B, hB, hcard⟩ := hpair
    obtain ⟨a,b,hne,rfl⟩ := card_eq_two.mp hcard
    exact pair_witness F closed hne hB
  let w (A : Finset (Fin 6)) : ℤ := (2 * (A.card : ℤ) - 6 - 1) * ((A.card : ℤ) + 1) + 1
  let indicator (k : ℕ) (A : Finset (Fin 6)) : ℤ := if A.card = k then 1 else 0
  let count (k : ℕ) := (F.filter (fun A => A.card = k)).card
  have count_eq (k : ℕ) : (∑ A ∈ F, indicator k A) = (count k : ℤ) := by
    simp only [indicator, ← sum_filter]
    simp [count]
  let score (A : Finset (Fin 6)) : ℤ :=
    36 * indicator 6 A + 19 * indicator 5 A - 3 * indicator 3 A - 6 * indicator 0 A
  have scores (A) (hA : A ∈ F) : score A ≤ w A := by
    have hsize : A.card ≤ 6 := by simpa using card_le_univ A
    have hne1 : A.card ≠ 1 := fun h => hsingle ⟨A, hA, h⟩
    have hne2 : A.card ≠ 2 := fun h => hpair ⟨A, hA, h⟩
    have alternatives : A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 := by omega
    rcases alternatives with h | h | h | h | h <;> simp only [score, indicator, w, h] <;> norm_num
  have score_sum : (∑ A ∈ F, score A) =
      36 * (count 6 : ℤ) + 19 * (count 5 : ℤ) - 3 * (count 3 : ℤ) - 6 * (count 0 : ℤ) := by
    simp only [score, sum_sub_distrib, sum_add_distrib]
    rw [← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
    simp only [count_eq]
  have zero_le : count 0 ≤ 1 := by
    have sub : F.filter (fun A => A.card = 0) ⊆ {∅} :=
      fun A h => mem_singleton.mpr (card_eq_zero.mp (mem_filter.mp h).2)
    simpa only [count, card_singleton] using card_le_card sub
  have six_ge : 1 ≤ count 6 :=
    card_pos.mpr ⟨univ, mem_filter.mpr ⟨top_mem (by decide) cover closed, by simp⟩⟩
  have hT : F.filter (fun A => A.card = 3) ⊆ (univ : Finset (Fin 6)).powersetCard 3 :=
    fun A hA => mem_powersetCard.mpr ⟨subset_univ A, (mem_filter.mp hA).2⟩
  have incidence := SevenCounting.three_to_five_count F _ univ (filter_subset _ _) hT closed
  have bound : 3 * count 3 ≤ 30 + 5 * count 5 := incidence
  have lower : 0 ≤ ∑ A ∈ F, w A := by
    apply le_trans _ (sum_le_sum scores)
    rw [score_sum]
    omega
  by_contra! failure
  have hneg (k : Fin 6) : balance F k < 0 :=
    lt_of_not_ge (fun h => (failure k).not_ge ((balance_iff F k).mp h))
  have hall : (∑ k : Fin 6, balance F k) < 0 :=
    sum_neg (fun k _ => hneg k) ⟨0, mem_univ _⟩
  rw [sum_balance] at hall
  exact hall.not_ge lower

private abbrev Ground := Fin 7
private abbrev Family := Finset (Finset Ground)

private theorem seven_witness_from_score (F : Family) (htop : univ ∈ F)
    (noSmall : ∀ A ∈ F, A.card ≠ 1 ∧ A.card ≠ 2)
    (score_bound : 7 * (F.filter (fun A => A.card = 3)).card ≤
      42 + (F.filter (fun A => A.card = 4)).card +
        13 * (F.filter (fun A => A.card = 5)).card + 29 * (F.filter (fun A => A.card = 6)).card) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  let w (A : Finset Ground) : ℤ := (2 * (A.card : ℤ) - 7 - 1) * ((A.card : ℤ) + 1) + 1
  let indicator (k : ℕ) (A : Finset Ground) : ℤ := if A.card = k then 1 else 0
  let count (k : ℕ) := (F.filter (fun A => A.card = k)).card
  have count_eq (k : ℕ) : (∑ A ∈ F, indicator k A) = (count k : ℤ) := by
    simp only [indicator, ← sum_filter]
    simp [count]
  let score (A : Finset Ground) : ℤ := 49 * indicator 7 A + 29 * indicator 6 A +
    13 * indicator 5 A + indicator 4 A - 7 * indicator 3 A - 7 * indicator 0 A
  have scores (A) (hA : A ∈ F) : score A ≤ w A := by
    have hsize : A.card ≤ 7 := by simpa using card_le_univ A
    obtain ⟨h1, h2⟩ := noSmall A hA
    have alternatives : A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 ∨
        A.card = 7 := by omega
    rcases alternatives with h | h | h | h | h | h <;> simp only [score, indicator, w, h] <;> norm_num
  have score_sum : (∑ A ∈ F, score A) =
      49 * (count 7 : ℤ) + 29 * (count 6 : ℤ) + 13 * (count 5 : ℤ) + (count 4 : ℤ) -
        7 * (count 3 : ℤ) - 7 * (count 0 : ℤ) := by
    simp only [score, sum_sub_distrib, sum_add_distrib]
    rw [← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
    simp only [count_eq]
  have zero_le : count 0 ≤ 1 := by
    have sub : F.filter (fun A => A.card = 0) ⊆ {∅} :=
      fun A h => mem_singleton.mpr (card_eq_zero.mp (mem_filter.mp h).2)
    simpa only [count, card_singleton] using card_le_card sub
  have seven_ge : 1 ≤ count 7 := card_pos.mpr ⟨univ, mem_filter.mpr ⟨htop, by simp⟩⟩
  have lower : 0 ≤ ∑ A ∈ F, w A := by
    apply le_trans _ (sum_le_sum scores)
    rw [score_sum]
    change 7 * count 3 ≤ 42 + count 4 + 13 * count 5 + 29 * count 6 at score_bound
    omega
  by_contra! failure
  have hneg (k : Ground) : balance F k < 0 :=
    lt_of_not_ge (fun h => (failure k).not_ge ((balance_iff F k).mp h))
  have hall : (∑ k : Ground, balance F k) < 0 :=
    sum_neg (fun k _ => hneg k) ⟨0, mem_univ _⟩
  rw [sum_balance] at hall
  exact hall.not_ge lower

private theorem seven_universe_witness (F : Family)
    (cover : ∀ i : Ground, ∃ A ∈ F, i ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  by_cases hsingle : ∃ B ∈ F, B.card = 1
  · obtain ⟨B, hB, hcard⟩ := hsingle
    obtain ⟨a, rfl⟩ := card_eq_one.mp hcard
    exact singleton_witness F closed hB
  by_cases hpair : ∃ B ∈ F, B.card = 2
  · obtain ⟨B, hB, hcard⟩ := hpair
    obtain ⟨a, b, hne, rfl⟩ := card_eq_two.mp hcard
    exact pair_witness F closed hne hB
  have noSmall (A) (hA : A ∈ F) : A.card ≠ 1 ∧ A.card ≠ 2 :=
    ⟨fun h => hsingle ⟨A, hA, h⟩, fun h => hpair ⟨A, hA, h⟩⟩
  have htop : (univ : Finset Ground) ∈ F := top_mem (by decide) cover closed
  let count (k : ℕ) := (F.filter (fun A => A.card = k)).card
  let T := F.filter (fun A => A.card = 3)
  let W := T.biUnion id
  have hTF : T ⊆ F := filter_subset _ _
  have t3 : ∀ A ∈ T, A.card = 3 := fun _ h => (mem_filter.mp h).2
  have hTW : T ⊆ W.powersetCard 3 := by
    intro A hA
    exact mem_powersetCard.mpr ⟨fun x hx => mem_biUnion.mpr ⟨A, hA, hx⟩, t3 A hA⟩
  have union_mem (hW : W.Nonempty) : W ∈ F := by
    apply SevenTriples.mem_of_covered hW closed
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
    exact ⟨A, hTF hA, (mem_powersetCard.mp (hTW hA)).1, hxA⟩
  have byScore (h : 7 * T.card ≤ 42 + count 4 + 13 * count 5 + 29 * count 6) :
      ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card :=
    seven_witness_from_score F htop noSmall h
  have cap : W.card ≤ 7 := by simpa using card_le_univ W
  have trip_bound : T.card ≤ Nat.choose W.card 3 := by
    simpa only [card_powersetCard] using card_le_card hTW
  rcases (by omega : W.card ≤ 4 ∨ W.card = 5 ∨ W.card = 6 ∨ W.card = 7) with h | h | h | h
  · have le_four : Nat.choose W.card 3 ≤ 4 := Nat.choose_le_choose 3 h
    exact byScore (by omega)
  · have hWF : W ∈ F := union_mem (card_pos.mp (by omega))
    have hfive : 1 ≤ count 5 := card_pos.mpr ⟨W, mem_filter.mpr ⟨hWF, h⟩⟩
    have ht10 : T.card ≤ 10 := by
      rw [h] at trip_bound
      exact trip_bound
    by_cases small : T.card ≤ 7
    · exact byScore (by omega)
    have fours : W.powersetCard 4 ⊆ F := SevenFives.four_subsets_present h hTW hTF (by omega) closed
    have hfour : 5 ≤ count 4 := by
      have sub : W.powersetCard 4 ⊆ F.filter (fun A => A.card = 4) :=
        fun A hA => mem_filter.mpr ⟨fours hA, (mem_powersetCard.mp hA).2⟩
      have hh := card_le_card sub
      rw [card_powersetCard, h] at hh
      exact hh
    by_cases medium : T.card ≤ 8
    · exact byScore (by omega)
    by_cases hextra : 2 ≤ count 5 ∨ 1 ≤ count 6
    · rcases hextra with ht | ht <;> exact byScore (by omega)
    have hunique : ∀ A ∈ F, A.card = 5 → A = W := by
      intro A hA hA5
      by_contra! ne
      have bigger : 1 < count 5 := one_lt_card.mpr
        ⟨A, mem_filter.mpr ⟨hA, hA5⟩, W, mem_filter.mpr ⟨hWF, h⟩, ne⟩
      omega
    have hn6 : ∀ A ∈ F, A.card ≠ 6 := by
      intro A hA hA6
      exact hextra (Or.inr (card_pos.mpr ⟨A, mem_filter.mpr ⟨hA, hA6⟩⟩))
    have inside := SevenFives.all_proper_inside h hWF hTW hTF
      (fun A hAF hA3 => mem_filter.mpr ⟨hAF, hA3⟩) (by omega) noSmall hunique hn6 closed
    obtain ⟨k, hpositive⟩ := SevenFives.balance_over_five h htop inside noSmall
    exact ⟨k, (balance_iff F k).mp hpositive⟩
  · have hWF : W ∈ F := union_mem (card_pos.mp (by omega))
    have hsix : 1 ≤ count 6 := card_pos.mpr ⟨W, mem_filter.mpr ⟨hWF, h⟩⟩
    have incidence := SevenCounting.three_to_five_count F T W hTF hTW closed
    rw [h] at incidence
    change 3 * T.card ≤ 30 + 5 * count 5 at incidence
    exact byScore (by omega)
  · have all : W = univ := eq_of_subset_of_card_le (subset_univ W) (by simp [h])
    have complete (x : Ground) : ∃ A ∈ T, x ∈ A := mem_biUnion.mp (show x ∈ W by rw [all]; exact mem_univ x)
    by_cases few : count 6 ≤ 2
    · have score := SevenTriples.balance_when_few_sixes hTF t3 complete closed few
      change 7 * T.card ≤ 42 + 13 * count 5 + 29 * count 6 at score
      exact byScore (by omega)
    have incidence := SevenCounting.three_to_five_count F T W hTF hTW closed
    rw [h] at incidence
    change 6 * T.card ≤ 105 + 5 * count 5 at incidence
    exact byScore (by omega)

/-- The remaining case with a member of size three. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 8 ≤ n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B)) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∃ B ∈ F, B.card = 3) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤
      ∑ A ∈ F.filter (k ∈ ·), A.card

/-- The remaining case where all nonempty members have at least four elements. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B)) →
    (∀ A ∈ F, A.Nonempty → 4 ≤ A.card) →
    (∃ A ∈ F, A.Nonempty ∧ 2 * A.card ≤ n) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤
      ∑ A ∈ F.filter (k ∈ ·), A.card

theorem main : H1 → H2 → OMA.R_mo_490051_R1.H2 := by
  intro h1 h2 n F hn cover closed noDisjoint
  by_cases hsix : n = 6
  · subst n
    exact six_universe_witness F cover closed
  by_cases hseven : n = 7
  · subst n
    exact seven_universe_witness F cover closed
  by_cases hs : ∃ B ∈ F, B.card = 1
  · obtain ⟨B, hB, hcard⟩ := hs
    obtain ⟨a, rfl⟩ := card_eq_one.mp hcard
    exact singleton_witness F closed hB
  by_cases hp : ∃ B ∈ F, B.card = 2
  · obtain ⟨B, hB, hcard⟩ := hp
    obtain ⟨a, b, hne, rfl⟩ := card_eq_two.mp hcard
    exact pair_witness F closed hne hB
  by_cases large : ∀ A ∈ F, A.Nonempty → n < 2 * A.card
  · exact large_members_witness F hn cover closed large
  have atLeastThree (A) (hA : A ∈ F) (hne : A.Nonempty) : 3 ≤ A.card := by
    have pos := card_pos.mpr hne
    have neOne : A.card ≠ 1 := fun h => hs ⟨A, hA, h⟩
    have neTwo : A.card ≠ 2 := fun h => hp ⟨A, hA, h⟩
    omega
  push Not at large
  obtain ⟨A, hA, hne, hsmall⟩ := large
  by_cases ht : ∃ B ∈ F, B.card = 3
  · have hbound := atLeastThree A hA hne
    exact h1 n F (by omega) cover closed noDisjoint atLeastThree ht
  · apply h2 n F cover closed noDisjoint ?_ ⟨A, hA, hne, hsmall⟩
    intro B hB hb
    have hbound := atLeastThree B hB hb
    have hneq : B.card ≠ 3 := fun h => ht ⟨B, hB, h⟩
    omega

end OMA.R_mo_490051_R1_H2_R1
