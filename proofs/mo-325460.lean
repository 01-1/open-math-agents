import OMAStatements.S_mo_325460
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Centralizer

open OMA.S_mo_325460

section Computation

private def cycleListsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | fuel + 1, m, rem =>
    if m < 2 then [[]]
    else
      cycleListsAux fuel (m - 1) rem ++
        (if h : m ≤ rem then
          (cycleListsAux fuel m (rem - m)).map (m :: ·)
        else [])

private def cycleLists (k : ℕ) : List (List ℕ) :=
  cycleListsAux (k + k) k k

private def fixCountList (k : ℕ) (m : List ℕ) (d : ℕ) : ℕ :=
  (k - m.sum) + (m.filter (fun x => d % x == 0)).sum

private def listProdCountFact (m : List ℕ) : ℕ :=
  (m.dedup.map (fun n => (m.count n).factorial)).prod

private def classSizeList (k : ℕ) (m : List ℕ) : ℕ :=
  k.factorial / ((k - m.sum).factorial * m.prod * listProdCountFact m)

private def F_kList (k : ℕ) (L : List ℕ) : ℕ :=
  ((cycleLists k).map (fun m => classSizeList k m * (L.map (fixCountList k m)).prod)).sum

private def expandProfileList (L : CycleProfile) : List ℕ :=
  L.flatMap (fun (d, m) => List.replicate m d)

private def expectedAtMost (C : List (ℕ × CycleProfile)) (k : ℕ) : ℕ :=
  let Gcard := (C.map (fun (m, _) => m)).sum
  (C.map (fun (m, L) => m * F_kList k (expandProfileList L))).sum / (Gcard * k.factorial)

private def expectedPartitionCounts (C : List (ℕ × CycleProfile)) : List ℕ :=
  (List.range 12).map (fun i => expectedAtMost C (i + 1) - expectedAtMost C i)

private theorem rot_counts_eq :
    expectedPartitionCounts rotations =
      [1, 55, 1561, 10517, 23425, 22510, 10729, 2782, 416, 41, 3, 1] := by
  decide

private theorem full_counts_eq :
    expectedPartitionCounts fullSymmetries =
      [1, 45, 911, 5597, 12207, 11690, 5637, 1508, 246, 29, 3, 1] := by
  decide

end Computation

section Proofs

private lemma cycleListsAux_mem {fuel maxPart rem : ℕ} (hfuel : maxPart + rem ≤ fuel)
    {l : List ℕ} (hsort : l.Pairwise (· ≥ ·))
    (hbounds : ∀ a ∈ l, 2 ≤ a ∧ a ≤ maxPart) (hsum : l.sum ≤ rem) :
    l ∈ cycleListsAux fuel maxPart rem := by
  induction fuel generalizing maxPart rem l with
  | zero =>
    have hm0 : maxPart = 0 := by omega
    have hr0 : rem = 0 := by omega
    subst hm0 hr0
    cases l with
    | nil => simp [cycleListsAux]
    | cons a _ =>
      have := hbounds a List.mem_cons_self
      omega
  | succ fuel ih =>
    unfold cycleListsAux
    by_cases hm2 : maxPart < 2
    · cases l with
      | nil => simp [hm2]
      | cons a _ =>
        have := hbounds a List.mem_cons_self
        omega
    · rw [if_neg hm2, List.mem_append]
      by_cases hmem : maxPart ∈ l
      · right
        have hmle : maxPart ≤ rem := by
          have := List.single_le_sum (fun x _ => Nat.zero_le x) maxPart hmem
          omega
        rw [dif_pos hmle, List.mem_map]
        cases l with
        | nil => simp at hmem
        | cons a t =>
          have ha_le : a ≤ maxPart := (hbounds a List.mem_cons_self).2
          have hmax_le : maxPart ≤ a := by
            rcases List.mem_cons.mp hmem with rfl | ht
            · exact le_rfl
            · exact (List.pairwise_cons.mp hsort).1 maxPart ht
          have ha : a = maxPart := le_antisymm ha_le hmax_le
          subst ha
          refine ⟨t, ih (by omega) (List.pairwise_cons.mp hsort).2
            (fun b hb => hbounds b (List.mem_cons_of_mem _ hb)) ?_, rfl⟩
          simp only [List.sum_cons] at hsum
          omega
      · left
        exact ih (by omega) hsort (fun b hb => by
          have hb' := hbounds b hb
          refine ⟨hb'.1, ?_⟩
          have hne : b ≠ maxPart := fun h => hmem (h ▸ hb)
          omega) hsum

private lemma cycleListsAux_bounds {fuel maxPart rem : ℕ} {l : List ℕ}
    (hl : l ∈ cycleListsAux fuel maxPart rem) :
    (∀ a ∈ l, 2 ≤ a ∧ a ≤ maxPart) ∧ l.sum ≤ rem := by
  induction fuel generalizing maxPart rem l with
  | zero =>
    simp only [cycleListsAux, List.mem_singleton] at hl
    subst hl
    simp
  | succ fuel ih =>
    unfold cycleListsAux at hl
    split_ifs at hl with hm2 hmle
    · simp only [List.mem_singleton] at hl
      subst hl
      simp
    · rw [List.mem_append, List.mem_map] at hl
      rcases hl with hl | ⟨t, ht, rfl⟩
      · obtain ⟨hb, hs⟩ := ih hl
        exact ⟨fun a ha => ⟨(hb a ha).1, (hb a ha).2.trans (Nat.sub_le _ _)⟩, hs⟩
      · obtain ⟨hb, hs⟩ := ih ht
        refine ⟨fun a ha => ?_, ?_⟩
        · rcases List.mem_cons.mp ha with rfl | hat
          · exact ⟨by omega, le_rfl⟩
          · exact hb a hat
        · simp only [List.sum_cons]
          omega
    · simp only [List.mem_append, List.not_mem_nil, or_false] at hl
      obtain ⟨hb, hs⟩ := ih hl
      exact ⟨fun a ha => ⟨(hb a ha).1, (hb a ha).2.trans (Nat.sub_le _ _)⟩, hs⟩

private lemma cycleListsAux_nodup_multiset (fuel maxPart rem : ℕ) :
    ((cycleListsAux fuel maxPart rem).map Multiset.ofList).Nodup := by
  induction fuel generalizing maxPart rem with
  | zero => simp [cycleListsAux]
  | succ fuel ih =>
    unfold cycleListsAux
    split_ifs with hm2 hmle
    · simp
    · rw [List.map_append, List.nodup_append]
      refine ⟨ih _ _, ?_, ?_⟩
      · have hcons : List.map Multiset.ofList
            ((cycleListsAux fuel maxPart (rem - maxPart)).map (maxPart :: ·)) =
            (List.map Multiset.ofList (cycleListsAux fuel maxPart (rem - maxPart))).map
              (maxPart ::ₘ ·) := by
          simp [List.map_map, Function.comp_def]
        rw [hcons]
        exact (ih _ _).map (fun s₁ s₂ h => by simpa using h)
      · intro m₁ hm1 m₂ hm2' heq
        rw [List.mem_map] at hm1 hm2'
        obtain ⟨l₁, hl₁, rfl⟩ := hm1
        obtain ⟨l₂, hl₂, h₂⟩ := hm2'
        rw [List.mem_map] at hl₂
        obtain ⟨t, _, rfl⟩ := hl₂
        have hmem : maxPart ∈ (Multiset.ofList l₁) := by
          rw [heq, ← h₂]
          simp
        rw [Multiset.mem_coe] at hmem
        have hb := (cycleListsAux_bounds hl₁).1 maxPart hmem
        omega
    · simpa using ih _ _

private lemma cycleLists_complete (k : ℕ) {m : Multiset ℕ}
    (hm : m.sum ≤ k ∧ ∀ a ∈ m, 2 ≤ a) :
    m ∈ (cycleLists k).map Multiset.ofList := by
  rw [List.mem_map]
  refine ⟨m.sort (· ≥ ·), ?_, Multiset.sort_eq m (· ≥ ·)⟩
  refine cycleListsAux_mem le_rfl (Multiset.pairwise_sort m (· ≥ ·)) (fun a ha => ?_) ?_
  · rw [Multiset.mem_sort] at ha
    refine ⟨hm.2 a ha, le_trans ?_ hm.1⟩
    exact Multiset.le_sum_of_mem ha
  · rw [← Multiset.sum_coe, Multiset.sort_eq m (· ≥ ·)]
    exact hm.1

private def fixCount (k : ℕ) (m : Multiset ℕ) (d : ℕ) : ℕ :=
  (k - m.sum) + (m.filter (· ∣ d)).sum

private lemma fixCountList_eq (k : ℕ) (m L : List ℕ) :
    L.map (fixCountList k m) = L.map (fixCount k (Multiset.ofList m)) := by
  refine List.map_congr_left fun d _ => ?_
  simp only [fixCountList, fixCount, Multiset.sum_coe, Multiset.filter_coe]
  congr 2
  refine List.filter_congr fun x _ => ?_
  by_cases h : d % x = 0 <;> simp [Nat.dvd_iff_mod_eq_zero, h]

private lemma listProdCountFact_eq (m : List ℕ) :
    listProdCountFact m =
      ∏ n ∈ (Multiset.ofList m).toFinset, Nat.factorial ((Multiset.ofList m).count n) := by
  unfold listProdCountFact
  have h1 : m.dedup.toFinset = (Multiset.ofList m).toFinset := by
    ext x; simp
  rw [← List.prod_toFinset _ m.nodup_dedup]
  refine Finset.prod_congr h1 fun x _ => ?_
  simp

private lemma F_kList_eq (k : ℕ) (L : List ℕ) :
    F_kList k L =
      ∑ m ∈ ((cycleLists k).map Multiset.ofList).toFinset,
        Finset.card ({π : Equiv.Perm (Fin k) | π.cycleType = m} : Finset _) *
          ((Multiset.ofList L).map (fixCount k m)).prod := by
  unfold F_kList
  have hnodup : ((cycleLists k).map Multiset.ofList).Nodup :=
    cycleListsAux_nodup_multiset (k + k) k k
  have hmap : ((cycleLists k).map (fun m =>
      classSizeList k m * (L.map (fixCountList k m)).prod)).sum =
      ((cycleLists k).map (fun m =>
        Finset.card ({π : Equiv.Perm (Fin k) | π.cycleType = Multiset.ofList m} : Finset _) *
          ((Multiset.ofList L).map (fixCount k (Multiset.ofList m))).prod)).sum := by
    congr 1
    refine List.map_congr_left fun m hm => ?_
    have hb := cycleListsAux_bounds hm
    have hm_valid : (Multiset.ofList m).sum ≤ k ∧ ∀ a ∈ Multiset.ofList m, 2 ≤ a := by
      simpa using ⟨hb.2, fun a ha => (hb.1 a ha).1⟩
    rw [Equiv.Perm.card_of_cycleType (Fin k) (Multiset.ofList m), Fintype.card_fin,
      if_pos hm_valid]
    congr 1
    · simp only [classSizeList, Multiset.sum_coe, Multiset.prod_coe, listProdCountFact_eq]
    · simp only [Multiset.map_coe, Multiset.prod_coe, fixCountList_eq]
  rw [hmap]
  change ((cycleLists k).map ((fun m : Multiset ℕ =>
    Finset.card ({π : Equiv.Perm (Fin k) | π.cycleType = m} : Finset _) *
      ((Multiset.ofList L).map (fixCount k m)).prod) ∘ Multiset.ofList)).sum = _
  rw [← List.map_map, ← List.sum_toFinset _ hnodup]

private lemma card_fixedPoints_pow {k : ℕ} (π : Equiv.Perm (Fin k)) (d : ℕ) :
    Fintype.card {a : Fin k // (π ^ d) a = a} = fixCount k π.cycleType d := by
  classical
  rw [Fintype.card_subtype]
  have huniv : (Finset.univ : Finset (Fin k)) = π.supportᶜ ∪ π.support := by
    ext a
    simp [em]
  rw [Finset.card_filter, huniv, Finset.sum_union disjoint_compl_left]
  have h1 : ∑ a ∈ π.supportᶜ, (if (π ^ d) a = a then 1 else 0) = k - π.support.card := by
    have h_eq : ∀ a ∈ π.supportᶜ, (if (π ^ d) a = a then 1 else 0) = 1 := fun a ha => by
      rw [Finset.mem_compl, Equiv.Perm.notMem_support] at ha
      rw [if_pos (show (π ^ d) a = a from Function.IsFixedPt.perm_pow ha d)]
    rw [Finset.sum_congr rfl h_eq, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_compl, Fintype.card_fin]
  have h2 : ∑ a ∈ π.support, (if (π ^ d) a = a then 1 else 0) =
      (π.cycleType.filter (· ∣ d)).sum := by
    have hsup : π.support = π.cycleFactorsFinset.biUnion Equiv.Perm.support := by
      ext a
      rw [Finset.mem_biUnion]
      exact Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset
    rw [hsup, Finset.sum_biUnion (fun c₁ hc₁ c₂ hc₂ hne =>
      (π.cycleFactorsFinset_pairwise_disjoint hc₁ hc₂ hne).disjoint_support)]
    have h_each : ∀ c ∈ π.cycleFactorsFinset,
        (∑ a ∈ c.support, if (π ^ d) a = a then 1 else 0) =
          if c.support.card ∣ d then c.support.card else 0 := by
      intro c hc
      have hcyc := Equiv.Perm.isCycleOn_support_of_mem_cycleFactorsFinset hc
      by_cases hd : c.support.card ∣ d
      · rw [if_pos hd]
        have h_one : ∀ a ∈ c.support, (if (π ^ d) a = a then 1 else 0) = 1 := fun a ha => by
          rw [if_pos ((hcyc.pow_apply_eq ha).mpr hd)]
        rw [Finset.sum_congr rfl h_one, Finset.sum_const, smul_eq_mul, mul_one]
      · rw [if_neg hd]
        have h_zero : ∀ a ∈ c.support, (if (π ^ d) a = a then 1 else 0) = 0 := fun a ha => by
          rw [if_neg (mt (hcyc.pow_apply_eq ha).mp hd)]
        rw [Finset.sum_congr rfl h_zero, Finset.sum_const, smul_eq_mul, mul_zero]
    rw [Finset.sum_congr rfl h_each, ← Finset.sum_filter, Finset.sum_eq_multiset_sum,
      Finset.filter_val, Equiv.Perm.cycleType_def, Multiset.filter_map]
    rfl
  rw [h1, h2, ← Equiv.Perm.sum_cycleType, fixCount]

private lemma card_cycle_equiv {k : ℕ} (σ : Equiv.Perm (Fin 12)) (π : Equiv.Perm (Fin k))
    {c : Equiv.Perm (Fin 12)} (hc : c ∈ σ.cycleFactorsFinset) :
    Fintype.card {f : c.support → Fin k // ∀ x : c.support, π (f x) =
      f ⟨σ x.1, (Equiv.Perm.isCycleOn_support_of_mem_cycleFactorsFinset hc).1.mapsTo x.2⟩} =
      fixCount k π.cycleType c.support.card := by
  classical
  rw [← card_fixedPoints_pow π c.support.card]
  have hcyc := Equiv.Perm.isCycleOn_support_of_mem_cycleFactorsFinset hc
  have hne : c.support.Nonempty := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  obtain ⟨a₀, ha₀⟩ := hne
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨f, hf⟩ => ⟨f ⟨a₀, ha₀⟩, ?_⟩
      invFun := fun ⟨a, ha⟩ => ⟨fun x => (π ^ (hcyc.exists_pow_eq ha₀ x.2).choose) a, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hstep : ∀ m : ℕ, (π ^ m) (f ⟨a₀, ha₀⟩) =
        f ⟨(σ ^ m) a₀, hcyc.1.mapsTo.perm_pow m ha₀⟩ := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, hf]
        congr 1
        ext
        simp [pow_succ']
    have hcard := hstep c.support.card
    rw [hcard]
    exact congrArg f (Subtype.ext (hcyc.pow_card_apply ha₀))
  · intro x
    let m := (hcyc.exists_pow_eq ha₀ x.2).choose
    have hm : (σ ^ m) a₀ = x.1 := (hcyc.exists_pow_eq ha₀ x.2).choose_spec.2
    let m' := (hcyc.exists_pow_eq ha₀ (hcyc.1.mapsTo x.2)).choose
    have hm' : (σ ^ m') a₀ = σ x.1 :=
      (hcyc.exists_pow_eq ha₀ (hcyc.1.mapsTo x.2)).choose_spec.2
    have hmod : m + 1 ≡ m' [MOD c.support.card] := by
      rw [← hcyc.pow_apply_eq_pow_apply ha₀, pow_succ', Equiv.Perm.mul_apply, hm, hm']
    dsimp only
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    change (π ^ (m + 1)) a = (π ^ m') a
    have hpow_mod : ∀ n : ℕ, (π ^ n) a = (π ^ (n % c.support.card)) a := by
      intro n
      conv_lhs => rw [← Nat.mod_add_div n c.support.card, pow_add, pow_mul, Equiv.Perm.mul_apply]
      have hdiv : ((π ^ c.support.card) ^ (n / c.support.card)) a = a :=
        Function.IsFixedPt.perm_pow ha _
      rw [hdiv]
    rw [hpow_mod (m + 1), hpow_mod m', hmod]
  · rintro ⟨f, hf⟩
    refine Subtype.ext (funext fun x => ?_)
    let m := (hcyc.exists_pow_eq ha₀ x.2).choose
    have hm : (σ ^ m) a₀ = x.1 := (hcyc.exists_pow_eq ha₀ x.2).choose_spec.2
    have hstep : ∀ n : ℕ, (π ^ n) (f ⟨a₀, ha₀⟩) =
        f ⟨(σ ^ n) a₀, hcyc.1.mapsTo.perm_pow n ha₀⟩ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, hf]
        congr 1; ext; simp [pow_succ']
    dsimp only
    rw [hstep m]
    exact congrArg f (Subtype.ext hm)
  · rintro ⟨a, ha⟩
    refine Subtype.ext ?_
    dsimp only
    let m := (hcyc.exists_pow_eq ha₀ ha₀).choose
    have hm_lt : m < c.support.card := (hcyc.exists_pow_eq ha₀ ha₀).choose_spec.1
    have hm_eq : (σ ^ m) a₀ = a₀ := (hcyc.exists_pow_eq ha₀ ha₀).choose_spec.2
    have hm0 : m = 0 := by
      have hdvd := (hcyc.pow_apply_eq ha₀).mp hm_eq
      exact Nat.eq_zero_of_dvd_of_lt hdvd hm_lt
    change (π ^ m) a = a
    rw [hm0, pow_zero, Equiv.Perm.coe_one, id_eq]

private lemma card_fixedBy_eq {G : Type*} [Group G] (ρ : G →* Equiv.Perm (Fin 12))
    (k : ℕ) (g : G) (π : Equiv.Perm (Fin k)) :
    letI := coloringAction ρ k
    Fintype.card (MulAction.fixedBy (Fin 12 → Fin k) (g, π)) =
      ((faceCycles (ρ g)).map (fixCount k π.cycleType)).prod := by
  classical
  let _ := coloringAction ρ k
  let σ := ρ g
  have h_iff : ∀ f : Fin 12 → Fin k,
      f ∈ MulAction.fixedBy (Fin 12 → Fin k) (g, π) ↔ ∀ x : Fin 12, π (f x) = f (σ x) := by
    intro f
    rw [MulAction.mem_fixedBy]
    constructor
    · intro h x
      have hx : π (f ((ρ g).symm (ρ g x))) = f (ρ g x) := congrFun h (ρ g x)
      simpa [σ] using hx
    · intro h
      funext y
      change π (f ((ρ g).symm y)) = f y
      have hy : π (f ((ρ g).symm y)) = f (ρ g ((ρ g).symm y)) := h ((ρ g).symm y)
      simpa using hy
  have h1 : Fintype.card (MulAction.fixedBy (Fin 12 → Fin k) (g, π)) =
      Fintype.card {f : Fin 12 → Fin k // ∀ x : Fin 12, π (f x) = f (σ x)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight h_iff)
  rw [h1]
  have heq_sub : {f : Fin 12 → Fin k // ∀ x : Fin 12, π (f x) = f (σ x)} ≃
      ((σ.supportᶜ : Finset (Fin 12)) → {a : Fin k // π a = a}) ×
      (∀ c : σ.cycleFactorsFinset, {g' : c.1.support → Fin k // ∀ x : c.1.support, π (g' x) =
        g' ⟨σ x.1, (Equiv.Perm.isCycleOn_support_of_mem_cycleFactorsFinset c.2).1.mapsTo x.2⟩}) :=
    { toFun := fun ⟨f, hf⟩ =>
        (fun x => ⟨f x.1, by
          have := hf x.1
          have hfx : σ x.1 = x.1 := Equiv.Perm.notMem_support.mp (Finset.mem_compl.mp x.2)
          rwa [hfx] at this⟩,
         fun c => ⟨fun x => f x.1, fun x => hf x.1⟩)
      invFun := fun ⟨f₁, f₂⟩ =>
        ⟨fun x =>
          if hx : x ∈ σ.support then
            (f₂ ⟨σ.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx⟩).1
              ⟨x, Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl σ x, hx⟩⟩
          else (f₁ ⟨x, Finset.mem_compl.mpr hx⟩).1,
         fun x => by
          have hcongr : ∀ {c₁ c₂ : σ.cycleFactorsFinset} (hc : c₁ = c₂)
              {y₁ : c₁.1.support} {y₂ : c₂.1.support} (hy : y₁.1 = y₂.1),
              (f₂ c₁).1 y₁ = (f₂ c₂).1 y₂ := by
            rintro c₁ _ rfl ⟨y, hy₁⟩ ⟨y', hy₂⟩ rfl
            rfl
          by_cases hx : x ∈ σ.support
          · have hσx : σ x ∈ σ.support := by simpa using hx
            simp only [hx, hσx, ↓reduceDIte]
            have hc_eq : (⟨σ.cycleOf (σ x),
                Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hσx⟩ : σ.cycleFactorsFinset) =
                ⟨σ.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx⟩ :=
              Subtype.ext (Equiv.Perm.SameCycle.cycleOf_eq (f := σ) ⟨1, rfl⟩).symm
            have hf2 := (f₂ ⟨σ.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx⟩).2
              ⟨x, Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl σ x, hx⟩⟩
            rw [hf2]
            exact hcongr hc_eq.symm rfl
          · have hσx : σ x = x := Equiv.Perm.notMem_support.mp hx
            simp only [hx, ↓reduceDIte, hσx]
            exact (f₁ ⟨x, Finset.mem_compl.mpr hx⟩).2⟩
      left_inv := fun ⟨f, hf⟩ => by
        refine Subtype.ext (funext fun x => ?_)
        by_cases hx : x ∈ σ.support <;> simp [hx]
      right_inv := fun ⟨f₁, f₂⟩ => by
        have hcongr : ∀ {c₁ c₂ : σ.cycleFactorsFinset} (hc : c₁ = c₂)
            {y₁ : c₁.1.support} {y₂ : c₂.1.support} (hy : y₁.1 = y₂.1),
            (f₂ c₁).1 y₁ = (f₂ c₂).1 y₂ := by
          rintro c₁ _ rfl ⟨y, hy₁⟩ ⟨y', hy₂⟩ rfl
          rfl
        refine Prod.ext (funext fun x => ?_) (funext fun c => Subtype.ext (funext fun y => ?_))
        · have hnx : x.1 ∉ σ.support := Finset.mem_compl.mp x.2
          simp [hnx]
        · have hy : y.1 ∈ σ.support :=
            Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mpr ⟨c.1, c.2, y.2⟩
          simp only [hy, ↓reduceDIte]
          have hc_eq : (⟨σ.cycleOf y.1,
              Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hy⟩ : σ.cycleFactorsFinset) = c :=
            Subtype.ext (Equiv.Perm.cycle_is_cycleOf y.2 c.2).symm
          exact hcongr hc_eq rfl }
  rw [Fintype.card_congr heq_sub, Fintype.card_prod, Fintype.card_fun, Fintype.card_pi]
  have hleft : Fintype.card {a : Fin k // π a = a} = fixCount k π.cycleType 1 := by
    simpa using card_fixedPoints_pow π 1
  have hright : ∀ c : σ.cycleFactorsFinset,
      Fintype.card {g' : c.1.support → Fin k // ∀ x : c.1.support, π (g' x) =
        g' ⟨σ x.1, (Equiv.Perm.isCycleOn_support_of_mem_cycleFactorsFinset c.2).1.mapsTo x.2⟩} =
        fixCount k π.cycleType c.1.support.card :=
    fun c => card_cycle_equiv σ π c.2
  simp_rw [hleft, hright, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  rw [faceCycles, Equiv.Perm.parts_partition, Fintype.card_fin, Multiset.map_add,
    Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate, mul_comm]
  congr 1
  change (∏ c : σ.cycleFactorsFinset, fixCount k π.cycleType c.1.support.card) =
    (σ.cycleType.map (fixCount k π.cycleType)).prod
  rw [Finset.prod_coe_sort σ.cycleFactorsFinset (fun c => fixCount k π.cycleType c.support.card),
    Equiv.Perm.cycleType_def σ, Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

private lemma atMost_eq_expectedAtMost {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Equiv.Perm (Fin 12)) (C : List (ℕ × CycleProfile))
    (hC : hasFaceCycleIndex ρ C) (hGpos : 0 < (C.map (fun (m, _) => m)).sum) (k : ℕ) :
    atMost ρ k = expectedAtMost C k := by
  classical
  let _ := coloringAction ρ k
  have hburnside := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (G × Equiv.Perm (Fin k)) (Fin 12 → Fin k)
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    ← Nat.card_eq_fintype_card] at hburnside
  change _ = atMost ρ k * (Fintype.card G * k.factorial) at hburnside
  have hGcard : Fintype.card G = (C.map (fun (m, _) => m)).sum := by
    simpa using hC (fun _ => 1)
  have hsum : (∑ q : G × Equiv.Perm (Fin k),
      Fintype.card (MulAction.fixedBy (Fin 12 → Fin k) q)) =
      (C.map (fun (m, L) => m * F_kList k (expandProfileList L))).sum := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ g : G, (∑ π : Equiv.Perm (Fin k),
        Fintype.card (MulAction.fixedBy (Fin 12 → Fin k) (g, π))) =
        ∑ m ∈ ((cycleLists k).map Multiset.ofList).toFinset,
          Finset.card ({π : Equiv.Perm (Fin k) | π.cycleType = m} : Finset _) *
            ((faceCycles (ρ g)).map (fixCount k m)).prod := by
      intro g
      simp_rw [card_fixedBy_eq ρ k g]
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Equiv.Perm (Fin k))))
        (t := ((cycleLists k).map Multiset.ofList).toFinset)
        (g := fun π : Equiv.Perm (Fin k) => π.cycleType)
        (f := fun π : Equiv.Perm (Fin k) => ((faceCycles (ρ g)).map (fixCount k π.cycleType)).prod)]
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hcongr : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π.cycleType = m),
            ((faceCycles (ρ g)).map (fixCount k π.cycleType)).prod =
            ((faceCycles (ρ g)).map (fixCount k m)).prod :=
          fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
      · intro π _
        rw [List.mem_toFinset]
        exact cycleLists_complete k ⟨by simpa using Equiv.Perm.sum_cycleType_le π,
          fun a ha => Equiv.Perm.two_le_of_mem_cycleType ha⟩
    simp_rw [h1]
    let F : Multiset ℕ → ℕ := fun L =>
      ∑ m ∈ ((cycleLists k).map Multiset.ofList).toFinset,
        Finset.card ({π : Equiv.Perm (Fin k) | π.cycleType = m} : Finset _) *
          (L.map (fixCount k m)).prod
    have hF := hC F
    change ∑ g : G, F (faceCycles (ρ g)) = _
    rw [hF]
    congr 1
    refine List.map_congr_left fun ⟨m, L⟩ _ => ?_
    dsimp only
    congr 1
    rw [F_kList_eq]
    rfl
  rw [hsum, hGcard] at hburnside
  dsimp only [expectedAtMost]
  exact (Nat.eq_div_of_mul_eq_left (Nat.mul_ne_zero (ne_of_gt hGpos) (Nat.factorial_ne_zero k))
    hburnside.symm)

end Proofs

theorem OMA.solution : type_of% @OMA.S_mo_325460.main := by
  intro G _ _ ρ
  constructor
  · intro hrot
    have hcount : ∀ k, atMost ρ k = expectedAtMost rotations k :=
      fun k => atMost_eq_expectedAtMost ρ rotations hrot (by decide) k
    simp only [partitionCounts, hcount]
    exact rot_counts_eq
  · intro hfull
    have hcount : ∀ k, atMost ρ k = expectedAtMost fullSymmetries k :=
      fun k => atMost_eq_expectedAtMost ρ fullSymmetries hfull (by decide) k
    simp only [partitionCounts, hcount]
    exact full_counts_eq
